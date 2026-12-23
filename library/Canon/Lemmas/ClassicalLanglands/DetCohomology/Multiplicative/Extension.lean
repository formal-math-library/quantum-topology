import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Sequence

/-!
# Frames extending frames of the outer terms of a sequence

For a sequence `E' → E → E''` on `X × S` and frames `a'` of `E'`, `a''` of `E''`, a frame of
`E` extending them has the triangular differential on the sum of the bases. These frames commute
with restriction in the base and with pullback along maps of bases; for a short exact sequence
they exist, are quasi-isomorphic, and
their transitions are products of those of the outer frames up to signs.

## Main statements

* `AlgebraicGeometry.DetCohomology.FrameExtension`, `FrameExtension.frame`.
* `AlgebraicGeometry.DetCohomology.FrameExtension.transition_eq`.
* `AlgebraicGeometry.DetCohomology.exists_frameExtension`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V W : S.left.Opens} (T : ShortComplex (Total f S).Modules)

/-- The corner and the lifts that extend frames of the outer terms of a sequence to a frame of
the middle term. -/
structure FrameExtension (a' : Frame T.X₁ V) (a'' : Frame T.X₃ V) where
  /-- The corner of the differential. -/
  e : Matrix (Fin a'.rank₁) (Fin a''.rank₀) Γ(S.left, V)
  /-- The lifts of the basis in degree `0`. -/
  gen₀ : Fin a''.rank₀ → Cochain₀ T.X₂ V
  /-- The lifts of the basis in degree `1`. -/
  gen₁ : Fin a''.rank₁ → Cochain₁ T.X₂ V
  cocycle : ∀ j, IsCocycle (gen₁ j)
  map₀ : ∀ i, mapCochain₀ T.g (gen₀ i) = a''.gen₀ i
  map₁ : ∀ j, mapCochain₁ T.g (gen₁ j) = a''.gen₁ j
  comm : ∀ i, differential (gen₀ i) =
    mapCochain₁ T.f (combination₁ a'.gen₁ fun j => e j i) +
      combination₁ gen₁ fun j => a''.d j i

/-- The sign of an extension of two frames. -/
def extensionSign {E' E'' : (Total f S).Modules} (a' : Frame E' V) (a'' : Frame E'' V) :
    Γ(S.left, V) :=
  TwoTerm.Hom.extSign ⟨a'.rank₀, a'.rank₁, a'.d⟩ ⟨a''.rank₀, a''.rank₁, a''.d⟩

/-- The sign of an extension squares to one. -/
theorem extensionSign_mul_self {E' E'' : (Total f S).Modules} (a' : Frame E' V)
    (a'' : Frame E'' V) : extensionSign a' a'' * extensionSign a' a'' = 1 :=
  extSign_mul_self _ _

/-- The sign of an extension restricts to the sign of the restrictions. -/
theorem resFun_extensionSign {E' E'' : (Total f S).Modules} (a' : Frame E' V)
    (a'' : Frame E'' V) (h : W ≤ V) :
    resFun h (extensionSign a' a'') = extensionSign (a'.restrict h) (a''.restrict h) := by
  simp [extensionSign, TwoTerm.Hom.extSign, Frame.restrict]

/-- A ring map applied to a triangular matrix of blocks. -/
theorem submatrix_fromBlocks_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin a) (Fin d) R)
    (D : Matrix (Fin b) (Fin d) R) :
    (fromBlocks (A.map φ) (B.map φ) 0 (D.map φ)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm =
      ((fromBlocks A B 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).map φ := by
  rw [← Matrix.map_zero φ (map_zero φ), ← fromBlocks_map, Matrix.submatrix_map]

/-- The frame of a resolution of the Čech complex gives that resolution back. -/
theorem res_ofApprox {E : (Total f S).Modules} {p : Approx (cechDiff E V)} (hp : p.IsQuis) :
    (isQuasiIso_ofApprox hp).res = ⟨p, hp⟩ := by
  refine Subtype.ext ?_
  obtain ⟨cx, ψ₀, ψ₁, hc⟩ := p
  show (⟨cx, ofColumns _, ofColumns _, _⟩ : Approx (cechDiff E V)) = ⟨cx, ψ₀, ψ₁, hc⟩
  congr 1
  · exact ext_single fun i => ofColumns_single _ i
  · exact ext_single fun j => ofColumns_single _ j

variable {T}

namespace FrameExtension

variable {a' b' : Frame T.X₁ V} {a'' b'' : Frame T.X₃ V}

/-- The frame of the middle term. -/
def frame (A : FrameExtension T a' a'') : Frame T.X₂ V :=
  ⟨a'.rank₀ + a''.rank₀, a'.rank₁ + a''.rank₁,
    (fromBlocks a'.d A.e 0 a''.d).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    Fin.append (fun i => mapCochain₀ T.f (a'.gen₀ i)) A.gen₀,
    Fin.append (fun j => mapCochain₁ T.f (a'.gen₁ j)) A.gen₁⟩

/-- The restriction of an extension. -/
def restrict (A : FrameExtension T a' a'') (h : W ≤ V) :
    FrameExtension T (a'.restrict h) (a''.restrict h) where
  e := A.e.map (resFun h)
  gen₀ i := restrict₀ h (A.gen₀ i)
  gen₁ j := restrict₁ h (A.gen₁ j)
  cocycle j := restrict₁_isCocycle h (A.cocycle j)
  map₀ i := funext fun U => (app_resSec T.g _ _).trans
    (congrArg (resSec _ _) (congrFun (A.map₀ i) U))
  map₁ j := funext₂ fun U U' => (app_resSec T.g _ _).trans
    (congrArg (resSec _ _) (congrFun (congrFun (A.map₁ j) U) U'))
  comm i := by
    rw [← restrict₀_differential, A.comm i]
    funext U U'
    simp only [restrict₁, Pi.add_apply, map_add, mapCochain₁, ← app_resSec, combination₁, map_sum,
      resSec_act h, Frame.restrict]
    rfl

/-- The frame of the restriction is the restricted frame. -/
theorem frame_restrict (A : FrameExtension T a' a'') (h : W ≤ V) :
    (A.restrict h).frame = A.frame.restrict h := by
  simp only [frame, restrict, Frame.restrict, Frame.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, funext fun i => ?_, funext fun j => ?_⟩
  · exact submatrix_fromBlocks_map (resFun h) a'.d A.e a''.d
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact funext fun U => app_resSec T.f _ _
    · simp only [Fin.append_right]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact funext₂ fun U U' => app_resSec T.f _ _
    · simp only [Fin.append_right]

variable {S' : Over (Spec (.of k))} {V' : S'.left.Opens} (φ : S' ⟶ S)
  [(Scheme.Modules.pullback (totalMap f φ)).PreservesZeroMorphisms]

/-- The pullback of an extension along a map of bases. -/
def pullback (A : FrameExtension T a' a'') (h : V' ≤ φ.left ⁻¹ᵁ V) :
    FrameExtension (T.map (Scheme.Modules.pullback (totalMap f φ))) (a'.pullback φ h)
      (a''.pullback φ h) where
  e := A.e.map (φ.left.appLE V V' h).hom
  gen₀ i U := pullbackSection φ h (A.gen₀ i U)
  gen₁ j U U' := pullbackSection φ h (A.gen₁ j U U')
  cocycle j := pullback_isCocycle φ h (A.cocycle j)
  map₀ i := funext fun U => (Scheme.Modules.pullbackSection_naturality T.g _ _).trans
    (congrArg (pullbackSection φ h) (congrFun (A.map₀ i) U))
  map₁ j := funext₂ fun U U' => (Scheme.Modules.pullbackSection_naturality T.g _ _).trans
    (congrArg (pullbackSection φ h) (congrFun (congrFun (A.map₁ j) U) U'))
  comm i := by
    funext U U'
    have e := congrArg (pullbackSectionHom φ T.X₂ h) (congrFun (congrFun (A.comm i) U) U')
    simp only [differential, combination₁, mapCochain₁, Pi.add_apply, map_sub, map_add, map_sum,
      act_eq_smul, pullbackSectionHom_smul] at e
    simp only [differential, combination₁, mapCochain₁, Pi.add_apply, map_sum, act_eq_smul]
    refine (congrArg₂ (· - ·) (pullbackSectionHom_resSec φ T.X₂ inf_le_right h _)
      (pullbackSectionHom_resSec φ T.X₂ inf_le_left h _)).trans (e.trans ?_)
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
    show pullbackSectionHom φ T.X₂ h (mapBox T.f _ V (A.e j i • a'.gen₁ j U U')) =
      mapBox ((Scheme.Modules.pullback (totalMap f φ)).map T.f) _ V'
        (φ.left.appLE V V' h (A.e j i) • pullbackSectionHom φ T.X₁ h (a'.gen₁ j U U'))
    refine ((congrArg _ (LinearMap.map_smul _ _ _)).trans
      (pullbackSectionHom_smul φ T.X₂ h _ _)).trans
      ((congrArg (_ • ·) ?_).trans (LinearMap.map_smul _ _ _).symm)
    exact (Scheme.Modules.pullbackSection_naturality T.f _ _).symm

/-- The frame of the pullback is the pulled back frame. -/
theorem frame_pullback (A : FrameExtension T a' a'') (h : V' ≤ φ.left ⁻¹ᵁ V) :
    (A.pullback φ h).frame = A.frame.pullback φ h := by
  refine Frame.ext rfl rfl
    (heq_of_eq (submatrix_fromBlocks_map (φ.left.appLE V V' h).hom a'.d A.e a''.d))
    (heq_of_eq ?_) (heq_of_eq ?_) <;> simp only [frame, pullback, Frame.pullback]
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · erw [Fin.append_left, Fin.append_left]
      exact funext fun U => Scheme.Modules.pullbackSection_naturality T.f _ _
    · erw [Fin.append_right, Fin.append_right]
  · funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · erw [Fin.append_left, Fin.append_left]
      exact funext₂ fun U U' => Scheme.Modules.pullbackSection_naturality T.f _ _
    · erw [Fin.append_right, Fin.append_right]

/-- An extension of quasi-isomorphic frames as adapted data for the Čech complexes. -/
def adapted (A : FrameExtension T a' a'') (ha' : a'.IsQuasiIso) (ha'' : a''.IsQuasiIso) :
    Adapted (cechMap V T.f) (cechMap V T.g) ha'.approx ha''.approx where
  e := A.e
  g₀ := ofColumns A.gen₀
  g₁ := ofColumns fun j => (⟨A.gen₁ j, A.cocycle j⟩ : cocycles T.X₂ V)
  proj₀ x := LinearMap.congr_fun (ext_single (f := (cechMap V T.g).φ₀.comp (ofColumns A.gen₀))
    (g := ofColumns a''.gen₀) fun i => by
      simp only [LinearMap.comp_apply, ofColumns_single]
      exact A.map₀ i) x
  proj₁ y := LinearMap.congr_fun (ext_single (f := (cechMap V T.g).φ₁.comp
    (ofColumns fun j => (⟨A.gen₁ j, A.cocycle j⟩ : cocycles T.X₂ V)))
    (g := ha''.approx.ψ₁) fun j => by
      simp only [LinearMap.comp_apply, ofColumns_single]
      exact Subtype.ext (A.map₁ j)) y
  comm' x := LinearMap.congr_fun (ext_single
    (f := (cechDiff T.X₂ V).comp (ofColumns A.gen₀))
    (g := ((cechMap V T.f).φ₁.comp ha'.approx.ψ₁).comp (toLin' A.e) +
      (ofColumns fun j => (⟨A.gen₁ j, A.cocycle j⟩ : cocycles T.X₂ V)).comp (toLin' a''.d))
    fun i => Subtype.ext <| by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, toLin'_apply, mulVec_single_one,
        ofColumns_single, Submodule.coe_add, coe_cechDiff, A.comm i, coe_ofColumns_cocycles,
        ← combination₁_eq]
      exact congrArg₂ (· + ·)
        (congrArg (mapCochain₁ T.f) (a'.coe_approx_ψ₁ ha'.cocycle ha'.comm _).symm) rfl) x

/-- The frame of the approximation of adapted data is the frame of the extension. -/
theorem ofApprox_adapted (A : FrameExtension T a' a'') (ha' : a'.IsQuasiIso)
    (ha'' : a''.IsQuasiIso) : ofApprox (A.adapted ha' ha'').approx = A.frame := by
  have h₁ : ∀ {m n : ℕ} (i : Fin m), splitVec Γ(S.left, V) m n (Pi.single (Fin.castAdd n i) 1) =
      (Pi.single i 1, 0) := fun i => by
    ext j <;> simp [splitVec, Pi.single_apply, Fin.ext_iff]
    intro h
    have := i.isLt
    omega
  have h₂ : ∀ {m n : ℕ} (i : Fin n), splitVec Γ(S.left, V) m n (Pi.single (Fin.natAdd m i) 1) =
      (0, Pi.single i 1) := fun i => by
    ext j <;> simp [splitVec, Pi.single_apply, Fin.ext_iff]
    intro h
    have := j.isLt
    omega
  simp only [ofApprox, frame, Frame.mk.injEq, heq_eq_eq, true_and]
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [h₁, h₂, adapted, ofColumns_single, cechMap, mapCech₀]
    exact map_zero (mapCech₀ (V := V) T.f)
  · funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [h₁, h₂, adapted, ofColumns_single, cechMap, mapCech₁]
    exact congrArg Subtype.val (map_zero (mapCech₁ (V := V) T.f))

/-- An extension of quasi-isomorphic frames is quasi-isomorphic. -/
theorem isQuasiIso (A : FrameExtension T a' a'')
    (h : IsShortExact (cechMap V T.f) (cechMap V T.g)) (ha' : a'.IsQuasiIso)
    (ha'' : a''.IsQuasiIso) : A.frame.IsQuasiIso :=
  A.ofApprox_adapted ha' ha'' ▸ isQuasiIso_ofApprox
    ((A.adapted ha' ha'').isQuis h ha'.isQuis_approx ha''.isQuis_approx)

/-- The transition of two extensions is, up to their signs, the product of the transitions of the
outer frames. -/
theorem transition_eq (A : FrameExtension T a' a'') (B : FrameExtension T b' b'')
    (h : IsShortExact (cechMap V T.f) (cechMap V T.g)) (ha' : a'.IsQuasiIso)
    (ha'' : a''.IsQuasiIso) (hb' : b'.IsQuasiIso) (hb'' : b''.IsQuasiIso) :
    extensionSign a' a'' * extensionSign b' b'' *
        transition (A.isQuasiIso h ha' ha'').res (B.isQuasiIso h hb' hb'').res =
      transition ha'.res hb'.res * transition ha''.res hb''.res := by
  have key := Adapted.transition_eq h (a' := ha'.res) (a'' := ha''.res) (b' := hb'.res)
    (b'' := hb''.res) (A.adapted ha' ha'') (B.adapted hb' hb'')
  refine Eq.trans (congrArg (fun x => extensionSign a' a'' * extensionSign b' b'' * x) ?_) key
  have congr_frame : ∀ {p q c d : Frame T.X₂ V} (hp : p.IsQuasiIso) (hq : q.IsQuasiIso)
      (hc : c.IsQuasiIso) (hd : d.IsQuasiIso), p = c → q = d →
      transition hp.res hq.res = transition hc.res hd.res := by
    rintro p q c d hp hq hc hd rfl rfl
    rfl
  refine (congr_frame _ _ (isQuasiIso_ofApprox ((A.adapted ha' ha'').isQuis h
    ha'.isQuis_approx ha''.isQuis_approx)) (isQuasiIso_ofApprox ((B.adapted hb' hb'').isQuis h
      hb'.isQuis_approx hb''.isQuis_approx)) (A.ofApprox_adapted ha' ha'').symm
    (B.ofApprox_adapted hb' hb'').symm).trans (congrArg₂ transition ?_ ?_) <;>
  exact res_ofApprox _

end FrameExtension

/-- Extensions exist over quasi-isomorphic frames of the outer terms of a short exact sequence. -/
theorem exists_frameExtension (h : IsShortExact (cechMap V T.f) (cechMap V T.g))
    {a' : Frame T.X₁ V} {a'' : Frame T.X₃ V} (ha' : a'.IsQuasiIso) (ha'' : a''.IsQuasiIso) :
    Nonempty (FrameExtension T a' a'') := by
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := ha''.approx) h ha'.isQuis_approx
  refine ⟨⟨A.e, fun i => A.g₀ (Pi.single i 1), fun j => (A.g₁ (Pi.single j 1)).1,
    fun j => (A.g₁ _).2, fun i => (A.proj₀ _).trans (ofColumns_single _ i), fun j => ?_,
    fun i => ?_⟩⟩
  · exact congrArg Subtype.val ((A.proj₁ _).trans (ofColumns_single _ j))
  · refine (congrArg Subtype.val (A.comm' (Pi.single i 1))).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine congrArg (mapCochain₁ T.f) ((a'.coe_approx_ψ₁ ha'.cocycle ha'.comm _).trans ?_)
      rw [mulVec_single_one]
      rfl
    · rw [mulVec_single_one, combination₁_eq]
      exact LinearMap.congr_fun (ext_single (f := (cocycles T.X₂ V).subtype.comp A.g₁)
        (g := ofColumns fun j => (A.g₁ (Pi.single j 1)).1) fun j => by
          rw [ofColumns_single]; rfl) _

end AlgebraicGeometry.DetCohomology
