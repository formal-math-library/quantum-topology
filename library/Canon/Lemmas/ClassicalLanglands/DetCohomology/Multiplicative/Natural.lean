import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Product

/-!
# Naturality of the product of sections

Products of sections of determinants are natural in isomorphisms of sequences and commute with
base change: it is enough to compare them at one extension of resolutions near each point.

## Main statements

* `AlgebraicGeometry.DetCohomology.isProductSection_of_locally`.
* `AlgebraicGeometry.DetCohomology.IsProductSection.map`.
* `AlgebraicGeometry.DetCohomology.IsProductSection.baseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E E' : (Total f S).Modules}
  {T T' : ShortComplex (Total f S).Modules}

section Local

variable {hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g)}
  {U : S.left.Opens} {ω' : sections T.X₁ U} {ω'' : sections T.X₃ U} {ω : sections T.X₂ U}

/-- A section is the product of two others if near each point it has the prescribed value at
some extension of resolutions. -/
theorem isProductSection_of_locally
    (h : ∀ (O : S.left.Opens), O ≤ U → ∀ x ∈ O, ∃ (W : S.left.affineOpens) (hW : W.1 ≤ U),
      x ∈ W.1 ∧ W.1 ≤ O ∧ ∃ (a' : Resolution T.X₁ W) (a'' : Resolution T.X₃ W)
        (A : FrameExtension T a'.toFrame a''.toFrame), ω.1 ⟨W, hW⟩ (A.resolution hT) =
          extensionSign a'.toFrame a''.toFrame * (ω'.1 ⟨W, hW⟩ a' * ω''.1 ⟨W, hW⟩ a'')) :
    IsProductSection hT ω' ω'' ω := by
  intro V hV a' a'' A
  choose W hWU hxW hWV b' b'' B hB using fun x : V.1 => h V.1 hV x.1 x.2
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨S.left.presheaf, S.left.IsSheaf⟩ (fun x => (W x).1) V.1
    (fun x => homOfLE (hWV x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) _ _ fun x => ?_
  show resFun (hWV x) _ = resFun (hWV x) _
  rw [ω.2.1 V (W x) hV (hWV x), A.resolution_restrict hT (hWV x), map_mul, map_mul,
    resFun_extensionSign, ω'.2.1 V (W x) hV (hWV x), ω''.2.1 V (W x) hV (hWV x),
    sections_apply ω (hWU x) ((B x).resolution hT) _, hB]
  refine (productValue_eq hT ω' ω'' (hWU x) (a' := b' x) (a'' := b'' x)
    (b' := a'.restrict (hWV x)) (b'' := a''.restrict (hWV x)) (B x) (A.restrict (hWV x)) _).trans ?_
  show transition _ _ * _ = _
  rw [transition_self, one_mul]
  rfl

end Local

section Map

/-- The images of cochains of degree `0` under two maps in turn. -/
theorem mapCochain₀_comp {E'' : (Total f S).Modules} (φ : E ⟶ E') (ψ : E' ⟶ E'')
    {V : S.left.Opens} (c : Cochain₀ E V) :
    mapCochain₀ ψ (mapCochain₀ φ c) = mapCochain₀ (φ ≫ ψ) c :=
  funext fun _ => rfl

/-- The images of cochains of degree `1` under two maps in turn. -/
theorem mapCochain₁_comp {E'' : (Total f S).Modules} (φ : E ⟶ E') (ψ : E' ⟶ E'')
    {V : S.left.Opens} (c : Cochain₁ E V) :
    mapCochain₁ ψ (mapCochain₁ φ c) = mapCochain₁ (φ ≫ ψ) c :=
  funext₂ fun _ _ => rfl

/-- The image of a sum of cochains of degree `1`. -/
theorem mapCochain₁_add (φ : E ⟶ E') {V : S.left.Opens} (c c' : Cochain₁ E V) :
    mapCochain₁ φ (c + c') = mapCochain₁ φ c + mapCochain₁ φ c' :=
  funext₂ fun _ _ => map_add _ _ _

/-- The image of an extension under a map of sequences. -/
def FrameExtension.map {V : S.left.Opens} {a' : Frame T.X₁ V} {a'' : Frame T.X₃ V}
    (A : FrameExtension T a' a'') (φ : T ⟶ T') :
    FrameExtension T' (a'.map φ.τ₁) (a''.map φ.τ₃) where
  e := A.e
  gen₀ i := mapCochain₀ φ.τ₂ (A.gen₀ i)
  gen₁ j := mapCochain₁ φ.τ₂ (A.gen₁ j)
  cocycle j := (A.cocycle j).map φ.τ₂
  map₀ i := by
    rw [mapCochain₀_comp, φ.comm₂₃, ← mapCochain₀_comp]
    exact congrArg (mapCochain₀ φ.τ₃) (A.map₀ i)
  map₁ j := by
    rw [mapCochain₁_comp, φ.comm₂₃, ← mapCochain₁_comp]
    exact congrArg (mapCochain₁ φ.τ₃) (A.map₁ j)
  comm i := by
    rw [← mapCochain₁_differential, A.comm i, mapCochain₁_add, mapCochain₁_combination₁ φ.τ₂,
      mapCochain₁_comp, ← φ.comm₁₂, ← mapCochain₁_comp, mapCochain₁_combination₁ φ.τ₁]
    rfl

/-- The frame of the image is the image of the frame. -/
theorem FrameExtension.frame_map {V : S.left.Opens} {a' : Frame T.X₁ V} {a'' : Frame T.X₃ V}
    (A : FrameExtension T a' a'') (φ : T ⟶ T') : (A.map φ).frame = A.frame.map φ.τ₂ := by
  refine Frame.ext rfl rfl HEq.rfl (heq_of_eq (funext fun i => ?_))
    (heq_of_eq (funext fun j => ?_))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [frame, map, Frame.map]
      erw [Fin.append_left, Fin.append_left]
      rw [mapCochain₀_comp, mapCochain₀_comp, φ.comm₁₂]
    · simp only [frame, map, Frame.map]
      erw [Fin.append_right, Fin.append_right]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [frame, map, Frame.map]
      erw [Fin.append_left, Fin.append_left]
      rw [mapCochain₁_comp, mapCochain₁_comp, φ.comm₁₂]
    · simp only [frame, map, Frame.map]
      erw [Fin.append_right, Fin.append_right]

variable {hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g)}
  (hT' : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T'.f) (cechMap V.1 T'.g))
  {U : S.left.Opens} {ω' : sections T.X₁ U} {ω'' : sections T.X₃ U} {ω : sections T.X₂ U}

/-- An isomorphism of sequences maps products to products. -/
theorem IsProductSection.map (h : IsProductSection hT ω' ω'' ω) (e : T ≅ T') :
    IsProductSection hT' (mapSections (ShortComplex.π₁.mapIso e) U ω')
      (mapSections (ShortComplex.π₃.mapIso e) U ω'')
      (mapSections (ShortComplex.π₂.mapIso e) U ω) := by
  intro V hV a' a'' A
  have key : (A.resolution hT').map (ShortComplex.π₂.mapIso e).symm =
      FrameExtension.resolution hT (a' := a'.map (ShortComplex.π₁.mapIso e).symm)
        (a'' := a''.map (ShortComplex.π₃.mapIso e).symm) (A.map e.inv) := by
    have e' := A.frame_map e.inv
    simp only [Frame.ext_iff] at e'
    exact Resolution.ext rfl rfl e'.2.2.1.symm e'.2.2.2.1.symm e'.2.2.2.2.symm
  exact ((congrArg (ω.1 ⟨V, hV⟩) key).trans (h V hV (a'.map (ShortComplex.π₁.mapIso e).symm)
    (a''.map (ShortComplex.π₃.mapIso e).symm) (A.map e.inv))).trans rfl

end Map

section BaseChange

variable (φ : S' ⟶ S)

/-- `η` is the pullback of the section `ω`: where a resolution pulled back maps to one of the
pullback by a map of determinant `δ`, its value is `δ` times the pulled back value. -/
def IsPullbackSection {U : S.left.Opens} (ω : sections E U)
    (η : sections ((Scheme.Modules.pullback (totalMap f φ)).obj E) (φ.left ⁻¹ᵁ U)) : Prop :=
  ∀ (V : S.left.affineOpens) (hV : V.1 ≤ U) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V') (δ : Γ(S'.left, V'.1)),
    IsTransition (a.toFrame.pullback φ h) b.toFrame δ →
      η.1 ⟨V', h.trans fun _ hx => hV hx⟩ b =
        δ * φ.left.appLE V.1 V'.1 h (ω.1 ⟨V, hV⟩ a)

/-- A pulled back section at a pulled back resolution. -/
theorem IsPullbackSection.apply {U : S.left.Opens} {ω : sections E U}
    {η : sections ((Scheme.Modules.pullback (totalMap f φ)).obj E) (φ.left ⁻¹ᵁ U)}
    (hη : IsPullbackSection φ ω η) {V : S.left.affineOpens} (hV : V.1 ≤ U)
    {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V')
    (hb : b.toFrame = a.toFrame.pullback φ h) :
    η.1 ⟨V', h.trans fun _ hx => hV hx⟩ b = φ.left.appLE V.1 V'.1 h (ω.1 ⟨V, hV⟩ a) := by
  refine ((eq_transition_mul b.isQuasiIso_self b.isQuasiIso_self fun δ hd =>
    hη V hV V' h a b δ ?_).trans ?_)
  · rwa [← hb]
  · rw [transition_self, one_mul]

/-- Pullbacks of frames restrict to pullbacks. -/
theorem Frame.pullback_restrict {V : S.left.Opens} {V' W' : S'.left.Opens} (a : Frame E V)
    (h : V' ≤ φ.left ⁻¹ᵁ V) (hW : W' ≤ V') :
    (a.pullback φ h).restrict hW = a.pullback φ (hW.trans h) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun i j => ?_))
    (heq_of_eq (funext fun i => funext fun U => resSec_resSec _ _ _ _))
    (heq_of_eq (funext fun j => funext₂ fun U U' => resSec_resSec _ _ _ _))
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map φ.left h (homOfLE hW).op) (a.d i j)

/-- The pullback of a resolution, given that pullbacks of resolutions are quasi-isomorphic. -/
def Resolution.pullback {V : S.left.affineOpens} (a : Resolution E V)
    (hp : ∀ (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1),
      (a.toFrame.pullback φ h).IsQuasiIso) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V' where
  toFrame := a.toFrame.pullback φ h
  isQuasiIso W hW := Frame.pullback_restrict φ a.toFrame h hW ▸ hp W (hW.trans h)

variable [(Scheme.Modules.pullback (totalMap f φ)).PreservesZeroMorphisms]
  {hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g)}
  (hT' : ∀ V : S'.left.affineOpens,
    IsShortExact (cechMap V.1 (T.map (Scheme.Modules.pullback (totalMap f φ))).f)
      (cechMap V.1 (T.map (Scheme.Modules.pullback (totalMap f φ))).g))
  {U : S.left.Opens} {ω' : sections T.X₁ U} {ω'' : sections T.X₃ U} {ω : sections T.X₂ U}
  {η' : sections ((Scheme.Modules.pullback (totalMap f φ)).obj T.X₁) (φ.left ⁻¹ᵁ U)}
  {η'' : sections ((Scheme.Modules.pullback (totalMap f φ)).obj T.X₃) (φ.left ⁻¹ᵁ U)}
  {η : sections ((Scheme.Modules.pullback (totalMap f φ)).obj T.X₂) (φ.left ⁻¹ᵁ U)}

/-- Base change maps products to products. -/
theorem IsProductSection.baseChange (hω : IsProductSection hT ω' ω'' ω)
    (h' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₁ V))
    (h'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₃ V))
    (hp' : ∀ (V : S.left.affineOpens) (a : Resolution T.X₁ V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
    (hp'' : ∀ (V : S.left.affineOpens) (a : Resolution T.X₃ V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
    (hη' : IsPullbackSection φ ω' η') (hη'' : IsPullbackSection φ ω'' η'')
    (hη : IsPullbackSection φ ω η) :
    IsProductSection (T := T.map (Scheme.Modules.pullback (totalMap f φ))) hT' η' η'' η := by
  refine isProductSection_of_locally fun O hO x hx => ?_
  obtain ⟨V, hxV, hVU, a', a'', ⟨A⟩⟩ :=
    exists_frameExtension_nhds hT h' h'' U (show φ.left x ∈ U from hO hx)
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
    (show x ∈ O ⊓ φ.left ⁻¹ᵁ V.1 from ⟨hx, hxV⟩)
  let W' : S'.left.affineOpens := ⟨W, hW⟩
  have hV : W'.1 ≤ φ.left ⁻¹ᵁ V.1 := hle.trans inf_le_right
  refine ⟨W', (hle.trans inf_le_left).trans hO, hxW, hle.trans inf_le_left,
    a'.pullback φ (hp' V a') W' hV, a''.pullback φ (hp'' V a'') W' hV, A.pullback φ hV, ?_⟩
  refine (IsPullbackSection.apply φ hη hVU hV (A.resolution hT) _ (A.frame_pullback φ hV)).trans ?_
  rw [hω V hVU a' a'' A, map_mul, map_mul, ← IsPullbackSection.apply φ hη' hVU hV a'
      (a'.pullback φ (hp' V a') W' hV) rfl, ← IsPullbackSection.apply φ hη'' hVU hV a''
      (a''.pullback φ (hp'' V a'') W' hV) rfl]
  refine congrArg (· * _) ?_
  simp [extensionSign, TwoTerm.Hom.extSign]
  rfl

end BaseChange

end AlgebraicGeometry.DetCohomology
