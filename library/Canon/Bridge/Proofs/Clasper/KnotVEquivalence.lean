/-
Clasper links of one circle in the 3-sphere as knot types, and their `V_k`-equivalence.
-/
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Clasper.Vassiliev
import Canon.Knot.Sphere
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.FigureEight
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.VassilievBridge
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.VassilievFiltration
import Canon.Lemmas.Knot.VassilievSphere
import Canon.Manifold.Orientation.Sphere

/-!
# Knots of the 3-sphere without arcs and their knot types

A link of one circle and no arcs in the 3-sphere has a knot type: that of a knot of `ℝ³` to whose
image it is isotopic. This is a bijection from the equivalence classes to the knot types, and
`V_k`-equivalence, defined by the Vassiliev–Goussarov filtration, becomes `k`-equivalence of knot
types, defined by invariants.

## Main results

* `Clasper.IsPositiveFrame.map_of_preservesAt`: positive frames go to positive frames.
* `Clasper.Link.sphereKnotType_eq_iff`: equal knot types are equivalent links.
* `Clasper.Link.vEquivalent_iff_isNEquivalent`: `V_k`-equivalence in the 3-sphere is
  `k`-equivalence of knot types.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Metric Set

namespace Clasper

/-- A map that preserves orientation at a point carries a positive frame there to a positive
frame. -/
theorem IsPositiveFrame.map_of_preservesAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'} {p : M}
    {v : Fin 3 → E} (h : IsPositiveFrame o p v) (hf : o.PreservesAt o' f p) :
    IsPositiveFrame o' (f p) fun i => mfderiv I I' f p (v i : E) := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  obtain ⟨A, hA, hAo⟩ := hf
  have h3' : finrank ℝ E' = 3 := A.finrank_eq.symm.trans h3
  refine ⟨h3', (b.map A).reindex (finCongr A.finrank_eq), fun i => ?_, ?_⟩
  · rw [Basis.reindex_apply, Basis.map_apply, hA, hb]
    rfl
  · rw [Basis.orientation_reindex, Basis.orientation_map, hbo]
    exact hAo

namespace Link

variable {P : Fin 0 × Bool → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Links without arcs of the 3-sphere whose closed links are isotopic are equivalent: isotopy
extends. -/
theorem equivalent_of_isotopicB_sphere {c : ℕ}
    {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P c}
    (h : γ.toLink.IsotopicB γ'.toLink) : γ.Equivalent γ' := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_diffeomorph_family_sphere
  exact ⟨ψ, hψ, h0, fun _ e => e.1.elim0, fun i => i.elim0,
    fun j => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s => (h1 j s).symm⟩⟩

/-- Equivalence of links without arcs of the 3-sphere is isotopy of their closed links. -/
theorem equivalent_iff_isotopicB_sphere {c : ℕ}
    {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P c} :
    γ.Equivalent γ' ↔ γ.toLink.IsotopicB γ'.toLink :=
  ⟨Equivalent.isotopic_toLink, equivalent_of_isotopicB_sphere⟩

/-- The type of a knot of the 3-sphere: the type of a knot of space to whose image it is
isotopic. -/
def sphereKnotType (γ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    Canon.KnotType :=
  (Knot.Link.exists_isotopic_toSphere γ.toLink).choose.toPeriodOneKnot.type

/-- The type of a knot of the 3-sphere is that of every knot of space representing it. -/
theorem sphereKnotType_eq {γ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : γ.toLink.IsotopicB L.toSphere) : γ.sphereKnotType = L.toPeriodOneKnot.type :=
  Knot.Link.type_toPeriodOneKnot_eq_iff.2 (Knot.Link.isotopic_of_isotopic_toSphere_both
    (Knot.Link.exists_isotopic_toSphere γ.toLink).choose_spec h)

/-- The type of the image of a knot of space. -/
theorem sphereKnotType_ofLink (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (ofLink (P := P) L.toSphere).sphereKnotType = L.toPeriodOneKnot.type :=
  sphereKnotType_eq (Knot.Link.IsotopicB.refl _)

/-- Two knots of the 3-sphere have one type exactly when they are equivalent. -/
theorem sphereKnotType_eq_iff
    {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1} :
    γ.sphereKnotType = γ'.sphereKnotType ↔ γ.Equivalent γ' := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere γ.toLink
  obtain ⟨L', hL'⟩ := Knot.Link.exists_isotopic_toSphere γ'.toLink
  rw [sphereKnotType_eq hL, sphereKnotType_eq hL', equivalent_iff_isotopicB_sphere,
    Knot.Link.type_toPeriodOneKnot_eq_iff, ← Knot.Link.isotopic_toSphere_iff]
  exact ⟨fun e => hL.trans (e.trans hL'.symm), fun e => hL.symm.trans (e.trans hL')⟩

/-- Every knot type is the type of a knot of the 3-sphere. -/
theorem exists_sphereKnotType_eq (κ : Canon.KnotType) :
    ∃ γ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1, γ.sphereKnotType = κ := by
  obtain ⟨K, rfl⟩ := Quotient.exists_rep κ
  obtain ⟨L, hL⟩ := Knot.Link.exists_toPeriodOneKnot_type_eq K
  exact ⟨ofLink L.toSphere, (sphereKnotType_ofLink L).trans hL⟩

/-- The image of a positive unfolding of a singular knot of space is an unfolding in the
3-sphere with its standard orientation. -/
theorem isUnfolding_stereoInv {c k : ℕ}
    {K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c k}
    {F : (Fin k → ℝ) → Fin c → ℝ → (EuclideanSpace ℝ (Fin 3))} (hF : K.IsUnfolding F)
    (hpos : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → 0 < Knot.tripleProduct
      (Knot.velocity (𝓡 3) (F u (K.branch l true).1) (K.branch l true).2)
      (Knot.velocity (𝓡 3) (F u (K.branch l false).1) (K.branch l false).2)
      (Knot.velocity (𝓡 3) (fun s => F (Function.update u l s) (K.branch l true).1
          (K.branch l true).2) 0 -
        Knot.velocity (𝓡 3) (fun s => F (Function.update u l s) (K.branch l false).1
          (K.branch l false).2) 0)) :
    vassilievFiltration.IsUnfolding (a := 0) (Manifold.sphereOrientation 3)
      (closedFamily fun u i t => Knot.stereoInv (F u i t))
      (fun l => Sum.inr (K.branch l true)) (fun l => Sum.inr (K.branch l false)) := by
  have hF' := hF.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv x := fun x =>
    Knot.contMDiff_stereoInv.mdifferentiable (by simp) x
  refine ⟨fun i => i.elim0, hF'.1, fun u => ⟨velocity_closedFamily_ne_zero hF' u,
    isProper_of_boundaryless _, fun i => i.elim0, closedFamily_eq_iff hF' u,
    fun l hl => ?_⟩⟩
  refine isPositiveFrame_closedFamily
    (K := K.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective) (fun w j hw => ?_) u l hl
  set x := F w (K.branch j true).1 (K.branch j true).2
  have hx : F w (K.branch j false).1 (K.branch j false).2 = x :=
    (hF.eq_iff w _ _).2 (Or.inr ⟨j, false, hw, Knot.SameParam.refl _, Knot.SameParam.refl _⟩)
  have hu0 : Function.update w j 0 = w := by rw [← hw, Function.update_eq_self]
  have hs : ∀ b, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => F (Function.update w j s) (K.branch j b).1 (K.branch j b).2) 0 := fun b =>
    ((hF.contMDiff_uncurry (K.branch j b).1).comp
      ((Vassiliev.contDiff_update w j).contMDiff.prodMk contMDiff_const)).mdifferentiable
      (by simp) 0
  have h := ((isPositiveFrame_euclidean_iff_tripleProduct x _ _ _).2
    (hpos w j hw)).map_of_preservesAt (Knot.preserves_stereoInv x)
  refine Eq.subst
    (motive := fun v => IsPositiveFrame (Manifold.sphereOrientation 3) (Knot.stereoInv x) v)
    (funext fun i => ?_) h
  fin_cases i
  · exact (Knot.velocity_comp_left rfl (hd _)
      ((hF.contMDiff w _).mdifferentiable (by simp) _)).symm
  · exact (Knot.velocity_comp_left hx (hd _)
      ((hF.contMDiff w _).mdifferentiable (by simp) _)).symm
  · refine (map_sub (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv x) _ _).trans ?_
    exact congrArg₂ (· - ·)
      (Knot.velocity_comp_left (x := x) (by rw [hu0]) (hd _) (hs true)).symm
      (Knot.velocity_comp_left (x := x) (by rw [hu0, hx]) (hd _) (hs false)).symm

/-- The singular knot in the centre of the image of an unfolding of space is homotopic to every
knot of the 3-sphere. -/
theorem curveHomotopic_stereoInv {k : ℕ}
    {K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {F : (Fin k → ℝ) → Fin 1 → ℝ → (EuclideanSpace ℝ (Fin 3))} (hF : K.IsUnfolding F)
    (γ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    CurveHomotopic (closedFamily (fun u i t => Knot.stereoInv (F u i t)) 0) γ.curves := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere γ.toLink
  have hiso : (ofLink (P := P) L.toSphere).Equivalent γ :=
    equivalent_of_isotopicB_sphere hL.symm
  refine CurveHomotopic.trans ?_ hiso.curveHomotopic
  let h : ℝ → CurveParam 0 1 → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun s =>
    Sum.elim (fun p => p.1.elim0)
    fun p => Knot.stereoInv ((1 - s) • F 0 p.1 p.2 + s • L p.1 p.2)
  refine ⟨h, ?_, ?_, ?_, fun s i => i.elim0, fun s x y hxy => ?_⟩
  · refine continuous_prod_curveParam (f := fun p : ℝ × CurveParam 0 1 => h p.1 p.2)
      (fun i => i.elim0) fun j => ?_
    exact Knot.contMDiff_stereoInv.continuous.comp
      (((continuous_const.sub continuous_fst).smul
          ((hF.contMDiff 0 j).continuous.comp continuous_snd)).add
        (continuous_fst.smul ((L.contMDiff j).continuous.comp continuous_snd)))
  · funext x
    rcases x with p | p
    · exact p.1.elim0
    · simp [h, closedFamily]
  · funext x
    rcases x with p | p
    · exact p.1.elim0
    · simp [h, Knot.Link.toSphere_apply]
  · rcases x with p | p
    · exact p.1.elim0
    rcases y with q | q
    · exact q.1.elim0
    rw [sameParam_inr_inr] at hxy
    show Knot.stereoInv _ = Knot.stereoInv _
    rw [(hF.eq_iff 0 p q).2 (Or.inl hxy), (L.apply_eq_iff_sameParam p q).2 hxy]

/-- The classes modulo the term `J_{k+1}(γ)` form an invariant of order at most `k` of knots of
space. -/
theorem isVassilievOfOrderLE_class (γ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1)
    (k : ℕ) :
    Knot.Link.IsVassilievOfOrderLE k fun L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
      (QuotientAddGroup.mk
          (FreeAbelianGroup.of (Quot.mk Equivalent (ofLink (P := P) L.toSphere))) :
        _ ⧸ vassilievFiltration (Manifold.sphereOrientation 3) γ (k + 1)) := by
  set J := vassilievFiltration (Manifold.sphereOrientation 3) γ (k + 1)
  set u : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → _ ⧸ J := fun L => QuotientAddGroup.mk
    (FreeAbelianGroup.of (Quot.mk Equivalent (ofLink (P := P) L.toSphere))) with hu
  have hiso : ∀ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB L' → u L = u L' :=
      fun L L' h => by
    simp only [hu]
    rw [Quot.sound (equivalent_of_isotopicB_sphere (γ := ofLink (P := P) L.toSphere)
      (γ' := ofLink (P := P) L'.toSphere) (Knot.Link.isotopic_toSphere_iff.2 h))]
  set φ : (Quot (Knot.Link.IsotopicB (I := 𝓡 3) (M := (EuclideanSpace ℝ (Fin 3))) (n := 1)) →₀ ℤ)
      →ₗ[ℤ] _ ⧸ J :=
    Finsupp.lift _ ℤ _ (Quot.lift u hiso)
  have hφ : ∀ L, φ (Finsupp.single (Quot.mk _ L) 1) = u L := fun L => by
    simp [φ, Finsupp.lift_apply]
  have hmain : Knot.vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1) ≤
      LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨K, T, hT, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
    simp only [map_zsmul, hφ]
    refine hT.sum_eq_zero_of_forall_pos u fun F T hF hpos hTF => ?_
    simp only [hu, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum]
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
      ⟨_, _, _, fun ε => ofLink (T ε).toSphere, isUnfolding_stereoInv hF hpos,
        curveHomotopic_stereoInv hF γ, fun ε => ?_, ?_⟩)
    · funext x
      rcases x with p | p
      · exact p.1.elim0
      · exact congrArg Knot.stereoInv (hTF ε p.1 p.2)
    · simp only [prod_sign_eq_neg_one_pow]
  have h := (Knot.vassilievFiltration_succ_le_ker_iff k φ).1 hmain
  simpa only [hφ] using h

/-- An invariant of order at most `k` of knot types takes one value on `V_k`-equivalent knots of
the 3-sphere. -/
theorem VEquivalent.apply_sphereKnotType_eq {k : ℕ}
    {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1}
    (h : γ.VEquivalent (Manifold.sphereOrientation 3) k γ') {A : Type*} [AddCommGroup A]
    {v : Canon.KnotType → A} (hv : Canon.IsVassiliev (k : ℤ) v) :
    v γ.sphereKnotType = v γ'.sphereKnotType := by
  set φ : Quot (Equivalent (I := 𝓡 3) (M := (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (P := P)
      (c := 1)) → A :=
    Quot.lift (fun δ => v δ.sphereKnotType) fun δ δ' e => congrArg v (sphereKnotType_eq_iff.2 e)
  have hw : Knot.Link.IsVassilievOfOrderLE k
      fun L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
        v (ofLink (P := P) L).sphereKnotType := by
    refine Knot.Link.isVassilievOfOrderLE_of_comp_toSphere (fun L L' e => congrArg v
      (sphereKnotType_eq_iff.2 (equivalent_of_isotopicB_sphere
        (γ := ofLink (P := P) L) (γ' := ofLink (P := P) L') e))) ?_
    simp only [sphereKnotType_ofLink]
    exact (Knot.Link.isVassilievOfOrderLE_iff_isVassiliev k v).2 hv
  have hle : vassilievFiltration (Manifold.sphereOrientation 3) γ (k + 1) ≤
      (FreeAbelianGroup.lift φ).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, hF, -, hR, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [map_zsmul, FreeAbelianGroup.lift_apply_of]
    have h0 := sum_sign_smul_eq_zero_of_isVassilievOfOrderLE (Nat.lt_succ_self k) hF.2.1
      (fun u => (hF.2.2 u).1) (fun u => (hF.2.2 u).2.2.2.1)
      (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) (hF.2.2 0).2.1.2.2 hR hw
    refine Eq.trans (Finset.sum_congr rfl fun ε _ => ?_) h0
    congr 1
  have h0 := hle h
  rwa [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
    FreeAbelianGroup.lift_apply_of, sub_eq_zero] at h0

/-- Knots of the 3-sphere are `V_k`-equivalent exactly when their types are `k`-equivalent. -/
theorem vEquivalent_iff_isNEquivalent {k : ℕ}
    {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1} {K K' : Canon.Knot}
    (hK : γ.sphereKnotType = K.type) (hK' : γ'.sphereKnotType = K'.type) :
    γ.VEquivalent (Manifold.sphereOrientation 3) k γ' ↔ Canon.IsNEquivalent k K K' := by
  constructor
  · intro h A _ v hv
    rw [← hK, ← hK']
    exact h.apply_sphereKnotType_eq hv
  · intro h
    obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere γ.toLink
    obtain ⟨L', hL'⟩ := Knot.Link.exists_isotopic_toSphere γ'.toLink
    have hN : Canon.IsNEquivalent k L.toPeriodOneKnot L'.toPeriodOneKnot := by
      intro A _ v hv
      rw [← sphereKnotType_eq hL, ← sphereKnotType_eq hL', hK, hK']
      exact h A v hv
    have h1 := Knot.Link.forall_isVassilievOfOrderLE_eq_iff_isNEquivalent.{0}.2 hN _ _
      (isVassilievOfOrderLE_class γ k)
    rw [Quot.sound (equivalent_of_isotopicB_sphere (γ := ofLink (P := P) L.toSphere) (γ' := γ)
        hL.symm),
      Quot.sound (equivalent_of_isotopicB_sphere (γ := ofLink (P := P) L'.toSphere) (γ' := γ')
        hL'.symm)] at h1
    exact QuotientAddGroup.eq_iff_sub_mem.1 h1

end Link

end Clasper
