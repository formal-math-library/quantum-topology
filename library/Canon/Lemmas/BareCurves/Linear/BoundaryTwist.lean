/-
Twists of rotations near boundary points exist.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryZero
import Canon.Lemmas.BareCurves.Linear.PointTwist

/-!
# Twists near a boundary point

Near each boundary point of a curve, at which a rotation of the normal planes is not a complex
structure on all of them, there are data for its twist at an interior point.

## Main result

* `BareCurves.exists_pointTwist`.
-/

open Manifold Set SkeinCount Topology Module
open scoped ContDiff ComplexConjugate ComplexOrder

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- Coefficients of normal vectors in a field on which the rotation is a multiple of `J`. -/
private theorem exists_coeff (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {s : ℝ}
    (hs : s * s = 1) {e : S → E} (he : IsSmoothAlong u e)
    (heI : ∀ p, I p (e p) = s • structureAt J (u p) (e p)) {q : S} (hq : e q ≠ 0) :
    ∃ c : S → E →L[ℝ] ℂ, (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => c p (w p)) ∧
      (∀ p v, c p (I p v) = s * (Complex.I * c p v)) ∧
      (∀ p v, I p v = -(s • structureAt J (u p) v) → c p v = 0) ∧
      ∀ᶠ p in 𝓝 q, ∀ z : ℂ, c p (z.re • e p + z.im • structureAt J (u p) (e p)) = z := by
  obtain ⟨n, a, b, ha, hb, hab, hba, -⟩ := exists_isSummand hu (isSubbundle_normal hu hI).1
  have hJ (p) := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
  -- the part of a vector on which the rotation is `s` times `J`
  let P (p : S) : E →L[ℝ] E := -(1 / 2 : ℝ) • ((I p).comp (I p) +
    s • (structureAt J (u p)).comp (I p))
  have hP (p v) : P p v = -(1 / 2 : ℝ) • (I p (I p v) + s • structureAt J (u p) (I p v)) := rfl
  have hPI (p v) : P p (I p v) = s • structureAt J (u p) (P p v) := by
    rw [hP, hP, (hI.2 p v).2.1, map_smul, map_add, map_smul, hJ]
    linear_combination (norm := module) (-(1 / 2) * hs) • I p v
  have hP0 (p v) (hv : I p v = -(s • structureAt J (u p) v)) : P p v = 0 := by
    rw [hP, hv, map_neg, map_neg, map_smul, map_smul, hJ, (hI.2 p _).2.2, hv]
    simp only [map_neg, map_smul, hJ]
    module
  have hPe (p) : P p (e p) = e p := by
    rw [hP, heI, map_smul, map_smul, (hI.2 p _).2.2, heI, map_smul, hJ]
    linear_combination (norm := module) (1 * hs) • e p
  have hPs (w) (hw : IsSmoothAlong u w) : IsSmoothAlong u fun p => P p (w p) :=
    contMDiff_field_smul (-(1 / 2)) (contMDiff_field_add (hI.1 _ (hI.1 _ hw))
      (contMDiff_field_smul s (isSmoothAlong_structureAt hu (hI.1 _ hw))))
  -- the field in the trivial bundle
  let x (p : S) : Fin n → ℂ := a p (e p)
  have hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ x := ha _ he
  have hxe (p) : b p (x p) = e p := by
    rw [(hab p _).1, neg_apply, ContinuousLinearMap.comp_apply, heI, map_smul, (hI.2 p _).2.2, heI,
      map_smul, hJ]
    linear_combination (norm := module) (1 * hs) • e p
  have hxq : x q ≠ 0 := fun h => hq (by rw [← hxe, h, map_zero])
  obtain ⟨χ, hχs, hχ, hχ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) (isClosed_singleton (x := q))
    (isOpen_ne.preimage hx.continuous : IsOpen (x ⁻¹' {0}ᶜ)) (singleton_subset_iff.2 hxq)
  have hN (p) (hp : p ∈ tsupport χ) : ∑ j, conj (x p j) * x p j ≠ 0 := fun h =>
    hχ hp (dotProduct_star_self_eq_zero.1 h)
  let c (p : S) : E →L[ℝ] ℂ := χ p • ((∑ j, conj (x p j) * x p j)⁻¹ • (∑ j, conj (x p j) •
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℝ] ℂ)).comp ((a p).comp (P p)))
  have hc (p v) : c p v =
      χ p • ((∑ j, conj (x p j) * x p j)⁻¹ * ∑ j, conj (x p j) * a p (P p v) j) := by
    simp [c]
  refine ⟨c, fun w hw p => ?_, fun p v => ?_, fun p v hv => ?_, ?_⟩
  · simp only [hc]
    refine contMDiffAt_smul_of_tsupport (hχs p) fun hp => ?_
    have hB {y : S → Fin n → ℂ} (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ y) :
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => ∑ j, conj (x p j) * y p j) p :=
      contMDiffAt_finsetSum fun j _ => contMDiffAt_complex_mul
        (Complex.conjCLE.contDiff.contMDiff.comp (contMDiff_pi_space.1 hx j) p)
          (contMDiff_pi_space.1 hy j p)
    exact contMDiffAt_complex_mul (contMDiffAt_complex_inv (hB hx) (hN p hp)) (hB (ha _ (hPs w hw)))
  · have h1 : ∑ j, conj (x p j) * a p (P p (I p v)) j =
        s * (Complex.I * ∑ j, conj (x p j) * a p (P p v) j) := by
      rw [hPI, map_smul, (hab p _).2.2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [hc, hc, h1, Complex.real_smul, Complex.real_smul]
    ring
  · rw [hc, hP0 p v hv]
    simp
  · rw [nhdsSet_singleton] at hχ1
    filter_upwards [hχ1] with p hp z
    have h1 : a p (P p (z.re • e p + z.im • structureAt J (u p) (e p))) = z • x p := by
      have h2 : P p (structureAt J (u p) (e p)) = structureAt J (u p) (e p) := by
        rw [hP, (hI.2 p _).2.2, (hI.2 p _).2.2, heI, map_smul, (hI.2 p _).2.2, heI, map_smul, hJ]
        linear_combination (norm := module) (1 * hs) • structureAt J (u p) (e p)
      rw [map_add, map_smul, map_smul, hPe, h2, map_add, map_smul, map_smul, (hab p _).2.2]
      conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      rfl
    have h2 := hN p (subset_tsupport χ (by simp [hp]))
    rw [hc, hp, one_smul, h1]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum]
    rw [inv_mul_cancel₀ h2, mul_one]

/-- **Coefficients of normal vectors** in two fields on which the rotation is `J` and `-J`. -/
private theorem exists_coeffs (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {e : Fin 2 → S → E} (he : ∀ k, IsSmoothAlong u (e k))
    (heI : ∀ p, I p (e 0 p) = structureAt J (u p) (e 0 p) ∧
      I p (e 1 p) = -structureAt J (u p) (e 1 p)) {q : S} (hq : ∀ k, e k q ≠ 0) :
    ∃ c : S → E →L[ℝ] (Fin 2 → ℂ),
      (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => c p (w p)) ∧
      (∀ p v, c p (I p v) = ![Complex.I * c p v 0, -(Complex.I * c p v 1)]) ∧
      ∀ᶠ p in 𝓝 q, (∀ z, c p (pairMap J u e p z) = z) ∧
        ∀ v, pairMap J u e p (c p v) = -I p (I p v) := by
  have hJ (p) := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
  obtain ⟨c₀, hs₀, hI₀, h₀, hz₀⟩ := exists_coeff hu hI (mul_one 1) (he 0)
    (fun p => by rw [one_smul, (heI p).1]) (hq 0)
  obtain ⟨c₁, hs₁, hI₁, h₁, hz₁⟩ := exists_coeff hu hI (s := -1) (by norm_num) (he 1)
    (fun p => by rw [neg_one_smul, (heI p).2]) (hq 1)
  let c (p : S) : E →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![c₀ p, c₁ p]
  have hcI (p v) : c p (I p v) = ![Complex.I * c p v 0, -(Complex.I * c p v 1)] := by
    funext k
    fin_cases k
    · exact (hI₀ p v).trans (by simp [c])
    · exact (hI₁ p v).trans (by simp [c])
  refine ⟨c, fun w hw => contMDiff_pi_space.2 fun k => ?_, hcI, ?_⟩
  · fin_cases k
    exacts [hs₀ w hw, hs₁ w hw]
  filter_upwards [hz₀, hz₁] with p h2 h3
  have h4 (z) : c p (pairMap J u e p z) = z := by
    rw [pairMap_apply]
    funext k
    fin_cases k
    · refine (map_add (c₀ p) _ _).trans ?_
      rw [h2, h₀ p (_ + _) (by
        simp only [map_add, map_smul, (hI.2 p _).2.2, (heI p).2, map_neg, hJ]
        module), add_zero]
      rfl
    · refine (map_add (c₁ p) _ _).trans ?_
      rw [h3, h₁ p (_ + _) (by
        simp only [map_add, map_smul, (hI.2 p _).2.2, (heI p).1, hJ]
        module), zero_add]
      rfl
  refine ⟨h4, fun v => ?_⟩
  have h5 : LinearMap.range (pairMap J u e p).toLinearMap =
      LinearMap.range (-(I p).comp (I p) : E →L[ℝ] E).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨pairMap J u e p z, ?_⟩
      change -I p (I p (pairMap J u e p z)) = pairMap J u e p z
      simp only [pairMap_apply, map_add, map_smul, (hI.2 p _).2.2, (heI p).1, (heI p).2, map_neg,
        hJ]
      module
    · have h5 : LinearMap.ker (-(I p).comp (I p) : E →L[ℝ] E).toLinearMap =
          LinearMap.range (curveDeriv (E := E) u p).toLinearMap :=
        Submodule.ext fun v => neg_comp_apply_eq_zero_iff hI p v
      have h6 := (-(I p).comp (I p) : E →L[ℝ] E).toLinearMap.finrank_range_add_finrank_ker
      rw [h5, LinearMap.finrank_range_of_inj (hu.injective p), finrank_euclideanSpace_fin,
        hu.finrank_eq] at h6
      rw [LinearMap.finrank_range_of_inj (Function.LeftInverse.injective h4)]
      have h7 : finrank ℝ (Fin 2 → ℂ) = 4 := by
        simp [finrank_pi_fintype, Complex.finrank_real_complex]
      omega
  obtain ⟨z, hz⟩ : -I p (I p v) ∈ LinearMap.range (pairMap J u e p).toLinearMap := h5 ▸ ⟨v, rfl⟩
  have h6 : c p v = z := by
    rw [← h4 z, show pairMap J u e p z = -I p (I p v) from hz, map_neg, hcI, hcI]
    funext k
    fin_cases k <;> simp [← mul_assoc]
  rw [h6]
  exact hz

/-- **Twists near a boundary point.** -/
theorem exists_pointTwist (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {e : S → E}
    (he : IsSmoothAlong u e) (heI : ∀ p, e p ≠ 0 ∧ I p (e p) = structureAt J (u p) (e p)) {q : S}
    (hq : q ∈ (𝓡∂ 2).boundary S) {v : E} (hv : v ≠ 0) (hvI : I q v = -structureAt J (u q) v)
    {N : Set S} (hN : N ∈ 𝓝 q) :
    ∃ T : PointTwist J u I, T.frame 0 = e ∧ (∀ p, T.coord p = 0 → p = T.point) ∧
      (∃ᶠ p in 𝓝 T.point, p ≠ T.point) ∧
      (∀ p, (connectedComponent p ∩ (closure T.part)ᶜ).Nonempty) ∧ T.part ⊆ N ∧
      (∀ p, T.coord p ≠ 1 → p ∈ N) ∧ T.coord q = -1 ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, T.coord p = 1 ∨ p = q ∨ p ∈ (extChartAt (𝓡∂ 2) q).source ∧
        ((chartCoord q p).re - (chartCoord q q).re) * (T.coord p).im < 0 := by
  have hJ (p) := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  -- the second field
  obtain ⟨n, a, b, ha, hb, hab, hba, -⟩ := exists_isSummand hu (isSubbundle_normal hu hI).1
  let w (p : S) : E := b p (a q v)
  have hw : IsSmoothAlong u w := hb _ contMDiff_const
  let e₁ (p : S) : E :=
    -(1 / 2 : ℝ) • (I p (I p (w p)) + (-1 : ℝ) • structureAt J (u p) (I p (w p)))
  have hws : IsSmoothAlong u e₁ := contMDiff_field_smul (-(1 / 2)) (contMDiff_field_add
    (hI.1 _ (hI.1 _ hw)) (contMDiff_field_smul (-1) (isSmoothAlong_structureAt hu (hI.1 _ hw))))
  have hwI (p) : I p (e₁ p) = -structureAt J (u p) (e₁ p) := by
    simp only [e₁, map_smul, map_add, (hI.2 p _).2.1, (hI.2 p _).2.2, hJ]
    module
  have hwq : e₁ q = v := by
    have h : I q (I q v) = -v := by rw [hvI, map_neg, (hI.2 q _).2.2, hvI, map_neg, hJ, neg_neg]
    have h1 : w q = v := (hab q v).1.trans ((congrArg _ h).trans (neg_neg v))
    simp only [e₁, h1, h]
    rw [hvI, map_neg, hJ]
    module
  obtain ⟨c, hcs, hcI, hc⟩ := exists_coeffs hu hI (e := ![e, e₁]) (fun k => by
    fin_cases k
    exacts [he, hws]) (fun p => ⟨(heI p).2, hwI p⟩) (q := q) (fun k => by
      fin_cases k
      exacts [(heI q).1, fun h => hv (hwq.symm.trans h)])
  -- the function
  obtain ⟨g, p₀, hg, hgN, hg0, hp₀, hga, hgd, hgq, hgb⟩ := exists_boundaryZero hq
    (interior_mem_nhds.2 (Filter.inter_mem hN (Filter.inter_mem
      (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := q))) hc)))
  have hgp : g p₀ = 0 := (hg0 p₀).2 rfl
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation (x := p₀) (y := q) fun h => by
    rw [h, hgq] at hgp
    norm_num at hgp
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hga
  obtain ⟨D, hDN, hDo, hpD, hDi, -, hquot⟩ := exists_forall_sub_eq_mul
    ((hOo.inter isOpen_interior).inter hU)
    ⟨hg.contMDiffOn, fun p hp => antiPart_eq_zero_iff.1 (hO p hp.1.1)⟩
    ⟨⟨hpO, hgN p₀ (by simp [hgp])⟩, hpU⟩ hp₀ hgp hgd
  obtain ⟨χ, hχs, hχ, hχ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) (isClosed_singleton (x := p₀)) hDo
    (singleton_subset_iff.2 hpD)
  rw [nhdsSet_singleton] at hχ1
  have hDN' (p) (hp : p ∈ D) := interior_subset (hDN hp).1.2
  let T : PointTwist J u I :=
    { point := p₀
      part := D
      frame := ![e, e₁]
      coeff := c
      coord := g
      cut := χ
      isOpen_part := hDo
      part_subset := hDi
      isSmoothAlong_frame := fun k => by
        fin_cases k
        exacts [he, hws]
      turn_frame := fun p => ⟨(heI p).2, hwI p⟩
      contMDiff_coeff := hcs
      coeff_turn := hcI
      coeff_pairMap := fun p hp => (hDN' p hp).2.2.1
      pairMap_coeff := fun p hp => (hDN' p hp).2.2.2
      contMDiff_coord := hg
      coord_eq_zero_iff := fun p _ => hg0 p
      antiPart_coord := fun p hp => hO p (hDN hp).1.1
      exists_quotient := hquot
      contMDiff_cut := hχs
      tsupport_cut := hχ
      cut_eq_one := hχ1 }
  refine ⟨T, rfl, fun p => (hg0 p).1, ?_, fun p => ?_, fun p hp => (hDN' p hp).1,
    fun p hp => (interior_subset (hgN p hp)).1, hgq, hgb⟩
  · refine fun h => hgd ?_
    have h1 : g =ᶠ[𝓝 p₀] fun _ => 0 := h.mono fun p hp => (hg0 p).2 (not_not.1 hp)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L (EuclideanSpace.single 1 1))
      (h1.mfderiv_eq.trans mfderiv_const)
  · by_cases hp : p ∈ connectedComponent q
    · refine ⟨q, connectedComponent_eq hp ▸ mem_connectedComponent, fun h => ?_⟩
      obtain ⟨x, hxV, hxD⟩ := mem_closure_iff.1 h V hV hqV
      exact hUV.le_bot ⟨(hDN hxD).2, hxV⟩
    · exact ⟨p, mem_connectedComponent, fun h => hp (closure_minimal (fun x hx => (hDN' x hx).2.1)
        isClosed_connectedComponent h)⟩

end BareCurves
