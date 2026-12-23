/-
Transport of markings from one adapted chart to another.
-/
import Canon.Lemmas.Casson.PlanePush
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Transport between the punctured surfaces of two adapted charts

The punctured surface of an adapted chart is a deformation retract of the surface less the centre
of its disc.  A slide of the centre of one disc to that of another gives an isomorphism of the
fundamental groups of the two punctured surfaces; it commutes with the maps to the group of the
surface, and, as slides preserve orientation, it carries the boundary circle of the first disc to
that of the second.

## Main results

* `Casson.bijective_map_toCentreCompl`: the deformation retraction, on fundamental groups.
* `Casson.exists_mulEquiv_puncturedSurface`: the isomorphism of the groups.
-/

noncomputable section

open Set Filter Topology Metric FundamentalGroup
open scoped Manifold ContDiff unitInterval ComplexConjugate
open Casson.IsCassonOrientation (IsDiscChart puncturedSurface boundaryLoop)

namespace Casson

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The norm of a point of the plane. -/
theorem norm_planePoint (z : ℂ) : ‖(!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Fin.sum_univ_three]

omit [T2Space M] in
/-- The points of the punctured surface on the plane of the chart are those outside the open unit
disc. -/
theorem planeMap_mem_puncturedSurface_iff (hψ : IsDiscChart o H₁ H₂ ψ) (z : ℂ) :
    (planeMap hψ z : M) ∈ puncturedSurface H₁ H₂ ψ ↔ 1 ≤ ‖z‖ := by
  refine ⟨fun h => not_lt.1 fun hz => h.2 ⟨_, ⟨by simp, by rwa [norm_planePoint]⟩, rfl⟩,
    fun h => ⟨(planeMap hψ z).2, ?_⟩⟩
  rintro ⟨v, ⟨-, hv⟩, he⟩
  rw [hψ.1.injective (he.trans (coe_planeMap hψ z)), norm_planePoint] at hv
  exact absurd hv (not_lt.2 h)

/-- The inclusion of the punctured surface in the surface less the centre of the disc. -/
def toCentreCompl (hψ : IsDiscChart o H₁ H₂ ψ) :
    C(↥(puncturedSurface H₁ H₂ ψ), ↥({planeMap hψ 0}ᶜ : Set ↥(H₁ ∩ H₂))) :=
  ⟨fun x => ⟨⟨x, x.2.1⟩, fun h => by
    have hx : (planeMap hψ 0 : M) ∈ puncturedSurface H₁ H₂ ψ := by
      rw [← show (x : M) = planeMap hψ 0 from congrArg Subtype.val h]
      exact x.2
    have := (planeMap_mem_puncturedSurface_iff hψ 0).1 hx
    norm_num at this⟩, by fun_prop⟩

/-- The inclusion of the punctured surface gives a bijection of the fundamental groups. -/
theorem bijective_map_toCentreCompl (hψ : IsDiscChart o H₁ H₂ ψ)
    (x : ↥(puncturedSurface H₁ H₂ ψ)) :
    Function.Bijective (mapOfEq (toCentreCompl hψ) (rfl : toCentreCompl hψ x = _)) := by
  classical
  set p := planeMap hψ 0
  have hι := isOpenEmbedding_planeMap hψ
  set φ := (hι.toOpenPartialHomeomorph (planeMap hψ)).symm
  have hφ : ∀ w, φ (planeMap hψ w) = w := fun w =>
    hι.toOpenPartialHomeomorph_left_inv (planeMap hψ)
  let G : ℝ → ℂ → ℂ := fun s w => (1 - s + s * max 1 ‖w‖⁻¹) • w
  have hG1 : ∀ s w, 1 ≤ ‖w‖ → G s w = w := fun s w hw => by
    simp [G, max_eq_left (inv_le_one_of_one_le₀ hw)]
  have hGpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w ≠ 0 → G s w ≠ 0 := fun s hs w hw => by
    refine smul_ne_zero (ne_of_gt ?_) hw
    nlinarith [hs.1, hs.2, le_max_left (1 : ℝ) ‖w‖⁻¹]
  have hGend : ∀ w : ℂ, w ≠ 0 → 1 ≤ ‖G 1 w‖ := fun w hw => by
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h : ‖w‖⁻¹ * ‖w‖ = 1 := inv_mul_cancel₀ hn.ne'
    simp only [G, sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ‖w‖⁻¹) hn.le]
  let D : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) → ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) := fun q =>
    if h : (q.2 : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ) then
      ⟨planeMap hψ (G q.1 (φ q.2)), fun he => by
        obtain ⟨w, hw⟩ := h
        have hw0 : w ≠ 0 := fun h0 => q.2.2 (by rw [← hw, h0]; rfl)
        rw [← hw, hφ] at he
        exact hGpos _ q.1.2 w hw0 (hι.injective he)⟩
    else q.2
  have hDp : ∀ s w hw, D (s, ⟨planeMap hψ w, hw⟩) = (⟨planeMap hψ (G s w), fun he =>
      hGpos _ s.2 w (fun h0 => hw (congrArg (planeMap hψ) h0)) (hι.injective he)⟩ :
      ↥({p}ᶜ : Set ↥(H₁ ∩ H₂))) := fun s w hw => by
    have hr : planeMap hψ w ∈ range (planeMap hψ) := mem_range_self w
    simp only [D, dif_pos hr, hφ]
  -- the points of the punctured surface do not move
  have hfix : ∀ s y, D (s, toCentreCompl hψ y) = toCentreCompl hψ y := fun s y => by
    by_cases h : (toCentreCompl hψ y : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ)
    · obtain ⟨w, hw⟩ := h
      have he : toCentreCompl hψ y = ⟨planeMap hψ w, hw ▸ (toCentreCompl hψ y).2⟩ :=
        Subtype.ext hw.symm
      rw [he, hDp]
      refine Subtype.ext (congrArg (planeMap hψ) (hG1 _ _ ?_))
      refine (planeMap_mem_puncturedSurface_iff hψ w).1 ?_
      rw [hw]
      exact y.2
    · simp only [D, dif_neg h]
  have hend : ∀ y, ((D (1, y) : ↥(H₁ ∩ H₂)) : M) ∈ puncturedSurface H₁ H₂ ψ := fun y => by
    by_cases h : (y : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ)
    · obtain ⟨w, hw⟩ := h
      rw [show y = ⟨planeMap hψ w, hw ▸ y.2⟩ from Subtype.ext hw.symm, hDp]
      exact (planeMap_mem_puncturedSurface_iff hψ _).2
        (hGend w fun h0 => y.2 (by rw [← hw, h0]; rfl))
    · simp only [D, dif_neg h]
      refine ⟨y.1.2, ?_⟩
      rintro ⟨v, -, hv⟩
      exact h ⟨_, Subtype.ext ((congrArg ψ (exists_planeMap_eq hψ (hv ▸ y.1.2)).symm).trans hv)⟩
  have hDc : Continuous D := by
    rw [(IsInducing.subtypeVal).continuous_iff]
    refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
    by_cases h : (y : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ)
    · have hc : ContinuousAt (fun q : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) => φ q.2) (s, y) :=
        (φ.continuousAt (by simpa [φ] using h)).comp (by fun_prop)
      have hne : φ y ≠ 0 := by
        obtain ⟨w, hw⟩ := h
        rw [← hw, hφ]
        exact fun h0 => y.2 (by rw [← hw, h0]; rfl)
      refine ContinuousAt.congr (f := fun q : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) =>
          planeMap hψ (G q.1 (φ q.2))) (hι.continuous.continuousAt.comp ?_) ?_
      · simp only [G]
        have hs : ContinuousAt (fun q : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) => (q.1 : ℝ)) (s, y) := by
          fun_prop
        exact ((continuousAt_const.sub hs).add
          (hs.mul (continuousAt_const.max (hc.norm.inv₀ (norm_ne_zero_iff.2 hne))))).smul hc
      · filter_upwards [(hι.isOpen_range.preimage (f := fun q : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) =>
          (q.2 : ↥(H₁ ∩ H₂))) (by fun_prop)).mem_nhds h] with q hq
        have hq' : (q.2 : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ) := hq
        simp only [Function.comp_apply, D, dif_pos hq']
    · have hK : IsClosed (planeMap hψ '' closedBall 0 1) :=
        ((isCompact_closedBall _ _).image hι.continuous).isClosed
      refine ContinuousAt.congr (f := fun q : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) =>
          (q.2 : ↥(H₁ ∩ H₂))) (by fun_prop) ?_
      filter_upwards [(hK.isOpen_compl.preimage (f := fun q : I × ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) =>
          (q.2 : ↥(H₁ ∩ H₂))) (by fun_prop)).mem_nhds fun ⟨w, _, hw⟩ => h ⟨w, hw⟩]
        with ⟨t, z⟩ hq
      by_cases hz : (z : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ)
      · obtain ⟨w, hw⟩ := hz
        have hw1 : 1 ≤ ‖w‖ := not_lt.1 fun h1 => hq ⟨w, mem_closedBall_zero_iff.2 h1.le, hw⟩
        rw [show z = ⟨planeMap hψ w, hw ▸ z.2⟩ from Subtype.ext hw.symm, Function.comp_apply,
          hDp]
        exact congrArg (planeMap hψ) (hG1 _ _ hw1).symm
      · simp only [Function.comp_apply, D, dif_neg hz]
  let r : C(↥({p}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(puncturedSurface H₁ H₂ ψ)) :=
    ⟨fun y => ⟨_, hend y⟩, by fun_prop⟩
  refine bijective_mapOfEq_of_homotopicRel _ r _
    (Subtype.ext (congrArg (fun y : ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) => ((y : ↥(H₁ ∩ H₂)) : M))
      (hfix 1 x))) ?_ ?_
  · convert ContinuousMap.HomotopicRel.refl (S := {x}) (ContinuousMap.id _) using 1
    exact ContinuousMap.ext fun y => Subtype.ext (congrArg
      (fun y : ↥({p}ᶜ : Set ↥(H₁ ∩ H₂)) => ((y : ↥(H₁ ∩ H₂)) : M)) (hfix 1 y))
  · refine ContinuousMap.HomotopicRel.symm ⟨?_⟩
    exact
      { toFun := D
        continuous_toFun := hDc
        map_zero_left := fun y => by
          by_cases h : (y : ↥(H₁ ∩ H₂)) ∈ range (planeMap hψ)
          · obtain ⟨w, hw⟩ := h
            rw [show y = ⟨planeMap hψ w, hw ▸ y.2⟩ from Subtype.ext hw.symm, hDp]
            exact Subtype.ext (congrArg (planeMap hψ) (by simp [G]))
          · simp only [D, dif_neg h]
            rfl
        map_one_left := fun y => Subtype.ext (Subtype.ext rfl)
        prop' := fun s y hy => by
          obtain rfl : y = toCentreCompl hψ x := hy
          exact hfix s x }

/-- The inclusion of the punctured surface in the surface. -/
def toSurfaceMap (H₁ H₂ : Set M) (ψ : EuclideanSpace ℝ (Fin 3) → M) :
    C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
  ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩

/-- **Transport between two adapted charts.**  When the surface is connected and the planes of
adapted charts cover it, the groups of the punctured surfaces of two adapted charts are
isomorphic over the group of the surface, by an isomorphism which carries the boundary circle of
one disc to that of the other. -/
theorem exists_mulEquiv_puncturedSurface (hconn : IsPreconnected (H₁ ∩ H₂))
    (hcov : ∀ x : ↥(H₁ ∩ H₂), ∃ (χ : EuclideanSpace ℝ (Fin 3) → M)
      (hχ : IsDiscChart o H₁ H₂ χ) (z : ℂ), planeMap hχ z = x)
    (hψ : IsDiscChart o H₁ H₂ ψ) (hψ' : IsDiscChart o H₁ H₂ ψ') {x₀ : M}
    (hP : x₀ ∈ puncturedSurface H₁ H₂ ψ) (hP' : x₀ ∈ puncturedSurface H₁ H₂ ψ')
    (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))) (hℓ : ∀ u, (ℓ u : M) = boundaryLoop ψ u)
    (ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ'))) (hℓ' : ∀ u, (ℓ' u : M) = boundaryLoop ψ' u) :
    ∃ Θ : FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀, hP'⟩ ≃*
        FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩,
      (∀ α, FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ (Θ α) =
          FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ') ⟨x₀, hP'⟩ α) ∧
        ∀ W W', RepresentsLoop W ℓ → RepresentsLoop W' ℓ' → IsConj W (Θ W') := by
  set y₀ : ↥(H₁ ∩ H₂) := ⟨x₀, hP.1⟩
  have hne : ∀ {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsDiscChart o H₁ H₂ χ),
      x₀ ∈ puncturedSurface H₁ H₂ χ → planeMap hχ 0 ≠ y₀ := fun hχ hx h => by
    have := (planeMap_mem_puncturedSurface_iff hχ 0).1
      (by rw [show (planeMap hχ 0 : M) = x₀ from congrArg Subtype.val h]; exact hx)
    norm_num at this
  obtain ⟨S, hS₀, hSp, hShom, hSo⟩ := slidesTo_of_ne hconn hcov (hne hψ' hP') (hne hψ hP)
  obtain ⟨g, hg0, hgev, hgo⟩ := hSo hψ' hψ rfl rfl
  set p := planeMap hψ 0
  set p' := planeMap hψ' 0
  let F : C(↥({p'}ᶜ : Set ↥(H₁ ∩ H₂)), ↥({p}ᶜ : Set ↥(H₁ ∩ H₂))) :=
    ⟨fun y => ⟨S y, fun h => y.2 (S.injective (Eq.trans (h : S y = p) hSp.symm))⟩, by fun_prop⟩
  let F' : C(↥({p}ᶜ : Set ↥(H₁ ∩ H₂)), ↥({p'}ᶜ : Set ↥(H₁ ∩ H₂))) :=
    ⟨fun y => ⟨S.symm y, fun h => y.2 ((S.symm_apply_eq.1 (h : S.symm y = p')).trans hSp)⟩,
      by fun_prop⟩
  have hF : F (toCentreCompl hψ' ⟨x₀, hP'⟩) = toCentreCompl hψ ⟨x₀, hP⟩ := Subtype.ext hS₀
  have hF' : F' (toCentreCompl hψ ⟨x₀, hP⟩) = toCentreCompl hψ' ⟨x₀, hP'⟩ :=
    Subtype.ext (S.symm_apply_eq.2 hS₀.symm)
  have hFb : Function.Bijective (mapOfEq F hF) := by
    refine bijective_mapOfEq_of_homotopicRel F F' hF hF' ?_ ?_
    · convert ContinuousMap.HomotopicRel.refl
        (S := {toCentreCompl hψ' ⟨x₀, hP'⟩}) (ContinuousMap.id _) using 1
      exact ContinuousMap.ext fun y => Subtype.ext (S.symm_apply_apply _)
    · convert ContinuousMap.HomotopicRel.refl
        (S := {toCentreCompl hψ ⟨x₀, hP⟩}) (ContinuousMap.id _) using 1
      exact ContinuousMap.ext fun y => Subtype.ext (S.apply_symm_apply _)
  set e := MulEquiv.ofBijective _ (bijective_map_toCentreCompl hψ ⟨x₀, hP⟩)
  set e' := MulEquiv.ofBijective _ (bijective_map_toCentreCompl hψ' ⟨x₀, hP'⟩)
  refine ⟨(e'.trans (MulEquiv.ofBijective _ hFb)).trans e.symm, fun α => ?_,
    fun W W' hW hW' => ?_⟩
  · set β := mapOfEq F hF (mapOfEq (toCentreCompl hψ') rfl α)
    show FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ (e.symm β) = _
    let v : C(↥({p}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)) := ⟨Subtype.val, continuous_subtype_val⟩
    have hv : v (toCentreCompl hψ ⟨x₀, hP⟩) = y₀ := rfl
    have hJ : ∀ γ, FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ γ =
        mapOfEq v hv (e γ) := fun γ =>
      (mapOfEq_rfl_apply (toSurfaceMap H₁ H₂ ψ) γ).symm.trans
        (DFunLike.congr_fun (mapOfEq_comp (toCentreCompl hψ) v rfl hv rfl) γ).symm
    rw [hJ, e.apply_symm_apply]
    show mapOfEq v hv (mapOfEq F hF (mapOfEq (toCentreCompl hψ') rfl α)) = _
    have h1 := DFunLike.congr_fun (mapOfEq_comp F v hF hv (by exact hS₀))
      (mapOfEq (toCentreCompl hψ') rfl α)
    have h2 := DFunLike.congr_fun (mapOfEq_comp (toCentreCompl hψ') (v.comp F) rfl
      (show v.comp F (toCentreCompl hψ' ⟨x₀, hP'⟩) = y₀ from hS₀) hS₀) α
    refine h1.trans (h2.trans ?_)
    have h3 := DFunLike.congr_fun (mapOfEq_comp (toSurfaceMap H₁ H₂ ψ')
      (S : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))) (rfl : toSurfaceMap H₁ H₂ ψ' ⟨x₀, hP'⟩ = y₀) hS₀ hS₀) α
    refine Eq.trans h3.symm ?_
    exact (DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel hShom hS₀) _).trans
      (mapOfEq_rfl_apply (toSurfaceMap H₁ H₂ ψ') α)
  · refine (isConj_iff.2 ?_ : IsConj W _)
    set β := mapOfEq F hF (mapOfEq (toCentreCompl hψ') rfl W')
    show ∃ c, c * W * c⁻¹ = e.symm β
    let punct : C({w : ℂ // w ≠ 0}, ↥({p}ᶜ : Set ↥(H₁ ∩ H₂))) :=
      ⟨fun w => ⟨planeMap hψ w, fun h => w.2 ((isOpenEmbedding_planeMap hψ).injective h)⟩,
        ((isOpenEmbedding_planeMap hψ).continuous.comp continuous_subtype_val).subtype_mk _⟩
    let punct' : C({w : ℂ // w ≠ 0}, ↥({p'}ᶜ : Set ↥(H₁ ∩ H₂))) :=
      ⟨fun w => ⟨planeMap hψ' w, fun h => w.2 ((isOpenEmbedding_planeMap hψ').injective h)⟩,
        ((isOpenEmbedding_planeMap hψ').continuous.comp continuous_subtype_val).subtype_mk _⟩
    -- a radius on which the slide is read by `g`, of winding number one
    obtain ⟨ε, hε, hwind⟩ := hgo.exists_homotopic_id_circle
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 hgev
    obtain ⟨r, hr, hrε, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < δ :=
      ⟨min ε δ / 2, by positivity, by linarith [min_le_left ε δ, lt_min hε hδ],
        by linarith [min_le_right ε δ, lt_min hε hδ]⟩
    obtain ⟨hgne, f, hf, ⟨K⟩⟩ := hwind r hr hrε
    have hsmall : ∀ u : Circle, dist ((r : ℂ) * u) 0 < δ := fun u => by
      simpa [abs_of_pos hr, Circle.norm_coe] using hrδ
    have hne' : ∀ u : Circle, g (r * u) ≠ 0 := fun u => by simpa [hg0] using hgne u
    -- the loops in the punctured plane
    let unit : C(Circle, {w : ℂ // w ≠ 0}) :=
      ⟨fun u => ⟨((u⁻¹ : Circle) : ℂ), Circle.coe_ne_zero _⟩, by fun_prop⟩
    let small : C(Circle, {w : ℂ // w ≠ 0}) :=
      ⟨fun u => ⟨(r : ℂ) * (u⁻¹ : Circle), mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (Circle.coe_ne_zero _)⟩, by fun_prop⟩
    have hgs : Continuous fun u : Circle => g (r * (u⁻¹ : Circle)) := by
      have h : Continuous fun u : Circle => planeMap hψ (g (r * (u⁻¹ : Circle))) := by
        refine Continuous.congr (f := fun u : Circle =>
          S (planeMap hψ' (r * (u⁻¹ : Circle)))) ?_ fun u => (hδg (hsmall u⁻¹)).symm
        exact S.continuous.comp ((isOpenEmbedding_planeMap hψ').continuous.comp (by fun_prop))
      exact (isOpenEmbedding_planeMap hψ).isInducing.continuous_iff.2 h
    let image : C(Circle, {w : ℂ // w ≠ 0}) :=
      ⟨fun u => ⟨g (r * (u⁻¹ : Circle)), hne' _⟩, hgs.subtype_mk _⟩
    let dir : C(Circle, {w : ℂ // w ≠ 0}) :=
      ⟨fun u => ⟨f u⁻¹, Circle.coe_ne_zero _⟩, by fun_prop⟩
    have h₁ : unit.Homotopic small := ⟨
      { toFun := fun q => ⟨(((1 - (q.1 : ℝ)) + (q.1 : ℝ) * r : ℝ) : ℂ) * (q.2⁻¹ : Circle),
          mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (by
            rcases eq_or_lt_of_le q.1.2.1 with h | h
            · simp [← h]
            · nlinarith [q.1.2.2, mul_pos h hr]))) (Circle.coe_ne_zero _)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun u => Subtype.ext (by simp [unit])
        map_one_left := fun u => Subtype.ext (by simp [small]) }⟩
    have h₂ : image.Homotopic dir := ⟨
      { toFun := fun q =>
          ⟨(((1 - (q.1 : ℝ)) * ‖g (r * (q.2⁻¹ : Circle))‖ + (q.1 : ℝ) : ℝ) : ℂ) * f q.2⁻¹,
          mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (by
            rcases eq_or_lt_of_le q.1.2.1 with h | h
            · rw [← h, sub_zero, one_mul, add_zero]
              exact norm_pos_iff.2 (hne' _)
            · nlinarith [q.1.2.2, norm_nonneg (g (r * (q.2⁻¹ : Circle)))]))) (Circle.coe_ne_zero _)⟩
        continuous_toFun := by
          have := hgs.comp (continuous_snd : Continuous fun q : I × Circle => q.2)
          refine Continuous.subtype_mk (Continuous.mul (Complex.continuous_ofReal.comp ?_)
            (by fun_prop)) _
          exact (((continuous_const.sub (by fun_prop)).mul this.norm).add (by fun_prop))
        map_zero_left := fun u => Subtype.ext (by
          have := hf u⁻¹
          simp only [zero_add, hg0, sub_zero] at this
          simpa [image] using this.symm)
        map_one_left := fun u => Subtype.ext (by simp [dir]) }⟩
    have h₃ : dir.Homotopic unit := ⟨
      { toFun := fun q => ⟨(K (q.1, q.2⁻¹) : ℂ), Circle.coe_ne_zero _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun u => Subtype.ext (by simp [dir])
        map_one_left := fun u => Subtype.ext (by simp [unit]) }⟩
    have hS' : F.comp (punct'.comp small) = punct.comp image :=
      ContinuousMap.ext fun u => Subtype.ext (hδg (hsmall u⁻¹)).symm
    have hbd : ∀ {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsDiscChart o H₁ H₂ χ) (u : Circle),
        (planeMap hχ (u⁻¹ : Circle) : M) = boundaryLoop χ u := fun hχ u => by
      rw [coe_planeMap, boundaryLoop, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
    have hl : (toCentreCompl hψ).comp ℓ = punct.comp unit := ContinuousMap.ext fun u =>
      Subtype.ext (Subtype.ext ((hℓ u).trans (hbd hψ u).symm))
    have hl' : (toCentreCompl hψ').comp ℓ' = punct'.comp unit := ContinuousMap.ext fun u =>
      Subtype.ext (Subtype.ext ((hℓ' u).trans (hbd hψ' u).symm))
    have hloop : (F.comp ((toCentreCompl hψ').comp ℓ')).Homotopic ((toCentreCompl hψ).comp ℓ) := by
      rw [hl, hl']
      refine (((ContinuousMap.Homotopic.refl F).comp
        ((ContinuousMap.Homotopic.refl punct').comp h₁)).trans ?_)
      rw [hS']
      exact (ContinuousMap.Homotopic.refl punct).comp (h₂.trans h₃)
    have hW₁ : RepresentsLoop (e W) ((toCentreCompl hψ).comp ℓ) := hW.map_of_eq _ rfl
    have hW₂ : RepresentsLoop β ((toCentreCompl hψ).comp ℓ) :=
      (RepresentsLoop.map_of_eq (RepresentsLoop.map_of_eq hW' _ rfl) F hF).of_homotopic
        hloop
    obtain ⟨c, hc⟩ := isConj_iff.1 (hW₁.isConj hW₂)
    refine ⟨e.symm c, ?_⟩
    rw [← hc, map_mul, map_mul, map_inv, e.symm_apply_apply]

end Casson
