/-
The 3-sphere as a cyclic covering of itself branched over a great circle.
-/
import Canon.Lemmas.BranchedCover.FiniteFibres
import Canon.Lemmas.BranchedCover.GreatCircleTame
import Canon.Lemmas.BranchedCover.PolarCover
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.GreatCircleGroup

/-!
# The 3-sphere over itself, branched along a great circle

The 3-sphere is the unit sphere of `ℝ⁴`, with the complex coordinates `z = x 0 + i x 1` and
`w = x 2 + i x 3`; the great circle `Sphere3.greatCircle` is `w = 0`.  The map

`Sphere3.polarCover : (z, w) ↦ (z, w² / |w|)`

doubles the angle around that circle.  Its fibres are the orbits of the half turn
`(z, w) ↦ (z, -w)`; off the circle it is a covering with two sheets, and a loop off the circle
lifts to a loop exactly when its winding number around the circle is even.

## Main results

* `BranchedCover.comap_range_powMonoidHom_abelianization`: in a group isomorphic to a
  commutative group, the elements that are `n`-th powers in the abelianisation.
* `Sphere3.isClassicalKnot_greatCircle`, `Sphere3.isClassicalLink_greatCircle`: the great circle is
  an embedded circle and a link.
* `Sphere3.isBranchedCoveringOverLink_polarCover`, `Sphere3.isBranchedCoveringOverLink_id`:
  `polarCover` and the identity are coverings of the 3-sphere branched over the great circle.
* `Sphere3.range_map_restrictPreimage_polarCover_eq_iff`,
  `Sphere3.range_map_restrictPreimage_id_eq_iff`: the loops that lift under `polarCover`
  (under the identity) are those that are `n`-th powers in the abelianised group of the
  complement exactly for `n = 2` (for `n = 1`).
* `Sphere3.ncard_preimage_polarCover`, `Sphere3.preimage_polarCover_singleton_of_mem`: the
  fibres of `polarCover` have two points off the great circle and one point on it.
* `Sphere3.isBranchedCoveringOverLink_fst_bool`, `Sphere3.not_isConnected_preimage_fst_bool`,
  `BranchedCover.range_map_restrictPreimage_fst`: two disjoint copies of the 3-sphere form a
  covering branched over the great circle under which every loop lifts, and which is not
  connected off the circle.
* `Sphere3.isBranchedCoveringOverLink_id_empty`: the identity is a covering of the 3-sphere over
  the empty link.
-/

open Set Topology Metric

namespace BranchedCover

/-- In a group that is isomorphic to a commutative group `A`, the elements whose class in the
abelianisation is an `n`-th power are those that go to an `n`-th power of `A`. -/
theorem comap_range_powMonoidHom_abelianization {G A : Type*} [Group G] [CommGroup A]
    (φ : G ≃* A) (n : ℕ) :
    (powMonoidHom n : Abelianization G →* Abelianization G).range.comap Abelianization.of =
      (powMonoidHom n : A →* A).range.comap φ.toMonoidHom := by
  ext h
  simp only [Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ : ∃ b, Abelianization.of b = a := QuotientGroup.mk_surjective a
    refine ⟨φ b, ?_⟩
    have h1 := congrArg (Abelianization.lift φ.toMonoidHom) ha
    simpa using h1
  · rintro ⟨m, hm⟩
    refine ⟨Abelianization.of (φ.symm m), ?_⟩
    rw [← map_pow]
    congr 1
    apply φ.injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact hm

/-- In the infinite cyclic group, the subgroup of the `n`-th powers determines `n`. -/
theorem range_powMonoidHom_int_injective : Function.Injective fun n : ℕ =>
    (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range := by
  have h1 : ∀ a b : ℕ, (powMonoidHom a : Multiplicative ℤ →* Multiplicative ℤ).range ≤
      (powMonoidHom b : Multiplicative ℤ →* Multiplicative ℤ).range → b ∣ a := by
    intro a b hab
    obtain ⟨c, hc⟩ := hab ⟨Multiplicative.ofAdd 1, rfl⟩
    have hc' : (b : ℤ) * Multiplicative.toAdd c = a := by
      have := congrArg Multiplicative.toAdd hc
      simpa using this
    exact Int.natCast_dvd_natCast.1 ⟨_, hc'.symm⟩
  intro n m h
  exact Nat.dvd_antisymm (h1 m n h.ge) (h1 n m h.le)

/-- A map to the circle that is the square of another acts on fundamental groups, read as
integers, as the square. -/
theorem fundamentalGroupEquiv_map_of_eq_zpowMap_comp {X : Type*} [TopologicalSpace X]
    (k k' : C(X, Circle)) (hk : k = (Circle.zpowMap 2).comp k') (x : X)
    (g : FundamentalGroup X x) :
    Circle.fundamentalGroupEquiv (k x) (FundamentalGroup.map k x g) =
      (Circle.fundamentalGroupEquiv (k' x) (FundamentalGroup.map k' x g)) ^ 2 := by
  subst hk
  rw [FundamentalGroup.map_comp_apply, ← zpow_ofNat]
  exact Circle.fundamentalGroupEquiv_map_zpow 2 (k' x) _

/-- Every loop in a set lifts to a loop under the identity. -/
theorem range_map_restrictPreimage_id {X : Type*} [TopologicalSpace X] (s : Set X)
    (x : ↥((id : X → X) ⁻¹' s)) :
    (FundamentalGroup.map ⟨s.restrictPreimage (id : X → X),
      continuous_id.restrictPreimage⟩ x).range = ⊤ := by
  have key : ∀ k : C(↥((id : X → X) ⁻¹' s), ↥s),
      k = (Homeomorph.setCongr (preimage_id (s := s)) : C(_, _)) →
      (FundamentalGroup.map k x).range = ⊤ := by
    rintro k rfl
    exact MonoidHom.range_eq_top.2 (FundamentalGroup.map_homeomorph_bijective _ x).2
  exact key _ (ContinuousMap.ext fun _ => rfl)

/-- Every loop in a set lifts to a loop in each of the copies of the set in a product with a
second factor. -/
theorem range_map_restrictPreimage_fst {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    (s : Set X) (x : ↥((Prod.fst : X × I → X) ⁻¹' s)) :
    (FundamentalGroup.map ⟨s.restrictPreimage (Prod.fst : X × I → X),
      continuous_fst.restrictPreimage⟩ x).range = ⊤ := by
  obtain ⟨⟨a, b⟩, ha⟩ := x
  exact MonoidHom.range_eq_top.2 (FundamentalGroup.map_surjective_of_comp_eq_id
    ⟨s.restrictPreimage (Prod.fst : X × I → X), continuous_fst.restrictPreimage⟩
    ⟨fun y : ↥s => (⟨(y.1, b), y.2⟩ : ↥((Prod.fst : X × I → X) ⁻¹' s)), by fun_prop⟩
    (ContinuousMap.ext fun _ => rfl) ⟨a, ha⟩)

end BranchedCover

namespace Sphere3

open BranchedCover

/-- The great circle `x 2 = x 3 = 0` is an embedded circle. -/
theorem isClassicalKnot_greatCircle : IsClassicalKnot greatCircle := by
  let γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun ζ =>
    ⟨!₂[(ζ : ℂ).re, (ζ : ℂ).im, 0, 0], mem_sphere_of_sum_sq (by
      have h := re_sq_add_im_sq ζ
      simp only [Matrix.cons_val]
      nlinarith)⟩
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fun_prop
  have hγi : Function.Injective γ := by
    intro ζ ξ h
    have h0 : (γ ζ).1 0 = (γ ξ).1 0 := by rw [h]
    have h1 : (γ ζ).1 1 = (γ ξ).1 1 := by rw [h]
    exact Circle.ext (Complex.ext h0 h1)
  refine ⟨γ, (hγc.isClosedEmbedding hγi).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h2, h3⟩
    have h := sum_sq_eq_one x
    rw [h2, h3] at h
    have hn : (⟨x.1 0, x.1 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply]
      nlinarith
    exact ⟨⟨_, hn⟩, ext_coord rfl rfl h2.symm h3.symm⟩

/-- The great circle `x 2 = x 3 = 0` is a link with one component. -/
theorem isClassicalLink_greatCircle : IsClassicalLink greatCircle :=
  ⟨1, Knot.SphereTube.greatCircle, Knot.SphereTube.carrier_greatCircle⟩

/-- The tame knot `x 2 = x 3 = 0` is a link with one component. -/
theorem isTame_greatCircle.isClassicalLink : IsClassicalLink greatCircle :=
  isClassicalLink_greatCircle

/-- The map `polarCover` is a covering of the 3-sphere by itself, branched over the great
circle `x 2 = x 3 = 0`. -/
theorem isBranchedCoveringOverLink_polarCover :
    IsBranchedCoveringOverLink greatCircle polarCover :=
  have := locallyConnectedSpace_sphere
  BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_greatCircle
    continuous_polarCover polarCover_surjective finite_preimage_polarCover
    isCoveringMapOn_polarCover fun x hx => by
      rw [preimage_polarCover_compl_greatCircle]
      exact hasBasis_nhds_of_mem_greatCircle ((polarCover_mem_greatCircle_iff x).1 hx)

/-- The identity is a covering of the 3-sphere by itself, unbranched, over the great circle
`x 2 = x 3 = 0`. -/
theorem isBranchedCoveringOverLink_id :
    IsBranchedCoveringOverLink greatCircle
      (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  have := locallyConnectedSpace_sphere
  BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_greatCircle continuous_id
    Function.surjective_id finite_singleton (fun y _ => isEvenlyCovered_id y)
    fun _ hx => hasBasis_nhds_of_mem_greatCircle hx

/-- The integer of a class of loops off the great circle is the winding number of its image in
the circle. -/
theorem fundamentalGroupGreatCircleCompl_apply (y : ↥(greatCircleᶜ))
    (h : FundamentalGroup ↥(greatCircleᶜ) y) :
    fundamentalGroupGreatCircleCompl y h =
      Circle.fundamentalGroupEquiv (toCircle y) (FundamentalGroup.map toCircle y h) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath h)
  rfl

/-- The projection to the circle of the image under `polarCover` is the square of the
projection. -/
theorem toCircle_restrictPreimage_polarCover (x : ↥(polarCover ⁻¹' greatCircleᶜ)) :
    toCircle (greatCircleᶜ.restrictPreimage polarCover x) =
      toCircle (Homeomorph.setCongr preimage_polarCover_compl_greatCircle x) ^ (2 : ℤ) := by
  have hxK : x.1 ∈ greatCircleᶜ :=
    (Set.ext_iff.1 preimage_polarCover_compl_greatCircle x.1).1 x.2
  have hpos := sq_add_sq_pos_of_notMem hxK
  apply Circle.ext
  rw [Circle.coe_zpow]
  show ((Real.sqrt ((polarCover x.1).1 2 ^ 2 + (polarCover x.1).1 3 ^ 2))⁻¹ : ℝ) *
      (⟨(polarCover x.1).1 2, (polarCover x.1).1 3⟩ : ℂ) =
    (((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ)) ^ (2 : ℤ)
  have hn : Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) = ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hn' : Real.sqrt ((polarCover x.1).1 2 ^ 2 + (polarCover x.1).1 3 ^ 2) =
      ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ := by
    rw [← norm_polarDouble, ← polarCover_coord, Complex.norm_eq_sqrt_sq_add_sq]
  have hne : (‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ : ℂ) ≠ 0 := by
    rw [← hn]
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  rw [hn, hn', polarCover_coord, polarDouble_eq_div, zpow_ofNat]
  push_cast
  field_simp

/-- The projection to the circle after `polarCover` is the square of the projection, as an
identity of continuous maps. -/
theorem toCircle_comp_restrictPreimage_polarCover :
    toCircle.comp ⟨greatCircleᶜ.restrictPreimage polarCover,
        continuous_polarCover.restrictPreimage⟩ =
      (Circle.zpowMap 2).comp (toCircle.comp
        (Homeomorph.setCongr preimage_polarCover_compl_greatCircle : C(_, _))) := by
  refine ContinuousMap.ext fun x => ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  exact toCircle_restrictPreimage_polarCover x

/-- The map `polarCover` acts on the fundamental groups of the complements of the great circle,
read as integers, as the multiplication by two. -/
theorem fundamentalGroupGreatCircleCompl_map_polarCover (x : ↥(polarCover ⁻¹' greatCircleᶜ))
    (g : FundamentalGroup ↥(polarCover ⁻¹' greatCircleᶜ) x) :
    fundamentalGroupGreatCircleCompl _ (FundamentalGroup.map
        ⟨greatCircleᶜ.restrictPreimage polarCover, continuous_polarCover.restrictPreimage⟩ x g) =
      (fundamentalGroupGreatCircleCompl _ (FundamentalGroup.map
        (Homeomorph.setCongr preimage_polarCover_compl_greatCircle : C(_, _)) x g)) ^ 2 := by
  have h1 := fundamentalGroupGreatCircleCompl_apply _ (FundamentalGroup.map
    ⟨greatCircleᶜ.restrictPreimage polarCover, continuous_polarCover.restrictPreimage⟩ x g)
  have h2 := fundamentalGroupGreatCircleCompl_apply _ (FundamentalGroup.map
    (Homeomorph.setCongr preimage_polarCover_compl_greatCircle : C(_, _)) x g)
  have h3 := FundamentalGroup.map_comp_apply toCircle
    ⟨greatCircleᶜ.restrictPreimage polarCover, continuous_polarCover.restrictPreimage⟩ x g
  have h4 := FundamentalGroup.map_comp_apply toCircle
    (Homeomorph.setCongr preimage_polarCover_compl_greatCircle : C(_, _)) x g
  have h5 := fundamentalGroupEquiv_map_of_eq_zpowMap_comp _ _
    toCircle_comp_restrictPreimage_polarCover x g
  rw [h3, h4] at h5
  rw [h1, h2]
  exact h5

/-- The loops off the great circle that lift to loops under `polarCover` are those whose class
in the abelianised fundamental group is an `n`-th power exactly for `n = 2`. -/
theorem range_map_restrictPreimage_polarCover_eq_iff (x : ↥(polarCover ⁻¹' greatCircleᶜ))
    (n : ℕ) :
    (FundamentalGroup.map ⟨greatCircleᶜ.restrictPreimage polarCover,
        continuous_polarCover.restrictPreimage⟩ x).range =
      (powMonoidHom n : Abelianization (FundamentalGroup ↥(greatCircleᶜ)
          (greatCircleᶜ.restrictPreimage polarCover x)) →* _).range.comap Abelianization.of ↔
      n = 2 := by
  rw [comap_range_powMonoidHom_abelianization (fundamentalGroupGreatCircleCompl _) n]
  have hr : (FundamentalGroup.map ⟨greatCircleᶜ.restrictPreimage polarCover,
        continuous_polarCover.restrictPreimage⟩ x).range =
      (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ).range.comap
        (fundamentalGroupGreatCircleCompl _).toMonoidHom := by
    ext h
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, (fundamentalGroupGreatCircleCompl_map_polarCover x g).symm⟩
    · rintro ⟨m, hm⟩
      obtain ⟨g, hg⟩ := (FundamentalGroup.map_homeomorph_bijective
        (Homeomorph.setCongr preimage_polarCover_compl_greatCircle) x).2
        ((fundamentalGroupGreatCircleCompl _).symm m)
      refine ⟨g, (fundamentalGroupGreatCircleCompl _).injective ?_⟩
      rw [fundamentalGroupGreatCircleCompl_map_polarCover, hg, MulEquiv.apply_symm_apply]
      exact hm
  rw [hr]
  constructor
  · intro h
    have h' := Subgroup.comap_injective (fundamentalGroupGreatCircleCompl _).surjective h
    exact (range_powMonoidHom_int_injective h').symm
  · rintro rfl
    rfl

/-- For the identity, the loops off the great circle that lift are those whose class in the
abelianised fundamental group is an `n`-th power exactly for `n = 1`. -/
theorem range_map_restrictPreimage_id_eq_iff
    (x : ↥((id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹' greatCircleᶜ)) (n : ℕ) :
    (FundamentalGroup.map ⟨greatCircleᶜ.restrictPreimage
        (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _),
        continuous_id.restrictPreimage⟩ x).range =
      (powMonoidHom n : Abelianization (FundamentalGroup ↥(greatCircleᶜ)
          (greatCircleᶜ.restrictPreimage id x)) →* _).range.comap Abelianization.of ↔
      n = 1 := by
  rw [comap_range_powMonoidHom_abelianization (fundamentalGroupGreatCircleCompl _) n,
    range_map_restrictPreimage_id greatCircleᶜ x]
  have h1 : (powMonoidHom 1 : Multiplicative ℤ →* Multiplicative ℤ).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun a => ⟨a, pow_one a⟩
  constructor
  · intro h
    rw [← Subgroup.comap_top (fundamentalGroupGreatCircleCompl _).toMonoidHom, ← h1] at h
    have h' := Subgroup.comap_injective (fundamentalGroupGreatCircleCompl _).surjective h
    exact (range_powMonoidHom_int_injective h').symm
  · rintro rfl
    rw [h1, Subgroup.comap_top]

/-- The map `polarCover` fixes the points of the great circle. -/
theorem polarCover_of_mem_greatCircle {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircle) : polarCover x = x := by
  have h0 : polarDouble ⟨x.1 2, x.1 3⟩ = 0 :=
    (polarDouble_eq_zero_iff _).2 (Complex.ext hx.1 hx.2)
  refine ext_coord rfl rfl ?_ ?_
  · show (polarDouble ⟨x.1 2, x.1 3⟩).re = x.1 2
    rw [h0, hx.1, Complex.zero_re]
  · show (polarDouble ⟨x.1 2, x.1 3⟩).im = x.1 3
    rw [h0, hx.2, Complex.zero_im]

/-- A point of the great circle has exactly one preimage under `polarCover`: itself. -/
theorem preimage_polarCover_singleton_of_mem {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ greatCircle) : polarCover ⁻¹' {y} = {y} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro h
    have hx : x ∈ greatCircle := (polarCover_mem_greatCircle_iff x).1 (h ▸ hy)
    rw [← h, polarCover_of_mem_greatCircle hx]
  · rintro rfl
    exact polarCover_of_mem_greatCircle hy

/-- A point off the great circle has exactly two preimages under `polarCover`. -/
theorem ncard_preimage_polarCover {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ greatCircle) : (polarCover ⁻¹' {y}).ncard = 2 := by
  obtain ⟨x, rfl⟩ := polarCover_surjective y
  have hx : x ≠ halfTurn x := fun h =>
    hy ((polarCover_mem_greatCircle_iff x).2 ((halfTurn_eq_self_iff x).1 h.symm))
  have hfib : polarCover ⁻¹' {polarCover x} = {x, halfTurn x} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    exact ⟨fun h => (polarCover_eq_iff x z).1 h.symm, fun h => ((polarCover_eq_iff x z).2 h).symm⟩
  rw [hfib, ncard_pair hx]

/-- The projection of two disjoint copies of the 3-sphere is a covering of the 3-sphere,
unbranched, over the great circle `x 2 = x 3 = 0`. -/
theorem isBranchedCoveringOverLink_fst_bool :
    IsBranchedCoveringOverLink greatCircle
      (Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := locallyConnectedSpace_sphere
  refine BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_greatCircle
    continuous_fst Prod.fst_surjective (fun y => ?_) (fun y _ => ?_) fun x hx => ?_
  · rw [← prod_univ]
    exact (finite_singleton y).prod finite_univ
  · have hq : IsQuotientMap
        (Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool → _) :=
      isOpenMap_fst.isQuotientMap continuous_fst Prod.fst_surjective
    refine (isEvenlyCovered_fin_two_of_involution (τ := fun q => (q.1, !q.2)) (x := (y, false)) hq
      (by fun_prop) (fun q => by simp) (fun q q' => ?_) (by simp)).to_isEvenlyCovered_preimage
    obtain ⟨a, b⟩ := q
    obtain ⟨a', b'⟩ := q'
    cases b <;> cases b' <;> simp [eq_comm]
  · obtain ⟨a, b⟩ := x
    refine ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hN
      obtain ⟨V, ⟨hVo, haV, hVc⟩, hVu⟩ := (hasBasis_nhds_of_mem_greatCircle hx).mem_iff.1 hu
      refine ⟨V ×ˢ {b}, ⟨hVo.prod (isOpen_discrete _), ⟨haV, rfl⟩, ?_⟩, ?_⟩
      · have h : V ×ˢ ({b} : Set Bool) ∩ Prod.fst ⁻¹' greatCircleᶜ =
            (V ∩ greatCircleᶜ) ×ˢ {b} := by
          ext q
          simp only [mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff]
          tauto
        rw [h]
        exact hVc.prod isConnected_singleton
      · exact (prod_mono hVu (singleton_subset_iff.2 (mem_of_mem_nhds hv))).trans huv
    · rintro ⟨W, ⟨hWo, hxW, -⟩, hWN⟩
      exact Filter.mem_of_superset (hWo.mem_nhds hxW) hWN

/-- The two disjoint copies of the complement of the great circle do not form a connected
space. -/
theorem not_isConnected_preimage_fst_bool :
    ¬ IsConnected ((Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ⁻¹' greatCircleᶜ) := by
  intro h
  obtain ⟨a, ha⟩ := isConnected_compl_greatCircle.nonempty
  have himg := h.image Prod.snd continuous_snd.continuousOn
  have h1 : (false : Bool) ∈ Prod.snd '' ((Prod.fst :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool → _) ⁻¹' greatCircleᶜ) :=
    ⟨(a, false), ha, rfl⟩
  have h2 : (true : Bool) ∈ Prod.snd '' ((Prod.fst :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool → _) ⁻¹' greatCircleᶜ) :=
    ⟨(a, true), ha, rfl⟩
  exact Bool.false_ne_true (himg.isPreconnected.subsingleton h1 h2)

/-- The identity is a covering of the 3-sphere by itself over the empty link. -/
theorem isBranchedCoveringOverLink_id_empty :
    IsBranchedCoveringOverLink (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  have := locallyConnectedSpace_sphere
  BranchedCover.isBranchedCoveringOverLink_of_finite BranchedCover.isClassicalLink_empty
    continuous_id Function.surjective_id finite_singleton (fun y _ => isEvenlyCovered_id y)
    fun _ hx => hx.elim

end Sphere3
