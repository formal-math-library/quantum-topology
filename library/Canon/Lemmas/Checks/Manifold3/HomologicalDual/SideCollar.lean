/-
Two-sided collars of subsets with an open set on either side.
-/
import Canon.Lemmas.Checks.DualSurface.Crossings
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Two-sided collars from local ones

Let `S` be a closed subset of a compact space `N`, and let `A` and `B` be disjoint open sets that
lie on the two sides of `S`: near each of its points `S` is a coordinate hyperplane, with `A` on the
positive and `B` on the negative side.  Then `S` has a two-sided collar.  The space `N` may have a
boundary that `S` meets; the hyperplane is then perpendicular to it.

The set `S` is closed in the complement of `B`, where it has a collar by Connelly's argument, which
puts it together from finitely many local ones (`TopManifold.IsCollarChart.exists_homeomorph`).  The
complement of `A` gives the other half of the two-sided collar.

## Main results

* `Checks.HomologicalDual.exists_collar_of_isCollarChart`: a closed subset that has a chart along it
  at each of its points has a collar.
* `Checks.HomologicalDual.exists_isTwoSidedCollar_of_sides`: the two-sided collar.
-/

open Set Topology TopManifold
open scoped unitInterval Manifold

namespace Checks.HomologicalDual

section Collar

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Y : Set X}

/-- A closed subset of a compact space that has a chart along it at each of its points has a
collar. -/
theorem exists_collar_of_isCollarChart [CompactSpace X] (hY : IsClosed Y)
    (h : ∀ x ∈ Y, ∃ (B W C : Set X) (c : X × ℝ → X), IsOpen W ∧ x ∈ W ∧ IsCollarChart Y B W C c) :
    ∃ k : ↥Y × I → X, Continuous k ∧ Function.Injective k ∧ (∀ y, k (y, 0) = y) ∧
      range k ∈ 𝓝ˢ Y := by
  have hsmall : ∀ x ∈ Y, ∃ (B W C : Set X) (c : X × ℝ → X) (φ : C(X, ℝ)),
      IsCollarChart Y B W C c ∧ (∀ z ∉ W, φ z = 0) ∧ (∀ z, 0 ≤ φ z) ∧ ∀ᶠ z in 𝓝 x, φ z = 1 := by
    intro x hx
    obtain ⟨B, W, C, c, hW, hxW, h⟩ := h x hx
    obtain ⟨t, ht, htc, htW⟩ := exists_mem_nhds_isClosed_subset (hW.mem_nhds hxW)
    obtain ⟨φ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl htc
      (disjoint_compl_left.mono_right htW)
    exact ⟨B, W, C, c, φ, h, fun z hz => h0 hz, fun z => (h01 z).1,
      Filter.mem_of_superset ht fun z hz => h1 hz⟩
  choose! B W C c φ hchart hφ0 hφ01 hφ1 using hsmall
  obtain ⟨t, htY, ht⟩ := hY.isCompact.elim_nhds_subcover (fun x => {z | φ x z = 1}) hφ1
  classical
  set w : Finset X → X → ℝ := fun s z => -max 0 (1 - ∑ i ∈ s, φ i z) with hw
  have hwc : ∀ s, Continuous (w s) := fun s => (continuous_const.max (continuous_const.sub
    (continuous_finsetSum _ fun i _ => (φ i).continuous))).neg
  have hw0 : ∀ s z, w s z ≤ 0 := fun s z => neg_nonpos.2 (le_max_left _ _)
  have step : ∀ s ⊆ t, ∃ e : underGraph Y (w ∅) ≃ₜ underGraph Y (w s),
      ∀ z : underGraph Y (w ∅), z.1.1 ∈ Y → z.1.2 = w ∅ z.1.1 → (e z).1 = (z.1.1, w s z.1.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨Homeomorph.refl _, fun z _ hz => Prod.ext rfl hz⟩
    | insert i s his ih =>
      intro hst
      obtain ⟨e, he⟩ := ih fun j hj => hst (Finset.mem_insert_of_mem hj)
      have hi : i ∈ Y := htY i (hst (Finset.mem_insert_self i s))
      obtain ⟨e', he', -⟩ := (hchart i hi).exists_homeomorph hY (hwc s) (hwc (insert i s))
        (hw0 s) (hw0 _) fun y hy => by simp [hw, Finset.sum_insert his, hφ0 i hi y hy.2]
      refine ⟨e.trans e', fun z hzY hz => ?_⟩
      have h1 := he z hzY hz
      show (e' (e z)).1 = _
      rw [he' (e z) (by rw [h1]; exact hzY) (by rw [h1]), h1]
  obtain ⟨e, he⟩ := step t Finset.Subset.rfl
  have hwt : ∀ y ∈ Y, w t y = 0 := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    have h1 : 1 ≤ ∑ j ∈ t, φ j y := by
      rw [← (show φ i y = 1 from hyi)]
      exact Finset.single_le_sum (fun j hj => hφ01 j (htY j hj) y) hi
    simp [hw, max_eq_left (sub_nonpos.2 h1)]
  have hflat : ∀ z ∈ underGraph Y (w t), z.2 = 0 := by
    rintro z (hz | ⟨hzY, hz1, hz2⟩)
    · exact hz
    · exact le_antisymm hz2 (hwt _ hzY ▸ hz1)
  let p : underGraph Y (w t) ≃ₜ X :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, 0), Or.inl rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (hflat _ z.2).symm)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  have hw1 : ∀ z, w ∅ z = -1 := fun z => by simp [hw]
  let k₀ : ↥Y × I → underGraph Y (w ∅) := fun q =>
    ⟨(q.1, (q.2 : ℝ) - 1), Or.inr ⟨q.1.2, by rw [hw1]; linarith [q.2.2.1], by linarith [q.2.2.2]⟩⟩
  have hk₀ : Continuous k₀ := by fun_prop
  have hinj : Function.Injective k₀ := fun q q' h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
  have hk0 : ∀ y, p (e (k₀ (y, 0))) = y := fun y => by
    show (e (k₀ (y, 0))).1.1 = y
    rw [he _ y.2 (by simp [k₀, hw1])]
  refine ⟨fun q => p (e (k₀ q)), by fun_prop, p.injective.comp (e.injective.comp hinj), hk0,
    mem_nhdsSet_iff_exists.2 ⟨e.trans p '' {z | z.1.2 < 0}, (e.trans p).isOpenMap _
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const),
      fun y hy => ⟨k₀ (⟨y, hy⟩, 0), by simp [k₀], hk0 ⟨y, hy⟩⟩, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z.1.2 < 0 := hz
  obtain ⟨hzY, hz1, -⟩ := z.2.resolve_left hz'.ne
  rw [hw1] at hz1
  exact ⟨(⟨z.1.1, hzY⟩, ⟨z.1.2 + 1, by linarith, by linarith⟩),
    congrArg (e.trans p) (Subtype.ext (Prod.ext rfl (by simp [k₀])))⟩

/-- A product of a compact space with the interval that fills a neighbourhood of a point of `Y` and
meets `Y` in its lower end gives a chart along `Y` at this point. -/
theorem exists_isCollarChart_of_product {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {j : P × I → X} (hj : Continuous j) (hinj : Function.Injective j)
    (hY : ∀ q, j q ∈ Y ↔ q.2 = 0) {x : X} (hx : x ∈ Y) (hxj : range j ∈ 𝓝 x) :
    ∃ (B W C : Set X) (c : X × ℝ → X), IsOpen W ∧ x ∈ W ∧ IsCollarChart Y B W C c := by
  obtain ⟨⟨p₀, r₀⟩, rfl⟩ := mem_of_mem_nhds hxj
  obtain rfl : r₀ = 0 := (hY _).1 hx
  have : Nonempty (P × I) := ⟨(p₀, 0)⟩
  obtain ⟨U, J, hU, hpU, hJ, hJ0, hUJ⟩ := mem_nhds_prod_iff'.1
    (hj.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hxj))
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ 0 hJ0
  set η := min ε 1
  have hη : 0 < η := lt_min hε one_pos
  have hsc : ∀ r ∈ Icc (0 : ℝ) 1, η * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨mul_nonneg hη.le hr.1, mul_le_one₀ (min_le_right _ _) hr.1 hr.2⟩
  set D : Set (P × I) := U ×ˢ {r : I | (r : ℝ) < η}
  have hDj : D ⊆ j ⁻¹' interior (range j) := fun q hq => hUJ ⟨hq.1, hεJ <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg q.2.2.1]
    exact lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
  obtain ⟨O, hO, hOD⟩ := (hj.isClosedEmbedding hinj).isInducing.isOpen_iff.1
    (hU.prod (isOpen_lt continuous_subtype_val continuous_const) : IsOpen D)
  have hDO : j '' D = O ∩ interior (range j) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hOD.superset hq, hDj hq⟩
    · rintro ⟨hyO, hy⟩
      obtain ⟨q, rfl⟩ := interior_subset hy
      exact ⟨q, hOD.subset hyO, rfl⟩
  have hW : IsOpen (j '' D) := hDO ▸ hO.inter isOpen_interior
  set c : X × ℝ → X := fun q => j ((Function.invFun j q.1).1, projIcc 0 1 zero_le_one (η * q.2))
  have hcj : ∀ p r, c (j (p, 0), r) = j (p, projIcc 0 1 zero_le_one (η * r)) := fun p r => by
    simp only [c, Function.leftInverse_invFun hinj (p, 0)]
  have hc : ∀ p r (hr : r ∈ Icc (0 : ℝ) 1), c (j (p, 0), r) = j (p, ⟨η * r, hsc r hr⟩) :=
    fun p r hr => by rw [hcj, projIcc_of_mem]
  refine ⟨range fun p => j (p, 0), j '' D, j '' D, c, hW, ⟨(p₀, 0), ⟨hpU, hη⟩, rfl⟩,
    isCompact_range (by fun_prop), ?_, ?_, ?_, ?_, ?_, ?_, hW, fun z => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact (hY _).2 rfl
  · rintro _ ⟨hy, ⟨p, r⟩, -, rfl⟩
    obtain rfl : r = 0 := (hY _).1 hy
    exact ⟨p, rfl⟩
  · refine (continuousOn_image_of_isCompact (isCompact_univ (X := P × I)) (F := c)
      (P := fun q => (j (q.1, 0), (q.2 : ℝ))) (by fun_prop) ?_).mono ?_
    · rw [show c ∘ (fun q : P × I => (j (q.1, 0), (q.2 : ℝ))) =
        fun q => j (q.1, projIcc 0 1 zero_le_one (η * q.2)) from funext fun q => hcj _ _]
      fun_prop
    · rintro ⟨_, r⟩ ⟨⟨p, rfl⟩, hr⟩
      exact ⟨(p, ⟨r, hr⟩), mem_univ _, rfl⟩
  · rintro ⟨_, r⟩ ⟨⟨p, rfl⟩, hr⟩ ⟨_, r'⟩ ⟨⟨p', rfl⟩, hr'⟩ h
    rw [hc _ _ hr, hc _ _ hr'] at h
    obtain ⟨rfl, h⟩ := Prod.mk_inj.1 (hinj h)
    exact Prod.ext rfl (mul_left_cancel₀ hη.ne' (congrArg Subtype.val h))
  · rintro _ ⟨p, rfl⟩
    rw [hc _ _ ⟨le_rfl, zero_le_one⟩]
    exact congrArg (fun r => j (p, r)) (Subtype.ext (mul_zero η))
  · rintro _ ⟨p, rfl⟩ r hr h
    rw [hc _ _ hr, hY] at h
    exact (mul_eq_zero.1 (congrArg Subtype.val h)).resolve_left hη.ne'
  · rintro ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩
    have hr' : (r : ℝ) / η ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg r.2.1 hη.le, (div_lt_one hη).2 hr⟩
    refine ⟨j (p, 0), ⟨⟨p, rfl⟩, (p, 0), ⟨hp, hη⟩, rfl⟩, r / η, hr', ?_⟩
    rw [hc _ _ ⟨hr'.1, hr'.2.le⟩]
    exact congrArg (fun r => j (p, r)) (Subtype.ext (mul_div_cancel₀ _ hη.ne'))
  · rintro ⟨_, ⟨⟨p, rfl⟩, q, hq, hqp⟩, r, hr, rfl⟩
    obtain rfl := hinj hqp
    rw [hc _ _ ⟨hr.1, hr.2.le⟩]
    exact ⟨(p, ⟨η * r, hsc r ⟨hr.1, hr.2.le⟩⟩), ⟨hq.1, mul_lt_of_lt_one_right hη hr.2⟩, rfl⟩

end Collar

/-- Let `S` be a level `0` near each of its points, the points of the open set `B` having the levels
of sign opposite to `s`.  Then `S` has a collar in the complement of `B`.  It can be chosen in a
closed set `D` that contains the product charts. -/
theorem exists_collar_of_side {L N : Type*} [TopologicalSpace L] [LocallyCompactSpace L]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] {S B D : Set N} (hS : IsClosed S)
    (hB : IsOpen B) (hD : IsClosed D) {s : ℝ} (hs : |s| = 1)
    (h : ∀ x ∈ S, ∃ ψ : OpenPartialHomeomorph N (L × ℝ), x ∈ ψ.source ∧ ψ.source ⊆ D ∧
      ∀ y ∈ ψ.source, (y ∈ S ↔ (ψ y).2 = 0) ∧ (y ∈ B ↔ s * (ψ y).2 < 0)) :
    ∃ k : ↥S × I → N, Continuous k ∧ Function.Injective k ∧ (∀ y, k (y, 0) = y) ∧
      (∀ q, k q ∈ D \ B) ∧ range k ∪ B ∈ 𝓝ˢ S := by
  have hs2 : ∀ t, s * (s * t) = t := fun t => by rw [← mul_assoc, ← abs_mul_abs_self, hs]; ring
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have hSX : S ⊆ D \ B := fun x hx => by
    obtain ⟨ψ, hxψ, hψD, hψ⟩ := h x hx
    refine ⟨hψD hxψ, fun hxB => ?_⟩
    have h1 := (hψ x hxψ).2.1 hxB
    rw [(hψ x hxψ).1.1 hx, mul_zero] at h1
    exact h1.false
  have : CompactSpace ↥(D \ B) := isCompact_iff_compactSpace.1 (hD.sdiff hB).isCompact
  obtain ⟨k, hk, hinj, hk0, hkn⟩ := exists_collar_of_isCollarChart (X := ↥(D \ B))
    (hS.preimage continuous_subtype_val) fun x hx => by
      obtain ⟨ψ, hxψ, hψD, hψ⟩ := h x hx
      have h0 : ψ x = ((ψ x).1, 0) := Prod.ext rfl ((hψ x hxψ).1.1 hx)
      obtain ⟨U, J, hU, hxU, hJ, hJ0, hUJ⟩ :=
        mem_nhds_prod_iff'.1 (h0 ▸ ψ.open_target.mem_nhds (ψ.map_source hxψ))
      obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hxU
      obtain ⟨ε, hε, hεJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds hJ0)
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have ht : ∀ q : K × I, ((q.1 : L), s * (ε * q.2)) ∈ ψ.target := fun q =>
        hUJ ⟨hKU q.1.2, hεJ <| by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, hs, one_mul,
            abs_of_nonneg (mul_nonneg hε.le q.2.2.1)]
          exact mul_le_of_le_one_right hε.le q.2.2.2⟩
      have hq : ∀ q : K × I, ψ.symm (q.1, s * (ε * q.2)) ∈ D \ B := fun q => by
        refine ⟨hψD (ψ.map_target (ht q)), fun hq => ?_⟩
        have h1 := (hψ _ (ψ.map_target (ht q))).2.1 hq
        rw [ψ.right_inv (ht q), hs2] at h1
        exact h1.not_ge (mul_nonneg hε.le q.2.2.1)
      refine exists_isCollarChart_of_product (j := fun q : K × I => ⟨_, hq q⟩)
        ((ψ.continuousOn_symm.comp_continuous (by fun_prop) ht).subtype_mk _) (fun q q' hqq => ?_)
        (fun q => ?_) hx ?_
      · obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (ψ.symm.injOn (ht q) (ht q') (congrArg Subtype.val hqq))
        exact Prod.ext (Subtype.ext h1)
          (Subtype.ext (mul_left_cancel₀ hε.ne' (mul_left_cancel₀ hs0 h2)))
      · refine (hψ _ (ψ.map_target (ht q))).1.trans ?_
        rw [ψ.right_inv (ht q)]
        exact ⟨fun h1 => Subtype.ext
          ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hs0)).resolve_left hε.ne'),
          fun h1 => by rw [h1, Icc.coe_zero, mul_zero, mul_zero]⟩
      · have hO := ψ.isOpen_inter_preimage
          (isOpen_interior.prod (isOpen_Ioo (a := -ε) (b := ε)) : IsOpen (interior K ×ˢ _))
        refine Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds
          ⟨hxψ, hxK, h0 ▸ ⟨neg_lt_zero.2 hε, hε⟩⟩) fun y hy => ?_
        obtain ⟨hyψ, hyK, hyε⟩ := hy
        have hy0 : 0 ≤ s * (ψ y).2 := not_lt.1 fun h' => y.2.2 ((hψ _ hyψ).2.2 h')
        have hy1 : s * (ψ y).2 ≤ ε := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hs, one_mul]
          exact abs_le.2 ⟨hyε.1.le, hyε.2.le⟩
        refine ⟨(⟨(ψ y).1, interior_subset hyK⟩,
          ⟨s * (ψ y).2 / ε, div_nonneg hy0 hε.le, (div_le_one hε).2 hy1⟩), Subtype.ext ?_⟩
        show ψ.symm ((ψ y).1, s * (ε * (s * (ψ y).2 / ε))) = y
        rw [mul_div_cancel₀ _ hε.ne', hs2, Prod.mk.eta, ψ.left_inv hyψ]
  obtain ⟨O, hO, hYO, hOk⟩ := mem_nhdsSet_iff_exists.1 hkn
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hO
  refine ⟨fun q => k (⟨⟨q.1, hSX q.1.2⟩, q.1.2⟩, q.2), by fun_prop, fun q q' hqq => ?_, fun y =>
    congrArg Subtype.val (hk0 _), fun q => (k _).2, mem_nhdsSet_iff_exists.2 ⟨V ∩ interior D,
      hV.inter isOpen_interior, fun y hy => ⟨hYO (a := ⟨y, hSX hy⟩) hy, ?_⟩, fun y hy => ?_⟩⟩
  · have h1 := Prod.mk_inj.1 (hinj (Subtype.ext hqq))
    exact Prod.ext (Subtype.ext (congrArg (fun z => (z.1.1 : N)) h1.1)) h1.2
  · obtain ⟨ψ, hyψ, hψD, -⟩ := h y hy
    exact mem_interior.2 ⟨_, hψD, ψ.open_source, hyψ⟩
  · by_cases hyB : y ∈ B
    · exact Or.inr hyB
    · obtain ⟨q, hq⟩ := hOk (a := ⟨y, interior_subset hy.2, hyB⟩) hy.1
      exact Or.inl ⟨(⟨q.1.1, q.1.2⟩, q.2), congrArg Subtype.val hq⟩

/-- **The collar of a subset with two sides.**  Let `A` and `B` be disjoint open sets in a compact
space.  A closed subset that is near each of its points a coordinate plane, with `A` on the positive
and `B` on the negative side, has a two-sided collar. -/
theorem exists_isTwoSidedCollar_of_sides {N : Type*} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] {S A B : Set N} (hS : IsClosed S) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B)
    (h : ∀ x ∈ S, ∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S ↔ (Φ y).1 2 = 0) ∧ (y ∈ A ↔ 0 < (Φ y).1 2) ∧
        (y ∈ B ↔ (Φ y).1 2 < 0)) :
    ∃ c : ↥S × ℝ → N, DualSurface.IsTwoSidedCollar c := by
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  obtain ⟨U, hU, hSU, hUD⟩ := normal_exists_closure_subset hS
    (isOpen_interior (s := S ∪ A ∪ B)) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
      refine mem_interior.2 ⟨_, fun y hy => ?_, Φ.open_source, hxΦ⟩
      rcases lt_trichotomy ((Φ y).1 2) 0 with h1 | h1 | h1
      · exact Or.inr ((hΦ y hy).2.2.2 h1)
      · exact Or.inl (Or.inl ((hΦ y hy).1.2 h1))
      · exact Or.inl (Or.inr ((hΦ y hy).2.1.2 h1))
  have hψ : ∀ x ∈ S, ∃ ψ : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ), x ∈ ψ.source ∧
      ψ.source ⊆ closure U ∧ ∀ y ∈ ψ.source, (y ∈ S ↔ (ψ y).2 = 0) ∧ (y ∈ A ↔ 0 < (ψ y).2) ∧
        (y ∈ B ↔ (ψ y).2 < 0) := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
    exact ⟨(Φ.restrOpen U hU).transHomeomorph
      (Manifold.halfSpaceProdReal (k := 2) (n := 3) finSumFinEquiv rfl).symm, ⟨hxΦ, hSU hx⟩,
      fun y hy => subset_closure hy.2, fun y hy => hΦ y hy.1⟩
  obtain ⟨k, hk, hki, hk0, hkB, hkn⟩ := exists_collar_of_side (s := 1) hS hB isClosed_closure
    (by simp) fun x hx => (hψ x hx).imp fun ψ h => ⟨h.1, h.2.1, fun y hy => ⟨(h.2.2 y hy).1, by
      simpa using (h.2.2 y hy).2.2⟩⟩
  obtain ⟨l, hl, hli, hl0, hlA, hln⟩ := exists_collar_of_side (s := -1) hS hA isClosed_closure
    (by simp) fun x hx => (hψ x hx).imp fun ψ h => ⟨h.1, h.2.1, fun y hy => ⟨(h.2.2 y hy).1, by
      simpa using (h.2.2 y hy).2.1⟩⟩
  have hlB : ∀ y (t : I), t ≠ 0 → l (y, t) ∈ B := fun y t ht => by
    rcases interior_subset (hUD (hlA (y, t)).1) with (h1 | h1) | h1
    · exact (ht (Prod.mk_inj.1 (hli (hl0 ⟨_, h1⟩))).2.symm).elim
    · exact ((hlA _).2 h1).elim
    · exact h1
  let b : ↥S × Icc (-1 : ℝ) 1 → N := fun q => if 0 ≤ (q.2 : ℝ) then
    k (q.1, projIcc 0 1 zero_le_one q.2) else l (q.1, projIcc 0 1 zero_le_one (-q.2))
  have hb : Continuous b := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
      fun q hq => ?_
    rw [← hq, neg_zero, projIcc_left]
    exact (hk0 _).trans (hl0 _).symm
  have hbk : ∀ y t (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ∈ Icc (-1 : ℝ) 1),
      b (y, ⟨t, ht'⟩) = k (y, ⟨t, ht⟩) := fun y t ht ht' => by
    simp only [b, if_pos ht.1, projIcc_of_mem zero_le_one ht]
  have hbl : ∀ y t (ht : t ∈ Icc (0 : ℝ) 1) (ht' : -t ∈ Icc (-1 : ℝ) 1),
      b (y, ⟨-t, ht'⟩) = l (y, ⟨t, ht⟩) := fun y t ht ht' => by
    rcases ht.1.eq_or_lt with rfl | h0
    · exact (hbk y (-0) (by simp) ht').trans (by simpa using (hk0 y).trans (hl0 y).symm)
    · simp only [b, if_neg (not_le.2 (neg_lt_zero.2 h0)), neg_neg, projIcc_of_mem zero_le_one ht]
  have hbq : ∀ q, (∃ t : I, (q.2 : ℝ) = t ∧ b q = k (q.1, t)) ∨
      ∃ t : I, t ≠ 0 ∧ (q.2 : ℝ) = -t ∧ b q = l (q.1, t) := by
    rintro ⟨y, t, ht⟩
    rcases le_or_gt 0 t with h0 | h0
    · exact Or.inl ⟨⟨t, h0, ht.2⟩, rfl, hbk _ _ _ _⟩
    · obtain ⟨r, rfl⟩ : ∃ r, t = -r := ⟨-t, (neg_neg t).symm⟩
      exact Or.inr ⟨⟨r, by linarith, by linarith [ht.1]⟩,
        fun h => h0.ne (neg_eq_zero.2 (congrArg Subtype.val h)), rfl, hbl _ _ _ _⟩
  have hbi : Function.Injective b := fun q q' hqq => by
    rcases hbq q with ⟨t, ht, h1⟩ | ⟨t, h0, ht, h1⟩ <;>
      rcases hbq q' with ⟨t', ht', h1'⟩ | ⟨t', h0', ht', h1'⟩ <;> rw [h1, h1'] at hqq
    · obtain ⟨h2, rfl⟩ := Prod.mk_inj.1 (hki hqq)
      exact Prod.ext h2 (Subtype.ext (ht.trans ht'.symm))
    · exact ((hkB _).2 (hqq ▸ hlB _ _ h0')).elim
    · exact ((hkB _).2 (hqq ▸ hlB _ _ h0)).elim
    · obtain ⟨h2, rfl⟩ := Prod.mk_inj.1 (hli hqq)
      exact Prod.ext h2 (Subtype.ext (ht.trans ht'.symm))
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨c, hc, hc0⟩ := Manifold3.exists_isOpenEmbedding_real_of_bicollarNhd hS.isCompact
    (hb.isClosedEmbedding hbi).isEmbedding (fun x t ht => by
      obtain ⟨t, ht'⟩ := t
      obtain rfl : t = 0 := ht
      exact (hbk x 0 ⟨le_rfl, zero_le_one⟩ ht').trans (hk0 x)) (by
      filter_upwards [hkn, hln] with y hyk hyl
      rcases hyk with ⟨⟨x, t⟩, rfl⟩ | hyB
      · exact ⟨(x, ⟨t, by linarith [t.2.1], t.2.2⟩), hbk x t t.2 _⟩
      · obtain ⟨⟨x, t⟩, rfl⟩ := hyl.resolve_right fun hyA => hAB.notMem_of_mem_left hyA hyB
        exact ⟨(x, ⟨-t, by linarith [t.2.2], by linarith [t.2.1]⟩), hbl x t t.2 _⟩)
  exact ⟨c, hc, hc0⟩

end Checks.HomologicalDual
