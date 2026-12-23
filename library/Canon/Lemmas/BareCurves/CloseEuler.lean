/-
The Euler characteristic of a surface that contains most of another one.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.ConvexUnionFinite
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.NoncompactVanishing

/-!
# The Euler characteristic of a surface that contains most of another one

Let a compact surface contain the complement of small discs in another one.  The rest of it has as
many ends as there are discs.  If none of its components is a component of the surface, then none is
compact, each has an end, and its Euler characteristic is at most one.  So the surface has at most
the Euler characteristic of the other one.

## Main results

* `BareCurves.eulerCharacteristic_le_card`: surfaces without compact components.
* `BareCurves.exists_halfDisc`: small discs and half discs.
* `BareCurves.exists_eulerCharacteristic_le`: the comparison.
-/

open AlgebraicTopology Function Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

/-- The Euler characteristic of a connected surface that is not compact is at most one. -/
theorem eulerCharacteristic_le_one (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [ConnectedSpace Y] [NoncompactSpace Y] :
    eulerCharacteristic Y ≤ 1 := by
  have hY (y : Y) : ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 2),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ :=
    ⟨_, _, (chartAt _ y).open_source, mem_chart_source _ y, (chartAt _ y).isOpenEmbedding_restrict⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) Y
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  rw [eulerCharacteristic_eq_sum_range 2 fun n hn => by
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) := by
      rcases hn.eq_or_lt with rfl | hn
      · exact subsingleton_singularHomology_of_noncompactSpace ℤ hY _ ULift.moduleEquiv
      · exact subsingleton_singularHomology_of_lt ℤ hY hn _ ULift.moduleEquiv
    exact bettiNumber_eq_zero_of_subsingleton n _]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bettiNumber_zero_of_pathConnectedSpace,
    Cardinal.one_toNat]
  omega

/-- The components of a surface without compact components have at most the Euler characteristic
one. -/
theorem eulerCharacteristic_component_le_one {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {N : ℕ}
    (hN : IsHomologyFinite Y N) (hc : ∀ y : Y, ¬IsCompact (connectedComponent y))
    (c : ConnectedComponents Y) : IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N ∧
      eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤ 1 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  have hcl : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  refine ⟨IsHomologyFinite.left_of_cover (V := (ConnectedComponents.mk ⁻¹' {c})ᶜ) ?_ hN ?_, ?_⟩
  · rw [hcl.isOpen.interior_eq, hcl.compl.isOpen.interior_eq, union_compl_self]
  · rw [inter_compl_self]
    exact isHomologyFinite_of_isEmpty.mono (Nat.zero_le N)
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    let O : Opens Y := ⟨ConnectedComponents.mk ⁻¹' {(y : ConnectedComponents Y)}, hcl.2⟩
    have h : (O : Set Y) = connectedComponent y := connectedComponents_preimage_singleton
    have : ConnectedSpace O := isConnected_iff_connectedSpace.1 <| by
      rw [h]
      exact isConnected_connectedComponent
    have : NoncompactSpace O := not_compactSpace_iff.1 fun h' =>
      hc y (h ▸ isCompact_iff_compactSpace.2 h')
    exact eulerCharacteristic_le_one O

/-- A surface without compact components has at most the Euler characteristic `k` if each component
meets one of `k` connected sets. -/
theorem eulerCharacteristic_le_card {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {N : ℕ} (hN : IsHomologyFinite Y N)
    (hc : ∀ y : Y, ¬IsCompact (connectedComponent y)) {ι : Type*} (s : Finset ι) (R : ι → Set Y)
    (hR : ∀ i ∈ s, IsPreconnected (R i))
    (hY : ∀ y, ∃ i ∈ s, (connectedComponent y ∩ R i).Nonempty) :
    eulerCharacteristic Y ≤ s.card := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  choose j hj z hz using hY
  obtain ⟨r, hr⟩ := ConnectedComponents.surjective_coe (α := Y) |>.hasRightInverse
  -- different components meet different connected sets
  have hf : Injective fun c : ConnectedComponents Y => (⟨j (r c), hj (r c)⟩ : s) := fun c c' h => by
    have h0 : j (r c) = j (r c') := congrArg Subtype.val h
    have h1 := (hR _ (hj (r c'))).subset_connectedComponent (h0 ▸ (hz (r c)).2) (hz (r c')).2
    rw [← hr c, ← hr c', ConnectedComponents.coe_eq_coe, connectedComponent_eq (hz (r c)).1,
      connectedComponent_eq (hz (r c')).1, connectedComponent_eq h1]
  have := Finite.of_injective _ hf
  have := Fintype.ofFinite (ConnectedComponents Y)
  have key := eulerCharacteristic_component_le_one hN hc
  rw [eulerCharacteristic_eq_sum_components fun c => (key c).1]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun c _ => (key c).2).trans ?_
  have := Fintype.card_le_of_injective _ hf
  simpa using this

/-- A square in the half plane, and the square with half of its side removed. -/
theorem exists_halfPlanes {a : EuclideanSpace ℝ (Fin 2)} (ha : 0 ≤ a 0) {r : ℝ} (hr : 0 < r) :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0 - a 0| < r ∧ |y 1 - a 1| < r ∧ 0 ≤ y 0}
    let C' : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | |y 0 - a 0| ≤ r / 2 ∧ |y 1 - a 1| ≤ r / 2 ∧ 0 ≤ y 0}
    Convex ℝ C ∧ IsHomologyFinite ↥(C \ C') 5 ∧ IsPreconnected (C \ C') := by
  intro C C'
  have hl : ∀ i, IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hC : Convex ℝ C := by
    have h : C = ({y | a 0 - r < y 0} ∩ {y | y 0 < a 0 + r}) ∩
        (({y | a 1 - r < y 1} ∩ {y | y 1 < a 1 + r}) ∩ {y | 0 ≤ y 0}) := by
      ext y
      simp only [C, mem_inter_iff, mem_ofPred_eq, abs_lt]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h5⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h5⟩
    rw [h]
    exact ((convex_halfSpace_gt (hl 0) _).inter (convex_halfSpace_lt (hl 0) _)).inter
      (((convex_halfSpace_gt (hl 1) _).inter (convex_halfSpace_lt (hl 1) _)).inter
        (convex_halfSpace_ge (hl 0) _))
  let O : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![{y | a 0 + r / 2 < y 0}, {y | a 1 + r / 2 < y 1}, {y | y 1 < a 1 - r / 2},
      {y | y 0 < a 0 - r / 2}]
  have hO : C \ C' = O 0 ∩ C ∪ O 1 ∩ C ∪ O 2 ∩ C ∪ O 3 ∩ C := by
    ext y
    simp only [C, C', O, mem_union, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, abs_lt, abs_le,
      Matrix.cons_val]
    constructor
    · rintro ⟨hy, h⟩
      by_contra h'
      exact h ⟨⟨not_lt.1 fun g => h' (Or.inr ⟨by linarith, hy⟩),
        not_lt.1 fun g => h' (Or.inl (Or.inl (Or.inl ⟨by linarith, hy⟩)))⟩,
        ⟨not_lt.1 fun g => h' (Or.inl (Or.inr ⟨by linarith, hy⟩)),
          not_lt.1 fun g => h' (Or.inl (Or.inl (Or.inr ⟨by linarith, hy⟩)))⟩, hy.2.2⟩
    · rintro (((⟨h, hy⟩ | ⟨h, hy⟩) | ⟨h, hy⟩) | ⟨h, hy⟩) <;> refine ⟨hy, fun h' => ?_⟩ <;>
        linarith [h'.1.1, h'.1.2, h'.2.1.1, h'.2.1.2]
  have hOc : ∀ i, Convex ℝ (O i) ∧ IsOpen (O i) := by
    intro i
    fin_cases i
    · exact ⟨convex_halfSpace_gt (hl 0) _, isOpen_lt continuous_const (by fun_prop)⟩
    · exact ⟨convex_halfSpace_gt (hl 1) _, isOpen_lt continuous_const (by fun_prop)⟩
    · exact ⟨convex_halfSpace_lt (hl 1) _, isOpen_lt (by fun_prop) continuous_const⟩
    · exact ⟨convex_halfSpace_lt (hl 0) _, isOpen_lt (by fun_prop) continuous_const⟩
  have hOC := fun i => ((hOc i).1.inter hC).isPreconnected
  refine ⟨hC, ?_, ?_⟩
  · have hu : ⋃ i ∈ (Finset.univ : Finset (Fin 4)), O i ∩ C = C \ C' := by
      rw [hO]
      ext y
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, Fin.exists_fin_succ, mem_union]
      simp [or_assoc]
    exact hu ▸ isHomologyFinite_biUnion_convex_inter hC Finset.univ (fun i _ => (hOc i).2)
      fun i _ => (hOc i).1
  · rw [hO]
    have hx : ∀ s t : ℝ, |s| < r → |t| < r → 0 ≤ a 0 + s →
        (WithLp.toLp 2 ![a 0 + s, a 1 + t] : EuclideanSpace ℝ (Fin 2)) ∈ C := fun s t hs ht h =>
      ⟨by simpa using hs, by simpa using ht, by simpa using h⟩
    have h3 : |3 * r / 4| < r := by rw [abs_of_pos (by linarith)]; linarith
    have h3' : |-(3 * r / 4)| < r := by rwa [abs_neg]
    have h4 : 0 ≤ a 0 + 3 * r / 4 := by linarith
    have h012 : IsPreconnected (O 0 ∩ C ∪ O 1 ∩ C ∪ O 2 ∩ C) := by
      refine .union' ⟨_, Or.inl ⟨?_, hx _ _ h3 h3' h4⟩, ?_, hx _ _ h3 h3' h4⟩
        (.union' ⟨_, ⟨?_, hx _ _ h3 h3 h4⟩, ?_, hx _ _ h3 h3 h4⟩ (hOC 0) (hOC 1)) (hOC 2)
      all_goals simp [O]; linarith
    rcases (O 3 ∩ C).eq_empty_or_nonempty with h | ⟨y, hy, hyC⟩
    · rwa [h, union_empty]
    · have h5 := hx (y 0 - a 0) (3 * r / 4) hyC.1 h3 (by simpa using hyC.2.2)
      refine .union' ⟨_, Or.inl (Or.inr ⟨?_, h5⟩), ?_, h5⟩ h012 (hOC 3)
      · simp [O]; linarith
      · simpa [O] using hy

/-- Small discs and half discs in a surface with boundary. -/
theorem exists_halfDisc {T : Type} [TopologicalSpace T] [T2Space T]
    [ChartedSpace (EuclideanHalfSpace 2) T] (p : T) {N : Set T} (hN : N ∈ 𝓝 p) :
    ∃ D D' : Set T, IsOpen D ∧ IsClosed D' ∧ D' ⊆ D ∧ D ⊆ N ∧ D' ∈ 𝓝 p ∧
      IsHomologyFinite D 1 ∧ eulerCharacteristic D = 1 ∧ IsHomologyFinite ↥(D \ D') 5 ∧
        IsPreconnected (D \ D') := by
  set e := extChartAt (𝓡∂ 2) p
  set a := e p
  have hran : ∀ y, y ∈ range (𝓡∂ 2) ↔ 0 ≤ y 0 := fun y => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  -- a small square
  obtain ⟨r, hr, hrN⟩ : ∃ r > 0, ∀ y : EuclideanSpace ℝ (Fin 2), |y 0 - a 0| < r →
      |y 1 - a 1| < r → 0 ≤ y 0 → y ∈ e.target ∧ e.symm y ∈ N := by
    have h1 : e.symm ⁻¹' N ∈ 𝓝 a := (continuousAt_extChartAt_symm p).preimage_mem_nhds <| by
      rwa [extChartAt_to_inv]
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1
      (inter_mem (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p) (mem_nhdsWithin_of_mem_nhds h1))
    refine ⟨ε / 2, half_pos hε, fun y h0 h1 hy => h ⟨?_, (hran y).2 hy⟩⟩
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hε, Real.dist_eq,
      Real.dist_eq]
    nlinarith [abs_nonneg (y 0 - a 0), abs_nonneg (y 1 - a 1)]
  have ha : 0 ≤ a 0 := (hran a).1 (mem_range_self _)
  obtain ⟨hC, hf, hc⟩ := exists_halfPlanes ha hr
  set C : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0 - a 0| < r ∧ |y 1 - a 1| < r ∧ 0 ≤ y 0}
  set C' : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | |y 0 - a 0| ≤ r / 2 ∧ |y 1 - a 1| ≤ r / 2 ∧ 0 ≤ y 0}
  have hCt : C ⊆ e.target := fun y hy => (hrN y hy.1 hy.2.1 hy.2.2).1
  have hCC : C \ C' ⊆ e.target := sdiff_subset.trans hCt
  have hR : (e.source ∩ e ⁻¹' C) \ (e.source ∩ e ⁻¹' C') = e.source ∩ e ⁻¹' (C \ C') := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.1.2, fun h' => h.2 ⟨h.1.1, h'⟩⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2⟩⟩
  have hC' : C' ⊆ C := fun y hy =>
    ⟨hy.1.trans_lt (half_lt_self hr), hy.2.1.trans_lt (half_lt_self hr), hy.2.2⟩
  have he : ∀ y ∈ e.source, 0 ≤ e y 0 := fun y hy =>
    (hran _).1 (extChartAt_target_subset_range p (e.map_source hy))
  have hcont : ∀ i, Continuous fun y : EuclideanSpace ℝ (Fin 2) => |y i - a i| := fun i => by
    fun_prop
  have hopen : ∀ s, IsOpen (e.source ∩ e ⁻¹' {y | |y 0 - a 0| < s ∧ |y 1 - a 1| < s}) := fun s =>
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      ((isOpen_lt (hcont 0) continuous_const).inter (isOpen_lt (hcont 1) continuous_const))
  refine ⟨e.source ∩ e ⁻¹' C, e.source ∩ e ⁻¹' C', ?_, ?_, fun y hy => ⟨hy.1, hC' hy.2⟩, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · convert hopen r using 1
    ext y
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, he y h.1⟩⟩
  · rw [← e.symm_image_eq_source_inter_preimage (hC'.trans hCt)]
    refine (IsCompact.image_of_continuousOn ?_ ((continuousOn_extChartAt_symm p).mono
      (hC'.trans hCt))).isClosed
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le (hcont 0) continuous_const).inter
      ((isClosed_le (hcont 1) continuous_const).inter (isClosed_le continuous_const
        (g := fun y : EuclideanSpace ℝ (Fin 2) => y 0) (by fun_prop))))
        ((Metric.isBounded_closedBall (x := a) (r := r)).subset fun y hy => ?_)
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_left hr.le,
      Real.dist_eq, Real.dist_eq]
    nlinarith [abs_nonneg (y 0 - a 0), abs_nonneg (y 1 - a 1), hy.1, hy.2.1]
  · rintro y ⟨hy, hyC⟩
    have := (hrN _ hyC.1 hyC.2.1 hyC.2.2).2
    rwa [e.left_inv hy] at this
  · refine mem_of_superset ((hopen (r / 2)).mem_nhds ⟨mem_extChartAt_source p, ?_⟩)
      fun y hy => ⟨hy.1, hy.2.1.le, hy.2.2.le, he y hy.1⟩
    simpa [a] using hr
  · exact (isHomologyFinite_of_convex hC).of_homeomorph
      (SingularHomology.extChartAtHomeomorph (𝓡∂ 2) p hCt).symm
  · have := hC.contractibleSpace ⟨a, by simpa [C] using ⟨hr, ha⟩⟩
    rw [eulerCharacteristic_eq_of_homeomorph (SingularHomology.extChartAtHomeomorph (𝓡∂ 2) p hCt),
      eulerCharacteristic_eq_sum_range 1 fun n hn =>
        have := (isHomologyFinite_of_convex hC).2 n hn
        bettiNumber_eq_zero_of_subsingleton n _]
    simp [bettiNumber_zero_of_pathConnectedSpace]
  · rw [hR]
    exact hf.of_homeomorph (SingularHomology.extChartAtHomeomorph (𝓡∂ 2) p hCC).symm
  · rw [hR, ← e.symm_image_eq_source_inter_preimage hCC]
    exact hc.image _ ((continuousOn_extChartAt_symm p).mono hCC)

/-- **Cutting out an open part and pasting in another one.** -/
theorem eulerCharacteristic_sub_eq {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {A D : Set T} (hA : IsOpen A) (hD : IsOpen D) (hAD : A ∪ D = univ) {g : A → S}
    (hg : IsOpenEmbedding g) {B : Set S} (hB : IsOpen B) (hAB : range g ∪ B = univ)
    (hI : range g ∩ B = g '' (Subtype.val ⁻¹' D)) {N : ℕ} (hT : IsHomologyFinite T N)
    (hS : IsHomologyFinite S N) (hAD' : IsHomologyFinite ↥(A ∩ D) N) :
    IsHomologyFinite B N ∧ eulerCharacteristic S - eulerCharacteristic T =
      eulerCharacteristic B - eulerCharacteristic D := by
  have h1 : interior A ∪ interior D = univ := by rw [hA.interior_eq, hD.interior_eq, hAD]
  have h1' : interior D ∪ interior A = univ := by rwa [union_comm]
  have h2 : interior (range g) ∪ interior B = univ := by
    rw [hg.isOpen_range.interior_eq, hB.interior_eq, hAB]
  have h2' : interior B ∪ interior (range g) = univ := by rwa [union_comm]
  have hfA := IsHomologyFinite.left_of_cover h1 hT hAD'
  have hfD := IsHomologyFinite.left_of_cover h1' hT (by rwa [inter_comm])
  let e : ↥(A ∩ D) ≃ₜ ↥(range g ∩ B) := by
    rw [hI]
    exact (SingularHomology.subspaceHomeomorph (Subtype.val ⁻¹' D : Set A) inter_subset_left
      fun x => ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩).symm.trans (hg.isEmbedding.homeomorphImage _)
  have hI' := hAD'.of_homeomorph e
  have hfB := IsHomologyFinite.left_of_cover h2' hS (by rwa [inter_comm])
  have e1 := (IsHomologyFinite.of_cover A D h1 hfA hfD hAD').2
  have e2 := (IsHomologyFinite.of_cover (range g) B h2
    (hfA.of_homeomorph hg.isEmbedding.toHomeomorph) hfB hI').2
  rw [← eulerCharacteristic_eq_of_homeomorph e, ← eulerCharacteristic_eq_of_homeomorph
    hg.isEmbedding.toHomeomorph] at e2
  exact ⟨hfB, by rw [e1, e2]; ring⟩

/-- A set in an open set is the image of its preimage. -/
theorem image_preimage_opens {Y : Type} [TopologicalSpace Y] {O : Opens Y} {Z : Set Y}
    (h : Z ⊆ O) : Subtype.val '' (Subtype.val ⁻¹' Z : Set O) = Z :=
  (Subtype.image_preimage_coe (O : Set Y) Z).trans (inter_eq_right.2 h)

/-- The trace of a preconnected set on an open set that contains it is preconnected. -/
theorem isPreconnected_preimage_opens {Y : Type} [TopologicalSpace Y] {O : Opens Y} {Z : Set Y}
    (h : Z ⊆ O) (hZ : IsPreconnected Z) : IsPreconnected (Subtype.val ⁻¹' Z : Set O) :=
  IsInducing.subtypeVal.isPreconnected_image.1
    (Eq.subst (motive := IsPreconnected) (image_preimage_opens h).symm hZ)

/-- **Surfaces that contain most of a given one** have at most its Euler characteristic if none of
their components lies over small discs. -/
theorem exists_eulerCharacteristic_le {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] (P : Finset T) {N : Set T} (hN : IsOpen N)
    (hP : ↑P ⊆ N) :
    ∃ W : Set T, IsOpen W ∧ ↑P ⊆ W ∧ ∀ {S : Type} [TopologicalSpace S] [T2Space S]
      [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] (ψ : T → S) (O : Opens T),
        Wᶜ ⊆ O → IsOpenEmbedding (fun p : O => ψ p) →
        (∀ C : Set S, IsClopen C → C.Nonempty → ∃ p ∉ N, ψ p ∈ C) →
          eulerCharacteristic S ≤ eulerCharacteristic T := by
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  choose D D' hD hD' hDD hDN hDp hDf hDχ hRf hRc using fun p : P =>
    exists_halfDisc (p : T) (inter_mem (hN.mem_nhds (hP p.2)) ((hU p).2.mem_nhds (hU p).1))
  have hdD : Pairwise (Function.onFun Disjoint D) := fun p q hpq =>
    (hd p.2 q.2 fun h => hpq (Subtype.ext h)).mono (fun x hx => (hDN p hx).2)
      fun x hx => (hDN q hx).2
  have hclosed : IsClosed (⋃ p, D' p) := isClosed_iUnion_of_finite hD'
  refine ⟨⋃ p, interior (D' p), isOpen_iUnion fun p => isOpen_interior, fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hDp ⟨p, hp⟩)⟩,
      fun {S} _ _ _ _ ψ O hO hψ hS => ?_⟩
  let A : Opens T := ⟨(⋃ p, D' p)ᶜ, hclosed.isOpen_compl⟩
  have hAO : A ≤ O := (compl_subset_compl.2 (iUnion_mono fun p => interior_subset)).trans hO
  let g : A → S := fun p => ψ p
  have hg : IsOpenEmbedding g := hψ.comp (Opens.isOpenEmbedding_of_le hAO)
  have hKA : (⋃ p, D p)ᶜ ⊆ (A : Set T) := compl_subset_compl.2 (iUnion_mono hDD)
  have hK : IsCompact (g '' (Subtype.val ⁻¹' (⋃ p, D p)ᶜ)) := by
    refine IsCompact.image (IsEmbedding.subtypeVal.isCompact_iff.2 ?_) hg.continuous
    rw [image_preimage_opens hKA]
    exact (isOpen_iUnion hD).isClosed_compl.isCompact
  let B : Opens S := ⟨(g '' (Subtype.val ⁻¹' (⋃ p, D p)ᶜ))ᶜ, hK.isClosed.isOpen_compl⟩
  have hI : range g ∩ B = g '' (Subtype.val ⁻¹' ⋃ p, D p) := by
    ext s
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, by_contra fun h => ha ⟨a, h, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, fun ⟨b, hb, h⟩ => hb (hg.injective h ▸ ha)⟩
  obtain ⟨N₁, hN₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) T
  obtain ⟨N₂, hN₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S
  obtain ⟨N₃, -, hN₃, -⟩ := exists_isHomologyFinite_of_parts (fun p => D p \ D' p)
    (fun p => (hD p).sdiff (hD' p)) (fun p q hpq => (hdD hpq).mono sdiff_subset sdiff_subset)
      Finset.univ fun p _ => hRf p
  obtain ⟨-, -, -, hχ⟩ := exists_isHomologyFinite_of_parts D hD hdD Finset.univ fun p _ => hDf p
  have hRA : ∀ p, D p \ D' p ⊆ (A : Set T) := fun p x hx hx' => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx'
    obtain rfl : p = q := by_contra fun h => disjoint_left.1 (hdD h) hx.1 (hDD q hq)
    exact hx.2 hq
  have hAD : (A : Set T) ∩ ⋃ p, D p = ⋃ p ∈ Finset.univ, D p \ D' p := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_inter_iff, mem_iUnion]
    exact ⟨fun ⟨hx, p, hp⟩ => ⟨p, hp, fun h => hx (mem_iUnion.2 ⟨p, h⟩)⟩,
      fun ⟨p, hp⟩ => ⟨hRA p hp, p, hp.1⟩⟩
  obtain ⟨hB, h⟩ := eulerCharacteristic_sub_eq (N := max N₁ (max N₂ N₃)) A.2 (isOpen_iUnion hD)
    (eq_univ_of_forall fun x => (em (x ∈ A)).imp_right fun hx => iUnion_mono hDD (not_not.1 hx)) hg
      B.2 (eq_univ_of_forall fun x => (em (x ∈ B)).symm.imp_left fun hx =>
        image_subset_range _ _ (not_not.1 hx)) hI (hN₁.mono (by simp)) (hN₂.mono (by simp))
          (hAD ▸ hN₃.mono (by simp))
  rw [show ⋃ p ∈ (Finset.univ : Finset P), D p = ⋃ p, D p by simp] at hχ
  simp only [hχ, hDχ, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) B
  -- the components of `B` are not closed
  have hC : ∀ y : B, ¬IsClosed (Subtype.val '' connectedComponent y : Set S) := fun y hy => by
    obtain ⟨p, hp, ⟨b, -, hb⟩⟩ := hS _
      ⟨hy, B.isOpenEmbedding'.isOpenMap _ isOpen_connectedComponent⟩
        ⟨y, y, mem_connectedComponent, rfl⟩
    have hp' : p ∉ ⋃ p, D p := fun h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact hp (hDN q hq).1
    exact b.2 ⟨⟨p, hKA hp'⟩, hp', hb.symm⟩
  have hle := eulerCharacteristic_le_card (Y := B) hB (fun y hy => hC y
    (hy.image continuous_subtype_val).isClosed) Finset.univ
      (fun p => Subtype.val ⁻¹' (g '' (Subtype.val ⁻¹' (D p \ D' p)))) (fun p _ => ?_) fun y => ?_
  · have h' : eulerCharacteristic S - eulerCharacteristic T = eulerCharacteristic B - _ := h
    linarith
  · have hRB : g '' (Subtype.val ⁻¹' (D p \ D' p)) ⊆ B := by
      refine subset_trans ?_ (hI.ge.trans inter_subset_right)
      exact image_mono (preimage_mono fun x hx => mem_iUnion.2 ⟨p, hx.1⟩)
    exact isPreconnected_preimage_opens hRB ((isPreconnected_preimage_opens (hRA p) (hRc p)).image _
      hg.continuous.continuousOn)
  · obtain ⟨x, hx, hx'⟩ := not_subset.1 fun h => hC y (isClosed_of_closure_subset h)
    have hxB : x ∉ B := fun hxB => hx' ⟨⟨x, hxB⟩, by
      rw [← (isClosed_connectedComponent (x := y)).closure_eq, closure_subtype]
      exact hx, rfl⟩
    obtain ⟨_, hs, b, hb, rfl⟩ := mem_closure_iff.1 hx _ hg.isOpen_range
      (image_subset_range _ _ (not_not.1 hxB))
    obtain ⟨a, ha, hab⟩ := hI.le ⟨hs, b.2⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 ha
    exact ⟨p, Finset.mem_univ p, b, hb, a, ⟨hp, fun h => a.2 (mem_iUnion.2 ⟨p, h⟩)⟩, hab⟩

end BareCurves
