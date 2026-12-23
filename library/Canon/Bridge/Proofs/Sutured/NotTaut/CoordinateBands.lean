/-
The bands of a coordinate across the annuli and the levels that bound the zeros of a sided height.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Cut
import Canon.Bridge.Proofs.Sutured.NotTaut.UpperPart

/-!
# Bands of the coordinate

Between two levels inside the open annuli a coordinate has one product band in each annulus.  The
boundary zeros of a sided height lie between two such levels, and these levels cut it.

## Main results

* `Sutured.NotTaut.IsCoordinate.hasEulerChar_band_part`: parts of a band have Euler
  characteristic zero.
* `Sutured.NotTaut.IsCoordinate.exists_cuts`: the two cuts of a sided height.
-/

open Set Filter Function Manifold Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- Where a function on an interval changes from negative to positive, the initial segment where
it is not positive leads to a zero. -/
theorem exists_first_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ τ ∈ Icc a b, f τ = 0 ∧ ∀ s ∈ Icc a τ, f s ≤ 0 := by
  have hclosed : IsClosed {s ∈ Icc a b | 0 ≤ f s} :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbdd : BddBelow {s ∈ Icc a b | 0 ≤ f s} := ⟨a, fun s hs => hs.1.1⟩
  have hmem := hclosed.csInf_mem ⟨b, right_mem_Icc.2 hab, hb.le⟩ hbdd
  set τ := sInf {s ∈ Icc a b | 0 ≤ f s}
  have hlt : ∀ s ∈ Ico a τ, f s < 0 := fun s hs => by
    by_contra! hnn
    exact (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hnn⟩).not_gt hs.2
  have hτ : f τ = 0 := by
    refine le_antisymm ?_ hmem.2
    by_contra! hpos
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hmem.1.1
      (hf.mono (Icc_subset_Icc le_rfl hmem.1.2))
      (show (0 : ℝ) ∈ Icc (f a) (f τ) from ⟨ha.le, hpos.le⟩)
    rcases hs.2.eq_or_lt with h | h
    · exact hpos.ne' (h ▸ hs0)
    · exact (hlt s ⟨hs.1, h⟩).ne hs0
  exact ⟨τ, hmem.1, hτ, fun s hs => hs.2.eq_or_lt.elim (fun h => h ▸ hτ.le)
    fun h => (hlt s ⟨hs.1, h⟩).le⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {T : (𝓡∂ 3).boundary M → ℝ}

namespace IsCoordinate

variable (hT : IsCoordinate γ T)
include hT

/-- A point with coordinate strictly inside the interval is in an open annulus. -/
theorem exists_eq_collar (hγ : γ.IsBalanced) {y : (𝓡∂ 3).boundary M} (hy : T y ∈ Ioo (-1 : ℝ) 1) :
    ∃ i z, γ.collarToBoundary i (z, T y) = y := by
  rcases hT.cases (tori_eq_empty hγ) y with h | h | ⟨i, z, t, -, h, ht⟩
  · linarith [h.1, hy.2]
  · linarith [h.1, hy.1]
  · exact ⟨i, z, by rw [ht]; exact h⟩

/-- Inside the open annuli the coordinate is regular. -/
theorem mfderiv_ne_zero (hγ : γ.IsBalanced) {y : (𝓡∂ 3).boundary M}
    (hy : T y ∈ Ioo (-1 : ℝ) 1) : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T y ≠ 0 := by
  obtain ⟨i, z, hyc⟩ := hT.exists_eq_collar hγ hy
  set t := T y
  intro h0
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => γ.collarToBoundary i (z, s)) t :=
    ((γ.contMDiff_collarToBoundary i (z, t)).mdifferentiableAt (by simp)).comp t
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hev : T ∘ (fun s : ℝ => γ.collarToBoundary i (z, s)) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioo_mem_nhds (show -(3 / 2 : ℝ) < t by linarith [hy.1])
      (show t < 3 / 2 by linarith [hy.2])] with s hs
    exact hT.apply_collar_of_abs_le i z (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
  have hchain := mfderiv_comp_apply t
    ((hT.contMDiff (γ.collarToBoundary i (z, t))).mdifferentiableAt (by simp)) hj (1 : ℝ)
  rw [hev.mfderiv_eq, mfderiv_id, hyc, h0] at hchain
  exact one_ne_zero (α := ℝ) hchain

/-- Each part closed and open in a band has Euler characteristic zero. -/
theorem hasEulerChar_band_part (hγ : γ.IsBalanced) {a b : ℝ} (ha : -1 < a) (hab : a ≤ b)
    (hb : b < 1) {V : Set ((𝓡∂ 3).boundary M)} (hV : V ⊆ {y | T y ∈ Icc a b})
    (hVc : IsClopen (Subtype.val ⁻¹' V : Set {y | T y ∈ Icc a b})) : Canon.HasEulerChar V 0 := by
  classical
  set B := {y | T y ∈ Icc a b}
  have habs : ∀ t ∈ Icc a b, |t| ≤ 3 / 2 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let f : Fin γ.numAnnuli → Circle × Icc a b → B := fun i p => ⟨γ.collarToBoundary i (p.1, p.2),
    show T _ ∈ Icc a b by rw [hT.apply_collar_of_abs_le i p.1 (habs _ p.2.2)]; exact p.2.2⟩
  have hf : ∀ i, Continuous (f i) := fun i => ((γ.contMDiff_collarToBoundary i).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hinj : ∀ i, Injective (f i) := fun i p q h => by
    have h' := γ.injective_collarToBoundary i (congrArg Subtype.val h)
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (Subtype.ext h'.2)
  let A : Fin γ.numAnnuli → Set B := fun i => range (f i)
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij => disjoint_left.2 fun x => by
    rintro ⟨p, rfl⟩ ⟨q, hq⟩
    exact (γ.collar_disjoint hij).ne_of_mem (mem_range_self _) (mem_range_self _)
      (congrArg (fun w : B => ((w : (𝓡∂ 3).boundary M) : M)) hq).symm
  have hcov : ⋃ i, A i = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, z, hz⟩ := hT.exists_eq_collar hγ (y := y)
      ⟨ha.trans_le y.2.1, lt_of_le_of_lt y.2.2 hb⟩
    exact mem_iUnion.2 ⟨i, (z, ⟨T y, y.2⟩), Subtype.ext hz⟩
  have hcl : ∀ i, IsClosed (A i) := fun i => (isCompact_range (hf i)).isClosed
  have hop : ∀ i, IsOpen (A i) := fun i => by
    have he : (A i)ᶜ = ⋃ j ∈ {j | j ≠ i}, A j := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hx => ?_, fun ⟨j, hj, hx⟩ hx' => disjoint_left.1 (hd hj) hx hx'⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.superset (mem_univ x))
      exact ⟨j, fun h => hx (h ▸ hj), hj⟩
    exact isClosed_compl_iff.1 (he ▸ (Set.toFinite _).isClosed_biUnion fun j _ => hcl j)
  have : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  have : PreconnectedSpace Circle := inferInstance
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  set J := Finset.univ.filter fun i => (A i ∩ Subtype.val ⁻¹' V).Nonempty
  have hJ : (⋃ i ∈ J, A i) = Subtype.val ⁻¹' V := by
    refine Subset.antisymm (iUnion₂_subset fun i hi =>
      (isPreconnected_range (hf i)).subset_isClopen hVc (Finset.mem_filter.1 hi).2) fun x hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.superset (mem_univ x))
    exact mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hi, hx⟩, hi⟩
  have hu := Canon.HasEulerChar.iUnion_sum A hop J (hd.set_pairwise _) (fun _ => 0) fun i _ =>
    (Canon.hasEulerChar_circle.prod_contractible (Y := Icc a b)).of_homeomorph
      ((hf i).isClosedEmbedding (hinj i)).isEmbedding.toHomeomorph
  rw [hJ, Finset.sum_const_zero] at hu
  exact hu.of_homeomorph ((Canon.interSubtypeHomeomorph B V).trans
    (Homeomorph.setCongr (inter_eq_right.2 hV)))

/-- A balanced manifold has points below each level of the annuli in every boundary component. -/
theorem exists_lt (hγ : γ.IsBalanced) {a : ℝ} (ha : -1 < a) (y : (𝓡∂ 3).boundary M) :
    ∃ z ∈ connectedComponent y, T z < a := by
  obtain ⟨x, hx, hxA⟩ := hγ.2.2 y y.2
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hxA
  have hpre : IsPreconnected (range fun s : ℝ => γ.collarToBoundary i (z, s)) :=
    isPreconnected_range ((γ.contMDiff_collarToBoundary i).continuous.comp
      (continuous_const.prodMk continuous_id))
  rw [connectedComponentIn_eq_image y.2] at hx
  obtain ⟨y', hy', he⟩ := hx
  obtain rfl : y' = γ.collarToBoundary i (z, t) := Subtype.ext he
  refine ⟨γ.collarToBoundary i (z, -1), connectedComponent_eq hy' ▸
    hpre.subset_connectedComponent ⟨t, rfl⟩ ⟨-1, rfl⟩, ?_⟩
  rw [hT.apply_collar_of_abs_le i z (by norm_num)]
  exact ha

/-- The same above each level. -/
theorem exists_gt (hγ : γ.IsBalanced) {a : ℝ} (ha : a < 1) (y : (𝓡∂ 3).boundary M) :
    ∃ z ∈ connectedComponent y, a < T z := by
  obtain ⟨x, hx, hxA⟩ := hγ.2.2 y y.2
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hxA
  have hpre : IsPreconnected (range fun s : ℝ => γ.collarToBoundary i (z, s)) :=
    isPreconnected_range ((γ.contMDiff_collarToBoundary i).continuous.comp
      (continuous_const.prodMk continuous_id))
  rw [connectedComponentIn_eq_image y.2] at hx
  obtain ⟨y', hy', he⟩ := hx
  obtain rfl : y' = γ.collarToBoundary i (z, t) := Subtype.ext he
  refine ⟨γ.collarToBoundary i (z, 1), connectedComponent_eq hy' ▸
    hpre.subset_connectedComponent ⟨t, rfl⟩ ⟨1, rfl⟩, ?_⟩
  rw [hT.apply_collar_of_abs_le i z (by norm_num)]
  exact ha

/-- **The cuts.**  Two levels inside the annuli hold the boundary zeros of a sided height between
them, and each cuts it. -/
theorem exists_cuts (hγ : γ.IsBalanced) {G : M → ℝ} (hG : IsSidedHeight γ G) :
    ∃ a b : ℝ, -1 < a ∧ a < 0 ∧ 0 < b ∧ b < 1 ∧
      (∀ y : (𝓡∂ 3).boundary M, T y ≤ a → G y < 0) ∧
      (∀ y : (𝓡∂ 3).boundary M, b ≤ T y → 0 < G y) ∧
      IsCut (fun y => G y) T a ∧ IsCut (fun y => -G y) (fun y => -T y) (-b) := by
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y : (𝓡∂ 3).boundary M => G y :=
    hG.contMDiff.comp contMDiff_boundary_subtypeVal
  have := compactSpace_boundary (M := M)
  have hzero : ∀ y : (𝓡∂ 3).boundary M, G y = 0 → T y ∈ Ioo (-1 : ℝ) 1 := fun y hy => by
    rcases hT.cases (tori_eq_empty hγ) y with h | h | ⟨i, z, t, ht, hc, hTy⟩
    · exact absurd hy (hG.pos_of_mem _ h.2.1).ne'
    · exact absurd hy (hG.neg_of_mem _ h.2.1).ne
    · rw [hTy]
      refine ⟨ht.1.lt_of_ne fun h => ?_, ht.2.lt_of_ne fun h => ?_⟩
      · exact (hG.neg_of_mem (y : M) (hc ▸ (γ.mem_rMinus_iff i (z, t)).2 h.ge)).ne hy
      · exact (hG.pos_of_mem (y : M) (hc ▸ (γ.mem_rPlus_iff i (z, t)).2 h.ge)).ne' hy
  have hZ : IsCompact (T '' {y : (𝓡∂ 3).boundary M | G y = 0}) :=
    (isClosed_eq hu.continuous continuous_const).isCompact.image hT.contMDiff.continuous
  obtain ⟨a, ha, ha0, haZ⟩ : ∃ a, -1 < a ∧ a < 0 ∧ ∀ y : (𝓡∂ 3).boundary M, G y = 0 → a < T y := by
    rcases eq_empty_or_nonempty (T '' {y : (𝓡∂ 3).boundary M | G y = 0}) with he | hne
    · exact ⟨-1 / 2, by norm_num, by norm_num, fun y hy =>
        (he.subset (mem_image_of_mem T hy)).elim⟩
    · obtain ⟨m, ⟨w, hw, rfl⟩, hmin⟩ := hZ.exists_isLeast hne
      refine ⟨(-1 + min (T w) 0) / 2, ?_, ?_, fun y hy => ?_⟩
      · linarith [lt_min (hzero w hw).1 (show (-1 : ℝ) < 0 by norm_num)]
      · linarith [min_le_right (T w) 0]
      · linarith [hmin (mem_image_of_mem T hy), min_le_left (T w) 0, (hzero w hw).1]
  obtain ⟨b, hb0, hb, hbZ⟩ : ∃ b, 0 < b ∧ b < 1 ∧ ∀ y : (𝓡∂ 3).boundary M, G y = 0 → T y < b := by
    rcases eq_empty_or_nonempty (T '' {y : (𝓡∂ 3).boundary M | G y = 0}) with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun y hy =>
        (he.subset (mem_image_of_mem T hy)).elim⟩
    · obtain ⟨m, ⟨w, hw, rfl⟩, hmax⟩ := hZ.exists_isGreatest hne
      refine ⟨(1 + max (T w) 0) / 2, ?_, ?_, fun y hy => ?_⟩
      · linarith [le_max_right (T w) 0]
      · linarith [max_lt (hzero w hw).2 (show (0 : ℝ) < 1 by norm_num)]
      · linarith [hmax (mem_image_of_mem T hy), le_max_left (T w) 0, (hzero w hw).2]
  have hseg : ∀ i z, Continuous fun s : ℝ => G (γ.collarToBoundary i (z, s)) := fun i z =>
    hu.continuous.comp ((γ.contMDiff_collarToBoundary i).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hneg : ∀ y : (𝓡∂ 3).boundary M, T y ≤ a → G y < 0 := fun y hy => by
    rcases hT.cases (tori_eq_empty hγ) y with h | h | ⟨i, z, t, ht, hc, hTy⟩
    · linarith [h.1]
    · exact hG.neg_of_mem _ h.2.1
    · by_contra! hnn
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 (hseg i z).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨(hG.neg_of_mem (γ.collar i (z, -1))
          ((γ.mem_rMinus_iff i _).2 le_rfl)).le, hc.symm ▸ hnn⟩)
      have := haZ _ hs0
      rw [hT.apply_collar_of_abs_le i z
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)] at this
      linarith [hs.2]
  have hpos : ∀ y : (𝓡∂ 3).boundary M, b ≤ T y → 0 < G y := fun y hy => by
    rcases hT.cases (tori_eq_empty hγ) y with h | h | ⟨i, z, t, ht, hc, hTy⟩
    · exact hG.pos_of_mem _ h.2.1
    · linarith [h.1]
    · by_contra! hnn
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.2 (hseg i z).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hc.symm ▸ hnn, (hG.pos_of_mem (γ.collar i (z, 1))
          ((γ.mem_rPlus_iff i _).2 le_rfl)).le⟩)
      have := hbZ _ hs0
      rw [hT.apply_collar_of_abs_le i z
        (abs_le.2 ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩)] at this
      linarith [hs.1]
  have hreg : ∀ y : (𝓡∂ 3).boundary M, G y = 0 →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z : (𝓡∂ 3).boundary M => G z) y ≠ 0 :=
    fun y hy => hG.mfderiv_boundary_ne_zero hy
  refine ⟨a, b, ha, ha0, hb0, hb, hneg, hpos, ⟨hu, hT.contMDiff, hreg, fun y hy =>
    hT.mfderiv_ne_zero hγ (hy.symm ▸ ⟨ha, by linarith⟩), hneg, fun y hy => ?_,
    hT.exists_lt hγ ha⟩, ⟨hu.neg, hT.contMDiff.neg, fun y hy => ?_, fun y hy => ?_,
    fun y hy => neg_neg_of_pos (hpos y (neg_le_neg_iff.1 hy)), fun y hy => ?_, fun y => ?_⟩⟩
  · obtain ⟨i, z, hc⟩ := hT.exists_eq_collar hγ (y := y) (hy.symm ▸ ⟨ha, by linarith⟩)
    rw [hy] at hc
    obtain ⟨τ, hτ, hτ0, hle⟩ := exists_first_zero (show a ≤ b by linarith) (hseg i z).continuousOn
      (by rw [hc]; exact hneg y hy.le) (hpos _ (by
        rw [hT.apply_collar_of_abs_le i z (abs_le.2 ⟨by linarith, by linarith⟩)]))
    refine ⟨γ.collarToBoundary i (z, τ), hτ0, ?_⟩
    refine (isPreconnected_Icc.image (fun s : ℝ => γ.collarToBoundary i (z, s))
      ((γ.contMDiff_collarToBoundary i).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
      ⟨a, left_mem_Icc.2 hτ.1, hc⟩ ?_ ⟨τ, right_mem_Icc.2 hτ.1, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hle s hs, ?_⟩
    rw [hT.apply_collar_of_abs_le i z
      (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, hτ.2]⟩)]
    exact hs.1
  · intro h0
    refine hreg y (neg_eq_zero.1 hy) ?_
    have h1 := mfderiv_neg (I := 𝓡 2) (f := fun z : (𝓡∂ 3).boundary M => G z) (x := y)
    exact neg_eq_zero.1 (h1.symm.trans h0)
  · intro h0
    refine hT.mfderiv_ne_zero hγ (y := y) ?_
      (neg_eq_zero.1 ((mfderiv_neg (f := T) (x := y)).symm.trans h0))
    exact neg_inj.1 hy ▸ ⟨by linarith, hb⟩
  · have hyb : T y = b := neg_inj.1 hy
    obtain ⟨i, z, hc⟩ := hT.exists_eq_collar hγ (y := y) (hyb.symm ▸ ⟨by linarith, hb⟩)
    rw [hyb] at hc
    obtain ⟨τ, hτ, hτ0, hle⟩ := exists_first_zero (f := fun s => -G (γ.collarToBoundary i (z, -s)))
      (show -b ≤ -a by linarith) ((hseg i z).comp continuous_neg).neg.continuousOn
      (by rw [neg_neg, hc]; exact neg_neg_of_pos (hpos y hyb.ge)) (by
        rw [neg_pos, neg_neg]
        exact hneg _ (by
          rw [hT.apply_collar_of_abs_le i z (abs_le.2 ⟨by linarith, by linarith⟩)]))
    refine ⟨γ.collarToBoundary i (z, -τ), hτ0, ?_⟩
    refine (isPreconnected_Icc.image (fun s : ℝ => γ.collarToBoundary i (z, -s))
      ((γ.contMDiff_collarToBoundary i).continuous.comp
        (continuous_const.prodMk continuous_neg)).continuousOn).subset_connectedComponentIn
      ⟨-b, left_mem_Icc.2 hτ.1, by simpa using hc⟩ ?_ ⟨τ, right_mem_Icc.2 hτ.1, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hle s hs, ?_⟩
    show -b ≤ -T _
    rw [hT.apply_collar_of_abs_le i z
      (abs_le.2 ⟨by linarith [hs.2, hτ.2], by linarith [hs.1]⟩), neg_neg]
    exact hs.1
  · obtain ⟨z, hz, hlt⟩ := hT.exists_gt hγ hb y
    exact ⟨z, hz, neg_lt_neg hlt⟩

end IsCoordinate

end Sutured.NotTaut
