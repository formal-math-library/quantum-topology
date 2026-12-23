/-
The layer of the spheres of the boundary in a straight height.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Sides
import Canon.Bridge.Proofs.Sutured.NotTaut.Splice
import Canon.Lemmas.Sutured.CornerCoordinates

/-!
# The sphere layer

A straight sided height with boundary values `rise T` is spliced to values that are positive on
the sphere components of the boundary and back.  The first splice takes the boundary circles of
the level on the spheres away, the second adds one disc for each of them.  So every part of the
new level that holds all its boundary points has the Euler characteristic of a part of the old one
and at least one more for each sphere.

## Main results

* `Sutured.NotTaut.exists_hemisphere`: the lower half of a sphere of the boundary.
* `Sutured.NotTaut.exists_sphereLayer`: the sphere layer.
-/

open Set Filter Function Manifold Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The Euler characteristic is additive over finitely many disjoint closed sets. -/
theorem hasEulerChar_iUnion_of_isClosed {X κ : Type} [TopologicalSpace X] [Fintype κ]
    {A : κ → Set X} {χ : κ → ℤ} (hA : ∀ k, IsClosed (A k))
    (hd : Pairwise fun k l => Disjoint (A k) (A l)) (h : ∀ k, Canon.HasEulerChar (A k) (χ k)) :
    Canon.HasEulerChar ↥(⋃ k, A k) (∑ k, χ k) := by
  let B : κ → Set ↥(⋃ k, A k) := fun k => Subtype.val ⁻¹' A k
  have hB : ∀ k, IsOpen (B k) := fun k => by
    rw [show B k = (⋃ l ∈ {l | l ≠ k}, B l)ᶜ from ?_]
    · exact ((toFinite _).isClosed_biUnion fun l _ =>
        (hA l).preimage continuous_subtype_val).isOpen_compl
    ext y
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hy l hl hyl => disjoint_left.1 (hd hl) hyl hy, fun hy => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 y.2
    by_contra hyk
    exact hy l (fun e => hyk (e ▸ hl)) hl
  have hu : (⋃ k ∈ (Finset.univ : Finset κ), B k) = univ := eq_univ_of_forall fun y => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 y.2
    exact mem_iUnion₂.2 ⟨l, Finset.mem_univ l, hl⟩
  exact (Canon.HasEulerChar.biUnion_finset Finset.univ (fun k _ => hB k)
    (fun k _ l _ hkl => (hd hkl).preimage Subtype.val) fun k _ =>
      (h k).of_homeomorph (Canon.preimageSubsetHomeomorph (subset_iUnion A k)).symm).of_homeomorph
    ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}
  {T : (𝓡∂ 3).boundary M → ℝ} {G : M → ℝ}

/-- On `R₊` the rise of the coordinate is one. -/
theorem IsCoordinate.rise_eq_one (hT : IsCoordinate γ T) {y : (𝓡∂ 3).boundary M}
    (hy : (y : M) ∈ γ.rPlus) : Profile.rise (T y) = 1 := by
  refine Profile.rise_of_ge ?_
  by_cases ha : (y : M) ∈ γ.annuli
  · obtain ⟨i, z, hiz⟩ := γ.isSide_rPlus.exists_eq_collar_of_mem_annuli hy ha
    obtain rfl : y = γ.collarToBoundary i (z, 1) := Subtype.ext hiz
    rw [hT.apply_collar, Profile.saturate_of_abs_le (by norm_num)]
  · exact (hT.one_lt y ⟨hy, ha⟩).le

/-- On `R₋` the rise of the coordinate is minus one. -/
theorem IsCoordinate.rise_eq_neg_one (hT : IsCoordinate γ T) {y : (𝓡∂ 3).boundary M}
    (hy : (y : M) ∈ γ.rMinus) : Profile.rise (T y) = -1 := by
  refine Profile.rise_of_le ?_
  by_cases ha : (y : M) ∈ γ.annuli
  · obtain ⟨i, z, hiz⟩ := γ.isSide_rMinus.exists_eq_collar_of_mem_annuli hy ha
    obtain rfl : y = γ.collarToBoundary i (z, -1) := Subtype.ext hiz
    rw [hT.apply_collar, Profile.saturate_of_abs_le (by norm_num)]
  · exact (hT.lt_neg_one y ⟨hy, ha⟩).le

/-- The lower half of a sphere of the boundary is a disc through the middle circle of its
annulus, and is where the rise of the coordinate is not positive. -/
theorem exists_hemisphere (hT : IsCoordinate γ T) {i : Fin γ.numAnnuli}
    (hp : Nonempty (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1))
    (hm : Nonempty (connectedComponentIn γ.rMinus (γ.collar i (1, -1)) ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ D : Set ((𝓡∂ 3).boundary M), IsClosed D ∧ IsPreconnected D ∧ Canon.HasEulerChar D 1 ∧
      γ.collarToBoundary i (1, 0) ∈ D ∧ D ⊆ connectedComponent (γ.collarToBoundary i (1, 0)) ∧
      ∀ y ∈ connectedComponent (γ.collarToBoundary i (1, 0)),
        y ∈ D ↔ Profile.rise (T y) ≤ 0 := by
  set Km := connectedComponentIn γ.rMinus (γ.collar i (1, -1))
  obtain ⟨heq, -, -⟩ := SuturedManifold.component_eq_of_discs hp hm
  obtain ⟨f, hf, hfr, -⟩ := γ.isSide_rMinus.exists_disc_union_band hm (a := 0) zero_le_one
  rw [show (fun t : ℝ => -1 * t) '' Icc 0 1 = Icc (-1) 0 by simp] at hfr
  have hcomp : ∀ y : ((𝓡∂ 3).boundary M), y ∈ connectedComponent (γ.collarToBoundary i (1, 0)) ↔
      (y : M) ∈ connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) := fun y => by
    rw [connectedComponentIn_eq_image (γ.collar_subset i (mem_range_self _)),
      Subtype.val_injective.mem_set_image]
    rfl
  have hsub : range f ⊆ connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) := by
    rw [hfr, heq]
    exact union_subset subset_union_right ((image_mono (prod_mono subset_rfl
      (Icc_subset_Icc le_rfl zero_le_one))).trans (subset_union_right.trans subset_union_left))
  have hfB : range f ⊆ ((𝓡∂ 3).boundary M) := hsub.trans (connectedComponentIn_subset _ _)
  let g : closedBall (0 : ℂ) 1 → ((𝓡∂ 3).boundary M) := fun z => ⟨f z, hfB (mem_range_self z)⟩
  have hg : Topology.IsEmbedding g := hf.codRestrict _ _
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  refine ⟨range g, (isCompact_range hg.continuous).isClosed, isPreconnected_range hg.continuous,
    Canon.hasEulerChar_of_contractible.of_homeomorph hg.toHomeomorph, ?_, ?_,
    fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ : γ.collar i (1, 0) ∈ range f :=
      hfr.superset (.inr ⟨(1, 0), ⟨trivial, by norm_num⟩, rfl⟩)
    exact ⟨z, Subtype.ext hz⟩
  · rintro _ ⟨z, rfl⟩
    exact (hcomp _).2 (hsub (mem_range_self z))
  · have hy' := (hcomp y).1 hy
    rw [show y ∈ range g ↔ (y : M) ∈ range f from
      ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩, hfr]
    have hband : ∀ (z : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
        y = γ.collarToBoundary i (z, t) → Profile.rise (T y) = Profile.rise t := fun z t ht e => by
      rw [e, hT.apply_collar, Profile.saturate_of_abs_le (abs_le.2
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    constructor
    · rintro (h | ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩)
      · rw [hT.rise_eq_neg_one (connectedComponentIn_subset _ _ h)]
        norm_num
      · rw [hband z t ⟨ht.1, ht.2.trans zero_le_one⟩ (Subtype.ext hzt.symm), ← Profile.rise_zero]
        exact Profile.monotone_rise ht.2
    · intro hle
      rw [heq] at hy'
      rcases hy' with (h | ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩) | h
      · rw [hT.rise_eq_one (connectedComponentIn_subset _ _ h)] at hle
        norm_num at hle
      · refine .inr ⟨(z, t), ⟨trivial, ht.1, ?_⟩, hzt⟩
        rw [hband z t ht (Subtype.ext hzt.symm), ← Profile.rise_zero] at hle
        exact (strictMonoOn_rise.le_iff_le ht ⟨by norm_num, zero_le_one⟩).1 hle
      · exact .inl h

/-- **The sphere layer.** -/
theorem exists_sphereLayer (hγ : γ.IsBalanced)
    (hplus : ∀ f : C(Circle, γ.rPlus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic)
    (hminus : ∀ f : C(Circle, γ.rMinus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic)
    (hc : IsCollar c) (hT : IsCoordinate γ T) (hG : IsSidedHeight γ G)
    (hGs : IsStraight c G fun y => Profile.rise (T y)) {n : ℕ}
    (hn : Manifold3.DoubleSum.EulerBound (G ⁻¹' {0}) n) :
    ∃ (H : M → ℝ) (cp cm d : ℕ), IsSidedHeight γ H ∧
      IsStraight c H (fun y => Profile.rise (T y)) ∧
      Surface.HasChiMinus γ.surfaceR (cp + cm) ∧
      Canon.HasEulerChar γ.rPlus (-(cp : ℤ) + d) ∧ Canon.HasEulerChar γ.rMinus (-(cm : ℤ) + d) ∧
      ∀ U ⊆ H ⁻¹' {0}, IsClopen (Subtype.val ⁻¹' U : Set ↥(H ⁻¹' {0})) →
        (∀ y : (𝓡∂ 3).boundary M, H y = 0 → (y : M) ∈ U) →
        ∃ χ, Canon.HasEulerChar U χ ∧ -(n : ℤ) + d ≤ χ := by
  classical
  obtain ⟨cp, cm, J, -, -, hR, hχp, hχm, -, hJ⟩ :=
    SuturedManifold.exists_sphere_annuli hplus hminus hγ
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M)
  choose D hDc hDconn hDχ hDmem hDsub hDiff using fun i : J =>
    exists_hemisphere hT (hJ i i.2).1 (hJ i i.2).2.1
  let mid : J → (𝓡∂ 3).boundary M := fun i => γ.collarToBoundary i (1, 0)
  let S : Set ((𝓡∂ 3).boundary M) := ⋃ i : J, connectedComponent (mid i)
  have hS : IsClopen S := isClopen_iUnion_of_finite fun i =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  -- different spheres
  have hdisj : Pairwise fun i j : J =>
      Disjoint (connectedComponent (mid i)) (connectedComponent (mid j)) := fun i j hij =>
    disjoint_left.2 fun y hyi hyj => hij (Subtype.ext (Eq.symm (by
      refine (hJ i i.2).2.2.2 j (1, 0) ?_
      rw [connectedComponentIn_eq_image (γ.collar_subset i (mem_range_self _))]
      refine ⟨mid j, ?_, rfl⟩
      show mid j ∈ connectedComponent (mid i)
      rw [connectedComponent_eq hyi, ← connectedComponent_eq hyj]
      exact mem_connectedComponent)))
  set u : (𝓡∂ 3).boundary M → ℝ := fun y => Profile.rise (T y)
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := Profile.contDiff_rise.contMDiff.comp hT.contMDiff
  have hureg : ∀ y, u y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y ≠ 0 := fun y hy => by
    have h := hG.toIsRegularHeight.mfderiv_boundary_ne_zero ((hGs.apply_boundary hc y).trans hy)
    rwa [show (fun z : (𝓡∂ 3).boundary M => G z) = u from funext (hGs.apply_boundary hc)] at h
  let w : (𝓡∂ 3).boundary M → ℝ := fun y => if y ∈ S then u y + 2 else u y
  have hwu : ∀ y ∉ S, w =ᶠ[𝓝 y] u := fun y hy =>
    Filter.eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hy) fun z hz => if_neg hz
  have hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w := fun y => by
    by_cases hy : y ∈ S
    · exact ((hu y).add contMDiffAt_const).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hS.isOpen.mem_nhds hy) fun z hz => if_pos hz)
    · exact (hu y).congr_of_eventuallyEq (hwu y hy)
  have hpos : ∀ y, 1 ≤ u y + 2 := fun y => by linarith [(abs_le.1 (Profile.abs_rise_le (T y))).1]
  have hwS : ∀ y, w y = 0 → y ∉ S := fun y hy hyS => by
    simp only [w, if_pos hyS] at hy
    linarith [hpos y]
  have hwreg : ∀ y, w y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) w y ≠ 0 := fun y hy => by
    have hyS := hwS y hy
    rw [(hwu y hyS).mfderiv_eq]
    exact hureg y ((hwu y hyS).eq_of_nhds.symm.trans hy)
  -- the parts of the region between the two values
  set W : Set ((𝓡∂ 3).boundary M) := {y | u y * w y ≤ 0}
  have hWS : ∀ y ∈ S, y ∈ W ↔ u y ≤ 0 := fun y hy => by
    show u y * w y ≤ 0 ↔ _
    simp only [w, if_pos hy]
    exact mul_nonpos_iff.trans ⟨fun h => by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith [hpos y],
      fun h => .inr ⟨h, by linarith [hpos y]⟩⟩
  have hWc : ∀ y ∉ S, y ∈ W → w y = 0 := fun y hy h => by
    have h' : u y * w y ≤ 0 := h
    simp only [w, if_neg hy] at h' ⊢
    exact mul_self_eq_zero.1 (le_antisymm h' (mul_self_nonneg _))
  have hparts : ∀ {F : M → ℝ}, IsRegularHeight F → (∀ y : (𝓡∂ 3).boundary M, F y = w y) →
      ∀ V ⊆ W, IsClopen (Subtype.val ⁻¹' V : Set W) →
        Canon.HasEulerChar V ((J.attach.filter fun i => mid i ∈ V).card : ℤ) := by
    intro F hF hFw V hVW hVc
    have hzW : {y : (𝓡∂ 3).boundary M | F y = 0} ⊆ W := fun y hy => by
      show u y * w y ≤ 0
      rw [← hFw, (hy : F y = 0), mul_zero]
    have h0 : Canon.HasEulerChar ↥(V ∩ {y | F y = 0}) 0 :=
      hF.hasEulerChar_boundary_part inter_subset_right (by
        convert hVc.preimage (continuous_inclusion hzW) using 1
        exact Set.ext fun y => and_iff_left y.2)
    have hDW : ∀ i, D i ⊆ W := fun i y hy =>
      (hWS y (mem_iUnion.2 ⟨i, hDsub i hy⟩)).2 ((hDiff i y (hDsub i hy)).1 hy)
    let P := J.attach.filter fun i => mid i ∈ V
    let A : Option P → Set ((𝓡∂ 3).boundary M) := fun k =>
      k.elim (V ∩ {y | F y = 0}) fun i => D i.1
    have hA : Canon.HasEulerChar ↥(⋃ k, A k) (∑ k : Option P, k.elim (0 : ℤ) fun _ => 1) := by
      refine hasEulerChar_iUnion_of_isClosed ?_ ?_ ?_
      · rintro (_ | i)
        · have hcl : IsClosed W := isClosed_le (hu.continuous.mul hw.continuous) continuous_const
          exact (exists_isOpen_of_isClopen hcl hVW hVc).1.inter
            (isClosed_eq (hF.contMDiff.continuous.comp continuous_subtype_val) continuous_const)
        · exact hDc _
      · have h : ∀ i : P, Disjoint (V ∩ {y | F y = 0}) (D i.1) := fun i =>
          disjoint_left.2 fun y hy hyi => hwS y ((hFw y).symm.trans hy.2)
            (mem_iUnion.2 ⟨i.1, hDsub _ hyi⟩)
        rintro (_ | i) (_ | j) hij
        · exact absurd rfl hij
        · exact h j
        · exact (h i).symm
        · exact (hdisj fun e => hij (congrArg some (Subtype.ext e))).mono (hDsub _) (hDsub _)
      · rintro (_ | i)
        exacts [h0, hDχ _]
    have hsum : (∑ k : Option P, k.elim (0 : ℤ) fun _ => 1) = P.card := by
      rw [Fintype.sum_option]
      simp
    rw [← hsum]
    refine hA.of_homeomorph (Homeomorph.setCongr (subset_antisymm (fun y hy => ?_) ?_).symm)
    · by_cases hyS : y ∈ S
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hyS
        have hyD : y ∈ D i := (hDiff i y hi).2 ((hWS y hyS).1 (hVW hy))
        have hmid : mid i ∈ V :=
          subset_of_isClopen_preimage (hDconn i) (hDW i) hVc ⟨y, hyD, hy⟩ (hDmem i)
        exact mem_iUnion.2 ⟨some ⟨i, Finset.mem_filter.2 ⟨Finset.mem_attach _ i, hmid⟩⟩, hyD⟩
      · exact mem_iUnion.2 ⟨none, hy, (hFw y).trans (hWc y hyS (hVW hy))⟩
    · refine iUnion_subset ?_
      rintro (_ | i)
      · exact inter_subset_left
      · exact subset_of_isClopen_preimage (hDconn _) (hDW _) hVc
          ⟨mid i.1, hDmem _, (Finset.mem_filter.1 i.2).2⟩
  -- the two splices
  obtain ⟨H₁, hH₁, hH₁w, hsplit₁⟩ := hc.exists_splice o hG.toIsRegularHeight hGs hw hwreg
    fun y _ hy => hwu y (hwS y hy)
  obtain ⟨H, hH, hHu, hsplit₂⟩ := hc.exists_splice o hH₁ hH₁w hu hureg
    fun y hy _ => (hwu y (hwS y hy)).symm
  have hHy : ∀ y : (𝓡∂ 3).boundary M, H y = u y := hHu.apply_boundary hc
  have hH₁y : ∀ y : (𝓡∂ 3).boundary M, H₁ y = w y := hH₁w.apply_boundary hc
  have hsided : IsSidedHeight γ H :=
    ⟨hH, fun x hx => by
      rw [hHy ⟨x, γ.isSide_rMinus.subset_boundary hx⟩]
      exact (hT.rise_eq_neg_one (y := ⟨x, _⟩) hx).trans_lt (by norm_num),
    fun x hx => by
      rw [hHy ⟨x, γ.isSide_rPlus.subset_boundary hx⟩]
      exact lt_of_lt_of_eq one_pos (hT.rise_eq_one (y := ⟨x, _⟩) hx).symm⟩
  refine ⟨H, cp, cm, J.card, hsided, hHu, hR, hχp, hχm, fun U hU hUc hUall => ?_⟩
  obtain ⟨U₁, V₂, a₁, a₂, hU₁, hU₁c, hV₂, hV₂c, hV₂u, -, hU₁χ, hV₂χ, hUχ⟩ := hsplit₂ U hU hUc
  have hWeq : {y : (𝓡∂ 3).boundary M | w y * u y ≤ 0} = W := by simp only [W, mul_comm]
  have hmid0 : ∀ i, u (mid i) = 0 := fun i => by
    show Profile.rise (T (mid i)) = 0
    rw [hT.apply_collar, Profile.saturate_of_abs_le (by norm_num), Profile.rise_zero]
  have ha₂ : a₂ = J.card := by
    refine hV₂χ.unique ?_
    have h := hparts hH₁ hH₁y V₂ (hWeq ▸ hV₂)
      (hV₂c.preimage (Homeomorph.setCongr hWeq.symm).continuous)
    rwa [Finset.filter_true_of_mem fun i _ => (hV₂u _ (hmid0 i)).2
      (hUall _ ((hHy _).trans (hmid0 i))), Finset.card_attach] at h
  obtain ⟨U₀, V₁, b₁, b₂, hU₀, hU₀c, hV₁, hV₁c, -, -, hU₀χ, hV₁χ, hU₁χ'⟩ := hsplit₁ U₁ hU₁ hU₁c
  have hb₂ : 0 ≤ b₂ := by
    rw [hV₁χ.unique (hparts hH₁ hH₁y V₁ hV₁ hV₁c)]
    exact Int.natCast_nonneg _
  obtain ⟨hcl, hop⟩ := exists_isOpen_of_isClopen
    (isClosed_singleton.preimage hG.contMDiff.continuous) hU₀ hU₀c
  obtain ⟨b, hb, hle⟩ := hn U₀ hcl hop
  refine ⟨a₁ + a₂, hUχ, ?_⟩
  rw [hU₁χ.unique hU₁χ', ha₂, ← hb.unique hU₀χ]
  linarith

end Sutured.NotTaut
