/-
The families and axes of a diagram with one more short pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Pushed
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareRegion

/-!
# Families and axes of a short pair

A segment of the axis of a disc off the circles and the numbered points is the short axis of a new
pair: the circles of one family and one more round circle about the segment are a pointed family
for the old basepoints and the new one, null on their side.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_lowerFamily`,
  `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_upperFamily`: the families.
* `FloerAnalysis.Link.exists_subAxis`, `FloerAnalysis.Link.IsAxes.snoc`: axes.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

/-- A part of an axis is an axis. -/
theorem exists_subAxis {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {γ : ℂ → S} {O : Set ℂ}
    (hγ : BP.IsDisc γ O) {a b : ℝ} (hab : a < b) (hO : ∀ x ∈ Icc a b, (x : ℂ) ∈ O) :
    ∃ ζ O', BP.IsDisc ζ O' ∧ axisSeg ⊆ O' ∧ ζ (-1) = γ a ∧ ζ 1 = γ b ∧
      ζ '' axisSeg = axisImage γ a b := by
  have hl : 0 < (b - a) / 2 := by linarith
  set A : ℂ → ℂ := fun z => (((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * z
  have hA : ∀ x : ℝ, A x = (((b - a) / 2 * x + (a + b) / 2 : ℝ) : ℂ) := fun x => by
    simp [A, add_comm]
  have himage : A '' axisSeg = ((↑) : ℝ → ℂ) '' Icc a b := by
    have h1 : (fun x : ℝ => (b - a) / 2 * x + (a + b) / 2) '' Icc (-1 : ℝ) 1 = Icc a b := by
      rw [image_affine_Icc' hl]
      congr 1 <;> ring
    rw [← h1, axisSeg, image_image, image_image]
    exact image_congr fun x _ => hA x
  refine ⟨fun z => γ (A z), A ⁻¹' O, HS.isDisc_comp_affine hγ _ hl, fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hxz⟩ := himage.le (mem_image_of_mem A hz)
    show A z ∈ O
    exact hxz ▸ hO x hx
  · show γ (A (-1)) = γ a
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, hA]
    congr 2; ring
  · show γ (A 1) = γ b
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, hA]
    congr 2; ring
  · rw [axisImage, ← himage, image_image]

/-- The axes after the split of the axis `j` at the ends of the segment from `u` to `v`. -/
def splitAxisSet {S : Type*} {k : ℕ} (η : Fin k → ℂ → S) (j : Fin k) (u v : ℝ) : Set S :=
  (⋃ i ∈ ({j}ᶜ : Set (Fin k)), η i '' axisSeg) ∪ axisImage (η j) (-1) u ∪ axisImage (η j) v 1

/-- A segment of the axis of a disc is closed. -/
theorem isClosed_axisImage {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {γ : ℂ → S} {O : Set ℂ} (hγ : BP.IsDisc γ O) {a b : ℝ} (hO : ∀ x ∈ Icc a b, (x : ℂ) ∈ O) :
    IsClosed (axisImage γ a b) :=
  ((isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn
    (hγ.contMDiffOn.continuousOn.mono (image_subset_iff.2 hO))).isClosed

/-- One more axis off the others. -/
theorem IsAxes.snoc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ} {x y : Fin k → S}
    {x' y' : S} {A : Set S} {ξ : Fin k → ℂ → S} (h : IsAxes x y A ξ) {ζ : ℂ → S} {O : Set ℂ}
    (hζ : BP.IsDisc ζ O) (hO : axisSeg ⊆ O) (hl : ζ (-1) = x') (hr : ζ 1 = y')
    (hd : ∀ i, Disjoint (ξ i '' axisSeg) (ζ '' axisSeg)) (hA : Disjoint (ζ '' axisSeg) A) :
    IsAxes (Fin.snoc x x') (Fin.snoc y y') A (Fin.snoc ξ ζ) where
  isDisc := Fin.lastCases (by simpa using ⟨O, hζ, hO⟩) fun i => by simpa using h.isDisc i
  left := Fin.lastCases (by simpa using hl) fun i => by simpa using h.left i
  right := Fin.lastCases (by simpa using hr) fun i => by simpa using h.right i
  disjoint := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using (hd j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using hd i
      | cast j => simpa using h.disjoint fun e => hij (congrArg Fin.castSucc e)
  avoids := Fin.lastCases (by simpa using hA) fun i => by simpa using h.avoids i

/-- One axis replaced by another off the others. -/
theorem IsAxes.update {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ} {x y : Fin k → S}
    {x' y' : S} {A : Set S} {ξ : Fin k → ℂ → S} (h : IsAxes x y A ξ) {j : Fin k} {ζ : ℂ → S}
    {O : Set ℂ} (hζ : BP.IsDisc ζ O) (hO : axisSeg ⊆ O) (hl : ζ (-1) = x') (hr : ζ 1 = y')
    (hd : ∀ i, i ≠ j → Disjoint (ξ i '' axisSeg) (ζ '' axisSeg))
    (hA : Disjoint (ζ '' axisSeg) A) :
    IsAxes (Function.update x j x') (Function.update y j y') A (Function.update ξ j ζ) where
  isDisc i := by
    rcases eq_or_ne i j with rfl | hi
    · simpa using ⟨O, hζ, hO⟩
    · simpa [hi] using h.isDisc i
  left i := by
    rcases eq_or_ne i j with rfl | hi
    · simpa using hl
    · simpa [hi] using h.left i
  right i := by
    rcases eq_or_ne i j with rfl | hi
    · simpa using hr
    · simpa [hi] using h.right i
  disjoint i l hil := by
    rcases eq_or_ne i j with rfl | hi
    · simpa [hil.symm] using (hd l hil.symm).symm
    · rcases eq_or_ne l j with rfl | hl'
      · simpa [hi] using hd i hi
      · simpa [hi, hl'] using h.disjoint hil
  avoids i := by
    rcases eq_or_ne i j with rfl | hi
    · simpa using hA
    · simpa [hi] using h.avoids i

/-- The axes with one more axis form the union. -/
theorem axisSet_snoc {S : Type*} {k : ℕ} (ξ : Fin k → ℂ → S) (ζ : ℂ → S) :
    axisSet (Fin.snoc ξ ζ : Fin (k + 1) → ℂ → S) = axisSet ξ ∪ ζ '' axisSeg := by
  ext x
  simp [axisSet, Fin.exists_fin_succ']

/-- The numbering after the split of the pair `m`: the axis which ended at it ends at the last
further point and the last axis at the pair `m`. -/
def splitPerm {k : ℕ} (π : Equiv.Perm (Fin k)) (m : Fin k) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquivLast.symm.permCongr π.optionCongr).trans (Equiv.swap m.castSucc (Fin.last k))

/-- The old axes after the split. -/
theorem splitPerm_castSucc {k : ℕ} (π : Equiv.Perm (Fin k)) (m i : Fin k) :
    splitPerm π m i.castSucc = if π i = m then Fin.last k else (π i).castSucc := by
  have h : finSuccEquivLast.symm.permCongr π.optionCongr i.castSucc = (π i).castSucc := by
    simp [Equiv.permCongr_apply]
  rw [splitPerm, Equiv.trans_apply, h]
  split_ifs with hi
  · rw [hi, Equiv.swap_apply_left]
  · exact Equiv.swap_apply_of_ne_of_ne (fun e => hi (Fin.castSucc_injective _ e))
      (Fin.castSucc_lt_last _).ne

/-- The last axis after the split. -/
theorem splitPerm_last {k : ℕ} (π : Equiv.Perm (Fin k)) (m : Fin k) :
    splitPerm π m (Fin.last k) = m.castSucc := by
  have h : finSuccEquivLast.symm.permCongr π.optionCongr (Fin.last k) = Fin.last k := by
    simp [Equiv.permCongr_apply]
  rw [splitPerm, Equiv.trans_apply, h, Equiv.swap_apply_right]

/-- The further points after the split of the pair `m` at `x`, in the new numbering. -/
theorem snoc_update_comp_splitPerm {S : Type*} {k : ℕ} (z : Fin k → S) (π : Equiv.Perm (Fin k))
    (m : Fin k) (x : S) :
    (Fin.snoc (Function.update z m x) (z m) : Fin (k + 1) → S) ∘ splitPerm π m =
      Fin.snoc (z ∘ π) x := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [splitPerm_last]
  | cast i =>
    rw [comp_apply, splitPerm_castSucc, Fin.snoc_castSucc, comp_apply]
    split_ifs with hi
    · rw [Fin.snoc_last, hi]
    · rw [Fin.snoc_castSucc, update_of_ne hi]

/-- The further points after the split of the axis `j` at `x`, in the new numbering. -/
theorem snoc_comp_splitPerm {S : Type*} {k : ℕ} (z : Fin k → S) (π : Equiv.Perm (Fin k))
    (j : Fin k) (x : S) :
    (Fin.snoc z x : Fin (k + 1) → S) ∘ splitPerm π (π j) =
      Fin.snoc (Function.update (z ∘ π) j x) (z (π j)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [splitPerm_last]
  | cast i =>
    rw [comp_apply, splitPerm_castSucc, Fin.snoc_castSucc]
    rcases eq_or_ne i j with rfl | hi
    · simp
    · rw [if_neg fun h => hi (π.injective h), Fin.snoc_castSucc, update_of_ne hi, comp_apply]

namespace LinkPointed

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {comp : Fin k → Fin r} {L : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- A circle of a disc bounds in the surface of a side. -/
private theorem IsPlacedFor.exists_null_discCircle (h : P.IsPlacedFor L comp U e)
    {ψ : ℂ → P.D.Surface} {O : Set ℂ} (hψ : BP.IsDisc ψ O) {c : ℂ} (hc : closedBall c 1 ⊆ O) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ frontier U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (BP.discCircle ψ c u) := by
  have hm : ∀ ζ : closedBall (0 : ℂ) 1, c + (ζ : ℂ) ∈ O := fun ζ => hc (by
    simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 ζ.2)
  refine ⟨⟨fun ζ => e (ψ (c + (ζ : ℂ))), h.isEmbedding.continuous.comp
    (hψ.contMDiffOn.continuousOn.comp_continuous (continuous_const.add continuous_subtype_val)
      hm)⟩, ?_, fun ζ u hu => ?_⟩
  · rintro _ ⟨ζ, rfl⟩
    exact h.range_eq.le (mem_range_self _)
  · show e (ψ (c + (ζ : ℂ))) = e (ψ (c + (u : ℂ)))
    rw [hu]

/-- **The lower circles and one more round a segment.**  About a segment of an axis off a closed
set which holds the circles and the numbered points, one round circle and the lower circles are a
pointed family for the old basepoints and the right end of the segment, null in the side. -/
theorem IsPlacedFor.exists_lowerFamily (h : P.IsPlacedFor L comp U e) {γ : ℂ → P.D.Surface}
    {O : Set ℂ} (hγ : BP.IsDisc γ O) {u v : ℝ} (huv : u < v) (hO : ∀ x ∈ Icc u v, (x : ℂ) ∈ O)
    {C : Set P.D.Surface} (hC : IsClosed C) (hlC : Disjoint (axisImage γ u v) C)
    (hobs : (⋃ j, range (P.D.lower j)) ∪ (⋃ j, range (P.D.upper j)) ∪ range P.D.w ∪ range P.z ⊆ C) :
    ∃ (a : Fin (P.D.d + 1) → Circle → P.D.Surface) (cl : Set P.D.Surface),
      INV.IsPointedFamily (Fin.snoc P.w (γ v) : Fin (k + 1) → P.D.Surface) a ∧
      Disjoint cl C ∧ Disjoint cl (axisImage γ u v) ∧
      (⋃ j, range (a j)) = cl ∪ ⋃ j, range (P.D.lower j) ∧
      ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u) := by
  obtain ⟨ψ, O', hψ, hball, hψC, -, hψb, hψI⟩ := exists_segmentDisc h.isSide h.isEmbedding
    h.contMDiff h.injective_mfderiv h.range_eq hγ huv hO hC hlC (a := -1) (b := 0) (by norm_num)
  have hfree : BP.IsFreeDisc P.D (range P.z) (ψ 0) ψ O' :=
    ⟨finite_range _, hψ, hball, rfl, hψC.mono_right fun x hx => hobs (hx.imp id And.left)⟩
  have hs : closedBall (-(1 / 2) : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 :=
    closedBall_subset_closedBall' (by norm_num [dist_eq_norm])
  have h0 : ψ ((0 : ℝ) : ℂ) = γ v := hψb
  rw [Complex.ofReal_zero] at h0
  refine ⟨hfree.stabilised.lower, range (BP.discCircle ψ (-(1 / 2))), ?_, ?_, ?_, ?_, ?_⟩
  · refine isPointedFamily_transport (INV.isPointedFamily_lower hfree.stabilised)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) P.D.Surface ∞) (Equiv.refl _) (Fin.snoc_injective_iff.2
        ⟨P.w_injective, fun hm => disjoint_left.1 hlC (mem_axisImage (right_mem_Icc.2 huv.le))
          (hobs (.inl (.inr (P.range_w ▸ hm))))⟩) ?_
    rw [hfree.range_w, Fin.range_snoc, P.range_w]
    exact (image_id' _).trans (congrArg (fun x => insert x (range P.D.w)) h0)
  · rw [BP.range_discCircle]
    exact hψC.mono_left (image_mono (sphere_subset_closedBall.trans hs))
  · rw [BP.range_discCircle, ← hψI]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hxz⟩
    have hx2 : (x : ℂ) ∈ O' := hball (mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]))
    rw [← hψ.injOn hx2 (hball (hs (sphere_subset_closedBall hz))) hxz, mem_sphere,
      dist_eq_norm, show (x : ℂ) - -(1 / 2) = ((x + 1 / 2 : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [show |x + 1 / 2| ≤ 1 / 2 from abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · exact BP.PairData.iUnion_range_cons _ _
  · intro j
    induction j using Fin.cases with
    | zero =>
      obtain ⟨F, hF, hFu⟩ := h.exists_null_discCircle hψ (hs.trans hball)
      exact ⟨F, hF.trans frontier_subset_closure, hFu⟩
    | succ j =>
      obtain ⟨F, hF, hFu⟩ := h.lower_null j
      exact ⟨F, hF.trans sdiff_subset, hFu⟩

/-- **The upper circles and one more round a segment.**  About a segment of an axis off a closed
set which holds the circles and the numbered points, one round circle and the upper circles are a
pointed family for the old basepoints and the left end of the segment, null outside the side. -/
theorem IsPlacedFor.exists_upperFamily (h : P.IsPlacedFor L comp U e) {γ : ℂ → P.D.Surface}
    {O : Set ℂ} (hγ : BP.IsDisc γ O) {u v : ℝ} (huv : u < v) (hO : ∀ x ∈ Icc u v, (x : ℂ) ∈ O)
    {C : Set P.D.Surface} (hC : IsClosed C) (hlC : Disjoint (axisImage γ u v) C)
    (hobs : (⋃ j, range (P.D.lower j)) ∪ (⋃ j, range (P.D.upper j)) ∪ range P.D.w ∪ range P.z ⊆ C) :
    ∃ (b : Fin (P.D.d + 1) → Circle → P.D.Surface) (cu : Set P.D.Surface),
      INV.IsPointedFamily (Fin.snoc P.w (γ u) : Fin (k + 1) → P.D.Surface) b ∧
      Disjoint cu C ∧ Disjoint cu (axisImage γ u v) ∧
      (⋃ j, range (b j)) = cu ∪ ⋃ j, range (P.D.upper j) ∧
      ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u) := by
  obtain ⟨ψ, O', hψ, hball, hψC, hψa, -, hψI⟩ := exists_segmentDisc h.isSide h.isEmbedding
    h.contMDiff h.injective_mfderiv h.range_eq hγ huv hO hC hlC (a := 0) (b := 1) (by norm_num)
  have hfree : BP.IsFreeDisc P.D (range P.z) (ψ 0) ψ O' :=
    ⟨finite_range _, hψ, hball, rfl, hψC.mono_right fun x hx => hobs (hx.imp id And.left)⟩
  have hs : closedBall ((1 / 2) : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 :=
    closedBall_subset_closedBall' (by norm_num [dist_eq_norm])
  have h0 : ψ ((0 : ℝ) : ℂ) = γ u := hψa
  rw [Complex.ofReal_zero] at h0
  refine ⟨hfree.stabilised.upper, range (BP.discCircle ψ (1 / 2)), ?_, ?_, ?_, ?_, ?_⟩
  · refine isPointedFamily_transport (INV.isPointedFamily_upper hfree.stabilised)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) P.D.Surface ∞) (Equiv.refl _) (Fin.snoc_injective_iff.2
        ⟨P.w_injective, fun hm => disjoint_left.1 hlC (mem_axisImage (left_mem_Icc.2 huv.le))
          (hobs (.inl (.inr (P.range_w ▸ hm))))⟩) ?_
    rw [hfree.range_w, Fin.range_snoc, P.range_w]
    exact (image_id' _).trans (congrArg (fun x => insert x (range P.D.w)) h0)
  · rw [BP.range_discCircle]
    exact hψC.mono_left (image_mono (sphere_subset_closedBall.trans hs))
  · rw [BP.range_discCircle, ← hψI]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hxz⟩
    have hx2 : (x : ℂ) ∈ O' := hball (mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]))
    rw [← hψ.injOn hx2 (hball (hs (sphere_subset_closedBall hz))) hxz, mem_sphere,
      dist_eq_norm, show (x : ℂ) - 1 / 2 = ((x - 1 / 2 : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [show |x - 1 / 2| ≤ 1 / 2 from abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · exact BP.PairData.iUnion_range_cons _ _
  · intro j
    induction j using Fin.cases with
    | zero =>
      obtain ⟨F, hF, hFu⟩ := h.exists_null_discCircle hψ (hs.trans hball)
      exact ⟨F, fun x hx hU => (hF hx).2 ((BP.isOpen_of_isSide h.isSide).interior_eq.ge hU), hFu⟩
    | succ j =>
      obtain ⟨F, hF, hFu⟩ := h.upper_null j
      exact ⟨F, hF.trans sdiff_subset, hFu⟩

end LinkPointed

end FloerAnalysis.Link

end
