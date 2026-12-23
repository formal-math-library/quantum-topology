/-
Lifted coupons made straight, side by side.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BoxesBall
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Moved
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.RibbonGraph.SpaceChart

/-!
# Straight coupons

The lifted coupons are disjoint boxes of space, so they lie in one ball in the places of the
straight coupons of all ports side by side, and a diffeomorphism of space of compact support moves
them there.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Filling.portStart_separated`: the places of two coupons do not overlap.
* `FieldTheoryResults.SurgeryHQFT.exists_mem_box_straightCoupon`: a straight coupon fills a box of space.
* `FieldTheoryResults.SurgeryHQFT.GraphLift.exists_straightCoupons`: the move.
-/

open Set Filter Topology Function Metric CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth map of space which preserves the orientation at a point is a local diffeomorphism
there. -/
theorem isLocalDiffeomorphAt_of_preservesAt {f : E3 → E3} {x : E3}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (ho : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun _ h => h.contMDiffAt)
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt ho)

/-- A box of space, read on space, is an oriented local diffeomorphism near the cube. -/
theorem IsSpaceBox.exists_chart {e : ℝ × ℝ × ℝ → E3} (he : IsSpaceBox e) :
    ∃ W : Set E3, IsOpen W ∧ Knot.coords3 ⁻¹' box ⊆ W ∧ InjOn (e ∘ Knot.coords3) W ∧
      ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ Knot.coords3) x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
          (e ∘ Knot.coords3) x := by
  obtain ⟨U, hU, hbox, hs, hi, ho⟩ := he
  refine ⟨Knot.coords3 ⁻¹' U, hU.preimage Knot.coords3.continuous, preimage_mono hbox,
    fun p hp q hq h => Knot.coords3_injective (hi hp hq h), fun x hx => ?_⟩
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (e ∘ Knot.coords3) y := by
    filter_upwards [(hU.preimage Knot.coords3.continuous).mem_nhds hx] with y hy
    exact (hs.contDiffAt (hU.mem_nhds hy)).comp y Knot.coords3.contDiff.contDiffAt
  suffices h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (e ∘ Knot.coords3) x from ⟨isLocalDiffeomorphAt_of_preservesAt hev h, h⟩
  obtain ⟨q, rfl⟩ : ∃ q, Skein.ofCoords3 q = x :=
    ⟨_, Knot.coords3_injective (Skein.coords3_ofCoords3 (Knot.coords3 x))⟩
  refine Manifold.Orientation.PreservesAt.of_comp_right (RibbonGraphB.preserves_ofCoords3 q) ?_
    ((hev.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt)
    (Skein.ofCoords3.differentiableAt.mdifferentiableAt)
  rw [show (e ∘ Knot.coords3) ∘ Skein.ofCoords3 = e by funext z; simp]
  exact ho q (by simpa using hx)

/-- A straight coupon, read on space, has positive Jacobian. -/
theorem det_straightCoupon_pos {g p r : ℕ} {b : ℝ} (hr : 0 < r) (hb : 0 < b) (x : E3) :
    ContDiff ℝ ∞ (straightCoupon g p r b ∘ Knot.coords3) ∧
      Injective (straightCoupon g p r b ∘ Knot.coords3) ∧
      0 < (fderiv ℝ (straightCoupon g p r b ∘ Knot.coords3) x).det := by
  have hr' : (0 : ℝ) < (r : ℝ) - 1 / 4 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set d : Fin 3 → ℝ := ![-((r : ℝ) - 1 / 4), -(2 * b), 1 / 8]
  set T : E3 →L[ℝ] E3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
  have hT : ∀ z k, T z k = d k * z k := fun z k => by simp [T, Matrix.mulVec_diagonal]
  have heq : straightCoupon g p r b ∘ Knot.coords3 =
      fun z => !₂[(g : ℝ) + 1 / 2 - ((p : ℝ) - 3 / 8), b, 0] + T z := by
    funext z
    ext k
    fin_cases k <;> simp [straightCoupon, Knot.coords3_apply, hT, d] <;> ring
  have hder : HasFDerivAt (straightCoupon g p r b ∘ Knot.coords3) T x := by
    rw [heq]
    exact T.hasFDerivAt.const_add _
  refine ⟨by rw [heq]; exact contDiff_const.add T.contDiff, fun z z' h => ?_, ?_⟩
  · rw [heq] at h
    ext k
    have hk : T z k = T z' k := congrArg (fun y : E3 => y k) (add_left_cancel h)
    rw [hT, hT] at hk
    refine mul_left_cancel₀ ?_ hk
    fin_cases k <;> simp [d] <;> linarith
  · rw [hder.fderiv, ContinuousLinearMap.det,
      show T.toLinearMap = Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal d) from rfl,
      LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [d]
    nlinarith [mul_pos hr' hb]

/-- A straight coupon lies in the box over its footprint. -/
theorem straightCoupon_mem {g p r : ℕ} {b : ℝ} (hr : 0 < r) (hb : 0 < b) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ box) :
    straightCoupon g p r b q 0 ∈
        Icc ((g : ℝ) + 9 / 8 - p - r) ((g : ℝ) + 7 / 8 - p) ∧
      |straightCoupon g p r b q 1| ≤ b ∧ |straightCoupon g p r b q 2| ≤ 1 / 8 := by
  obtain ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩ := hq
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [straightCoupon, mem_Icc, abs_le]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> constructor <;> nlinarith

/-- A straight coupon fills the box over its footprint. -/
theorem exists_mem_box_straightCoupon {g p r : ℕ} {b : ℝ} (hr : 0 < r) (hb : 0 < b) {x : E3}
    (h₀ : x 0 ∈ Icc ((g : ℝ) + 9 / 8 - p - r) ((g : ℝ) + 7 / 8 - p))
    (h₁ : |x 1| ≤ b) (h₂ : |x 2| ≤ 1 / 8) : ∃ q ∈ box, straightCoupon g p r b q = x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨a₁, b₁⟩ := abs_le.1 h₁
  obtain ⟨a₂, b₂⟩ := abs_le.1 h₂
  refine ⟨(((g : ℝ) + 7 / 8 - p - x 0) / ((r : ℝ) - 1 / 4), (1 - x 1 / b) / 2, 8 * x 2),
    ⟨⟨div_nonneg (by linarith [h₀.2]) (by linarith), (div_le_one (by linarith)).2
      (by linarith [h₀.1])⟩, ⟨?_, ?_⟩, by linarith, by linarith⟩, ?_⟩
  · have : x 1 / b ≤ 1 := (div_le_one hb).2 b₁
    linarith
  · have : -1 ≤ x 1 / b := (le_div_iff₀ hb).2 (by linarith)
    linarith
  · ext k
    fin_cases k
    · simp [straightCoupon]
      rw [div_mul_cancel₀ _ (by linarith : (r : ℝ) - 4⁻¹ ≠ 0)]
      ring
    · simp [straightCoupon]
      field_simp
      ring
    · simp [straightCoupon]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Along a list of coupons the slots of two of them do not overlap. -/
theorem Filling.firstSlot_separated (P : Filling S φ) :
    ∀ (l : List (Fin P.graph.coupons)) {c c' : Fin P.graph.coupons}, c ∈ l → c' ∈ l → c ≠ c' →
      P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c + P.graph.size c ≤
          P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c' ∨
        P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c' + P.graph.size c' ≤
          P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c
  | [], _, _, h, _, _ => absurd h (List.not_mem_nil)
  | a :: l, c, c', h, h', hne => by
    simp only [List.map_cons, Filling.firstSlot]
    by_cases hc : a = c
    · subst hc
      rw [if_pos rfl, if_neg hne]
      exact Or.inl (by omega)
    by_cases hc' : a = c'
    · subst hc'
      rw [if_neg hc, if_pos rfl]
      exact Or.inr (by omega)
    rw [if_neg hc, if_neg hc']
    rcases P.firstSlot_separated l ((List.mem_cons.1 h).resolve_left (Ne.symm hc))
      ((List.mem_cons.1 h').resolve_left (Ne.symm hc')) hne with e | e
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The places of two coupons do not overlap. -/
theorem Filling.portStart_separated (P : Filling S φ) {c c' : Fin P.graph.coupons} (h : c ≠ c') :
    P.portStart c + P.graph.size c ≤ P.portStart c' ∨
      P.portStart c' + P.graph.size c' ≤ P.portStart c :=
  P.firstSlot_separated _ (List.mem_finRange c) (List.mem_finRange c') h

/-- A lift moves to one whose coupons are straight side by side. -/
theorem GraphLift.exists_straightCoupons (Q : GraphLift P) {b : ℝ} (hb : 0 < b) :
    ∃ Q' : GraphLift P, ∀ c, ∀ᶠ q in 𝓝ˢ box,
      Q'.coupon c q = straightCoupon P.ports (P.portStart c) (P.graph.size c) b q := by
  set S₀ : Fin P.graph.coupons → ℝ × ℝ × ℝ → E3 :=
    fun c => straightCoupon P.ports (P.portStart c) (P.graph.size c) b
  set K : Set E3 := {z | ∀ i, z i ∈ Icc (![0, 0, -1] i) (![1, 1, 1] i)}
  have hKbox : ∀ z, z ∈ K ↔ Knot.coords3 z ∈ box := fun z => by
    simp [K, box, Fin.forall_fin_succ, Knot.coords3_apply]
    tauto
  choose W hW hWK hWi hWe using fun c => (Q.isSpaceBox_coupon c).exists_chart
  have himg : ∀ c, ∀ y ∈ (Q.coupon c ∘ Knot.coords3) '' K, ∃ q ∈ box, Q.coupon c q = y ∧
      P.graph.coupon c q = Q.surgery (Knot.stereoInv y) := by
    rintro c _ ⟨z, hz, rfl⟩
    exact ⟨_, (hKbox z).1 hz, rfl, ((Q.coupon_eq c).self_of_nhdsSet _ ((hKbox z).1 hz)).2⟩
  obtain ⟨J, hJ, hJi, hJo, hJc⟩ := FurtherProofs.SurgeryHQFT.exists_boxesBall
    (o := Manifold.Orientation.euclidean 3)
    (lo := fun _ : Fin P.graph.coupons => ![0, 0, -1]) (hi := fun _ => ![1, 1, 1])
    (fun _ i => by fin_cases i <;> simp) hW (fun c z hz => hWK c ((hKbox z).1 hz))
    (e := fun c => Q.coupon c ∘ Knot.coords3) hWi hWe
    (fun c c' hne => disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, -, e⟩ := himg c y hy
      obtain ⟨q', hq', -, e'⟩ := himg c' y hy'
      exact (P.graph.coupon_disjoint c c' hne).ne_of_mem (mem_image_of_mem _ hq)
        (mem_image_of_mem _ hq') (e.trans e'.symm))
    (b := fun c => S₀ c ∘ Knot.coords3)
    (fun c => (det_straightCoupon_pos (P.graph.size_pos c) hb 0).2.1.injOn)
    (fun c z _ => by
      have h := det_straightCoupon_pos (g := P.ports) (p := P.portStart c)
        (P.graph.size_pos c) hb z
      have ho : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
          (S₀ c ∘ Knot.coords3) z :=
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ h.2.2
      exact ⟨isLocalDiffeomorphAt_of_preservesAt
        (Eventually.of_forall fun _ => h.1.contDiffAt) ho, ho⟩)
    (fun c c' hne => disjoint_left.2 fun y hy hy' => by
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', e⟩ := hy'
      have h := (straightCoupon_mem (g := P.ports) (p := P.portStart c) (P.graph.size_pos c) hb
        ((hKbox z).1 hz)).1
      have h' := (straightCoupon_mem (g := P.ports) (p := P.portStart c') (P.graph.size_pos c') hb
        ((hKbox z').1 hz')).1
      have e₀ : S₀ c' (Knot.coords3 z') 0 = S₀ c (Knot.coords3 z) 0 :=
        congrArg (fun y : E3 => y 0) e
      simp only [S₀] at e₀
      rw [e₀] at h'
      rcases P.portStart_separated hne with s | s <;>
      · have : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 s
        push_cast at this
        linarith [h.1, h.2, h'.1, h'.2])
    (k := id) (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph injective_id
    fun z => (Manifold.Orientation.euclidean 3).preservesAt_id z
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun c : Fin P.graph.coupons =>
    (FurtherProofs.SurgeryHQFT.isCompact_box ![0, 0, -1] ![1, 1, 1]).image
      (det_straightCoupon_pos (g := P.ports) (p := P.portStart c) (P.graph.size_pos c) hb
        0).1.continuous).isBounded.subset_ball 0
  obtain ⟨D, KD, hKD, hDK, hDo, hDJ⟩ := exists_compactlySupported_eqOn
    (contMDiff_iff_contDiff.1 hJ.contMDiff) hJi
    (fun z => Manifold.Orientation.det_pos_of_preservesAt_euclidean (hJo z)) R
  refine ⟨Q.moved D.symm hKD (fun z hz => ?_) ?_, fun c => ?_⟩
  · nth_rewrite 1 [← hDK z hz]
    exact D.symm_apply_apply z
  · exact hDo.of_inverse D.apply_symm_apply (D.contMDiff.mdifferentiable (by simp))
      (D.symm.contMDiff.mdifferentiable (by simp))
  have hmaps : MapsTo Skein.ofCoords3 box K := fun q hq => (hKbox _).2 (by simpa using hq)
  have hball : ∀ᶠ z in 𝓝ˢ K, S₀ c (Knot.coords3 z) ∈ ball (0 : E3) R :=
    (isOpen_ball.preimage
      (det_straightCoupon_pos (g := P.ports) (p := P.portStart c) (P.graph.size_pos c) hb
        0).1.continuous).mem_nhdsSet.2 fun z hz =>
      hR (mem_iUnion.2 ⟨c, mem_image_of_mem _ hz⟩)
  filter_upwards [(Skein.ofCoords3.continuous.tendsto_nhdsSet hmaps).eventually
    ((hJc c).and hball)] with q hq
  simp only [Function.comp_apply, Skein.coords3_ofCoords3] at hq
  show D.symm (Q.coupon c q) = S₀ c q
  rw [← hq.1, ← hDJ (ball_subset_closedBall hq.2)]
  exact D.symm_apply_apply _

end FieldTheoryResults.SurgeryHQFT

end
