/-
One waiting square gives way to its fragment.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.DeepFaces
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SpliceSquare
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SquarePlane
import Canon.DefectTQFT.RTDefect.Proofs.Value.NearlySubstitution

/-!
# The step of the substitution

A waiting square of a carried network which nearly follows the prescription gives way, inside a
plane beyond the collar, to the fragment of a vertex and edges of the same value.  The new network
follows the prescription nearly, has fewer waiting squares and the same vectors.  Step by step,
a network of the prescription with the same vectors is reached.

## Main results

* `FieldTheoryResults.RTDefect.IsCouponPlane.hasDiscFaces`: the faces after the substitution.
* `FieldTheoryResults.RTDefect.exists_waitingStep`: the step.
* `FieldTheoryResults.RTDefect.exists_isFRS_haveEqualVectors`: its iteration on sheets of walls.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology DGGPR DefectTQFT DefectTQFT.FRS
open DefectTQFT.FRS.Network DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Faces

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} [IsEmpty X.Bulk]
  {H : Network X} {c : Fin H.graph.coupons} {l r : ℝ} {place : H.LegIndex c → ℝ}
  {Ψ : ℝ × ℝ → X.carrier}

/-- In a coupon plane the shadow is the rectangle with the half lines of the legs. -/
theorem IsCouponPlane.mem_shadow_iff (h : IsCouponPlane H c l r place Ψ) (hlr : l < r)
    (q : ℝ × ℝ) : Ψ q ∈ H.shadow ↔ q ∈ Icc l r ×ˢ Icc (1 / 3 : ℝ) (2 / 3) ∨
      ∃ j, q.1 = place j ∧ q.2 ∈ sideHeights j.1 := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hic : i = c
      · exact Or.inl (h.injective.mem_set_image.1 (h.plaque_subset hlr.le (hic ▸ hi)))
      · exact absurd (mem_range_self q) (disjoint_left.1 (h.only i hic) hi)
    · obtain ⟨ρ, -, s, hs, e⟩ := mem_iUnion₂.1 hx
      obtain ⟨j, -, hp, hh, -⟩ := h.ribbon ρ s hs q e
      exact Or.inr ⟨j, hp, hh⟩
  · rintro (hq | ⟨j, hp, hh⟩)
    · rw [show (1 : ℝ) / 3 = (1 + 0) / 3 by norm_num, show (2 : ℝ) / 3 = (1 + 1) / 3 by norm_num]
        at hq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      have hsq : ((q.1 - l) / (r - l), 3 * q.2 - 1) ∈ unitSquare :=
        ⟨⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
          by linarith, by linarith⟩
      obtain ⟨σ, hσ, -⟩ := h.square
      refine Or.inl (mem_iUnion.2 ⟨c, σ ⟨_, hsq⟩, (σ ⟨_, hsq⟩).2, ?_⟩)
      refine ((hσ ⟨_, hsq⟩).symm.trans (congrArg Ψ ?_))
      simp only [rectPoint, div_mul_cancel₀ _ (by linarith : r - l ≠ 0)]
      exact Prod.ext (by ring) (by ring)
    · obtain ⟨s, hs, e⟩ := h.line j q.2 hh
      exact Or.inr (mem_iUnion₂.2 ⟨(legAt j).1, fun p => isEmptyElim p, s, hs,
        e.trans (congrArg Ψ (Prod.ext hp.symm rfl))⟩)

/-- **The faces after a substitution** at a coupon plane beyond the collar are discs. -/
theorem IsCouponPlane.hasDiscFaces (h : IsCouponPlane H c l r place Ψ) (hl : 0 < l) (hlr : l < r)
    (hr : r < 1) {d : X.carrier → ℝ} {π : X.carrier → X.carrier} (hcol : IsCollar d π)
    (hsh : H.IsShiftedBoundary d π) (hfaces : HasDiscFaces d H.shadow)
    (hdeep : ∀ q, 1 < d (Ψ q)) {T : StraightData A} {fan : T.Coupon → Bool}
    (hF : T.IsFragment fan) (hT : HasLegsOf T H c place) (j₀ : H.LegIndex c) {F H' : Network X}
    (hFs : F.shadow = Ψ '' T.picture)
    (heq : H'.shadow = F.shadow ∩ Ψ '' spliceBox ∪ H.shadow \ Ψ '' spliceBox) :
    HasDiscFaces d H'.shadow := by
  classical
  obtain ⟨δ, hδ, hδ4, hδl, hδr, hδj, hδt, hδd⟩ : ∃ δ > (0 : ℝ), δ < 1 / 4 ∧ δ < l ∧ r < 1 - δ ∧
      (∀ j, δ < place j ∧ place j < 1 - δ) ∧ (∀ t, δ < T.place t ∧ T.place t < 1 - δ) ∧
      ∀ d, δ < (T.rect d).1.1 ∧ (T.rect d).1.2 < 1 - δ := by
    have hlt : ∀ {x : ℝ}, 0 < x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < x := fun hx =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
    have hin : ∀ {x y : ℝ}, 0 < x → y < 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < x ∧ y < 1 - δ :=
      fun hx hy => (hlt hx).and ((hlt (sub_pos.2 hy)).mono fun δ hδ => by linarith)
    have hev := (hlt (show (0 : ℝ) < 1 / 4 by norm_num)).and ((hin hl hr).and
      ((eventually_all.2 fun t : T.Ribbon => hin (T.place_mem t).1 (T.place_mem t).2).and
        (eventually_all.2 fun d : T.Coupon => hin (T.rect_mem d).1 (T.rect_mem d).2.2.1)))
    obtain ⟨δ, ⟨h4, ⟨h1, h2⟩, ht, hd⟩, h0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨δ, h0, h4, h1, h2, fun j => ?_, ht, hd⟩
    obtain ⟨t, e, -⟩ := hT.leg j
    exact e ▸ ht t
  have hbd : ∀ t, (T.levels t).1 < 1 ∧ 0 < (T.levels t).2 := fun t =>
    ⟨(hF.lower t).elim (fun e => by rw [e]; norm_num) fun e => e.1.2,
      (hF.upper t).elim (fun e => by rw [e]; norm_num) fun e => e.1.1⟩
  have hFm : ∀ q, Ψ q ∈ F.shadow ↔ q ∈ T.picture := fun q => by
    rw [hFs, h.injective.mem_set_image]
  -- beside the lower base of the box, and beside the upper one
  set lo : Finset ℝ := (Finset.univ.filter fun j : H.LegIndex c => j.1 = false).image place
  set top : Finset ℝ := (Finset.univ.filter fun j : H.LegIndex c => j.1 = true).image place
  have hlo : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 - δ) (-1 + δ) →
      (Ψ q ∈ H.shadow ↔ q.1 ∈ lo) ∧ (q ∈ T.picture ↔ q.1 ∈ lo) := fun q ⟨hq, hq'⟩ => by
    constructor <;> simp only [lo, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    · rw [h.mem_shadow_iff hlr]
      constructor
      · rintro (hm | ⟨⟨_ | _, i⟩, hp, hh⟩)
        · linarith [hm.2.1]
        · exact ⟨⟨false, i⟩, rfl, hp.symm⟩
        · linarith [show 2 / 3 ≤ q.2 from hh]
      · rintro ⟨j, hj, hp⟩
        exact Or.inr ⟨j, hp.symm, by rw [hj]; show q.2 ≤ 1 / 3; linarith⟩
    · constructor
      · rintro (hm | hm)
        · obtain ⟨t, hp, h1, h2⟩ := mem_iUnion.1 hm
          rcases hF.lower t with e | e
          · obtain ⟨j, hj, hjp⟩ := hT.low t e
            exact ⟨j, hj, hjp.trans hp.symm⟩
          · linarith [e.1.1]
        · obtain ⟨d, -, h1, -⟩ := mem_iUnion.1 hm
          linarith [(hF.heights d).1]
      · rintro ⟨j, hj, hp⟩
        obtain ⟨t, e, he⟩ := hT.leg j
        rw [hj, cond_false] at he
        exact Or.inl (mem_iUnion.2 ⟨t, (e.trans hp).symm, by rw [he]; linarith,
          by linarith [(hbd t).2]⟩)
  have htop : ∀ q : ℝ × ℝ, q.2 ∈ Icc (2 - δ) (2 + δ) →
      (Ψ q ∈ H.shadow ↔ q.1 ∈ top) ∧ (q ∈ T.picture ↔ q.1 ∈ top) := fun q ⟨hq, hq'⟩ => by
    constructor <;> simp only [top, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    · rw [h.mem_shadow_iff hlr]
      constructor
      · rintro (hm | ⟨⟨_ | _, i⟩, hp, hh⟩)
        · linarith [hm.2.2]
        · linarith [show q.2 ≤ 1 / 3 from hh]
        · exact ⟨⟨true, i⟩, rfl, hp.symm⟩
      · rintro ⟨j, hj, hp⟩
        exact Or.inr ⟨j, hp.symm, by rw [hj]; show 2 / 3 ≤ q.2; linarith⟩
    · constructor
      · rintro (hm | hm)
        · obtain ⟨t, hp, h1, h2⟩ := mem_iUnion.1 hm
          rcases hF.upper t with e | e
          · obtain ⟨j, hj, hjp⟩ := hT.high t e
            exact ⟨j, hj, hjp.trans hp.symm⟩
          · linarith [e.1.2]
        · obtain ⟨d, -, -, h2⟩ := mem_iUnion.1 hm
          linarith [(hF.heights d).2]
      · rintro ⟨j, hj, hp⟩
        obtain ⟨t, e, he⟩ := hT.leg j
        rw [hj, cond_true] at he
        exact Or.inl (mem_iUnion.2 ⟨t, (e.trans hp).symm, by linarith [(hbd t).1],
          by rw [he]; linarith⟩)
  have hside : ∀ q : ℝ × ℝ, q.1 ≤ 0 + δ ∨ 1 - δ ≤ q.1 → Ψ q ∉ H.shadow ∧ q ∉ T.picture := by
    intro q hq
    refine ⟨fun hm => ?_, ?_⟩
    · rcases (h.mem_shadow_iff hlr q).1 hm with hm | ⟨j, hp, -⟩
      · rcases hq with hq | hq <;> linarith [hm.1.1, hm.1.2]
      · rcases hq with hq | hq <;> linarith [(hδj j).1, (hδj j).2]
    · rintro (hm | hm)
      · obtain ⟨t, hp, -⟩ := mem_iUnion.1 hm
        rcases hq with hq | hq <;> linarith [(hδt t).1, (hδt t).2, show q.1 = T.place t from hp]
      · obtain ⟨d, ⟨h1, h2⟩, -⟩ := mem_iUnion.1 hm
        rcases hq with hq | hq <;> linarith [(hδd d).1, (hδd d).2]
  -- inside the closed box the new shadow is the drawing
  have hbox : Ψ ⁻¹' H'.shadow ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2 =
      T.picture ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2 := by
    refine Set.ext fun q => and_congr_left fun ⟨⟨h1, h2⟩, h3, h4⟩ => ?_
    rw [mem_preimage, heq, mem_union, mem_inter_iff, Set.mem_sdiff, hFm,
      h.injective.mem_set_image]
    by_cases hq : q ∈ spliceBox
    · simp [hq]
    simp only [hq, and_false, false_or, not_false_eq_true, and_true]
    rcases h1.eq_or_lt with e | h1'
    · exact iff_of_false (hside q (Or.inl (by linarith))).1 (hside q (Or.inl (by linarith))).2
    rcases h2.eq_or_lt with e | h2'
    · exact iff_of_false (hside q (Or.inr (by linarith))).1 (hside q (Or.inr (by linarith))).2
    rcases h3.eq_or_lt with e | h3'
    · have := hlo q ⟨by linarith, by linarith⟩
      exact this.1.trans this.2.symm
    rcases h4.eq_or_lt with e | h4'
    · have := htop q ⟨by linarith, by linarith⟩
      exact this.1.trans this.2.symm
    exact absurd ⟨⟨h1', h2'⟩, h3', h4'⟩ hq
  refine hasDiscFaces_of_shadow_eq (δ := δ) hcol.1 h.smooth.continuous h.injective hdeep
    (isClosed_shadow H) (isClosed_shadow H') (fun x hx => mem_shadow_of_depth_eq_one hsh hx)
    hfaces zero_lt_one (by norm_num) hδ heq
    (fun q hq => ⟨(hside q hq).1, fun _ => (hFm q).not.2 (hside q hq).2⟩)
    (fun q hq => ⟨(hlo q hq).1, fun _ => (hFm q).trans (hlo q hq).2⟩)
    (fun q hq => ⟨(htop q hq).1, fun _ => (hFm q).trans (htop q hq).2⟩) ⟨place j₀, ?_⟩ ?_
  · rw [Finset.mem_union]
    cases hj : j₀.1
    · exact Or.inl (Finset.mem_image.2 ⟨j₀, by simp [hj], rfl⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨j₀, by simp [hj], rfl⟩)
  · exact hbox ▸ hF.connected

omit [IsEmpty X.Bulk] in
/-- The lines of a fragment of the multiplication are those of the legs of its square. -/
theorem hasLegsOf_mul {a b : ℝ} {ha : 0 < a} {hab : a < b} {hb : b < 1}
    (e : MulLine ≃ H.LegIndex c) (he : ∀ t, place (e t) = (mulSquare A a b ha hab hb).place t)
    (hs : (e .left).1 = false ∧ (e .right).1 = false ∧ (e .out).1 = true) :
    HasLegsOf (mulFragment A a b ha hab hb) H c place where
  low t ht := by
    cases t <;> norm_num at ht
    exacts [⟨_, hs.1, he .left⟩, ⟨_, hs.2.1, he .right⟩]
  high t ht := by
    cases t <;> norm_num at ht
    exact ⟨_, hs.2.2, he .out⟩
  not_through
    | .left | .right => Or.inr ⟨by norm_num, by norm_num⟩
    | .fanLeft | .out | .fanRight => Or.inl ⟨by norm_num, by norm_num⟩
  leg j := by
    obtain ⟨t, rfl⟩ := e.surjective j
    cases t
    · exact ⟨.left, (he .left).symm, by rw [hs.1]; rfl⟩
    · exact ⟨.right, (he .right).symm, by rw [hs.2.1]; rfl⟩
    · exact ⟨.out, (he .out).symm, by rw [hs.2.2]; rfl⟩

omit [IsEmpty X.Bulk] in
/-- The lines of a fragment of the comultiplication are those of the legs of its square. -/
theorem hasLegsOf_comul {y z : ℝ} {hy : 0 < y} {hyz : y < z} {hz : z < 1}
    (e : ComulLine ≃ H.LegIndex c) (he : ∀ t, place (e t) = (comulSquare A y z hy hyz hz).place t)
    (hs : (e .inp).1 = false ∧ (e .left).1 = true ∧ (e .right).1 = true) :
    HasLegsOf (comulFragment A y z hy hyz hz) H c place where
  low t ht := by
    cases t <;> norm_num at ht
    exact ⟨_, hs.1, he .inp⟩
  high t ht := by
    cases t <;> norm_num at ht
    exacts [⟨_, hs.2.1, he .left⟩, ⟨_, hs.2.2, he .right⟩]
  not_through
    | .inp => Or.inr ⟨by norm_num, by norm_num⟩
    | .fanLeft | .left | .right => Or.inl ⟨by norm_num, by norm_num⟩
  leg j := by
    obtain ⟨t, rfl⟩ := e.surjective j
    cases t
    · exact ⟨.inp, (he .inp).symm, by rw [hs.1]; rfl⟩
    · exact ⟨.left, (he .left).symm, by rw [hs.2.1]; rfl⟩
    · exact ⟨.right, (he .right).symm, by rw [hs.2.2]; rfl⟩

end Faces

section Step

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)

include hθ hd

/-- **The substitution at one square**, from a plane in which it shows data of one value with a
fragment. -/
theorem exists_step_of_plane {A : C} [FrobeniusObj A] {X : WorldSheet k A} [IsEmpty X.Bulk]
    {D : Double X} {H : Network X} (hH : IsNearlyFRS H) {B} (hB : FRS.IsCarried D H B)
    {c : Fin H.graph.coupons} (hc : IsPendingCoupon H c) {dep : X.carrier → ℝ}
    {π : X.carrier → X.carrier} (hcol : IsCollar dep π) (hsh : H.IsShiftedBoundary dep π)
    (hfaces : HasDiscFaces dep H.shadow)
    (hpend : ∀ c, IsPendingCoupon H c → ∀ q ∈ unitSquare, 1 < dep (H.plaque c q))
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1) {place : H.LegIndex c → ℝ}
    {Ψ : ℝ × ℝ → X.carrier} (h : IsCouponPlane H c l r place Ψ) (hdeep : ∀ q, 1 < dep (Ψ q))
    (j₀ : H.LegIndex c) {T T' : StraightData A} (hsub : IsSubstitute hθ.1.2 T.sketch T'.sketch)
    (hshow : ShowsSketch H Ψ T) {fan : T'.Coupon → Bool} (hF : T'.IsFragment fan)
    (hT : HasLegsOf T' H c place) :
    ∃ H' : Network X, IsNearlyFRS H' ∧
      Nat.card {c // IsPendingCoupon H' c} < Nat.card {c // IsPendingCoupon H c} ∧
      HaveEqualVectors Z.map Z.unit D H H' := by
  obtain ⟨F, H', hFs, hnear, hshow', hagree⟩ :=
    exists_spliceSquare (D := D) h hl hlr.le hr hH hc hdeep hF hT
  have hn := hnear.isNearlyFRS hH hcol hsh hpend
    (h.hasDiscFaces hl hlr hr hcol hsh hfaces hdeep hF hT j₀ hFs hnear.shadow_eq)
  obtain ⟨B', hB'⟩ := hnear.exists_isCarried hcol hn hB
  refine ⟨H', hn, ?_, ⟨iff_of_true ⟨B, hB⟩ ⟨B', hB'⟩, fun M M' hM hM' => ?_⟩⟩
  · have := hnear.ncard_lt hH
    rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
  · exact fillingVector_eq_of_showsSketch Z hθ hd
      (planeChart h.smooth h.injective h.positive h.interior) hsub hshow hshow' hH.slice
      hH.vertical hn.slice hn.vertical hagree hM hM'

/-- **The step**: a waiting square of a carried nearly prescribed network gives way to a fragment
without changing the vectors. -/
theorem exists_waitingStep {A : C} [FrobeniusObj A] {X : WorldSheet k A} [IsEmpty X.Bulk]
    (D : Double X) {H : Network X} (hH : IsNearlyFRS H) (hB : ∃ B, FRS.IsCarried D H B)
    (c : Fin H.graph.coupons) (hc : IsPendingCoupon H c) :
    ∃ H' : Network X, IsNearlyFRS H' ∧
      Nat.card {c // IsPendingCoupon H' c} < Nat.card {c // IsPendingCoupon H c} ∧
      HaveEqualVectors Z.map Z.unit D H H' := by
  obtain ⟨dep, π, hcol, hsh, hfaces, hpend⟩ := hH.decomposition
  obtain ⟨B, hB⟩ := hB
  rcases exists_squarePlane D hH.slice hc (V := {x | 1 < dep x})
      (isOpen_lt continuous_const hcol.1.contMDiff.continuous)
      (image_subset_iff.2 fun q hq => hpend c hc q hq) with
    ⟨Ψ, place, e, hΨ, hV, he, hs, hshow⟩ | ⟨Ψ, place, e, hΨ, hV, he, hs, hshow⟩
  · exact exists_step_of_plane Z hθ hd hH hB hc hcol hsh hfaces hpend (by norm_num) (by norm_num)
      (by norm_num) hΨ (fun q => hV (mem_range_self q)) (e .left)
      (isSubstitute_mul hθ.1.2 A _ _ _ _ _) hshow (isFragment_mul A _ _ _ _ _)
      (hasLegsOf_mul e he hs)
  · exact exists_step_of_plane Z hθ hd hH hB hc hcol hsh hfaces hpend (by norm_num) (by norm_num)
      (by norm_num) hΨ (fun q => hV (mem_range_self q)) (e .inp)
      (isSubstitute_comul hθ.1.2 A _ _ _ _ _) hshow (isFragment_comul A _ _ _ _ _)
      (hasLegsOf_comul e he hs)

/-- **Nearly prescribed networks on sheets of walls** have the vectors of prescribed ones. -/
theorem exists_isFRS_haveEqualVectors {A : WallAlgebra θ} {Y : WorldSheet k A.obj}
    (hY : IsWallSheet Y) (D : Double Y) {H : Network Y} (hH : IsNearlyFRS H) {B}
    (hB : FRS.IsCarried D H B) :
    ∃ N : Network Y, N.IsFRS D ∧ HaveEqualVectors Z.map Z.unit D H N := by
  have := hY.isEmpty_bulk
  exact exists_isFRS_haveEqualVectors_of_step Z hY D
    (fun h hB => exists_waitingStep Z hθ hd D h hB) hH ⟨B, hB⟩

end Step

end FieldTheoryResults.RTDefect

end
