/-
The moving run passes a negative crossing.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Create
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.ThirdEvent
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Waits
import Canon.FoamCategories.Ball.Proofs.StagedLoops.PairMove
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Third

/-!
# Passing a negative crossing

From beside the crossing the upper run makes a pair at the fold on the side of the moving run.
The moving run passes the middle zero by a positive third move, and at the other fold the middle
zero goes with the crossing it started with.  So the zero left takes the mark, and the passing is
carried between the same places.

## Main results

* `FloerLinks.Sweep.IsBendFrame.exists_passing`: **the passing is carried.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter Metric
open Diagram (PlaneDiagram vertProj)
open FloerLinks.MoveStep (InArcs IsMoveArcs arcCrossings)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The positions. -/
private abbrev Position : Type := (Fin 5 → ℝ) × ℝ × ℝ

/-- The moving run at `t` beside the middle zero. -/
def thirdPos (t : ℝ) : (Fin 5 → ℝ) × ℝ × ℝ := (![1, 0, 0, 0, 0], -5 / 2, t)

/-- Between two waits at one fold only the height of the bump changes. -/
theorem foldWait_segment {f : ℝ} (hf : f = -1 ∨ f = 1) (b₀ b₁ t : ℝ) :
    foldWait f b₀ + t • (foldWait f b₁ - foldWait f b₀) = foldWait f (b₀ + t * (b₁ - b₀)) := by
  refine Prod.ext ?_ (by simp [foldWait])
  ext i
  rcases hf with rfl | rfl <;> simp only [foldWait, foldPos_left, foldPos_right] <;>
    fin_cases i <;> (simp; try ring)

namespace IsBentFamily

variable {n : ℕ} {Q : Position → Link (𝓡 3) Space n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pos : Fin 3 → ℝ → ℝ} {ctr : Plane} {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s w δ f : ℝ}
  (hB : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s)
  (h : IsBendFrame I lo hi pos β d ψ₀ Y s) (hφ : IsFoldBump φ w δ) (hf : f = -1 ∨ f = 1)
  {v₀ : Position} (h₀ : ∃ D : PlaneDiagram n, D.IsProjectionOf (Q v₀))

include hB h hφ hf

/-- Near a waiting fold all crossings are zeros. -/
theorem exists_zero_of_isDouble {b : ℝ} (hb : |b| ≤ δ) (hne : b ≠ 0) {c : Plane} {r : ℝ}
    (hsub : closedBall c r ⊆ ball ctr R)
    (hnear : ∀ z ∈ closedBall c r, |(T (z - o)).1 - f| < 1 / 2) {l : Fin n} {θ : ℝ}
    (hd : IsDouble (Q (foldWait f b)) (Q (foldWait f b) l θ))
    (hin : vertProj (Q (foldWait f b) l θ) ∈ closedBall c r) :
    ∃ x, bentGap d φ (foldPos f 2 b) x = 0 ∧ |x - f| < 1 / 2 ∧
      crossCoord T o (Q (foldWait f b) l θ) = (x, β x) := by
  have hx := hnear _ hin
  rcases hB.boxPoint_of_isDouble (h.isBoxRegular_wait hφ hf hb hne)
    ((hB.box.open_iff _ l θ).1 (hsub hin)) hd with ⟨x, h0, he⟩ | he
  · exact ⟨x, h0, by rwa [← show (crossCoord T o (Q (foldWait f b) l θ)).1 = x by rw [he]], he⟩
  · rw [show (T (vertProj (Q (foldWait f b) l θ) - o)).1 = -f from he] at hx
    rcases hf with rfl | rfl <;> norm_num at hx

include h₀

/-- **A fold that makes or removes its pair is one move.** -/
theorem isMoveSegment_wait {c : Plane} {r b₀ b₁ : ℝ}
    (hord : b₀ = -δ ∧ b₁ = δ ∨ b₀ = δ ∧ b₁ = -δ)
    (hrest : ∀ b ∈ uIcc b₀ b₁, ∀ l θ, (vertProj (Q (foldWait f b) l θ) ∉ closedBall c r ∨
      vertProj (Q (foldWait f b₀) l θ) ∉ closedBall c r) →
        Q (foldWait f b) l θ = Q (foldWait f b₀) l θ)
    (harcs : ∀ P : Fin 2 → PlaneDiagram n, (P 0).IsProjectionOf (Q (foldWait f b₀)) →
      (P 1).IsProjectionOf (Q (foldWait f b₁)) →
      ∃ lo' hi', IsMoveArcs P c r ![I 0, I 1] lo' hi') :
    IsMoveSegment Q (foldWait f b₀) (foldWait f b₁) c r := by
  have hδ := hφ.height_pos
  have hproj : ∀ b, |b| ≤ δ → b ≠ 0 →
      ∃ D : PlaneDiagram n, D.IsProjectionOf (Q (foldWait f b)) := fun b hb hne =>
    hB.box.exists_projection h₀ (h.isBoxRegular_wait hφ hf hb hne)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      b₀ + t * (b₁ - b₀) ∈ uIcc b₀ b₁ ∧ |b₀ + t * (b₁ - b₀)| ≤ δ := fun t ht => by
    have hu := (convex_uIcc b₀ b₁).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht
    rw [smul_eq_mul] at hu
    refine ⟨hu, abs_le.2 ?_⟩
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨⟨1 / 2, fun t ht hne => ?_⟩, ?_, fun v hv => ?_⟩
  · rw [foldWait_segment hf]
    refine hproj _ (hmem t ht).2 fun e => hne ?_
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  · have hne : |b₀| ≤ δ ∧ b₀ ≠ 0 ∧ |b₁| ≤ δ ∧ b₁ ≠ 0 := by
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [abs_of_pos hδ, hδ.ne']
    obtain ⟨D₀, hD₀⟩ := hproj b₀ hne.1 hne.2.1
    obtain ⟨D₁, hD₁⟩ := hproj b₁ hne.2.2.1 hne.2.2.2
    obtain ⟨lo', hi', hA⟩ := harcs ![D₀, D₁] hD₀ hD₁
    exact ⟨![D₀, D₁], 2, _, lo', hi', hD₀, hD₁, hA⟩
  · rw [segment_eq_image'] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    dsimp only
    rw [foldWait_segment hf]
    exact hrest _ (hmem t ht).1

omit hφ in
/-- **The third move at the middle zero is carried** both with that zero marked and what is
outside its disc. -/
theorem isCarriedBetween_thirdPos {N : ℕ} {k : Type} [CommRing k] (hN : 2 ≤ N) {δ' : ℝ}
    (hφI : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hδ' : δ' ∈ Ioc (0 : ℝ) 1) (hχs : ContDiff ℝ ∞ χ)
    (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hχY : ∀ y, Y ≤ |y| → χ y = 0)
    (hone : ∀ x y, |x| ≤ δ' → (y = β x + bentGap d φ ![1, 0, 0, 0, 0] x ∨ y = β x) →
      χ y = 1 ∧ deriv χ y = 0)
    (hsimple : ∀ x, bentGap d φ ![1, 0, 0, 0, 0] x = 0 →
      deriv (bentGap d φ ![1, 0, 0, 0, 0]) x ≠ 0)
    (hzero : ∀ x ∈ Icc (-1 : ℝ) 1, bentGap d φ ![1, 0, 0, 0, 0] x = 0 ↔ x = 0) {c : Plane}
    {r : ℝ}
    (hdata : ∀ t₀ t₁, (t₀ = δ' ∧ t₁ = -δ') ∨ (t₀ = -δ' ∧ t₁ = δ') →
      (∀ t ∈ uIcc t₀ t₁, ∀ l θ, (vertProj (Q (thirdPos t) l θ) ∉ closedBall c r ∨
          vertProj (Q (thirdPos t₀) l θ) ∉ closedBall c r) →
        Q (thirdPos t) l θ = Q (thirdPos t₀) l θ) ∧
      ∀ P : Fin 2 → PlaneDiagram n, (P 0).IsProjectionOf (Q (thirdPos t₀)) →
        (P 1).IsProjectionOf (Q (thirdPos t₁)) →
        ∃ lo' hi', IsMoveArcs P c r I lo' hi' ∧
          (∀ q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q), pos q θ = 0 → θ ∈ Ioo (lo' q) (hi' q)) ∧
          ((∀ z ∈ arcCrossings (P 0) I lo' hi', z.1.1 ≠ 2) ∨
            ∀ z ∈ arcCrossings (P 0) I lo' hi', z.2.1 ≠ 2))
    {α P : Type*} {M : α → Fin n × ℝ} {C : P → Fin n × ℝ}
    (hM : ∀ e, M e = (I 0, runParam lo hi pos 0 0) ∨
      vertProj (Q (thirdPos (-(f * δ'))) (M e).1 (M e).2) ∉ closedBall c r)
    (hC : ∀ p, vertProj (Q (thirdPos (-(f * δ'))) (C p).1 (C p).2) ∉ closedBall c r) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hB.family
      (rfl : Q (thirdPos (-(f * δ'))) = Q (thirdPos (-(f * δ'))))
      (rfl : Q (thirdPos (f * δ')) = Q (thirdPos (f * δ')))) M M C C := by
  obtain ⟨hd₀, hd₁⟩ := hδ'
  have hfd : |f * δ'| = δ' := by rcases hf with rfl | rfl <;> simp [abs_of_pos hd₀]
  set x := -(f * δ') with hx
  set y := f * δ' with hy
  obtain ⟨hrest, harcs⟩ := hdata x y (by rcases hf with rfl | rfl <;> simp [x, y])
  have hQ' : Link.IsLinkFamily fun t => Q (thirdPos t) :=
    Link.IsLinkFamily.comp hB.family (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hgen : ∀ t ∈ uIcc x y, t ≠ 0 → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q (thirdPos t)) := by
    intro t ht hne
    have ht' : |t| ≤ δ' := by
      rcases mem_uIcc.1 ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [abs_le] <;>
        constructor <;> linarith [(abs_le.1 hfd.le).1, (abs_le.1 hfd.le).2]
    have := h.isBoxRegular_middle hφI hχs hχ hχY hd₀ hd₁ hone hsimple (a := 0) (b := t)
      (by simpa using hd₀.le) (by simpa using ht') fun h0 => hne (by
        rw [zero_add] at h0
        exact (hzero t (abs_le.1 (ht'.trans hd₁))).1 h0)
    refine hB.box.exists_projection (v := thirdPos t) h₀ (e := 0 + t) ?_
    convert this using 3
    all_goals simp [thirdPos]
    norm_num
  have hne : x ≠ 0 ∧ y ≠ 0 := by rcases hf with rfl | rfl <;> simp [x, y, hd₀.ne']
  obtain ⟨D₀, hD₀⟩ := hgen x left_mem_uIcc hne.1
  obtain ⟨D₁, hD₁⟩ := hgen y right_mem_uIcc hne.2
  obtain ⟨lo', hi', hA, hat, hside⟩ := harcs ![D₀, D₁] hD₀ hD₁
  have h7 : (0 : ℝ) ∈ Icc (-7 : ℝ) 7 := by norm_num
  obtain ⟨hθ, hθ0, -⟩ := h.runParam_spec (q := 0) (by decide) h7
  obtain ⟨hκ, hκ0, -⟩ := h.runParam_spec (q := 1) (by decide) h7
  have hz : bentGap d φ ![1, 0, 0, 0, 0] 0 = 0 := (hzero 0 (by norm_num)).2 rfl
  obtain ⟨-, p₀, p₁⟩ := hB.isDouble_root h (thirdPos x) h7 hz
  obtain ⟨-, q₀, q₁⟩ := hB.isDouble_root h (thirdPos y) h7 hz
  have key := isCarriedBetween_of_third (k := k) hQ' (t₀ := 0) (P := ![D₀, D₁]) hgen hD₀ hD₁ hA
    hrest hN (hat 0 (by decide) _ (Ioo_subset_Icc_self hθ) hθ0)
    (hat 1 (by decide) _ (Ioo_subset_Icc_self hκ) hκ0)
    (by
      show D₀ (I 0) (runParam lo hi pos 0 0) = D₀ (I 1) (runParam lo hi pos 1 0)
      rw [hD₀.1, hD₀.1]
      exact p₀.trans p₁.symm)
    ⟨Diagram.eq_of_vertProj_eq_of_apply_two_eq (q₀.trans p₀.symm)
        (hB.level _ _ 0 _ (Ioo_subset_Icc_self hθ)),
      Diagram.eq_of_vertProj_eq_of_apply_two_eq (q₁.trans p₁.symm)
        (hB.level _ _ 1 _ (Ioo_subset_Icc_self hκ))⟩
    hside (M := M) (τ := C) (fun e => (hM e).imp id .inr) hC
  convert key using 1
  refine Link.Isotopy.eq_of_toFun_eq (funext fun t => ?_)
  simp [Link.Isotopy.alongTo_apply, thirdPos]

end IsBentFamily

namespace IsBentFamily

variable {n : ℕ} {Q : Position → Link (𝓡 3) Space n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pos : Fin 3 → ℝ → ℝ} {ctr : Plane} {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s w δ : ℝ}
  (hB : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s)
  (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include hB h

/-- A zero lies at its point of the base. -/
theorem boxPoint_rootMark {v : Position} {a b : ℝ} (ha : -7 ≤ a) (hb : b ≤ 7)
    (hz : HasOneZeroIn (bentGap d φ v.1) a b) :
    IsDouble (Q v) (Q v (rootMark I lo hi pos d φ a b v).1 (rootMark I lo hi pos d φ a b v).2) ∧
      vertProj (Q v (rootMark I lo hi pos d φ a b v).1 (rootMark I lo hi pos d φ a b v).2) =
        o + T.symm (zeroIn (bentGap d φ v.1) a b, β (zeroIn (bentGap d φ v.1) a b)) ∧
      crossCoord T o (Q v (rootMark I lo hi pos d φ a b v).1 (rootMark I lo hi pos d φ a b v).2) =
        (zeroIn (bentGap d φ v.1) a b, β (zeroIn (bentGap d φ v.1) a b)) := by
  obtain ⟨hmem, h0, -⟩ := hz.spec
  obtain ⟨hd, hp, -⟩ := hB.isDouble_root h v ⟨ha.trans hmem.1, hmem.2.trans hb⟩ h0
  refine ⟨hd, hp, ?_⟩
  rw [crossCoord, rootMark]
  dsimp only
  rw [hp, add_sub_cancel_left, T.apply_symm_apply]

variable (hφ : IsFoldBump φ w δ) {N : ℕ} {k : Type} [CommRing k] (hN : 2 ≤ N)
  (hmaps : MovePlacement.HasMoveMaps N) {v₀ : Position}
  (h₀ : ∃ D : PlaneDiagram n, D.IsProjectionOf (Q v₀)) {δ' : ℝ}
  (hδ' : δ' ∈ Ioc (0 : ℝ) 1) (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
  (hχY : ∀ y, Y ≤ |y| → χ y = 0)
  (hone : ∀ x y, |x| ≤ δ' → (y = β x + bentGap d φ ![1, 0, 0, 0, 0] x ∨ y = β x) →
    χ y = 1 ∧ deriv χ y = 0)
  (hfold : ∀ f, f = -1 ∨ f = 1 → ∃ c r, closedBall c r ⊆ ball ctr R ∧
    (∀ z ∈ closedBall c r, |(T (z - o)).1 - f| < 1 / 2) ∧
    (∀ x ∈ Icc (-6 : ℝ) 6, x ≠ -(2 * f) → bentGap d φ (foldPos f 2 δ) x = 0 →
      o + T.symm (x, β x) ∈ ball c r) ∧
    ∀ b₀ b₁, (b₀ = -δ ∧ b₁ = δ) ∨ (b₀ = δ ∧ b₁ = -δ) →
      IsMoveSegment Q (foldWait f b₀) (foldWait f b₁) c r)
  (hthird : ∃ c r, closedBall c r ⊆ ball ctr R ∧ (∀ z ∈ closedBall c r, |(T (z - o)).1| < 1) ∧
    ∀ t₀ t₁, (t₀ = δ' ∧ t₁ = -δ') ∨ (t₀ = -δ' ∧ t₁ = δ') →
      (∀ t ∈ uIcc t₀ t₁, ∀ l θ, (vertProj (Q (thirdPos t) l θ) ∉ closedBall c r ∨
          vertProj (Q (thirdPos t₀) l θ) ∉ closedBall c r) →
        Q (thirdPos t) l θ = Q (thirdPos t₀) l θ) ∧
      ∀ P : Fin 2 → PlaneDiagram n, (P 0).IsProjectionOf (Q (thirdPos t₀)) →
        (P 1).IsProjectionOf (Q (thirdPos t₁)) →
        ∃ lo' hi', IsMoveArcs P c r I lo' hi' ∧
          (∀ q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q), pos q θ = 0 → θ ∈ Ioo (lo' q) (hi' q)) ∧
          ((∀ z ∈ arcCrossings (P 0) I lo' hi', z.1.1 ≠ 2) ∨
            ∀ z ∈ arcCrossings (P 0) I lo' hi', z.2.1 ≠ 2))
  {α P : Type} {A : α → Fin n × ℝ} {C : P → Fin n × ℝ} {x₀ : α}
  (hA : ∀ x, x ≠ x₀ → ¬ InArcs I lo hi (A x).1 (A x).2 ∧
    IsDouble (Q v₀) (Q v₀ (A x).1 (A x).2))
  (hx₁ : (A x₀).1 = I 0) (hx₂ : (A x₀).2 ∈ Icc (lo 0) (hi 0)) (hx₃ : pos 0 (A x₀).2 = 5 / 2)
  (hC : ∀ p, ¬ InArcs I lo hi (C p).1 (C p).2 ∧ ¬ IsDouble (Q v₀) (Q v₀ (C p).1 (C p).2))

include hφ hN hmaps h₀ hδ' hχs hχ hχY hone hfold hthird hA hx₁ hx₂ hx₃ hC

set_option maxHeartbeats 800000 in
-- the drawings at the waypoints have large types
/-- **From beside the crossing to beyond it**, starting on the side of the fold `f`. -/
theorem isCarriedBetween_passing {f e e' : ℝ}
    (hside : f = -1 ∧ e ∈ Ico (-2) 0 ∨ f = 1 ∧ e ∈ Ioc 0 2)
    (hside' : f = -1 ∧ e' ∈ Ioc 0 2 ∨ f = 1 ∧ e' ∈ Ico (-2) 0) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hB.family
      (rfl : Q (0, e, 0) = Q (0, e, 0)) (rfl : Q (0, e', 0) = Q (0, e', 0))) A A C C := by
  classical
  have hf : f = -1 ∨ f = 1 := hside.imp And.left And.left
  have hf' : -f = -1 ∨ -f = 1 := by rcases hf with rfl | rfl <;> norm_num
  have hδ := hφ.height_pos
  have hbp : |δ| ≤ δ := (abs_of_pos hδ).le
  have hbn : |-δ| ≤ δ := by rw [abs_neg]; exact hbp
  have hout : ∀ {c : Plane} {r : ℝ}, closedBall c r ⊆ ball ctr R → ∀ {j θ},
      ¬ InArcs I lo hi j θ → ∀ v, vertProj (Q v j θ) ∉ closedBall c r :=
    fun hsub _ _ hj v hv => hj ((hB.box.open_iff v _ _).1 (hsub hv))
  -- the marks in both phases
  let A₁ : α → Position → Fin n × ℝ := fun x v =>
    if x = x₀ then rootMark I lo hi pos d φ (-6) 6 v else A x
  let A₃ : α ⊕ Fin 2 → Position → Fin n × ℝ := Sum.elim
    (fun x v => if x = x₀ then
      rootMark I lo hi pos d φ (beyondFold (-f)).1 (beyondFold (-f)).2 v else A x)
    ![rootMark I lo hi pos d φ (-1) 1,
      rootMark I lo hi pos d φ (beyondFold f).1 (beyondFold f).2]
  have hA₁ : ∀ x, (∃ c, ¬ InArcs I lo hi (c : Fin n × ℝ).1 c.2 ∧
      IsDouble (Q v₀) (Q v₀ c.1 c.2) ∧ ∀ v, A₁ x v = c) ∨
      ∃ ab ∈ ({(-6, 6)} : Set (ℝ × ℝ)),
        ∀ v, A₁ x v = rootMark I lo hi pos d φ ab.1 ab.2 v := by
    intro x
    by_cases hx : x = x₀
    · exact .inr ⟨_, rfl, fun v => if_pos hx⟩
    · exact .inl ⟨A x, (hA x hx).1, (hA x hx).2, fun v => if_neg hx⟩
  have hA₃ : ∀ x, (∃ c, ¬ InArcs I lo hi (c : Fin n × ℝ).1 c.2 ∧
      IsDouble (Q v₀) (Q v₀ c.1 c.2) ∧ ∀ v, A₃ x v = c) ∨
      ∃ ab ∈ threeIntervals, ∀ v, A₃ x v = rootMark I lo hi pos d φ ab.1 ab.2 v := by
    rintro (x | q)
    · by_cases hx : x = x₀
      · exact .inr ⟨_, (beyondFold_spec hf').1, fun v => if_pos hx⟩
      · exact .inl ⟨A x, (hA x hx).1, (hA x hx).2, fun v => if_neg hx⟩
    · fin_cases q
      · exact .inr ⟨(-1, 1), by simp [threeIntervals], fun v => rfl⟩
      · exact .inr ⟨beyondFold f, (beyondFold_spec hf).1, fun v => rfl⟩
  -- the zeros where a fold waits
  have hthree : ∀ g, g = -1 ∨ g = 1 → ∀ ab ∈ threeIntervals,
      HasOneZeroIn (bentGap d φ (foldPos g 2 δ)) ab.1 ab.2 := fun g hg ab hab =>
    h.foldPos_three hφ hg (by norm_num) (by norm_num) hbp (by linarith)
      (by rcases hab with rfl | rfl | rfl <;> norm_num)
  have hlt7 : ∀ ab ∈ threeIntervals, -7 ≤ ab.1 ∧ ab.2 ≤ 7 := by
    simp [threeIntervals]
    norm_num
  have hmid : ((-1 : ℝ), (1 : ℝ)) ∈ threeIntervals := by simp [threeIntervals]
  -- marks at the fold before the pair are those after
  have hfar : ∀ g, g = -1 ∨ g = 1 → rootMark I lo hi pos d φ (-6) 6 (foldWait g (-δ)) =
      rootMark I lo hi pos d φ (beyondFold (-g)).1 (beyondFold (-g)).2 (foldWait g δ) := by
    intro g hg
    show (I 0, runParam lo hi pos 0 _) = (I 0, runParam lo hi pos 0 _)
    rw [show (foldWait g (-δ)).1 = foldPos g 2 (-δ) from rfl,
      show (foldWait g δ).1 = foldPos g 2 δ from rfl,
      (h.zeroIn_wait hφ hg hbn).1 (by linarith), (h.zeroIn_wait hφ hg hbp).2 hδ]
  obtain ⟨cf, rf, hsub, hnear, hball, hseg⟩ := hfold f hf
  obtain ⟨cg, rg, hsub', hnear', hball', hseg'⟩ := hfold (-f) hf'
  obtain ⟨ct, rt, hsubt, hneart, hdata⟩ := hthird
  -- regular ways
  have hwait : ∀ {e : ℝ}, f = -1 ∧ e ∈ Ico (-2) 0 ∨ f = 1 ∧ e ∈ Ioc 0 2 →
      IsTwoWay N k hB.family (0, e, 0) (foldWait f (-δ)) A₁ C := fun he =>
    hB.isTwoWay_tail h hφ hN h₀ hA₁ he rfl hC
  have hwait' : IsTwoWay N k hB.family (0, e', 0) (foldWait (-f) (-δ)) A₁ C :=
    hB.isTwoWay_tail h hφ hN h₀ hA₁ (f := -f) (by
      rcases hside' with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · exact .inr ⟨neg_neg _, he⟩
      · exact .inl ⟨rfl, he⟩) rfl hC
  have hhalf : IsTwoWay N k hB.family (foldWait f δ) (thirdPos (-(f * δ'))) A₃ C :=
    hB.isTwoWay_half h hφ hN h₀ hA₃ hf rfl hC hδ' hχs hχ hχY hone
  have hhalf' : IsTwoWay N k hB.family (foldWait (-f) δ) (thirdPos (f * δ')) A₃ C := by
    have := hB.isTwoWay_half h hφ hN h₀ hA₃ hf' rfl hC hδ' hχs hχ hχY hone (k := k)
    rwa [neg_mul, neg_neg] at this
  have h00 : foldPos f 0 0 = ![1, 0, 0, 0, 0] := by rcases hf with rfl | rfl <;> simp [foldPos]
  have hz₀ := h.foldPos_three hφ hf (c := 0) (b := 0) (by norm_num) (by norm_num)
    (by simpa using hδ.le) (by norm_num) (u := -1) (v := 1) (by norm_num)
  have hsimple := (h.foldPos_simple hφ hf (c := 0) (b := 0) (by norm_num) (by norm_num)
    (by simpa using hδ.le) (by norm_num)).1
  rw [h00] at hz₀ hsimple
  have hzero : ∀ x ∈ Icc (-1 : ℝ) 1, bentGap d φ ![1, 0, 0, 0, 0] x = 0 ↔ x = 0 := by
    have h0 : bentGap d φ ![1, 0, 0, 0, 0] 0 = 0 := by
      rw [bentGap_of_abs_le d φ (fun i => by fin_cases i <;> simp) (by norm_num)]
      simp [rawGap]
    intro x hx
    rw [hz₀.spec.2.2 x hx, ← (hz₀.spec.2.2 0 (by norm_num)).1 h0]
  have hzmid : zeroIn (bentGap d φ ![1, 0, 0, 0, 0]) (-1) 1 = 0 :=
    zeroIn_eq (by norm_num) hzero
  have hside₃ : ∀ ab ∈ threeIntervals,
      HasOneZeroIn (bentGap d φ ![1, 0, 0, 0, 0]) ab.1 ab.2 := fun ab hab => by
    rw [← h00]
    exact h.foldPos_three hφ hf (by norm_num) (by norm_num) (by simpa using hδ.le) (by norm_num)
      (by rcases hab with rfl | rfl | rfl <;> norm_num)
  have hoff₃ : ∀ g, g = -1 ∨ g = 1 → vertProj (Q (thirdPos (-(f * δ')))
      (rootMark I lo hi pos d φ (beyondFold g).1 (beyondFold g).2 (thirdPos (-(f * δ')))).1
      (rootMark I lo hi pos d φ (beyondFold g).1 (beyondFold g).2 (thirdPos (-(f * δ')))).2) ∉
        closedBall ct rt := by
    intro g hg hmem
    obtain ⟨hab, -, hrange⟩ := beyondFold_spec hg
    have hz := hside₃ _ hab
    have hb := (hB.boxPoint_rootMark h (v := thirdPos (-(f * δ'))) (hlt7 _ hab).1 (hlt7 _ hab).2
      hz).2.2
    have := hneart _ hmem
    rw [show (T (vertProj _ - o)).1 = _ from congrArg Prod.fst hb] at this
    exact absurd (hrange _ hz.spec.1).2.2 (not_le.2 this)
  -- the third move between the halves
  have hcross : IsCarriedBetween N k (Link.Isotopy.alongTo hB.family
      (rfl : Q (thirdPos (-(f * δ'))) = Q (thirdPos (-(f * δ'))))
      (rfl : Q (thirdPos (f * δ')) = Q (thirdPos (f * δ'))))
      (fun x => A₃ x (thirdPos (-(f * δ')))) (fun x => A₃ x (thirdPos (f * δ'))) C C := by
    have hsame : (fun x => A₃ x (thirdPos (f * δ'))) = fun x => A₃ x (thirdPos (-(f * δ'))) := by
      funext x
      rcases hA₃ x with ⟨c, -, -, he⟩ | ⟨ab, -, he⟩ <;> rw [he, he]
      rfl
    rw [hsame]
    refine hB.isCarriedBetween_thirdPos h hf h₀ hN hφ.mem_Icc hδ' hχs hχ hχY hone hsimple hzero
      hdata ?_ fun p => hout hsubt (hC p).1 _
    rintro (x | q)
    · by_cases hx : x = x₀
      · right
        rw [show A₃ (.inl x) (thirdPos (-(f * δ'))) = _ from if_pos hx]
        exact hoff₃ (-f) hf'
      · right
        rw [show A₃ (.inl x) (thirdPos (-(f * δ'))) = A x from if_neg hx]
        exact hout hsubt (hA x hx).1 _
    · fin_cases q
      · left
        show (I 0, runParam lo hi pos 0 (zeroIn (bentGap d φ ![1, 0, 0, 0, 0]) (-1) 1)) = _
        rw [hzmid]
      · exact .inr (hoff₃ f hf)
  obtain ⟨hc₁, -⟩ := hhalf _ _ (.inl ⟨rfl, rfl⟩)
  obtain ⟨-, hp₁⟩ := hhalf _ _ (.inr ⟨rfl, rfl⟩)
  obtain ⟨hc₂, hp₂⟩ := hhalf' _ _ (.inr ⟨rfl, rfl⟩)
  have hmiddle := (hc₁.alongTo_trans hB.family hcross hp₁).alongTo_trans hB.family hc₂ hp₂
  -- double points of the marks at a waiting fold
  have hone₁ : ∀ g, g = -1 ∨ g = 1 → HasOneZeroIn (bentGap d φ (foldWait g (-δ)).1) (-6) 6 :=
    fun g hg => h.foldPos_one hφ hg (by norm_num) (by norm_num) hbn (by linarith)
  have hmark : ∀ g, g = -1 ∨ g = 1 → ∀ ab ∈ threeIntervals,
      let M := rootMark I lo hi pos d φ ab.1 ab.2 (foldWait g δ)
      IsDouble (Q (foldWait g δ)) (Q (foldWait g δ) M.1 M.2) ∧
        vertProj (Q (foldWait g δ) M.1 M.2) = o + T.symm (zeroIn (bentGap d φ (foldPos g 2 δ))
          ab.1 ab.2, β (zeroIn (bentGap d φ (foldPos g 2 δ)) ab.1 ab.2)) := fun g hg ab hab =>
    let hb := hB.boxPoint_rootMark h (v := foldWait g δ) (hlt7 ab hab).1 (hlt7 ab hab).2
      (hthree g hg ab hab)
    ⟨hb.1, hb.2.1⟩
  -- the two zeros of a pair are in its disc and differ, and nothing else is
  have hpair : ∀ g, g = -1 ∨ g = 1 → ∀ {c r}, closedBall c r ⊆ ball ctr R →
      (∀ z ∈ closedBall c r, |(T (z - o)).1 - g| < 1 / 2) →
      (∀ x ∈ Icc (-6 : ℝ) 6, x ≠ -(2 * g) → bentGap d φ (foldPos g 2 δ) x = 0 →
        o + T.symm (x, β x) ∈ ball c r) →
      let p := rootMark I lo hi pos d φ (-1) 1 (foldWait g δ)
      let q := rootMark I lo hi pos d φ (beyondFold g).1 (beyondFold g).2 (foldWait g δ)
      let L := Q (foldWait g δ)
      (∀ u, u = p ∨ u = q → IsDouble L (L (u : Fin n × ℝ).1 u.2) ∧
        vertProj (L u.1 u.2) ∈ ball c r) ∧
      planeProj (L p.1 p.2) ≠ planeProj (L q.1 q.2) ∧
      ∀ l θ, IsDouble L (L l θ) → vertProj (L l θ) ∈ closedBall c r →
        planeProj (L l θ) = planeProj (L p.1 p.2) ∨ planeProj (L l θ) = planeProj (L q.1 q.2) := by
    intro g hg c r hsub hnear hball p q L
    obtain ⟨hab, -, hrange⟩ := beyondFold_spec hg
    have hzp : HasOneZeroIn (bentGap d φ (foldPos g 2 δ)) (-1) 1 := hthree g hg _ hmid
    replace hzp := hzp.spec
    have hzq := (hthree g hg _ hab).spec
    obtain ⟨hdp, hvp⟩ := hmark g hg _ hmid
    obtain ⟨hdq, hvq⟩ := hmark g hg _ hab
    obtain ⟨hq₁, hq₂, hq₃⟩ := hrange _ hzq.1
    have hne : zeroIn (bentGap d φ (foldPos g 2 δ)) (-1) 1 ≠
        zeroIn (bentGap d φ (foldPos g 2 δ)) (beyondFold g).1 (beyondFold g).2 := fun e => by
      have hg0 := (h.gap_wait hφ hg hbp).1
      have hm := hzp.1
      rw [e] at hm
      have hval : zeroIn (bentGap d φ (foldPos g 2 δ)) (beyondFold g).1 (beyondFold g).2 = g := by
        rcases hg with rfl | rfl <;> linarith [hm.1, hm.2, hq₁]
      have h0 : bentGap d φ (foldPos g 2 δ) g = 0 :=
        (congrArg (bentGap d φ (foldPos g 2 δ)) hval).symm.trans hzq.2.1
      rw [hg0] at h0
      rcases hg with rfl | rfl <;> linarith
    refine ⟨?_, fun e => hne ?_, fun l θ hd hin => ?_⟩
    · rintro u (rfl | rfl)
      · refine ⟨hdp, hvp ▸ hball _ ⟨by linarith [hzp.1.1], by linarith [hzp.1.2]⟩ (fun e => ?_)
          hzp.2.1⟩
        rcases hg with rfl | rfl <;> linarith [hzp.1.1, hzp.1.2]
      · refine ⟨hdq, hvq ▸ hball _ (abs_le.1 hq₂) (fun e => ?_) hzq.2.1⟩
        rcases hg with rfl | rfl <;> linarith
    · have e' := (hvp.symm.trans (vertProj_eq_iff.2 e)).trans hvq
      exact congrArg Prod.fst (T.symm.injective (add_left_cancel e'))
    · obtain ⟨x, h0, hx, hbox⟩ := hB.exists_zero_of_isDouble h hφ hg hbp hδ.ne' hsub hnear hd hin
      have hv : vertProj (L l θ) = o + T.symm (x, β x) := by
        rw [← hbox, crossCoord, T.symm_apply_apply, add_sub_cancel]
      obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
      by_cases hm : x ∈ Icc (-1 : ℝ) 1
      · refine .inl (vertProj_eq_iff.1 (hv.trans (Eq.trans ?_ hvp.symm)))
        rw [(hzp.2.2 x hm).1 h0]
      · have hx' : x ∈ Icc (beyondFold g).1 (beyondFold g).2 := by
          simp only [mem_Icc, not_and_or, not_le] at hm
          rcases hg with rfl | rfl <;> rcases hm with hm | hm <;> norm_num [beyondFold] <;>
            constructor <;> linarith
        refine .inr (vertProj_eq_iff.1 (hv.trans (Eq.trans ?_ hvq.symm)))
        rw [(hzq.2.2 x hx').1 h0]
  have hnone : ∀ g, g = -1 ∨ g = 1 → ∀ {c r}, closedBall c r ⊆ ball ctr R →
      (∀ z ∈ closedBall c r, |(T (z - o)).1 - g| < 1 / 2) → ∀ l θ,
      IsDouble (Q (foldWait g (-δ))) (Q (foldWait g (-δ)) l θ) →
        vertProj (Q (foldWait g (-δ)) l θ) ∉ closedBall c r := by
    intro g hg c r hsub hnear l θ hd hin
    obtain ⟨x, h0, hx, -⟩ :=
      hB.exists_zero_of_isDouble h hφ hg hbn (neg_ne_zero.2 hδ.ne') hsub hnear hd hin
    obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
    have hxr : x ∈ Icc (-6 : ℝ) 6 := by rcases hg with rfl | rfl <;> constructor <;> linarith
    have hxz : x = -(2 * g) := by
      rw [((hone₁ g hg).spec.2.2 x hxr).1 h0]
      exact (h.zeroIn_wait hφ hg hbn).1 (by linarith)
    rcases hg with rfl | rfl <;> linarith
  -- a zero at twice a fold's distance is outside the other disc
  have hfarOut : ∀ g, g = -1 ∨ g = 1 → ∀ {c r}, (∀ z ∈ closedBall c r,
      |(T (z - o)).1 - g| < 1 / 2) → let M := rootMark I lo hi pos d φ (-6) 6 (foldWait g (-δ))
      vertProj (Q (foldWait g (-δ)) M.1 M.2) ∉ closedBall c r := by
    intro g hg c r hnear M hin
    have hb := (hB.boxPoint_rootMark h (v := foldWait g (-δ)) (a := -6) (b := 6) (by norm_num)
      (by norm_num) (hone₁ g hg)).2.2
    have := hnear _ hin
    rw [show (T (vertProj _ - o)).1 = _ from congrArg Prod.fst hb] at this
    rw [show zeroIn (bentGap d φ (foldWait g (-δ)).1) (-6) 6 = -(2 * g) from
      (h.zeroIn_wait hφ hg hbn).1 (by linarith)] at this
    rcases hg with rfl | rfl <;> norm_num at this
  obtain ⟨hcs, hpl⟩ := hwait hside _ _ (.inl ⟨rfl, rfl⟩)
  obtain ⟨-, hps⟩ := hwait hside _ _ (.inr ⟨rfl, rfl⟩)
  obtain ⟨hce, hpe⟩ := hwait' _ _ (.inr ⟨rfl, rfl⟩)
  have hstatic : ∀ x, x ≠ x₀ → ∀ v, IsDouble (Q v) (Q v (A x).1 (A x).2) := fun x hx v =>
    hB.box.isDouble_static (hA x hx).1 v₀ v (hA x hx).2
  obtain ⟨hpq, hpne, hpin⟩ := hpair f hf hsub hnear hball
  obtain ⟨hpq', hpne', hpin'⟩ := hpair (-f) hf' hsub' hnear' hball'
  have hfq : rootMark I lo hi pos d φ (beyondFold f).1 (beyondFold f).2 (foldWait (-f) δ) =
      rootMark I lo hi pos d φ (-6) 6 (foldWait (-f) (-δ)) := by
    rw [hfar (-f) hf', neg_neg]
  have hxy := hseg (-δ) δ (.inl ⟨rfl, rfl⟩)
  have hzw := hseg' δ (-δ) (.inr ⟨rfl, rfl⟩)
  have hblock := isCarriedBetween_pairMoves (k := k) hN hmaps hB.family hxy hzw
    (A := fun x => A₁ x (foldWait f (-δ))) (A' := fun x => A₃ (.inl x) (foldWait (-f) δ))
    (p := A₃ (.inr 0) (foldWait f δ)) (q := A₃ (.inr 1) (foldWait f δ))
    (p' := A₃ (.inr 0) (foldWait (-f) δ)) (q' := A₃ (.inr 1) (foldWait (-f) δ)) (x₀ := x₀)
    (C := C) ?_ (hnone f hf hsub hnear) hpq hpne hpin ?_ ?_ ?_ ?_ ?_ (hnone (-f) hf' hsub' hnear')
    (fun i => ⟨fun hd => (hC i).2 (hB.box.isDouble_static (hC i).1 _ v₀ hd),
      hout hsub (hC i).1 _, fun hd => (hC i).2 (hB.box.isDouble_static (hC i).1 _ v₀ hd),
      hout hsub' (hC i).1 _⟩) ?_
  · have hw : Function.update (fun x => A₃ (.inl x) (foldWait (-f) δ)) x₀
        (A₃ (.inr 1) (foldWait (-f) δ)) = fun x => A₁ x (foldWait (-f) (-δ)) := by
      funext x
      by_cases hx : x = x₀
      · subst hx
        rw [Function.update_self, show A₁ x (foldWait (-f) (-δ)) = _ from if_pos rfl]
        exact hfq
      · rw [Function.update_of_ne hx, show A₁ x (foldWait (-f) (-δ)) = _ from if_neg hx]
        exact if_neg hx
    rw [hw] at hblock
    have hall := (hcs.alongTo_trans hB.family hblock hps).alongTo_trans hB.family hce hpe
    have hrest : ∀ t, (fun x => A₁ x (0, t, 0)) = A := fun t => by
      funext x
      by_cases hx : x = x₀
      · subst hx
        rw [show A₁ x (0, t, 0) = _ from if_pos rfl]
        obtain ⟨hc, hu⟩ := h.combination_one φ le_rfl le_rfl (by norm_num) (r := 5 / 2)
          (by norm_num) (fun _ => rfl) (fun h' => absurd h' (lt_irrefl _))
          (g := (0 : Fin 5 → ℝ)) (by ext i; fin_cases i <;> simp)
        show (I 0, runParam lo hi pos 0 (zeroIn (bentGap d φ 0) (-6) 6)) = A x
        rw [(hu _ hc.spec.2.1).1, ← (h.runParam_spec (q := 0) (by decide)
          (show (5 / 2 : ℝ) ∈ Icc (-7 : ℝ) 7 by norm_num)).2.2 _ hx₂ hx₃, ← hx₁]
      · exact if_neg hx
    rw [hrest, hrest] at hall
    exact hall
  · intro x
    by_cases hx : x = x₀
    · subst hx
      simp only [A₁, if_pos]
      exact ⟨(hB.boxPoint_rootMark h (by norm_num) (by norm_num) (hone₁ f hf)).1,
        hfarOut f hf hnear⟩
    · simp only [A₁, if_neg hx]
      exact ⟨hstatic x hx _, hout hsub (hA x hx).1 _⟩
  · intro x hx
    simp only [A₃, Sum.elim_inl, if_neg hx]
    exact ⟨hstatic x hx _, hout hsub' (hA x hx).1 _⟩
  · show IsDouble _ (Q (foldWait (-f) δ) (rootMark I lo hi pos d φ (beyondFold f).1
      (beyondFold f).2 (foldWait (-f) δ)).1 _) ∧ _
    refine ⟨(hmark (-f) hf' _ (beyondFold_spec hf).1).1, fun hin => ?_⟩
    have hb := (hB.boxPoint_rootMark h (v := foldWait (-f) δ) (hlt7 _ (beyondFold_spec hf).1).1
      (hlt7 _ (beyondFold_spec hf).1).2 (hthree (-f) hf' _ (beyondFold_spec hf).1)).2.2
    have := hnear' _ hin
    change |(crossCoord T o (Q (foldWait (-f) δ)
      (rootMark I lo hi pos d φ (beyondFold f).1 (beyondFold f).2 (foldWait (-f) δ)).1
      (rootMark I lo hi pos d φ (beyondFold f).1 (beyondFold f).2 (foldWait (-f) δ)).2)).1 - -f| <
        1 / 2 at this
    rw [hb] at this
    dsimp only at this
    have hval := (h.zeroIn_wait hφ hf' hbp).2 hδ
    rw [neg_neg] at hval
    rw [show (foldWait (-f) δ).1 = foldPos (-f) 2 δ from rfl, hval] at this
    rcases hf with rfl | rfl <;> norm_num at this
  · simp only [A₃, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, if_pos]
    rintro u (rfl | rfl)
    exacts [hpq' _ (.inr rfl), hpq' _ (.inl rfl)]
  · simp only [A₃, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, if_pos]
    exact fun e => hpne' e.symm
  · simp only [A₃, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, if_pos]
    exact fun l θ hd hin => (hpin' l θ hd hin).symm
  · convert hmiddle using 1
    · funext x
      rcases x with x | q
      · show A₁ x (foldWait f (-δ)) = if x = x₀ then _ else A x
        by_cases hx : x = x₀
        · simp only [A₁, if_pos hx]
          exact hfar f hf
        · simp only [A₁, if_neg hx]
      · fin_cases q <;> rfl
    · funext x
      rcases x with x | q
      · rfl
      · fin_cases q <;> rfl

end IsBentFamily

/-- **The passing is carried**, with suitable bumps. -/
theorem IsBendFrame.exists_passing {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {I : Fin 3 → Fin n}
    {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
    {β d ψ₀ : ℝ → ℝ} {Y s : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
    {ctr : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ}
    {o : EuclideanSpace ℝ (Fin 2)}
    {Q₀ : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {φ₀ χ₀ : ℝ → ℝ}
    (h₀ : IsBentFamily Q₀ I lo hi pos ctr R T o β d ψ₀ φ₀ χ₀ s)
    (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N) :
    ∃ φ χ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, Y ≤ |y| → χ y = 0) ∧
      ∀ {Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
        (hB : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s) {v₀ : (Fin 5 → ℝ) × ℝ × ℝ},
        (∃ D : PlaneDiagram n, D.IsProjectionOf (Q v₀)) →
      ∀ {α P : Type} [DecidableEq α] {A : α → Fin n × ℝ} {C : P → Fin n × ℝ} {x₀ : α},
        (∀ x, x ≠ x₀ → ¬ InArcs I lo hi (A x).1 (A x).2 ∧
          IsDouble (Q v₀) (Q v₀ (A x).1 (A x).2)) →
        (A x₀).1 = I 0 → (A x₀).2 ∈ Icc (lo 0) (hi 0) → pos 0 (A x₀).2 = 5 / 2 →
        (∀ p, ¬ InArcs I lo hi (C p).1 (C p).2 ∧ ¬ IsDouble (Q v₀) (Q v₀ (C p).1 (C p).2)) →
      ∀ {e e' : ℝ}, (e ∈ Ico (-2) 0 ∧ e' ∈ Ioc 0 2 ∨ e ∈ Ioc 0 2 ∧ e' ∈ Ico (-2) 0) →
        IsCarriedBetween N k (Link.Isotopy.alongTo hB.family
          (rfl : Q (0, e, 0) = Q (0, e, 0)) (rfl : Q (0, e', 0) = Q (0, e', 0))) A A C C := by
  obtain ⟨η₁, hη₁, hleft⟩ := h.exists_create h₀ (f := -1) (e := -3 / 2)
    (g := fun b => ![1, 0, -2, b, 0]) (.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨η₂, hη₂, hright⟩ := h.exists_create h₀ (f := 1) (e := -7 / 2)
    (g := fun b => ![1, 0, 2, 0, -b]) (.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨η₃, hη₃, hmiddle⟩ := h.exists_third h₀
  obtain ⟨φ, δ, hφ, hδle⟩ := exists_isFoldBump (w := min (1 / 4) (min η₁ η₂))
    (lt_min (by norm_num) (lt_min hη₁ hη₂)) (min_le_left _ _) (lt_min hη₁ hη₂)
  have hr : 0 < min η₃ 1 := lt_min hη₃ one_pos
  let χ : ContDiffBump (β 0) := ⟨min η₃ 1 / 2, min η₃ 1, half_pos hr, half_lt_self hr⟩
  obtain ⟨δ₀, hδ₀, hthird⟩ := hmiddle χ (min_le_left _ _)
  have hcont : Continuous fun x : ℝ => |β x - β 0| + |x ^ 3 - 3 * x| :=
    ((h.smooth_base.continuous.sub continuous_const).abs).add
      ((continuous_pow 3).sub (continuous_const.mul continuous_id)).abs
  obtain ⟨ρ, hρ, hclose⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto 0).eventually_lt_const (show _ < min η₃ 1 / 2 by simpa using half_pos hr))
  set δ' := min (min (δ₀ / 2) (ρ / 2)) 1 with hδ'
  have hδ'pos : 0 < δ' := lt_min (lt_min (half_pos hδ₀) (half_pos hρ)) one_pos
  have hδ'₀ : δ' < δ₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hg : ∀ x : ℝ, |x| ≤ 1 → bentGap d φ ![1, 0, 0, 0, 0] x = x ^ 3 - 3 * x := fun x hx => by
    rw [bentGap_of_abs_le d φ (fun i => by fin_cases i <;> simp) (hx.trans (by norm_num))]
    simp [rawGap]
  have hone : ∀ x y, |x| ≤ δ' → (y = β x + bentGap d φ ![1, 0, 0, 0, 0] x ∨ y = β x) →
      χ y = 1 ∧ deriv χ y = 0 := by
    intro x y hx hy
    have hlt := hclose (show dist x 0 < ρ by
      rw [Real.dist_eq, sub_zero]
      exact (hx.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hρ))
    have hy' : y ∈ closedBall (β 0) χ.rIn := by
      rw [mem_closedBall, Real.dist_eq]
      rcases hy with rfl | rfl
      · rw [hg x (hx.trans (min_le_right _ _))]
        calc |β x + (x ^ 3 - 3 * x) - β 0| = |(β x - β 0) + (x ^ 3 - 3 * x)| := by ring_nf
          _ ≤ min η₃ 1 / 2 := (abs_add_le _ _).trans hlt.le
      · change |β x - β 0| ≤ min η₃ 1 / 2
        linarith [abs_nonneg (x ^ 3 - 3 * x)]
    have h1 := χ.one_of_mem_closedBall hy'
    exact ⟨h1, IsLocalMax.deriv_eq_zero
      (Eventually.of_forall fun z => χ.le_one.trans_eq h1.symm)⟩
  have hχY : ∀ y, Y ≤ |y| → χ y = 0 := by
    intro y hy
    refine χ.zero_of_le_dist ?_
    have hb : |β 0| + 5 ≤ Y := by
      have key : ∀ g₂ : ℝ, |g₂| ≤ 11 → |β 0 + g₂| ≤ Y := fun g₂ hg₂ => by
        have := (h.bound φ hφ.mem_Icc ![0, 1, g₂, 0, 0] 0 (by norm_num)).2
        rwa [bentGap_of_abs_le d φ (fun i => by fin_cases i <;> simp [hg₂]) (by norm_num),
          show rawGap d φ ![0, 1, g₂, 0, 0] 0 = g₂ by simp [rawGap]] at this
      rcases le_total 0 (β 0) with hp | hp
      · linarith [(abs_le.1 (key 5 (by norm_num))).2, abs_of_nonneg hp]
      · linarith [(abs_le.1 (key (-5) (by norm_num))).1, abs_of_nonpos hp]
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub y (β 0), min_le_right η₃ 1]
  refine ⟨φ, χ, hφ.smooth, χ.contDiff, hφ.mem_Icc, fun _ => ⟨χ.nonneg, χ.le_one⟩, hχY, ?_⟩
  intro Q hB v₀ hv₀ α P _ A C x₀ hA h₁ h₂ h₃ hC e e' he
  have hw : min (1 / 4) (min η₁ η₂) ≤ η₁ ∧ min (1 / 4) (min η₁ η₂) ≤ η₂ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hfold : ∀ f, f = -1 ∨ f = 1 → ∃ c r, closedBall c r ⊆ ball ctr R ∧
      (∀ z ∈ closedBall c r, |(T (z - o)).1 - f| < 1 / 2) ∧
      (∀ x ∈ Icc (-6 : ℝ) 6, x ≠ -(2 * f) → bentGap d φ (foldPos f 2 δ) x = 0 →
        o + T.symm (x, β x) ∈ ball c r) ∧
      ∀ b₀ b₁, (b₀ = -δ ∧ b₁ = δ) ∨ (b₀ = δ ∧ b₁ = -δ) →
        IsMoveSegment Q (foldWait f b₀) (foldWait f b₁) c r := by
    rintro f (rfl | rfl)
    · obtain ⟨c, r, -, hsub, hnear, hball, hmoves⟩ :=
        hleft hφ hw.1 (hδle.trans (min_le_left _ _)) hB
      have hwait : ∀ b, foldWait (-1) b = (![1, 0, -2, b, 0], -3 / 2, 0) := fun b => by
        rw [foldWait, foldPos_left]
        norm_num
      refine ⟨c, r, hsub, hnear, by simpa [foldPos_left] using hball, fun b₀ b₁ hb => ?_⟩
      refine hB.isMoveSegment_wait h hφ (.inl rfl) hv₀ hb ?_ ?_
      · intro b
        rw [hwait, hwait]
        exact (hmoves b₀ b₁ hb).1 b
      · rw [hwait, hwait]
        exact (hmoves b₀ b₁ hb).2
    · obtain ⟨c, r, -, hsub, hnear, hball, hmoves⟩ :=
        hright hφ hw.2 (hδle.trans (min_le_right _ _)) hB
      have hwait : ∀ b, foldWait 1 b = (![1, 0, 2, 0, -b], -7 / 2, 0) := fun b => by
        rw [foldWait, foldPos_right]
        norm_num
      refine ⟨c, r, hsub, hnear, by simpa [foldPos_right] using hball, fun b₀ b₁ hb => ?_⟩
      refine hB.isMoveSegment_wait h hφ (.inr rfl) hv₀ hb ?_ ?_
      · intro b
        rw [hwait, hwait]
        exact (hmoves b₀ b₁ hb).1 b
      · rw [hwait, hwait]
        exact (hmoves b₀ b₁ hb).2
  obtain ⟨c, r, -, hsub, hnear, hdata⟩ := hthird δ' ⟨hδ'pos, hδ'₀⟩ hB
  have key := fun (f : ℝ) hs hs' => hB.isCarriedBetween_passing h hφ (k := k) hN hmaps hv₀
    ⟨hδ'pos, min_le_right _ _⟩ χ.contDiff (fun _ => ⟨χ.nonneg, χ.le_one⟩) hχY hone hfold
    ⟨c, r, hsub, hnear, hdata⟩ hA h₁ h₂ h₃ hC (f := f) (e := e) (e' := e') hs hs'
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  exacts [key (-1) (.inl ⟨rfl, ha⟩) (.inl ⟨rfl, hb⟩), key 1 (.inr ⟨rfl, ha⟩) (.inr ⟨rfl, hb⟩)]

end FloerLinks.Sweep

end
