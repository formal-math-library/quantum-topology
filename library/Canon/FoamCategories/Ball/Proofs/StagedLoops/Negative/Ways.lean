/-
The regular ways of the passing of a negative crossing.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Folds

/-!
# Regular ways to and between the folds

From the position at rest, the moving run beside the crossing, straight segments of regular
positions lead to the fold on that side before it makes a pair.  From the fold after it has made
one they lead to the third move at the middle zero.  All are carried both ways.

## Main definitions

* `FloerLinks.Sweep.IsTwoWay`: carried both ways between marks that follow the position.

## Main results

* `FloerLinks.Sweep.IsBentFamily.isTwoWay_tail`: **the way from rest to a fold**.
* `FloerLinks.Sweep.IsBentFamily.isTwoWay_half`: **the way from a fold to the third move**.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram)
open FloerLinks.MoveStep (InArcs)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The positions. -/
private abbrev Position : Type := (Fin 5 → ℝ) × ℝ × ℝ

variable (N : ℕ) (k : Type) [CommRing k] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {α P : Type*}

/-- Between the two positions the family is carried both ways, and has drawings at both with the
places. -/
def IsTwoWay {Q : V → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q) (p q : V)
    (M : α → V → Fin n × ℝ) (C : P → Fin n × ℝ) : Prop :=
  ∀ x y, (x = p ∧ y = q ∨ x = q ∧ y = p) →
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
        (fun e => M e x) (fun e => M e y) C C ∧
      ∃ (a : SameLink.Drawing (Q x)) (m : α → Fin a.diagram.numCrossings)
        (π : P → a.diagram.Piece), IsPlacedAt a m π (fun e => M e x) C

variable {N k}

/-- Ways compose. -/
theorem IsTwoWay.trans {Q : V → Link (𝓡 3) Space n} {hQ : Link.IsLinkFamily Q} {p q r : V}
    {M : α → V → Fin n × ℝ} {C : P → Fin n × ℝ} (h : IsTwoWay N k hQ p q M C)
    (h' : IsTwoWay N k hQ q r M C) : IsTwoWay N k hQ p r M C := by
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · obtain ⟨hc, hx⟩ := h x q (.inl ⟨rfl, rfl⟩)
    obtain ⟨hc', hq⟩ := h' q y (.inl ⟨rfl, rfl⟩)
    exact ⟨hc.alongTo_trans hQ hc' hq, hx⟩
  · obtain ⟨hc, hx⟩ := h' x q (.inr ⟨rfl, rfl⟩)
    obtain ⟨hc', hq⟩ := h q y (.inr ⟨rfl, rfl⟩)
    exact ⟨hc.alongTo_trans hQ hc' hq, hx⟩

/-- The three intervals about the folds. -/
def threeIntervals : Set (ℝ × ℝ) := {(-6, -1), (-1, 1), (1, 6)}

/-- Where a fold waits before it makes a pair (`b < 0`) or after (`0 < b`), the moving run above
the other fold. -/
def foldWait (f b : ℝ) : (Fin 5 → ℝ) × ℝ × ℝ := (foldPos f 2 b, -5 / 2 - f, 0)

namespace IsBendFrame

variable {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s w δ : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
  (hφ : IsFoldBump φ w δ)

include h hφ

/-- A combination with the moving run upright off its root gives a regular position. -/
theorem combination_regular {a l r e : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hal : a + l ≤ 1)
    (hr : |r| ≤ 5 / 2) (hd : a + l < 1 → r = 5 / 2) (hcub : 0 < a → r = 5 / 2 ∨ r = -(5 / 2))
    {g : Fin 5 → ℝ} (hg : g = ![a, l, -a * (r ^ 3 - 3 * r) - l * r, 0, 0]) (he : |e| ≤ 11)
    (hx : 5 / 2 + e ∈ Icc (-8 : ℝ) 9) (hne : 5 / 2 + e ≠ r) :
    (∃ e', IsBoxRegular β (bentGap d φ g) (movingGraph ψ₀ χ (e, 0)) e') ∧
      ∀ ab ∈ ({(-6, 6)} : Set (ℝ × ℝ)), HasOneZeroIn (bentGap d φ g) ab.1 ab.2 := by
  obtain ⟨h1, h2⟩ := h.combination_one φ ha hl hal hr hd hcub hg
  refine ⟨⟨_, h.isBoxRegular_upright hφ.mem_Icc he hx (fun x hx' => (h2 x hx').2)
    fun h0 => hne (h2 _ h0).1⟩, fun ab hab => ?_⟩
  rw [mem_singleton_iff.1 hab]
  exact h1

/-- A fold off the touch gives a regular position. -/
theorem fold_regular {f c b : ℝ} (hf : f = -1 ∨ f = 1) (hc : -2 < c) (hc' : c ≤ 17 / 2)
    (hb : |b| ≤ δ) (hne : 2 - c + b ≠ 0) :
    ∃ e', IsBoxRegular β (bentGap d φ (foldPos f c b)) (movingGraph ψ₀ χ (-5 / 2 - f, 0)) e' := by
  obtain ⟨h1, h2⟩ := h.foldPos_simple hφ hf hc hc' hb hne
  refine ⟨_, h.isBoxRegular_upright hφ.mem_Icc ?_ ?_ h1 ?_⟩
  · rcases hf with rfl | rfl <;> rw [abs_le] <;> constructor <;> norm_num
  · rcases hf with rfl | rfl <;> constructor <;> norm_num
  · rwa [show 5 / 2 + (-5 / 2 - f) = -f by ring]

end IsBendFrame

namespace IsBentFamily

variable {Q : Position → Link (𝓡 3) Space n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pos : Fin 3 → ℝ → ℝ} {ctr : Plane} {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s w δ : ℝ}
  (hB : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s)
  (h : IsBendFrame I lo hi pos β d ψ₀ Y s) (hφ : IsFoldBump φ w δ) (hN : 2 ≤ N) {v₀ : Position}
  (h₀ : ∃ D : PlaneDiagram n, D.IsProjectionOf (Q v₀)) {M : α → Position → Fin n × ℝ}
  {C : P → Fin n × ℝ} {J : Set (ℝ × ℝ)}
  (hJ : ∀ ab ∈ J, -7 ≤ ab.1 ∧ ab.2 ≤ 7)
  (hM : ∀ x, (∃ c, ¬ InArcs I lo hi (c : Fin n × ℝ).1 c.2 ∧
      IsDouble (Q v₀) (Q v₀ c.1 c.2) ∧ ∀ v, M x v = c) ∨
    ∃ ab ∈ J, ∀ v, M x v = rootMark I lo hi pos d φ ab.1 ab.2 v)
  (hC : ∀ i, ¬ InArcs I lo hi (C i).1 (C i).2 ∧ ¬ IsDouble (Q v₀) (Q v₀ (C i).1 (C i).2))

include h hφ hN h₀ hJ hM hC

/-- A regular segment with one zero in each interval is a way. -/
theorem isTwoWay_segment {p q : Position}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, (∃ e, IsBoxRegular β (bentGap d φ (p + t • (q - p)).1)
        (movingGraph ψ₀ χ (p + t • (q - p)).2) e) ∧
      ∀ ab ∈ J, HasOneZeroIn (bentGap d φ (p + t • (q - p)).1) ab.1 ab.2) :
    IsTwoWay N k hB.family p q M C := by
  have hseg : ∀ v ∈ segment ℝ p q,
      (∃ e, IsBoxRegular β (bentGap d φ v.1) (movingGraph ψ₀ χ v.2) e) ∧
        ∀ ab ∈ J, HasOneZeroIn (bentGap d φ v.1) ab.1 ab.2 := fun v hv' => by
    rw [segment_eq_image'] at hv'
    obtain ⟨t, ht, rfl⟩ := hv'
    exact hv t ht
  have key : ∀ x y : Position, segment ℝ x y = segment ℝ p q →
      IsCarriedBetween N k (Link.Isotopy.alongTo hB.family (rfl : Q x = Q x) (rfl : Q y = Q y))
          (fun e => M e x) (fun e => M e y) C C ∧
        ∃ (a : SameLink.Drawing (Q x)) (m : α → Fin a.diagram.numCrossings)
          (π : P → a.diagram.Piece), IsPlacedAt a m π (fun e => M e x) C := fun x y e => by
    have hs := hB.isCarriedBetween_segment (k := k) h hN hφ.smooth h₀ (p := x) (q := y)
      (fun v hv' => (hseg v (e ▸ hv')).1) (M := M) (fun z => ?_) hC
    · exact ⟨hs.1, hs.2 x (left_mem_segment ℝ x y)⟩
    rcases hM z with ⟨c, hc, hd, he⟩ | ⟨ab, hab, he⟩
    · exact .inl ⟨c, hc, hd, fun v _ => he v⟩
    · exact .inr ⟨ab.1, ab.2, (hJ ab hab).1, (hJ ab hab).2,
        fun v hv' => ⟨(hseg v (e ▸ hv')).2 ab hab, he v⟩⟩
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [key x y rfl, key x y (segment_symm ℝ x y)]

omit hJ hC in
/-- **The way from rest to a fold before it makes a pair**, the moving run starting on its side. -/
theorem isTwoWay_tail {f e : ℝ} (hside : f = -1 ∧ e ∈ Ico (-2) 0 ∨ f = 1 ∧ e ∈ Ioc 0 2)
    (hJ₁ : J = {(-6, 6)})
    (hC : ∀ i, ¬ InArcs I lo hi (C i).1 (C i).2 ∧ ¬ IsDouble (Q v₀) (Q v₀ (C i).1 (C i).2)) :
    IsTwoWay N k hB.family (0, e, 0) (foldWait f (-δ)) M C := by
  subst hJ₁
  have hJ : ∀ ab ∈ ({(-6, 6)} : Set (ℝ × ℝ)), -7 ≤ ab.1 ∧ ab.2 ≤ 7 := by simp; norm_num
  have step := fun p q => hB.isTwoWay_segment (k := k) h hφ hN h₀ hJ hM hC (p := p) (q := q)
  have hδ := hφ.height_pos
  -- the fold is reached from its cubic
  have hfold : ∀ f : ℝ, f = -1 ∨ f = 1 →
      IsTwoWay N k hB.family (foldPos f (65 / 8) 0, -5 / 2 - f, 0) (foldWait f (-δ)) M C := by
    refine fun f hf => step _ _ fun t ht => ?_
    have hv : (foldPos f (65 / 8) 0, -5 / 2 - f, (0 : ℝ)) + t • (foldWait f (-δ) -
        (foldPos f (65 / 8) 0, -5 / 2 - f, 0)) =
        (foldPos f (65 / 8 - t * (49 / 8)) (-(t * δ)), -5 / 2 - f, 0) := by
      refine Prod.ext ?_ (by simp [foldWait])
      ext i
      rcases hf with rfl | rfl <;> simp only [foldWait, foldPos_left, foldPos_right] <;>
        fin_cases i <;> simp <;> ring
    rw [hv]
    have hneg : 2 - (65 / 8 - t * (49 / 8)) + -(t * δ) < 0 := by
      rcases ht.2.eq_or_lt with rfl | hlt
      · linarith
      · nlinarith [mul_nonneg ht.1 hδ.le]
    have hb : |-(t * δ)| ≤ δ := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg ht.1 hδ.le)]
      exact mul_le_of_le_one_left hδ.le ht.2
    refine ⟨h.fold_regular hφ hf (by linarith [ht.2]) (by linarith [ht.1]) hb hneg.ne,
      fun ab hab => ?_⟩
    rw [mem_singleton_iff.1 hab]
    exact h.foldPos_one hφ hf (by linarith [ht.2]) (by linarith [ht.1]) hb hneg
  rcases hside with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · refine (step _ ((0 : Fin 5 → ℝ), (-3 / 2 : ℝ), (0 : ℝ)) fun t ht => ?_).trans
      ((step _ ((![1, 0, -65 / 8, 0, 0] : Fin 5 → ℝ), (-3 / 2 : ℝ), (0 : ℝ)) fun t ht => ?_).trans
        ?_)
    · have hlt : (1 - t) * e + t * (-3 / 2) < 0 := by
        rcases ht.2.eq_or_lt with rfl | hlt
        · linarith
        · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hlt) he.2, ht.1]
      rw [show ((0 : Fin 5 → ℝ), e, (0 : ℝ)) + t • (((0 : Fin 5 → ℝ), (-3 / 2 : ℝ), (0 : ℝ)) -
        (0, e, 0)) = (0, (1 - t) * e + t * (-3 / 2), 0) by simp; ring]
      have hlow : -2 ≤ (1 - t) * e + t * (-3 / 2) := by nlinarith [he.1, ht.1, ht.2]
      refine h.combination_regular hφ le_rfl le_rfl (by norm_num) (r := 5 / 2) (by norm_num)
        (fun _ => rfl) (fun h' => absurd h' (lt_irrefl _)) ?_
        (abs_le.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ (by linarith)
      ext i
      fin_cases i <;> simp
    · rw [show ((0 : Fin 5 → ℝ), (-3 / 2 : ℝ), (0 : ℝ)) + t •
        (((![1, 0, -65 / 8, 0, 0] : Fin 5 → ℝ), (-3 / 2 : ℝ), (0 : ℝ)) - (0, -3 / 2, 0)) =
        (t • (![1, 0, -65 / 8, 0, 0] : Fin 5 → ℝ), -3 / 2, 0) by simp]
      refine h.combination_regular hφ ht.1 le_rfl (by linarith [ht.2]) (r := 5 / 2)
        (by norm_num) (fun _ => rfl) (fun _ => .inl rfl) ?_ (by norm_num) (by norm_num)
        (by norm_num)
      ext i
      fin_cases i <;> simp; ring
    · convert hfold (-1) (.inl rfl) using 2
      · rw [foldPos_left]
        norm_num
      · norm_num
  · refine (step _ ((0 : Fin 5 → ℝ), (1 / 2 : ℝ), (0 : ℝ)) fun t ht => ?_).trans
      ((step _ ((![0, 1, -5 / 2, 0, 0] : Fin 5 → ℝ), (1 / 2 : ℝ), (0 : ℝ)) fun t ht => ?_).trans
        ((step _ ((![0, 1, 5 / 2, 0, 0] : Fin 5 → ℝ), (-7 / 2 : ℝ), (0 : ℝ)) fun t ht => ?_).trans
          ((step _ ((![1, 0, 65 / 8, 0, 0] : Fin 5 → ℝ), (-7 / 2 : ℝ), (0 : ℝ))
            fun t ht => ?_).trans ?_)))
    · have hlt : 0 < (1 - t) * e + t * (1 / 2) := by
        rcases ht.2.eq_or_lt with rfl | hlt
        · linarith
        · nlinarith [mul_pos (sub_pos.2 hlt) he.1, ht.1]
      rw [show ((0 : Fin 5 → ℝ), e, (0 : ℝ)) + t • (((0 : Fin 5 → ℝ), (1 / 2 : ℝ), (0 : ℝ)) -
        (0, e, 0)) = (0, (1 - t) * e + t * (1 / 2), 0) by simp; ring]
      have hhigh : (1 - t) * e + t * (1 / 2) ≤ 2 := by nlinarith [he.2, ht.1, ht.2]
      refine h.combination_regular hφ le_rfl le_rfl (by norm_num) (r := 5 / 2) (by norm_num)
        (fun _ => rfl) (fun h' => absurd h' (lt_irrefl _)) ?_
        (abs_le.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ (by linarith)
      ext i
      fin_cases i <;> simp
    · rw [show ((0 : Fin 5 → ℝ), (1 / 2 : ℝ), (0 : ℝ)) + t •
        (((![0, 1, -5 / 2, 0, 0] : Fin 5 → ℝ), (1 / 2 : ℝ), (0 : ℝ)) - (0, 1 / 2, 0)) =
        (t • (![0, 1, -5 / 2, 0, 0] : Fin 5 → ℝ), 1 / 2, 0) by simp]
      refine h.combination_regular hφ le_rfl ht.1 (by linarith [ht.2]) (r := 5 / 2)
        (by norm_num) (fun _ => rfl) (fun h' => absurd h' (lt_irrefl _)) ?_ (by norm_num)
        (by norm_num) (by norm_num)
      ext i
      fin_cases i <;> simp; ring
    · rw [show ((![0, 1, -5 / 2, 0, 0] : Fin 5 → ℝ), (1 / 2 : ℝ), (0 : ℝ)) + t •
        (((![0, 1, 5 / 2, 0, 0] : Fin 5 → ℝ), (-7 / 2 : ℝ), (0 : ℝ)) -
          (![0, 1, -5 / 2, 0, 0], 1 / 2, 0)) =
        ((![0, 1, -(5 / 2 - 5 * t), 0, 0] : Fin 5 → ℝ), 1 / 2 - 4 * t, 0) by
          refine Prod.ext ?_ (Prod.ext (by simp; ring) (by simp))
          ext i; fin_cases i <;> simp; ring]
      refine h.combination_regular hφ le_rfl zero_le_one (by norm_num) (r := 5 / 2 - 5 * t)
        (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun h' => absurd h' (by norm_num))
        (fun h' => absurd h' (lt_irrefl _)) ?_
        (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by intro e'; linarith [ht.1])
      ext i
      fin_cases i <;> simp
    · rw [show ((![0, 1, 5 / 2, 0, 0] : Fin 5 → ℝ), (-7 / 2 : ℝ), (0 : ℝ)) + t •
        (((![1, 0, 65 / 8, 0, 0] : Fin 5 → ℝ), (-7 / 2 : ℝ), (0 : ℝ)) -
          (![0, 1, 5 / 2, 0, 0], -7 / 2, 0)) =
        ((![t, 1 - t, t * (65 / 8) + (1 - t) * (5 / 2), 0, 0] : Fin 5 → ℝ), -7 / 2, 0) by
          refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
          ext i; fin_cases i <;> simp <;> ring]
      refine h.combination_regular hφ ht.1 (sub_nonneg.2 ht.2) (by linarith) (r := -(5 / 2))
        (by norm_num) (fun h' => absurd h' (by linarith)) (fun _ => .inr rfl) ?_ (by norm_num)
        (by norm_num) (by norm_num)
      ext i
      fin_cases i <;> simp; ring
    · convert hfold 1 (.inr rfl) using 2
      · rw [foldPos_right]
        norm_num
      · norm_num

omit hJ hC in
/-- **The way from a fold after it has made a pair to the third move.** -/
theorem isTwoWay_half {f δ' : ℝ} (hf : f = -1 ∨ f = 1) (hJ₃ : J = threeIntervals)
    (hC : ∀ i, ¬ InArcs I lo hi (C i).1 (C i).2 ∧ ¬ IsDouble (Q v₀) (Q v₀ (C i).1 (C i).2))
    (hδ' : δ' ∈ Ioc (0 : ℝ) 1) (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hχY : ∀ y, Y ≤ |y| → χ y = 0)
    (hone : ∀ x y, |x| ≤ δ' → (y = β x + bentGap d φ ![1, 0, 0, 0, 0] x ∨ y = β x) →
      χ y = 1 ∧ deriv χ y = 0) :
    IsTwoWay N k hB.family (foldWait f δ) (![1, 0, 0, 0, 0], -5 / 2, -(f * δ')) M C := by
  subst hJ₃
  have hJ : ∀ ab ∈ threeIntervals, -7 ≤ ab.1 ∧ ab.2 ≤ 7 := by
    simp [threeIntervals]
    norm_num
  have step := fun p q => hB.isTwoWay_segment (k := k) h hφ hN h₀ hJ hM hC (p := p) (q := q)
  have hδ := hφ.height_pos
  have h₀f : foldPos f 0 0 = ![1, 0, 0, 0, 0] := by rcases hf with rfl | rfl <;> simp [foldPos]
  have hthree : ∀ c b, -2 < c → c ≤ 17 / 2 → |b| ≤ δ → 0 < 2 - c + b →
      ∀ ab ∈ threeIntervals, HasOneZeroIn (bentGap d φ (foldPos f c b)) ab.1 ab.2 := by
    intro c b hc hc' hb hp ab hab
    refine h.foldPos_three hφ hf hc hc' hb hp ?_
    rcases hab with rfl | rfl | rfl <;> norm_num
  have hz₀ : ∀ x ∈ Icc (-1 : ℝ) 1, bentGap d φ ![1, 0, 0, 0, 0] x = 0 → x = 0 := by
    intro x hx hx0
    have hz := hthree 0 0 (by norm_num) (by norm_num) (by simpa using hδ.le) (by norm_num)
      (-1, 1) (by simp [threeIntervals])
    rw [h₀f] at hz
    have h0 : bentGap d φ ![1, 0, 0, 0, 0] 0 = 0 := by
      rw [bentGap_of_abs_le d φ (fun i => by fin_cases i <;> simp) (by norm_num)]
      simp [rawGap]
    exact ((hz.spec.2.2 x hx).1 hx0).trans ((hz.spec.2.2 0 (by norm_num)).1 h0).symm
  have hsimple := (h.foldPos_simple hφ hf (show (-2 : ℝ) < 0 by norm_num) (by norm_num)
    (show |(0 : ℝ)| ≤ δ by simpa using hδ.le) (by norm_num)).1
  have hthree₀ := hthree 0 0 (by norm_num) (by norm_num) (by simpa using hδ.le) (by norm_num)
  rw [h₀f] at hsimple hthree₀
  have hff : f * f = 1 := by rcases hf with rfl | rfl <;> norm_num
  refine (step _ ((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f, (0 : ℝ)) fun t ht => ?_).trans
    ((step _ ((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f * δ', (0 : ℝ)) fun t ht => ?_).trans
      (step _ _ fun t ht => ?_))
  · have hv : foldWait f δ + t • (((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f, (0 : ℝ)) -
        foldWait f δ) = (foldPos f (2 - 2 * t) ((1 - t) * δ), -5 / 2 - f, 0) := by
      refine Prod.ext ?_ (by simp [foldWait])
      ext i
      rcases hf with rfl | rfl <;> simp only [foldWait, foldPos_left, foldPos_right] <;>
        fin_cases i <;> simp <;> ring
    rw [hv]
    have hpos : 0 < 2 - (2 - 2 * t) + (1 - t) * δ := by
      rcases ht.1.eq_or_lt with rfl | hlt
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hδ.le]
    have hb : |(1 - t) * δ| ≤ δ := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hδ.le)]
      exact mul_le_of_le_one_left hδ.le (by linarith [ht.1])
    exact ⟨h.fold_regular hφ hf (by linarith [ht.2]) (by linarith [ht.1]) hb hpos.ne',
      hthree _ _ (by linarith [ht.2]) (by linarith [ht.1]) hb hpos⟩
  · obtain ⟨hd₀, hd₁⟩ := hδ'
    set u := (1 - t) + t * δ' with hu
    have hu₀ : 0 < u := by rw [hu]; nlinarith [ht.1, ht.2]
    have hu₁ : u ≤ 1 := by rw [hu]; nlinarith [ht.1, ht.2]
    rw [show ((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f, (0 : ℝ)) + t •
        (((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f * δ', (0 : ℝ)) -
          (![1, 0, 0, 0, 0], -5 / 2 - f, 0)) =
        ((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f * u, 0) by simp [hu]; ring]
    have hx : 5 / 2 + (-5 / 2 - f * u) = -(f * u) := by ring
    have hfu : |f * u| ≤ 1 := by
      rw [abs_mul, abs_of_pos hu₀]
      rcases hf with rfl | rfl <;> simpa using hu₁
    obtain ⟨hl, hh⟩ := abs_le.1 hfu
    refine ⟨⟨_, h.isBoxRegular_upright hφ.mem_Icc (abs_le.2 ⟨by linarith, by linarith⟩)
      ⟨by linarith, by linarith⟩ hsimple fun h0 => ?_⟩, hthree₀⟩
    rw [hx] at h0
    have := hz₀ _ ⟨by linarith, by linarith⟩ h0
    rcases hf with rfl | rfl <;> linarith
  · obtain ⟨hd₀, hd₁⟩ := hδ'
    set a := -(f * δ') * (1 - t)
    set b := -(f * δ') * t
    rw [show ((![1, 0, 0, 0, 0] : Fin 5 → ℝ), -5 / 2 - f * δ', (0 : ℝ)) + t •
        (((![1, 0, 0, 0, 0] : Fin 5 → ℝ), (-5 / 2 : ℝ), -(f * δ')) -
          (![1, 0, 0, 0, 0], -5 / 2 - f * δ', 0)) =
        ((![1, 0, 0, 0, 0] : Fin 5 → ℝ), a - 5 / 2, b) by simp [a, b]; constructor <;> ring]
    have hfd : |f * δ'| = δ' := by rcases hf with rfl | rfl <;> simp [abs_of_pos hd₀]
    refine ⟨⟨_, h.isBoxRegular_middle hφ.mem_Icc hχs hχ hχY hd₀ hd₁ hone hsimple ?_ ?_
      fun h0 => ?_⟩, hthree₀⟩
    · rw [abs_mul, abs_neg, hfd, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_of_le_one_right hd₀.le (by linarith [ht.1])
    · rw [show a + b = -(f * δ') by ring, abs_neg, hfd]
    · rw [show a + b = -(f * δ') by ring] at h0
      have := hz₀ _ (abs_le.1 (by rw [abs_neg, hfd]; exact hd₁)) h0
      rcases hf with rfl | rfl <;> linarith

end IsBentFamily

end FloerLinks.Sweep

end
