/-
The drawn closure of a braid word has a rounded closure.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Raw
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.RoundedKinds

/-!
# Rounded closures exist

The lift of the drawn closure of a braid word, rounded by a small bump, is a rounded closure: off
the corners it runs as the segments do, and at a corner its velocity passes from one segment to
the next, so the turns are the two upper corners of each rectangle on three radii.

## Main results

* `FloerLinks.Sweep.exists_roundedClosure`: the rounded closure, with the diagram drawn on it.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ} {w : List (Fin (r - 1) × Bool)} {P : Fin n → ℝ → Space}
  {comp : Fin (diagram w).numEdges → Fin n} {lo hi : Fin (diagram w).numEdges → ℝ}
  {φ : ContDiffBump (0 : ℝ)} {K : Link (𝓡 3) Space n}

/-- The velocity along the braid. -/
theorem deriv_alongBraid (j : Fin n) (θ : ℝ) :
    deriv (alongBraid w K j) θ = -deriv (fun t => K j t 1) θ := by
  show deriv (fun t => -(K j t 1) - (w.length : ℝ)) θ = _
  rw [deriv_sub_const, deriv.fun_neg]

/-- The acceleration along the braid. -/
theorem deriv_deriv_alongBraid (j : Fin n) (θ : ℝ) :
    deriv (deriv (alongBraid w K j)) θ = -deriv (deriv fun t => K j t 1) θ := by
  rw [show deriv (alongBraid w K j) = fun t => -deriv (fun u => K j u 1) t from
    funext (deriv_alongBraid j), deriv.fun_neg]

variable (hL : Lifts (diagram w) P comp lo hi)
include hL

/-- The shadow of a corner. -/
theorem corner_coords (j : Fin (turn w)) (p : Fin r) :
    P (comp (seg w j p)) (lo (seg w j p)) 0 = (node w j p).1 ∧
      P (comp (seg w j p)) (lo (seg w j p)) 1 = (node w j p).2 := by
  have h := hL.tail (seg w j p)
  rw [tail_seg] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Over the closing rectangle of a position the segments follow each other. -/
theorem exists_rectangle (p : Fin r) :
    ∃ (e : Fin 4 → Fin (diagram w).numEdges) (c : Fin n) (z₂ z₃ z₄ : ℤ),
      (∀ a : Fin 4, e a = seg w ⟨2 * w.length + 1 + a.1, by simp only [turn]; omega⟩ p) ∧
      (∀ a, comp (e a) = c) ∧ comp (seg w ⟨0, by simp only [turn]; omega⟩ p) = c ∧
      (diagram w).succEdge (e 0) = e 1 ∧ (diagram w).succEdge (e 1) = e 2 ∧
      (diagram w).succEdge (e 2) = e 3 ∧
      lo (e 1) = hi (e 0) + z₂ * (2 * Real.pi) ∧
      lo (e 2) = hi (e 0) + (hi (e 1) - lo (e 1)) + z₃ * (2 * Real.pi) ∧
      lo (e 3) = hi (e 0) + (hi (e 1) - lo (e 1)) + (hi (e 2) - lo (e 2)) +
        z₄ * (2 * Real.pi) := by
  set e : Fin 4 → Fin (diagram w).numEdges :=
    fun a => seg w ⟨2 * w.length + 1 + a.1, by simp only [turn]; omega⟩ p with he
  have hshift : ∀ a : ℕ, shift w (2 * w.length + 1 + a) p = p := fun a =>
    shift_eq_self w (fun c => by have := c.isLt; omega) p
  have hfol : ∀ a b : Fin 4, b.1 = a.1 + 1 → (diagram w).Follows (e a) (e b) := fun a b hab => by
    rw [he, follows_seg_iff]
    refine congrArg₂ (seg w) (Fin.ext ?_) (hshift a.1).symm
    rw [next_val w (by simp only; omega)]
    simp only
    omega
  have h3 : (diagram w).Follows (e 3) (seg w ⟨0, by simp only [turn]; omega⟩ p) := by
    rw [he, follows_seg_iff]
    exact congrArg₂ (seg w) (Fin.ext (next_last w (by simp)).symm) (hshift 3).symm
  obtain ⟨c₁, z₁, hz₁⟩ := hL.next _ _ (hfol 0 1 rfl)
  obtain ⟨c₂, z₂, hz₂⟩ := hL.next _ _ (hfol 1 2 rfl)
  obtain ⟨c₃, z₃, hz₃⟩ := hL.next _ _ (hfol 2 3 rfl)
  refine ⟨e, comp (e 0), z₁, z₁ + z₂, z₁ + z₂ + z₃, fun a => rfl, fun a => ?_,
    (hL.next _ _ h3).1.trans (c₃.trans (c₂.trans c₁)),
    (DrawnDiagram.follows_iff _).1 (hfol 0 1 rfl), (DrawnDiagram.follows_iff _).1 (hfol 1 2 rfl),
    (DrawnDiagram.follows_iff _).1 (hfol 2 3 rfl), hz₁, ?_, ?_⟩
  · fin_cases a
    · rfl
    · exact c₁
    · exact c₂.trans c₁
    · exact c₃.trans (c₂.trans c₁)
  · rw [hz₂]; push_cast; linarith
  · rw [hz₃]; push_cast; linarith

variable (hT : IsTightBump (diagram w) P comp lo hi φ) (hK : ∀ i θ, K i θ = mollify φ (P i) θ)
include hT hK

/-- Near an upper corner the rounding turns. -/
theorem isTopTurn_corner (right : Bool) (p : Fin r) (j : Fin (turn w))
    (hj : j.1 = if right then 2 * w.length + 2 else 2 * w.length + 3) (i : Fin n)
    (hi' : comp (seg w j p) = i) (m : ℝ) (z : ℤ)
    (hm : lo (seg w j p) = m + z * (2 * Real.pi)) :
    IsTopTurn w K right p i (m - 3 / 2 * φ.rOut) (m + 3 / 2 * φ.rOut) := by
  have hr := φ.rOut_pos
  set e := seg w j p with he
  obtain ⟨j', q, hd, hjpos, -, hq⟩ := exists_pred_seg (w := w) j p
  set d := (diagram w).succEdge.symm e with hd'
  set x : ℝ → ℝ := fun θ => θ + z * (2 * Real.pi) - lo e with hx
  have hx' : ∀ θ, x θ = θ - m := fun θ => by simp only [hx]; rw [hm]; ring
  have hsmall : ∀ θ ∈ Icc (m - 3 / 2 * φ.rOut) (m + 3 / 2 * φ.rOut),
      |θ + z * (2 * Real.pi) - lo e| ≤ 2 * φ.rOut := fun θ hθ => by
    show |x θ| ≤ _
    rw [hx', abs_le]
    constructor <;> linarith [hθ.1, hθ.2]
  set a : Fin 3 → ℝ := fun k => spaceVel P comp lo hi d k with ha
  set b : Fin 3 → ℝ := fun k => spaceVel P comp lo hi e k with hb
  set L : ℝ → ℝ := fun θ => cornerWeight φ (θ + z * (2 * Real.pi) - lo e) with hLdef
  have hd1 : ∀ θ ∈ Icc (m - 3 / 2 * φ.rOut) (m + 3 / 2 * φ.rOut), ∀ k,
      deriv (fun t => K i t k) θ = (1 - L θ) * a k + L θ * b k := fun θ hθ k =>
    (hasDerivAt_coord_corner hL hT (hK i) hi' ((hsmall θ hθ).trans (by linarith)) k).deriv
  have hd2 : ∀ θ ∈ Icc (m - 3 / 2 * φ.rOut) (m + 3 / 2 * φ.rOut), ∀ k,
      deriv (deriv fun t => K i t k) θ =
        deriv (cornerWeight φ) (θ + z * (2 * Real.pi) - lo e) * (b k - a k) := fun θ hθ k =>
    deriv_deriv_coord_corner hL hT (hK i) hi' (hsmall θ hθ) k
  have hL01 : ∀ θ, L θ ∈ Icc (0 : ℝ) 1 := fun θ => cornerWeight_mem φ _
  have hLa : L (m - 3 / 2 * φ.rOut) = 0 := cornerWeight_of_lt φ (by
    show x (m - 3 / 2 * φ.rOut) < _
    rw [hx']; linarith)
  have hLb : L (m + 3 / 2 * φ.rOut) = 1 := cornerWeight_of_gt φ (by
    show _ < x (m + 3 / 2 * φ.rOut)
    rw [hx']; linarith)
  have hva := vel_seg hL j' q
  rw [← hd] at hva
  have hvb := vel_seg hL j p
  have hjj : j'.1 + 1 = j.1 := hjpos (by cases right <;> simp_all)
  obtain rfl : q = p := hq (by cases right <;> simp_all)
  have hnear : ∀ θ ∈ Icc (m - 3 / 2 * φ.rOut) (m + 3 / 2 * φ.rOut), ∀ k,
      |K i θ k - P (comp e) (lo e) k| ≤ 1 / 16 := fun θ hθ k => by
    rw [apply_turns hL (hK i) hi' θ z]
    exact hT.near_mollify hL e ((hsmall θ hθ).trans (by linarith)) k
  obtain ⟨hc0, hc1⟩ := corner_coords hL j q
  rw [← he] at hc0 hc1
  have hp : (q.1 : ℝ) + 1 ≤ r := by exact_mod_cast q.isLt
  have hlt : m - 3 / 2 * φ.rOut < m + 3 / 2 * φ.rOut := by linarith
  cases right
  · -- from backwards to down
    simp only [Bool.false_eq_true, if_false] at hj
    obtain ⟨a0, a1⟩ : a 0 = 0 ∧ 0 < a 1 := hva.2.2.1 (by omega)
    obtain ⟨b0, b1⟩ : b 0 < 0 ∧ b 1 = 0 := hvb.2.2.2 hj
    rw [hj, node_corner₃] at hc0 hc1
    refine ⟨hlt, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_,
      fun θ hθ => ?_, fun θ hθ => ?_, ?_⟩
    · have := abs_le.1 (hnear θ hθ 1)
      rw [hc1] at this
      simp only [alongBraid, halfLength, sideSign, Bool.false_eq_true, if_false]
      rw [abs_le]
      constructor <;> linarith
    · have := abs_le.1 (hnear θ hθ 0)
      rw [hc0] at this
      rw [abs_le]
      constructor <;> linarith
    · rw [deriv_alongBraid, hd1 θ hθ, b1]
      nlinarith [(hL01 θ).2]
    · rw [hd1 θ hθ, a0, sideSign, if_neg Bool.false_ne_true]
      nlinarith [(hL01 θ).1]
    · rw [deriv_alongBraid, hd1 θ hθ, hd1 θ hθ, a0, b1]
      rcases (hL01 θ).2.lt_or_eq with h | h
      · left; nlinarith
      · right; rw [h]; simpa using b0.ne
    · rw [deriv_deriv_alongBraid, hd2 θ hθ, b1, sideSign, if_neg Bool.false_ne_true]
      nlinarith [mul_nonneg (deriv_cornerWeight_nonneg φ (θ + z * (2 * Real.pi) - lo e)) a1.le]
    · rw [hd2 θ hθ, a0]
      nlinarith [mul_nonneg (deriv_cornerWeight_nonneg φ (θ + z * (2 * Real.pi) - lo e))
        (neg_nonneg.2 b0.le)]
    · simp only [Bool.false_eq_true, if_false]
      rw [deriv_alongBraid, hd1 _ (left_mem_Icc.2 hlt.le), hd1 _ (right_mem_Icc.2 hlt.le), hLa, hLb]
      simp [a0, b1]
  · -- from up to backwards
    simp only [if_true] at hj
    obtain ⟨a0, a1⟩ : 0 < a 0 ∧ a 1 = 0 := hva.2.1 (by omega)
    obtain ⟨b0, b1⟩ : b 0 = 0 ∧ 0 < b 1 := hvb.2.2.1 hj
    rw [hj, node_corner₂] at hc0 hc1
    refine ⟨hlt, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_,
      fun θ hθ => ?_, fun θ hθ => ?_, ?_⟩
    · have := abs_le.1 (hnear θ hθ 1)
      rw [hc1] at this
      simp only [alongBraid, halfLength, sideSign, if_true]
      rw [abs_le]
      constructor <;> linarith
    · have := abs_le.1 (hnear θ hθ 0)
      rw [hc0] at this
      rw [abs_le]
      constructor <;> linarith
    · rw [deriv_alongBraid, hd1 θ hθ, a1]
      nlinarith [(hL01 θ).1]
    · rw [hd1 θ hθ, b0, sideSign, if_pos rfl]
      nlinarith [(hL01 θ).2]
    · rw [deriv_alongBraid, hd1 θ hθ, hd1 θ hθ, a1, b0]
      rcases (hL01 θ).2.lt_or_eq with h | h
      · right; nlinarith
      · left; rw [h]; simpa using b1.ne'
    · rw [deriv_deriv_alongBraid, hd2 θ hθ, a1, sideSign, if_pos rfl]
      nlinarith [mul_nonneg (deriv_cornerWeight_nonneg φ (θ + z * (2 * Real.pi) - lo e)) b1.le]
    · rw [hd2 θ hθ, b0]
      nlinarith [mul_nonneg (deriv_cornerWeight_nonneg φ (θ + z * (2 * Real.pi) - lo e)) a0.le]
    · simp only [if_true]
      rw [deriv_alongBraid, hd1 _ (left_mem_Icc.2 hlt.le), hd1 _ (right_mem_Icc.2 hlt.le), hLa, hLb]
      simp [a1, b0]

/-- Every parameter runs in one of the ways, or is near an upper corner. -/
theorem exists_way (i : Fin n) (θ : ℝ) :
    (0 < deriv (alongBraid w K i) θ ∧
      |deriv (fun t => K i t 0) θ| ≤ deriv (alongBraid w K i) θ) ∨
    (1 / 2 ≤ alongBraid w K i θ ∧ 0 ≤ deriv (alongBraid w K i) θ ∧
      0 ≤ deriv (fun t => K i t 0) θ ∧
      (deriv (alongBraid w K i) θ ≠ 0 ∨ deriv (fun t => K i t 0) θ ≠ 0)) ∨
    (alongBraid w K i θ ≤ -(1 / 2) ∧ 0 ≤ deriv (alongBraid w K i) θ ∧
      deriv (fun t => K i t 0) θ ≤ 0 ∧
      (deriv (alongBraid w K i) θ ≠ 0 ∨ deriv (fun t => K i t 0) θ ≠ 0)) ∨
    ((r : ℝ) ≤ K i θ 0 ∧ deriv (alongBraid w K i) θ < 0 ∧ deriv (fun t => K i t 0) θ = 0) ∨
    ∃ j p, (j.1 = 2 * w.length + 2 ∨ j.1 = 2 * w.length + 3) ∧ comp (seg w j p) = i ∧
      ∃ z : ℤ, |θ + z * (2 * Real.pi) - lo (seg w j p)| ≤ φ.rOut := by
  have hr := φ.rOut_pos
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  rw [deriv_alongBraid]
  obtain ⟨e, he, z, hz⟩ : ∃ e, comp e = i ∧ ∃ z : ℤ,
      θ + z * (2 * Real.pi) ∈ Ioo (lo e + φ.rOut) (hi e - φ.rOut) ∨
      |θ + z * (2 * Real.pi) - lo e| ≤ φ.rOut := by
    obtain ⟨e, he, z, hz⟩ := hL.cover i θ
    have hl := hT.length e
    by_cases h1 : θ + z * (2 * Real.pi) ≤ lo e + φ.rOut
    · exact ⟨e, he, z, .inr (by rw [abs_of_nonneg (by linarith [hz.1])]; linarith)⟩
    by_cases h2 : θ + z * (2 * Real.pi) < hi e - φ.rOut
    · exact ⟨e, he, z, .inl ⟨not_le.1 h1, h2⟩⟩
    obtain ⟨hc, v, hv⟩ := hL.next e _ ((diagram w).tail_succEdge e)
    refine ⟨(diagram w).succEdge e, hc.trans he, z + v, .inr ?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith [hz.2, not_lt.1 h2]
  obtain ⟨j, p, rfl⟩ := exists_seg w e
  have hjlt := j.isLt
  simp only [turn] at hjlt
  have hp : (p.1 : ℝ) + 1 ≤ r := by exact_mod_cast p.isLt
  obtain ⟨hv₁, hv₂, hv₃, hv₄⟩ := vel_seg hL j p
  obtain ⟨hc0, hc1⟩ := corner_coords hL j p
  rcases hz with hz | hz
  · -- straight
    rw [(hasDerivAt_coord_straight hL (hK i) he hz 0).deriv,
      (hasDerivAt_coord_straight hL (hK i) he hz 1).deriv]
    have hval : ∀ k, K i θ k ∈ uIcc (P (comp (seg w j p)) (lo (seg w j p)) k)
        (P (comp ((diagram w).succEdge (seg w j p))) (lo ((diagram w).succEdge (seg w j p))) k) :=
      fun k => by
        rw [hK, hL.mollify_apply_eq φ he (Ioo_subset_Icc_self hz), ← he,
          ← (hL.periodic _).int_mul z θ]
        exact coord_mem_uIcc hL _ ⟨by linarith [hz.1], by linarith [hz.2]⟩ k
    have hnext : 2 * w.length < j.1 → j.1 < 2 * w.length + 4 →
        P (comp ((diagram w).succEdge (seg w j p))) (lo ((diagram w).succEdge (seg w j p))) 0 =
            (node w (j.1 + 1) p).1 ∧
          P (comp ((diagram w).succEdge (seg w j p))) (lo ((diagram w).succEdge (seg w j p))) 1 =
            (node w (j.1 + 1) p).2 := fun h1 h2 => by
      have hfol : (diagram w).succEdge (seg w j p) = seg w (next w j) p :=
        (DrawnDiagram.follows_iff _).1 ((follows_seg_iff w).2 (by
          rw [shift_eq_self w (fun c => by have := c.isLt; omega)]))
      rw [hfol, ← next_val w h2]
      exact corner_coords hL (next w j) p
    rcases (by omega : (j.1 ≤ 2 * w.length ∨ j.1 = 2 * w.length + 4) ∨ j.1 = 2 * w.length + 1 ∨
      j.1 = 2 * w.length + 2 ∨ j.1 = 2 * w.length + 3) with h | h | h | h
    · exact .inl ⟨by linarith [(hv₁ h).1], (hv₁ h).2⟩
    · obtain ⟨h0, h1⟩ := hv₂ h
      refine .inr (.inl ⟨?_, by rw [h1, neg_zero], h0.le, .inr h0.ne'⟩)
      have := hval 1
      rw [hc1, (hnext (by omega) (by omega)).2, h, node_corner₁, node_corner₂, uIcc_self,
        mem_singleton_iff] at this
      simp only [alongBraid, this]
      linarith
    · obtain ⟨h0, h1⟩ := hv₃ h
      refine .inr (.inr (.inr (.inl ⟨?_, neg_lt_zero.2 h1, h0⟩)))
      have := hval 0
      rw [hc0, (hnext (by omega) (by omega)).1, h, node_corner₂, node_corner₃, uIcc_self,
        mem_singleton_iff] at this
      linarith
    · obtain ⟨h0, h1⟩ := hv₄ h
      refine .inr (.inr (.inl ⟨?_, by rw [h1, neg_zero], h0.le, .inr h0.ne⟩))
      have := hval 1
      rw [hc1, (hnext (by omega) (by omega)).2, h, node_corner₃, node_corner₄, uIcc_self,
        mem_singleton_iff] at this
      simp only [alongBraid, this]
      linarith
  · -- at a corner
    by_cases htop : j.1 = 2 * w.length + 2 ∨ j.1 = 2 * w.length + 3
    · exact .inr (.inr (.inr (.inr ⟨j, p, htop, he, z, hz⟩)))
    rw [(hasDerivAt_coord_corner hL hT (hK i) he (hz.trans (by linarith)) 0).deriv,
      (hasDerivAt_coord_corner hL hT (hK i) he (hz.trans (by linarith)) 1).deriv]
    obtain ⟨j', q, hd, hjpos, hj0, -⟩ := exists_pred_seg (w := w) j p
    rw [hd]
    obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := vel_seg hL j' q
    set lam := cornerWeight φ (θ + z * (2 * Real.pi) - lo (seg w j p))
    obtain ⟨hl0, hl1⟩ : lam ∈ Icc (0 : ℝ) 1 := cornerWeight_mem φ _
    have hnear : |K i θ 1 - P (comp (seg w j p)) (lo (seg w j p)) 1| ≤ 1 / 16 := by
      rw [apply_turns hL (hK i) he θ z]
      exact hT.near_mollify hL _ (hz.trans (by linarith)) 1
    obtain ⟨hn1, hn2⟩ := abs_le.1 hnear
    rcases (by omega : j.1 ≤ 2 * w.length ∨ j.1 = 2 * w.length + 1 ∨ j.1 = 2 * w.length + 4)
      with h | h | h
    · -- forwards to forwards
      have hj' : j'.1 ≤ 2 * w.length ∨ j'.1 = 2 * w.length + 4 := by
        rcases Nat.eq_zero_or_pos j.1 with h0 | h0
        · exact .inr (hj0 h0)
        · exact .inl (by have := hjpos h0; omega)
      obtain ⟨ha, ha'⟩ := hu₁ hj'
      obtain ⟨hb, hb'⟩ := hv₁ (.inl h)
      refine .inl ⟨?_, ?_⟩
      · rcases hl1.lt_or_eq with hl | hl
        · nlinarith
        · rw [hl]; linarith
      · obtain ⟨a1, a2⟩ := abs_le.1 ha'
        obtain ⟨b1, b2⟩ := abs_le.1 hb'
        rw [abs_le]
        constructor <;> nlinarith
    · -- forwards to up
      obtain ⟨ha, ha'⟩ := hu₁ (.inl (by have := hjpos (by omega); omega))
      obtain ⟨hb, hb'⟩ := hv₂ h
      have ha0 : spaceVel P comp lo hi (seg w j' q) 0 = 0 := by
        have hj2 : j'.1 = 2 * w.length := by have := hjpos (by omega); omega
        have hn : (next w j').1 = 2 * w.length + 1 := by rw [next_val w (by omega)]; omega
        have hs : shift w (2 * w.length) q = q :=
          shift_eq_self w (fun c => by have := c.isLt; omega) q
        have := congrArg Prod.fst (hL.planeProj_spaceVel (seg w j' q))
        simpa [planeProj, planeVel, tail_seg, head_seg, hn, hs, hj2, node_corner₁,
          node_of_le w (le_refl (2 * w.length))] using this
      rw [ha0, hb']
      refine .inr (.inl ⟨?_, by nlinarith, by nlinarith, ?_⟩)
      · rw [hc1, h, node_corner₁] at hn1 hn2
        simp only [alongBraid]
        linarith
      · rcases hl1.lt_or_eq with hl | hl
        · left; nlinarith
        · right; rw [hl]; simpa using hb.ne'
    · -- down to forwards
      obtain ⟨ha, ha'⟩ := hu₄ (by have := hjpos (by omega); omega)
      obtain ⟨hb, -⟩ := hv₁ (.inr h)
      have hb0 : spaceVel P comp lo hi (seg w j p) 0 = 0 := by
        have hs : shift w (2 * w.length + 4) p = p :=
          shift_eq_self w (fun c => by have := c.isLt; omega) p
        have := congrArg Prod.fst (hL.planeProj_spaceVel (seg w j p))
        simpa [planeProj, planeVel, tail_seg, head_seg, next_last w h, hs, h, node_corner₄,
          node_of_le w (Nat.zero_le _)] using this
      rw [ha', hb0]
      refine .inr (.inr (.inl ⟨?_, by nlinarith, by nlinarith, ?_⟩))
      · rw [hc1, h, node_corner₄] at hn1 hn2
        simp only [alongBraid]
        linarith
      · rcases hl1.lt_or_eq with hl | hl
        · right; nlinarith
        · left; rw [hl]; simpa using hb.ne

omit hL hT hK

/-- **The rounded closure.** -/
theorem exists_roundedClosure {f : Fin n → Fin r} {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hB : Braid.IsClosedBraidFrom w f B) {c : Fin n} (hc : (f c : ℕ) = 0) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (turnOf : Bool → Fin r → Fin n × ℝ × ℝ) (T : Fin 6 → ℝ),
      IsRoundedClosure w K (f c) c turnOf T ∧ Draws (diagram w) K h ∧
      ∃ θ, planeProj (K c θ) = h (node w 0 (f c)) := by
  obtain ⟨P, comp, lo, hi, hL, hnum, hbound, hflat⟩ := exists_closureLift hB
  obtain ⟨ρ₀, hρ₀, hclear⟩ := exists_clearance (diagram w)
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ 1 / 2 :=
    ⟨min ρ₀ (1 / 2), lt_min hρ₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁, hround⟩ := hL.exists_rounded hρ
  obtain ⟨δ₂, hδ₂, htight⟩ := exists_isTightBump hL
  obtain ⟨φ, hφ₁, hφ₂⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rOut < δ₁ ∧ φ.rOut < δ₂ := by
    have := lt_min hδ₁ hδ₂
    refine ⟨⟨min δ₁ δ₂ / 4, min δ₁ δ₂ / 2, by positivity, by linarith⟩, ?_, ?_⟩ <;>
      show min δ₁ δ₂ / 2 < _ <;> linarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  obtain ⟨K, h, hK, hd, hx, hrest, hfix⟩ := hround φ hφ₁
  have hT := htight φ hφ₂
  have hrad := φ.rOut_pos
  have hsm : IsSmall (diagram w) lo hi φ ρ := by
    refine ⟨fun e => by linarith [hT.length e], fun x s hs s' hs' hst => ?_, hrest,
      fun e g x hxe => ?_⟩
    · obtain ⟨-, ho, hu⟩ := exists_crossing_centre (w := w) x
      obtain ⟨σ, -, σ', -, -, huniq⟩ := exists_crossParams (D := diagram w) x
      obtain ⟨rfl, rfl⟩ := huniq s hs s' hs' hst
      obtain ⟨h1, h2⟩ := huniq (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
        ⟨by norm_num, by norm_num⟩ (ho.trans hu.symm)
      rw [← h1, ← h2]
      have := hT.length ((diagram w).overEdge x)
      have := hT.length ((diagram w).underEdge x)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨h1, h2⟩ := hclear e g x (hxe.trans_le hρ₁)
      exact ⟨fun h => hρ₁.trans (h1 h), h2⟩
  -- the rectangles
  choose e ci z₂ z₃ z₄ he hci hc0 hs₁ hs₂ hs₃ hlo₁ hlo₂ hlo₃ using exists_rectangle hL
  have hidx : ∀ (p : Fin r) (a : Fin 4) (j : Fin (turn w)), j.1 = 2 * w.length + 1 + a.1 →
      seg w j p = e p a := fun p a j hj => by
    rw [he]; exact congrArg (fun k => seg w k p) (Fin.ext hj)
  set m₂ : Fin r → ℝ := fun p => hi (e p 0) with hm₂
  set m₃ : Fin r → ℝ := fun p => hi (e p 0) + (hi (e p 1) - lo (e p 1)) with hm₃
  set turnOf : Bool → Fin r → Fin n × ℝ × ℝ := fun right p =>
    (ci p, (if right then m₂ p else m₃ p) - 3 / 2 * φ.rOut,
      (if right then m₂ p else m₃ p) + 3 / 2 * φ.rOut) with hturnOf
  have hturn : ∀ right p,
      IsTopTurn w K right p (turnOf right p).1 (turnOf right p).2.1 (turnOf right p).2.2 := by
    intro right p
    cases right
    · exact isTopTurn_corner hL hT hK false p ⟨2 * w.length + 3, by simp only [turn]; omega⟩ rfl _
        ((congrArg comp (hidx p 2 _ rfl)).trans (hci p 2)) _ (z₃ p)
        (by rw [hidx p 2 _ rfl]; exact hlo₂ p)
    · exact isTopTurn_corner hL hT hK true p ⟨2 * w.length + 2, by simp only [turn]; omega⟩ rfl _
        ((congrArg comp (hidx p 1 _ rfl)).trans (hci p 1)) _ (z₂ p)
        (by rw [hidx p 1 _ rfl]; exact hlo₁ p)
  -- the rectangle of the slot
  set p₀ := f c
  have hcc : ci p₀ = c := (hc0 p₀).symm.trans (hnum c)
  set c₀ := ci p₀
  set e₁ := e p₀ 0 with he₁
  set e₂ := e p₀ 1 with he₂
  set e₃ := e p₀ 2 with he₃
  set e₄ := e p₀ 3 with he₄
  set s₁ := lo e₁
  set s₂ := hi e₁
  set s₃ := s₂ + (hi e₂ - lo e₂) with hs₃def
  set s₄ := s₃ + (hi e₃ - lo e₃) with hs₄def
  have hl₁ := hT.length e₁
  have hl₂ := hT.length e₂
  have hl₃ := hT.length e₃
  have hper : ∀ (y : ℝ) (z : ℤ), P c₀ (y + z * (2 * Real.pi)) = P c₀ y :=
    fun y z => (hL.periodic c₀).int_mul z y
  have hseg : ∀ y ∈ Icc s₁ s₄,
      (y ∈ Icc s₁ s₂ ∧ y + (0 : ℤ) * (2 * Real.pi) ∈ Icc (lo e₁) (hi e₁)) ∨
      (y ∈ Icc s₂ s₃ ∧ y + (z₂ p₀ : ℤ) * (2 * Real.pi) ∈ Icc (lo e₂) (hi e₂)) ∨
      (y ∈ Icc s₃ s₄ ∧ y + (z₃ p₀ : ℤ) * (2 * Real.pi) ∈ Icc (lo e₃) (hi e₃)) := by
    intro y hy
    by_cases h1 : y ≤ s₂
    · exact .inl ⟨⟨hy.1, h1⟩, by simpa using And.intro hy.1 h1⟩
    by_cases h2 : y ≤ s₃
    · refine .inr (.inl ⟨⟨(not_le.1 h1).le, h2⟩, ?_, ?_⟩)
      · rw [hlo₁ p₀]; linarith
      · linarith [hlo₁ p₀]
    · refine .inr (.inr ⟨⟨(not_le.1 h2).le, hy.2⟩, ?_, ?_⟩)
      · rw [hlo₂ p₀]; linarith [not_le.1 h2]
      · linarith [hlo₂ p₀, hy.2]
  -- the corners of the slot
  have hp0 : (p₀.1 : ℝ) = 0 := by exact_mod_cast hc
  have hr1 : (1 : ℝ) ≤ r := by
    have := p₀.isLt
    exact_mod_cast (show 1 ≤ r by omega)
  have hW : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hcorner : ∀ a : Fin 4, P c₀ (lo (e p₀ a)) 0 = (node w (2 * w.length + 1 + a.1) p₀).1 ∧
      P c₀ (lo (e p₀ a)) 1 = (node w (2 * w.length + 1 + a.1) p₀).2 ∧
      P c₀ (lo (e p₀ a)) 2 = 0 := fun a => by
    obtain ⟨k0, k1⟩ := corner_coords hL ⟨2 * w.length + 1 + a.1, by simp only [turn]; omega⟩ p₀
    have k2 := hflat ⟨2 * w.length + 1 + a.1, by simp only [turn]; omega⟩ p₀ (by simp only; omega)
    rw [← he, hci] at k0 k1 k2
    exact ⟨k0, k1, k2⟩
  obtain ⟨x₁, y₁, f₁⟩ := hcorner 0
  obtain ⟨x₂, y₂, f₂⟩ := hcorner 1
  obtain ⟨x₃, y₃, f₃⟩ := hcorner 2
  obtain ⟨x₄, y₄, f₄⟩ := hcorner 3
  simp only [Fin.val_zero, add_zero, node_corner₁] at x₁ y₁
  simp only [Fin.val_one, show 2 * w.length + 1 + 1 = 2 * w.length + 2 from rfl, node_corner₂]
    at x₂ y₂
  simp only [Fin.val_two, show 2 * w.length + 1 + 2 = 2 * w.length + 3 from rfl, node_corner₃]
    at x₃ y₃
  simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show 2 * w.length + 1 + 3 = 2 * w.length + 4 from rfl, node_corner₄] at x₄ y₄
  rw [hp0] at x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄
  have huIcc : ∀ (a : Fin 4) (b : Fin 4), (diagram w).succEdge (e p₀ a) = e p₀ b →
      ∀ (z : ℤ) (y : ℝ), y + z * (2 * Real.pi) ∈ Icc (lo (e p₀ a)) (hi (e p₀ a)) → ∀ k,
      P c₀ y k ∈ uIcc (P c₀ (lo (e p₀ a)) k) (P c₀ (lo (e p₀ b)) k) := fun a b hab z y hy k => by
    have := coord_mem_uIcc hL (e p₀ a) hy k
    rwa [hab, hci, hci, hper] at this
  have hmid : ∀ (a : Fin 4) (z : ℤ) (θ : ℝ),
      θ + z * (2 * Real.pi) ∈ Ioo (lo (e p₀ a) + φ.rOut) (hi (e p₀ a) - φ.rOut) →
      K c₀ θ = P c₀ θ := fun a z θ hθ => by
    rw [hK]; exact hL.mollify_apply_eq φ (hci p₀ a) (Ioo_subset_Icc_self hθ)
  have hnearC : ∀ (a : Fin 4) (z : ℤ) (θ : ℝ),
      |θ + z * (2 * Real.pi) - lo (e p₀ a)| ≤ 3 * φ.rOut →
      ∀ k, |K c₀ θ k - P c₀ (lo (e p₀ a)) k| ≤ 1 / 16 := fun a z θ hθ k => by
    have := hT.near_mollify hL (e p₀ a) hθ k
    rw [← apply_turns hL (hK c₀) (hci p₀ a) θ z, hci] at this
    exact this
  -- the rectangle takes less than a period
  have hperiod : s₄ < s₁ + 2 * Real.pi := by
    by_contra hge
    have hy : s₁ + 2 * Real.pi ∈ Icc s₁ s₄ := ⟨by linarith [Real.pi_pos], not_lt.1 hge⟩
    have hPy : P c₀ (s₁ + 2 * Real.pi) = P c₀ s₁ := hL.periodic c₀ _
    rcases hseg _ hy with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
    · obtain ⟨s, hs, hs'⟩ := exists_eq_lineMap_of_mem (hL.lt e₁) h1
      have := hL.planeProj_apply e₁ hs
      rw [← hs', hci, Int.cast_zero, zero_mul, add_zero, hPy,
        show c₀ = comp e₁ from (hci p₀ 0).symm, hL.tail] at this
      have h0 : s = 0 := lineMap_injective ℝ ((diagram w).tail_ne_head _)
        (this.symm.trans (lineMap_apply_zero _ _).symm)
      rw [h0, lineMap_apply_zero, Int.cast_zero, zero_mul, add_zero] at hs'
      linarith [Real.pi_pos]
    · have := huIcc 1 2 (hs₂ p₀) _ _ h1 0
      rw [hPy, x₁, x₂, x₃, uIcc_self, mem_singleton_iff] at this
      linarith
    · have := huIcc 2 3 (hs₃ p₀) _ _ h1 1
      rw [hPy, y₁, y₃, y₄, uIcc_self, mem_singleton_iff] at this
      linarith
  set T : Fin 6 → ℝ := ![s₁ + 3 / 2 * φ.rOut, s₂ - 3 / 2 * φ.rOut, s₂ + 3 / 2 * φ.rOut,
    s₃ - 3 / 2 * φ.rOut, s₃ + 3 / 2 * φ.rOut, s₄ - 3 / 2 * φ.rOut] with hTdef
  rw [← hcc]
  refine ⟨K, h, turnOf, T, ⟨hc, fun j θ => ?_, fun j θ => ?_, fun j θ => ?_, fun j θ hdbl => ?_,
    fun j θ => ?_, hturn, rfl, rfl, ?_, fun θ hθ => ?_, ?_, fun θ hθ => ?_, fun θ hθ => ?_, ?_,
    fun θ hθ => ?_, fun j θ hθ => ?_⟩, hd, lo (topSeg w p₀), ?_⟩
  · -- along
    have hb : ∀ e', -(2 * (w.length : ℝ)) - r ≤ P (comp e') (lo e') 1 ∧
        P (comp e') (lo e') 1 ≤ r := fun e' => by
      obtain ⟨j', q, rfl⟩ := exists_seg w e'
      rw [(corner_coords hL j' q).2]
      exact (tail_seg_bounds j' q).2.1
    have h1 := mollify_coord_le φ (hL.continuous j) (x := θ) (k := 1) (C := (r : ℝ))
      fun t _ => coord_le hL (fun e' => (hb e').2) j t
    have h2 := le_mollify_coord φ (hL.continuous j) (x := θ) (k := 1)
      (C := -(2 * (w.length : ℝ)) - r) fun t _ => le_coord hL (fun e' => (hb e').1) j t
    rw [← hK] at h1 h2
    simp only [alongBraid, halfLength, abs_le]
    constructor <;> linarith
  · have hb : ∀ e', 0 ≤ P (comp e') (lo e') 0 ∧ P (comp e') (lo e') 0 ≤ 2 * r := fun e' => by
      obtain ⟨j', q, rfl⟩ := exists_seg w e'
      rw [(corner_coords hL j' q).1]
      exact (tail_seg_bounds j' q).1
    rw [hK]
    exact ⟨le_mollify_coord φ (hL.continuous j) fun t _ => le_coord hL (fun e' => (hb e').1) j t,
      mollify_coord_le φ (hL.continuous j) fun t _ => coord_le hL (fun e' => (hb e').2) j t⟩
  · rw [hK, abs_le]
    exact ⟨le_mollify_coord φ (hL.continuous j) fun t _ => (abs_le.1 (hbound j t)).1,
      mollify_coord_le φ (hL.continuous j) fun t _ => (abs_le.1 (hbound j t)).2⟩
  · -- double points
    obtain ⟨hxm, y, hy, hne, hxy⟩ := hdbl
    obtain ⟨x, hxc⟩ := Placement.exists_crossPoint_of_double hd hxm hy hne.symm hxy.symm
    obtain ⟨hcentre, -, -⟩ := exists_crossing_centre (w := w) x
    have hq := Placement.crossPoint_unique hxc hcentre
    rw [Homeomorph.symm_apply_eq, hfix _ fun e' => hρ₂.trans (dist_tail_crossing e' _ _)] at hq
    exact ⟨x, congrArg Prod.snd hq, congrArg Prod.fst hq⟩
  · -- the ways
    refine (exists_way hL hT hK j θ).imp id (.imp id (.imp id (.imp id ?_)))
    rintro ⟨jj, p, hjj, hj, z, hz⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    rcases hjj with hjj | hjj
    · rw [hidx p 1 jj (by simpa using hjj)] at hj h1 h2
      refine ⟨true, p, (hci p 1).symm.trans hj, z - z₂ p, ?_⟩
      simp only [hturnOf, hm₂, if_true, mem_Icc]
      push_cast
      constructor <;> linarith [hlo₁ p]
    · rw [hidx p 2 jj (by simpa using hjj)] at hj h1 h2
      refine ⟨false, p, (hci p 2).symm.trans hj, z - z₃ p, ?_⟩
      simp only [hturnOf, hm₃, Bool.false_eq_true, if_false, mem_Icc]
      push_cast
      constructor <;> linarith [hlo₂ p]
  · simp only [hTdef]
    simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · -- the right side
    simp only [hTdef, Matrix.cons_val_zero, Matrix.cons_val_one] at hθ
    have hin : θ + (0 : ℤ) * (2 * Real.pi) ∈ Ioo (lo (e p₀ 0) + φ.rOut) (hi (e p₀ 0) - φ.rOut) := by
      rw [Int.cast_zero, zero_mul, add_zero]; constructor <;> linarith [hθ.1, hθ.2]
    refine ⟨?_, ?_⟩
    · have := huIcc 0 1 (hs₁ p₀) 0 θ ⟨by linarith [hin.1], by linarith [hin.2]⟩ 1
      rw [y₁, y₂, uIcc_self, mem_singleton_iff] at this
      simp only [alongBraid, halfLength, hmid 0 0 θ hin, this]
      linarith
    · rw [(hasDerivAt_coord_straight hL (hK c₀) (hci p₀ 0) hin 0).deriv, he]
      exact ((vel_seg hL _ _).2.1 (by simp)).1
  · -- its ends
    have h1 := abs_le.1 (hnearC 0 0 (T 0) (by
      simp only [hTdef, Matrix.cons_val_zero, Int.cast_zero, zero_mul, add_zero]
      rw [abs_le]
      constructor <;> linarith) 0)
    have h2 := abs_le.1 (hnearC 1 (z₂ p₀) (T 1) (by
      simp only [hTdef, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_le]
      constructor <;> linarith [hlo₁ p₀]) 0)
    rw [x₁] at h1
    rw [x₂] at h2
    constructor <;> linarith
  · -- the top
    simp [hTdef] at hθ
    have hin : θ + (z₂ p₀ : ℤ) * (2 * Real.pi) ∈
        Ioo (lo (e p₀ 1) + φ.rOut) (hi (e p₀ 1) - φ.rOut) := by
      constructor <;> linarith [hθ.1, hθ.2, hlo₁ p₀]
    refine ⟨?_, ?_⟩
    · have := huIcc 1 2 (hs₂ p₀) _ θ ⟨by linarith [hin.1], by linarith [hin.2]⟩ 0
      rw [x₂, x₃, uIcc_self, mem_singleton_iff] at this
      rw [hmid 1 _ θ hin, this]
      ring
    · rw [deriv_alongBraid, (hasDerivAt_coord_straight hL (hK c₀) (hci p₀ 1) hin 1).deriv, he]
      exact neg_lt_zero.2 ((vel_seg hL _ _).2.2.1 (by simp)).2
  · -- the left side
    simp [hTdef] at hθ
    have hin : θ + (z₃ p₀ : ℤ) * (2 * Real.pi) ∈
        Ioo (lo (e p₀ 2) + φ.rOut) (hi (e p₀ 2) - φ.rOut) := by
      constructor <;> linarith [hθ.1, hθ.2, hlo₂ p₀]
    refine ⟨?_, ?_⟩
    · have := huIcc 2 3 (hs₃ p₀) _ θ ⟨by linarith [hin.1], by linarith [hin.2]⟩ 1
      rw [y₃, y₄, uIcc_self, mem_singleton_iff] at this
      simp only [alongBraid, halfLength, hmid 2 _ θ hin, this]
      linarith
    · rw [(hasDerivAt_coord_straight hL (hK c₀) (hci p₀ 2) hin 0).deriv, he]
      exact ((vel_seg hL _ _).2.2.2 (by simp)).1
  · -- its ends
    have h1 := abs_le.1 (hnearC 2 (z₃ p₀) (T 4) (by
      simp [hTdef]
      rw [abs_le]
      constructor <;> linarith [hlo₂ p₀]) 0)
    have h2 := abs_le.1 (hnearC 3 (z₄ p₀) (T 5) (by
      simp [hTdef]
      rw [abs_le]
      constructor <;> linarith [hlo₃ p₀]) 0)
    rw [x₃] at h1
    rw [x₄] at h2
    constructor <;> linarith
  · -- flat
    simp [hTdef] at hθ
    have hz : ∀ t, |t - θ| ≤ φ.rOut → P c₀ t 2 = 0 := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := abs_le.1 ht
      rcases hseg t ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
      · have := huIcc 0 1 (hs₁ p₀) _ t h1 2
        rwa [f₁, f₂, uIcc_self, mem_singleton_iff] at this
      · have := huIcc 1 2 (hs₂ p₀) _ t h1 2
        rwa [f₂, f₃, uIcc_self, mem_singleton_iff] at this
      · have := huIcc 2 3 (hs₃ p₀) _ t h1 2
        rwa [f₃, f₄, uIcc_self, mem_singleton_iff] at this
    rw [hK]
    exact le_antisymm (mollify_coord_le φ (hL.continuous c₀) fun t ht => (hz t ht).le)
      (le_mollify_coord φ (hL.continuous c₀) fun t ht => (hz t ht).ge)
  · -- the rest is low
    simp [hTdef] at hθ
    rw [hK]
    refine mollify_coord_le φ (hL.continuous j) fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    obtain ⟨e', he', z, hz⟩ := hL.cover j t
    by_cases hin : e' = e p₀ 0 ∨ e' = e p₀ 1 ∨ e' = e p₀ 2
    · obtain rfl : j = c₀ := by rcases hin with rfl | rfl | rfl <;> exact he'.symm.trans (hci p₀ _)
      obtain ⟨z', hy⟩ : ∃ z' : ℤ, t + z' * (2 * Real.pi) ∈ Icc s₁ s₄ := by
        rcases hin with rfl | rfl | rfl
        · exact ⟨z, by linarith [hz.1], by linarith [hz.2]⟩
        · refine ⟨z - z₂ p₀, ?_, ?_⟩ <;> push_cast <;> linarith [hz.1, hz.2, hlo₁ p₀]
        · refine ⟨z - z₃ p₀, ?_, ?_⟩ <;> push_cast <;> linarith [hz.1, hz.2, hlo₂ p₀]
      set y := t + z' * (2 * Real.pi) with hydef
      rw [← hper t z', ← hydef]
      by_cases hA : y ≤ s₁ + 4 * φ.rOut
      · have h1 := hT.near_lift hL (e p₀ 0) (y := y)
          (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith) 0
        rw [hci, x₁, abs_le] at h1
        linarith [h1.2]
      by_cases hB : s₄ - 4 * φ.rOut ≤ y
      · have h1 := hT.near_lift hL (e p₀ 3) (y := y + (z₄ p₀ : ℤ) * (2 * Real.pi))
          (by rw [abs_le]; constructor <;> linarith [hlo₃ p₀, hy.2]) 0
        rw [hci, x₄, hper, abs_le] at h1
        linarith [h1.2]
      exfalso
      have hθ' : (θ + z' * (2 * Real.pi)) ∈
          Icc (s₁ + 3 / 2 * φ.rOut) (s₄ - 3 / 2 * φ.rOut) := by
        constructor <;> linarith [not_le.1 hA, not_le.1 hB]
      exact absurd hθ'.2 (not_le.2 ((hθ z').resolve_left (by simp) hθ'.1))
    · have hb : ∀ e'', e'' ≠ e p₀ 1 → e'' ≠ e p₀ 2 →
          P (comp e'') (lo e'') 0 ≤ 2 * (r : ℝ) - 1 := fun e'' h1 h2 => by
        obtain ⟨j', q, rfl⟩ := exists_seg w e''
        rw [(corner_coords hL j' q).1]
        refine ((tail_seg_bounds j' q).2.2).resolve_left ?_
        rintro ⟨hq, hj'⟩
        obtain rfl : q = p₀ := Fin.ext (hq.trans hc.symm)
        rcases hj' with hj' | hj'
        · exact h1 (hidx p₀ 1 j' (by simpa using hj'))
        · exact h2 (hidx p₀ 2 j' (by simpa using hj'))
      push Not at hin
      have h2 : P (comp ((diagram w).succEdge e')) (lo ((diagram w).succEdge e')) 0 ≤
          2 * (r : ℝ) - 1 :=
        hb _ (fun h => hin.1 ((diagram w).succEdge.injective (h.trans (hs₁ p₀).symm)))
          (fun h => hin.2.1 ((diagram w).succEdge.injective (h.trans (hs₂ p₀).symm)))
      rw [← (hL.periodic j).int_mul z t, ← he']
      exact ((coord_mem_uIcc hL e' hz 0).2.trans (max_le (hb _ hin.2.1 hin.2.2) h2)).trans
        (by linarith)
  · rw [hK, ← hL.shift_planeProj hsm]
    have := hL.tail (topSeg w p₀)
    rw [hnum, ← hcc, tail_seg] at this
    rw [hx, this]

end FloerLinks.Sweep

end
