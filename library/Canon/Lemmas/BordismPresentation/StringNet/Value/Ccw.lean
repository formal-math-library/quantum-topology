import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.Triplewise
import Mathlib.LinearAlgebra.Ray
import Mathlib.Tactic.LinearCombination

/-!
# Counterclockwise order seen from a point

Three points are in counterclockwise order seen from a point `z` when at least two of the three
cross products of their position vectors from `z` are positive.  This file proves that this is a
cyclic order on points in distinct directions from `z` and that a list in this order is determined
by its members up to rotation.
-/

namespace BordismPresentation.StringNets

open scoped ComplexConjugate

/-- The cross product of two vectors of the plane: positive when the second lies to the left of
the first. -/
def cross (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The cross product is the imaginary part of the product with the conjugate. -/
theorem cross_eq_im (u v : ℂ) : cross u v = (conj u * v).im := by
  simp only [cross, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- At least two of the three cross products of the vectors are positive: they turn
counterclockwise once. -/
def CcwVec (u v w : ℂ) : Prop :=
  (0 < cross u v ∧ 0 < cross v w) ∨ (0 < cross v w ∧ 0 < cross w u) ∨
    (0 < cross w u ∧ 0 < cross u v)

/-- The points `a`, `b`, `c` follow each other counterclockwise seen from `z`. -/
def Ccw (z a b c : ℂ) : Prop :=
  CcwVec (a - z) (b - z) (c - z)

theorem cross_swap (u v : ℂ) : cross v u = -cross u v := by
  simp only [cross]; ring

theorem cross_self (u : ℂ) : cross u u = 0 := by
  simp only [cross]; ring

theorem cross_smul_right (t : ℝ) (u v : ℂ) : cross u (t • v) = t * cross u v := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem cross_smul_left (t : ℝ) (u v : ℂ) : cross (t • u) v = t * cross u v := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

/-- The relation between the six cross products of four vectors. -/
theorem cross_pluecker (u v w x : ℂ) :
    cross u v * cross w x - cross u w * cross v x + cross u x * cross v w = 0 := by
  simp only [cross]; ring

/-- A vector with vanishing cross product with a nonzero one is a multiple of it. -/
theorem exists_eq_smul_of_cross_eq_zero {u v : ℂ} (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ t : ℝ, v = t • u := by
  simp only [cross] at h
  rcases eq_or_ne u.re 0 with h1 | h1
  · have h2 : u.im ≠ 0 := fun h2 => hu (Complex.ext h1 h2)
    have h3 : v.re = 0 := by
      have : u.im * v.re = 0 := by rw [h1] at h; linarith
      simpa [h2] using this
    exact ⟨v.im / u.im, Complex.ext (by simp [h1, h3]) (by simp [h2])⟩
  · refine ⟨v.re / u.re, Complex.ext (by simp [h1]) ?_⟩
    simp only [Complex.smul_im, smul_eq_mul]
    field_simp
    linarith

theorem CcwVec.rotate {u v w : ℂ} (h : CcwVec u v w) : CcwVec v w u := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

theorem CcwVec.asymm {u v w : ℂ} (h : CcwVec u v w) : ¬ CcwVec u w v := by
  have := cross_swap u v
  have := cross_swap v w
  have := cross_swap w u
  rintro (⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩) <;> rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> linarith

/-- The cyclic order is transitive. -/
theorem CcwVec.trans {u v w x : ℂ} (h : CcwVec u v w) (h' : CcwVec u w x) :
    CcwVec u v x := by
  have key := cross_pluecker u v w x
  have := cross_swap u v
  have := cross_swap v w
  have := cross_swap w u
  have := cross_swap u x
  have := cross_swap v x
  have := cross_swap w x
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
    rcases lt_trichotomy 0 (cross v x) with q | q | q <;>
    rcases lt_trichotomy 0 (cross x u) with c | c | c <;>
    first
      | exact .inl ⟨by linarith, by linarith⟩
      | exact .inr (.inl ⟨by linarith, by linarith⟩)
      | exact .inr (.inr ⟨by linarith, by linarith⟩)
      | exact .inl ⟨by nlinarith, by linarith⟩
      | exact .inl ⟨by linarith, by nlinarith⟩
      | exact .inr (.inr ⟨by linarith, by nlinarith⟩)

theorem CcwVec.ne {u v w : ℂ} (h : CcwVec u v w) : ¬ SameRay ℝ u v := by
  intro hs
  rcases hs with rfl | rfl | ⟨a, b, ha, hb, hab⟩
  · rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> simp [cross] at h k
  · rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> simp [cross] at h k
  · have h0 : cross u v = 0 := by
      have : a * cross u v = 0 := by
        rw [← cross_smul_left, hab, cross_smul_left, cross_self, mul_zero]
      simpa [ha.ne'] using this
    have h1 : a * cross w u = b * cross w v := by
      rw [← cross_smul_right, hab, cross_smul_right]
    have h2 := cross_swap v w
    rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> nlinarith

/-- Three vectors in distinct directions follow each other in one of the two senses. -/
theorem CcwVec.total {u v w : ℂ} (huv : ¬ SameRay ℝ u v) (hvw : ¬ SameRay ℝ v w)
    (huw : ¬ SameRay ℝ u w) : CcwVec u v w ∨ CcwVec u w v := by
  have hu : u ≠ 0 := fun h => huv (h ▸ SameRay.zero_left v)
  have hv : v ≠ 0 := fun h => huv (h ▸ SameRay.zero_right u)
  have hw : w ≠ 0 := fun h => huw (h ▸ SameRay.zero_right u)
  have s1 := cross_swap u v
  have s2 := cross_swap v w
  have s3 := cross_swap w u
  -- two opposite vectors leave the third one strictly on one side
  have opp : ∀ {a b c : ℂ}, a ≠ 0 → c ≠ 0 → cross a b = 0 → ¬ SameRay ℝ a b →
      ¬ SameRay ℝ a c → ¬ SameRay ℝ b c →
      (0 < cross b c ∧ 0 < cross c a) ∨ (cross b c < 0 ∧ cross c a < 0) := by
    intro a b c ha hc h0 hab hac hbc
    obtain ⟨t, rfl⟩ := exists_eq_smul_of_cross_eq_zero ha h0
    have ht : t < 0 := by
      by_contra ht
      exact hab (SameRay.sameRay_nonneg_smul_right a (not_lt.1 ht))
    have hne : cross a c ≠ 0 := by
      intro hz
      obtain ⟨s, rfl⟩ := exists_eq_smul_of_cross_eq_zero ha hz
      rcases lt_trichotomy s 0 with hs | hs | hs
      · refine hbc ?_
        have : s • a = (s / t) • (t • a) := by rw [smul_smul, div_mul_cancel₀ _ ht.ne]
        rw [this]
        exact SameRay.sameRay_nonneg_smul_right _ (div_nonneg_of_nonpos hs.le ht.le)
      · exact hc (by rw [hs, zero_smul])
      · exact hac (SameRay.sameRay_nonneg_smul_right a hs.le)
    rw [cross_smul_left, cross_swap a c]
    rcases lt_or_gt_of_ne hne with h | h
    · exact .inl ⟨mul_pos_of_neg_of_neg ht h, by linarith⟩
    · exact .inr ⟨mul_neg_of_neg_of_pos ht h, by linarith⟩
  rcases lt_trichotomy 0 (cross u v) with a | a | a
  · rcases lt_trichotomy 0 (cross v w) with p | p | p
    · exact .inl (.inl ⟨a, p⟩)
    · rcases opp hv hu p.symm hvw (fun h => huv h.symm) (fun h => huw h.symm) with h | h
      · exact .inl (.inr (.inr ⟨by linarith, by linarith⟩))
      · linarith
    · rcases lt_trichotomy 0 (cross w u) with c | c | c
      · exact .inl (.inr (.inr ⟨c, a⟩))
      · rcases opp hw hv c.symm (fun h => huw h.symm) (fun h => hvw h.symm) huv with h | h
        · linarith
        · linarith
      · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · rcases opp hu hw a.symm huv huw hvw with h | h
    · exact .inl (.inr (.inl h))
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · rcases lt_trichotomy 0 (cross v w) with p | p | p
    · rcases lt_trichotomy 0 (cross w u) with c | c | c
      · exact .inl (.inr (.inl ⟨p, c⟩))
      · rcases opp hw hv c.symm (fun h => huw h.symm) (fun h => hvw h.symm) huv with h | h
        · linarith
        · linarith
      · exact .inr (.inr (.inr ⟨by linarith, by linarith⟩))
    · rcases opp hv hu p.symm hvw (fun h => huv h.symm) (fun h => huw h.symm) with h | h
      · linarith
      · exact .inr (.inr (.inr ⟨by linarith, by linarith⟩))
    · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))

variable {z a b c d : ℂ}

theorem Ccw.rotate (h : Ccw z a b c) : Ccw z b c a := CcwVec.rotate h

theorem Ccw.asymm (h : Ccw z a b c) : ¬ Ccw z a c b := CcwVec.asymm h

theorem Ccw.trans (h : Ccw z a b c) (h' : Ccw z a c d) : Ccw z a b d := CcwVec.trans h h'

/-- Of a triangle seen positively from `z` and one that continues it, the outer triangle is seen
positively too. -/
theorem Ccw.trans' (h : Ccw z a b c) (h' : Ccw z a c d) : Ccw z b c d :=
  (h'.rotate.trans h.rotate.rotate).rotate.rotate

/-- The open triangle of three positive turns seen from `z`. -/
theorem ccw_of_cross (h : 0 < cross (a - z) (b - z)) (h' : 0 < cross (b - z) (c - z)) :
    Ccw z a b c :=
  .inl ⟨h, h'⟩

section List

variable {α : Type*} {pos : α → ℂ} {l l' U V : List α}

/-- The list is in counterclockwise order seen from `z`. -/
def IsCcwList (z : ℂ) (pos : α → ℂ) (l : List α) : Prop :=
  l.Triplewise fun a b c => Ccw z (pos a) (pos b) (pos c)

theorem IsCcwList.append_comm (h : IsCcwList z pos (U ++ V)) : IsCcwList z pos (V ++ U) := by
  simp only [IsCcwList, List.triplewise_append] at h ⊢
  obtain ⟨hU, hV, h1, h2⟩ := h
  exact ⟨hV, hU, fun a ha => (h2 a ha).imp fun h => h.rotate.rotate,
    fun a ha => (h1 a ha).imp fun h => h.rotate⟩

theorem IsCcwList.isRotated (h : IsCcwList z pos l) (hr : l ~r l') : IsCcwList z pos l' := by
  obtain ⟨n, rfl⟩ := hr
  rw [List.rotate_eq_drop_append_take_mod]
  exact IsCcwList.append_comm (by rwa [List.take_append_drop])

theorem IsCcwList.sublist (h : IsCcwList z pos l) (hs : l'.Sublist l) : IsCcwList z pos l' := by
  rw [IsCcwList] at h ⊢
  induction hs with
  | slnil => exact h
  | cons a _ ih => exact ih (List.triplewise_cons.1 h).2
  | cons_cons a hs ih =>
    obtain ⟨h1, h2⟩ := List.triplewise_cons.1 h
    exact .cons (h1.sublist hs) (ih h2)

/-- Two lists without repetition in counterclockwise order with the same members differ by a
rotation. -/
theorem IsCcwList.isRotated_of_mem_iff (h : IsCcwList z pos l) (h' : IsCcwList z pos l')
    (hl : l.Nodup) (hl' : l'.Nodup) (hm : ∀ x, x ∈ l ↔ x ∈ l') : l ~r l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => exact List.IsRotated.refl _
    | cons a t => exact absurd ((hm a).2 List.mem_cons_self) (List.not_mem_nil)
  | cons a t =>
    obtain ⟨U, V, rfl⟩ := List.append_of_mem ((hm a).1 List.mem_cons_self)
    refine List.IsRotated.trans ?_ (List.isRotated_append (l := a :: V) (l' := U))
    have h2 : IsCcwList z pos (a :: (V ++ U)) := h'.append_comm
    have p1 := (List.triplewise_cons.1 h).1
    have p2 := (List.triplewise_cons.1 h2).1
    have hn : (a :: (V ++ U)).Nodup :=
      (List.perm_append_comm (l₁ := U) (l₂ := a :: V)).nodup_iff.1 hl'
    have hm2 : ∀ x, x ∈ t ↔ x ∈ V ++ U := by
      intro x
      have := hm x
      simp only [List.mem_cons, List.mem_append] at this ⊢
      constructor
      · intro hx
        have hxa : x ≠ a := fun e => (List.nodup_cons.1 hl).1 (e ▸ hx)
        rcases this.1 (.inr hx) with h | h | h
        · exact .inr h
        · exact absurd h hxa
        · exact .inl h
      · intro hx
        have hxa : x ≠ a := fun e => (List.nodup_cons.1 hn).1 (by rw [← e]; simpa using hx)
        rcases this.2 (hx.elim (fun h => .inr (.inr h)) .inl) with h | h
        · exact absurd h hxa
        · exact h
    have : t = V ++ U := List.Perm.eq_of_pairwise
      (fun x y _ _ hxy hyx => absurd hyx hxy.asymm)
      p1 p2 ((List.perm_ext_iff_of_nodup (List.nodup_cons.1 hl).2 (List.nodup_cons.1 hn).2).2 hm2)
    rw [this]
    exact List.IsRotated.refl _

/-- A list is in counterclockwise order as soon as it is ordered seen from its first member. -/
theorem IsCcwList.of_pairwise {b : α} {t : List α}
    (h : t.Pairwise fun x y => Ccw z (pos b) (pos x) (pos y)) : IsCcwList z pos (b :: t) := by
  refine List.Triplewise.cons h ?_
  induction t with
  | nil => exact .nil
  | cons x t ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    refine .cons ?_ (ih h2)
    exact h2.imp_of_mem fun {y w} hy _ hyw => (h1 y hy).trans' hyw

end List

end BordismPresentation.StringNets
