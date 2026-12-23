import Canon.ChainFactorization.CalabiYau.Extended.Disc
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring

/-!
# The generating discs: tests

The discs are compared with the surfaces: which sequences of marked intervals occur on the boundary
of one of them, in which degree, and how they fit together.
-/

namespace ChainFactorization.DiscSanity

universe u

variable {Λ : Type u}

section Values

/-- The binary operation takes two composable intervals to the composite one, in degree zero. -/
theorem mult_two (a b c : Λ) (d : ℤ) :
    (Disc.mult [a, b, c] (Nat.le_refl 3)).source = [(a, b), (b, c)] ∧
      (Disc.mult [a, b, c] (Nat.le_refl 3)).target = [(a, c)] ∧
      Disc.deg d (Disc.mult [a, b, c] (Nat.le_refl 3)) = 0 :=
  ⟨rfl, rfl, by simp [Disc.deg]⟩

/-- The ternary operation has degree one. -/
theorem mult_three (a b c e : Λ) (d : ℤ) :
    (Disc.mult [a, b, c, e] (Nat.le_succ 3)).source = [(a, b), (b, c), (c, e)] ∧
      (Disc.mult [a, b, c, e] (Nat.le_succ 3)).target = [(a, e)] ∧
      Disc.deg d (Disc.mult [a, b, c, e] (Nat.le_succ 3)) = 1 :=
  ⟨rfl, rfl, by simp [Disc.deg]⟩

/-- The unit, the pairing and the copairing. -/
theorem other_discs (a b : Λ) (d : ℤ) :
    ((Disc.unit a).source = [] ∧ (Disc.unit a).target = [(a, a)] ∧ Disc.deg d (.unit a) = 0) ∧
    ((Disc.pairing a b).source = [(a, b), (b, a)] ∧ (Disc.pairing a b).target = [] ∧
      Disc.deg d (.pairing a b) = d) ∧
    ((Disc.copairing a b).source = [] ∧ (Disc.copairing a b).target = [(a, b), (b, a)] ∧
      Disc.deg d (.copairing a b) = -d) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end Values

section Boundary

theorem arcs_fst (L : List Λ) : (arcs L).map Prod.fst = L.dropLast := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases L with _ | ⟨b, L⟩
    · rfl
    · simpa [arcs] using ih

theorem arcs_snd (L : List Λ) : (arcs L).map Prod.snd = L.tail := by
  unfold arcs
  rw [List.map_snd_zip]
  simp

/-- A disc with inputs has at least two of them: there is no unary operation beside the
differential. -/
theorem two_le_source (g : Disc Λ) (h : g.source ≠ []) : 2 ≤ g.source.length := by
  cases g <;> simp_all [Disc.source, arcs]
  omega

/-- Going round a disc, past its inputs forwards and past its outputs backwards, each interval
begins at the label at which the one before it ended: each free part of the boundary has one
label. -/
theorem boundary_closed (g : Disc Λ) :
    (g.source ++ (g.target.map Prod.swap).reverse).map Prod.snd =
      ((g.source ++ (g.target.map Prod.swap).reverse).map Prod.fst).rotate 1 := by
  cases g with
  | mult L h =>
    have hL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.map_append, List.map_append, Disc.source, arcs_fst, arcs_snd]
    show L.tail ++ [L.head hL] = (L.dropLast ++ [L.getLast hL]).rotate 1
    rw [List.dropLast_append_getLast]
    cases L with
    | nil => exact absurd rfl hL
    | cons a L => simp
  | unit a => simp [Disc.source, Disc.target]
  | pairing a b => simp [Disc.source, Disc.target]
  | copairing a b => simp [Disc.source, Disc.target]

theorem ext_pairs {α β : List (Λ × Λ)} (h₁ : α.map Prod.fst = β.map Prod.fst)
    (h₂ : α.map Prod.snd = β.map Prod.snd) : α = β := by
  rw [← List.zip_unzip α, ← List.zip_unzip β]
  simp [List.unzip_eq_map, h₁, h₂]

/-- A disc is known by its marked intervals. -/
theorem disc_ext {g h : Disc Λ} (hs : g.source = h.source) (ht : g.target = h.target) : g = h := by
  have key : ∀ (L : List Λ) (hL : 3 ≤ L.length) (x : Disc Λ), (Disc.mult L hL).source = x.source →
      (Disc.mult L hL).target = x.target → Disc.mult L hL = x := by
    intro L hL x hs ht
    have hl : 2 ≤ (arcs L).length := by simp [arcs]; omega
    cases x with
    | mult M hM =>
      have h₁ := congrArg (List.map Prod.fst) hs
      have h₂ := congrArg (List.map Prod.snd) hs
      simp only [Disc.source, arcs_fst, arcs_snd] at h₁ h₂
      have hh : L.head (List.ne_nil_of_length_pos (by omega)) =
          M.head (List.ne_nil_of_length_pos (by omega)) := by
        have := congrArg (List.map Prod.fst) ht
        simpa [Disc.target, span] using this
      have : L = M := by
        cases L with
        | nil => simp at hL
        | cons a L =>
          cases M with
          | nil => simp at hM
          | cons b M => simp_all
      subst this
      rfl
    | unit a => simp [Disc.source] at hs; simp [hs] at hl
    | pairing a b => simp [Disc.target] at ht
    | copairing a b => simp [Disc.source] at hs; simp [hs] at hl
  cases g with
  | mult L hL => exact key L hL h hs ht
  | unit a =>
    cases h with
    | mult L hL => exact (key L hL _ hs.symm ht.symm).symm
    | unit b => simp_all [Disc.target]
    | pairing b c => simp [Disc.target] at ht
    | copairing b c => simp [Disc.target] at ht
  | pairing a b =>
    cases h with
    | mult L hL => exact (key L hL _ hs.symm ht.symm).symm
    | unit b => simp [Disc.target] at ht
    | pairing b c => simp_all [Disc.source]
    | copairing b c => simp [Disc.target] at ht
  | copairing a b =>
    cases h with
    | mult L hL => exact (key L hL _ hs.symm ht.symm).symm
    | unit b => simp [Disc.target] at ht
    | pairing b c => simp [Disc.target] at ht
    | copairing b c => simp_all [Disc.target]

/-- The generators are the discs, other than the identities, on which one interval is outgoing,
and those with two intervals, both incoming or both outgoing: for marked intervals that follow one
another along the boundary there is exactly one, and otherwise there is none. -/
theorem existsUnique_disc_iff (α β : List (Λ × Λ)) :
    (∃! g : Disc Λ, g.source = α ∧ g.target = β) ↔
      (α ++ (β.map Prod.swap).reverse).map Prod.snd =
          ((α ++ (β.map Prod.swap).reverse).map Prod.fst).rotate 1 ∧
        (β.length = 1 ∧ α.length ≠ 1 ∨ α.length = 2 ∧ β.length = 0 ∨
          α.length = 0 ∧ β.length = 2) := by
  constructor
  · rintro ⟨g, ⟨rfl, rfl⟩, -⟩
    refine ⟨boundary_closed g, ?_⟩
    cases g <;> simp [Disc.source, Disc.target, arcs]
    omega
  · rintro ⟨h, hl⟩
    suffices ∃ g : Disc Λ, g.source = α ∧ g.target = β by
      obtain ⟨g, hs, ht⟩ := this
      exact ⟨g, ⟨hs, ht⟩, fun g' h' => disc_ext (h'.1.trans hs.symm) (h'.2.trans ht.symm)⟩
    rcases hl with ⟨hβ, hα⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hβ
      rcases α with _ | ⟨q, _ | ⟨r, α⟩⟩
      · refine ⟨.unit p.1, rfl, ?_⟩
        simp at h
        simp [Disc.target, Prod.ext_iff, h]
      · simp at hα
      · obtain ⟨h₁, h₂, h₃⟩ : q.2 = r.1 ∧ r.2 :: α.map Prod.snd = α.map Prod.fst ++ [p.2] ∧
            p.1 = q.1 := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_singleton,
            List.cons_append, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq,
            Prod.fst_swap, Prod.snd_swap] at h
          obtain ⟨h₁, h⟩ := h
          have h' := List.append_inj' (show (r.2 :: α.map Prod.snd) ++ [p.1] =
            (α.map Prod.fst ++ [p.2]) ++ [q.1] from h) rfl
          exact ⟨h₁, h'.1, by simpa using h'.2⟩
        refine ⟨.mult (q.1 :: r.1 :: (α.map Prod.fst ++ [p.2])) (by simp), ?_, ?_⟩
        · refine ext_pairs ?_ ?_
          · rw [Disc.source, arcs_fst, ← List.cons_append, ← List.cons_append, List.dropLast_concat]
            rfl
          · rw [Disc.source, arcs_snd]
            simp [h₁, h₂]
        · simp [Disc.target, span, Prod.ext_iff, h₃]
    · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hα
      obtain rfl := List.length_eq_zero_iff.1 hβ
      refine ⟨.pairing p.1 p.2, ?_, rfl⟩
      simp at h
      simp [Disc.source, Prod.ext_iff, h]
    · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hβ
      obtain rfl := List.length_eq_zero_iff.1 hα
      refine ⟨.copairing p.1 p.2, rfl, ?_⟩
      simp at h
      simp [Disc.target, Prod.ext_iff, h]

end Boundary

section Gluing

/-- The degree of a disc is the dimension of its moduli space, which is `n - 3` for `n ≥ 3` marked
intervals, shifted by `d` for the disc and by `-d` for each output. -/
theorem deg_eq (d : ℤ) (g : Disc Λ) :
    g.deg d = max ((g.source.length : ℤ) + g.target.length - 3) 0 +
      d * (1 - g.target.length) := by
  cases g with
  | mult L h =>
    simp [Disc.deg, Disc.source, Disc.target, arcs]
    omega
  | unit a => simp [Disc.deg, Disc.source, Disc.target]
  | pairing a b => simp [Disc.deg, Disc.source, Disc.target]
  | copairing a b => simp [Disc.deg, Disc.source, Disc.target]

theorem arcs_cut (A : List Λ) (a : Λ) (B : List Λ) :
    arcs (A ++ a :: B) = arcs (A ++ [a]) ++ arcs (a :: B) := by
  induction A with
  | nil => simp [arcs]
  | cons c A ih =>
    cases A with
    | nil => rfl
    | cons e A => simpa [arcs_cons_cons] using ih

/-- An operation can be put into another at a block of composable intervals: the output of the
inner one is the input that it replaces, and both together have one degree less than the operation
on all inputs at once. -/
theorem mult_insert (A B C : List Λ) (a b : Λ) (d : ℤ) (h : 3 ≤ (A ++ a :: B ++ b :: C).length)
    (h₁ : 3 ≤ (A ++ a :: b :: C).length) (h₂ : 3 ≤ (a :: B ++ [b]).length) :
    (Disc.mult (A ++ a :: B ++ b :: C) h).source =
        arcs (A ++ [a]) ++ (Disc.mult (a :: B ++ [b]) h₂).source ++ arcs (b :: C) ∧
      (Disc.mult (A ++ a :: b :: C) h₁).source =
        arcs (A ++ [a]) ++ (Disc.mult (a :: B ++ [b]) h₂).target ++ arcs (b :: C) ∧
      (Disc.mult (A ++ a :: b :: C) h₁).target = (Disc.mult (A ++ a :: B ++ b :: C) h).target ∧
      Disc.deg d (.mult (A ++ a :: b :: C) h₁) + Disc.deg d (.mult (a :: B ++ [b]) h₂) =
        Disc.deg d (.mult (A ++ a :: B ++ b :: C) h) - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Disc.source]
    rw [arcs_cut, List.append_assoc, List.cons_append, arcs_cut A a, ← List.cons_append,
      List.append_assoc]
  · simp only [Disc.source, Disc.target, span]
    rw [arcs_cut, arcs_cons_cons]
    simp
  · simp only [Disc.target, span]
    congr 2
    · cases A <;> simp
    · simp
  · simp [Disc.deg]
    ring

/-- The copairing can be glued to the pairing along both intervals; this gives the annulus without
marked intervals, in degree zero. -/
theorem annulus (a b : Λ) (d : ℤ) :
    (Disc.copairing a b).target = (Disc.pairing a b).source ∧
      (Disc.copairing a b).source = [] ∧ (Disc.pairing a b).target = [] ∧
      Disc.deg d (.copairing a b) + Disc.deg d (.pairing a b) = 0 :=
  ⟨rfl, rfl, rfl, neg_add_cancel d⟩

/-- Two units at one object can be glued to the pairing; this gives the disc without marked
intervals, in degree `d`. -/
theorem closed_disc (a : Λ) (d : ℤ) :
    (Disc.unit a).target ++ (Disc.unit a).target = (Disc.pairing a a).source ∧
      (Disc.unit a).source = [] ∧ (Disc.pairing a a).target = [] ∧
      Disc.deg d (.unit a) + Disc.deg d (.unit a) + Disc.deg d (.pairing a a) = d :=
  ⟨rfl, rfl, rfl, by simp [Disc.deg]⟩

end Gluing

end ChainFactorization.DiscSanity
