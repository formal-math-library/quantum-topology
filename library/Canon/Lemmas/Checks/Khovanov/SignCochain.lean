/-
Sign assignments of the cube of smoothings as cochains with coefficients in the field of two
elements.
-/
import Canon.Khovanov.SignAssignment
import Canon.Lemmas.Khovanov.CubeGauge
import Mathlib.Data.ZMod.Basic

/-!
# Sign assignments as cochains of the cube

Lipshitz and Sarkar call a 1-cochain `f` of the cube `[0, 1]ⁿ`, with coefficients in `𝔽₂`, a sign
assignment if its coboundary is `1` on every square.  They note that two sign assignments differ by
the coboundary of a 0-cochain.

## Main definitions

* `Checks.SignCochain.Edge`, `Checks.SignCochain.Square`: the cells of dimension one and two.
* `Checks.SignCochain.d₀`, `Checks.SignCochain.d₁`: the coboundaries of 0-cochains and 1-cochains.

## Main results

* `Checks.SignCochain.isSignAssignment_iff`: sign assignments in the sense of the library are the
  signs `(-1)^f` on the edges.
* `Checks.SignCochain.exists_eq_add`: uniqueness up to a coboundary.
-/

open Diagram KhovanovB

namespace Checks.SignCochain

variable (D : PD)

/-- An edge of the cube: a vertex and a coordinate which is `0` there. -/
abbrev Edge := {e : D.State × D.Crossing // e.1 e.2 = false}

/-- A square of the cube: a vertex and two coordinates, in increasing order, which are `0` there. -/
abbrev Square :=
  {q : D.State × D.Crossing × D.Crossing // q.2.1 < q.2.2 ∧ q.1 q.2.1 = false ∧ q.1 q.2.2 = false}

variable {D}

/-- The coboundary of a 0-cochain: the sum of the values at the two ends of an edge. -/
def d₀ (t : D.State → ZMod 2) (e : Edge D) : ZMod 2 :=
  t (Function.update e.1.1 e.1.2 true) + t e.1.1

/-- The coboundary of a 1-cochain: the sum of the values at the four edges of a square. -/
def d₁ (f : Edge D → ZMod 2) (q : Square D) : ZMod 2 :=
  f ⟨(q.1.1, q.1.2.1), q.2.2.1⟩ + f ⟨(q.1.1, q.1.2.2), q.2.2.2⟩ +
    f ⟨(Function.update q.1.1 q.1.2.1 true, q.1.2.2),
      (Function.update_of_ne q.2.1.ne' ..).trans q.2.2.2⟩ +
    f ⟨(Function.update q.1.1 q.1.2.2 true, q.1.2.1),
      (Function.update_of_ne q.2.1.ne ..).trans q.2.2.1⟩

/-- **Sign assignments are cochains with coboundary `1`.**  A family of signs is a sign assignment
exactly when its signs on the edges are `(-1)^f` for a cochain `f` with coboundary `1`. -/
theorem isSignAssignment_iff {σ : D.State → D.Crossing → ℤ} (hσ : ∀ s c, σ s c = 1 ∨ σ s c = -1) :
    IsSignAssignment D σ ↔
      ∃! f : Edge D → ZMod 2, (∀ e, σ e.1.1 e.1.2 = (-1) ^ (f e).val) ∧ d₁ f = 1 := by
  have h1 : ∀ a b : ZMod 2, (-1 : ℤ) ^ a.val = (-1) ^ b.val → a = b := by decide
  have h2 : ∀ a b u v : ZMod 2, a + b + u + v = 1 ↔
      (-1 : ℤ) ^ a.val * (-1) ^ u.val = -((-1) ^ b.val * (-1) ^ v.val) := by decide
  have h3 : ∀ {f : Edge D → ZMod 2}, (∀ e, σ e.1.1 e.1.2 = (-1) ^ (f e).val) →
      (IsSignAssignment D σ ↔ d₁ f = 1) := fun {f} hf => by
    refine ⟨fun h => funext fun q => (h2 ..).2 ?_, fun h => ⟨hσ, fun s c c' hne hc hc' => ?_⟩⟩
    · simpa only [← hf] using h.2 q.1.1 _ _ q.2.1.ne q.2.2.1 q.2.2.2
    · rcases lt_or_gt_of_ne hne with hl | hl
      · simpa only [← hf] using (h2 ..).1 (congrFun h ⟨(s, c, c'), hl, hc, hc'⟩)
      · have := (h2 ..).1 (congrFun h ⟨(s, c', c), hl, hc', hc⟩)
        simp only [← hf] at this
        rw [this, neg_neg]
  refine ⟨fun h => ?_, fun ⟨f, ⟨hf, hf'⟩, _⟩ => (h3 hf).2 hf'⟩
  have hf : ∀ e : Edge D, σ e.1.1 e.1.2 =
      (-1) ^ (if σ e.1.1 e.1.2 = 1 then (0 : ZMod 2) else 1).val := fun e => by
    rcases hσ e.1.1 e.1.2 with h | h <;> simp [h, ZMod.val_one]
  exact ⟨_, ⟨hf, (h3 hf).1 h⟩, fun g hg => funext fun e => h1 _ _ ((hg.1 e).symm.trans (hf e))⟩

/-- **Two sign assignments differ by a coboundary.** -/
theorem exists_eq_add {f g : Edge D → ZMod 2} (hf : d₁ f = 1) (hg : d₁ g = 1) :
    ∃ t : D.State → ZMod 2, f = g + d₀ t := by
  have h1 : ∀ a b c d a' b' c' d' : ZMod 2, a + b + c + d = 1 → a' + b' + c' + d' = 1 →
      (-1 : ℤ) ^ (a + a').val * (-1) ^ (c + c').val =
        (-1) ^ (b + b').val * (-1) ^ (d + d').val := by decide
  have h2 : ∀ a b : ZMod 2, ((-1 : ℤ) ^ (a + b).val = 1 → a = b + 0) ∧
      ((-1 : ℤ) ^ (a + b).val = -1 → a = b + 1) := by decide
  let ρ : D.State → D.Crossing → ℤ := fun s c =>
    if h : s c = false then (-1) ^ (f ⟨(s, c), h⟩ + g ⟨(s, c), h⟩).val else 1
  have hρ : ∀ e : Edge D, ρ e.1.1 e.1.2 = (-1) ^ (f e + g e).val := fun e => dif_pos e.2
  have hρ' : ∀ s c c', c < c' → s c = false → s c' = false →
      ρ s c * ρ (Function.update s c true) c' = ρ s c' * ρ (Function.update s c' true) c :=
    fun s c c' hl hc hc' => by
      have h := h1 _ _ _ _ _ _ _ _ (congrFun hf ⟨(s, c, c'), hl, hc, hc'⟩)
        (congrFun hg ⟨(s, c, c'), hl, hc, hc'⟩)
      simpa only [← hρ] using h
  obtain ⟨η, hη, h⟩ := CubeGauge.exists_potential ρ (fun s c => by
      simp only [ρ]
      split_ifs
      · exact mul_self_eq_one_iff.2 (neg_one_pow_eq_or ..)
      · rfl)
    fun s c c' hne hc hc' => (lt_or_gt_of_ne hne).elim (fun hl => hρ' s c c' hl hc hc')
      fun hl => (hρ' s c' c hl hc' hc).symm
  refine ⟨fun s => if η s = 1 then 0 else 1, funext fun e => ?_⟩
  have he := (hρ e).symm.trans (h _ _ e.2)
  simp only [Pi.add_apply, d₀]
  rcases mul_self_eq_one_iff.1 (hη e.1.1) with h | h <;>
    rcases mul_self_eq_one_iff.1 (hη (Function.update e.1.1 e.1.2 true)) with h' | h' <;>
    rw [h, h'] at he ⊢
  · exact (h2 _ _).1 he
  · exact (h2 _ _).2 he
  · exact (h2 _ _).2 he
  · exact (h2 _ _).1 he

end Checks.SignCochain
