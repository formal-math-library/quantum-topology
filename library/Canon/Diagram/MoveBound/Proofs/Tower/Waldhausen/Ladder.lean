/-
Two ladders over one target from a single step.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.CutLadder

/-!
# Ladders from a step

A step takes two polyhedra with maps to one target either to balls or to two cuts over a common
target, which may live in a larger space, with a smaller height.  Iterated, it gives two ladders
over the same targets in one space; a step that costs `c` levels of a tower gives `c * (k + 1)`
levels from height `k`.

## Main results

* `LowDimensionalTopology.Tower.IsCutOver.map`: a cut read in a larger target.
* `LowDimensionalTopology.Tower.HasCutLadder.exists_of_step`: two ladders from a step.
-/

open Set Function Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A cut read in a target into which the old one goes one to one. -/
theorem IsCutOver.map {V W : Type*} [Nonempty V] {L : ℕ} {B : Set V} {p : V → V}
    {X X₁ : Set (EuclideanSpace ℝ (Fin 3))} {g g₁ : EuclideanSpace ℝ (Fin 3) → V}
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsCutOver L B p X g X₁ g₁ q) {κ : V → W} (hκ : Injective κ) :
    IsCutOver L (κ '' B) (κ ∘ p ∘ invFun κ) X (κ ∘ g) X₁ (κ ∘ g₁) q := by
  have hp : ∀ a, (κ ∘ p ∘ invFun κ) ((κ ∘ g₁) a) = κ (p (g₁ a)) := fun a => by
    simp only [comp_apply, leftInverse_invFun hκ (g₁ a)]
  exact ⟨h.isPolyhedronWith, h.pieces, h.continuousOn, h.mapsTo,
    fun x hx y hy => by rw [hp, hp, hκ.eq_iff]; exact h.eq_iff x hx y hy, h.mem_frontier,
    fun x hx => by rw [hp, hκ.mem_set_image]; exact h.mem_iff x hx,
    fun x hx hq => by rw [hp, comp_apply, h.map_eq x hx hq], h.exists_section⟩

/-- A cut is a cut for every larger bound. -/
theorem IsCutOver.mono {V : Type*} {L L' : ℕ} {B : Set V} {p : V → V}
    {X X₁ : Set (EuclideanSpace ℝ (Fin 3))} {g g₁ : EuclideanSpace ℝ (Fin 3) → V}
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsCutOver L B p X g X₁ g₁ q) (hL : L ≤ L') : IsCutOver L' B p X g X₁ g₁ q :=
  { h with
    isPolyhedronWith := h.isPolyhedronWith.mono hL
    pieces := h.pieces.mono hL
    exists_section := h.exists_section.imp fun _ he => ⟨he.1.mono hL, he.2⟩ }

/-- Balls are balls for every larger bound. -/
theorem IsBallsOver.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L L' : ℕ}
    {B : Set V} {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → V}
    (h : IsBallsOver L B X g) (hL : L ≤ L') : IsBallsOver L' B X g :=
  { h with isPolyhedronWith := h.isPolyhedronWith.mono hL, pieces := h.pieces.mono hL }

/-- A ladder is a ladder for every larger bound. -/
theorem HasCutLadder.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L L' : ℕ} :
    ∀ {e : ℕ} {B : ℕ → Set V} {p : ℕ → V → V} {X : Set (EuclideanSpace ℝ (Fin 3))}
      {g : EuclideanSpace ℝ (Fin 3) → V}, HasCutLadder L e B p X g → L ≤ L' →
      HasCutLadder L' e B p X g
  | 0, _, _, _, _, h, hL => IsBallsOver.mono h hL
  | _ + 1, _, _, _, _, ⟨X₁, g₁, q, h, hrest⟩, hL => ⟨X₁, g₁, q, h.mono hL, hrest.mono hL⟩

/-- **Two ladders from a step.**  `I k s` is what is known of two polyhedra with maps to a target of
dimension `m` at height `k` and size `s`.  If a step leads to balls or to cuts over a common target
at a smaller height, the cost being `c` levels of a tower, there are two ladders over the same
targets with at most `k` cuts and `c * (k + 1)` levels. -/
theorem HasCutLadder.exists_of_step (c : ℕ)
    (I : ℕ → ℕ → ∀ m, Set (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)) →
      (EuclideanSpace ℝ (Fin 3) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin 3) → Fin m → ℝ) → Prop)
    (hstep : ∀ (k s m : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ), m ≤ s → I k s m X X' g g' →
      (∃ B, IsBallsOver (iteratedExp c s) B X g ∧ IsBallsOver (iteratedExp c s) B X' g') ∨
      ∃ j < k, ∃ m' ≤ iteratedExp c s, ∃ (ι : (Fin m → ℝ) → Fin m' → ℝ)
        (B : Set (Fin m' → ℝ)) (p : (Fin m' → ℝ) → Fin m' → ℝ)
        (X₁ X₁' : Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ g₁' : EuclideanSpace ℝ (Fin 3) → Fin m' → ℝ)
        (q q' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        Injective ι ∧ IsCutOver (iteratedExp c s) B p X (ι ∘ g) X₁ g₁ q ∧
        IsCutOver (iteratedExp c s) B p X' (ι ∘ g') X₁' g₁' q' ∧
        I j (iteratedExp c s) m' X₁ X₁' g₁ g₁')
    (k s m : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
    (g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ) (hm : m ≤ s) (hI : I k s m X X' g g') :
    ∃ (e M : ℕ) (ι : (Fin m → ℝ) → Fin M → ℝ) (B : ℕ → Set (Fin M → ℝ))
      (p : ℕ → (Fin M → ℝ) → Fin M → ℝ), e ≤ k ∧ M ≤ iteratedExp (c * (k + 1)) s ∧ Injective ι ∧
      HasCutLadder (iteratedExp (c * (k + 1)) s) e B p X (ι ∘ g) ∧
      HasCutLadder (iteratedExp (c * (k + 1)) s) e B p X' (ι ∘ g') := by
  induction k using Nat.strong_induction_on generalizing s m X X' with
  | _ k ih =>
  have hc : iteratedExp c s ≤ iteratedExp (c * (k + 1)) s :=
    iteratedExp_le_iteratedExp (Nat.le_mul_of_pos_right c (Nat.succ_pos k)) le_rfl
  rcases hstep k s m X X' g g' hm hI with ⟨B, hB, hB'⟩ |
    ⟨j, hj, m', hm', κ, B, p, X₁, X₁', g₁, g₁', q, q', hκ, hcut, hcut', hI₁⟩
  · exact ⟨0, m, id, fun _ => B, fun _ => id, k.zero_le, hm.trans (self_le_iteratedExp _ _),
      injective_id, hB.mono hc, hB'.mono hc⟩
  · obtain ⟨e, M, ι, Bs, ps, he, hM, hι, hlad, hlad'⟩ :=
      ih j hj _ m' X₁ X₁' g₁ g₁' hm' hI₁
    have hle : iteratedExp (c * (j + 1)) (iteratedExp c s) ≤ iteratedExp (c * (k + 1)) s := by
      rw [← iteratedExp_add]
      refine iteratedExp_le_iteratedExp ?_ le_rfl
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left c (by omega)
    refine ⟨e + 1, M, ι ∘ κ, fun i => match i with | 0 => ι '' B | i + 1 => Bs i,
      fun i => match i with | 0 => ι ∘ p ∘ invFun ι | i + 1 => ps i, by omega, hM.trans hle,
      hι.comp hκ, ?_, ?_⟩
    · exact ⟨X₁, ι ∘ g₁, q, (hcut.map hι).mono hc, HasCutLadder.mono hlad hle⟩
    · exact ⟨X₁', ι ∘ g₁', q', (hcut'.map hι).mono hc, HasCutLadder.mono hlad' hle⟩

end LowDimensionalTopology.Tower
