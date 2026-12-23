import Canon.BMW.TangleAlgebra
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.BMW.TangleSurjective
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Kauffman tangle algebra

* The relations between the tangles `G i` and `E i` that fix the conventions: the skein relation
  `G - G⁻¹ = z (E - 1)` and the square of `G` that follows from it, `G E = λ⁻¹ E`, `G⁻¹ E = λ E`, `E E = δ E`, a free loop, a curl on a
  vertical strand, the braid relation and `E₁ E₂ E₁ = E₁`, commutation of distant crossings,
  and the words of `G 0` and `E 0` on three strands.
* A representation: for `λ = 11`, `δ = 10`, `z = 8` in `ℤ/19`, the parameters of the Kauffman
  bracket at `A = 2`, the state sum gives matrices, in which the generators are not scalars, the
  crossing differs from its inverse, and `G E` is not `λ E`.
* On at most one strand and for invertible `δ` every tangle is a scalar, and for these parameters
  the scalars are exactly the algebra.
-/

namespace KauffmanTangleAlgebra

namespace TangleAlgebraSanity

open Diagram

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- The row with `X₋` at the strands `i`, `i + 1`. -/
theorem isSliced_crossNeg (n : ℕ) (i : Fin (n - 1)) :
    IsSliced [place n i .crossNeg] n n := by
  have := i.isLt
  simp [IsSliced, place, Sliced.pad, simpleEnds, Elementary.ends]
  omega

/-- The class of the crossing `X₋` at the strands `i`, `i + 1`. -/
noncomputable def Gneg (i : Fin (n - 1)) : KauffmanTangleAlgebra R lam δ z n :=
  mk lam δ z (StripTangle.mk [place n i .crossNeg] (isSliced_crossNeg n i))

theorem mk_eq {x y : MonoidAlgebra R (StripTangle n)} (h : Rel R lam δ z n x y) :
    RingQuot.mkAlgHom R (Rel R lam δ z n) x = RingQuot.mkAlgHom R (Rel R lam δ z n) y :=
  RingQuot.mkAlgHom_rel R h

theorem tangle_congr {w w' : List (List Elementary)} {h : IsSliced w n n} {h' : IsSliced w' n n}
    (e : w = w') : StripTangle.mk w h = StripTangle.mk w' h' := by
  subst e
  rfl

theorem mk_class {w : List (List Elementary)} (h : IsSliced w n n) :
    RingQuot.mkAlgHom R (Rel R lam δ z n) (diagram R h) = mk lam δ z (StripTangle.mk w h) :=
  rfl

theorem row_id_id (i : Fin (n - 1)) :
    Sliced.pad i.val (n - 2 - i.val) [Elementary.id, Elementary.id] =
      List.replicate n Elementary.id := by
  have := i.isLt
  conv_rhs => rw [show n = i.val + 2 + (n - 2 - i.val) by omega]
  rw [Sliced.pad, List.replicate_add, List.replicate_add]
  rfl

theorem mk_strands (h : IsSliced [List.replicate n Elementary.id] n n) :
    StripTangle.mk [List.replicate n Elementary.id] h = (1 : StripTangle n) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    ⟨[], [], [[]], [], n, 0, Or.inl (by decide), by simp [Sliced.pad], rfl⟩)

/-- The skein relation `G - G⁻¹ = z (E - 1)`. -/
theorem skein (i : Fin (n - 1)) :
    G lam δ z i - Gneg lam δ z i = z • (E lam δ z i - 1) := by
  have hI : IsSliced (inContext [] [] i.val (n - 2 - i.val) [[.id, .id]]) n n := by
    simp [inContext, row_id_id, IsSliced, simpleEnds, Elementary.ends]
  have h := mk_eq lam δ z (n := n) (x := _) (y := _) ⟨[], [], i.val, n - 2 - i.val,
    Or.inl ⟨by simpa [inContext, place] using isSliced_crossPos n i,
      by simpa [inContext, place] using isSliced_crossNeg n i,
      by simpa [inContext, place] using isSliced_min_max n i, hI, rfl, rfl⟩⟩
  simp only [map_sub, map_smul, mk_class] at h
  have h1 : mk lam δ z (StripTangle.mk _ hI) = 1 :=
    (congrArg _ ((tangle_congr (h := hI) (w' := [List.replicate n Elementary.id])
      (h' := by simp [IsSliced, simpleEnds, Elementary.ends])
      (by simp [inContext, row_id_id])).trans (mk_strands _))).trans (map_one _)
  exact h.trans (congrArg (fun x => z • (E lam δ z i - x)) h1)

/-- A crossing followed by the opposite one is the unit. -/
theorem G_mul_Gneg (i : Fin (n - 1)) : G lam δ z i * Gneg lam δ z i = 1 := by
  rw [G, Gneg, ← map_mul, ← map_one (mk lam δ z (n := n))]
  congr 1
  refine Eq.trans (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨[], [], _, _, i.val, n - 2 - i.val,
      Or.inl (show ([[Elementary.crossPos], [.crossNeg]], [[Elementary.id, .id]]) ∈
        Sliced.regularMoves by decide), rfl, rfl⟩) :
    _ = StripTangle.mk [Sliced.pad i.val (n - 2 - i.val) [.id, .id]]
      (by simp [row_id_id, IsSliced, simpleEnds, Elementary.ends])) ?_
  exact (tangle_congr (h' := by simp [IsSliced, simpleEnds, Elementary.ends])
    (congrArg (fun s => [s]) (row_id_id i))).trans (mk_strands _)

theorem isSliced_cross_min_max (i : Fin (n - 1)) (e : Elementary)
    (he : e = .crossPos ∨ e = .crossNeg) :
    IsSliced [place n i e, place n i .min, place n i .max] n n := by
  have := i.isLt
  rcases he with rfl | rfl <;>
    · simp [IsSliced, place, Sliced.pad, simpleEnds, Elementary.ends]
      omega

/-- Untwisting: `G E = λ⁻¹ E`. -/
theorem G_mul_E (i : Fin (n - 1)) :
    G lam δ z i * E lam δ z i = ((lam⁻¹ : Rˣ) : R) • E lam δ z i := by
  have h := mk_eq lam δ z (n := n) (x := _) (y := _)
    ⟨[], [place n i .max], i.val, n - 2 - i.val, Or.inr (Or.inl
      ⟨by simpa [inContext, place] using isSliced_cross_min_max i .crossPos (Or.inl rfl),
        by simpa [inContext, place] using isSliced_min_max n i, rfl, rfl⟩)⟩
  simp only [map_smul, mk_class] at h
  rw [G, E, ← map_mul]
  exact h

/-- Untwisting with the other crossing: `G⁻¹ E = λ E`. -/
theorem Gneg_mul_E (i : Fin (n - 1)) :
    Gneg lam δ z i * E lam δ z i = (lam : R) • E lam δ z i := by
  have h := mk_eq lam δ z (n := n) (x := _) (y := _)
    ⟨[], [place n i .max], i.val, n - 2 - i.val, Or.inr (Or.inr (Or.inl
      ⟨by simpa [inContext, place] using isSliced_cross_min_max i .crossNeg (Or.inr rfl),
        by simpa [inContext, place] using isSliced_min_max n i, rfl, rfl⟩))⟩
  simp only [map_smul, mk_class] at h
  rw [Gneg, E, ← map_mul]
  exact h

/-- The square of a crossing: `G G = 1 + z (λ⁻¹ E - G)`. -/
theorem G_mul_G (i : Fin (n - 1)) :
    G lam δ z i * G lam δ z i =
      1 + z • (((lam⁻¹ : Rˣ) : R) • E lam δ z i - G lam δ z i) := by
  have h := congrArg (fun x => G lam δ z i * x) (skein lam δ z i)
  simp only [mul_sub, G_mul_Gneg, mul_smul_comm, G_mul_E, mul_one] at h
  rw [← h]
  abel

/-- A cup over a cap squares to `δ` times itself. -/
theorem E_mul_E (i : Fin (n - 1)) :
    E lam δ z i * E lam δ z i = δ • E lam δ z i := by
  have h4 : IsSliced [place n i .min, place n i .max, place n i .min, place n i .max] n n :=
    Sliced.isSliced_stack (isSliced_min_max n i) (isSliced_min_max n i)
  have h := mk_eq lam δ z (n := n) (x := _) (y := _)
    ⟨[place n i .min], [place n i .max], i.val, n - 2 - i.val, Or.inr (Or.inr (Or.inr
      ⟨by simpa [inContext, place] using h4,
        by simpa [inContext, place] using isSliced_min_max n i, rfl, rfl⟩))⟩
  simp only [map_smul, mk_class] at h
  rw [E, ← map_mul]
  exact h

/-- A loop without crossings beside any strands is `δ`. -/
theorem loop (l r : ℕ)
    (h : IsSliced [Sliced.pad l r [.max], Sliced.pad l r [.min]] (l + r) (l + r)) :
    mk lam δ z (StripTangle.mk _ h) = δ • (1 : KauffmanTangleAlgebra R lam δ z (l + r)) := by
  have h' := mk_eq lam δ z (n := l + r) (x := _) (y := _)
    ⟨[], [], l, r, Or.inr (Or.inr (Or.inr
      ⟨by simpa [inContext] using h, by exact rfl, rfl, rfl⟩))⟩
  simp only [map_smul, mk_class] at h'
  exact h'.trans (congrArg (δ • ·) (map_one (mk lam δ z (n := l + r))))

/-- A curl on a vertical strand with the crossing `X₊` has writhe one and multiplies by `λ`. -/
theorem curl :
    mk lam δ z (StripTangle.mk (n := 1) [[.id, .max], [.crossPos, .id], [.id, .min]] (by decide)) =
      (lam : R) • (1 : KauffmanTangleAlgebra R lam δ z 1) := by
  have h₁ : StripTangle.mk (n := 1) [[.id, .max], [.crossPos, .id], [.id, .min]] (by decide) =
      StripTangle.mk [[.max, .id], [.id, .crossNeg], [.id, .min]] (by decide) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨[], [[.id, .min]], _, _, 0, 0,
      Or.inl (show ([[Elementary.id, .max], [.crossPos, .id]],
        [[Elementary.max, .id], [.id, .crossNeg]]) ∈ Sliced.regularMoves by decide),
      by decide, by decide⟩)
  have h₂ : StripTangle.mk (n := 1) [[.max, .id], [.id, .min]] (by decide) = 1 := by
    refine Eq.trans (Quotient.sound (Relation.EqvGen.rel _ _ ⟨[], [], _, _, 0, 0,
      Or.inl (show ([[Elementary.max, .id], [.id, .min]], [[Elementary.id]]) ∈
        Sliced.regularMoves by decide), by decide, rfl⟩) :
      _ = StripTangle.mk [[Elementary.id]] (by decide)) ?_
    exact mk_strands (n := 1) (by decide)
  have h := mk_eq lam δ z (n := 1) (x := _) (y := _)
    ⟨[[.max, .id]], [], 1, 0, Or.inr (Or.inr (Or.inl
      ⟨by decide, by decide, rfl, rfl⟩))⟩
  simp only [map_smul, mk_class] at h
  rw [h₁]
  exact h.trans (congrArg ((lam : R) • ·) (by rw [← map_one (mk lam δ z (n := 1)), ← h₂]; rfl))

/-- The braid relation on three strands. -/
theorem braid :
    G lam δ z (⟨0, by omega⟩ : Fin (3 - 1)) * G lam δ z ⟨1, by omega⟩ * G lam δ z ⟨0, by omega⟩ =
      G lam δ z (⟨1, by omega⟩ : Fin (3 - 1)) * G lam δ z ⟨0, by omega⟩ *
        G lam δ z ⟨1, by omega⟩ := by
  simp only [G, ← map_mul]
  exact congrArg _ (Quotient.sound (Relation.EqvGen.rel _ _ ⟨[], [], _, _, 0, 0,
    Or.inl (show ([[Elementary.crossPos, .id], [.id, .crossPos], [.crossPos, .id]],
      [[Elementary.id, .crossPos], [.crossPos, .id], [.id, .crossPos]]) ∈
        Sliced.regularMoves by decide), rfl, rfl⟩))

/-- Strands are counted from the left: `G 0` on three strands crosses the first two. -/
theorem G_zero_three :
    G lam δ z (⟨0, by omega⟩ : Fin (3 - 1)) =
      mk lam δ z (StripTangle.mk [[.crossPos, .id]] (by decide)) :=
  rfl

/-- Strands are counted from the left: `E 0` on three strands turns back the first two. -/
theorem E_zero_three :
    E lam δ z (⟨0, by omega⟩ : Fin (3 - 1)) =
      mk lam δ z (StripTangle.mk [[.min, .id], [.max, .id]] (by decide)) :=
  rfl

/-- Crossings of disjoint pairs of strands commute, their heights being exchanged. -/
theorem G_comm_distant :
    G lam δ z (⟨0, by omega⟩ : Fin (4 - 1)) * G lam δ z ⟨2, by omega⟩ =
      G lam δ z (⟨2, by omega⟩ : Fin (4 - 1)) * G lam δ z ⟨0, by omega⟩ := by
  simp only [G, ← map_mul]
  refine congrArg _ (Quotient.sound (Relation.EqvGen.trans _
    ⟨[[Elementary.crossPos, .crossPos]], (by decide : IsSliced _ 4 4)⟩ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)) (Relation.EqvGen.rel _ _ ?_)))
  · exact ⟨[], [], _, _, 0, 0, Or.inr ⟨[.crossPos], [.crossPos], rfl, Or.inl rfl⟩, rfl, rfl⟩
  · exact ⟨[], [], _, _, 0, 0, Or.inr ⟨[.crossPos], [.crossPos], rfl, Or.inr rfl⟩, rfl, rfl⟩

/-- On three strands `E₁ E₂ E₁ = E₁`: both zigzags are pulled straight. -/
theorem E_mul_E_mul_E :
    E lam δ z (⟨0, by omega⟩ : Fin (3 - 1)) * E lam δ z ⟨1, by omega⟩ * E lam δ z ⟨0, by omega⟩ =
      E lam δ z (⟨0, by omega⟩ : Fin (3 - 1)) := by
  simp only [E, ← map_mul]
  refine congrArg _ (Quotient.sound (Relation.EqvGen.trans _
    ⟨[[Elementary.min, .id], [.id], [.id, .max], [.min, .id], [.max, .id]],
      (by decide : IsSliced _ 3 3)⟩ _ (Relation.EqvGen.rel _ _ ?_)
    (Relation.EqvGen.trans _
      ⟨[[Elementary.min, .id], [.id, .max], [.min, .id], [.max, .id]],
        (by decide : IsSliced _ 3 3)⟩ _ (Relation.EqvGen.rel _ _ ?_)
      (Relation.EqvGen.trans _
        ⟨[[Elementary.min, .id], [.id], [.max, .id]], (by decide : IsSliced _ 3 3)⟩ _
        (Relation.EqvGen.rel _ _ ?_) (Relation.EqvGen.rel _ _ ?_)))))
  · exact ⟨[[.min, .id]], [[.id, .max], [.min, .id], [.max, .id]], _, _, 0, 0,
      Or.inl (show ([[Elementary.max, .id], [.id, .min]], [[Elementary.id]]) ∈
        Sliced.regularMoves by decide), rfl, rfl⟩
  · exact ⟨[[.min, .id]], [[.id, .max], [.min, .id], [.max, .id]], _, _, 1, 0,
      Or.inl (show ([[]], []) ∈ Sliced.regularMoves by decide), rfl, rfl⟩
  · exact ⟨[[.min, .id]], [[.max, .id]], _, _, 0, 0,
      Or.inl (show ([[Elementary.id, .max], [.min, .id]], [[Elementary.id]]) ∈
        Sliced.regularMoves by decide), rfl, rfl⟩
  · exact ⟨[[.min, .id]], [[.max, .id]], _, _, 1, 0,
      Or.inl (show ([[]], []) ∈ Sliced.regularMoves by decide), rfl, rfl⟩

/-! ### The state sum of the Kauffman bracket -/

open TangleEval

/-- The unit `11` of `ℤ/19`. -/
def lam₀ : Kˣ := ⟨11, 7, by decide, by decide⟩

/-- The parameters satisfy the relation of the source. -/
theorem param_relation : ((lam₀⁻¹ : Kˣ) : K) - lam₀ = 8 * (10 - 1) := by
  decide

theorem states_skein : ∀ x ∈ states 2, ∀ y ∈ states 2,
    wordW [[.crossPos]] x y - wordW [[.crossNeg]] x y =
      8 * (wordW [[.min], [.max]] x y - wordW [[.id, .id]] x y) := by
  decide +kernel

theorem states_curl : ∀ x ∈ states 2, ∀ y ∈ states 0,
    wordW [[.crossPos], [.min]] x y = 7 * wordW [[.min]] x y ∧
      wordW [[.crossNeg], [.min]] x y = 11 * wordW [[.min]] x y := by
  decide +kernel

theorem states_loop : ∀ x ∈ states 0, ∀ y ∈ states 0,
    wordW [[.max], [.min]] x y = 10 * wordW [] x y := by
  decide +kernel

/-- The linear extension of the state sum to the monoid algebra. -/
noncomputable def evalAlg (n : ℕ) :
    MonoidAlgebra K (StripTangle n) →ₐ[K] Matrix (Fin n → Bool) (Fin n → Bool) K :=
  MonoidAlgebra.lift K _ (StripTangle n) (toMatrix n)

theorem evalAlg_diagram {w : List (List Elementary)} (h : IsSliced w n n) :
    evalAlg n (diagram K h) = wordMatrix n w := by
  simp [evalAlg, diagram, toMatrix_mk]

/-- The state sum respects the relations for `λ = 11`, `δ = 10`, `z = 8`. -/
theorem evalAlg_rel {x y : MonoidAlgebra K (StripTangle n)} (h : Rel K lam₀ 10 8 n x y) :
    evalAlg n x = evalAlg n y := by
  obtain ⟨u, v, l, r, h⟩ := h
  rcases h with ⟨hp, hm, hE, hI, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ |
    ⟨ho, hv, rfl, rfl⟩ <;>
    simp only [map_sub, map_smul, evalAlg_diagram] <;> funext p q <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, wordMatrix, inContext]
  · obtain ⟨hu, -⟩ := isSliced_split (L := [[.crossPos]]) (k := 2) (h := 2) (by simp) (by decide) hp
    simp only [wordW_context (k := 2) (h := 2) (L := [[.crossPos]]) hu (by decide)
        List.length_ofFn, wordW_context (k := 2) (h := 2) (L := [[.crossNeg]]) hu (by decide)
        List.length_ofFn, wordW_context (k := 2) (h := 2) (L := [[.min], [.max]]) hu (by decide)
        List.length_ofFn, wordW_context (k := 2) (h := 2) (L := [[.id, .id]]) hu (by decide)
        List.length_ofFn, ← sumStates_sub, ← sumStates_mul_left]
    exact sumStates_congr fun a _ => sumStates_congr fun m hm => sumStates_congr fun b _ =>
      sumStates_congr fun m' hm' => by
        linear_combination (wordW u (List.ofFn p) (a ++ m ++ b) *
          wordW v (a ++ m' ++ b) (List.ofFn q)) * states_skein m (mem_states hm) m' (mem_states hm')
  · obtain ⟨hu, -⟩ := isSliced_split (L := [[.crossPos], [.min]]) (k := 0) (h := 2) (by simp)
      (by decide) hk
    simp only [wordW_context (k := 0) (h := 2) (L := [[.crossPos], [.min]]) hu (by decide)
        List.length_ofFn, wordW_context (k := 0) (h := 2) (L := [[.min]]) hu (by decide)
        List.length_ofFn, ← sumStates_mul_left]
    exact sumStates_congr fun a _ => sumStates_congr fun m hm => sumStates_congr fun b _ =>
      sumStates_congr fun m' hm' => by
        rw [(states_curl m (mem_states hm) m' (mem_states hm')).1,
          show ((lam₀⁻¹ : Kˣ) : K) = 7 from rfl]
        ring
  · obtain ⟨hu, -⟩ := isSliced_split (L := [[.crossNeg], [.min]]) (k := 0) (h := 2) (by simp)
      (by decide) hk
    simp only [wordW_context (k := 0) (h := 2) (L := [[.crossNeg], [.min]]) hu (by decide)
        List.length_ofFn, wordW_context (k := 0) (h := 2) (L := [[.min]]) hu (by decide)
        List.length_ofFn, ← sumStates_mul_left]
    exact sumStates_congr fun a _ => sumStates_congr fun m hm => sumStates_congr fun b _ =>
      sumStates_congr fun m' hm' => by
        rw [(states_curl m (mem_states hm) m' (mem_states hm')).2,
          show ((lam₀ : Kˣ) : K) = 11 from rfl]
        ring
  · obtain ⟨hu, -⟩ := isSliced_split (L := [[.max], [.min]]) (k := 0) (h := 0) (by simp)
      (by decide) ho
    simp only [wordW_context (k := 0) (h := 0) (L := [[.max], [.min]]) hu (by decide)
        List.length_ofFn, wordW_context (k := 0) (h := 0) (L := []) hu (by decide)
        List.length_ofFn, ← sumStates_mul_left]
    exact sumStates_congr fun a _ => sumStates_congr fun m hm => sumStates_congr fun b _ =>
      sumStates_congr fun m' hm' => by
        rw [states_loop m (mem_states hm) m' (mem_states hm')]
        ring

/-- The representation by state sums. -/
noncomputable def evalHom (n : ℕ) :
    KauffmanTangleAlgebra K lam₀ 10 8 n →ₐ[K] Matrix (Fin n → Bool) (Fin n → Bool) K :=
  RingQuot.liftAlgHom K ⟨evalAlg n, fun _ _ h => evalAlg_rel h⟩

theorem evalHom_mk {w : List (List Elementary)} (h : IsSliced w n n) :
    evalHom n (mk lam₀ 10 8 (StripTangle.mk w h)) = wordMatrix n w :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (evalAlg_diagram h)

/-- On two strands: the crossing is neither its inverse nor the unit, the cup over a cap is not
zero, and `G E` is not `λ E`. -/
theorem two_strands_nondegenerate (i : Fin (2 - 1)) :
    G lam₀ (10 : K) 8 i ≠ Gneg lam₀ 10 8 i ∧ G lam₀ (10 : K) 8 i ≠ 1 ∧
      E lam₀ (10 : K) 8 i ≠ 0 ∧
      G lam₀ (10 : K) 8 i * E lam₀ 10 8 i ≠ (11 : K) • E lam₀ 10 8 i := by
  obtain rfl : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have h1 := congrArg (fun M => evalHom 2 M ![false, true] ![false, true]) h
  · simp only [G, Gneg, evalHom_mk] at h1
    revert h1; decide +kernel
  · simp only [G, evalHom_mk, map_one] at h1
    revert h1; decide +kernel
  · simp only [E, evalHom_mk, map_zero] at h1
    revert h1; decide +kernel
  · rw [G_mul_E] at h1
    simp only [E, map_smul, evalHom_mk, Matrix.smul_apply, smul_eq_mul] at h1
    revert h1; decide +kernel

/-- On three strands the two crossings differ. -/
theorem three_strands_G_ne :
    G lam₀ (10 : K) 8 (⟨0, by omega⟩ : Fin (3 - 1)) ≠ G lam₀ 10 8 ⟨1, by omega⟩ := by
  intro h
  have h1 := congrArg (fun M => evalHom 3 M ![false, true, true] ![false, true, true]) h
  simp only [G, evalHom_mk] at h1
  revert h1; decide +kernel

/-- On three strands the two cups over caps differ. -/
theorem three_strands_E_ne :
    E lam₀ (10 : K) 8 (⟨0, by omega⟩ : Fin (3 - 1)) ≠ E lam₀ 10 8 ⟨1, by omega⟩ := by
  intro h
  have h1 := congrArg (fun M => evalHom 3 M ![false, true, false] ![false, true, false]) h
  simp only [E, evalHom_mk] at h1
  revert h1; decide +kernel

/-- For invertible `δ` every element on at most one strand is a scalar: regular isotopy and the
three relations undo every diagram. -/
theorem exists_scalar_of_le_one {R : Type*} [CommRing R] (lam : Rˣ) {δ : R} (hδ : IsUnit δ) (z : R)
    {n : ℕ} (hn : n ≤ 1) (x : KauffmanTangleAlgebra R lam δ z n) :
    ∃ r : R, x = algebraMap R _ r := by
  obtain ⟨w, rfl⟩ := BWMAlgebra.toTangle_surjective lam δ z n hδ x
  obtain ⟨v, rfl⟩ : ∃ v, BWMAlgebra.mk lam δ z v = w := RingQuot.mkAlgHom_surjective R _ w
  have : IsEmpty (BWMAlgebra.Letter n) := by
    have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
    infer_instance
  induction v using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, ((BWMAlgebra.toTangle lam δ z n).comp
      (BWMAlgebra.mk lam δ z)).commutes r⟩
  | grade1 l => exact isEmptyElim l
  | mul a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨r * t, by rw [map_mul, map_mul, hr, ht, map_mul]⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨r + t, by rw [map_add, map_add, hr, ht, map_add]⟩

/-- On no strand and on one strand the algebra is the ring of scalars. -/
theorem bijective_algebraMap_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap K (KauffmanTangleAlgebra K lam₀ 10 8 n)) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have := congrArg (evalHom n) h
    rw [AlgHom.commutes, AlgHom.commutes] at this
    exact Matrix.scalar_inj.1 this
  · obtain ⟨r, hr⟩ := exists_scalar_of_le_one lam₀ (IsUnit.of_mul_eq_one 2 (by decide : (10 : K) * 2 = 1)) 8 hn x
    exact ⟨r, hr.symm⟩

end TangleAlgebraSanity

end KauffmanTangleAlgebra
