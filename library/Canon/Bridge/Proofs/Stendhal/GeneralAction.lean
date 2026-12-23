import Canon.Bridge.Proofs.Stendhal.GeneralCommutes
import Canon.Bridge.Proofs.Stendhal.GeneralStrand
import Canon.Bridge.Proofs.Stendhal.GeneralWeights
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.BlockModules

/-!
# The action of all colours on the modules over all contents

For an arbitrary set `I` of colours and an arbitrary group `X` of weights, restriction and
coinduction along added strands, dots and crossings form an action of all the colours on the
modules over the product of the algebras `T^lam(ν)`. On the modules of a weight it satisfies all
the conditions of a representation of the 2-Kac–Moody algebra, each of which involves finitely many
colours and is read in the tower of those.

## Main definitions

* `Canon.Stendhal.Components.action`: the action.

## Main statements

* `Canon.Stendhal.Components.inWeight_G`: the functors move the weights by the roots.
* `Canon.Stendhal.Components.action_exists_inverse` and the theorems before it: the conditions.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open SignedIndex TwoKacMoody

universe u v w

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}

variable (P : KLRParameters D k) (lam : Fin ℓ → I → ℕ)

/-- The colours of a finite set, as a family. -/
abbrev setTower (S : Finset I) :=
  colourTower P lam (Function.Embedding.subtype (· ∈ S))

/-- The functor of a signed colour. -/
def actionFunctor : SignedIndex I →
    ModuleCat.{max u v} (Components P lam) ⥤ ModuleCat.{max u v} (Components P lam)
  | .pos i => Strand.res (shift P lam i)
  | .neg i => Strand.coind (shift P lam i)

/-- The crossing of two added strands keeps both. -/
lemma shift_shift_one_mul_cross (i j : I) :
    shift P lam i (shift P lam j 1) * cross P lam i j = cross P lam i j := by
  rw [shift_one_eq_tail, shift_tail, cross]
  exact tail_mul_lastCross_pair i j ⟨[], rfl⟩

/-- The dot on an added strand keeps it. -/
lemma shift_one_mul_dot_eq (i : I) : shift P lam i 1 * dot P lam i = dot P lam i := by
  rw [shift_one_eq_tail, dot, ← mul_assoc, ← (commute_lastDot_tail 1 [i]).eq, mul_assoc,
    tail_mul_self]

/-- Restriction and coinduction along added strands, for all colours. -/
def action : Action k (ModuleCat.{max u v} (Components P lam)) I where
  G := actionFunctor P lam
  additive s := by cases s <;> simp only [actionFunctor] <;> infer_instance
  linear s := by cases s <;> simp only [actionFunctor] <;> infer_instance
  dot i := Strand.endo (dot P lam i) (shift_one_mul_dot_eq P lam i) (dot_comm i)
  cross i j := Strand.swap (cross P lam i j) (shift_shift_one_mul_cross P lam i j) (cross_comm i j)
  unit i := Strand.unit (shift P lam i)
  counit i := Strand.counit (shift P lam i)

variable {P lam}

/-- A family of colours acts as its tower. -/
theorem comap_action {J : Type u} [Fintype J] (f : J ↪ I) :
    (action P lam).comap f = (colourTower P lam f).action := rfl

/-- A family of colours gives a representation. -/
theorem isRepresentation_comap_action {J : Type u} [Fintype J] (f : J ↪ I) :
    ((action P lam).comap f).IsRepresentation (coordDatum D f).toGeneralized (P.comap f).Q
      (colourTower P lam f).HasWeight :=
  (comap_action (P := P) (lam := lam) f).symm ▸
    isRepresentation_colourTower (P := P) (lam := lam) (f := f)

/-- The family of no colours; its blocks are those of all the towers. -/
abbrev blockTower := setTower P lam ∅

variable {X : Type w} [AddCommGroup X] {R : RootDatum D X} {Λ : X}
  {M : ModuleCat.{max u v} (Components P lam)} {x : X}

/-- The functor of a signed colour keeps zero modules. -/
lemma subsingleton_G (s : SignedIndex I) [Subsingleton M] :
    Subsingleton (((action P lam).G s).obj M : ModuleCat.{max u v} (Components P lam)) := by
  cases s with
  | pos i => exact ⟨fun a b => Subtype.ext (Subsingleton.elim (α := M) _ _)⟩
  | neg i =>
    exact ⟨fun a b => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim (α := M) _ _)⟩

/-- Restriction moves a block up. -/
lemma inBlock_pos (i : I) {y : I →₀ ℤ} (h : (blockTower (P := P) (lam := lam)).InBlock M y) :
    (blockTower (P := P) (lam := lam)).InBlock (((action P lam).G (pos i)).obj M)
      (y + Finsupp.single i 1) := fun m => by
  let T := setTower P lam {i}
  let u : ↥({i} : Finset I) := ⟨i, Finset.mem_singleton_self i⟩
  refine Subtype.ext ?_
  show T.shift u (T.block (T.up u y)) •
    (m : T.resSubgroup u M).1 = _
  rw [T.shift_block, mul_smul]
  exact (congrArg (T.shift u 1 • ·) (h _)).trans (m : T.resSubgroup u M).2

/-- Coinduction moves a block down. -/
lemma inBlock_neg (i : I) {y : I →₀ ℤ} (h : (blockTower (P := P) (lam := lam)).InBlock M y) :
    (blockTower (P := P) (lam := lam)).InBlock (((action P lam).G (neg i)).obj M)
      (y - Finsupp.single i 1) := fun φ => by
  let T := setTower P lam {i}
  let u : ↥({i} : Finset I) := ⟨i, Finset.mem_singleton_self i⟩
  let φ' : T.coindSubgroup u M := φ
  have hy : (y - Finsupp.single i 1 : I →₀ ℤ) = (T.up u).symm y := by
    rw [Equiv.eq_symm_apply]
    exact sub_add_cancel y _
  refine Subtype.ext (LinearMap.ext fun b => ?_)
  show φ'.1 (b * T.block (y - Finsupp.single i 1)) = φ'.1 b
  rw [hy, ← T.block_comm, ← φ'.2.1, ← mul_assoc,
    ← show T.shift u 1 * T.block ((T.up u).symm y) =
      T.e u * _ from rfl,
    ← T.shift_block, Equiv.apply_symm_apply, φ'.2.2]
  exact h _

/-- The functors of colours move the weights by the roots. -/
theorem inWeight_G (s : SignedIndex I) (hM : InWeight P lam R.root Λ M x) :
    InWeight P lam R.root Λ (((action P lam).G s).obj M) (x + R.signedRoot s) := by
  rcases hM with h | ⟨y, rfl, h⟩
  · exact Or.inl (subsingleton_G s)
  · cases s with
    | pos i =>
      exact Or.inr ⟨y + Finsupp.single i 1, blockWeight_add_single R Λ y i, inBlock_pos i h⟩
    | neg i =>
      refine Or.inr ⟨y - Finsupp.single i 1, ?_, inBlock_neg i h⟩
      show blockWeight R Λ (y - Finsupp.single i 1) = blockWeight R Λ y + R.signedRoot (.neg i)
      have := blockWeight_add_single R Λ (y - Finsupp.single i 1) i
      rw [sub_add_cancel] at this
      rw [this]
      exact (add_neg_cancel_right _ _).symm

/-- A module of a weight lies in a block of every tower, or is zero. -/
lemma hasWeight_setTower (S : Finset I) (hM : InWeight P lam R.root Λ M x) :
    ∃ y, (setTower P lam S).HasWeight M y := by
  rcases hM with h | ⟨y, -, h⟩
  · exact ⟨_, 0, rfl, fun m => Subsingleton.elim _ _⟩
  · exact ⟨_, y, rfl, h⟩

variable (hM : InWeight P lam R.root Λ M x)
include hM

/-- The zigzag that starts with a restriction. -/
theorem action_zigzag_pos (i : I) :
    ((action P lam).G (pos i)).map ((action P lam).unitApp i M) ≫
      (action P lam).counitApp i (((action P lam).G (pos i)).obj M) = 𝟙 _ := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i} hM
  have key := Action.zigzag_pos_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i} : Finset I)))) hy ⟨i, Finset.mem_singleton_self i⟩
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- The zigzag that starts with a coinduction. -/
theorem action_zigzag_neg (i : I) :
    (action P lam).unitApp i (((action P lam).G (neg i)).obj M) ≫
      ((action P lam).G (neg i)).map ((action P lam).counitApp i M) = 𝟙 _ := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i} hM
  have key := Action.zigzag_neg_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i} : Finset I)))) hy ⟨i, Finset.mem_singleton_self i⟩
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- The nil-Hecke relation with the dot on the left. -/
theorem action_nilHecke_left (i : I) :
    ((action P lam).dot i).app (((action P lam).G (pos i)).obj M) ≫
        (action P lam).crossApp i i M -
      (action P lam).crossApp i i M ≫
        ((action P lam).G (pos i)).map (((action P lam).dot i).app M) = 𝟙 _ := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i} hM
  have key := Action.nilHecke_left_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i} : Finset I)))) hy ⟨i, Finset.mem_singleton_self i⟩
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- The nil-Hecke relation with the dot on the right. -/
theorem action_nilHecke_right (i : I) :
    (action P lam).crossApp i i M ≫
        ((action P lam).dot i).app (((action P lam).G (pos i)).obj M) -
      ((action P lam).G (pos i)).map (((action P lam).dot i).app M) ≫
        (action P lam).crossApp i i M = 𝟙 _ := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i} hM
  have key := Action.nilHecke_right_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i} : Finset I)))) hy ⟨i, Finset.mem_singleton_self i⟩
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- A dot on the left slides through a crossing of two colours. -/
theorem action_dotSlide_left {i j : I} (hij : i ≠ j) :
    ((action P lam).dot i).app (((action P lam).G (pos j)).obj M) ≫
        (action P lam).crossApp i j M =
      (action P lam).crossApp i j M ≫
        ((action P lam).G (pos j)).map (((action P lam).dot i).app M) := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i, j} hM
  have key := Action.dotSlide_left_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i, j} : Finset I)))) hy
        (u := ⟨i, by simp⟩) (v := ⟨j, by simp⟩)
    fun e => hij (congrArg Subtype.val e)
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- A dot on the right slides through a crossing of two colours. -/
theorem action_dotSlide_right {i j : I} (hij : i ≠ j) :
    ((action P lam).G (pos i)).map (((action P lam).dot j).app M) ≫
        (action P lam).crossApp i j M =
      (action P lam).crossApp i j M ≫
        ((action P lam).dot j).app (((action P lam).G (pos i)).obj M) := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i, j} hM
  have key := Action.dotSlide_right_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i, j} : Finset I)))) hy
        (u := ⟨i, by simp⟩) (v := ⟨j, by simp⟩)
    fun e => hij (congrArg Subtype.val e)
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- Two crossings in a row are the parameters. -/
theorem action_cross_square (i j : I) :
    (action P lam).crossApp i j M ≫ (action P lam).crossApp j i M =
      (action P lam).evalTwo (P.Q i j) i j M := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i, j} hM
  have key := Action.cross_square_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i, j} : Finset I)))) hy ⟨i, by simp⟩ ⟨j, by simp⟩
  simp only [Function.Embedding.subtype_apply, KLRParameters.comap] at key
  exact key

/-- The braid relation. -/
theorem action_braid (i j l : I) (hijl : i = l → i = j) :
    (action P lam).crossApp i j (((action P lam).G (pos l)).obj M) ≫
        ((action P lam).G (pos j)).map ((action P lam).crossApp i l M) ≫
          (action P lam).crossApp j l (((action P lam).G (pos i)).obj M) =
      ((action P lam).G (pos i)).map ((action P lam).crossApp j l M) ≫
        (action P lam).crossApp i l (((action P lam).G (pos j)).obj M) ≫
          ((action P lam).G (pos l)).map ((action P lam).crossApp i j M) := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i, j, l} hM
  have key := Action.braid_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i, j, l} : Finset I)))) hy ⟨i, by simp⟩
        ⟨j, by simp⟩ ⟨l, by simp⟩
    fun e => Subtype.ext (hijl (congrArg Subtype.val e))
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- The braid relation with a difference quotient. -/
theorem action_braid_difference {i j : I} (hij : i ≠ j) :
    (action P lam).crossApp i j (((action P lam).G (pos i)).obj M) ≫
        ((action P lam).G (pos j)).map ((action P lam).crossApp i i M) ≫
          (action P lam).crossApp j i (((action P lam).G (pos i)).obj M) -
      ((action P lam).G (pos i)).map ((action P lam).crossApp j i M) ≫
        (action P lam).crossApp i i (((action P lam).G (pos j)).obj M) ≫
          ((action P lam).G (pos i)).map ((action P lam).crossApp i j M) =
      (action P lam).evalDiff (P.Q i j) i j M := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i, j} hM
  have key := Action.braid_difference_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i, j} : Finset I)))) hy
        (u := ⟨i, by simp⟩) (v := ⟨j, by simp⟩)
    fun e => hij (congrArg Subtype.val e)
  simp only [Function.Embedding.subtype_apply, KLRParameters.comap] at key
  exact key

/-- Two colours pass each other invertibly. -/
theorem action_isIso_sigma {i j : I} (hij : i ≠ j) : IsIso ((action P lam).sigma i j M) := by
  obtain ⟨y, hy⟩ := hasWeight_setTower {i, j} hM
  have key := Action.isIso_sigma_of_comap (isRepresentation_comap_action
    (Function.Embedding.subtype (· ∈ ({i, j} : Finset I)))) hy
        (u := ⟨i, by simp⟩) (v := ⟨j, by simp⟩)
    fun e => hij (congrArg Subtype.val e)
  simp only [Function.Embedding.subtype_apply] at key
  exact key

/-- One colour passes itself up to as many dotted copies as the coroot says at the weight. -/
theorem action_exists_inverse (i : I) (hΛ : R.coroot i Λ = ∑ m, (lam m i : ℤ)) :
    ∃ e : (action P lam).Entries i M, Action.IsInverse (R.coroot i x) e := by
  rcases hM with h | ⟨y, rfl, h⟩
  · have := fun s => subsingleton_G (M := M) s
    have := fun s t => @subsingleton_G _ _ _ _ _ _ _ (((action P lam).G t).obj M) s (this t)
    refine ⟨⟨0, fun _ => 0, fun _ => 0⟩, ?_⟩
    constructor <;> intros <;>
      first
        | rfl
        | exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  · rw [← show (coordWeight D lam (Function.Embedding.subtype (· ∈ ({i} : Finset I))) y).1
        ⟨i, Finset.mem_singleton_self i⟩ = R.coroot i (generalWeight R.root Λ y) by
      simp [coordWeight, generalWeight, Finsupp.sum, map_sum, hΛ, R.coroot_root]]
    exact Action.exists_isInverse_of_comap _ _
      ((isRepresentation_comap_action (P := P) (lam := lam)
        (Function.Embedding.subtype (· ∈ ({i} : Finset I)))).exists_inverse
        (⟨i, Finset.mem_singleton_self i⟩ : ↥({i} : Finset I))
        (⟨y, rfl, h⟩ : (setTower P lam {i}).HasWeight M
          (coordWeight D lam (Function.Embedding.subtype (· ∈ ({i} : Finset I))) y)))

end Canon.Stendhal.Components

end
