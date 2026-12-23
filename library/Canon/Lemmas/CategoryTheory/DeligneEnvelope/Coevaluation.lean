/-
The coevaluation of the generating object of a Deligne category is determined by the evaluation.
-/
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Assoc
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The coevaluation is the basis vector of the cup

In a linear monoidal category with an object `V` dual to itself and bases `b n m` of the
morphisms `V^{⊗n} ⟶ V^{⊗m}`, indexed by the partition diagrams, that satisfy the multiplication
table of parameter `t`, the rules for tensoring with `V` on either side, and for which the
evaluation is the basis vector of the cap, the coevaluation is the basis vector of the cup.

## Main results

* `CategoryTheory.ExactPairing.coevaluation_unique`: a morphism that satisfies one zigzag
  identity with the evaluation of an exact pairing is its coevaluation.
* `CategoryTheory.PartitionDiagram.top_whiskerRight_comp_top_whiskerLeft`,
  `CategoryTheory.PartitionDiagram.top_whiskerRight_loops_top_whiskerLeft`: the stack of a cup
  beside a strand and a strand beside a cap is one strand, with no closed component.
* `CategoryTheory.coevaluation_eq_basis_top`: the coevaluation is the basis vector of the cup.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

/-- A coevaluation is determined by its evaluation: a morphism `η'` that satisfies the zigzag
identity `η' ▷ X ≫ α ≫ X ◁ ε = λ ≫ ρ⁻¹` with the evaluation `ε` of an exact pairing of `X`
and `Y` is the coevaluation of the pairing. -/
theorem ExactPairing.coevaluation_unique {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {X Y : D} [ExactPairing X Y] (η' : 𝟙_ D ⟶ X ⊗ Y)
    (h : η' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y = (λ_ X).hom ≫ (ρ_ X).inv) :
    η' = η_ X Y := by
  apply (tensorRightHomEquiv (𝟙_ D) X Y X).symm.injective
  change η' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom =
    η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom
  have e := congrArg (· ≫ (ρ_ X).hom)
    (h.trans (ExactPairing.evaluation_coevaluation X Y).symm)
  simpa only [Category.assoc] using e

namespace PartitionDiagram

/-- In the stack of a cup beside a strand, `[1] → [3]`, and a strand beside a cap, `[3] → [1]`,
every point is in the block of the lower point. -/
theorem stack_top_whiskerRight_top_whiskerLeft (x : Fin 1 ⊕ Fin 3 ⊕ Fin 1) :
    ((⊤ : PartitionDiagram 0 2).whiskerRight.stack (⊤ : PartitionDiagram 2 0).whiskerLeft)
      (Sum.inl 0) x := by
  set p := (⊤ : PartitionDiagram 0 2).whiskerRight
  set q := (⊤ : PartitionDiagram 2 0).whiskerLeft
  have hp₁ : p (Sum.inl 0) (Sum.inr 2) := Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)
  have hp₂ : p (Sum.inr 0) (Sum.inr 1) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inr 0, Sum.inr 1, rfl, rfl, trivial⟩)
  have hq₁ : q (Sum.inl 0) (Sum.inr 0) := Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)
  have hq₂ : q (Sum.inl 1) (Sum.inl 2) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inl 0, Sum.inl 1, rfl, rfl, trivial⟩)
  have h₁ : (p.stack q) (Sum.inl 0) (Sum.inr (Sum.inl 2)) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inl 0, Sum.inr 2, rfl, rfl, hp₁⟩)
  have h₂ : (p.stack q) (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inr 0, Sum.inr 1, rfl, rfl, hp₂⟩)
  have h₃ : (p.stack q) (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inl 0, Sum.inr 0, rfl, rfl, hq₁⟩)
  have h₄ : (p.stack q) (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inl 2)) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inl 1, Sum.inl 2, rfl, rfl, hq₂⟩)
  have h₅ : (p.stack q) (Sum.inl 0) (Sum.inr (Sum.inl 1)) :=
    Setoid.trans' _ h₁ (Setoid.symm' _ h₄)
  have h₆ : (p.stack q) (Sum.inl 0) (Sum.inr (Sum.inl 0)) :=
    Setoid.trans' _ h₅ (Setoid.symm' _ h₂)
  rcases x with i | i | i
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Setoid.refl' _ _
  · fin_cases i
    · exact h₆
    · exact h₅
    · exact h₁
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Setoid.trans' _ h₆ h₃

/-- The composite of a cup beside a strand, `[1] → [3]`, with a strand beside a cap,
`[3] → [1]`, is the identity diagram `[1] → [1]`. -/
theorem top_whiskerRight_comp_top_whiskerLeft :
    (⊤ : PartitionDiagram 0 2).whiskerRight.comp (⊤ : PartitionDiagram 2 0).whiskerLeft =
      identity 1 := by
  ext a b
  rw [comp_iff]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · change Sum.elim id id a = Sum.elim id id b
    exact Subsingleton.elim (α := Fin 1) _ _
  · exact Setoid.trans' _ (Setoid.symm' _ (stack_top_whiskerRight_top_whiskerLeft _))
      (stack_top_whiskerRight_top_whiskerLeft _)

/-- The stack of a cup beside a strand, `[1] → [3]`, and a strand beside a cap, `[3] → [1]`,
has no closed component. -/
theorem top_whiskerRight_loops_top_whiskerLeft :
    (⊤ : PartitionDiagram 0 2).whiskerRight.loops (⊤ : PartitionDiagram 2 0).whiskerLeft = 0 := by
  have : IsEmpty {c : _root_.Quotient
      ((⊤ : PartitionDiagram 0 2).whiskerRight.stack (⊤ : PartitionDiagram 2 0).whiskerLeft) //
      ∀ x, _root_.Quotient.mk _ x = c → ∃ b, x = Sum.inr (Sum.inl b)} := by
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    induction c using _root_.Quotient.inductionOn with | h x => ?_
    obtain ⟨b', hb'⟩ := hc (Sum.inl 0) (_root_.Quotient.sound
      (stack_top_whiskerRight_top_whiskerLeft x))
    cases hb'
  exact Nat.card_of_isEmpty

end PartitionDiagram

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- In a linear monoidal category with bases of the morphisms between the tensor powers of an
object `V`, indexed by the partition diagrams and multiplying with parameter `t`, in which the
evaluation of a duality of `V` with itself is the basis vector of the cap, the coevaluation is
the basis vector of the cup. -/
theorem coevaluation_eq_basis_top (t : k) (V : D) [ExactPairing V V]
    (b : ∀ n m : ℕ, Module.Basis (PartitionDiagram n m) k (tensorPow V n ⟶ tensorPow V m))
    (h_comp : ∀ {n m l : ℕ} (p : PartitionDiagram n m) (q : PartitionDiagram m l),
      b n m p ≫ b m l q = t ^ p.loops q • b n l (p.comp q))
    (h_left : ∀ {n m : ℕ} (p : PartitionDiagram n m),
      (V ◁ b n m p : tensorPow V (n + 1) ⟶ tensorPow V (m + 1)) = b (n + 1) (m + 1) p.whiskerLeft)
    (h_right : ∀ {n m : ℕ} (p : PartitionDiagram n m),
      (tensorPowSuccIso V n).inv ≫ b n m p ▷ V ≫ (tensorPowSuccIso V m).hom =
        b (n + 1) (m + 1) p.whiskerRight)
    (h_ev : (V ◁ (ρ_ V).hom ≫ ε_ V V : tensorPow V 2 ⟶ tensorPow V 0) = b 2 0 ⊤) :
    (η_ V V ≫ V ◁ (ρ_ V).inv : tensorPow V 0 ⟶ tensorPow V 2) = b 0 2 ⊤ := by
  -- the basis vector of the identity diagram is the identity
  have h_id : b 1 1 (PartitionDiagram.identity 1) = 𝟙 (tensorPow V 1) := by
    have h : Linear.rightComp k (tensorPow V 1) (b 1 1 (PartitionDiagram.identity 1)) =
        LinearMap.id := by
      refine (b 1 1).ext fun p => ?_
      change b 1 1 p ≫ b 1 1 (PartitionDiagram.identity 1) = b 1 1 p
      rw [h_comp, PartitionDiagram.comp_identity, PartitionDiagram.loops_identity, pow_zero,
        one_smul]
    have h' := LinearMap.congr_fun h (𝟙 (tensorPow V 1))
    change 𝟙 (tensorPow V 1) ≫ b 1 1 (PartitionDiagram.identity 1) = 𝟙 (tensorPow V 1) at h'
    rwa [Category.id_comp] at h'
  -- the zigzag of the cup and the cap, on basis vectors
  have key : b 1 3 (⊤ : PartitionDiagram 0 2).whiskerRight ≫
      b 3 1 (⊤ : PartitionDiagram 2 0).whiskerLeft = 𝟙 (tensorPow V 1) := by
    rw [h_comp, PartitionDiagram.top_whiskerRight_comp_top_whiskerLeft,
      PartitionDiagram.top_whiskerRight_loops_top_whiskerLeft, pow_zero, one_smul, h_id]
  rw [← h_right, ← h_left, ← h_ev] at key
  -- the zigzag identity for the cup
  have hz : (b 0 2 ⊤ ≫ V ◁ (ρ_ V).hom) ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V =
      (λ_ V).hom ≫ (ρ_ V).inv := by
    have h₁ : ((tensorPowSuccIso V 0).inv ≫ b 0 2 ⊤ ▷ V ≫ (tensorPowSuccIso V 2).hom) ≫
        V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) =
        ((ρ_ V).hom ≫ (λ_ V).inv) ≫
          (b 0 2 ⊤ ≫ V ◁ (ρ_ V).hom) ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V := by
      change (((ρ_ V).hom ≫ (λ_ V).inv) ≫ b 0 2 ⊤ ▷ V ≫
        ((α_ V (V ⊗ 𝟙_ D) V).hom ≫ V ◁ ((α_ V (𝟙_ D) V).hom ≫ V ◁ ((λ_ V).hom ≫ (ρ_ V).inv)))) ≫
        V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) = _
      monoidal
    exact ((ρ_ V ≪≫ (λ_ V).symm).hom_comp_eq_id).mp (h₁.symm.trans key)
  have hη := ExactPairing.coevaluation_unique (b 0 2 ⊤ ≫ V ◁ (ρ_ V).hom) hz
  have h_fin : ∀ c : 𝟙_ D ⟶ V ⊗ (V ⊗ 𝟙_ D), (c ≫ V ◁ (ρ_ V).hom) ≫ V ◁ (ρ_ V).inv = c := by
    intro c
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [← hη]
  exact h_fin _

end CategoryTheory
