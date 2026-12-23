import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Data.Sum.Order

/-!
# A bounded chain with a gap

The chain `0 < 1 < 2 < ⋯ < 2' < 1' < 0'` of order type `ω + ω*` has finite limits and colimits and
is cartesian closed, but its lower half `0, 1, 2, …` has no supremum. With the isomorphisms as weak
equivalences and all maps as cofibrations and as fibrations it is a model category in Mathlib's
sense which is not cocomplete.

## Main results

* `AdditionalLemmas.GapChain`: the chain, with its cartesian monoidal and its model structure.
* `AdditionalLemmas.GapChain.closedModule`: it is tensored and cotensored over itself.
* `AdditionalLemmas.GapChain.realization`: the strong monoidal left adjoint functor from simplicial sets
  which tells whether a simplicial set is empty.
* `AdditionalLemmas.GapChain.not_hasCoproduct_low`: the lower half has no coproduct.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite Simplicial

namespace AdditionalLemmas

/-- The chain `0 < 1 < 2 < ⋯ < 2' < 1' < 0'` of order type `ω + ω*`. -/
def GapChain : Type := ℕ ⊕ₗ ℕᵒᵈ

namespace GapChain

noncomputable section

instance : LinearOrder GapChain := inferInstanceAs (LinearOrder (ℕ ⊕ₗ ℕᵒᵈ))

instance : BoundedOrder GapChain := inferInstanceAs (BoundedOrder (ℕ ⊕ₗ ℕᵒᵈ))

/-- The `n`-th point of the lower half, counted from below. -/
def low (n : ℕ) : GapChain := Sum.inlₗ n

/-- The `n`-th point of the upper half, counted from above. -/
def high (n : ℕ) : GapChain := Sum.inrₗ (OrderDual.toDual n)

/-- The lower half of the chain has no coproduct. -/
theorem not_hasCoproduct_low : ¬ HasCoproduct low := by
  intro h
  have hlow (n : ℕ) : low n ≤ ∐ low := leOfHom (Sigma.ι low n)
  have hhigh (m : ℕ) : ∐ low ≤ high m :=
    leOfHom (Sigma.desc fun n => homOfLE (Sum.Lex.inl_le_inr n (OrderDual.toDual m)))
  generalize ∐ low = c at hlow hhigh
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ : (∃ k, low k = c) ∨ ∃ k, high k = c :=
    match c with
    | Sum.inl k => .inl ⟨k, rfl⟩
    | Sum.inr k => .inr ⟨OrderDual.ofDual k, rfl⟩
  · exact absurd (Sum.Lex.inl_le_inl_iff.1 (hlow (k + 1))) (by omega)
  · have : OrderDual.toDual k ≤ OrderDual.toDual (k + 1) := Sum.Lex.inr_le_inr_iff.1 (hhigh (k + 1))
    exact absurd (OrderDual.toDual_le_toDual.1 this) (by omega)

instance : CartesianMonoidalCategory GapChain := SemilatticeInf.cartesianMonoidalCategory GapChain

instance : BraidedCategory GapChain := SemilatticeInf.braidedCategory GapChain

/-- The largest `c` with `a ⊓ c ≤ b`. -/
def imp (a b : GapChain) : GapChain := if a ≤ b then ⊤ else b

/-- `a ⇒ -` is right adjoint to `a ⊓ -`. -/
theorem inf_le_iff_le_imp (a b c : GapChain) : a ⊓ c ≤ b ↔ c ≤ imp a b := by
  unfold imp
  split_ifs with h
  · simp only [le_top, iff_true]
    exact inf_le_left.trans h
  · simp only [inf_le_iff, h, false_or]

instance : MonoidalClosed GapChain where
  closed a :=
    { rightAdj := Monotone.functor (f := imp a) fun b c h =>
        (inf_le_iff_le_imp a c _).1 (((inf_le_iff_le_imp a b _).2 le_rfl).trans h)
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun c b =>
            { toFun := fun f => homOfLE ((inf_le_iff_le_imp a b c).1 (leOfHom f))
              invFun := fun f => homOfLE ((inf_le_iff_le_imp a b c).2 (leOfHom f))
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ } } }

/-- The chain is tensored and cotensored over itself. -/
def closedModule : ClosedModule GapChain GapChain where
  cotensor := internalHom
  enrichedHom := internalHom
  twoVariableAdjunction :=
    { adj₁ := internalHomAdjunction₂
      adj₂ := ParametrizedAdjunction.mk'
        (fun a => (ihom.adjunction a).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight a))
        (by intros; exact Subsingleton.elim _ _) }

instance : CategoryWithWeakEquivalences GapChain := ⟨MorphismProperty.isomorphisms _⟩

instance : CategoryWithCofibrations GapChain := ⟨⊤⟩

instance : CategoryWithFibrations GapChain := ⟨⊤⟩

/-- The weak equivalences of the chain are the isomorphisms. -/
theorem weakEquivalence_iff {a b : GapChain} (f : a ⟶ b) : WeakEquivalence f ↔ IsIso f :=
  ⟨fun h => h.mem, fun h => ⟨h⟩⟩

/-- Every map of the chain is a cofibration. -/
theorem cofibration {a b : GapChain} (f : a ⟶ b) : Cofibration f := ⟨trivial⟩

/-- Every map of the chain is a fibration. -/
theorem fibration {a b : GapChain} (f : a ⟶ b) : Fibration f := ⟨trivial⟩

instance : (weakEquivalences GapChain).HasTwoOutOfThreeProperty :=
  inferInstanceAs (MorphismProperty.isomorphisms GapChain).HasTwoOutOfThreeProperty

instance : (weakEquivalences GapChain).IsStableUnderRetracts :=
  inferInstanceAs (MorphismProperty.isomorphisms GapChain).IsStableUnderRetracts

instance : ModelCategory GapChain where
  cm3b := ⟨fun _ _ => (fibration _).mem⟩
  cm3c := ⟨fun _ _ => (cofibration _).mem⟩
  cm4a i p _ _ _ := by
    have : IsIso i := (weakEquivalence_iff i).1 inferInstance
    infer_instance
  cm4b i p _ _ _ := by
    have : IsIso p := (weakEquivalence_iff p).1 inferInstance
    infer_instance
  cm5a := ⟨fun f => ⟨{
    Z := _
    i := 𝟙 _
    p := f
    hi := ⟨(cofibration _).mem, ((weakEquivalence_iff _).2 inferInstance).mem⟩
    hp := (fibration _).mem }⟩⟩
  cm5b := ⟨fun f => ⟨{
    Z := _
    i := f
    p := 𝟙 _
    hi := (cofibration _).mem
    hp := ⟨(fibration _).mem, ((weakEquivalence_iff _).2 inferInstance).mem⟩ }⟩⟩

/-- The functor from simplicial sets to the chain with value `⊥` at the empty simplicial set and
`⊤` at all others. -/
def realization : SSet.{0} ⥤ GapChain where
  obj X := open Classical in if Nonempty (X _⦋0⦌) then ⊤ else ⊥
  map {X Y} f := homOfLE <| by
    split_ifs with h h'
    · exact le_rfl
    · exact absurd (h.map (f.app _)) h'
    · exact bot_le
    · exact le_rfl

/-- `realization` is `⊤` at a simplicial set with a vertex. -/
theorem realization_obj_of_nonempty {X : SSet.{0}} (h : Nonempty (X _⦋0⦌)) :
    realization.obj X = ⊤ := if_pos h

/-- `realization` is `⊥` at a simplicial set without vertices. -/
theorem realization_obj_of_not_nonempty {X : SSet.{0}} (h : ¬ Nonempty (X _⦋0⦌)) :
    realization.obj X = ⊥ := if_neg h

/-- A point `a` lies above the value at `X` when it is the top or `X` is empty. -/
theorem realization_obj_le_iff (X : SSet.{0}) (a : GapChain) :
    realization.obj X ≤ a ↔ (Nonempty (X _⦋0⦌) → a = ⊤) := by
  by_cases h : Nonempty (X _⦋0⦌)
  · simp only [realization_obj_of_nonempty h, top_le_iff, h, true_imp_iff]
  · simp only [realization_obj_of_not_nonempty h, bot_le, h, false_imp_iff]

/-- The right adjoint of `realization`: a point at the top, and empty elsewhere. -/
def sing : GapChain ⥤ SSet.{0} where
  obj a := (Functor.const _).obj (PLift (a = ⊤))
  map f := (Functor.const _).map
    (TypeCat.ofHom fun h => ⟨top_le_iff.1 (h.down.symm.le.trans (leOfHom f))⟩)

instance (X : SSet.{0}) (a : GapChain) : Subsingleton (X ⟶ sing.obj a) :=
  ⟨fun f g => by ext n x; exact Subsingleton.elim (α := PLift (a = ⊤)) _ _⟩

/-- `realization` is left adjoint to `sing`. -/
def realizationAdj : realization ⊣ sing :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X a =>
        { toFun := fun f =>
            { app := fun n => TypeCat.ofHom fun x => ⟨(realization_obj_le_iff X a).1 (leOfHom f)
                ⟨X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x⟩⟩
              naturality := fun _ _ _ => by ext x; exact Subsingleton.elim (α := PLift (a = ⊤)) _ _ }
          invFun := fun g => homOfLE ((realization_obj_le_iff X a).2 fun ⟨x⟩ =>
            PLift.down (α := a = ⊤) (g.app (op ⦋0⦌) x))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

instance (a : GapChain) : SSet.KanComplex (sing.obj a) :=
  SSet.KanComplex.iff.2 fun n i f _ => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨realizationAdj.homEquiv _ _ (homOfLE (((realization_obj_le_iff _ a).2 fun _ =>
        (realization_obj_le_iff Δ[n] a).1 (leOfHom ((realizationAdj.homEquiv _ _).symm (f j hj)))
          ⟨SSet.stdSimplex.const n 0 _⟩))), fun _ _ => Subsingleton.elim _ _⟩

/-- `realization` inverts the weak equivalences of simplicial sets. -/
theorem isIso_realization_map {X Y : SSet.{0}} (f : X ⟶ Y) (hf : SSet.IsWeakEquivalence f) :
    IsIso (realization.map f) := by
  obtain ⟨h, -⟩ := (hf (sing.obj (realization.obj X))).1 (realizationAdj.unit.app X)
  exact ⟨(realizationAdj.homEquiv _ _).symm h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- `realization` takes products to infima. -/
instance : realization.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (realization_obj_of_nonempty (X := 𝟙_ SSet.{0}) ⟨PUnit.unit⟩).symm
      μIso := fun X Y => eqToIso <| by
        by_cases hX : Nonempty (X _⦋0⦌)
        · by_cases hY : Nonempty (Y _⦋0⦌)
          · rw [realization_obj_of_nonempty hX, realization_obj_of_nonempty hY,
              realization_obj_of_nonempty (X := X ⊗ Y) ⟨(hX.some, hY.some)⟩]
            exact inf_idem _
          · rw [realization_obj_of_not_nonempty hY,
              realization_obj_of_not_nonempty (X := X ⊗ Y) fun h => hY ⟨h.some.2⟩]
            exact inf_bot_eq _
        · rw [realization_obj_of_not_nonempty hX,
            realization_obj_of_not_nonempty (X := X ⊗ Y) fun h => hX ⟨h.some.1⟩]
          exact bot_inf_eq _
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

end

end GapChain

end AdditionalLemmas
