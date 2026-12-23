/-
Restriction of families as a functor of centered bimodule categories, and the two composites
of a pair of bimodules of families read in opposite directions.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Vertical
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.PrTensor.InducedFunctor

/-!
# Cells of an adjunction between bimodules of families

Let `i : K → L` be a map of index types and let `f`, `g` send `L` to the indices of two braided
categories of families. The families on `K` form a centered bimodule category from the algebra
on `L` to the one on `K` and one back.

* `FamilyDual.restrictBimodHom`: restriction along `i` as a bimodule functor from the families
  on `L` to those on `K` acted on through `i` twice.
* `FamilyDual.restrictComposite`: the composite over `K` is the families on `K` through `i` twice.
* `FamilyDual.restrictCompositeBack`: for injective `i` the composite over `L` is the regular
  bimodule of the algebra on `K`.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {S T A B J J' K L : Type u}

attribute [local instance] famPreadditive famLinear

/-- Restriction along `i : J' → J` as a bimodule functor, the lineators being identities. -/
noncomputable def restrictBimodHom (a : J → A) (b : J → B) (i : J' → J) :
    famBimod (k := k) a b ⟶ famBimod (a ∘ i) (b ∘ i) :=
  letI := leftActionAlong (k := k) a
  letI := rightActionAlong (k := k) b
  letI := leftActionAlong (k := k) (a ∘ i)
  letI := rightActionAlong (k := k) (b ∘ i)
  letI := bimoduleAlong (k := k) a b
  letI := bimoduleAlong (k := k) (a ∘ i) (b ∘ i)
  { toBimoduleFunctor :=
      { toFunctor := pullback i
        leftLinear := TensorCat.leftLinearOfLineator _ (fun _ _ => Iso.refl _)
          (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
          (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
          (fun e e' x => funext fun j => by
            change 𝟙 _ ≫ (α_ (e (a (i j))) (e' (a (i j))) (x (i j))).hom =
              (α_ (e (a (i j))) (e' (a (i j))) (x (i j))).hom ≫ 𝟙 _ ≫ e (a (i j)) ◁ 𝟙 _
            simp)
          (fun x => Category.id_comp _)
        rightLinear := TensorCat.rightLinearOfLineator _ (fun _ _ => Iso.refl _)
          (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
          (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
          (fun x e e' => funext fun j => by
            change 𝟙 _ ≫ (α_ (x (i j)) (e (b (i j))) (e' (b (i j)))).inv =
              (α_ (x (i j)) (e (b (i j))) (e' (b (i j)))).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ e' (b (i j))
            simp)
          (fun x => Category.id_comp _)
        isRightExactLinear := (isCocontinuousLinear_pullback i).isRightExactLinear k
        middle := fun c m d => funext fun j => by
          change (α_ (c (a (i j))) (m (i j)) (d (b (i j)))).hom ≫ 𝟙 _ ≫ c (a (i j)) ◁ 𝟙 _ =
            𝟙 _ ≫ 𝟙 _ ▷ d (b (i j)) ≫ (α_ (c (a (i j))) (m (i j)) (d (b (i j)))).hom
          simp }
    preservesColimits := (isCocontinuousLinear_pullback i).2.2 }

section

variable (f : L → S) (g : L → T) (i : K → L)

/-- Restriction along `i` as a centered bimodule functor from the identity 2-morphism of the
algebra on `L`. -/
noncomputable def restrictRegularHom :
    CenteredBimod.regular (famAlg (k := k) f g) ⟶
      famCentered f g f g i i (fun _ => rfl) (fun _ => rfl) where
  toHom := restrictBimodHom (k := k) id id i
  centering_comm p m := funext fun j => by
    change (β_ (p.1 (f (i j)) ⊗ p.2 (g (i j))) (m (i j))).hom ≫ 𝟙 _ =
      𝟙 _ ≫ (centeringAt p.1 p.2 (rfl : f (i j) = f (i j)) rfl (m (i j))).hom
    simp [centeringAt_rfl]

/-- The families on `K` from the algebra on `L` to the one on `K`, followed by the same ones
read backwards, compose over `K` to the families on `K` through `i` twice. -/
noncomputable def restrictComposite :
    CenteredBimod.Composite
      (famCentered (k := k) f g (f ∘ i) (g ∘ i) i id (fun _ => rfl) fun _ => rfl)
      (famCentered (f ∘ i) (g ∘ i) f g id i (fun _ => rfl) fun _ => rfl)
      (famCentered f g f g i i (fun _ => rfl) fun _ => rfl) :=
  famCenteredComposite (f := f) (g := g) (f' := f ∘ i) (g' := g ∘ i) (f'' := f) (g'' := g)
    (a := i) (b := id) (q := id) (c := i) (α := id) (β := id) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Function.injective_id Function.injective_id
    fun x _ _ => ⟨x, rfl⟩

/-- The families on `K` through `i` twice followed by those from the algebra on `L` to the one
on `K` compose over `L`, for injective `i`, to the latter. -/
noncomputable def restrictTriple (hi : Function.Injective i) :
    CenteredBimod.Composite
      (famCentered (k := k) f g f g i i (fun _ => rfl) fun _ => rfl)
      (famCentered f g (f ∘ i) (g ∘ i) i id (fun _ => rfl) fun _ => rfl)
      (famCentered f g (f ∘ i) (g ∘ i) i id (fun _ => rfl) fun _ => rfl) :=
  famCenteredComposite (f := f) (g := g) (f' := f) (g' := g) (f'' := f ∘ i) (g'' := g ∘ i)
    (a := i) (b := i) (q := i) (c := id) (α := id) (β := id) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Function.injective_id hi
    fun x _ _ => ⟨x, rfl⟩

/-- Restriction and the identity induce the identity from the left unit presentation to the
composite with the families on `K` through `i` twice: the first half of the zigzag. -/
theorem isInducedFunctor_restrict (hi : Function.Injective i) :
    CenteredBimod.IsInducedFunctor
      (CenteredBimod.Composite.ofLeftAction
        (famCentered (k := k) f g (f ∘ i) (g ∘ i) i id (fun _ => rfl) fun _ => rfl))
      (restrictTriple f g i hi) (restrictRegularHom f g i) (𝟙 _) (𝟙 _) := by
  refine ⟨fun c m => Iso.refl _, fun {c c' m m'} u v => ?_, fun c d m => funext fun j => ?_,
    fun a c m => funext fun j => ?_, fun c m d => funext fun j => ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (α_ (c (i j)) (d (i j)) (m j)).hom ≫ 𝟙 _ ≫ c (i j) ◁ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ▷ m j ≫ (balancingAt (c (i j)) d (rfl : i j = i j) (m j)).hom
    simp [balancingAt]
  · change (α_ (a (i j)) (c (i j)) (m j)).hom ≫ 𝟙 _ ≫ a (i j) ◁ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ▷ m j ≫ (α_ (a (i j)) (c (i j)) (m j)).hom
    simp
  · change (α_ (c (i j)) (m j) (d j)).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d j =
      𝟙 _ ≫ c (i j) ◁ 𝟙 _ ≫ (α_ (c (i j)) (m j) (d j)).inv
    simp

/-- In the other order, for injective `i`, the families on `K` read backwards followed by the
first ones compose over `L` to the identity bimodule of the algebra on `K`. -/
noncomputable def restrictCompositeBack (hi : Function.Injective i) :
    CenteredBimod.Composite
      (famCentered (k := k) (f ∘ i) (g ∘ i) f g id i (fun _ => rfl) fun _ => rfl)
      (famCentered f g (f ∘ i) (g ∘ i) i id (fun _ => rfl) fun _ => rfl)
      (famCentered (f ∘ i) (g ∘ i) (f ∘ i) (g ∘ i) id id (fun _ => rfl) fun _ => rfl) :=
  famCenteredComposite (f := f ∘ i) (g := g ∘ i) (f' := f) (g' := g) (f'' := f ∘ i)
    (g'' := g ∘ i) (a := id) (b := i) (q := i) (c := id) (α := id) (β := id) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Function.injective_id hi
    fun x _ _ => ⟨x, rfl⟩

end

end BraidedDualizability.FamilyDual
