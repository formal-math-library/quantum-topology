/-
The sketch of a finitely cocomplete linear category and products of sketches.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Presented.Model
import Canon.Lemmas.PrOperad.Multilinear
import Canon.TensorCat.DeligneKelly
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The sketch of a finitely cocomplete linear category

The sums, multiples and cokernels of an essentially small linear category form a linear sketch on a
small model.  If the category has finite colimits, the models of the sketch are the right exact
linear functors.  Sketches on the factors of a product of categories give a sketch on the product,
whose models are the functors that are models in each variable.

* `ComparisonTheorems.TCPresentation.LinSketch.canonical`: the sketch of a linear category.
* `ComparisonTheorems.TCPresentation.LinSketch.rexFunctors_of_isModel`, `isModel_of_rexFunctors`: its
  models.
* `ComparisonTheorems.TCPresentation.LinSketch.pi`, `isModel_pi_iff`: products of sketches.
-/

open CategoryTheory CategoryTheory.Limits Opposite TensorCat

universe u

noncomputable section

namespace ComparisonTheorems.TCPresentation.LinSketch

variable {k : Type u} [CommRing k]

section Canonical

variable (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C] [EssentiallySmall.{u} C]

variable (k) in
/-- The sums, multiples and cokernels of an essentially small linear category, as a linear
sketch. -/
def canonical : LinSketch k (SmallModel.{u} C) where
  add f g h := (equivSmallModel C).inverse.map h =
    (equivSmallModel C).inverse.map f + (equivSmallModel C).inverse.map g
  smul r f g := (equivSmallModel C).inverse.map g = r • (equivSmallModel C).inverse.map f
  coker f g := ∃ h : (equivSmallModel C).inverse.map f ≫ (equivSmallModel C).inverse.map g = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))
  inv _ := False
  smul_zero_of_coker := fun ⟨h, _⟩ => by rw [Functor.map_comp, h, smul_zero]

variable {C} {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]

/-- The restriction of a right exact linear functor is a model. -/
theorem isModel_of_rexFunctors {F : C ⥤ E} (hF : rexFunctors k C E F) :
    (canonical k C).IsModel ((equivSmallModel C).inverse ⋙ F) := by
  obtain ⟨_, _, _⟩ := hF
  refine ⟨fun w => (congrArg F.map w).trans F.map_add, fun w => (congrArg F.map w).trans
    (F.map_smul _ _), fun {p q r f g} w e x hx => ?_, fun w => w.elim⟩
  obtain ⟨h, ⟨hc⟩⟩ := w
  have hc := CokernelCofork.mapIsColimit _ hc F
  obtain ⟨y, hy⟩ := CokernelCofork.IsColimit.desc' hc x hx
  exact ⟨y, hy, fun z hz => Cofork.IsColimit.hom_ext hc (hz.trans hy.symm)⟩

/-- Every model is right exact and linear. -/
theorem rexFunctors_of_isModel [HasFiniteColimits C] [HasFiniteColimits E]
    {M : SmallModel.{u} C ⥤ E} (hM : (canonical k C).IsModel M) :
    rexFunctors k C E ((equivSmallModel C).functor ⋙ M) := by
  let G := (equivSmallModel C).functor ⋙ (equivSmallModel C).inverse
  have key : ∀ {x y : C} (f : x ⟶ y), G.map f =
      (equivSmallModel C).unitInv.app x ≫ f ≫ (equivSmallModel C).unit.app y :=
    fun f => (equivSmallModel C).inv_fun_map _ _ f
  have : ((equivSmallModel C).functor ⋙ M).Additive := ⟨fun {x y f g} => hM.add
    (show G.map (f + g) = G.map f + G.map g by
      rw [key, key, key, Preadditive.add_comp, Preadditive.comp_add])⟩
  have : ((equivSmallModel C).functor ⋙ M).Linear k := ⟨fun {x y} f r => hM.smul
    (show G.map (r • f) = r • G.map f by rw [key, key, Linear.smul_comp, Linear.comp_smul])⟩
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : HasZeroObject E := hasZeroObject_of_hasInitial_object
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have : ∀ {x y : C} (f : x ⟶ y),
      PreservesColimit (parallelPair f 0) ((equivSmallModel C).functor ⋙ M) := fun {x y} f =>
    preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
      ((isColimitMapCoconeCoforkEquiv' _ (cokernel.condition f)).symm (hM.isColimit
        ⟨_, ⟨isColimitCoforkMapOfIsColimit' G (cokernel.condition f) (cokernelIsCokernel f)⟩⟩))
  exact ⟨inferInstance, inferInstance, Functor.preservesFiniteColimits_of_preservesCokernels _⟩

end Canonical

section Pi

open PrTensor (single)

variable {I : Type} [DecidableEq I] {A : I → Type u} [∀ i, SmallCategory (A i)]
  (S : ∀ i, LinSketch k (A i))

/-- The sums in the factors of a product. -/
inductive PiAdd : ∀ {p q : ∀ i, A i}, (p ⟶ q) → (p ⟶ q) → (p ⟶ q) → Prop
  | mk (i : I) (x : ∀ i, A i) {a b : A i} (f g h : a ⟶ b) (w : (S i).add f g h) :
    PiAdd ((single x i).map f) ((single x i).map g) ((single x i).map h)

/-- The multiples in the factors of a product. -/
inductive PiSMul : ∀ {p q : ∀ i, A i}, k → (p ⟶ q) → (p ⟶ q) → Prop
  | mk (i : I) (x : ∀ i, A i) {a b : A i} (r : k) (f g : a ⟶ b) (w : (S i).smul r f g) :
    PiSMul r ((single x i).map f) ((single x i).map g)

/-- The cokernels in the factors of a product. -/
inductive PiCoker : ∀ {p q r : ∀ i, A i}, (p ⟶ q) → (q ⟶ r) → Prop
  | mk (i : I) (x : ∀ i, A i) {a b c : A i} (f : a ⟶ b) (g : b ⟶ c) (w : (S i).coker f g) :
    PiCoker ((single x i).map f) ((single x i).map g)

/-- The inverted morphisms in the factors of a product. -/
inductive PiInv : ∀ {p q : ∀ i, A i}, (p ⟶ q) → Prop
  | mk (i : I) (x : ∀ i, A i) {a b : A i} (f : a ⟶ b) (w : (S i).inv f) :
    PiInv ((single x i).map f)

/-- The conditions in each variable, as a linear sketch on a product of categories. -/
def pi : LinSketch k (∀ i, A i) where
  add := PiAdd S
  smul := PiSMul S
  coker := PiCoker S
  inv := PiInv S
  smul_zero_of_coker := fun h => by
    obtain ⟨i, x, f, g, w⟩ := h
    rw [← Functor.map_comp]
    exact .mk i x 0 _ _ ((S i).smul_zero_of_coker w)

/-- The models of a product of sketches are the functors that are models in each variable. -/
theorem isModel_pi_iff {E : Type*} [Category.{u} E] [Preadditive E] [Linear k E]
    {T : (∀ i, A i) ⥤ E} : (pi S).IsModel T ↔ ∀ i x, (S i).IsModel (single x i ⋙ T) := by
  constructor
  · exact fun h i x =>
      { add := fun w => h.add (.mk i x _ _ _ w)
        smul := fun w => h.smul (.mk i x _ _ _ w)
        coker := fun w => h.coker (.mk i x _ _ w)
        inv := fun w => h.inv (.mk i x _ w) }
  · intro h
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
    · obtain ⟨i, x, f, g, h', w⟩ := w
      exact (h i x).add w
    · obtain ⟨i, x, r, f, g, w⟩ := w
      exact (h i x).smul w
    · obtain ⟨i, x, f, g, w⟩ := w
      exact (h i x).coker w
    · obtain ⟨i, x, f, w⟩ := w
      exact (h i x).inv w

end Pi

end ComparisonTheorems.TCPresentation.LinSketch
