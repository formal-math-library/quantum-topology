import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.ProductEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.Tuples
import Canon.Lemmas.InfinityCat.SpanDiagram.LevelTuples

/-!
# The tuples of a bar construction over a product

Let `P` be a perfect stack over `S`.  The tuples `(A, P, …, P, B)` of the bar construction of two
perfect stacks over `P` are tuples of perfect stacks over `S`.  If `P` is a product over `S` of two
copies of `X`, with projections `φ₁` and `φ₂`, then words of copies of `X` map to them: at an entry
`P` by the two projections and at the ends by the one map that these give.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main definitions and results

* `FurtherNotions.TraceBar.overBase`: perfect stacks over `P` are perfect stacks over `S`.
* `FurtherNotions.TraceBar.tuples`: the tuples over `S`.
* `FurtherNotions.TraceBar.ofWords`: the map from words of copies of `X`.
* `FurtherNotions.TraceBar.isProductMap_ofWords`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open InfinityCat.SpanDescent FurtherNotions.BimoduleTuples
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- Perfect stacks over a perfect stack `P` over `S` are perfect stacks over `S`. -/
def overBase (P : PerfectOver S) : PerfectOver P.obj.left ⥤ PerfectOver S :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.map P.obj.hom) fun Y => Y.property

section Tuples

variable {P : PerfectOver S} (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left}
  (φA : R ⟶ A) (φB : R ⟶ B)

/-- The tuples `(A, P, …, P, B)` of the bar construction over `P`, as tuples over `S`. -/
def tuples : (DeltaN.{u + 2} 1)ᵒᵖ ⥤ PointedTuple (PerfectOver S) :=
  barTuples hP φA φB ⋙ PointedTuple.mapFunctor (overBase P)

/-- A position is one of the two ends. -/
def IsEnd (a : (DeltaN.{u + 2} 1)ᵒᵖ) (j : Fin ((tuples hP φA φB).obj a).index.card) : Prop :=
  j = firstPosition hP φA φB a ∨ j = lastPosition hP φA φB a

/-- What holds for the two outer stacks holds at the ends. -/
theorem of_isEnd {p : PerfectOver P.obj.left → Prop} (hA : p A) (hB : p B)
    {a : (DeltaN.{u + 2} 1)ᵒᵖ} {j : Fin ((tuples hP φA φB).obj a).index.card}
    (hj : IsEnd hP φA φB a j) : p (((barTuples hP φA φB).obj a).obj j) := by
  obtain rfl | rfl := hj
  · exact (barTuples_obj_first hP φA φB a).symm ▸ hA
  · exact (barTuples_obj_last hP φA φB a).symm ▸ hB

/-- What holds for the base holds between the ends. -/
theorem of_not_isEnd {p : PerfectOver P.obj.left → Prop} (hp : p (basePoint hP))
    {a : (DeltaN.{u + 2} 1)ᵒᵖ} {j : Fin ((tuples hP φA φB).obj a).index.card}
    (hj : ¬ IsEnd hP φA φB a j) : p (((barTuples hP φA φB).obj a).obj j) :=
  (barTuples_obj_middle hP φA φB a (fun h => hj (.inl h)) fun h => hj (.inr h)).symm ▸ hp

end Tuples

section Words

variable {X P : PerfectOver S}

/-- The map of a stack over `P` to `P`, over `S`. -/
def toBase (Y : PerfectOver P.obj.left) : (overBase P).obj Y ⟶ P :=
  ObjectProperty.homMk (Over.homMk Y.obj.hom)

/-- It is natural. -/
theorem overBase_map_toBase {Y Y' : PerfectOver P.obj.left} (g : Y ⟶ Y') :
    (overBase P).map g ≫ toBase Y' = toBase Y :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w g.hom))

/-- The map of a stack over `P` to `X`, by one of two maps from `P` to `X`. -/
def toSide (φ₁ φ₂ : P ⟶ X) (Y : PerfectOver P.obj.left) (b : Bool) : (overBase P).obj Y ⟶ X :=
  toBase Y ≫ bif b then φ₁ else φ₂

/-- It is natural. -/
theorem overBase_map_toSide (φ₁ φ₂ : P ⟶ X) {Y Y' : PerfectOver P.obj.left} (g : Y ⟶ Y')
    (b : Bool) : (overBase P).map g ≫ toSide φ₁ φ₂ Y' b = toSide φ₁ φ₂ Y b := by
  rw [toSide, ← Category.assoc, overBase_map_toBase, toSide]

variable (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left} (φA : R ⟶ A) (φB : R ⟶ B)
  (φ₁ φ₂ : P ⟶ X) (hA : toBase A ≫ φ₁ = toBase A ≫ φ₂) (hB : toBase B ≫ φ₁ = toBase B ≫ φ₂)
  {W : (DeltaN.{u + 2} 1)ᵒᵖ ⥤ FinPtd.{u + 2}} (π : W ⟶ tuples hP φA φB ⋙ PointedTuple.toFinPtd)
  (side : ∀ a, Fin (W.obj a).card → Bool)
  (hside : ∀ {a b : (DeltaN.{u + 2} 1)ᵒᵖ} (f : a ⟶ b) {i i' j}, W.map f i = some i' →
    π.app b i' = some j → IsEnd hP φA φB b j ∨ side a i = side b i')

include hA hB in
/-- At the ends both maps agree. -/
theorem toSide_of_isEnd {a : (DeltaN.{u + 2} 1)ᵒᵖ} {j : Fin ((tuples hP φA φB).obj a).index.card}
    (hj : IsEnd hP φA φB a j) (b b' : Bool) :
    toSide φ₁ φ₂ (((barTuples hP φA φB).obj a).obj j) b =
      toSide φ₁ φ₂ (((barTuples hP φA φB).obj a).obj j) b' := by
  have h := of_isEnd hP φA φB (p := fun Y => toBase Y ≫ φ₁ = toBase Y ≫ φ₂) hA hB hj
  cases b <;> cases b'
  exacts [rfl, h.symm, h, rfl]

/-- **Words of copies of `X` map to the tuples** `(A, P, …, P, B)`. -/
def ofWords : W ⋙ everywhere X ⟶ tuples hP φA φB where
  app a := ⟨π.app a, fun i j _ => toSide φ₁ φ₂ (((barTuples hP φA φB).obj a).obj j) (side a i)⟩
  naturality a b f := Hom.ext' (π.naturality f) fun i k hf hg => by
    obtain ⟨i', hi, hk⟩ := Option.bind_eq_some_iff.1
      (show (W.map f i).bind (π.app b) = some k from hf)
    obtain ⟨j, hj, hk'⟩ := Option.bind_eq_some_iff.1
      (show (π.app a i).bind ((tuples hP φA φB).map f).index = some k from hg)
    refine (Hom.comp_map _ _ hi hk hf).trans (Eq.trans ?_ (Hom.comp_map _ _ hj hk' hg).symm)
    refine (Category.comp_id _).trans (Eq.trans ?_
      (overBase_map_toSide φ₁ φ₂ (((barTuples hP φA φB).map f).map j k hk') (side a i)).symm)
    exact (hside f hi hk).elim (fun h => toSide_of_isEnd hP φA φB φ₁ φ₂ hA hB h _ _)
      fun h => congrArg (toSide φ₁ φ₂ (((barTuples hP φA φB).obj b).obj k)) h.symm

variable {φ₁ φ₂} {π side} (hAi : IsIso (toBase A ≫ φ₁)) (hBi : IsIso (toBase B ≫ φ₁))
  (hprod : IsProductOver φ₁.hom φ₂.hom)

include hAi hBi hprod in
/-- **The words map to products**, as soon as just one letter lies over each end and two letters,
one for each projection, lie over every other position. -/
theorem isProductMap_ofWords (a : (DeltaN.{u + 2} 1)ᵒᵖ)
    (hend : ∀ j, IsEnd hP φA φB a j → ∃ i, π.app a i = some j ∧ ∀ i', π.app a i' = some j → i' = i)
    (hmid : ∀ j, ¬ IsEnd hP φA φB a j → ∃ i₁ i₂, π.app a i₁ = some j ∧ π.app a i₂ = some j ∧
      side a i₁ = true ∧ side a i₂ = false ∧ ∀ i', π.app a i' = some j → i' = i₁ ∨ i' = i₂) :
    IsProductMap ((ofWords hP φA φB φ₁ φ₂ hA hB π side hside).app a) := by
  intro j
  by_cases hj : IsEnd hP φA φB a j
  · obtain ⟨i, hi, hu⟩ := hend j hj
    refine Or.inl ⟨i, hi, ?_, hu⟩
    change IsIso (toSide φ₁ φ₂ (((barTuples hP φA φB).obj a).obj j) (side a i))
    rw [toSide_of_isEnd hP φA φB φ₁ φ₂ hA hB hj _ true]
    exact of_isEnd hP φA φB (p := fun Y => IsIso (toBase Y ≫ φ₁)) hAi hBi hj
  · obtain ⟨i₁, i₂, h₁, h₂, s₁, s₂, hu⟩ := hmid j hj
    refine Or.inr ⟨i₁, i₂, h₁, h₂, fun h => ?_, ?_, hu⟩
    · rw [h, s₂] at s₁
      exact Bool.false_ne_true s₁
    · change IsProductOver (toSide φ₁ φ₂ (((barTuples hP φA φB).obj a).obj j) (side a i₁)).hom
        (toSide φ₁ φ₂ (((barTuples hP φA φB).obj a).obj j) (side a i₂)).hom
      rw [s₁, s₂]
      refine of_not_isEnd hP φA φB (p := fun Y => IsProductOver (toSide φ₁ φ₂ Y true).hom
        (toSide φ₁ φ₂ Y false).hom) ?_ hj
      have key : ∀ {m₁ m₂ : P.obj.left ⟶ X.obj.left} (_ : m₁ = φ₁.hom.left)
          (_ : m₂ = φ₂.hom.left) (h : m₁ ≫ X.obj.hom = m₂ ≫ X.obj.hom),
          IsEquivalenceOver P.obj.left.obj.hom (fibreProduct X.obj.hom X.obj.hom).obj.hom
            (fibreProduct.lift m₁ m₂ h).hom.left := by
        rintro _ _ rfl rfl _
        exact hprod
      exact key (Category.id_comp _) (Category.id_comp _) _

end Words

end FurtherNotions.TraceBar

end
