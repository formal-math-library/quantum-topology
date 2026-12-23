/-
The functor on objects read from data on families through their one-member families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.DiskFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Indices
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.Morphisms

/-!
# One-member families

Data on families with the index maps of the families give, on the one-member families, a functor
on objects with presentable linear values, strict on identities.

* `singleFunctor`: objects as one-member families.
* `unaryValue`, `unaryFunctor`: the value at an object and the functor on objects.
* `unaryLinearStructure`, `isStrictId_unaryFunctor`: its structure.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

/-! ### One-member families of categories -/

section One

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k} {A B : Pr.{w, w, w + 1} k}

/-- The category of the only member into the product of a one-member family. -/
def oneIncl (eX : X = single A) : A.carrier ⥤ X.total := by
  subst eX
  exact Functor.pi' fun _ : Fin 1 => 𝟭 A.carrier

/-- The product of a one-member family to the category of its only member. -/
def oneEval (eX : X = single A) : X.total ⥤ A.carrier := by
  subst eX
  exact Pi.eval (fun i => (single A).cat i) (0 : Fin 1)

theorem oneIncl_comp_oneEval (eX : X = single A) : oneIncl eX ⋙ oneEval eX = 𝟭 A.carrier := by
  subst eX
  rfl

theorem oneEval_comp_oneIncl (eX : X = single A) : oneEval eX ⋙ oneIncl eX = 𝟭 X.total := by
  subst eX
  exact eval_comp_pi' A

theorem eq_single_member (h : X.1 = 1) : X = single (X.2 ⟨0, h.symm ▸ Nat.one_pos⟩) := by
  obtain ⟨n, m⟩ := X
  change n = 1 at h
  subst h
  exact congrArg (Sigma.mk 1) (funext fun i => congrArg m (Subsingleton.elim _ _))

/-- The functor of members of a morphism that keeps the member is cocontinuous and linear. -/
theorem additive_linear_preservesColimits_oneMap (eX : X = single A) (eY : Y = single B)
    (f : X ⟶ Y) (hf : ∀ i, Hom.index f i ≠ none) :
    ((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY).Additive ∧
      ((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY).Linear k ∧
        PreservesColimitsOfSize.{w, w} ((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY) := by
  subst eX eY
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf (0 : Fin 1))
  exact Hom.additive_linear_preservesColimits_toFunctor f
    (hj.trans (congrArg some (Subsingleton.elim _ _)))

end One

/-! ### The functor on objects -/

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {k : Type w} [CommRing k]
  {D : CellMap k (familyPart Q : SSet.{w + 2})}
  (hD : D.toHom ≫ PrOp.proj k = (familyPart Q).ι ≫ OperadicNerve.proj U hC)

variable (hU : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))

/-- Objects as one-member families. -/
def singleFunctor : C ⥤ OperadicNerve.Fam U hC where
  obj c := OperadicNerve.Fam.singleObj U hC c
  map f := OperadicNerve.Fam.Hom.ofCopies (fun _ => 0) (fun _ : Fin 1 => f) (fun _ => hU f)
    (fun i i' h => absurd (Subsingleton.elim i i') h)
  map_id c := (OperadicNerve.Fam.Hom.ofCopies_congr (funext fun _ => Subsingleton.elim _ _) rfl
    _ _ _ _).trans (OperadicNerve.Fam.Hom.ofCopies_id (U := U) (hC := hC) (n := 1)
      (fun _ => hU (𝟙 c)) (fun i i' h => absurd (Subsingleton.elim i i') h))
  map_comp {a b c} f g := (OperadicNerve.Fam.Hom.ofCopies_comp (U := U) (hC := hC) (c := a)
    (d := b) (e := c) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => f) (fun _ : Fin 1 => (0 : Fin 1))
    (fun _ => g) (fun _ => hU f) (fun i i' h => absurd (Subsingleton.elim i i') h)
    (fun _ => hU g) (fun i i' h => absurd (Subsingleton.elim i i') h) _ _).symm

theorem continuous_singleFunctor_map (X Y : C) :
    Continuous fun f : X ⟶ Y => (singleFunctor (hC := hC) hU).map f :=
  OperadicNerve.Fam.Hom.continuous_ofCopies (fun _ => 0) (fun (f : X ⟶ Y) (_ : Fin 1) => f)
    (fun f _ => hU f) (fun _ i i' h => absurd (Subsingleton.elim i i') h) fun _ => continuous_id

variable {P : C → Prop} (hQ : ∀ c, P c → Q (OperadicNerve.Fam.singleObj U hC c))

/-- The one-member family of an object with the property. -/
abbrev singlePart (c : {c : C // P c}) : {X : OperadicNerve.Fam U hC // Q X} :=
  ⟨OperadicNerve.Fam.singleObj U hC c.1, hQ c.1 c.2⟩

/-- The category of an object: the member of the family of its one-member family. -/
def unaryValue (c : {c : C // P c}) : Pr.{w, w, w + 1} k :=
  (readObj D (singlePart hQ c)).2 ⟨0, (card_readObj hD (singlePart hQ c)).symm ▸ Nat.one_pos⟩

theorem readObj_singlePart (c : {c : C // P c}) :
    readObj D (singlePart hQ c) = single (unaryValue hD hQ c) :=
  eq_single_member (card_readObj hD (singlePart hQ c))

/-- The functor on objects read through one-member families. -/
def unaryFunctor : DiskFunctor.{w, w + 1} (hC : ContinuousComp C) P :=
  ((readFunctor D).comap (singleFunctor hU) (continuous_singleFunctor_map hU) hQ).conj
    (fun c => Cat.of (unaryValue hD hQ c).carrier)
    (fun c => oneIncl (readObj_singlePart hD hQ c))
    (fun c => oneEval (readObj_singlePart hD hQ c))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)

theorem good_unaryFunctor {c d : {c : C // P c}} (f : c.1 ⟶ d.1) :
    IsCocontinuousLinear (D := unaryValue hD hQ c) (E := unaryValue hD hQ d)
      (((unaryFunctor hD hU hQ).map c d).obj ⟨f⟩) :=
  additive_linear_preservesColimits_oneMap (readObj_singlePart hD hQ c)
    (readObj_singlePart hD hQ d) _
    (index_readHom_ne_none hD _ fun _ => Option.some_ne_none _)

/-- The presentable linear structures of the values. -/
def unaryLinearStructure : (unaryFunctor hD hU hQ).LinearStructure k where
  preadditive c := (asPresentable (unaryValue hD hQ c)).preadditive
  linear c := (asPresentable (unaryValue hD hQ c)).linear
  isLocallyPresentable c := (asPresentable (unaryValue hD hQ c)).isLocallyPresentable
  map_additive f := (good_unaryFunctor hD hU hQ f).1
  map_linear f := (good_unaryFunctor hD hU hQ f).2.1
  map_preservesColimits f := (good_unaryFunctor hD hU hQ f).2.2

theorem isStrictId_readFunctor : (readFunctor D).IsStrictId :=
  ⟨readFunctor_map_id D, readFunctor_mapId D⟩

theorem isStrictId_unaryFunctor : (unaryFunctor hD hU hQ).IsStrictId :=
  DiskFunctor.IsStrictId.conj _ _ _ _ _ _
    (DiskFunctor.IsStrictId.comap _ _ _ _ isStrictId_readFunctor)

end FactorizationHomology.Bridge

end
