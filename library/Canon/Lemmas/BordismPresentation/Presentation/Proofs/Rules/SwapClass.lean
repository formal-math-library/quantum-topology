/-
The class of the braiding of two closed sentences.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.SwapClass.Structural

/-!
# The class of the braiding of closed sentences

In every model the braiding of the values of two closed sentences, as endomorphisms of the unit
object, is the value of a paragraph, and in the bordism bicategory that paragraph has for class the
mapping cylinder of a diffeomorphism exchanging the two pieces.

## Main results

* `SwapClass.IsCarried.endUnitBraiding`: the braiding is carried, for any labels.
* `exists_paragraph_endUnitBraiding`: the paragraph and the exchange.
-/

universe w v u₁ u x

open CategoryTheory Bicategory BordismB
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.SwapClass

open Generation

/-- The 2-cell above a 2-cell over an equivalence is that 2-cell cancelled along the unit. -/
theorem liftCell_eq_cancelEquivalence {B : Type u} [Bicategory.{w, v} B] {a a' b : B} (e : a' ≌ b)
    {f f₁ : a ⟶ a'} (p : f ≫ e.hom ≅ f₁ ≫ e.hom) :
    Canon.SymmetricMonoidalBicategory.liftCell (Canon.WeakInverse.ofEquivalence e) p =
      Canon.SymmetricMonoidalBicategoryData.cancelEquivalence e p := by
  ext
  have h := Canon.SymmetricMonoidalBicategory.liftCell_whiskerRight
    (Canon.WeakInverse.ofEquivalence e) p
  generalize Canon.SymmetricMonoidalBicategory.liftCell (Canon.WeakInverse.ofEquivalence e) p = L
    at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← h]
  rw [← whiskerRight_comp_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp]
  simp

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
  {φ₀ : P.Model (BordismBicat 1)} {φ : P.Model N} {A : Type x}
  {a a' a'' b b' b'' : FreeMonoidalCategory P.gen₀}

namespace IsCarried

/-- A carried cell over an invertible sentence is carried after cancelling it. -/
theorem cancel [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a').as.carrier]
    {f g : BinarySentence P.gen₁ a a'} {r : BinarySentence P.gen₁ a' b}
    {r₀ : BinarySentence P.gen₁ b a'} {η : 𝟙 (φ.word a') ≅ φ.sentence r ≫ φ.sentence r₀}
    {p : φ.sentence f ≫ φ.sentence r ≅ φ.sentence g ≫ φ.sentence r}
    {i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier}
    {j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier}
    (hη : IsCarried φ₀ (BinarySentence.id a') (r₀.comp r) η (fun _ : A => none) fun _ => none)
    (hp : IsCarried φ₀ (r.comp f) (r.comp g) p (labelComp i fun _ => none)
      (labelComp j fun _ => none)) :
    IsCarried φ₀ f g ((ρ_ _).symm ≪≫ whiskerLeftIso _ η ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso p _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ η.symm ≪≫ ρ_ _) i j :=
  (rightUnitor f i).symm.trans ((hη.whiskerLeft f i).trans
    ((associator f r r₀ i (fun _ => none) fun _ => none).symm.trans
      ((hp.whiskerRight r₀ fun _ => none).trans
        ((associator g r r₀ j (fun _ => none) fun _ => none).trans
          ((hη.symm.whiskerLeft g j).trans (rightUnitor g j))))))

/-- Carried squares compose. -/
theorem squareComp {u : BinarySentence P.gen₁ a b} {v : BinarySentence P.gen₁ a' b'}
    {w : BinarySentence P.gen₁ a'' b''} {f : BinarySentence P.gen₁ a a'}
    {f' : BinarySentence P.gen₁ a' a''} {g : BinarySentence P.gen₁ b b'}
    {g' : BinarySentence P.gen₁ b' b''}
    {s : Canon.BicatSquare (φ.sentence u) (φ.sentence v) (φ.sentence f) (φ.sentence g)}
    {t : Canon.BicatSquare (φ.sentence v) (φ.sentence w) (φ.sentence f') (φ.sentence g')}
    {i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier}
    {j : A → Option (valueBordism φ₀.obj φ₀.hom f').carrier}
    {i' : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier}
    {j' : A → Option (valueBordism φ₀.obj φ₀.hom g').carrier}
    (hs : IsCarried φ₀ (v.comp f) (g.comp u) s (labelComp i fun _ => none)
      (labelComp (fun _ => none) i'))
    (ht : IsCarried φ₀ (w.comp f') (g'.comp v) t (labelComp j fun _ => none)
      (labelComp (fun _ => none) j')) :
    IsCarried φ₀ (w.comp (f'.comp f)) ((g'.comp g).comp u) (Canon.BicatSquare.comp s t)
      (labelComp (labelComp i j) fun _ => none) (labelComp (fun _ => none) (labelComp i' j')) :=
  (associator f f' w i j fun _ => none).trans ((ht.whiskerLeft f i).trans
    ((associator f v g' i (fun _ => none) j').symm.trans ((hs.whiskerRight g' j').trans
      (associator u g g' (fun _ => none) i' j'))))

/-- A carried square turned to the inverses of its sides is carried. -/
theorem squareMate [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a').as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord φ₀.obj b).as.carrier]
    {u : BinarySentence P.gen₁ a b} {u₀ : BinarySentence P.gen₁ b a}
    {v : BinarySentence P.gen₁ a' b'} {v₀ : BinarySentence P.gen₁ b' a'}
    {f : BinarySentence P.gen₁ a a'} {g : BinarySentence P.gen₁ b b'}
    {s : φ.sentence f ≫ φ.sentence v ≅ φ.sentence u ≫ φ.sentence g}
    {η : 𝟙 (φ.word a') ≅ φ.sentence v ≫ φ.sentence v₀}
    {ε : φ.sentence u₀ ≫ φ.sentence u ≅ 𝟙 (φ.word b)}
    {i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier}
    {j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier}
    (hη : IsCarried φ₀ (BinarySentence.id a') (v₀.comp v) η (fun _ : A => none) fun _ => none)
    (hε : IsCarried φ₀ (u.comp u₀) (BinarySentence.id b) ε (fun _ : A => none) fun _ => none)
    (hs : IsCarried φ₀ (v.comp f) (g.comp u) s (labelComp i fun _ => none)
      (labelComp (fun _ => none) j)) :
    IsCarried φ₀ (v₀.comp g) (f.comp u₀)
      ((λ_ _).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso s.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ η.symm ≪≫ ρ_ _))
      (labelComp j fun _ => none) (labelComp (fun _ => none) i) :=
  (leftUnitor (v₀.comp g) _).symm.trans ((hε.symm.whiskerRight (v₀.comp g) _).trans
    ((associator u₀ u (v₀.comp g) _ _ _).trans
      (((associator u g v₀ (fun _ => none) j fun _ => none).symm.trans
        ((hs.symm.whiskerRight v₀ fun _ => none).trans
          ((associator f v v₀ i (fun _ => none) fun _ => none).trans
            ((hη.symm.whiskerLeft f i).trans (rightUnitor f i))))).whiskerLeft u₀
              fun _ => none)))

/-- The interchange of sentences in different factors is carried, when no label is in both. -/
theorem interchange [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord φ₀.obj a').as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord φ₀.obj b).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord φ₀.obj b').as.carrier]
    (f : BinarySentence P.gen₁ a a') (g : BinarySentence P.gen₁ b b')
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier)
    (hd : ∀ x, i x = none ∨ j x = none) :
    IsCarried φ₀ (((BinarySentence.id a').tensor g).comp (f.tensor (BinarySentence.id b)))
      ((f.tensor (BinarySentence.id b')).comp ((BinarySentence.id a).tensor g))
      (letI := Canon.Bridge.symMonData N
       Canon.SymmetricMonoidalBicategoryData.interchange (φ.sentence f) (φ.sentence g))
      (labelComp (labelTensor i fun _ => none) (labelTensor (fun _ => none) j))
      (labelComp (labelTensor (fun _ => none) j) (labelTensor i fun _ => none)) :=
  (tensorator f (BinarySentence.id a') (BinarySentence.id b) g i (fun _ => none) (fun _ => none) j
      fun _ => Or.inl rfl).trans
    ((((rightUnitor f i).trans (leftUnitor f i).symm).sum
        ((leftUnitor g j).trans (rightUnitor g j).symm)).trans
      (tensorator (BinarySentence.id a) f g (BinarySentence.id b') (fun _ => none) i j
        (fun _ => none) hd).symm)

variable (φ₀ φ) in
/-- The comparison of the right unitor of the unit with the inverse left one is carried. -/
theorem rightUnitorUnitIso :
    IsCarried (A := A) (φ := φ) φ₀
      (BinarySentence.word (G₁ := P.gen₁) (.sym (.rightUnitor .unit)))
      (.word (.symInv (.leftUnitor .unit)))
      (letI := Canon.Bridge.symMonData N
       Canon.SymmetricMonoidalBicategoryData.rightUnitorUnitIso (B := N.carrier))
      (fun _ => none) fun _ => none := by
  let r : BinarySentence P.gen₁ .unit (FreeMonoidalCategory.unit.tensor .unit) :=
    .word (.sym (.rightUnitor .unit))
  let l : BinarySentence P.gen₁ (FreeMonoidalCategory.unit.tensor .unit) .unit :=
    .word (.sym (.leftUnitor .unit))
  let O := fun {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) =>
    fun (_ : A) => (none : Option (valueBordism φ₀.obj φ₀.hom f).carrier)
  have hT := cancel (φ := φ) (f := (BinarySentence.id .unit).tensor l)
    (g := .word (.sym (.leftUnitor (FreeMonoidalCategory.unit.tensor .unit)))) (i := O _) (j := O _)
    (leftUnitorUnit (φ₀ := φ₀) .unit) (leftUnitNat l (O l))
  have hU := cancel (φ := φ) (f := l.comp r) (g := BinarySentence.id .unit) (i := O _) (j := O _)
    (rightUnitorUnit (φ₀ := φ₀) .unit)
    ((rightUnitNat (l.comp r) (O _)).trans
      (((((tensorator r l (BinarySentence.id .unit) (BinarySentence.id .unit) (O _) (O _) (O _)
          (O _) fun _ => Or.inl rfl).trans
        ((refl (φ₀ := φ₀) (l.comp r) (O _)).sum
          (leftUnitor (BinarySentence.id .unit) (O _)))).symm.trans
        ((((leftUnit₂ (φ₀ := φ₀) .unit .unit).trans
          (hT.symm.whiskerLeft (.word (.sym (.assoc .unit .unit .unit))) (O _))).whiskerLeft
            (r.tensor (BinarySentence.id .unit)) (O _)).trans
          (middleUnit₂ (φ₀ := φ₀) .unit .unit))).whiskerLeft r (O _)).trans
        ((rightUnitor r (O _)).trans (leftUnitor r (O _)).symm)))
  exact (rightUnitor r (O _)).symm.trans
    (((leftUnitorUnit (φ₀ := φ₀) .unit).whiskerLeft r (O _)).trans
      ((associator r l (.word (.symInv (.leftUnitor .unit))) (O _) (O _) (O _)).symm.trans
        ((hU.whiskerRight (.word (.symInv (.leftUnitor .unit))) (O _)).trans
          (leftUnitor (.word (.symInv (.leftUnitor .unit))) (O _)))))

/-- The square putting a closed sentence into the second factor is carried. -/
theorem unitSquareSnd (g : BinarySentence P.gen₁ .unit .unit)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier) :
    IsCarried φ₀ ((BinarySentence.word (.sym (.rightUnitor .unit))).comp g)
      (((BinarySentence.id .unit).tensor g).comp (.word (.sym (.rightUnitor .unit))))
      (letI := Canon.Bridge.symMonData N
       Canon.SymmetricMonoidalBicategoryData.unitSquareSnd (φ.sentence g))
      (labelComp j fun _ => none) (labelComp (fun _ => none) (labelTensor (fun _ => none) j)) := by
  have hR := (rightUnitorUnitIso (A := A) φ₀ φ).symm
  have hM := squareMate (φ := φ) (leftUnitorUnit (φ₀ := φ₀) .unit)
    (leftUnitorCounit (φ₀ := φ₀) .unit) (leftUnitNat g j)
  exact (hR.symm.whiskerLeft g j).trans
    (hM.trans (hR.whiskerRight ((BinarySentence.id .unit).tensor g) _))

/-- **The braiding of two closed sentences is carried**, exchanging their labels. -/
theorem endUnitBraiding (f g : BinarySentence P.gen₁ .unit .unit)
    (i : A → Option (valueBordism φ₀.obj φ₀.hom f).carrier)
    (j : A → Option (valueBordism φ₀.obj φ₀.hom g).carrier)
    (hd : ∀ x, i x = none ∨ j x = none) :
    IsCarried φ₀ (g.comp f) (f.comp g)
      (letI := Canon.Bridge.symMon N
       Canon.SymmetricMonoidalBicategory.endUnitBraiding (φ.sentence f) (φ.sentence g))
      (labelComp i j) (labelComp j i) := by
  let := Canon.Bridge.symMon N
  refine (cancel (rightUnitorUnit (φ := φ) .unit)
    ((squareComp (rightUnitNat f i) (unitSquareSnd g j)).trans
      (((interchange f g i j hd).whiskerLeft (.word (.sym (.rightUnitor .unit)))
          fun _ => none).trans
        (squareComp (unitSquareSnd g j) (rightUnitNat f i)).symm))).congr
    ?_ (fun _ => rfl) fun _ => rfl
  exact congrArg Iso.hom (liftCell_eq_cancelEquivalence _ _)

end IsCarried

end SwapClass

open Generation SwapClass
open TwoBordism (Class)

/-- The braiding of the values of two closed sentences is the value of a paragraph, whose class in
the bordism bicategory is the mapping cylinder of a diffeomorphism exchanging the two pieces. -/
theorem exists_paragraph_endUnitBraiding
    {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
    {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
    (f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit) :
    ∃ p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (g.comp f) (f.comp g),
      φ.paragraph p = (letI := Canon.Bridge.symMon N;
        Canon.SymmetricMonoidalBicategory.endUnitBraiding (φ.sentence f) (φ.sentence g)).hom ∧
      ∃ q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom (g.comp f))
          (valueBordism φ₀.obj φ₀.hom (f.comp g)),
        φ₀.paragraph p = Class.ofDiffeo q ∧
        (∀ w, q (glueL (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g) w) =
          glueR (valueBordism φ₀.obj φ₀.hom g) (valueBordism φ₀.obj φ₀.hom f) w) ∧
        ∀ w, q (glueR (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g) w) =
          glueL (valueBordism φ₀.obj φ₀.hom g) (valueBordism φ₀.obj φ₀.hom f) w := by
  obtain ⟨p, -, q, hp, -, hq, -, hl⟩ := IsCarried.endUnitBraiding (φ₀ := φ₀) (φ := φ) f g
    (A := (valueBordism φ₀.obj φ₀.hom f).carrier ⊕ (valueBordism φ₀.obj φ₀.hom g).carrier)
    (Sum.elim some fun _ => none) (Sum.elim (fun _ => none) some)
    (fun x => by cases x <;> simp)
  exact ⟨p, hp, q, hq, fun w => Option.some.inj (hl (Sum.inl w)),
    fun w => Option.some.inj (hl (Sum.inr w))⟩

end BordismPresentation
