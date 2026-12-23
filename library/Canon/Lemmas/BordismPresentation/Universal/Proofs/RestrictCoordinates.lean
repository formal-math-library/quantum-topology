/-
The homomorphism given by a model, restricted along the evaluation of a presentation.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Equivalence
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Coarsening
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Normalisation
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Translation

/-!
# Restriction of the homomorphism given by a model

Let `c` be coordinates of a free bicategory `F`, `H` the homomorphism given by a model `φ`, and
`κ` a model in `F` that `H` carries to `φ`. For models `I`, `J` of the translated computad, with
any relations, matching `κ` and `φ`, the restriction of `H` along evaluation in `I` is evaluation
in `J`, on the nose.

* `BordismPresentation.Universal.restrict_homomorphism`: the equality.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v t u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

open Canon.Bridge

attribute [local instance] symMon

section Generic

open Canon.SymmetricMonoidalBicategoryData in
/-- Homomorphism data with equal values, comparisons and cells are equal. -/
theorem data_eq_of_values {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [Canon.SymmetricMonoidalBicategoryData B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    [Canon.SymmetricMonoidalBicategoryData C]
    {X Y : Canon.SymmetricMonoidalHomomorphismData B C} (hobj : ∀ a, X.obj a = Y.obj a)
    (hmap : ∀ {a b : B} (f : a ⟶ b), HEq (X.map f) (Y.map f))
    (hmap₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (X.map₂ η) (Y.map₂ η))
    (hid : ∀ a, HEq (X.mapId a) (Y.mapId a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (X.mapComp f g) (Y.mapComp f g))
    (ht : ∀ a b, HEq (X.tensorComparison a b) (Y.tensorComparison a b))
    (hn : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      HEq (X.tensorComparisonNat f g) (Y.tensorComparisonNat f g))
    (hu : HEq X.unitComparison Y.unitComparison)
    (ha : ∀ a b c, HEq (X.associativityCell a b c) (Y.associativityCell a b c))
    (hl : ∀ a, HEq (X.leftUnitCell a) (Y.leftUnitCell a))
    (hr : ∀ a, HEq (X.rightUnitCell a) (Y.rightUnitCell a))
    (hb : ∀ a b, HEq (X.braidingCell a b) (Y.braidingCell a b)) : X = Y := by
  obtain ⟨⟨⟨⟨⟨o, m⟩, m₂⟩, _, _⟩, i, k, _, _, _, _, _⟩, t, n, e, a, l, r, b⟩ := X
  obtain ⟨⟨⟨⟨⟨o', m'⟩, m₂'⟩, _, _⟩, i', k', _, _, _, _, _⟩, t', n', e', a', l', r', b'⟩ := Y
  obtain rfl : o = o' := funext hobj
  obtain rfl : @m = @m' := funext fun x => funext fun y => funext fun f => eq_of_heq (hmap f)
  obtain rfl : @m₂ = @m₂' := funext fun x => funext fun y => funext fun f => funext fun g =>
    funext fun η => eq_of_heq (hmap₂ η)
  obtain rfl : i = i' := funext fun x => eq_of_heq (hid x)
  obtain rfl : @k = @k' := funext fun x => funext fun y => funext fun z => funext fun f =>
    funext fun g => eq_of_heq (hcomp f g)
  obtain rfl : t = t' := funext fun x => funext fun y => eq_of_heq (ht x y)
  obtain rfl : @n = @n' := funext fun x => funext fun x' => funext fun y => funext fun y' =>
    funext fun f => funext fun g => eq_of_heq (hn f g)
  cases hu
  obtain rfl : a = a' := funext fun x => funext fun y => funext fun z => eq_of_heq (ha x y z)
  obtain rfl : l = l' := funext fun x => eq_of_heq (hl x)
  obtain rfl : r = r' := funext fun x => eq_of_heq (hr x)
  obtain rfl : b = b' := funext fun x => funext fun y => eq_of_heq (hb x y)
  rfl

variable {A : Type u₂} [Bicategory.{w₂, v₂} A]

/-- An equality of 1-cells is the identity of either. -/
theorem eqToIso_heq_refl {x x' y y' : A} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {k : x' ⟶ y'} (h : f = g) (hk : HEq g k) : HEq (eqToIso h) (Iso.refl k) := by
  subst hx hy h hk
  rfl

/-- The unit of the equivalence given by an equality is that of the identity. -/
theorem unitOfEq_heq {X Y : A} (h : X = Y) :
    HEq (unitOfEq h).hom (ρ_ (𝟙 X)).inv := by
  subst h
  rfl

/-- An adjoint equivalence by equalities is an identity. -/
theorem equivalence_heq_id {X Y Z : A} (h : X = Y) (hz : Y = Z) (e : Bicategory.Equivalence X Y)
    (e₁ : e.hom = eqToHom h) (e₂ : e.inv = eqToHom h.symm)
    (e₃ : HEq e.unit.hom (ρ_ (𝟙 X)).inv) : HEq e (Bicategory.Equivalence.id Z) := by
  subst h hz
  obtain ⟨f, g, η, ε, _⟩ := e
  obtain rfl : f = 𝟙 X := e₁
  obtain rfl : g = 𝟙 X := e₂
  exact heq_of_eq (Hom.equivalence_eq (eq_of_heq e₃))

/-- The equivalence given by an equality of objects is an identity. -/
theorem equivalenceOfEq_heq {X Y Z : A} (h : X = Y) (hz : Y = Z) :
    HEq (equivalenceOfEq h) (Bicategory.Equivalence.id Z) := by
  subst h hz
  rfl

/-- A unitor square along equalities is an identity square. -/
theorem squareOfEq_heq {X X' Y Y' Z Z' : A} (h : X = X') (h' : Y = Y') {x : X ⟶ Y} {y : X' ⟶ Y'}
    (e : HEq x y) (hz : X' = Z) (hz' : Y' = Z') {z : Z ⟶ Z'} (he : HEq y z) :
    HEq (squareOfEq h h' e) (Canon.BicatSquare.id z) := by
  subst h h' hz hz' he
  cases e
  rfl

/-- Composites of 1-cells equal along equalities of their ends are equal along them. -/
theorem comp_heq_hom {x x' y y' z z' : A} (hx : x = x') (hy : y = y') (hz : z = z') {f : x ⟶ y}
    {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hx hy hz hf hg
  rfl

/-- Values of a family at equal arguments are equal along the equality. -/
theorem app_heq {α : Sort*} {β : α → Sort*} (f : ∀ x, β x) {x x' : α} (h : x = x') :
    HEq (f x) (f x') := by
  subst h
  rfl

/-- Values of a family at two pairs of equal arguments are equal along the equalities. -/
theorem app_heq₂ {α : Sort*} {β : α → α → Sort*} (f : ∀ x y, β x y) {x x' y y' : α} (h : x = x')
    (h' : y = y') : HEq (f x y) (f x' y') := by
  subst h h'
  rfl

/-- Values of a family at three pairs of equal arguments are equal along the equalities. -/
theorem app_heq₃ {α : Sort*} {β : α → α → α → Sort*} (f : ∀ x y z, β x y z)
    {x x' y y' z z' : α} (h : x = x') (h' : y = y') (h'' : z = z') :
    HEq (f x y z) (f x' y' z') := by
  subst h h' h''
  rfl

end Generic

variable {Q : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  {c : Coordinates Q F} {N : SymMonBicat.{w, v, t}} {φ : Q.Model N}

open Canon.SymmetricMonoidalHomomorphism (idAssociativityCell idLeftUnitCell idRightUnitCell)

namespace Coordinates

/-- The associativity cell at lifts, reversed, is that of the identity at the values. -/
theorem omegaLift_symm {x y z : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lz : c.ObjLift z) (lxy : c.ObjLift (F.monoidal.tensorObj x y))
    (lyz : c.ObjLift (F.monoidal.tensorObj y z))
    (l : c.ObjLift (F.monoidal.tensorObj (F.monoidal.tensorObj x y) z))
    (l' : c.ObjLift (F.monoidal.tensorObj x (F.monoidal.tensorObj y z)))
    (la : c.HomLift l l' (F.monoidal.assocApp x y z)) :
    HEq (omegaLift (φ := φ) lx ly lz lxy lyz l l' la).symm
      (idAssociativityCell (φ.word lx.1) (φ.word ly.1) (φ.word lz.1)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyz = ⟨b.tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨(a.tensor b).tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨a.tensor (b.tensor d), rfl⟩ := Subsingleton.elim _ _
  obtain rfl : la = ⟨symSentence (.assoc a b d), HEq.rfl⟩ := Subsingleton.elim _ _
  refine heq_of_eq (Iso.ext ?_)
  exact Hom.idAssoc_core (N.monoidal.tensorIdIso (φ.word (a.tensor b)) (φ.word d))
    (N.monoidal.tensorIdIso (φ.word a) (φ.word (b.tensor d)))

/-- The left unit cell at lifts, reversed, is that of the identity at the values. -/
theorem gammaLift_symm {x : F.carrier} (lu : c.ObjLift F.monoidal.tensorUnit.unit)
    (lx : c.ObjLift x) (l : c.ObjLift (F.monoidal.tensorObj F.monoidal.tensorUnit.unit x))
    (ll : c.HomLift l lx (F.monoidal.tensorUnit.lApp x)) :
    HEq (gammaLift (φ := φ) lu lx l ll).symm (idLeftUnitCell (φ.word lx.1)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨FreeMonoidalCategory.tensor .unit a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : ll = ⟨symSentence (.leftUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  exact heq_of_eq (Iso.ext
    (Hom.idLeft_core (N.monoidal.tensorIdIso N.monoidal.tensorUnit.unit (φ.word a))))

/-- The image of the unit of a right unitor adjunction is that at the value. -/
theorem mapUnit_lift {x : F.carrier} (lx : c.ObjLift x)
    (l : c.ObjLift (F.monoidal.tensorObj x F.monoidal.tensorUnit.unit))
    (lr : c.HomLift l lx (F.monoidal.tensorUnit.rApp x))
    (lr' : c.HomLift lx l (F.monoidal.tensorUnit.rInvApp x))
    (li : c.HomLift l l (𝟙 (F.monoidal.tensorObj x F.monoidal.tensorUnit.unit)))
    (lc : c.HomLift l l (F.monoidal.tensorUnit.rApp x ≫ F.monoidal.tensorUnit.rInvApp x)) :
    HEq (eqToHom (c.sentence_idLift φ l li).symm ≫
        c.liftValue φ li lc (F.monoidal.tensorUnit.rAdjunction x).unit ≫
          eqToHom (c.sentence_compLift φ lr lr' lc))
      (N.monoidal.tensorUnit.rAdjunction (φ.word lx.1)).unit := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : l = ⟨a.tensor .unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lr = ⟨invSentence (.rightUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lr' = ⟨symSentence (.rightUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : li = ⟨idSentence (a.tensor .unit), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lc = ⟨(symSentence (.rightUnitor a)).comp (invSentence (.rightUnitor a)),
      HEq.rfl⟩ := Subsingleton.elim _ _
  refine heq_of_eq ((Category.id_comp _).trans ((Category.comp_id _).trans ?_))
  exact (c.correspondsIso_rightUnitorUnit φ a).1.value_eq

/-- A cell whose inverse is the transpose of the right unit cell at lifts is the right unit cell
of the identity at the values. -/
theorem deltaLift_transpose {x : F.carrier} (lu : c.ObjLift F.monoidal.tensorUnit.unit)
    (lx : c.ObjLift x) (l : c.ObjLift (F.monoidal.tensorObj x F.monoidal.tensorUnit.unit))
    (lr : c.HomLift l lx (F.monoidal.tensorUnit.rApp x))
    (lr' : c.HomLift lx l (F.monoidal.tensorUnit.rInvApp x))
    (al : φ.sentence lr.1 ⊣ φ.sentence lr'.1)
    (hal : HEq al.unit (N.monoidal.tensorUnit.rAdjunction (φ.word lx.1)).unit)
    (e : φ.sentence lr'.1 ≅ N.monoidal.tensorUnit.rInvApp (φ.word lx.1) ≫
      N.monoidal.tensorHom (𝟙 (φ.word lx.1)) (equivalenceOfEq (word_unitLift (φ := φ) lu)).hom ≫
        eqToHom (word_tensorLift lx lu l))
    (he : e.inv = PrintedUnitAxiom.transpose (N.monoidal.tensorUnit.rAdjunction (φ.word lx.1)) al
        ((α_ _ _ _).hom ≫ (deltaLift (φ := φ) lu lx l lr).hom)) :
    HEq e (idRightUnitCell (φ.word lx.1)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨a.tensor .unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lr = ⟨invSentence (.rightUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lr' = ⟨symSentence (.rightUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  exact heq_of_eq (Iso.ext_inv (he.trans (Hom.idRight_core
    (N.monoidal.tensorUnit.rAdjunction (φ.word a)) al (eq_of_heq hal)
    (N.monoidal.tensorIdIso (φ.word a) N.monoidal.tensorUnit.unit))))

/-- The braiding cell at lifts, reversed, is that of the identity at the values. -/
theorem braidLift_symm {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lxy : c.ObjLift (F.monoidal.tensorObj x y)) (lyx : c.ObjLift (F.monoidal.tensorObj y x))
    (lb : c.HomLift lxy lyx (F.sylleptic.braiding.bApp x y)) :
    HEq (braidLift (φ := φ) lx ly lxy lyx lb).symm
      (λ_ (N.sylleptic.braiding.bApp (φ.word lx.1) (φ.word ly.1)) ≪≫
        (ρ_ (N.sylleptic.braiding.bApp (φ.word lx.1) (φ.word ly.1))).symm) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyx = ⟨b.tensor a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lb = ⟨symSentence (.braid a b), HEq.rfl⟩ := Subsingleton.elim _ _
  exact heq_of_eq (Iso.ext rfl)

end Coordinates

open Canon.SymmetricMonoidalPresentation.Free

set_option maxHeartbeats 1000000 in
-- The fields of the two data are compared by unfolding restriction and evaluation.
/-- The homomorphism given by a model `φ`, restricted along evaluation in a model matching one
which it carries to `φ`, is evaluation in the model matching `φ`. -/
theorem restrict_homomorphism {κ : Q.Model F}
    (h : CarriesComposites (c.homomorphism φ) κ φ)
    {R : ∀ {a b : Canon.SymmetricMonoidalComputad.Word (translatedComputad Q).freePresentation.Obj}
      {f g :
        Canon.SymmetricMonoidalComputad.Sentence (translatedComputad Q).freePresentation.Hom a b},
      (translatedComputad Q).freePresentation.toSymmetricMonoidalComputad.Paragraph f g →
        (translatedComputad Q).freePresentation.toSymmetricMonoidalComputad.Paragraph f g → Prop}
    {I : (withRelations (translatedComputad Q).freePresentation R).Model F.carrier}
    {J : (withRelations (translatedComputad Q).freePresentation R).Model N.carrier}
    (hI : Matches id (translatedHom Q) (translatedCell Q) κ I)
    (hJ : Matches id (translatedHom Q) (translatedCell Q) φ J) :
    restrict I (Hom.hom (c.homomorphism φ)) = evalHomomorphism J := by
  let H := c.homomorphism φ
  have ho : ∀ A, H.obj (I.evalObj A) = J.evalObj A := fun A => by
    obtain ⟨a, rfl⟩ := translatedWord_bijective.2 A
    exact ((congrArg H.obj (toWord_eval id I.toInterpretation κ.obj hI.obj a).symm).trans
      (h.word a)).trans (toWord_eval id J.toInterpretation φ.obj hJ.obj a)
  have hm : ∀ {A B} (f : Canon.SymmetricMonoidalComputad.Sentence (TranslatedHom Q) A B),
      HEq (H.map (I.evalHom f)) (J.evalHom f) := fun {A B} f => by
    obtain ⟨a, rfl⟩ := translatedWord_bijective.2 A
    obtain ⟨b, rfl⟩ := translatedWord_bijective.2 B
    obtain ⟨s, rfl⟩ := (translatedSentence_bijective a b).2 f
    exact ((map_heq_of_heq H.toPseudofunctor
      (toWord_eval id I.toInterpretation κ.obj hI.obj a).symm
      (toWord_eval id I.toInterpretation κ.obj hI.obj b).symm (hI.sentence s).symm).trans
        (map_normHom h s)).trans (hJ.sentence s)
  have hd : restrictData I
      (Hom.homData (c.homomorphism φ).toSyllepticMonoidalHomomorphismData) = evalData J := by
    refine data_eq_of_values (fun a => ho a.word) (fun f => hm f) (fun {a b f g} η => ?_)
      (fun a => ?_) (fun {a b d} f g => ?_) (fun a b => ?_) (fun {a a' b b'} f g => ?_) ?_
      (fun a b d => ?_) (fun a => ?_) (fun a => ?_) (fun a b => ?_)
    · obtain ⟨A⟩ := a
      obtain ⟨B⟩ := b
      obtain ⟨a, rfl⟩ := translatedWord_bijective.2 A
      obtain ⟨b, rfl⟩ := translatedWord_bijective.2 B
      obtain ⟨s, rfl⟩ := (translatedSentence_bijective a b).2 f
      obtain ⟨r, rfl⟩ := (translatedSentence_bijective a b).2 g
      induction η using Quotient.inductionOn with | _ x => ?_
      obtain ⟨p, hp⟩ := exists_toParagraph
        (P' := withRelations (translatedComputad Q).freePresentation R) translatedWord_bijective
        translatedSentence_bijective (h₂ := translatedCell Q)
        (fun η => by cases η with | mk x => exact isImage_translate x) (f := s) (g := r) x
      change HEq (H.map₂ (evalCell I (cellMk x))) (evalCell J (cellMk x))
      refine (heq_of_eq (congrArg (fun z => H.map₂ (evalCell I z)) hp)).trans (HEq.trans ?_
        (heq_of_eq (congrArg (evalCell J) hp).symm))
      exact ((map₂_heq_of_heq H.toPseudofunctor
        (toWord_eval id I.toInterpretation κ.obj hI.obj a).symm
        (toWord_eval id I.toInterpretation κ.obj hI.obj b).symm (hI.sentence s).symm
        (hI.sentence r).symm (hI.paragraph p).symm).trans
          (map₂_normCell h p)).trans (hJ.paragraph p)
    · exact eqToIso_heq_refl (ho a.word) (ho a.word) _
        (app_heq (fun x : N.carrier => 𝟙 x) (ho a.word))
    · exact eqToIso_heq_refl (ho a.word) (ho d.word) _ (by
        exact comp_heq_hom (ho a.word) (ho b.word) (ho d.word) (hm f) (hm g))
    · exact equivalence_heq_id (Coordinates.word_tensorLift (φ := φ) (c.objLift (I.evalObj a.word))
        (c.objLift (I.evalObj b.word)) (c.objLift _)) (ho (.tensor a.word b.word)) _ rfl rfl
        (unitOfEq_heq _)
    · exact squareOfEq_heq _ _ _ (ho (.tensor a.word b.word)) (ho (.tensor a'.word b'.word))
        (hm (.tensor f g))
    · exact equivalenceOfEq_heq _ (ho .unit)
    · refine (Coordinates.omegaLift_symm _ _ _ _ _ _ _ _).trans ?_
      exact app_heq₃ (fun x y z : N.carrier => idAssociativityCell x y z) (ho a.word) (ho b.word)
        (ho d.word)
    · refine (Coordinates.gammaLift_symm _ _ _ _).trans ?_
      exact app_heq (fun x : N.carrier => idLeftUnitCell x) (ho a.word)
    · refine HEq.trans ?_ (app_heq (fun x : N.carrier => idRightUnitCell x) (ho a.word))
      let x : F.carrier := I.evalObj a.word
      exact Coordinates.deltaLift_transpose (c.objLift _) (c.objLift x) (c.objLift _)
        (c.homLift _ _ _) (c.homLift _ _ _)
        (H.mapAdjunction (F.monoidal.tensorUnit.rAdjunction x))
        (Coordinates.mapUnit_lift (c.objLift x) (c.objLift _) (c.homLift _ _ _) (c.homLift _ _ _)
          (c.homLift _ _ _) (c.homLift _ _ _)) _
        (MonoidalHomomorphismData.δFig_inv H.toMonoidalHomomorphismData x)
    · refine (Coordinates.braidLift_symm _ _ _ _ _).trans ?_
      exact app_heq₂ (fun x y : N.carrier => λ_ (N.sylleptic.braiding.bApp x y) ≪≫
        (ρ_ (N.sylleptic.braiding.bApp x y)).symm) (ho a.word) (ho b.word)
  have key : ∀ X Y : Canon.SymmetricMonoidalHomomorphism
      (withRelations (translatedComputad Q).freePresentation R).Free N.carrier,
      X.toSymmetricMonoidalHomomorphismData = Y.toSymmetricMonoidalHomomorphismData → X = Y := by
    rintro ⟨X, _⟩ ⟨Y, _⟩ (rfl : X = Y)
    rfl
  exact key _ _ hd

end BordismPresentation.Universal
