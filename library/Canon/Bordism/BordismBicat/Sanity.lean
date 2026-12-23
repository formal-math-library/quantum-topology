/-
Tests of the oriented bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.Monoidal
import Canon.Bordism.Category.Sanity
import Canon.Bordism.TwoClass.Sanity
import Canon.Bordism.PositivePoint
import Canon.Bordism.Circle
import Canon.Bordism.Bend
import Canon.Bordism.CobBicat.Sanity
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.Oriented.MarkCells
import Canon.Lemmas.Bordism.SignedCountInvariant

/-!
# Tests of the oriented bordism bicategory

The cells of the three levels are the closed oriented manifolds, the oriented bordisms and the
classes of oriented bordisms between bordisms, composed by the two gluings; not all of them are
invertible, so they are not only diffeomorphisms of bordisms.  The monoidal product is the disjoint union on all
three levels, the unit is the empty manifold, and up to equivalence of bordisms composition and
the components of the associator, the unitors and the braiding are those of the symmetric monoidal
category of oriented bordisms.  The 1-endomorphisms of the unit are the closed manifolds of the
next dimension, and 2-morphisms between them without points are the closed manifolds of the top
dimension, up to orientation-preserving diffeomorphism.

In dimensions 0, 1, 2 the objects are finite and two positive points bound nothing, in dimensions
1, 2, 3 the circle is an object.  In a product the
first factor is the left summand: the left point of the product of the positive and the negative
point is positive.  The braiding is not an identity and not all 2-morphisms are identities.  The naturality
and coherence 2-morphisms are mapping cylinders.
-/

namespace BordismB.BordismBicatSanity

open CategoryTheory Bicategory Oriented BordismB.TwoBordism
open scoped Manifold ContDiff CategoryTheory.Prod

noncomputable section

variable {m : ℕ}

/-- A closed oriented manifold as an object. -/
abbrev obj (M : ClosedOrientedManifold m) : (BordismBicat m).carrier :=
  CobBicat.of M

/-! ### The cells and their compositions -/

/-- Every object is a closed oriented manifold and every closed oriented manifold is one. -/
theorem bijective_as (m : ℕ) :
    Function.Bijective (CobBicat.as : (BordismBicat m).carrier → ClosedOrientedManifold m) :=
  ⟨fun _ _ h => h, fun M => ⟨obj M, rfl⟩⟩

/-- The 1-morphisms are the oriented bordisms. -/
theorem nonempty_equiv_hom (M N : ClosedOrientedManifold m) :
    Nonempty ((obj M ⟶ obj N) ≃ BordismB M N) :=
  ⟨⟨fun f => f, fun f => f, fun _ => rfl, fun _ => rfl⟩⟩

/-- Every 2-morphism is the class of a bordism between bordisms. -/
theorem exists_mk_eq (M N : ClosedOrientedManifold m) (f g : obj M ⟶ obj N) (η : f ⟶ g) :
    ∃ W : TwoBordism (M := M) (N := N) f g, TwoBordism.Class.mk W = η :=
  TwoBordism.Class.exists_rep η

/-- Two bordisms give one 2-morphism exactly when they are equivalent relative to the
boundary. -/
theorem mk_eq_mk_iff (M N : ClosedOrientedManifold m) (f g : obj M ⟶ obj N)
    (W W' : TwoBordism (M := M) (N := N) f g) :
    @Eq (f ⟶ g) (TwoBordism.Class.mk W) (TwoBordism.Class.mk W') ↔ W.Equiv W' :=
  TwoBordism.Class.mk_eq_mk_iff

/-- On classes the composite of 1-morphisms is that of the bordism category. -/
theorem mk_comp {M N P : ClosedOrientedManifold m} (f : obj M ⟶ obj N) (g : obj N ⟶ obj P) :
    Hom.mk (f ≫ g) = (Hom.mk f).comp (Hom.mk g) :=
  (Hom.comp_eq_of_isComp ⟨f, g, glue f g, glueL f g, glueR f g, rfl, rfl, rfl,
    isGluing_glue f g⟩).symm

/-- The 2-morphisms are all classes of bordisms between bordisms, in dimension `m + 2`. -/
theorem nonempty_equiv_hom₂ {M N : ClosedOrientedManifold m} (f g : obj M ⟶ obj N) :
    Nonempty ((f ⟶ g) ≃ TwoBordism.Class (M := M) (N := N) f g) :=
  ⟨_root_.Equiv.refl _⟩

/-- Not every 2-morphism is a mapping cylinder: some are not invertible. -/
theorem exists_not_isIso (m : ℕ) :
    ∃ (X : (BordismBicat m).carrier) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso η :=
  Oriented.CobBicat.Sanity.exists_not_isIso m

/-- The vertical composite of two classes is the class of every gluing of two representatives
along the middle bordism, the first one below. -/
theorem mk_comp_mk_eq_of_isVerticalGluing {M N : ClosedOrientedManifold m}
    {f g h : obj M ⟶ obj N} {W : TwoBordism (M := M) (N := N) f g}
    {W' : TwoBordism (M := M) (N := N) g h} {V : TwoBordism (M := M) (N := N) f h}
    {j : W.carrier → V.carrier} {j' : W'.carrier → V.carrier}
    (hV : IsVerticalGluing W W' V j j') :
    @Eq (f ⟶ h) ((TwoBordism.Class.mk W : f ⟶ g) ≫ (TwoBordism.Class.mk W' : g ⟶ h))
      (TwoBordism.Class.mk V) :=
  Oriented.CobBicat.Sanity.mk_comp_mk_eq_of_isVerticalGluing hV

/-- The horizontal composite of two classes is the class of every gluing of two representatives
along the cylinder over the middle manifold. -/
theorem mk_whiskers_eq_of_isHorizontalGluing {M N P : ClosedOrientedManifold m}
    {f f' : obj M ⟶ obj N} {g g' : obj N ⟶ obj P} {W : TwoBordism (M := M) (N := N) f f'}
    {W' : TwoBordism (M := N) (N := P) g g'}
    {V : TwoBordism (M := M) (N := P) (f ≫ g) (f' ≫ g')} {j : W.carrier → V.carrier}
    {j' : W'.carrier → V.carrier}
    (hV : IsHorizontalGluing W W' V (glueL f g) (glueR f g) (glueL f' g') (glueR f' g') j j') :
    @Eq (f ≫ g ⟶ f' ≫ g') (Bicategory.whiskerRight (TwoBordism.Class.mk W : f ⟶ f') g ≫
        Bicategory.whiskerLeft f' (TwoBordism.Class.mk W' : g ⟶ g'))
      (TwoBordism.Class.mk V) :=
  Oriented.CobBicat.Sanity.mk_whisker_eq_of_isHorizontalGluing hV

/-- The identity of an object is the cylinder. -/
theorem id_eq_cylinder (M : ClosedOrientedManifold m) : 𝟙 (obj M) = cylinder M :=
  rfl

/-- The identity of a 1-morphism is the class of the cylinder over it. -/
theorem id₂_eq_class_id {M N : ClosedOrientedManifold m} (W : obj M ⟶ obj N) :
    𝟙 W = TwoBordism.Class.id W :=
  rfl

/-! ### The symmetric monoidal structure -/

/-- The unit is empty. -/
theorem isEmpty_unit (m : ℕ) :
    IsEmpty (CobBicat.as (BordismBicat m).monoidal.tensorUnit.unit).carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty m).carrier)

/-- The product of objects is the disjoint union, first factor on the left. -/
theorem tensorObj_eq (M N : ClosedOrientedManifold m) :
    (BordismBicat m).monoidal.tensorObj (obj M) (obj N) = obj (M.sum N) :=
  rfl

/-- The product of 1-morphisms is the disjoint union. -/
theorem tensorHom_eq {M M' N N' : ClosedOrientedManifold m} (f : obj M ⟶ obj M')
    (g : obj N ⟶ obj N') :
    (BordismBicat m).monoidal.tensorHom f g =
      (BordismB.sum f g : BordismB (M.sum N) (M'.sum N')) :=
  rfl

/-- The product of 2-morphisms is the disjoint union. -/
theorem map₂_mk {M M' N N' : ClosedOrientedManifold m} {f f' : BordismB M M'}
    {g g' : BordismB N N'} (W : TwoBordism f f') (W' : TwoBordism g g') :
    (BordismBicat m).monoidal.tensor.map₂ (a := (obj M, obj N)) (b := (obj M', obj N'))
        (f := f ×ₘ g) (g := f' ×ₘ g') (TwoBordism.Class.mk W ×ₘ TwoBordism.Class.mk W') =
      TwoBordism.Class.mk (W.sum W') :=
  TwoBordism.Class.sum_mk W W'

/-- The braiding at two manifolds is the cylinder read through the exchange of summands. -/
theorem bApp_eq (M N : ClosedOrientedManifold m) :
    (BordismBicat m).symmetric.braiding.bApp (obj M) (obj N) =
      BordismB.ofDiffeo (ClosedOrientedManifold.sumComm M N)
        (ClosedOrientedManifold.preserves_sumComm M N) :=
  rfl

/-- The associator at three manifolds is the cylinder read through the regrouping. -/
theorem assocApp_eq (M N P : ClosedOrientedManifold m) :
    (BordismBicat m).monoidal.assocApp (obj M) (obj N) (obj P) =
      BordismB.ofDiffeo (ClosedOrientedManifold.sumAssoc M N P)
        (CobBicat.Tight.sumAssoc (CobBicat.of M) (CobBicat.of N) (CobBicat.of P)).2 :=
  rfl

open MonoidalCategory ClosedOrientedManifold in
/-- On classes the braiding is that of the bordism category. -/
theorem mk_bApp (M N : ClosedOrientedManifold m) :
    (Hom.mk ((BordismBicat m).symmetric.braiding.bApp (obj M) (obj N)) : M ⊗ N ⟶ N ⊗ M) =
      (β_ M N).hom :=
  rfl

open MonoidalCategory ClosedOrientedManifold in
/-- On classes the associator is that of the bordism category. -/
theorem mk_assocApp (M N P : ClosedOrientedManifold m) :
    (Hom.mk ((BordismBicat m).monoidal.assocApp (obj M) (obj N) (obj P)) :
        (M ⊗ N) ⊗ P ⟶ M ⊗ (N ⊗ P)) = (α_ M N P).hom :=
  rfl

open MonoidalCategory ClosedOrientedManifold in
/-- On classes the left unitor is that of the bordism category. -/
theorem mk_lApp (M : ClosedOrientedManifold m) :
    (Hom.mk ((BordismBicat m).monoidal.tensorUnit.lApp (obj M)) : 𝟙_ _ ⊗ M ⟶ M) =
      (λ_ M).hom :=
  rfl

open MonoidalCategory ClosedOrientedManifold in
/-- On classes the right unitor is that of the bordism category. -/
theorem mk_rApp (M : ClosedOrientedManifold m) :
    (Hom.mk ((BordismBicat m).monoidal.tensorUnit.rApp (obj M)) : M ⊗ 𝟙_ _ ⟶ M) =
      (ρ_ M).hom :=
  rfl

/-- The tensorator is the mapping cylinder of the isomorphism of gluings which respects pieces
and summands. -/
theorem tensorator_hom_eq {M N P M' N' P' : ClosedOrientedManifold m} (f : obj M ⟶ obj N)
    (g : obj N ⟶ obj P) (f' : obj M' ⟶ obj N') (g' : obj N' ⟶ obj P') :
    (tensorator (BordismBicat m).monoidal.tensor f g f' g').hom =
      TwoBordism.Class.ofDiffeo (sumGlueDiffeo f f' g g') :=
  rfl

/-- The braiding of a nonempty manifold with itself is not equivalent to the identity. -/
theorem not_bApp_equiv_cylinder (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    ¬ BordismB.Equiv ((BordismBicat m).symmetric.braiding.bApp (obj M) (obj M))
      (cylinder (M.sum M)) := fun h =>
  ClosedOrientedManifold.braiding_hom_ne_id M ((mk_bApp M M).symm.trans (Hom.mk_eq_mk_iff.2 h))

/-- Some object is braided with itself by another bordism than the identity. -/
theorem exists_bApp_ne_id :
    ∀ m : ℕ, ∃ X : (BordismBicat m).carrier,
      (BordismBicat m).symmetric.braiding.bApp X X ≠ 𝟙 _ := by
  intro m
  have : Nonempty (unitSphere m).carrier := nonempty_unitSphere m
  exact ⟨obj (unitSphere m), fun h =>
    not_bApp_equiv_cylinder (unitSphere m) (h ▸ BordismB.Equiv.refl _)⟩

/-- There are 2-morphisms other than identities. -/
theorem exists_hom₂_ne_id :
    ∀ m : ℕ, ∃ (X : (BordismBicat m).carrier) (f : X ⟶ X) (η : f ⟶ f), η ≠ 𝟙 f := by
  intro m
  have : Nonempty (sphere m).carrier := nonempty_sphere_carrier m
  exact ⟨obj ((ClosedOrientedManifold.empty m).sum (ClosedOrientedManifold.empty m)),
    (sphere m).sum (sphere m), TwoBordism.Class.mk (swapCylinder (sphere m)),
    TwoClassSanity.mk_swapCylinder_ne_id (sphere m)⟩

/-! ### Endomorphisms of the unit -/

/-- The 1-endomorphisms of the unit are the closed oriented manifolds of dimension `m + 1`, as
bordisms between empty manifolds. -/
theorem nonempty_equiv_end_unit (m : ℕ) :
    Nonempty (((BordismBicat m).monoidal.tensorUnit.unit ⟶
        (BordismBicat m).monoidal.tensorUnit.unit) ≃
      BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)) :=
  ⟨⟨fun f => f, fun f => f, fun _ => rfl, fun _ => rfl⟩⟩

/-- Between 1-morphisms without points the 2-morphisms are the closed manifolds of dimension
`m + 2`, up to orientation-preserving diffeomorphism. -/
theorem mk₂_eq_mk₂_iff_closed {M N : ClosedOrientedManifold m} (f g : BordismB M N)
    [IsEmpty f.carrier] [IsEmpty g.carrier] (W W' : TwoBordism f g) :
    @Eq (@Quiver.Hom (obj M ⟶ obj N) _ f g) (TwoBordism.Class.mk W) (TwoBordism.Class.mk W') ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ :=
  TwoClassSanity.mk_eq_mk_iff_of_isEmpty W W'

/-! ### The naturality and coherence 2-morphisms -/

section Cells

open Oriented.CobBicat

/-- The 2-morphism of a square is made from any isomorphism of bordisms with the values of its
diffeomorphism. -/
theorem squareCell_eq_cell {X X' Y Y' : CobBicat m} {φ : Tight X X'} {ψ : Tight Y Y'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e)
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) (hp : ∀ x, p x = e x) :
    squareCell e h = cell φ ψ p :=
  congrArg (cell φ ψ) (CollarDiffeo.ext (p := squareDiffeo (isCellMap_of_isOver h)) (q := p)
    fun x => ((squareDiffeo_apply (isCellMap_of_isOver h) x).trans (hp x).symm))

/-- The naturality 2-morphism of the braiding is the mapping cylinder of the exchange of the two
bordisms, between the composites with the exchanges of their ends. -/
theorem bNat_eq {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : CollarDiffeo (BordismB.readOut (homSum f g) (Tight.sumComm X' Y'))
      (BordismB.readIn (homSum g f) (Tight.sumComm X Y)))
    (hp : ∀ x, p x = sumCommBordism f g x) :
    ((BordismBicat m).symmetric.braiding.bNat f g).hom ≫
        (inUnit (Tight.sumComm X Y) (homSum g f)).hom =
      (outUnit (Tight.sumComm X' Y') (homSum f g)).hom ≫ Class.ofDiffeo p := by
  have e : squareCell (φ := Tight.sumComm X Y) (ψ := Tight.sumComm X' Y') (sumCommBordism f g)
        (isOver_sumCommBordism f g) =
      cell (Tight.sumComm X Y) (Tight.sumComm X' Y') p :=
    squareCell_eq_cell _ _ p hp
  change (squareCell (φ := Tight.sumComm X Y) (ψ := Tight.sumComm X' Y') (sumCommBordism f g)
        (isOver_sumCommBordism f g)).hom ≫ _ = _
  rw [e]
  simp only [cell, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The naturality 2-morphism of the associator is the mapping cylinder of the regrouping of the
three bordisms, between the composites with the regroupings of their ends. -/
theorem assocNat_eq {X X' Y Y' Z Z' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (p : CollarDiffeo
      (BordismB.readOut (homSum (homSum f g) h) (Tight.sumAssoc X' Y' Z'))
      (BordismB.readIn (homSum f (homSum g h)) (Tight.sumAssoc X Y Z)))
    (hp : ∀ x, p x = sumAssocBordism f g h x) :
    ((BordismBicat m).monoidal.assocNat f g h).hom ≫
        (inUnit (Tight.sumAssoc X Y Z) (homSum f (homSum g h))).hom =
      (outUnit (Tight.sumAssoc X' Y' Z') (homSum (homSum f g) h)).hom ≫
        Class.ofDiffeo p := by
  have e : squareCell (φ := Tight.sumAssoc X Y Z) (ψ := Tight.sumAssoc X' Y' Z') (sumAssocBordism f g h)
        (isOver_sumAssocBordism f g h) =
      cell (Tight.sumAssoc X Y Z) (Tight.sumAssoc X' Y' Z') p :=
    squareCell_eq_cell _ _ p hp
  change (squareCell (φ := Tight.sumAssoc X Y Z) (ψ := Tight.sumAssoc X' Y' Z') (sumAssocBordism f g h)
        (isOver_sumAssocBordism f g h)).hom ≫ _ = _
  rw [e]
  simp only [cell, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The naturality 2-morphism of the left unitor is the mapping cylinder of the map which forgets
the empty summand, between the composites with the corresponding maps of the ends. -/
theorem lNat_eq {X X' : CobBicat m} (f : X ⟶ X')
    (p : CollarDiffeo (BordismB.readOut (homSum (𝟙 (emptyObj m)) f) (Tight.emptySum X'))
      (BordismB.readIn f (Tight.emptySum X)))
    (hp : ∀ x, p (Sum.inr x) = x) :
    ((BordismBicat m).monoidal.tensorUnit.lNat (X := (show (BordismBicat m).carrier from X))
        (X' := (show (BordismBicat m).carrier from X')) f).hom ≫ (inUnit (Tight.emptySum X) f).hom =
      (outUnit (Tight.emptySum X') (homSum (𝟙 (emptyObj m)) f)).hom ≫ Class.ofDiffeo p := by
  have := isEmpty_id_emptyObj m
  have e : squareCell (φ := Tight.emptySum X) (ψ := Tight.emptySum X') (emptyHomSum f)
        (isOver_emptyHomSum f) =
      cell (Tight.emptySum X) (Tight.emptySum X') p :=
    squareCell_eq_cell _ _ p fun x => by
      rcases x with x | x
      · exact isEmptyElim x
      · exact hp x
  change (squareCell (φ := Tight.emptySum X) (ψ := Tight.emptySum X') (emptyHomSum f)
        (isOver_emptyHomSum f)).hom ≫ _ = _
  rw [e]
  simp only [cell, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The naturality 2-morphism of the right unitor is the mapping cylinder of the map which
forgets the empty summand, between the composites with the corresponding maps of the ends. -/
theorem rNat_eq {X X' : CobBicat m} (f : X ⟶ X')
    (p : CollarDiffeo (BordismB.readOut (homSum f (𝟙 (emptyObj m))) (Tight.sumEmpty X'))
      (BordismB.readIn f (Tight.sumEmpty X)))
    (hp : ∀ x, p (Sum.inl x) = x) :
    ((BordismBicat m).monoidal.tensorUnit.rNat (X := (show (BordismBicat m).carrier from X))
        (X' := (show (BordismBicat m).carrier from X')) f).hom ≫ (inUnit (Tight.sumEmpty X) f).hom =
      (outUnit (Tight.sumEmpty X') (homSum f (𝟙 (emptyObj m)))).hom ≫ Class.ofDiffeo p := by
  have := isEmpty_id_emptyObj m
  have e : squareCell (φ := Tight.sumEmpty X) (ψ := Tight.sumEmpty X') (homSumEmpty f)
        (isOver_homSumEmpty f) =
      cell (Tight.sumEmpty X) (Tight.sumEmpty X') p :=
    squareCell_eq_cell _ _ p fun x => by
      rcases x with x | x
      · exact hp x
      · exact isEmptyElim x
  change (squareCell (φ := Tight.sumEmpty X) (ψ := Tight.sumEmpty X') (homSumEmpty f)
        (isOver_homSumEmpty f)).hom ≫ _ = _
  rw [e]
  simp only [cell, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The syllepsis is the mapping cylinder of the identity of the cylinder. -/
theorem syllepsis_eq (M N : ClosedOrientedManifold m) :
    ∃ p : CollarDiffeo ((BordismBicat m).symmetric.braiding.bApp (obj M) (obj N))
        ((BordismBicat m).symmetric.braiding.bInvApp (obj N) (obj M)),
      ((BordismBicat m).symmetric.syllepsis.app (obj M) (obj N)).hom = Class.ofDiffeo p ∧
        ∀ x, p.toDiffeomorph x = x := by
  refine ⟨companionCast ((symMonCompanions m).symm_app (obj M) (obj N)), ?_,
    fun x => companionCast_apply _ x⟩
  refine Eq.trans ?_ (eqToHom_companion ((symMonCompanions m).symm_app (obj M) (obj N)))
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The pentagonator is a mapping cylinder between the two composites of cylinders. -/
theorem pentagonator_eq (A B C D : CobBicat m) :
    ∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).monoidal.pentagonator.app A B C D).hom = Class.ofDiffeo p :=
  exists_ofDiffeo_compareMarks (h := (monoidalCompanions m).pentagon_app A B C D)
    (exists_ofDiffeo_markComp (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_refl _))
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))))
    (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))

/-- The three 2-unitors are mapping cylinders. -/
theorem twoUnitors_eq (A B : CobBicat m) :
    (∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).monoidal.twoUnitors.leftApp A B).hom = Class.ofDiffeo p) ∧
    (∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).monoidal.twoUnitors.middleApp A B).hom = Class.ofDiffeo p) ∧
    ∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).monoidal.twoUnitors.rightApp A B).hom = Class.ofDiffeo p :=
  ⟨exists_ofDiffeo_compareMarks (h := (monoidalCompanions m).left_triangle_app A B)
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))
      (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)),
    exists_ofDiffeo_compareMarks (h := (monoidalCompanions m).middle_triangle_app A B)
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)))
      (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)),
    exists_ofDiffeo_compareMarks (h := (monoidalCompanions m).right_triangle_app A B)
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)))
      (exists_ofDiffeo_refl _)⟩

/-- The two hexagonators are mapping cylinders. -/
theorem hexagonators_eq (A B C : CobBicat m) :
    (∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).symmetric.hexagonators.hexR A B C).hom = Class.ofDiffeo p) ∧
    ∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).symmetric.hexagonators.hexS A B C).hom = Class.ofDiffeo p :=
  ⟨exists_ofDiffeo_compareMarks (h := (symMonCompanions m).hexR_app A B C)
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)))
      (exists_ofDiffeo_markComp
        (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))
        (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
          (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)))),
    exists_ofDiffeo_compareMarks (h := (symMonCompanions m).hexS_app A B C)
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)))
      (exists_ofDiffeo_markComp
        (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))
        (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
          (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))))⟩

end Cells

/-! ### Dimensions 0, 1, 2 and 1, 2, 3 -/

open Classical in
/-- In dimensions 0, 1, 2 some object has no 1-morphism from its square to the unit: two
positive points bound nothing. -/
theorem exists_isEmpty_hom_tensor_self_unit :
    ∃ X : (BordismBicat 0).carrier,
      IsEmpty ((BordismBicat 0).monoidal.tensorObj X X ⟶
        (BordismBicat 0).monoidal.tensorUnit.unit) := by
  refine ⟨obj point, ⟨fun W => ?_⟩⟩
  have e := finsum_sign_eq_of_bordism (M := point.sum point)
    (N := ClosedOrientedManifold.empty 0) W
  have u : Unique point.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  have hp : point.orientation.toFun default = (Manifold.Orientation.euclidean 0).toFun 0 :=
    congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  let : Fintype (point.sum point).carrier :=
    inferInstanceAs (Fintype (point.carrier ⊕ point.carrier))
  rw [finsum_of_isEmpty (α := (ClosedOrientedManifold.empty 0).carrier),
    finsum_eq_sum_of_fintype] at e
  change (∑ x : point.carrier ⊕ point.carrier, _) = (0 : ℤ) at e
  rw [Fintype.sum_sum_type] at e
  have hl : (point.sum point).orientation.toFun (Sum.inl default) =
      (Manifold.Orientation.euclidean 0).toFun 0 := hp
  have hr : (point.sum point).orientation.toFun (Sum.inr default) =
      (Manifold.Orientation.euclidean 0).toFun 0 := hp
  simp only [Fintype.sum_unique] at e
  rw [if_pos hl, if_pos hr] at e
  exact absurd e (by decide)

/-- In dimensions 0, 1, 2 the left point of the product of the positive and the negative point
is positive. -/
theorem tensorObj_inl_dimZero :
    (ClosedOrientedManifold.orientation (CobBicat.as
        ((BordismBicat 0).monoidal.tensorObj (obj point) (obj negPoint)))).toFun
        (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))) =
      (Manifold.Orientation.euclidean 0).toFun 0 :=
  rfl

/-- In dimensions 0, 1, 2 every object is a finite set of points. -/
theorem finite_obj_dimZero :
    ∀ X : (BordismBicat 0).carrier, Finite (CobBicat.as X).carrier := fun X =>
  Manifold.finite_of_chartedSpace_euclidean_zero (CobBicat.as X).carrier

/-- In dimensions 1, 2, 3 an object is infinite: the circle. -/
theorem exists_infinite_obj_dimThree :
    ∃ X : (BordismBicat 1).carrier, Infinite (CobBicat.as X).carrier :=
  have : Nontrivial Circle :=
    ⟨1, Circle.exp Real.pi, fun h => by
      have := congrArg Subtype.val h
      norm_num [Circle.coe_exp] at this⟩
  ⟨obj circle, (PreconnectedSpace.infinite : Infinite Circle)⟩

/-- The circle and the circle with reversed orientation together bound a cylinder. -/
theorem nonempty_hom_circle_reverse_sum_circle_unit :
    Nonempty ((BordismBicat 1).monoidal.tensorObj (obj circle.reverse) (obj circle) ⟶
      (BordismBicat 1).monoidal.tensorUnit.unit) :=
  ⟨((cylinder circle).bendOut :
    BordismB (circle.reverse.sum circle) (ClosedOrientedManifold.empty 1))⟩

/-- In dimensions 0, 1, 2 a negative and a positive point are the ends of an elbow, while two
positive points are not. -/
theorem nonempty_hom_point_reverse_sum_point_unit :
    Nonempty ((BordismBicat 0).monoidal.tensorObj (obj point.reverse) (obj point) ⟶
      (BordismBicat 0).monoidal.tensorUnit.unit) :=
  ⟨((cylinder point).bendOut :
    BordismB (point.reverse.sum point) (ClosedOrientedManifold.empty 0))⟩

end

end BordismB.BordismBicatSanity
