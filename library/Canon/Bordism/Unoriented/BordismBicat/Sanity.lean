/-
Tests of the symmetric monoidal bicategory of unoriented bordisms.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.Unoriented.BordismBicat
import Canon.Bordism.Unoriented.CobBicat.Sanity
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Witnesses.Circle
import Canon.Bordism.Unoriented.Witnesses.Elbow
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.Oriented.ForgetSquareCell
import Canon.Lemmas.Bordism.Unoriented.MarkCells

/-!
# Tests of the symmetric monoidal bordism bicategory

The three kinds of cells are the closed manifolds, the bordisms and the classes of bordisms
between bordisms up to diffeomorphism relative to the boundary; compositions are gluings and
identities are cylinders.  The product of objects, 1-morphisms and 2-morphisms is the disjoint
union, the unit is empty, and the associator, the unitors and the braiding become those of the
symmetric monoidal category of bordisms when bordisms are taken up to equivalence.

For `m = 0` the objects are finite, two points are the product of two points, the identity of two
points is two segments and an elbow joins two points to the empty manifold; for larger `m` there
is an infinite object.  The product of an elbow and two segments joins the first two of four
points and keeps the last two apart, and a segment bent twice is isomorphic to the straight one,
up to the associator and the unitors.  Failures: the braiding is not an identity, and not all
2-morphisms are identities or invertible.  The naturality 2-morphisms of the braiding and of the
associator are classes of mapping cylinders of the diffeomorphisms which exchange and regroup
summands, and the syllepsis is that of the identity of a cylinder; the pentagonator, the 2-unitors
and the hexagonators are classes of mapping cylinders between the composites of the cylinders.
-/

namespace Unoriented.BordismBicatSanity

open CategoryTheory Bicategory Unoriented.BordismB Unoriented.BordismB.TwoBordism
open scoped CategoryTheory.Prod

noncomputable section

variable {m : ℕ}

/-- A closed manifold as an object. -/
abbrev obj (M : ClosedManifold m) : (BordismBicat m).carrier :=
  M

/-! ### The cells and their compositions -/

/-- The objects are exactly the closed manifolds of dimension `m`. -/
theorem nonempty_equiv_carrier (m : ℕ) :
    Nonempty ((BordismBicat m).carrier ≃ ClosedManifold m) :=
  ⟨Equiv.refl _⟩

/-- The 1-morphisms are exactly the bordisms. -/
theorem nonempty_equiv_hom (M N : ClosedManifold m) :
    Nonempty ((obj M ⟶ obj N) ≃ BordismB M N) :=
  ⟨Equiv.refl _⟩

/-- A 2-morphism is the class of a bordism between the bordisms. -/
theorem exists_mk_eq (M N : ClosedManifold m) (f g : obj M ⟶ obj N) (η : f ⟶ g) :
    ∃ W : TwoBordism (M := M) (N := N) f g, TwoBordism.Class.mk W = η :=
  TwoBordism.Class.exists_rep η

/-- Two bordisms between bordisms give one 2-morphism exactly when a diffeomorphism relative to
the boundary joins them. -/
theorem mk_eq_mk_iff (M N : ClosedManifold m) (f g : obj M ⟶ obj N)
    (W W' : TwoBordism (M := M) (N := N) f g) :
    @Eq (f ⟶ g) (TwoBordism.Class.mk W) (TwoBordism.Class.mk W') ↔ W.Equiv W' :=
  TwoBordism.Class.mk_eq_mk_iff

/-- The composite of two 1-morphisms is their gluing: on classes it is the composite of the
bordism category. -/
theorem mk_comp {M N P : ClosedManifold m} (f : obj M ⟶ obj N) (g : obj N ⟶ obj P) :
    Hom.mk (f ≫ g) = (Hom.mk f).comp (Hom.mk g) :=
  (Hom.mk_comp_mk f g).symm

/-- The identity of an object is the cylinder over it. -/
theorem id_eq_cylinder (M : ClosedManifold m) : 𝟙 (obj M) = cylinder M :=
  rfl

/-- The identity of a 1-morphism `W` is the class of `W × [0, 1]`. -/
theorem id₂_eq_mk_cylinder {M N : ClosedManifold m} (W : obj M ⟶ obj N) :
    𝟙 W = TwoBordism.Class.mk (TwoBordism.cylinder W) :=
  rfl

/-- The composite of 2-morphisms is vertical gluing, and the whiskerings make horizontal
gluing. -/
theorem isVComp_comp_and_isHComp_whisker {M N P : ClosedManifold m} {f g h : obj M ⟶ obj N}
    (η : f ⟶ g) (θ : g ⟶ h) {k l : obj N ⟶ obj P} (ξ : k ⟶ l) :
    (∃ k₁ k₂, TwoBordism.Class.IsVComp k₁ k₂ η θ (η ≫ θ)) ∧
      TwoBordism.Class.IsHComp (glueL f k) (glueR f k) (glueL g l) (glueR g l) η ξ
        ((η ▷ k) ≫ (g ◁ ξ)) := by
  obtain ⟨k₁, k₂, H⟩ := CobBicat.Sanity.exists_segments_isVComp_comp
  exact ⟨⟨k₁, k₂, H η θ⟩, (CobBicat.Sanity.isHComp_iff η ξ _).2 rfl⟩

/-! ### The symmetric monoidal structure -/

/-- The unit is empty. -/
theorem isEmpty_unit (m : ℕ) :
    IsEmpty (ClosedManifold.carrier (BordismBicat m).monoidal.tensorUnit.unit) :=
  inferInstanceAs (IsEmpty (ClosedManifold.empty m).carrier)

/-- The product of objects is the disjoint union, first factor on the left. -/
theorem tensorObj_eq (M N : ClosedManifold m) :
    (BordismBicat m).monoidal.tensorObj (obj M) (obj N) = obj (M.sum N) :=
  rfl

/-- The product of 1-morphisms is the disjoint union of the bordisms. -/
theorem tensorHom_eq {M M' N N' : ClosedManifold m} (f : obj M ⟶ obj M') (g : obj N ⟶ obj N') :
    (BordismBicat m).monoidal.tensorHom f g =
      (BordismB.sum f g : BordismB (M.sum N) (M'.sum N')) :=
  rfl

/-- The product of 2-morphisms is the disjoint union of the bordisms between bordisms. -/
theorem map₂_mk {M M' N N' : ClosedManifold m} {f f' : BordismB M M'} {g g' : BordismB N N'}
    (W : TwoBordism f f') (W' : TwoBordism g g') :
    (BordismBicat m).monoidal.tensor.map₂ (a := (obj M, obj N)) (b := (obj M', obj N'))
        (f := f ×ₘ g) (g := f' ×ₘ g') (TwoBordism.Class.mk W ×ₘ TwoBordism.Class.mk W') =
      TwoBordism.Class.mk (W.sum W') :=
  rfl

/-- The associator at three manifolds is the cylinder read through the canonical
diffeomorphism. -/
theorem assocApp_eq (X Y Z : CobBicat m) :
    (BordismBicat m).monoidal.assocApp X Y Z =
      BordismB.ofDiffeo (ClosedManifold.sumAssoc X Y Z) :=
  rfl

/-- The braiding at two manifolds is the cylinder read through the exchange of summands. -/
theorem bApp_eq (X Y : CobBicat m) :
    (BordismBicat m).symmetric.braiding.bApp X Y =
      BordismB.ofDiffeo (ClosedManifold.sumComm X Y) :=
  rfl

open MonoidalCategory ClosedManifold in
/-- Up to equivalence of bordisms the braiding is that of the bordism category. -/
theorem mk_bApp (M N : ClosedManifold m) :
    (Hom.mk ((BordismBicat m).symmetric.braiding.bApp (obj M) (obj N)) : M ⊗ N ⟶ N ⊗ M) =
      (β_ M N).hom := by
  rw [bApp_eq]; rfl

open MonoidalCategory ClosedManifold in
/-- Up to equivalence of bordisms the associator is that of the bordism category. -/
theorem mk_assocApp (M N P : ClosedManifold m) :
    (Hom.mk ((BordismBicat m).monoidal.assocApp (obj M) (obj N) (obj P)) :
        (M ⊗ N) ⊗ P ⟶ M ⊗ (N ⊗ P)) = (α_ M N P).hom := by
  rw [assocApp_eq]; rfl

open MonoidalCategory ClosedManifold in
/-- Up to equivalence of bordisms the left unitor is that of the bordism category. -/
theorem mk_lApp (M : ClosedManifold m) :
    (Hom.mk ((BordismBicat m).monoidal.tensorUnit.lApp (obj M)) : 𝟙_ _ ⊗ M ⟶ M) =
      (λ_ M).hom :=
  rfl

open MonoidalCategory ClosedManifold in
/-- Up to equivalence of bordisms the right unitor is that of the bordism category. -/
theorem mk_rApp (M : ClosedManifold m) :
    (Hom.mk ((BordismBicat m).monoidal.tensorUnit.rApp (obj M)) : M ⊗ 𝟙_ _ ⟶ M) =
      (ρ_ M).hom :=
  rfl

/-- The tensorator of four bordisms is the class of the mapping cylinder of every isomorphism of
gluings which respects the summands and the pieces, here the canonical one. -/
theorem tensorator_hom_eq {M N P M' N' P' : ClosedManifold m} (f : obj M ⟶ obj N)
    (g : obj N ⟶ obj P) (f' : obj M' ⟶ obj N') (g' : obj N' ⟶ obj P') :
    (tensorator (BordismBicat m).monoidal.tensor f g f' g').hom =
      TwoBordism.Class.ofDiffeo (sumGlueDiffeo f f' g g') :=
  rfl

/-- The braiding of a manifold with itself is not the identity, unless the manifold is empty. -/
theorem not_bApp_equiv_cylinder (M : ClosedManifold m) [Nonempty M.carrier] :
    ¬ BordismB.Equiv ((BordismBicat m).symmetric.braiding.bApp (obj M) (obj M))
      (cylinder (M.sum M)) := fun h =>
  ClosedManifold.braiding_hom_ne_id M ((mk_bApp M M).symm.trans (Hom.mk_eq_mk_iff.2 h))

/-- Every object is its own dual: a bordism leads from its product with itself to the unit. -/
theorem nonempty_hom_tensor_self_unit :
    ∀ (m : ℕ) (X : (BordismBicat m).carrier),
      Nonempty ((BordismBicat m).monoidal.tensorObj X X ⟶
        (BordismBicat m).monoidal.tensorUnit.unit) :=
  fun m X => ⟨((cylinder (X : ClosedManifold m)).bendOut :
    BordismB ((X : ClosedManifold m).sum X) (ClosedManifold.empty m))⟩

/-- Some object is braided with itself by another bordism than the identity. -/
theorem exists_bApp_ne_id :
    ∀ m : ℕ, ∃ X : (BordismBicat m).carrier,
      (BordismBicat m).symmetric.braiding.bApp X X ≠ 𝟙 _ := by
  intro m
  refine ⟨obj (unitSphere m), fun h => ?_⟩
  have : Nonempty (unitSphere m).carrier := nonempty_unitSphere m
  exact not_bApp_equiv_cylinder (unitSphere m)
    (h ▸ BordismB.Equiv.refl _)

/-- There are 2-morphisms which are not identities and some which are not invertible. -/
theorem exists_ne_id_and_not_isIso (m : ℕ) :
    (∃ (X : (BordismBicat m).carrier) (f : X ⟶ X) (η : f ⟶ f), η ≠ 𝟙 f) ∧
      ∃ (X : (BordismBicat m).carrier) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso η :=
  ⟨CobBicat.Sanity.exists_hom₂_ne_id m, CobBicat.Sanity.exists_not_isIso m⟩

/-! ### The naturality and coherence 2-morphisms -/

section Cells

open Unoriented.CobBicat

/-- The naturality 2-morphism of the braiding is the class of the mapping cylinder of the
exchange of the two bordisms, between the composites with the two exchanges of their ends. -/
theorem bNat_eq {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : CollarDiffeo (BordismB.relabelOut (homSum f g) (ClosedManifold.sumComm X' Y'))
      (BordismB.relabelIn (homSum g f) (ClosedManifold.sumComm X Y)))
    (hp : ∀ x, p x = sumCommBordism f g x) :
    ((BordismBicat m).symmetric.braiding.bNat f g).hom ≫
        (inUnit (ClosedManifold.sumComm X Y) (homSum g f)).hom =
      (outUnit (ClosedManifold.sumComm X' Y') (homSum f g)).hom ≫ Class.ofDiffeo p := by
  refine (congrArg (· ≫ _) (congrArg Iso.hom (cell_squareDiffeo _ p hp))).trans ?_
  exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))

/-- The naturality 2-morphism of the associator is the class of the mapping cylinder of the
regrouping of the three bordisms, between the composites with the regroupings of their ends. -/
theorem assocNat_eq {X X' Y Y' Z Z' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (p : CollarDiffeo
      (BordismB.relabelOut (homSum (homSum f g) h) (ClosedManifold.sumAssoc X' Y' Z'))
      (BordismB.relabelIn (homSum f (homSum g h)) (ClosedManifold.sumAssoc X Y Z)))
    (hp : ∀ x, p x = sumAssocBordism f g h x) :
    ((BordismBicat m).monoidal.assocNat f g h).hom ≫
        (inUnit (ClosedManifold.sumAssoc X Y Z) (homSum f (homSum g h))).hom =
      (outUnit (ClosedManifold.sumAssoc X' Y' Z') (homSum (homSum f g) h)).hom ≫
        Class.ofDiffeo p := by
  refine (congrArg (· ≫ _) (congrArg Iso.hom (cell_squareDiffeo _ p hp))).trans ?_
  exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))

/-- The naturality 2-morphism of the left unitor is the class of the mapping cylinder of the
identification of `∅ ⊔ f` with `f` which fixes `f`. -/
theorem lNat_eq {X X' : CobBicat m} (f : X ⟶ X')
    (p : CollarDiffeo
      (BordismB.relabelOut (homSum (𝟙 (emptyObj m)) f) (ClosedManifold.emptySum X'))
      (BordismB.relabelIn f (ClosedManifold.emptySum X)))
    (hp : ∀ x, p (Sum.inr x) = x) :
    ((BordismBicat m).monoidal.tensorUnit.lNat (X := obj X) (X' := obj X') f).hom ≫
        (inUnit (ClosedManifold.emptySum X) f).hom =
      (outUnit (ClosedManifold.emptySum X') (homSum (𝟙 (emptyObj m)) f)).hom ≫
        Class.ofDiffeo p := by
  refine (congrArg (· ≫ _) (congrArg Iso.hom (cell_squareDiffeo _ p fun x => ?_))).trans ?_
  · rcases x with x | x
    · exact (isEmpty_cylinder_empty m).elim x
    · exact hp x
  · exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) (Iso.inv_hom_id _)).trans
        (Category.comp_id _)))

/-- The naturality 2-morphism of the right unitor is the class of the mapping cylinder of the
identification of `f ⊔ ∅` with `f` which fixes `f`. -/
theorem rNat_eq {X X' : CobBicat m} (f : X ⟶ X')
    (p : CollarDiffeo
      (BordismB.relabelOut (homSum f (𝟙 (emptyObj m))) (ClosedManifold.sumEmpty X'))
      (BordismB.relabelIn f (ClosedManifold.sumEmpty X)))
    (hp : ∀ x, p (Sum.inl x) = x) :
    ((BordismBicat m).monoidal.tensorUnit.rNat (X := obj X) (X' := obj X') f).hom ≫
        (inUnit (ClosedManifold.sumEmpty X) f).hom =
      (outUnit (ClosedManifold.sumEmpty X') (homSum f (𝟙 (emptyObj m)))).hom ≫
        Class.ofDiffeo p := by
  refine (congrArg (· ≫ _) (congrArg Iso.hom (cell_squareDiffeo _ p fun x => ?_))).trans ?_
  · rcases x with x | x
    · exact hp x
    · exact (isEmpty_cylinder_empty m).elim x
  · exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) (Iso.inv_hom_id _)).trans
        (Category.comp_id _)))

/-- A 1-morphism which is the cylinder of a diffeomorphism is compared with itself by its
identity. -/
theorem compareMarks_self :
    ∀ {m : ℕ} {X Y : CobBicat m} {f : X ⟶ Y} {φ : Tight X Y} (i : f ≅ companion φ),
      compareMarks i i rfl = Iso.refl f := by
  intros
  rw [compareMarks_eq]
  simp

/-- Comparisons of three 1-morphisms which are cylinders of one diffeomorphism compose. -/
theorem compareMarks_trans {X Y : CobBicat m} {f g h : X ⟶ Y} {φ ψ χ : Tight X Y}
    (i : f ≅ companion φ) (j : g ≅ companion ψ) (k : h ≅ companion χ) (e : φ = ψ) (e' : ψ = χ) :
    compareMarks i j e ≪≫ compareMarks j k e' = compareMarks i k (e.trans e') := by
  subst e e'
  simp [compareMarks_eq]

/-- The syllepsis is the class of the mapping cylinder of the identity of the cylinder. -/
theorem syllepsis_eq (X Y : ClosedManifold m) :
    ∃ p : CollarDiffeo ((BordismBicat m).symmetric.braiding.bApp (obj X) (obj Y))
        ((BordismBicat m).symmetric.braiding.bInvApp (obj Y) (obj X)),
      ((BordismBicat m).symmetric.syllepsis.app (obj X) (obj Y)).hom = Class.ofDiffeo p ∧
        ∀ x, p.toDiffeomorph x = x := by
  refine ⟨companionCast (sumComm_symm Y X).symm, ?_, fun x => companionCast_apply _ x⟩
  refine Eq.trans ?_ (eqToHom_companion (sumComm_symm Y X).symm)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The pentagonator is the class of a mapping cylinder between the two composites of cylinders;
read on the cylinders of the two composite regroupings it is that of the identity of points. -/
theorem pentagonator_eq (A B C D : CobBicat m) :
    (∃ p : CollarDiffeo (_ : BordismB _ _) _,
      ((BordismBicat m).monoidal.pentagonator.app A B C D).hom = Class.ofDiffeo p) ∧
    ∀ p : CollarDiffeo
        (companion ((Tight.sum (ClosedManifold.sumAssoc A B C) (Tight.refl D)).trans
          ((ClosedManifold.sumAssoc A (B.sum C) D).trans
            (Tight.sum (Tight.refl A) (ClosedManifold.sumAssoc B C D)))))
        (companion ((ClosedManifold.sumAssoc (A.sum B) C D).trans
          (ClosedManifold.sumAssoc A B (C.sum D)))),
      (∀ x, p.toDiffeomorph x = x) →
      ((BordismBicat m).monoidal.pentagonator.app A B C D).hom ≫
          (markComp (Iso.refl (companion (ClosedManifold.sumAssoc (A.sum B) C D)))
            (Iso.refl (companion (ClosedManifold.sumAssoc A B (C.sum D))))).hom =
        (markComp (markSum (Iso.refl (companion (ClosedManifold.sumAssoc A B C))) (markId D))
          (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A (B.sum C) D)))
            (markSum (markId A)
              (Iso.refl (companion (ClosedManifold.sumAssoc B C D)))))).hom ≫
          Class.ofDiffeo p :=
  ⟨exists_ofDiffeo_compareMarks (h := (monoidalCompanions m).pentagon_app A B C D)
    (exists_ofDiffeo_markComp (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_refl _))
      (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _)
        (exists_ofDiffeo_markSum (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _))))
    (exists_ofDiffeo_markComp (exists_ofDiffeo_refl _) (exists_ofDiffeo_refl _)),
    fun p hp =>
      compareMarks_hom_comp (h := (monoidalCompanions m).pentagon_app A B C D) p hp⟩

/-- The 2-unitors are classes of mapping cylinders between the composites of cylinders. -/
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

/-- The two hexagonators are classes of mapping cylinders between the composites of cylinders. -/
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

/-- A 2-morphism is the class of the mapping cylinder of an isomorphism of the two bordisms. -/
def IsMappingCylinder {X Y : CobBicat m} {f g : X ⟶ Y} (η : f ⟶ g) : Prop :=
  ∃ p : CollarDiffeo (M := X) (N := Y) f g, η = Class.ofDiffeo p

/-- In short: the coherence 2-morphisms are mapping cylinders. -/
theorem isMappingCylinder_coherence (A B C D : CobBicat m) :
    IsMappingCylinder ((BordismBicat m).monoidal.pentagonator.app A B C D).hom ∧
      IsMappingCylinder ((BordismBicat m).monoidal.twoUnitors.leftApp A B).hom ∧
      IsMappingCylinder ((BordismBicat m).monoidal.twoUnitors.middleApp A B).hom ∧
      IsMappingCylinder ((BordismBicat m).monoidal.twoUnitors.rightApp A B).hom ∧
      IsMappingCylinder ((BordismBicat m).symmetric.hexagonators.hexR A B C).hom ∧
      IsMappingCylinder ((BordismBicat m).symmetric.hexagonators.hexS A B C).hom :=
  have h := twoUnitors_eq A B
  ⟨(pentagonator_eq A B C D).1, h.1, h.2.1, h.2.2, hexagonators_eq A B C⟩

/-- Four manifolds regrouped from left to right in three steps. -/
def threeSteps (A B C D : CobBicat m) :=
  (Tight.sum (ClosedManifold.sumAssoc A B C) (Tight.refl D)).trans
    ((ClosedManifold.sumAssoc A (B.sum C) D).trans
      (Tight.sum (Tight.refl A) (ClosedManifold.sumAssoc B C D)))

/-- Four manifolds regrouped from left to right in two steps. -/
def twoSteps (A B C D : CobBicat m) :=
  (ClosedManifold.sumAssoc (A.sum B) C D).trans (ClosedManifold.sumAssoc A B (C.sum D))

/-- The composite of the cylinders of the three steps is the cylinder of their composite. -/
def threeStepsIso (A B C D : CobBicat m) :=
  markComp (markSum (Iso.refl (companion (ClosedManifold.sumAssoc A B C))) (markId D))
    (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A (B.sum C) D)))
      (markSum (markId A) (Iso.refl (companion (ClosedManifold.sumAssoc B C D)))))

/-- The composite of the cylinders of the two steps is the cylinder of their composite. -/
def twoStepsIso (A B C D : CobBicat m) :=
  markComp (Iso.refl (companion (ClosedManifold.sumAssoc (A.sum B) C D)))
    (Iso.refl (companion (ClosedManifold.sumAssoc A B (C.sum D))))

/-- In short: between these cylinders the pentagonator is the identity of points. -/
theorem pentagonator_comp (A B C D : CobBicat m)
    (p : CollarDiffeo (companion (threeSteps A B C D)) (companion (twoSteps A B C D)))
    (hp : ∀ x, p.toDiffeomorph x = x) :
    ((BordismBicat m).monoidal.pentagonator.app A B C D).hom ≫ (twoStepsIso A B C D).hom =
      (threeStepsIso A B C D).hom ≫ Class.ofDiffeo p :=
  (pentagonator_eq A B C D).2 p hp

end Cells

/-! ### The 2-dimensional bordism bicategory and higher dimensions -/

/-- The objects of the 2-dimensional bordism bicategory are finite sets of points. -/
theorem finite_obj_dimTwo :
    ∀ X : (BordismBicat 0).carrier, Finite (ClosedManifold.carrier X) :=
  fun X => CobBicat.Sanity.finite_obj X

/-- In the bordism bicategory of dimension three there is an infinite object, the circle. -/
theorem exists_infinite_obj_dimThree :
    ∃ X : (BordismBicat 1).carrier, Infinite (ClosedManifold.carrier X) :=
  ⟨unitSphere 1, infinite_unitSphere 0⟩

/-- One point and one point make two points. -/
theorem card_tensorObj_point :
    Nat.card (ClosedManifold.carrier
      ((BordismBicat 0).monoidal.tensorObj (obj point) (obj point))) = 2 := by
  change Nat.card (point.carrier ⊕ point.carrier) = 2
  rw [Nat.card_sum, Nat.card_unique]

/-- The identity of two points is a disjoint union of two segments. -/
theorem tensorHom_id_point :
    ∃ W : BordismB (point.sum point) (point.sum point),
      (BordismBicat 0).monoidal.tensorHom (𝟙 (obj point)) (𝟙 (obj point)) = W ∧
        Nonempty (W.carrier ≃ₜ Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨e⟩ : Nonempty ((cylinder point).carrier ≃ₜ Set.Icc (0 : ℝ) 1) :=
    ⟨(cylinderDiffeomorph point).toHomeomorph.trans (Homeomorph.prodUnique _ _)⟩
  exact ⟨(cylinder point).sum (cylinder point), rfl, ⟨e.sumCongr e⟩⟩

/-- An elbow is a 1-morphism from two points to the unit. -/
theorem nonempty_elbow :
    Nonempty ((BordismBicat 0).monoidal.tensorObj (obj point) (obj point) ⟶
      (BordismBicat 0).monoidal.tensorUnit.unit) :=
  ⟨elbow⟩

/-- Two points, the outgoing end of the product of an elbow and two segments. -/
def elbowSegmentsEnd : ClosedManifold 0 :=
  (BordismBicat 0).monoidal.tensorObj (obj (ClosedManifold.empty 0)) (obj (point.sum point))

/-- The product of an elbow and the identity of two points, from four points to two. -/
def elbowSegments : BordismB ((point.sum point).sum (point.sum point)) elbowSegmentsEnd :=
  (BordismBicat 0).monoidal.tensorHom (X := obj (point.sum point))
    (X' := obj (ClosedManifold.empty 0)) elbow (𝟙 (obj (point.sum point)))

/-- In the product of an elbow and two segments a path joins the first two incoming points, along
the elbow. -/
theorem joined_elbowSegments_inl (t : EuclideanHalfSpace 1) (x y : point.carrier) :
    Joined (elbowSegments.inCollar (t, Sum.inl (Sum.inl x)))
      (elbowSegments.inCollar (t, Sum.inl (Sum.inr y))) := by
  have : PathConnectedSpace elbow.carrier :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact (PathConnectedSpace.joined (elbow.inCollar (t, Sum.inl x))
    (elbow.inCollar (t, Sum.inr y))).map
      (continuous_inl (X := elbow.carrier) (Y := (cylinder (point.sum point)).carrier))

/-- In the product of an elbow and two segments no path joins the last two incoming points, which
lie on different segments. -/
theorem not_joined_elbowSegments_inr :
    ∀ (t : EuclideanHalfSpace 1) (x y : point.carrier),
      ¬ Joined (elbowSegments.inCollar (t, Sum.inr (Sum.inl x)))
        (elbowSegments.inCollar (t, Sum.inr (Sum.inr y))) := by
  intro t x y h
  have hf : Continuous fun z : elbow.carrier ⊕ (cylinder (point.sum point)).carrier =>
      z.elim (fun _ => true) fun c => (cylinderDiffeomorph (point.sum point) c).2.isLeft := by
    refine continuous_sumElim.2 ⟨continuous_const, Continuous.comp
      (g := fun z : point.carrier ⊕ point.carrier => z.isLeft) ?_
      (continuous_snd.comp (cylinderDiffeomorph (point.sum point)).continuous)⟩
    exact (continuous_sumElim.2 ⟨continuous_const, continuous_const⟩).congr fun z => by
      cases z <;> rfl
  obtain ⟨γ⟩ := h.map hf
  exact Bool.noConfusion (show true = false from
    (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩)

open MonoidalCategory ClosedManifold in
/-- The point is its own dual: an interval bent to a bordism from the unit, followed by an elbow
at the next point, is isomorphic to the identity of the point, up to the unitors. -/
theorem nonempty_zigzag_iso :
    Nonempty ((BordismBicat 0).monoidal.tensorHom (X := obj (ClosedManifold.empty 0))
          (X' := obj (point.sum point)) coelbow (𝟙 (obj point)) ≫
        (BordismBicat 0).monoidal.assocApp (obj point) (obj point) (obj point) ≫
          (BordismBicat 0).monoidal.tensorHom (Y := obj (point.sum point))
              (Y' := obj (ClosedManifold.empty 0)) (𝟙 (obj point)) elbow ≫
            (BordismBicat 0).monoidal.tensorUnit.rApp (obj point) ≅
      (BordismBicat 0).monoidal.tensorUnit.lApp (obj point)) := by
  refine CobBicat.Sanity.nonempty_iso_of_equiv (Hom.mk_eq_mk_iff.1 ?_)
  have h := congrArg (· ≫ (ρ_ point).hom) mk_coelbow_whiskerRight_comp_whiskerLeft_mk_elbow
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  refine (mk_comp _ _).trans (Eq.trans ?_ h)
  refine congrArg (Hom.comp _) ((mk_comp _ _).trans ?_)
  exact congrArg (Hom.comp _) (mk_comp _ _)

/-- A circle is a 1-morphism from the unit to itself other than the identity. -/
theorem exists_hom_unit_ne_id :
    ∃ f : (BordismBicat 0).monoidal.tensorUnit.unit ⟶ (BordismBicat 0).monoidal.tensorUnit.unit,
      f ≠ 𝟙 _ := by
  refine ⟨circleBordism, fun h => ?_⟩
  have key : ∀ W : BordismB (ClosedManifold.empty 0) (ClosedManifold.empty 0),
      W = cylinder (ClosedManifold.empty 0) → IsEmpty W.carrier := by
    rintro W rfl
    exact isEmpty_cylinder_empty 0
  exact (key circleBordism h).false nonempty_circleBordism.some

/-! ### Oriented bordisms -/

section Oriented

open Oriented.CobBicat

/-- Forgetting the orientations, a strict homomorphism of bicategories, carries the unit, the
disjoint unions, the associator, the unitors and the braiding of the oriented bordism bicategory
(`BordismB.BordismBicat`) to those of the unoriented one. -/
theorem forget_bordismBicat (X Y Z : (_root_.BordismB.BordismBicat m).carrier) :
    forgetObj (_root_.BordismB.BordismBicat m).monoidal.tensorUnit.unit =
        (BordismBicat m).monoidal.tensorUnit.unit ∧
      forgetObj ((_root_.BordismB.BordismBicat m).monoidal.tensorObj X Y) =
        (BordismBicat m).monoidal.tensorObj (forgetObj X) (forgetObj Y) ∧
      forgetHom ((_root_.BordismB.BordismBicat m).monoidal.assocApp X Y Z) =
        (BordismBicat m).monoidal.assocApp (forgetObj X) (forgetObj Y) (forgetObj Z) ∧
      forgetHom ((_root_.BordismB.BordismBicat m).monoidal.tensorUnit.lApp X) =
        (BordismBicat m).monoidal.tensorUnit.lApp (forgetObj X) ∧
      forgetHom ((_root_.BordismB.BordismBicat m).monoidal.tensorUnit.rApp X) =
        (BordismBicat m).monoidal.tensorUnit.rApp (forgetObj X) ∧
      forgetHom ((_root_.BordismB.BordismBicat m).symmetric.braiding.bApp X Y) =
        (BordismBicat m).symmetric.braiding.bApp (forgetObj X) (forgetObj Y) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In short: forgetting the orientations keeps the unitors and the braiding. -/
theorem forget_unitors_braiding (X Y : (_root_.BordismB.BordismBicat m).carrier) :
    forgetHom ((_root_.BordismB.BordismBicat m).monoidal.tensorUnit.lApp X) =
        (BordismBicat m).monoidal.tensorUnit.lApp (forgetObj X) ∧
      forgetHom ((_root_.BordismB.BordismBicat m).monoidal.tensorUnit.rApp X) =
        (BordismBicat m).monoidal.tensorUnit.rApp (forgetObj X) ∧
      forgetHom ((_root_.BordismB.BordismBicat m).symmetric.braiding.bApp X Y) =
        (BordismBicat m).symmetric.braiding.bApp (forgetObj X) (forgetObj Y) :=
  (forget_bordismBicat X Y X).2.2.2

end Oriented

end

end Unoriented.BordismBicatSanity
