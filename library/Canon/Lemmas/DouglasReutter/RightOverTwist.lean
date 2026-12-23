import Canon.CategoryTheory.Bicategory.Monoidal.EndUnitBraided
import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.DouglasReutter.CellEq
import Canon.Lemmas.DouglasReutter.LoopTrace

/-!
# The right-over twist in a 2-category with one object

Let a monoidal planar pivotal 2-category have a single object, and take for this object folds
which are identity 1-morphisms and cusps which are identity 2-morphisms.  Then the right-over
twist of a 1-morphism `f` of the unit object is the curl of `f` in the braided category of the
1-endomorphisms: the braiding of `f` with itself, with one strand closed by the chosen unit
of `f*` and the chosen counit of `f`.

## Main definitions and results

* `DouglasReutter.endCurl P X`: the curl of an object of the category of 1-endomorphisms.
* `DouglasReutter.cellEq_endCurl_of_isRightOverTwist`: a right-over twist is the curl.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

/-- The category of the 1-endomorphisms of the unit object, the tensor product being the
composition from right to left. -/
abbrev EndUnit (M : SemistrictMonoidal B) : Type v :=
  (EndMonoidal M.toGrayMonoid.tensorUnit)ᴹᵒᵖ

/-- The chosen adjoint of a 1-endomorphism, as an object of their category. -/
def endDual (P : M.PlanarPivotal) (X : EndUnit M) : EndUnit M :=
  mop (P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit))

open MonoidalCategory in
/-- The chosen unit of the adjoint of a 1-endomorphism, as a morphism `𝟙 ⟶ X ⊗ X*`. -/
def endPairUnit (P : M.PlanarPivotal) (X : EndUnit M) : 𝟙_ (EndUnit M) ⟶ X ⊗ endDual P X :=
  Quiver.Hom.mop (X := 𝟙_ (EndMonoidal M.tensorUnit))
    ((P.adj (P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit))).unit ≫
      eqToHom (congrArg (P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit) ≫ ·) (P.dual_dual _)))

open MonoidalCategory in
/-- The chosen counit of a 1-endomorphism, as a morphism `X ⊗ X* ⟶ 𝟙`. -/
def endPairCounit (P : M.PlanarPivotal) (X : EndUnit M) : X ⊗ endDual P X ⟶ 𝟙_ (EndUnit M) :=
  Quiver.Hom.mop (Y := 𝟙_ (EndMonoidal M.tensorUnit))
    (P.adj (X.unmop : M.tensorUnit ⟶ M.tensorUnit)).counit

/-- The curl of a 1-endomorphism of the unit object: its braiding with itself, with one strand
closed by the chosen adjunctions. -/
def endCurl (P : M.PlanarPivotal) (X : EndUnit M) : X ⟶ X :=
  @LoopTrace.curl _ _ _ _ _ (endPairUnit P X) (endPairCounit P X) M.toGrayMonoid.endUnitBraided

variable [Subsingleton B]

/-- Tensoring on the left by any object of a 2-category with one object does nothing to a
1-morphism. -/
theorem tensorLeft_obj_heq (A : B) {X Y X' Y' : B} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') :
    HEq ((M.tensorLeft A).obj f) f' := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  exact (M.tensorLeft_unit_obj f).trans h

/-- Tensoring on the right by any object of a 2-category with one object does nothing to a
1-morphism. -/
theorem tensorRight_obj_heq (A : B) {X Y X' Y' : B} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') :
    HEq ((M.tensorRight A).obj f) f' := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  exact (M.tensorRight_unit_obj f).trans h

/-- Tensoring on the left by any object of a 2-category with one object does nothing to a
2-morphism. -/
theorem cellEq_tensorLeft_map (A : B) {X Y X' Y' : B} {f g : X ⟶ Y} {α : f ⟶ g}
    {f' g' : X' ⟶ Y'} {α' : f' ⟶ g'} (h : CellEq α α') :
    CellEq ((M.tensorLeft A).map α) α' := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  exact ⟨(M.tensorLeft_unit_obj f).trans h.1, (M.tensorLeft_unit_obj g).trans h.2.1,
    (M.tensorLeft_unit_map α).trans h.2.2⟩

/-- Tensoring on the right by any object of a 2-category with one object does nothing to a
2-morphism. -/
theorem cellEq_tensorRight_map (A : B) {X Y X' Y' : B} {f g : X ⟶ Y} {α : f ⟶ g}
    {f' g' : X' ⟶ Y'} {α' : f' ⟶ g'} (h : CellEq α α') :
    CellEq ((M.tensorRight A).map α) α' := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  exact ⟨(M.tensorRight_unit_obj f).trans h.1, (M.tensorRight_unit_obj g).trans h.2.1,
    (M.tensorRight_unit_map α).trans h.2.2⟩

/-- The interchange 2-morphisms of equal 1-morphisms of a 2-category with one object are
equal. -/
theorem cellEq_interchange {A A' X X' A₀ A₀' X₀ X₀' : B} {f : A ⟶ A'} {g : X ⟶ X'}
    {f₀ : A₀ ⟶ A₀'} {g₀ : X₀ ⟶ X₀'} (hf : HEq f f₀) (hg : HEq g g₀) :
    CellEq (M.interchange f g).hom (M.interchange f₀ g₀).hom ∧
      CellEq (M.interchange f g).inv (M.interchange f₀ g₀).inv := by
  obtain rfl := Subsingleton.elim A A₀
  obtain rfl := Subsingleton.elim A' A₀'
  obtain rfl := Subsingleton.elim X X₀
  obtain rfl := Subsingleton.elim X' X₀'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨CellEq.rfl' _, CellEq.rfl' _⟩

/-- The inverse interchange 2-morphism with an identity 1-morphism on the right is an identity
2-morphism. -/
theorem cellEq_interchange_inv_of_heq_id {A A' X X' : B} {f : A ⟶ A'} {g : X ⟶ X'}
    (hg : HEq g (𝟙 M.tensorUnit)) {f₀ : M.tensorUnit ⟶ M.tensorUnit} (hf : HEq f f₀) :
    CellEq (M.interchange f g).inv (𝟙 f₀) := by
  refine (cellEq_interchange hf hg).2.trans ?_
  rw [inv_eq_eqToHom _ _ (M.interchange_id_right f₀ M.tensorUnit)]
  exact CellEq.eqToHom _ (hom_comp_id_heq (tensorRight_obj_heq _ HEq.rfl)
    (tensorLeft_obj_heq _ HEq.rfl))

/-- The braiding of two 1-endomorphisms of the unit object is the interchange 2-morphism. -/
theorem cellEq_endUnitBraiding_inv (f g : M.tensorUnit ⟶ M.tensorUnit) :
    CellEq (M.toGrayMonoid.endUnitBraiding f g).inv (M.interchange f g).hom :=
  ⟨(hom_comp_heq (tensorLeft_obj_heq _ HEq.rfl) (tensorRight_obj_heq _ HEq.rfl)).symm,
    (hom_comp_heq (tensorRight_obj_heq _ HEq.rfl) (tensorLeft_obj_heq _ HEq.rfl)).symm,
    M.toGrayMonoid.endUnitBraiding_inv f g⟩

/-- The chosen adjoints of equal 1-morphisms of a 2-category with one object are equal. -/
theorem dual_heq (P : M.PlanarPivotal) {A X A' X' : B} {f : A ⟶ X} {f' : A' ⟶ X'}
    (h : HEq f f') : HEq (P.dual f) (P.dual f') := by
  obtain rfl := Subsingleton.elim A A'
  obtain rfl := Subsingleton.elim X X'
  obtain rfl := eq_of_heq h
  rfl

/-- The chosen units, and the chosen counits, of equal 1-morphisms of a 2-category with one
object are equal. -/
theorem cellEq_adj (P : M.PlanarPivotal) {A X A' X' : B} {f : A ⟶ X} {f' : A' ⟶ X'}
    (h : HEq f f') :
    CellEq (P.adj f).unit (P.adj f').unit ∧ CellEq (P.adj f).counit (P.adj f').counit := by
  obtain rfl := Subsingleton.elim A A'
  obtain rfl := Subsingleton.elim X X'
  obtain rfl := eq_of_heq h
  exact ⟨CellEq.rfl' _, CellEq.rfl' _⟩

/-- The composite of whiskered 2-morphisms by which the curl of a 1-endomorphism is defined. -/
theorem cellEq_endCurl (P : M.PlanarPivotal) (f : M.tensorUnit ⟶ M.tensorUnit) :
    CellEq (endCurl P (mop f)).unmop
      ((((P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f))) ▷ f) ≫
        ((α_ (P.dual f) f f).hom ≫ (P.dual f ◁ (M.toGrayMonoid.endUnitBraiding f f).inv) ≫
          (α_ (P.dual f) f f).inv) ≫ ((P.adj f).counit ▷ f)) := by
  change CellEq ((λ_ f).inv ≫
      (((P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f))) ▷ f) ≫
      (α_ (P.dual f) f f).hom ≫ (P.dual f ◁ (M.toGrayMonoid.endUnitBraiding f f).inv) ≫
      (α_ (P.dual f) f f).inv ≫ ((P.adj f).counit ▷ f) ≫ (λ_ f).hom) _
  rw [Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  refine CellEq.eqToHom_comp _ (CellEq.comp (CellEq.rfl' _) ?_)
  exact (CellEq.of_eq (comp_regroup _ _ _ _)).trans
    (CellEq.comp (CellEq.rfl' _) (CellEq.comp_eqToHom _ (CellEq.rfl' _)))

variable (d : B → B) (i : ∀ A : B, M.tensorUnit ⟶ M.tensorObj (d A) A)
  (e : ∀ A : B, M.tensorObj A (d A) ⟶ M.tensorUnit)
  (hi : ∀ A : B, ∃ h : _ = _, i A = eqToHom h) (he : ∀ A : B, ∃ h : _ = _, e A = eqToHom h)

include hi in
/-- The folds `i` are identities of the unit object. -/
theorem coev_heq (A : B) : HEq (i A) (𝟙 M.tensorUnit) := by
  obtain ⟨h, h'⟩ := hi A
  rw [h']
  exact eqToHom_heq_id h _

include he in
/-- The folds `e` are identities of the unit object. -/
theorem ev_heq (A : B) : HEq (e A) (𝟙 M.tensorUnit) := by
  obtain ⟨h, h'⟩ := he A
  rw [h']
  exact eqToHom_heq_id h _

include hi he in
/-- The right mate of a 1-morphism for identity folds is the 1-morphism. -/
theorem rightMate_heq {A X : B} {f : A ⟶ X} {f₀ : M.tensorUnit ⟶ M.tensorUnit} (hf : HEq f f₀) :
    HEq (rightMate M d i e f) f₀ :=
  id_hom_comp_heq (eqToHom_heq_id _ _) <|
    id_hom_comp_heq (tensorRight_obj_heq _ (coev_heq d i hi A)) <|
    id_hom_comp_heq (eqToHom_heq_id _ _) <|
    hom_comp_id_heq (tensorLeft_obj_heq _ (tensorRight_obj_heq _ hf)) <|
    id_hom_comp_heq (tensorLeft_obj_heq _ (ev_heq d e he X)) (eqToHom_heq_id _ _)

include hi he in
/-- The left mate of a 1-morphism for identity folds is the 1-morphism. -/
theorem leftMate_heq (dd : ∀ A : B, d (d A) = A) {A X : B} {f : A ⟶ X}
    {f₀ : M.tensorUnit ⟶ M.tensorUnit} (hf : HEq f f₀) :
    HEq (leftMate M d i e dd f) f₀ :=
  id_hom_comp_heq (eqToHom_heq_id _ _) <|
    id_hom_comp_heq (tensorLeft_obj_heq _
      (id_hom_comp_heq (coev_heq d i hi _) (eqToHom_heq_id _ _))) <|
    hom_comp_id_heq (tensorLeft_obj_heq _ (tensorRight_obj_heq _ hf)) <|
    id_hom_comp_heq (eqToHom_heq_id _ _) <|
    id_hom_comp_heq (tensorRight_obj_heq _
      (id_hom_comp_heq (eqToHom_heq_id _ _) (ev_heq d e he _))) (eqToHom_heq_id _ _)

include hi he in
/-- The right mate of a 2-morphism for identity folds is the 2-morphism. -/
theorem cellEq_rightMateMap {A X : B} {g h : A ⟶ X} {α : g ⟶ h}
    {g₀ h₀ : M.tensorUnit ⟶ M.tensorUnit} {α₀ : g₀ ⟶ h₀} (hα : CellEq α α₀) :
    CellEq (rightMateMap M d i e α) α₀ :=
  CellEq.whiskerLeft_of_heq_id (eqToHom_heq_id _ _) <|
    CellEq.whiskerLeft_of_heq_id (tensorRight_obj_heq _ (coev_heq d i hi A)) <|
    CellEq.whiskerLeft_of_heq_id (eqToHom_heq_id _ _) <|
    CellEq.whiskerRight_of_heq_id (cellEq_tensorLeft_map _ (cellEq_tensorRight_map _ hα))
      (id_hom_comp_heq (tensorLeft_obj_heq _ (ev_heq d e he X)) (eqToHom_heq_id _ _))

include hi he in
/-- For identity folds and identity cusps, a right-over twist of a 1-endomorphism of the unit
object is its curl. -/
theorem cellEq_endCurl_of_isRightOverTwist (dd : ∀ A : B, d (d A) = A) (P : M.PlanarPivotal)
    (cC : ∀ A : B, snake M d i e A ≅ 𝟙 A) (cD : ∀ A : B, 𝟙 (d A) ≅ dualSnake M d i e A)
    (hC : ∀ A : B, ∃ h : _ = _, (cC A).hom = eqToHom h)
    (hD : ∀ A : B, ∃ h : _ = _, (cD A).hom = eqToHom h) {A X : B} (f : A ⟶ X)
    (f₀ : M.tensorUnit ⟶ M.tensorUnit) (hf : HEq f f₀)
    {θ : leftMate M d i e dd f ⟶ rightMate M d i e f}
    (hθ : IsRightOverTwist M d i e dd P cC cD f θ) :
    CellEq θ (endCurl P (mop f₀)).unmop := by
  have hR := fun {A X : B} {f : A ⟶ X} {f₀ : M.tensorUnit ⟶ M.tensorUnit} (h : HEq f f₀) =>
    rightMate_heq d i e hi he h
  have hL := leftMate_heq d i e hi he dd hf
  have hF := dual_heq P hf
  obtain ⟨eD, hD'⟩ := hD X
  obtain ⟨eC, hC'⟩ := hC A
  have hC'' := inv_eq_eqToHom _ _ hC'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := hθ
  refine CellEq.trans ?_ (cellEq_endCurl P f₀).symm
  refine CellEq.eqToHom_comp _ (CellEq.id_comp ?_ ?_)
  · rw [hD', eqToHom_whiskerRight]
    exact CellEq.eqToHom _ (hom_comp_heq (eqToHom_heq_id (rfl : d X = d X) M.tensorUnit) hL)
  refine CellEq.eqToHom_comp _ (CellEq.comp ?_ ?_)
  · refine CellEq.whiskerRight (cellEq_rightMateMap d i e hi he ?_) hL
    exact (cellEq_adj P hF).1.trans (CellEq.comp_eqToHom _ (CellEq.rfl' _)).symm
  refine CellEq.eqToHom_comp _ (CellEq.id_comp ?_ ?_)
  · rw [hC'']
    refine (CellEq.whiskerRight (cellEq_rightMateMap d i e hi he
      (α₀ := 𝟙 (P.dual f₀ ≫ f₀)) ?_) hL).trans (CellEq.of_eq (id_whiskerRight _ _))
    rw [eqToHom_whiskerRight, whiskerLeft_eqToHom]
    exact CellEq.eqToHom _ (hom_comp_heq hF
      (id_hom_comp_heq (eqToHom_heq_id (rfl : A = A) M.tensorUnit) hf))
  refine CellEq.eqToHom_comp _ (CellEq.id_comp ?_ ?_)
  · refine ((CellEq.whiskerLeft_of_heq_id (eqToHom_heq_id _ _)
      (CellEq.whiskerRight (cellEq_tensorRight_map _ (cellEq_interchange_inv_of_heq_id
        (f₀ := P.dual f₀) (coev_heq d i hi A)
        (id_hom_comp_heq (coev_heq d i hi X) (tensorLeft_obj_heq _ hF))))
      (q' := f₀ ≫ f₀) ?_)).trans ((CellEq.of_eq (id_whiskerRight _ _)).trans
        (CellEq.id (heq_of_eq (Strict.assoc _ _ _).symm))))
    exact id_hom_comp_heq (eqToHom_heq_id _ _) <|
      id_hom_comp_heq (tensorLeft_obj_heq _ (tensorRight_obj_heq _ (ev_heq d e he A))) <|
      id_hom_comp_heq (eqToHom_heq_id _ _) <|
      hom_comp_heq (tensorLeft_obj_heq _ (tensorRight_obj_heq _ hf)) <|
      id_hom_comp_heq (tensorLeft_obj_heq _ (ev_heq d e he X)) <|
      id_hom_comp_heq (eqToHom_heq_id _ _) hL
  refine CellEq.eqToHom_comp _ ?_
  refine CellEq.comp ?_ (CellEq.eqToHom_comp _ (CellEq.comp_eqToHom _ ?_))
  · rw [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    refine CellEq.trans ?_ (CellEq.eqToHom_comp _ (CellEq.comp_eqToHom _ (CellEq.rfl' _))).symm
    refine CellEq.whiskerLeft ?_ (CellEq.whiskerRight_of_heq_id
      ((cellEq_interchange hL ?_).1.trans (cellEq_endUnitBraiding_inv f₀ f₀).symm)
      (eqToHom_heq_id _ _))
    · exact id_hom_comp_heq (eqToHom_heq_id _ _) <|
        id_hom_comp_heq (tensorRight_obj_heq _ (coev_heq d i hi A)) <|
        id_hom_comp_heq (eqToHom_heq_id _ _) <| tensorRight_obj_heq _ (hR hF)
    · exact hom_comp_id_heq (tensorRight_obj_heq _ hf) (ev_heq d e he X)
  · refine CellEq.whiskerLeft_of_heq_id ?_
      (CellEq.whiskerRight (cellEq_tensorRight_map _ (cellEq_adj P hL).2) ?_)
    · exact id_hom_comp_heq (eqToHom_heq_id _ _) <|
        id_hom_comp_heq (tensorRight_obj_heq _ (coev_heq d i hi A)) (eqToHom_heq_id _ _)
    · exact hom_comp_id_heq (tensorLeft_obj_heq _ (tensorRight_obj_heq _ hf))
        (id_hom_comp_heq (tensorLeft_obj_heq _ (ev_heq d e he X)) (eqToHom_heq_id _ _))

end DouglasReutter
