import Canon.CategoryTheory.Monoidal.Traced.Basic
import Canon.CategoryTheory.Monoidal.Traced.Iteration
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Canon.Models.Given_63bb22f5

namespace CategoryTheory.TracedIterationSanity

open Limits MonoidalCategory Opposite ZeroObject

universe v u

section Biproduct

/-- The biproduct of abelian groups `G ⊞ H` in `AddCommGrpCat` is the direct product `G × H`, with
the projections of `G × H` as biproduct projections. Catalogue: qt-def-biproduct. -/
theorem addCommGrp_biprod_eq_prod (G H : AddCommGrpCat.{0}) :
    ∃ e : (G ⊞ H : AddCommGrpCat) ≅ AddCommGrpCat.of (G × H),
      e.inv ≫ biprod.fst = AddCommGrpCat.ofHom (AddMonoidHom.fst G H) ∧
        e.inv ≫ biprod.snd = AddCommGrpCat.ofHom (AddMonoidHom.snd G H) :=
  ⟨AddCommGrpCat.biprodIsoProd G H, by simp, by simp⟩

/-- Degenerate case `πᵢ ∘ ιⱼ = δᵢⱼ` of the definition: `π₁ ∘ ι₁ = id`, `π₂ ∘ ι₁ = 0`,
`π₁ ∘ ι₂ = 0`, `π₂ ∘ ι₂ = id`. Catalogue: qt-def-biproduct. -/
theorem biprod_delta {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (A B : C) :
    (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.fst = 𝟙 A ∧ (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0 ∧
      (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.fst = 0 ∧ (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.snd = 𝟙 B :=
  ⟨biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd⟩

/-- Degenerate case: in a biproduct category `A ⊞ 0 ≅ A`, with inverse the injection `ι₁`.
Catalogue: qt-def-biproduct. -/
theorem biprod_zero_iso {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] (A : C) : ∃ e : A ⊞ (0 : C) ≅ A, e.inv = biprod.inl :=
  ⟨(isoBiprodZero (isZero_zero C)).symm, rfl⟩

end Biproduct

section Center

/-- In a cartesian center the right counit law `Δ_A ; (id ⊗ ✸_A) = ρ⁻¹` holds (derived from the
left one and commutativity). Catalogue: qt-def-cartesian-center. -/
theorem cartesianCenter_counit_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (R : CartesianCenter C) (A : C) :
    R.copy A ≫ A ◁ R.erase A = (ρ_ A).inv := by
  rw [← R.comm A, Category.assoc, ← BraidedCategory.braiding_naturality_left,
    ← Category.assoc, R.counit, leftUnitor_inv_braiding]

/-- The cartesian center given by Mathlib's copy-discard structure: copy `Δ[A]`, erase `ε[A]`,
for the braiding of the symmetry of the `CopyDiscardCategory`. -/
def cartesianCenterOfCopyDiscard (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [CopyDiscardCategory C] : CartesianCenter C where
  copy A := ComonObj.comul (X := A)
  erase A := ComonObj.counit (X := A)
  counit A := ComonObj.counit_comul A
  coassoc A := ComonObj.comul_assoc A
  comm A := IsCommComonObj.comul_comm A
  copy_tensor := CopyDiscardCategory.copy_tensor
  erase_tensor := CopyDiscardCategory.discard_tensor
  copy_unit := CopyDiscardCategory.copy_unit
  erase_unit := CopyDiscardCategory.discard_unit

/-- The comonoid structure `(copy A, erase A)` of an object in a cartesian center. -/
@[instance_reducible]
def comonObjOfCartesianCenter {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (R : CartesianCenter C) (A : C) : ComonObj A where
  counit := R.erase A
  comul := R.copy A
  counit_comul := R.counit A
  comul_counit := cartesianCenter_counit_right R A
  comul_assoc := R.coassoc A

/-- The copy-discard structure (Mathlib's `CopyDiscardCategory`) of a cartesian center on a
symmetric monoidal category, with the given symmetry. -/
@[instance_reducible]
def copyDiscardOfCartesianCenter {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [S : SymmetricCategory C] (R : CartesianCenter C) : CopyDiscardCategory C where
  toSymmetricCategory := S
  comonObj := comonObjOfCartesianCenter R
  isCommComonObj A := letI := comonObjOfCartesianCenter R A; ⟨R.comm A⟩
  copy_tensor := R.copy_tensor
  discard_tensor := R.erase_tensor
  copy_unit := R.copy_unit
  discard_unit := R.erase_unit

/-- Agreement with Mathlib, first direction: a copy-discard category (`CopyDiscardCategory C`)
carries a cartesian center for its symmetry, with copy maps `Δ[A]` and erase maps `ε[A]`.
Catalogue: qt-def-cartesian-center. -/
theorem cartesianCenter_of_copyDiscard (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [CopyDiscardCategory C] :
    ∃ R : CartesianCenter C, ∀ A : C, R.copy A = ComonObj.comul (X := A) ∧
      R.erase A = ComonObj.counit (X := A) :=
  ⟨cartesianCenterOfCopyDiscard C, fun _ => ⟨rfl, rfl⟩⟩

/-- Agreement with Mathlib, second direction: a cartesian center on a symmetric monoidal
category is a copy-discard category (`CopyDiscardCategory C`) whose symmetry is the given one and
whose copy and discard maps are the copy and erase maps of the center.
Catalogue: qt-def-cartesian-center. -/
theorem copyDiscard_of_cartesianCenter {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [S : SymmetricCategory C] (R : CartesianCenter C) :
    ∃ D : CopyDiscardCategory C, D.toSymmetricCategory = S ∧
      ∀ A : C, (D.comonObj A).comul = R.copy A ∧ (D.comonObj A).counit = R.erase A :=
  ⟨copyDiscardOfCartesianCenter R, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Every cartesian monoidal category has the diagonal `lift (𝟙 A) (𝟙 A)` and `toUnit A` as a
cartesian center. Catalogue: qt-def-cartesian-center. -/
theorem cartesianCenter_of_cartesian (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] : Nonempty (CartesianCenter C) :=
  ⟨{ copy := fun A => CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)
     erase := fun A => CartesianMonoidalCategory.toUnit A
     counit := fun _ => by
       apply CartesianMonoidalCategory.hom_ext
       · exact CartesianMonoidalCategory.toUnit_unique _ _
       · simp
     coassoc := fun _ => by cat_disch
     comm := fun _ => by cat_disch
     copy_tensor := fun _ _ => by cat_disch
     erase_tensor := fun _ _ => CartesianMonoidalCategory.toUnit_unique _ _
     copy_unit := by cat_disch
     erase_unit := CartesianMonoidalCategory.toUnit_unique _ _ }⟩

/-- In a co-cartesian center the merge map is right unital: `(id ⊗ ✷_A) ; ∇_A = ρ_A`.
Catalogue: qt-def-co-cartesian-center. -/
theorem cocartesianCenter_unit_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (R : CocartesianCenter C) (A : C) :
    A ◁ (R.erase (op A)).unop ≫ (R.copy (op A)).unop = (ρ_ A).hom := by
  simpa using congrArg Quiver.Hom.unop (cartesianCenter_counit_right R (op A))

/-- `Type` with the cartesian product has no co-cartesian center: the empty type carries no
unit map `PUnit ⟶ PEmpty`. Catalogue: qt-def-co-cartesian-center. -/
theorem isEmpty_cocartesianCenter_type : IsEmpty (CocartesianCenter (Type)) :=
  ⟨fun R => ((show (PUnit : Type) ⟶ PEmpty from (R.erase (op PEmpty)).unop) PUnit.unit).elim⟩

end Center

section Traces

/-- `Type` has no traced coproduct structure (the trace of `[inr, inr] : 1 ⨿ 1 ⟶ 0 ⨿ 1` would be
a map `1 ⟶ 0`). Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem isEmpty_coproductTrace_type : IsEmpty (CoproductTrace (Type)) :=
  ⟨fun R => (R.trace (coprod.desc coprod.inr coprod.inr :
    (PUnit : Type) ⨿ (PUnit : Type) ⟶ (PEmpty : Type) ⨿ (PUnit : Type)) PUnit.unit).elim⟩

/-- `Type` has no traced product structure (the trace of `1 ⨯ 0 ⟶ 0 ⨯ 0` would be a map
`1 ⟶ 0`). Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem isEmpty_productTrace_type : IsEmpty (ProductTrace (Type)) :=
  ⟨fun R => (R.trace (prod.lift prod.snd prod.snd :
    (PUnit : Type) ⨯ (PEmpty : Type) ⟶ (PEmpty : Type) ⨯ (PEmpty : Type)) PUnit.unit).elim⟩

/-- Degenerate case: the trace over the initial object of `g + id_⊥` is `g`.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem coproductTrace_trace_initial {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]
    (R : CoproductTrace C) {A B : C} (g : A ⟶ B) :
    R.trace (coprod.map g (𝟙 (⊥_ C))) = g := by
  rw [R.vanishing_unit]
  simp only [coprod.rightUnitor, coprod.map_desc, Category.comp_id]
  exact coprod.inl_desc _ _

/-- Degenerate case: the trace over the terminal object of `g × id_⊤` is `g`,
`Tr^⊤ (g × 𝟙) = g`. Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem productTrace_trace_terminal {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (R : ProductTrace C) {A B : C} (g : A ⟶ B) :
    R.trace (prod.map g (𝟙 (⊤_ C))) = g := by
  rw [R.vanishing_unit]
  simp
  rw [prod.lift_fst_assoc, Category.id_comp]

/-- The one-object category carries a coproduct trace.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem coproductTrace_punit_nonempty : Nonempty (CoproductTrace PUnit.{1}) :=
  ⟨{ trace := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
     naturality := by intros; exact Subsingleton.elim _ _
     dinaturality := by intros; exact Subsingleton.elim _ _
     superposing := by intros; exact Subsingleton.elim _ _
     vanishing_unit := by intros; exact Subsingleton.elim _ _
     vanishing_tensor := by intros; exact Subsingleton.elim _ _
     yanking := by intros; exact Subsingleton.elim _ _ }⟩

/-- The one-object category carries a product trace.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem productTrace_punit_nonempty : Nonempty (ProductTrace PUnit.{1}) :=
  ⟨{ trace := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
     naturality := by intros; exact Subsingleton.elim _ _
     dinaturality := by intros; exact Subsingleton.elim _ _
     superposing := by intros; exact Subsingleton.elim _ _
     vanishing_unit := by intros; exact Subsingleton.elim _ _
     vanishing_tensor := by intros; exact Subsingleton.elim _ _
     yanking := by intros; exact Subsingleton.elim _ _ }⟩

/-- In a traced biproduct category the trace of the zero map is zero.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem biproductTrace_trace_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] (R : CoproductTrace C) {A B U : C} :
    R.trace (0 : A ⨿ U ⟶ B ⨿ U) = 0 := by
  simpa using R.naturality (0 : A ⟶ A) (0 : A ⨿ U ⟶ B ⨿ U) (𝟙 B)

/-- In a traced biproduct category, `Tr^U (f ⊕ 0_U) = f`: feedback through the zero map does
nothing. Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem biproductTrace_trace_map_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] (R : CoproductTrace C) {A B U : C} (f : A ⟶ B) :
    R.trace (coprod.map f (0 : U ⟶ U)) = f := by
  have h1 : coprod.map f (0 : U ⟶ U) =
      coprod.map f (0 : U ⟶ ⊥_ C) ≫ coprod.map (𝟙 B) (0 : ⊥_ C ⟶ U) := by simp
  have h2 : coprod.map (𝟙 A) (0 : ⊥_ C ⟶ U) ≫ coprod.map f (0 : U ⟶ ⊥_ C) =
      coprod.map f (𝟙 (⊥_ C)) := by
    rw [coprod.map_map, Category.id_comp]
    congr 1
    exact initial.hom_ext _ _
  rw [h1, R.dinaturality, h2, R.vanishing_unit]
  simp [coprod.rightUnitor]
  rw [coprod.inl_desc]

end Traces

section CoproductAgreement

variable {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]

attribute [local instance] monoidalOfHasFiniteCoproducts symmetricOfHasFiniteCoproducts

/-- The right trace (`Traced.Basic`) of Mathlib's cocartesian monoidal structure
`monoidalOfHasFiniteCoproducts C` underlying a coproduct trace. Tightening, sliding and vanishing
are the fields of `CoproductTrace`; strength follows from superposing and tightening. -/
noncomputable def rightTraceOfCoproductTrace (R : CoproductTrace C) : RightTrace C where
  trace _ _ _ f := R.trace f
  tightening _ _ _ _ _ h f g := R.naturality h f g
  sliding f g := (R.dinaturality f g).symm
  vanishing_unit f := R.vanishing_unit f
  vanishing_tensor _ _ _ _ f := R.vanishing_tensor f
  strength X A B A' B' g f := by
    have h1 : (α_ A' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ B' B X).inv =
        (g ▷ A) ▷ X ≫ (α_ B' A X).hom ≫ B' ◁ f ≫ (α_ B' B X).inv := by
      rw [tensorHom_def, Category.assoc, associator_naturality_left_assoc]
    have h2 := R.naturality (g ▷ A) ((α_ B' A X).hom ≫ B' ◁ f ≫ (α_ B' B X).inv) (𝟙 _)
    rw [coprod.map_id_id, Category.comp_id, Category.comp_id] at h2
    rw [h1, tensorHom_def]
    exact h2.trans (congrArg _ (R.superposing B' f))

/-- Agreement: a coproduct trace is a right trace (`Traced.Basic`, qt-def-traced-monoidal-category)
for the cocartesian monoidal structure `monoidalOfHasFiniteCoproducts C`, with the same trace
maps, and it satisfies yanking `Tr^U (β_{U,U}) = id_U` for the symmetry
`symmetricOfHasFiniteCoproducts C`. Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem coproductTrace_rightTrace (R : CoproductTrace C) :
    ∃ T : RightTrace C, (∀ {A B U : C} (f : A ⨿ U ⟶ B ⨿ U), T.trace U f = R.trace f) ∧
      ∀ U : C, T.trace U (β_ U U).hom = 𝟙 U :=
  ⟨rightTraceOfCoproductTrace R, fun _ => rfl, R.yanking⟩

end CoproductAgreement

section ProductAgreement

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

private theorem tensorHom_eq_prodMap {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) :
    f ⊗ₘ g = prod.map f g := by
  apply CartesianMonoidalCategory.hom_ext <;> simp
  · exact (prod.map_fst f g).symm
  · exact (prod.map_snd f g).symm

private theorem whiskerRight_eq_prodMap {A B : C} (f : A ⟶ B) (X : C) :
    f ▷ X = prod.map f (𝟙 X) := by
  rw [← tensorHom_id, tensorHom_eq_prodMap]

private theorem whiskerLeft_eq_prodMap {A B : C} (f : A ⟶ B) (X : C) :
    X ◁ f = prod.map (𝟙 X) f := by
  rw [← id_tensorHom, tensorHom_eq_prodMap]

private theorem rightUnitor_inv_eq_prod (A : C) :
    (ρ_ A).inv = (Limits.prod.rightUnitor A).inv := by
  apply CartesianMonoidalCategory.hom_ext <;> simp
  · exact (prod.lift_fst _ _).symm
  · exact CartesianMonoidalCategory.toUnit_unique _ _

private theorem braiding_hom_eq_prod (A B : C) : (β_ A B).hom = (prod.braiding A B).hom := by
  apply CartesianMonoidalCategory.hom_ext <;> simp
  · exact (prod.lift_fst _ _).symm
  · exact (prod.lift_snd _ _).symm

/-- The right trace (`Traced.Basic`) of Mathlib's cartesian monoidal structure
`CartesianMonoidalCategory.ofHasFiniteProducts C` underlying a product trace. -/
noncomputable def rightTraceOfProductTrace (R : ProductTrace C) : RightTrace C where
  trace _ _ _ f := R.trace f
  tightening _ _ _ _ _ h f g := by
    rw [whiskerRight_eq_prodMap, whiskerRight_eq_prodMap]
    exact R.naturality h f g
  sliding f g := by
    rw [whiskerLeft_eq_prodMap, whiskerLeft_eq_prodMap]
    exact (R.dinaturality f g).symm
  vanishing_unit f := by
    rw [rightUnitor_inv_eq_prod]
    exact R.vanishing_unit f
  vanishing_tensor _ _ _ _ f := R.vanishing_tensor f
  strength X A B A' B' g f := by
    have h1 : (α_ A' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ B' B X).inv =
        (g ▷ A) ▷ X ≫ ((α_ B' A X).hom ≫ B' ◁ f ≫ (α_ B' B X).inv) ≫ 𝟙 (B' ⊗ B) ▷ X := by
      rw [id_whiskerRight, Category.comp_id, tensorHom_def, Category.assoc,
        associator_naturality_left_assoc]
    have h2 := R.naturality (g ▷ A) ((α_ B' A X).hom ≫ B' ◁ f ≫ (α_ B' B X).inv) (𝟙 (B' ⊗ B))
    rw [← whiskerRight_eq_prodMap, ← whiskerRight_eq_prodMap] at h2
    refine (congrArg R.trace h1).trans (h2.trans ?_)
    rw [Category.comp_id, tensorHom_def]
    congr 1
    have h3 := R.superposing B' f
    rw [← whiskerLeft_eq_prodMap] at h3
    exact (congrArg (fun k => R.trace ((α_ B' A X).hom ≫ k ≫ (α_ B' B X).inv))
      (whiskerLeft_eq_prodMap f B')).trans h3

/-- Agreement, dual: a product trace is a right trace (`Traced.Basic`) for the cartesian monoidal
structure `CartesianMonoidalCategory.ofHasFiniteProducts C`, with the same trace maps, and it
satisfies yanking for the cartesian symmetry.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
theorem productTrace_rightTrace (R : ProductTrace C) :
    ∃ T : RightTrace C, (∀ {A B U : C} (f : A ⨯ U ⟶ B ⨯ U), T.trace U f = R.trace f) ∧
      ∀ U : C, T.trace U (β_ U U).hom = 𝟙 U :=
  ⟨rightTraceOfProductTrace R, fun _ => rfl, fun U => by
    change R.trace (β_ U U).hom = 𝟙 U
    rw [braiding_hom_eq_prod]
    exact R.yanking U⟩

end ProductAgreement

section Operators

/-- An iteration operator does not iterate a map that exits at once: `iter (f ; inl) = f`.
Catalogue: qt-def-iteration-operator. -/
theorem iter_comp_inl {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]
    (R : IterationOperator C) {A X : C} (f : X ⟶ A) :
    R.iter (f ≫ coprod.inl : X ⟶ A ⨿ X) = f := by
  rw [R.iteration, Category.assoc, coprod.inl_desc, Category.comp_id]

/-- `Type` has no iteration operator (`iter inr` would be a map `PUnit ⟶ PEmpty`).
Catalogue: qt-def-iteration-operator. -/
theorem isEmpty_iterationOperator_type : IsEmpty (IterationOperator (Type)) :=
  ⟨fun R => (R.iter (coprod.inr : (PUnit : Type) ⟶ (PEmpty : Type) ⨿ (PUnit : Type))
    PUnit.unit).elim⟩

/-- A fixed point operator applied to a map ignoring its fed-back input returns that map:
`fix (π₁ ; h) = h`. Catalogue: qt-def-fixed-point-operator. -/
theorem fix_fst_comp {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (R : FixedPointOperator C) {A X : C} (h : A ⟶ X) :
    R.fix (prod.fst ≫ h : A ⨯ X ⟶ X) = h := by
  rw [R.fixedPoint, prod.lift_fst_assoc, Category.id_comp]

/-- `Type` has no fixed point operator (`fix π₂` would be a map `PUnit ⟶ PEmpty`).
Catalogue: qt-def-fixed-point-operator. -/
theorem isEmpty_fixedPointOperator_type : IsEmpty (FixedPointOperator (Type)) :=
  ⟨fun R => (R.fix (prod.snd : (PUnit : Type) ⨯ (PEmpty : Type) ⟶ (PEmpty : Type))
    PUnit.unit).elim⟩

/-- The operator of an iteration theory satisfies `iter (f ; inl) = f`.
Catalogue: qt-def-iteration-theory. -/
theorem iterationTheory_iter_comp_inl {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]
    (R : IterationTheory C) {A X : C} (f : X ⟶ A) :
    R.iter (f ≫ coprod.inl : X ⟶ A ⨿ X) = f :=
  iter_comp_inl R.toIterationOperator f

/-- `Type` is not an iteration theory. Catalogue: qt-def-iteration-theory. -/
theorem isEmpty_iterationTheory_type : IsEmpty (IterationTheory (Type)) :=
  ⟨fun R => isEmpty_iterationOperator_type.false R.toIterationOperator⟩

/-- The one-object category is an iteration theory: the iteration-operator laws and the
commutative identity hold there. Catalogue: qt-def-iteration-theory. -/
theorem iterationTheory_punit_nonempty : Nonempty (IterationTheory PUnit.{1}) :=
  ⟨{ iter := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
     naturality := by intros; exact Subsingleton.elim _ _
     dinaturality := by intros; exact Subsingleton.elim _ _
     iteration := by intros; exact Subsingleton.elim _ _
     diagonal := by intros; exact Subsingleton.elim _ _
     commutative := by intros; exact Subsingleton.elim _ _ }⟩

/-- The commutative identity: its `n = 1` instance (where `ρ₀ = id` is forced)
holds for every iteration operator, by dinaturality and the iteration law.
Catalogue: qt-def-iteration-theory. -/
theorem iterationOperator_commutative_one {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]
    (R : IterationOperator C) {A X : C} (ρ : Fin 1 → Fin 1 → Fin 1)
    (f : X ⟶ A ⨿ ∐ fun _ : Fin 1 => X) :
    R.iter (Sigma.desc fun i =>
        f ≫ coprod.map (𝟙 A) (Sigma.desc fun j => Sigma.ι (fun _ : Fin 1 => X) (ρ i j))) =
      Sigma.desc (fun _ => 𝟙 X) ≫ R.iter (f ≫ coprod.map (𝟙 A) (Sigma.desc fun _ => 𝟙 X)) := by
  have hρ : ∀ i, (Sigma.desc fun j => Sigma.ι (fun _ : Fin 1 => X) (ρ i j)) = 𝟙 _ := by
    intro i
    ext j
    simp [Subsingleton.elim (ρ i j) j]
  have h1 : (Sigma.desc fun i =>
        f ≫ coprod.map (𝟙 A) (Sigma.desc fun j => Sigma.ι (fun _ : Fin 1 => X) (ρ i j))) =
      Sigma.desc (fun _ => 𝟙 X) ≫ f := by
    ext i
    simp [hρ]
  rw [h1, R.dinaturality]
  conv_lhs => rw [R.iteration]
  rw [Category.assoc]

/-- The commutative identity of an iteration theory, instance `n = 1`, applied to a map that exits
at once: it reduces to `iter (f ; inl) = f`. Catalogue: qt-def-iteration-theory. -/
theorem iterationTheory_commutative_one_inl {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]
    (R : IterationTheory C) {A X : C} (g : X ⟶ A) :
    R.iter (Sigma.desc fun _ : Fin 1 => g ≫ coprod.inl : (∐ fun _ : Fin 1 => X) ⟶ A ⨿ _) =
      Sigma.desc (fun _ => 𝟙 X) ≫ g := by
  have h := R.commutative 1 (fun _ j => j) (g ≫ coprod.inl)
  simp only [Category.assoc, coprod.inl_map, Category.id_comp] at h
  rwa [iter_comp_inl R.toIterationOperator g] at h

/-- A repetition operation sends the zero endomorphism to the identity: `0* = id`.
Catalogue: qt-def-repetition-operator-kleene-star. -/
theorem star_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (R : RepetitionOperator C) (A : C) : R.star (0 : A ⟶ A) = 𝟙 A := by
  rw [R.star_unfold, comp_zero]
  exact (SemiadditiveOfBinaryBiproducts.isUnital_leftAdd A A).right_id (𝟙 A)

/-- `f*` commutes with `f`: `f* ; f = f ; f*` (dinaturality with `g = id`).
Catalogue: qt-def-repetition-operator-kleene-star. -/
theorem star_comm {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (R : RepetitionOperator C) {A : C} (f : A ⟶ A) : R.star f ≫ f = f ≫ R.star f := by
  simpa using (R.star_dinat f (𝟙 A)).symm

/-- In a preadditive category a repetition operation forces `𝟙 A = 0` for every object
(`1* = 1 + 1*`). Catalogue: qt-def-repetition-operator-kleene-star. -/
theorem id_eq_zero_of_repetitionOperator {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] (R : RepetitionOperator C) (A : C) : 𝟙 A = 0 := by
  have h := R.star_unfold (𝟙 A)
  simp only [SemiadditiveOfBinaryBiproducts.leftAdd, biprod.lift_desc, Category.comp_id] at h
  have h2 : 𝟙 A + R.star (𝟙 A) = 0 + R.star (𝟙 A) := by rw [zero_add]; exact h.symm
  exact add_right_cancel h2

/-- Abelian groups admit no repetition operation.
Catalogue: qt-def-repetition-operator-kleene-star. -/
theorem isEmpty_repetitionOperator_addCommGrp : IsEmpty (RepetitionOperator AddCommGrpCat.{0}) :=
  ⟨fun R => by
    have h := congrArg (fun f => f.hom (1 : ℤ))
      (id_eq_zero_of_repetitionOperator R (AddCommGrpCat.of ℤ))
    simp at h⟩

end Operators

section Inhabitants

/-- `Type` with the diagonal `a ↦ (a, a)` and the terminal map as a cartesian center (Selinger
§6.6: a cartesian category is its own cartesian center). Catalogue: qt-def-cartesian-center. -/
def typeCartesianCenter : CartesianCenter (Type u) where
  copy A := CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)
  erase A := CartesianMonoidalCategory.toUnit A
  counit _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact CartesianMonoidalCategory.toUnit_unique _ _
    · simp
  coassoc _ := by cat_disch
  comm _ := by cat_disch
  copy_tensor _ _ := by cat_disch
  erase_tensor _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  copy_unit := by cat_disch
  erase_unit := CartesianMonoidalCategory.toUnit_unique _ _

/-- The copy map of `typeCartesianCenter` is the diagonal `a ↦ (a, a)`.
Catalogue: qt-def-cartesian-center. -/
theorem typeCartesianCenter_copy_apply (A : Type u) (a : A) :
    typeCartesianCenter.copy A a = (a, a) := rfl

/-- The first projection of the copy map is the identity: `Δ_A ≫ π₁ = 𝟙 A`.
Catalogue: qt-def-cartesian-center. -/
theorem typeCartesianCenter_copy_fst (A : Type u) :
    typeCartesianCenter.copy A ≫ CartesianMonoidalCategory.fst A A = 𝟙 A := by
  simp [typeCartesianCenter]

/-- The one-object category carries a coproduct trace; degenerate (all parallel maps are equal).
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
def coproductTracePUnit : CoproductTrace PUnit.{1} where
  trace := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
  naturality := by intros; exact Subsingleton.elim _ _
  dinaturality := by intros; exact Subsingleton.elim _ _
  superposing := by intros; exact Subsingleton.elim _ _
  vanishing_unit := by intros; exact Subsingleton.elim _ _
  vanishing_tensor := by intros; exact Subsingleton.elim _ _
  yanking := by intros; exact Subsingleton.elim _ _

/-- The one-object category carries a product trace; degenerate.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
def productTracePUnit : ProductTrace PUnit.{1} where
  trace := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
  naturality := by intros; exact Subsingleton.elim _ _
  dinaturality := by intros; exact Subsingleton.elim _ _
  superposing := by intros; exact Subsingleton.elim _ _
  vanishing_unit := by intros; exact Subsingleton.elim _ _
  vanishing_tensor := by intros; exact Subsingleton.elim _ _
  yanking := by intros; exact Subsingleton.elim _ _

/-- The one-object category carries an iteration operator; degenerate.
Catalogue: qt-def-iteration-operator. -/
def iterationOperatorPUnit : IterationOperator PUnit.{1} where
  iter := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
  naturality := by intros; exact Subsingleton.elim _ _
  dinaturality := by intros; exact Subsingleton.elim _ _
  iteration := by intros; exact Subsingleton.elim _ _
  diagonal := by intros; exact Subsingleton.elim _ _

/-- The one-object category carries a fixed point operator; degenerate.
Catalogue: qt-def-fixed-point-operator. -/
def fixedPointOperatorPUnit : FixedPointOperator PUnit.{1} where
  fix := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
  naturality := by intros; exact Subsingleton.elim _ _
  dinaturality := by intros; exact Subsingleton.elim _ _
  fixedPoint := by intros; exact Subsingleton.elim _ _
  diagonal := by intros; exact Subsingleton.elim _ _

/-- The one-object category is an iteration theory; degenerate.
Catalogue: qt-def-iteration-theory. -/
def iterationTheoryPUnit : IterationTheory PUnit.{1} where
  iter := fun _ => homOfLE (le_of_eq (Subsingleton.elim _ _))
  naturality := by intros; exact Subsingleton.elim _ _
  dinaturality := by intros; exact Subsingleton.elim _ _
  iteration := by intros; exact Subsingleton.elim _ _
  diagonal := by intros; exact Subsingleton.elim _ _
  commutative := by intros; exact Subsingleton.elim _ _

end Inhabitants

end CategoryTheory.TracedIterationSanity

namespace Given_63bb22f5

namespace GivenExample

def target : Prop :=
    ∃ (C : Type)
      (inst1 : CategoryTheory.Category.{0, 0} C)
      (inst2 : CategoryTheory.Limits.HasZeroMorphisms.{0, 0} C)
      (inst3 : CategoryTheory.Limits.HasBinaryBiproducts.{0, 0} C),
      Nontrivial.{0} C ∧
      Nonempty.{1} (CategoryTheory.RepetitionOperator.{0, 0} C)

end GivenExample

namespace FinRelModel

open CategoryTheory CategoryTheory.Limits

section Relations

variable {α β : Type}

end Relations

/-- Reflexive-transitive closure is a repetition operator on finite sets and relations. -/
def repetitionOperator : RepetitionOperator.{0, 0} Code where
  star := kleeneStar
  star_unfold := kleeneStar_unfold
  star_add := kleeneStar_add
  star_dinat := kleeneStar_dinat

end FinRelModel

/-- `CategoryTheory.RepetitionOperator` has a term: reflexive-transitive closure, on the category
`FinRelModel.Code` of finite sets and relations. -/
theorem GivenExample.solution : GivenExample.target :=
  ⟨FinRelModel.Code, FinRelModel.category, FinRelModel.hasZeroMorphisms, FinRelModel.hasBinaryBiproducts,
    FinRelModel.nontrivial, ⟨FinRelModel.repetitionOperator⟩⟩

/-- Example: `FinRelModel.Code` carries a repetition operator, witnessed by the explicit term
`FinRelModel.repetitionOperator`. -/
theorem example_RepetitionOperator : Nonempty (CategoryTheory.RepetitionOperator FinRelModel.Code) :=
  Nonempty.intro FinRelModel.repetitionOperator

end Given_63bb22f5

