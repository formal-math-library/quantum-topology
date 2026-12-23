import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConeNat
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Squares of split extensions over their algebra

All corners of the square of `T ⊕ N[j]` map to `T`, compatibly. So the square extends to a diagram
with `T` as terminal vertex, naturally in maps of algebras and semilinear maps of modules; over a
fixed `T` the terminal component of the map is the identity.

## Main definitions and results

* `DerivedGeometry.splitAugment`: the map `T ⊕ N[j] ⟶ T`.
* `DerivedGeometry.splitSquareOver`: the square with `T` as terminal vertex.
* `DerivedGeometry.isHomologyBijective_cornerAugment`: the discrete corners.
* `DerivedGeometry.splitSquareOverNat`: the map of squares, with
  `DerivedGeometry.splitSquareOverNat_star_id`.
* `DerivedGeometry.splitCylinder`: over a fixed algebra, the cylinder of a map of squares with one
  terminal vertex, with `DerivedGeometry.squareEnd_zero_comp_splitCylinder`,
  `DerivedGeometry.squareEnd_one_comp_splitCylinder` its ends.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

section

variable (k : Type u) [CommRing k] (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
  [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N] (j : ℤ)

/-- The map of a split extension to its algebra. -/
def splitAugment : squareZeroShift k T N j ⟶ CommDGAlgCat.ofAlgebra k T :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.fstHom k T N
      map_mem := fun {n} {x} hx => by
        by_cases hn : n = 0
        · subst hn
          exact mem_degreeZeroDeg_zero _
        · show TrivSqZeroExt.fst x ∈ degreeZeroDeg k T n
          rw [hx.1 hn]
          exact zero_mem _
      map_d := fun x => TrivSqZeroExt.fst_zero (R := T) (M := N) }

/-- The quotient by the module, as the algebra. -/
def quotientAugment :
    commQuotient (splitSquareZero k T N j).isDGIdeal_ann ⟶ CommDGAlgCat.ofAlgebra k T :=
  desc _ (splitAugment k T N j) fun x hx => by
    show TrivSqZeroExt.fst (R := T) (M := N) x = 0
    exact mem_shiftIdeal.1 hx

/-- The corners of the square over the algebra. -/
def cornerAugment : ∀ l : WithInitial WalkingCospan,
    (coneFunctor (splitSquareZero k T N j).squareCone).obj l ⟶ CommDGAlgCat.ofAlgebra k T
  | WithInitial.star => splitAugment k T N j
  | WithInitial.of WalkingCospan.left =>
    (splitSquareZero k T N j).toQuot ≫ quotientAugment k T N j
  | WithInitial.of WalkingCospan.right => quotientAugment k T N j
  | WithInitial.of WalkingCospan.one =>
    (splitSquareZero k T N j).baseRetraction ≫ quotientAugment k T N j

/-- The maps to the algebra are compatible. -/
theorem map_cornerAugment (a b : WithInitial WalkingCospan) (f : a ⟶ b) :
    (coneFunctor (splitSquareZero k T N j).squareCone).map f ≫ cornerAugment k T N j b =
      cornerAugment k T N j a := by
  refine DerivedGeometry.hom_ext_apply fun x => ?_
  match a, b, f with
  | WithInitial.star, WithInitial.star, _ => rfl
  | WithInitial.star, WithInitial.of WalkingCospan.left, _ => rfl
  | WithInitial.star, WithInitial.of WalkingCospan.right, _ => rfl
  | WithInitial.star, WithInitial.of WalkingCospan.one, _ => rfl
  | WithInitial.of _, WithInitial.of _, f =>
    cases f with
    | id => rfl
    | term i =>
      cases i
      · rfl
      · obtain ⟨a, rfl⟩ :=
          commQuotientMap_surjective (h := (splitSquareZero k T N j).isDGIdeal_ann) x
        rfl

/-- The square with the algebra as terminal vertex. -/
def splitSquareOver : WithTerminal (WithInitial WalkingCospan) ⥤ CommDGAlgCat.{u} k :=
  WithTerminal.lift (coneFunctor (splitSquareZero k T N j).squareCone) (cornerAugment k T N j)
    (map_cornerAugment k T N j)

/-- The quotient by the module is the algebra. -/
theorem quotientAugment_bijective :
    Function.Bijective (quotientAugment k T N j).hom.toAlgHom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun t => ⟨(commQuotientMap
    (h := (splitSquareZero k T N j).isDGIdeal_ann)).hom.toAlgHom (inl t : TrivSqZeroExt T N),
      fst_inl N t⟩⟩
  obtain ⟨x, rfl⟩ := commQuotientMap_surjective (h := (splitSquareZero k T N j).isDGIdeal_ann) q
  exact commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 hq)

/-- The discrete corners are the algebra up to quasi-isomorphism. -/
theorem isHomologyBijective_cornerAugment :
    IsHomologyBijective (cornerAugment k T N j (WithInitial.of WalkingCospan.left)) ∧
      IsHomologyBijective (cornerAugment k T N j (WithInitial.of WalkingCospan.right)) := by
  have hb := quotientAugment_bijective k T N j
  have hr : IsHomologyBijective (quotientAugment k T N j) :=
    isHomologyBijective_of_surjective _ hb.2 fun a ha _ => ⟨0, map_zero _, by
      rw [hb.1 (ha.trans (map_zero _).symm), map_zero]⟩
  exact ⟨(isHomologyBijective_of_surjective _ (splitSquareZero k T N j).toQuot_surjective
    fun _ ha hda => SquareZeroIdeals.exists_toQuot_primitive' _ ha hda).trans hr, hr⟩

end

variable {k : Type u} [CommRing k] {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
  [Algebra k T'] {N N' : Type u} [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
  [IsCentralScalar T N] [IsScalarTower k T N] [AddCommGroup N'] [Module k N'] [Module T' N']
  [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N'] (φ : T →ₐ[k] T')
  (ψ : N →+ N') (hψ : ∀ t n, ψ (t • n) = φ t • ψ n)

/-- The maps to the algebra commute with the maps of squares. -/
theorem splitConeNat_cornerAugment (j : ℤ) (l : WithInitial WalkingCospan) :
    (splitConeNat φ ψ hψ j).app l ≫ cornerAugment k T' N' j l =
      cornerAugment k T N j l ≫ CommDGAlgCat.ofAlgebraMap φ := by
  refine DerivedGeometry.hom_ext_apply fun x => ?_
  match l with
  | WithInitial.star => exact fst_extensionMap φ ψ hψ x
  | WithInitial.of WalkingCospan.left => exact fst_extensionMap φ ψ hψ _
  | WithInitial.of WalkingCospan.right =>
    obtain ⟨a, rfl⟩ := commQuotientMap_surjective (h := (splitSquareZero k T N j).isDGIdeal_ann) x
    exact fst_extensionMap φ ψ hψ a
  | WithInitial.of WalkingCospan.one =>
    obtain ⟨c, rfl⟩ := (splitSquareZero k T N j).toBase_surjective x
    exact fst_extensionMap φ ψ hψ _

/-- The map of squares with terminal vertices. -/
def splitSquareOverNat (j : ℤ) : splitSquareOver k T N j ⟶ splitSquareOver k T' N' j where
  app
    | WithTerminal.of l => (splitConeNat φ ψ hψ j).app l
    | WithTerminal.star => CommDGAlgCat.ofAlgebraMap φ
  naturality x y f := by
    match x, y, f with
    | WithTerminal.of a, WithTerminal.of b, f => exact (splitConeNat φ ψ hψ j).naturality f
    | WithTerminal.of a, WithTerminal.star, _ =>
      exact (splitConeNat_cornerAugment φ ψ hψ j a).symm
    | WithTerminal.star, WithTerminal.star, _ =>
      exact (Category.id_comp _).trans (Category.comp_id _).symm

omit [Module T' N'] [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N'] in
/-- Over a fixed algebra the terminal component is the identity. -/
theorem splitSquareOverNat_star_id {M : Type u} [AddCommGroup M] [Module k M] [Module T M]
    [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower k T M] (χ : N →+ M)
    (hχ : ∀ (t : T) n, χ (t • n) = AlgHom.id k T t • χ n) (j : ℤ) :
    (splitSquareOverNat (AlgHom.id k T) χ hχ j).app WithTerminal.star = 𝟙 _ :=
  rfl

/-- The shape of a cylinder of squares with one terminal vertex. -/
abbrev CylinderShape : Type := WithTerminal (WithInitial WalkingCospan × Fin 2)

/-- The cylinder of squares, in that of squares with terminal vertices. -/
def cylinderToProduct : CylinderShape ⥤ WithTerminal (WithInitial WalkingCospan) × Fin 2 :=
  WithTerminal.lift (Z := (WithTerminal.star, 1))
    (WithTerminal.incl.prod (𝟭 (Fin 2)))
    (fun a => Prod.mkHom (WithTerminal.starTerminal.from _) (homOfLE (Fin.le_last a.2)))
    fun _ _ _ => Prod.ext (WithTerminal.starTerminal.hom_ext _ _) (Subsingleton.elim _ _)

/-- An end of the cylinder. -/
def squareEnd (i : Fin 2) : WithTerminal (WithInitial WalkingCospan) ⥤ CylinderShape :=
  WithTerminal.map (CategoryTheory.Prod.sectL _ i)

variable {M : Type u} [AddCommGroup M] [Module k M] [Module T M] [Module Tᵐᵒᵖ M]
  [IsCentralScalar T M] [IsScalarTower k T M] (χ : N →+ M)
  (hχ : ∀ (t : T) n, χ (t • n) = AlgHom.id k T t • χ n)

/-- The cylinder of a map of squares over a fixed algebra. -/
def splitCylinder (j : ℤ) : CylinderShape ⥤ CommDGAlgCat.{u} k :=
  cylinderToProduct ⋙ CategoryTheory.Prod.swap _ _ ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (splitSquareOverNat (AlgHom.id k T) χ hχ j))

/-- The start of the cylinder is the square of the source. -/
theorem squareEnd_zero_comp_splitCylinder (j : ℤ) :
    squareEnd 0 ⋙ splitCylinder χ hχ j = splitSquareOver k T N j := by
  refine CategoryTheory.Functor.ext (fun x => by cases x <;> rfl) fun x y f => ?_
  match x, y, f with
  | WithTerminal.of a, WithTerminal.of b, f =>
    simp [squareEnd, splitCylinder, cylinderToProduct, splitSquareOver]
    rfl
  | WithTerminal.of a, WithTerminal.star, _ =>
    show (splitConeNat (AlgHom.id k T) χ hχ j).app a ≫ cornerAugment k T M j a =
      𝟙 _ ≫ cornerAugment k T N j a ≫ 𝟙 _
    rw [splitConeNat_cornerAugment, Category.id_comp]
    rfl
  | WithTerminal.star, WithTerminal.star, _ =>
    simp [squareEnd, splitCylinder, cylinderToProduct, splitSquareOver]
    rfl

/-- The end of the cylinder is the square of the target. -/
theorem squareEnd_one_comp_splitCylinder (j : ℤ) :
    squareEnd 1 ⋙ splitCylinder χ hχ j = splitSquareOver k T M j := by
  refine CategoryTheory.Functor.ext (fun x => by cases x <;> rfl) fun x y f => ?_
  match x, y, f with
  | WithTerminal.of a, WithTerminal.of b, f =>
    simp [squareEnd, splitCylinder, cylinderToProduct, splitSquareOver]
    rfl
  | WithTerminal.of a, WithTerminal.star, _ =>
    simp [squareEnd, splitCylinder, cylinderToProduct, splitSquareOver]
    rfl
  | WithTerminal.star, WithTerminal.star, _ =>
    simp [squareEnd, splitCylinder, cylinderToProduct, splitSquareOver]
    rfl

end DerivedGeometry

end
