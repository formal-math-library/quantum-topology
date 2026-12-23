import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationDevissage

/-!
# The derived tensor product over `O` keeps holonomic complexes

On a smooth scheme of finite type over a field of characteristic zero the derived tensor product
over `O` of two bounded complexes with holonomic cohomology is one: it suffices to treat two
modules, and on each chart with coordinates their derived tensor product is the Koszul complex of
the differences of the coordinates on the tensor product of the sections.

## Main results

* `ClassicalLanglands.holonomicComplexes_derivedTensorProduct`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} {n : ℕ}

/-- The differences of coordinates as central diagonal pairs of the chart. -/
abbrev diagonalPairScalars (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :=
  (differentialFrameOn X hU c).diagonalScalar (differentialFrameOn_coeff_algebraMap hU c) c.coord
    fun i j => c.deriv_coord i j

variable [Smooth X.hom] (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
  (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N)

omit [Smooth X.hom] in
/-- The first component of a pair of functions of the chart. -/
theorem pairsFst_diagonalFunctions_tmul (f g : Γ(X.left, U)) :
    (differentialFrameOn X hU c).pairsFst (differentialFrameOn_coeff_algebraMap hU c)
        ((differentialFrameOn X hU c).diagonalFunctions
          (differentialFrameOn_coeff_algebraMap hU c) (f ⊗ₜ g)) =
      mulOn X U f ⊗ₜ[k] mulOn X U g :=
  ((DifferentialFrame.pairsFst_diagonalFunctions _ _ _).trans
    (DifferentialFrame.prodCoeff_tmul _ _ f g)).trans
      (congrArg₂ (fun a b : differentialOperatorsOn X U => a ⊗ₜ[k] b)
        (coe_differentialFrameOn_coeff X hU c f) (coe_differentialFrameOn_coeff X hU c g))

omit [Smooth X.hom] in
/-- The second component of a pair of functions of the chart. -/
theorem pairsSnd_diagonalFunctions_eq_mulOn (b : Γ(X.left, U) ⊗[k] Γ(X.left, U)) :
    (differentialFrameOn X hU c).pairsSnd (differentialFrameOn_coeff_algebraMap hU c)
        ((differentialFrameOn X hU c).diagonalFunctions
          (differentialFrameOn_coeff_algebraMap hU c) b) =
      mulOn X U (Algebra.TensorProduct.lmul' k b) :=
  (DifferentialFrame.pairsSnd_diagonalFunctions _ _ _).trans
    (coe_differentialFrameOn_coeff X hU c _)

include hM hN hU c in
/-- Below minus the number of coordinates the cohomology of the tensor product vanishes on the
chart. -/
theorem subsingleton_stalk_pairHomology_of_lt {i : ℤ} (hi : i < -(n : ℤ)) {x : X.left}
    (hx : x ∈ U) : Subsingleton (DerivedTensor.stalkObj (pairHomology M N i).val x) :=
  subsingleton_stalk_pairHomology M N
    ((differentialFrameOn X hU c).pairsFst (differentialFrameOn_coeff_algebraMap hU c))
    ((differentialFrameOn X hU c).pairsSnd (differentialFrameOn_coeff_algebraMap hU c))
    (mulPrecomp_pairsFst hU c) (diagonalPairScalars hU c)
    (DifferentialFrame.pairsSnd_coordDifference _ _ c.coord)
    ((differentialFrameOn X hU c).diagonalFunctions (differentialFrameOn_coeff_algebraMap hU c))
    (pairsFst_diagonalFunctions_tmul hU c) (pairsSnd_diagonalFunctions_eq_mulOn hU c)
    c (fun _ => rfl) hU hM hN hi hx

include hM hN in
/-- On a chart the cohomology of the tensor product is given by a module of small characteristic
variety. -/
theorem exists_isStalkLocalization_pairHomology_chart (i : ℤ) :
    ∃ (W : ModuleCat.{u} (differentialOperatorsOn X U))
      (Λ : W →ₗ[differentialOperatorsOn X U] sectionsModule X (pairHomology M N i) U),
      (differentialFrameOn X hU c).HasCharDimLE W n ∧ IsStalkLocalization Λ := by
  obtain ⟨σ, g, hσ, hg⟩ : ∃ (σ : Type) (g : σ → Γ(X.left, U)), Finite σ ∧
      Algebra.adjoin k (Set.range g) = ⊤ := by
    have := finiteType_sections (X := X) hU
    obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k Γ(X.left, U)).FG)
    exact ⟨Fin s.card, fun l => (s.equivFin.symm l).1, inferInstance, by
      rw [Set.range_comp' Subtype.val, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
      exact hs⟩
  have hdim : ∀ P, IsHolonomicDModule P → (differentialFrameOn X hU c).HasCharDimLE
      ((linearSections X U).obj ((singleComplex P).X 0)) n := fun P hP =>
    (isHolonomicDModule_iff.1 ((IsHolonomicDModule (X := X)).prop_of_iso
      (HomologicalComplex.singleObjXSelf _ 0 P).symm hP)).2 ⟨U, hU⟩ n c
  exact exists_isStalkLocalization_pairHomology M N
    ((differentialFrameOn X hU c).pairsFst (differentialFrameOn_coeff_algebraMap hU c))
    ((differentialFrameOn X hU c).pairsSnd (differentialFrameOn_coeff_algebraMap hU c))
    (mulPrecomp_pairsFst hU c) (diagonalPairScalars hU c)
    (DifferentialFrame.pairsSnd_coordDifference _ _ c.coord)
    ((differentialFrameOn X hU c).diagonalFunctions (differentialFrameOn_coeff_algebraMap hU c))
    (pairsFst_diagonalFunctions_tmul hU c) (pairsSnd_diagonalFunctions_eq_mulOn hU c)
    c (fun _ => rfl) hU hM hN i
    ((differentialFrameOn X hU c).diagonalLift (differentialFrameOn_coeff_algebraMap hU c))
    (DifferentialFrame.pairsSnd_diagonalLift _ _)
    (DifferentialFrame.hasCharDimLE_homology_diagonalCone _ _ c.coord
      (fun i j => c.deriv_coord i j) _ _ hg
      (hdim M hM) (hdim N hN) i)

include hM hN in
/-- The cohomology of the tensor product of two holonomic modules is holonomic. -/
theorem isHolonomicDModule_pairHomology (i : ℤ) : IsHolonomicDModule (pairHomology M N i) :=
  isHolonomicDModule_of_forall_stalk_localization fun x => by
    obtain ⟨m, V, -, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    exact ⟨⟨V, hV⟩, m, c, hxV, exists_isStalkLocalization_pairHomology_chart M N hV c hM hN i⟩

variable (X) in
/-- **The derived tensor product over `O` of holonomic complexes is a holonomic complex.** -/
theorem holonomicComplexes_derivedTensorProduct [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ∀ A B, holonomicComplexes X A → holonomicComplexes X B →
      holonomicComplexes X ((derivedTensorProduct X).obj (A, B)) := by
  refine holonomicComplexes_derivedTensorProduct_of_modules X fun M N hM hN => ?_
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 inferInstance
  choose m V hle hxV hV hc using
    fun x : X.left => exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => (V x : Set X.left))
    fun x => (V x).isOpen.mem_nhds (hxV x)
  refine holonomicComplexes_derivedTensorProduct_single_of_homology M N (-(s.sup m : ℕ) : ℤ)
    (fun i hi => SheafOfModules.isZero_of_stalkAb _ fun y => ?_)
    (isHolonomicDModule_pairHomology M N hM hN)
  obtain ⟨x, hxs, hy⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ y))
  have := Finset.le_sup (f := m) hxs
  have := subsingleton_stalk_pairHomology_of_lt M N (hV x) (hc x).some hM hN
    (i := i) (by omega) hy
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

end ClassicalLanglands
