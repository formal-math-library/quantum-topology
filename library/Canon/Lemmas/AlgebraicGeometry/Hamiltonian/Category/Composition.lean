/-
Composition of affine Hamiltonian schemes of finite type over reductive groups.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Moment
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Composite
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeUnique
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ReducedComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherNotions.Hamiltonian.Associativity

/-!
# Composition of affine Hamiltonian schemes

The affine Hamiltonian schemes of finite type of two reductive groups compose through the zero
fibre of the moment map, and the reduced ones through the reduced zero fibre.  Either composition is
associative up to isomorphism, with the cotangent bundles as units.

## Main results

* `HamiltonianAlgebra.exists_isCompositeThrough`, `HamiltonianAlgebra.IsCompositeThrough.assoc`,
  `HamiltonianAlgebra.IsCotangent.isCompositeThrough_left`,
  `HamiltonianAlgebra.IsCotangent.isCompositeThrough_right`: existence, associativity and units.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule FurtherNotions.Hamiltonian FurtherTheorems.MooreTachikawa

namespace HamiltonianAlgebra

variable {G H K L : ComplexAlgebraicGroup} {reduced : Prop}

/-- Composites are unique up to isomorphism. -/
theorem IsCompositeThrough.isomorphic {X X' : Between G H} {Y Y' : Between H K} {Z Z' : Between G K}
    (h : IsCompositeThrough reduced X Y Z) (hX : X.Isomorphic X') (hY : Y.Isomorphic Y')
    (h' : IsCompositeThrough reduced X' Y' Z') : Z.Isomorphic Z' := by
  by_cases hr : reduced
  exacts [IsReducedComposite.isomorphic hX hY (h.1 hr) (h'.1 hr),
    IsComposite.isomorphic hX hY (h.2 hr) (h'.2 hr)]

/-- A composite of schemes of finite type is of finite type. -/
theorem IsCompositeThrough.isMorphism (hH : IsReductive ℂ H.functions) {X : Between G H}
    {Y : Between H K} {Z : Between G K} (h : IsCompositeThrough reduced X Y Z)
    (hX : X.IsMorphism reduced) (hY : Y.IsMorphism reduced) : Z.IsMorphism reduced := by
  have := hX.finiteType
  have := hY.finiteType
  have : Algebra.Smooth ℂ H.functions := hH.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral hH.hasStableComplements
  have hS := fun z ↦ mem_invariantsModulo_bot (X := X) (Y := Y) (z := z)
  obtain ⟨π, hπ⟩ := (isCompositeThrough_iff_fixed (μ := fun _ ↦ μ) (fun _ ↦ hμ) hS).1 h
  have hsurj := hπ.surjective
  constructor
  · have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
      .trans (S := X.carrier) inferInstance inferInstance
    have : Algebra.FiniteType ℂ (invariantsModulo X Y ⊥) :=
      (Subalgebra.fg_iff_finiteType _).1 (GarsideBaxter.MooreTachikawa.fg_fixed
        (d := fun _ : Unit ↦ X.target.tensor Y.source) hμ (fun _ _ h ↦ (h rfl).elim) fun x ↦
          (hS x).trans (forall₂_congr fun _ g ↦ by rw [HamiltonianAction.tensor_act]; rfl))
    exact .of_surjective π hsurj
  · refine fun hr ↦ ⟨fun z ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj z
    rw [← map_pow, hπ.eq_zero_iff, fibreIdeal_of hr] at hn
    rw [hπ.eq_zero_iff, fibreIdeal_of hr]
    exact Ideal.mem_radical_of_pow_mem hn

/-- Composites exist. -/
theorem exists_isCompositeThrough (hG : IsReductive ℂ G.functions) (hH : IsReductive ℂ H.functions)
    (hK : IsReductive ℂ K.functions) {X : Between G H} {Y : Between H K}
    (hX : X.IsMorphism reduced) (hY : Y.IsMorphism reduced) :
    ∃ Z : Between G K, IsCompositeThrough reduced X Y Z := by
  have := hX.finiteType
  have := hY.finiteType
  have : Algebra.Smooth ℂ G.functions := hG.1
  have : Algebra.Smooth ℂ H.functions := hH.1
  have : Algebra.Smooth ℂ K.functions := hK.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral hH.hasStableComplements
  by_cases hr : reduced
  · exact (exists_isReducedComposite (μ := fun _ ↦ μ) (fun _ ↦ hμ) X Y).imp fun _ h ↦
      ⟨fun _ ↦ h, fun h' ↦ (h' hr).elim⟩
  · exact (exists_isComposite X Y hμ).imp fun _ h ↦ ⟨fun h' ↦ (hr h').elim, fun _ ↦ h.2⟩

/-- Composition is associative up to isomorphism. -/
theorem IsCompositeThrough.assoc (hH : IsReductive ℂ H.functions) (hK : IsReductive ℂ K.functions)
    {X : Between G H} {Y : Between H K} {W : Between K L} {U : Between G K} {V : Between H L}
    {P Q : Between G L} (hU : IsCompositeThrough reduced X Y U)
    (hP : IsCompositeThrough reduced U W P) (hV : IsCompositeThrough reduced Y W V)
    (hQ : IsCompositeThrough reduced X V Q) : P.Isomorphic Q := by
  have : Algebra.Smooth ℂ H.functions := hH.1
  have : Algebra.Smooth ℂ K.functions := hK.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  have : Nontrivial K.functions :=
    (Bialgebra.counitAlgHom ℂ K.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral hH.hasStableComplements
  obtain ⟨ν, hν⟩ := exists_isNormalizedIntegral hK.hasStableComplements
  by_cases hr : reduced
  · exact isReducedComposite_assoc (μ := fun _ ↦ μ) (fun _ ↦ hμ) (η := fun _ ↦ ν) (fun _ ↦ hν)
      (hU.1 hr) (hP.1 hr) (hV.1 hr) (hQ.1 hr)
  · exact IsComposite.isomorphic_assoc (hU.2 hr) (hV.2 hr) (hP.2 hr) (hQ.2 hr) hμ hν

/-- The cotangent bundle is a left unit. -/
theorem IsCotangent.isCompositeThrough_left [Algebra.Smooth ℂ G.functions] {T : Between G G}
    (hT : T.IsCotangent) {X : Between G H} (hX : X.IsMorphism reduced) :
    IsCompositeThrough reduced T X X :=
  ⟨fun hr ↦
    haveI := hX.isReduced hr
    isReducedComposite_cotangent_left T hT X, fun _ ↦ isComposite_cotangent_left T hT X⟩

/-- The cotangent bundle is a right unit. -/
theorem IsCotangent.isCompositeThrough_right [Algebra.Smooth ℂ H.functions] {T : Between H H}
    (hT : T.IsCotangent) {X : Between G H} (hX : X.IsMorphism reduced) :
    IsCompositeThrough reduced X T X :=
  ⟨fun hr ↦
    haveI := hX.isReduced hr
    isReducedComposite_cotangent_right X T hT, fun _ ↦ isComposite_cotangent_right X T hT⟩

/-- The cotangent bundle is of finite type and reduced. -/
theorem IsCotangent.isMorphism {T : Between G G} (hT : T.IsCotangent) : T.IsMorphism reduced := by
  obtain ⟨e, -⟩ := hT
  have := isReduced_cotangentFunctions G
  have := ComplexAlgebraicGroup.finiteType_cotangentFunctions G
  exact ⟨.equiv inferInstance e, fun _ ↦ isReduced_of_injective e.symm e.symm.injective⟩

end HamiltonianAlgebra
