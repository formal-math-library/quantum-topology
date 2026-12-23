/-
Tests for the state space of the Crane–Yetter theory.
-/
import Canon.CraneYetter.InvariantValue.Sanity
import Canon.CraneYetter.StateSpace
import Canon.CraneYetter.StateSpace.Witnesses.DualNumbers
import Canon.FusionTheory.Nondegenerate.Sanity
import Canon.Lemmas.CraneYetter.ConeLabels
import Canon.Lemmas.CraneYetter.CylinderScaling
import Canon.Lemmas.CraneYetter.IdBasis
import Canon.Lemmas.CraneYetter.PointedLines
import Canon.Lemmas.CraneYetter.SpherePrismLabels
import Canon.Lemmas.CraneYetter.SpherePrismSymbols
import Canon.Lemmas.CraneYetter.StatePointed
import Canon.Lemmas.CraneYetter.TrivialBraidingCylinder
import Canon.Lemmas.FiniteGauge.CylinderDimension
import Canon.Lemmas.EulerStructure.TorusKuhnCorrespondence
import Canon.Lemmas.FurtherTheory.CraneYetter.TorusPairing
import Canon.Lemmas.LatticeConjectures.CraneYetter.CylinderTransport
import Canon.Lemmas.LatticeConjectures.CraneYetter.Orientation
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismBases
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.FibonacciTwist
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.FurtherNotions.CraneYetter.ModularStateSpace
import Canon.Lemmas.SingularHomology.TorusBetti
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.Lemmas.TensorCat.PointedHomBasis
import Canon.Lemmas.Triangulation.SolidSimplexPrism
import Canon.Models.LatticeConjectures.CategoryWitness

/-!
# Tests for the Crane–Yetter state space

* `finrank_stateSpace_fgModuleCat`: for vector spaces every triangulated oriented 3-manifold has
  a one-dimensional space, whatever cylinder is used (`cylinderOperator_const`,
  `finrank_stateSpace_const`).
* `cylinderOperator_edge`: with `D = 2` the cylinder over an edge has the entry `1`: the power of
  `D` counts the vertices and edges outside the top end.
* `cylinderOperator_edge_twist_two`: with one label of dimension `2`, so that `D = 4`, that entry is
  `1 / 4`: `D` adds up the squares of the dimensions.
* `cylinderOperator_triangle`: the triangles of the top end carry no dimension.
* `cylinderOperator_sphere`: over the boundary of the 4-simplex, with one label of dimension
  `u`, the entry is `u ^ (-20)`: the twenty symbols are not `1`, and a negative 4-simplex does not
  count as a positive one.
* `cylinderOperator_sphere_basis`: multiplying the basis vector of the labels `(1, 1, 1, 1)` by `a`
  multiplies the entry from the labels `0` to the labels `1` by `a`: a positive 4-simplex takes
  the vectors at its even faces and the dual vectors at its odd faces.
* `stateSpace_sphere_line`: for the graded vector spaces of a finite group, braided by a bicharacter
  `b` that need not be symmetric, the boundary of the 4-simplex has many states and the space is the
  line of `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹`, the crossings of the network of the 4-simplex.
* `cylinderOperator_sphere_pointed_idempotent`: for the pointed category, which gives the same
  operator (`cylinderOperator_lineBasis`), it is idempotent, with entries `|G| ^ (-6) ω(γ) ω(β)⁻¹`
  (`cylinderOperator_sphere_pointed`), so the power of `D` is the one with which stacking
  multiplies.
* `nonempty_stateSpace_linearEquiv_line_bases`: for those graded vector spaces the space does not
  depend on the bases, for every triangulation and every oriented cylinder.
* `stateSpace_const_cylinder`: with one label it is the same for any two cylinders.
* `nonempty_stateSpace_linearEquiv_bases`, `nonempty_stateSpace_linearEquiv_prism_bases`: for
  every premodular category the space does not depend on the bases, over every cylinder in which a
  tetrahedron lies on at most two 4-simplices and over the prism of a closed oriented 3-manifold.
* `exists_stateSpace_linearEquiv_prism`: a cylinder with the staircases as simplices has the space
  of the prism, and `subsingleton_cylinder_orientation`: over a
  3-manifold a cylinder has one orientation.
* `finrank_stateSpace_trivialBraiding`: for graded vector spaces of `ℤ/2` with trivial braiding
  every cylinder over every triangulation gives the dimension `2 ^ b₂`
  (`nonempty_stateSpace_linearEquiv_trivialBraiding`: one space for all triangulations and
  cylinders), and `finrank_stateSpace_threeTorus`: the 3-torus, which is not simply connected,
  has a space of dimension `8`.
* `stateSpace_sphere_zmod_three`: for the cube root of unity `ω` on `ℤ/3` every vector has at the
  states with the labels `1`, `0`, `-1` on `123`, `034`, `134` `ω` times its value at the zero
  state: inverted crossings would give `ω⁻¹`.
* `finrank_stateSpace_sphere_zmod_three`: of the functions of its `3 ^ 6` states only a line is in
  the space.
* `finrank_stateSpace_threeTorus_muger`: for the graded vector spaces of every bicharacter on a
  finite field the 3-torus has a space of dimension `|R| ^ 3`, with `R` the elements that braid
  trivially both ways round: `finrank_stateSpace_threeTorus_zmod_three` is `1` for `ω ^ (x y)` on
  `ℤ/3`, which is not symmetric, and `finrank_stateSpace_threeTorus_fermion` is `8` for
  `(-1) ^ (x y)` on `ℤ/2`, which braids non-trivially but symmetrically.
* `finrank_stateSpace_eq_one_of_isModular`: a unitary modular category gives every closed oriented
  3-manifold a line, whatever triangulation and bases are taken, and
  `finrank_stateSpace_fibonacci` is the case of the Fibonacci category, with a label whose dimension
  is the golden ratio (`isSimpleLabelling_fibonacci`).
* `finrank_stateSpace_line_symmetric`: a symmetric braiding gives `|F| ^ b₂` over every
  triangulation and every cylinder.
* `isSimpleLabelling_unit_fgModuleCat`, `isPremodular_and_isSimpleLabelling_line`: the labels of
  these examples are the simple objects; `not_isSimpleLabelling_unit_fin_two`,
  `not_isSimpleLabelling_of_isEmpty`, `not_isSimpleLabelling_line_zero`: a repeated simple, no
  label and a single line are not.
* `not_isSimpleLabelling_smulAut`, `not_isSimpleLabelling_fdRep_cyclicTwo`,
  `not_isSimpleLabelling_complex`: a twist that is not ribbon, a category that is not semisimple
  and a simple object with non-scalar endomorphisms are excluded.
* `eq_zero_of_isSimpleLabelling`: in a category with kernels, so in every premodular one, there are
  no nonzero maps between different labels. `not_isPremodular_dualRank`: a category with simple
  objects and nonzero maps between them is not premodular.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

section Const

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- With one label and one vector in each basis there is one state. -/
theorem subsingleton_state : Subsingleton (State T fun _ _ _ _ : Unit => Unit) :=
  ⟨fun s t => by
    obtain ⟨l, b⟩ := s
    obtain ⟨l', b'⟩ := t
    obtain rfl : l = l' := funext fun _ => Subsingleton.elim _ _
    obtain rfl : b = b' := funext fun _ => Subsingleton.elim _ _
    rfl⟩

/-- Property (one label). With one label whose object `U` has scalar endomorphisms of `U ⊗ U`,
`U`, `U ⊗ U` and `U ⊗ U ⊗ U` of dimension `1` and identities as basis vectors, every entry of
the state sum of every cylinder is `1`. -/
theorem cylinderOperator_const (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (U : C)
    (hU : Function.Bijective (algebraMap k (End (U ⊗ U))))
    (h₁ : ribbonScalarDim k θ U = 1) (h₂ : ribbonScalarDim k θ (U ⊗ U) = 1)
    (h₃ : ribbonScalarDim k θ (U ⊗ U ⊗ U) = 1) (Z : T.Cylinder) {o : T.Orientation 3}
    (ε : Z.Orientation o) (γ β : State T fun _ _ _ _ : Unit => Unit) :
    cylinderOperator k θ (fun _ : Unit => U) (fun _ _ _ _ => idBasis hU) Z ε γ β = 1 := by
  classical
  have hT := subsingleton_state (T := T)
  have := subsingleton_state (T := Z.toTriangulationB)
  let _ : Unique (State Z.toTriangulationB fun _ _ _ _ : Unit => Unit) :=
    uniqueOfSubsingleton ⟨fun _ => (), fun _ => ()⟩
  simp only [cylinderOperator, Matrix.of_apply, finsum_unique, h₁, one_pow, one_zpow, one_mul,
    ite_self, finprod_one]
  rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  refine finprod_eq_one_of_forall_eq_one fun ξ => ?_
  rw [IsInvariantValue.symbol_const hunit U hU (by rw [h₂]; exact one_ne_zero) _ _ _ ξ _
    (Or.inr hθ)]
  have hne : 𝟙 (U ⊗ U) ≠ 0 := fun h => one_ne_zero (α := k) (hU.1 (by
    rw [map_one, map_zero]; exact h))
  simp only [idBasis_apply, TensorCat.endScalar_id k hne, h₂, h₃, mul_one, inv_one, ite_self]

/-- Property (one label). Under the hypotheses of `CraneYetter.cylinderOperator_const` the
state space is one-dimensional. -/
theorem finrank_stateSpace_const {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) (U : C)
    (hS : IsSimpleLabelling k θ fun _ : Unit => U)
    (hU : Function.Bijective (algebraMap k (End (U ⊗ U))))
    (h₁ : ribbonScalarDim k θ U = 1) (h₂ : ribbonScalarDim k θ (U ⊗ U) = 1)
    (h₃ : ribbonScalarDim k θ (U ⊗ U ⊗ U) = 1) (Z : T.Cylinder) {o : T.Orientation 3}
    (ε : Z.Orientation o) :
    Module.finrank k
      (stateSpace k θ (fun _ : Unit => U) hS (fun _ _ _ _ => idBasis hU) Z ε) = 1 := by
  classical
  have hT := subsingleton_state (T := T)
  let _ : Unique (State T fun _ _ _ _ : Unit => Unit) :=
    uniqueOfSubsingleton ⟨fun _ => (), fun _ => ()⟩
  have hM : cylinderOperator k θ (fun _ : Unit => U) (fun _ _ _ _ => idBasis hU) Z ε = 1 := by
    ext γ β
    rw [cylinderOperator_const hC.1.unit_end hC.2 U hU h₁ h₂ h₃ Z ε, Subsingleton.elim γ β,
      Matrix.one_apply_eq]
  change Module.finrank k (LinearMap.range (Matrix.toLin'
    (cylinderOperator k θ (fun _ : Unit => U) (fun _ _ _ _ => idBasis hU) Z ε))) = 1
  rw [hM, Matrix.toLin'_one, LinearMap.range_id, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unique]

/-- Property (one label, independence of the cylinder). Under the hypotheses of
`CraneYetter.cylinderOperator_const` any two oriented cylinders have one and the same space. -/
theorem stateSpace_const_cylinder {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) (U : C)
    (hS : IsSimpleLabelling k θ fun _ : Unit => U)
    (hU : Function.Bijective (algebraMap k (End (U ⊗ U))))
    (h₁ : ribbonScalarDim k θ U = 1) (h₂ : ribbonScalarDim k θ (U ⊗ U) = 1)
    (h₃ : ribbonScalarDim k θ (U ⊗ U ⊗ U) = 1) (Z Z' : T.Cylinder) {o o' : T.Orientation 3}
    (ε : Z.Orientation o) (ε' : Z'.Orientation o') :
    stateSpace k θ (fun _ : Unit => U) hS (fun _ _ _ _ => idBasis hU) Z ε =
      stateSpace k θ (fun _ : Unit => U) hS (fun _ _ _ _ => idBasis hU) Z' ε' := by
  have h : cylinderOperator k θ (fun _ : Unit => U) (fun _ _ _ _ => idBasis hU) Z ε =
      cylinderOperator k θ (fun _ : Unit => U) (fun _ _ _ _ => idBasis hU) Z' ε' := by
    ext γ β
    rw [cylinderOperator_const hC.1.unit_end hC.2 U hU h₁ h₂ h₃ Z ε,
      cylinderOperator_const hC.1.unit_end hC.2 U hU h₁ h₂ h₃ Z' ε']
  classical
  exact congrArg (fun M : Matrix (State T fun _ _ _ _ : Unit => Unit)
    (State T fun _ _ _ _ : Unit => Unit) k => ModuleCat.of k (LinearMap.range (Matrix.toLin' M))) h

end Const

section Schur

/-- Property (Schur's lemma). In a category with kernels, so in every premodular one, there are no
nonzero maps between different labels. -/
theorem eq_zero_of_isSimpleLabelling {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Limits.HasKernels C] {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} {S : I → C} (hS : IsSimpleLabelling k θ S)
    {a b : I} (h : a ≠ b) (f : S a ⟶ S b) : f = 0 := by
  have := hS.2.2.2.1
  by_contra hf
  have := isIso_of_hom_simple hf
  exact h (hS.2.2.2.2.1 a b ⟨asIso f⟩)

/-- Non-example (a category that is not premodular). The two free graded modules of rank one over
the dual numbers are simple, with scalar endomorphisms, and between them there is a nonzero map. So
their category is not premodular and has no state space. -/
theorem not_isPremodular_dualRank :
    IsSimpleLabelling ℚ (Iso.refl (𝟭 DualRank)) (id : DualRank → DualRank) ∧
      (∃ f : DualRank.even ⟶ DualRank.odd, f ≠ 0) ∧ ¬ IsPremodular ℚ (Iso.refl (𝟭 DualRank)) :=
  ⟨DualRank.isSimpleLabelling, ⟨_, DualRank.epsilon_ne_zero _ _⟩, fun hC => by
    have := hC.1
    have := IsLocallyFinite.hasKernels ℚ DualRank
    exact DualRank.epsilon_ne_zero _ _ (eq_zero_of_isSimpleLabelling DualRank.isSimpleLabelling
      (by decide : DualRank.even ≠ DualRank.odd) _)⟩

end Schur

section Vec

variable (K : Type u) [Field K] {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Example (vector spaces). The unit is the only simple object. -/
theorem isSimpleLabelling_unit_fgModuleCat : IsSimpleLabelling K
    (Iso.refl (𝟭 (FGModuleCat.{u} K))) fun _ : Unit => 𝟙_ (FGModuleCat.{u} K) := by
  have := fgModuleCat_isFusion (k := K)
  exact ⟨isRibbon_refl_of_symmetric,
    ⟨IsMultitensor.monoidalPreadditiveB K, IsMultitensor.monoidalLinear⟩,
    fgModuleCat_isSemisimple, fun _ => fgModuleCat_simple_unit K,
    fun _ _ _ => Subsingleton.elim _ _,
    fun X hX => ⟨(), @fgModuleCat_simple_iso_unit K _ X hX⟩,
    fun _ => (LinearEquiv.ofBijective (Algebra.linearMap K (End (𝟙_ (FGModuleCat.{u} K))))
      fgModuleCat_unit_end).finrank_eq.symm.trans (Module.finrank_self K)⟩

/-- Non-example. Without labels the unit is missing. -/
theorem not_isSimpleLabelling_of_isEmpty :
    ¬ IsSimpleLabelling K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      fun a : Empty => a.elim := fun h =>
  (h.2.2.2.2.2.1 (𝟙_ (FGModuleCat.{u} K)) (fgModuleCat_simple_unit K)).elim fun a _ => a.elim

/-- Non-example. The unit twice is not one object in each class. -/
theorem not_isSimpleLabelling_unit_fin_two :
    ¬ IsSimpleLabelling K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      fun _ : Fin 2 => 𝟙_ (FGModuleCat.{u} K) := fun h =>
  absurd (h.2.2.2.2.1 0 1 ⟨Iso.refl _⟩) (by decide)

/-- Non-example. A scalar other than `1` is not a ribbon twist of vector spaces. -/
theorem not_isSimpleLabelling_smulAut {v : Kˣ} (hv : v ≠ 1) :
    ¬ IsSimpleLabelling K (smulAut K (FGModuleCat.{u} K) v)
      fun _ : Unit => 𝟙_ (FGModuleCat.{u} K) := fun h =>
  not_isTwist_smulAut (fgModuleCat_id_tensorUnit_ne_zero K) hv h.1.1

/-- Non-example. Over a field of characteristic two the trivial representation of the group of
order two is the only simple one and has scalar endomorphisms, but the representations are not
semisimple. -/
theorem not_isSimpleLabelling_fdRep_cyclicTwo [CharP K 2] :
    ¬ IsSimpleLabelling K (Iso.refl (𝟭 (FDRep K (Multiplicative (ZMod 2)))))
      fun _ : Unit => 𝟙_ (FDRep K (Multiplicative (ZMod 2))) := fun h =>
  swapPlane_not_exists_bicone_simple K (h.2.2.1.isSemisimpleObject _)

/-- Non-example. Among the complex vector spaces, as a category over `ℝ`, the simple object `ℂ`
has endomorphisms that are not scalars. -/
theorem not_isSimpleLabelling_complex :
    ¬ IsSimpleLabelling ℝ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ)))
      fun _ : Unit => 𝟙_ (FGModuleCat.{0} ℂ) := fun h => by
  have e : ℂ ≃ₗ[ℝ] (𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ)) :=
    { Equiv.ofBijective _ (fgModuleCat_unit_end (k := ℂ)) with
      map_add' := map_add (algebraMap ℂ (End (𝟙_ (FGModuleCat.{0} ℂ))))
      map_smul' := fun a b => by
        change (a • b : ℂ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = a • b • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))
        ext
        exact smul_assoc a b _ }
  exact absurd ((h.2.2.2.2.2.2 ()).symm.trans
    (e.finrank_eq.symm.trans Complex.finrank_real_complex)) (by decide)

/-- Example (vector spaces). For finite-dimensional vector spaces with the trivial twist the
theory assigns a one-dimensional space to every triangulated oriented 3-manifold, whatever
cylinder over it is used. -/
theorem finrank_stateSpace_fgModuleCat (Z : T.Cylinder) {o : T.Orientation 3}
    (ε : Z.Orientation o) :
    Module.finrank K (stateSpace K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (fun _ : Unit => 𝟙_ (FGModuleCat.{u} K)) (isSimpleLabelling_unit_fgModuleCat K)
      (fun _ _ _ _ => idBasis (bijective_algebraMap_end_unit_tensor_unit K)) Z ε
      (fgModuleCat_isPremodular_refl K)) = 1 := by
  have h₁ : ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) (𝟙_ (FGModuleCat.{u} K)) = 1 :=
    isTwist_refl_of_symmetric.ribbonScalarDim_unit K (fgModuleCat_id_tensorUnit_ne_zero K)
  have h₂ := (ribbonScalarDim_eq_of_iso (k := K) (Iso.refl (𝟭 (FGModuleCat.{u} K)))
    (λ_ (𝟙_ (FGModuleCat.{u} K)))).trans h₁
  exact finrank_stateSpace_const (fgModuleCat_isPremodular_refl K) _
    (isSimpleLabelling_unit_fgModuleCat K) (bijective_algebraMap_end_unit_tensor_unit K) h₁ h₂
    ((ribbonScalarDim_eq_of_iso (k := K) (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (λ_ (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))).trans h₂) Z ε

end Vec

section Values

open TriangulationB

variable (K : Type u) [Field K]

/-- Value (normalisation). With two labels that both carry the unit of finite-dimensional
vector spaces, so that `D = 2`, the cylinder over an edge has the entry
`2 ^ ((4 - 2) - (5 - 1)) * 2 ^ 2 = 1`: the two inner triangles are summed over. -/
theorem cylinderOperator_edge (h2 : (2 : K) ≠ 0)
    (B : ∀ _ _ _ _ : Fin 2, Module.Basis
      (Fin (Module.finrank K (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⟶
        𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))) K
      (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⟶
        𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))
    {o : (solidSimplex 2).Orientation 3} (ε : (solidSimplex 2).prism.Orientation o)
    (γ β : State (solidSimplex 2) fun _ _ _ _ : Fin 2 =>
      Fin (Module.finrank K (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⟶
        𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))) :
    cylinderOperator K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (fun _ : Fin 2 => 𝟙_ (FGModuleCat.{u} K)) B (solidSimplex 2).prism ε γ β = 1 := by
  classical
  obtain ⟨hT, hW⟩ := isEmpty_solidSimplex_two
  have := isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron
    (K := (solidSimplex 2).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex)
  have : IsEmpty (solidSimplex 2).complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    ⟨fun τ => hT.false τ.face0⟩
  have : Subsingleton (State (solidSimplex 2) fun _ _ _ _ : Fin 2 =>
      Fin (Module.finrank K (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⟶
        𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))) :=
    ⟨fun s t => by
      obtain ⟨l, i⟩ := s
      obtain ⟨l', i'⟩ := t
      obtain rfl : l = l' := funext fun x => hT.elim x
      obtain rfl : i = i' := funext fun x => isEmptyElim x
      rfl⟩
  have h1 : ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) (𝟙_ (FGModuleCat.{u} K)) = 1 :=
    isTwist_refl_of_symmetric.ribbonScalarDim_unit K (fgModuleCat_id_tensorUnit_ne_zero K)
  have he : Nat.card (solidSimplex 2).complex.toPreAbstractSimplicialComplex.OrdEdge = 1 := by
    have e : (solidSimplex 2).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 2 × Fin 2 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  simp only [cylinderOperator, Matrix.of_apply, h1, one_pow, finprod_of_isEmpty, ite_self,
    finprod_one, mul_one]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun s _ => if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hs : Fintype.card (State (solidSimplex 2).prism.toTriangulationB fun _ _ _ _ : Fin 2 =>
      Fin (Module.finrank K (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⟶
        𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))) = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.sigmaUnique _ _), Nat.card_fun,
      natCard_prism_two.2, Nat.card_fin]
    norm_num
  rw [hs, natCard_prism_two.1, he,
    show (solidSimplex 2).prism.toTriangulationB.numVertices = 4 from rfl]
  simp only [Fintype.card_fin]
  norm_num
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  exact inv_mul_cancel₀ h4

/-- Value (the squares of the dimensions). With one label on which the dimension is `2`, so
that `D = 4`, the cylinder over an edge has the entry `4 ^ (-2) * 2 ^ 2 = 1 / 4`. -/
theorem cylinderOperator_edge_twist_two (h2 : (2 : K) ≠ 0)
    {o : (solidSimplex 2).Orientation 3} (ε : (solidSimplex 2).prism.Orientation o)
    (γ β : State (solidSimplex 2) fun _ _ _ _ : Unit => Unit) :
    cylinderOperator K (smulAut K (FGModuleCat.{u} K) (Units.mk0 2 h2))
      (fun _ : Unit => 𝟙_ (FGModuleCat.{u} K))
      (fun _ _ _ _ => idBasis (bijective_algebraMap_end_unit_tensor_unit K))
      (solidSimplex 2).prism ε γ β = 1 / 4 := by
  classical
  obtain ⟨hT, hW⟩ := isEmpty_solidSimplex_two
  have := isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron
    (K := (solidSimplex 2).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex)
  have := subsingleton_state (T := solidSimplex 2)
  have := subsingleton_state (T := (solidSimplex 2).prism.toTriangulationB)
  let _ : Unique (State (solidSimplex 2).prism.toTriangulationB fun _ _ _ _ : Unit => Unit) :=
    uniqueOfSubsingleton ⟨fun _ => (), fun _ => ()⟩
  have he : Nat.card (solidSimplex 2).complex.toPreAbstractSimplicialComplex.OrdEdge = 1 := by
    have e : (solidSimplex 2).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 2 × Fin 2 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  let _ := Fintype.ofFinite
    (solidSimplex 2).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have htop : ∀ t, t ∉ Set.range
      (mapTriangle (solidSimplex 2).prism.top (solidSimplex 2).prism.top_mem) := by
    rintro t ⟨x, -⟩
    exact hT.elim x
  simp only [cylinderOperator, Matrix.of_apply, finsum_unique, finprod_of_isEmpty,
    ribbonScalarDim_smulAut_unit, Units.val_mk0, if_neg (htop _), mul_one]
  rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, finprod_eq_prod_of_fintype,
    Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_prism_two.2,
    natCard_prism_two.1, he,
    show (solidSimplex 2).prism.toTriangulationB.numVertices = 4 from rfl]
  norm_num
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  rw [show (16 : K) = 4 * 4 by norm_num]
  field_simp

/-- Value (the triangles of the top end are left out). With one label on which the dimension
is `-1`, so that `D = 1`, the cylinder over a triangle has the entry `(-1) ^ 9 = -1`: of its
ten triangles the one at the top does not count. -/
theorem cylinderOperator_triangle
    {o : (solidSimplex 3).Orientation 3} (ε : (solidSimplex 3).prism.Orientation o)
    (γ β : State (solidSimplex 3) fun _ _ _ _ : Unit => Unit) :
    cylinderOperator K (smulAut K (FGModuleCat.{u} K) (-1))
      (fun _ : Unit => 𝟙_ (FGModuleCat.{u} K))
      (fun _ _ _ _ => idBasis (bijective_algebraMap_end_unit_tensor_unit K))
      (solidSimplex 3).prism ε γ β = -1 := by
  have hT := subsingleton_state (T := solidSimplex 3)
  have := subsingleton_state (T := (solidSimplex 3).prism.toTriangulationB)
  let _ : Unique (State (solidSimplex 3).prism.toTriangulationB fun _ _ _ _ : Unit => Unit) :=
    uniqueOfSubsingleton ⟨fun _ => (), fun _ => ()⟩
  have : IsEmpty
      (solidSimplex 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    ⟨fun ξ => by
      obtain ⟨⟨a, b, c, d, e⟩, hab, hbc, hcd, hde, h⟩ := ξ
      have hcard : ∀ t : Finset (Fin (3 + 3)), (∀ x y : Fin 3, Fin.natAdd 3 x ∈ t →
          Fin.castAdd 3 y ∈ t → y ≤ x) → t.card ≤ 4 := by decide
      dsimp only at hab hbc hcd hde
      have h5 : ({a, b, c, d, e} : Finset _).card = 5 := by
        repeat rw [Finset.card_insert_of_notMem]
        · rfl
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        all_goals (repeat' apply And.intro) <;> exact ne_of_lt (by omega)
      exact absurd ((hcard _ (mem_prism_solidSimplex.1 h).2).trans_eq' h5) (by norm_num)⟩
  have he : Nat.card (solidSimplex 3).complex.toPreAbstractSimplicialComplex.OrdEdge = 3 := by
    have e : (solidSimplex 3).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 3 × Fin 3 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  let t₀ : (solidSimplex 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    ⟨(Fin.natAdd 3 (0 : Fin 3), Fin.natAdd 3 (1 : Fin 3), Fin.natAdd 3 (2 : Fin 3)),
      (by decide : (Fin.natAdd 3 (0 : Fin 3)) < Fin.natAdd 3 (1 : Fin 3)),
      (by decide : (Fin.natAdd 3 (1 : Fin 3)) < Fin.natAdd 3 (2 : Fin 3)),
      mem_prism_solidSimplex.2 ⟨Finset.insert_nonempty _ _, (by decide : ∀ a b : Fin 3,
        Fin.natAdd 3 a ∈
            ({Fin.natAdd 3 0, Fin.natAdd 3 1, Fin.natAdd 3 2} : Finset (Fin (3 + 3))) →
          Fin.castAdd 3 b ∈
              ({Fin.natAdd 3 0, Fin.natAdd 3 1, Fin.natAdd 3 2} : Finset (Fin (3 + 3))) →
            b ≤ a)⟩⟩
  have htop : Set.range (mapTriangle (solidSimplex 3).prism.top (solidSimplex 3).prism.top_mem)
      = {t₀} := by
    ext t
    constructor
    · rintro ⟨⟨⟨a, b, c⟩, hab, hbc, hf⟩, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := (by decide : ∀ a b c : Fin 3, a < b → b < c →
        a = 0 ∧ b = 1 ∧ c = 2) a b c hab hbc
      rfl
    · rintro rfl
      exact ⟨⟨(0, 1, 2), (by decide : (0 : Fin 3) < 1), (by decide : (1 : Fin 3) < 2),
        Finset.insert_nonempty _ _⟩, rfl⟩
  classical
  let _ := Fintype.ofFinite
    (solidSimplex 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
  simp only [cylinderOperator, Matrix.of_apply, finsum_unique, finprod_of_isEmpty,
    ribbonScalarDim_smulAut_neg_one, htop, Set.mem_singleton_iff, mul_one]
  rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, finprod_eq_prod_of_fintype,
    Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.filter_ne' Finset.univ t₀, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_prism_three.2]
  norm_num

/-- Value (the symbols). With one label of dimension `v`, so that `D = v²`, the prism over the
boundary of the 4-simplex has the entry `D ^ (5 - 25) v ^ 50 v ^ (-30) = v ^ (-20)`: ten positive
4-simplices have the symbol `v⁻¹`, ten negative ones `v⁻²`. -/
theorem cylinderOperator_sphere (v : Kˣ)
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3))
    (γ β : State (simplexBoundaryB 3) fun _ _ _ _ : Unit => Unit) :
    cylinderOperator K (smulAut K (FGModuleCat.{u} K) v)
      (fun _ : Unit => 𝟙_ (FGModuleCat.{u} K))
      (fun _ _ _ _ => idBasis (bijective_algebraMap_end_unit_tensor_unit K))
      (simplexBoundaryB 3).prism ε γ β = ((v : K) ^ 20)⁻¹ := by
  classical
  have := subsingleton_state (T := simplexBoundaryB 3)
  have := subsingleton_state (T := (simplexBoundaryB 3).prism.toTriangulationB)
  let _ : Unique (State (simplexBoundaryB 3).prism.toTriangulationB
      fun _ _ _ _ : Unit => Unit) :=
    uniqueOfSubsingleton ⟨fun _ => (), fun _ => ()⟩
  obtain ⟨he, ht, hE, hT⟩ := natCard_spherePrism
  have := finite_ordTriangle_of_finite
    (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex
  let _ := Fintype.ofFinite
    (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have hinj : Function.Injective
      (mapTriangle (simplexBoundaryB 3).prism.top (simplexBoundaryB 3).prism.top_mem) :=
    fun s t h => Subtype.ext (Prod.ext
      ((simplexBoundaryB 3).prism.top.injective (congrArg (fun x => x.1.1) h))
      (Prod.ext ((simplexBoundaryB 3).prism.top.injective (congrArg (fun x => x.1.2.1) h))
        ((simplexBoundaryB 3).prism.top.injective (congrArg (fun x => x.1.2.2) h))))
  have htri : ∏ᶠ t, (if t ∈ Set.range
      (mapTriangle (simplexBoundaryB 3).prism.top (simplexBoundaryB 3).prism.top_mem) then (1 : K)
        else v) = (v : K) ^ 50 := by
    rw [finprod_eq_prod_of_fintype, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_not, Finset.card_univ_sdiff, ← Nat.card_eq_fintype_card, hT,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hr : Nat.card {t // t ∈ Set.range (mapTriangle (simplexBoundaryB 3).prism.top
        (simplexBoundaryB 3).prism.top_mem)} = 10 :=
      (Nat.card_range_of_injective hinj).trans ht
    rw [hr]
  simp only [cylinderOperator, Matrix.of_apply, finsum_unique, ribbonScalarDim_smulAut_unit]
  rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, htri,
    finprod_symbol_spherePrism K v ε, he, hE,
    show (simplexBoundaryB 3).prism.toTriangulationB.numVertices = 10 from rfl,
    show (simplexBoundaryB 3).numVertices = 5 from rfl]
  have hv := v.ne_zero
  rw [show (((10 : ℕ) : ℤ) - ((5 : ℕ) : ℤ) - (((35 : ℕ) : ℤ) - ((10 : ℕ) : ℤ))) = -((20 : ℕ) : ℤ)
    by norm_num, zpow_neg, zpow_natCast, ← pow_mul]
  field_simp

/-- Property (which 4-simplices are positive). With two labels on the unit of vector spaces, let
the basis vector of the labels `(1, 1, 1, 1)` be multiplied by `a`. On the prism over the
boundary of the 4-simplex the entry from a state labelled `0` at the bottom to a state labelled
`1` at the top is then multiplied by `a`: the inner tetrahedra cancel, and the signs of the five
tetrahedra at the top add up to `1`. -/
theorem cylinderOperator_sphere_basis (a : Kˣ)
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3))
    (γ β : State (simplexBoundaryB 3) fun _ _ _ _ : Fin 2 => Unit)
    (hγ : ∀ t, γ.1 t = 1) (hβ : ∀ t, β.1 t = 0) :
    cylinderOperator K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (fun _ : Fin 2 => 𝟙_ (FGModuleCat.{u} K))
      (fun p q r s => scaledIdBasis (bijective_algebraMap_end_unit_tensor_unit K)
        (markedWeight a p q r s))
      (simplexBoundaryB 3).prism ε γ β =
    (a : K) * cylinderOperator K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (fun _ : Fin 2 => 𝟙_ (FGModuleCat.{u} K))
      (fun _ _ _ _ => scaledIdBasis (bijective_algebraMap_end_unit_tensor_unit K) 1)
      (simplexBoundaryB 3).prism ε γ β := by
  classical
  let Z := (simplexBoundaryB 3).prism
  have : Finite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  simp only [cylinderOperator, Matrix.of_apply]
  conv_rhs => rw [mul_left_comm]
  congr 1
  rw [mul_finsum]
  refine finsum_congr fun s => ?_
  rw [mul_ite, mul_zero]
  by_cases h : restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β
  swap
  · rw [if_neg h, if_neg h]
  rw [if_pos h, if_pos h, mul_left_comm]
  congr 1
  have htop : ∀ t, s.1 (mapTriangle Z.top Z.top_mem t) = 1 := fun t =>
    (congrArg (fun x : State (simplexBoundaryB 3) (fun _ _ _ _ : Fin 2 => Unit) => x.1 t) h.1).trans
      (hγ t)
  have hbot : ∀ t, s.1 (mapTriangle Z.bottom Z.bottom_mem t) = 0 := fun t =>
    (congrArg (fun x : State (simplexBoundaryB 3) (fun _ _ _ _ : Fin 2 => Unit) => x.1 t) h.2).trans
      (hβ t)
  simp only [fun ξ P => symbol_scaledIdBasis K s.1 s.2
      (fun l τ => markedWeight a (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) ξ P,
    fun ξ P => symbol_scaledIdBasis K s.1 s.2 (fun _ _ => (1 : Kˣ)) ξ P]
  have hmap : ∀ (φ : Fin (simplexBoundaryB 3).numVertices ↪o Fin Z.toTriangulationB.numVertices)
      (hφ : ∀ s ∈ (simplexBoundaryB 3).faces, s.map φ.toEmbedding ∈ Z.toTriangulationB.faces)
      (u : (simplexBoundaryB 3).Simplex 3),
      ordTetrahedronEquiv (u.map φ hφ) = mapTetrahedron φ hφ (ordTetrahedronEquiv u) :=
    fun φ hφ u => Subtype.ext (Prod.ext (Simplex.map_vertex φ hφ u 0) (Prod.ext
      (Simplex.map_vertex φ hφ u 1) (Prod.ext (Simplex.map_vertex φ hφ u 2)
      (Simplex.map_vertex φ hφ u 3))))
  let f := Units.coeHom K
  change ∏ᶠ ξ, f _ = f a * ∏ᶠ ξ, f _
  rw [← f.map_finprod (Set.toFinite _), ← f.map_finprod (Set.toFinite _),
    finprod_faceRatio_cylinder Z ε, ← f.map_mul]
  congr 1
  refine Eq.trans ?_ ((congrArg (a * ·) (finprod_eq_one_of_forall_eq_one fun ξ => by
    simp [faceRatio])).trans (mul_one a)).symm
  refine (finprod_congr fun u => ?_).trans (finprod_zpow_sign_sphere a)
  congr 1
  rw [hmap, hmap]
  refine (congrArg₂ (fun x y : Kˣ => x * y⁻¹)
    (if_pos ⟨htop (ordTetrahedronEquiv u).face3, htop (ordTetrahedronEquiv u).face1,
      htop (ordTetrahedronEquiv u).face2, htop (ordTetrahedronEquiv u).face0⟩ :
      markedWeight a _ _ _ _ = a)
    (if_neg (fun h => zero_ne_one ((hbot (ordTetrahedronEquiv u).face3).symm.trans h.1)) :
      markedWeight a _ _ _ _ = 1)).trans ?_
  rw [inv_one, mul_one]

end Values

section Pointed

open TriangulationB

variable {G : Type} [AddCommGroup G] [Finite G] {k : Type} [Field k] [CharZero k]

/-- Value (pointed categories, the crossings and the power of `D`). For the pointed category of a
bicharacter `b` on a finite abelian group, the bases being the morphisms of scalar `1`, the prism
over the boundary of the 4-simplex has the entry `|G| ^ (-6) ω(γ) ω(β)⁻¹` between any two states,
for the crossings `ω`; there are `|G| ^ 6` states. -/
theorem cylinderOperator_sphere_pointed (b : Bicharacter G k)
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3)) :
    (∀ γ β, cylinderOperator k (TensorCat.Pointed.quadraticTwist b)
        (TensorCat.Pointed.mk : G → TensorCat.Pointed b)
        (fun a b' c d => TensorCat.Pointed.homBasis
          (TensorCat.Pointed.mk a ⊗ TensorCat.Pointed.mk b')
          (TensorCat.Pointed.mk c ⊗ TensorCat.Pointed.mk d))
        (simplexBoundaryB 3).prism ε γ β =
      ((Nat.card G : k) ^ 6)⁻¹ * ((sphereCrossing b γ.1 : k) * (sphereCrossing b β.1 : k)⁻¹)) ∧
    Nat.card (State (simplexBoundaryB 3) fun a b' c d : G =>
      PLift (((TensorCat.Pointed.mk a : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk b').deg =
        ((TensorCat.Pointed.mk c : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk d).deg)) =
      Nat.card G ^ 6 := by
  classical
  let _ := Fintype.ofFinite G
  let T := simplexBoundaryB 3
  let Z := T.prism
  let θ := TensorCat.Pointed.quadraticTwist b
  let ι : G → G → G → G → Type := fun a b' c d =>
    PLift (((TensorCat.Pointed.mk a : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk b').deg =
      ((TensorCat.Pointed.mk c : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk d).deg)
  let B : ∀ a b' c d, Module.Basis (ι a b' c d) k _ := fun a b' c d =>
    TensorCat.Pointed.homBasis
      ((TensorCat.Pointed.mk a : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk b')
      (TensorCat.Pointed.mk c ⊗ TensorCat.Pointed.mk d)
  have hext : ∀ {Y : Type} [TopologicalSpace Y] {W : TriangulationB Y} (s s' : State W ι),
      s.1 = s'.1 → s = s' := by
    rintro Y _ W ⟨l, i⟩ ⟨l', i'⟩ (rfl : l = l')
    exact congrArg (Sigma.mk l) (funext fun τ => Subsingleton.elim (α := PLift _) _ _)
  have hbal : ∀ {Y : Type} [TopologicalSpace Y] {W : TriangulationB Y} (s : State W ι)
      (τ : W.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      s.1 τ.face3 + s.1 τ.face1 = s.1 τ.face2 + s.1 τ.face0 := fun s τ => (s.2 τ).down
  let ω : State T ι → k := fun γ => (sphereCrossing b γ.1 : k)
  -- the product of the symbols of a state of the prism
  have hprod : ∀ s : State Z.toTriangulationB ι,
      ∏ᶠ ξ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        IsInvariantValue.symbol k θ TensorCat.Pointed.mk
          (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ
          (∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1) =
      ω (restrictState Z.top Z.top_mem s) * (ω (restrictState Z.bottom Z.bottom_mem s))⁻¹ := by
    intro s
    have : Finite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
      Finite.of_equiv _ ordFourSimplexEquiv
    have hps : ∀ τ, IsInvariantValue.pointedScalar (ι := fun l τ =>
          ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
        (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 τ = 1 := fun τ =>
      Units.ext (TensorCat.Pointed.scalar_homBasis _ _ _)
    have h := congrArg (Units.coeHom k) (finprod_labelCrossing_spherePrism b ε s.1
      (restrictState Z.top Z.top_mem s).1 (restrictState Z.bottom Z.bottom_mem s).1 (hbal s)
      (fun _ _ => rfl) (fun _ _ => rfl))
    rw [MonoidHom.map_finprod _ (Set.toFinite _)] at h
    refine Eq.trans (finprod_congr fun ξ => ?_) (h.trans ?_)
    · rw [IsInvariantValue.symbol_pointed (ι := fun l τ =>
        ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) _ s.1 s.2
        (TensorCat.Pointed.isRibbon_quadraticTwist b)
        (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b)]
      simp [hps]
      rfl
    · simp [ω]
  let N : State T ι → State T ι → ℕ := fun γ β =>
    Fintype.card {s : State Z.toTriangulationB ι //
      restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β}
  let E : ℤ := ((Z.toTriangulationB.numVertices : ℤ) - T.numVertices) -
    ((Nat.card Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
      Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge)
  have hentry : ∀ γ β, cylinderOperator k θ TensorCat.Pointed.mk B Z ε γ β =
      (Fintype.card G : k) ^ E * (N γ β : k) * (ω γ * (ω β)⁻¹) := by
    intro γ β
    simp only [cylinderOperator, Matrix.of_apply, θ, TensorCat.Pointed.ribbonScalarDim_quadraticTwist,
      ite_self, finprod_one, one_mul, one_pow]
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_assoc]
    refine congrArg₂ (fun u v => u * v) ?_ ?_
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, E]
    · rw [← Finset.sum_filter, Finset.sum_congr rfl fun s hs =>
        (hprod s).trans (by rw [(Finset.mem_filter.1 hs).2.1, (Finset.mem_filter.1 hs).2.2]),
        Finset.sum_const, nsmul_eq_mul]
      simp only [N, Fintype.card_subtype]
  have hN : ∀ γ β γ' β', N γ β = N γ' β' := by
    intro γ β γ' β'
    obtain ⟨e, he, het, heb⟩ := exists_balanced_prism (γ'.1 - γ.1) (β'.1 - β.1)
      (fun τ => by simp only [Pi.sub_apply]; rw [sub_add_sub_comm, sub_add_sub_comm, hbal, hbal])
      (fun τ => by simp only [Pi.sub_apply]; rw [sub_add_sub_comm, sub_add_sub_comm, hbal, hbal])
    let F : State Z.toTriangulationB ι ≃ State Z.toTriangulationB ι :=
      { toFun := fun s => ⟨s.1 + e, fun τ => ⟨by
          change s.1 τ.face3 + e τ.face3 + (s.1 τ.face1 + e τ.face1) =
            s.1 τ.face2 + e τ.face2 + (s.1 τ.face0 + e τ.face0)
          rw [add_add_add_comm, add_add_add_comm (s.1 τ.face2), hbal, he]⟩⟩
        invFun := fun s => ⟨s.1 - e, fun τ => ⟨by
          change s.1 τ.face3 - e τ.face3 + (s.1 τ.face1 - e τ.face1) =
            s.1 τ.face2 - e τ.face2 + (s.1 τ.face0 - e τ.face0)
          rw [sub_add_sub_comm, sub_add_sub_comm, hbal, he]⟩⟩
        left_inv := fun s => hext _ _ (add_sub_cancel_right s.1 e)
        right_inv := fun s => hext _ _ (sub_add_cancel s.1 e) }
    refine Fintype.card_congr (Equiv.subtypeEquiv F fun s => ?_)
    have ht : (restrictState Z.top Z.top_mem (F s)).1 =
        (restrictState Z.top Z.top_mem s).1 + (γ'.1 - γ.1) :=
      funext fun t => congrArg (s.1 _ + ·) (het t _)
    have hb : (restrictState Z.bottom Z.bottom_mem (F s)).1 =
        (restrictState Z.bottom Z.bottom_mem s).1 + (β'.1 - β.1) :=
      funext fun t => congrArg (s.1 _ + ·) (heb t _)
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨hext _ _ (by rw [ht, h₁, add_sub_cancel]),
        hext _ _ (by rw [hb, h₂, add_sub_cancel])⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁] at ht
      rw [h₂] at hb
      exact ⟨hext _ _ (by rw [eq_sub_of_add_eq ht.symm, sub_sub_cancel]),
        hext _ _ (by rw [eq_sub_of_add_eq hb.symm, sub_sub_cancel])⟩
  obtain ⟨hcT, hcZ, hle, he⟩ := natCard_balanced_sphere_prism (G := G)
  have hT : Fintype.card (State T ι) = Fintype.card G ^ 6 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hcT]
    exact Nat.card_congr
      { toFun := fun s => ⟨s.1, hbal s⟩
        invFun := fun g => ⟨g.1, fun τ => ⟨g.2 τ⟩⟩
        left_inv := fun s => hext _ _ rfl }
  have hZ : Fintype.card (State Z.toTriangulationB ι) = Fintype.card G ^
      (Nat.card Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge - 9) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hcZ]
    exact Nat.card_congr
      { toFun := fun s => ⟨s.1, hbal s⟩
        invFun := fun g => ⟨g.1, fun τ => ⟨g.2 τ⟩⟩
        left_inv := fun s => hext _ _ rfl }
  refine ⟨fun γ β => ?_, by rw [Nat.card_eq_fintype_card, hT, Nat.card_eq_fintype_card]⟩
  have hfib : Fintype.card (State Z.toTriangulationB ι) =
      Fintype.card (State T ι) * Fintype.card (State T ι) * N γ β := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv
      fun s => (restrictState Z.top Z.top_mem s, restrictState Z.bottom Z.bottom_mem s)),
      Fintype.card_sigma, Finset.sum_congr rfl fun p _ => (Fintype.card_congr
        (Equiv.subtypeEquivRight fun _ => Prod.ext_iff)).trans (hN p.1 p.2 γ β),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hE : E = 15 - (Nat.card
      Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) := by
    simp only [E, Z, T, he]
    change ((10 : ℕ) : ℤ) - ((5 : ℕ) : ℤ) - _ = _
    omega
  rw [hentry, Nat.card_eq_fintype_card]
  refine congrArg (· * _) ?_
  rw [hT, hZ] at hfib
  have hfib' := congrArg (fun n : ℕ => (n : k)) hfib
  simp only [Nat.cast_mul, Nat.cast_pow] at hfib'
  rw [← pow_add, ← zpow_natCast, ← zpow_natCast _ (6 + 6), Nat.cast_sub hle] at hfib'
  rw [hE, ← zpow_natCast _ 6, ← zpow_neg]
  apply mul_left_cancel₀ (zpow_ne_zero ((6 + 6 : ℕ) : ℤ) hG)
  rw [mul_left_comm, ← hfib', ← zpow_add₀ hG, ← zpow_add₀ hG]
  congr 1
  push_cast
  ring

/-- Property (idempotence). The cylinder operator of the pointed category over the boundary of
the 4-simplex is idempotent: with another power of `D` it would only be a multiple of an
idempotent. Its image is thus the space of the functions that it fixes. -/
theorem cylinderOperator_sphere_pointed_idempotent (b : Bicharacter G k)
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3)) :
    let M := cylinderOperator k (TensorCat.Pointed.quadraticTwist b)
        (TensorCat.Pointed.mk : G → TensorCat.Pointed b)
        (fun a b' c d => TensorCat.Pointed.homBasis
          (TensorCat.Pointed.mk a ⊗ TensorCat.Pointed.mk b')
          (TensorCat.Pointed.mk c ⊗ TensorCat.Pointed.mk d))
        (simplexBoundaryB 3).prism ε
    M * M = M := by
  intro M
  obtain ⟨hM, hcard⟩ := cylinderOperator_sphere_pointed b ε
  ext γ β
  simp only [Matrix.mul_apply, M, hM]
  rw [Finset.sum_congr rfl fun x _ => show _ = ((Nat.card G : k) ^ 6)⁻¹ *
      (((Nat.card G : k) ^ 6)⁻¹ * ((sphereCrossing b γ.1 : k) * (sphereCrossing b β.1 : k)⁻¹))
      by field_simp [(sphereCrossing b x.1).ne_zero],
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, nsmul_eq_mul,
    Nat.cast_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 6 (Nat.cast_ne_zero.2 Nat.card_pos.ne')), one_mul]

omit [CharZero k] in
/-- Example (graded vector spaces). The graded vector spaces of a finite abelian group, braided by a
bicharacter, are premodular, and their simple objects are the lines, one for each degree. -/
theorem isPremodular_and_isSimpleLabelling_line (b : Bicharacter G k) :
    IsPremodular k (VecG.twist (bicharacterCocycle b)) ∧
      IsSimpleLabelling k (VecG.twist (bicharacterCocycle b)) (line b) :=
  ⟨VecG.isPremodular_twist _, isSimpleLabelling_line b⟩

omit [Finite G] [CharZero k] in
/-- Non-example. The line of degree `0` alone is not every simple object of the graded vector spaces
of a nontrivial group. -/
theorem not_isSimpleLabelling_line_zero (b : Bicharacter G k) {g : G} (hg : g ≠ 0) :
    ¬ IsSimpleLabelling k (VecG.twist (bicharacterCocycle b)) fun _ : Unit => line b 0 := fun h =>
  let ⟨_, f⟩ := h.2.2.2.2.2.1 (line b g) (VecG.single_simple _)
  hg (Multiplicative.ofAdd.injective (VecG.single_iso_iff.1 f))

/-- Example (graded vector spaces). For the graded vector spaces of a finite abelian group, braided
by a bicharacter `b`, the bases being the morphisms of scalar `1`, the boundary of the 4-simplex
with the prism over it has a one-dimensional space, as the theory does on the 3-sphere, and every
vector is a multiple of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` as a function of the
state `g`. -/
theorem stateSpace_sphere_line (b : Bicharacter G k)
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3)) :
    Module.finrank k (stateSpace k (VecG.twist (bicharacterCocycle b)) (line b)
        (isSimpleLabelling_line b) (lineBasis b) (simplexBoundaryB 3).prism ε
        (VecG.isPremodular_twist _)) = 1 ∧
      ∀ x : stateSpace k (VecG.twist (bicharacterCocycle b)) (line b) (isSimpleLabelling_line b)
          (lineBasis b) (simplexBoundaryB 3).prism ε (VecG.isPremodular_twist _),
        ∃ a : k, ∀ γ, x.1 γ = a * (sphereCrossing b γ.1 : k) := by
  classical
  let T := simplexBoundaryB 3
  let Z := T.prism
  let ι : G → G → G → G → Type := fun p q r s => PLift (p + q = r + s)
  let M := cylinderOperator k (VecG.twist (bicharacterCocycle b)) (line b) (lineBasis b) Z ε
  let ω : State T ι → k := fun γ => (sphereCrossing b γ.1 : k)
  let z : State T ι := ⟨0, fun _ => ⟨rfl⟩⟩
  let c : k := ((Nat.card G : k) ^ 6)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  have hentry : ∀ γ β, M γ β = c * (ω γ * (ω β)⁻¹) := fun γ β =>
    (congrFun (congrFun (cylinderOperator_lineBasis b Z ε) γ) β).trans
      ((cylinderOperator_sphere_pointed b ε).1 γ β)
  have hM : ∀ v : State T ι → k, Matrix.toLin' M v = (c * ∑ β, (ω β)⁻¹ * v β) • ω :=
    fun v => funext fun γ => by
    rw [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    change M γ β * v β = _
    rw [hentry]
    ring
  have hω : ∀ γ, ω γ ≠ 0 := fun γ => (sphereCrossing b γ.1).ne_zero
  have hrange : LinearMap.range (Matrix.toLin' M) = k ∙ ω := by
    refine le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.2 ?_)
    · rintro w ⟨v, rfl⟩
      rw [hM]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · refine ⟨Pi.single z (c⁻¹ * ω z), ?_⟩
      rw [hM, Finset.sum_eq_single z (fun β _ hβ => by rw [Pi.single_eq_of_ne hβ, mul_zero])
        (by simp), Pi.single_eq_same]
      rw [show c * ((ω z)⁻¹ * (c⁻¹ * ω z)) = 1 by field_simp [hω z, hc], one_smul]
  refine ⟨?_, fun x => ?_⟩
  · change Module.finrank k (LinearMap.range (Matrix.toLin' M)) = 1
    rw [hrange]
    exact finrank_span_singleton fun h => hω z (congrFun h z)
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hrange.le x.2)
    exact ⟨a, fun γ => (congrFun ha γ).symm⟩

/-- Property (independence of the bases). For the graded vector spaces of a finite abelian group,
whose braiding need not be symmetric, two choices of the bases of the fusion spaces give isomorphic
spaces, over every triangulation and every oriented cylinder: the two operators are conjugate by the
product of the ratios of the basis vectors at the tetrahedra, to the signs of the orientation. -/
theorem nonempty_stateSpace_linearEquiv_line_bases (b : Bicharacter G k)
    {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (Z : T.Cylinder)
    {o : T.Orientation 3} (ε : Z.Orientation o) {ι : G → G → G → G → Type*}
    [∀ g₁ g₂ g₃ g₄, Finite (ι g₁ g₂ g₃ g₄)]
    (A A' : ∀ g₁ g₂ g₃ g₄, Module.Basis (ι g₁ g₂ g₃ g₄) k
      (line b g₁ ⊗ line b g₂ ⟶ line b g₃ ⊗ line b g₄)) :
    Nonempty (stateSpace k (VecG.twist (bicharacterCocycle b)) (line b) (isSimpleLabelling_line b)
        A Z ε (VecG.isPremodular_twist _) ≃ₗ[k]
      stateSpace k (VecG.twist (bicharacterCocycle b)) (line b) (isSimpleLabelling_line b)
        A' Z ε (VecG.isPremodular_twist _)) := by
  classical
  let B g₁ g₂ g₃ g₄ := (A g₁ g₂ g₃ g₄).map (lineEquiv b g₁ g₂ g₃ g₄)
  let B' g₁ g₂ g₃ g₄ := (A' g₁ g₂ g₃ g₄).map (lineEquiv b g₁ g₂ g₃ g₄)
  let θ := TensorCat.Pointed.quadraticTwist b
  let K := Z.toTriangulationB.complex.toPreAbstractSimplicialComplex
  let sc (C : ∀ g₁ g₂ g₃ g₄, Module.Basis (ι g₁ g₂ g₃ g₄) k
      ((TensorCat.Pointed.mk g₁ : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk g₂ ⟶
        TensorCat.Pointed.mk g₃ ⊗ TensorCat.Pointed.mk g₄)) {g₁ g₂ g₃ g₄ : G}
      (i : ι g₁ g₂ g₃ g₄) : kˣ :=
    Units.mk0 (TensorCat.Pointed.scalar (C g₁ g₂ g₃ g₄ i))
      (fun h => (C g₁ g₂ g₃ g₄).ne_zero i (TensorCat.Pointed.hom_ext h))
  let r (s : State Z.toTriangulationB ι) (τ : K.OrdTetrahedron) : kˣ :=
    sc B' (s.2 τ) * (sc B (s.2 τ))⁻¹
  let ρ (γ : State T ι) : kˣ := ∏ᶠ t : T.Simplex 3,
    (sc B' (γ.2 (ordTetrahedronEquiv t)) * (sc B (γ.2 (ordTetrahedronEquiv t)))⁻¹) ^
      ((o.sign t : ℤˣ) : ℤ)
  have hr : ∀ s : State Z.toTriangulationB ι,
      (∏ᶠ ξ : K.OrdFourSimplex,
        if ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1
          then faceRatio (r s) ξ else (faceRatio (r s) ξ)⁻¹) =
        ρ (restrictState Z.top Z.top_mem s) * (ρ (restrictState Z.bottom Z.bottom_mem s))⁻¹ := by
    intro s
    have hat : ∀ (τ τ' : K.OrdTetrahedron), τ = τ' → r s τ = r s τ' := fun τ τ' h => h ▸ rfl
    have hmap : ∀ (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
        (hφ : ∀ f ∈ T.faces, f.map φ.toEmbedding ∈ Z.toTriangulationB.faces) (t : T.Simplex 3),
        ordTetrahedronEquiv (t.map φ hφ) = mapTetrahedron φ hφ (ordTetrahedronEquiv t) :=
      fun φ hφ t => Subtype.ext <| Prod.ext (Simplex.map_vertex φ hφ t 0) <|
        Prod.ext (Simplex.map_vertex φ hφ t 1) <|
        Prod.ext (Simplex.map_vertex φ hφ t 2) (Simplex.map_vertex φ hφ t 3)
    have : Finite (T.Simplex 3) := Subtype.finite
    rw [finprod_faceRatio_cylinder Z ε (r s), ← finprod_inv_distrib,
      ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    refine finprod_congr fun t => ?_
    rw [hat _ _ (hmap Z.top Z.top_mem t), hat _ _ (hmap Z.bottom Z.bottom_mem t), mul_zpow,
      inv_zpow]
    rfl
  have hsplit : ∀ a a' c c' d d' e e' f f' : kˣ, a' * c' * d' * e'⁻¹ * f'⁻¹ =
      a' * a⁻¹ * (c' * c⁻¹) * (d' * d⁻¹) * (e' * e⁻¹)⁻¹ * (f' * f⁻¹)⁻¹ *
        (a * c * d * e⁻¹ * f⁻¹) := fun a a' c c' d d' e e' f f' => Additive.ofMul.injective (by
    simp only [ofMul_mul, ofMul_inv]
    abel)
  have hM : ∀ γ β, cylinderOperator k θ TensorCat.Pointed.mk B' Z ε γ β =
      (ρ γ : k) * cylinderOperator k θ TensorCat.Pointed.mk B Z ε γ β * (ρ β : k)⁻¹ := by
    intro γ β
    have : Finite K.OrdFourSimplex := Finite.of_equiv _ ordFourSimplexEquiv
    simp only [cylinderOperator, Matrix.of_apply]
    rw [mul_left_comm, mul_assoc]
    refine congrArg (_ * ·) ?_
    rw [mul_finsum, finsum_mul]
    refine finsum_congr fun s => ?_
    split_ifs with hs
    · have hsym : ∀ ξ : K.OrdFourSimplex, IsInvariantValue.symbol k θ TensorCat.Pointed.mk
          (fun l τ => B' (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ
            (∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1) =
          ((if ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1
            then faceRatio (r s) ξ else (faceRatio (r s) ξ)⁻¹ : kˣ) : k) *
          IsInvariantValue.symbol k θ TensorCat.Pointed.mk
            (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ
            (∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧
              ε.sign t = 1) := by
        intro ξ
        rw [IsInvariantValue.symbol_pointed (ι := fun l τ =>
            ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) _ s.1 s.2
            (TensorCat.Pointed.isRibbon_quadraticTwist b)
            (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b),
          IsInvariantValue.symbol_pointed (ι := fun l τ =>
            ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) _ s.1 s.2
            (TensorCat.Pointed.isRibbon_quadraticTwist b)
            (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b), ← mul_assoc]
        refine congrArg (· * _) ?_
        rw [← Units.val_mul]
        refine congrArg Units.val ?_
        split_ifs
        · exact hsplit _ _ _ _ _ _ _ _ _ _
        · rw [← mul_inv]
          exact congrArg (·⁻¹) (hsplit _ _ _ _ _ _ _ _ _ _)
      simp only [hsym]
      have hprod := congrArg (Units.coeHom k) (hr s)
      rw [MonoidHom.map_finprod _ (Set.toFinite _)] at hprod
      simp only [Units.coeHom_apply, hs.1, hs.2] at hprod
      rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), hprod, Units.val_mul,
        Units.val_inv_eq_inv_val]
      ring
    · simp
  let e : (State T ι → k) ≃ₗ[k] (State T ι → k) :=
    LinearEquiv.piCongrRight fun γ => LinearEquiv.smulOfUnit (ρ γ)
  have he : Matrix.toLin' (cylinderOperator k θ TensorCat.Pointed.mk B' Z ε) =
      e.toLinearMap ∘ₗ Matrix.toLin' (cylinderOperator k θ TensorCat.Pointed.mk B Z ε) ∘ₗ
        e.symm.toLinearMap := LinearMap.ext fun v => funext fun γ => by
    change _ = (ρ γ : k) * Matrix.toLin' (cylinderOperator k θ TensorCat.Pointed.mk B Z ε)
      (e.symm v) γ
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    change _ = _ * (_ * ((↑(ρ β)⁻¹ : k) * v β))
    rw [Units.val_inv_eq_inv_val]
    ring
  refine ⟨(e.submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_)⟩
  rw [cylinderOperator_line, cylinderOperator_line, he, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]

end Pointed

section CubeRoot

open TriangulationB

/-- Value (the crossings). For the bicharacter `ω ^ (x y)` on `ℤ/3`, whose braiding is not
symmetric, a state with the labels `1`, `0`, `-1` on the triangles `123`, `034`, `134` exists,
and every vector of the space takes there `ω` times its value at the zero state; inverted
crossings would give `ω⁻¹`. -/
theorem stateSpace_sphere_zmod_three
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3)) :
    (∃ γ : State (simplexBoundaryB 3) fun p q r s : ZMod 3 => PLift (p + q = r + s),
      γ.1 (sphereTriangle (1 : Fin (3 + 2)) (2 : Fin (3 + 2)) (3 : Fin (3 + 2)) (by decide)
          (by decide)) = 1 ∧
        γ.1 (sphereTriangle (0 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) (by decide)
          (by decide)) = 0 ∧
        γ.1 (sphereTriangle (1 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) (by decide)
          (by decide)) = -1) ∧
    ∀ (x : stateSpace ℂ (VecG.twist (bicharacterCocycle omegaBicharacter)) (line omegaBicharacter)
          (isSimpleLabelling_line omegaBicharacter) (lineBasis omegaBicharacter)
          (simplexBoundaryB 3).prism ε (VecG.isPremodular_twist _)) γ γ₀,
      γ.1 (sphereTriangle (1 : Fin (3 + 2)) (2 : Fin (3 + 2)) (3 : Fin (3 + 2)) (by decide)
          (by decide)) = 1 →
        γ.1 (sphereTriangle (0 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) (by decide)
          (by decide)) = 0 →
        γ.1 (sphereTriangle (1 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) (by decide)
          (by decide)) = -1 →
        γ₀.1 = 0 → x.1 γ = (TensorCat.Pointed.omega : ℂ) * x.1 γ₀ := by
  refine ⟨?_, fun x γ γ₀ h₁ h₂ h₃ h₀ => ?_⟩
  · let m : Fin (3 + 2) → Fin (3 + 2) → ZMod 3 :=
      fun i j => if i = 1 ∧ (j = 2 ∨ j = 4) then 1 else 0
    exact ⟨⟨fun t => edgeSum m t.1.1 t.1.2.1 t.1.2.2,
        fun τ => ⟨edgeSum_balanced m _ _ _ _⟩⟩,
      (by decide : edgeSum m 1 2 3 = 1), (by decide : edgeSum m 0 3 4 = 0),
      (by decide : edgeSum m 1 3 4 = -1)⟩
  · obtain ⟨a, ha⟩ := (stateSpace_sphere_line omegaBicharacter ε).2 x
    rw [ha, ha, h₀, mul_left_comm]
    have h1 : sphereCrossing omegaBicharacter (0 :
        (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → ZMod 3) = 1 :=
      mul_inv_cancel _
    rw [h1, Units.val_one, mul_one]
    refine congrArg (a * ·) (congrArg Units.val ?_)
    refine (congrArg₂ (fun u v : ℂˣ => u * v⁻¹) (congrArg₂ omegaBicharacter.toFun h₁ h₂)
      (congrArg₂ omegaBicharacter.toFun h₁ h₃)).trans ?_
    simp only [Bicharacter.neg_right, inv_inv]
    change TensorCat.Pointed.omega ^ (1 * 0) * TensorCat.Pointed.omega ^ (1 * 1) =
      TensorCat.Pointed.omega
    simp

/-- Value (projection). The boundary of the 4-simplex has `3 ^ 6` states for `ℤ/3` and a
one-dimensional space: the space is not that of all functions of the states. -/
theorem finrank_stateSpace_sphere_zmod_three
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3)) :
    Module.finrank ℂ (stateSpace ℂ (VecG.twist (bicharacterCocycle omegaBicharacter))
      (line omegaBicharacter) (isSimpleLabelling_line omegaBicharacter)
      (lineBasis omegaBicharacter) (simplexBoundaryB 3).prism ε (VecG.isPremodular_twist _)) = 1 :=
  (stateSpace_sphere_line omegaBicharacter ε).1

end CubeRoot

section Choices

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {I : Type} [Finite I] {S : I → C}
  {ι ι' : I → I → I → I → Type} [∀ a b c d, Finite (ι a b c d)] [∀ a b c d, Finite (ι' a b c d)]

/-- Property (independence of the bases, every premodular category). Two choices of the bases
give isomorphic spaces, over every triangulated cylinder in which a tetrahedron is a face of at
most two 4-simplices, as in a triangulated manifold with boundary. -/
theorem nonempty_stateSpace_linearEquiv_bases (hC : IsPremodular ℂ θ) {X : Type*}
    [TopologicalSpace X] {T : TriangulationB X} (hS : IsSimpleLabelling ℂ θ S)
    (B : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o)
    (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
      Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    Nonempty (stateSpace ℂ θ S hS B Z ε ≃ₗ[ℂ] stateSpace ℂ θ S hS B' Z ε) := by
  have := LatticeConjectures.finite_stateSpace θ S hS B Z ε
  have := LatticeConjectures.finite_stateSpace θ S hS B' Z ε
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (LatticeConjectures.finrank_stateSpace_eq_of_bases hC
      (LatticeConjectures.finrank_end_of_isPremodular hC) B B' Z ε h2 hS)

/-- Property (independence of the bases on a manifold). Over the prism on a triangulation of
class `C¹` of a closed oriented 3-manifold two choices of the bases give isomorphic spaces. -/
theorem nonempty_stateSpace_linearEquiv_prism_bases (hC : IsPremodular ℂ θ) {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) 1 Y] {τ : TriangulationB Y}
    (hτ : τ.IsOfClass (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) 1)
    (o : Manifold.Orientation (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) Y)
    (hS : IsSimpleLabelling ℂ θ S)
    (B : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    {oτ : τ.Orientation 3} (ε : τ.prism.Orientation oτ) :
    Nonempty (stateSpace ℂ θ S hS B τ.prism ε ≃ₗ[ℂ] stateSpace ℂ θ S hS B' τ.prism ε) := by
  have := LatticeConjectures.finite_stateSpace θ S hS B τ.prism ε
  have := LatticeConjectures.finite_stateSpace θ S hS B' τ.prism ε
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (LatticeConjectures.finrank_stateSpace_prism_eq_of_bases hC hτ o hS B B' ε)

/-- Property (the product cylinder). A cylinder with no vertices but those of its ends, the
bottom ones first, and with the staircases as simplices has the space of the prism: the
homeomorphism onto the product is no choice. -/
theorem exists_stateSpace_linearEquiv_prism (hC : IsPremodular ℂ θ) {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} (hS : IsSimpleLabelling ℂ θ S)
    (B : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (Z : T.Cylinder) (hends : ∀ x, (∃ a, Z.bottom a = x) ∨ ∃ a, Z.top a = x)
    (hlt : ∀ a b, Z.bottom a < Z.top b)
    (hfaces : ∀ s t : Finset (Fin T.numVertices),
      s.map Z.bottom.toEmbedding ∪ t.map Z.top.toEmbedding ∈ Z.toTriangulationB.faces ↔
        s ∪ t ∈ T.faces ∧ ∀ a ∈ s, ∀ b ∈ t, a ≤ b)
    {o : T.Orientation 3} (ε : Z.Orientation o) :
    ∃ ε' : T.prism.Orientation o,
      Nonempty (stateSpace ℂ θ S hS B Z ε ≃ₗ[ℂ] stateSpace ℂ θ S hS B T.prism ε') := by
  obtain ⟨ε', h⟩ := LatticeConjectures.exists_orientation_prism_cylinderOperator_eq ℂ θ S B Z
    hends hlt hfaces ε
  exact ⟨ε', LatticeConjectures.nonempty_stateSpace_linearEquiv θ S hS B Z ε h.symm⟩

end Choices

/-- Property (the orientation of a cylinder is no choice). Over a triangulated 3-manifold a
cylinder has at most one orientation that induces the given one. -/
theorem subsingleton_cylinder_orientation {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {T : TriangulationB X} (Z : T.Cylinder)
    (o : T.Orientation 3) : Subsingleton (Z.Orientation o) :=
  TriangulationB.Cylinder.Orientation.subsingleton_of_chartedSpace Z o

section TrivialBraiding

open AlgebraicTopology

/-- The trivial bicharacter on `ℤ/2`. -/
def trivialBicharacter : Bicharacter (ZMod 2) ℂ :=
  ⟨fun _ _ => 1, fun _ _ _ => (one_mul 1).symm, fun _ _ _ => (one_mul 1).symm⟩

/-- Value (trivially braided graded vector spaces). For `ℤ/2` with the trivial braiding, every
triangulation of every space and every cylinder over it give the dimension `2 ^ b₂`, the number
of classes of degree two modulo 2. -/
theorem finrank_stateSpace_trivialBraiding {X : Type} [TopologicalSpace X] {T : TriangulationB X}
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    Module.finrank ℂ (stateSpace ℂ (VecG.twist (bicharacterCocycle trivialBicharacter))
        (line trivialBicharacter) (isSimpleLabelling_line _) (lineBasis _) Z ε
        (VecG.isPremodular_twist _)) =
      2 ^ Module.finrank (ZMod 2)
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) :=
  (finrank_stateSpace_line _ Z ε).trans ((rank_cylinderOperator_pointed_of_trivial
    trivialBicharacter (fun _ _ => rfl) Z ε).trans (by rw [Nat.card_zmod]))

/-- Property (independence of the triangulation and of the cylinder). For `ℤ/2` with the trivial
braiding any two triangulations of one space and any cylinders over them give isomorphic
spaces. -/
theorem nonempty_stateSpace_linearEquiv_trivialBraiding {X : Type} [TopologicalSpace X]
    {T T' : TriangulationB X} (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o)
    (Z' : T'.Cylinder) {o' : T'.Orientation 3} (ε' : Z'.Orientation o') :
    Nonempty (stateSpace ℂ (VecG.twist (bicharacterCocycle trivialBicharacter))
        (line trivialBicharacter) (isSimpleLabelling_line _) (lineBasis _) Z ε
        (VecG.isPremodular_twist _) ≃ₗ[ℂ]
      stateSpace ℂ (VecG.twist (bicharacterCocycle trivialBicharacter))
        (line trivialBicharacter) (isSimpleLabelling_line _) (lineBasis _) Z' ε'
        (VecG.isPremodular_twist _)) := by
  have h := (finrank_stateSpace_trivialBraiding Z ε).trans
    (finrank_stateSpace_trivialBraiding Z' ε').symm
  have := Module.finite_of_finrank_pos (R := ℂ)
    ((finrank_stateSpace_trivialBraiding Z ε).ge.trans_lt' (by positivity))
  have := Module.finite_of_finrank_pos (R := ℂ)
    ((finrank_stateSpace_trivialBraiding Z' ε').ge.trans_lt' (by positivity))
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h

/-- Value (the 3-torus). The torus `ℝ³ / ℤ³` cut into cubes and simplices is an oriented
triangulation of class `C¹` whose prism is oriented, and for `ℤ/2` with the trivial braiding
every cylinder over it gives a space of dimension `8 = 2 ^ 3`: neither one nor the number of
states. -/
theorem finrank_stateSpace_threeTorus :
    (TorusKuhn.triangulation 3).IsOfClass
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) 1 ∧
      (∃ o : (TorusKuhn.triangulation 3).Orientation 3,
        Nonempty ((TorusKuhn.triangulation 3).prism.Orientation o)) ∧
      ∀ (Z : (TorusKuhn.triangulation 3).Cylinder)
        (o : (TorusKuhn.triangulation 3).Orientation 3) (ε : Z.Orientation o),
        Module.finrank ℂ (stateSpace ℂ (VecG.twist (bicharacterCocycle trivialBicharacter))
            (line trivialBicharacter) (isSimpleLabelling_line _) (lineBasis _) Z ε
            (VecG.isPremodular_twist _)) = 8 := by
  have hT := TorusKuhn.isOfClass_triangulation 3
  obtain ⟨o⟩ := LatticeConjectures.nonempty_orientation_of_isOfClass hT
    (Manifold.FlatTorus.orientation 3)
  refine ⟨hT, ⟨o, LatticeConjectures.nonempty_prism_orientation_of_isOfClass hT o⟩,
    fun Z o' ε => ?_⟩
  rw [finrank_stateSpace_trivialBraiding Z ε,
    (Manifold.FlatTorus.finite_and_finrank_homology (ZMod 2) 3 2).2]
  rfl

end TrivialBraiding

section MugerCentre

open AlgebraicTopology FurtherTheory.CraneYetter

variable {F : Type} [Field F] [Finite F] {k : Type} [Field k] [CharZero k]

/-- Property (the Müger centre of the 3-torus). For the graded vector spaces of the additive group
of a finite field, braided by a bicharacter, every oriented cylinder over the triangulated 3-torus
gives the dimension `|R| ^ 3`, for the transparent elements `R`: those that braid trivially with
all elements both ways round. -/
theorem finrank_stateSpace_threeTorus_muger (b : Bicharacter F k)
    (Z : (TorusKuhn.triangulation 3).Cylinder) {o : (TorusKuhn.triangulation 3).Orientation 3}
    (ε : Z.Orientation o) :
    Module.finrank k (stateSpace k (VecG.twist (bicharacterCocycle b)) (line b)
        (isSimpleLabelling_line b) (lineBasis b) Z ε (VecG.isPremodular_twist _)) =
      Nat.card {x : F // ∀ y, b.toFun x y * b.toFun y x = 1} ^ 3 :=
  (finrank_stateSpace_line b Z ε).trans (rank_cylinderOperator_pointed_torus b Z ε)

/-- Property (symmetric braidings). If every element is transparent, every oriented cylinder over
every triangulation gives the dimension `|F| ^ b₂`. -/
theorem finrank_stateSpace_line_symmetric (b : Bicharacter F k)
    (hb : ∀ x y, b.toFun x y * b.toFun y x = 1) {X : Type} [TopologicalSpace X]
    {T : TriangulationB X} (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    Module.finrank k (stateSpace k (VecG.twist (bicharacterCocycle b)) (line b)
        (isSimpleLabelling_line b) (lineBasis b) Z ε (VecG.isPremodular_twist _)) =
      Nat.card F ^ Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 2).obj
        (ModuleCat.of F F)).obj (TopCat.of X)) :=
  (finrank_stateSpace_line b Z ε).trans (rank_cylinderOperator_pointed_of_symmetric b hb Z ε)

/-- The bicharacter `(-1) ^ (x y)` on `ℤ/2`: the braiding of a fermion. -/
noncomputable def fermionBicharacter : Bicharacter (ZMod 2) ℂ :=
  Bicharacter.ofRootOfUnity 2 (-1) (by simp)

/-- Value (a modular category on the 3-torus). For `ω ^ (x y)` on `ℤ/3` the transparent element
is `0` alone, and the triangulated 3-torus, which has the second Betti number `3`, has the space
of dimension `1` and not `27`. -/
theorem finrank_stateSpace_threeTorus_zmod_three (Z : (TorusKuhn.triangulation 3).Cylinder)
    {o : (TorusKuhn.triangulation 3).Orientation 3} (ε : Z.Orientation o) :
    Module.finrank ℂ (stateSpace ℂ (VecG.twist (bicharacterCocycle omegaBicharacter))
        (line omegaBicharacter) (isSimpleLabelling_line _) (lineBasis _) Z ε
        (VecG.isPremodular_twist _)) = 1 := by
  have hne : TensorCat.Pointed.omega ≠ 1 := fun h => by
    have h' := congrArg Units.val h
    rw [TensorCat.Pointed.omega_coe] at h'
    have hre := congrArg Complex.re h'
    norm_num [Complex.mul_re] at hre
  rw [finrank_stateSpace_threeTorus_muger omegaBicharacter Z ε]
  refine (congrArg (· ^ 3) ?_).trans (one_pow 3)
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨0, fun y => ?_⟩⟩⟩
  · have h0 : ∀ z : {x : ZMod 3 // ∀ y, omegaBicharacter.toFun x y * omegaBicharacter.toFun y x = 1},
        z.1 = 0 := by
      rintro ⟨z, hz⟩
      have h : TensorCat.Pointed.omega ^ (z.val * (1 : ZMod 3).val) *
          TensorCat.Pointed.omega ^ ((1 : ZMod 3).val * z.val) = 1 := hz 1
      rw [show (1 : ZMod 3).val = 1 from rfl, mul_one, one_mul, ← pow_add] at h
      obtain rfl | rfl | rfl := (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) z
      · rfl
      · exfalso
        rw [show (1 : ZMod 3).val + (1 : ZMod 3).val = 2 from rfl] at h
        have h3 := TensorCat.Pointed.omega_pow_three
        rw [pow_succ, h, one_mul] at h3
        exact hne h3
      · exfalso
        rw [show (2 : ZMod 3).val + (2 : ZMod 3).val = 3 + 1 from rfl, pow_succ,
          TensorCat.Pointed.omega_pow_three, one_mul] at h
        exact hne h
    rw [h0 x, h0 y]
  · change TensorCat.Pointed.omega ^ ((0 : ZMod 3).val * y.val) *
      TensorCat.Pointed.omega ^ (y.val * (0 : ZMod 3).val) = 1
    simp

/-- Value (a symmetric braiding that is not trivial). For `(-1) ^ (x y)` on `ℤ/2` both elements
are transparent, and the triangulated 3-torus has the space of dimension `8`. -/
theorem finrank_stateSpace_threeTorus_fermion (Z : (TorusKuhn.triangulation 3).Cylinder)
    {o : (TorusKuhn.triangulation 3).Orientation 3} (ε : Z.Orientation o) :
    fermionBicharacter.toFun 1 1 ≠ 1 ∧
    Module.finrank ℂ (stateSpace ℂ (VecG.twist (bicharacterCocycle fermionBicharacter))
        (line fermionBicharacter) (isSimpleLabelling_line _) (lineBasis _) Z ε
        (VecG.isPremodular_twist _)) = 8 := by
  refine ⟨fun h => ?_, ?_⟩
  · change (-1 : ℂˣ) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 at h
    rw [show (1 : ZMod 2).val = 1 from rfl, one_mul, pow_one, Units.ext_iff] at h
    norm_num at h
  · rw [finrank_stateSpace_threeTorus_muger fermionBicharacter Z ε,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x y => ?_), Nat.card_zmod]
    · norm_num
    change (-1 : ℂˣ) ^ (x.val * y.val) * (-1 : ℂˣ) ^ (y.val * x.val) = 1
    rw [mul_comm y.val x.val, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

end MugerCentre

section Modular

open FusionTheory LatticeConjectures LatticeConjectures.CategoryWitness
open LatticeConjectures.FibExample
open scoped Manifold

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
  (o : Manifold.Orientation (𝓡 3) Y) {T : TriangulationB Y} (hT : T.IsOfClass (𝓡 3) 1)
  {oT : T.Orientation 3} (ε : T.prism.Orientation oT)

include o hT in
/-- Value (modular categories). For a unitary modular category with its positive twist every
triangulated closed oriented 3-manifold has a space of dimension one, in all bases. -/
theorem finrank_stateSpace_eq_one_of_isModular {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    [DaggerCategory C] [IsUnitaryFusion C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hC : IsModular ℂ θ) {I : Type w} [Finite I]
    {S : I → C} (hS : IsSimpleLabelling ℂ θ S) {ι : I → I → I → I → Type*}
    [∀ a b c d, Finite (ι a b c d)]
    (B : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Module.finrank ℂ (stateSpace ℂ θ S hS B T.prism ε hC.1) = 1 := by
  classical
  have := Fintype.ofFinite I
  have := hS.2.2.2.1
  obtain ⟨F, β, h⟩ := exists_isCoordinatesOf hS.2.2.2.2.1 hS.2.2.2.2.2.1 hθ
  exact LatticeConjectures.finrank_stateSpace_eq_one_of_isModular F β θ hC S h hS o hT
    (prism_ends_and_staircases T) ε B

/-- The braiding of the Fibonacci category. -/
noncomputable local instance : BraidedCategory fibonacci.Obj := braiding.braidedCategory

/-- The duals of the Fibonacci category. -/
noncomputable local instance : RightRigidCategory fibonacci.Obj := rightRigidObj fibonacci

/-- Example: the unit and the particle `τ` are the labels of the Fibonacci category, and `τ` has
the golden ratio as its dimension. -/
theorem isSimpleLabelling_fibonacci :
    IsSimpleLabelling ℂ braiding.twistNatIso (simpleObj fibonacci) ∧
      ribbonScalarDim ℂ braiding.twistNatIso (simpleObj fibonacci false) = 1 ∧
      ribbonScalarDim ℂ braiding.twistNatIso (simpleObj fibonacci true) = Real.goldenRatio := by
  obtain ⟨hC, hS⟩ := isPremodular_isCoordinatesOf_obj braiding
  refine ⟨⟨hC.2, hS.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1⟩, ?_, ?_⟩
  · rw [Skein.ribbonScalarDim_eq_qdim hC hS, qdim_fibonacci]
    simp
  · rw [Skein.ribbonScalarDim_eq_qdim hC hS, qdim_fibonacci, if_pos rfl]

/-- The Fibonacci category is modular. -/
theorem isModular_fibonacci : IsModular ℂ braiding.twistNatIso := by
  obtain ⟨hC, hS⟩ := isPremodular_isCoordinatesOf_obj braiding
  obtain ⟨B, hB, hn⟩ := NondegenerateTest.exists_isNondegenerate_fibonacci
  have hR (a b c : Bool) : braiding.R a b c = B.R a b c :=
    Matrix.ext fun i j => (hB a b c i j).symm
  refine (hS.isNondegenerate_iff_isModular hC).1 fun x hx => ?_
  obtain ⟨a, c, h⟩ := hn x hx
  exact ⟨a, c, by rwa [hR, hR]⟩

include o hT in
/-- Value (Fibonacci). For the Fibonacci category, with a label whose dimension is the golden ratio,
every triangulated closed oriented 3-manifold has a space of dimension one, in all bases. -/
theorem finrank_stateSpace_fibonacci {ι : Bool → Bool → Bool → Bool → Type*}
    [∀ a b c d, Finite (ι a b c d)]
    (B : ∀ a b c d, Module.Basis (ι a b c d) ℂ
      (simpleObj fibonacci a ⊗ simpleObj fibonacci b ⟶
        simpleObj fibonacci c ⊗ simpleObj fibonacci d)) :
    Module.finrank ℂ (stateSpace ℂ braiding.twistNatIso (simpleObj fibonacci)
      isSimpleLabelling_fibonacci.1 B T.prism ε isModular_fibonacci.1) = 1 :=
  LatticeConjectures.finrank_stateSpace_eq_one_of_isModular fibonacci braiding _
    isModular_fibonacci _ (isPremodular_isCoordinatesOf_obj braiding).2
    isSimpleLabelling_fibonacci.1 o hT (prism_ends_and_staircases T) ε B

end Modular

end CraneYetter
