import Canon.FiniteTypeFoundations.MoritaCore
import Canon.GroupTheory.ConjInvariantHom
import Canon.Lemmas.FurtherTheory.CassonCore.QuarterTurn
import Canon.Lemmas.FurtherTheory.CassonCore.SeparatingAnnuli
import Canon.Lemmas.FurtherTheory.GenusOneSignaturePrimitive
import Canon.Lemmas.FiniteTypeFoundations.Examples.OrientedPlane
import Canon.Lemmas.FiniteTypeFoundations.Examples.PantsTwist
import Canon.Lemmas.FiniteTypeFoundations.Examples.SmoothBoundaryTwist
import Canon.Lemmas.FiniteTypeFoundations.Examples.TripleCommutator
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwoTori
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BoundaryEmbedding
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.JohnsonUniqueness
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TorusCore
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SecondDisplacement
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.BorderedSymplecticBasis
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Lemmas.Surface.MeyerFormSignature
import Canon.LinearAlgebra.TripleContraction.Sanity
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Surface.CoreCocycle.Sanity
import Canon.Surface.JohnsonFiltration.Sanity
import Canon.Surface.JohnsonHomomorphism.Sanity
import Canon.Surface.SeparatingCurveType.Sanity
import Canon.Surface.SeparatingTwist.Sanity
import Canon.Surface.SymplecticBasis.Sanity

/-!
# Tests for the notions under Morita's decomposition

* The action on `Λ³H_ℚ` and the contraction cocycle on two tori, where the cocycle has the value
  `4`, with its cocycle identity and its values where a class acts trivially.
* The sum with the signature, its independence of the basis, its primitive on the torus and its
  link with the integral cocycle.
* The core on a surface with one boundary circle: its value `8 (g - 1)²` at a commutator of two
  point pushes, its invariance under conjugation, an example on the one-holed torus with the value
  of its coboundary at a quarter turn, and a surface without one.
* The core of a closed surface: twists of every type, its values up to a constant, its invariance,
  and the trivial homomorphism, a core in genus zero and one alone.
* The uniqueness of `τ₁` and so the values of an extension on a surface with one boundary circle.
* The second Johnson homomorphism: its existence, its value on the twist along the boundary of a
  smooth holed torus and its link with the Johnson homomorphisms of automorphisms.
* The orientation of an embedded surface.
-/

noncomputable section

namespace FiniteTypeFoundations.MoritaCoreSanity

open scoped Manifold ContDiff TensorProduct commutatorElement
open CategoryTheory AlgebraicTopology Module Filter Topology

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The action on an integral wedge is the wedge of the images. -/
theorem rationalTripleModule_apply (φ : Surface.Mod o (∅ : Set S))
    (v : Fin 3 → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :
    (rationalTripleModule o).ρ φ (exteriorPower.ιMulti ℚ 3 fun i => (1 : ℚ) ⊗ₜ[ℤ] v i) =
      exteriorPower.ιMulti ℚ 3 fun i => (1 : ℚ) ⊗ₜ[ℤ]
        Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (v i) := by
  change exteriorPower.map 3 _ _ = _
  rw [exteriorPower.map_apply_ιMulti]
  exact congrArg _ (funext fun i => LinearMap.baseChange_tmul ..)

/-- A class that acts trivially on the homology fixes `Λ³H_ℚ`. -/
theorem rationalTripleModule_eq_one (φ : Surface.Mod o (∅ : Set S))
    (h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = 1) :
    (rationalTripleModule o).ρ φ = 1 := by
  change exteriorPower.map 3 _ = _
  simp [h, Module.End.one_eq_id]

/-- The map to the rational wedges takes a wedge to the wedge of the same classes. -/
theorem toRationalExterior_ιMulti {M : Type*} [AddCommGroup M] [Module ℤ M] (n : ℕ)
    (v : Fin n → M) :
    toRationalExterior n M (exteriorPower.ιMulti ℤ n v) =
      exteriorPower.ιMulti ℚ n fun i => (1 : ℚ) ⊗ₜ[ℤ] v i :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The contraction commutes with a map that preserves the rational form. -/
theorem tripleContraction_map_apply {V : Type*} [AddCommGroup V] [Module ℚ V]
    {Q : LinearMap.BilinForm ℚ V} {f : V →ₗ[ℚ] V} (hf : ∀ x y, Q (f x) (f y) = Q x y)
    (x : ⋀[ℚ]^3 V) :
    exteriorPower.tripleContraction Q (exteriorPower.map 3 f x) =
      f (exteriorPower.tripleContraction Q x) := by
  refine LinearMap.congr_fun (f := exteriorPower.tripleContraction Q ∘ₗ exteriorPower.map 3 f)
    (g := f ∘ₗ exteriorPower.tripleContraction Q)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) x
  simp [exteriorPower.map_apply_ιMulti, exteriorPower.tripleContraction_map hf]

/-- A map that keeps an integral form keeps its rational extension. -/
theorem baseChange_apply_apply {M : Type*} [AddCommGroup M] [Module ℤ M]
    {Q : LinearMap.BilinForm ℤ M} {f : M →ₗ[ℤ] M} (hf : ∀ x y, Q (f x) (f y) = Q x y)
    (x y : ℚ ⊗[ℤ] M) :
    Q.baseChange ℚ (f.baseChange ℚ x) (f.baseChange ℚ y) = Q.baseChange ℚ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp_all
    | tmul a' m' => simp [hf]

/-- For a form kept by an action and a crossed homomorphism `K` into the space the function
`(g, h) ↦ B(K g⁻¹, K h)` satisfies the cocycle identity. -/
theorem crossedPairing_cocycle {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (A : G →* Module.End ℚ V) {B : LinearMap.BilinForm ℚ V}
    (hB : ∀ g x y, B (A g x) (A g y) = B x y) {K : G → V}
    (hK : ∀ g h, K (g * h) = A g (K h) + K g) (φ ψ χ : G) :
    B (K (φ * ψ)⁻¹) (K χ) + B (K φ⁻¹) (K ψ) =
      B (K ψ⁻¹) (K χ) + B (K φ⁻¹) (K (ψ * χ)) := by
  have e := hB ψ⁻¹ (K φ⁻¹) (A ψ (K χ))
  have e' : A ψ⁻¹ (A ψ (K χ)) = K χ := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [e'] at e
  rw [mul_inv_rev, hK, hK, map_add, map_add, LinearMap.add_apply, e]
  ring

variable (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
  (k : groupCohomology.cocycles₁ (rationalTripleModule o))

/-- The value at the trivial class is zero. -/
theorem contractionCocycle_one_left (ψ : Surface.Mod o (∅ : Set S)) :
    contractionCocycle o Q k (1, ψ) = 0 := by
  rw [contractionCocycle]
  simp only [inv_one, groupCohomology.cocycles₁_map_one]
  simp

/-- Where the first class acts trivially the value is `-(k φ · k ψ)`. -/
theorem contractionCocycle_of_trivial (φ ψ : Surface.Mod o (∅ : Set S))
    (h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = 1) :
    contractionCocycle o Q k (φ, ψ) =
      -Q.baseChange ℚ (exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ))
        (exteriorPower.tripleContraction (Q.baseChange ℚ) (k ψ)) := by
  have e := groupCohomology.cocycles₁_map_inv k φ
  rw [rationalTripleModule_eq_one o φ h] at e
  rw [contractionCocycle]
  simp only [Module.End.one_apply] at e
  rw [e, map_neg, map_neg, LinearMap.neg_apply]

/-- **The cocycle identity**: for a form kept by the action the function is a two-cocycle. -/
theorem contractionCocycle_mem_cocycles₂
    (hQ : ∀ φ x y, Q (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) x)
      (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) y) = Q x y) :
    contractionCocycle o Q k ∈
      groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) := by
  let A : Surface.Mod o (∅ : Set S) →* Module.End ℚ (ℚ ⊗[ℤ] (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :=
    { toFun := fun φ =>
        (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun φ ψ => by simp [Module.End.mul_eq_comp, LinearMap.baseChange_comp] }
  have hA : ∀ φ x y, Q.baseChange ℚ (A φ x) (A φ y) = Q.baseChange ℚ x y := fun φ x y =>
    baseChange_apply_apply (hQ φ) x y
  refine (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) _).2 fun φ ψ χ => ?_
  change contractionCocycle o Q k (φ * ψ, χ) + contractionCocycle o Q k (φ, ψ) =
    contractionCocycle o Q k (ψ, χ) + contractionCocycle o Q k (φ, ψ * χ)
  refine crossedPairing_cocycle A hA
    (K := fun φ => exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ)) (fun φ ψ => ?_) φ ψ χ
  have e : k (φ * ψ) = (rationalTripleModule o).ρ φ (k ψ) + k φ :=
    (groupCohomology.mem_cocycles₁_iff k.1).1 k.2 φ ψ
  exact (congrArg _ e).trans ((map_add _ _ _).trans
    (congrArg (· + _) (tripleContraction_map_apply (hA φ) (k ψ))))

end Action

section Values

open Manifold Manifold.FlatTorus Surface.FlatTorusExample TwoTori

/-- The displacement of a wedge is a crossed homomorphism. -/
theorem exists_displacement_crossed :
    ∃ k : groupCohomology.cocycles₁ (rationalTripleModule orientation),
      ∀ φ, k φ = (rationalTripleModule orientation).ρ φ testWedge - testWedge :=
  ⟨⟨fun φ => (rationalTripleModule orientation).ρ φ testWedge - testWedge,
    (groupCohomology.mem_cocycles₁_iff _).2 fun φ ψ => by
      rw [map_mul, map_sub, Module.End.mul_apply]
      abel⟩, fun _ => rfl⟩

/-- **A value of the cocycle**: for `k` the displacement of `a₁ ∧ b₁ ∧ b₂` it is `4` at the twist
and the quarter turn of the second torus, again `4` in the other order, and `0` at the twist and
itself. -/
theorem contractionCocycle_values :
    ∀ k : groupCohomology.cocycles₁ (rationalTripleModule orientation),
      (∀ φ, k φ = (rationalTripleModule orientation).ρ φ testWedge - testWedge) →
      contractionCocycle orientation pairing k (shearClass, quarterClass) = 4 ∧
        contractionCocycle orientation pairing k (quarterClass, shearClass) = 4 ∧
        contractionCocycle orientation pairing k (shearClass, shearClass) = 0 := by
  intro k hk
  have e : ∀ φ, k φ = displacement φ := hk
  obtain ⟨h1, h2, h3, h4⟩ := contraction_values
  simp only [contractionCocycle, e, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pairing_right_right, Matrix.J, TensorProduct.tmul_add, TensorProduct.tmul_sub] <;>
    norm_num

/-- A class acts on `Λ³H_ℚ` of the two tori other than as the identity. -/
theorem rationalTripleModule_ne_one :
    (rationalTripleModule orientation).ρ shearClass ≠ 1 := by
  intro h
  have e := contraction_values.1
  have e0 : displacement shearClass = 0 :=
    sub_eq_zero.2 (LinearMap.congr_fun h testWedge)
  rw [e0, map_zero] at e
  have := congrArg (fun u => pairing.baseChange ℚ u ((1 : ℚ) ⊗ₜ[ℤ] rightCircle (.inr 0))) e
  simp [pairing_right_right, Matrix.J] at this

end Values

section Core

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
  {d : Surface.Mod o (∅ : Set S) → ℚ}

/-- A mapping class keeps the intersection form. -/
theorem homologyAction_form (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (φ : Surface.Mod o (∅ : Set S)) (x y : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :
    Q (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) x)
      (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) y) = Q x y := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact hQ.apply_map_diffeomorph hQ
    { toEquiv := (f : S ≃ₜ S).toEquiv
      contMDiff_toFun := f.2.1.1.1
      contMDiff_invFun := f.2.1.1.2.1 } f.2.1.1.2.2 x y

/-- **The cocycle of an intersection form is a two-cocycle.** -/
theorem contractionCocycle_mem_cocycles₂_of_intersectionForm
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) :
    contractionCocycle o Q k ∈
      groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) :=
  contractionCocycle_mem_cocycles₂ o Q k (homologyAction_form hQ)

variable {g g' : ℕ} {b : Module.Basis (Fin g ⊕ Fin g) ℤ
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {b' : Module.Basis (Fin g' ⊕ Fin g') ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- An integral matrix that keeps `J` is symplectic over the reals. -/
theorem mem_symplecticGroup_cast {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ}
    (h : M.transpose * (-Matrix.J (Fin n) ℤ) * M = -Matrix.J (Fin n) ℤ) :
    M.map (Int.cast : ℤ → ℝ) ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  have hJ : (Matrix.J (Fin n) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin n) ℝ := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg]
  rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h
  have h' := congrArg (fun N => Matrix.map N (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul, Matrix.transpose_map, hJ] at h'
  exact SymplecticGroup.mem_iff'.2 h'

/-- **The signature is the same in every symplectic basis.** -/
theorem meyerSignature_basis_eq (hb : Surface.IsSymplecticBasis o b)
    (hb' : Surface.IsSymplecticBasis o b') (φ ψ : Surface.Mod o (∅ : Set S)) :
    Surface.HomeoMod.homologySignature o b'
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) =
      Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) := by
  obtain rfl : g' = g := by
    have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis b)
    simp at this
    omega
  obtain ⟨Q, hQ, hb⟩ := hb
  obtain ⟨Q', hQ', hb'⟩ := hb'
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ'
  have e : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g') ℤ :=
    Matrix.ext fun i j => (LinearMap.BilinForm.toMatrix_apply b Q i j).trans (hb i j)
  have e' : LinearMap.BilinForm.toMatrix b' Q = -Matrix.J (Fin g') ℤ :=
    Matrix.ext fun i j => (LinearMap.BilinForm.toMatrix_apply b' Q i j).trans (hb' i j)
  let C : GL (Fin g' ⊕ Fin g') ℝ :=
    Units.map ((Int.castRingHom ℝ).mapMatrix : Matrix _ _ ℤ →+* Matrix _ _ ℝ).toMonoidHom
      ⟨b'.toMatrix b, b.toMatrix b', b'.toMatrix_mul_toMatrix_flip b,
        b.toMatrix_mul_toMatrix_flip b'⟩
  have hC : (C : Matrix _ _ ℝ) ∈ Matrix.symplecticGroup (Fin g') ℝ := by
    refine mem_symplecticGroup_cast ?_
    have := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (b := b') b Q
    rwa [e, e'] at this
  have hA : ∀ χ, (Surface.realHomologyMatrix o b (Surface.Mod.toHomeoMod o ∅ χ) : Matrix _ _ ℝ) ∈
      Matrix.symplecticGroup (Fin g') ℝ := fun χ => by
    refine mem_symplecticGroup_cast ?_
    have := LinearMap.BilinForm.toMatrix_comp b b Q
      (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ χ))
      (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ χ))
    rwa [show Q.comp _ _ = Q from LinearMap.ext₂ (homologyAction_form hQ χ), e, eq_comm] at this
  have hconj : ∀ θ, Surface.realHomologyMatrix o b' θ =
      C * Surface.realHomologyMatrix o b θ * C⁻¹ := fun θ => by
    rw [eq_mul_inv_iff_mul_eq]
    refine Units.ext ?_
    change (LinearMap.toMatrix b' b' _).map (Int.castRingHom ℝ) *
        (b'.toMatrix b).map (Int.castRingHom ℝ) =
      (b'.toMatrix b).map (Int.castRingHom ℝ) * (LinearMap.toMatrix b b _).map (Int.castRingHom ℝ)
    rw [← Matrix.map_mul, ← Matrix.map_mul, linearMap_toMatrix_mul_basis_toMatrix,
      basis_toMatrix_mul_linearMap_toMatrix]
  let C' : Matrix.symplecticGroup (Fin g') ℝ := ⟨C, hC⟩
  let A : Surface.Mod o (∅ : Set S) → Matrix.symplecticGroup (Fin g') ℝ := fun χ => ⟨_, hA χ⟩
  have hv : ∀ χ, (Surface.realHomologyMatrix o b' (Surface.Mod.toHomeoMod o ∅ χ) :
      Matrix (Fin g' ⊕ Fin g') (Fin g' ⊕ Fin g') ℝ) =
      Subtype.val (C' * A χ * C'⁻¹) := fun χ => by
    have h : Surface.realHomologyMatrix o b' (Surface.Mod.toHomeoMod o ∅ χ) =
        Matrix.symplecticToGL (Fin g') (C' * A χ * C'⁻¹) := by
      rw [hconj, map_mul, map_mul, map_inv,
        show Matrix.symplecticToGL (Fin g') C' = C from Units.ext rfl,
        show Matrix.symplecticToGL (Fin g') (A χ) =
          Surface.realHomologyMatrix o b (Surface.Mod.toHomeoMod o ∅ χ) from Units.ext rfl]
    rw [h]
    rfl
  rw [Surface.HomeoMod.homologySignature, Surface.HomeoMod.homologySignature,
    dif_pos ⟨hv φ ▸ Subtype.prop _, hv ψ ▸ Subtype.prop _⟩, dif_pos ⟨hA φ, hA ψ⟩]
  refine Eq.trans ?_ (Matrix.MeyerSignatureSanity.meyerSignature_conj (A φ) (A ψ) C')
  congr 1 <;> exact Subtype.ext (hv _)

/-- **The choices in the cocycle are harmless**: it is the same for every intersection form and
symplectic basis. -/
theorem rationalCoreCocycle_choices
    {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (hQ' : Manifold.IsHomologyIntersectionForm o (k := 1) Q')
    (hb : Surface.IsSymplecticBasis o b) (hb' : Surface.IsSymplecticBasis o b') :
    FurtherTheory.rationalCoreCocycle o hQ' hb' k =
      FurtherTheory.rationalCoreCocycle o hQ hb k := by
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ'
  exact funext fun ⟨φ, ψ⟩ => by
    simp only [FurtherTheory.rationalCoreCocycle, meyerSignature_basis_eq hb hb' φ ψ]

/-- Where the first class acts trivially the signature is zero and the value is `-(k φ · k ψ)`. -/
theorem rationalCoreCocycle_of_trivial (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (hb : Surface.IsSymplecticBasis o b) (φ ψ : Surface.Mod o (∅ : Set S))
    (h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = 1) :
    FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ) =
      -Q.baseChange ℚ (exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ))
        (exteriorPower.tripleContraction (Q.baseChange ℚ) (k ψ)) := by
  rw [FurtherTheory.rationalCoreCocycle, contractionCocycle_of_trivial o Q k φ ψ h,
    show Surface.HomeoMod.homologySignature o b _ = 0 from
      Surface.MeyerCocycleSanity.meyerCocycle_eq_zero_of_homologyAction_eq_one o b h _]
  simp

/-- Where the second class acts trivially and has contraction zero the value is zero. -/
theorem rationalCoreCocycle_right_zero (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (hb : Surface.IsSymplecticBasis o b) (φ ψ : Surface.Mod o (∅ : Set S))
    (h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ ψ) = 1)
    (hk : exteriorPower.tripleContraction (Q.baseChange ℚ) (k ψ) = 0) :
    FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ) = 0 := by
  have e : Surface.realHomologyMatrix o b (Surface.Mod.toHomeoMod o ∅ ψ) = 1 :=
    Units.ext (by simp [Surface.realHomologyMatrix, h])
  have hs : Surface.HomeoMod.homologySignature o b
      (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) = 0 := by
    rw [Surface.HomeoMod.homologySignature]
    split
    · exact (congrArg (Matrix.meyerSignature _)
        (Subtype.ext (by simp [e]) : _ = (1 : Matrix.symplecticGroup (Fin g) ℝ))).trans
          (Matrix.MeyerSignatureSanity.meyerSignature_one_right _)
    · rfl
  rw [FurtherTheory.rationalCoreCocycle, hs, contractionCocycle, hk]
  simp

/-- **The link with the integral cocycle**: where an integral crossed homomorphism is the
contraction of `k`, it is that cocycle. -/
theorem rationalCoreCocycle_eq_coreCocycle
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : Surface.IsSymplecticBasis o b)
    (k₁ : groupCohomology.cocycles₁ (Rep.of ((Surface.HomeoMod.homologyAction o).comp
      (Surface.Mod.toHomeoMod o (∅ : Set S)))))
    (hk : ∀ φ, exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ) = (1 : ℚ) ⊗ₜ[ℤ] k₁ φ)
    (p : Surface.Mod o (∅ : Set S) × Surface.Mod o (∅ : Set S)) :
    FurtherTheory.rationalCoreCocycle o hQ hb k p = (Surface.coreCocycle o hQ hb k₁ p : ℚ) := by
  simp [FurtherTheory.rationalCoreCocycle, contractionCocycle, Surface.coreCocycle, hk]

/-- A primitive of the cocycle is zero at the trivial class. -/
theorem primitive_map_one (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (hb : Surface.IsSymplecticBasis o b) {D : Surface.Mod o (∅ : Set S) → ℚ}
    (hD : ∀ φ ψ, D φ + D ψ - D (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ)) :
    D 1 = 0 := by
  have e := hD 1 1
  rw [rationalCoreCocycle_of_trivial hQ hb 1 1 (by simp), groupCohomology.cocycles₁_map_one,
    mul_one] at e
  simpa using e

/-- **The contraction term beside the signature term**: changing `k = 0` to the displacement
`φ w - w` of a wedge changes a primitive by `-ω(u, φ u)`, `u` the contraction of `w`. -/
theorem primitive_displacement (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (hb : Surface.IsSymplecticBasis o b) {D₀ : Surface.Mod o (∅ : Set S) → ℚ}
    (h : ∀ φ ψ, D₀ φ + D₀ ψ - D₀ (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb 0 (φ, ψ))
    (w : ⋀[ℚ]^3 (ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))))
    (hk : ∀ φ, k φ = (rationalTripleModule o).ρ φ w - w) :
    ∃ D : Surface.Mod o (∅ : Set S) → ℚ,
      (∀ φ, D φ = D₀ φ - Q.baseChange ℚ (exteriorPower.tripleContraction (Q.baseChange ℚ) w)
        ((Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ
          (exteriorPower.tripleContraction (Q.baseChange ℚ) w))) ∧
      ∀ φ ψ, D φ + D ψ - D (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ) := by
  refine ⟨_, fun _ => rfl, fun φ ψ => ?_⟩
  set B := Q.baseChange ℚ
  set u := exteriorPower.tripleContraction B w with hu
  let A : Surface.Mod o (∅ : Set S) →* Module.End ℚ (ℚ ⊗[ℤ] (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :=
    { toFun := fun φ =>
        (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun φ ψ => by simp [Module.End.mul_eq_comp, LinearMap.baseChange_comp] }
  have hA : ∀ φ x y, B (A φ x) (A φ y) = B x y := fun φ x y =>
    baseChange_apply_apply (homologyAction_form hQ φ) x y
  have hswap : ∀ x y, B x y = -B y x := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', neg_add]
    | tmul a m =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => rw [map_add, hy, hy', map_add, LinearMap.add_apply, neg_add]
      | tmul a' m' =>
        simp only [B, LinearMap.BilinForm.baseChange_tmul, hQ.apply_comm m m']
        simp [mul_comm]
  have hC : ∀ φ, exteriorPower.tripleContraction B (k φ) = A φ u - u := fun φ => by
    rw [hk, map_sub]
    exact congrArg (· - u) (tripleContraction_map_apply (hA φ) w)
  have hcomp : ∀ α β x, A α (A β x) = A (α * β) x := fun α β x =>
    (LinearMap.congr_fun (A.map_mul α β) x).symm
  have hcancel : ∀ x, A φ (A φ⁻¹ x) = x := fun x =>
    (hcomp φ φ⁻¹ x).trans (LinearMap.congr_fun
      ((congrArg A (mul_inv_cancel φ)).trans A.map_one) x)
  have hinv : B (A φ⁻¹ u) (A ψ u) = B u (A (φ * ψ) u) := by
    rw [← hA φ (A φ⁻¹ u) (A ψ u), hcancel, hcomp]
  have hinv' : B (A φ⁻¹ u) u = B u (A φ u) := by
    rw [← hA φ (A φ⁻¹ u) u, hcancel]
  have h0 : B u u = 0 := by linarith [hswap u u]
  have e := h φ ψ
  rw [FurtherTheory.rationalCoreCocycle, show contractionCocycle o Q 0 (φ, ψ) = 0 by
    simp [contractionCocycle, show ∀ φ, (0 : groupCohomology.cocycles₁
      (rationalTripleModule o)) φ = 0 from fun _ => rfl]] at e
  show D₀ φ - B u (A φ u) + (D₀ ψ - B u (A ψ u)) - (D₀ (φ * ψ) - B u (A (φ * ψ) u)) =
    B (exteriorPower.tripleContraction B (k φ⁻¹)) (exteriorPower.tripleContraction B (k ψ)) + _
  rw [hC, hC]
  simp only [map_sub, LinearMap.sub_apply, hinv, hinv', h0]
  linear_combination e

end Core

section Choices

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
  {D D' : Surface.Mod o (∅ : Set S) → ℚ}

/-- **The choices in the core are harmless**: with the intersection form and any symplectic basis
the cores of an extension are the primitives of its cocycle. -/
theorem isMoritaCore_iff {g : ℕ} (hS : Surface.IsOfType S g 1 0)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : Surface.IsSymplecticBasis o b) :
    IsMoritaCore o x₀ hx₀ k D ↔ IsExtendedJohnsonHomomorphism o x₀ hx₀ k ∧
      ∀ φ ψ, D φ + D ψ - D (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ) := by
  refine ⟨?_, fun ⟨hk, h⟩ => ⟨hk, g, hS, Q, b, hQ, hb, h⟩⟩
  rintro ⟨hk, g', -, Q', b', hQ', hb', h⟩
  rw [rationalCoreCocycle_choices hQ hQ' hb hb'] at h
  exact ⟨hk, h⟩

/-- **Uniqueness**: where every homomorphism of the mapping classes to `ℚ` is zero, an extension has
at most one core. -/
theorem IsMoritaCore.unique (hG : ∀ f : Surface.Mod o (∅ : Set S) →* Multiplicative ℚ, f = 1)
    (h : IsMoritaCore o x₀ hx₀ k D) (h' : IsMoritaCore o x₀ hx₀ k D') : D = D' := by
  obtain ⟨-, g, hS, Q, b, hQ, hb, hD⟩ := h
  have hD' := ((isMoritaCore_iff hS hQ hb).1 h').2
  exact funext fun φ => sub_eq_zero.1 (congrArg Multiplicative.toAdd
    (DFunLike.congr_fun (hG (MonoidHom.mk' (fun φ => Multiplicative.ofAdd (D φ - D' φ))
      fun α β => Multiplicative.toAdd.injective (by
        simp only [toAdd_ofAdd, toAdd_mul]
        linarith [hD α β, hD' α β]))) φ))

end Choices

section Cocycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- **The cocycle identity** for the sum with the signature. -/
theorem rationalCoreCocycle_mem_cocycles₂
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : Surface.IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (rationalTripleModule o)) :
    FurtherTheory.rationalCoreCocycle o hQ hb k ∈
      groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) := by
  refine (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) _).2 fun φ ψ χ => ?_
  have hs := (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℤ (Surface.HomeoMod o (∅ : Set S)) ℤ) _).1
      (Surface.meyerCocycle_mem_cocycles₂ fun φ =>
        Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb φ)
      (Surface.Mod.toHomeoMod o ∅ φ) (Surface.Mod.toHomeoMod o ∅ ψ)
      (Surface.Mod.toHomeoMod o ∅ χ)
  have hc := (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) _).1
      (contractionCocycle_mem_cocycles₂_of_intersectionForm (k := k) hQ) φ ψ χ
  simp only [Representation.trivial_apply] at hs hc ⊢
  have hs' := congrArg (fun n : ℤ => (n : ℚ)) hs
  push_cast at hs'
  simp only [FurtherTheory.rationalCoreCocycle, map_mul]
  linarith

end Cocycle

section CoreExamples

open Manifold Manifold.FlatTorus Surface.FlatTorusExample

/-- **Values on the torus**: for `k = 0` the cocycle is `3` at two twists, and `torusCore`, minus
Rademacher's function corrected at the shears, `2` at the twist and `1` at its square, is a
primitive. -/
theorem rationalCoreCocycle_torus :
    ∀ (hQ : Manifold.IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) homologyForm)
      (hb : Surface.IsSymplecticBasis (FlatTorus.orientation 2) circleBasis),
    FurtherTheory.rationalCoreCocycle (FlatTorus.orientation 2) hQ hb 0
        (QuotientGroup.mk smoothShearMember, QuotientGroup.mk smoothShearMember) = 3 ∧
      ∀ φ ψ, TorusSignature.torusCore φ + TorusSignature.torusCore ψ -
        TorusSignature.torusCore (φ * ψ) =
          FurtherTheory.rationalCoreCocycle (FlatTorus.orientation 2) hQ hb 0 (φ, ψ) := by
  intro hQ hb
  have h : ∀ φ ψ, TorusSignature.torusCore φ + TorusSignature.torusCore ψ -
      TorusSignature.torusCore (φ * ψ) =
        FurtherTheory.rationalCoreCocycle (FlatTorus.orientation 2) hQ hb 0 (φ, ψ) := fun φ ψ => by
    rw [FurtherTheory.rationalCoreCocycle,
      show contractionCocycle (FlatTorus.orientation 2) homologyForm 0 (φ, ψ) = 0 by
      simp [contractionCocycle, show ∀ φ, (0 : groupCohomology.cocycles₁
        (rationalTripleModule (FlatTorus.orientation 2))) φ = 0 from fun _ => rfl], zero_add]
    exact TorusSignature.torusCore_coboundary φ ψ
  refine ⟨?_, h⟩
  rw [← h, TorusSignature.torusCore_shear, TorusSignature.torusCore_shear_sq]
  norm_num

end CoreExamples

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {x₀ : S} {hx₀ : x₀ ∈ I.boundary S}

/-- The wedge of one class `1` of `ℤ` goes to the wedge of `1 ⊗ 1`. -/
theorem toRationalExterior_one :
    toRationalExterior 1 ℤ (exteriorPower.ιMulti ℤ 1 fun _ => (1 : ℤ)) =
      exteriorPower.ιMulti ℚ 1 fun _ => (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) :=
  toRationalExterior_ιMulti 1 _

/-- On integral wedges the rational contraction is the integral one. -/
theorem tripleContraction_toRationalExterior {M : Type*} [AddCommGroup M] [Module ℤ M]
    (Q : LinearMap.BilinForm ℤ M) (x : ⋀[ℤ]^3 M) :
    exteriorPower.tripleContraction (Q.baseChange ℚ) (toRationalExterior 3 M x) =
      (1 : ℚ) ⊗ₜ[ℤ] exteriorPower.tripleContraction Q x := by
  refine LinearMap.congr_fun
    (f := (exteriorPower.tripleContraction (Q.baseChange ℚ)).restrictScalars ℤ ∘ₗ
      toRationalExterior 3 M)
    (g := TensorProduct.mk ℤ ℚ M 1 ∘ₗ exteriorPower.tripleContraction Q)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) x
  change exteriorPower.tripleContraction (Q.baseChange ℚ)
      (toRationalExterior 3 M (exteriorPower.ιMulti ℤ 3 v)) =
    (1 : ℚ) ⊗ₜ[ℤ] exteriorPower.tripleContraction Q (exteriorPower.ιMulti ℤ 3 v)
  simp [toRationalExterior_ιMulti, exteriorPower.tripleContraction_apply_ιMulti,
    TensorProduct.tmul_add]
  simp only [← Int.cast_sub, Int.cast_smul_eq_zsmul]
  have h : ∀ (a : ℤ) m, a • ((1 : ℚ) ⊗ₜ[ℤ] m) = TensorProduct.mk ℤ ℚ M 1 (a • m) := fun a m =>
    (map_zsmul (TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom a m).symm
  simp only [h, TensorProduct.mk_apply, ← int_smul_eq_zsmul ‹Module ℤ M›]
  rfl

/-- **On the Torelli group the cocycle of an extension** is minus the intersection number of the
integral contractions of `τ₁`. -/
theorem contractionCocycle_torelli {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (h : IsExtendedJohnsonHomomorphism o x₀ hx₀ k)
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :
    ∃ τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ ∧ ∀ φ ψ : Surface.torelliGroup o,
      contractionCocycle o Q k ((φ : Surface.Mod o (∅ : Set S)), (ψ : Surface.Mod o (∅ : Set S))) =
        -(Q (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ)))
          (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ ψ))) : ℚ) := by
  obtain ⟨τ, hτ, hk⟩ := h
  refine ⟨τ, hτ, fun φ ψ => ?_⟩
  rw [contractionCocycle_of_trivial o Q k _ _
      ((Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o _).1 φ.2),
    hk, hk, tripleContraction_toRationalExterior, tripleContraction_toRationalExterior]
  simp

/-- **Adding a coboundary** keeps an extension an extension. -/
theorem IsExtendedJohnsonHomomorphism.add_coboundary
    {k k' : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (h : IsExtendedJohnsonHomomorphism o x₀ hx₀ k)
    (w : ⋀[ℚ]^3 (ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))))
    (h' : ∀ φ, k' φ = k φ + ((rationalTripleModule o).ρ φ w - w)) :
    IsExtendedJohnsonHomomorphism o x₀ hx₀ k' := by
  obtain ⟨τ, hτ, hk⟩ := h
  refine ⟨τ, hτ, fun φ => ?_⟩
  rw [h', hk, rationalTripleModule_eq_one o _
    ((Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o _).1 φ.2)]
  simp

omit [FiniteDimensional ℝ E] in
/-- **There is at most one Johnson homomorphism** on a surface with one boundary circle and a
symplectic basis, so the choice of `τ` in the definition is none. -/
theorem isJohnsonHomomorphism_unique {g : ℕ} (hS : Surface.IsOfType S g 1 0)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : Surface.IsSymplecticBasis o b)
    {τ τ' : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (hτ' : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ') : τ = τ' := by
  obtain ⟨Q, hQ, h⟩ := hτ
  obtain ⟨Q', hQ', h'⟩ := hτ'
  obtain ⟨Q'', hQ'', hb⟩ := hb
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ'
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ''
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  exact congrArg Multiplicative.ofAdd (MoritaCore.johnsonValue_eq hS x₀ b hb (h φ f hf) (h' φ f hf))

/-- The integral wedges are faithfully read in the rational ones. -/
theorem toRationalExterior_injective {g : ℕ} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ M) : Function.Injective (toRationalExterior 3 M) := by
  let : LinearOrder (Fin g ⊕ Fin g) :=
    LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  have hb : ∀ s, toRationalExterior 3 M (b.exteriorPower 3 s) =
      (b.baseChange ℚ).exteriorPower 3 s := fun s => by
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, toRationalExterior_ιMulti]
    simp [Function.comp_def]
  rw [← (b.exteriorPower 3).sum_repr t, map_sum] at ht
  have e : ∀ s, ((((b.exteriorPower 3).repr t s : ℤ)) : ℚ) • (b.baseChange ℚ).exteriorPower 3 s =
      toRationalExterior 3 M ((b.exteriorPower 3).repr t s • b.exteriorPower 3 s) := fun s => by
    rw [← hb s]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).trans
      (LinearMap.map_smul (toRationalExterior 3 M) _ _).symm
  have ht' : ∑ s, ((((b.exteriorPower 3).repr t s : ℤ)) : ℚ) •
      (b.baseChange ℚ).exteriorPower 3 s = 0 :=
    (Finset.sum_congr rfl fun s _ => e s).trans ht
  refine (b.exteriorPower 3).repr.map_eq_zero_iff.1 (Finsupp.ext fun s => ?_)
  exact Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1
    ((b.baseChange ℚ).exteriorPower 3).linearIndependent _ ht' s)

section OneBoundary

variable {g : ℕ} (hS : Surface.IsOfType S g 1 0)
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  (hb : Surface.IsSymplecticBasis o b)
  {k k' : groupCohomology.cocycles₁ (rationalTripleModule o)}
  (h : IsExtendedJohnsonHomomorphism o x₀ hx₀ k)
  {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
  (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)

include hS hb h in
/-- Two extensions agree on the Torelli group of a surface with one boundary circle. -/
theorem IsExtendedJohnsonHomomorphism.eq_on_torelli
    (h' : IsExtendedJohnsonHomomorphism o x₀ hx₀ k') (φ : Surface.torelliGroup o) :
    k (φ : Surface.Mod o (∅ : Set S)) = k' (φ : Surface.Mod o (∅ : Set S)) := by
  obtain ⟨τ, hτ, hk⟩ := h
  obtain ⟨τ', hτ', hk'⟩ := h'
  rw [hk, hk', isJohnsonHomomorphism_unique hS hb hτ hτ']

include hS hb h hτ in
/-- **The values of an extension**: it is the Johnson homomorphism on the Torelli group, so where
`τ₁ φ` is not zero it is neither zero, nor the negative, nor another multiple of the value. -/
theorem IsExtendedJohnsonHomomorphism.eq_johnson (φ : Surface.torelliGroup o) :
    k (φ : Surface.Mod o (∅ : Set S)) = toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)) ∧
      (τ φ ≠ 1 → k (φ : Surface.Mod o (∅ : Set S)) ≠ 0 ∧ ∀ c : ℚ,
        k (φ : Surface.Mod o (∅ : Set S)) =
          c • toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)) → c = 1) := by
  obtain ⟨τ', hτ', hk⟩ := h
  obtain rfl := isJohnsonHomomorphism_unique hS hb hτ hτ'
  refine ⟨hk φ, fun hne => ?_⟩
  have h0 : toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)) ≠ 0 := fun e =>
    hne (Multiplicative.toAdd.injective
      ((toRationalExterior_injective b) (e.trans (map_zero _).symm)))
  refine ⟨fun e => h0 ((hk φ).symm.trans e), fun c hc => ?_⟩
  by_contra hne'
  refine h0 ((smul_eq_zero.1 (?_ : (c - 1) •
    toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)) = 0)).resolve_left (sub_ne_zero.2 hne'))
  refine (sub_smul c 1 (toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)))).trans ?_
  refine sub_eq_zero.2 (Eq.trans hc.symm ?_)
  exact (hk φ).trans (one_smul ℚ _).symm

include hS hb hτ in
/-- **Zero is no extension** where `τ₁` is not trivial. -/
theorem not_isExtendedJohnsonHomomorphism_zero {φ : Surface.torelliGroup o} (hne : τ φ ≠ 1) :
    ¬ IsExtendedJohnsonHomomorphism o x₀ hx₀
      (0 : groupCohomology.cocycles₁ (rationalTripleModule o)) :=
  fun h => ((IsExtendedJohnsonHomomorphism.eq_johnson hS hb h hτ φ).2 hne).1 rfl

end OneBoundary

/-- The interval has no extended Johnson homomorphism. -/
theorem not_isExtendedJohnsonHomomorphism_icc (x₀ : Set.Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) (k) :
    ¬ IsExtendedJohnsonHomomorphism (Manifold.Orientation.icc 0 1) x₀ hx₀ k :=
  fun ⟨τ, hτ, _⟩ => Surface.JohnsonHomomorphismSanity.not_isJohnsonHomomorphism_icc x₀ hx₀ τ hτ

/-- **A surface without extension**: the twist along a circle of the pair of pants is in the
Torelli group and moves a loop by a commutator, while `Λ³H = 0`.  So there is no Johnson
homomorphism to extend, and not even zero is an extension. -/
theorem not_isExtendedJohnsonHomomorphism_pants :
    Surface.IsOfType PantsTwist.pants 0 3 0 ∧
      ∀ k : groupCohomology.cocycles₁ (rationalTripleModule PantsTwist.orientation),
        ¬ IsExtendedJohnsonHomomorphism PantsTwist.orientation PantsTwist.base
          PantsTwist.base_mem k :=
  ⟨PantsTwist.isOfType_pants, fun _ ⟨τ, hτ, _⟩ => PantsTwist.not_isJohnsonHomomorphism τ hτ⟩

/-- On the annulus zero extends the Johnson homomorphism. -/
theorem isExtendedJohnsonHomomorphism_annulus (x₀ : Manifold.Annulus.cyl.carrier)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary Manifold.Annulus.cyl.carrier) :
    IsExtendedJohnsonHomomorphism Manifold.Annulus.cyl.orientation x₀ hx₀ 0 :=
  ⟨1, Surface.JohnsonHomomorphismSanity.annulus.2.2 x₀ hx₀, fun _ => by
    simp only [MonoidHom.one_apply, toAdd_one, map_zero]
    rfl⟩

/-- **Equivariance**: where `τ₁` has an extension, its value at a conjugate is the image of its
value, both read rationally. -/
theorem IsExtendedJohnsonHomomorphism.equivariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {o : Manifold.Orientation I S} {x₀ : S} {hx₀ : x₀ ∈ I.boundary S}
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (h : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) :
    ∃ τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ ∧
      ∀ (ψ : Surface.Mod o (∅ : Set S)) (φ χ : Surface.torelliGroup o),
        (χ : Surface.Mod o (∅ : Set S)) = ψ * φ * ψ⁻¹ →
          toRationalExterior 3 _ (Multiplicative.toAdd (τ χ)) =
            (rationalTripleModule o).ρ ψ
              (toRationalExterior 3 _ (Multiplicative.toAdd (τ φ))) := by
  obtain ⟨τ, hτ, hk⟩ := h
  refine ⟨τ, hτ, fun ψ φ χ hχ => ?_⟩
  have hc := (groupCohomology.mem_cocycles₁_iff k.1).1 k.2
  have h1 : (rationalTripleModule o).ρ (φ : Surface.Mod o (∅ : Set S)) = 1 :=
    rationalTripleModule_eq_one o _
      ((Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o _).1 φ.2)
  have h0 : (rationalTripleModule o).ρ ψ (k ψ⁻¹) + k ψ = 0 :=
    (hc ψ ψ⁻¹).symm.trans (by
      rw [mul_inv_cancel]
      exact groupCohomology.cocycles₁_map_one k)
  rw [← hk χ, ← hk φ, hχ]
  refine (hc (ψ * φ) ψ⁻¹).trans ?_
  rw [show k.1 (ψ * φ) = _ from hc ψ φ, map_mul, h1, mul_one]
  exact (add_left_comm _ _ _).trans ((congrArg _ h0).trans (add_zero _))

/-- **On a one-holed torus** zero extends the Johnson homomorphism: the surface has one boundary
circle and genus one, and `Λ³H = 0`. -/
theorem isExtendedJohnsonHomomorphism_holedTorus :
    Surface.IsOfType HoledFlatTorus.holed 1 1 0 ∧
      IsExtendedJohnsonHomomorphism HoledFlatTorus.orientation (HoledFlatTorus.rimLoop 1)
        HoledFlatTorus.base_mem 0 := by
  have hS := HoledFlatTorus.isOfType_holed
  have := hS.pathConnectedSpace
  obtain ⟨τ, hτ, -⟩ := Surface.existsUnique_isJohnsonHomomorphism_of_isOfType
    (o := HoledFlatTorus.orientation) hS HoledFlatTorus.base_mem
  obtain ⟨b, -⟩ := hS.exists_isSymplecticBasis HoledFlatTorus.orientation HoledFlatTorus.base_mem
  refine ⟨hS, τ, hτ, fun φ => ?_⟩
  simp only [(FurtherTheory.HoledTorus.subsingleton_tripleWedge b).elim
    (Multiplicative.toAdd (τ φ)) 0, map_zero]
  rfl

/-- **A value**: for the Johnson value `n (a₁ ∧ a₂ ∧ a₃)` of the powers of the example automorphism
the restriction is `n (a₁ ∧ a₂ ∧ a₃)` read rationally, and no other rational multiple, so neither
the negative nor the double. -/
theorem restrictsTo_value :
    let v : Fin 3 → ℚ ⊗[ℤ] (Fin 6 → ℤ) := fun i =>
      (1 : ℚ) ⊗ₜ[ℤ] ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] i
    let τ := fun n : (⊤ : Subgroup (Multiplicative ℤ)) =>
      Multiplicative.toAdd (n : Multiplicative ℤ) • JohnsonExample.wedge
    RestrictsTo ⊤ (fun n : Multiplicative ℤ =>
        ((Multiplicative.toAdd n : ℤ) : ℚ) • exteriorPower.ιMulti ℚ 3 v) τ ∧
      ∀ c : ℚ, RestrictsTo ⊤ (fun n : Multiplicative ℤ =>
        (c * (Multiplicative.toAdd n : ℤ)) • exteriorPower.ιMulti ℚ 3 v) τ → c = 1 := by
  intro v τ
  have hw : ∀ n : ℤ, toRationalExterior 3 _ (n • JohnsonExample.wedge) =
      (n : ℚ) • exteriorPower.ιMulti ℚ 3 v := fun n => by
    rw [map_zsmul, JohnsonExample.wedge, toRationalExterior_ιMulti]
    exact (Int.cast_smul_eq_zsmul ℚ n _).symm
  refine ⟨fun n => (hw _).symm, fun c h => ?_⟩
  have e := (h ⟨Multiplicative.ofAdd (1 : ℤ), trivial⟩).trans (hw _)
  let Q : LinearMap.BilinForm ℤ (Fin 6 → ℤ) := LinearMap.mk₂ ℤ (fun a b => a 0 * b 1)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => mul_assoc _ _ _) (fun _ _ _ => mul_add _ _ _)
    (fun _ _ _ => mul_left_comm _ _ _)
  have e' := congrArg (fun u => TensorProduct.rid ℤ ℚ ((LinearMap.proj 2).baseChange ℚ
    (exteriorPower.tripleContraction (Q.baseChange ℚ) u))) e
  simpa [exteriorPower.tripleContraction, exteriorPower.tripleContractionMap, v, Q,
    TensorProduct.smul_tmul'] using e'


/-- **An extension reads the values rationally, with the factor one**: it restricts to a Johnson
homomorphism, and on the powers of the example automorphism, whose values are `n (a₁ ∧ a₂ ∧ a₃)`,
restricting to them allows the factor `1` and no other. -/
theorem extension_factor_one :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
      (o : Manifold.Orientation I S) (x₀ : S) (hx₀ : x₀ ∈ I.boundary S)
      (k : groupCohomology.cocycles₁ (rationalTripleModule o)),
      IsExtendedJohnsonHomomorphism o x₀ hx₀ k →
        ∃ τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ ∧
          ∀ (φ : Surface.torelliGroup o) (n : ℤ) v,
            Multiplicative.toAdd (τ φ) = n • exteriorPower.ιMulti ℤ 3 v →
              k (φ : Surface.Mod o (∅ : Set S)) =
                (n : ℚ) • exteriorPower.ιMulti ℚ 3 fun i => (1 : ℚ) ⊗ₜ[ℤ] v i) ∧
    ∀ c : ℚ, RestrictsTo (⊤ : Subgroup (Multiplicative ℤ))
        (fun n => (c * (Multiplicative.toAdd n : ℤ)) • exteriorPower.ιMulti ℚ 3 fun i =>
          (1 : ℚ) ⊗ₜ[ℤ] ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] i)
        (fun n => Multiplicative.toAdd (n : Multiplicative ℤ) • JohnsonExample.wedge) ↔ c = 1 := by
  refine ⟨fun o x₀ hx₀ k ⟨τ, hτ, hk⟩ => ⟨τ, hτ, fun φ n v hv => ?_⟩,
    fun c => ⟨fun h => restrictsTo_value.2 c h, ?_⟩⟩
  · rw [hk φ]
    beta_reduce
    rw [hv, map_zsmul, toRationalExterior_ιMulti]
    exact (Int.cast_smul_eq_zsmul ℚ n _).symm
  rintro rfl
  simpa only [one_mul] using restrictsTo_value.1

end Extension

section CoreValues

section Bordered

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
  {D : Surface.Mod o (∅ : Set S) → ℚ}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- **The values of a core at commutators**: at `φψφ⁻¹ψ⁻¹`, `φ` and `ψ` in the Torelli group, it is
twice the intersection number of the contractions of `τ₁ φ` and `τ₁ ψ`. -/
theorem IsMoritaCore.apply_commutator (h : IsMoritaCore o x₀ hx₀ k D)
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) :
    ∃ τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ ∧ ∀ φ ψ : Surface.torelliGroup o,
      D ⁅(φ : Surface.Mod o (∅ : Set S)), (ψ : Surface.Mod o (∅ : Set S))⁆ =
        2 * (Q (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ)))
          (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ ψ))) : ℚ) := by
  obtain ⟨⟨τ, hτ, hk⟩, g, -, Q', b, hQ', hb, hD⟩ := h
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ'
  refine ⟨τ, hτ, fun φ ψ => ?_⟩
  set C := fun φ : Surface.torelliGroup o =>
    exteriorPower.tripleContraction (Q.baseChange ℚ) (k (φ : Surface.Mod o (∅ : Set S)))
  have hC : ∀ φ : Surface.torelliGroup o, C φ =
      (1 : ℚ) ⊗ₜ[ℤ] exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ)) := fun φ => by
    simp only [C, hk φ]
    exact tripleContraction_toRationalExterior Q _
  have hadd : ∀ φ ψ, C (φ * ψ) = C φ + C ψ := fun φ ψ => by
    rw [hC, hC, hC, map_mul, toAdd_mul, map_add, TensorProduct.tmul_add]
  have hDD : ∀ φ ψ : Surface.torelliGroup o,
      D (φ : Surface.Mod o (∅ : Set S)) + D (ψ : Surface.Mod o (∅ : Set S)) -
        D ((φ * ψ : Surface.torelliGroup o) : Surface.Mod o (∅ : Set S)) =
          -Q.baseChange ℚ (C φ) (C ψ) := fun φ ψ => by
    rw [Subgroup.coe_mul, hD, rationalCoreCocycle_of_trivial hQ hb _ _
      ((Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o _).1 φ.2)]
  have hswap : Q.baseChange ℚ (C ψ) (C φ) = -Q.baseChange ℚ (C φ) (C ψ) := by
    rw [hC, hC]
    simp only [LinearMap.BilinForm.baseChange_tmul]
    rw [hQ.apply_comm (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ ψ)))]
    simp
  set c : Surface.torelliGroup o := ⁅φ, ψ⁆ with hc
  have e : c * (ψ * φ) = φ * ψ := by rw [hc, commutatorElement_def]; group
  have hC0 : C c = 0 := by
    have h1 := hadd c (ψ * φ)
    rw [e, hadd φ ψ, hadd ψ φ, add_comm (C ψ)] at h1
    exact add_eq_right.1 h1.symm
  have h1 := hDD c (ψ * φ)
  rw [e, hC0, map_zero, LinearMap.zero_apply, neg_zero] at h1
  have h2 := hDD φ ψ
  have h3 := hDD ψ φ
  have h4 : D (c : Surface.Mod o (∅ : Set S)) = 2 * Q.baseChange ℚ (C φ) (C ψ) := by linarith
  rw [hC, hC, LinearMap.BilinForm.baseChange_tmul] at h4
  refine Eq.trans ?_ (h4.trans (by simp))
  rfl

/-- **On the Johnson kernel a core is additive**, also with a factor outside the kernel, on either
side. -/
theorem IsMoritaCore.apply_mul [T2Space S] (h : IsMoritaCore o x₀ hx₀ k D)
    {φ : Surface.Mod o (∅ : Set S)} (hφ : φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2)
    (ψ : Surface.Mod o (∅ : Set S)) : D (φ * ψ) = D φ + D ψ ∧ D (ψ * φ) = D ψ + D φ := by
  obtain ⟨⟨τ, ⟨Q₂, hQ₂, hval⟩, hk⟩, g, hS, Q, b, hQ, hb, hD⟩ := h
  have := hS.pathConnectedSpace
  obtain ⟨b₀, hb₀⟩ := hS.exists_isSymplecticBasis o hx₀
  obtain ⟨Q₁, hQ₁, hb₀⟩ := hb₀
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ₁
  obtain rfl := Manifold.HomologyIntersectionFormTest.unique hQ hQ₂
  have hT : φ ∈ Surface.torelliGroup o := Surface.johnsonFiltration_one o hx₀ ▸
    Surface.johnsonFiltration_antitone o hx₀ one_le_two hφ
  have hC : exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ) = 0 := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    have h0 : Multiplicative.toAdd (τ ⟨_, hT⟩) = 0 := by
      refine MoritaCore.johnsonValue_eq hS x₀ b₀ hb₀ (hval ⟨_, hT⟩ f rfl)
        (Surface.isJohnsonValue_zero_of_displacement_mem fun x =>
          (Surface.mem_lowerCentralSeries_op 2 _).2 ?_)
      have hm := inv_mem ((Surface.mk_mem_johnsonFiltration_iff o hx₀ 2 f).1 hφ x.unop)
      rw [mul_inv_rev, inv_inv] at hm
      simpa using hm
    rw [hk ⟨_, hT⟩]
    beta_reduce
    rw [h0, map_zero, map_zero]
  have hA := (Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o _).1 hT
  have h1 := hD φ ψ
  have h2 := hD ψ φ
  rw [rationalCoreCocycle_of_trivial hQ hb _ _ hA, hC, map_zero, LinearMap.zero_apply,
    neg_zero] at h1
  rw [rationalCoreCocycle_right_zero hQ hb _ _ hA hC] at h2
  exact ⟨by linarith, by linarith⟩

/-- **A core is invariant under conjugation** on the Johnson kernel, by every mapping class. -/
theorem IsMoritaCore.apply_conj [T2Space S] (h : IsMoritaCore o x₀ hx₀ k D)
    {φ : Surface.Mod o (∅ : Set S)} (hφ : φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2)
    (ψ : Surface.Mod o (∅ : Set S)) (hψ : ψ * φ * ψ⁻¹ ∈ Surface.johnsonFiltration o x₀ hx₀ 2) :
    D (ψ * φ * ψ⁻¹) = D φ := by
  have h1 := (IsMoritaCore.apply_mul h hψ ψ).1
  rw [inv_mul_cancel_right, (IsMoritaCore.apply_mul h hφ ψ).2] at h1
  linarith

/-- **A core vanishes on the third term** of the lower central series of the Torelli group. -/
theorem IsMoritaCore.apply_eq_zero [T2Space S] (h : IsMoritaCore o x₀ hx₀ k D)
    {χ : Surface.Mod o (∅ : Set S)} (hχ : χ ∈ (Surface.torelliGroup o).lowerCentralSeries 2) :
    D χ = 0 := by
  obtain ⟨-, _, hS, Q, _, hQ, -⟩ := id h
  have := hS.pathConnectedSpace
  obtain ⟨τ, -, hτ⟩ := IsMoritaCore.apply_commutator h hQ
  have hK := Surface.lowerCentralSeries_torelliGroup_le o hx₀ 1
  let d : Surface.johnsonFiltration o x₀ hx₀ 2 →* Multiplicative ℚ :=
    MonoidHom.mk' (fun φ => Multiplicative.ofAdd (D φ)) fun φ ψ =>
      congrArg Multiplicative.ofAdd (IsMoritaCore.apply_mul h φ.2 ψ).1
  have hle : (Surface.torelliGroup o).lowerCentralSeries 2 ≤ d.ker.map (Subgroup.subtype _) := by
    rw [Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    have ha' : a ∈ Surface.torelliGroup o := Subgroup.lowerCentralSeries_le_self _ 1 ha
    have h0 : τ ⟨a, ha'⟩ = 1 := by
      have : (Surface.torelliGroup o).lowerCentralSeries 1 ≤
          τ.ker.map (Surface.torelliGroup o).subtype := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        refine Subgroup.commutator_le.2 fun u hu v hv =>
          ⟨⁅(⟨u, hu⟩ : Surface.torelliGroup o), ⟨v, hv⟩⁆, ?_, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
        exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)
      obtain ⟨u, hu, e⟩ := this ha
      exact (congrArg τ (Subtype.ext e.symm)).trans hu
    have hm : ⁅a, b⁆ ∈ Surface.johnsonFiltration o x₀ hx₀ 2 := hK (by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_mem_commutator ha' hb)
    refine ⟨⟨_, hm⟩, MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_), rfl⟩
    refine (hτ ⟨a, ha'⟩ ⟨b, hb⟩).trans ?_
    rw [h0]
    simp
  obtain ⟨θ, hθ, rfl⟩ := hle hχ
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hθ)

end Bordered

open Surface.JohnsonHomomorphismSanity in
/-- **A value in every genus**: some surface of genus `g` has an element of the Johnson kernel, a
commutator of two point pushes, at which every core is `8 (g - 1) ^ 2`; so in genus two and more
the zero function is no core. -/
theorem exists_core_value (g : ℕ) (hg : 1 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S),
      Surface.IsOfType S g 1 0 ∧
        (∃ χ ∈ Surface.johnsonFiltration o x₀ hx₀ 2, ∀ k D, IsMoritaCore o x₀ hx₀ k D →
          D χ = 8 * ((g : ℚ) - 1) ^ 2) ∧
        (2 ≤ g → ∀ k, ¬ IsMoritaCore o x₀ hx₀ k 0) := by
  obtain ⟨S, _, _, _, _, o, γ, hγ, c, Q, τ, hS, -, hQ, hQc, hτ, hpush, -⟩ := exists_pushes g hg
  have := hS.pathConnectedSpace
  obtain ⟨l₁, hl₁⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (γ 1)
    (c (.inl ⟨0, hg⟩))
  obtain ⟨l₂, hl₂⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (γ 1)
    (c (.inr ⟨0, hg⟩))
  obtain ⟨φ, -, -, -, hφ⟩ := hpush l₁.toMul
  obtain ⟨ψ, -, -, -, hψ⟩ := hpush l₂.toMul
  have hq : ∀ i j, Q (c i) (c j) = -Matrix.J (Fin g) ℤ i j := fun i j => by
    rw [hQc, one_mul]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Surface.symplecticSum, Matrix.J, Pi.single_apply, Matrix.one_apply] <;>
      split_ifs <;> simp_all
  have halt : Q.IsAlt := fun x => by
    have := hQ.apply_comm x x
    simp at this
    linarith
  have hsum : ∀ x, ∑ i, (Q x (c (.inr i)) • c (.inl i) - Q x (c (.inl i)) • c (.inr i)) = x := by
    intro x
    have hl : ∀ i, Q.flip (c (.inr i)) = c.coord (.inl i) := fun i => c.ext fun j => by
      rcases j with j | j <;>
        simp [hq, Matrix.J, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    have hr : ∀ i, Q.flip (c (.inl i)) = -c.coord (.inr i) := fun i => c.ext fun j => by
      rcases j with j | j <;>
        simp [hq, Matrix.J, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    conv_rhs => rw [← c.sum_repr x]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Q x (c (.inr i)) = Q.flip (c (.inr i)) x from rfl,
      show Q x (c (.inl i)) = Q.flip (c (.inl i)) x from rfl, hl, hr,
      LinearMap.neg_apply]
    simp
    exact congrArg₂ (· + ·) (int_smul_eq_zsmul _ _ _).symm (int_smul_eq_zsmul _ _ _).symm
  have hC : ∀ u, exteriorPower.tripleContraction Q
      (∑ i, exteriorPower.ιMulti ℤ 3 ![c (.inl i), c (.inr i), u]) = (2 * ((g : ℤ) - 1)) • u :=
    fun u => by
      rw [map_sum, exteriorPower.sum_tripleContraction_symplectic halt
        (fun i => c (.inl i)) (fun i => c (.inr i))
        (fun i => by rw [hq]; simp [Matrix.J])
        (fun x => Eq.trans (Finset.sum_congr rfl fun i _ =>
          congrArg₂ (· - ·) (int_smul_eq_zsmul _ _ _) (int_smul_eq_zsmul _ _ _)) (hsum x)) u,
        Fintype.card_fin]
      exact int_smul_eq_zsmul _ _ _
  have hw : ∀ (θ : Surface.torelliGroup o) u,
      ((Multiplicative.toAdd (τ θ) : ⋀[ℤ]^3 (firstHomology S)) : ExteriorAlgebra ℤ _) =
        ExteriorAlgebra.ι ℤ u * canonicalElement c →
      exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ θ)) =
        (2 * ((g : ℤ) - 1)) • u := fun θ u hu => by
    rw [← hC u]
    refine congrArg _ (Subtype.ext ?_)
    rw [hu]
    simp only [canonicalElement, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have h1 := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℤ) u (c (.inl i)))
    have h2 := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℤ) u (c (.inr i)))
    rw [← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg]
  have hχ : ⁅(φ : Surface.Mod o (∅ : Set S)), (ψ : Surface.Mod o (∅ : Set S))⁆ ∈
      Surface.johnsonFiltration o (γ 1) hγ 2 :=
    Surface.lowerCentralSeries_torelliGroup_le o hγ 1 (by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_mem_commutator φ.2 ψ.2)
  have hval : ∀ k D, IsMoritaCore o (γ 1) hγ k D →
      D ⁅(φ : Surface.Mod o (∅ : Set S)), (ψ : Surface.Mod o (∅ : Set S))⁆ =
        8 * ((g : ℚ) - 1) ^ 2 := fun k D hD => by
    obtain ⟨τ', hτ', hD⟩ := IsMoritaCore.apply_commutator hD hQ
    obtain rfl := (Surface.existsUnique_isJohnsonHomomorphism_of_isOfType (o := o) hS hγ).unique
      hτ hτ'
    rw [hD φ ψ, hw φ _ (hl₁ ▸ hφ), hw ψ _ (hl₂ ▸ hψ)]
    simp [hq, Matrix.J]
    ring
  refine ⟨S, _, inferInstance, _, inferInstance, o, γ 1, hγ, hS, ⟨_, hχ, hval⟩, fun h2 k h => ?_⟩
  have e := hval k 0 h
  have h3 : (2 : ℚ) ≤ g := by exact_mod_cast h2
  rw [Pi.zero_apply] at e
  nlinarith

/-- **An example**: on a one-holed torus `k = 0` has a core, a primitive of three times the
signature, and it is zero where the action on the homology is trivial. -/
theorem exists_isMoritaCore_holedTorus :
    Surface.IsOfType HoledFlatTorus.holed 1 1 0 ∧
      ∃ D, IsMoritaCore HoledFlatTorus.orientation (HoledFlatTorus.rimLoop 1)
        HoledFlatTorus.base_mem 0 D ∧
          ∀ φ ∈ Surface.torelliGroup HoledFlatTorus.orientation, D φ = 0 := by
  obtain ⟨hS, hk⟩ := isExtendedJohnsonHomomorphism_holedTorus
  have := hS.pathConnectedSpace
  obtain ⟨b, hb⟩ := hS.exists_isSymplecticBasis HoledFlatTorus.orientation HoledFlatTorus.base_mem
  obtain ⟨Q, hQ, hb'⟩ := hb
  have hb : Surface.IsSymplecticBasis HoledFlatTorus.orientation b := ⟨Q, hQ, hb'⟩
  obtain ⟨D, hD, hD0⟩ := FurtherTheory.exists_genusOne_signaturePrimitive hb
  refine ⟨hS, D, ⟨hk, 1, hS, Q, b, hQ, hb, fun φ ψ => ?_⟩, fun φ hφ => hD0 _
    ((Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one _ _).1 hφ)⟩
  rw [hD, FurtherTheory.rationalCoreCocycle, contractionCocycle]
  simp [show ∀ φ, (0 : groupCohomology.cocycles₁
    (rationalTripleModule HoledFlatTorus.orientation)) φ = 0 from fun _ => rfl]

/-- **A signed value**: on the one-holed torus some mapping class acts on the homology by `a ↦ b`,
`b ↦ -a`, and every core has `2 D(φ) - D(φ²) = -6` there, three times Meyer's signature of two
quarter turns.  So neither zero nor the negative of a core is a core. -/
theorem exists_core_quarterTurn :
    ∃ (b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HoledFlatTorus.holed)))
      (φ : Surface.Mod HoledFlatTorus.orientation (∅ : Set HoledFlatTorus.holed)),
      Surface.IsSymplecticBasis HoledFlatTorus.orientation b ∧
        Surface.HomeoMod.homologyAction _ (Surface.Mod.toHomeoMod _ ∅ φ) (b (.inl 0)) =
          b (.inr 0) ∧
        Surface.HomeoMod.homologyAction _ (Surface.Mod.toHomeoMod _ ∅ φ) (b (.inr 0)) =
          -b (.inl 0) ∧
        ∀ k D, IsMoritaCore HoledFlatTorus.orientation (HoledFlatTorus.rimLoop 1)
          HoledFlatTorus.base_mem k D → 2 * D φ - D (φ * φ) = -6 := by
  obtain ⟨b, φ, hb, h1, h2⟩ := FurtherTheory.HoledTorus.exists_quarterTurn
  obtain ⟨Q, hQ, -⟩ := id hb
  refine ⟨b, φ, hb, h1, h2, fun k D h => ?_⟩
  have e := ((isMoritaCore_iff HoledFlatTorus.isOfType_holed hQ hb).1 h).2 φ φ
  rw [FurtherTheory.rationalCoreCocycle, contractionCocycle,
    show k φ = 0 from
      (FurtherTheory.HoledTorus.subsingleton_tripleWedge (b.baseChange ℚ)).elim _ _,
    FurtherTheory.HoledTorus.homologySignature_quarterTurn h1 h2] at e
  simp at e
  linarith

/-- **A surface without core**: on the pair of pants, with three boundary circles and no extension
of `τ₁`, no function is a core. -/
theorem not_isMoritaCore_pants (k D) :
    ¬ IsMoritaCore PantsTwist.orientation PantsTwist.base PantsTwist.base_mem k D :=
  fun h => not_isExtendedJohnsonHomomorphism_pants.2 k h.1

end CoreValues

section ClosedCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {g : ℕ} (hS : Surface.IsOfType S g 0 0)
  {d d' : Surface.separatingTwistSubgroup o →* Multiplicative ℤ}

include hS

/-- **The Johnson kernel of a closed surface** is generated by the twists about the curves that have
a type. -/
theorem separatingTwistSubgroup_eq_closure_type :
    Surface.separatingTwistSubgroup o = Subgroup.closure {a | ∃ h h' c,
      Surface.IsSeparatingCurveOfType c h h' ∧ Surface.IsPositiveDehnTwist o ∅ c a} := by
  have := hS.connectedSpace
  rw [Surface.SeparatingTwistSanity.separatingTwistSubgroup_eq_closure]
  congr 1
  ext a
  constructor
  · rintro ⟨c, hc, ha⟩
    obtain ⟨e, -, he, hsm, hor, -, rfl, -⟩ := id ha
    obtain ⟨h, h', ht⟩ := Surface.exists_isSeparatingCurveOfType_of_annulus o hS he hsm
      (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor) hc
    exact ⟨h, h', _, ht, ha⟩
  · rintro ⟨h, h', c, ht, ha⟩
    exact ⟨c, ht.not_isPreconnected_compl, ha⟩

/-- Homomorphisms on the kernel that agree at the twists about curves with a type are equal. -/
theorem hom_ext_of_type {A : Type*} [Group A] {f f' : Surface.separatingTwistSubgroup o →* A}
    (hf : ∀ (h h' : ℕ) (c : Set S) (a : Surface.separatingTwistSubgroup o),
      Surface.IsSeparatingCurveOfType c h h' → Surface.IsPositiveDehnTwist o ∅ c a →
        f a = f' a) : f = f' := by
  have hle : Surface.separatingTwistSubgroup o ≤
      (f.eqLocus f').map (Surface.separatingTwistSubgroup o).subtype := by
    refine (separatingTwistSubgroup_eq_closure_type hS).le.trans ((Subgroup.closure_le _).2 ?_)
    rintro a ⟨h, h', c, hc, ha⟩
    have hm : a ∈ Surface.separatingTwistSubgroup o := by
      rw [separatingTwistSubgroup_eq_closure_type hS]
      exact Subgroup.subset_closure ⟨h, h', c, hc, ha⟩
    exact ⟨⟨a, hm⟩, hf h h' c ⟨a, hm⟩ hc ha, rfl⟩
  refine MonoidHom.ext fun a => ?_
  obtain ⟨b, hb, hba⟩ := hle a.2
  exact Subtype.ext hba ▸ hb

omit hS in
/-- **Twists of every type** are members of the kernel. -/
theorem exists_twist_of_type {h k : ℕ} (hS : Surface.IsOfType S (h + k) 0 0) :
    ∃ (c : Set S) (a : Surface.separatingTwistSubgroup o),
      Surface.IsSeparatingCurveOfType c h k ∧ Surface.IsPositiveDehnTwist o ∅ c a :=
  Surface.exists_isPositiveDehnTwist_of_type o hS

omit hS in
/-- **With a boundary point** no homomorphism is the core of a closed surface: there the core is
Morita's function. -/
theorem not_isCassonCore_of_boundary {x₀ : S} (hx₀ : x₀ ∈ I.boundary S) : ¬ IsCassonCore o d :=
  fun ⟨_, hS, _⟩ => (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx₀
    (hS.isInteriorPoint I x₀)

/-- **The trivial homomorphism** is a core of the closed surfaces of genus zero and one and of no
other one; from genus two on the existence of a core is Morita's theorem. -/
theorem isCassonCore_one_iff :
    IsCassonCore o (1 : Surface.separatingTwistSubgroup o →* Multiplicative ℤ) ↔ g ≤ 1 := by
  constructor
  · rintro ⟨-, -, C, hC, h⟩
    by_contra! hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg.le
    obtain ⟨c, a, ht, ha⟩ := exists_twist_of_type (o := o) hS
    have := h 1 k c a ht ha
    simp [hC] at this
    omega
  · refine fun hg => ⟨g, hS, 1, one_ne_zero, fun h h' c a ht _ => ?_⟩
    have := ht.add_eq hS
    obtain rfl | rfl : h = 0 ∨ h' = 0 := by omega
    all_goals simp

omit [FiniteDimensional ℝ E] hS in
/-- **The values are in the ratio of the products**: twists about curves of types `(h, h')` and
`(k, k')` have values in the ratio of `h h'` and `k k'`. -/
theorem IsCassonCore.value_ratio (hd : IsCassonCore o d) {h h' k k' : ℕ} {c c' : Set S}
    {a a' : Surface.separatingTwistSubgroup o} (hc : Surface.IsSeparatingCurveOfType c h h')
    (ha : Surface.IsPositiveDehnTwist o ∅ c a) (hc' : Surface.IsSeparatingCurveOfType c' k k')
    (ha' : Surface.IsPositiveDehnTwist o ∅ c' a') :
    (k * k' : ℤ) * Multiplicative.toAdd (d a) = (h * h' : ℤ) * Multiplicative.toAdd (d a') := by
  obtain ⟨-, -, C, -, hC⟩ := hd
  refine (Int.cast_inj (α := ℚ)).1 ?_
  push_cast
  rw [hC h h' c a hc ha, hC k k' c' a' hc' ha']
  ring

/-- **The constant is the only freedom**: two cores of a closed surface have a common power, up to
non-zero exponents. -/
theorem IsCassonCore.exists_zpow_eq (hd : IsCassonCore o d) (hd' : IsCassonCore o d') :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ d ^ m = d' ^ n := by
  obtain ⟨-, -, C, hC0, hC⟩ := hd
  obtain ⟨-, -, C', hC0', hC'⟩ := hd'
  refine ⟨C'.num * C.den, C.num * C'.den, mul_ne_zero (Rat.num_ne_zero.2 hC0') (by simp),
    mul_ne_zero (Rat.num_ne_zero.2 hC0) (by simp), hom_ext_of_type hS fun h h' c a hc ha => ?_⟩
  refine Multiplicative.toAdd.injective ((Int.cast_inj (α := ℚ)).1 ?_)
  rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]
  push_cast
  rw [hC h h' c a hc ha, hC' h h' c a hc ha]
  linear_combination (h * h' : ℚ) * (C'.num * Rat.mul_den_eq_num C - C.num * Rat.mul_den_eq_num C')

/-- **Invariance**: a core of a closed surface is invariant under conjugation, so it lies in
`H¹(K; ℤ)` invariant under the mapping class group. -/
theorem IsCassonCore.mem_conjInvariantHoms (hd : IsCassonCore o d) :
    d ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) := by
  have := Surface.SeparatingTwistSanity.separatingTwistSubgroup_normal (o := o)
  obtain ⟨-, -, C, -, hC⟩ := hd
  intro ψ a b hb
  obtain rfl : b = MulAut.conjNormal ψ a :=
    Subtype.ext (hb.trans (MulAut.conjNormal_apply ψ a).symm)
  refine DFunLike.congr_fun (f := d.comp (MulAut.conjNormal ψ).toMonoidHom) (g := d)
    (hom_ext_of_type hS fun h h' c a hc ha => ?_) a
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ψ
  refine Multiplicative.toAdd.injective ((Int.cast_inj (α := ℚ)).1 ?_)
  refine (hC h h' _ _ (hc.image (f : S ≃ₜ S)) ?_).trans (hC h h' c a hc ha).symm
  exact (MulAut.conjNormal_apply (QuotientGroup.mk f) a).symm ▸
    Surface.PositiveDehnTwistSanity.isPositiveDehnTwist_conj ha f

/-- **A core of a closed surface vanishes** on the commutators of its kernel with mapping classes,
so on the third term of the lower central series of the Torelli group, whose second term lies in the
kernel. -/
theorem IsCassonCore.apply_commutator (hd : IsCassonCore o d) (ψ : Surface.Mod o (∅ : Set S))
    {a b : Surface.separatingTwistSubgroup o}
    (hb : (b : Surface.Mod o (∅ : Set S)) = ⁅(a : Surface.Mod o (∅ : Set S)), ψ⁆) : d b = 1 := by
  have := Surface.SeparatingTwistSanity.separatingTwistSubgroup_normal (o := o)
  have h := IsCassonCore.mem_conjInvariantHoms hS hd ψ a⁻¹ (MulAut.conjNormal ψ a⁻¹)
    (MulAut.conjNormal_apply ψ a⁻¹)
  obtain rfl : b = a * MulAut.conjNormal ψ a⁻¹ := Subtype.ext (hb.trans (by
    rw [Subgroup.coe_mul, MulAut.conjNormal_apply, commutatorElement_def]
    simp [mul_assoc]))
  rw [map_mul, h, map_inv, mul_inv_cancel]

end ClosedCore

section Second

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [PathConnectedSpace S]
  {o : Manifold.Orientation I S} {x₀ : S} {hx₀ : x₀ ∈ I.boundary S}
  {τ τ' : Surface.johnsonFiltration o x₀ hx₀ 2 →*
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) →
        Group.lowerCentralPiece (FundamentalGroup S x₀) 2)}

/-- **There is at most one second Johnson homomorphism.** -/
theorem IsSecondJohnsonHomomorphism.unique
    (h : IsSecondJohnsonHomomorphism o x₀ hx₀ τ) (h' : IsSecondJohnsonHomomorphism o x₀ hx₀ τ') :
    τ = τ' := by
  refine MonoidHom.ext fun φ => funext fun a => Subtype.ext ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  obtain ⟨y, rfl⟩ :=
    Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
  exact ((h φ f hf).2 y.toMul).trans ((h' φ f hf).2 y.toMul).symm

omit [PathConnectedSpace S] in
/-- Its values are additive maps. -/
theorem IsSecondJohnsonHomomorphism.map_add (h : IsSecondJohnsonHomomorphism o x₀ hx₀ τ)
    (φ : Surface.johnsonFiltration o x₀ hx₀ 2) (a b) : τ φ (a + b) = τ φ a * τ φ b :=
  let ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  (h φ f hf).1 a b

/-- **The kernel is the next term** of the filtration. -/
theorem IsSecondJohnsonHomomorphism.eq_one_iff (h : IsSecondJohnsonHomomorphism o x₀ hx₀ τ)
    (φ : Surface.johnsonFiltration o x₀ hx₀ 2) :
    τ φ = 1 ↔ (φ : Surface.Mod o (∅ : Set S)) ∈ Surface.johnsonFiltration o x₀ hx₀ 3 := by
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  rw [← hf, Surface.mk_mem_johnsonFiltration_iff]
  constructor
  · intro h1 y
    have e := (h φ f hf).2 y
    rw [h1, Pi.one_apply, OneMemClass.coe_one] at e
    have e' := ((QuotientGroup.eq_one_iff _).1 e.symm)
    have e'' := inv_mem (Subgroup.Normal.mem_comm inferInstance e')
    rwa [mul_inv_rev, inv_inv] at e''
  · refine fun h1 => funext fun a => Subtype.ext ?_
    obtain ⟨y, rfl⟩ :=
      Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
    refine ((h φ f hf).2 y.toMul).trans ?_
    refine (QuotientGroup.eq_one_iff _).2 ?_
    have h2 := inv_mem (h1 y.toMul)
    rw [mul_inv_rev, inv_inv] at h2
    exact Subgroup.Normal.mem_comm inferInstance h2

/-- **It exists**, on every path-connected manifold with a base point on its boundary. -/
theorem exists_isSecondJohnsonHomomorphism :
    ∃ τ, IsSecondJohnsonHomomorphism o x₀ hx₀ τ := by
  let cls : FundamentalGroup S x₀ → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) := fun x =>
    Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x)
  have hcls : Function.Surjective cls := fun a => by
    obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
    exact ⟨y.toMul, rfl⟩
  let act : Surface.diffeoGroup o (∅ : Set S) → FundamentalGroup S x₀ →* FundamentalGroup S x₀ :=
    fun f => FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)
  have hact : ∀ f f' : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f' → act f = act f' :=
    fun f f' e => by
      obtain ⟨F, hF, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 e
      exact FundamentalGroup.mapOfEq_eq_of_homotopicRel ⟨{
        toFun := fun p => F (p.1 : ℝ) p.2
        continuous_toFun := hs.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x => by simp [h0]
        map_one_left := fun x => by simp [h1]
        prop' := fun t x hx => by
          rw [Set.mem_singleton_iff.1 hx]
          exact ((hF _).1.2 x₀ hx₀).trans (f.2.1.2 x₀ hx₀).symm }⟩ _ _
  choose rep hrep using fun φ : Surface.johnsonFiltration o x₀ hx₀ 2 =>
    QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  have hθ : ∀ φ x, act (rep φ) x * x⁻¹ ∈
      (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 2 := fun φ x => by
    have h := inv_mem ((Surface.mk_mem_johnsonFiltration_iff o hx₀ 2 (rep φ)).1
      ((hrep φ).symm ▸ φ.2) x)
    rw [mul_inv_rev, inv_inv] at h
    exact Subgroup.Normal.mem_comm inferInstance h
  let val : Surface.johnsonFiltration o x₀ hx₀ 2 → FundamentalGroup S x₀ →
      Group.lowerCentralPiece (FundamentalGroup S x₀) 2 := fun φ x =>
    ⟨QuotientGroup.mk' _ (act (rep φ) x * x⁻¹), Subgroup.mem_map_of_mem _ (hθ φ x)⟩
  have hmul : ∀ φ x y, val φ (x * y) = val φ x * val φ y := fun φ x y =>
    Subtype.ext (mk_displacement_mul (hθ φ) x y)
  have hwd : ∀ φ x y, cls x = cls y → val φ x = val φ y := fun φ x y h => by
    have hc : x⁻¹ * y ∈ (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 1 :=
      QuotientGroup.eq.1 ((Hurewicz.loopClass_eq_iff _ x₀ x y).1 h)
    rw [show y = x * (x⁻¹ * y) by group, hmul,
      show val φ (x⁻¹ * y) = 1 from Subtype.ext (mk_displacement_eq_one (hθ φ) hc), mul_one]
  have hcomp : ∀ φ ψ, act (rep (φ * ψ)) = (act (rep φ)).comp (act (rep ψ)) := fun φ ψ => by
    have e : (QuotientGroup.mk (rep (φ * ψ)) : Surface.Mod o (∅ : Set S)) =
        QuotientGroup.mk (rep φ * rep ψ) :=
      (hrep (φ * ψ)).trans (congrArg₂ (· * ·) (hrep φ).symm (hrep ψ).symm)
    rw [hact _ _ e]
    exact (FundamentalGroup.mapOfEq_comp ((rep ψ : S ≃ₜ S) : C(S, S))
      ((rep φ : S ≃ₜ S) : C(S, S)) _ _ _).symm
  let τ : Surface.johnsonFiltration o x₀ hx₀ 2 →*
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) →
        Group.lowerCentralPiece (FundamentalGroup S x₀) 2) :=
    MonoidHom.mk' (fun φ a => val φ (Function.surjInv hcls a)) fun φ ψ =>
      funext fun a => Subtype.ext (by
        simp only [Pi.mul_apply, Subgroup.coe_mul]
        refine Eq.trans ?_ (mk_displacement_comp (hθ φ) (hθ ψ) _)
        refine congrArg (fun z => QuotientGroup.mk' _ (z * _)) ?_
        rw [hcomp]
        rfl)
  refine ⟨τ, fun φ f hf => ⟨fun a b => ?_, fun x => ?_⟩⟩
  · show val φ (Function.surjInv hcls (a + b)) =
      val φ (Function.surjInv hcls a) * val φ (Function.surjInv hcls b)
    rw [← hmul]
    refine hwd φ _ _ ?_
    rw [Function.surjInv_eq hcls]
    simp only [cls, ofMul_mul, _root_.map_add]
    exact (congrArg₂ (· + ·) (Function.surjInv_eq hcls a) (Function.surjInv_eq hcls b)).symm
  · refine (congrArg Subtype.val (hwd φ _ x (Function.surjInv_eq hcls (cls x)))).trans ?_
    show QuotientGroup.mk (act (rep φ) x * x⁻¹) = _
    rw [hact (rep φ) f ((hrep φ).trans hf.symm)]

end Second

/-- **A value on a surface of genus one**: on the smooth holed torus the second Johnson
homomorphism exists, and at the twist along the boundary it takes the class of a loop `x` to the
class of `⁅c, x⁆`, `c` the class of the boundary; the inverse is not this value. -/
theorem exists_isSecondJohnsonHomomorphism_boundaryTwist :
    Surface.IsOfType HoledFlatTorus.holed 1 1 0 ∧
    ∃ τ, IsSecondJohnsonHomomorphism HoledFlatTorus.orientation (HoledFlatTorus.rimLoop 1)
        HoledFlatTorus.base_mem τ ∧
      (∀ x, (τ ⟨_, HoledFlatTorus.twistClass_mem⟩ (Hurewicz.loopClass
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (HoledFlatTorus.rimLoop 1)
          (Additive.ofMul x))).1 = QuotientGroup.mk ⁅HoledFlatTorus.boundaryClass, x⁆) ∧
      ∃ x, (τ ⟨_, HoledFlatTorus.twistClass_mem⟩ (Hurewicz.loopClass
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (HoledFlatTorus.rimLoop 1)
          (Additive.ofMul x))).1 ≠ QuotientGroup.mk ⁅x, HoledFlatTorus.boundaryClass⁆ := by
  have := HoledFlatTorus.isOfType_holed.pathConnectedSpace
  obtain ⟨τ, hτ⟩ := exists_isSecondJohnsonHomomorphism (o := HoledFlatTorus.orientation)
    (x₀ := HoledFlatTorus.rimLoop 1) (hx₀ := HoledFlatTorus.base_mem)
  have hval : ∀ x, (τ ⟨_, HoledFlatTorus.twistClass_mem⟩ (Hurewicz.loopClass
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (HoledFlatTorus.rimLoop 1) (Additive.ofMul x))).1 =
        QuotientGroup.mk ⁅HoledFlatTorus.boundaryClass, x⁆ := fun x => by
    refine ((hτ _ HoledFlatTorus.boundaryTwist rfl).2 x).trans ?_
    beta_reduce
    rw [HoledFlatTorus.mapOfEq_boundaryTwist, commutatorElement_def]
  obtain ⟨x, hx⟩ := HoledFlatTorus.exists_mk_commutator_ne
  exact ⟨HoledFlatTorus.isOfType_holed, τ, hτ, hval, x, fun e => hx ((hval x).symm.trans e)⟩

/-- **On the annulus**, whose first homology is not zero, the trivial homomorphism is the second
Johnson homomorphism. -/
theorem isSecondJohnsonHomomorphism_annulus (x₀ : Manifold.Annulus.cyl.carrier)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary Manifold.Annulus.cyl.carrier) :
    IsSecondJohnsonHomomorphism Manifold.Annulus.cyl.orientation x₀ hx₀ 1 := by
  intro φ f hf
  refine ⟨fun a b => (one_mul _).symm, fun x => ?_⟩
  have hbot : (⊤ : Subgroup (FundamentalGroup Manifold.Annulus.cyl.carrier x₀)).lowerCentralSeries
      2 ≤ ⊥ := by
    refine ((⊤ : Subgroup _).lowerCentralSeries_antitone one_le_two).trans ?_
    refine Subgroup.commutator_le.2 ?_
    exact fun p _ q _ => Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2
      (Surface.JohnsonHomomorphismSanity.fundamentalGroup_annulus_comm x₀ p q))
  have := hbot ((Surface.mk_mem_johnsonFiltration_iff _ hx₀ 2 f).1
    (hf ▸ φ.2) x)
  rw [Subgroup.mem_bot, inv_mul_eq_one] at this
  simp only [this, mul_inv_cancel]
  rfl

section SecondValue

open TripleCommutator

/-- **A value**: conjugation by `c = ⁅x₀, x₁⁆` has the value `x ↦ ⁅c, x⁆` modulo `Γ₄`, and not
its inverse. -/
theorem isSecondJohnsonValue_conj :
    IsSecondJohnsonValue (fun x => (letterSums x).toAdd)
        (fun x => baseCommutator * x * baseCommutator⁻¹) tripleValue ∧
      ¬ IsSecondJohnsonValue (fun x => (letterSums x).toAdd)
        (fun x => baseCommutator * x * baseCommutator⁻¹) fun a => (tripleValue a)⁻¹ := by
  have hval : ∀ x, (tripleValue (letterSums x).toAdd).1 =
      QuotientGroup.mk (baseCommutator * x * baseCommutator⁻¹ * x⁻¹) := fun x => by
    rw [tripleValue_letterSums, ← commutatorElement_def]
    rfl
  refine ⟨⟨tripleValue_add, hval⟩, fun h => tripleClass_of_zero_mul_self_ne_one ?_⟩
  have e : ((tripleValue (letterSums (FreeGroup.of 0)).toAdd)⁻¹).1 =
      (tripleValue (letterSums (FreeGroup.of 0)).toAdd).1 :=
    (h.2 (FreeGroup.of 0)).trans (hval (FreeGroup.of 0)).symm
  rwa [tripleValue_letterSums, InvMemClass.coe_inv, inv_eq_iff_mul_eq_one] at e

end SecondValue

/-- **The link with the Johnson homomorphisms of automorphisms** of the nilpotent quotient: the
value at `θ` is the one of `σ` where `σ` is induced by `θ`. -/
theorem isJohnsonHom_two {g : ℕ} (S : Surface.OneBoundary g)
    {θ : FundamentalGroup S.carrier S.basepoint → FundamentalGroup S.carrier S.basepoint}
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (2 + 1))}
    {t : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →
      Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 2}
    (hσ : ∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk (θ x))
    (ht : IsSecondJohnsonValue S.homologyClass θ t) :
    S.IsJohnsonHom 2 σ (AddMonoidHom.mk' (fun a => Additive.ofMul (t a))
      fun a b => congrArg Additive.ofMul (ht.1 a b)) := fun x => by
  change _ = (t (S.homologyClass x)).1 * _
  rw [hσ, ht.2, ← QuotientGroup.mk_mul, inv_mul_cancel_right]

section Embedding

open OrientedPlane

/-- The first coordinate of three-space. -/
private def height : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0

/-- The plane is embedded, keeping orientation, in the boundary of the half space `x₀ ≤ 0`. -/
theorem isBoundaryOrientedEmbedding_plane :
    IsBoundaryOrientedEmbedding (euclideanOrientation 2) (euclideanOrientation 3)
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 0} planeMap := by
  have hd := mfderiv_planeMap
  have hinj : Function.Injective planeMap := planeMap_injective
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine ⟨planeMap.contMDiff,
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)).isEmbedding, ?_,
    fun x => by rw [hd]; exact hinj, by simp, fun x _ => ?_⟩
  · rintro _ ⟨x, rfl⟩
    have ht : Tendsto (fun t : ℝ => planeMap x + t • v) (𝓝[>] 0) (𝓝 (planeMap x)) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
        ).mono_left nhdsWithin_le_nhds
    refine ⟨subset_closure (show planeMap x 0 ≤ 0 by simp [planeMap]), fun hi => ?_⟩
    obtain ⟨t, ht1, ht2⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 hi)).and
      self_mem_nhdsWithin).exists
    have h1 : (0 : ℝ) < t := ht2
    simp [planeMap, v] at ht1
    linarith
  refine ⟨height, v, height.contMDiff.contMDiffAt, by simp [height, planeMap],
    Eventually.of_forall fun y => Iff.rfl, ?_, fun b c hc hb => ?_⟩
  · rw [mfderiv_eq_fderiv, height.fderiv]
    exact lt_of_lt_of_eq one_pos (show (1 : ℝ) = height v by simp [height, v])
  rw [hd] at hb
  have e := euclideanBasis_det_three c b _ hb
  rw [hc] at e
  change b.orientation = (euclideanBasis 2).orientation ↔
    c.orientation = (euclideanBasis 3).orientation
  refine (orientation_eq_standard_iff b).trans
    (Iff.trans ?_ (orientation_eq_standard_iff c).symm)
  refine (iff_of_eq (congrArg (0 < ·) (e.trans ?_))).symm
  exact (congrArg (· * _) (show v 0 = 1 by simp [v])).trans (one_mul _)

/-- **On a surface with boundary**: the closed disc of the plane is embedded in the same way. -/
theorem isBoundaryOrientedEmbedding_disc :
    IsBoundaryOrientedEmbedding
      ((euclideanOrientation 2).comap (Manifold.ClosedBall.val (n := 2))
        (Manifold.ClosedBall.contMDiff_val.of_le (by simp))
        Manifold.ClosedBall.bijective_mfderiv_val)
      (euclideanOrientation 3) {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 0}
      (planeMap ∘ Manifold.ClosedBall.val) := by
  obtain ⟨hsm, hemb, hrange, -, h, hp⟩ := isBoundaryOrientedEmbedding_plane
  have hd : ∀ x w, mfderiv (𝓡∂ 2) (𝓡 3) (planeMap ∘ Manifold.ClosedBall.val) x w =
      planeMap (mfderiv (𝓡∂ 2) (𝓡 2) Manifold.ClosedBall.val x w) := fun x w => by
    rw [mfderiv_comp x ((hsm _).mdifferentiableAt (by simp))
      ((Manifold.ClosedBall.contMDiff_val x).mdifferentiableAt (by simp)), mfderiv_planeMap]
    rfl
  refine ⟨hsm.comp Manifold.ClosedBall.contMDiff_val,
    hemb.comp Manifold.ClosedBall.isEmbedding_val,
    (Set.range_comp_subset_range _ _).trans hrange, fun x v w e => ?_, h, fun x _ => ?_⟩
  · rw [hd, hd] at e
    exact (Manifold.ClosedBall.bijective_mfderiv_val x).1 (planeMap_injective e)
  obtain ⟨f, v, hf, hf0, hloc, hv, hor⟩ :=
    hp x.val (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  refine ⟨f, v, hf, hf0, hloc, hv, fun b c hc hb => ?_⟩
  let L := LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) (𝓡 2) Manifold.ClosedBall.val x).toLinearMap
    (Manifold.ClosedBall.bijective_mfderiv_val x)
  have hval := hor (b.map L) c hc fun i => by
    rw [mfderiv_planeMap]
    exact ((hb i).trans (hd x (b i)))
  refine Iff.trans ?_ hval
  rw [Manifold.Orientation.comap_toFun]
  refine (Equiv.eq_symm_apply _).trans (Eq.congr ?_ rfl)
  exact (Orientation.congr_basis_orientation L b).trans
    (congrArg Basis.orientation (DFunLike.ext _ _ fun i => by simp [L]; rfl))

/-- With the other orientation of the plane it is not: outward is to positive `x₀`. -/
theorem not_isBoundaryOrientedEmbedding_plane_neg :
    ¬ IsBoundaryOrientedEmbedding (-euclideanOrientation 2) (euclideanOrientation 3)
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 0} planeMap := by
  intro he
  obtain ⟨h, γ, h0, hγ, hout, -, htr, hor⟩ := he.exists_outwardPath (x := 0) (by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  rw [mfderiv_planeMap] at htr hor
  have hne := coordinate_ne_zero htr
  have hle := coordinate_nonneg (hasDerivAt_coordinate hγ rfl) (by rw [h0]; simp [planeMap]) hout
  obtain ⟨c, hc, hcs, hiff⟩ := exists_basis_cons hne h
  exact orientation_ne_neg 2 ((hor (euclideanBasis 2) c hc hcs).2
    (hiff.2 (lt_of_le_of_ne hle (Ne.symm hne))))

/-- The plane is not in the boundary of the whole space. -/
theorem not_isBoundaryOrientedEmbedding_plane_univ :
    ¬ IsBoundaryOrientedEmbedding (euclideanOrientation 2) (euclideanOrientation 3)
      (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) planeMap := by
  intro he
  have := he.2.2.1 (Set.mem_range_self 0)
  simp at this

/-- **The side is determined**: a map cannot keep both orientations of the surface, whatever the
subset. -/
theorem not_isBoundaryOrientedEmbedding_both {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation I S} {oM : Manifold.Orientation (𝓡 3) M}
    {H₁ : Set M} {e : S → M} {x : S} (hx : x ∉ I.boundary S) :
    ¬ (IsBoundaryOrientedEmbedding o oM H₁ e ∧ IsBoundaryOrientedEmbedding (-o) oM H₁ e) := by
  rintro ⟨hpe, hne⟩
  obtain ⟨hes, -, hfr, hinj, h, hp⟩ := hpe
  obtain ⟨f, v, hf, hf0, hloc, hv, gor⟩ := hp x hx
  obtain ⟨h', γ', g0', gd', gout', -, gtr', gor'⟩ := hne.exists_outwardPath hx
  let L : TangentSpace (𝓡 3) (e x) →ₗ[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ) f (e x)).toLinearMap
  have hzero : ∀ w, L (mfderiv I (𝓡 3) e x w) = 0 :=
    mfderiv_definingFunction_eq_zero hes hfr hf hloc
  set v' : TangentSpace (𝓡 3) (e x) := mfderiv 𝓘(ℝ) (𝓡 3) γ' 0 (1 : ℝ)
  have hd : HasDerivAt (f ∘ γ') (L v') 0 := by
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f (γ' 0) := g0' ▸ hf.mdifferentiableAt (by simp)
    have he := mfderiv_comp 0 hg gd'
    rw [mfderiv_eq_fderiv, g0'] at he
    have := (hg.comp 0 gd').differentiableAt.hasDerivAt
    rwa [deriv, he] at this
  have hle : (0 : ℝ) ≤ L v' := by
    refine ge_of_tendsto (b := (0 : ℝ)) (x := 𝓝[>] (0 : ℝ)) (hd.tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')) ?_
    filter_upwards [gout', ((g0' ▸ gd'.continuousAt.tendsto : Tendsto γ' (𝓝 0) (𝓝 (e x))).mono_left
      nhdsWithin_le_nhds).eventually hloc, self_mem_nhdsWithin] with t h1 h2 htpos
    rw [slope_def_field, show (f ∘ γ') 0 = 0 by simp [g0', hf0], sub_zero, sub_zero]
    exact div_nonneg (not_le.1 fun h3 => h1 (h2.2 h3)).le (le_of_lt htpos)
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.orientation = o.toFun x :=
    have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 (by
      have := h
      rw [finrank_euclideanSpace_fin] at this
      omega)
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    ⟨(o.toFun x).someBasis (Fintype.card_fin _), (o.toFun x).someBasis_orientation _⟩
  let de := (mfderiv I (𝓡 3) e x).toLinearMap
  have mk : ∀ u, L u ≠ 0 → ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (e x)), c (Fin.cast h 0) = u ∧ ∀ i, c (Fin.cast h i.succ) = de (b i) := by
    intro u hu
    have hli : LinearIndependent ℝ (Fin.cons u (de ∘ b) : Fin (finrank ℝ E + 1) → _) := by
      refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' de
        (LinearMap.ker_eq_bot.2 (hinj x)), fun hmem => hu ?_⟩
      rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top] at hmem
      obtain ⟨w, rfl⟩ := hmem
      exact hzero w
    let c := (basisOfLinearIndependentOfCardEqFinrank hli
      ((Fintype.card_fin _).trans h)).reindex (finCongr h)
    refine ⟨c, ?_, fun i => ?_⟩ <;> simp [c]
  obtain ⟨c, hc0, hcs⟩ := mk v hv.ne'
  have hcoord : c.coord (Fin.cast h 0) v' ≠ 0 := fun h0 => by
    refine gtr' (∑ i, c.repr v' (Fin.cast h i.succ) • b i) ?_
    conv_rhs => rw [← c.sum_repr v', ← (finCongr h).sum_comp, Fin.sum_univ_succ]
    simp only [finCongr_apply]
    rw [show c.repr v' (Fin.cast h 0) = 0 from h0, zero_smul, zero_add, map_sum]
    simp only [map_smul, hcs]
    rfl
  have hL : L v' = c.coord (Fin.cast h 0) v' * L v := by
    conv_lhs => rw [← c.sum_repr v']
    rw [map_sum, Finset.sum_eq_single (Fin.cast h 0)]
    · rw [map_smul, hc0, smul_eq_mul]
      rfl
    · intro j _ hj
      obtain ⟨j, rfl⟩ : ∃ k, Fin.cast h k = j := ⟨Fin.cast h.symm j, Fin.ext rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun hh => hj (congrArg _ hh)
      rw [map_smul, hcs, show L (de (b i)) = 0 from hzero (b i), smul_zero]
    · simp
  have hv' : 0 < L v' := hle.lt_of_ne fun h0 =>
    hcoord ((mul_eq_zero.1 (hL.symm.trans h0.symm)).resolve_right hv.ne')
  obtain ⟨c', hc0', hcs'⟩ := mk v' hv'.ne'
  have hcc : (c' : Fin _ → _) = Function.update c (Fin.cast h 0) v' := by
    funext j
    obtain ⟨j, rfl⟩ : ∃ k, Fin.cast h k = j := ⟨Fin.cast h.symm j, Fin.ext rfl⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Function.update_self, hc0']
    · rw [Function.update_of_ne (fun hh => Fin.succ_ne_zero i (Fin.cast_injective _ hh)), hcs,
        hcs']
  have hdet : c.det c' = c.coord (Fin.cast h 0) v' := by
    have e1 := LinearMap.congr_fun
      (c.det_smul_mk_coord_eq_det_update c.linearIndependent c.span_eq.ge (Fin.cast h 0)) v'
    rw [c.det_self, one_smul, MultilinearMap.toLinearMap_apply] at e1
    rw [hcc, show Basis.mk c.linearIndependent c.span_eq.ge = c from
      Basis.eq_of_apply_eq fun i => Basis.mk_apply ..] at *
    exact e1.symm
  have hsame : c.orientation = c'.orientation := by
    rw [Basis.orientation_eq_iff_det_pos, hdet]
    exact pos_of_mul_pos_left (hL ▸ hv') hv.le
  have e1 := (gor b c hc0 hcs).1 hb
  have e2 := (gor' b c' hc0' hcs').2 (hsame ▸ e1)
  exact Module.Ray.ne_neg_self _ (hb.symm.trans e2)

end Embedding

end FiniteTypeFoundations.MoritaCoreSanity

end
