import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory.Witnesses.TwoPoints
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.FieldTheoryLaws
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearConnected
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Dimension
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Construction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.ActThrough
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.SlTwoTheory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.ThreeHoles
import Canon.Lemmas.Hamiltonian.ClosedComponents
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.Hamiltonian.PointComposite
import Canon.Lemmas.Hamiltonian.ScaledPlane
import Canon.Lemmas.Hamiltonian.TwoPointsTheory
import Canon.Lemmas.Hamiltonian.Underlying
import Canon.Lemmas.Supplements.MooreTachikawa.ScaledTheory
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.FurtherNotions.Hamiltonian.DiscDuality
import Canon.Lemmas.FurtherNotions.Hamiltonian.FourHoles
import Canon.Lemmas.FurtherNotions.Hamiltonian.PlainDuality
import Canon.Lemmas.StatementNotions.CotangentNormalForm
import Canon.Lemmas.StatementNotions.SlTwoAutomorphism
import Canon.Models.FurtherNotions.Hamiltonian.ClosedTorus
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling

/-!
# Tests for field theories with values in Hamiltonian algebras

Every theory of a connected reductive group sends the torus to the
symplectic quotient of `T*G` by the adjoint action. Through reduced zero loci there is for `SL₂` a
theory of holomorphic symplectic varieties with `G` times the slice on both discs and
`ℂ² ⊗ ℂ² ⊗ ℂ²`, of dimension eight and with equal quadratic invariants of the three moment maps, on
the three-holed sphere; two copies of it composed along a circle are symmetric in the four others.
Every theory satisfies the sewing laws: identities, associativity, capping and the symmetry of the
three-holed sphere; through reduced loci its values are reduced. The values on the discs and on the
three-holed sphere do not depend on the bordisms with the standard models, and symplectic ones carry
their scalings.

The tube with both circles incoming goes to `T*G`, of twice the dimension of the group, and for
semisimple groups both discs have the same value. For the
trivial group the points form a field theory of either kind; for the torus they do not, as the
cylinder goes to `T*G`. For the group with two elements there is a theory of either kind with two
points on each disc and two points on the cylinder.

For symplectic varieties with scaling the two kinds of theory are the same. Such a theory is one of
Hamiltonian schemes when the scalings are forgotten. The values on two bordisms determine the one on
their composite, and the group determines the one on the cylinder, with their scalings. The group
with two elements has such a theory.
-/

noncomputable section

namespace HamiltonianFieldTheorySanity

open CategoryTheory BordismB TensorProduct HamiltonianWitness HamiltonianAlgebra
open GarsideBaxter.MooreTachikawa (isCotangent_split_of_isomorphic nonempty_homeomorph_disc)
open scoped Manifold ContDiff

/-- A theory of either kind is one for `dual` false, a symmetric monoidal functor alone, that sends
the tube with both circles incoming to `T*G`. -/
theorem fieldTheory_duality :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      (IsFieldTheory Z ↔ IsFieldTheory Z False ∧ (Z twoIncoming).IsCotangentAlong tubeEnds) ∧
        (IsReducedFieldTheory Z ↔
          IsReducedFieldTheory Z False ∧ (Z twoIncoming).IsCotangentAlong tubeEnds) :=
  fun _ _ ↦ ⟨⟨fun h ↦ ⟨⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, False.elim⟩, h.2⟩,
      isCotangentValue_iff.1 (h.1.2.2.2.2 trivial)⟩,
    fun ⟨h, hv⟩ ↦ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      fun _ ↦ isCotangentValue_iff.2 hv⟩, h.2⟩⟩,
    ⟨fun h ↦ ⟨h.of_imp False.elim, h.isCotangentAlong_tube⟩,
    fun ⟨h, hv⟩ ↦ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      fun _ ↦ isCotangentValue_iff.2 hv⟩, h.2⟩⟩⟩

/-- The assignment of the point to every bordism. -/
abbrev pointTheory (G : ComplexAlgebraicGroup) {M N : ClosedOrientedManifold 1} (_ : M ⟶ N) :
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G :=
  point' G _

/-- For the trivial group the points form a field theory. -/
theorem isFieldTheory_point : IsFieldTheory (G := trivialGroup) (pointTheory trivialGroup) :=
  isFieldTheory_iff.2 ⟨⟨isCotangentValue_iff.2 (isCotangent_point cylinderEnds),
      Function.bijective_id,
      fun {M N M' N'} _ _ ↦ isProduct_point trivialGroup
        (bijective_ends M.carrier N.carrier M'.carrier N'.carrier),
      fun _ _ _ ↦ isomorphic_point trivialGroup _,
      fun _ ↦ isCotangentValue_iff.2 (isCotangent_point tubeEnds)⟩,
    fun _ _ ↦ isComposite_point trivialGroup⟩

/-- For the trivial group the points form one through reduced zero loci as well. -/
theorem isReducedFieldTheory_point :
    IsReducedFieldTheory (G := trivialGroup) (pointTheory trivialGroup) :=
  isReducedFieldTheory_iff.2
    ⟨isFieldTheory_point.1, fun _ _ ↦ isReducedComposite_point trivialGroup⟩

/-- For the torus the points form no field theory of either kind, even if duality is left out. -/
theorem not_isFieldTheory_point :
    ¬ IsFieldTheory (G := multiplicativeGroup) (pointTheory multiplicativeGroup) False ∧
      ¬ IsReducedFieldTheory (G := multiplicativeGroup) (pointTheory multiplicativeGroup) False :=
  ⟨fun h ↦ not_isCotangent_point cylinderEnds (isCotangentValue_iff.1 h.1.1),
    fun h ↦ not_isCotangent_point cylinderEnds (isCotangentValue_iff.1 h.1.1)⟩

/-- A cotangent bundle is a point only over a group with scalar functions. -/
theorem surjective_functions {G : ComplexAlgebraicGroup}
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))} (h : T.IsCotangent)
    (hT : Function.Surjective (algebraMap ℂ T.carrier)) :
    Function.Surjective (algebraMap ℂ G.functions) := by
  obtain ⟨e, -⟩ := h
  intro f
  obtain ⟨c, hc⟩ := hT (e (ComplexAlgebraicGroup.baseFunction f))
  let π : G.CotangentFunctions →ₐ[ℂ] G.functions :=
    (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (SymmetricAlgebra.lift (0 : G.LieAlg →ₗ[ℂ] ℂ)))
  refine ⟨c, ?_⟩
  rw [← AlgHom.commutes π c, e.injective ((e.commutes c).trans hc)]
  simp [π, ComplexAlgebraicGroup.baseFunction]

/-- A field theory sends the cylinder to a point only for a group with scalar functions. -/
theorem fieldTheory_cylinder :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsFieldTheory Z False → Function.Surjective (algebraMap ℂ (Z (𝟙 circle)).carrier) →
        Function.Surjective (algebraMap ℂ G.functions) :=
  fun _ _ h hT ↦ surjective_functions (isCotangentValue_iff.1 h.1.1) hT

/-- A theory through reduced zero loci does the same. -/
theorem reducedFieldTheory_cylinder :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsReducedFieldTheory Z False → Function.Surjective (algebraMap ℂ (Z (𝟙 circle)).carrier) →
        Function.Surjective (algebraMap ℂ G.functions) :=
  fun _ _ h hT ↦ surjective_functions (isCotangentValue_iff.1 h.1.1) hT

/-- The cotangent bundle of a connected group has twice the dimension of its Lie algebra. -/
theorem ringKrullDim_of_isCotangent {G : ComplexAlgebraicGroup}
    [ConnectedSpace (PrimeSpectrum G.functions)]
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))} (h : T.IsCotangent) :
    ringKrullDim T.carrier = (2 * Module.finrank ℂ G.LieAlg : ℕ) := by
  obtain ⟨e, -⟩ := h
  let f : G.CotangentFunctions ≃ₐ[ℂ] MvPolynomial (Fin (Module.finrank ℂ G.LieAlg)) G.functions :=
    (Algebra.TensorProduct.congr AlgEquiv.refl (SymmetricAlgebra.equivMvPolynomial
      (Module.finBasis ℂ G.LieAlg))).trans
        ((MvPolynomial.algebraTensorAlgEquiv ℂ G.functions).restrictScalars ℂ)
  have : IsNoetherianRing G.functions := Algebra.FiniteType.isNoetherianRing ℂ _
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ringKrullDim_eq_of_ringEquiv f.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    HopfAlgebra.ringKrullDim_eq_finrank_pointDerivation (k := ℂ), two_mul]
  simp

/-- The cylinder from the circle to itself and the tube with both circles incoming go to schemes of
twice the dimension of the group, even when gluing is not respected. -/
theorem fieldTheory_cylinder_dimension :
    ∀ (G : ComplexAlgebraicGroup) [ConnectedSpace (PrimeSpectrum G.functions)]
      (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsMonoidalAssignment Z →
        ringKrullDim (Z (𝟙 circle)).carrier = (2 * Module.finrank ℂ G.LieAlg : ℕ) ∧
          ringKrullDim (Z twoIncoming).carrier = (2 * Module.finrank ℂ G.LieAlg : ℕ) := by
  rintro G _ Z ⟨h, -, -, -, hv⟩
  exact ⟨ringKrullDim_of_isCotangent (isCotangentValue_iff.1 h),
    ringKrullDim_of_isCotangent (isCotangentValue_iff.1 (hv trivial))⟩

/-- For the group with two elements there is a theory that respects duality and composes through the
zero fibres and through their reductions, with the two translated points on the disc and a cylinder
that is not a point. -/
theorem twoElements_theory :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          two,
      IsFieldTheory Z ∧ IsReducedFieldTheory Z ∧ IsCapValue Z (translations Unit) ∧
        ¬ Function.Surjective (algebraMap ℂ (Z (𝟙 circle)).carrier) := by
  obtain ⟨Z, hZ, hR, hC, -⟩ := exists_fieldTheory_two
  refine ⟨Z, hZ, hR, hC, fun h ↦ ?_⟩
  let f : Multiplicative (ZMod 2) → ℂ := Pi.single 1 1
  obtain ⟨a, ha⟩ := surjective_functions (isCotangentValue_iff.1 hZ.1.1) h f
  have h₁ : a = f 1 := congrFun ha (1 : Multiplicative (ZMod 2))
  have h₂ : a = f (Multiplicative.ofAdd 1) := congrFun ha (Multiplicative.ofAdd (1 : ZMod 2))
  simp [f, h₁] at h₂

/-- A product of two points is a point. -/
theorem scalars_product {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra ℂ A]
    [Algebra ℂ B] [Algebra ℂ C] (φ : A ⊗[ℂ] B →ₐ[ℂ] C) (hφ : Function.Surjective φ)
    (hA : Function.Surjective (algebraMap ℂ A)) (hB : Function.Surjective (algebraMap ℂ B)) :
    Function.Surjective (algebraMap ℂ C) := by
  intro x
  obtain ⟨p, rfl⟩ := hφ x
  induction p using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, by rw [map_add, map_add, hr, hs]⟩
  | tmul a b =>
    obtain ⟨r, rfl⟩ := hA a
    obtain ⟨s, rfl⟩ := hB b
    refine ⟨r * s, ?_⟩
    rw [← AlgHom.commutes φ]
    congr 1
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul', tmul_smul, smul_smul, mul_comm,
      Algebra.TensorProduct.one_def]

/-- Disjoint unions of bordisms that go to points go to points, even when gluing is not
respected. -/
theorem fieldTheory_disjointUnion :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsMonoidalAssignment Z False → ∀ {M N M' N' : ClosedOrientedManifold 1} (f : M ⟶ N)
        (g : M' ⟶ N'),
        Function.Surjective (algebraMap ℂ (Z f).carrier) →
          Function.Surjective (algebraMap ℂ (Z g).carrier) →
            Function.Surjective (algebraMap ℂ (Z (Hom.tensor f g)).carrier) := by
  rintro G Z ⟨-, -, hp, -⟩ M N M' N' f g hf hg
  obtain ⟨-, e, -⟩ := hp f g
  exact scalars_product e.toAlgHom e.surjective hf hg

/-- A bordism that goes to a point still does when its incoming end is read through a
diffeomorphism: the value does not depend on the circles that bound it. -/
theorem fieldTheory_relabelling :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsMonoidalAssignment Z False → ∀ {M M' N : ClosedOrientedManifold 1}
        (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
        (hf : M.orientation.Preserves M'.orientation f) (g : M' ⟶ N),
        Function.Bijective (algebraMap ℂ (Z g).carrier) →
          Function.Bijective (algebraMap ℂ (Z (Hom.ofDiffeo f hf ≫ g)).carrier) := by
  rintro G Z ⟨-, -, -, hr, -⟩ M M' N f hf g hg
  obtain ⟨e, -⟩ := hr f hf g
  have : (algebraMap ℂ (Z (Hom.ofDiffeo f hf ≫ g)).carrier : ℂ → _) =
      e.symm ∘ algebraMap ℂ (Z g).carrier := funext fun c ↦ (e.symm.commutes c).symm
  rw [this]
  exact e.symm.bijective.comp hg

/-- Gluing two bordisms that go to points gives at most a point. -/
theorem fieldTheory_gluing :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsFieldTheory Z False → ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
        Function.Surjective (algebraMap ℂ (Z f).carrier) →
          Function.Surjective (algebraMap ℂ (Z g).carrier) →
            Function.Surjective (algebraMap ℂ (Z (f ≫ g)).carrier) := by
  rintro G Z hZ M N P f g hf hg x
  obtain ⟨π, hπ, -⟩ := (isFieldTheory_iff.1 hZ).2 f g
  obtain ⟨z, rfl⟩ := hπ x
  obtain ⟨r, hr⟩ := scalars_product (C := (Z f).carrier ⊗[ℂ] (Z g).carrier) (AlgHom.id ℂ _)
    Function.surjective_id hf hg z.1
  exact ⟨r, (AlgHom.commutes π r).symm.trans (congrArg π (Subtype.ext hr))⟩

/-- Over the trivial group two points glue to a point. -/
theorem fieldTheory_gluing_point :
    ∀ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ trivialGroup),
      IsFieldTheory Z False → ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
        Function.Bijective (algebraMap ℂ (Z f).carrier) →
          Function.Bijective (algebraMap ℂ (Z g).carrier) →
            Function.Bijective (algebraMap ℂ (Z (f ≫ g)).carrier) := by
  rintro Z hZ M N P f g hf hg
  exact bijective_of_isCompositeAt ((isFieldTheory_iff.1 hZ).2 f g) hf hg
    fun x hx ↦ eq_zero_of_mem_momentIdeal hx

/-- Over the trivial group two points glue to a point through reduced zero loci. -/
theorem reducedFieldTheory_gluing_point :
    ∀ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ trivialGroup),
      IsReducedFieldTheory Z False → ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
        Function.Bijective (algebraMap ℂ (Z f).carrier) →
          Function.Bijective (algebraMap ℂ (Z g).carrier) →
            Function.Bijective (algebraMap ℂ (Z (f ≫ g)).carrier) := by
  rintro Z hZ M N P f g hf hg
  exact bijective_of_isCompositeAt ((isReducedFieldTheory_iff.1 hZ).2 f g) hf hg
    fun x hx ↦ eq_zero_of_mem_radical hf hg hx

/-- An assignment that respects disjoint unions, relabellings, the cylinder and duality need not
respect gluing: points for the bordisms without closed component and no point for the others. -/
theorem exists_not_isFieldTheory :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ trivialGroup,
      IsMonoidalAssignment Z ∧ ¬ IsFieldTheory Z False ∧ ¬ IsReducedFieldTheory Z False := by
  have h₁ : ((closedTest trivialGroup (𝟙 circle)).reindex cylinderEnds).split.IsCotangent := by
    rw [closedTest, componentTest_of_not trivialGroup (not_hasClosedComponent_id circle)]
    exact isCotangent_point cylinderEnds
  have h₂ : Function.Bijective (algebraMap ℂ
      (closedTest trivialGroup (𝟙 (ClosedOrientedManifold.empty 1))).carrier) := by
    rw [closedTest, componentTest_of_not trivialGroup
      (not_hasClosedComponent_id (ClosedOrientedManifold.empty 1))]
    exact Function.bijective_id
  have h₃ : (closedTest trivialGroup twoIncoming).IsCotangentAlong tubeEnds := by
    rw [closedTest, componentTest_of_not trivialGroup (f := twoIncoming) fun h ↦
      (hasComponent_pants_comp_cap (P := fun i o ↦ ¬ (i ∨ o))).1 h (.inl True.intro)]
    exact isCotangent_point tubeEnds
  obtain ⟨hD, hC, hS⟩ := closedTest_discs trivialGroup
  exact ⟨fun {_ _} f ↦ closedTest trivialGroup f, ⟨isCotangentValue_iff.2 h₁, h₂,
    fun f g ↦ isProduct_componentTest _ trivialGroup f g,
    fun f hf g ↦ isomorphic_componentTest _ trivialGroup f hf g _,
    fun _ ↦ isCotangentValue_iff.2 h₃⟩,
    fun h ↦ hS (fieldTheory_gluing_point _ h (Hom.mk disc) (Hom.mk cap) hD hC),
    fun h ↦ hS (reducedFieldTheory_gluing_point _ h (Hom.mk disc) (Hom.mk cap) hD hC)⟩

/-- For the trivial group the point is the value of the disc and of the pair of pants. -/
theorem values_point :
    IsCapValue (G := trivialGroup) (pointTheory trivialGroup) (point' trivialGroup Unit) ∧
      IsPantsValue (G := trivialGroup) (pointTheory trivialGroup) (point' trivialGroup (Fin 3)) :=
  ⟨isomorphic_point _ capEnd, isomorphic_point _ threeCircles⟩

/-- For `symplectic` true the values on the disc and on the pants carry their scalings: where all
bordisms go to the plane of weights `(1, 1)` the plane of weights `(2, 0)` is no value, though it is
one when the scalings are forgotten. -/
theorem values_scaling :
    let Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra (fun _ :
        ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ trivialGroup) True :=
      fun _ ↦ scaledPlane 1 1 rfl
    (IsCapValue Z (scaledPlane 1 1 rfl) ∧ IsPantsValue Z (scaledPlane 1 1 rfl)) ∧
      (¬ IsCapValue Z (scaledPlane 2 0 rfl) ∧ ¬ IsPantsValue Z (scaledPlane 2 0 rfl)) ∧
      IsCapValue (fun f ↦ (Z f).underlying) (scaledPlane 2 0 rfl).underlying ∧
        IsPantsValue (fun f ↦ (Z f).underlying) (scaledPlane 2 0 rfl).underlying :=
  ⟨⟨⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
      ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩,
    ⟨not_isomorphic_scaledPlane, not_isomorphic_scaledPlane⟩,
    isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- The plane is no value of the theory of points on the disc or on the pants. -/
theorem values_not_plane :
    ¬ IsCapValue (G := trivialGroup) (pointTheory trivialGroup) (trivial _ planePoisson) ∧
      ¬ IsPantsValue (G := trivialGroup) (pointTheory trivialGroup) (trivial _ planePoisson) := by
  have key : ∀ f : PoissonPlane.Plane ℂ ≃ₐ[ℂ] ℂ, False := fun f ↦ by
    have h : (MvPolynomial.X 0 : PoissonPlane.Plane ℂ) = algebraMap ℂ _ (f (MvPolynomial.X 0)) :=
      f.injective (f.commutes _).symm
    have := congrArg (MvPolynomial.pderiv (0 : Fin 2)) h
    simp at this
  exact ⟨fun ⟨f, _⟩ ↦ key f, fun ⟨f, _⟩ ↦ key f⟩

/-- For the trivial group the Hamiltonian algebras isomorphic to one whose functions are scalars are
those whose functions are scalars. -/
theorem isomorphic_iff_bijective {α : Type} {U V : HamiltonianAlgebra fun _ : α ↦ trivialGroup}
    (hV : Function.Bijective (algebraMap ℂ V.carrier)) :
    U.Isomorphic V ↔ Function.Bijective (algebraMap ℂ U.carrier) := by
  refine ⟨fun ⟨e, _⟩ => ?_, fun hU => ?_⟩
  · have h : (algebraMap ℂ U.carrier : ℂ → U.carrier) = e.symm ∘ algebraMap ℂ V.carrier :=
      funext fun z => (e.symm.commutes z).symm
    exact h ▸ e.symm.bijective.comp hV
  have hb : ∀ (W : HamiltonianAlgebra fun _ : α ↦ trivialGroup) (a b : ℂ),
      W.poisson.bracket (algebraMap ℂ _ a) (algebraMap ℂ _ b) = 0 := fun W a b => by
    rw [Algebra.algebraMap_eq_smul_one b, map_smul,
      show W.poisson.bracket (algebraMap ℂ _ a) 1 = 0 by simpa using W.poisson.leibniz _ 1 1,
      smul_zero]
  let e : U.carrier ≃ₐ[ℂ] V.carrier := (AlgEquiv.ofBijective (Algebra.ofId ℂ _) hU).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId ℂ _) hV)
  refine isomorphic_iff.2 ⟨e, fun a b => ?_, fun i g a => ?_, fun i ξ => ?_⟩
  · obtain ⟨a, rfl⟩ := hU.2 a
    obtain ⟨b, rfl⟩ := hU.2 b
    rw [hb, map_zero, e.commutes, e.commutes, hb]
  · obtain ⟨a, rfl⟩ := hU.2 a
    rw [AlgHom.commutes, e.commutes, AlgHom.commutes]
  · rw [eq_zero_of_trivialGroup ξ, map_zero, map_zero, map_zero]

/-- The smallest example, said in full: for the group whose functions are the scalars there is a
theory of either kind that respects duality and whose values are the scalars, and a Hamiltonian
algebra is its value on the disc exactly when its functions are the scalars. -/
theorem exists_scalar_theory :
    ∃ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      Function.Bijective (algebraMap ℂ G.functions) ∧ IsFieldTheory Z ∧
      IsReducedFieldTheory Z ∧
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        Function.Bijective (algebraMap ℂ (Z f).carrier)) ∧
      ∀ U : HamiltonianAlgebra fun _ : Unit ↦ G,
        IsCapValue Z U ↔ Function.Bijective (algebraMap ℂ U.carrier) :=
  ⟨trivialGroup, pointTheory trivialGroup, Function.bijective_id, isFieldTheory_point,
    isReducedFieldTheory_point, fun _ => Function.bijective_id,
    fun _ => isomorphic_iff_bijective Function.bijective_id⟩

/-- A closed disc has genus zero. -/
theorem genus_of_homeomorph {V : BordismB (ClosedOrientedManifold.empty 1) circle}
    (e : V.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    ConnectedSpace V.carrier ∧ ∀ c, genus V c = 0 := by
  have hα : ∀ α : Bruschlinsky.H1 V.carrier, α = 0 := Bruschlinsky.eq_zero_of_range_eq_closedBall
    ⟨fun x ↦ (e x : ℂ), by fun_prop⟩ (Subtype.val_injective.comp e.injective)
    (Set.ext fun z ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩)
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected ⟨0, by simp⟩)
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, fun c ↦ ?_⟩
  rw [genus, genusModule_eq_bot V (eq_bot_iff.2 fun α _ ↦ (Submodule.mem_bot ℤ).2 (hα α)) c,
    finrank_bot]

/-- Every disc from the empty manifold to the circle is equivalent to the standard one. -/
theorem equiv_disc_of_homeomorph {V : BordismB (ClosedOrientedManifold.empty 1) circle}
    (e : V.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) : V.Equiv disc := by
  obtain ⟨f⟩ := nonempty_homeomorph_disc
  obtain ⟨_, h⟩ := genus_of_homeomorph e
  obtain ⟨_, h'⟩ := genus_of_homeomorph f
  exact equiv_of_genus_eq V disc fun c c' ↦ by rw [h, h']

/-- The value on the disc may be read on every bordism from the circle to the empty manifold that is
a closed disc, so the choice of the disc does not matter. -/
theorem capValue_disc :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (U : HamiltonianAlgebra fun _ : Unit ↦ G)
      (V : BordismB circle (ClosedOrientedManifold.empty 1)),
      Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) →
        (IsCapValue Z U ↔ U.IsIsomorphicAlong (Z (Hom.mk V)) capEnd) := by
  intro G Z U V ⟨e⟩
  have h : V.Equiv cap := reverse_equiv_reverse_iff.1
    ((reverse_reverse disc).symm ▸ equiv_disc_of_homeomorph (V := V.reverse) e)
  rw [Hom.mk_eq_mk h]
  rfl

/-- In particular the closed unit disc of the plane gives it. -/
theorem capValue_planarDisc :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (U : HamiltonianAlgebra fun _ : Unit ↦ G),
      IsCapValue Z U ↔ U.IsIsomorphicAlong (Z (Hom.mk planarDisc.reverse)) capEnd := by
  intro G Z U
  have h : IsStandardDisc planarDisc planarDiscVal :=
    ⟨⟨injective_planarDiscVal, contMDiff_planarDiscVal, contMDiffAt_of_planarDiscVal_comp,
      preserves_planarDiscVal⟩, range_planarDiscVal, planarDiscVal_outCollar⟩
  rw [Hom.mk_eq_mk (reverse_equiv_reverse_iff.2 h.equiv_disc)]
  rfl

/-- The value on the three-holed sphere may be read on every pair of pants and every disc with the
standard models, so their choice does not matter. -/
theorem pantsValue_standardPants :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ G) (P P' : BordismB (circle.sum circle) circle)
      (V : BordismB circle (ClosedOrientedManifold.empty 1)) (ι : P.carrier → ℂ)
      (ι' : P'.carrier → ℂ) (κ : V.carrier → ℂ),
      IsStandardPants P ι → IsStandardPants P' ι' → IsStandardDisc V.reverse κ →
        (IsPantsValue Z W ↔ W.IsIsomorphicAlong
          (Z ((Hom.tensor (Hom.mk P) (𝟙 circle) ≫ Hom.mk P') ≫ Hom.mk V)) threeCircles) := by
  intro G Z W P P' V ι ι' κ hP hP' hV
  have he : V.Equiv cap :=
    reverse_equiv_reverse_iff.1 ((reverse_reverse disc).symm ▸ hV.equiv_disc)
  rw [Hom.mk_eq_mk he, Hom.mk_eq_mk hP.equiv_pants, Hom.mk_eq_mk hP'.equiv_pants]
  rfl

/-- A space with one component is connected. -/
theorem connectedSpace_of_unique {X : Type} [TopologicalSpace X] (h : Unique (ConnectedComponents X)) :
    ConnectedSpace X := by
  obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe h.default
  exact connectedSpace_iff_connectedComponent.2 ⟨x, Set.eq_univ_of_forall fun y ↦
    ConnectedComponents.coe_eq_coe'.1 ((h.eq_default _).trans (h.eq_default _).symm)⟩

/-- Two connected surfaces of genus zero with the same incoming circles and no outgoing one are the
same bordism. -/
theorem mk_eq_mk_of_genusZero {M : ClosedOrientedManifold 1}
    {V V' : BordismB M (ClosedOrientedManifold.empty 1)} (hV : ConnectedSpace V.carrier)
    (hV' : ConnectedSpace V'.carrier) (h : ∀ c, genus V c = 0) (h' : ∀ c, genus V' c = 0) :
    Hom.mk V = Hom.mk V' := by
  refine Hom.mk_eq_mk (reverse_equiv_reverse_iff.1 ?_)
  have : ConnectedSpace V.reverse.carrier := hV
  have : ConnectedSpace V'.reverse.carrier := hV'
  exact equiv_of_genus_eq V.reverse V'.reverse fun c c' ↦ (BordismB.genus_reverse V c).trans
    ((h c).trans ((BordismB.genus_reverse V' c').trans (h' c')).symm)

/-- The value on the pants may be read on every connected surface of genus zero with three incoming
circles and no outgoing one, so the choice of the pair of pants does not matter. -/
theorem pantsValue_genusZero :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ G)
      (V : BordismB ((circle.sum circle).sum circle) (ClosedOrientedManifold.empty 1)),
      ConnectedSpace V.carrier → (∀ c, genus V c = 0) →
        (IsPantsValue Z W ↔ W.IsIsomorphicAlong (Z (Hom.mk V)) threeCircles) := by
  intro G Z W V hV hg
  obtain ⟨V', hu, he, hg'⟩ := BordismB.exists_rep_threeIncoming
  rw [mk_eq_mk_of_genusZero hV (connectedSpace_of_unique hu) hg fun c ↦ hu.eq_default c ▸ hg', he]
  rfl

/-- The law of duality may be read on every connected surface of genus zero with two incoming circles
and no outgoing one. -/
theorem fieldTheory_duality_genusZero :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (V : BordismB (circle.sum circle) (ClosedOrientedManifold.empty 1)),
      ConnectedSpace V.carrier → (∀ c, genus V c = 0) →
        (IsFieldTheory Z ↔ IsFieldTheory Z False ∧ (Z (Hom.mk V)).IsCotangentAlong tubeEnds) := by
  intro G Z V hV hg
  obtain ⟨V', hu, he, hg'⟩ := BordismB.exists_rep_twoIncoming
  rw [mk_eq_mk_of_genusZero hV (connectedSpace_of_unique hu) hg fun c ↦ hu.eq_default c ▸ hg', he]
  exact (fieldTheory_duality G Z).1

/-- The value on the pants may be read with the last two circles joined first. -/
theorem pantsValue_rightBracketing :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ G),
      IsPantsValue Z W ↔ W.IsIsomorphicAlong (Z (Hom.comp
        (Hom.ofDiffeo (ClosedOrientedManifold.sumAssoc circle circle circle)
          (ClosedOrientedManifold.preserves_sumAssoc circle circle circle))
        (Hom.comp (Hom.tensor (𝟙 circle) (Hom.mk pants))
          (Hom.comp (Hom.mk pants) (Hom.mk cap))))) threeCircles := by
  intro G Z W
  rw [← threeIncoming_eq_rightBracketing]
  rfl

/-- The three circles are incoming and are numbered from left to right. -/
theorem threeCircles_values :
    threeCircles 0 = .inl (componentsInl (circle.sum circle) circle
        (componentsInl circle circle (circleComponent ()))) ∧
      threeCircles 1 = .inl (componentsInl (circle.sum circle) circle
        (componentsInr circle circle (circleComponent ()))) ∧
      threeCircles 2 = .inl (componentsInr (circle.sum circle) circle (circleComponent ())) :=
  ⟨rfl, rfl, rfl⟩

/-- The factors `0`, `1`, `2` of the value on the pants go with the circles from left to right. -/
theorem pantsValue_numbering :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ G) (v : Fin 3 ≃ _),
      v 0 = .inl (componentsInl (circle.sum circle) circle
          (componentsInl circle circle (circleComponent ()))) →
        v 1 = .inl (componentsInl (circle.sum circle) circle
          (componentsInr circle circle (circleComponent ()))) →
        v 2 = .inl (componentsInr (circle.sum circle) circle (circleComponent ())) →
          (IsPantsValue Z W ↔ W.IsIsomorphicAlong (Z threeIncoming) v) := by
  intro G Z W v h0 h1 h2
  obtain ⟨e0, e1, e2⟩ := threeCircles_values
  obtain rfl : v = threeCircles := Equiv.ext fun i ↦ by
    fin_cases i
    exacts [h0.trans e0.symm, h1.trans e1.symm, h2.trans e2.symm]
  rfl

/-- The commutativity axiom: the value on the pants is symmetric in its three circles. -/
theorem pantsValue_symmetric :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ G) (σ : Equiv.Perm (Fin 3)),
      IsMonoidalAssignment Z False → IsPantsValue Z W → W.Isomorphic (W.reindex σ) :=
  fun _ _ _ σ hZ hW ↦ hZ.pants_symm hW σ

/-- Identities are units and gluing is associative in a theory of either kind: gluing a triple of
bordisms in either order gives the value of the whole. -/
theorem fieldTheory_category_laws :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsFieldTheory Z False → ∀ {M N P Q : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P)
        (h : P ⟶ Q),
        IsComposite (Z (𝟙 M)).split (Z f).split (Z f).split ∧
          IsComposite (Z f).split (Z (𝟙 N)).split (Z f).split ∧
            ∃ T, IsComposite (Z (f ≫ g)).split (Z h).split T ∧
              IsComposite (Z f).split (Z (g ≫ h)).split T := by
  rintro G Z hZ M N P Q f g h
  replace hZ := isFieldTheory_iff.1 hZ
  have h1 := hZ.2 (𝟙 M) f
  have h2 := hZ.2 f (𝟙 N)
  rw [Category.id_comp] at h1
  rw [Category.comp_id] at h2
  refine ⟨h1, h2, _, hZ.2 (f ≫ g) h, ?_⟩
  rw [Category.assoc]
  exact hZ.2 f (g ≫ h)

/-- The same through reduced zero loci. -/
theorem reducedFieldTheory_category_laws :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsReducedFieldTheory Z False → ∀ {M N P Q : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P)
        (h : P ⟶ Q),
        IsReducedComposite (Z (𝟙 M)).split (Z f).split (Z f).split ∧
          IsReducedComposite (Z f).split (Z (𝟙 N)).split (Z f).split ∧
            ∃ T, IsReducedComposite (Z (f ≫ g)).split (Z h).split T ∧
              IsReducedComposite (Z f).split (Z (g ≫ h)).split T := by
  rintro G Z hZ M N P Q f g h
  replace hZ := isReducedFieldTheory_iff.1 hZ
  have h1 := hZ.2 (𝟙 M) f
  have h2 := hZ.2 f (𝟙 N)
  rw [Category.id_comp] at h1
  rw [Category.comp_id] at h2
  refine ⟨h1, h2, _, hZ.2 (f ≫ g) h, ?_⟩
  rw [Category.assoc]
  exact hZ.2 f (g ≫ h)

/-- The identity of a disjoint union goes to the product of the values of the identities, so for
two circles to the product of two copies of `T*G`. -/
theorem fieldTheory_identity_sum :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsFieldTheory Z False ∨ IsReducedFieldTheory Z False → ∀ M M' : ClosedOrientedManifold 1,
        IsProduct (p := Sum.map (componentsInl M M') (componentsInl M M'))
            (q := Sum.map (componentsInr M M') (componentsInr M M'))
            (Z (𝟙 M)) (Z (𝟙 M')) (Z (𝟙 (M.sum M'))) ∧
          ((Z (𝟙 circle)).reindex cylinderEnds).split.IsCotangent := by
  intro G Z h M M'
  have hm : IsMonoidalAssignment Z False := h.elim (·.1) (·.1)
  have he : Hom.tensor (𝟙 M) (𝟙 M') = 𝟙 (M.sum M') := Hom.id_tensor_id M M'
  exact ⟨he ▸ hm.2.2.1 (𝟙 M) (𝟙 M'), isCotangentValue_iff.1 hm.1⟩

/-- The values of a theory through reduced zero loci are reduced. -/
theorem reducedFieldTheory_isReduced :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsReducedFieldTheory Z False → ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        IsReduced (Z f).carrier :=
  fun _ _ hZ _ _ f ↦ hZ.isReduced f

/-- When the moment fibres of the values are varieties the two kinds of theory agree. -/
theorem fieldTheory_iff_reduced :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      (∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
        (momentIdeal (Z f).split (Z g).split).IsRadical) →
        (IsFieldTheory Z False ↔ IsReducedFieldTheory Z False) :=
  fun _ _ h ↦ isFieldTheory_iff_isReducedFieldTheory h

/-- The circle beside the empty manifold. -/
abbrev circleAlone : ClosedOrientedManifold 1 := circle.sum (ClosedOrientedManifold.empty 1)

open HopfAlgebra FurtherNotions.HamiltonianTorus in
/-- In every field theory of a connected reductive group the closed torus goes to the symplectic
quotient of `T*G` by the adjoint action: the functions on `T*G` fixed by conjugation, modulo the
ideal of its moment map, with the induced bracket. -/
theorem fieldTheory_torus :
    ∀ (G : ComplexAlgebraicGroup) [ConnectedSpace (PrimeSpectrum G.functions)]
      (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G),
      IsReductive ℂ G.functions → IsFieldTheory Z False →
      ∃ (T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G) (S : Subalgebra ℂ T.carrier)
        (π : S →ₐ[ℂ] (Z closedTorus).carrier), T.split.IsCotangent ∧
        (∀ x, x ∈ S ↔ ∀ g, (T.action (.inr ())).act g ((T.action (.inl ())).act g x) = x) ∧
        Function.Surjective π ∧
        (∀ x, π x = 0 ↔ (x : T.carrier) ∈ Ideal.span (Set.range fun ξ ↦
          (T.action (.inr ())).comoment ξ + (T.action (.inl ())).comoment ξ)) ∧
        ∀ x y : S, ∃ r : S, (r : T.carrier) = T.poisson.bracket x y ∧
          π r = (Z closedTorus).poisson.bracket (π x) (π y) := by
  intro G _ Z hG hZ
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, hT, e, π, hπ⟩ := exists_isReduction_closedTorus hμ hZ
  refine ⟨T, _, π, hT, fun x ↦ ?_, hπ.isInvariantQuotient.1, fun x ↦ ?_, hπ.bracket⟩
  · exact GarsideBaxter.MooreTachikawa.mem_pairInvariants.trans ⟨fun h ↦ h (), fun h _ ↦ h⟩
  · refine (hπ.isInvariantQuotient.2 x).trans (iff_of_eq (congrArg
      (fun s ↦ (x : T.carrier) ∈ Ideal.span s) (Prod.snd_surjective.range_comp fun ξ ↦
        (T.action (.inr ())).comoment ξ + (T.action (.inl ())).comoment ξ)))

/-- The capping axiom: the value of the disc out of the circle, beside `T*G`, composed with that of
the reversed pair of pants gives `T*G`. -/
theorem fieldTheory_capping :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (U : HamiltonianAlgebra fun _ : Unit ↦ G), IsFieldTheory Z False → IsCapValue Z U →
      ∃ (X : HamiltonianAlgebra fun _ : ConnectedComponents (circle.sum circle).carrier ⊕
            ConnectedComponents circleAlone.carrier ↦ G)
        (T : HamiltonianAlgebra fun _ : ConnectedComponents circle.carrier ⊕
            ConnectedComponents circleAlone.carrier ↦ G)
        (e : Unit ⊕ Unit ≃ ConnectedComponents circle.carrier ⊕
            ConnectedComponents circleAlone.carrier),
        IsProduct (K := fun _ ↦ G)
            (p := Sum.map (componentsInl circle circle)
              (componentsInl circle (ClosedOrientedManifold.empty 1)))
            (q := Sum.map (componentsInr circle circle)
              (componentsInr circle (ClosedOrientedManifold.empty 1)))
            (Z (𝟙 circle)) (U.reindex capEnd.symm) X ∧
          IsComposite (Z (Hom.mk copants)).split X.split T.split ∧
          e (.inl ()) = .inl (circleComponent ()) ∧ (T.reindex e).split.IsCotangent := by
  intro G Z U hZ hU
  obtain ⟨e, he, -, hT⟩ := hZ.1.exists_cotangent_rightUnitor_inv
  refine ⟨Z (Hom.tensor (𝟙 circle) (Hom.mk cap)), _, e, (hZ.1.2.2.1 (𝟙 circle)
    (Hom.mk cap)).congr_right (GarsideBaxter.MooreTachikawa.isomorphic_symm
      hU.isomorphic_reindex_symm), ?_, he, hT⟩
  exact Eq.mp (congrArg (fun f ↦ IsComposite (Z (Hom.mk copants)).split
    (Z (Hom.tensor (𝟙 circle) (Hom.mk cap))).split (Z f).split) mk_copants_comp_whiskerLeft_mk_cap)
      ((isFieldTheory_iff.1 hZ).2 (Hom.mk copants) (Hom.tensor (𝟙 circle) (Hom.mk cap)))

/-- The same through reduced zero loci. -/
theorem capValue_capping :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (U : HamiltonianAlgebra fun _ : Unit ↦ G), IsReducedFieldTheory Z False → IsCapValue Z U →
      ∃ (X : HamiltonianAlgebra fun _ : ConnectedComponents (circle.sum circle).carrier ⊕
            ConnectedComponents circleAlone.carrier ↦ G)
        (T : HamiltonianAlgebra fun _ : ConnectedComponents circle.carrier ⊕
            ConnectedComponents circleAlone.carrier ↦ G)
        (e : Unit ⊕ Unit ≃ ConnectedComponents circle.carrier ⊕
            ConnectedComponents circleAlone.carrier),
        IsProduct (K := fun _ ↦ G)
            (p := Sum.map (componentsInl circle circle)
              (componentsInl circle (ClosedOrientedManifold.empty 1)))
            (q := Sum.map (componentsInr circle circle)
              (componentsInr circle (ClosedOrientedManifold.empty 1)))
            (Z (𝟙 circle)) (U.reindex capEnd.symm) X ∧
          IsReducedComposite (Z (Hom.mk copants)).split X.split T.split ∧
          e (.inl ()) = .inl (circleComponent ()) ∧ (T.reindex e).split.IsCotangent :=
  fun _ _ _ hZ hU ↦ hZ.capping hU

/-- The two discs correspond by duality: the value of the disc into the circle, beside `T*G`,
glued to the tube with both circles incoming gives the value of the disc out of the circle. -/
theorem discValue_duality :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (D U : HamiltonianAlgebra fun _ : Unit ↦ G),
      IsReducedFieldTheory Z False → D.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary →
      IsCapValue Z U →
      ∃ (X : HamiltonianAlgebra fun _ : ConnectedComponents circleAlone.carrier ⊕
            ConnectedComponents (circle.sum circle).carrier ↦ G)
        (T : HamiltonianAlgebra fun _ : ConnectedComponents circleAlone.carrier ⊕
            ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ↦ G)
        (e : Unit ≃ ConnectedComponents circleAlone.carrier ⊕
            ConnectedComponents (ClosedOrientedManifold.empty 1).carrier),
        IsProduct (K := fun _ ↦ G)
            (p := Sum.map (componentsInl circle (ClosedOrientedManifold.empty 1))
              (componentsInl circle circle))
            (q := Sum.map (componentsInr circle (ClosedOrientedManifold.empty 1))
              (componentsInr circle circle))
            (Z (𝟙 circle)) (D.reindex discBoundary.symm) X ∧
          IsReducedComposite X.split (Z twoIncoming).split T.split ∧
          U.IsIsomorphicAlong T e :=
  fun _ _ _ _ hZ hD hU ↦ hZ.cap_of_disc hD hU

/-- In a theory of a connected semisimple group that respects duality the disc has the same value
with its circle outgoing and with its circle incoming. -/
theorem discValue_iff_capValue :
    ∀ (G : ComplexAlgebraicGroup) [ConnectedSpace (PrimeSpectrum G.functions)]
      [LieAlgebra.IsSemisimple ℂ G.LieAlg] (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
      (D : HamiltonianAlgebra fun _ : Unit ↦ G), IsReducedFieldTheory Z →
        (D.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary ↔ IsCapValue Z D) := by
  intro G _ _ Z D hZ
  have := HopfAlgebra.smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨μ, hμ⟩ := (HopfAlgebra.isReductive_of_isSemisimple (k := ℂ)
    (H := G.functions)).exists_isNormalizedIntegral
  exact hZ.isIsomorphicAlong_disc_iff hμ

open ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa in
/-- The example of `A₁`: a theory of holomorphic symplectic varieties for `SL₂` that respects
duality, with `G` times the slice on the disc and `ℂ² ⊗ ℂ² ⊗ ℂ²` on the three-holed sphere. -/
theorem specialLinear_two_theory :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          specialLinear 2)
      (U : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 2),
      IsReducedFieldTheory Z ∧
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        (Z f).poisson.IsHolomorphicSymplecticVariety) ∧
      IsSliceBundle (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) U ∧
      IsCapValue Z U ∧ IsPantsValue Z W ∧ W.Isomorphic GarsideBaxter.MooreTachikawa.pants := by
  obtain ⟨Z, U, W, hZ, hS, hU, hC, -, hW, hP⟩ := exists_theory_values_specialLinear_two
  exact ⟨Z, U, W, hZ, hS, hU, hC, hW, hP⟩

open ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa MvPolynomial HopfAlgebra in
/-- The value on the three-holed sphere for `SL₂`, said in full.  Its functions are the polynomials
in the coordinates `x_u` of `ℂ² ⊗ ℂ² ⊗ ℂ²`, one for each `u : Fin 3 → Fin 2`; the bracket of two of
them is a product of three values of the area form; and a matrix of the `r`-th factor acts on the
`r`-th index by its inverse, the adjugate. -/
theorem specialLinear_two_pants_value :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          specialLinear 2)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 2)
      (e : MvPolynomial (Fin 3 → Fin 2) ℂ ≃ₐ[ℂ] W.carrier),
      IsReducedFieldTheory Z ∧ IsPantsValue Z W ∧
      (∀ u w, W.poisson.bracket (e (X u)) (e (X w)) =
        algebraMap ℂ W.carrier (∏ r, (!![0, 1; -1, 0] : Matrix _ _ ℂ) (u r) (w r))) ∧
      ∀ (r : Fin 3) (g : (specialLinear 2).Point) (u : Fin 3 → Fin 2),
        (W.action r).act g (e (X u)) =
          ∑ k, (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate (u r) k •
            e (X (Function.update u r k)) := by
  obtain ⟨Z, -, W, hZ, -, -, -, -, hW, hP⟩ := exists_theory_values_specialLinear_two
  refine ⟨Z, pants, AlgEquiv.refl, hZ, ?_, fun u w => ?_, fun r g u => ?_⟩
  · unfold IsPantsValue IsIsomorphicAlong at hW ⊢
    exact isomorphic_trans (isomorphic_symm hP) hW
  · exact pants_bracket_X u w
  · exact pants_act_X r g u

/-- The associativity axiom for a connected reductive group: in a theory that respects duality two
copies of the value on the three-holed sphere have a composite along one circle, and every composite
of them is symmetric in the four other circles. -/
theorem pantsValue_associative :
    ∀ (G : ComplexAlgebraicGroup) [ConnectedSpace (PrimeSpectrum G.functions)]
      (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          G)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ G),
      HopfAlgebra.IsReductive ℂ G.functions → Algebra.FiniteType ℂ W.carrier →
      IsReducedFieldTheory Z → IsPantsValue Z W →
      let C (Q : HamiltonianAlgebra fun _ : Fin 4 ↦ G) : Prop :=
        IsReducedComposite (W.reindex (finSumFinEquiv (m := 2) (n := 1))).split
          (W.reindex (finSumFinEquiv (m := 1) (n := 2))).split
          (Q.reindex (finSumFinEquiv (m := 2) (n := 2))).split
      (∃ Q, C Q) ∧ ∀ Q, C Q → ∀ σ : Equiv.Perm (Fin 4), Q.Isomorphic (Q.reindex σ) := by
  intro G _ Z W hG _ hZ hW
  have := HopfAlgebra.smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  exact hZ.pants_associative hμ hW

open ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa in
/-- The associativity axiom for `SL₂`: on two copies of the value of the three-holed sphere composed
along one circle the permutations of the four other circles act. -/
theorem specialLinear_two_pants_associative :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          specialLinear 2)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 2)
      (Q : HamiltonianAlgebra fun _ : Fin 4 ↦ specialLinear 2),
      IsReducedFieldTheory Z ∧ IsPantsValue Z W ∧ Q.IsSymmetric ∧
        IsReducedComposite (W.reindex (finSumFinEquiv (m := 2) (n := 1))).split
          (W.reindex (finSumFinEquiv (m := 1) (n := 2))).split
          (Q.reindex (finSumFinEquiv (m := 2) (n := 2))).split := by
  obtain ⟨Z, -, W, hZ, -, -, -, -, hW, hP⟩ := exists_theory_values_specialLinear_two
  have : Algebra.Smooth ℂ (specialLinear 2).functions := SlTwo.smooth_functions
  have := finiteType_pants
  have := isReduced_pants
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 2
  obtain ⟨Q, hQ⟩ := exists_isContraction (X := GarsideBaxter.MooreTachikawa.prod
    GarsideBaxter.MooreTachikawa.pants GarsideBaxter.MooreTachikawa.pants)
    (i := fun _ : Unit ↦ Sum.inl 2) (j := fun _ ↦ Sum.inr 0)
    (e := ![Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2]) (by decide)
  refine ⟨Z, GarsideBaxter.MooreTachikawa.pants, Q, hZ, ?_, pantsPair_isSymmetric hQ, ?_⟩
  · unfold IsPantsValue IsIsomorphicAlong at hW ⊢
    exact isomorphic_trans (isomorphic_symm hP) hW
  · have hT : HasTameCover GarsideBaxter.MooreTachikawa.pants :=
      isTame_pants.hasTameCover isHolonomic_pants
    have h := (hQ.reindex (finSumFinEquiv (m := 2) (n := 2))).comp_equiv
      (Equiv.equivPUnit (Fin 1))
    refine IsContraction.isReducedComposite hμ (fun x hx y hy ↦
      ((hT.reindex _).prod hμ (hT.reindex _)).bracket_mem_radical hμ ?_ hx hy) ?_
    · decide
    · refine IsContraction.of_isomorphic_source ((isContraction_reindex_iff
        (X := GarsideBaxter.MooreTachikawa.prod GarsideBaxter.MooreTachikawa.pants
          GarsideBaxter.MooreTachikawa.pants) (finSumFinEquiv.sumCongr finSumFinEquiv)).2 ?_)
        (isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun c _ _ ↦ by rcases c with c | c <;> rfl,
          fun c _ ↦ by rcases c with c | c <;> rfl⟩)
      convert h using 1 <;> funext k <;> revert k <;> decide

open ComplexAlgebraicGroup Supplements.MooreTachikawa FurtherTheorems.MooreTachikawa in
/-- The values of the theory for `SL₂` are symplectic varieties with scaling.  The disc goes to `G`
times the slice and the three-holed sphere to `ℂ² ⊗ ℂ² ⊗ ℂ²`, with the scaling under which the
coordinates have weight one. -/
theorem specialLinear_two_scaled_values :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ specialLinear 2)
        True) (U : HamiltonianAlgebra (fun _ : Unit ↦ specialLinear 2) True)
      (W : HamiltonianAlgebra (fun _ : Fin 3 ↦ specialLinear 2) True)
      (e : MvPolynomial (Fin 3 → Fin 2) ℂ ≃ₐ[ℂ] W.carrier),
      IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) ∧
      IsSliceBundle (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) U.underlying ∧
      IsCapValue Z U ∧ IsPantsValue Z W ∧
      ∀ t u, (W.scaling ⟨⟩).act t (e (.X u)) = t (LaurentPolynomial.T 1) • e (.X u) := by
  obtain ⟨Z, hZ, hC, -, hP⟩ := exists_scaled_theory_specialLinear_two
  exact ⟨Z, capVariety, trinionVariety, AlgEquiv.refl, hZ, isSliceBundle_capVariety, hC, hP,
    fun t u ↦ SlTwoTrinion.scaling_act t (SlTwoTrinion.var_mem u)⟩

/-- The value on the pants for `SL₂` has dimension `3 · 3 - 1`. -/
theorem specialLinear_two_pants_dimension :
    ringKrullDim GarsideBaxter.MooreTachikawa.pants.carrier = 8 :=
  GarsideBaxter.MooreTachikawa.ringKrullDim_pants

open GarsideBaxter.MooreTachikawa in
/-- The quadratic invariants of its three moment maps agree at every point. -/
theorem specialLinear_two_pants_moments
    (χ : GarsideBaxter.MooreTachikawa.pants.carrier →ₐ[ℂ] ℂ) (r : Fin 3) :
    χ ((GarsideBaxter.MooreTachikawa.pants.action r).comoment _root_.SlTwo.tangentH) ^ 2 +
        4 * (χ ((GarsideBaxter.MooreTachikawa.pants.action r).comoment _root_.SlTwo.tangentE) *
          χ ((GarsideBaxter.MooreTachikawa.pants.action r).comoment _root_.SlTwo.tangentF)) =
      χ ((GarsideBaxter.MooreTachikawa.pants.action 2).comoment _root_.SlTwo.tangentH) ^ 2 +
        4 * (χ ((GarsideBaxter.MooreTachikawa.pants.action 2).comoment _root_.SlTwo.tangentE) *
          χ ((GarsideBaxter.MooreTachikawa.pants.action 2).comoment _root_.SlTwo.tangentF)) :=
  pants_casimir_eq χ r

/-- For symplectic varieties with scaling the two kinds of theory are the same. -/
theorem symplecticTheory_iff :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
        True) (dual : Prop), IsFieldTheory Z dual ↔ IsReducedFieldTheory Z dual :=
  fun _ _ _ ↦ and_congr_right fun _ ↦ ⟨fun h _ _ _ f g ↦ (h f g).1 ⟨⟩,
    fun h _ _ _ f g ↦ ⟨fun _ ↦ h f g, fun h' ↦ (h' ⟨⟩).elim⟩⟩

/-- When the scalings are forgotten a theory of symplectic varieties is one of Hamiltonian schemes,
and its values are holomorphic symplectic. -/
theorem symplecticTheory_underlying :
    ∀ (G : ComplexAlgebraicGroup) (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
        True) (dual : Prop), IsFieldTheory Z dual →
      IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) dual ∧
        ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
          (Z f).poisson.IsHolomorphicSymplecticVariety := by
  intro G Z dual hZ
  obtain ⟨⟨⟨e, he, -⟩, hp, hprod, hsymm, hdual⟩, hcomp⟩ := (symplecticTheory_iff G Z dual).1 hZ
  refine ⟨isReducedFieldTheory_iff.2 ⟨⟨⟨e, he, fun h ↦ h.elim⟩, hp, fun f g ↦ ?_, fun f hf g ↦ ?_,
    fun hd ↦ ?_⟩, fun f g ↦ ?_⟩, fun f ↦ (Z f).isSymplectic ⟨⟩⟩
  · obtain ⟨hpq, e, h₁, h₂, h₃, h₄, h₅, -⟩ := hprod f g
    exact ⟨hpq, e, h₁, h₂, h₃, h₄, h₅, fun h ↦ h.elim⟩
  · obtain ⟨e, h₁, h₂, h₃, -⟩ := hsymm f hf g
    exact ⟨e, h₁, h₂, h₃, fun h ↦ h.elim⟩
  · obtain ⟨e', he', -⟩ := hdual hd
    exact ⟨e', he', fun h ↦ h.elim⟩
  · exact Supplements.Hamiltonian.isSymplecticComposite_underlying (hcomp f g)

/-- The value on a composite is determined by the values on the two bordisms, with its scaling. -/
theorem symplecticTheory_gluing :
    ∀ (G : ComplexAlgebraicGroup) (Z Z' : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
        True), IsFieldTheory Z False → IsFieldTheory Z' False →
      ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P), (Z f).Isomorphic (Z' f) →
        (Z g).Isomorphic (Z' g) → (Z (f ≫ g)).Isomorphic (Z' (f ≫ g)) := by
  intro G Z Z' hZ hZ' M N P f g hf hg
  have hs : ∀ {ι κ : Type} {X Y : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True},
      X.Isomorphic Y ↔ X.split.Isomorphic Y.split := fun {ι κ X Y} ↦
    exists_congr fun e ↦ and_congr_right fun _ ↦ and_congr (by rw [Sum.forall, Sum.forall]; rfl)
      (and_congr_left fun _ ↦ by rw [Sum.forall, Sum.forall]; rfl)
  exact hs.2 (((hZ.2 f g).1 ⟨⟩).isomorphic (hs.1 hf) (hs.1 hg) ((hZ'.2 f g).1 ⟨⟩))

open ComplexAlgebraicGroup FurtherTheorems.MooreTachikawa StatementNotions in
/-- The value on the cylinder is determined with its scaling: every group has a cotangent bundle,
and only one up to isomorphisms that commute with `ℂ^×`. -/
theorem cotangentValue_unique :
    ∀ G : ComplexAlgebraicGroup,
      (∃ T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G) True,
        T.IsCotangentValue) ∧
      ∀ T T' : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G) True,
        T.IsCotangentValue → T'.IsCotangentValue → T.Isomorphic T' := by
  intro G
  have := HopfAlgebra.smooth_of_charZero (k := ℂ) (H := G.functions)
  refine ⟨?_, fun T T' ⟨e, h, hs⟩ ⟨e', h', hs'⟩ ↦ ?_⟩
  · obtain ⟨C, e, he⟩ := Correspondence.exists_isCotangent G
    exact ⟨C.toVariety, e, ⟨he.bracket_base, he.bracket_fibre_base, he.bracket_fibre,
      he.source_base, he.source_fibre, he.target_base, he.target_fibre, he.source_comoment,
      he.target_comoment⟩, fun _ ↦ he.scaling_base⟩
  · have hf : ∀ {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G) True} {e},
        T.underlying.IsCotangentTrivialization e → ∀ i t η, (T.scaling i).act t
          (e (fibreFunction η)) = t (LaurentPolynomial.T 2) • e (fibreFunction η) := by
      intro T e h i t η
      have hm := T.scale_comoment i (.inr ()) t η
      rwa [show (T.action (.inr ())).comoment η = -e (fibreFunction η) from h.comoment_right η,
        map_neg, smul_neg, neg_inj] at hm
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := isomorphic_of_isCotangentTrivialization h h'
    refine ⟨e.symm.trans e', h₁, Sum.rec (fun _ ↦ h₂) fun _ ↦ h₃, Sum.rec (fun _ ↦ h₄) fun _ ↦ h₅,
      fun i t ↦ DFunLike.congr_fun (FurtherTheorems.MooreTachikawa.algHom_ext e
        (F := (e.symm.trans e').toAlgHom.comp ((T.scaling i).act t))
        (F' := ((T'.scaling i).act t).comp (e.symm.trans e').toAlgHom) (fun f ↦ ?_) fun η ↦ ?_)⟩
    · simp [hs i t f, hs' i t f]
    · simp [hf h i t η, hf h' i t η]

/-- The group with two elements has a field theory in symplectic varieties with scaling that
respects duality.  The discs and the three-holed sphere go to two points, exchanged by every copy of
the group. -/
theorem twoElements_symplecticTheory :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ two) True,
      IsFieldTheory Z ∧ IsReducedFieldTheory Z ∧ IsCapValue Z (scaledTranslations Unit) ∧
        IsPantsValue Z (scaledTranslations (Fin 3)) := by
  obtain ⟨Z, hZ, hC, -, hP⟩ := exists_symplecticTheory_two
  exact ⟨Z, (symplecticTheory_iff two Z True).2 hZ, hZ, hC, hP⟩

end HamiltonianFieldTheorySanity

end
