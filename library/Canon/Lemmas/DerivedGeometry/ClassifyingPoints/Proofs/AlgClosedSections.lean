import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteCoverings
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Sections of a classifying stack over an algebraically closed field are trivial

A point of a classifying stack over the ground field is trivial over an étale covering of the
field, and over an algebraically closed field such a covering has a rational point. As the ground
field is initial among animated algebras, two sections of the stack are then homotopic.

## Main results

* `DerivedGeometry.areNaturallyEquivalentOver_const_trivialTorsor`: points over the ground field.
* `DerivedGeometry.areNaturallyEquivalentOver_classifying_sections`: sections.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- A faithfully flat algebra of finite type over an algebraically closed field has a rational
point. -/
theorem nonempty_hom_of_faithfullyFlat_of_finiteType [IsAlgClosed k] {S : CommAlgCat.{u} k}
    (φ : CommAlgCat.of k k ⟶ S) (hflat : φ.hom.toRingHom.FaithfullyFlat)
    (hfin : φ.hom.toRingHom.FiniteType) : Nonempty (S ⟶ CommAlgCat.of k k) := by
  have hφ : φ.hom.toRingHom = algebraMap k S := RingHom.ext φ.hom.commutes
  have : Algebra.FiniteType k S :=
    RingHom.finiteType_algebraMap.1 (hφ ▸ hfin)
  have : Nontrivial S :=
    ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hflat).2 ⊥).elim
      fun q _ => Ideal.Quotient.mk q.asIdeal |>.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  let e : k ≃ₐ[k] S ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨CommAlgCat.ofHom (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m))⟩

variable [CharZero k] [IsAlgClosed k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ W}

/-- **Torsors over an algebraically closed field are trivial**: a point of a classifying stack
over the ground field is equivalent to the trivial torsor over animated algebras. -/
theorem areNaturallyEquivalentOver_const_trivialTorsor
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hη : IsUniversalMapTo IsDerivedStack η)
    {x : W.left _⦋0⦌} (hx : W.hom.app _ x = discreteVertex (CommAlgCat.of k k)) :
    AreNaturallyEquivalentOver W.hom
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ W.left)
      (SSet.const (η.left.app (op ⦋0⦌) (trivialTorsor k H))) := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.hom := hη.1
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  obtain ⟨y, ε, hε, ⟨a⟩⟩ := exists_covering_edge_trivialTorsor hT hη x
  obtain ⟨S, φ, hφ, hflat, c, ⟨s⟩⟩ :=
    exists_discreteEdge_of_etaleCovering ((ε.map W.hom).ofEq hx rfl) hε
  obtain ⟨ψ⟩ := nonempty_hom_of_faithfullyFlat_of_finiteType φ hflat
    (RingHom.FiniteType.of_finitePresentation
      (RingHom.Etale.iff_flat_and_formallyUnramified.1 hφ).2.2)
  obtain ⟨c', -⟩ := InfinityCat.exists_compStruct c (discreteEdge ψ)
  obtain ⟨y', l, hy', -⟩ := hW.exists_edge_lift y c'
  obtain ⟨e₁, -⟩ := InfinityCat.exists_compStruct ε l
  obtain ⟨e₂, -⟩ := InfinityCat.exists_compStruct a l
  -- loops at the ground field are homotopic to the identity
  have ho : IsStronglyInitial (discreteVertex (CommAlgCat.of k k)) :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
      (ComposableArrows.ext₀ rfl))) (isStronglyInitial_ofAlgebraFunctor_self hT)
  have ht : W.hom.app _ (η.left.app (op ⦋0⦌) (trivialTorsor k H)) =
      discreteVertex (CommAlgCat.of k k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let π : Edge (W.hom.app _ y') (discreteVertex (CommAlgCat.of k k)) :=
    (Edge.id (discreteVertex (CommAlgCat.of k k))).ofEq hy'.symm rfl
  have key : ∀ {z : W.left _⦋0⦌} (e : Edge z y'),
      W.hom.app _ z = discreteVertex (CommAlgCat.of k k) →
      ∃ d : Edge y' z, W.hom.app _ d.edge = π.edge := fun {z} e hz => by
    obtain ⟨u⟩ := (hz.symm ▸ ho : IsStronglyInitial (W.hom.app _ z)).nonempty_compStruct
      (e.map W.hom) (π.ofEq rfl hz.symm) ((Edge.id z).map W.hom)
    obtain ⟨d, hd⟩ := hW.exists_edge_over_compStruct (g := e.map W.hom)
      (h := (Edge.id z).map W.hom) e (Edge.id z) u rfl rfl
    exact ⟨d, hd⟩
  obtain ⟨d₁, hd₁⟩ := key e₁ hx
  obtain ⟨d₂, hd₂⟩ := key e₂ ht
  exact hW.areNaturallyEquivalentOver_of_edges d₁ d₂ (hd₁.trans hd₂.symm)

/-- **Two sections of a classifying stack over an algebraically closed field are equivalent.** -/
theorem areNaturallyEquivalentOver_classifying_sections
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hη : IsUniversalMapTo IsDerivedStack η)
    (f g : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ W) :
    AreNaturallyEquivalentOver W.hom f.left g.left := by
  have := animatedAlgebras.quasicategory k
  have hq := SSet.leftFibrations.isCoCartesianFibration hη.1
  let o := discreteVertex (CommAlgCat.of k k)
  have ho : IsStronglyInitial o :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
      (ComposableArrows.ext₀ rfl))) (isStronglyInitial_ofAlgebraFunctor_self hT)
  have hv : ∀ h : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ W,
      W.hom.app _ (h.left.app _ o) = o := fun h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w h) (op ⦋0⦌)) o
  refine hη.1.areNaturallyEquivalentOver_of_vertex o (SSet.yonedaEquiv_symm_zero o ▸ ho.leftAnodyne)
    ((Over.w f).trans (Over.w g).symm) ?_
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (areNaturallyEquivalentOver_const_trivialTorsor hT hη (hv f))
    (CatTransfer.areNaturallyEquivalentOver_symm hq
      (areNaturallyEquivalentOver_const_trivialTorsor hT hη (hv g)))

end DerivedGeometry

end
