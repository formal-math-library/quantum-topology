/-
Tests for the quantum Hilbert space of a closed manifold in finite gauge theory.
-/
import Canon.Bordism.Circle
import Canon.FiniteGauge.SectionSpace
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.BundleAut
import Canon.Lemmas.FiniteGauge.BundleLineState
import Canon.Lemmas.FiniteGauge.CirclePrism
import Canon.Lemmas.FiniteGauge.IsoClassCard
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.FiniteGauge.SectionSpace
import Canon.Lemmas.FiniteGauge.SectionSpaceState

/-!
# Tests for `FiniteGauge.quantumHilbertSpace`

* The vectors: the elements are the invariant sections of the line bundle, and every invariant
  section is an element.
* The inner product: it is the sum over the isomorphism classes of bundles of the inner products
  of the values divided by the numbers of automorphisms, on any bundles that represent the
  classes; the weight of a class is the groupoid cardinality measure of the source.
* Values.  Over a simply connected manifold the inner product of two sections is the inner
  product of their values at any bundle divided by the order of the group.  For the untwisted
  theory, the constant line bundle `ℂ`, the function `1` is a section whose norm squared is the
  partition function of the manifold, the number of the homomorphisms from the fundamental
  group divided by the order of the group when the manifold is connected: `1 / #Γ` over a
  simply connected manifold, and not `1` unless the group is trivial.
* The twisted theory: for a group `3`-cocycle and a closed oriented surface, the quantum Hilbert
  space of the line bundle of the cocycle is the state space `FiniteGauge.StateSpace` with its
  hermitian form.  The same holds in every dimension `d`, for a `(d + 1)`-cocycle and the line
  bundle whose values are the lines `FiniteGauge.nerveBundleLine` of the principal bundles.
* Values of the quantum Hilbert space of a cocycle: for the trivial cocycle the dimension is
  the number of the classes of bundles, the number of the conjugacy classes for the circle, and
  over a simply connected manifold the inner product is that of the values divided by the order
  of the group; on the positive point a non-trivial character of the group gives the zero space.
* The sign of the transgression: for the coboundary of a cochain `β` the family `⟨S^*β, y⟩` is a
  vector, of norm squared the partition function.
* The twisting in positive dimension: over the circle the line of the bundle with transport `h`
  is moved by the gauge transformation `g` by `α (g, h) / α (h, g)`, so for a cocycle of degree
  two that is not symmetric a bundle carries no section, and for the discrete torsion of the
  Klein group the space is smaller than in the untwisted theory.
* The line bundle may be degenerate: a section vanishes at every bundle with an automorphism
  which acts on the line otherwise than by the identity, and the dimension of the space is the
  number of the classes of bundles without such an automorphism: the number of all classes in
  the untwisted theory, for the circle the number of the conjugacy classes of the group.
-/

namespace FiniteGauge.SectionSpaceSanity

universe v w

open CategoryTheory ComplexConjugate BordismB

section General

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} {Y : ClosedOrientedManifold d}
  {F : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{w}}
  [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)]

/-- Property. The vectors of the quantum Hilbert space are the invariant sections of the line
bundle: the unitary isomorphism of every morphism of bundles carries the value at the source
to the value at the target. -/
theorem sectionSpace_map_apply (s : invariantSectionSpace Y F) {Q Q' : PrincipalBundleB Γ Y.carrier}
    (φ : Q ⟶ Q') : F.map φ (s Q) = s Q' :=
  invariantSectionSpace.map_apply s φ

/-- Property. Every invariant section of the line bundle is a vector of the quantum Hilbert
space, and only one vector has its values. -/
theorem existsUnique_sectionSpace_apply_eq (t : ∀ Q : PrincipalBundleB Γ Y.carrier, F.obj Q)
    (ht : IsInvariantSection F t) : ∃! s : invariantSectionSpace Y F, ∀ Q, s Q = t Q :=
  ⟨invariantSectionSpace.mk t ht, fun _ => rfl, fun _ h => Subtype.ext (funext h)⟩

/-- Property. The choice of a bundle in every class is harmless: for every family `r` of
bundles, one in each isomorphism class, the inner product is
`∑ (v (r c), v' (r c)) / #Aut (r c)`. -/
theorem inner_sectionSpace_eq_finsum (s s' : invariantSectionSpace Y F)
    (r : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) →
      PrincipalBundleB Γ Y.carrier)
    (hr : ∀ c, Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) (r c) = c) :
    inner ℂ s s' = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      (Nat.card (Aut (r c)) : ℂ)⁻¹ * inner ℂ (s (r c)) (s' (r c)) :=
  invariantSectionSpace.inner_eq_finsum_of_forall_mk_eq s s' r hr

/-- Property. The measure of the source: the weight of a class in the inner product is its
groupoid cardinality measure `FiniteGauge.isoClassMeasure`. -/
theorem inner_sectionSpace_eq_finsum_isoClassMeasure (s s' : invariantSectionSpace Y F) :
    inner ℂ s s' = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      ((isoClassMeasure c : ℚ) : ℂ) * inner ℂ (s c.out) (s' c.out) :=
  invariantSectionSpace.inner_eq_finsum_isoClassMeasure s s'

/-- Property. The inner product is conjugate linear in its first argument. -/
theorem inner_sectionSpace_smul_left (a : ℂ) (s s' : invariantSectionSpace Y F) :
    inner ℂ (a • s) s' = conj a * inner ℂ s s' :=
  inner_smul_left s s' a

/-- Property. The line bundle may be degenerate: a vector of the quantum Hilbert space has the
value `0` at every bundle with an automorphism that acts on its line otherwise than by the
identity. -/
theorem sectionSpace_apply_eq_zero (s : invariantSectionSpace Y F) {Q : PrincipalBundleB Γ Y.carrier}
    (φ : Q ⟶ Q) (h : F.map φ ≠ 𝟙 (F.obj Q)) : s Q = 0 :=
  invariantSectionSpace.apply_eq_zero_of_map_ne s φ h

/-- Property. The dimension of the quantum Hilbert space is the number of the isomorphism
classes of bundles without holonomy, the classes of the bundles all of whose automorphisms act
on the line by the identity. -/
theorem finrank_sectionSpace (Y : ClosedOrientedManifold d)
    (F : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{w})
    [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)] :
    Module.finrank ℂ (invariantSectionSpace Y F) =
      Nat.card {c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) //
        ∀ φ : c.out ⟶ c.out, F.map φ = 𝟙 (F.obj c.out)} :=
  invariantSectionSpace.finrank_eq_card Y F

end General

/-- Value. Over a simply connected closed manifold, the sphere for instance, the inner product
of two vectors is the inner product of their values at any bundle divided by the order of the
group: there is one class of bundles, with `#Γ` automorphisms. -/
theorem inner_sectionSpace_of_simplyConnectedSpace (Γ : Type) [Group Γ] [Finite Γ] (d : ℕ)
    (Y : ClosedOrientedManifold d) [SimplyConnectedSpace Y.carrier]
    (F : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{0})
    [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)]
    (s s' : invariantSectionSpace Y F) (Q : PrincipalBundleB Γ Y.carrier) :
    inner ℂ s s' = inner ℂ (s Q) (s' Q) / (Nat.card Γ : ℂ) :=
  invariantSectionSpace.inner_eq_of_simplyConnectedSpace s s' Q

section Untwisted

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} (Y : ClosedOrientedManifold d)

/-- The constant functor at the line `ℂ` is a line bundle over the principal bundles. -/
local instance fact_finrank_const_obj (Q : PrincipalBundleB Γ Y.carrier) :
    Fact (Module.finrank ℂ (((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0})).obj Q) = 1) :=
  ⟨Module.finrank_self ℂ⟩

/-- Example. In the untwisted theory, whose line bundle is the constant functor at `ℂ`, every
complex number `a` is the constant value of a vector of the quantum Hilbert space. -/
theorem exists_sectionSpace_const_apply_eq (a : ℂ) :
    ∃ s : invariantSectionSpace Y ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0})), ∀ Q, s Q = a :=
  ⟨invariantSectionSpace.mk (fun _ => a) fun {_ _} _ => rfl, fun _ => rfl⟩

/-- Value. In the untwisted theory the inner product is the integral of `conj f * f'` over the
classes of bundles, and the norm squared of the function `1` is the partition function of the
manifold, the volume of the set of the classes of bundles. -/
theorem inner_sectionSpace_const_one
    (s : invariantSectionSpace Y ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0}))) (hs : ∀ Q, s Q = (1 : ℂ)) :
    inner ℂ s s = ((partitionFunction Γ Y.carrier : ℚ) : ℂ) := by
  have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
  rw [invariantSectionSpace.inner_eq_finsum_isoClassMeasure, partitionFunction,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Rat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hs c.out]
  have h1 : inner ℂ (1 : ℂ) 1 = 1 := by simp
  exact (congrArg _ h1).trans (mul_one _)

/-- Value. Over a connected closed manifold with base point `y`, the norm squared of the
function `1` in the untwisted theory is the number of the homomorphisms from the fundamental
group to `Γ` divided by the order of `Γ`. -/
theorem inner_sectionSpace_const_one_of_connectedSpace [ConnectedSpace Y.carrier]
    (y : Y.carrier)
    (s : invariantSectionSpace Y ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0}))) (hs : ∀ Q, s Q = (1 : ℂ)) :
    inner ℂ s s =
      (Nat.card (FundamentalGroup Y.carrier y →* Γ) : ℂ) / (Nat.card Γ : ℂ) := by
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) Y.carrier
  have : PathConnectedSpace Y.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  rw [inner_sectionSpace_const_one Y s hs, partitionFunction_eq_card_div_card
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin d)) Y.carrier) y]
  push_cast
  rfl

/-- Value. In the untwisted theory the dimension of the quantum Hilbert space is the number of
the isomorphism classes of bundles. -/
theorem finrank_sectionSpace_const :
    Module.finrank ℂ (invariantSectionSpace Y ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0}))) =
      Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier))) := by
  rw [invariantSectionSpace.finrank_eq_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ => rfl)

/-- What it is not. The inner product is weighted: over a simply connected closed manifold the
function `1` of the untwisted theory has the norm squared `1 / #Γ`, which is `1` only for the
trivial group. -/
theorem inner_sectionSpace_const_one_of_simplyConnectedSpace [SimplyConnectedSpace Y.carrier]
    (s : invariantSectionSpace Y ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0}))) (hs : ∀ Q, s Q = (1 : ℂ)) :
    inner ℂ s s = 1 / (Nat.card Γ : ℂ) ∧ (inner ℂ s s = 1 ↔ Nat.card Γ = 1) := by
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) Y.carrier
  obtain ⟨Q⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ Y.carrier
  have h : inner ℂ s s = 1 / (Nat.card Γ : ℂ) := by
    rw [invariantSectionSpace.inner_eq_of_simplyConnectedSpace s s Q, hs Q]
    have h1 : inner ℂ (1 : ℂ) 1 = 1 := by simp
    exact congrArg (· / (Nat.card Γ : ℂ)) h1
  refine ⟨h, ?_⟩
  have hpos : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [h, div_eq_iff hpos, one_mul, eq_comm, Nat.cast_eq_one]

/-- Example. The quantum Hilbert space of the circle in the untwisted theory has the dimension
of the space of the class functions of the group: the number of its conjugacy classes. -/
theorem finrank_sectionSpace_const_circle (G : Type) [Group G] [Finite G] :
    Module.finrank ℂ (invariantSectionSpace circle ((Functor.const (PrincipalBundleB G circle.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0}))) = Nat.card (ConjClasses G) := by
  rw [finrank_sectionSpace_const]
  exact Nat.card_congr (PrincipalBundleB.nonempty_isoClass_circle_equiv G).some

end Untwisted

/-- Example, and the link with the state space. For a group `3`-cocycle `α` and a closed
oriented surface `S` with a fundamental cycle `y`, the quantum Hilbert space of the line bundle
of `α` is the state space `FiniteGauge.StateSpace α hα S` of the twisted theory, whose vectors
are functions of the path transports of the flat bundles and of the fundamental cycles: a
linear isomorphism sends a state `f` to the section with the values
`(Sec, z) ↦ f (transport of P relative to Sec) z` at the bundles `P`, and the inner product of
the sections of two states is the hermitian form of the state space. -/
theorem exists_linearEquiv_stateSpace {G : Type} [Group G] [Finite G]
    {α : (Fin 3 → G) → Circle}
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold 2) (y : FundamentalCycle S) :
    ∃ Ψ : StateSpace α hα S ≃ₗ[ℂ]
        invariantSectionSpace S (lineBundle (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B y),
      (∀ (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier)
        (Sec : ∀ x, P.proj ⁻¹' {x}) (z : AlgebraicTopology.homologousChains y.chain),
        (Ψ f P : P.line (fun a b c => α ![a, b, c]) y.chain).1 Sec z =
          f (P.toPathTransport Sec) z) ∧
      StateSpace.IsInner fun f f' : StateSpace α hα S => inner ℂ (Ψ f) (Ψ f') :=
  ⟨StateSpace.sectionSpaceEquiv hα y, StateSpace.sectionSpaceEquiv_apply y,
    StateSpace.isInner_sectionSpaceEquiv y⟩

/-- Example, and the link with the state space in every dimension. For a `(d + 1)`-cocycle `α`
of a finite group and a closed oriented manifold `S` of dimension `d`, the twisting provides the
line bundle whose value at a principal bundle `Q` is the hermitian line `L_Q` of `α`
(`FiniteGauge.nerveBundleLine`), and the quantum Hilbert space of this line bundle is the state
space `FiniteGauge.StateSpace α hα S` of the twisted theory: a linear isomorphism sends a state `f`
to the section with the values `(Sec, y) ↦ f (transport of P relative to Sec) y` at the bundles `P`,
and the inner product of the sections of two states is the hermitian form of the state space. -/
theorem exists_linearEquiv_stateSpace_bundleLine {G : Type} [Group G] [Finite G] {d : ℕ}
    {α : (Fin (d + 1) → G) → Circle}
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold d) :
    ∃ Ψ : StateSpace α hα S ≃ₗ[ℂ] invariantSectionSpace S (bundleLineFunctor α hα S),
      (∀ (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier)
        (Sec : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle S),
        (show nerveBundleLine α hα P from Ψ f P) Sec y = f (P.toPathTransport Sec) y.chain) ∧
      StateSpace.IsInner fun f f' : StateSpace α hα S => inner ℂ (Ψ f) (Ψ f') :=
  ⟨StateSpace.sectionsEquiv, fun _ _ _ _ => rfl, StateSpace.isInner_sectionsEquiv⟩

section Twisted

open groupCohomology

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ}

/-- Property. The vectors of the quantum Hilbert space of a cocycle are compatible with the
morphisms of bundles: the value at the target is the transport of the value at the source. -/
theorem quantumHilbertSpace_apply_hom {α : (Fin (d + 1) → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) {Y : ClosedOrientedManifold d}
    (s : quantumHilbertSpace α hα Y) {Q Q' : PrincipalBundleB Γ Y.carrier} (φ : Q ⟶ Q')
    (S : ∀ x, Q'.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    (show nerveBundleLine α hα Q' from s Q') S y =
      (show nerveBundleLine α hα Q from s Q) ((inv φ).mapPoints S) y :=
  (congrArg (fun l : nerveBundleLine α hα Q' => l S y)
    (invariantSectionSpace.map_apply s φ)).symm

/-- Property. The inner product of the quantum Hilbert space does not depend on the bundles that
are chosen in the classes: it is `∑ (v (r c), v' (r c)) / #Aut (r c)` for every family `r` of
representatives of the classes. -/
theorem inner_quantumHilbertSpace_eq_finsum {α : (Fin (d + 1) → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) {Y : ClosedOrientedManifold d}
    (s s' : quantumHilbertSpace α hα Y)
    (r : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) →
      PrincipalBundleB Γ Y.carrier)
    (hr : ∀ c, Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) (r c) = c) :
    inner ℂ s s' = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      (Nat.card (Aut (r c)) : ℂ)⁻¹ * inner ℂ (s (r c)) (s' (r c)) :=
  invariantSectionSpace.inner_eq_finsum_of_forall_mk_eq s s' r hr

/-- Property. The choices in the hermitian form of a line are harmless: on every choice `S` of
points and every fundamental cycle `y` it is `conj (l S y) * l' S y`. -/
theorem inner_line_eq {α : (Fin (d + 1) → Γ) → Circle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) {Y : ClosedOrientedManifold d}
    {Q : PrincipalBundleB Γ Y.carrier} (l l' : nerveBundleLine α hα Q)
    (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    inner ℂ l l' = conj (l S y) * l' S y :=
  nerveBundleLine.inner_eq l l' S y

/-- Value, and the sign of the transgression. A cochain `β` of which the cocycle is the
coboundary gives a vector of the quantum Hilbert space: its value at a bundle, for a choice `S`
of points and a fundamental cycle `y`, is `⟨S^*β, y⟩`, not its inverse, and its norm squared is
the partition function of the manifold. -/
theorem exists_quantumHilbertSpace_mulCoboundaryOf {n : ℕ} (β : (Fin (n + 1) → Γ) → Circle)
    (Y : ClosedOrientedManifold (n + 1)) :
    ∃ s : quantumHilbertSpace (mulCoboundaryOf (1 : Γ →* MulAut Circle) β)
        (isMulCocycleOf_mulCoboundaryOf_one β) Y,
      (∀ (Q : PrincipalBundleB Γ Y.carrier) (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y),
        Subtype.val (show ↥(Q.cycleLine _) from s Q) S y =
          (chainPhase (Q.transportCochain S β) y.chain : ℂ)) ∧
      inner ℂ s s = ((partitionFunction Γ Y.carrier : ℚ) : ℂ) := by
  refine ⟨invariantSectionSpace.mk (fun Q => nerveBundleLine.ofCochain β) ?_,
    fun _ _ _ => rfl, ?_⟩
  · intro P Q φ
    refine nerveBundleLine.ext (hα := isMulCocycleOf_mulCoboundaryOf_one β) fun S y => ?_
    change (chainPhase (P.transportCochain ((inv φ).mapPoints S) β) y.chain : ℂ) =
      (chainPhase (Q.transportCochain S β) y.chain : ℂ)
    rw [PrincipalBundleB.transportCochain_eq_cochain, PrincipalBundleB.transportCochain_eq_cochain,
      PrincipalBundleB.toPathTransport_mapPoints]
  · have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    rw [invariantSectionSpace.inner_eq_finsum_isoClassMeasure, partitionFunction,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Rat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (congrArg _ ((inner_self_eq_norm_sq_to_K _).trans ?_)).trans (mul_one _)
    change ((‖(nerveBundleLine.ofCochain β : nerveBundleLine _ _ c.out)‖ : ℝ) : ℂ) ^ 2 = 1
    rw [nerveBundleLine.norm_ofCochain, Complex.ofReal_one, one_pow]

/-- Value. For the trivial cocycle the dimension of the quantum Hilbert space is the number of
the isomorphism classes of bundles: no automorphism moves a line. -/
theorem finrank_quantumHilbertSpace_one (Y : ClosedOrientedManifold d) :
    Module.finrank ℂ
        (quantumHilbertSpace (1 : (Fin (d + 1) → Γ) → Circle) (isMulCocycleOf_one 1 (d + 1)) Y) =
      Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier))) := by
  rw [invariantSectionSpace.finrank_eq_card]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun c φ => ?_)
  exact LinearIsometryEquiv.ext fun l => nerveBundleLine.ext (hα := isMulCocycleOf_one 1 (d + 1)) fun S y =>
    nerveBundleLine.apply_eq_of_one l _ S y y

/-- Example. For the trivial cocycle the quantum Hilbert space of the circle has the dimension
of the space of the class functions of the group, the number of its conjugacy classes. -/
theorem finrank_quantumHilbertSpace_one_circle (G : Type) [Group G] [Finite G] :
    Module.finrank ℂ
        (quantumHilbertSpace (1 : (Fin 2 → G) → Circle) (isMulCocycleOf_one 1 2) circle) =
      Nat.card (ConjClasses G) := by
  rw [finrank_quantumHilbertSpace_one]
  exact Nat.card_congr (PrincipalBundleB.nonempty_isoClass_circle_equiv G).some

/-- Value. Over a simply connected closed manifold the inner product of two vectors of the
quantum Hilbert space of any cocycle is the inner product of their values at any bundle divided
by the order of the group. -/
theorem inner_quantumHilbertSpace_of_simplyConnectedSpace {G : Type} [Group G] [Finite G]
    {α : (Fin (d + 1) → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (Y : ClosedOrientedManifold d) [SimplyConnectedSpace Y.carrier]
    (s s' : quantumHilbertSpace α hα Y) (Q : PrincipalBundleB G Y.carrier) :
    inner ℂ s s' = inner ℂ (s Q) (s' Q) / (Nat.card G : ℂ) :=
  invariantSectionSpace.inner_eq_of_simplyConnectedSpace s s' Q

/-- What it is not. The twisting matters: for a non-trivial character of the group as a
`1`-cocycle every vector over the positive point is zero, the automorphisms of the bundle acting
on its line by the character, whereas the untwisted space of the point is a line. -/
theorem quantumHilbertSpace_point_eq_zero (χ : Γ →* Circle) {g : Γ} (hg : χ g ≠ 1)
    (s : quantumHilbertSpace (fun f : Fin 1 → Γ => χ (f 0))
      ((isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul) point) : s = 0 := by
  have : Subsingleton point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have : SimplyConnectedSpace point.carrier :=
    inferInstanceAs (SimplyConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have : LocallyPathConnectedSpace point.carrier :=
    inferInstanceAs (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  refine eq_zero_of_forall_out_eq_zero fun c => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q : PrincipalBundleB Γ point.carrier, Q = c.out := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨S⟩ := Q.nonempty_points
  let y : FundamentalCycle point := ⟨stateCycle point, isFundamentalCycle_stateCycle point⟩
  refine nerveBundleLine.eq_zero_of_apply_eq_zero
    (hα := (isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul) _ S y ?_
  have hk : (Q.toPathTransport S).gauge (fun _ => g) = Q.toPathTransport S := by
    obtain ⟨h, hh⟩ := (Q.toPathTransport S).exists_eq_trivial_gauge
    refine PathTransport.ext' fun {x z} γ => ?_
    obtain rfl : x = z := Subsingleton.elim _ _
    have h1 : (Q.toPathTransport S).toFun γ = 1 := by
      rw [hh, PathTransport.gauge_toFun]
      change (h x)⁻¹ * 1 * h x = 1
      rw [mul_one, inv_mul_cancel]
    rw [PathTransport.gauge_toFun, h1, mul_one, inv_mul_cancel]
  obtain ⟨a, ha⟩ := Q.exists_aut_gaugeDiff_mapPoints_eq S (fun _ => g) hk
  have h1 := quantumHilbertSpace_apply_hom _ s a.hom (a.hom.mapPoints S) y
  rw [show (inv a.hom).mapPoints (a.hom.mapPoints S) = S from
      (congrArg (inv a.hom).mapPoints rfl).trans (PrincipalBundleB.mapPoints_inv_mapPoints a.hom S),
    nerveBundleLine.apply_points_point χ _ S (a.hom.mapPoints S) y,
    show Q.gaugeDiff S (a.hom.mapPoints S) (0 : EuclideanSpace ℝ (Fin 0)) = g from
      congrFun ha _] at h1
  have h2 : ((χ g : ℂ) - 1) *
      (show nerveBundleLine (fun f : Fin 1 → Γ => χ (f 0))
        ((isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul) Q from s Q) S y = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left fun h => hg (Circle.ext ?_)
  rw [Circle.coe_one]
  exact sub_eq_zero.1 h

end Twisted

section CircleTwisted

open groupCohomology Manifold.FlatTorus

variable {Γ : Type v} [CommGroup Γ] [Finite Γ] {α : (Fin 2 → Γ) → Circle}

/-- Value. The transgression to the circle: for a commutative group and a cocycle `α` of degree
two, a vector of the quantum Hilbert space of the circle vanishes at every bundle whose transport
`h` once around satisfies `α (g, h) ≠ α (h, g)` for some `g`. -/
theorem quantumHilbertSpace_circle_apply_eq_zero
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (s : quantumHilbertSpace α hα flatCircle)
    (Q : PrincipalBundleB Γ flatCircle.carrier) (S : ∀ x, Q.proj ⁻¹' {x}) (g : Γ)
    (hne : α ![g, (Q.toPathTransport S).toFun (coordLoop (0 : Fin 1))] ≠
      α ![(Q.toPathTransport S).toFun (coordLoop (0 : Fin 1)), g]) :
    s Q = 0 := by
  obtain ⟨φ, hφ⟩ := bundleLineFunctor.exists_hom_map_ne_id hα Q S g hne
  exact invariantSectionSpace.apply_eq_zero_of_map_ne s φ hφ

/-- Value. For the cocycle of the discrete torsion of the Klein group some bundle over the circle
carries no vector: every vector of the quantum Hilbert space vanishes at it. -/
theorem exists_bundle_kleinCocycle_circle_forall_apply_eq_zero :
    ∃ Q : PrincipalBundleB (ℤˣ × ℤˣ) flatCircle.carrier,
      ∀ s : quantumHilbertSpace kleinCocycle isMulCocycleOf_kleinCocycle flatCircle, s Q = 0 := by
  obtain ⟨Q, φ, hφ⟩ := bundleLineFunctor.exists_flatCircle_map_ne_id isMulCocycleOf_kleinCocycle
    kleinCocycle_swap_ne
  exact ⟨Q, fun s => invariantSectionSpace.apply_eq_zero_of_map_ne s φ hφ⟩

/-- Value. The twisting is seen over the circle: for the cocycle of the discrete torsion of the
Klein group the quantum Hilbert space of the circle has dimension less than the number of the
classes of bundles, the dimension in the untwisted theory. -/
theorem finrank_quantumHilbertSpace_kleinCocycle_circle_lt :
    Module.finrank ℂ (quantumHilbertSpace kleinCocycle isMulCocycleOf_kleinCocycle flatCircle) <
      Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB (ℤˣ × ℤˣ) flatCircle.carrier))) := by
  rw [invariantSectionSpace.finrank_eq_card]
  have := finite_isoClass_closedOrientedManifold (Γ := ℤˣ × ℤˣ) flatCircle
  obtain ⟨Q, φ, hφ⟩ := bundleLineFunctor.exists_flatCircle_map_ne_id isMulCocycleOf_kleinCocycle
    kleinCocycle_swap_ne
  refine Finite.card_subtype_lt (x := Quotient.mk (isIsomorphicSetoid _) Q) fun h => hφ ?_
  obtain ⟨e⟩ : IsIsomorphic (Quotient.mk (isIsomorphicSetoid
      (PrincipalBundleB (ℤˣ × ℤˣ) flatCircle.carrier)) Q).out Q :=
    Quotient.mk_out (s := isIsomorphicSetoid (PrincipalBundleB (ℤˣ × ℤˣ) flatCircle.carrier)) Q
  have h1 := h (e.hom ≫ φ ≫ e.inv)
  rw [Functor.map_comp, Functor.map_comp] at h1
  have h2 := congrArg (fun t => (bundleLineFunctor kleinCocycle isMulCocycleOf_kleinCocycle
    flatCircle).map e.inv ≫ t ≫ (bundleLineFunctor kleinCocycle isMulCocycleOf_kleinCocycle
    flatCircle).map e.hom) h1
  simpa [← Functor.map_comp_assoc, ← Functor.map_comp] using h2

end CircleTwisted

end FiniteGauge.SectionSpaceSanity
