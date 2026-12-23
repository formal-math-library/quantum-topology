/-
Tests for the objects of the equivalence theorem.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.FurtherTheory.QuasiHamiltonian.Isomorphism
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CoadjointOrbitExample
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceModels
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceSum
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotationHolonomy
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotationLoopSpace
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyQuotient
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ClassExamples
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.IsomorphismExamples
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpaceConstructions
import Canon.Lemmas.FurtherNotions.LoopGroup.FibreProductMaps
import Canon.Lemmas.FurtherNotions.LoopGroup.OpenPart
import Canon.Lemmas.FurtherNotions.Topology.ChartedBaire
import Canon.Lemmas.StatementNotions.LoopGroup.PartFibreProduct

/-!
# Tests for the objects of the equivalence theorem

For the circle a point with any moment value is a quasi-Hamiltonian space, there is none of
dimension one with trivial action, and the fibre product of a point with the connections is a
Hamiltonian loop group space with the point as holonomy manifold.  Isomorphisms keep the values
of the moment maps, and only the based loops are divided out.  For the cyclic group of order four
acting on the plane isomorphisms keep the action and the orientation given by the form, and a
bijection with a vanishing partial derivative does not present a fibre product.  The classes of
`SU(2)` are spaces, distinct classes are not isomorphic, every space has its twist, and the
connections with holonomy in a class are a loop group space over it.  The
quotient carries one action of the group and the holonomy descends to it; the connections give
the group and a gauge orbit a conjugacy class.  Loop group spaces are Baire spaces.

Isomorphism is an equivalence relation and keeps the dimension. Fusion is defined on isomorphism
classes and commutative there: the braid isomorphisms carry one order of fusion to the other, while
the exchange of the factors does not, as the classes of `i` and `j` in `SU(2)` show.

In every space generating fields pair by the formula of conjugacy classes, so the form of the
class of `i` in `SU(2)` vanishes; the double carries the action of two copies of the group, and a
point with value `1` is a unit for fusion.  A holonomy manifold is the quotient up to
homeomorphism, determines the loop group space, and for a class is the class with that formula;
a wrong moment value or a reversed form disqualifies it.

A restriction is the space that embeds onto the open subset with all its structure; its holonomy
manifold is the corresponding open subset, a disjoint union has its summands as restrictions, and
only the whole of a fibre product is one.  A fibre product has the smooth families of points that
the pairs of points and connections have, so it is one manifold.  Over the double of `SU(2)` the
part where the holonomy is not `1` is a proper invariant open subspace, and the turned plane without
its centre has no fixed point.
-/

namespace LieGroup.CorrespondenceSanity

open Set Function SobolevCircle
open scoped Manifold ContDiff Quaternion

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A point with any moment value. -/
theorem exists_point (a : Circle) : ∃ X : QuasiHamiltonianSpace.{0} circleInner 0,
    Subsingleton X.carrier ∧ Nonempty X.carrier ∧ ∀ p, X.momentMap p = a := by
  let := trivialAction Circle (EuclideanSpace ℝ (Fin 0))
  exact ⟨⟨EuclideanSpace ℝ (Fin 0), 0, fun _ => a, isQuasiHamiltonian_of_central circleInner (𝓡 0)
    (fun g => by rw [mul_comm g a, mul_inv_cancel_right]) fun _ _ => rfl⟩,
    (inferInstance : Subsingleton (EuclideanSpace ℝ (Fin 0))), ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩,
    fun _ => rfl⟩

/-- The degeneracy axiom leaves no curve with trivial action. -/
theorem isEmpty_of_trivial_line (X : QuasiHamiltonianSpace.{0} circleInner 1)
    (h : ∀ (g : Circle) (p : X.carrier), g • p = p) : IsEmpty X.carrier := by
  refine ⟨fun p => ?_⟩
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hv : v ≠ 0 := fun e => by
    simpa [v] using congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) e
  obtain ⟨ξ, -, hξ⟩ := (X.isQuasiHamiltonian.kernel_eq p v).1 fun w => by
    refine (X.form p).toAlternatingMap.map_linearDependent ![v, w] fun hli => ?_
    have : FiniteDimensional ℝ (TangentSpace (𝓡 1) p) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
    have hc := hli.fintype_card_le_finrank
    rw [show Module.finrank ℝ (TangentSpace (𝓡 1) p) = 1 from finrank_euclideanSpace_fin] at hc
    simp at hc
  apply hv
  rw [← hξ, generatingVectorField, show (fun g : Circle => g • p) = fun _ => p from
    funext fun g => h g p, mfderiv_const]
  rfl

/-- Isomorphism is reflexive. -/
theorem isIsomorphic_refl {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ}
    (X : QuasiHamiltonianSpace.{0} m d) : X.IsIsomorphic X := by
  refine ⟨Diffeomorph.refl (𝓡 d) X.carrier ∞, fun _ _ => rfl, funext fun p => ?_, fun _ => rfl⟩
  ext w
  rw [Manifold.pullback_apply, Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- Points with equal moment values are isomorphic. -/
theorem isIsomorphic_points (X X' : QuasiHamiltonianSpace.{0} circleInner 0)
    [Subsingleton X.carrier] [Subsingleton X'.carrier] (x : X.carrier) (x' : X'.carrier)
    (h : X.momentMap x = X'.momentMap x') : X.IsIsomorphic X' := by
  refine ⟨⟨⟨fun _ => x', fun _ => x, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩,
    contMDiff_const, contMDiff_const⟩, fun _ _ => Subsingleton.elim _ _, funext fun p => ?_,
    fun p => by
      obtain rfl := Subsingleton.elim p x
      exact h.symm⟩
  ext w
  rw [show w = 0 from funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _]
  exact (ContinuousAlternatingMap.map_zero _).trans (ContinuousAlternatingMap.map_zero _).symm

/-- Points with distinct moment values are not isomorphic. -/
theorem not_isIsomorphic_of_ne (X X' : QuasiHamiltonianSpace.{0} circleInner 0)
    (x : X.carrier) (h : ∀ p p', X.momentMap p ≠ X'.momentMap p') : ¬X.IsIsomorphic X' := by
  rintro ⟨f, -, -, hf⟩
  exact h x (f x) (hf x).symm

/-- The loop group space over a point of the circle. -/
theorem exists_fibreProduct (a : Circle) :
    ∃ (N : HamiltonianLoopSpace.{0} circleInner s) (X : QuasiHamiltonianSpace.{0} circleInner 0)
      (q : N.carrier → X.carrier), N.IsFibreProduct X q ∧ X.IsHolonomyManifoldOf N q ∧
        IsProperMap N.momentMap ∧ Nonempty N.carrier ∧ ∀ p, X.momentMap p = a := by
  let := trivialAction Circle (EuclideanSpace ℝ (Fin 0))
  obtain ⟨F, i₁, i₂, i₃, N, t, t2, ch, mf, act, σ, Ψ, q, hN, hp, hne, hH, hi, hr, ht⟩ :=
    exists_pointLoopSpace (s := s) a
  exact ⟨⟨F, N, σ, Ψ, hN⟩, ⟨EuclideanSpace ℝ (Fin 0), 0, fun _ => a,
    isQuasiHamiltonian_of_central circleInner (𝓡 0)
      (fun g => by rw [mul_comm g a, mul_inv_cancel_right]) fun _ _ => rfl⟩,
    q, ⟨hH.1.contMDiff, hi, hr, ht⟩, hH, hp, hne, fun _ => rfl⟩

/-- The loops leave no point fixed: a loop group space of the circle is not a single point. -/
theorem isEmpty_of_subsingleton (N : HamiltonianLoopSpace.{0} circleInner s)
    [Subsingleton N.carrier] : IsEmpty N.carrier := by
  refine ⟨fun x => ?_⟩
  have hp : IsProperMap N.momentMap :=
    N.isHamiltonian.contMDiff_momentMap.continuous.isProperMap
  obtain ⟨hfree, -⟩ := N.isHamiltonian.exists_holonomyManifold circleInner_pos hp
  obtain ⟨c, v, hc, hhom, hper, -, -, hhalf⟩ := exists_circle_winding
  obtain ⟨γ, hγ⟩ := SobolevLoop.exists_apply_eq (s := s) hc hper
  have h0 : c 0 = 1 := by simpa using hhom 0 0
  have h1 := hfree γ (MonoidHom.mem_ker.2 ((hγ 0).trans h0)) x (Subsingleton.elim _ _)
  refine hhalf ?_
  rw [← hγ, h1, SobolevLoop.one_apply]

/-- Isomorphism of loop group spaces is reflexive. -/
theorem isIsomorphic_refl_loop {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N : HamiltonianLoopSpace.{0} m s) : N.IsIsomorphic N := by
  refine ⟨Diffeomorph.refl 𝓘(ℝ, N.Model) N.carrier ∞, fun _ _ => rfl, funext fun p => ?_,
    fun _ => rfl⟩
  ext w
  rw [Manifold.pullback_apply, Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- Isomorphic loop group spaces have the same moment values. -/
theorem range_momentMap_eq (N N' : HamiltonianLoopSpace.{0} circleInner s)
    (h : N.IsIsomorphic N') : range N.momentMap = range N'.momentMap := by
  obtain ⟨e, -, -, he⟩ := h
  rw [← (Equiv.surjective e.toEquiv).range_comp N'.momentMap]
  exact congrArg range (funext fun x => (he x).symm)

/-- A fibre product over the circle maps onto the quasi-Hamiltonian space. -/
theorem surjective_of_isFibreProduct (N : HamiltonianLoopSpace.{0} circleInner s) {d : ℕ}
    (X : QuasiHamiltonianSpace.{0} circleInner d) (q : N.carrier → X.carrier)
    (h : N.IsFibreProduct X q) : Surjective q := fun p => by
  obtain ⟨A, hA⟩ := exists_const_holonomy (s := s) (X.momentMap p)
  obtain ⟨x, hx⟩ := (h.2.2.1 (p, A)).2 hA.symm
  exact ⟨x, congrArg Prod.fst hx⟩

/-- A holonomy manifold is the quotient by the based loops. -/
theorem exists_equiv_holonomyQuotient (N : HamiltonianLoopSpace.{0} circleInner s) {d : ℕ}
    (X : QuasiHamiltonianSpace.{0} circleInner d) (q : N.carrier → X.carrier)
    (h : X.IsHolonomyManifoldOf N q) :
    ∃ f : HolonomyQuotient (EuclideanSpace ℝ (Fin 1)) Circle s N.carrier ≃ X.carrier,
      ∀ x, f (Quotient.mk _ x) = q x := by
  have hw : ∀ x y : N.carrier,
      (MulAction.orbitRel (SobolevLoop.basedSubgroup (EuclideanSpace ℝ (Fin 1)) Circle s)
        N.carrier).r x y ↔ q x = q y := fun x y => by
    rw [eq_comm (a := q x), IsHolonomyManifold.eq_iff h.1]
    exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, γ.2, hγ⟩, fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩⟩
  refine ⟨Equiv.ofBijective (Quotient.lift q fun x y e => (hw x y).1 e)
    ⟨fun u v => Quotient.inductionOn₂ u v fun x y e => Quotient.sound ((hw x y).2 e),
      fun p => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := IsHolonomyManifold.surjective h.1 p
  exact ⟨Quotient.mk _ x, rfl⟩

/-- For the action through the value at `0` the based loops fix every point, so the quotient is
not a point. -/
theorem nontrivial_holonomyQuotient :
    letI := MulAction.compHom Circle (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 1))
      (G := Circle) (s := s) (0 : AddCircle (1 : ℝ)))
    Nontrivial (HolonomyQuotient (EuclideanSpace ℝ (Fin 1)) Circle s Circle) := by
  let := MulAction.compHom Circle (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 1))
    (G := Circle) (s := s) (0 : AddCircle (1 : ℝ)))
  obtain ⟨c, -, -, -, -, -, -, hhalf⟩ := exists_circle_winding
  refine ⟨⟨Quotient.mk _ (c (1 / 2)), Quotient.mk _ 1, fun h => hhalf ?_⟩⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact h
  rw [← hγ]
  show SobolevLoop.evalHom (0 : AddCircle (1 : ℝ))
    (γ.1 : SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) * 1 = 1
  rw [MonoidHom.mem_ker.1 γ.2, one_mul]

/-- A conjugacy class of `SU(2)` is a space on which the group acts non-trivially, with injective
moment map whose values are not central. -/
theorem exists_conjugacyClass_unitQuaternions :
    letI := Quaternion.fact_finrank_eq_three_add_one
    letI := Quaternion.lieGroup_infty_unitSphere
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d), (∀ X, X ≠ 0 → 0 < m.form X X) ∧ 0 < d ∧
      Injective M.momentMap ∧ ∃ (g : Metric.sphere (0 : ℍ[ℝ]) 1) (p : M.carrier),
        g • p ≠ p ∧ g * M.momentMap p ≠ M.momentMap p * g :=
  exists_quasiHamiltonianSpace_unitQuaternions

/-- Two classes of `SU(2)` are not isomorphic. -/
theorem exists_not_isIsomorphic_classes :
    letI := Quaternion.fact_finrank_eq_three_add_one
    letI := Quaternion.lieGroup_infty_unitSphere
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d d' : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d) (M' : QuasiHamiltonianSpace.{0} m d'),
      Nonempty M.carrier ∧ Nonempty M'.carrier ∧ 0 < d ∧ ¬ M.IsIsomorphic M' :=
  exists_not_isIsomorphic_unitQuaternions

/-- The connections with holonomy in a non-central class of `SU(2)` are a Hamiltonian loop group
space with injective moment map: one orbit of the loops, moved by them, the fibre product of the
class with the connections, with the class as holonomy manifold. -/
theorem exists_coadjointOrbit :
    letI := Quaternion.fact_finrank_eq_three_add_one
    letI := Quaternion.lieGroup_infty_unitSphere
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
      (q : N.carrier → M.carrier) (c : Metric.sphere (0 : ℍ[ℝ]) 1),
      (∀ X, X ≠ 0 → 0 < m.form X X) ∧ N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧
      IsProperMap N.momentMap ∧ Injective N.momentMap ∧
      Set.range N.momentMap =
        {A | IsConj c (loopHolonomy A 1 : Metric.sphere (0 : ℍ[ℝ]) 1)} ∧
      (∀ x y : N.carrier,
        ∃ γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s, γ • x = y) ∧
      ∃ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s)
        (x : N.carrier), N.momentMap (γ • x) ≠ N.momentMap x :=
  exists_coadjointOrbit_loopSpace_unitQuaternions

section General

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Isomorphism is symmetric. -/
theorem isIsomorphic_symm {m : OrthogonalStructure 𝓘(ℝ, E) G} {d d' : ℕ}
    {M : QuasiHamiltonianSpace.{0} m d} {M' : QuasiHamiltonianSpace.{0} m d'}
    (h : M.IsIsomorphic M') : M'.IsIsomorphic M :=
  h.symm

/-- The twist `p ↦ Φ p • p` is an isomorphism of a space with itself. -/
theorem exists_twist {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) :
    ∃ T : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d⟯ M.carrier, (∀ p, T p = M.momentMap p • p) ∧
      (∀ (g : G) (p : M.carrier), T (g • p) = g • T p) ∧
        Manifold.pullback (𝓡 d) (𝓡 d) T M.form = M.form ∧
          ∀ p, M.momentMap (T p) = M.momentMap p :=
  M.exists_twist

/-- The double is a space: the commutator is its moment map. -/
theorem exists_double [T2Space G] (m : OrthogonalStructure 𝓘(ℝ, E) G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d) (e : M.carrier ≃ₜ G × G),
      ContMDiff (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ e ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓡 d) ∞ e.symm ∧
      (∀ (g : G) (p : M.carrier), e (g • p) = (g * (e p).1 * g⁻¹, g * (e p).2 * g⁻¹)) ∧
      (∀ p, M.momentMap p = (e p).1 * (e p).2 * (e p).1⁻¹ * (e p).2⁻¹) ∧
      M.form = Manifold.pullback (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) e m.doubleTwoForm :=
  exists_quasiHamiltonianSpace_double m hm

variable [CompactSpace G] [T2Space G]

/-- The quotient by the based loops carries exactly one action of the group through which the
loops act, as these loops are a normal subgroup. -/
theorem existsUnique_smul_holonomyQuotient' {N : Type} [MulAction (SobolevLoop E G s) N] :
    ∃! act : G → HolonomyQuotient E G s N → HolonomyQuotient E G s N,
      ∀ (γ : SobolevLoop E G s) (x : N),
        act (γ (0 : AddCircle (1 : ℝ))) (Quotient.mk _ x) = Quotient.mk _ (γ • x) :=
  existsUnique_smul_holonomyQuotient

/-- The holonomy of an equivariant moment map descends to the quotient. -/
theorem exists_momentMap_quotient {N : Type} [MulAction (SobolevLoop E G s) N]
    {Ψ : N → LoopConnection E s}
    (hΨ : ∀ (γ : SobolevLoop E G s) (x : N), Ψ (γ • x) = γ.gaugeAction (Ψ x)) :
    ∃ Φ : HolonomyQuotient E G s N → G,
      (∀ x, Φ (Quotient.mk _ x) = loopHolonomy (Ψ x) 1) ∧
        ∀ (γ : SobolevLoop E G s) (x : N), Φ (Quotient.mk _ (γ • x)) =
          γ (0 : AddCircle (1 : ℝ)) * Φ (Quotient.mk _ x) * (γ (0 : AddCircle (1 : ℝ)))⁻¹ :=
  exists_momentMap_holonomyQuotient hΨ

/-- The connections modulo the based loops are the group, by the holonomy. -/
theorem exists_homeomorph_quotient_connections [ConnectedSpace G] :
    letI := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
    ∃ f : HolonomyQuotient E G s (LoopConnection E s) ≃ₜ G,
      ∀ a, f (Quotient.mk _ a) = loopHolonomy a 1 :=
  exists_homeomorph_holonomyQuotient_loopConnection

/-- A gauge orbit modulo the based loops is a conjugacy class. -/
theorem exists_equiv_quotient_orbit [ConnectedSpace G] (a : LoopConnection E s) :
    letI := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
    ∃ f : HolonomyQuotient E G s (MulAction.orbit (SobolevLoop E G s) a) ≃
        conjugatesOf (loopHolonomy a 1 : G),
      ∀ x, (f (Quotient.mk _ x) : G) = loopHolonomy x.1 1 :=
  exists_equiv_holonomyQuotient_orbit a

/-- For a proper moment map the quotient is compact and Hausdorff and, near each point, a
manifold onto which the projection is a smooth submersion. -/
theorem exists_chart_quotient {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) [ConnectedSpace G]
    (N : HamiltonianLoopSpace.{0} m s) (h : IsProperMap N.momentMap) :
    T2Space (HolonomyQuotient E G s N.carrier) ∧
      CompactSpace (HolonomyQuotient E G s N.carrier) ∧
      ∀ p : HolonomyQuotient E G s N.carrier,
        ∃ (d : ℕ) (U : Set (HolonomyQuotient E G s N.carrier))
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) U) (_ : IsManifold (𝓡 d) ∞ U)
          (V : TopologicalSpace.Opens N.carrier) (q : V → U), IsOpen U ∧ p ∈ U ∧
            (∀ x : N.carrier, x ∈ V ↔ Quotient.mk _ x ∈ U) ∧
            (∀ x : V, (q x : HolonomyQuotient E G s N.carrier) = Quotient.mk _ (x : N.carrier)) ∧
            ContMDiff 𝓘(ℝ, N.Model) (𝓡 d) ∞ q ∧
            ∀ x, Surjective (mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x) :=
  N.isHamiltonian.exists_chart_holonomyQuotient hm h

/-- A loop group space is a Baire space, as Banach manifolds are. -/
theorem baireSpace_carrier {m : OrthogonalStructure 𝓘(ℝ, E) G} (N : HamiltonianLoopSpace.{0} m s) :
    BaireSpace N.carrier :=
  FurtherNotions.baireSpace_of_chartedSpace N.Model N.carrier

/-- The restriction to the whole space is the space. -/
theorem isIsomorphic_restrict_top {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N : HamiltonianLoopSpace.{0} m s) :
    (N.restrict ⊤ fun _ _ _ => trivial).IsIsomorphic N := by
  let e : (⊤ : TopologicalSpace.Opens N.carrier) ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N.Model)⟯ N.carrier :=
    ⟨⟨Subtype.val, fun x => ⟨x, trivial⟩, fun x => rfl, fun _ => rfl⟩, contMDiff_subtype_val,
      fun x => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 contMDiffAt_id⟩
  exact ⟨e, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- A restriction has the values of the moment map, the action and the two-form of the space. -/
theorem restrict_apply {m : OrthogonalStructure 𝓘(ℝ, E) G} (N : HamiltonianLoopSpace.{0} m s)
    (V : TopologicalSpace.Opens N.carrier)
    (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V) (x : V)
    (γ : SobolevLoop E G s) (u w : N.Model) :
    (N.restrict V hV).momentMap x = N.momentMap (x : N.carrier) ∧
      ((γ • (show (N.restrict V hV).carrier from x) : (N.restrict V hV).carrier) : V).1 =
        γ • (x : N.carrier) ∧
      (N.restrict V hV).form x ![u, w] = N.form (x : N.carrier) ![u, w] := by
  refine ⟨rfl, rfl, ?_⟩
  refine (Manifold.pullback_apply _ _ _ _).trans
    (congrArg (N.form (x : N.carrier)) (funext fun i => ?_))
  rw [Manifold.mfderiv_opens_subtype_val]
  fin_cases i <;> rfl

/-- A restriction is embedded in the space with the open set as range, by a smooth equivariant map
that preserves the two-form and the moment map. -/
theorem exists_inclusion_restrict {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N : HamiltonianLoopSpace.{0} m s) (V : TopologicalSpace.Opens N.carrier)
    (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V) :
    ∃ ι : (N.restrict V hV).carrier → N.carrier, Topology.IsOpenEmbedding ι ∧ Set.range ι = V ∧
      ContMDiff 𝓘(ℝ, (N.restrict V hV).Model) 𝓘(ℝ, N.Model) ∞ ι ∧
      (∀ (γ : SobolevLoop E G s) x, ι (γ • x) = γ • ι x) ∧
      Manifold.pullback 𝓘(ℝ, (N.restrict V hV).Model) 𝓘(ℝ, N.Model) ι N.form =
        (N.restrict V hV).form ∧ ∀ x, N.momentMap (ι x) = (N.restrict V hV).momentMap x :=
  ⟨(Subtype.val : V → N.carrier), V.isOpen.isOpenEmbedding_subtypeVal, Subtype.range_coe,
    (contMDiff_subtype_val : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (Subtype.val : V → N.carrier)),
    fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- A space is isomorphic to a restriction exactly if it embeds onto the open subset with its
action, two-form and moment map. -/
theorem isIsomorphic_restrict_iff {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N N' : HamiltonianLoopSpace.{0} m s) (V : TopologicalSpace.Opens N.carrier)
    (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V) :
    N'.IsIsomorphic (N.restrict V hV) ↔
      ∃ j : N'.carrier → N.carrier, IsLocalDiffeomorph 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) ∞ j ∧
        Injective j ∧ range j = V ∧
        (∀ (γ : SobolevLoop E G s) (x : N'.carrier), j (γ • x) = γ • j x) ∧
        Manifold.pullback 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) j N.form = N'.form ∧
        ∀ x, N.momentMap (j x) = N'.momentMap x :=
  FurtherNotions.isIsomorphic_restrict_iff N N' V hV

/-- The part of a space over an invariant open subset `U` of its holonomy manifold has `U` as its
holonomy manifold. -/
theorem exists_isHolonomyManifoldOf_restrict {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
    (q : N.carrier → M.carrier) (h : M.IsHolonomyManifoldOf N q)
    (V : TopologicalSpace.Opens N.carrier) (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V)
    (U : TopologicalSpace.Opens M.carrier) (hU : ∀ x, x ∈ V ↔ q x ∈ U) :
    ∃ (P : QuasiHamiltonianSpace.{0} m d) (q' : (N.restrict V hV).carrier → P.carrier)
      (i : P.carrier → M.carrier), P.IsHolonomyManifoldOf (N.restrict V hV) q' ∧
        IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ i ∧ Injective i ∧ range i = U ∧
        ∀ x : V, i (q' x) = q x :=
  FurtherNotions.exists_isHolonomyManifoldOf_restrict M N q h V hV U hU

/-- The spaces of a sequence with isomorphic model spaces are the restrictions of one space, their
disjoint union, to disjoint open subsets. -/
theorem exists_disjointUnion {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N : ℕ → HamiltonianLoopSpace.{0} m s) (e : ∀ d, (N d).Model ≃L[ℝ] (N 0).Model) :
    ∃ (K : HamiltonianLoopSpace.{0} m s) (V : ℕ → TopologicalSpace.Opens K.carrier)
      (hV : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V d, γ • x ∈ V d),
      Pairwise (Disjoint on V) ∧ (⨆ d, V d) = ⊤ ∧
        ∀ d, (N d).IsIsomorphic (K.restrict (V d) (hV d)) :=
  let ⟨K, V, hV, hd, hc, _, h⟩ := HamiltonianLoopSpace.exists_sum N (N 0).Model fun d _ => e d
  ⟨K, V, hV, hd, hc, h⟩

end General

section Isomorphism

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- Isomorphism is transitive. -/
theorem isIsomorphic_trans {d d' d'' : ℕ} {M : QuasiHamiltonianSpace.{0} m d}
    {M' : QuasiHamiltonianSpace.{0} m d'} {M'' : QuasiHamiltonianSpace.{0} m d''}
    (h : M.IsIsomorphic M') (h' : M'.IsIsomorphic M'') : M.IsIsomorphic M'' :=
  FurtherTheory.QuasiHamiltonian.isIsomorphic_trans h h'

/-- Isomorphic nonempty spaces have the same dimension. -/
theorem dim_eq_of_isIsomorphic {d d' : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    (M' : QuasiHamiltonianSpace.{0} m d') (p : M.carrier) (h : M.IsIsomorphic M') : d = d' :=
  FurtherTheory.QuasiHamiltonian.dim_eq h p

/-- The two-form `ω₁ + ω₂ + (1/2) (μ₁^*θ, μ₂^*θ̄)` of the fusion product `M₁ ⊛ M₂`. -/
def fusedForm {d₁ d₂ : ℕ} (M₁ : QuasiHamiltonianSpace.{0} m d₁)
    (M₂ : QuasiHamiltonianSpace.{0} m d₂) :
    (p : M₁.carrier × M₂.carrier) → TangentSpace ((𝓡 d₁).prod (𝓡 d₂)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  m.fusionForm ((𝓡 d₁).prod (𝓡 d₂))
    (Manifold.pullback ((𝓡 d₁).prod (𝓡 d₂)) (𝓡 d₁) Prod.fst M₁.form +
      Manifold.pullback ((𝓡 d₁).prod (𝓡 d₂)) (𝓡 d₂) Prod.snd M₂.form)
    (fun p => M₁.momentMap p.1) fun p => M₂.momentMap p.2

/-- `e` presents `M` as the fusion product `M₁ ⊛ M₂`: the product with the diagonal action, the
product of the moment maps and the form `ω₁ + ω₂ + (1/2) (μ₁^*θ, μ₂^*θ̄)`. -/
def IsFusion {d₁ d₂ d : ℕ} (M₁ : QuasiHamiltonianSpace.{0} m d₁)
    (M₂ : QuasiHamiltonianSpace.{0} m d₂) (M : QuasiHamiltonianSpace.{0} m d)
    (e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier) : Prop :=
  (∀ (g : G) (p : M.carrier), e (g • p) = (g • (e p).1, g • (e p).2)) ∧
    (∀ p, M.momentMap p = M₁.momentMap (e p).1 * M₂.momentMap (e p).2) ∧
    M.form = Manifold.pullback (𝓡 d) ((𝓡 d₁).prod (𝓡 d₂)) e (fusedForm M₁ M₂)

/-- Every two spaces have a fusion product. -/
theorem exists_isFusion (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d₁ d₂ : ℕ}
    (M₁ : QuasiHamiltonianSpace.{0} m d₁) (M₂ : QuasiHamiltonianSpace.{0} m d₂) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d)
      (e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier), IsFusion M₁ M₂ M e :=
  let ⟨d, M, e, he, he', h⟩ := exists_quasiHamiltonianSpace_fusion hm M₁ M₂
  ⟨d, M, ⟨e.toEquiv, he, he'⟩, h⟩

/-- Fusion is defined on isomorphism classes. -/
theorem isIsomorphic_of_isFusion {d₁ d₂ d₁' d₂' d d' : ℕ} {M₁ : QuasiHamiltonianSpace.{0} m d₁}
    {M₂ : QuasiHamiltonianSpace.{0} m d₂} {M₁' : QuasiHamiltonianSpace.{0} m d₁'}
    {M₂' : QuasiHamiltonianSpace.{0} m d₂'} {M : QuasiHamiltonianSpace.{0} m d}
    {M' : QuasiHamiltonianSpace.{0} m d'}
    {e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier}
    {e' : M'.carrier ≃ₘ⟮𝓡 d', (𝓡 d₁').prod (𝓡 d₂')⟯ M₁'.carrier × M₂'.carrier}
    (h : IsFusion M₁ M₂ M e) (h' : IsFusion M₁' M₂' M' e')
    (h₁ : M₁.IsIsomorphic M₁') (h₂ : M₂.IsIsomorphic M₂') : M.IsIsomorphic M' :=
  FurtherTheory.QuasiHamiltonian.isIsomorphic_fusion_congr h₁ h₂ e e' h.1 h'.1 h.2.2 h'.2.2 h.2.1
    h'.2.1

/-- `f` respects the action, the two-form and the moment map. -/
def Respects {d d' : ℕ} {M : QuasiHamiltonianSpace.{0} m d} {M' : QuasiHamiltonianSpace.{0} m d'}
    (f : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier) : Prop :=
  (∀ (g : G) (p : M.carrier), f (g • p) = g • f p) ∧
    Manifold.pullback (𝓡 d) (𝓡 d') f M'.form = M.form ∧ ∀ p, M'.momentMap (f p) = M.momentMap p

/-- Fusion is commutative on isomorphism classes, by the braid isomorphism
`R (x, y) = (μ₁ x • y, x)`. -/
theorem isIsomorphic_fusion_comm {d₁ d₂ d d' : ℕ} {M₁ : QuasiHamiltonianSpace.{0} m d₁}
    {M₂ : QuasiHamiltonianSpace.{0} m d₂} {M : QuasiHamiltonianSpace.{0} m d}
    {M' : QuasiHamiltonianSpace.{0} m d'}
    {e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier}
    {e' : M'.carrier ≃ₘ⟮𝓡 d', (𝓡 d₂).prod (𝓡 d₁)⟯ M₂.carrier × M₁.carrier}
    (h : IsFusion M₁ M₂ M e) (h' : IsFusion M₂ M₁ M' e') : M.IsIsomorphic M' ∧
      ∃ R : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier, Respects R ∧
        ∀ p, e' (R p) = (M₁.momentMap (e p).1 • (e p).2, (e p).1) :=
  let ⟨R, hR, hR'⟩ := FurtherTheory.QuasiHamiltonian.exists_braid_fusion e e' h.1 h'.1 h.2.2 h'.2.2
    h.2.1 h'.2.1
  ⟨⟨R, hR'⟩, R, hR', hR⟩

section Internal

variable {E' G' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
  {n : OrthogonalStructure 𝓘(ℝ, E') G'}
  {E₀ G₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [Group G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
  {m₀ : OrthogonalStructure 𝓘(ℝ, E₀) G₀} {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ, F) ∞ X] [MulAction (G × G × G') X]

/-- `M` is the internal fusion `X₁₂` of a space `X` of `G × G × H`, for a copy `G₀` of `G × H`: the
same manifold with the diagonal action of `G`, the moment map `(μ₁ μ₂, μ₃)` and the form
`σ + (1/2) (μ₁^*θ, μ₂^*θ̄)`. -/
def IsInternalFusion (m : OrthogonalStructure 𝓘(ℝ, E) G) (φ : G₀ ≃* G × G')
    (σ : (x : X) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ) (μ₁ μ₂ : X → G) (μ₃ : X → G') {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m₀ d) : Prop :=
  ∃ e : M.carrier ≃ₘ⟮𝓡 d, 𝓘(ℝ, F)⟯ X,
    (∀ (g : G₀) (p : M.carrier), e (g • p) = ((φ g).1, (φ g).1, (φ g).2) • e p) ∧
      (∀ p, φ (M.momentMap p) = (μ₁ (e p) * μ₂ (e p), μ₃ (e p))) ∧
      M.form = Manifold.pullback (𝓡 d) 𝓘(ℝ, F) e (m.fusionForm 𝓘(ℝ, F) σ μ₁ μ₂)

/-- The internal fusions `X₁₂` and `X₂₁` are isomorphic. -/
theorem isIsomorphic_internalFusion (φ : G₀ ≃* G × G')
    {σ : (x : X) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {μ₁ μ₂ : X → G} {μ₃ : X → G'}
    (h : IsQuasiHamiltonian 𝓘(ℝ, F) (m.prod (m.prod n)) σ fun x => (μ₁ x, μ₂ x, μ₃ x)) {d d' : ℕ}
    {M : QuasiHamiltonianSpace.{0} m₀ d} {M' : QuasiHamiltonianSpace.{0} m₀ d'}
    (hM : IsInternalFusion m φ σ μ₁ μ₂ μ₃ M) (hM' : IsInternalFusion m φ σ μ₂ μ₁ μ₃ M') :
    M.IsIsomorphic M' :=
  let ⟨e, hM⟩ := hM
  let ⟨e', hM'⟩ := hM'
  let ⟨R, _, _, _, H⟩ := FurtherTheory.QuasiHamiltonian.exists_braid_internalFusion φ h e e'
    hM.1 hM'.1 hM.2.2 hM'.2.2 hM.2.1 hM'.2.1
  ⟨R, H R (.inl rfl)⟩

end Internal

end Isomorphism

section Plane

open PlaneRotation

attribute [local instance] rotCharts lieGroup_rot

/-- The right angles turn the plane linearly and keep its area form. -/
theorem exists_turn :
    letI := rotAction
    ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane, (∀ v, g • v = L v) ∧
      ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε :=
  fun g => ⟨turn g, fun _ => rfl, fun ε => pullback_turn ε g⟩

/-- The plane turned by right angles, with `ε` times its area form and the moment value `1`. -/
def turnedPlane (ε : ℝ) (hε : ε ≠ 0) : QuasiHamiltonianSpace.{0} rotForm 2 :=
  letI := rotAction
  ⟨Plane, area ε, fun _ => 1, isQuasiHamiltonian exists_turn hε⟩

/-- The turned plane as a loop group space: a loop acts by its value at `0`, the form is the area
form and the moment value is `0`. -/
def turnedPlaneOfLoops (s : ℝ) [Fact (1 / 2 < s)] : HamiltonianLoopSpace.{0} rotForm s :=
  letI := rotAction
  letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  ⟨Plane, Plane, area 1, fun _ => 0, isHamiltonianLoopSpace exists_turn one_ne_zero⟩

/-- The group moves a point of the turned plane. -/
theorem exists_smul_ne_turnedPlane :
    ∃ (g : Rot) (p : (turnedPlane 1 one_ne_zero).carrier), g • p ≠ p := by
  refine ⟨Multiplicative.ofAdd 1, (!₂[1, 0] : Plane), fun h => ?_⟩
  have h1 : quarter !₂[1, 0] = !₂[1, 0] := turn_gen ▸ h
  simpa using congrArg (fun v : Plane => v 0) h1

/-- An isomorphism carries a trivial action to a trivial action. -/
theorem smul_eq_of_isIsomorphic {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ}
    (X X' : QuasiHamiltonianSpace.{0} m d) (h : X.IsIsomorphic X')
    (ht : ∀ (g : G) (p : X.carrier), g • p = p) (g : G) (p' : X'.carrier) : g • p' = p' := by
  obtain ⟨f, hf, -⟩ := h
  obtain ⟨p, rfl⟩ := f.toEquiv.surjective p'
  exact (hf g p).symm.trans (congrArg f (ht g p))

/-- An isomorphism of loop group spaces carries a trivial action to a trivial action. -/
theorem smul_eq_of_isIsomorphic_loop {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N N' : HamiltonianLoopSpace.{0} m s) (h : N.IsIsomorphic N')
    (ht : ∀ (γ : SobolevLoop E G s) (x : N.carrier), γ • x = x) (γ : SobolevLoop E G s)
    (x' : N'.carrier) : γ • x' = x' := by
  obtain ⟨e, he, -⟩ := h
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective x'
  exact (he γ x).symm.trans (congrArg e (ht γ x))

/-- The two-form matters: the two orientations of the turned plane give spaces with the same
action and moment map that are not isomorphic. -/
theorem not_isIsomorphic_orientation :
    ∃ M M' : QuasiHamiltonianSpace.{0} rotForm 2, Nonempty M.carrier ∧
      (∃ f : M.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ M'.carrier, (∀ (g : Rot) p, f (g • p) = g • f p) ∧
        ∀ p, M'.momentMap (f p) = M.momentMap p) ∧
      ¬ M.IsIsomorphic M' :=
  exists_not_isIsomorphic_of_form

/-- The two orientations of the turned plane give loop group spaces with the same action and
moment map that are not isomorphic. -/
theorem not_isIsomorphic_orientation_loop :
    ∃ N N' : HamiltonianLoopSpace.{0} rotForm s,
      (∃ f : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier,
        (∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Rot s) (x : N.carrier),
          f (γ • x) = γ • f x) ∧ ∀ x, N'.momentMap (f x) = N.momentMap x) ∧
      ¬ N.IsIsomorphic N' := by
  let := rotAction
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  have hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane, (∀ v, g • v = L v) ∧
      ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε :=
    fun g => ⟨turn g, fun _ => rfl, fun ε => pullback_turn ε g⟩
  have : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  refine ⟨⟨Plane, Plane, area 1, fun _ => 0, isHamiltonianLoopSpace hact one_ne_zero⟩,
    ⟨Plane, Plane, area (-1), fun _ => 0, isHamiltonianLoopSpace hact (by norm_num)⟩,
    ⟨Diffeomorph.refl (𝓡 2) Plane ∞, fun _ _ => rfl,
      fun _ => Subsingleton.elim (α := LoopConnection (EuclideanSpace ℝ (Fin 0)) s) _ _⟩, ?_⟩
  rintro ⟨f, hf, hp, -⟩
  obtain ⟨c₀, -, hc₀⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s)
  refine false_of_commute_of_pullback
    ((f.contMDiff (0 : Plane)).mdifferentiableAt (by simp)).differentiableAt (fun p => ?_) hp
  rw [← turn_gen, ← hc₀ (Multiplicative.ofAdd 1) (0 : AddCircle (1 : ℝ))]
  exact hf _ p

/-- In the turned plane without its centre every point is moved by a loop. -/
theorem exists_smul_ne_restrict_punctured :
    ∃ hV, ∀ x : ((turnedPlaneOfLoops s).restrict
        (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens Plane) hV).carrier,
      ∃ γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Rot s, γ • x ≠ x := by
  let := rotAction
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  have hfix : ∀ γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Rot s, γ • (0 : Plane) = 0 := fun γ =>
    map_zero (turn (γ (0 : AddCircle (1 : ℝ))))
  refine ⟨fun γ (x : Plane) hx h0 => hx ?_, fun x => ?_⟩
  · exact (inv_smul_smul γ x).symm.trans ((congrArg (γ⁻¹ • ·) h0).trans (hfix γ⁻¹))
  · obtain ⟨c₀, -, hc₀⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s)
    refine ⟨c₀ (Multiplicative.ofAdd 1), fun h => x.2 ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : Plane, v = x.1 := ⟨_, rfl⟩
    have h1 : quarter v = v := by
      rw [← turn_gen, ← hc₀ (Multiplicative.ofAdd 1) (0 : AddCircle (1 : ℝ)), hv]
      exact congrArg Subtype.val h
    have h2 := congrArg (fun v : Plane => v 0) h1
    have h3 := congrArg (fun v : Plane => v 1) h1
    simp only [quarter_apply_zero, quarter_apply_one] at h2 h3
    exact hv.symm.trans (PiLp.ext fun i => by fin_cases i <;> simp <;> linarith)

/-- A bijection with a vanishing partial derivative does not present a fibre product. -/
theorem not_isFibreProduct_cube :
    ¬(turnedPlaneOfLoops s).IsFibreProduct (turnedPlane 1 one_ne_zero)
      fun v : Plane => (v 0 ^ 3) • (!₂[1, 0] : Plane) + v 1 • !₂[0, 1] := fun hi => by
  obtain ⟨-, -, -, hd⟩ := hi
  have hq : HasFDerivAt (fun v : Plane => (v 0 ^ 3) • (!₂[1, 0] : Plane) + v 1 • !₂[0, 1])
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (!₂[0, 1] : Plane)) 0 := by
    have h0 : HasFDerivAt (fun v : Plane => v 0 ^ 3) (0 : Plane →L[ℝ] ℝ) 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).comp_hasFDerivAt_of_eq (0 : Plane)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (map_zero _).symm).congr_fderiv
          (by simp)
    simpa using (h0.smul_const (!₂[1, 0] : Plane)).fun_add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const (!₂[0, 1] : Plane))
  have hsub : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  obtain ⟨u, -, hu⟩ := (hd (0 : Plane) 0 0).2 ((map_zero _).trans (map_zero _).symm)
  have key : ∀ w : Plane, w 1 = 0 → w = u := fun w hw => hu w ⟨by
    refine (DFunLike.congr_fun hq.hasMFDerivAt.mfderiv w).trans ?_
    show w 1 • (!₂[0, 1] : Plane) = 0
    rw [hw, zero_smul], Subsingleton.elim (α := LoopConnection (EuclideanSpace ℝ (Fin 0)) s) _ _⟩
  have := (key !₂[1, 0] (by simp)).trans (key 0 rfl).symm
  simpa using congrArg (fun v : Plane => v 0) this

end Plane

section Values

open Manifold

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- In every space two generating fields pair by the formula of conjugacy classes at the value of
the moment map; where the square of that value is central they pair to zero. -/
theorem form_generatingVectorField {d : ℕ} (M : QuasiHamiltonianSpace.{0} m d) (p : M.carrier)
    (ξ η : GroupLieAlgebra 𝓘(ℝ, E) G) :
    M.form p ![generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p, generatingVectorField 𝓘(ℝ, E) (𝓡 d) η p] =
        1 / 2 * (m.form (adjointRep 𝓘(ℝ, E) (M.momentMap p) ξ) η -
          m.form (adjointRep 𝓘(ℝ, E) (M.momentMap p) η) ξ) ∧
      ((∀ g : G, Commute (M.momentMap p * M.momentMap p) g) →
        M.form p ![generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p,
          generatingVectorField 𝓘(ℝ, E) (𝓡 d) η p] = 0) :=
  ⟨M.isQuasiHamiltonian.apply_generatingVectorField_pair p ξ η,
    fun h => M.isQuasiHamiltonian.apply_generatingVectorField_pair_eq_zero p h ξ η⟩

/-- The double is a space of two copies of the group: the pair `(g₁, g₂)` acts by
`(g₁ a g₂⁻¹, g₂ b g₁⁻¹)`, the moment map is `(a b, a⁻¹ b⁻¹)`. -/
theorem exists_doublePair [T2Space G] (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    letI : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
    ∃ (_ : LieGroup 𝓘(ℝ, E × E) ∞ (G × G)) (m₂ : OrthogonalStructure 𝓘(ℝ, E × E) (G × G))
      (d : ℕ) (M : QuasiHamiltonianSpace.{0} m₂ d) (e : M.carrier ≃ₜ G × G),
      (∀ X Y : E × E, m₂.form X Y = m.form X.1 Y.1 + m.form X.2 Y.2) ∧
      (∀ (g : G × G) (p : M.carrier),
        e (g • p) = (g.1 * (e p).1 * g.2⁻¹, g.2 * (e p).2 * g.1⁻¹)) ∧
      (∀ p, M.momentMap p = ((e p).1 * (e p).2, (e p).1⁻¹ * (e p).2⁻¹)) ∧
      M.form = Manifold.pullback (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) e m.doubleForm := by
  let _ : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
  have hI : 𝓘(ℝ, E × E) = 𝓘(ℝ, E).prod 𝓘(ℝ, E) := modelWithCornersSelf_prod
  have key : ∀ (J : ModelWithCorners ℝ (E × E) (E × E)) (hJ : J = 𝓘(ℝ, E).prod 𝓘(ℝ, E)),
      ∃ (_ : LieGroup J ∞ (G × G)) (m' : OrthogonalStructure J (G × G)),
        (∀ X Y : E × E, m'.form X Y = m.form X.1 Y.1 + m.form X.2 Y.2) ∧
        (letI := doublePairAction G
        IsQuasiHamiltonian (I := J) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) m' m.doubleForm
          fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) := by
    intro J hJ
    subst hJ
    exact ⟨inferInstanceAs (LieGroup (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (G × G)), m.prod m,
      fun _ _ => rfl, isQuasiHamiltonian_doubleForm m hm⟩
  obtain ⟨hL, m₂, hm₂, hq⟩ := key _ hI
  obtain ⟨d, M, e, -, h₁, h₂, h₃⟩ := QuasiHamiltonianSpace.exists_doublePair m₂ hq
  exact ⟨hL, m₂, d, M, e, hm₂, h₁, h₂, h₃⟩

/-- The point is a unit: there is a point of moment value `1`, and fusing any space with it gives
the space back. -/
theorem exists_unit (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) :
    ∃ (P : QuasiHamiltonianSpace.{0} m 0) (d' : ℕ) (F : QuasiHamiltonianSpace.{0} m d')
      (e : F.carrier ≃ₜ P.carrier × M.carrier), Subsingleton P.carrier ∧ Nonempty P.carrier ∧
      (∀ p, P.momentMap p = 1) ∧
      (∀ q, F.momentMap q = P.momentMap (e q).1 * M.momentMap (e q).2) ∧
      F.form = Manifold.pullback (𝓡 d') ((𝓡 0).prod (𝓡 d)) e (fusedForm P M) ∧
      F.IsIsomorphic M := by
  let := trivialAction G (EuclideanSpace ℝ (Fin 0))
  let P : QuasiHamiltonianSpace.{0} m 0 :=
    ⟨EuclideanSpace ℝ (Fin 0), 0, fun _ => 1, isQuasiHamiltonian_point (𝓡 0)⟩
  have : Subsingleton P.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨d', F, e, h⟩ := QuasiHamiltonianSpace.exists_fusion_point hm M P
    (0 : EuclideanSpace ℝ (Fin 0)) fun _ => rfl
  exact ⟨P, d', F, e, this, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩, fun _ => rfl, h⟩

/-- For the circle a trivial action makes the moment map constant to first order. -/
theorem mfderiv_momentMap_eq_zero {d : ℕ} (X : QuasiHamiltonianSpace.{0} circleInner d)
    (h : ∀ (g : Circle) (p : X.carrier), g • p = p) (p : X.carrier) :
    mfderiv (𝓡 d) (𝓡 1) X.momentMap p = 0 := by
  have hgen : ∀ ξ, generatingVectorField (𝓡 1) (𝓡 d) (G := Circle) ξ p = 0 := fun ξ => by
    rw [generatingVectorField, show (fun g : Circle => g • p) = fun _ => p from
      funext fun g => h g p, mfderiv_const]
    rfl
  have hA : ∀ z : EuclideanSpace ℝ (Fin 1), adjointEquiv (𝓡 1) (X.momentMap p) z = z := fun z => by
    show adjointRep (𝓡 1) (X.momentMap p) z = z
    unfold adjointRep
    rw [show (fun b : Circle => X.momentMap p * b * (X.momentMap p)⁻¹) = id from funext fun b => by
      rw [mul_comm (X.momentMap p) b, mul_inv_cancel_right]; rfl, mfderiv_id]
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  let a : EuclideanSpace ℝ (Fin 1) := momentDeriv (𝓡 1) (𝓡 d) X.momentMap p v
  have ha : a = 0 := by
    refine circleInner.bilin_eq_zero circleInner_pos a ?_
    have hmo := X.isQuasiHamiltonian.moment p a v
    rw [hA, show infinitesimalAt (G := Circle) (𝓡 1) (𝓡 d) p a = 0 from hgen a, map_zero,
      LinearMap.zero_apply] at hmo
    simp only [map_add] at hmo
    linarith
  have hinv : ∀ u, mfderiv (𝓡 1) (𝓡 1) (fun k : Circle => (X.momentMap p)⁻¹ * k) (X.momentMap p) u
      = 0 → u = 0 := fun u hu => by
    have hc := mfderiv_comp_apply_of_eq (I'' := 𝓡 1) (g := fun k : Circle => X.momentMap p * k)
      (f := fun k : Circle => (X.momentMap p)⁻¹ * k) (X.momentMap p)
      (mdifferentiableAt_const_mul _ ((X.momentMap p)⁻¹ * X.momentMap p))
      (mdifferentiableAt_const_mul _ _) rfl u
    rw [show (fun k : Circle => X.momentMap p * k) ∘ (fun k : Circle => (X.momentMap p)⁻¹ * k) = id
      from funext fun k => mul_inv_cancel_left _ k, mfderiv_id, hu] at hc
    exact hc.trans (map_zero _)
  exact hinv _ ha

variable [CompactSpace G] [T2Space G] [ConnectedSpace G]

/-- A holonomy manifold is the quotient by the based loops up to homeomorphism, for every group. -/
theorem exists_homeomorph_holonomyQuotient (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
    (q : N.carrier → M.carrier) (h : M.IsHolonomyManifoldOf N q) (hN : IsProperMap N.momentMap) :
    ∃ f : HolonomyQuotient E G s N.carrier ≃ₜ M.carrier, ∀ x, f (Quotient.mk _ x) = q x :=
  h.exists_homeomorph hm hN

/-- The converse construction is unique: loop group spaces with proper moment maps and the same
holonomy manifold are isomorphic. -/
theorem isIsomorphic_of_holonomyManifold {d : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    (N N' : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier)
    (q' : N'.carrier → M.carrier) (hN : IsProperMap N.momentMap) (hN' : IsProperMap N'.momentMap)
    (h : M.IsHolonomyManifoldOf N q) (h' : M.IsHolonomyManifoldOf N' q') : N.IsIsomorphic N' :=
  HamiltonianLoopSpace.isIsomorphic_of_isHolonomyManifoldOf hN hN' h h'

/-- Over every conjugacy class there is a loop group space whose holonomy manifold is the class: the
moment map is a homeomorphism onto it and generating fields span the tangent spaces. -/
theorem exists_classLoopSpace (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
      (q : N.carrier → M.carrier) (e : M.carrier ≃ₜ conjugatesOf c),
      N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap ∧
      (∀ p, (e p : G) = M.momentMap p) ∧
      ∀ p : M.carrier, Surjective fun ξ : GroupLieAlgebra 𝓘(ℝ, E) G =>
        generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p :=
  let ⟨d, M, N, q, e, hF, hH, hN, he, h⟩ := HamiltonianLoopSpace.exists_classLoopSpace hm c
  ⟨d, M, N, q, e, hF, hH, hN, he, fun p => (h p).1⟩

/-- Every compact quasi-Hamiltonian space has a fibre product with the connections: a loop group
space with proper moment map, whose holonomy manifold it is. -/
theorem exists_isFibreProduct (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) [CompactSpace M.carrier] :
    ∃ (N : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier),
      N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap :=
  M.exists_isFibreProduct hm

/-- A loop group space with proper moment map is the fibre product of its holonomy manifold and the
connections. -/
theorem isFibreProduct_of_isHolonomyManifoldOf {d : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    (N : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier) (h : M.IsHolonomyManifoldOf N q)
    (hN : IsProperMap N.momentMap) : N.IsFibreProduct M q :=
  StatementNotions.LoopGroup.isFibreProduct_of_isHolonomyManifold N M h.1 hN

/-- Smooth families of points of a fibre product are the pairs of a smooth family in `M` and one of
connections that have the same values in `G`. -/
theorem existsUnique_family_of_isFibreProduct {d k : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    (N : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier) (h : N.IsFibreProduct M q)
    (a : EuclideanSpace ℝ (Fin k) → M.carrier) (ha : ContMDiff (𝓡 k) (𝓡 d) ∞ a)
    (b : EuclideanSpace ℝ (Fin k) → LoopConnection E s)
    (hb : ContMDiff (𝓡 k) 𝓘(ℝ, LoopConnection E s) ∞ b)
    (hab : ∀ t, M.momentMap (a t) = loopHolonomy (b t) 1) :
    ∃! f : EuclideanSpace ℝ (Fin k) → N.carrier, ContMDiff (𝓡 k) 𝓘(ℝ, N.Model) ∞ f ∧
      (∀ t, q (f t) = a t) ∧ ∀ t, N.momentMap (f t) = b t :=
  FurtherNotions.LoopGroup.existsUnique_lift h ha hb hab

/-- Two fibre products over one space are the same manifold. -/
theorem existsUnique_diffeomorph_of_isFibreProduct {d : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    (N N' : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier)
    (q' : N'.carrier → M.carrier) (h : N.IsFibreProduct M q) (h' : N'.IsFibreProduct M q') :
    ∃! e : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier,
      (∀ x, q' (e x) = q x) ∧ ∀ x, N'.momentMap (e x) = N.momentMap x :=
  FurtherNotions.LoopGroup.existsUnique_diffeomorph h h'

omit [ConnectedSpace G] in
/-- A restriction of a fibre product is a fibre product over the same space only if nothing is left
out. -/
theorem isFibreProduct_restrict_iff {d : ℕ} (M : QuasiHamiltonianSpace.{0} m d)
    (N : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier) (h : N.IsFibreProduct M q)
    (V : TopologicalSpace.Opens N.carrier) (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V) :
    (N.restrict V hV).IsFibreProduct M (fun x : V => q x) ↔ V = ⊤ := by
  refine ⟨fun h' => top_le_iff.1 fun x _ => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (h'.2.2.1 (q x, N.momentMap x)).2 ((h.2.2.1 _).1 ⟨x, rfl⟩)
    exact h.2.1 (a₁ := (show V from y).1) (a₂ := x) hy ▸ (show V from y).2
  · rintro rfl
    have hval : MDifferentiable 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
        (Subtype.val : (⊤ : TopologicalSpace.Opens N.carrier) → N.carrier) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
    have hq : ∀ (x : (⊤ : TopologicalSpace.Opens N.carrier)) (u : N.Model),
        mfderiv 𝓘(ℝ, N.Model) (𝓡 d) (fun y : (⊤ : TopologicalSpace.Opens N.carrier) => q y) x u =
          mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q (x : N.carrier) u := fun x u => by
      have h1 := mfderiv_comp_apply x (h.1.mdifferentiable (by simp) (x : N.carrier)) (hval x) u
      rw [Manifold.mfderiv_opens_subtype_val] at h1
      exact h1
    have hΨ : ∀ (x : (⊤ : TopologicalSpace.Opens N.carrier)) (u : N.Model),
        mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s)
            (fun y : (⊤ : TopologicalSpace.Opens N.carrier) => N.momentMap y) x u =
          mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap (x : N.carrier) u :=
      fun x u => by
        have h1 := mfderiv_comp_apply x
          (N.isHamiltonian.contMDiff_momentMap.mdifferentiable (by simp) (x : N.carrier)) (hval x) u
        rw [Manifold.mfderiv_opens_subtype_val] at h1
        exact h1
    have hs : ContMDiff 𝓘(ℝ, N.Model) (𝓡 d) ∞
        (q ∘ (Subtype.val : (⊤ : TopologicalSpace.Opens N.carrier) → N.carrier)) :=
      h.1.comp contMDiff_subtype_val
    refine ⟨hs, fun x y e => Subtype.ext (h.2.1 e), fun p =>
      Iff.trans ⟨fun ⟨x, hx⟩ => ⟨x.1, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, trivial⟩, hx⟩⟩ (h.2.2.1 p),
      fun x v α => Iff.trans (existsUnique_congr fun u => ?_) (h.2.2.2 x.1 v α)⟩
    exact and_congr (Eq.congr_left (hq x u)) (Eq.congr_left (hΨ x u))

omit [ConnectedSpace G] in
/-- An open set of connections that the gauge action keeps cuts out an invariant open subspace,
with these moment values. -/
theorem exists_restrict_preimage (N : HamiltonianLoopSpace.{0} m s)
    (U : Set (LoopConnection E s)) (hU : IsOpen U)
    (hinv : ∀ (γ : SobolevLoop E G s), ∀ A ∈ U, γ.gaugeAction A ∈ U) :
    ∃ (V : TopologicalSpace.Opens N.carrier)
      (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V),
      (∀ x, x ∈ V ↔ N.momentMap x ∈ U) ∧
        Set.range (N.restrict V hV).momentMap = Set.range N.momentMap ∩ U :=
  N.exists_restrict_preimage U hU hinv

end Values

section SpecialUnitary

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- The unit quaternion `i`. -/
def unitI : Metric.sphere (0 : ℍ[ℝ]) 1 := ⟨Quaternion.ofFour 0 1 0 0, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num⟩

/-- The unit quaternion `j`. -/
def unitJ : Metric.sphere (0 : ℍ[ℝ]) 1 := ⟨Quaternion.ofFour 0 0 1 0, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num⟩

/-- `i` and `j` do not commute. -/
theorem unitJ_mul_unitI_ne : unitJ * unitI ≠ unitI * unitJ := fun h => by
  have h' := congrArg (fun x : Metric.sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).imK) h
  norm_num [unitI, unitJ] at h'

/-- Where the square of the value is central the form can vanish although the group moves the
points: the class of `i` in `SU(2)`. -/
theorem exists_class_zero_form :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d), (∀ X, X ≠ 0 → 0 < m.form X X) ∧ M.form = 0 ∧
      ∃ (g : Metric.sphere (0 : ℍ[ℝ]) 1) (p : M.carrier), g • p ≠ p := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure_unitQuaternions
  obtain ⟨d, M, e, he, hsmul, hsurj⟩ :=
    QuasiHamiltonianSpace.exists_conjugacyClass_generated hm unitI
  refine ⟨m, d, M, hm, funext fun p => ContinuousAlternatingMap.ext_fin_two fun u w => ?_,
    unitJ, e.symm ⟨unitI, mem_conjugatesOf_self⟩, fun h => unitJ_mul_unitI_ne ?_⟩
  · obtain ⟨ξ, rfl⟩ := hsurj p u
    obtain ⟨η, rfl⟩ := hsurj p w
    refine M.isQuasiHamiltonian.apply_generatingVectorField_pair_eq_zero p (fun g => ?_) ξ η
    obtain ⟨k, hk⟩ := isConj_iff.1 ((e p).2 : IsConj unitI (e p : Metric.sphere (0 : ℍ[ℝ]) 1))
    rw [← he p, ← hk]
    have hz : ∀ x : Metric.sphere (0 : ℍ[ℝ]) 1, Commute (unitI * unitI) x := fun x =>
      Subtype.ext (by
        show (Quaternion.ofFour 0 1 0 0 * Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) * (x : ℍ[ℝ]) =
          (x : ℍ[ℝ]) * (Quaternion.ofFour 0 1 0 0 * Quaternion.ofFour 0 1 0 0)
        ext <;> simp)
    rw [show k * unitI * k⁻¹ * (k * unitI * k⁻¹) = k * (unitI * unitI) * k⁻¹ by group,
      ← (hz k).eq, mul_inv_cancel_right]
    exact hz g
  · have h' := congrArg (fun q => (e q : Metric.sphere (0 : ℍ[ℝ]) 1)) h
    simp only [hsmul, Homeomorph.apply_symm_apply] at h'
    exact mul_inv_eq_iff_eq_mul.1 h'

/-- For the classes of `i` and `j` in `SU(2)` the two fusion products are isomorphic, but not by
the exchange of the factors: it does not keep the moment map. -/
theorem exists_fusion_swap_ne :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d₁ d₂ d d' : ℕ)
      (M₁ : QuasiHamiltonianSpace.{0} m d₁) (M₂ : QuasiHamiltonianSpace.{0} m d₂)
      (M : QuasiHamiltonianSpace.{0} m d) (M' : QuasiHamiltonianSpace.{0} m d')
      (e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier)
      (e' : M'.carrier ≃ₘ⟮𝓡 d', (𝓡 d₂).prod (𝓡 d₁)⟯ M₂.carrier × M₁.carrier),
      IsFusion M₁ M₂ M e ∧ IsFusion M₂ M₁ M' e' ∧ M.IsIsomorphic M' ∧
        ∃ p, M'.momentMap (e'.symm (e p).swap) ≠ M.momentMap p := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure_unitQuaternions
  obtain ⟨d₁, M₁, e₁, he₁, -, -⟩ := QuasiHamiltonianSpace.exists_conjugacyClass_generated hm unitI
  obtain ⟨d₂, M₂, e₂, he₂, -, -⟩ := QuasiHamiltonianSpace.exists_conjugacyClass_generated hm unitJ
  obtain ⟨d, M, e, h⟩ := exists_isFusion hm M₁ M₂
  obtain ⟨d', M', e', h'⟩ := exists_isFusion hm M₂ M₁
  let x : M₁.carrier := e₁.symm ⟨unitI, mem_conjugatesOf_self⟩
  let y : M₂.carrier := e₂.symm ⟨unitJ, mem_conjugatesOf_self⟩
  have hx : M₁.momentMap x = unitI := by rw [← he₁, Homeomorph.apply_symm_apply]
  have hy : M₂.momentMap y = unitJ := by rw [← he₂, Homeomorph.apply_symm_apply]
  refine ⟨m, d₁, d₂, d, d', M₁, M₂, M, M', e, e', h, h', (isIsomorphic_fusion_comm h h').1,
    e.symm (x, y), ?_⟩
  rw [h.2.1, h'.2.1, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
  show M₂.momentMap y * M₁.momentMap x ≠ M₁.momentMap x * M₂.momentMap y
  rw [hx, hy]
  exact unitJ_mul_unitI_ne

/-- Over the double of `SU(2)` the points whose holonomy is not `1` form a restriction that is
neither empty nor the whole space. -/
theorem exists_restrict_double :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1))
      (N : HamiltonianLoopSpace.{0} m s) (V : TopologicalSpace.Opens N.carrier)
      (hV : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s),
        ∀ x ∈ V, γ • x ∈ V),
      Nonempty (N.restrict V hV).carrier ∧
      Set.range (N.restrict V hV).momentMap = Set.range N.momentMap ∩
        {A | (loopHolonomy A 1 : Metric.sphere (0 : ℍ[ℝ]) 1) ≠ 1} ∧
      Set.range (N.restrict V hV).momentMap ≠ Set.range N.momentMap := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure_unitQuaternions
  have : ConnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)
  obtain ⟨d, M, e, -, -, -, hmom, -⟩ := exists_quasiHamiltonianSpace_double m hm
  have : CompactSpace M.carrier := e.symm.compactSpace
  obtain ⟨N, q, hF, hH, -⟩ := M.exists_isFibreProduct (s := s) hm
  obtain ⟨hq, -, hR, -⟩ := hF
  have hx : ∀ x, M.momentMap (q x) = loopHolonomy (N.momentMap x) 1 := fun x =>
    (hR (q x, N.momentMap x)).1 ⟨x, rfl⟩
  have hpoint : ∀ p, ∃ x, q x = p := fun p => IsHolonomyManifold.surjective hH.1 p
  let V : TopologicalSpace.Opens N.carrier :=
    ⟨{x | M.momentMap (q x) ≠ 1}, isOpen_ne.preimage
      (M.isQuasiHamiltonian.contMDiff_momentMap.continuous.comp hq.continuous)⟩
  have hV : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s),
      ∀ x ∈ V, γ • x ∈ V := fun γ x hxV => by
    show M.momentMap (q (γ • x)) ≠ 1
    rw [IsHolonomyManifold.map_smul hH.1, M.isQuasiHamiltonian.momentMap_smul, ne_eq,
      conj_eq_one_iff]
    exact hxV
  obtain ⟨x₁, hx₁⟩ := hpoint (e.symm (unitI, unitJ))
  obtain ⟨x₀, hx₀⟩ := hpoint (e.symm (1, 1))
  have h₁ : M.momentMap (q x₁) ≠ 1 := by
    rw [hx₁, hmom, e.apply_symm_apply]
    intro h
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact unitJ_mul_unitI_ne h.symm
  refine ⟨m, N, V, hV, ⟨⟨x₁, h₁⟩⟩, Set.ext fun A => ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.1, rfl⟩, ?_⟩
    show (loopHolonomy (N.momentMap x.1) 1 : Metric.sphere (0 : ℍ[ℝ]) 1) ≠ 1
    rw [← hx]
    exact x.2
  · rintro ⟨⟨x, rfl⟩, hA⟩
    exact ⟨⟨x, fun h => hA ((hx x).symm.trans h)⟩, rfl⟩
  · obtain ⟨y, hy⟩ := h.ge ⟨x₀, rfl⟩
    refine y.2 ?_
    rw [hx, show N.momentMap y.1 = N.momentMap x₀ from hy, ← hx, hx₀, hmom, e.apply_symm_apply]
    simp

end SpecialUnitary

section Failing

open PlaneRotation

attribute [local instance] rotCharts lieGroup_rot

/-- The moment value is part of being a holonomy manifold: two points that are holonomy manifolds
of one nonempty space have the same value. -/
theorem momentMap_eq_of_isHolonomyManifoldOf {a b : Circle}
    (N : HamiltonianLoopSpace.{0} circleInner s) (X X' : QuasiHamiltonianSpace.{0} circleInner 0)
    (q : N.carrier → X.carrier) (q' : N.carrier → X'.carrier) (x : N.carrier)
    (hX : ∀ p, X.momentMap p = a) (hX' : ∀ p, X'.momentMap p = b)
    (h : X.IsHolonomyManifoldOf N q) (h' : X'.IsHolonomyManifoldOf N q') : a = b := by
  rw [← hX (q x), IsHolonomyManifold.momentMap_eq h.1 x,
    ← IsHolonomyManifold.momentMap_eq h'.1 x, hX']

/-- The two-form is part of being a holonomy manifold: the plane with area form `ε` is the
holonomy manifold of the plane with area form `1` exactly for `ε = 1`. -/
theorem isHolonomyManifoldOf_area_iff (ε : ℝ) (hε : ε ≠ 0) :
    (turnedPlane ε hε).IsHolonomyManifoldOf (turnedPlaneOfLoops s) (id : Plane → Plane) ↔
      ε = 1 := by
  have hid : Manifold.pullback (𝓡 2) (𝓡 2) (id : Plane → Plane) (area ε) = area ε :=
    funext fun x => by
      ext w
      rw [Manifold.pullback_apply, mfderiv_id]
      rfl
  have hsum : area 1 + Manifold.pullback (𝓡 2) 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 0)) s)
      (fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s))
      (loopConnectionForm rotForm) = area 1 := by
    rw [loopConnectionForm_eq_zero, Manifold.pullback_zero, add_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : area ε = area 1 := hid.symm.trans (h.2.trans hsum)
    have h3 := congrArg (fun σ : (x : Plane) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ =>
      σ 0 ![!₂[1, 0], !₂[0, 1]]) h2
    simpa [area_apply] using h3
  · subst h
    let := rotAction
    exact ⟨isHolonomyManifold_id exists_turn one_ne_zero, hid.trans hsum.symm⟩

end Failing

end

end LieGroup.CorrespondenceSanity
