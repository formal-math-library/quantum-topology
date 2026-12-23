/-
Tests for the Kuperberg invariant of a closed oriented 3-manifold.
-/
import Canon.Kuperberg.HeegaardInvariant
import Canon.Kuperberg.Invariant.Sanity

/-!
# Tests for the Kuperberg invariant of a closed oriented 3-manifold

* The link: the invariants are the values of `Kuperberg.IsValue`.
* The notion back, in the form of the source: fix integrals `Λ` and `μ` with `μ Λ = 1`. Then a
  scalar is an invariant of a closed 3-manifold exactly when the rule computes it, with these
  integrals, from a Heegaard diagram with its crossings, their order along the circles and
  their signs. So the choice of the integrals does not matter, and neither does the choice of
  the code of a diagram.
* Values: the 3-sphere has the invariant `1`, the product of the 2-sphere and the circle the
  invariant `dim A`, real projective three-space the trace of the antipode. For the group
  algebra of a finite group these are the numbers of homomorphisms from the fundamental group
  to the group: `1`, the order of the group and the number of elements of square `1`. They are
  stated also over the complex numbers, an algebraically closed field as in the source.
* Properties: the invariants of the ground field are `1`; the invariants of a group algebra
  over the rational numbers are positive integers; the dual Hopf algebra has the same
  invariants; for a cocommutative Hopf algebra they do not depend on the orientation.
* No scalar is an invariant outside the setting: for a Hopf algebra that is not involutive,
  such as Sweedler's, or whose dimension is zero in the field; for a manifold that is not
  compact, not of dimension three, with boundary or not connected.
-/

namespace Heegaard

namespace KuperbergInvariantSanity

open scoped Manifold ContDiff
open Module

section General

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The link. A scalar is a Kuperberg invariant exactly when it is a value in the sense of
`Kuperberg.IsValue`. -/
theorem isKuperbergInvariant_iff_isValue (o : Manifold.Orientation I M) (z : k) :
    IsKuperbergInvariant k A o z ↔ Kuperberg.IsValue k A o z :=
  Iff.rfl

/-- The notion back, in the form of the source. Let `A` be involutive with dimension not zero in
the field and let `M` be a closed manifold of dimension three. Take any integral `Λ` in `A`, any
integral `μ` on `A` with `μ Λ = 1` and any basis of `A`. Then `z` is a Kuperberg invariant of
`M` exactly when `M` has a Heegaard diagram, with the lists `lower` and `upper` of the crossings
along its circles and the signs `ε` of the crossings, from which the rule computes `z`: the
contraction with `Λ` on the lower circles, `μ` on the upper circles, the identity at the
crossings of sign `1` and the antipode at the others. In particular the choice of the integrals
and of the basis does not matter. -/
theorem isKuperbergInvariant_iff_exists_code (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) (h3 : finrank ℝ E = 3) [CompactSpace M]
    [BoundarylessManifold I M] {Λ : A} {μ : A →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ)
    (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) {n : ℕ} (b : Basis (Fin n) k A)
    (o : Manifold.Orientation I M) (z : k) :
    IsKuperbergInvariant k A o z ↔
      ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ)
        (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
        Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
        z = Kuperberg.contraction b ((List.ofFn lower).map fun l => (Λ, l))
          ((List.ofFn upper).map fun u => (μ, u))
          fun x => if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k :=
  Kuperberg.isValue_iff_of_integrals hS hd h3 hΛ hμ h1 b o z

/-- Property. A Hopf algebra with an invariant of some manifold is involutive, and its
dimension is not zero in the field. -/
theorem isInvolutory_and_finrank_ne_zero_of_isKuperbergInvariant
    {o : Manifold.Orientation I M} {z : k} (h : IsKuperbergInvariant k A o z) :
    Hopf.IsInvolutory k A ∧ (finrank k A : k) ≠ 0 :=
  ⟨Kuperberg.IsValue.isInvolutory h, Kuperberg.IsValue.finrank_ne_zero h⟩

/-- Property. A manifold with an invariant is compact and connected, of dimension three and
without boundary. -/
theorem closed_of_isKuperbergInvariant {o : Manifold.Orientation I M} {z : k}
    (h : IsKuperbergInvariant k A o z) :
    CompactSpace M ∧ ConnectedSpace M ∧ finrank ℝ E = 3 ∧ BoundarylessManifold I M :=
  ⟨h.2.2.2.1, Kuperberg.IsValue.connectedSpace h, h.2.2.1, h.2.2.2.2.1⟩

/-- Property (duality). For an involutive Hopf algebra whose dimension is not zero in the field,
the dual Hopf algebra has the same Kuperberg invariants, on every oriented manifold. -/
theorem isKuperbergInvariant_dualHopfAlgebra_iff (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) (o : Manifold.Orientation I M) (z : k) :
    IsKuperbergInvariant k (Hopf.dualHopfAlgebra k A) o z ↔ IsKuperbergInvariant k A o z :=
  Kuperberg.isValue_dualHopfAlgebra_iff hS hd o z

/-- Property (orientation). For a cocommutative Hopf algebra the Kuperberg invariants do not
depend on the orientation of the manifold. -/
theorem isKuperbergInvariant_neg_iff_of_isCocomm [Coalgebra.IsCocomm k A]
    (o : Manifold.Orientation I M) (z : k) :
    IsKuperbergInvariant k A (-o) z ↔ IsKuperbergInvariant k A o z :=
  Kuperberg.isValue_neg_iff_of_isCocomm o z

/-- Value (the ground field). For the field as a Hopf algebra over itself every Kuperberg
invariant of every manifold is `1`. -/
theorem eq_one_of_isKuperbergInvariant_self {k : Type*} [Field k]
    {o : Manifold.Orientation I M} {z : k} (h : IsKuperbergInvariant k k o z) : z = 1 :=
  Kuperberg.isValue_self_eq_one h

/-- Property (group algebras). For the group algebra of a finite group over the rational
numbers every Kuperberg invariant of every manifold is a positive integer. -/
theorem exists_nat_of_isKuperbergInvariant_groupAlgebra (G : Type*) [Group G] [Fintype G]
    {o : Manifold.Orientation I M} {z : ℚ}
    (h : IsKuperbergInvariant ℚ (MonoidAlgebra ℚ G) o z) : ∃ n : ℕ, 0 < n ∧ z = n :=
  Kuperberg.IsValue.exists_nat_of_groupAlgebra G h

/-- Non-example. Sweedler's Hopf algebra of dimension four over the rational numbers is not
involutive: no scalar is a Kuperberg invariant for it, on any manifold. -/
theorem not_isKuperbergInvariant_sweedler (o : Manifold.Orientation I M) (z : ℚ) :
    ¬ IsKuperbergInvariant ℚ (Hopf.Sweedler ℚ) o z :=
  Kuperberg.not_isValue_sweedler o z

/-- Non-example. The dimension `2` of the group algebra of the group of order two over the field
with two elements is zero in the field: no scalar is a Kuperberg invariant for it. -/
theorem not_isKuperbergInvariant_groupAlgebra_zmod_two (o : Manifold.Orientation I M)
    (z : ZMod 2) :
    ¬ IsKuperbergInvariant (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) o z :=
  Kuperberg.not_isValue_groupAlgebra_zmod_two o z

/-- Non-example. A manifold with a boundary point has no Kuperberg invariant. -/
theorem not_isKuperbergInvariant_of_mem_boundary {x : M} (h : x ∈ I.boundary M)
    (o : Manifold.Orientation I M) (z : k) : ¬ IsKuperbergInvariant k A o z :=
  Kuperberg.not_isValue_of_mem_boundary h o z

/-- Non-example. A manifold that is not connected, such as the empty manifold, has no Kuperberg
invariant. -/
theorem not_isKuperbergInvariant_of_not_connectedSpace (h : ¬ ConnectedSpace M)
    (o : Manifold.Orientation I M) (z : k) : ¬ IsKuperbergInvariant k A o z :=
  Kuperberg.not_isValue_of_not_connectedSpace h o z

end General

section Values

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Value (the 3-sphere). For a finite-dimensional involutive Hopf algebra whose dimension is
not zero in the field, the 3-sphere has the Kuperberg invariant `1`, for each of its
orientations. -/
theorem isKuperbergInvariant_sphere (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsKuperbergInvariant k A o 1 :=
  Kuperberg.isValue_sphere hS hd o

/-- Value (the product of the 2-sphere and the circle). For a finite-dimensional involutive
Hopf algebra `A` whose dimension is not zero in the field, the product of the 2-sphere and the
circle has the Kuperberg invariant `dim A`, for each of its orientations. -/
theorem isKuperbergInvariant_sphere_prod_circle (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) :
    IsKuperbergInvariant k A o (finrank k A : k) :=
  Kuperberg.isValue_sphere_prod_circle hS hd o

/-- Value (real projective three-space). For a finite-dimensional involutive Hopf algebra whose
dimension is not zero in the field, real projective three-space has, for each of its
orientations, the Kuperberg invariant `Tr(S)`, the trace of the antipode. Its Heegaard diagram
of genus one has two crossings, of equal signs. -/
theorem isKuperbergInvariant_projectiveSpace (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    IsKuperbergInvariant k A o (LinearMap.trace k A (HopfAlgebra.antipode k)) :=
  Kuperberg.isValue_projectiveSpace hS hd o

/-- Value (a diagram with crossings of both signs). The 3-sphere has a Heegaard diagram of genus
one whose circles cross three times, with the signs `1, -1, 1`. For integrals with `μ Λ = 1`
the scalar that the rule computes from it is a Kuperberg invariant of the 3-sphere, and it is
`1`, as for the diagram without circles: the antipode at the crossing of sign `-1` is needed
for this. -/
theorem isKuperbergInvariant_sphere_finger (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) {n : ℕ} (b : Basis (Fin n) k A) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    (∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardCode (Manifold.sphereOrientation 3) H₁ H₂ α β
        (fun _ => [(0 : Fin 3), 1, 2]) (fun _ => [(2 : Fin 3), 1, 0]) ![1, -1, 1]) ∧
    IsKuperbergInvariant k A (Manifold.sphereOrientation 3)
      (Kuperberg.contraction b [(Λ, [(0 : Fin 3), 1, 2])] [(μ, [(2 : Fin 3), 1, 0])]
        fun x => if (![1, -1, 1] : Fin 3 → ℤˣ) x = 1 then LinearMap.id
          else HopfAlgebra.antipode k) ∧
    Kuperberg.contraction b [(Λ, [(0 : Fin 3), 1, 2])] [(μ, [(2 : Fin 3), 1, 0])]
        (fun x => if (![1, -1, 1] : Fin 3 → ℤˣ) x = 1 then LinearMap.id
          else HopfAlgebra.antipode k) = 1 :=
  Kuperberg.isValue_sphere_finger hS hd b hΛ hμ h1

end Values

section GroupAlgebra

/-- Value (group algebras over the rational numbers). For the group algebra of a finite group
`G` the 3-sphere has the Kuperberg invariant `1`, the product of the 2-sphere and the circle
the invariant `|G|` and real projective three-space the invariant `#{g : g ^ 2 = 1}`: the
numbers of homomorphisms to `G` from the fundamental groups, which are trivial, infinite cyclic
and of order two. -/
theorem isKuperbergInvariant_groupAlgebra (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (o₁ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (o₂ : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    IsKuperbergInvariant ℚ (MonoidAlgebra ℚ G) o₁ 1 ∧
      IsKuperbergInvariant ℚ (MonoidAlgebra ℚ G)
        ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (Fintype.card G : ℚ) ∧
      IsKuperbergInvariant ℚ (MonoidAlgebra ℚ G) o₂
        ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : ℚ) :=
  ⟨Kuperberg.isValue_sphere_groupAlgebra G o₁,
    Kuperberg.isValue_sphere_prod_circle_groupAlgebra G,
    Kuperberg.isValue_projectiveSpace_groupAlgebra G o₂⟩

/-- Value. For the symmetric group on three letters, real projective three-space has the
Kuperberg invariant `4`: the unit and the three transpositions. -/
theorem isKuperbergInvariant_projectiveSpace_perm_three
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    IsKuperbergInvariant ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) o 4 :=
  Kuperberg.isValue_projectiveSpace_groupAlgebra_perm_three o

/-- Value (the setting of the source: an algebraically closed field). For the group algebra of
a finite group `G` over the complex numbers the 3-sphere has the Kuperberg invariant `1` and
the product of the 2-sphere and the circle the invariant `|G|`. -/
theorem isKuperbergInvariant_groupAlgebra_complex (G : Type*) [Group G] [Fintype G]
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsKuperbergInvariant ℂ (MonoidAlgebra ℂ G) o 1 ∧
      IsKuperbergInvariant ℂ (MonoidAlgebra ℂ G)
        ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (Fintype.card G : ℂ) := by
  have hd : (finrank ℂ (MonoidAlgebra ℂ G) : ℂ) = Fintype.card G := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℂ)]
  have hd' : (finrank ℂ (MonoidAlgebra ℂ G) : ℂ) ≠ 0 := by
    rw [hd]
    simp
  refine ⟨isKuperbergInvariant_sphere Hopf.isInvolutory_groupAlgebra hd' o, ?_⟩
  rw [← hd]
  exact isKuperbergInvariant_sphere_prod_circle Hopf.isInvolutory_groupAlgebra hd' _

end GroupAlgebra

section NonExamples

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Non-example. The Euclidean space of dimension three is not compact: it has no Kuperberg
invariant. -/
theorem not_isKuperbergInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (z : k) :
    ¬ IsKuperbergInvariant k A o z :=
  Kuperberg.not_isValue_euclideanSpace o z

/-- Non-example. The 2-sphere is a closed manifold of dimension two: it has no Kuperberg
invariant. -/
theorem not_isKuperbergInvariant_sphere_two
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (z : k) :
    ¬ IsKuperbergInvariant k A o z :=
  Kuperberg.not_isValue_sphere_two o z

end NonExamples

end KuperbergInvariantSanity

end Heegaard
