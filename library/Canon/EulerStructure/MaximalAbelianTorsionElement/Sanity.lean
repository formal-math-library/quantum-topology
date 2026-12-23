import Canon.EulerStructure.MaximalAbelianTorsionElement
import Canon.EulerStructure.MaximalAbelianTorsion.Sanity

/-!
# Tests for the maximal abelian torsion as an element of `Q(H₁(X))`

The element `Topology.CWComplex.maximalAbelianTorsion e ω` of `Q(H₁(X))` is tested against the
relation `Topology.CWComplex.IsMaximalAbelianTorsion` and against the torsions `τ^φ(X, e, ω)` of
which it is made.

* The link with the relation: an element `q` of `Q(H₁(X))` is a maximal abelian torsion in the
  sense of the relation if and only if it is the element `maximalAbelianTorsion e ω`; so the
  element does not depend on a choice.
* The components: for every projection `φ` of `ℤ[H₁(X)]` to a residue field of `Q(H₁(X))`, the
  torsion `τ^φ(X, e, ω)` is the class of `maximalAbelianTorsion e ω`, and an element of
  `Q(H₁(X))` all of whose components are these torsions is `maximalAbelianTorsion e ω`.
* The splitting: `Q(H₁(X))` has finitely many maximal ideals and is the product of its residue
  fields, and `τ(X, e, ω)` is the element whose components are the torsions
  `τ^φ(X, e, ω)`.  A complex with an Euler structure has Euler characteristic `0`.
* `τ(X, h e, ω) = h τ(X, e, ω)` and `τ(X, e, -ω) = - τ(X, e, ω)`.
* The circle `ℝ / ℤ` with one vertex and one edge: for the Euler structure of the vertex `a` and
  the edge `[b, b + 1]` of the line and the homology orientation of the class of a point and the
  fundamental class, `τ (t - 1) = - t ^ (a - b)`, where `t` is the generator of `H₁(S¹)` of
  winding number `1`; so `τ = - t ^ (a - b) (t - 1)⁻¹`.  For every Euler structure and homology
  orientation of the circle, `τ (t - 1) = ± g` for a group element `g`; the torsion is neither
  `0` nor `1`, it does not lie in the group ring, and the torsions of the Euler structures for
  one homology orientation are pairwise different.

The statements use the abbreviations `H₁ X`, `QH X`, `residueMap 𝔪` and `circleGenerator` of the
tests of the relation.
-/

namespace Topology.CWComplex.MaximalAbelianTorsionElementSanity

universe u

open AlgebraicTopology Topology.CWComplex MaximalAbelianTorsionSanity

section General

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] [ConnectedSpace X]

/-- The element `τ(X, e, ω)` is a maximal abelian torsion in the sense of the relation: each of
its components is a torsion `τ^φ(X, e, ω)`. -/
theorem isMaximalAbelianTorsion_maximalAbelianTorsion (e : EulerStructure X)
    (ω : HomologyOrientation X) : IsMaximalAbelianTorsion e ω (maximalAbelianTorsion e ω) :=
  Classical.choose_spec (show ∃ q, IsMaximalAbelianTorsion e ω q from
    (IsMaximalAbelianTorsion.existsUnique_of_connectedSpace e ω).exists)

/-- **The element and the relation.**  An element `q` of `Q(H₁(X))` is a maximal abelian
torsion of `(X, e, ω)` in the sense of the relation if and only if it is the element
`τ(X, e, ω)`.  In particular the element does not depend on the choice made in its definition. -/
theorem isMaximalAbelianTorsion_iff_eq (e : EulerStructure X) (ω : HomologyOrientation X)
    (q : QH X) : IsMaximalAbelianTorsion e ω q ↔ q = maximalAbelianTorsion e ω :=
  ⟨fun h => (existsUnique e ω).unique h (isMaximalAbelianTorsion_maximalAbelianTorsion e ω),
    fun h => h ▸ isMaximalAbelianTorsion_maximalAbelianTorsion e ω⟩

/-- **The components of the maximal abelian torsion.**  For every maximal ideal `𝔪` of
`Q(H₁(X))`, the class of `τ(X, e, ω)` in the residue field `Q(H₁(X)) ⧸ 𝔪` is a value of the
torsion `τ^φ(X, e, ω)` for the projection `φ` of `ℤ[H₁(X)]` to this field. -/
theorem isEulerTorsion_mk_maximalAbelianTorsion (e : EulerStructure X)
    (ω : HomologyOrientation X) (𝔪 : MaximalSpectrum (QH X)) :
    letI := Ideal.Quotient.field 𝔪.asIdeal
    IsEulerTorsion (residueMap 𝔪) e ω
      (Ideal.Quotient.mk 𝔪.asIdeal (maximalAbelianTorsion e ω)) :=
  isMaximalAbelianTorsion_maximalAbelianTorsion e ω 𝔪

/-- The component of `τ(X, e, ω)` in a residue field of `Q(H₁(X))` is the only value of the
torsion `τ^φ(X, e, ω)` for the projection `φ` to this field. -/
theorem isEulerTorsion_iff_eq_mk_maximalAbelianTorsion (e : EulerStructure X)
    (ω : HomologyOrientation X) (𝔪 : MaximalSpectrum (QH X)) :
    letI := Ideal.Quotient.field 𝔪.asIdeal
    ∀ t, IsEulerTorsion (residueMap 𝔪) e ω t ↔
      t = Ideal.Quotient.mk 𝔪.asIdeal (maximalAbelianTorsion e ω) := by
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  intro t
  exact ⟨fun h => (IsEulerTorsion.existsUnique (residueMap 𝔪) e ω).unique h
      (isEulerTorsion_mk_maximalAbelianTorsion e ω 𝔪),
    fun h => h ▸ isEulerTorsion_mk_maximalAbelianTorsion e ω 𝔪⟩

/-- **The maximal abelian torsion is determined by its components.**  An element `q` of
`Q(H₁(X))` whose class in every residue field `Q(H₁(X)) ⧸ 𝔪` is a value of the torsion
`τ^φ(X, e, ω)` for the projection `φ` to this field is the element `τ(X, e, ω)`. -/
theorem eq_maximalAbelianTorsion_of_forall_isEulerTorsion (e : EulerStructure X)
    (ω : HomologyOrientation X) (q : QH X)
    (h : ∀ 𝔪 : MaximalSpectrum (QH X),
      letI := Ideal.Quotient.field 𝔪.asIdeal
      IsEulerTorsion (residueMap 𝔪) e ω (Ideal.Quotient.mk 𝔪.asIdeal q)) :
    q = maximalAbelianTorsion e ω :=
  (isMaximalAbelianTorsion_iff_eq e ω q).1 h

/-- **The splitting of `Q(H₁(X))` into fields, and the torsion as the sum of its components.**
For a finite connected CW complex `X`, the ring `Q(H₁(X))` has finitely many maximal ideals and
is the product of its residue fields: the map sending an element to the family of its classes
in the residue fields is bijective.  If `t 𝔪` is a value of the torsion `τ^φ(X, e, ω)` for the
projection `φ` to the residue field of `𝔪`, for every maximal ideal `𝔪`, then the element with
the components `t 𝔪` is `τ(X, e, ω)`: this is the formula
`τ(X, e, ω) = ⊕_r τ^{φ_r}(X, e, ω)`. -/
theorem maximalAbelianTorsion_eq_iff_forall_mk_eq (e : EulerStructure X)
    (ω : HomologyOrientation X) :
    _root_.Finite (MaximalSpectrum (QH X)) ∧
    Function.Bijective (fun (q : QH X) (𝔪 : MaximalSpectrum (QH X)) =>
      Ideal.Quotient.mk 𝔪.asIdeal q) ∧
    ∀ t : ∀ 𝔪 : MaximalSpectrum (QH X), QH X ⧸ 𝔪.asIdeal,
      (∀ 𝔪 : MaximalSpectrum (QH X),
        letI := Ideal.Quotient.field 𝔪.asIdeal
        IsEulerTorsion (residueMap 𝔪) e ω (t 𝔪)) →
      ∀ q : QH X, (∀ 𝔪 : MaximalSpectrum (QH X), Ideal.Quotient.mk 𝔪.asIdeal q = t 𝔪) ↔
        q = maximalAbelianTorsion e ω := by
  have hfg := homology_one_fg (X := X)
  have := GroupRing.isArtinianRing_fractionRing (Multiplicative (H₁ X))
  refine ⟨inferInstance, GroupRing.bijective_residues (Multiplicative (H₁ X)), fun t ht q => ?_⟩
  constructor
  · intro hq
    refine eq_maximalAbelianTorsion_of_forall_isEulerTorsion e ω q fun 𝔪 => ?_
    let _ := Ideal.Quotient.field 𝔪.asIdeal
    rw [hq 𝔪]
    exact ht 𝔪
  · rintro rfl 𝔪
    let _ := Ideal.Quotient.field 𝔪.asIdeal
    exact ((isEulerTorsion_iff_eq_mk_maximalAbelianTorsion e ω 𝔪 (t 𝔪)).1 (ht 𝔪)).symm

omit [T2Space X] [ConnectedSpace X] in
/-- **The domain of the maximal abelian torsion.**  A finite CW complex with an Euler structure
has Euler characteristic `0`: if it has `N i` cells of dimension `i` and none of dimension
above `m`, then `Σ_{i ≤ m} (-1)^i N i = 0`.  So the element `τ(X, e, ω)`, which takes an Euler
structure `e` as an argument, is defined for the complexes of Euler characteristic `0`. -/
theorem sum_neg_one_pow_mul_card_cell_eq_zero (e : EulerStructure X) {N : ℕ → ℕ}
    (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (N i : ℤ) = 0 :=
  e.sum_neg_one_pow_mul_card_cell ord m hm

/-- **The action of `H₁(X)` on Euler structures**: `τ(X, h e, ω) = h τ(X, e, ω)`. -/
theorem maximalAbelianTorsion_vadd (h : H₁ X) (e : EulerStructure X)
    (ω : HomologyOrientation X) :
    maximalAbelianTorsion (h +ᵥ e) ω =
      algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ X))) (QH X)
        (MonoidAlgebra.of ℤ (Multiplicative (H₁ X)) (Multiplicative.ofAdd h)) *
          maximalAbelianTorsion e ω :=
  ((isMaximalAbelianTorsion_iff_eq (h +ᵥ e) ω _).1
    (vadd h e ω _ (isMaximalAbelianTorsion_maximalAbelianTorsion e ω))).symm

/-- **Reversal of the homology orientation**: `τ(X, e, -ω) = - τ(X, e, ω)`. -/
theorem maximalAbelianTorsion_neg (e : EulerStructure X) (ω : HomologyOrientation X) :
    maximalAbelianTorsion e (-ω) = -maximalAbelianTorsion e ω :=
  ((isMaximalAbelianTorsion_iff_eq e (-ω) _).1
    (neg e ω _ (isMaximalAbelianTorsion_maximalAbelianTorsion e ω))).symm

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- **The maximal abelian torsion of the circle.**  For the Euler structure `e` of the
fundamental family formed by the vertex `a` and the edge `[b, b + 1]` of the line, and the
homology orientation `ω` determined by the class of a point and the fundamental class,
`τ(S¹, e, ω) (t - 1) = - t ^ (a - b)`, that is `τ(S¹, e, ω) = - t ^ (a - b) (t - 1)⁻¹`; here
`t` is the generator of `H₁(S¹)` and `t ^ (a - b)` the class of winding number `a - b`. -/
theorem maximalAbelianTorsion_circle_mul (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS) :
    maximalAbelianTorsion e ω *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
      -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
          (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)))) :=
  (isMaximalAbelianTorsion_circle_iff a b he hS h0 h1 hω _).1
    (isMaximalAbelianTorsion_maximalAbelianTorsion e ω)

/-- **A value**: for some Euler structure `e` and homology orientation `ω` of the circle,
`τ(S¹, e, ω) (t - 1) = -1`, that is `τ(S¹, e, ω) = (1 - t)⁻¹`. -/
theorem exists_maximalAbelianTorsion_circle_mul_eq_neg_one :
    ∃ (e : EulerStructure UnitAddCircle) (ω : HomologyOrientation UnitAddCircle),
      maximalAbelianTorsion e ω *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) = -1 := by
  obtain ⟨e, ω, q, hq, h⟩ := exists_isMaximalAbelianTorsion_circle
  exact ⟨e, ω, (isMaximalAbelianTorsion_iff_eq e ω q).1 hq ▸ h⟩

/-- **Every maximal abelian torsion of the circle is `± g (t - 1)⁻¹`** for a group element `g`,
whatever the Euler structure and the homology orientation. -/
theorem exists_maximalAbelianTorsion_circle_mul_eq (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) :
    ∃ (s : ℤˣ) (g : H₁ UnitAddCircle),
      maximalAbelianTorsion e ω *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        ((s : ℤ) : QH UnitAddCircle) *
          algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
            (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd g)) :=
  exists_mul_eq_of_isMaximalAbelianTorsion_circle
    (isMaximalAbelianTorsion_maximalAbelianTorsion e ω)

/-- **A non-value**: the maximal abelian torsion of the circle is not `0`, for any Euler
structure and homology orientation. -/
theorem maximalAbelianTorsion_circle_ne_zero (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) : maximalAbelianTorsion e ω ≠ 0 := fun h =>
  not_isMaximalAbelianTorsion_circle_zero e ω
    (h ▸ isMaximalAbelianTorsion_maximalAbelianTorsion e ω)

/-- **A non-value**: the maximal abelian torsion of the circle is not `1`, for any Euler
structure and homology orientation. -/
theorem maximalAbelianTorsion_circle_ne_one (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) : maximalAbelianTorsion e ω ≠ 1 := fun h =>
  not_isMaximalAbelianTorsion_circle_one e ω
    (h ▸ isMaximalAbelianTorsion_maximalAbelianTorsion e ω)

/-- **The ring of fractions is needed**: the maximal abelian torsion of the circle is not the
image of an element of the group ring `ℤ[H₁(S¹)]`, for any Euler structure and homology
orientation: `(t - 1) x` is not of the form `± g` for `x` in the group ring. -/
theorem maximalAbelianTorsion_circle_notMem_range (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) :
    maximalAbelianTorsion e ω ∉ Set.range
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)) := by
  rintro ⟨x, hx⟩
  obtain ⟨s, g, hsg⟩ := exists_maximalAbelianTorsion_circle_mul_eq e ω
  have := isDomain_monoidAlgebra_homology
  rw [← hx, ← map_intCast (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
    (QH UnitAddCircle)), ← map_mul, ← map_mul] at hsg
  have h2 := congrArg (GroupAlgebra.aug ℤ (Multiplicative (H₁ UnitAddCircle)))
    (IsFractionRing.injective _ _ hsg)
  have hc : GroupAlgebra.aug ℤ (Multiplicative (H₁ UnitAddCircle)) circleGenerator = 1 :=
    GroupAlgebra.aug_single ℤ _ _ _
  rw [map_mul, map_sub, map_one, hc, sub_self, mul_zero, map_mul, map_intCast,
    MonoidAlgebra.of_apply, GroupAlgebra.aug_single, mul_one] at h2
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h2

/-- **The sign is fixed by the homology orientation**: the torsion of the circle changes under
reversal of the homology orientation, `τ(S¹, e, -ω) ≠ τ(S¹, e, ω)`. -/
theorem maximalAbelianTorsion_circle_neg_ne (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) :
    maximalAbelianTorsion e (-ω) ≠ maximalAbelianTorsion e ω := by
  intro h
  rw [maximalAbelianTorsion_neg, neg_eq_iff_add_eq_zero, ← two_mul] at h
  have := isDomain_monoidAlgebra_homology
  rcases mul_eq_zero.1 h with h2 | h2
  · have h3 : algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        2 = algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        0 := by
      rw [map_ofNat, map_zero]
      exact h2
    have h4 := congrArg (GroupAlgebra.aug ℤ (Multiplicative (H₁ UnitAddCircle)))
      (IsFractionRing.injective _ _ h3)
    rw [map_ofNat, map_zero] at h4
    norm_num at h4
  · exact maximalAbelianTorsion_circle_ne_zero e ω h2

/-- **The torsion separates the Euler structures of the circle**: for a homology orientation
`ω`, the torsions `τ(S¹, h e, ω)` and `τ(S¹, e, ω)` are different when `h ≠ 0`. -/
theorem maximalAbelianTorsion_circle_vadd_ne (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) {h : H₁ UnitAddCircle} (hh : h ≠ 0) :
    maximalAbelianTorsion (h +ᵥ e) ω ≠ maximalAbelianTorsion e ω := by
  intro heq
  rw [maximalAbelianTorsion_vadd] at heq
  have := isDomain_monoidAlgebra_homology
  have h1 : (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
      (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd h)) - 1) *
      maximalAbelianTorsion e ω = 0 := by
    rw [sub_mul, one_mul, heq, sub_self]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero, ← map_one (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
      (QH UnitAddCircle))] at h2
    have h3 := IsFractionRing.injective _ _ h2
    rw [← map_one (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)))] at h3
    have h4 : Multiplicative.ofAdd h = 1 := MonoidAlgebra.of_injective h3
    exact hh (ofAdd_eq_one.1 h4)
  · exact maximalAbelianTorsion_circle_ne_zero e ω h2

end Circle

end Topology.CWComplex.MaximalAbelianTorsionElementSanity
