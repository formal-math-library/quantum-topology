import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.EulerStructure.Torsion.Sanity
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.EulerStructure.CircleValue

/-!
# Tests for the maximal abelian torsion

The maximal abelian torsion `τ(X, e, ω)` is assembled from the torsions `τ^φ(X, e, ω)` for the
projections `φ` of `ℤ[H₁(X)]` to the residue fields of `Q(H₁(X))`.

* The assembly: an element of a product of two fields is determined by its two components, and
  by neither of them alone; in a field there is only one component.
* For a connected complex `X` the group `H₁(X)` is finitely generated and `Q(H₁(X))` is the
  product of its residue fields, so `τ(X, e, ω)` exists and is unique as soon as every
  `τ^φ(X, e, ω)` does, and it is the element `q₀` as soon as every `τ^φ(X, e, ω)` is the
  component of `q₀`.
* The maximal abelian torsion is well defined: for every Euler structure and every homology
  orientation of a finite connected CW complex, exactly one element of `Q(H₁(X))` is the
  maximal abelian torsion.
* It changes sign under reversal of the homology orientation, and the action of `H₁(X)` on
  Euler structures multiplies it by the group element: `τ(X, h e, ω) = h τ(X, e, ω)`.
* The circle `ℝ / ℤ` with one vertex and one edge: for the Euler structure of the vertex `a` and
  the edge `[b, b + 1]` of the line and the homology orientation of the class of a point and the
  fundamental class, the element `- t ^ (a - b) (t - 1)⁻¹` of `Q(H₁(S¹))` is the maximal abelian
  torsion, where `t` is the generator of `H₁(S¹)` of winding number `1`, and no other element
  is: the torsion is well defined there.  For this homology orientation every maximal abelian
  torsion `q` has `q (t - 1) = - g` with `g` in `H₁(S¹)`, so that `(t - 1)⁻¹` is not one.

The statements use the abbreviations `H₁ X`, `QH X` and `residueMap 𝔪` for the first homology
group, the ring of fractions of its group ring and the projections to the residue fields.
-/

namespace Topology.CWComplex.MaximalAbelianTorsionSanity

universe u

open AlgebraicTopology Topology.CWComplex

/-- An element of the product `ℚ × ℚ` of two fields is the one with components `a` and `b` if
and only if it is `(a, b)`: all components are prescribed. -/
theorem forAllComponents_prod_iff (a b : ℚ) (q : ℚ × ℚ) :
    IsMaximalAbelianTorsion.ForAllComponents
      (fun 𝔪 t => t = Ideal.Quotient.mk 𝔪.asIdeal ((a, b) : ℚ × ℚ)) q ↔ q = (a, b) := by
  constructor
  · intro h
    exact (IsArtinianRing.equivPi (ℚ × ℚ)).injective (funext h)
  · rintro rfl 𝔪
    rfl

/-- In the product `ℚ × ℚ` the first component alone does not determine an element: `(0, 1)`
and `(0, 0)` have the same class modulo the maximal ideal `0 × ℚ`. -/
theorem exists_maximalSpectrum_mk_eq_and_ne :
    ∃ 𝔪 : MaximalSpectrum (ℚ × ℚ),
      Ideal.Quotient.mk 𝔪.asIdeal ((0, 1) : ℚ × ℚ) = Ideal.Quotient.mk 𝔪.asIdeal ((0, 0) : ℚ × ℚ) ∧
      ¬ IsMaximalAbelianTorsion.ForAllComponents
        (fun 𝔪 t => t = Ideal.Quotient.mk 𝔪.asIdeal ((0, 0) : ℚ × ℚ)) ((0, 1) : ℚ × ℚ) := by
  refine ⟨⟨RingHom.ker (RingHom.fst ℚ ℚ),
    RingHom.ker_isMaximal_of_surjective _ fun x => ⟨(x, 0), rfl⟩⟩, ?_, fun h => ?_⟩
  · rw [Ideal.Quotient.eq, RingHom.mem_ker]
    simp
  · have := (forAllComponents_prod_iff 0 0 (0, 1)).mp h
    simp at this

/-- In a field there is only one component: a property of the classes modulo the maximal ideals
of a field `K` which holds for the classes of `q` holds for every component of `q`, and the
components of `q` determine `q`. -/
theorem forAllComponents_field_iff {K : Type*} [Field K] (a q : K) :
    IsMaximalAbelianTorsion.ForAllComponents
      (fun 𝔪 t => t = Ideal.Quotient.mk 𝔪.asIdeal a) q ↔ q = a := by
  constructor
  · intro h
    exact (IsArtinianRing.equivPi K).injective (funext h)
  · rintro rfl 𝔪
    rfl

section Abbreviations

/-- The first homology group `H₁(X)` with integer coefficients: Mathlib's singular homology in
degree `1`, written additively. -/
abbrev H₁ (X : Type u) [TopologicalSpace X] : Type u :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of X)

/-- The classical ring of fractions `Q(H₁(X))` of the group ring `ℤ[H₁(X)]`. -/
abbrev QH (X : Type u) [TopologicalSpace X] : Type u :=
  FractionRing (MonoidAlgebra ℤ (Multiplicative (H₁ X)))

/-- The projection `ℤ[H₁(X)] → Q(H₁(X)) → Q(H₁(X)) ⧸ 𝔪` of the group ring to the residue field
of its ring of fractions at the maximal ideal `𝔪`. -/
noncomputable abbrev residueMap {X : Type u} [TopologicalSpace X] (𝔪 : MaximalSpectrum (QH X)) :
    MonoidAlgebra ℤ (Multiplicative (H₁ X)) →+* QH X ⧸ 𝔪.asIdeal :=
  (Ideal.Quotient.mk 𝔪.asIdeal).comp
    (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ X))) (QH X))

end Abbreviations

section General

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- The relation in the abbreviations of this file: `q` is the maximal abelian torsion exactly
when, at every maximal ideal `𝔪` of `Q(H₁(X))`, the class of `q` in the residue field is a
value of the torsion for the projection of the group ring to this field. -/
theorem isMaximalAbelianTorsion_iff (e : EulerStructure X) (ω : HomologyOrientation X)
    (q : QH X) :
    IsMaximalAbelianTorsion e ω q ↔ ∀ 𝔪 : MaximalSpectrum (QH X),
      letI := Ideal.Quotient.field 𝔪.asIdeal
      IsEulerTorsion (residueMap 𝔪) e ω (Ideal.Quotient.mk 𝔪.asIdeal q) :=
  Iff.rfl

/-- **Componentwise computation.**  Let `X` be connected, so that `H = H₁(X)` is finitely
generated.  If, for each projection `φ` of `ℤ[H]` to a residue field of `Q(H)`, the torsion
`τ^φ(X, e, ω)` is the component of the element `q₀` of `Q(H)`, then `q₀` is the maximal abelian
torsion `τ(X, e, ω)`, and the only one. -/
theorem iff_eq_of_forall_isEulerTorsion_iff [ConnectedSpace X]
    (e : EulerStructure X) (ω : HomologyOrientation X) (q₀ : QH X)
    (h : ∀ 𝔪 : MaximalSpectrum (QH X),
      letI := Ideal.Quotient.field 𝔪.asIdeal
      ∀ t, IsEulerTorsion (residueMap 𝔪) e ω t ↔ t = Ideal.Quotient.mk 𝔪.asIdeal q₀)
    (q : QH X) : IsMaximalAbelianTorsion e ω q ↔ q = q₀ := by
  have := homology_one_fg (X := X)
  have hbij := GroupRing.bijective_residues (Multiplicative (H₁ X))
  constructor
  · intro hq
    exact hbij.1 (funext fun 𝔪 => (h 𝔪 _).mp (hq 𝔪))
  · rintro rfl 𝔪
    exact (h 𝔪 _).mpr rfl

/-- **The torsion is a well defined element of `Q(H)`.**  Let `X` be connected, so that
`H = H₁(X)` is finitely generated.  If the torsion `τ^φ(X, e, ω)` exists and is unique for each
projection `φ` of `ℤ[H]` to a residue field of `Q(H)`, then exactly one element of `Q(H)` is the
maximal abelian torsion `τ(X, e, ω)`: the element whose component in each residue field is
`τ^φ(X, e, ω)`. -/
theorem existsUnique_of_forall_existsUnique [ConnectedSpace X]
    (e : EulerStructure X) (ω : HomologyOrientation X)
    (h : ∀ 𝔪 : MaximalSpectrum (QH X),
      letI := Ideal.Quotient.field 𝔪.asIdeal
      ∃! t, IsEulerTorsion (residueMap 𝔪) e ω t) :
    ∃! q : QH X, IsMaximalAbelianTorsion e ω q := by
  have := homology_one_fg (X := X)
  have hbij := GroupRing.bijective_residues (Multiplicative (H₁ X))
  obtain ⟨q, hq⟩ := hbij.2 fun 𝔪 => (h 𝔪).choose
  have hq' : ∀ 𝔪, Ideal.Quotient.mk 𝔪.asIdeal q = (h 𝔪).choose := fun 𝔪 => congrFun hq 𝔪
  have hq₀ : IsMaximalAbelianTorsion e ω q := by
    intro 𝔪
    rw [hq' 𝔪]
    exact (h 𝔪).choose_spec.1
  exact ⟨q, hq₀, fun q' hq'' => hbij.1 (funext fun 𝔪 => (h 𝔪).unique (hq'' 𝔪) (hq₀ 𝔪))⟩

/-- **The maximal abelian torsion of a finite connected CW complex is well defined.**  For every
Euler structure `e` and every homology orientation `ω` of a finite connected CW complex `X`,
exactly one element of `Q(H₁(X))` is the maximal abelian torsion `τ(X, e, ω)`: the torsion
`τ^φ(X, e, ω)` exists and is unique for each projection `φ` of `ℤ[H₁(X)]` to a residue field. -/
theorem existsUnique [ConnectedSpace X] (e : EulerStructure X) (ω : HomologyOrientation X) :
    ∃! q : QH X, IsMaximalAbelianTorsion e ω q :=
  existsUnique_of_forall_existsUnique e ω fun 𝔪 =>
    letI := Ideal.Quotient.field 𝔪.asIdeal
    IsEulerTorsion.existsUnique (residueMap 𝔪) e ω

/-- The same in the form used by the integrality statement: there is an element `q` of
`Q(H₁(X))` such that the maximal abelian torsions `τ(X, e, ω)` are exactly the elements equal
to `q`. -/
theorem exists_forall_iff_eq [ConnectedSpace X] (e : EulerStructure X)
    (ω : HomologyOrientation X) :
    ∃ q : QH X, ∀ q', IsMaximalAbelianTorsion e ω q' ↔ q' = q := by
  obtain ⟨q, hq, hq'⟩ := existsUnique e ω
  exact ⟨q, fun q' => ⟨hq' q', fun h => h ▸ hq⟩⟩

/-- **Behaviour under the action of `H₁(X)` on Euler structures**: `τ(X, h e, ω) = h τ(X, e, ω)`,
since `τ^φ(X, h e, ω) = φ(h) τ^φ(X, e, ω)` for each projection `φ` of `ℤ[H]` to a residue field
of `Q(H)`. -/
theorem vadd (h : H₁ X) (e : EulerStructure X) (ω : HomologyOrientation X) (q : QH X)
    (hq : IsMaximalAbelianTorsion e ω q) :
    IsMaximalAbelianTorsion (h +ᵥ e) ω
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ X))) (QH X)
        (MonoidAlgebra.of ℤ (Multiplicative (H₁ X)) (Multiplicative.ofAdd h)) * q) := by
  intro 𝔪
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  rw [map_mul]
  exact IsEulerTorsion.vadd (hq 𝔪) h

/-- **Behaviour under reversal of the homology orientation**: `τ(X, e, -ω) = -τ(X, e, ω)`, since
`τ^φ(X, e, -ω) = -τ^φ(X, e, ω)` for each projection `φ` of `ℤ[H]` to a residue field of
`Q(H)`. -/
theorem neg (e : EulerStructure X) (ω : HomologyOrientation X) (q : QH X)
    (hq : IsMaximalAbelianTorsion e ω q) :
    IsMaximalAbelianTorsion e (-ω) (-q) := by
  intro 𝔪
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  rw [map_neg]
  exact IsEulerTorsion.neg (hq 𝔪)

/-- The maximal abelian torsions for the opposite homology orientation are the negatives of the
maximal abelian torsions. -/
theorem neg_iff (e : EulerStructure X) (ω : HomologyOrientation X) (q : QH X) :
    IsMaximalAbelianTorsion e (-ω) q ↔ IsMaximalAbelianTorsion e ω (-q) := by
  constructor
  · intro h
    have h' := neg e (-ω) q h
    rwa [neg_neg ω] at h'
  · intro h
    have h' := neg e ω (-q) h
    rwa [neg_neg q] at h'

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- The generator `t` of `H₁(S¹)`, the class of winding number `1`, as an element of the group
ring `ℤ[H₁(S¹)]`. -/
noncomputable abbrev circleGenerator : MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)) :=
  MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
    (Multiplicative.ofAdd (homologyOneEquiv.symm 1))

/-- The generator of `H₁(S¹)` has infinite order. -/
theorem not_isOfFinOrder_generator :
    ¬ IsOfFinOrder (Multiplicative.ofAdd (homologyOneEquiv.symm 1) :
      Multiplicative (H₁ UnitAddCircle)) := by
  rw [isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, h⟩
  have h2 := congrArg homologyOneEquiv h
  rw [map_nsmul, LinearEquiv.apply_symm_apply, map_zero, nsmul_eq_mul, mul_one] at h2
  exact hn.ne' (by exact_mod_cast h2)

/-- **The maximal abelian torsion of the circle.** For the Euler structure `e` of the
fundamental family formed by the vertex `a` and the edge `[b, b + 1]` of the line, and the
homology orientation `ω` determined by the class of a point and the fundamental class, the
element `q = - t ^ (a - b) (t - 1)⁻¹` of `Q(H₁(S¹))`, given by `q (t - 1) = - t ^ (a - b)`,
is the maximal abelian torsion `τ(S¹, e, ω)`; here `t ^ (a - b)` is the class of winding number
`a - b`. -/
theorem isMaximalAbelianTorsion_circle (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    (q : QH UnitAddCircle)
    (hq : q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (circleGenerator - 1) =
      -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
          (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b))))) :
    IsMaximalAbelianTorsion e ω q := by
  intro 𝔪
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  have h := UnitAddCircle.isEulerTorsion (residueMap 𝔪) a b he hS h0 h1 hω
  have hu : IsUnit (residueMap 𝔪 (circleGenerator - 1)) :=
    (GroupRing.isUnit_algebraMap_of_sub_one not_isOfFinOrder_generator).map
      (Ideal.Quotient.mk 𝔪.asIdeal)
  have e1 : residueMap 𝔪 circleGenerator - 1 = residueMap 𝔪 (circleGenerator - 1) := by
    rw [map_sub, map_one]
  have e3 : (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)) :
      Multiplicative (H₁ UnitAddCircle)) =
      Multiplicative.ofAdd (homologyOneEquiv.symm 1) ^ (a - b) := by
    rw [← ofAdd_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  have e2 : residueMap 𝔪 circleGenerator ^ (a - b) = residueMap 𝔪
      (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
        (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)))) := by
    rw [e3]
    exact (map_of_zpow (residueMap 𝔪) _ _).symm
  have hne : residueMap 𝔪 circleGenerator - 1 ≠ 0 := e1 ▸ hu.ne_zero
  have hq' : Ideal.Quotient.mk 𝔪.asIdeal q * residueMap 𝔪 (circleGenerator - 1) =
      -residueMap 𝔪 (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
        (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)))) := by
    have h2 := congrArg (Ideal.Quotient.mk 𝔪.asIdeal) hq
    rw [map_mul, map_neg] at h2
    exact h2
  have hval : Ideal.Quotient.mk 𝔪.asIdeal q =
      -(residueMap 𝔪 circleGenerator ^ (a - b) * (residueMap 𝔪 circleGenerator - 1)⁻¹) := by
    rw [← neg_mul, e2, ← hq', ← e1, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  show IsEulerTorsion (residueMap 𝔪) e ω (Ideal.Quotient.mk 𝔪.asIdeal q)
  rw [hval]
  exact h

/-- **The maximal abelian torsion of the circle is exactly `- t ^ (a - b) (t - 1)⁻¹`.** For the
Euler structure `e` of the fundamental family formed by the vertex `a` and the edge `[b, b + 1]`
of the line, and the homology orientation `ω` determined by the class of a point and the
fundamental class, an element `q` of `Q(H₁(S¹))` is the maximal abelian torsion `τ(S¹, e, ω)` if
and only if `q (t - 1) = - t ^ (a - b)`: the torsion does not depend on the maximal abelian
covering, the fundamental family representing `e`, the order and orientations of the cells, or
the basis of the real homology determining `ω`. -/
theorem isMaximalAbelianTorsion_circle_iff (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    (q : QH UnitAddCircle) :
    IsMaximalAbelianTorsion e ω q ↔
      q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
            (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)))) := by
  refine ⟨fun h => ?_, isMaximalAbelianTorsion_circle a b he hS h0 h1 hω q⟩
  have := isDomain_monoidAlgebra_homology
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (QH UnitAddCircle)
  let 𝔪 : MaximalSpectrum (QH UnitAddCircle) := ⟨I, hI⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  have hval := (UnitAddCircle.isEulerTorsion_iff (residueMap 𝔪) a b he hS h0 h1 hω _).1 (h 𝔪)
  refine (injective_mk_comp_algebraMap 𝔪).1 ?_
  have hu : IsUnit (residueMap 𝔪 (circleGenerator - 1)) :=
    (GroupRing.isUnit_algebraMap_of_sub_one not_isOfFinOrder_generator).map
      (Ideal.Quotient.mk 𝔪.asIdeal)
  have e1 : residueMap 𝔪 circleGenerator - 1 = residueMap 𝔪 (circleGenerator - 1) := by
    rw [map_sub, map_one]
  have hne : residueMap 𝔪 circleGenerator - 1 ≠ 0 := e1 ▸ hu.ne_zero
  have e3 : (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)) :
      Multiplicative (H₁ UnitAddCircle)) =
      Multiplicative.ofAdd (homologyOneEquiv.symm 1) ^ (a - b) := by
    rw [← ofAdd_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  have e2 : residueMap 𝔪 circleGenerator ^ (a - b) = residueMap 𝔪
      (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
        (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)))) := by
    rw [e3]
    exact (map_of_zpow (residueMap 𝔪) _ _).symm
  rw [map_mul, map_neg]
  change Ideal.Quotient.mk 𝔪.asIdeal q * residueMap 𝔪 (circleGenerator - 1) =
    -residueMap 𝔪 (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
      (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b))))
  rw [hval, ← e1, ← e2, neg_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- **The maximal abelian torsion of the circle is well defined**: for the Euler structure of a
fundamental family of cells of the line and the homology orientation determined by the class
of a point and the fundamental class, exactly one element of `Q(H₁(S¹))` is the maximal abelian
torsion. -/
theorem existsUnique_isMaximalAbelianTorsion_circle (a b : ℤ) {e : EulerStructure UnitAddCircle}
    (he : IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily a b) e)
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS) :
    ∃! q : QH UnitAddCircle, IsMaximalAbelianTorsion e ω q := by
  obtain ⟨u, hu⟩ := GroupRing.isUnit_algebraMap_of_sub_one (R := ℤ)
    not_isOfFinOrder_generator
  refine ⟨-algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
      (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle))
        (Multiplicative.ofAdd (homologyOneEquiv.symm (a - b)))) * (↑u⁻¹ : QH UnitAddCircle),
    (isMaximalAbelianTorsion_circle_iff a b he hS h0 h1 hω _).2 ?_, fun q hq => ?_⟩
  · rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  · have h := (isMaximalAbelianTorsion_circle_iff a b he hS h0 h1 hω q).1 hq
    rw [← h, ← hu, mul_assoc, Units.mul_inv, mul_one]

/-- **The circle has a maximal abelian torsion**: for some Euler structure `e` and homology
orientation `ω` of the circle, the inverse of `1 - t` in `Q(H₁(S¹))` is the maximal abelian
torsion `τ(S¹, e, ω)`; here `t` is the generator of `H₁(S¹)`. -/
theorem exists_isMaximalAbelianTorsion_circle :
    ∃ (e : EulerStructure UnitAddCircle) (ω : HomologyOrientation UnitAddCircle)
      (q : QH UnitAddCircle), IsMaximalAbelianTorsion e ω q ∧
        q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) = -1 := by
  obtain ⟨e, he, -⟩ := IsEulerTorsion.existsUnique_isFamilyOf_circle (fundamentalFamily 0 0)
  obtain ⟨hS, ω, h0, h1, hω⟩ := UnitAddCircle.exists_isPositive
  obtain ⟨u, hu⟩ := GroupRing.isUnit_algebraMap_of_sub_one (R := ℤ)
    not_isOfFinOrder_generator
  have hq : -(↑u⁻¹ : QH UnitAddCircle) *
      algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (circleGenerator - 1) = -1 := by
    rw [← hu, neg_mul, Units.inv_mul]
  refine ⟨e, ω, -(↑u⁻¹ : QH UnitAddCircle), isMaximalAbelianTorsion_circle 0 0 he hS h0 h1 hω _ ?_,
    hq⟩
  rw [hq, sub_self, map_zero, ofAdd_zero, map_one (MonoidAlgebra.of ℤ _), map_one]

/-- **Every maximal abelian torsion of the circle is `± g (t - 1)⁻¹`** for a group element `g`:
whatever the Euler structure and the homology orientation, an element `q` of `Q(H₁(S¹))` that
is the maximal abelian torsion satisfies `q (t - 1) = ± g` for some `g` in `H₁(S¹)`. -/
theorem exists_mul_eq_of_isMaximalAbelianTorsion_circle {e : EulerStructure UnitAddCircle}
    {ω : HomologyOrientation UnitAddCircle} {q : QH UnitAddCircle}
    (h : IsMaximalAbelianTorsion e ω q) :
    ∃ (s : ℤˣ) (g : H₁ UnitAddCircle),
      q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        ((s : ℤ) : QH UnitAddCircle) *
          algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
            (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd g)) := by
  have := isDomain_monoidAlgebra_homology
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (QH UnitAddCircle)
  let 𝔪 : MaximalSpectrum (QH UnitAddCircle) := ⟨I, hI⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  obtain ⟨s, g, hsg⟩ := exists_eq_of_isEulerTorsion (h 𝔪)
  refine ⟨s, g, (injective_mk_comp_algebraMap 𝔪).1 ?_⟩
  have hu : IsUnit (residueMap 𝔪 (circleGenerator - 1)) :=
    (GroupRing.isUnit_algebraMap_of_sub_one not_isOfFinOrder_generator).map
      (Ideal.Quotient.mk 𝔪.asIdeal)
  have e1 : residueMap 𝔪 circleGenerator - 1 = residueMap 𝔪 (circleGenerator - 1) := by
    rw [map_sub, map_one]
  have hne : residueMap 𝔪 circleGenerator - 1 ≠ 0 := e1 ▸ hu.ne_zero
  rw [map_mul, map_mul, map_intCast]
  change Ideal.Quotient.mk 𝔪.asIdeal q * residueMap 𝔪 (circleGenerator - 1) =
    ((s : ℤ) : QH UnitAddCircle ⧸ 𝔪.asIdeal) * residueMap 𝔪
      (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd g))
  rw [hsg, ← e1, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- **The sign of the maximal abelian torsion of the circle.** For the homology orientation `ω`
determined by the class of a point and the fundamental class, and for every Euler structure, an
element `q` of `Q(H₁(S¹))` that is the maximal abelian torsion satisfies `q (t - 1) = - g` for
some `g` in `H₁(S¹)`: the sign is `-1`, whatever covering, fundamental family, order and
orientations of the cells and basis of the real homology enter the torsions `τ^φ`. -/
theorem exists_mul_eq_neg_of_isMaximalAbelianTorsion_circle {e : EulerStructure UnitAddCircle}
    {ω : HomologyOrientation UnitAddCircle} {k : ℕ → ℕ}
    {hS : ∀ n, Module.Basis (Fin (k n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    {q : QH UnitAddCircle} (h : IsMaximalAbelianTorsion e ω q) :
    ∃ g : H₁ UnitAddCircle,
      q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd g)) := by
  have := isDomain_monoidAlgebra_homology
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (QH UnitAddCircle)
  let 𝔪 : MaximalSpectrum (QH UnitAddCircle) := ⟨I, hI⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  obtain ⟨g, hg⟩ := exists_eq_neg_of_isEulerTorsion h0 h1 hω (h 𝔪)
  refine ⟨g, (injective_mk_comp_algebraMap 𝔪).1 ?_⟩
  have hu : IsUnit (residueMap 𝔪 (circleGenerator - 1)) :=
    (GroupRing.isUnit_algebraMap_of_sub_one not_isOfFinOrder_generator).map
      (Ideal.Quotient.mk 𝔪.asIdeal)
  have e1 : residueMap 𝔪 circleGenerator - 1 = residueMap 𝔪 (circleGenerator - 1) := by
    rw [map_sub, map_one]
  have hne : residueMap 𝔪 circleGenerator - 1 ≠ 0 := e1 ▸ hu.ne_zero
  rw [map_mul, map_neg]
  change Ideal.Quotient.mk 𝔪.asIdeal q * residueMap 𝔪 (circleGenerator - 1) =
    -residueMap 𝔪
      (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd g))
  rw [hg, ← e1, neg_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- **The sign for the opposite homology orientation.** For the opposite `-ω` of the homology
orientation `ω` determined by the class of a point and the fundamental class, an element `q` of
`Q(H₁(S¹))` that is the maximal abelian torsion satisfies `q (t - 1) = g` for some `g` in
`H₁(S¹)`: the sign is `+1`. -/
theorem exists_mul_eq_of_isMaximalAbelianTorsion_circle_neg {e : EulerStructure UnitAddCircle}
    {ω : HomologyOrientation UnitAddCircle} {k : ℕ → ℕ}
    {hS : ∀ n, Module.Basis (Fin (k n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    {q : QH UnitAddCircle} (h : IsMaximalAbelianTorsion e (-ω) q) :
    ∃ g : H₁ UnitAddCircle,
      q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) (Multiplicative.ofAdd g)) := by
  obtain ⟨g, hg⟩ := exists_mul_eq_neg_of_isMaximalAbelianTorsion_circle h0 h1 hω
    ((neg_iff e ω q).1 h)
  exact ⟨g, by rw [← neg_inj, ← hg, neg_mul]⟩

/-- **A non-example that fixes the sign**: for the homology orientation `ω` determined by the
class of a point and the fundamental class, the inverse `(t - 1)⁻¹` of `t - 1` in `Q(H₁(S¹))`
is not the maximal abelian torsion of any Euler structure of the circle; by
`isMaximalAbelianTorsion_circle` its opposite `- (t - 1)⁻¹` is one. -/
theorem not_isMaximalAbelianTorsion_circle_inv {e : EulerStructure UnitAddCircle}
    {ω : HomologyOrientation UnitAddCircle} {k : ℕ → ℕ}
    {hS : ∀ n, Module.Basis (Fin (k n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    {q : QH UnitAddCircle}
    (hq : q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
      (circleGenerator - 1) = 1) :
    ¬ IsMaximalAbelianTorsion e ω q := by
  intro h
  obtain ⟨g, hg⟩ := exists_mul_eq_neg_of_isMaximalAbelianTorsion_circle h0 h1 hω h
  rw [hq, ← map_neg, ← map_one (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
    (QH UnitAddCircle))] at hg
  have h2 := congrArg (GroupAlgebra.aug ℤ (Multiplicative (H₁ UnitAddCircle)))
    (IsFractionRing.injective _ _ hg)
  rw [map_one, map_neg, MonoidAlgebra.of_apply, GroupAlgebra.aug_single] at h2
  norm_num at h2

/-- **A non-example**: `0` is not the maximal abelian torsion of the circle, for any Euler
structure and homology orientation. -/
theorem not_isMaximalAbelianTorsion_circle_zero (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) :
    ¬ IsMaximalAbelianTorsion e ω (0 : QH UnitAddCircle) := by
  intro h
  obtain ⟨s, g, hsg⟩ := exists_mul_eq_of_isMaximalAbelianTorsion_circle h
  have := isDomain_monoidAlgebra_homology
  rw [zero_mul] at hsg
  rcases mul_eq_zero.1 hsg.symm with h1 | h1
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h1
  · rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
    exact (Group.isUnit (Multiplicative.ofAdd g)).map (MonoidAlgebra.of ℤ _) |>.ne_zero h1

/-- **A non-example**: `1` is not the maximal abelian torsion of the circle, for any Euler
structure and homology orientation: `t - 1` is not of the form `± g`. -/
theorem not_isMaximalAbelianTorsion_circle_one (e : EulerStructure UnitAddCircle)
    (ω : HomologyOrientation UnitAddCircle) :
    ¬ IsMaximalAbelianTorsion e ω (1 : QH UnitAddCircle) := by
  intro h
  obtain ⟨s, g, hsg⟩ := exists_mul_eq_of_isMaximalAbelianTorsion_circle h
  rw [one_mul, ← map_intCast (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
    (QH UnitAddCircle)), ← map_mul] at hsg
  have h2 := congrArg (GroupAlgebra.aug ℤ (Multiplicative (H₁ UnitAddCircle)))
    (IsFractionRing.injective _ _ hsg)
  have hc : GroupAlgebra.aug ℤ (Multiplicative (H₁ UnitAddCircle)) circleGenerator = 1 :=
    GroupAlgebra.aug_single ℤ _ _ _
  rw [map_sub, map_one, map_mul, map_intCast, MonoidAlgebra.of_apply, GroupAlgebra.aug_single,
    hc, sub_self, mul_one] at h2
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h2

end Circle

end Topology.CWComplex.MaximalAbelianTorsionSanity
