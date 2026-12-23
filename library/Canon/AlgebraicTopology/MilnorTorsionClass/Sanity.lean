/-
Tests for the Milnor torsion as a class modulo signs and group elements.
-/
import Canon.AlgebraicTopology.MilnorTorsionClass
import Canon.AlgebraicTopology.MilnorTorsion.Sanity
import Canon.Lemmas.GroupRing.SignedUnit

/-!
# Tests for the Milnor torsion as a class

The statements use the abbreviations of the tests of `Topology.CWComplex.IsMilnorTorsion`:
`homologyOne X` for `H₁(X)`, `freeHomologyOne X` for `H = H₁(X) / Tors H₁(X)` written
multiplicatively, `fractionField X` for `Q(ℤ[H])`, `classModTorsion c` for the class in `H` of a
homology class `c`, and `ofGroup g` for an element `g` of `H` in `Q(ℤ[H])`.

* `eq_mk_iff_of_exists`, `eq_mk_iff`: the class does not depend on a choice; the elements of the
  class `MT(X)` are exactly the torsions of the based complex for the various lifts, orientations
  and orders of the cells.
* `exists_isMilnorTorsion_and_eq_mk`: for a connected complex the class is that of such a torsion.
* `eq_mk_iff_isReidemeisterTorsion_of_monodromy`: the representatives are the torsions of the
  complex `Q(ℤ[H]) ⊗ C_*(X̂)`, for any covering `X̂` of `X` with group `H` whose monodromy is the
  projection of loops to `H`.
* `eq_mk_iff_exists_eq_mul`, `eq_mk_neg`, `eq_mk_ofGroup_mul`: the indeterminacy is exactly the
  signs and the elements of `H`.
* `eq_mk_zero_iff`, `eq_mk_zero_iff_not_acyclic`: the class of `0` is the value exactly when the
  complex is not acyclic.
* `eq_mk_zero_of_not_connectedSpace`, `pempty`: the default; a complex that is not connected,
  the empty one for instance, has as its value the class of `0`.
* `eq_mk_zero_of_eulerCharacteristic_ne_zero`, `eq_mk_zero_of_isTorsion`, `punit`: values.
* `exists_generator_circle`: the Milnor torsion of the circle is the class of `(t - 1)⁻¹`, for
  the class `t` of a generator of `H₁(S¹)`.
* `circle_ne_mk_zero`, `circle_ne_mk_one`, `circle_ne_mk_sub_one`: classes that the Milnor
  torsion of the circle is not.
-/

namespace Topology.CWComplex.milnorTorsion

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set UnitAddCircle IsMilnorTorsion

universe u

section General

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- The choice in the definition is harmless: if `X` has a Milnor torsion at all, then the
elements of `Q(ℤ[H])` whose class is `MT(X)` are exactly the Milnor torsions of `X`, the torsions
of the based complex for the various lifts, orientations and orders of the cells. -/
theorem eq_mk_iff_of_exists [ConnectedSpace X]
    (hex : ∃ τ : fractionField X, IsMilnorTorsion (X := X) τ) (τ : fractionField X) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ ↔ IsMilnorTorsion (X := X) τ := by
  obtain ⟨τ₀, h₁⟩ := hex
  have h₀ : milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ₀ := by
    unfold Topology.CWComplex.milnorTorsion
    rw [dif_pos (inferInstance : ConnectedSpace X)]
    exact ((existsUnique_milnorTorsionClass X).choose_spec.1 τ₀ h₁).symm
  rw [h₀]
  constructor
  · intro h
    obtain ⟨ε, g, hg⟩ := Quotient.exact h
    exact (iff_exists_eq_mul h₁ τ).2 ⟨ε, g, hg⟩
  · intro h
    exact Quotient.sound (eq_mul h₁ h)

/-- Link with the relation `Topology.CWComplex.IsMilnorTorsion`, for a connected finite CW
complex: the representatives of the class `MT(X)` are exactly the Milnor torsions of `X`. -/
theorem eq_mk_iff [ConnectedSpace X] (τ : fractionField X) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ ↔ IsMilnorTorsion (X := X) τ := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  exact eq_mk_iff_of_exists (exists_of_isMaximalAbelianCovering hp) τ

/-- For a connected finite CW complex the default value is not used: `MT(X)` is the class of a
torsion of the based complex. -/
theorem exists_isMilnorTorsion_and_eq_mk [ConnectedSpace X] :
    ∃ τ : fractionField X, IsMilnorTorsion (X := X) τ ∧
      milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  obtain ⟨τ, hτ⟩ := exists_of_isMaximalAbelianCovering (X := X) hp
  exact ⟨τ, hτ, (eq_mk_iff τ).2 hτ⟩

/-- The covering with group `H`: let `q : X̂ → X` be a covering of the connected finite CW
complex `X` with group `H = H₁(X) / Tors H₁(X)` whose monodromy is the projection of the loops
of `X` to `H` (a path in `X̂` from a point to its translate by `g` lies over a loop whose
homology class is `g` modulo torsion).  Then the representatives of `MT(X)` are exactly the
torsions of the complex `Q(ℤ[H]) ⊗ C_*(X̂)`, based by lifts of the cells of `X`. -/
theorem eq_mk_iff_isReidemeisterTorsion_of_monodromy [ConnectedSpace X] {Y : Type u}
    [TopologicalSpace Y] [MulAction (freeHomologyOne X) Y] {q : C(Y, X)}
    (hq : IsQuotientCoveringMap q (freeHomologyOne X))
    (hmon : ∀ (σ : C(stdSimplex ℝ (Fin 2), Y)) (g : freeHomologyOne X),
      σ (stdSimplex.vertex 1) = g • σ (stdSimplex.vertex 0) →
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
            simplexChain (q.comp σ) ∧
        classModTorsion (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z) = g)
    (τ : fractionField X) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ ↔
      IsReidemeisterTorsion hq
        (algebraMap (MonoidAlgebra ℤ (freeHomologyOne X)) (fractionField X)) τ := by
  rw [eq_mk_iff]
  exact iff_isReidemeisterTorsion_of_monodromy hq hmon τ

/-- The indeterminacy is exactly `± H`: if `τ` represents `MT(X)`, then the representatives of
`MT(X)` are the elements `± g τ` with `g` in `H = H₁(X) / Tors H₁(X)`. -/
theorem eq_mk_iff_exists_eq_mul {τ : fractionField X}
    (h : milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ) (τ' : fractionField X) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ' ↔
      ∃ (ε : ℤˣ) (g : freeHomologyOne X), τ' = ((ε : ℤ) : fractionField X) * ofGroup g * τ := by
  rw [h]
  exact ⟨fun h' => Quotient.exact h', fun h' => Quotient.sound h'⟩

/-- The sign is not determined: with `τ`, also `-τ` represents `MT(X)`. -/
theorem eq_mk_neg {τ : fractionField X}
    (h : milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) (-τ) :=
  (eq_mk_iff_exists_eq_mul h (-τ)).2 ⟨-1, 1, by
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, ofGroup, map_one, map_one,
      mul_one, neg_one_mul]⟩

/-- The factor in `H` is not determined: with `τ`, also `g τ` represents `MT(X)`, for every `g`
in `H = H₁(X) / Tors H₁(X)`. -/
theorem eq_mk_ofGroup_mul {τ : fractionField X}
    (h : milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) τ) (g : freeHomologyOne X) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) (ofGroup g * τ) :=
  (eq_mk_iff_exists_eq_mul h (ofGroup g * τ)).2 ⟨1, g, by
    rw [Units.val_one, Int.cast_one, one_mul]⟩

/-- The class of `0`: for a connected finite CW complex, `MT(X)` is the class of `0` exactly when
`0` is the only Milnor torsion of `X`. -/
theorem eq_mk_zero_iff [ConnectedSpace X] :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) 0 ↔
      ∀ τ : fractionField X, IsMilnorTorsion (X := X) τ → τ = 0 := by
  rw [eq_mk_iff]
  constructor
  · intro h0 τ hτ
    obtain ⟨ε, g, rfl⟩ := eq_mul h0 hτ
    rw [mul_zero]
  · intro h
    obtain ⟨τ, hτ, -⟩ := exists_isMilnorTorsion_and_eq_mk (X := X)
    exact h τ hτ ▸ hτ

/-- The value `0`: `MT(X)` is the class of `0` exactly when the complex `Q(ℤ[H]) ⊗ C_*(X̃)` is
not acyclic, for any maximal abelian covering `X̃` of `X`. -/
theorem eq_mk_zero_iff_not_acyclic [ConnectedSpace X] {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E] {p : C(E, X)} (hp : IsMaximalAbelianCovering p) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) 0 ↔
      ¬ (twistedCellularChainComplex hp.1.toMultiplicative (milnorHom X)).Acyclic := by
  have hex := exists_of_isMaximalAbelianCovering (X := X) hp
  obtain ⟨τ, hτ⟩ := hex
  rw [eq_mk_iff_of_exists ⟨τ, hτ⟩]
  constructor
  · intro h0
    exact (eq_zero_iff hp h0).1 rfl
  · intro hC
    exact (eq_zero_iff hp hτ).2 hC ▸ hτ

/-- The default: the Milnor torsion of a finite CW complex that is not connected is the class
of `0`. -/
theorem eq_mk_zero_of_not_connectedSpace (h : ¬ ConnectedSpace X) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) 0 :=
  dif_neg h

/-- Value: the Milnor torsion of a connected finite CW complex whose Euler characteristic is not
zero, a sphere of even dimension for instance, is the class of `0`. -/
theorem eq_mk_zero_of_eulerCharacteristic_ne_zero [ConnectedSpace X]
    (hχ : AlgebraicTopology.eulerCharacteristic X ≠ 0) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) 0 :=
  (eq_mk_iff 0).2 ((iff_eq_zero_of_eulerCharacteristic_ne_zero hχ 0).2 rfl)

/-- Value: the Milnor torsion of a connected finite CW complex whose first homology group is a
torsion group, a lens space for instance, is the class of `0`. -/
theorem eq_mk_zero_of_isTorsion [ConnectedSpace X] (hH : IsAddTorsion (homologyOne X)) :
    milnorTorsion X = Quotient.mk (milnorTorsionSetoid X) 0 :=
  (eq_mk_iff 0).2 ((iff_eq_zero_of_isTorsion hH 0).2 rfl)

end General

section Point

attribute [local instance] finite_punit

/-- Value: the Milnor torsion of a point is the class of `0`. -/
theorem punit :
    milnorTorsion PUnit.{1} = Quotient.mk (milnorTorsionSetoid PUnit.{1}) 0 :=
  (eq_mk_iff_of_exists ⟨0, (punit_iff 0).2 rfl⟩ 0).2 ((punit_iff 0).2 rfl)

end Point

section Empty

/-- The CW structure of the empty space, without cells, is finite. -/
theorem finite_pempty : Finite (univ : Set PEmpty.{1}) := by
  refine RelCWComplex.finite_of_finite_cells
    (Finite.of_injective (fun _ : (Σ n, cell (univ : Set PEmpty.{1}) n) => ()) ?_)
  rintro ⟨_ | n, i⟩ ⟨_ | m, j⟩ -
  · exact (show (univ : Set PEmpty.{1}) from i).1.elim
  · exact (j : PEmpty).elim
  · exact (i : PEmpty).elim
  · exact (i : PEmpty).elim

attribute [local instance] finite_pempty

/-- Value of the default: the Milnor torsion of the empty space, which is not connected, is the
class of `0`. -/
theorem pempty :
    milnorTorsion PEmpty.{1} = Quotient.mk (milnorTorsionSetoid PEmpty.{1}) 0 :=
  eq_mk_zero_of_not_connectedSpace fun h => (h.toNonempty.some : PEmpty).elim

end Empty

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.finite_cwComplex

/-- The circle `ℝ / ℤ` has a Milnor torsion. -/
theorem exists_isMilnorTorsion_circle :
    ∃ τ : fractionField UnitAddCircle, IsMilnorTorsion (X := UnitAddCircle) τ := by
  obtain ⟨c, -, hiff⟩ := exists_generator_circle_iff
  exact ⟨_, (hiff _).2 ⟨1, 0, rfl⟩⟩

/-- Real example and value: the Milnor torsion of the circle `ℝ / ℤ`, with its CW structure with
one vertex and one edge, is the class of `(t - 1)⁻¹`, for the image `t` in `H ⊆ Q(ℤ[H])` of a
generator `c` of `H₁(S¹)`. -/
theorem exists_generator_circle :
    ∃ c : homologyOne UnitAddCircle,
      (∀ x : homologyOne UnitAddCircle, ∃ n : ℤ, x = n • c) ∧
      milnorTorsion UnitAddCircle = Quotient.mk (milnorTorsionSetoid UnitAddCircle)
        ((ofGroup (classModTorsion c) - 1)⁻¹) := by
  obtain ⟨c, hc, hiff⟩ := exists_generator_circle_iff
  refine ⟨c, hc, (eq_mk_iff_of_exists exists_isMilnorTorsion_circle _).2
    ((hiff _).2 ⟨1, 0, ?_⟩)⟩
  rw [Units.val_one, Int.cast_one, zpow_zero, one_mul, one_mul]

/-- Non-value: the Milnor torsion of the circle is not the class of `0`. -/
theorem circle_ne_mk_zero :
    milnorTorsion UnitAddCircle ≠ Quotient.mk (milnorTorsionSetoid UnitAddCircle) 0 := fun h =>
  circle_ne_zero 0 ((eq_mk_iff_of_exists exists_isMilnorTorsion_circle 0).1 h) rfl

/-- The element `g` of the group `H` of the circle, in the group ring `ℤ[H]`. -/
theorem ofGroup_eq_algebraMap (g : freeHomologyOne UnitAddCircle) :
    ofGroup g = algebraMap (MonoidAlgebra ℤ (freeHomologyOne UnitAddCircle))
      (fractionField UnitAddCircle) (MonoidAlgebra.of ℤ (freeHomologyOne UnitAddCircle) g) :=
  rfl

/-- Non-value: the Milnor torsion of the circle is not the class of `1`, the torsion of a based
complex that is zero.  No element `± g`, `g ∈ H`, equals `t - 1`. -/
theorem circle_ne_mk_one :
    milnorTorsion UnitAddCircle ≠ Quotient.mk (milnorTorsionSetoid UnitAddCircle) 1 := by
  intro h
  obtain ⟨c, -, hiff⟩ := exists_generator_circle_iff
  obtain ⟨ε, m, hm⟩ := (hiff 1).1 ((eq_mk_iff_of_exists exists_isMilnorTorsion_circle 1).1 h)
  have hne : ofGroup (classModTorsion c) - 1 ≠ 0 := by
    intro h0
    rw [h0, inv_zero, mul_zero] at hm
    exact one_ne_zero hm
  have h1 : ofGroup (classModTorsion c) - 1 =
      ((ε : ℤ) : fractionField UnitAddCircle) * ofGroup (classModTorsion c ^ m) := by
    rw [ofGroup_eq_algebraMap (classModTorsion c ^ m), map_of_zpow]
    field_simp at hm
    exact hm
  have h2 := MonoidAlgebra.lift_one_eq_of_algebraMap_eq_intCast_mul_of
    (MonoidAlgebra.of ℤ (freeHomologyOne UnitAddCircle) (classModTorsion c) - 1) ε
    (classModTorsion c ^ m) (by rw [map_sub, map_one]; exact h1)
  rw [map_sub, MonoidAlgebra.lift_of, MonoidHom.one_apply,
    map_one (MonoidAlgebra.lift ℤ ℤ (freeHomologyOne UnitAddCircle) (1 : _ →* ℤ)), sub_self] at h2
  exact ε.ne_zero h2.symm

/-- Non-value, the inverse convention: the Milnor torsion of the circle is not the class of
`t - 1`, for the image `t` of any homology class; the torsion of the complex with differential
`t - 1` is `(t - 1)⁻¹`. -/
theorem circle_ne_mk_sub_one (c : homologyOne UnitAddCircle) :
    milnorTorsion UnitAddCircle ≠ Quotient.mk (milnorTorsionSetoid UnitAddCircle)
      (ofGroup (classModTorsion c) - 1) := by
  intro h
  obtain ⟨c₀, -, hiff⟩ := exists_generator_circle_iff
  obtain ⟨ε, m, hm⟩ := (hiff _).1 ((eq_mk_iff_of_exists exists_isMilnorTorsion_circle _).1 h)
  by_cases hne : ofGroup (classModTorsion c₀) - 1 = 0
  · rw [hne, inv_zero, mul_zero] at hm
    exact circle_ne_zero _ ((eq_mk_iff_of_exists exists_isMilnorTorsion_circle _).1 h) hm
  have h1 : (ofGroup (classModTorsion c) - 1) * (ofGroup (classModTorsion c₀) - 1) =
      ((ε : ℤ) : fractionField UnitAddCircle) * ofGroup (classModTorsion c₀ ^ m) := by
    rw [ofGroup_eq_algebraMap (classModTorsion c₀ ^ m), map_of_zpow, hm]
    field_simp
  have h2 := MonoidAlgebra.lift_one_eq_of_algebraMap_eq_intCast_mul_of
    ((MonoidAlgebra.of ℤ (freeHomologyOne UnitAddCircle) (classModTorsion c) - 1) *
      (MonoidAlgebra.of ℤ (freeHomologyOne UnitAddCircle) (classModTorsion c₀) - 1)) ε
    (classModTorsion c₀ ^ m) (by rw [map_mul, map_sub, map_sub, map_one]; exact h1)
  rw [map_mul, map_sub, MonoidAlgebra.lift_of, MonoidHom.one_apply,
    map_one (MonoidAlgebra.lift ℤ ℤ (freeHomologyOne UnitAddCircle) (1 : _ →* ℤ)), sub_self,
    zero_mul] at h2
  exact ε.ne_zero h2.symm

end Circle

end Topology.CWComplex.milnorTorsion
