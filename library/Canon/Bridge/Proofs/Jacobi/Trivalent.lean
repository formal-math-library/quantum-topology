import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Other.Proofs.FiniteType.Jacobi.TrivalentAlgebra
import Canon.Other.Proofs.FiniteType.Jacobi.BaseChange
import Canon.Jacobi.BaseChange

/-!
# The algebras of trivalent graphs in the two parts of the library

The algebra `Jacobi.Space R Empty` of trivalent graphs under disjoint union is isomorphic to the
algebra `Canon.FiniteType.TrivalentSpace R`, by the isomorphism that carries a graph to the same
graph. It carries the graphs with `2 d` vertices to those of degree `d`, so that it descends to
the truncated algebras, and it commutes with the extension of the coefficients.

## Main definitions and results

* `Jacobi.Space.trivalentEquiv R`: the isomorphism of algebras.
* `Jacobi.Space.degreeProj_trivalentEquiv`: the two projections to one degree agree.
* `Jacobi.Space.truncatedEquiv R n`: the isomorphism of the truncated algebras.
* `Jacobi.Space.trivalentEquiv_baseChange`: compatibility with the change of coefficients.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Jacobi.Space

variable (R : Type) [CommRing R]

/-- The linear isomorphism of the spaces of trivalent graphs of the two parts of the library. -/
def trivalentLinearEquiv : Space R Empty ≃ₗ[R] TrivalentSpace R :=
  legged R Empty ≪≫ₗ LinearEquiv.ofLinearMap TrivalentSpace.ofLegged TrivalentSpace.ofTrivalent
    (LinearMap.ext TrivalentSpace.ofLegged_ofTrivalent)
    (LinearMap.ext TrivalentSpace.ofTrivalent_ofLegged)

theorem trivalentLinearEquiv_apply (x : Space R Empty) :
    trivalentLinearEquiv R x = TrivalentSpace.ofLegged (legged R Empty x) := rfl

theorem trivalentLinearEquiv_cls {V : Type} [Fintype V] (D : Diagram V Empty) :
    trivalentLinearEquiv R (D.cls R) =
      TrivalentSpace.ofLegged (LeggedGraph.cls R D.toLegged) :=
  congrArg TrivalentSpace.ofLegged (legged_cls D)

theorem trivalentLinearEquiv_mul (x y : Space R Empty) :
    trivalentLinearEquiv R (x * y) = trivalentLinearEquiv R x * trivalentLinearEquiv R y := by
  refine (TrivalentSpace.ofLegged_ofTrivalent _).symm.trans
    (Eq.trans ?_ (TrivalentSpace.ofLegged_ofTrivalent _))
  congr 1
  rw [TrivalentSpace.mul_def, TrivalentSpace.ofTrivalent_disjointUnion]
  simp only [trivalentLinearEquiv_apply, TrivalentSpace.ofTrivalent_ofLegged]
  rw [mul_def, mulHom, LinearMap.compr₂_apply, legged_relabelLegs, legged_union]

/-- The algebra of trivalent graphs of this library is the algebra of trivalent graphs of the
other one. -/
def trivalentEquiv : Space R Empty ≃ₐ[R] TrivalentSpace R :=
  AlgEquiv.ofLinearEquiv (trivalentLinearEquiv R)
    (by
      obtain ⟨a, ha⟩ := (trivalentLinearEquiv R).surjective 1
      have h := trivalentLinearEquiv_mul R a 1
      rw [mul_one, ha, one_mul] at h
      exact h.symm)
    (trivalentLinearEquiv_mul R)

/-- The isomorphism carries a graph to the same graph. -/
theorem trivalentEquiv_cls {V : Type} [Fintype V] (D : Diagram V Empty) :
    trivalentEquiv R (D.cls R) = TrivalentSpace.ofLegged (LeggedGraph.cls R D.toLegged) :=
  trivalentLinearEquiv_cls R D

/-- The isomorphism carries a graph to the diagram of that graph. -/
theorem trivalentEquiv_cls_eq_mk {V : Type} [Fintype V] (D : Diagram V Empty) :
    trivalentEquiv R (D.cls R) = JacobiModule.mk D.toLegged.toDiagram trivial :=
  (trivalentEquiv_cls R D).trans (weaken_mk _ _ _ _)

/-- Every graph of the other part of the library comes from a graph of this library with twice as many
vertices as its degree. -/
theorem exists_trivalentEquiv_eq_mk (D : JacobiDiagram (Skeleton.circles 0) Empty) :
    ∃ (m : ℕ) (E : Diagram (Fin m) Empty), m = 2 * D.degree ∧
      trivalentEquiv R (Space.of R m E) = JacobiModule.mk D trivial := by
  have hb : Function.Bijective D.colour := ⟨fun i => (D.colour i).elim, fun x => x.elim⟩
  refine ⟨D.numVertices, Diagram.ofLegged (LeggedGraph.ofDiagram D hb), ?_, ?_⟩
  · have h0 : D.numLegs = 0 := Fin.equiv_iff_eq.1
      ⟨(Equiv.ofBijective _ hb).trans (Equiv.equivOfIsEmpty _ _)⟩
    simp [D.two_mul_degree, h0]
  · rw [← Diagram.cls_fin, trivalentEquiv_cls, Diagram.toLegged_ofLegged, cls_ofDiagram,
      TrivalentSpace.ofLegged, weaken_mk]

/-- The two projections to one degree agree. -/
theorem degreeProj_trivalentEquiv (d : ℕ) (x : Space R Empty) :
    TrivalentSpace.degreeProj R d (trivalentEquiv R x) =
      trivalentEquiv R (vertexProj R Empty (2 * d) x) := by
  refine LinearMap.congr_fun
    (f := TrivalentSpace.degreeProj R d ∘ₗ (trivalentEquiv R).toLinearMap)
    (g := (trivalentEquiv R).toLinearMap ∘ₗ vertexProj R Empty (2 * d))
    (Space.hom_ext fun n D => ?_) x
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [vertexProj_of, ← Diagram.cls_fin, trivalentEquiv_cls_eq_mk, TrivalentSpace.degreeProj_mk,
    TrivalentSpace.degree_toDiagram, Fintype.card_fin]
  have heven := TrivalentSpace.two_mul_degree_toDiagram D.toLegged
  rw [Fintype.card_fin] at heven
  by_cases h : n = 2 * d
  · rw [if_pos h, if_pos (by omega), trivalentEquiv_cls_eq_mk]
  · rw [if_neg h, if_neg (by omega), map_zero]

/-- The isomorphism carries the part of degree `d` onto the part of degree `d`. -/
theorem map_degreePart (d : ℕ) :
    (degreePart R d).map (trivalentEquiv R).toLinearMap = JacobiModule.degreePart R _ d := by
  rw [degreePart, trivalentPart, JacobiModule.degreePart, Submodule.map_span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
    refine ⟨D.toLegged.toDiagram, trivial, ?_, ?_⟩
    · rw [TrivalentSpace.degree_toDiagram, Fintype.card_fin]; omega
    · rw [AlgEquiv.toLinearMap_apply, ← Diagram.cls_fin, trivalentEquiv_cls_eq_mk]
  · rintro _ ⟨D, _, rfl, rfl⟩
    obtain ⟨m, E, rfl, hE⟩ := exists_trivalentEquiv_eq_mk R D
    exact ⟨_, ⟨E, rfl⟩, hE⟩

/-- The isomorphism carries the graphs of degree greater than `n` to those of degree greater
than `n`. -/
theorem map_degreeGT (n : ℕ) :
    (degreeGT R n).map (trivalentEquiv R) = degreeGTIdeal R n := by
  rw [degreeGT, vertexGT, degreeGTIdeal, Ideal.map_span]
  refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_mono ?_)
  · rintro _ ⟨_, ⟨m, hm, D, rfl⟩, rfl⟩
    refine ⟨D.toLegged.toDiagram, ?_, ?_⟩
    · have heven := TrivalentSpace.two_mul_degree_toDiagram D.toLegged
      rw [Fintype.card_fin] at heven
      rw [TrivalentSpace.degree_toDiagram, Fintype.card_fin]; omega
    · exact ((congrArg _ (Diagram.cls_fin m D)).symm.trans (trivalentEquiv_cls_eq_mk R D)).symm
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨m, E, hm, hE⟩ := exists_trivalentEquiv_eq_mk R D
    exact ⟨_, ⟨m, by omega, E, rfl⟩, hE⟩

/-- The truncated algebras of trivalent graphs of the two parts of the library. -/
def truncatedEquiv (n : ℕ) : Truncated R n ≃ₐ[R] TruncatedTrivalentAlgebra R n :=
  Ideal.quotientEquivAlg _ _ (trivalentEquiv R) (map_degreeGT R n).symm

@[simp]
theorem truncatedEquiv_mk (n : ℕ) (x : Space R Empty) :
    truncatedEquiv R n (Truncated.mk R n x) =
      Ideal.Quotient.mk (degreeGTIdeal R n) (trivalentEquiv R x) :=
  rfl

/-- The part of degree `k ≤ n` of a class in the truncated algebra. -/
theorem component_truncatedEquiv_mk {n k : ℕ} (hk : k ≤ n) (x : Space R Empty) :
    TruncatedTrivalentAlgebra.component R n k (truncatedEquiv R n (Truncated.mk R n x)) =
      trivalentEquiv R (vertexProj R Empty (2 * k) x) := by
  rw [truncatedEquiv_mk, TruncatedTrivalentAlgebra.component, ← degreeProj_trivalentEquiv]
  show (if k ≤ n then TrivalentSpace.degreeProj R k else 0) _ = _
  rw [if_pos hk]

/-- The isomorphism commutes with the extension of the coefficients. -/
theorem trivalentEquiv_baseChange {S : Type} [CommRing S] (φ : R →+* S) (x : Space R Empty) :
    trivalentEquiv S (baseChange φ Empty x) = JacobiModule.mapCoeff φ (trivalentEquiv R x) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsmul r a ha => simp [map_smulₛₗ, map_smul, ha]
  | hof n D =>
    rw [baseChange_of, ← Diagram.cls_fin, ← Diagram.cls_fin (R := R), trivalentEquiv_cls_eq_mk,
      trivalentEquiv_cls_eq_mk, JacobiModule.mapCoeff_mk]

end Jacobi.Space

end
