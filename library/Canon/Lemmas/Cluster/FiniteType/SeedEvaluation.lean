import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.FiniteType.PositiveValue
import Canon.Lemmas.Cluster.FiniteType.RealExchange

/-!
# Evaluating the cluster variables at positive real points

Every cluster variable is a subtraction-free expression in any cluster, so it has a value at a
positive real point of that cluster with all coefficients sent to `1`, and these values follow the
real exchange relation. A seed of finite type therefore has finitely many real exchange orbits
from every positive point.
-/

namespace Cluster.SemifieldSeed

open ClusterAlgebra FiniteType

variable {P F ι : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype ι] [DecidableEq ι]

/-- The evaluation of polynomials over the group ring at a real point with every coefficient in
the group sent to `1`. -/
noncomputable def realPoint (z : ι → ℝ) : MvPolynomial ι (MonoidAlgebra ℤ P) →+* ℝ :=
  MvPolynomial.eval₂Hom (MonoidAlgebra.lift ℤ ℝ P (1 : P →* ℝ)).toRingHom z

omit [Fintype ι] [DecidableEq ι] in
/-- The value of a variable at a real point. -/
theorem hasValue_x (S : SemifieldSeed P F ι) (z : ι → ℝ) (i : ι) :
    HasValue (MvPolynomial.aeval S.x).toRingHom (realPoint (P := P) z) (S.x i) (z i) := by
  simpa [realPoint] using hasValue_map (f := (MvPolynomial.aeval S.x).toRingHom)
    (φ := realPoint (P := P) z) (MvPolynomial.X i)

omit [Fintype ι] [DecidableEq ι] in
/-- The value of a coefficient at a real point is `1`. -/
theorem hasValue_coeff (S : SemifieldSeed P F ι) (z : ι → ℝ) (p : P) :
    HasValue (MvPolynomial.aeval S.x).toRingHom (realPoint (P := P) z) (coeff p : F) 1 := by
  simpa [realPoint, coeff] using hasValue_map (f := (MvPolynomial.aeval S.x).toRingHom)
    (φ := realPoint (P := P) z) (MvPolynomial.C (MonoidAlgebra.of ℤ P p))

/-- Along the real exchange the cluster variables of the seeds keep the entries as values. -/
theorem exists_reachable_hasValue (S : SemifieldSeed P F ι) {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    {q : (ι → ℝ) × Matrix ι ι ℤ} (hq : Relation.ReflTransGen RealStep (z, S.B) q) :
    ∃ T, S.Reachable T ∧ T.B = q.2 ∧ (∀ i, 0 < q.1 i) ∧
      ∀ i, HasValue (MvPolynomial.aeval S.x).toRingHom (realPoint (P := P) z) (T.x i) (q.1 i) := by
  induction hq with
  | refl => exact ⟨S, Relation.ReflTransGen.refl, rfl, hz, S.hasValue_x z⟩
  | @tail r _ _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨T, hT, hTB, hpos, hval⟩ := ih
    refine ⟨T.mutate k, hT.tail ⟨k, rfl⟩, congrArg (fun B => matrixMutation id B k) hTB,
      realExchange_pos r.2 hpos k, fun i => ?_⟩
    dsimp only
    rcases eq_or_ne i k with rfl | hi
    · rw [show (T.mutate i).x i = T.exchangeVariable i from Function.update_self _ _ _,
        realExchange_self, exchangeVariable, hTB]
      have h := ((hasValue_coeff S z (T.y i)).mul (hasValue_prod Finset.univ
          (fun j _ => (hval j).pow (r.2 j i).toNat))).add
        (hasValue_prod Finset.univ (fun j _ => (hval j).pow (-r.2 j i).toNat))
      have h' := h.div S.algebraicIndependent
        ((hasValue_coeff S z (T.y i + 1)).mul (hval i)) (by simpa using (hpos i).ne')
      simpa using h'
    · rw [show (T.mutate k).x i = T.x i from Function.update_of_ne hi _ _,
        realExchange_of_ne _ _ hi]
      exact hval i

/-- A seed with finitely many cluster variables has finitely many real exchange orbits. -/
theorem finiteRealOrbits_of_finite (S : SemifieldSeed P F ι) (h : S.clusterVariables.Finite) :
    FiniteRealOrbits S.B := by
  intro z hz
  have hf : Function.Injective (MvPolynomial.aeval S.x).toRingHom := S.algebraicIndependent
  have hV := finite_values (φ := realPoint (P := P) z) hf h
  refine (Set.Finite.pi' fun _ : ι => hV).subset ?_
  rintro _ ⟨q, hq, rfl⟩ i
  obtain ⟨T, hT, -, -, hval⟩ := S.exists_reachable_hasValue hz hq
  exact ⟨T.x i, Set.mem_biUnion hT ⟨i, rfl⟩, hval i⟩

/-- Every seed reached from a seed with finitely many cluster variables has finitely many real
exchange orbits. -/
theorem finiteRealOrbits_of_reachable {S₀ S : SemifieldSeed P F ι}
    (h : S₀.clusterVariables.Finite) (hS : S₀.Reachable S) : FiniteRealOrbits S.B := by
  refine S.finiteRealOrbits_of_finite (h.subset fun w hw => ?_)
  obtain ⟨T, hT, hw⟩ := Set.mem_iUnion₂.1 hw
  exact Set.mem_iUnion₂.2 ⟨T, hS.trans hT, hw⟩

end Cluster.SemifieldSeed
