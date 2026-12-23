import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.VectorSum
import Canon.Other.Proofs.Subfactor.Basic
import Canon.Other.Proofs.Subfactor.TracialVector

/-!
# Bridge: inclusions of II₁ factors as subfactors of the other part of the library

A factor of type II₁ on a Hilbert space, with its trace, is a II₁ factor in the space-free sense
of the other part of the library: its unit ball is complete for the metric of the trace. An inclusion of two
such factors gives a subfactor there.
-/

open scoped ComplexOrder
open Filter Topology

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A sequence in the unit ball of a von Neumann algebra `N` that is Cauchy in the norm given by
a faithful sum of vector functionals converges in that norm to an element of the ball. -/
theorem exists_limit_ampApply (N : VonNeumannAlgebra H) (Ξ : lp (fun _ : ℕ => H) 2)
    (hf : ∀ a ∈ N, ampApply Ξ a = 0 → a = 0) {x : ℕ → H →L[ℂ] H} (hx : ∀ n, x n ∈ N)
    (hnorm : ∀ n, ‖x n‖ ≤ 1) (hc : CauchySeq fun n => ampApply Ξ (x n)) :
    ∃ a ∈ N, ‖a‖ ≤ 1 ∧ Tendsto (fun n => ‖ampApply Ξ (x n - a)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hc
  have hcoord : ∀ i, Tendsto (fun n => x n (Ξ i)) atTop (𝓝 (η i)) := fun i =>
    ((lp.evalCLM ℂ (fun _ : ℕ => H) 2 i).continuous.tendsto η).comp hη
  let D₀ := Submodule.span ℂ {y : H | ∃ a' ∈ N.commutant, ∃ i, y = a' (Ξ i)}
  have hconv : ∀ y ∈ D₀, CauchySeq fun n => x n y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', ha', i, rfl⟩ := hy
      have h : (fun n => x n (a' (Ξ i))) = fun n => a' (x n (Ξ i)) := funext fun n =>
        congrArg (fun T : H →L[ℂ] H => T (Ξ i)) (mem_commutant_iff.1 ha' (x n) (hx n))
      rw [h]
      exact ((a'.continuous.tendsto _).comp (hcoord i)).cauchySeq
    | zero => simpa using cauchySeq_const (0 : H) (β := ℕ)
    | add y z _ _ hy hz => simpa using! hy.add hz
    | smul c y _ hy =>
      simpa [Function.comp_def] using! (uniformContinuous_const_smul c).comp_cauchySeq hy
  have hdense : Dense (D₀ : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact topologicalClosure_span_commutant_eq_top N Ξ hf
  choose f hf' using fun y =>
    cauchySeq_tendsto_of_complete (cauchySeq_apply_of_dense x hnorm hdense hconv y)
  let g := continuousLinearMapOfTendsto x (tendsto_pi_nhds.mpr hf')
  have hg : ∀ y, Tendsto (fun n => x n y) atTop (𝓝 (g y)) := hf'
  refine ⟨g, ?_, g.opNorm_le_bound zero_le_one fun y => ?_, ?_⟩
  · rw [← N.commutant_commutant, mem_commutant_iff]
    intro a' ha'
    refine ContinuousLinearMap.ext fun y =>
      tendsto_nhds_unique (((a'.continuous.tendsto _).comp (hg y)).congr fun n => ?_) (hg (a' y))
    exact (congrArg (fun T : H →L[ℂ] H => T y) (mem_commutant_iff.1 ha' (x n) (hx n))).symm
  · exact le_of_tendsto' (hg y).norm fun n => (x n).le_of_opNorm_le (hnorm n) y
  · have hηg : η = ampApply Ξ g := by
      ext i
      exact tendsto_nhds_unique (hcoord i) (hg (Ξ i))
    have hlim : Tendsto (fun n => ampApply Ξ (x n - g)) atTop (𝓝 0) := by
      simp only [ampApply_sub, ← hηg]
      exact tendsto_sub_nhds_zero_iff.2 hη
    simpa using hlim.norm.pow 2

/-- An inclusion of factors of type II₁ is a subfactor of a II₁ factor in the sense of the other
part of the library, traces included. -/
theorem exists_other_model {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hle : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    ∃ (M' : Type u) (_ : CStarAlgebra M') (_ : Canon.FiniteVonNeumannAlgebra M')
      (_ : Canon.IIOneFactor M') (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (P : Canon.Subfactor M'),
      (∀ x, Canon.FiniteVonNeumannAlgebra.tr x = τ (θ x)) ∧
        ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have hsq : ∀ x ∈ M, τ (star x * x) = ((‖ampApply Ξ x‖ ^ 2 : ℝ) : ℂ) := fun x hx => by
    rw [hΞ _ (mul_mem (star_mem hx) hx), vecSum_star_mul_self]
  have hlimit : ∀ S : VonNeumannAlgebra H, S ≤ M → ∀ x : ℕ → H →L[ℂ] H, (∀ n, x n ∈ S) →
      (∀ n, ‖x n‖ ≤ 1) →
      (∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K, (τ (star (x m - x n) * (x m - x n))).re < ε) →
      ∃ a ∈ S, ‖a‖ ≤ 1 ∧
        Tendsto (fun n => (τ (star (x n - a) * (x n - a))).re) atTop (𝓝 0) := by
    intro S hS x hx hnorm hc
    have hre : ∀ a ∈ S, ∀ b ∈ S,
        (τ (star (a - b) * (a - b))).re = ‖ampApply Ξ (a - b)‖ ^ 2 := fun a ha b hb => by
      rw [hsq _ (sub_mem (hS ha) (hS hb)), Complex.ofReal_re]
    have hcauchy : CauchySeq fun n => ampApply Ξ (x n) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨K, hK⟩ := hc (ε ^ 2) (by positivity)
      refine ⟨K, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← ampApply_sub]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [← hre _ (hx m) _ (hx n)]; exact hK m hm n hn)
    obtain ⟨a, ha, ha1, hlim⟩ :=
      exists_limit_ampApply S Ξ (fun a ha h => hΞf a (hS ha) h) hx hnorm hcauchy
    exact ⟨a, ha, ha1, hlim.congr fun n => (hre _ (hx n) _ ha).symm⟩
  have : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := Canon.VonNeumannAlgebra.isClosed M
  let _ : CStarAlgebra M.toStarSubalgebra := StarSubalgebra.cstarAlgebra M.toStarSubalgebra
  let fvn : Canon.FiniteVonNeumannAlgebra M.toStarSubalgebra :=
    { tr :=
        { toFun := fun a => τ a
          map_add' := fun a b => hτ.map_add a.2 b.2
          map_smul' := fun c a => hτ.map_smul c a.2 }
      tr_mul_comm := fun a b => hτ.mul_comm a.2 b.2
      tr_one := hτ.map_one
      tr_star_mul_self_pos := fun a ha => by
        show 0 < τ (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H))
        rw [hsq _ a.2]
        exact_mod_cast pow_pos (norm_pos_iff.2 fun h => ha (Subtype.ext (hΞf _ a.2 h))) 2
      complete_unitBall := fun x hx hc => by
        obtain ⟨a, ha, ha1, hlim⟩ :=
          hlimit M le_rfl (fun n => (x n : H →L[ℂ] H)) (fun n => (x n).2) hx hc
        exact ⟨⟨a, ha⟩, ha1, hlim⟩ }
  have : Canon.IIOneFactor M.toStarSubalgebra :=
    { center_eq := by
        refine Set.Subset.antisymm (fun z hz => ?_) ?_
        · obtain ⟨c, hc⟩ := hM.1 z.1 z.2 (mem_commutant_iff.2 fun g hg =>
            congrArg Subtype.val (Semigroup.mem_center_iff.1 hz ⟨g, hg⟩))
          exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one c).trans hc.symm)⟩
        · rintro _ ⟨c, rfl⟩
          exact Semigroup.mem_center_iff.2 fun g => (Algebra.commutes c g).symm
      not_finiteDimensional := hM.2.1 }
  let S : StarSubalgebra ℂ M.toStarSubalgebra := N.toStarSubalgebra.comap M.toStarSubalgebra.subtype
  let P : Canon.Subfactor M.toStarSubalgebra :=
    { toStarSubalgebra := S
      isVonNeumannSubalgebra := fun x hx hc => by
        obtain ⟨a, ha, ha1, hlim⟩ :=
          hlimit N hle (fun n => (x n : H →L[ℂ] H)) (fun n => (hx n).1) (fun n => (hx n).2) hc
        exact ⟨⟨a, hle ha⟩, ha, ha1, hlim⟩
      center_eq' := by
        refine Set.Subset.antisymm (fun z hz => ?_) ?_
        · obtain ⟨c, hc⟩ := hN.1 z.1.1 z.2 (mem_commutant_iff.2 fun g hg =>
            congrArg (fun w : S => w.1.1) (Semigroup.mem_center_iff.1 hz ⟨⟨g, hle hg⟩, hg⟩))
          exact ⟨c, Subtype.ext (Subtype.ext ((Algebra.algebraMap_eq_smul_one c).trans hc.symm))⟩
        · rintro _ ⟨c, rfl⟩
          exact Semigroup.mem_center_iff.2 fun g => (Algebra.commutes c g).symm
      not_finiteDimensional' := fun h => hN.2.1 (by
        let f : S →⋆ₐ[ℂ] N.toStarSubalgebra :=
          (M.toStarSubalgebra.subtype.comp S.subtype).codRestrict N.toStarSubalgebra fun x => x.2
        exact Module.Finite.of_surjective f.toAlgHom.toLinearMap fun y =>
          ⟨⟨⟨y.1, hle y.2⟩, y.2⟩, rfl⟩) }
  exact ⟨M.toStarSubalgebra, inferInstance, fvn, inferInstance, StarAlgEquiv.refl ℂ _, P,
    fun x => rfl, fun x => Iff.rfl⟩

end VonNeumannAlgebra
