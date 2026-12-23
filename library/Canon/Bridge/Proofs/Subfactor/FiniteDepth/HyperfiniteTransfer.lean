import Canon.Bridge.Proofs.Subfactor.Assembly
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.WeakClosure
import Canon.VonNeumann.Hyperfinite
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteGroup

/-!
# A hyperfinite subfactor of the other part of the library is hyperfinite on the Hilbert space

The converse of `Canon.Bridge.Proofs.Subfactor.Hyperfinite` for the smaller algebra of an
inclusion: a sequence of finite dimensional algebras dense in the norm of the trace is weakly
dense, because the norm is symmetric under the involution and the vectors of the trace have dense
translates under the commutant.
-/

open Filter Topology
open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u v

open Canon.FiniteVonNeumannAlgebra (twoNorm tr)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A set of operators of `N` that is dense in the norm of a trace has `N` in its bicommutant. -/
theorem IsTrace.subset_centralizer_centralizer_of_dense (hτ : N.IsTrace τ)
    {U : Set (H →L[ℂ] H)} (hU : U ⊆ N) {Ξ : lp (fun _ : ℕ => H) 2}
    (hΞ : ∀ x ∈ N, τ x = vecSum Ξ x) (hΞf : ∀ a ∈ N, ampApply Ξ a = 0 → a = 0)
    (hd : ∀ x ∈ N, ∀ ε > (0 : ℝ), ∃ a ∈ U, ‖ampApply Ξ (x - a)‖ < ε) :
    (N : Set (H →L[ℂ] H)) ⊆ Set.centralizer (Set.centralizer U) := by
  intro x hx T hT
  choose a ha hlt using fun k : ℕ => hd x hx (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hnorm : ∀ d ∈ N, ‖ampApply Ξ (star d)‖ = ‖ampApply Ξ d‖ := fun d hd' => by
    have h := hτ.2.2.1 d hd' (star d) (star_mem hd')
    rw [hΞ _ (mul_mem hd' (star_mem hd')), hΞ _ (mul_mem (star_mem hd') hd'),
      vecSum_star_mul_self] at h
    have h' := vecSum_star_mul_self Ξ (star d)
    rw [star_star, h] at h'
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective h')).symm
  have hamp : Tendsto (fun k => ampApply Ξ (a k)) atTop (𝓝 (ampApply Ξ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev, ← ampApply_sub]
    exact (hlt k).le
  have hstar : Tendsto (fun k => ampApply Ξ (star (a k))) atTop (𝓝 (ampApply Ξ (star x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hamp ⊢
    refine hamp.congr fun k => ?_
    rw [← ampApply_sub, ← ampApply_sub, ← star_sub, hnorm _ (sub_mem (hU (ha k)) hx)]
  let D₀ := Submodule.span ℂ {y : H | ∃ a' ∈ N.commutant, ∃ i, y = a' (Ξ i)}
  have hconv : ∀ (z : ℕ → H →L[ℂ] H) (w : H →L[ℂ] H), (∀ k, z k ∈ N) → w ∈ N →
      Tendsto (fun k => ampApply Ξ (z k)) atTop (𝓝 (ampApply Ξ w)) →
      ∀ y ∈ D₀, Tendsto (fun k => z k y) atTop (𝓝 (w y)) := by
    intro z w hz hw hlim y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', ha', i, rfl⟩ := hy
      have hcomm : ∀ c ∈ N, c (a' (Ξ i)) = a' (c (Ξ i)) := fun c hc =>
        congrArg (fun S : H →L[ℂ] H => S (Ξ i)) (mem_commutant_iff.1 ha' c hc)
      rw [hcomm w hw]
      refine Tendsto.congr (fun k => (hcomm _ (hz k)).symm) ((a'.continuous.tendsto _).comp ?_)
      exact ((lp.evalCLM ℂ (fun _ : ℕ => H) 2 i).continuous.tendsto _).comp hlim
    | zero => simp
    | add y y' _ _ hy hy' => simpa using hy.add hy'
    | smul c y _ hy => simpa using hy.const_smul c
  have hdense : Dense (D₀ : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact topologicalClosure_span_commutant_eq_top N Ξ hΞf
  have hxy := hconv a x (fun k => hU (ha k)) hx hamp
  have hxy' := hconv (fun k => star (a k)) (star x) (fun k => star_mem (hU (ha k)))
    (star_mem hx) hstar
  refine ContinuousLinearMap.ext fun y => congrFun (Continuous.ext_on hdense
    (T * x).continuous (x * T).continuous fun y hy => ?_) y
  refine hdense.eq_of_inner_left ℂ fun z hz => ?_
  show ⟪T (x y), z⟫_ℂ = ⟪x (T y), z⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right x, ← ContinuousLinearMap.star_eq_adjoint]
  refine tendsto_nhds_unique
    (((T.continuous.tendsto _).comp (hxy y hy)).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (hxy' z hz)).congr fun k => ?_)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun S : H →L[ℂ] H => ⟪S y, z⟫_ℂ) (hT _ (ha k))

/-- The smaller algebra of an inclusion is hyperfinite when the subfactor of a model of the
inclusion is hyperfinite in the sense of the other part of the library. -/
theorem isHyperfiniteB_of_isHyperfinite_subfactor (hle : N ≤ M) (hτ : M.IsTrace τ)
    {M' : Type v} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hθ : ∀ x, tr x = τ (θ x)) (P : Canon.Subfactor M')
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (hyp : Canon.IsHyperfinite P) :
    N.IsHyperfiniteB := by
  obtain ⟨α, hα⟩ := Subfactor.exists_starAlgEquiv_subfactor hle θ P hP
  obtain ⟨B, hB, hBfd, hd⟩ := hyp.exists_dense
  let g : P →⋆ₐ[ℂ] H →L[ℂ] H := N.toStarSubalgebra.subtype.comp α.toStarAlgHom
  have hmono : Monotone fun k => (B k).map g := fun i j hij => StarSubalgebra.map_mono (hB hij)
  obtain ⟨Ξ, hΞ, hΞf⟩ := (hτ.of_le hle).exists_vecSum
  have hsub : (⋃ k, ((B k).map g : Set (H →L[ℂ] H))) ⊆ N := by
    rintro _ ⟨-, ⟨k, rfl⟩, b, -, rfl⟩
    exact (α b).2
  have hcl : Set.centralizer (Set.centralizer (⋃ k, ((B k).map g : Set (H →L[ℂ] H)))) =
      (N : Set (H →L[ℂ] H)) := by
    refine Set.Subset.antisymm ((Set.centralizer_subset (Set.centralizer_subset hsub)).trans
      N.centralizer_centralizer.le)
      ((hτ.of_le hle).subset_centralizer_centralizer_of_dense hsub hΞ hΞf fun x hx ε hε => ?_)
    obtain ⟨k, b, hb, hlt⟩ := hd (α.symm ⟨x, hx⟩) ε hε
    refine ⟨g b, Set.mem_iUnion.2 ⟨k, b, hb, rfl⟩, ?_⟩
    set d := α.symm ⟨x, hx⟩ - b
    have hgd : g d = x - g b := by
      rw [map_sub]
      show ((α (α.symm ⟨x, hx⟩) : N.toStarSubalgebra) : H →L[ℂ] H) - _ = _
      rw [α.apply_symm_apply]
    have h : twoNorm d = ‖ampApply Ξ (g d)‖ := by
      rw [twoNorm]
      show Real.sqrt (tr ((star d * d : P) : M')).re = _
      rw [hθ, ← hα]
      show Real.sqrt (τ (g (star d * d))).re = _
      have hgN : g d ∈ N := (α d).2
      rw [map_mul, map_star, hΞ _ (mul_mem (star_mem hgN) hgN), vecSum_star_mul_self,
        Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
    rw [← hgd, ← h]
    exact hlt
  refine ⟨fun k => (B k).map g, hmono, fun k => ?_, ?_⟩
  · have := hBfd k
    exact Module.Finite.of_surjective (M := B k)
      ({ toFun := fun b => ⟨g b, b, b.2, rfl⟩
         map_add' := fun a b => Subtype.ext (map_add g _ _)
         map_smul' := fun c a => Subtype.ext (map_smul g c _) } : B k →ₗ[ℂ] (B k).map g)
      fun y => by
        obtain ⟨b, hb, hby⟩ := y.2
        exact ⟨⟨b, hb⟩, Subtype.ext hby⟩
  · rw [WeakClosure.closure_image_iUnion _ hmono, hcl]

end VonNeumannAlgebra
