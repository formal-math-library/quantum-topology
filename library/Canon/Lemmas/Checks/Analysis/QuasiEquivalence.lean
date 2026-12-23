/-
Quasi-equivalent representations and their normal functionals.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.Analysis.CStarAlgebra.RestrictedRepresentation
import Canon.Lemmas.VonNeumann.BoundedVector
import Canon.Lemmas.VonNeumann.Modular.BlockSum
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.TraceUnique
import Mathlib.Analysis.Normed.Module.Shrink

/-!
# Quasi-equivalence by normal functionals

A positive functional is *normal for* a representation `π` when it is a sum of vector functionals
`∑ᵢ ⟪ξ i, π b (ξ i)⟫` with `∑ᵢ ‖ξ i‖²` finite, that is, when it extends to a normal functional of
the generated algebra. Two representations have the same normal functionals exactly when the
algebras that they generate are isomorphic over the algebra that acts.

## Main results

* `Checks.QuasiEquivalence.isQuasiEquivalent_iff`: this equivalence.
* `Checks.QuasiEquivalence.areQuasiEquivalent_iff`: quasi-equivalence of functionals is that of
  their GNS representations, which may be taken on spaces of any universe.
* `Checks.QuasiEquivalence.nonneg_of_areQuasiEquivalent`: quasi-equivalent functionals are positive.
-/

universe u v w

open VonNeumannAlgebra TomitaTakesaki.BlockSum Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace Checks.QuasiEquivalence

variable {B : Type v} [Ring B] [Algebra ℂ B] [StarRing B]
  {H K E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The functional `φ` is a sum of vector functionals of the representation `π` with a square
summable family of vectors. -/
def IsNormalFor (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (φ : B → ℂ) : Prop :=
  ∃ (κ : Type u) (ξ : lp (fun _ : κ => H) 2), ∀ b, φ b = ∑' i, ⟪ξ i, π b (ξ i)⟫_ℂ

variable {σ : B →⋆ₐ[ℂ] (E →L[ℂ] E)} {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- The sum as a pairing of families. -/
theorem isNormalFor_iff {φ : B → ℂ} :
    IsNormalFor π φ ↔ ∃ (κ : Type u) (ξ : lp (fun _ : κ => H) 2), ∀ b, φ b = vecSum ξ (π b) := by
  simp only [IsNormalFor, vecSum_eq_tsum]

/-- Two normal functionals that agree on a representation agree on the generated algebra. -/
theorem vecSum_eq_of_forall {ι κ : Type*} {ξ : lp (fun _ : ι => E) 2} {ζ : lp (fun _ : κ => E) 2}
    (h : ∀ b, vecSum ξ (σ b) = vecSum ζ (σ b)) {x : E →L[ℂ] E}
    (hx : x ∈ σ.generatedVonNeumannAlgebra) : vecSum ξ x = vecSum ζ x := by
  have hx' : x ∈ Set.centralizer (Set.centralizer (σ.range : Set (E →L[ℂ] E))) := by
    rw [← SetLike.mem_coe, σ.coe_generatedVonNeumannAlgebra] at hx
    exact hx
  have key : ∀ y, ⟪lpSumElim ξ (-ζ), ampApply (lpSumElim ξ ζ) y⟫_ℂ = vecSum ξ y - vecSum ζ y :=
    fun y => by
      rw [ampApply_lpSumElim, inner_lpSumElim, inner_neg_left, ← sub_eq_add_neg]
      rfl
  set Θ := lpSumElim ξ (-ζ)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Bicommutant.exists_norm_ampApply_sub_lt σ.range hx' (lpSumElim ξ ζ)
    (ε := ε / (‖Θ‖ + 1)) (by positivity)
  calc ‖vecSum ξ x - vecSum ζ x‖ = ‖⟪Θ, ampApply (lpSumElim ξ ζ) (x - σ b)⟫_ℂ‖ := by
        rw [ampApply_sub, inner_sub_right, key, key, h, sub_self, sub_zero]
    _ ≤ ‖Θ‖ * (ε / (‖Θ‖ + 1)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _))
    _ ≤ 0 + ε := by
      rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg Θ]

/-- A representation that contains `π` and has only `π`-normal vector functionals is
quasi-equivalent to `π`. -/
theorem isQuasiEquivalent_of_isometry (V : H →ₗᵢ[ℂ] E) (hV : ∀ b v, V (π b v) = σ b (V v))
    (hn : ∀ w, IsNormalFor π fun b => ⟪w, σ b w⟫_ℂ) : σ.IsQuasiEquivalent π := by
  have hσ := σ.apply_mem_generatedVonNeumannAlgebra
  obtain ⟨f, hf, hfV⟩ := exists_rep_of_isometry (M := σ.generatedVonNeumannAlgebra)
    (S := Set.range σ) le_rfl σ.generatedVonNeumannAlgebra.toStarSubalgebra.subtype
    (isNormalMap_subtype _) V <| by
      rintro _ ⟨b, rfl⟩
      refine ⟨⟨σ b, hσ b⟩, rfl, fun v => ⟨⟨π b v, hV b v⟩, π (star b) v, ?_⟩⟩
      rw [hV, map_star σ]
      rfl
  have hfσ : ∀ b, f ⟨σ b, hσ b⟩ = π b := fun b =>
    ContinuousLinearMap.ext fun v => V.injective ((hfV _ v).trans (hV b v).symm)
  have hmem : ∀ x, f x ∈ π.generatedVonNeumannAlgebra :=
    IsNormalMap.apply_mem_of_generators (S := Set.range σ) le_rfl f hf _ <| by
      rintro _ ⟨b, rfl⟩
      exact ⟨⟨σ b, hσ b⟩, rfl, hfσ b ▸ π.apply_mem_generatedVonNeumannAlgebra b⟩
  have hker : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    refine Subtype.ext (ContinuousLinearMap.ext fun w => ?_)
    refine congrFun (congrArg DFunLike.coe ((inner_map_self_eq_zero
      (x : E →L[ℂ] E).toLinearMap).1 fun w => ?_)) w
    obtain ⟨κ, ξ, hξ⟩ := isNormalFor_iff.1 (hn w)
    let ζ : lp (fun _ : κ => E) 2 := ⟨fun i => V (ξ i), memℓp_gen <| by
      simpa using (lp.memℓp ξ).summable (by norm_num)⟩
    have hζ : ∀ y : σ.generatedVonNeumannAlgebra.toStarSubalgebra,
        vecSum ζ (y : E →L[ℂ] E) = vecSum ξ (f y) := fun y => by
      rw [vecSum_eq_tsum, vecSum_eq_tsum]
      exact tsum_congr fun i => (congrArg _ (hfV y (ξ i)).symm).trans (V.inner_map_map _ _)
    have h := vecSum_eq_of_forall (ξ := lpConst w) (ζ := ζ) (fun b => by
      rw [vecSum_lpConst, hξ b, ← hfσ b]
      exact (hζ ⟨σ b, hσ b⟩).symm) x.2
    rw [vecSum_lpConst, hζ, hx] at h
    rw [← inner_conj_symm]
    refine (congrArg _ (h.trans ?_)).trans (map_zero _)
    rw [vecSum_eq_tsum]
    simp
  refine ⟨StarAlgEquiv.ofBijective
    (f.codRestrict π.generatedVonNeumannAlgebra.toStarSubalgebra hmem) ⟨fun x y h => ?_, ?_⟩, ?_⟩
  · exact sub_eq_zero.1 (hker _ (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (generated_le (M := IsNormalMap.range f hf)
      (by rintro _ ⟨b, rfl⟩; exact ⟨_, hfσ b⟩) hy)
    exact ⟨x, Subtype.ext hx⟩
  · rintro b x hx
    obtain rfl : x = ⟨σ b, hσ b⟩ := Subtype.ext hx
    exact hfσ b

/-- The direct sum of two representations. -/
def directSum (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    B →⋆ₐ[ℂ] (Column H K →L[ℂ] Column H K) where
  toFun b := diag (π b) (ρ b)
  map_one' := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_mul' x y := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_zero' := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_add' x y := ContinuousLinearMap.ext fun v =>
    column_ext (by simp [map_add]) (by simp [map_add])
  commutes' c := ContinuousLinearMap.ext fun v =>
    column_ext (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
  map_star' x := by
    simp only [ContinuousLinearMap.star_eq_adjoint, diag, map_add,
      ContinuousLinearMap.adjoint_comp, adjoint_inl, adjoint_inr, adjoint_fst, adjoint_snd,
      map_star π, map_star ρ, ContinuousLinearMap.comp_assoc]

/-- Vector functionals of the direct sum. -/
theorem inner_directSum (w : Column H K) (b : B) : ⟪w, directSum π ρ b w⟫_ℂ =
    ⟪fst H K w, π b (fst H K w)⟫_ℂ + ⟪snd H K w, ρ b (snd H K w)⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (congrArg _ (fst_diag _ _ w)) (congrArg _ (snd_diag _ _ w))

/-- A vector functional is normal. -/
theorem isNormalFor_inner (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    IsNormalFor π fun b => ⟪v, π b v⟫_ℂ :=
  isNormalFor_iff.2 ⟨PUnit, ⟨fun _ => v, memℓp_gen Summable.of_finite⟩, fun b => by
    rw [vecSum_eq_tsum, tsum_fintype]
    simp⟩

/-- Sums of normal functionals are normal. -/
theorem IsNormalFor.add {φ ψ : B → ℂ} (hφ : IsNormalFor π φ) (hψ : IsNormalFor π ψ) :
    IsNormalFor π fun b => φ b + ψ b := by
  obtain ⟨κ, ξ, hξ⟩ := isNormalFor_iff.1 hφ
  obtain ⟨ι, ζ, hζ⟩ := isNormalFor_iff.1 hψ
  exact isNormalFor_iff.2 ⟨κ ⊕ ι, lpSumElim ξ ζ, fun b => by rw [vecSum_lpSumElim, hξ, hζ]⟩

/-- **Representations are quasi-equivalent exactly when they have the same normal functionals.** -/
theorem isQuasiEquivalent_iff :
    π.IsQuasiEquivalent ρ ↔ ∀ φ : B → ℂ, IsNormalFor π φ ↔ IsNormalFor ρ φ := by
  refine ⟨?_, fun h => ?_⟩
  · have key : ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}, π.IsQuasiEquivalent ρ →
        ∀ φ : B → ℂ, IsNormalFor ρ φ → IsNormalFor π φ := by
      intro H K _ _ _ _ _ _ π ρ h φ hφ
      obtain ⟨e, he⟩ := h
      obtain ⟨κ, ξ, hξ⟩ := isNormalFor_iff.1 hφ
      obtain ⟨ι, ζ, hζ⟩ := IsNormalMap.exists_vecSum_eq_inner
        ((Bicommutant.ampStarAlgHom κ).comp (NormalStarAlgHom.ofEquiv e).rep)
        ((isNormalMap_ampCLM ρ.generatedVonNeumannAlgebra κ).comp (NormalStarAlgHom.ofEquiv e)) ξ
      refine isNormalFor_iff.2 ⟨ι, ζ, fun b => ?_⟩
      have hb := hζ ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩
      rw [hξ, hb, ← he b ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ rfl]
      rfl
    exact fun h φ => ⟨key h.symm φ, key h φ⟩
  · have h₁ : (directSum π ρ).IsQuasiEquivalent π := by
      refine isQuasiEquivalent_of_isometry ((inl H K).toLinearMap.isometryOfInner fun v w =>
        inner_inl _ w) (fun b v => column_ext ?_ ?_) fun w => ?_
      · exact (fst_diag (π b) (ρ b) (inl H K v)).symm
      · exact (map_zero (ρ b)).symm.trans (snd_diag (π b) (ρ b) (inl H K v)).symm
      · simp only [inner_directSum]
        exact (isNormalFor_inner π _).add ((h _).2 (isNormalFor_inner ρ _))
    have h₂ : (directSum π ρ).IsQuasiEquivalent ρ := by
      refine isQuasiEquivalent_of_isometry ((inr H K).toLinearMap.isometryOfInner fun v w =>
        inner_inr _ w) (fun b v => column_ext ?_ ?_) fun w => ?_
      · exact (map_zero (π b)).symm.trans (fst_diag (π b) (ρ b) (inr H K v)).symm
      · exact (snd_diag (π b) (ρ b) (inr H K v)).symm
      · simp only [inner_directSum]
        exact ((h _).1 (isNormalFor_inner π _)).add (isNormalFor_inner ρ _)
    exact h₁.symm.trans h₂

section Functionals

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B] {φ ψ : B →ₗ[ℂ] ℂ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- A unitary between two representations carries the generated algebras into each other. -/
theorem conj_mem (U : H ≃ₗᵢ[ℂ] K) (hU : ∀ b x, U (π b x) = ρ b (U x)) {x : H →L[ℂ] H}
    (hx : x ∈ π.generatedVonNeumannAlgebra) :
    U.conjStarAlgEquiv x ∈ ρ.generatedVonNeumannAlgebra := by
  rw [← SetLike.mem_coe, ρ.coe_generatedVonNeumannAlgebra]
  intro y hy
  have h : ∀ b, Commute (π b) (U.symm.conjStarAlgEquiv y) := fun b =>
    ContinuousLinearMap.ext fun v => U.injective <| by
      have := congrFun (congrArg DFunLike.coe (hy _ ⟨b, rfl⟩)) (U v)
      simpa [hU] using this
  refine ContinuousLinearMap.ext fun v => U.symm.injective ?_
  have := congrFun (congrArg DFunLike.coe
    (StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hx h).eq) (U.symm v)
  simpa using this.symm

/-- Unitarily equivalent representations are quasi-equivalent. -/
theorem isQuasiEquivalent_of_unitary (U : H ≃ₗᵢ[ℂ] K) (hU : ∀ b x, U (π b x) = ρ b (U x)) :
    π.IsQuasiEquivalent ρ := by
  have hU' : ∀ b x, U.symm (ρ b x) = π b (U.symm x) := fun b x => U.injective (by simp [hU])
  refine ⟨StarAlgEquiv.ofBijective ((U.conjStarAlgEquiv.toStarAlgHom.comp
    π.generatedVonNeumannAlgebra.toStarSubalgebra.subtype).codRestrict _ fun x =>
      conj_mem U hU x.2) ⟨fun x y h => ?_, fun y => ?_⟩, fun b x hx => ?_⟩
  · exact Subtype.ext (U.conjStarAlgEquiv.injective (congrArg Subtype.val h))
  · exact ⟨⟨_, conj_mem U.symm hU' y.2⟩, Subtype.ext (U.conjStarAlgEquiv.apply_symm_apply _)⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show U ((x : H →L[ℂ] H) (U.symm v)) = ρ b v
    rw [hx, hU, U.apply_symm_apply]

/-- A functional with a GNS triple has one in the universe of the algebra. -/
theorem exists_isGNSTriple {Ω : H} (h : π.IsGNSTriple φ Ω) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)) (Θ : L), σ.IsGNSTriple φ Θ := by
  have hsmall : Small.{u} H := by
    refine small_of_surjective
      (α := {s : ℕ → B // ∃ x, Tendsto (fun n => π (s n) Ω) atTop (𝓝 x)})
      (f := fun s => s.2.choose) fun x => ?_
    obtain ⟨s, hs, hx⟩ := mem_closure_iff_seq_limit.1 (h.denseRange x)
    choose t ht using hs
    have ht' : Tendsto (fun n => π (t n) Ω) atTop (𝓝 x) := hx.congr fun n => (ht n).symm
    exact ⟨⟨t, x, ht'⟩, tendsto_nhds_unique
      (Exists.choose_spec (p := fun x => Tendsto (fun n => π (t n) Ω) atTop (𝓝 x)) ⟨x, ht'⟩) ht'⟩
  let e : Shrink.{u} H ≃ₗ[ℂ] H := Shrink.linearEquiv ℂ H
  let _ : InnerProductSpace ℂ (Shrink.{u} H) :=
    { inner := fun x y => ⟪e x, e y⟫_ℂ
      norm_sq_eq_re_inner := fun x => norm_sq_eq_re_inner (e x)
      conj_inner_symm := fun x y => inner_conj_symm _ _
      add_left := fun x y z => by simp [inner_add_left]
      smul_left := fun x y r => by simp [inner_smul_left] }
  let U : Shrink.{u} H ≃ₗᵢ[ℂ] H := ⟨e, fun x => rfl⟩
  have hc : CompleteSpace (Shrink.{u} H) :=
    (completeSpace_congr (e := U.toEquiv) U.isometry.isUniformEmbedding).2 inferInstance
  refine ⟨Shrink.{u} H, inferInstance, inferInstance, hc,
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp π, U.symm Ω, fun b => ?_, ?_⟩
  · rw [← h.inner_apply, ← U.symm.inner_map_map]
    show ⟪U.symm Ω, U.symm (π b (U (U.symm Ω)))⟫_ℂ = _
    rw [U.apply_symm_apply]
  · have hd := U.symm.surjective.denseRange.comp h.denseRange U.symm.continuous
    have he : (fun b => (U.symm.conjStarAlgEquiv.toStarAlgHom.comp π) b (U.symm Ω)) =
        U.symm ∘ fun b => π b Ω := funext fun b => by
      show U.symm (π b (U (U.symm Ω))) = U.symm (π b Ω)
      rw [U.apply_symm_apply]
    rwa [he]

/-- Functionals are quasi-equivalent exactly when two GNS representations of them are, whatever the
universes of the spaces. -/
theorem areQuasiEquivalent_iff {Ω : H} {Θ : K} (hφ : π.IsGNSTriple φ Ω) (hψ : ρ.IsGNSTriple ψ Θ) :
    φ.AreQuasiEquivalent ψ ↔ π.IsQuasiEquivalent ρ := by
  constructor
  · rintro ⟨H', _, _, _, π', Ω', K', _, _, _, ρ', Θ', h₁, h₂, h⟩
    obtain ⟨U, -, hU⟩ := hφ.exists_unitary h₁
    obtain ⟨V, -, hV⟩ := h₂.exists_unitary hψ
    exact (isQuasiEquivalent_of_unitary U hU).trans (h.trans (isQuasiEquivalent_of_unitary V hV))
  · intro h
    obtain ⟨H', _, _, _, π', Ω', h₁⟩ := exists_isGNSTriple hφ
    obtain ⟨K', _, _, _, ρ', Θ', h₂⟩ := exists_isGNSTriple hψ
    obtain ⟨U, -, hU⟩ := h₁.exists_unitary hφ
    obtain ⟨V, -, hV⟩ := hψ.exists_unitary h₂
    exact ⟨H', _, _, _, π', Ω', K', _, _, _, ρ', Θ', h₁, h₂,
      (isQuasiEquivalent_of_unitary U hU).trans (h.trans (isQuasiEquivalent_of_unitary V hV))⟩

/-- Quasi-equivalent functionals are positive. -/
theorem nonneg_of_areQuasiEquivalent (h : φ.AreQuasiEquivalent ψ) (b : B) :
    0 ≤ φ (star b * b) ∧ 0 ≤ ψ (star b * b) := by
  obtain ⟨H, _, _, _, π, Ω, K, _, _, _, ρ, Θ, h₁, h₂, -⟩ := h
  rw [← h₁.inner_apply_apply, ← h₂.inner_apply_apply, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  exact ⟨by positivity, by positivity⟩

end Functionals

end Checks.QuasiEquivalence
