/-
Equations of an irreducible algebraic set at a point near which it is a submanifold.
-/
import Canon.Lemmas.Checks.SmoothPoints.Normalisation
import Canon.Lemmas.Checks.SmoothPoints.Prime
import Mathlib.Analysis.Calculus.Implicit

/-!
# Equations at a point of a submanifold

Let the irreducible complex algebraic set of the prime ideal `P` be near the point `w` the zero set
of holomorphic functions `g` with independent differentials.  Then every direction in which `g` has
a derivative that is not zero is one in which some element of `P` has such a derivative, and the
dimension of the kernel of the derivative of `g` is at most the dimension of the affine spaces over
which the algebraic set is finite.

## Main results

* `Checks.SmoothPoints.exists_mem_differential_ne_zero_of_equation`.
* `Checks.SmoothPoints.finrank_ker_le`.
-/

open MvPolynomial Topology Filter

namespace Checks.SmoothPoints

section Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {G : E → F} {G' : E →L[ℂ] F}
  {a : E} {U : Set E}

/-- A map whose derivative is surjective and has a kernel takes its value at the point infinitely
often near it. -/
theorem infinite_fibre (hG : HasStrictFDerivAt G G' a) (hs : Function.Surjective G')
    (hk : G'.ker ≠ ⊥) (hU : U ∈ 𝓝 a) : {x ∈ U | G x = G a}.Infinite := by
  have := FiniteDimensional.complete ℂ E
  have hs' : G'.range = ⊤ := LinearMap.range_eq_top.2 hs
  have : Nontrivial G'.ker := Submodule.nontrivial_iff_ne_bot.2 hk
  have : (𝓝[≠] (0 : G'.ker)).NeBot := Module.punctured_nhds_neBot ℂ _ 0
  let T := hG.implicitToOpenPartialHomeomorph G G' hs'
  have hT : (G a, (0 : G'.ker)) ∈ T.target := hG.mem_implicitToOpenPartialHomeomorph_target hs'
  have ha : T.symm (G a, 0) = a := by
    rw [← hG.implicitToOpenPartialHomeomorph_self hs']
    exact T.left_inv (hG.mem_implicitToOpenPartialHomeomorph_source hs')
  have hc : Tendsto (fun k : G'.ker => (G a, k)) (𝓝 0) (𝓝 (G a, 0)) :=
    (Continuous.prodMk_right (G a)).tendsto 0
  have hmem : ∀ᶠ k : G'.ker in 𝓝 0, (G a, k) ∈ T.target ∧ T.symm (G a, k) ∈ U :=
    (hc.eventually (T.open_target.mem_nhds hT)).and
      (((T.continuousAt_symm hT).tendsto.comp hc).eventually (by rwa [ha]))
  refine Set.infinite_of_injOn_mapsTo (f := fun k => T.symm (G a, k)) (fun k hk k' hk' h => ?_)
    (fun k hk => ⟨hk.2, ?_⟩) (infinite_of_mem_nhds 0 hmem)
  · exact congrArg Prod.snd (T.symm.injOn hk.1 hk'.1 h)
  · have h := congrArg Prod.fst (T.right_inv hk.1)
    rwa [hG.implicitToOpenPartialHomeomorph_fst hs'] at h

/-- A map with an injective derivative is one-to-one near the point. -/
theorem exists_injOn (hG : HasStrictFDerivAt G G' a) (hi : Function.Injective G') :
    ∃ U ∈ 𝓝 a, U.InjOn G := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨B, hB⟩ := G'.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have h : HasStrictFDerivAt (fun x => B.toContinuousLinearMap (G x))
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) a := by
    convert! B.toContinuousLinearMap.hasStrictFDerivAt.comp a hG using 1
    exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun hB v).symm
  exact ⟨_, (h.toOpenPartialHomeomorph _).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,
    fun x hx y hy hxy => (h.toOpenPartialHomeomorph _).injOn hx hy
      (congrArg B.toContinuousLinearMap hxy)⟩

end Analysis

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Submodule ℂ V} {d : ℕ}

/-- A subspace of dimension at least `d` is mapped onto `ℂ^d` by some linear map. -/
theorem exists_linearMap_surjective [FiniteDimensional ℂ K] (h : d ≤ Module.finrank ℂ K) :
    ∃ Λ : V →ₗ[ℂ] Fin d → ℂ, ∀ y, ∃ k ∈ K, Λ k = y := by
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend ((LinearMap.funLeft ℂ ℂ (Fin.castLE h)) ∘ₗ
    (Module.finBasis ℂ K).equivFun.toLinearMap)
  refine ⟨Λ, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := LinearMap.funLeft_surjective_of_injective ℂ ℂ _ (Fin.castLE_injective h) y
  obtain ⟨k, rfl⟩ := (Module.finBasis ℂ K).equivFun.surjective z
  exact ⟨k, k.2, DFunLike.congr_fun hΛ k⟩

/-- A subspace of dimension at most `d` is embedded into `ℂ^d` by a linear map that vanishes at a
given vector outside of it. -/
theorem exists_linearMap_injective [FiniteDimensional ℂ K] (h : Module.finrank ℂ K ≤ d) {v : V}
    (hv : v ∉ K) : ∃ Λ : V →ₗ[ℂ] Fin d → ℂ, Λ v = 0 ∧ ∀ k ∈ K, Λ k = 0 → k = 0 := by
  obtain ⟨ι, hι⟩ := finrank_le_iff_exists_linearMap.1 (h.trans_eq (Module.finrank_fin_fun ℂ).symm)
  have hker : LinearMap.ker ((ℂ ∙ v).mkQ ∘ₗ K.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun k hk => Subtype.ext ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hk)
    rcases eq_or_ne c 0 with rfl | h0
    · exact hc.symm.trans (zero_smul ℂ v)
    · exact absurd ((Submodule.smul_mem_iff K h0).1 (hc ▸ k.2)) hv
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨ι ∘ₗ ρ ∘ₗ (ℂ ∙ v).mkQ, ?_, fun k hk h0 => ?_⟩
  · have : (ℂ ∙ v).mkQ v = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, this, map_zero, map_zero]
  · have h1 : ρ ((ℂ ∙ v).mkQ k) = ⟨k, hk⟩ := DFunLike.congr_fun hρ ⟨k, hk⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, map_eq_zero_iff ι hι] at h0
    exact congrArg Subtype.val h0

end Linear

variable {σ : Type*} [Fintype σ] {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime] {d : ℕ}

/-- A power of a function that vanishes at a point has differential zero there. -/
theorem differential_pow_eq_zero {w : σ → ℂ} {f : MvPolynomial σ ℂ} (hf : eval w f = 0) {M : ℕ}
    (hM : 1 < M) : differential w (f ^ M) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hM
  rw [pow_succ, differential_mul, map_pow (eval w), hf, zero_pow (by omega), zero_smul, zero_smul,
    add_zero]

/-- A finite projection of an irreducible algebraic set may be chosen with given differentials at a
point. -/
theorem exists_projection {φ₀ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P}
    (hinj : Function.Injective φ₀) (hint : φ₀.IsIntegral) (w : σ → ℂ)
    (Λ : (σ → ℂ) →ₗ[ℂ] Fin d → ℂ) :
    ∃ (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P) (Y : Fin d → MvPolynomial σ ℂ),
      Function.Injective φ ∧ φ.IsIntegral ∧ (∀ i, Ideal.Quotient.mk P (Y i) = φ (X i)) ∧
        ∀ i v, differential w (Y i) v = Λ v i := by
  choose Y₀ hY₀ using fun i => Ideal.Quotient.mk_surjective (φ₀ (X i))
  let Y₁ : Fin d → MvPolynomial σ ℂ := fun i => Y₀ i - C (eval w (Y₀ i))
  let L : Fin d → MvPolynomial σ ℂ := fun i => linearForm (LinearMap.proj i ∘ₗ Λ)
  have h₀ : (aeval (φ₀ ∘ X) : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P).IsIntegral := by
    rwa [← aeval_unique]
  obtain ⟨M, hM, h⟩ := exists_isIntegral (y := fun i => Ideal.Quotient.mk P (Y₁ i))
    (isIntegral_of_isIntegralElem h₀ fun k => by
      have h : (φ₀ ∘ X) k = (aeval fun i => Ideal.Quotient.mk P (Y₁ i) :
          MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P).toRingHom
            (X k + C (eval w (Y₀ k))) := by
        simp only [Y₁, ← hY₀, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_add, aeval_X, map_sub, aeval_C]
        exact (sub_add_cancel _ _).symm
      rw [h]
      exact RingHom.isIntegralElem_map _) fun i => Ideal.Quotient.mk P (L i)
  refine ⟨_, fun i => Y₁ i ^ M i + L i, injective_of_isIntegral hinj h, h, fun i => ?_,
    fun i v => ?_⟩
  · rw [aeval_X, map_add, map_pow]
  · rw [map_add, differential_pow_eq_zero (by simp [Y₁]) (hM i), zero_add, differential_linearForm]
    rfl

variable {w v : σ → ℂ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {g : (σ → ℂ) → F} {A : (σ → ℂ) →L[ℂ] F} (hg : HasStrictFDerivAt g A w)
  (hgP : ∀ᶠ x in 𝓝 w, (∀ p ∈ P, eval x p = 0) ↔ g x = 0)
  (hw : ∀ p ∈ P, eval w p = 0)

omit [FiniteDimensional ℂ F] in
/-- The derivative of the equations together with a projection. -/
theorem hasStrictFDerivAt_prod {g : (σ → ℂ) → F} {A : (σ → ℂ) →L[ℂ] F}
    (hg : HasStrictFDerivAt g A w) {Y : Fin d → MvPolynomial σ ℂ}
    {Λ : (σ → ℂ) →ₗ[ℂ] Fin d → ℂ} (hY : ∀ i v, differential w (Y i) v = Λ v i) :
    HasStrictFDerivAt (fun x => (g x, fun i => eval x (Y i)))
      (A.prod Λ.toContinuousLinearMap) w := by
  refine hg.prodMk (hasStrictFDerivAt_pi'.2 fun i => ?_)
  convert! hasStrictFDerivAt_eval w (Y i) using 1
  exact ContinuousLinearMap.ext fun v => (hY i v).symm

include hg hgP hw

/-- **The dimension of the kernel of the derivative** is at most that of the affine spaces over
which the algebraic set is finite. -/
theorem finrank_ker_le {φ₀ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P}
    (hinj : Function.Injective φ₀) (hint : φ₀.IsIntegral) (hs : Function.Surjective A) :
    Module.finrank ℂ A.ker ≤ d := by
  by_contra! h
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_surjective h.le
  obtain ⟨φ, Y, hφ, hφ', hY, hYΛ⟩ := exists_projection hinj hint w Λ
  refine infinite_fibre (hasStrictFDerivAt_prod hg hYΛ) (fun z => ?_) (fun hbot => ?_) hgP
    ((finite_fibre hφ hφ' hY fun i => eval w (Y i)).subset fun x hx => ?_)
  · obtain ⟨x, hx⟩ := hs z.1
    obtain ⟨k, hk, hk'⟩ := hΛ (z.2 - Λ x)
    refine ⟨x + k, Prod.ext ?_ ?_⟩
    · change A (x + k) = z.1
      rw [map_add, hx, show A k = 0 from hk, add_zero]
    · change Λ (x + k) = z.2
      rw [map_add, hk', add_sub_cancel]
  · obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ ∘ₗ A.ker.subtype)
        (by rwa [Module.finrank_fin_fun]))
    exact hk0 (Subtype.ext ((Submodule.eq_bot_iff _).1 hbot k (Prod.ext k.2 hk)))
  · exact ⟨hx.1.2 ((congrArg Prod.fst hx.2).trans (hgP.self_of_nhds.1 hw)), congrArg Prod.snd hx.2⟩

/-- **An equation with a derivative that is not zero** in a direction outside of the tangent space.
-/
theorem exists_mem_differential_ne_zero_of_equation (hs : Function.Surjective A) (hv : A v ≠ 0) :
    ∃ f ∈ P, differential w f v ≠ 0 := by
  obtain ⟨d, φ₀, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial σ ℂ ⧸ P)
  obtain ⟨Λ, hΛv, hΛ⟩ := exists_linearMap_injective (finrank_ker_le hg hgP hw hinj hint hs) hv
  obtain ⟨φ, Y, hφ, hφ', hY, hYΛ⟩ := exists_projection hinj hint w Λ
  obtain ⟨U, hU, hUG⟩ := exists_injOn (hasStrictFDerivAt_prod hg hYΛ)
    ((injective_iff_map_eq_zero _).2 fun x hx =>
      hΛ x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  refine exists_mem_differential_ne_zero hφ hφ' hY hw (fun h0 => hv (by rw [h0, map_zero]))
    (fun i => by rw [hYΛ, hΛv]; rfl) (Filter.inter_mem hU hgP) fun x hx x' hx' hxP hxP' hxY => ?_
  exact hUG hx.1 hx'.1 (Prod.ext ((hx.2.1 hxP).trans (hx'.2.1 hxP').symm) (funext hxY))

end Checks.SmoothPoints
