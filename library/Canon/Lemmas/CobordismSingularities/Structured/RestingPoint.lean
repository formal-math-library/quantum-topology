import Canon.Lemmas.Bordism.Torus.ModelSimplex
import Canon.Lemmas.StableMappingClass.Classifying.SimplexPoint
import Canon.Lemmas.Tangle.Higher.EmptyFibre
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Points at rest in families of bordisms are smooth

In a family of bordisms of the dimension of its box, a point that stays at one place while the
times run through the box moves smoothly with the parameter as soon as it moves continuously, by
the implicit function theorem.

## Main results

* `HigherBord.PBordSimplex.isSmooth_of_resting`
-/

open scoped ContDiff Topology

open StableMappingClass.Classifying

namespace HigherBord.PBordSimplex

variable {r n l : ℕ} {K : Fin n → ℕ}

/-- **Points at rest are smooth**: a continuous family of points that lies in a family of bordisms
at every time of the box is smooth. -/
theorem isSmooth_of_resting (τ : PBordSimplex r n n K l) {γ : ExtSimplex l → Fin r → ℝ}
    (hγ : Continuous γ) (hbox : ∀ s, ∃ t, (t, s) ∈ boxFamily τ.I)
    (h : ∀ q ∈ boxFamily τ.I, ((γ q.2, q) : Total r n l) ∈ τ.M) : ExtSimplex.IsSmooth γ := by
  refine ⟨fun x => γ (simplexPoint x), contDiff_iff_contDiffAt.2 fun x₀ => ?_,
    fun s => congrArg γ (simplexPoint_val s)⟩
  let s₀ := simplexPoint x₀
  obtain ⟨t₀, ht₀⟩ := hbox s₀
  let e₀ : Ambient r n l := (γ s₀, t₀, s₀.1)
  obtain ⟨-, c, F, hc, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := τ.submersion _ (h _ ht₀)
  have hzero : ∀ q ∈ boxFamily τ.I, ((γ q.2, q.1, q.2.1) : Ambient r n l) ∈ U →
      F (γ q.2, q.1, q.2.1) = 0 := fun q hq hqU =>
    ((Set.ext_iff.1 hMU _).1 ⟨⟨_, h q hq, rfl⟩, hqU⟩).1
  -- the directions of time are tangent
  have htime : ∀ w : Fin n → ℝ, fderiv ℝ F e₀ (0, w, 0) = 0 := by
    intro w
    let k : ℝ → Ambient r n l := fun u => (γ s₀, t₀ + u • w, s₀.1)
    have hk : HasDerivAt k (0, w, 0) 0 :=
      (hasDerivAt_const _ _).prodMk (((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add
        t₀).congr_deriv (one_smul ℝ w)).prodMk (hasDerivAt_const _ _))
    have hk0 : k 0 = e₀ := by simp [k, e₀]
    have hFk : ∀ᶠ u in 𝓝 (0 : ℝ), F (k u) = 0 := by
      have hbox : ∀ᶠ u in 𝓝 (0 : ℝ), (t₀ + u • w, s₀) ∈ boxFamily τ.I := by
        refine (continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const |>.continuousAt.preimage_mem_nhds ((isOpen_boxFamily _).mem_nhds ?_)
        simpa using ht₀
      have hck : Continuous k := by fun_prop
      filter_upwards [hbox, hck.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hk0.symm ▸ hxU : k 0 ∈ U))] with u hu huU
      exact hzero _ hu huU
    have h1 : HasDerivAt (fun u => F (k u)) (fderiv ℝ F e₀ (0, w, 0)) 0 :=
      (hk0 ▸ ((hFs.differentiable (by simp)) (k 0)).hasFDerivAt : HasFDerivAt F
        (fderiv ℝ F e₀) (k 0)).comp_hasDerivAt 0 hk
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq hFk)
  let T : Ambient r n l →L[ℝ] ((Fin l → ℝ) × (Fin n → ℝ)) :=
    (Ambient.simplexChart r n l).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let L : Ambient r n l →L[ℝ] (Fin c → ℝ) × (Fin l → ℝ) × (Fin n → ℝ) :=
    (fderiv ℝ F e₀).prod T
  have hrange : L.range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, w, t⟩ -
    obtain ⟨e, he⟩ := LinearMap.range_eq_top.1 (range_prod_simplexChart hsurj hT) (a, w)
    refine ⟨e + ((0, t - e.2.1, 0) : Ambient r n l), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · show fderiv ℝ F e₀ _ = a
      rw [map_add, htime, add_zero]
      exact congrArg Prod.fst he
    · show Ambient.simplexChart r n l _ = w
      refine (funext fun i => ?_).trans (congrArg Prod.snd he :)
      simp [Ambient.simplexChart_apply]
    · show e.2.1 + (t - e.2.1) = t
      abel
  have hfin : Module.finrank ℝ (Ambient r n l) =
      Module.finrank ℝ ((Fin c → ℝ) × (Fin l → ℝ) × (Fin n → ℝ)) := by
    have : c + (n + l) = Module.finrank ℝ (Ambient r n l) := hc
    simp at this ⊢
    omega
  have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2
      (LinearMap.range_eq_top.1 hrange))
  let Φ : Ambient r n l → (Fin c → ℝ) × (Fin l → ℝ) × (Fin n → ℝ) := fun e => (F e, T e)
  have hΦ : ContDiffAt ℝ ∞ Φ e₀ := hFs.contDiffAt.prodMk T.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (ContinuousLinearEquiv.ofBijective L hker hrange :
      Ambient r n l →L[ℝ] (Fin c → ℝ) × (Fin l → ℝ) × (Fin n → ℝ)) e₀ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact ((hFs.differentiable (by simp)) e₀).hasFDerivAt.prodMk T.hasFDerivAt
  have hone : (∞ : ℕ∞ω) ≠ 0 := by simp
  let τ' := hΦ.localInverse hΦ' hone
  let arg : (Fin (l + 1) → ℝ) → (Fin c → ℝ) × (Fin l → ℝ) × (Fin n → ℝ) := fun x =>
    (0, (fun i => (simplexPoint x).1 i.castSucc), t₀)
  have harg : ContDiff ℝ ∞ arg := contDiff_const.prodMk ((contDiff_pi.2 fun i : Fin l =>
    (contDiff_apply ℝ ℝ i.castSucc).comp contDiff_simplexPoint).prodMk contDiff_const)
  let P : (Fin (l + 1) → ℝ) → Ambient r n l := fun x => (γ (simplexPoint x), t₀, (simplexPoint x).1)
  have hP : Continuous P := (hγ.comp continuous_simplexPoint).prodMk
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_simplexPoint))
  have hΦP : ∀ x, (t₀, simplexPoint x) ∈ boxFamily τ.I → P x ∈ U → arg x = Φ (P x) :=
    fun x hx hxU => Prod.ext (hzero (t₀, simplexPoint x) hx hxU).symm rfl
  have h0 : arg x₀ = Φ e₀ := hΦP x₀ ht₀ hxU
  refine ((contDiff_fst.contDiffAt (x := τ' (arg x₀))).comp x₀
    ((h0 ▸ hΦ.to_localInverse hΦ' hone : ContDiffAt ℝ ∞ τ' (arg x₀)).comp x₀
      harg.contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [hP.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU),
    (continuous_const.prodMk continuous_simplexPoint).continuousAt.preimage_mem_nhds
      ((isOpen_boxFamily _).mem_nhds ht₀),
    hP.continuousAt.eventually ((hΦ.hasStrictFDerivAt' hΦ' hone).eventually_left_inverse)]
    with x hxU' hxI hinv
  show γ (simplexPoint x) = (τ' (arg x)).1
  rw [hΦP x hxI hxU']
  exact (congrArg Prod.fst hinv).symm

end HigherBord.PBordSimplex
