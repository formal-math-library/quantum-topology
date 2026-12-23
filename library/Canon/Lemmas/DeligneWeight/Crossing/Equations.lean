/-
The equations of a normal crossings divisor on the pairs of coframes.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Chart

/-!
# The equations of a normal crossings divisor

A normal crossings divisor of a nonsingular variety is given by equations on the pairs of coframes
of the points.  The derivatives of the equations in the directions of the pairs of coframes of the
same point are zero.

## Main definitions

* `FurtherNotions.DeligneWeight.mulRows M A`: the linear combinations of the rows of `A`.

## Main results

* `FurtherNotions.DeligneWeight.fderiv_mulRows_snd`
-/

open Module Module.Grassmannian Set Topology Filter
open FurtherNotions.WeightFiltration

noncomputable section

namespace FurtherNotions.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ}

/-- The linear combinations of the two blocks of rows of `A` with the coefficients `M`. -/
def mulRows (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) (A : Fin a ⊕ Fin b → Fin n → ℂ) :
    Fin a ⊕ Fin b → Fin n → ℂ :=
  Sum.elim (fun i j => ∑ k, M.1 i k * A (Sum.inl k) j) fun i j => ∑ k, M.2 i k * A (Sum.inr k) j

/-- The linear combinations depend continuously on the rows. -/
theorem continuous_mulRows (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) :
    Continuous (mulRows (n := n) M) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases i with i | i
  · simp only [mulRows, Sum.elim_inl]
    fun_prop
  · simp only [mulRows, Sum.elim_inr]
    fun_prop

variable {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
  {A : Fin a ⊕ Fin b → Fin n → ℂ}

/-- Moving rows by small linear combinations of themselves does not change the point. -/
theorem eventually_isRows_mulRows (hA : IsRows W A)
    (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) :
    ∀ᶠ t : ℂ in 𝓝 0, IsRows W (A + t • mulRows M A) := by
  obtain ⟨w₁, hw₁⟩ := hA.1.exists_pluckerCoord_ne_zero
  obtain ⟨w₂, hw₂⟩ := hA.2.exists_pluckerCoord_ne_zero
  exact eventually_isRows_add_smul (w := Sum.elim w₁ w₂) hA ⟨hw₁, hw₂⟩ M

/-- A function that is zero on the rows near `A` of the same point has derivative zero in their
directions. -/
theorem fderiv_mulRows_eq_zero (hA : IsRows W A) (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : (Fin a ⊕ Fin b → Fin n → ℂ) → E}
    (hf : DifferentiableAt ℂ f A) (h : ∀ᶠ B in 𝓝 A, IsRows W B → f B = 0) :
    fderiv ℂ f A (mulRows M A) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => A + t • mulRows M A) (mulRows M A) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (mulRows M A)).const_add A
  have hfA : HasFDerivAt f (fderiv ℂ f A) (A + (0 : ℂ) • mulRows M A) := by
    simpa using hf.hasFDerivAt
  have hc : Tendsto (fun t : ℂ => A + t • mulRows M A) (𝓝 0) (𝓝 A) := by
    simpa using hl.continuousAt.tendsto
  refine (hfA.comp_hasDerivAt (0 : ℂ) hl).unique
    ((hasDerivAt_const (0 : ℂ) (0 : E)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_isRows_mulRows hA M, hc.eventually h] with t ht htf
  exact htf ht

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} {D : Set S}
  {U : Set (Fin a ⊕ Fin b → Fin n → ℂ)} {r s : ℕ}
  {g : (Fin a ⊕ Fin b → Fin n → ℂ) → (Fin r → ℂ) × (Fin s → ℂ)}

/-- The derivatives of the equations of the variety in the directions of the coframes of the same
point are zero. -/
theorem fderiv_mulRows_fst (hU : IsOpen U) (hg : ContDiffOn ℂ 1 g U)
    (hSU : coframeSpace S ∩ U = {B ∈ U | (g B).1 = 0}) (hAU : A ∈ U) (hWS : W ∈ S)
    (hA : IsRows W A) (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) :
    (fderiv ℂ g A (mulRows M A)).1 = 0 := by
  have hgA := (hg.contDiffAt (hU.mem_nhds hAU)).differentiableAt one_ne_zero
  have h := fderiv_mulRows_eq_zero (f := fun B => (g B).1) hA M hgA.fst (by
    filter_upwards [hU.mem_nhds hAU] with B hB hBW
    exact ((Set.ext_iff.1 hSU B).1 ⟨⟨W, hWS, hBW⟩, hB⟩).2)
  rwa [hgA.hasFDerivAt.fst.fderiv] at h

/-- The derivative of an equation of the divisor in the directions of the coframes of the same point
is zero, at the points of the divisor where no other equation is zero. -/
theorem fderiv_mulRows_snd_of_ne (hU : IsOpen U) (hg : ContDiffOn ℂ 1 g U)
    (hDU : coframeSpace (Subtype.val '' D) ∩ U = {B ∈ U | (g B).1 = 0 ∧ ∏ j, (g B).2 j = 0})
    (hAU : A ∈ U) (hA₁ : (g A).1 = 0) {j : Fin s} (hj : (g A).2 j = 0)
    (hne : ∀ k, k ≠ j → (g A).2 k ≠ 0) (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) :
    (fderiv ℂ g A (mulRows M A)).2 j = 0 := by
  obtain ⟨⟨W, hW, hA⟩, -⟩ := (Set.ext_iff.1 hDU A).2
    ⟨hAU, hA₁, Finset.prod_eq_zero (Finset.mem_univ j) hj⟩
  have hgA := (hg.contDiffAt (hU.mem_nhds hAU)).differentiableAt one_ne_zero
  have hgj : HasFDerivAt (fun B => (g B).2 j)
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ _ _).comp (fderiv ℂ g A))) A :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s => ℂ) j).hasFDerivAt.comp A
      hgA.hasFDerivAt.snd
  have hev : ∀ᶠ B in 𝓝 A, ∀ k, k ≠ j → (g B).2 k ≠ 0 := eventually_all.2 fun k => by
    by_cases hk : k = j
    · exact Eventually.of_forall fun B h => absurd hk h
    · have hc : ContinuousAt (fun B => (g B).2 k) A :=
        (continuous_apply k).continuousAt.comp hgA.continuousAt.snd
      exact (hc.eventually_ne (hne k hk)).mono fun B hB _ => hB
  have h := fderiv_mulRows_eq_zero (W := W) hA M hgj.differentiableAt (by
    filter_upwards [hU.mem_nhds hAU, hev] with B hB hBk hBW
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1
      ((Set.ext_iff.1 hDU B).1 ⟨⟨W, hW, hBW⟩, hB⟩).2.2
    by_contra hBj
    exact hBk k (fun h => hBj (h ▸ hk)) hk)
  rwa [hgj.fderiv] at h

/-- **The derivative of an equation of the divisor in the directions of the coframes of the same
point is zero.** -/
theorem fderiv_mulRows_snd (hU : IsOpen U) (hg : ContDiffOn ℂ 1 g U)
    (hs : ∀ B ∈ U, Function.Surjective (fderiv ℂ g B))
    (hDU : coframeSpace (Subtype.val '' D) ∩ U = {B ∈ U | (g B).1 = 0 ∧ ∏ j, (g B).2 j = 0})
    (hAU : A ∈ U) (hA₁ : (g A).1 = 0) {j : Fin s} (hj : (g A).2 j = 0)
    (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) :
    (fderiv ℂ g A (mulRows M A)).2 j = 0 := by
  classical
  obtain ⟨d, P, T, hAT, hTU, hT, -⟩ := exists_submersion_chart hU hAU hg (hs A hAU)
  -- points near `A` where only the equation `j` is zero
  let γ : ℂ → ((Fin r → ℂ) × (Fin s → ℂ)) × (Fin d → ℂ) := fun t =>
    ((0, fun k => if k = j then 0 else (g A).2 k + t), P A)
  have hγ : Continuous γ := by
    refine (continuous_const.prodMk (continuous_pi fun k => ?_)).prodMk continuous_const
    split_ifs <;> fun_prop
  have hγ0 : γ 0 = T A := by
    rw [hT]
    refine Prod.ext (Prod.ext hA₁.symm (funext fun k => ?_)) rfl
    by_cases hk : k = j
    · simp [γ, hk, hj]
    · simp [γ, hk]
  have hγT : ∀ᶠ t in 𝓝 0, γ t ∈ T.target := hγ.continuousAt.eventually (by
    rw [hγ0]
    exact T.open_target.mem_nhds (T.map_source hAT))
  have hc : ContinuousAt (fun t => T.symm (γ t)) 0 := by
    refine ContinuousAt.comp ?_ hγ.continuousAt
    rw [hγ0]
    exact T.continuousAt_symm (T.map_source hAT)
  have h0 : T.symm (γ 0) = A := by rw [hγ0, T.left_inv hAT]
  have hΦ : ContinuousAt (fun B => (fderiv ℂ g B (mulRows M B)).2 j) A := by
    have h1 : ContinuousAt (fderiv ℂ g) A :=
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hAU)
    exact (continuous_apply j).continuousAt.comp
      (h1.clm_apply (continuous_mulRows M).continuousAt).snd
  have hlim : Tendsto (fun t => (fderiv ℂ g (T.symm (γ t)) (mulRows M (T.symm (γ t)))).2 j)
      (𝓝[≠] 0) (𝓝 ((fderiv ℂ g A (mulRows M A)).2 j)) := by
    have h1 : ContinuousAt (fun B => (fderiv ℂ g B (mulRows M B)).2 j) (T.symm (γ 0)) := by
      rwa [h0]
    have h2 := (ContinuousAt.comp (f := fun t => T.symm (γ t)) h1 hc).tendsto
    simp only [Function.comp_def, h0] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ k, k ≠ j → (g A).2 k + t ≠ 0 := eventually_all.2 fun k => by
    by_cases hk : (g A).2 k = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      rw [hk, zero_add]
      exact ht
    · have hc : ContinuousAt (fun t : ℂ => (g A).2 k + t) 0 := by fun_prop
      exact ((hc.eventually_ne (by simpa using hk)).filter_mono nhdsWithin_le_nhds).mono
        fun t ht _ => ht
  filter_upwards [hne, hγT.filter_mono nhdsWithin_le_nhds] with t ht htT
  have hgt : g (T.symm (γ t)) = (γ t).1 := by
    have := congrArg Prod.fst (T.right_inv htT)
    rwa [hT] at this
  refine (fderiv_mulRows_snd_of_ne hU hg hDU (hTU (T.map_target htT)) ?_ ?_ ?_ M).symm
  · rw [hgt]
  · rw [hgt]
    simp [γ]
  · intro k hk
    rw [hgt]
    simpa [γ, hk] using ht k hk

end FurtherNotions.DeligneWeight
