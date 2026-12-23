import Canon.CobordismSingularities.Proofs.Excision.BandFibres
import Canon.CobordismSingularities.Proofs.Generic.ImmersedSlices

/-!
# Immersed models of configurations with a band

Over compact times let the collars of the strata below the top be narrow and that of the top be
the whole band.  Off the band, and near the wall, the strata are stratified and give immersed
pieces.  In the rest of the band feature and time see of a stratum just its point of the collar,
so countably many slices transverse to the fibres over the collar are immersed and meet all of
them, and their tangent vectors lift to each point of the fibre.

## Main results

* `CobordismSingularities.Excision.isStratified_offBand`: the strata off the band.
* `CobordismSingularities.Excision.hasImmersedModels_bandStrata`: models from fibres over the
  collar.
* `CobordismSingularities.Excision.exists_bandModels`: the members have immersed models.
-/

open Set Filter Module Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Generic
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow CobordismLow.Generic

variable {n k M : ℕ}

/-- The points whose top radial squared is beyond one or below `τ`. -/
def offBand (h0 : 0 < M) (τ : ℝ) : Set ((Fin M → ℝ) × (Fin n → ℝ)) :=
  {z | 1 < z.1 ⟨0, h0⟩ ^ 2 ∨ z.1 ⟨0, h0⟩ ^ 2 < τ}

/-- The points off the band form an open set. -/
theorem isOpen_offBand (h0 : 0 < M) (τ : ℝ) : IsOpen (offBand (n := n) h0 τ) :=
  have h : Continuous fun z : (Fin M → ℝ) × (Fin n → ℝ) ↦ z.1 ⟨0, h0⟩ ^ 2 :=
    ((continuous_apply _).comp continuous_fst).pow 2
  (isOpen_lt continuous_const h).union (isOpen_lt h continuous_const)

/-- The levels up to `k` cut to the points off the band. -/
def cutBand (h0 : 0 < M) (τ : ℝ) (A : ℕ → Set ((Fin M → ℝ) × (Fin n → ℝ))) (k j : ℕ) :
    Set ((Fin M → ℝ) × (Fin n → ℝ)) :=
  if j ≤ k then offBand h0 τ ∩ A j else A j

/-- The cut levels lie in the levels. -/
theorem cutBand_subset (h0 : 0 < M) (τ : ℝ) (A : ℕ → Set ((Fin M → ℝ) × (Fin n → ℝ))) (k j : ℕ) :
    cutBand h0 τ A k j ⊆ A j := by
  unfold cutBand
  split
  exacts [inter_subset_right, subset_rfl]

/-- Cutting leaves the tangent vectors. -/
theorem tangentSpan_cutBand (h0 : 0 < M) (τ : ℝ) (A : ℕ → Set ((Fin M → ℝ) × (Fin n → ℝ))) {j : ℕ}
    {z : (Fin M → ℝ) × (Fin n → ℝ)} (hz : z ∈ cutBand h0 τ A k j) :
    tangentSpan (cutBand h0 τ A k j) z = tangentSpan (A j) z := by
  unfold cutBand at hz ⊢
  split_ifs at hz ⊢ <;> [skip; rfl]
  rw [tangentSpan, tangentSpan, inter_comm,
    tangentConeAt_inter_nhds ((isOpen_offBand h0 τ).mem_nhds hz.1)]

/-- **Off the band the strata are stratified** for the band of the top wide up to one, if they are
for a band of width `τ`. -/
theorem isStratified_offBand (h0 : 0 < M) {τ : ℝ} {e : ℕ → ℝ}
    {A : ℕ → Set ((Fin M → ℝ) × (Fin n → ℝ))}
    (hA : IsStratified (k + 1) (Function.update e (k + 1) τ) A) (he : e (k + 1) = 1) :
    IsStratified (k + 1) e (cutBand h0 τ A k) where
  isSubmanifold j hj := by
    unfold cutBand
    split
    exacts [isSubmanifold_inter_isOpen (hA.isSubmanifold j hj) (isOpen_offBand h0 τ),
      hA.isSubmanifold j hj]
  support j hj z hz := hA.support j hj z (cutBand_subset h0 τ A k j hz)
  signFlip_mem j hj z hz sg hsg := by
    have hmem := hA.signFlip_mem j hj z (cutBand_subset h0 τ A k j hz) sg hsg
    unfold cutBand at hz ⊢
    split_ifs at hz ⊢ <;> [skip; exact hmem]
    refine ⟨?_, hmem⟩
    have hsq : (signFlip n sg z).1 ⟨0, h0⟩ ^ 2 = z.1 ⟨0, h0⟩ ^ 2 := by
      rcases (hsg ⟨0, h0⟩).1 with h | h <;> simp [h]
    show 1 < _ ∨ _ < τ
    rw [hsq]
    exact hz.1
  levelProj_mem j i hji hik z hz ρ hρ hze := by
    have hzA := cutBand_subset h0 τ A k j hz
    have hj : j ≤ k := by omega
    have hoff : z ∈ offBand h0 τ := by
      rw [cutBand, if_pos hj] at hz
      exact hz.1
    rcases lt_or_eq_of_le hik with hi | rfl
    · obtain ⟨hP, hlift⟩ := hA.levelProj_mem j i hji hik z hzA ρ hρ
        (by rwa [Function.update_of_ne (show i ≠ k + 1 by omega)])
      have hmem : levelProj (k + 1) M n i z ∈ cutBand h0 τ A k i := by
        rw [cutBand, if_pos (show i ≤ k by omega)]
        refine ⟨?_, hP⟩
        have hlev : InLevel (k + 1) i ((⟨0, h0⟩ : Fin M) : ℕ) := Or.inl ⟨by simp, by simp; omega⟩
        simpa [offBand, hlev] using hoff
      exact ⟨hmem, fun u hu r ↦ by
        rw [tangentSpan_cutBand h0 τ A hmem] at hu
        rw [tangentSpan_cutBand h0 τ A hz]
        exact hlift u hu r⟩
    · obtain rfl : ρ = ⟨0, h0⟩ := Fin.ext (hρ.trans (Nat.sub_self _))
      rw [he] at hze
      obtain ⟨hP, hlift⟩ := hA.levelProj_mem j (k + 1) hji hik z hzA _ hρ (by
        rw [Function.update_self]
        exact (hoff.resolve_left (not_lt.2 hze)).le)
      have hmem : levelProj (k + 1) M n (k + 1) z ∈ cutBand h0 τ A k (k + 1) := by
        rwa [cutBand, if_neg (show ¬ k + 1 ≤ k by omega)]
      exact ⟨hmem, fun u hu r ↦ by
        rw [tangentSpan_cutBand h0 τ A hmem] at hu
        rw [tangentSpan_cutBand h0 τ A hz]
        exact hlift u hu r⟩

/-- In the band feature and time depend only on the point of the collar. -/
theorem timedFeature_eq_of_collarKeep {d e : ℕ → ℝ} (h0 : 0 < M) (he : e (k + 1) = 1)
    {y z : (Fin M → ℝ) × (Fin n → ℝ)} (h : collarKeep k M n y = collarKeep k M n z)
    (hz : z.1 ⟨0, h0⟩ ^ 2 ≤ 1) :
    timedFeature (k + 1) d e M n y = timedFeature (k + 1) d e M n z := by
  have hcoord : ∀ p : Fin M, (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p → y.1 p = z.1 p :=
    fun p hp ↦ by
      simpa [collarKeep_fst, hp] using congrFun (congrArg Prod.fst h :) p
  have h₀ : y.1 ⟨0, h0⟩ = z.1 ⟨0, h0⟩ := hcoord _ (Or.inl rfl)
  refine timedFeature_eq_of_collar (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) (by rw [he]; exact one_pos)
    (ρ := ⟨0, h0⟩) (Nat.sub_self _).symm ?_ (by rw [he, h₀]; exact hz) (by rw [he]; exact hz)
    (by rw [h₀])
  refine Prod.ext (funext fun p ↦ ?_) (congrArg Prod.snd h :)
  rw [levelProj_fst, levelProj_fst]
  split
  · next hp => exact hcoord p (Or.inr hp)
  · rfl

/-- In the band the derivative of feature and time depends only on the projection to the
collar. -/
theorem fderiv_timedFeature_eq_of_collarKeep {d e : ℕ → ℝ} (h0 : 0 < M)
    (hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i) (he : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < e i)
    (he₁ : e (k + 1) = 1) {y z u w : (Fin M → ℝ) × (Fin n → ℝ)}
    (h : collarKeep k M n y = collarKeep k M n z) (hz : z.1 ⟨0, h0⟩ ^ 2 ≤ 1)
    (hz₀ : z.1 ⟨0, h0⟩ ≠ 0) (huw : collarKeep k M n u = collarKeep k M n w) :
    fderiv ℝ (timedFeature (k + 1) d e M n) y u = fderiv ℝ (timedFeature (k + 1) d e M n) z w := by
  -- the side of the lines inside the band
  set r := z.1 ⟨0, h0⟩
  set b := w.1 ⟨0, h0⟩
  let S : Set ℝ := if r * b ≤ 0 then Ici 0 else Iic 0
  have hS : UniqueDiffWithinAt ℝ S 0 := by
    simp only [S]
    split
    exacts [uniqueDiffWithinAt_Ici 0, uniqueDiffWithinAt_Iic 0]
  have hsmall : ∀ᶠ t in 𝓝[S] (0 : ℝ), (r + t * b) ^ 2 ≤ 1 := by
    have hc : Tendsto (fun t : ℝ ↦ r * (r + t * b)) (𝓝[S] 0) (𝓝 (r * r)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h' : Continuous fun t : ℝ ↦ r * (r + t * b) := by fun_prop
      simpa using h'.tendsto 0
    filter_upwards [hc (eventually_gt_nhds (mul_self_pos.2 hz₀)), self_mem_nhdsWithin]
      with t ht htS
    have ht : 0 < r * (r + t * b) := ht
    have htb : r * (t * b) ≤ 0 := by
      simp only [S] at htS
      split at htS
      · next hrb => nlinarith [mem_Ici.1 htS]
      · next hrb => nlinarith [mem_Iic.1 htS, not_le.1 hrb]
    nlinarith [sq_nonneg (r * (t * b)), hz, mul_self_pos.2 hz₀]
  refine fderiv_timedFeature_eq_of_lines hd he hS (hsmall.mono fun t ht ↦ ?_)
    (timedFeature_eq_of_collarKeep h0 he₁ h hz)
  refine timedFeature_eq_of_collarKeep h0 he₁ (by simp [map_add, map_smul, h, huw]) ?_
  simpa [r, b] using ht

/-- Feature and time see the whole projection to the collar at band points above the plateau. -/
theorem collarKeep_eq_zero_of_fderiv {d e : ℕ → ℝ} (h0 : 0 < M)
    (hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 (k + 1), d i ≤ e i)
    (he₁ : e (k + 1) = 1) {z u : (Fin M → ℝ) × (Fin n → ℝ)} (hz : z.1 ⟨0, h0⟩ ^ 2 ≤ 1)
    (hzd : d (k + 1) < z.1 ⟨0, h0⟩ ^ 2)
    (hu : fderiv ℝ (timedFeature (k + 1) d e M n) z u = 0) : collarKeep k M n u = 0 := by
  have he : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < e i := fun i hi ↦ (hd i hi).trans_le (hde i hi)
  have hk1 : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hz₀ : z.1 ⟨0, h0⟩ ≠ 0 := fun h ↦ by
    rw [h] at hzd
    linarith [hd _ hk1]
  set sg := foldSigns (k + 1) z.1
  have hsg : IsRadialSigns (k + 1) sg := isRadialSigns_foldSigns z.1
  have hinv := signFlip_signFlip (n := n) hsg
  set z' := collarKeep k M n (signFlip n sg z) with hz'
  set u' := collarKeep k M n (signFlip n sg u) with hu'
  have hsq : (signFlip n sg z).1 ⟨0, h0⟩ ^ 2 = z.1 ⟨0, h0⟩ ^ 2 := by
    rcases (hsg ⟨0, h0⟩).1 with h | h <;> simp [h]
  have hflip : fderiv ℝ (timedFeature (k + 1) d e M n) (signFlip n sg z) (signFlip n sg u) =
      fderiv ℝ (timedFeature (k + 1) d e M n) z u :=
    fderiv_timedFeature_eq_of_lines hd he (s := univ) uniqueDiffWithinAt_univ
      (Eventually.of_forall fun t ↦ by
        rw [← map_smul, ← map_add, timedFeature_signFlip hsg])
      (timedFeature_signFlip hsg z)
  have hkeep : fderiv ℝ (timedFeature (k + 1) d e M n) z' u' = 0 := by
    rw [fderiv_timedFeature_eq_of_collarKeep h0 hd he he₁ (collarKeep_collarKeep _)
      (hsq ▸ hz) (fun h ↦ hz₀ (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hsq, h]; ring)))
      (collarKeep_collarKeep _), hflip, hu]
  let S : Set ℕ := {p | InLevel (k + 1) (k + 1) p ∨ p = k + 1 - (k + 1)}
  have hS : ∀ (v : (Fin M → ℝ) × (Fin n → ℝ)) (p : Fin M), (p : ℕ) ∉ S →
      (collarKeep k M n v).1 p = 0 := fun v p hp ↦ by
    rw [collarKeep_fst, if_neg]
    rintro (h | h)
    · exact hp (Or.inr (h.trans (Nat.sub_self _).symm))
    · exact hp (Or.inl h)
  have h := eq_zero_of_fderiv_timedFeature hd he (S := S) (y := z') (u := u') ?_ (hS _) hkeep
  · rw [hu', collarKeep_signFlip] at h
    rw [← hinv (collarKeep k M n u), h, map_zero]
  refine mem_orthantPiece hd hde S (fun p hp ↦ hp.imp id fun e' ↦ ⟨e', hk1⟩) (fun p hp ↦ ?_)
    (hS _) (fun _ _ ↦ ?_) (fun l hl hlk ↦ by omega)
  · rw [hz', collarKeep_fst]
    split
    exacts [by simpa [sg] using foldSigns_mul_nonneg z.1 hp, le_rfl]
  · have hval : extendZero M (squareFin (k + 1) M z'.1) (k + 1 - (k + 1)) =
        (signFlip n sg z).1 ⟨0, h0⟩ ^ 2 := by
      simp [extendZero, squareFin, h0, hz']
    rw [hval, hsq]
    exact hzd

variable {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- A fibre of dimension `k - j` in a manifold of dimension `n - j` leaves the projection to the
collar no tangent vectors beyond a space of dimension `n - k`. -/
theorem map_collarKeep_eq_of_fibre {A : Set ((Fin M → ℝ) × (Fin n → ℝ))} {j : ℕ} (hj : j ≤ k)
    (hk : k < n) (hA : IsSubmanifold (n - j) A) {y : (Fin M → ℝ) × (Fin n → ℝ)} (hy : y ∈ A)
    {γ : (Fin (k - j) → ℝ) → (Fin M → ℝ) × (Fin n → ℝ)}
    {γ' : (Fin (k - j) → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ)} (hγ₀ : γ 0 = y)
    (hγ'inj : Function.Injective γ') (hγ : HasStrictFDerivAt γ γ' 0)
    (hγA : ∀ᶠ u in 𝓝 0, γ u ∈ A ∧ collarKeep k M n (γ u) = collarKeep k M n y)
    {Q : Submodule ℝ ((Fin M → ℝ) × (Fin n → ℝ))} (hQ : finrank ℝ Q = n - k)
    (hQle : Q ≤ (tangentSpan A y).map (collarKeep k M n).toLinearMap) :
    (tangentSpan A y).map (collarKeep k M n).toLinearMap = Q := by
  set T := tangentSpan A y
  set P := T ⊓ LinearMap.ker (collarKeep k M n).toLinearMap
  have hle : LinearMap.range γ'.toLinearMap ≤ P := by
    rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨O, hO, hOo, hO₀⟩ := eventually_nhds_iff.1 hγA
      have h := hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := O)
        (show u ∈ tangentConeAt ℝ O 0 by
          rw [tangentConeAt_of_mem_nhds (hOo.mem_nhds hO₀)]
          trivial)
      rw [hγ₀] at h
      exact Submodule.subset_span (tangentConeAt_mono (show γ '' O ⊆ A from
        image_subset_iff.2 fun q hq ↦ (hO q hq).1) h)
    · have h : HasFDerivAt (fun q ↦ collarKeep k M n (γ q))
          (0 : (Fin (k - j) → ℝ) →L[ℝ] _) 0 :=
        (hasFDerivAt_const (collarKeep k M n y) 0).congr_of_eventuallyEq
          (hγA.mono fun q hq ↦ hq.2)
      exact DFunLike.congr_fun
        (((collarKeep k M n).hasFDerivAt.comp 0 hγ.hasFDerivAt).unique h) u
  have h₁ := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hγ'inj, finrank_fin_fun] at h₁
  have h₂ := Submodule.finrank_mono hQle
  rw [hQ] at h₂
  have h₃ := LinearMap.finrank_range_add_finrank_ker
    ((collarKeep k M n).toLinearMap ∘ₗ T.subtype)
  have hker : Submodule.map T.subtype
      (LinearMap.ker ((collarKeep k M n).toLinearMap ∘ₗ T.subtype)) = P := by
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
  rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.finrank_map_subtype_eq T
    (LinearMap.ker ((collarKeep k M n).toLinearMap ∘ₗ T.subtype)), hker,
    finrank_tangentSpan hA hy] at h₃
  exact (Submodule.eq_of_le_of_finrank_le hQle (by omega)).symm

/-- **Models from fibres over the collar.** When the strata below the band width are stratified
and, in the band, those up to codimension `k` contain manifolds of dimension `k - j` over the
points of the collar and project their tangent spaces onto spaces of dimension `n - k`, a member
has immersed models for the feature with the whole band at the top. -/
theorem hasImmersedModels_bandStrata {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hst : ∀ β, HasStrata σ β) (hk : k < n) (hkM : k + 1 ≤ M) (h0 : 0 < M) {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i) (hde' : ∀ i ∈ Finset.Icc 1 (k + 1), d i ≤ e i)
    (he₁ : e (k + 1) = 1) {τ : ℝ} (hτ₀ : 0 < τ) (hdτ : d (k + 1) < τ) {W : Set (Fin n → ℝ)}
    {s : Canon.TopologicalSimplex a.len}
    (hA : IsStratified (k + 1) (Function.update e (k + 1) τ) (configStratum (M := M) σ W s))
    (hfib : ∀ j ≤ k, ∀ z ∈ configStratum (M := M) σ W s j, z.1 ⟨0, h0⟩ ^ 2 ≤ 1 →
      ∃ (γ : (Fin (k - j) → ℝ) → (Fin M → ℝ) × (Fin n → ℝ))
        (γ' : (Fin (k - j) → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ)),
        Function.Injective γ' ∧ HasStrictFDerivAt γ γ' 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ configStratum σ W s j ∧
          collarKeep k M n (γ u) = collarKeep k M n z)
    (htan : ∀ j ≤ k, ∀ z ∈ configStratum (M := M) σ W s j, z.1 ⟨0, h0⟩ ^ 2 ≤ 1 →
      ∃ Q : Submodule ℝ ((Fin M → ℝ) × (Fin n → ℝ)), finrank ℝ Q = n - k ∧
        ∀ y ∈ configStratum σ W s j, collarKeep k M n y = collarKeep k M n z →
          (tangentSpan (configStratum σ W s j) y).map (collarKeep k M n).toLinearMap = Q) :
    HasImmersedModels (configFeature (k + 1) d e n M)
      {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} := by
  have he : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < e i := fun i hi ↦ (hd i hi).trans_le (hde' i hi)
  set A := configStratum (M := M) σ W s with hAdef
  have hA' := isStratified_offBand h0 hA he₁
  -- slices in the band
  let B : ℕ → Set ((Fin M → ℝ) × (Fin n → ℝ)) := fun j ↦
    A j ∩ {z | τ ≤ z.1 ⟨0, h0⟩ ^ 2 ∧ z.1 ⟨0, h0⟩ ^ 2 ≤ 1}
  have hBkeep : ∀ j, ∀ z ∈ B j, ∀ y ∈ A j, collarKeep k M n y = collarKeep k M n z → y ∈ B j := by
    intro j z hz y hy h
    have h₀ : y.1 ⟨0, h0⟩ = z.1 ⟨0, h0⟩ := by
      simpa using congrFun (congrArg Prod.fst h :) ⟨0, h0⟩
    refine ⟨hy, ?_⟩
    show _ ∧ _
    rw [h₀]
    exact hz.2
  have hdim : ∀ j ≤ k, ∀ z ∈ B j,
      finrank ℝ (tangentSpan (A j) z ⊓ LinearMap.ker (collarKeep k M n).toLinearMap :
          Submodule ℝ ((Fin M → ℝ) × (Fin n → ℝ))) = k - j := by
    intro j hj z hz
    obtain ⟨Q, hQ, hQeq⟩ := htan j hj z hz.1 hz.2.2
    set T := tangentSpan (A j) z
    have hT : finrank ℝ T = n - j := finrank_tangentSpan (hA.isSubmanifold j (by omega)) hz.1
    have h := LinearMap.finrank_range_add_finrank_ker
      ((collarKeep k M n).toLinearMap ∘ₗ T.subtype)
    have hker : Submodule.map T.subtype
        (LinearMap.ker ((collarKeep k M n).toLinearMap ∘ₗ T.subtype)) =
          T ⊓ LinearMap.ker (collarKeep k M n).toLinearMap := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
    rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.finrank_map_subtype_eq T
      (LinearMap.ker ((collarKeep k M n).toLinearMap ∘ₗ T.subtype)), hker, hQeq z hz.1 rfl, hQ,
      hT] at h
    omega
  have hslices := fun j : Fin (k + 1) ↦ exists_slices (r := k - (j : ℕ))
    (hA.isSubmanifold j (by omega)) (collarKeep k M n) (B := B j) inter_subset_left (hBkeep j)
    (hdim j (by omega)) fun z hz ↦ hfib j (by omega) z hz.1 hz.2.2
  choose S hS hmeet using hslices
  have := fun j ↦ (hS j).to_subtype
  refine hasImmersedModels_of_cover hst hk hd he (ι := (Fin (k + 2) × Bool) ⊕ Σ j, S j)
    (Sum.elim (stratumDim (k + 1) M n) fun q ↦ n - (q.1 : ℕ) - (k - (q.1 : ℕ)))
    (Sum.elim (stratumPiece (k + 1) (cutBand h0 τ A k))
      fun q ↦ submersiveLevel (A q.1) q.2.1.1 q.2.1.2)
    (Sum.forall.2 ⟨fun p ↦ stratumDim_le hk p, fun q ↦ by simp only [Sum.elim_inr]; omega⟩)
    (Sum.forall.2 ⟨fun p ↦ hA'.isSubmanifold_stratumPiece p,
      fun q ↦ isSubmanifold_submersiveLevel (hA.isSubmanifold q.1 (by omega)) _ _⟩)
    fun j hj z hz ↦ ?_
  by_cases hcut : z ∈ cutBand h0 τ A k j
  · obtain ⟨p, y, hy, himm, heq, hlift⟩ := hA'.exists_piece hkM hd hde' hj hcut
    refine ⟨Sum.inl p, y, hy, himm, heq, fun u hu ↦ ?_⟩
    obtain ⟨w, hw, hw'⟩ := hlift u hu
    exact ⟨w, tangentSpan_cutBand h0 τ A hcut ▸ hw, hw'⟩
  have hjk : j ≤ k := by
    by_contra h
    exact hcut (by rw [cutBand, if_neg h]; exact hz)
  rw [cutBand, if_pos hjk] at hcut
  have hband : z ∈ B j := by
    refine ⟨hz, ?_⟩
    by_contra h
    refine hcut ⟨?_, hz⟩
    rcases not_and_or.1 h with h | h
    exacts [Or.inr (not_le.1 h), Or.inl (not_le.1 h)]
  obtain ⟨x, hxS, y, hy, hyz, hinj⟩ := hmeet ⟨j, by omega⟩ z hband
  obtain ⟨hyA, hy₀, hy₁⟩ := hBkeep j z hband y hy.1 hyz
  have hne : ∀ w ∈ B j, w.1 ⟨0, h0⟩ ≠ 0 := fun w hw h ↦ by
    have := hw.2.1
    rw [h] at this
    linarith
  refine ⟨Sum.inr ⟨⟨j, by omega⟩, x, hxS⟩, y, hy, fun u hu hu₀ ↦ ?_,
    timedFeature_eq_of_collarKeep h0 he₁ hyz hband.2.2, fun u hu ↦ ?_⟩
  · obtain ⟨huA, huψ⟩ := mem_tangentSpan_of_submersiveLevel hy hu
    exact hinj u huA
      (collarKeep_eq_zero_of_fderiv h0 hd hde' he₁ hy₁ (hdτ.trans_le hy₀) hu₀) huψ
  · obtain ⟨huA, -⟩ := mem_tangentSpan_of_submersiveLevel hy hu
    obtain ⟨Q, -, hQ⟩ := htan j hjk z hband.1 hband.2.2
    have hmem : collarKeep k M n u ∈
        (tangentSpan (A j) z).map (collarKeep k M n).toLinearMap := by
      rw [hQ z hz rfl, ← hQ y hyA hyz]
      exact Submodule.mem_map_of_mem huA
    obtain ⟨w, hw, hwu⟩ := hmem
    exact ⟨w, hw, (congrArg Prod.snd hwu :),
      (fderiv_timedFeature_eq_of_collarKeep h0 hd he he₁ hyz hband.2.2 (hne z hband)
        hwu.symm).symm⟩

/-- **Immersed models with a band.** Over windows in a compact set of times and parameters in the
box the members of a configuration with a band have immersed models for the feature with small
widths below the top and the whole band at the top. -/
theorem exists_bandModels (hk : k < n) (hlink : ∀ x, X.IsLink (Fin.last k) x)
    {σ : StructuredFamily (fieldStructure (bandType X)) m K a} (hb : IsBand σ)
    (hc : IsConfig (forgetBand σ)) (hkM : k + 1 ≤ M) (hN : IsChartBound σ.family (n + 2 + M))
    {Kt : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hK : IsCompact Kt)
    (hKbox : Kt ⊆ σ.family.intervals.box) :
    ∃ e₀ > 0, ∀ d e : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 k, 0 < d i ∧ d i ≤ e i ∧ e i < e₀) →
      0 < d (k + 1) → d (k + 1) < e₀ → e (k + 1) = 1 →
      ∀ s (W : Set (Fin n → ℝ)), IsOpen W → (∀ t ∈ W, (t, s) ∈ Kt) →
        HasImmersedModels (configFeature (k + 1) d e n M)
          {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} := by
  obtain ⟨c, hc₀, hcol⟩ := exists_uniform_collar (σ := forgetBand σ) hc hK hKbox
  set τ := min (c ^ 2) 1 / 2 with hτ
  have hτ₀ : 0 < τ := half_pos (lt_min (pow_pos hc₀ 2) one_pos)
  have hτc : τ < c ^ 2 := (half_lt_self (lt_min (pow_pos hc₀ 2) one_pos)).trans_le (min_le_left _ _)
  have hτ₁ : τ < 1 := (half_lt_self (lt_min (pow_pos hc₀ 2) one_pos)).trans_le (min_le_right _ _)
  refine ⟨τ, hτ₀, fun d e hde hdtop hdτ he₁ s W hW hWK ↦ ?_⟩
  have h0 : 0 < M := by omega
  have hIcc : ∀ i ∈ Finset.Icc 1 (k + 1), i = k + 1 ∨ i ∈ Finset.Icc 1 k := fun i hi ↦ by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hi
    exact (eq_or_lt_of_le h₂).imp id fun h ↦ Finset.mem_Icc.2 ⟨h₁, by omega⟩
  have hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i := fun i hi ↦
    (hIcc i hi).elim (· ▸ hdtop) fun h ↦ (hde i h).1
  have hde' : ∀ i ∈ Finset.Icc 1 (k + 1), d i ≤ e i := fun i hi ↦
    (hIcc i hi).elim (fun h ↦ by rw [h, he₁]; linarith) fun h ↦ (hde i h).2.1
  have hA : IsStratified (k + 1) (Function.update e (k + 1) τ)
      (configStratum (M := M) (forgetBand σ) W s) :=
    isStratified_configStratum hc.hasStrata hk hN hW hc₀
      (HasExactCollar.shifted hc.hasStrata fun i β z hzW hzs hzi hzc ↦ hcol i β z
        (show (z.1.1.2, z.1.2) ∈ Kt by rw [hzs]; exact hWK _ hzW) hzi hzc)
      fun i hi ↦ by
        rcases hIcc i hi with rfl | h
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (by have := Finset.mem_Icc.1 h; omega)]
          exact (hde i h).2.2.trans hτc
  exact hasImmersedModels_bandStrata hc.hasStrata hk hkM h0 hd hde' he₁ hτ₀ hdτ hA
    (fun j hj z hz hr ↦
      let ⟨γ, γ', _, h⟩ := exists_bandFibre hb hc hk hN hlink hj h0 hz hr
      ⟨γ, γ', h⟩)
    fun j hj z hz hr ↦ by
      obtain ⟨Q, hQ, hQle⟩ := exists_collar_tangents hb hc hk hN hlink hW hj h0 hz hr
      refine ⟨Q, hQ, fun y hy hyz ↦ ?_⟩
      have h₀ : y.1 ⟨0, h0⟩ = z.1 ⟨0, h0⟩ := by
        simpa using congrFun (congrArg Prod.fst hyz :) ⟨0, h0⟩
      obtain ⟨γ, γ', hγ₀, hγ'inj, hγ, hγA⟩ :=
        exists_bandFibre hb hc hk hN hlink hj h0 hy (by rwa [h₀])
      exact map_collarKeep_eq_of_fibre hj hk (hA.isSubmanifold j (by omega)) hy hγ₀ hγ'inj hγ
        hγA hQ (hQle y hy hyz)

end CobordismSingularities.Excision
