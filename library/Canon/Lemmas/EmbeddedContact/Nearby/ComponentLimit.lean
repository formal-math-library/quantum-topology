/-
Components of holomorphic currents that have a limit have a limit.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Counts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnds

/-!
# Limits of components

Let sets tend to a current with one level, and let them contain holomorphic curves with different
ends.  Then a subsequence of the curves tends to a current at the same heights: at all other heights
the sets tend to cylinders, and so the curves cannot lose action there.

## Main results

* `EmbeddedContact.IsTamedCurrent.support_subset_of_tendstoCurve`: the limit of parts of the sets
  consists of components of the limit of the sets.
* `EmbeddedContact.IsNearSequence.exists_tendstoCurrent`: the limit of the curves.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {v : ℕ → Parametrisation M} {p m P N : Set M →₀ ℕ}
  {𝒟 𝒟' : Set (ℝ × M) →₀ ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

/-- **Limits of parts**: if sets that tend to a current contain sets that tend to another one, at
the same heights, then all components of this one are components of the first one. -/
theorem IsTamedCurrent.support_subset_of_tendstoCurve {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : IsTamedCurrent α X p m 𝒟')
    (h𝒟 : ∀ S ∈ 𝒟.support, ∃ u : Parametrisation M, u.IsTamedCurve α X ∧ u.image = S)
    {W : ℕ → Set (ℝ × M)} {b : ℕ → (ℂ → ℝ × M) → ℤ} (hb : ∀ n, IsDiscCount (W n) (b n))
    (hW : TendstoCurve α X univ W b a (currentWeight 𝒟'))
    (hZ : TendstoCurve α X univ Z c a (currentWeight 𝒟)) (hWZ : ∀ n, W n ⊆ Z n) :
    𝒟'.support ⊆ 𝒟.support := h.support_subset hα hX h𝒟 fun x hx => by
  by_contra! h₁
  have h₂ : IsClosed (⋃ T ∈ 𝒟.support, T) := 𝒟.support.finite_toSet.isClosed_biUnion fun T hT => by
    obtain ⟨u, hu, rfl⟩ := h𝒟 T hT
    exact hu.isClosed_image hα
  obtain ⟨K, hKx, hK𝒟, hK⟩ := local_compact_nhds (h₂.isOpen_compl.mem_nhds (x := x) fun h₃ => by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 h₃
    exact h₁ T hT hxT)
  obtain ⟨n, h₃, q, hq, h₄⟩ := ((hZ.eventually_notMem K hK (subset_univ K) fun q hq =>
    by_contra fun h₃ => by
      obtain ⟨T, hT, hqT⟩ := currentWeight_ne_zero_iff.1 h₃
      exact hK𝒟 hq (mem_iUnion₂.2 ⟨T, hT, hqT⟩)).and
        (h.eventually_exists_mem hα hX he hb hW hx hKx)).exists
  exact h₃ q hq (hWZ n h₄)

/-- **Components** of currents that have a limit have a limit. -/
theorem IsNearSequence.exists_tendstoCurrent (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hs : IsNearSequence o α J L α' X') (h : IsBrokenLimit α (complexStructure α J) Z c (k := 1)
      (fun n _ => a n) (fun _ => 𝒟) ![m, p])
    (hv : ∀ n, (v n).IsTamedCurve (α' n) (X' n) ∧ (v n).HasEnds (α' n) P N ∧ (v n).image ⊆ Z n)
    (hPN : P ≠ N) (hPo : IsOrbitSet α P) (hP : action α P < L) :
    ∃ (χ : ℕ → ℕ) (𝒟' : Set (ℝ × M) →₀ ℕ), StrictMono χ ∧ 𝒟'.support ⊆ 𝒟.support ∧
      TendstoCurrent α J (α' ∘ χ) (X' ∘ χ) (fun n => (v (χ n)).shift (-a (χ n))) P N 𝒟' := by
  have hX := isTamedStructure_complexStructure hα hJ
  -- a broken limit of the curves
  obtain ⟨c₁, χ₁, l, b, 𝒟₁, r, hc₁, hχ₁, hr₀, hr₁, h₁, -⟩ := IsTamedCurrent.exists_isBrokenLimit he
    hα hn hX hs.isContactForm hs.isTamedStructure hs.toTendstoStructure hs.isReebOrbit_iff hPo hP
    fun n => (hv n).1.isTamedCurrent_single (hv n).2.1
  choose c₂ hc₂ hc₂' using fun n => exists_isIntersectionCount (hs.isContactForm n) he (hv n).1
  have hZ (n : ℕ) : {x | currentWeight (.single (v n).image 1) x ≠ 0} = (v n).image := by
    ext x
    simp [currentWeight_ne_zero_iff]
  simp only [hZ] at h₁
  have h₂ : IsBrokenLimit α (complexStructure α J) (fun n => (v (χ₁ n)).image) (c₂ ∘ χ₁) b 𝒟₁ r :=
    h₁.congr_count fun n D hD hb => (hc₂ (χ₁ n)).eq_of_forall_notMem (hs.isContactForm _) he
      (hv _).1 ((hc₁ _).isIntersectionCount (hs.isTamedStructure _).toIsInvariantStructure (hv _).1)
      hD hb
  -- no level is far from the given heights
  obtain ⟨t, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq fun n (i : Fin l) =>
    ((b n i - a (χ₁ n) : ℝ) : EReal)
  rw [tendsto_pi_nhds] at ht
  have h₃ (i : Fin l) (j : Fin 2) (h₃ : TendstoCurve α (complexStructure α J) univ (Z ∘ χ₁ ∘ φ)
      (c ∘ χ₁ ∘ φ) (fun n => b (φ n) i) (cylinderWeight (![m, p] j))) : False := by
    have hq (S : Set (ℝ × M)) (hS : S ∈ (cylinderCurrent (![m, p] j)).support) :
        ∃ C ∈ reebOrbits α, S = univ ×ˢ C := by
      classical
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hS)
      refine ⟨C, ?_, rfl⟩
      have hpm := (h.isTamedCurrent 0).isOrbitSet
      fin_cases j
      exacts [hpm.2 C hC, hpm.1 C hC]
    rw [← funext (currentWeight_cylinderCurrent _)] at h₃
    have h₄ := (h₂.isTamedCurrent i).support_subset_of_tendstoCurve hα hX he (fun S hS => by
      obtain ⟨C, ⟨γ, T, hγ, rfl⟩, rfl⟩ := hq S hS
      obtain ⟨h₄, h₅, -⟩ := isCurve_orbitCylinder hα hJ hγ
      exact ⟨_, h₄.isTamedCurve hα hJ, h₅⟩)
      (fun n => hc₂' (χ₁ (φ n))) ((h₂.tendstoCurve i).comp hφ) h₃ fun n => (hv _).2.2
    exact (h₂.action_lt i).ne (by
      rw [(h₂.isTamedCurrent i).eq_of_forall_cylinder hα hX fun S hS => hq S (h₄ hS)])
  have h₄ (i : Fin l) : ∃ s : ℝ, Tendsto (fun n => b (φ n) i - a (χ₁ (φ n))) atTop (𝓝 s) := by
    have h₄ := ht i
    induction h₅ : t i with
    | bot =>
      rw [h₅] at h₄
      refine (h₃ i 0 (h.tendstoCurve_between (χ₁ ∘ φ) _ 0 (hχ₁.comp hφ)
        (fun i hi => absurd hi (Fin.not_lt_zero _)) fun _ _ => ?_)).elim
      exact (tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 h₄)).congr
        fun n => neg_sub _ _
    | top =>
      rw [h₅] at h₄
      refine (h₃ i 1 (h.tendstoCurve_between (χ₁ ∘ φ) _ 1 (hχ₁.comp hφ)
        (fun _ _ => EReal.tendsto_coe_nhds_top_iff.1 h₄) fun i hi => absurd hi ?_)).elim
      rw [Subsingleton.elim i 0]
      decide
    | coe s =>
      rw [h₅] at h₄
      exact ⟨s, EReal.tendsto_coe.1 h₄⟩
  choose s hs' using h₄
  -- there is one level
  obtain rfl : l = 1 := by
    match l with
    | 0 => exact absurd (hr₁.symm.trans hr₀) hPN
    | 1 => rfl
    | l + 2 =>
      have h₅ := (h₂.tendsto_sub 0 1 Fin.zero_lt_one).comp hφ.tendsto_atTop
      refine (not_tendsto_nhds_of_tendsto_atTop h₅ (s 1 - s 0)
        (((hs' 1).sub (hs' 0)).congr fun n => ?_)).elim
      simp
  obtain ⟨𝒟₀, rfl⟩ : ∃ 𝒟₀, 𝒟₁ = fun _ => 𝒟₀ :=
    ⟨𝒟₁ 0, funext fun i => congrArg 𝒟₁ (Subsingleton.elim i 0)⟩
  obtain rfl : r = ![N, P] := funext fun i => by
    fin_cases i
    exacts [hr₀, hr₁]
  -- the limit at the given heights
  let χ (n : ℕ) : ℕ := χ₁ (φ n)
  have h₅ := ((h₂.comp hφ).image_raise fun n => -a (χ n)).add hα
    (fun n => (hc₂' _).image_raise _) fun _ => (hs' 0).neg
  have h₆ : (fun n (i : Fin 1) => (b ∘ φ) n i + -a (χ n) + -(b (φ n) 0 - a (χ₁ (φ n)))) =
      fun _ _ => 0 := funext fun n => funext fun i => by
    rw [Subsingleton.elim i 0]
    exact add_neg_cancel (b (φ n) 0 - a (χ n))
  rw [h₆] at h₅
  refine ⟨χ, translate (- -s 0) 𝒟₀, hχ₁.comp hφ, ?_, fun n => (hv _).1.shift _,
    fun n => (hv _).2.1.shift _, _, fun n => ⟨(hc₂ _).shift _, ?_⟩, ?_⟩
  · obtain ⟨w, _, _, hw, _⟩ := h.isTamedCurrent 0
    refine (h₅.isTamedCurrent 0).support_subset_of_tendstoCurve hα hX he
      (fun S hS => ⟨_, (hw ⟨S, hS⟩).1, (hw ⟨S, hS⟩).2.1⟩) (fun n => (hc₂' _).image_raise _)
      (h₅.tendstoCurve 0) (a := fun _ => 0) (Z := fun n => raise (-a (χ n)) '' Z (χ n))
      (c := fun n D => c (χ n) fun z => raise (- -a (χ n)) (D z)) ?_ fun n => image_mono (hv _).2.2
    have h₇ := ((h.tendstoCurve 0).comp (hχ₁.comp hφ)).image_raise fun n => -a (χ n)
    have h₈ : (fun n => a (χ n) + -a (χ n)) = fun _ => 0 := funext fun n => add_neg_cancel _
    exact h₈ ▸ h₇
  · rw [image_shift]
    exact (hc₂' _).image_raise _
  · simp only [image_shift]
    exact h₅

end EmbeddedContact
