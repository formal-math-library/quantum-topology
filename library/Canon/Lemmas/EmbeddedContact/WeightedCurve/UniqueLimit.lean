/-
Limits of holomorphic curves are unique.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitIntegral
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Limits of curves are unique

The multiplicity of a component of the limit of a sequence of sets is the number of intersections of
the sets with a disc across this component. So the sets determine the limit. At other heights they
have a translate of it as limit, if the limit does not consist of cylinders.

## Main results

* `EmbeddedContact.eq_of_tendstoCurve`: sets have at most one limit.
* `EmbeddedContact.IsBrokenLimit.exists_eq_translate`: limits at other heights.
-/

open Filter Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {𝒞 𝒞' : Set (ℝ × M) →₀ ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

/-- **Limits are unique**: one component. -/
private theorem apply_eq_of_tendstoCurve (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : ∀ S ∈ 𝒞.support ∪ 𝒞'.support, ∃ u : Parametrisation M, u.IsTamedCurve α X ∧ u.image = S)
    (hZ : TendstoCurve α X univ Z c a (currentWeight 𝒞))
    (hZ' : TendstoCurve α X univ Z c a (currentWeight 𝒞')) {S : Set (ℝ × M)}
    (hS : S ∈ 𝒞.support ∪ 𝒞'.support) : 𝒞 S = 𝒞' S := by
  classical
  obtain ⟨u, hu, rfl⟩ := h S hS
  have : Nonempty (Parametrisation M) := ⟨u⟩
  choose! v hv using h
  obtain ⟨z, hz, -⟩ := hu.2.2.2.2.2.2.2
  -- a point off the other components
  obtain ⟨y, hy, -, h2⟩ := hu.exists_forall_notMem_image hα hX (v := v)
    ((𝒞.support ∪ 𝒞'.support).erase u.image) (fun S hS => by
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hS
      exact ⟨(hv S h4).1, (hv S h4).2.trans_ne h3⟩) hz univ_mem
  let O : Set (ℝ × M) := {q | ∀ S ∈ (𝒞.support ∪ 𝒞'.support).erase u.image, q ∉ S}
  have hO : O ∈ 𝓝 (u.map y) := (Filter.eventually_all_finset _).2 fun S hS => by
    have h3 := hv S (Finset.mem_erase.1 hS).2
    exact (h3.2 ▸ h3.1.isClosed_image hα).isOpen_compl.mem_nhds (h3.2 ▸ h2 S hS)
  have hO' {q : ℝ × M} (hq : q ∈ O) {S : Set (ℝ × M)} (hS : S ∈ 𝒞.support ∪ 𝒞'.support)
      (hqS : q ∈ S) : S = u.image := by_contra fun h => hq S (Finset.mem_erase.2 ⟨h, hS⟩) hqS
  have h1 {q : ℝ × M} (hq : q ∈ O) : currentWeight 𝒞 q = if q ∈ u.image then 𝒞 u.image else 0 :=
    currentWeight_eq_ite fun S hS => hO' hq (Finset.mem_union_left _ hS)
  have h1' {q : ℝ × M} (hq : q ∈ O) : currentWeight 𝒞' q = if q ∈ u.image then 𝒞' u.image else 0 :=
    currentWeight_eq_ite fun S hS => hO' hq (Finset.mem_union_right _ hS)
  -- a regular point
  obtain ⟨w, hw, hwu⟩ := hu.exists_isWeightedCurve hα he hX
  have hwu' (q : ℝ × M) : w q ≠ 0 ↔ q ∈ u.image := Set.ext_iff.1 hwu q
  obtain ⟨φ, hφ, hd, hφO, hφ0, hr⟩ := hw.exists_regular_point
    ((hwu' _).2 (mem_image_of_mem _ hy)) hO
  have hφ1 := (hwu' _).1 hφ0
  have hφO' := mem_of_mem_nhds hφO
  let W (q : ℝ × M) : ℕ := Nat.pair (currentWeight 𝒞 q) (currentWeight 𝒞' q)
  have hW (U : Set ℂ) (hU : U ∈ 𝓝 0) : ∀ᶠ q in 𝓝 (φ 0), W q ≠ 0 →
      W q = W (φ 0) ∧ ∃ z ∈ U, φ z = q := by
    filter_upwards [hφO, hr U hU] with q h3 h4 h5
    have h6 : q ∈ u.image := by
      by_contra h6
      refine h5 ?_
      simp only [W, h1 h3, h1' h3, if_neg h6]
      rfl
    exact ⟨by simp [W, h1 h3, h1' h3, h6, h1 hφO', h1' hφO', hφ1], (h4 ((hwu' q).2 h6)).2⟩
  obtain ⟨r, Φ, J, hr0, -, hΦ, hΦφ, hJ, -, hWΦ⟩ :=
    hX.toIsInvariantStructure.exists_isBox_of_eventually hφ hd hW
  have h3 {q : ℝ × M} (hq : W q = W (φ 0)) : currentWeight 𝒞 q = currentWeight 𝒞 (φ 0) ∧
      currentWeight 𝒞' q = currentWeight 𝒞' (φ 0) := Nat.pair_eq_pair.1 hq
  have h4 {q : ℝ × M} (hq : W q = 0) : currentWeight 𝒞 q = 0 ∧ currentWeight 𝒞' q = 0 :=
    Nat.pair_eq_pair.1 (hq.trans (by rfl : (0 : ℕ) = Nat.pair 0 0))
  have key {m : ℝ × M → ℕ} (hm : TendstoCurve α X univ Z c a m)
      (h5 : ∀ q, W q = W (φ 0) → m q = m (φ 0)) (h6 : ∀ q, W q = 0 → m q = 0) :
      ∀ᶠ n in atTop, c n (raise (a n) ∘ Φ ∘ fun z => (0, z)) = m (φ 0) :=
    hm.eventually_eq_apply hX hc hφ (fun U hU => (hW U hU).mono fun q h7 h8 =>
      (h7 (mt (h6 q) h8)).imp_left (h5 q)) hr0 hΦ hΦφ hJ fun q hq h7 =>
        (hWΦ q hq (mt (h6 _) h7)).imp_left (h5 _)
  obtain ⟨n, h5, h6⟩ := ((key hZ (fun _ h => (h3 h).1) fun _ h => (h4 h).1).and
    (key hZ' (fun _ h => (h3 h).2) fun _ h => (h4 h).2)).exists
  have h7 := Nat.cast_injective (h5.symm.trans h6)
  rwa [h1 hφO', h1' hφO', if_pos hφ1, if_pos hφ1] at h7

variable {p p' m m' : Set M →₀ ℕ} {a' : ℕ → ℝ}

/-- **Sets have at most one limit.** -/
theorem eq_of_tendstoCurve (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : ∀ S ∈ 𝒞.support, ∃ u : Parametrisation M, u.IsTamedCurve α X ∧ u.image = S)
    (h' : ∀ S ∈ 𝒞'.support, ∃ u : Parametrisation M, u.IsTamedCurve α X ∧ u.image = S)
    (hZ : TendstoCurve α X univ Z c a (currentWeight 𝒞))
    (hZ' : TendstoCurve α X univ Z c a (currentWeight 𝒞')) : 𝒞 = 𝒞' := by
  classical
  refine Finsupp.ext fun S => ?_
  by_cases hS : S ∈ 𝒞.support ∪ 𝒞'.support
  · exact apply_eq_of_tendstoCurve hα hX he hc
      (fun S hS => (Finset.mem_union.1 hS).elim (h S) (h' S)) hZ hZ' hS
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hS
    exact hS.1.trans hS.2.symm

/-- **Limits of the same sets at other heights** are translates of each other. -/
theorem IsBrokenLimit.exists_eq_translate (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : IsBrokenLimit α X Z c (k := 1) (fun n _ => a n) (fun _ => 𝒞) ![m, p])
    (h' : IsBrokenLimit α X Z c (k := 1) (fun n _ => a' n) (fun _ => 𝒞') ![m, p]) :
    ∃ s, 𝒞' = translate s 𝒞 := by
  have hu {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsTamedCurrent α X p m 𝒞) :
      ∀ S ∈ 𝒞.support, ∃ u : Parametrisation M, u.IsTamedCurve α X ∧ u.image = S := fun S hS => by
    obtain ⟨u, P, N, h1, -, -⟩ := h
    exact ⟨u ⟨S, hS⟩, (h1 ⟨S, hS⟩).1, (h1 ⟨S, hS⟩).2.1⟩
  -- the limit does not consist of cylinders
  have h1 {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
      ¬ TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) (a' ∘ φ) (cylinderWeight q) := fun h1 => by
    have hq' : ∀ S ∈ (cylinderCurrent q).support, ∃ C ∈ reebOrbits α, S = univ ×ˢ C :=
      fun S hS => by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hS)
        exact ⟨C, hq C hC, rfl⟩
    have h2 := eq_of_tendstoCurve hα hX he (fun n => hc (φ n)) (hu (h'.isTamedCurrent 0))
      (fun S hS => by
        obtain ⟨C, hC, rfl⟩ := hq' S hS
        obtain ⟨u, h3, h4, -⟩ := exists_isTamedCurve_cylinder hα hX hC
        exact ⟨u, h3, h4⟩) ((h'.tendstoCurve 0).comp hφ)
      (by rwa [funext (currentWeight_cylinderCurrent q)])
    have h3 := (h'.isTamedCurrent 0).eq_of_forall_cylinder hα hX (h2 ▸ hq')
    exact (h'.action_lt 0).ne (congrArg (action α) h3.symm)
  obtain ⟨s, φ, hφ, hs⟩ : ∃ (s : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => a' (φ n) - a (φ n)) atTop (𝓝 s) := by
    obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq fun n => ((a' n - a n : ℝ) : EReal)
    induction L with
    | coe s => exact ⟨s, φ, hφ, EReal.tendsto_coe.1 hL⟩
    | top =>
      refine absurd (h.tendstoCurve_between φ (a' ∘ φ) 1 hφ
        (fun i _ => EReal.tendsto_coe_nhds_top_iff.1 hL) fun i hi => ?_)
        (h1 (h.isTamedCurrent 0).isOrbitSet.1 hφ)
      exact absurd hi (by simpa using Subsingleton.elim i 0)
    | bot =>
      refine absurd (h.tendstoCurve_between φ (a' ∘ φ) 0 hφ (fun i hi => absurd hi (by simp))
        fun i _ => ?_) (h1 (h.isTamedCurrent 0).isOrbitSet.2 hφ)
      exact (tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 hL)).congr fun n => by
        simp
  have h2 := (h.comp hφ).add hα (fun n => hc (φ n)) (b := fun n _ => a' (φ n) - a (φ n))
    (s := fun _ => s) fun _ => hs
  refine ⟨-s, eq_of_tendstoCurve hα hX he (fun n => hc (φ n)) (hu (h'.isTamedCurrent 0))
    (hu (h2.isTamedCurrent 0)) ((h'.tendstoCurve 0).comp hφ) ?_⟩
  have h3 := h2.tendstoCurve 0
  simp only [Function.comp_apply, add_sub_cancel] at h3
  exact h3

end EmbeddedContact
