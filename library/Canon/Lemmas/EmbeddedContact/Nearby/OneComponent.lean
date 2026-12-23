/-
Holomorphic currents of index at most one have one component that is no cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Nearby.ComponentLimit
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentLimit
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The components of currents of index at most one

Let holomorphic currents of index at most one for structures that tend to a symplectisation have
ends `p ≠ m`.  They tend to a current of index one: one curve and cylinders.  A component that loses
action tends to this curve, so it loses as much action as the whole current, and all other
components are cylinders over closed orbits.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_eq_single_add`: the limit of a component.
* `EmbeddedContact.IsNearSequence.exists_tendstoCurrent_of_hasTamedIndex`: the component that is no
  cylinder, and its limit.
-/

open Complex EmbeddedContact.Ends Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m P N q : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M}

omit [CompactSpace M] in
/-- **The limit of a component**: a multiple of the curve `w`, and cylinders. -/
theorem TendstoCurrent.exists_eq_single_add (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : TendstoCurrent α J α' X' v P N 𝒟) {w : Parametrisation M}
    {P₀ N₀ : Set M →₀ ℕ} (hw : w.IsCurve α J) (hw0 : ¬ IsOrbitCylinder α w)
    (hw' : w.HasEnds α P₀ N₀) (hq : IsOrbitSet α q)
    (h𝒟 : 𝒟.support ⊆ (.single w.image 1 + cylinderCurrent q : Set (ℝ × M) →₀ ℕ).support) :
    ∃ q', 𝒟 = .single w.image (𝒟 w.image) + cylinderCurrent q' ∧ P = 𝒟 w.image • P₀ + q' ∧
      N = 𝒟 w.image • N₀ + q' := by
  obtain ⟨q', hq', h1⟩ :=
    EmbeddedContact.exists_eq_single_add (fun C hC hCw => hw0 ⟨C, hq C hC, hCw.symm⟩) h𝒟
  obtain ⟨c, -, h2⟩ := h.exists_isBrokenLimit
  exact ⟨q', h1, IsCurrent.eq_smul_add hα hJ hw hw' (fun C hC => hq C (hq' hC))
    (h1 ▸ (isTamedCurrent_complexStructure hα hJ).1 (h2.isTamedCurrent 0))⟩

section Currents

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hs : IsNearSequence o α J L α' X')

include hα hn hJ he hs

/-- **Currents of index at most one** have one component that is no cylinder. -/
theorem IsNearSequence.exists_tendstoCurrent_of_hasTamedIndex
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n)
    (hpm : p ≠ m) (hpL : action α p < L) {𝒞 : ℕ → Set (ℝ × M) →₀ ℕ} {I : ℕ → ℤ} (hI : ∀ n, I n ≤ 1)
    (h : ∀ n, HasTamedIndex α J (α' n) (X' n) p m (𝒞 n) (I n)) :
    ∃ (χ : ℕ → ℕ) (v : ℕ → Parametrisation M) (a : ℕ → ℝ) (P N q : Set M →₀ ℕ)
      (𝒟 : Set (ℝ × M) →₀ ℕ), StrictMono χ ∧ p = P + q ∧ m = N + q ∧
      (∀ n, 𝒞 (χ n) = .single (v n).image 1 + cylinderCurrent q) ∧
      HasECHIndex α J p m (𝒟 + cylinderCurrent q) 1 ∧
      TendstoCurrent α J (α' ∘ χ) (X' ∘ χ) (fun n => (v n).shift (a n)) P N 𝒟 := by
  by_contra hG
  obtain ⟨c, χ, a, 𝒟₀, hχ, -, -, h𝒟₀, hlim⟩ :=
    hs.exists_isBrokenLimit hα hn hJ he hreg hpm hpL hI h
  obtain ⟨w, P₀, N₀, q₀, hw, hw0, hw', -, -, hq₀, -, rfl, hp₀, hm₀⟩ :=
    h𝒟₀.exists_eq_add hα hn he hreg
  -- the actions are the same for all forms
  have hT (n : ℕ) := (h (χ n)).isTamedCurrent
  have horb {n : ℕ} {Q : Set M →₀ ℕ} (hQ : IsOrbitSet (α' n) Q) (hQL : action (α' n) Q < L) :
      IsOrbitSet α Q ∧ action α Q = action (α' n) Q :=
    isOrbitSet_and_action_eq (fun γ T hT => (hs.isReebOrbit_iff n γ T hT).symm) hQ hQL
  have hp : IsOrbitSet α p := fun C hC => by
    classical
    rw [hp₀] at hC
    exact (Finset.mem_union.1 (Finsupp.support_add hC)).elim (hw'.isOrbitSet.1 C) (hq₀ C)
  have hp' (n : ℕ) : action (α' n) p = action α p :=
    (isOrbitSet_and_action_eq (hs.isReebOrbit_iff n) hp hpL).2
  have hm' (n : ℕ) : action α m = action (α' (χ n)) m := (horb (hT n).isOrbitSet.2
    (((hT n).action_le (hs.isContactForm _) (hs.isTamedStructure _)).trans_lt
      ((hp' _).trans_lt hpL))).2
  -- a component that loses action
  choose v P N hv hv' hvi hlt hle hq using fun n =>
    (hT n).exists_component (hs.isContactForm _) (hs.isTamedStructure _) hpm
  have hPL (n : ℕ) := (hle n).trans_lt ((hp' _).trans_lt hpL)
  have hP (n : ℕ) := horb (hv' n).isOrbitSet.1 (hPL n)
  have hN (n : ℕ) := horb (hv' n).isOrbitSet.2 ((hlt n).trans (hPL n))
  -- its ends are constant for a subsequence
  have hF := finite_setOf_action_le hα hn L
  obtain ⟨χ₂, hχ₂, ⟨P₁, N₁⟩, -, hPN⟩ := exists_strictMono_forall_eq (hF.prod hF)
    (f := fun n => (P n, N n)) fun n => ⟨⟨(hP n).1, (hP n).2.trans_le (hPL n).le⟩,
      (hN n).1, (hN n).2.trans_le ((hlt n).trans (hPL n)).le⟩
  simp only [Prod.mk.injEq] at hPN
  have hlt' : action α N₁ < action α P₁ := by
    have h1 := hlt (χ₂ 0)
    rwa [← (hP _).2, ← (hN _).2, (hPN 0).1, (hPN 0).2] at h1
  -- a limit of these components
  have hlim' := hlim.comp hχ₂
  obtain ⟨χ₃, 𝒟, hχ₃, h𝒟, ht⟩ := (hs.comp (hχ.comp hχ₂)).exists_tendstoCurrent hα hn hJ he
    (a := a ∘ χ₂) hlim' (v := v ∘ χ₂) (P := P₁) (N := N₁) (fun n => ⟨hv _, by
      have h1 := hv' (χ₂ n)
      rwa [(hPN n).1, (hPN n).2] at h1, fun x hx => currentWeight_ne_zero_iff.2 ⟨_, hvi _, hx⟩⟩)
    (fun h1 => (h1 ▸ hlt').false) ((hPN 0).1 ▸ (hP _).1) (by
      have h1 := hPL (χ₂ 0)
      rwa [← (hP _).2, (hPN 0).1] at h1)
  obtain ⟨q', h𝒟', hP₁, hN₁⟩ := ht.exists_eq_single_add hα hJ hw hw0 hw' hq₀ h𝒟
  -- they lose as much action as the whole current, so the other components are cylinders
  have h2 : action α p - action α m = action α P₀ - action α N₀ := by
    rw [hp₀, hm₀, action_add, action_add]
    exact add_sub_add_right_eq_sub _ _ _
  have h3 : action α P₁ - action α N₁ = 𝒟 w.image * (action α P₀ - action α N₀) := by
    rw [hP₁, hN₁, action_add, action_add, action_nsmul, action_nsmul]
    ring
  have h4 : 0 < 𝒟 w.image := by
    refine Nat.pos_of_ne_zero fun h4 => (sub_pos.2 hlt').ne' ?_
    rw [h3, h4, Nat.cast_zero, zero_mul]
  have h5 : 0 < action α P₀ - action α N₀ :=
    pos_of_mul_pos_right (h3 ▸ sub_pos.2 hlt') (Nat.cast_nonneg _)
  choose q₁ h𝒞 hp₁ hm₁ using fun n => hq (χ₂ n) (by
    rw [hp', ← hm', ← (hP _).2, ← (hN _).2, (hPN n).1, (hPN n).2, h2, h3]
    exact le_mul_of_one_le_left h5.le (Nat.one_le_cast.2 h4))
  have hq₁ (n : ℕ) : q₁ n = q₁ 0 := by
    have h6 := (hp₁ n).symm.trans (hp₁ 0)
    rw [(hPN n).1, (hPN 0).1] at h6
    exact add_left_cancel h6
  have hp₂ : p = P₁ + q₁ 0 := (hPN 0).1 ▸ hp₁ 0
  have hm₂ : m = N₁ + q₁ 0 := (hPN 0).2 ▸ hm₁ 0
  have h6 : 𝒟 w.image = 1 := by
    have h7 : action α P₁ - action α N₁ = action α P₀ - action α N₀ := by
      rw [← h2, hp₂, hm₂, action_add, action_add]
      ring
    rw [h3] at h7
    exact Nat.cast_eq_one.1 (mul_right_cancel₀ h5.ne' (h7.trans (one_mul _).symm))
  have h7 : q₀ = q' + q₁ 0 := by
    have h8 := hp₀.symm.trans hp₂
    rw [hP₁, h6, one_smul, add_assoc] at h8
    exact add_left_cancel h8
  refine hG ⟨χ ∘ χ₂ ∘ χ₃, fun n => v (χ₂ (χ₃ n)), fun n => -a (χ₂ (χ₃ n)), P₁, N₁, q₁ 0, 𝒟,
    hχ.comp (hχ₂.comp hχ₃), hp₂, hm₂, fun n => hq₁ (χ₃ n) ▸ h𝒞 (χ₃ n), ?_, ht⟩
  rw [h𝒟', h6, add_assoc]
  rwa [h7, cylinderCurrent, Finsupp.mapDomain_add] at h𝒟₀

end Currents

end EmbeddedContact
