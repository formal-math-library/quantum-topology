/-
Lemmas only: the curves for changed labels of an exact family of perturbations are compact.
-/
import Canon.Lemmas.BareCurves.CriticalPoints
import Canon.Lemmas.BareCurves.Exact.HeldCurves
import Canon.Lemmas.BareCurves.Exact.SmallChanges

/-!
# Curves for changed labels of exact families

If the labels of an exact family of perturbations change a little, and remain locally constant over
given windows, then the solutions move a little.  All such curves together are a compact set.

## Main result

* `BareCurves.Family.IsExact.exists_heldCurves`
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ} (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
  {Λ : Family σ J J₀ (range i)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)
include h hε₀ hΛ

/-- Curves for structures near those of a branch are curves for structures near `J`. -/
theorem Family.isCurveWithin_of_isWithin {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ + ε ≤ ε₁) {t : T}
    (ht : t ∈ A) {u : BareMap (range i)} {J' : u.carrier → EndoField E X}
    (hJ' : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    {k : Fin Λ.number} (hJΛ : ∀ p x, IsWithin (σ t) (J t) δ x (J' p x) (Λ.branch t u k p x))
    (hu : u.IsHolomorphic J') (hu1 : m ≤ eulerCharacteristic u.carrier)
    (hu2 : ∃ a ∈ 𝒜, HasClass (range i) u.toFun a) : IsCurveWithin σ J 𝒜 m A ε₁ t u J' where
  mem := ht
  comp_self := hJ'
  isWithin p := isWithin_mono (h.isTamed t) (add_nonneg hδ hε₀) hδ'
    (isWithin_add (h.isTamed t) hδ hε₀ (hJΛ p _) (hΛ t ht u k p _))
  isHolomorphic := hu
  le_eulerCharacteristic := hu1
  exists_hasClass := hu2

include hε

/-- Curves for labels near those of a family are curves for structures near its branches. -/
theorem Family.IsGivenBy.exists_forall_isCurveWithin (hA : IsCompact A) {O : Set X} {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels σ J (range i) Λ.number (Fin N → ℝ)} (hΛD : Λ.IsGivenBy O ρ R W D) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ s > 0, ∀ t ∈ A, ∀ u : BareMap (range i), m ≤ eulerCharacteristic u.carrier →
      (∃ a ∈ 𝒜, HasClass (range i) u.toFun a) → 0 < ρ t u → ∀ k (g : u.carrier → Fin N → ℝ),
        (∀ p, ‖g p - D.label t u k p‖ ≤ s) →
        u.IsHolomorphic (fun p => movedField R (J₀ t) (g p)) →
          IsCurveWithin σ J 𝒜 m A ε₁ t u (fun p => movedField R (J₀ t) (g p)) ∧
            ∀ p x, IsWithin (σ t) (J t) δ x (movedField R (J₀ t) (g p) x) (Λ.branch t u k p x) := by
  obtain ⟨r, hr, hD⟩ := hΛD.exists_isUnit
  have hδ' : 0 < min δ (ε₁ - ε) := lt_min hδ (sub_pos.2 hε)
  obtain ⟨η, hη, h1⟩ := h.exists_forall_isWithin_movedField hA hΛD.isWindowed.isTemplate
    (S := {c | ∃ t u k p, D.label t u k p = c}) hr (by
      rintro _ ⟨t, u, k, p, rfl⟩ c hc
      exact hD t u k p c hc) hδ'
  refine ⟨min r η, lt_min hr hη, fun t ht u hu1 hu2 hu k g hg hug => ?_⟩
  have h2 (p x) : IsWithin (σ t) (J t) (min δ (ε₁ - ε)) x (movedField R (J₀ t) (g p) x)
      (Λ.branch t u k p x) := by
    rw [hΛD.branch_eq t u hu]
    exact (h1 t ht _ ⟨t, u, k, p, rfl⟩ _ ((hg p).trans (min_le_right _ _)) x).1
  exact ⟨Family.isCurveWithin_of_isWithin h hε₀ hΛ hδ'.le (by linarith [min_le_right δ (ε₁ - ε)]) ht
    (fun p x => conjugateStructure_mul_self (E := E) ((hD t u k p _ ((hg p).trans
      (min_le_left _ _))).2 x) ((h.isSmoothFamily' t).isAlmostComplexStructure.comp_self x)) h2 hug
    hu1 hu2, fun p x => isWithin_mono (h.isTamed _) hδ'.le (min_le_left _ _) (h2 p x)⟩

include hlim hρ

/-- **The curves for changed labels of an exact family are compact**, if the labels change little,
and they have the properties that hold near the solutions. -/
theorem Family.IsExact.exists_heldCurves (hA : IsCompact A) {O : Set X} {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels σ J (range i) Λ.number (Fin N → ℝ)} (he : Λ.IsExact 𝒜 m A O ρ R W D)
    {α : Fin N → X → ℝ} (hα : ∀ j, Continuous (α j)) (hα0 : ∀ j, ∀ x ∈ range i, 0 ≤ α j x)
    (hαR : ∀ j x, R j x ≠ 0 → α j x ≤ -1) {c : ℝ} (hc : 0 < c) {p : T × BareMap (range i) → Prop}
    (hp : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ᶠ q in nearLevel σ J t u, p q) :
    ∃ s > 0, ∃ S : Set (T × BareMap (range i)),
      (∀ g : Ultrafilter (T × BareMap (range i)), S ∈ g → ∃ x ∈ S, ∃ P,
        ↑g ≤ (𝓝 x.1 ×ˢ nearly (σ x.1) (J x.1) x.2 P).map fun q => (q.1, q.2.1)) ∧
      (∀ x ∈ S, IsNearlyHolomorphic (σ x.1) (J x.1) x.2 ∧ (∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
        ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q)) ∧
          eulerCharacteristic x.2.carrier = m ∧ p x) ∧
      ∀ t ∈ A, ∀ u : BareMap (range i), m ≤ eulerCharacteristic u.carrier →
        (∃ a ∈ 𝒜, HasClass (range i) u.toFun a) → c ≤ ρ t u → ∀ k g,
          IsHeldCurve (J₀ t) R α s u (D.label t u k) g → (t, u) ∈ S := by
  obtain ⟨r, hr, hD⟩ := he.exists_isUnit
  have hR := he.isWindowed.isTemplate
  obtain ⟨δ, hδ, h1⟩ := Family.exists_forall_mem_of_isCurveWithin h hlim hρ
    (fun t ht u hu hcu => he.eulerCharacteristic_eq t ht u hu (hc.trans_le hcu)) hp
  obtain ⟨η, hη, h2⟩ := he.exists_forall_isCurveWithin (𝒜 := 𝒜) (m := m) h hε₀ hε hΛ hA hδ
  let s : ℝ := min r η
  have hs : 0 < s := lt_min hr hη
  let S : Set (T × BareMap (range i)) := {q | q.1 ∈ A ∧ m ≤ eulerCharacteristic q.2.carrier ∧
    (∃ a ∈ 𝒜, HasClass (range i) q.2.toFun a) ∧ c ≤ ρ q.1 q.2 ∧
      ∃ k g, IsHeldCurve (J₀ q.1) R α s q.2 (D.label q.1 q.2 k) g}
  have hcurve {t : T} {u : BareMap (range i)} {k g} (ht : t ∈ A)
      (hu1 : m ≤ eulerCharacteristic u.carrier) (hu2 : ∃ a ∈ 𝒜, HasClass (range i) u.toFun a)
      (hcu : c ≤ ρ t u) (hg : IsHeldCurve (J₀ t) R α s u (D.label t u k) g) :=
    h2 t ht u hu1 hu2 (hc.trans_le hcu) k g (fun p => (hg.norm_sub_le p).trans (min_le_right _ _))
      hg.isHolomorphic
  refine ⟨s, hs, S, fun g hg => ?_, fun x hx => ?_,
    fun t ht u hu1 hu2 hcu k g hg => ⟨ht, hu1, hu2, hcu, k, g, hg⟩⟩
  · -- limits
    have hS : range ((↑) : S → T × BareMap (range i)) ∈ g := by rwa [Subtype.range_coe]
    choose k f hf using fun x : S => x.2.2.2.2.2
    obtain ⟨t, ht, u, P, l, hl, hq, hu1, hu2, k₀, g₀, hg₀⟩ := exists_isHeldCurve h hlim D hR hα hα0
      hαR hs.le (min_le_left r η) hD (g.comap Subtype.val_injective hS) hf
      fun x => (hcurve x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (hf x)).1
    refine ⟨(t, u), ⟨ht, hu1, hu2, ge_of_tendsto ((hρ t u P).comp hq)
      (.of_forall fun q => q.1.2.2.2.2.1), k₀, g₀, hg₀⟩, P, ?_⟩
    have h3 : (g : Filter (T × BareMap (range i))) =
        map (fun q : Σ b : S, u.carrier → b.1.2.carrier => q.1.1) l := by
      rw [← map_comap_of_mem hS, ← Ultrafilter.coe_comap g Subtype.val_injective hS, ← hl,
        Ultrafilter.coe_map, map_map]
      rfl
    rw [h3]
    exact (map_mono (m := fun q : T × Σ v : BareMap (range i), u.carrier → v.carrier =>
      (q.1, q.2.1)) hq).trans' (by rw [map_map]; rfl)
  · obtain ⟨ht, hu1, hu2, hcu, k, g, hg⟩ := hx
    obtain ⟨h3, h4⟩ := hcurve ht hu1 hu2 hcu hg
    refine ⟨hlim.isNearlyHolomorphic _ _ _ h3, fun p hp => ?_, h1 _ _ _ k h3 h4 hcu⟩
    obtain ⟨g₁, hg₁, hg₁s, hgg⟩ := exists_contMDiff_of_eventually_eq (D.contMDiff x.1 x.2 k) hα
      hg.eventually_eq hs.le (fun j p _ => (norm_le_pi_norm _ j).trans (hg.norm_sub_le p))
      (r := -1) (by norm_num)
    have hu₁ (p y) : IsUnit (1 + ∑ j, g₁ p j • structureAt (R j) y : E →L[ℝ] E) :=
      (hD _ _ k p _ ((hg₁s p).trans (min_le_left _ _))).2 y
    have hJ := (h.isSmoothFamily' x.1).isAlmostComplexStructure
    have h3 : x.2.IsHolomorphic fun p => movedField R (J₀ x.1) (g₁ p) :=
      (isHolomorphic_congr fun p => movedField_congr_of_ne fun j hj =>
        hgg j p (hαR j _ hj)).2 hg.isHolomorphic
    exact eventually_injective_curveDeriv_of_isHolomorphic
      (fun p a => DFunLike.congr_fun (conjugateStructure_mul_self (E := E) (hu₁ p _)
        (hJ.comp_self _)) a)
      ((hR.contMDiff_movedField hJ hg₁ hu₁).comp (contMDiff_id.prodMk h3.1)) h3 hp

end BareCurves
