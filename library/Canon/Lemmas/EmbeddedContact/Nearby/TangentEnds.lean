/-
Holomorphic curves that tend to a curve are nearly tangent to it at large heights.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FarPoints
import Canon.Lemmas.EmbeddedContact.Nearby.LargeHeights
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.EmbeddedContact.Nearby.VerticalTangent
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action

/-!
# Nearly tangent planes at large heights

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_exists_eventually`: at large heights the curves of a
  sequence are nearly tangent to its limit.
-/

universe u

open FarFloer.Taubes Filter Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M}

/-- The curves near one puncture of the limit. -/
private theorem eventually_forall_eventually (h : TendstoCurrent α J α' X' v P N 𝒟)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hv : ∀ η > 0, ∃ S : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ (v n).interior, S < |((v n).map ζ).1| →
      IsNearlyVertical α J (v n) η ζ) {p : u.Domain} (hp : p ∈ u.punctures) {C : Set M} {k : ℕ}
    (hC : u.IsEnd α p (τ p) C k) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ρ > 0, ∀ᶠ q : ℕ × u.Domain in atTop ×ˢ 𝓝[≠] p,
      ∀ ζ ∈ (v q.1).interior, ∀ w, ‖w‖ < r →
        (v q.1).map ζ = (constantMove α J E u f w).map q.2 →
          ‖w‖ < ρ ∧ IsNearlyTangent α J E u f Y (v q.1) ρ q.2 w ζ := by
  have : T2Space u.Domain := hu.isCurve.2.1
  obtain ⟨c, -, hc⟩ := h.exists_isBrokenLimit
  obtain ⟨hP, hN⟩ := (hc.isTamedCurrent 0).isOrbitSet
  set Q := if τ p = 1 then P else N with hQ
  have hQα : IsOrbitSet α Q := by
    rw [hQ]
    split_ifs
    exacts [hP, hN]
  have hCα : C ∈ reebOrbits α := let ⟨_, γ, L, _, hγ, h, _⟩ := hC; ⟨γ, L, hγ, h⟩
  -- the other orbits are away from the orbit of the puncture
  obtain ⟨U, W, hU, hW, hCU, hKW, hUW⟩ := normal_separation (s := C)
    (t := ⋃ D ∈ {D ∈ (Q.support : Set (Set M)) | D ≠ C}, D)
    (isCompact_of_mem_reebOrbits hα hCα).isClosed
    ((Q.support.finite_toSet.subset (sep_subset _ _)).isClosed_biUnion fun D hD =>
      (isCompact_of_mem_reebOrbits hα (hQα D hD.1)).isClosed)
    (disjoint_iUnion₂_right.2 fun D hD => disjoint_left.2 fun x hx hx' =>
      hD.2 (eq_of_mem_reebOrbits hα (hQα D hD.1) hCα hx' hx))
  obtain ⟨r₁, hr₁, h1, h2⟩ := exists_forall_isNearlyTangent hα hn hJ hE hu hp hC
    (hU.mem_nhdsSet.2 hCU)
  obtain ⟨r₂, K, hr₂, hK⟩ := exists_forall_abs_height_sub_le hα hn hJ hE hu
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁ hr₂)] with r hr ρ hρ
  obtain ⟨V, hV, η, hη, h3⟩ := h2 ρ hρ
  obtain ⟨S₁, hS₁⟩ := h.exists_forall_mem (σ := τ p) (U := V ∪ W) fun D hD => by
    by_cases hDC : D = C
    · exact hDC ▸ mem_of_superset hV subset_union_left
    · exact mem_of_superset (hW.mem_nhdsSet.2 ((subset_biUnion_of_mem
        (u := fun D => D) (mem_sep hD hDC)).trans hKW)) subset_union_right
  obtain ⟨S₂, hS₂⟩ := hv η hη
  have h4 := eventually_nhdsWithin_iff.2 ((hC.eventually_height (max S₁ S₂ + K)).mono
    fun z hz hzp => hz hzp)
  filter_upwards [(hS₁.and hS₂).prod_mk ((h1.and h3).and (h4.and (eventually_mem_interior p)))]
    with q ⟨⟨h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩ ζ hζ w hw hζw
  have hw₁ := hw.trans (hr.2.trans_le (min_le_left _ _))
  have h11 := hK q.2 h10 w (hw.trans (hr.2.trans_le (min_le_right _ _)))
  rw [← hζw] at h11
  have h12 : max S₁ S₂ < (τ p : ℤ) * ((v q.1).map ζ).1 := by
    rcases Int.units_eq_one_or (τ p) with h | h <;> rw [h] at h9 ⊢ <;> push_cast at h9 ⊢ <;>
      linarith [abs_le.1 h11]
  have h13 := (h5 _ (mem_image_of_mem _ hζ) ((le_max_left _ _).trans_lt h12)).resolve_right
    (disjoint_left.1 hUW (hζw ▸ h7 w hw₁))
  obtain ⟨h14, h15⟩ := h8 w hw₁ (hζw ▸ h13)
  refine ⟨h14, h15 _ ζ hζw (h6 ζ hζ (((le_max_right _ _).trans_lt h12).trans_le ?_))⟩
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul]
  rcases Int.units_eq_one_or (τ p) with h | h <;> simp [h]

/-- **At large heights** nearly vertical curves are nearly tangent to their limit. -/
theorem TendstoCurrent.exists_forall_exists_eventually (h : TendstoCurrent α J α' X' v P N 𝒟)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hv : ∀ η > 0, ∃ S : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ (v n).interior, S < |((v n).map ζ).1| →
      IsNearlyVertical α J (v n) η ζ) :
    ∃ r₁ > 0, ∀ ρ > 0, ∃ S : ℝ, ∀ᶠ n in atTop, ∀ z ∈ u.interior, S < |(u.map z).1| →
      ∀ ζ ∈ (v n).interior, ∀ w, ‖w‖ < r₁ → (v n).map ζ = (constantMove α J E u f w).map z →
        ‖w‖ < ρ ∧ IsNearlyTangent α J E u f Y (v n) ρ z w ζ := by
  have hu' := hu.isCurve.isTamedCurve hα hJ
  obtain ⟨ψ, -, hψ, -⟩ := hu.exists_isLineFrame
  obtain ⟨r, hr, hr0⟩ := (((eventually_all_finset u.punctures).2 fun p hp =>
    let ⟨_, _, hC, _⟩ := hψ.exists_isEnd p hp
    eventually_forall_eventually h hα hn hJ hE hu hv hp hC).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨r, hr0, fun ρ hρ => ?_⟩
  choose! F hF G hG h1 using fun p (hp : p ∈ u.punctures) => eventually_prod_iff.1 (hr p hp ρ hρ)
  obtain ⟨S, hS⟩ := hu'.exists_forall_of_eventually (A := fun z => ∃ p ∈ u.punctures, G p z)
    fun p hp => (hG p hp).mono fun z hz => ⟨p, hp, hz⟩
  refine ⟨S, ((eventually_all_finset u.punctures).2 hF).mono fun n hn z hz hzS => ?_⟩
  obtain ⟨p, hp, hzp⟩ := hS z hz hzS
  exact h1 p hp (hn p hp) hzp

end EmbeddedContact
