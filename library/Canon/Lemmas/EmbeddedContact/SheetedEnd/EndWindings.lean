/-
The ends of a holomorphic curve as functions with several values, and their winding numbers.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Finite
import Canon.Lemmas.EmbeddedContact.SheetedEnd.FromCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FarCurve

/-!
# The ends of a curve in a fibred chart

At great heights a holomorphic curve is near a closed orbit the graph of a function with several
values. Far out the product of the values, or of their differences, has no zeros and a constant
winding number.

## Main results

* `EmbeddedContact.Ends.IsSheeted.exists_hasWinding`: symmetric functions of the values.
* `EmbeddedContact.exists_mem_nhdsSet_forall_disjoint`: neighbourhoods of closed orbits.
* `EmbeddedContact.Parametrisation.exists_isSheeted`: the ends of a curve.
-/

open Filter Topology Function Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

namespace Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **Symmetric functions** of the values have a winding number far out. -/
theorem IsSheeted.exists_hasWinding (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') {F : (Fin n → ℂ) → ℂ} (hF : Continuous F)
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) v, F (v ∘ σ) = F v)
    (h0 : ∀ᶠ s in atTop, ∀ t, F (y (s, t)) ≠ 0) :
    ∃ W, ∀ᶠ s in atTop, HasWinding (fun t => F (y (s, t))) 1 W := by
  obtain ⟨S, hS⟩ := h.exists_forall_injective hK hn
  obtain ⟨S', hS'⟩ := eventually_atTop.1 h0
  have h1 : ContinuousOn (fun x => F (y x)) (Ioi (max (max S S') s₀) ×ˢ univ) := fun x hx => by
    have h1 : max (max S S') s₀ < x.1 := hx.1
    obtain ⟨f, hf, -, -, h2⟩ := h.toIsSheetedOn.exists_localSheets
      (mem_Ioi.2 ((le_max_right _ _).trans_lt h1))
      (hS x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1))
    have h3 : ContinuousAt (fun x => F fun i => f i x) x :=
      hF.continuousAt.comp (continuousAt_pi.2 fun i => (hf i).continuousAt)
    exact (h3.congr
      (h2 (fun v _ _ => F v) fun σ v _ => funext fun _ => hσ σ v).symm).continuousWithinAt
  have h2 (s : ℝ) (hs : s ∈ Ioi (max (max S S') s₀)) (t : ℝ) : F (y (s, t)) ≠ 0 :=
    hS' s (((le_max_right _ _).trans (le_max_left _ _)).trans (mem_Ioi.1 hs).le) t
  have h3 (s t : ℝ) : F (y (s, t + 1)) = F (y (s, t)) := by rw [(h.map_add_one s t).1]
  obtain ⟨s₁, hs₁⟩ := exists_gt (max (max S S') s₀)
  obtain ⟨W, hW⟩ := Ends.exists_hasWinding (f := fun t => F (y (s₁, t))) (T := 1)
    (h1.comp_continuous (by fun_prop) fun t => ⟨hs₁, mem_univ t⟩) (h2 s₁ hs₁)
    (by simpa using h3 s₁ 0)
  exact ⟨W, (eventually_gt_atTop _).mono fun s hs =>
    hW.of_isPreconnected isPreconnected_Ioi h1 h2 one_pos (fun s _ => h3 s) hs₁ hs⟩

end Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {σ : ℤˣ} {C U : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {u : Parametrisation M}
  {P N : Set M →₀ ℕ} {m : ℝ × M → ℕ}

/-- Closed orbits have neighbourhoods whose closures do not meet finitely many others. -/
theorem exists_mem_nhdsSet_forall_disjoint [CompactSpace M] (hα : IsContactForm o α)
    (hP : IsOrbitSet α P) (hC : C ∈ reebOrbits α) :
    ∃ U ∈ 𝓝ˢ C, ∀ C' ∈ P.support, C' ≠ C → Disjoint (closure U) C' := by
  have h1 : (⋃ C' ∈ {C' ∈ P.support | C' ≠ C}, C')ᶜ ∈ 𝓝ˢ C := by
    refine (isClosed_biUnion_finset fun C' hC' => ?_).isOpen_compl.mem_nhdsSet.2 fun x hx => ?_
    · exact (isCompact_of_mem_reebOrbits hα (hP C' (Finset.mem_filter.1 hC').1)).isClosed
    · rintro ⟨_, ⟨C', rfl⟩, hx'⟩
      obtain ⟨hC', hx'⟩ := mem_iUnion.1 hx'
      exact (Finset.mem_filter.1 hC').2
        (eq_of_mem_reebOrbits hα (hP C' (Finset.mem_filter.1 hC').1) hC hx' hx)
  obtain ⟨U, hU, hCU, h2⟩ := (isCompact_of_mem_reebOrbits hα hC).exists_isOpen_closure_subset h1
  refine ⟨U, hU.mem_nhdsSet.2 hCU, fun C' hC' hne => disjoint_left.2 fun x hx hx' => h2 hx ?_⟩
  exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hC', hne⟩)) hx'

/-- The orbits at the ends of a map. -/
theorem Parametrisation.HasEnds.mem_support (h : u.HasEnds α P N) {z : u.Domain}
    (hz : z ∈ u.punctures) {k : ℕ} (hC : u.IsEnd α z σ C k) : C ∈ (P + N).support := by
  obtain ⟨s, C', k', he, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := (he z hz).unique hC
  have h1 (τ : ℤˣ) (hτ : s z = τ) :
      Finsupp.single (C' z) (k' z) ≤ ∑ z ∈ u.punctures with s z = τ, Finsupp.single (C' z) (k' z) :=
    Finset.single_le_sum (f := fun z => Finsupp.single (C' z) (k' z)) (fun _ _ => zero_le)
      (Finset.mem_filter.2 ⟨hz, hτ⟩)
  have h2 := ((Int.units_eq_one_or (s z)).elim (fun h2 => (h1 1 h2).trans le_self_add)
    fun h2 => (h1 (-1) h2).trans le_add_self) (C' z)
  rw [Finsupp.single_eq_same] at h2
  exact Finsupp.mem_support_iff.2 (hC.1.trans_le h2).ne'

/-- **The points of a surface far out** in a fibred chart are near the closed orbit. -/
theorem Parametrisation.HasEnds.eventually_norm_lt [CompactSpace u.Domain]
    {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α)
    (hu : ContinuousOn u.map u.interior) (hPN : u.HasEnds α P N)
    (hΦ : Ends.IsFibredChart α' X σ C K Φ) (hΦU : ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Φ p).2 ∈ U)
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1 → Φ (s, t, z) ∈ u.image → ‖z‖ < ε := by
  obtain ⟨s, C', k, he, hP, hN⟩ := id hPN
  have h1 := hΦ.isOpen_and_subset (lt_min hε one_pos) (min_le_right ε 1)
  have h2 (z) (hz : z ∈ u.punctures) (_ : s z = σ) :
      (fun p => (Φ p).2) '' {p | ‖p.2.2‖ < min ε 1} ∪ (closure U)ᶜ ∈ 𝓝ˢ (C' z) := by
    by_cases hC : C' z = C
    · exact mem_of_superset (h1.1.mem_nhdsSet.2 (hC ▸ h1.2)) subset_union_left
    · exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhdsSet.2
        (subset_compl_iff_disjoint_left.2 (hU _ (hPN.mem_support hz (he z hz)) hC)))
          subset_union_right
  obtain ⟨H, hH⟩ := exists_forall_mem_of_mem_nhdsSet hα hu he h2
  obtain ⟨T, hT, B, hB⟩ := hΦ.exists_abs_sub_le
  filter_upwards [eventually_gt_atTop ((H + B) / T)] with s hs t z hz ⟨w, hw, hwz⟩
  have h2 := hH w hw (by
    have h2 := (abs_le.1 (hB s t z hz)).1
    rw [hwz]
    rw [div_lt_iff₀ hT] at hs
    linarith)
  rw [hwz] at h2
  obtain ⟨p, hp, h3⟩ := h2.resolve_right fun h3 => h3 (subset_closure (hΦU (s, t, z) hz))
  have h4 : p.2.2 = z := hΦ.eq_of_snd_eq (hp.trans_le (min_le_right _ _)) hz h3
  exact h4 ▸ hp.trans_le (min_le_left _ _)

/-- **The ends of a curve** at a closed orbit are the graph of a function with several values. -/
theorem Parametrisation.exists_isSheeted (hα : IsContactForm o α) (hu : u.IsTamedCurve α X)
    (hPN : u.HasEnds α P N) (hm : IsWeightedCurve X univ m) (hmu : {x | m x ≠ 0} = u.image)
    (hΦ : Ends.IsFibredChart α X σ C K Φ) (hΦU : ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Φ p).2 ∈ U)
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') :
    ∃ (n : ℕ) (s₀ : ℝ) (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ),
      Ends.IsSheeted K s₀ y y' ∧
      ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x) := by
  have := hu.1
  have hmu' (p : ℝ × M) : m p ≠ 0 ↔ p ∈ u.image := Set.ext_iff.1 hmu p
  obtain ⟨n, s₀, y, y', h, hy, -⟩ := hm.exists_isSheeted hΦ fun ε hε => by
    simpa only [hmu'] using hPN.eventually_norm_lt hα hu.2.2.2.2.1.continuousOn hΦ hΦU hU hε
  exact ⟨n, s₀, y, y', h, by simpa only [hmu'] using hy⟩

end EmbeddedContact
