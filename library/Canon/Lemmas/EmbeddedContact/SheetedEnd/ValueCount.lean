/-
The number of values of a holomorphic curve near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Discs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# The number of values near a closed orbit

At great heights a holomorphic curve is near a closed orbit the graph of a function with several
values. There are as many values as the ends of the curve run round the orbit.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.eventually_count_eq`: intersections with discs.
* `EmbeddedContact.Parametrisation.exists_isSheeted_eq`: the ends with the number of values.
-/

open Filter Topology Function Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {σ : ℤˣ}
  {C U : Set M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {u : Parametrisation M} {p : ℤˣ → Set M →₀ ℕ}

/-- **Discs across the cylinder** over an orbit meet a curve far out as often as its ends run round
the orbit. -/
theorem Ends.IsFibredChart.eventually_count_eq (hΦ : Ends.IsFibredChart α X σ C K Φ)
    (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) (hp : u.HasEnds α (p 1) (p (-1)))
    (hC : ∀ C' ∈ (p σ).support, C' ≠ C → ∀ q : ℝ × ℝ × ℂ, ‖q.2.2‖ < 1 → (Φ q).2 ∉ C')
    {c : (ℂ → ℝ × M) → ℤ} (hc : IsIntersectionCount α u c) (hc' : IsDiscCount u.image c) :
    ∀ᶠ s in atTop, c (fun z => Φ (s, 0, ((1 / 2 : ℝ) : ℂ) * z)) = p σ C := by
  obtain ⟨γ, T, hγ, -, -, h1⟩ := hΦ.exists_isReebOrbit
  have hσ : (if σ = 1 then p 1 else p (-1)) = p σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hq : IsOrbitSet α (p σ) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [hp.isOrbitSet.1, hp.isOrbitSet.2]
  have h2 : intersectionSign α (fun z : ℂ => Φ (z.re, z.im, 0))
      (fun z : ℂ => Φ (0, 0, (1 / 2 : ℝ) * z)) 0 0 = 1 := by
    let E : ℂ →L[ℝ] ℝ × ℝ × ℂ := Complex.reCLM.prod (Complex.imCLM.prod 0)
    refine hΦ.intersectionSign_eq_one hX one_half_pos.ne' (f := E) (ζ := 0) (w := 0)
      E.differentiableAt (by simp [E]) (by simp [E]) ?_ (by simp [E])
    rw [E.fderiv]
    exact (hΦ.apply_height _).symm
  refine eventually_iff_seq_eventually.2 fun s hs => ?_
  have h3 := tendstoCurve_cylinderWeight hα he hX hu hp hc hc' σ (hs.const_mul_atTop hγ.1)
  rw [hσ] at h3
  filter_upwards [hΦ.eventually_eq hα hq hC (fun _ => hc') h3] with n h4
  rw [h2, one_mul] at h4
  refine Eq.trans (congrArg c (funext fun z => ?_)) h4
  have h5 := h1 (s n) (0, 0, ((1 / 2 : ℝ) : ℂ) * z)
  simpa [mul_assoc] using h5

/-- **The ends of a curve** at a closed orbit are the graph of a function with as many values as
they run round the orbit. -/
theorem Parametrisation.exists_isSheeted_eq (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hu : u.IsTamedCurve α X) (hp : u.HasEnds α (p 1) (p (-1)))
    (hΦ : Ends.IsFibredChart α X σ C K Φ) (hΦU : ∀ q : ℝ × ℝ × ℂ, ‖q.2.2‖ < 1 → (Φ q).2 ∈ U)
    (hU : ∀ C' ∈ (p 1 + p (-1)).support, C' ≠ C → Disjoint (closure U) C') :
    ∃ (s₀ : ℝ) (y : ℝ × ℝ → Fin (p σ C) → ℂ) (y' : ℝ × ℝ → Fin (p σ C) → ℝ × ℝ →L[ℝ] ℂ),
      Ends.IsSheeted K s₀ y y' ∧
      ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x) := by
  obtain ⟨c, hc, hc'⟩ := exists_isIntersectionCount hα he hu
  obtain ⟨m, hm, hmu, hm1, hZ⟩ := hu.exists_tendstoCurve hα he hX hc hc'
  have hmu' (q : ℝ × M) : m q ≠ 0 ↔ q ∈ u.image := Set.ext_iff.1 hmu q
  have h0 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1 →
      m (Φ (s, t, z)) ≠ 0 → ‖z‖ < ε := by
    obtain ⟨n, s₀, y, y', h, hy⟩ := exists_isSheeted hα hu hp hm hmu hΦ hΦU hU
    have h1 := h.tendsto_zero.norm.eventually_lt_const (norm_zero.trans_lt hε)
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 h1)
    filter_upwards [eventually_gt_atTop s₀, eventually_ge_atTop s₁] with s hs hs' t z hz h2
    obtain ⟨i, rfl⟩ := (hy (s, t) hs).le ⟨hz, (hmu' _).1 h2⟩
    exact (norm_le_pi_norm _ i).trans_lt (hs₁ s hs' (s, t) rfl)
  obtain ⟨n, s₀, y, y', h, hy, hl⟩ := hm.exists_isSheeted hΦ h0
  have hn : n = p σ C := by
    have hC (C' : Set M) (hC' : C' ∈ (p σ).support) (hne : C' ≠ C) (q : ℝ × ℝ × ℂ)
        (hq : ‖q.2.2‖ < 1) : (Φ q).2 ∉ C' := by
      refine disjoint_left.1 (hU C' ?_ hne) (subset_closure (hΦU q hq))
      rw [Finsupp.mem_support_iff] at hC' ⊢
      rw [Finsupp.add_apply]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> omega
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1
      ((hΦ.eventually_count_eq hα he hX hu hp hC hc hc').and (h0 _ one_half_pos))
    -- a height at which the values are different
    obtain ⟨s, hs, hs', hi⟩ : ∃ s, s₀ < s ∧ s₁ ≤ s ∧ Injective (y (s, 0)) := by
      have h1 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝[≠] (max s₀ s₁ + 1))
          (𝓝[≠] (max s₀ s₁ + 1, 0)) := (by fun_prop : Continuous fun s : ℝ =>
        (s, (0 : ℝ))).continuousWithinAt.tendsto_nhdsWithin fun s hs h => hs (congrArg Prod.fst h)
      have h2 := lt_add_one (max s₀ s₁)
      obtain ⟨s, h3, h4⟩ := ((h1.eventually (h.eventually_injective _
        ((le_max_left _ _).trans_lt h2))).and
          (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h2))).exists
      exact ⟨s, (le_max_left _ _).trans_lt h4, ((le_max_right _ _).trans_lt h4).le, h3⟩
    have hyi (i : Fin n) : ‖y (s, 0) i‖ < 1 ∧ m (Φ (s, 0, y (s, 0) i)) ≠ 0 :=
      (hy (s, 0) hs).ge (mem_range_self i)
    -- the curve has multiplicity one there
    have h1 (i : Fin n) : m (Φ (s, 0, y (s, 0) i)) = 1 := by
      obtain ⟨z, hz, hzi⟩ := (hmu' _).1 (hyi i).2
      have h2 := hl (s, 0) i hs hi
      rw [← eventually_map (m := Φ) (P := fun q => m q ≠ 0 → m q = m (Φ (s, 0, y (s, 0) i))),
        hΦ.map_nhds_eq (hyi i).1, ← hzi] at h2
      have h3 := (hu.2.2.2.2.1.continuousOn.continuousAt
        (hu.isOpen_interior.mem_nhds hz)).eventually h2
      have := neBot_nhdsNE z
      obtain ⟨z', h4, h5⟩ := ((hm1 z hz).and (eventually_nhdsWithin_of_eventually_nhds h3)).exists
      rw [← hzi, ← h5 (h4 ▸ one_ne_zero), h4]
    obtain ⟨k, hk⟩ := (hΦ.eventually_eq_sum hX h hy hl hs hi
      (fun i => (hs₁ s hs').2 0 _ (hyi i).1 (hyi i).2) (fun _ => hc') hZ).exists
    simp only [h1, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, raise, add_zero, (hs₁ s hs').1] at hk
    exact_mod_cast hk.symm
  subst hn
  exact ⟨s₀, y, y', h, by simpa only [hmu'] using hy⟩

end EmbeddedContact
