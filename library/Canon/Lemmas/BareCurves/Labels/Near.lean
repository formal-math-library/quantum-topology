/-
Maps and branches near the branches of a given map.
-/
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Branches near the branches of a map

Properties of the branches near those of a map `u` hold, in some order, for all branches of the maps
near `u`, and for the branches of `u` itself.

## Main results

* `BareCurves.Labels.eventually_exists_perm`, `BareCurves.Labels.eventually_forall`: the branches of
  nearby maps.
* `BareCurves.Labels.self_of_near`: the branches of the map itself.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Labels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {N : ℕ} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : BareMap L} {P : Finset u.carrier}

section Family

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X}
  {D : Labels σ J L N F} {t : T}

/-- Maps with branches near those of `u` are near `u`. -/
theorem tendsto_near (k : Fin N) :
    Tendsto (fun x => x.1.2) (D.near t u k P) (nearly (σ t) (J t) u P) :=
  (tendsto_snd.comp tendsto_fst).mono_left inf_le_left

/-- Properties of the branches near those of `u` hold for all branches of the maps near `u`, in some
order. -/
theorem eventually_exists_perm
    {R : Fin N → (T × Σ v : BareMap L, u.carrier → v.carrier) × Fin N → Prop}
    (h : ∀ k, ∀ᶠ x in D.near t u k P, R k x) : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      ∃ π : Equiv.Perm (Fin N), ∀ k, R k (q, π k) := by
  choose O hO hP ε hε h using fun k => mem_near.1 (h k)
  obtain ⟨r, h1, hr⟩ : ∃ r, (∀ k, r ≤ ε k) ∧ 0 < r := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, r ≤ ε k := eventually_all.2 fun k =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε k))
    exact (h1.and self_mem_nhdsWithin).exists
  filter_upwards [eventually_all.2 h, D.continuity t u P (⋂ k, O k) (isOpen_iInter_of_finite hO)
    (subset_iInter hP) r hr] with q h4 ⟨π, hπ⟩
  exact ⟨π, fun k => h4 k (π k) fun p hp => (hπ k p fun h => hp (mem_iInter.1 h k)).trans (h1 k)⟩

/-- Properties of the branches near those of `u`, with a parameter, hold for all branches of the
maps near `u`. -/
theorem eventually_forall (D : Labels σ J L N F) {Y : Type*} {ℱ : Filter Y}
    {p : Y × (T × Σ v : BareMap L, u.carrier → v.carrier) × Fin N → Prop}
    (h : ∀ k, ∀ᶠ x in ℱ ×ˢ D.near t u k P, p x) :
    ∀ᶠ x in ℱ ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P), ∀ l, p (x.1, x.2, l) := by
  choose R hR S hS h using fun k => eventually_prod_iff.1 (h k)
  filter_upwards [(eventually_all.2 hR).prod_mk (eventually_exists_perm hS)] with x ⟨h1, π, h2⟩ l
  simpa using h _ (h1 _) (h2 (π.symm l))

/-- The map `u` itself is near its branches. -/
theorem self_of_near (hu : IsNearlyHolomorphic (σ t) (J t) u) {k : Fin N}
    {R : (T × Σ v : BareMap L, u.carrier → v.carrier) × Fin N → Prop}
    (h : ∀ᶠ x in D.near t u k P, R x) : R ((t, ⟨u, id⟩), k) := by
  obtain ⟨O, -, -, ε, hε, h⟩ := mem_near.1 h
  have h1 : (pure ⟨u, id⟩ : Filter (Σ v : BareMap L, u.carrier → v.carrier)) ≤
      nearly (σ t) (J t) u P := le_inf (BareMap.pure_le_exactApproach (e := .refl _ _ _)
        BorderedRiemannSurface.isBiholomorphism_refl rfl P) (by simpa using hu)
  exact eventually_pure.1 (h.filter_mono (prod_pure_pure.ge.trans (prod_mono (pure_le_nhds t) h1)))
    k fun p _ => by simpa using hε.le

end Family

end BareCurves.Labels
