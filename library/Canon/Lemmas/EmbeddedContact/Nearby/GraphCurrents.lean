/-
Small complex graphs over official curves of index one are curves of index one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Nearby.DisjointCylinders
import Canon.Lemmas.EmbeddedContact.Nearby.Embedded
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCurve
import Canon.Lemmas.EmbeddedContact.Nearby.GraphIndex
import Canon.Lemmas.EmbeddedContact.Nearby.GraphLimits
import Canon.Lemmas.EmbeddedContact.Nearby.SheetedEnds
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.Nearby.ThinSequence
import Canon.Lemmas.EmbeddedContact.Nearby.TurnedCharts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurningSheets

/-!
# Complex graphs over curves of index one

Let a symplectisation be changed in thin tubes about the short closed orbits.  If the graph of a
small section over an official curve of index one is a complex surface for the new structure, then
it is an embedded holomorphic curve.  It does not meet the cylinders of the current of the official
curve, its index together with them is one, and near the closed orbits its sheets turn round each
other as often as possible.

## Main results

* `EmbeddedContact.TendstoCurrent.eventually_hasTurningSheets`: the sheets of curves that tend to an
  official curve.
* `EmbeddedContact.exists_forall_hasTamedIndex`: the curves that are graphs, for all short orbit
  sets and all of finitely many official curves.
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat Filter Function Manifold3 Metric Set Topology
open FarFloer.Taubes
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {P N q : Set M →₀ ℕ} {u : Parametrisation M}

/-- **The sheets** of the curves at a closed orbit turn round each other as often as possible. -/
theorem TendstoCurrent.eventually_hasTurningSheets (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n)
    {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} (hs : IsNearSequence o α J L α' X')
    (hu : u.IsCurve α J) (hc : ¬ IsOrbitCylinder α u) (hPN : u.HasEnds α P N)
    (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
    {v : ℕ → Parametrisation M} (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
    {C : Set M} (hC : C ∈ reebOrbits α) (hCc : HasCharts α J α' X' C) (σ : ℤˣ) :
    ∀ᶠ n in atTop, HasTurningSheets (α' n) (X' n) σ C (v n).image := by
  classical
  obtain ⟨U, hU, hU'⟩ := exists_mem_nhdsSet_forall_disjoint hα (P := P + N) (fun C hC =>
    (Finset.mem_union.1 (Finsupp.support_add hC)).elim (hPN.isOrbitSet.1 C) (hPN.isOrbitSet.2 C)) hC
  obtain ⟨θ, K, Φ, K', Φ', hΦ⟩ := hCc U hU
  have key {σ : ℤˣ} {θ : ℝ} {K Φ K' Φ'} (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ') :
      ∀ᶠ n in atTop, HasTurningSheets (α' n) (X' n) σ C (v n).image := by
    obtain ⟨S, d, h1⟩ := h.exists_isSheeted hα hn he hreg hs hu hc hI hΦ hU'
    filter_upwards [h1] with n ⟨y, y', hy, hyu, W, hW, hb⟩
    exact ⟨K' n, Φ' n, θ, S, d, y, y', W, hΦ.forall_isFibredChart n, hΦ.forall_hasRotation n, hy,
      fun x hx => ⟨(hyu x hx).1, (hyu x hx).2, hW x.1 hx⟩, hb⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [key hΦ, key hΦ.turn]

variable {ι : Type*} {Ψ : ι → ℝ × ℂ → M}

omit [CompactSpace M] in
/-- The orbits of an orbit set of small action are among the short orbits. -/
theorem exists_eq_range_of_action_lt (hα : IsContactForm o α)
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    {Q : Set M →₀ ℕ} (hQ : IsOrbitSet α Q) (hQL : action α Q < L) {C : Set M} (hC : Q C ≠ 0) :
    ∃ i, C = range fun t => Ψ i (t, 0) := by
  obtain ⟨γ, T', hγ, rfl⟩ := hQ C (Finsupp.mem_support_iff.2 hC)
  refine hL γ T' hγ (lt_of_le_of_lt ?_ hQL)
  exact (sInf_period_eq hα hγ).symm.trans_le (sInf_period_le_action (Finsupp.mem_support_iff.2 hC))

end

section ThinChanges

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {P N q : Set M →₀ ℕ} {u : Parametrisation M} {E : TangentBundle (𝓡 3) M → M}

variable {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {r C : ℝ}

/-- **Small complex graphs** over one official curve. -/
theorem eventually_forall_hasTamedIndex (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hΨγ : ∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L)
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t) (hr : 0 < r)
    (hG : ∀ i, HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r C (G i))
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hE : IsLocalAddition E)
    {σ : u.Domain → ℤˣ} {l : u.Domain → ℤ}
    {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
    {S : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hu : IsFramedCurve α J u σ l f Y S A) (hu0 : ¬ IsOrbitCylinder α u)
    (hPN : u.HasEnds α P N) (hq : action α (P + q) < L)
    (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ δ ∈ Ioc 0 t,
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space),
      IsThinChange o α J L T Ψ B G r C δ α' X' → ∀ g : u.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior →
      (∀ z ∈ u.interior, ‖fieldJet Y g z‖ ≤ t) →
      (∀ p ∈ u.punctures, Tendsto (fieldJet Y g) (𝓝[≠] p) (𝓝 0)) →
      HasComplexPlanes X' (moved E u (frameSection α J u f g ())) →
        ∃ (v : Parametrisation M) (φ : u.Domain → v.Domain), v.IsTamedCurve α' X' ∧
          BijOn φ u.interior v.interior ∧
          IsCarried (moved E u (frameSection α J u f g ())) v φ ∧
          (∀ ζ ∈ v.interior, Injective (curveDeriv v ζ)) ∧ InjOn v.map v.interior ∧
          (∀ C ∈ q.support, Disjoint v.image (univ ×ˢ C)) ∧
          HasTamedIndex α J α' X' (P + q) (N + q) (.single v.image 1 + cylinderCurrent q) 1 ∧
          (∀ C ∈ q.support, HasTurningEnds α' X' C (q C) v.image) ∧
          ∀ (i : ι) (σ : ℤˣ), HasTurningSheets α' X' σ (range fun t => Ψ i (t, 0)) v.image := by
  rw [eventually_iff, mem_nhdsGT_iff_exists_Ioc_subset]
  refine exists_forall_of_forall_seq fun t ht0 ht => ?_
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_forall] at hc
  choose δ hδ α' X' h g hg hgr hgd hgc hnot using hc
  obtain ⟨hi, hq0, hqd, -, -⟩ := hI.eq_add hα hn he hreg hu.isCurve hu0 hPN
  obtain ⟨n₀, hs, hC⟩ := IsThinChange.isNearSequence hα hJ hΨ hΨγ hd hB hB0 hr hG
    (fun n => (hδ n).1) (squeeze_zero (fun n => (hδ n).1.le) (fun n => (hδ n).2) ht) h
  -- charts at all orbits
  have hNP : action α N ≤ action α P := ((hu.isCurve.isTamedCurve hα hJ).action_le_of_hasEnds hα
    (isTamedStructure_complexStructure hα hJ) hPN).1
  rw [action_add] at hq
  have hC' (C : Set M) (hC0 : P C ≠ 0 ∨ N C ≠ 0 ∨ q C ≠ 0) :
      HasCharts α J (fun n => α' (n + n₀)) (fun n => X' (n + n₀)) C := by
    have h1 := action_nonneg (α := α) (q := P)
    have h2 := action_nonneg (α := α) (q := q)
    have h3 {Q : Set M →₀ ℕ} := exists_eq_range_of_action_lt hα hL (Q := Q) (C := C)
    obtain ⟨i, rfl⟩ := hC0.elim (h3 hPN.isOrbitSet.1 (by linarith)) fun hC0 =>
      hC0.elim (h3 hPN.isOrbitSet.2 (by linarith)) (h3 hq0 (by linarith))
    exact hC i
  -- the graphs are curves for large `n`
  obtain ⟨r₀, hr₀, h38⟩ := exists_forall_isTamedCurve hα hn hJ hE hu hi hPN
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (ht.eventually_le_const hr₀)
  let j (n : ℕ) := n + n₁ + n₀
  have hj (n : ℕ) : t (j n) ≤ r₀ := hn₁ _ (by simp only [j]; omega)
  have hn₁' : StrictMono (· + n₁) := strictMono_id.add_const n₁
  have hs' : IsNearSequence o α J L (fun n => α' (j n)) (fun n => X' (j n)) := hs.comp hn₁'
  have hC'' (C : Set M) (hC0 : P C ≠ 0 ∨ N C ≠ 0 ∨ q C ≠ 0) :
      HasCharts α J (fun n => α' (j n)) (fun n => X' (j n)) C := (hC' C hC0).comp hn₁'
  have hCPN (C : Set M) (hC : C ∈ (P + N).support) :
      HasCharts α J (fun n => α' (j n)) (fun n => X' (j n)) C := by
    refine hC'' C ?_
    by_contra! h1
    simp [h1] at hC
  choose v φ hv hve hvi hφ hφ' using fun n => h38 (α' (j n)) (X' (j n)) (h _).isContactForm
    (h _).isTamedStructure (fun C hC σ => by
      obtain ⟨θ, K, Φ, K', Φ', hΦ⟩ := hCPN C hC univ univ_mem
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ⟨K' n, Φ' n, hΦ.forall_isFibredChart n, hΦ.forall_isNondegenerateTube n⟩
      · exact ⟨_, _, hΦ.turn.forall_isFibredChart n, hΦ.turn.forall_isNondegenerateTube n⟩)
    (g (j n)) (hg _) (fun z hz => (hgr _ z hz).trans (hj n)) (hgd _) (hgc _)
  have hlim := IsFramedCurve.tendstoCurrent hα hn hJ hE hu hPN he hu0 hs' (g := fun n => g (j n))
    (r := fun n => t (j n)) (ht.comp (tendsto_atTop_mono (fun n => by simp only [j, id]; omega)
      tendsto_id)) (fun n => ⟨hg _, hgr _⟩) (fun n => ⟨hv n, hve n⟩) φ fun n => ⟨hφ n, hφ' n⟩
  have hCq (C : Set M) (hC : C ∈ q.support) :
      HasCharts α J (fun n => α' (j n)) (fun n => X' (j n)) C :=
    hC'' C (.inr (.inr (Finsupp.mem_support_iff.1 hC)))
  have h41 := (Finset.eventually_all q.support).2 fun C hC =>
    hlim.eventually_disjoint hα hn he hreg hs' hu.isCurve hu0 hI (Finsupp.mem_support_iff.1 hC)
      (hCq C hC)
  have h41' := (Finset.eventually_all q.support).2 fun C hC =>
    hlim.eventually_hasTurningEnds hα hn he hreg hs' hu.isCurve hu0 hI
      (Finsupp.mem_support_iff.1 hC) (hCq C hC)
  have h24 := eventually_all.2 fun i => eventually_all.2 fun σ =>
    hlim.eventually_hasTurningSheets hα hn he hreg hs' hu.isCurve hu0 hPN hI
      ⟨_, _, (hΨγ i).1, rfl⟩ ((hC i).comp hn₁') σ
  have h42 := TendstoCurrent.eventually_hasTamedIndex hα hn he hs' hI hlim (by rwa [action_add])
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := ((hlim.eventually_injOn hα hn he hreg hs' hu.isCurve hu0 hI
    hCPN).and (h41.and (h42.and (h41'.and h24)))).exists
  exact hnot (j n) (v n) (φ n) ⟨hv n, hφ n, hφ' n, hvi n, hn1, hn2, hn3, hn4, hn5⟩

/-- **Small complex graphs** of a thin change over official curves of index one are embedded curves
of index one. -/
theorem exists_forall_hasTamedIndex (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hΨγ : ∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L)
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t) (hr : 0 < r)
    (hG : ∀ i, HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r C (G i))
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hE : IsLocalAddition E) {κ : Type*} [Finite κ]
    {u : κ → Parametrisation M} {σ : ∀ i, (u i).Domain → ℤˣ} {l : ∀ i, (u i).Domain → ℤ}
    {f : ∀ i, (u i).Domain → ℝ × Space} {Y : ∀ i, (u i).Domain → ℂ}
    {S : ∀ i, (u i).Domain → ℂ →L[ℝ] ℂ} {A : ∀ i, (u i).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hu : ∀ i, IsFramedCurve α J (u i) (σ i) (l i) (f i) (Y i) (S i) (A i) ∧
      ¬ IsOrbitCylinder α (u i)) : ∃ r₀ > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀,
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space),
      IsThinChange o α J L T Ψ B G r C δ α' X' → ∀ (i : κ) (g : (u i).Domain → ℂ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (u i).interior →
      (∀ z ∈ (u i).interior, ‖fieldJet (Y i) g z‖ ≤ r₀) →
      (∀ p ∈ (u i).punctures, Tendsto (fieldJet (Y i) g) (𝓝[≠] p) (𝓝 0)) →
      HasComplexPlanes X' (moved E (u i) (frameSection α J (u i) (f i) g ())) →
      ∀ p m q : Set M →₀ ℕ, action α p < L →
      HasECHIndex α J p m (.single (u i).image 1 + cylinderCurrent q) 1 →
        ∃ (v : Parametrisation M) (φ : (u i).Domain → v.Domain), v.IsTamedCurve α' X' ∧
          BijOn φ (u i).interior v.interior ∧
          IsCarried (moved E (u i) (frameSection α J (u i) (f i) g ())) v φ ∧
          (∀ ζ ∈ v.interior, Injective (curveDeriv v ζ)) ∧ InjOn v.map v.interior ∧
          (∀ C ∈ q.support, Disjoint v.image (univ ×ˢ C)) ∧
          HasTamedIndex α J α' X' p m (.single v.image 1 + cylinderCurrent q) 1 ∧
          (∀ C ∈ q.support, HasTurningEnds α' X' C (q C) v.image) ∧
          ∀ (j : ι) (σ : ℤˣ), HasTurningSheets α' X' σ (range fun t => Ψ j (t, 0)) v.image := by
  choose P N hPN using fun i => Parametrisation.exists_hasEnds (α := α) (u := u i)
    (hu i).1.isCurve.2.2.2.2.2.2.1
  have key := eventually_all.2 fun i => (eventually_all_finite
    (finite_setOf_action_le hα hn L)).2 fun q _ => eventually_imp_distrib_left.2 fun hI =>
      eventually_imp_distrib_left.2 fun hq =>
        eventually_forall_hasTamedIndex hα hJ hΨ hΨγ hL hd hB hB0 hr hG hn he hreg hE (hu i).1
          (hu i).2 (hPN i) (q := q) hq hI
  obtain ⟨t, ht0, ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  refine ⟨t, ht0, t, ht0, fun δ hδ α' X' h i g hg hgr hgd hgc p m q hpL hI => ?_⟩
  obtain ⟨-, hq0, -, rfl, rfl⟩ := hI.eq_add hα hn he hreg (hu i).1.isCurve (hu i).2 (hPN i)
  have h1 := action_nonneg (α := α) (q := P i)
  exact ht ⟨ht0, le_rfl⟩ i q ⟨hq0, by rw [action_add] at hpL; linarith⟩ hI hpL δ hδ α' X' h g hg hgr
    hgd hgc

end ThinChanges

end EmbeddedContact
