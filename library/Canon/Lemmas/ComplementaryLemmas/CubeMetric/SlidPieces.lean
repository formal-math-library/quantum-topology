/-
Pieces of a cylinder cut out and glued back translated in time.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.TimeCritical
import Canon.Lemmas.ComplementaryLemmas.Manifold.ConeAnglePi

/-!
# Cutting and regluing pieces of a cylinder

The parts of `ℝ × M` over disjoint closed sets `B i` are moved in time by `τ i`.  A surface and a
metric that do not depend on the time outside the sets `B i` are moved with them, and near every
point this is a translation of the whole.

## Main definitions and results

* `ComplementaryLemmas.slidePieces B τ`: the movement.
* `ComplementaryLemmas.isConeAnglePiMetric_slidePieces`: a metric of cone angle `π` stays one.
* `ComplementaryLemmas.isTimeCriticalPoint_slidePieces_iff`: the critical points of the time move too.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {ι : Type} [Fintype ι]

variable (M) in
/-- The translation of `ℝ × M` by the time `c`. -/
abbrev slideInTime (c : ℝ) :
    (ℝ × M.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M.carrier) :=
  lineShift (𝓡 3) M.carrier c

/-! ### The movement -/

/-- The parts of `ℝ × M` over the sets `B i` moved in time by `τ i`. -/
def slidePieces (B : ι → Set M.carrier) (τ : ι → ℝ) (x : ℝ × M.carrier) : ℝ × M.carrier :=
  (x.1 + ∑ i, (B i).indicator (fun _ => τ i) x.2, x.2)

variable {B : ι → Set M.carrier}

/-- Outside the pieces nothing moves. -/
theorem slidePieces_of_notMem (τ : ι → ℝ) {x : ℝ × M.carrier} (hx : ∀ i, x.2 ∉ B i) :
    slidePieces B τ x = x := by
  refine Prod.ext ?_ rfl
  simp only [slidePieces]
  rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hx i) _, add_zero]

/-- The piece `i` moves by `τ i`. -/
theorem slidePieces_of_mem (hB : Pairwise fun i j => Disjoint (B i) (B j)) (τ : ι → ℝ)
    {x : ℝ × M.carrier} {i : ι} (hx : x.2 ∈ B i) : slidePieces B τ x = (x.1 + τ i, x.2) := by
  refine Prod.ext ?_ rfl
  simp only [slidePieces]
  rw [Finset.sum_eq_single i, indicator_of_mem hx]
  · exact fun j _ hj => indicator_of_notMem (fun h => disjoint_left.1 (hB hj) h hx) _
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Movements add up. -/
theorem slidePieces_slidePieces (τ τ' : ι → ℝ) (x : ℝ × M.carrier) :
    slidePieces B τ (slidePieces B τ' x) = slidePieces B (τ + τ') x := by
  refine Prod.ext ?_ rfl
  simp only [slidePieces, Pi.add_apply, indicator_add, Finset.sum_add_distrib]
  ring

/-- The movement by zero. -/
theorem slidePieces_zero (x : ℝ × M.carrier) : slidePieces B 0 x = x := by
  simp [slidePieces]

/-- Moving forth and back. -/
theorem slidePieces_neg_slidePieces (τ : ι → ℝ) (x : ℝ × M.carrier) :
    slidePieces B (-τ) (slidePieces B τ x) = x := by
  rw [slidePieces_slidePieces, neg_add_cancel, slidePieces_zero]

/-- Moving back and forth. -/
theorem slidePieces_slidePieces_neg (τ : ι → ℝ) (x : ℝ × M.carrier) :
    slidePieces B τ (slidePieces B (-τ) x) = x := by
  rw [slidePieces_slidePieces, add_neg_cancel, slidePieces_zero]

/-- A point lies in a moved set when it lies in the set after moving it back. -/
theorem mem_image_slidePieces_iff (τ : ι → ℝ) {S : Set (ℝ × M.carrier)} {x : ℝ × M.carrier} :
    x ∈ slidePieces B τ '' S ↔ slidePieces B (-τ) x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [slidePieces_neg_slidePieces]
  · exact fun h => ⟨_, h, slidePieces_slidePieces_neg τ x⟩

/-- Near every point of `M` the pieces move by one time, or nothing moves. -/
theorem exists_slidePieces_eq (hc : ∀ i, IsClosed (B i))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (τ : ι → ℝ) (y₀ : M.carrier) :
    ∃ c : ℝ, (∀ t, slidePieces B τ (t, y₀) = (t + c, y₀)) ∧
      ∀ᶠ y in 𝓝 y₀, (∀ t, slidePieces B τ (t, y) = (t + c, y)) ∨ ∀ i, y ∉ B i := by
  by_cases h : ∃ i, y₀ ∈ B i
  · obtain ⟨i, hi⟩ := h
    refine ⟨τ i, fun t => slidePieces_of_mem hB τ hi, ?_⟩
    have : ∀ᶠ y in 𝓝 y₀, ∀ j, j ≠ i → y ∉ B j := Filter.eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact ((hc j).isOpen_compl.eventually_mem fun h => disjoint_left.1 (hB hj) h hi).mono
          fun y hy _ => hy
    refine this.mono fun y hy => ?_
    by_cases hyi : y ∈ B i
    · exact Or.inl fun t => slidePieces_of_mem hB τ hyi
    · refine Or.inr fun j => ?_
      by_cases hj : j = i
      exacts [hj ▸ hyi, hy j hj]
  · exact ⟨0, fun t => (slidePieces_of_notMem τ fun i hy => h ⟨i, hy⟩).trans (by rw [add_zero]),
      (Filter.eventually_all.2 fun j => (hc j).isOpen_compl.eventually_mem fun hy => h ⟨j, hy⟩).mono
        fun y hy => Or.inr hy⟩

/-! ### Sets and metrics that do not depend on the time outside the pieces -/

/-- Near every point the moved set is the set translated by one time. -/
theorem exists_slideInTime_eq (hc : ∀ i, IsClosed (B i))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (τ : ι → ℝ) (x₀ : ℝ × M.carrier) :
    ∃ c : ℝ, slidePieces B τ x₀ = slideInTime M c x₀ ∧
      ∀ᶠ x in 𝓝 x₀, slidePieces B τ x = slideInTime M c x ∨ ∀ i, x.2 ∉ B i := by
  obtain ⟨c, h₀, h⟩ := exists_slidePieces_eq hc hB τ x₀.2
  exact ⟨c, h₀ x₀.1, ((continuous_snd.tendsto x₀).eventually h).mono fun x hx =>
    hx.imp_left fun h => h x.1⟩

variable {S : Set (ℝ × M.carrier)}
  {g g' : ∀ x : ℝ × M.carrier, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ]
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ] ℝ}

/-- **Moved metrics.**  A metric of cone angle `π` along `S`, with both independent of the time
outside the pieces, has cone angle `π` along the moved set after moving the pieces. -/
theorem isConeAnglePiMetric_slidePieces (hc : ∀ i, IsClosed (B i))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hS : ∀ t t' y, (∀ i, y ∉ B i) → ((t, y) ∈ S ↔ (t', y) ∈ S))
    (hg : ∀ t t' y, (∀ i, y ∉ B i) →
      ∀ a b : ℝ × EuclideanSpace ℝ (Fin 3), g (t, y) a b = g (t', y) a b)
    (h : Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) S g) (τ : ι → ℝ)
    (hg' : ∀ x, ∀ a b : ℝ × EuclideanSpace ℝ (Fin 3), g' x a b = g (slidePieces B (-τ) x) a b) :
    Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (slidePieces B τ '' S) g' := by
  refine isConeAnglePiMetric_of_locally fun x₀ _ => ?_
  obtain ⟨c, -, hev⟩ := exists_slideInTime_eq hc hB (-τ) x₀
  refine ⟨_, _, isConeAnglePiMetric_translate h c, hev.mono fun x hx => ?_⟩
  have key : (x ∈ slidePieces B τ '' S ↔ slideInTime M c x ∈ S) ∧
      ∀ a b : ℝ × EuclideanSpace ℝ (Fin 3), g' x a b = g (slideInTime M c x) a b := by
    rw [mem_image_slidePieces_iff]
    rcases hx with hx | hx
    · exact ⟨by rw [hx], fun a b => by rw [hg', hx]⟩
    · have e := slidePieces_of_notMem (-τ) hx
      exact ⟨by rw [e]; exact hS _ _ _ hx, fun a b => by rw [hg', e]; exact hg _ _ _ hx a b⟩
  exact ⟨key.1, ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => key.2 a b⟩

/-- A closed set that does not depend on the time outside the pieces stays closed. -/
theorem isClosed_image_slidePieces (hc : ∀ i, IsClosed (B i))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hS : ∀ t t' y, (∀ i, y ∉ B i) → ((t, y) ∈ S ↔ (t', y) ∈ S)) (h : IsClosed S) (τ : ι → ℝ) :
    IsClosed (slidePieces B τ '' S) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_)
  obtain ⟨c, h₀, hev⟩ := exists_slideInTime_eq hc hB (-τ) x₀
  rw [mem_compl_iff, mem_image_slidePieces_iff, h₀] at hx₀
  have ht := (slideInTime M c).continuous.continuousAt.preimage_mem_nhds
    (h.isOpen_compl.mem_nhds hx₀)
  filter_upwards [hev, ht] with x hx hxS
  rw [mem_compl_iff, mem_image_slidePieces_iff]
  rcases hx with hx | hx
  · rwa [hx]
  · rw [slidePieces_of_notMem (-τ) hx]
    exact fun hm => hxS ((hS _ _ _ hx).1 hm)

/-! ### Critical points -/

/-- A critical point of the time on a set, seen on a set that near it is a translate. -/
theorem IsTimeCriticalPoint.translate {S' : Set (ℝ × M.carrier)} {p : ℝ × M.carrier}
    (hp : IsTimeCriticalPoint S' p) {c : ℝ}
    (h : ∀ᶠ x in 𝓝 p, x ∈ S' ↔ slideInTime M c x ∈ S) :
    IsTimeCriticalPoint S (slideInTime M c p) := by
  refine ⟨h.self_of_nhds.1 hp.1, fun γ h0 hγ hS => ?_⟩
  have hinv : ∀ x : ℝ × M.carrier, slideInTime M c ((slideInTime M c).symm x) = x :=
    (slideInTime M c).apply_symm_apply
  have hδ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ((slideInTime M c).symm ∘ γ) 0 :=
    (((slideInTime M c).symm.contMDiff _).mdifferentiableAt (by simp)).comp 0 hγ
  have h0' : ((slideInTime M c).symm ∘ γ) 0 = p := by
    rw [Function.comp_apply, h0, Diffeomorph.symm_apply_apply]
  have := hp.2 ((slideInTime M c).symm ∘ γ) h0' hδ (by
    have ht := hδ.continuousAt.tendsto
    rw [h0'] at ht
    filter_upwards [ht.eventually h, hS] with r hr hrS
    exact hr.2 (by rwa [Function.comp_apply, hinv]))
  have e : (fun r => (((slideInTime M c).symm ∘ γ) r).1) = fun r => (γ r).1 - c := rfl
  rwa [e, deriv_sub_const] at this

/-- **The critical points of the time move with the pieces** of a set that does not depend on the
time outside them. -/
theorem isTimeCriticalPoint_slidePieces_iff (hc : ∀ i, IsClosed (B i))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hS : ∀ t t' y, (∀ i, y ∉ B i) → ((t, y) ∈ S ↔ (t', y) ∈ S)) (τ : ι → ℝ)
    (p : ℝ × M.carrier) :
    IsTimeCriticalPoint (slidePieces B τ '' S) p ↔
      IsTimeCriticalPoint S (slidePieces B (-τ) p) := by
  obtain ⟨c, h₀, hev⟩ := exists_slideInTime_eq hc hB (-τ) p
  have hev' : ∀ᶠ x in 𝓝 p, x ∈ slidePieces B τ '' S ↔ slideInTime M c x ∈ S :=
    hev.mono fun x hx => by
      rw [mem_image_slidePieces_iff]
      rcases hx with hx | hx
      · rw [hx]
      · rw [slidePieces_of_notMem (-τ) hx]
        exact hS _ _ _ hx
  have hinv : ∀ x : ℝ × M.carrier, slideInTime M (-c) (slideInTime M c x) = x := fun x =>
    Prod.ext (add_neg_cancel_right x.1 c) rfl
  have hinv' : ∀ x : ℝ × M.carrier, slideInTime M c (slideInTime M (-c) x) = x := fun x =>
    Prod.ext (neg_add_cancel_right x.1 c) rfl
  rw [h₀]
  refine ⟨fun hp => hp.translate hev', fun hp => ?_⟩
  have := hp.translate (c := -c) (S := slidePieces B τ '' S) (by
    have ht : Tendsto (slideInTime M (-c)) (𝓝 (slideInTime M c p)) (𝓝 p) := by
      have := (slideInTime M (-c)).continuous.tendsto (slideInTime M c p)
      rwa [hinv] at this
    filter_upwards [ht.eventually hev'] with x hx
    rw [hx, hinv'])
  rwa [hinv] at this

end ComplementaryLemmas
