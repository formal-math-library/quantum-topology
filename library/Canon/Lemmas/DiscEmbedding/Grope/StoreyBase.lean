/-
Storeys over a smaller base.
-/
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleMono
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBody

/-!
# Change of the base of a storey

A storey over `X'` is a storey over any part `X` of `X'` which holds its rims.  When its body is
negligible off `X'` it is negligible off `X`: the small loops round it next to the rims die.

## Main results

* `DiscEmbedding.IsStorey.of_base`: the storey over the smaller base.
* `DiscEmbedding.IsStorey.isNegligible_storeyBody_of_base`: the body stays negligible.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Discs attached to a set are attached to any part of it which holds their rims. -/
theorem PlumbedDiscs.AttachedTo.of_subset {ι : Type*} {D : PlumbedDiscs J M ι} {X' X : Set M}
    (h : D.AttachedTo X') (hsub : X ⊆ X') (hrim : ∀ i, D.rim i ⊆ X) : D.AttachedTo X :=
  fun i x hx => ⟨fun hm => (h i x hx).1 (hsub hm), fun hn =>
    hrim i ⟨x, mem_sphere_zero_iff_norm.2 hn, rfl⟩⟩

/-- Stages attached to a set are attached to any part of it which holds their rims. -/
theorem TubedDiscs.StagesAttachedTo.of_subset {ι : Type*} {T : TubedDiscs J M ι} {X' X : Set M}
    (h : T.StagesAttachedTo X') (hsub : X ⊆ X') (hrim : ∀ i, T.rim i ⊆ X) :
    T.StagesAttachedTo X :=
  fun i x hx => ⟨fun hm => (h i x hx).1 (hsub hm), fun hn =>
    hrim i ⟨x, mem_sphere_zero_iff_norm.2 hn, rfl⟩⟩

/-- A storey over `X'` is a storey over any part of `X'` which holds its rims. -/
theorem IsStorey.of_base {X' : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X' C n P S) :
    ∀ {X : Set M}, X ⊆ X' → (∀ k (s : ℝ), C k ((s : ℂ), 0) ∈ X) → IsStorey J X C n P S := by
  induction h with
  | caps D hX hC hD =>
    exact fun hsub hrim => .caps D
      (hX.of_subset hsub fun i => by
        rw [(hC i).rim_eq]; exact range_subset_iff.2 (hrim i)) hC hD
  | stage T hX hC hoff hself _ _ ihA ihB =>
    intro X hsub hrim
    have hsock : ∀ s q (t : ℝ), T.socket s q ((t : ℂ), 0) ∈ ⋃ k, T.stage k := fun s q t =>
      mem_iUnion.2 ⟨_, T.mem_stage_iff.2
        (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset s q ⟨t, rfl⟩).1⟩)⟩
    refine .stage T (hX.of_subset hsub fun i => ?_) hC (fun q hq => (hoff q hq).mono_right hsub)
      hself (ihA (union_subset_union_left _ hsub) fun q t => Or.inr (hsock true q t))
      (ihB (union_subset_union_left _ (union_subset_union_left _ hsub))
        fun q t => Or.inl (Or.inr (hsock false q t)))
    rw [(hC i).rim_eq]
    exact range_subset_iff.2 (hrim i)

/-- Next to its rims a storey leaves what it is built on. -/
theorem IsStorey.exists_notMem_base {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) (k : κ) :
    ∃ δ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ < δ → C k (((0 : ℝ) : ℂ), (ρ : ℂ)) ∉ X := by
  suffices key : ∀ {D : PlumbedDiscs J M κ} {c : ℝ}, c < 1 →
      (∀ x : ℂ, c ≤ ‖x‖ → ‖x‖ ≤ 1 → D.toFun k (x, 0) ∈ X → ‖x‖ = 1) → D.HasCollar k (C k) →
      ∃ δ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ < δ → C k (((0 : ℝ) : ℂ), (ρ : ℂ)) ∉ X by
    cases h with
    | caps D hX hC _ =>
      exact key zero_lt_one (fun x _ hx => (hX k x (mem_closedBall_zero_iff.2 hx)).1) (hC k)
    | stage T hX hC _ _ _ _ =>
      exact key (sub_lt_self 1 (sub_pos.2 T.tubeRadius_lt_radius))
        (fun x h hx => (hX k x (T.mem_kept_of_le_norm h hx)).1) (hC k)
  intro D c hc1 hX hC
  obtain ⟨δ, hδ, hc⟩ := hC
  refine ⟨min δ (min (1 - c) 1), lt_min hδ (lt_min (sub_pos.2 hc1) one_pos), fun ρ h0 h1 hm => ?_⟩
  obtain ⟨hρδ, hρc, hρ1⟩ : ρ < δ ∧ ρ < 1 - c ∧ ρ < 1 := by simpa only [lt_min_iff] using h1
  have he := hc 0 ρ 0 (by rwa [abs_of_pos h0]) (by simpa using hδ)
  have hn : ‖(((1 - ρ : ℝ) : ℂ))‖ = 1 - ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hiff := hX ((1 - ρ : ℝ) : ℂ) (by linarith [hn]) (by linarith [hn])
  have : D.toFun k (((1 - ρ : ℝ) : ℂ), 0) ∈ X := by
    rw [show C k (((0 : ℝ) : ℂ), (ρ : ℂ)) = C k (⟨0, (0 : ℂ).re⟩, ⟨ρ, (0 : ℂ).im⟩) from rfl,
      ← he] at hm
    simpa using hm
  linarith [hiff this]

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

/-- **The body stays negligible** off a smaller base which holds the rims. -/
theorem IsStorey.isNegligible_storeyBody_of_base {X' X : Set M} {κ : Type u}
    {C : κ → ℂ × ℂ → M} {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}
    (h : IsStorey J X' C n P S) (hC : ∀ k, IsTube J circlePeriods (C k)) (hX' : IsClosed X')
    (hX : IsClosed X) (hsub : X ⊆ X') (hrim : ∀ k (s : ℝ), C k ((s : ℂ), 0) ∈ X)
    (hneg : IsNegligible (J.interior M \ X') (storeyBody P S)) :
    IsNegligible (J.interior M \ X) (storeyBody P S) := by
  obtain ⟨-, -, -, -, -, hnegl⟩ := h.storeyBody_spec hC
  refine hnegl X hX ?_ (fun k => range_subset_iff.2 (hrim k)) fun k δ hδ => ?_
  · rintro y ⟨hy, hyS⟩
    exact h.inter_eq_cores.subset ⟨hyS, hsub hy⟩
  obtain ⟨δ', hδ', hoff⟩ := h.exists_notMem_base k
  have hpos : 0 < min δ δ' := lt_min hδ hδ'
  refine ⟨0, min δ δ' / 2, by simpa using hδ, half_pos hpos,
    (half_lt_self hpos).trans_le (min_le_left _ _), fun _ => ?_⟩
  obtain ⟨e, hp, -, he⟩ := exists_openPartialHomeomorph isOpen_univ (hC k).contMDiff.contMDiffOn
    (mem_univ (((0 : ℝ) : ℂ), ((min δ δ' / 2 : ℝ) : ℂ))) ((hC k).bijective_mfderiv _)
    ((hC k).mem_interior _)
  rw [← he hp]
  refine hneg.hasNullMeridianAt ((J.isOpen_interior (n := ∞) (by simp)).sdiff hX')
    (sdiff_subset_sdiff_right hsub) e hp ?_
  rw [he hp]
  exact ⟨(hC k).mem_interior _,
    hoff _ (half_pos hpos) ((half_lt_self hpos).trans_le (min_le_right _ _))⟩

end DiscEmbedding
