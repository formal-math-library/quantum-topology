/-
Two dots may be moved from one cap of a cut neck to the other.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.MoveDot
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Levels

/-!
# Two dots on a cap

A neck with a dot above or below the place where it is cut has the same class.  So in a local theory
of dotted surfaces two dots on the upper one of two caps may be replaced by two dots on the lower
one.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_eq_of_caps`
-/

open Set Function Metric FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The heights are squeezed between `-1` and `1`, and the caps stay where they are. -/
theorem exists_squeeze_caps : ∃ j : ℝ → ℝ, IsWindow univ (Prod.map (id : ℂ → ℂ) j) ∧
    (∀ s, |j s| < 1) ∧ (∀ s, |s| ≤ 1 / 2 → j s = s) ∧ (∀ s, capProfile (j s) = capProfile s) ∧
      ∀ t, t ∈ range j ∨ 1 / 2 ≤ |t| := by
  obtain ⟨j, hj, hji, hjd, hjr, hj1⟩ := exists_embedding_ball (0 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at hj1
  refine ⟨j, ?_, fun s => ?_, hj1, fun s => ?_, fun t => ?_⟩
  · have := isWindow_prodMap contDiff_id hj injective_id hji
      (fun z => by rw [fderiv_id]; exact bijective_id) hjd (subset_univ _) (subset_univ _)
    rwa [univ_prod_univ] at this
  · simpa using hjr (mem_range_self s)
  · rcases le_or_gt |s| (1 / 2) with h | h
    · rw [hj1 s h]
    · rw [capProfile_of_le_abs h.le, capProfile_of_le_abs]
      by_contra! h1
      rw [← hji (hj1 _ h1.le)] at h
      exact lt_asymm h h1
  · rcases le_total |t| (1 / 2) with h | h
    exacts [Or.inl ⟨t, hj1 t h⟩, Or.inr h]

/-- The neck is a closed set. -/
theorem isClosed_neck : IsClosed neck :=
  isClosed_eq (by fun_prop) continuous_const

/-- The neck is a smooth surface. -/
theorem isSurfaceAt_neck {p : ℂ × ℝ} (hp : p ∈ neck) : IsSurfaceAt neck p := by
  have h : ∀ q : ℂ × ℝ, q ∈ neck ↔ ‖q.1‖ ^ 2 = 1 := fun q =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg q.1) two_ne_zero).symm
  rw [show neck = {q : ℂ × ℝ | ‖q.1‖ ^ 2 = 1} from Set.ext h]
  exact isSurfaceAt_revolution (f := fun _ => 1) contDiff_const
    (fun _ h => absurd h one_ne_zero) ((h p).1 hp)

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- The neck that is cut into two given caps, with a dot at the height `r` above or below them. -/
theorem exists_neck_of_caps {W : S} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow Ω e)
    (hW : L.LooksLike e caps ∅ W) {r : ℝ} (hr : 1 ≤ |r|) :
    ∃ N W₁ W₂, L.carrier N = L.carrier W \ range e ∪ e '' neck ∧
      L.dots N = insert (e (1, r)) (L.dots W) ∧ L.carrier W₁ = L.carrier W ∧
      L.dots W₁ = insert (e (1, 1 / 2)) (insert (e (1, r)) (L.dots W)) ∧
      L.carrier W₂ = L.carrier W ∧
      L.dots W₂ = insert (e (1, -(1 / 2))) (insert (e (1, r)) (L.dots W)) ∧
      L.cls N = L.cls W₁ + L.cls W₂ := by
  obtain ⟨j, hj, hj1, hjs, hjc, hjr⟩ := exists_squeeze_caps
  obtain ⟨N, hN, aN⟩ := L.exists_implant W he hW.1 isClosed_neck (fun _ => isSurfaceAt_neck)
    ((isCompact_closedBall _ _).prod isCompact_Icc) (fun q hq => (mem_caps_iff hq).symm)
    (finite_singleton ((1 : ℂ), r)) (singleton_subset_iff.2 (by simp [neck]))
  have hNd : L.dots N = insert (e (1, r)) (L.dots W) :=
    eq_insert_of_preimage_eq he.injective hW.2 hN.2 aN.2
  have he' : IsWindow Ω (e ∘ Prod.map id j) := he.precomp hj
  have hN' : L.LooksLike (e ∘ Prod.map id j) neck ∅ N := by
    refine ⟨by rw [preimage_comp, hN.1]; rfl, ?_⟩
    rw [preimage_comp, hN.2]
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have h1 : j q.2 = r := congrArg Prod.snd hq
    exact (hj1 q.2).not_ge (h1 ▸ hr)
  have hcap : ∀ s : ℝ, |s| = 1 / 2 → ((1 : ℂ), s) ∈ caps := fun s hs => by
    simp [caps, capProfile_of_le_abs hs.ge]
  obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, hsum⟩ := L.exists_neckCut N he' hN'
    (hcap (1 / 2) (abs_of_pos (by norm_num))) (by norm_num)
    (hcap (-(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)])) (by norm_num)
  have key : ∀ U P, L.LooksLike (e ∘ Prod.map id j) caps P U →
      L.AgreeOff (e ∘ Prod.map id j) N U → L.carrier U = L.carrier W := fun U P hU aU => by
    refine eq_of_preimage_eq (e := e ∘ Prod.map id j) ?_ ?_
    · rw [hU.1, preimage_comp, hW.1]
      ext q
      show ‖q.1‖ ^ 2 = capProfile q.2 ↔ ‖q.1‖ ^ 2 = capProfile (j q.2)
      rw [hjc]
    · rw [← aU.1]
      ext v
      refine and_congr_left fun hv => ?_
      by_cases hve : v ∈ range e
      · obtain ⟨⟨z, t⟩, rfl⟩ := hve
        have ht : 1 / 2 ≤ |t| := (hjr t).resolve_left fun ⟨s, hs⟩ => hv ⟨(z, s), by simp [hs]⟩
        have h1 : e (z, t) ∈ L.carrier N ↔ ‖z‖ = 1 := Set.ext_iff.1 hN.1 (z, t)
        have h2 : e (z, t) ∈ L.carrier W ↔ ‖z‖ ^ 2 = capProfile t := Set.ext_iff.1 hW.1 (z, t)
        rw [h1, h2, capProfile_of_le_abs ht, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
      · exact (aN.mem_iff hve).1.symm
  refine ⟨N, W₁, W₂, ?_, hNd, key _ _ h₁ a₁, ?_, key _ _ h₂ a₂, ?_, hsum⟩
  · refine eq_of_preimage_eq (e := e) ?_ ?_
    · rw [hN.1, preimage_union, he.injective.preimage_image, preimage_sdiff]
      simp
    · rw [← aN.1, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty,
        sdiff_idem]
  · rw [← hNd, eq_insert_of_preimage_eq he'.injective hN'.2 h₁.2 a₁.2, comp_apply, Prod.map_apply,
      hjs (1 / 2) (abs_of_pos (by norm_num)).le, id]
  · rw [← hNd, eq_insert_of_preimage_eq he'.injective hN'.2 h₂.2 a₂.2, comp_apply, Prod.map_apply,
      hjs (-(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)]), id]

/-- **Two dots move from cap to cap.**  Where a surface consists of two caps, two dots on the upper
cap may be replaced by two dots on the lower cap. -/
theorem cls_eq_of_caps {W U U' : S} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow Ω e)
    (hW : L.LooksLike e caps ∅ W) (hU : L.carrier U = L.carrier W)
    (hUd : L.dots U = insert (e (1, 1 / 2)) (insert (e (1, 1)) (L.dots W)))
    (hU' : L.carrier U' = L.carrier W)
    (hUd' : L.dots U' = insert (e (1, -(1 / 2))) (insert (e (1, -1)) (L.dots W))) :
    L.cls U = L.cls U' := by
  have hd : ∀ q, e q ∉ L.dots W := fun q hq => notMem_empty q (hW.2.subset hq)
  have hT : ∀ a b : ℝ, IsPreconnected (e '' ({1} ×ˢ Icc a b)) := fun a b =>
    (isPreconnected_singleton.prod isPreconnected_Icc).image e he.contDiff.continuous.continuousOn
  have hmem : ∀ {a b s : ℝ}, a ≤ s → s ≤ b → e (1, s) ∈ e '' ({1} ×ˢ Icc a b) := fun h h' =>
    mem_image_of_mem e (mk_mem_prod rfl ⟨h, h'⟩)
  have hcap : ∀ s : ℝ, 1 / 2 ≤ |s| → e (1, s) ∈ L.carrier W := fun s hs =>
    hW.1.superset (by simp [caps, capProfile_of_le_abs hs] : ((1 : ℂ), s) ∈ caps)
  have hne : ∀ {s t : ℝ} {P : Set (ℂ × ℝ)}, s ≠ t → e (1, s) ∉ P → e (1, s) ∉ insert (e (1, t)) P :=
    fun h h' h1 => h1.elim (fun h2 => h (congrArg Prod.snd (he.injective h2))) h'
  obtain ⟨N, W₁, W₂, hN, hNd, h₁, d₁, h₂, d₂, hsum⟩ :=
    L.exists_neck_of_caps he hW (r := 1) (by simp)
  obtain ⟨N', W₁', W₂', hN', hNd', h₁', d₁', h₂', d₂', hsum'⟩ :=
    L.exists_neck_of_caps he hW (r := -1) (by simp)
  obtain ⟨X, hX, hXd⟩ := L.exists_dots W
    (((L.finite_dots W).insert (e (1, -(1 / 2)))).insert (e (1, 1 / 2)))
    (insert_subset ⟨hcap _ (le_abs_self _), he.range_subset (mem_range_self _)⟩
      (insert_subset ⟨hcap _ (by rw [abs_neg]; exact le_abs_self _),
        he.range_subset (mem_range_self _)⟩ (L.dots_subset W)))
  have h1 : L.cls N = L.cls N' := L.cls_eq_of_dots_eq_insert (hN.trans hN'.symm) (hT (-1) 1)
    (by
      rintro _ ⟨⟨_, s⟩, ⟨rfl, -⟩, rfl⟩
      exact ⟨hN ▸ Or.inr (mem_image_of_mem e (by simp [neck])), he.range_subset (mem_range_self _)⟩)
    (hmem (by norm_num) (by norm_num)) (hmem (by norm_num) (by norm_num)) (hd _) (hd _)
    hNd hNd'
  have h2 : L.cls W₂ = L.cls X := L.cls_eq_of_dots_eq_insert (h₂.trans hX.symm) (hT (1 / 2) 1)
    (by
      rintro _ ⟨⟨_, s⟩, ⟨rfl, hs⟩, rfl⟩
      exact ⟨h₂ ▸ hcap s (hs.1.trans (le_abs_self s)), he.range_subset (mem_range_self _)⟩)
    (hmem (by norm_num) (by norm_num)) (hmem (by norm_num) (by norm_num))
    (hne (by norm_num) (hd _)) (hne (by norm_num) (hd _)) (d₂.trans (insert_comm _ _ _)) hXd
  have h3 : L.cls X = L.cls W₁' := L.cls_eq_of_dots_eq_insert (hX.trans h₁'.symm)
    (hT (-1) (-(1 / 2)))
    (by
      rintro _ ⟨⟨_, s⟩, ⟨rfl, hs⟩, rfl⟩
      exact ⟨hX ▸ hcap s (by linarith [hs.2, neg_le_abs s]), he.range_subset (mem_range_self _)⟩)
    (hmem (by norm_num) (by norm_num)) (hmem (by norm_num) (by norm_num))
    (hne (by norm_num) (hd _)) (hne (by norm_num) (hd _)) (hXd.trans (insert_comm _ _ _))
    (d₁'.trans (insert_comm _ _ _))
  have h4 : U = W₁ := L.ext (hU.trans h₁.symm) (hUd.trans d₁.symm)
  have h5 : U' = W₂' := L.ext (hU'.trans h₂'.symm) (hUd'.trans d₂'.symm)
  rw [h4, h5]
  rw [hsum, hsum', h2, h3, add_comm (L.cls W₁')] at h1
  exact add_right_cancel h1

end LocalTheory

end ComparisonTheorems.WehrliEmbedded
