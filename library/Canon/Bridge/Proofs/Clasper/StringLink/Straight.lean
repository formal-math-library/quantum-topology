/-
String links that are vertical near both ends, with the height as parameter there.
-/
import Canon.Other.Proofs.FiniteType.SurfaceStringLink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Ends

/-!
# String links that are vertical near their ends

A string link whose points of small and of great height lie over the end points is a change of
parameter of one that is straight near both ends, with the same points.

## Main results

* `Clasper.exists_isStraightNearEnds_image_eq`: the change of parameter.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Canon.SurfaceStringLink

noncomputable section

namespace Clasper

/-- An increasing height is changed near zero to the identity, staying increasing and unchanged
beyond a small parameter. -/
theorem exists_straightHeight {h : ℝ → ℝ} (hs : ContDiffOn ℝ ∞ h (Icc 0 1)) (h0 : h 0 = 0)
    (hd : 0 < derivWithin h (Icc 0 1) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε η : ℝ) (H : ℝ → ℝ), 0 < η ∧ η ≤ ε ∧ ε < 1 / 2 ∧ ContDiffOn ℝ ∞ H (Icc 0 1) ∧
      (∀ s, ε ≤ s → H s = h s) ∧ (∀ s, s ≤ η → H s = s) ∧ h ε ≤ δ ∧
      ∀ s ∈ Icc 0 ε, 0 < derivWithin h (Icc 0 1) s ∧ 0 < derivWithin H (Icc 0 1) s := by
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  set c := derivWithin h (Icc 0 1) 0 / 2 with hc
  have hc0 : 0 < c := half_pos hd
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, c ≤ derivWithin h (Icc 0 1) t ∧ h t ≤ δ :=
    (((hs.continuousOn_derivWithin hu (by simp)) 0 (by simp)).eventually
      (eventually_ge_nhds (half_lt_self hd))).and
      ((hs.continuousOn 0 (by simp)).eventually (eventually_le_nhds (h0.symm ▸ hδ)))
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min (b / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  have hε1 : ε ≤ 1 := by linarith
  have hsub : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hε1
  have hnear : ∀ t ∈ Icc 0 ε, c ≤ derivWithin h (Icc 0 1) t ∧ h t ≤ δ := fun t ht => hb'
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2.trans (min_le_left (b / 2) (1 / 4))], hsub ht⟩
  have hlow : ∀ s ∈ Icc 0 ε, c * s ≤ h s := fun s hs' => by
    have hmono : MonotoneOn (fun r => h r - c * r) (Icc 0 ε) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε)
        ((hs.continuousOn.mono hsub).sub (continuous_const.mul continuous_id).continuousOn)
        (f' := fun r => derivWithin h (Icc 0 1) r - c * 1) (fun r hr => ?_) fun r hr => ?_
      · have hr' : r ∈ Icc (0 : ℝ) 1 := hsub (interior_subset hr)
        exact (((hs.differentiableOn (by simp) r hr').hasDerivWithinAt.mono
          (interior_subset.trans hsub))).sub ((hasDerivWithinAt_id r _).const_mul c)
      · linarith [(hnear r (interior_subset hr)).1]
    have := hmono ⟨le_rfl, hε0.le⟩ hs' hs'.1
    simp only [h0, mul_zero, sub_zero] at this
    linarith
  set d := min (ε / 2) (c * ε / 4)
  have hd0 : 0 < d := lt_min (by linarith) (by positivity)
  refine ⟨ε, d / 2, straightHeight c d ε h, half_pos hd0, ?_, by linarith, ?_,
    fun s hs' => straightHeight_eq hε0 hs', fun s hs' =>
      straightHeight_eq_self hε0 hd0 (min_le_left _ _) hs', (hnear ε ⟨hε0.le, le_rfl⟩).2,
    fun s hs' => ⟨hc0.trans_le (hnear s hs').1, derivWithin_straightHeight_pos hc0 hε0 hε1 hd0
      (min_le_left _ _) (min_le_right _ _) (hs.differentiableOn (by simp))
      (fun r hr => (hnear r hr).1) hlow hs'⟩⟩
  · linarith [min_le_left (ε / 2) (c * ε / 4)]
  · exact contDiffOn_straightHeight contDiffOn_id hs fun v _ => rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

/-- A profile whose points of small height lie over the end points has, with the same points and
unchanged above half the parameter, one whose height is the parameter near zero. -/
theorem exists_straightBottom_profile {p : Fin n → ℝ → S} {h : Fin n → ℝ → ℝ}
    (P : IsProfile I x p h) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, h i t ≤ δ → p i t = x i) :
    ∃ h' : Fin n → ℝ → ℝ, IsProfile I x p h' ∧
      (∀ i, EqOn (h' i) (h i) (Icc (1 / 2) 1)) ∧
      (∃ η > 0, η ≤ 1 / 2 ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) η, p i t = x i ∧ h' i t = t) ∧
      ∀ i, (fun t => cylinderPoint (p i t) (h' i t)) '' Icc 0 1 =
        (fun t => cylinderPoint (p i t) (h i t)) '' Icc 0 1 := by
  choose ε η G hη hηε hε2 hG hGeq hGid hεδ hpos using fun i =>
    exists_straightHeight (P.height_smooth i) (P.height_zero i) (P.height_deriv_zero_pos i) hδ
  have hε0 : ∀ i, 0 < ε i := fun i => (hη i).trans_le (hηε i)
  have hsub : ∀ i, Icc 0 (ε i) ⊆ Icc (0 : ℝ) 1 := fun i =>
    Icc_subset_Icc le_rfl (by linarith [hε2 i])
  have hG0 : ∀ i, G i 0 = 0 := fun i => hGid i 0 (hη i).le
  have hmono : ∀ i, ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc 0 1) →
      (∀ s ∈ Icc 0 (ε i), 0 < derivWithin f (Icc 0 1) s) → StrictMonoOn f (Icc 0 (ε i)) :=
    fun i f hf hf' => strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hf.continuousOn.mono (hsub i)) fun t ht => by
        rw [interior_Icc] at ht
        rw [← derivWithin_of_mem_nhds
          (Icc_mem_nhds ht.1 (show t < (1 : ℝ) by linarith [ht.2, hε2 i]))]
        exact hf' t (Ioo_subset_Icc_self ht)
  have hGm := fun i => hmono i (G i) (hG i) fun s hs => (hpos i s hs).2
  have hhm := fun i => hmono i (h i) (P.height_smooth i) fun s hs => (hpos i s hs).1
  have hvert : ∀ i, ∀ t ∈ Icc 0 (ε i), p i t = x i := fun i t ht => hv i t (hsub i ht)
    (((hhm i).monotoneOn ht ⟨(hε0 i).le, le_rfl⟩ ht.2).trans (hεδ i))
  have hint : ∀ i, ∀ f : ℝ → ℝ, StrictMonoOn f (Icc 0 (ε i)) → f 0 = 0 → f (ε i) = h i (ε i) →
      ∀ s ∈ Icc 0 (ε i), f s ∈ Icc 0 (h i (ε i)) := fun i f hf f0 fε s hs =>
    ⟨f0 ▸ hf.monotoneOn ⟨le_rfl, (hε0 i).le⟩ hs hs.1,
      fε ▸ hf.monotoneOn hs ⟨(hε0 i).le, le_rfl⟩ hs.2⟩
  -- the new points are old ones
  have hto : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, h i t' = G i t ∧ p i t' = p i t ∧
      ((ε i < t ∧ t' = t) ∨ (t ≤ ε i ∧ t' ∈ Icc 0 (ε i))) := fun i t ht => by
    by_cases hte : t ≤ ε i
    · obtain ⟨t', ht', he⟩ := intermediate_value_Icc (hε0 i).le
        ((P.height_smooth i).continuousOn.mono (hsub i))
        (show G i t ∈ Icc (h i 0) (h i (ε i)) by
          rw [P.height_zero]
          exact hint i _ (hGm i) (hG0 i) (hGeq i _ le_rfl) t ⟨ht.1, hte⟩)
      exact ⟨t', hsub i ht', he, (hvert i t' ht').trans (hvert i t ⟨ht.1, hte⟩).symm,
        .inr ⟨hte, ht'⟩⟩
    · exact ⟨t, ht, (hGeq i t (not_le.1 hte).le).symm, rfl, .inl ⟨not_le.1 hte, rfl⟩⟩
  -- the old points are new ones
  have hfrom : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, G i t' = h i t ∧ p i t' = p i t :=
    fun i t ht => by
      by_cases hte : t ≤ ε i
      · obtain ⟨t', ht', he⟩ := intermediate_value_Icc (hε0 i).le
          ((hG i).continuousOn.mono (hsub i))
          (show h i t ∈ Icc (G i 0) (G i (ε i)) by
            rw [hG0, hGeq i _ le_rfl]
            exact hint i _ (hhm i) (P.height_zero i) rfl t ⟨ht.1, hte⟩)
        exact ⟨t', hsub i ht', he, (hvert i t' ht').trans (hvert i t ⟨ht.1, hte⟩).symm⟩
      · exact ⟨t, ht, hGeq i t (not_le.1 hte).le, rfl⟩
  have hder : ∀ i t, ε i < t →
      derivWithin (G i) (Icc 0 1) t = derivWithin (h i) (Icc 0 1) t := fun i t hte =>
    Filter.EventuallyEq.derivWithin_eq
      (((lt_mem_nhds hte).filter_mono nhdsWithin_le_nhds).mono fun s hs => hGeq i s hs.le)
      (hGeq i t hte.le)
  refine ⟨G, ⟨P.shadow_smooth, hG, P.shadow_interior, P.shadow_zero, P.shadow_one,
    fun i t ht => ?_, hG0, fun i => ?_, fun i => ?_, fun i => ?_, fun i t ht => ?_,
    fun i j s hs t ht hp hh => ?_⟩, fun i t ht => hGeq i t (by linarith [ht.1, hε2 i]), ?_,
    fun i => ?_⟩
  · by_cases hte : t ≤ ε i
    · have htm : t ∈ Icc 0 (ε i) := ⟨ht.1.le, hte⟩
      have hεm : ε i ∈ Ioo (0 : ℝ) 1 := ⟨hε0 i, by linarith [hε2 i]⟩
      exact ⟨by simpa [hG0] using hGm i ⟨le_rfl, (hε0 i).le⟩ htm ht.1,
        (hint i _ (hGm i) (hG0 i) (hGeq i _ le_rfl) t htm).2.trans_lt
          (P.height_mem i _ hεm).2⟩
    · rw [hGeq i t (not_le.1 hte).le]
      exact P.height_mem i t ht
  · rw [hGeq i 1 (by linarith [hε2 i]), P.height_one]
  · exact (hpos i 0 ⟨le_rfl, (hε0 i).le⟩).2.ne'
  · rw [hder i 1 (by linarith [hε2 i])]
    exact P.height_deriv_one i
  · by_cases hte : t ≤ ε i
    · exact .inl (hpos i t ⟨ht.1, hte⟩).2.ne'
    · rw [hder i t (not_le.1 hte)]
      exact P.velocity i t ht
  · obtain ⟨s', hs', hes, hps, hcs⟩ := hto i s hs
    obtain ⟨t', ht', het, hpt, hct⟩ := hto j t ht
    obtain ⟨rfl, rfl⟩ := P.injective i j s' hs' t' ht' (hps.trans (hp.trans hpt.symm))
      (hes.trans (hh.trans het.symm))
    refine ⟨rfl, ?_⟩
    rcases hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hct with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h2, ← h4]
    · linarith [h4.2]
    · linarith [h2.2]
    · exact (hGm i).injOn ⟨hs.1, h1⟩ ⟨ht.1, h3⟩ (by rw [← hes, ← het])
  · rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1 / 2, by norm_num, le_rfl, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
      refine ⟨η i₀, hη i₀, by linarith [hηε i₀, hε2 i₀], fun i t ht => ⟨hvert i t ⟨ht.1, ?_⟩,
        hGid i t (ht.2.trans (hi₀ i))⟩⟩
      linarith [ht.2, hi₀ i, hηε i]
  · ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t', ht', e, e', -⟩ := hto i t ht
      exact ⟨t', ht', by simp only [e, e']⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t', ht', e, e'⟩ := hfrom i t ht
      exact ⟨t', ht', by simp only [e, e']⟩

variable [IsManifold I ∞ S] [T2Space S]

/-- A string link whose points of small and of great height lie over the end points has the same
points as one that is straight near both ends. -/
theorem exists_isStraightNearEnds_image_eq (hx : ∀ i, I.IsInteriorPoint (x i))
    (L : Canon.SurfaceStringLink I x) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((L.toProperLink.arc i t).2 : ℝ) ≤ δ ∨ 1 - δ ≤ ((L.toProperLink.arc i t).2 : ℝ) →
        (L.toProperLink.arc i t).1 = x i) :
    ∃ g : Canon.SurfaceStringLink I x, g.IsStraightNearEnds ∧
      ∀ i, g.toProperLink.arc i '' Icc 0 1 = L.toProperLink.arc i '' Icc 0 1 := by
  set p := fun i t => (L.toProperLink.arc i t).1
  set h := fun i t => ((L.toProperLink.arc i t).2 : ℝ)
  have P : IsProfile I x p h := isProfile_of_isProperLinkFamily hx
    L.toProperLink.isProperLinkFamily L.arc_zero L.arc_one
  obtain ⟨h₁, P₁, he₁, ⟨η₁, hη₁, hη₁2, hs₁⟩, him₁⟩ :=
    exists_straightBottom_profile P hδ fun i t ht hle => hv i t ht (.inl hle)
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hv₁ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - h₁ i (1 - t) ≤ δ → p i (1 - t) = x i := by
    intro i t ht hle
    obtain ⟨t', ht', e⟩ := (him₁ i).subset (mem_image_of_mem _ (hmaps ht))
    replace e : cylinderPoint (p i t') (h i t') = cylinderPoint (p i (1 - t)) (h₁ i (1 - t)) := e
    have e1 : p i t' = p i (1 - t) := (congrArg Prod.fst e :)
    have e2 : h i t' = h₁ i (1 - t) := by
      have := congrArg (fun q : S × unitInterval => (q.2 : ℝ)) e
      simpa only [cylinderPoint_height _ (P.mapsTo i ht'),
        cylinderPoint_height _ (P₁.mapsTo i (hmaps ht))] using this
    rw [← e1]
    exact hv i t' ht' (.inr (by show 1 - δ ≤ h i t'; rw [e2]; linarith))
  obtain ⟨h₂, P₂, he₂, ⟨η₂, hη₂, hη₂2, hs₂⟩, him₂⟩ :=
    exists_straightBottom_profile P₁.flip hδ hv₁
  have P₃ : IsProfile I x p fun i t => 1 - h₂ i (1 - t) := by
    have := P₂.flip
    simpa using this
  let g : Canon.SurfaceStringLink I x :=
    ⟨⟨fun j => j.elim0, fun i t => cylinderPoint (p i t) (1 - h₂ i (1 - t)),
      P₃.isProperLinkFamily _⟩,
      fun i => by simp [cylinderPoint, P₃.shadow_zero, P₂.height_one],
      fun i => by simp [cylinderPoint, P₃.shadow_one, P₂.height_zero]⟩
  refine ⟨g, fun i => ⟨?_, ?_⟩, fun i => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hη₁)] with t ht ht'
    show cylinderPoint (p i t) (1 - h₂ i (1 - t)) = _
    rw [(hs₁ i t ⟨ht.1, ht'.le⟩).1, he₂ i ⟨by linarith, by linarith [ht.1]⟩, sub_sub_cancel,
      sub_sub_cancel, (hs₁ i t ⟨ht.1, ht'.le⟩).2]
    rfl
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds (show 1 - η₂ < 1 by linarith))] with t ht ht'
    have hm : 1 - t ∈ Icc 0 η₂ := ⟨by linarith [ht.2], by linarith⟩
    show cylinderPoint (p i t) (1 - h₂ i (1 - t)) = _
    have e := (hs₂ i _ hm).1
    rw [sub_sub_cancel] at e
    rw [e, (hs₂ i _ hm).2, sub_sub_cancel]
    rfl
  · have key : ∀ f : ℝ → ℝ, MapsTo f (Icc 0 1) (Icc 0 1) →
        (fun t => cylinderPoint (p i t) (1 - f (1 - t))) '' Icc 0 1 =
          flipPoint '' ((fun t => cylinderPoint (p i (1 - t)) (f t)) '' Icc 0 1) := fun f hf => by
      rw [image_image]
      ext q
      constructor <;> rintro ⟨t, ht, rfl⟩ <;>
        refine ⟨1 - t, hmaps ht, ?_⟩ <;>
        simp [flipPoint_cylinderPoint _ (hf (hmaps ht)), flipPoint_cylinderPoint _ (hf ht)]
    show (fun t => cylinderPoint (p i t) (1 - h₂ i (1 - t))) '' Icc 0 1 = _
    rw [key _ (P₂.mapsTo i), him₂, ← key _ (P₁.flip.mapsTo i)]
    simp only [sub_sub_cancel]
    rw [him₁]
    exact image_congr fun t _ => cylinderPoint_coe _

end Clasper
