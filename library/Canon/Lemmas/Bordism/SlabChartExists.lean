/-
Existence of slab charts.
-/
import Canon.Lemmas.Bordism.SlabChartRamp
import Canon.Lemmas.Bordism.SlabChartIsland
import Canon.Lemmas.Bordism.SlabChartPolar
import Canon.Lemmas.Bordism.SlabChartCylinder
import Canon.Lemmas.Bordism.SlabChartPants
import Canon.Lemmas.Bordism.SlabModel
import Canon.Lemmas.Bordism.SlabRawCylinders
import Canon.Lemmas.Bordism.SlabRawPieces

/-!
# Existence of slab charts

A part of a two-dimensional bordism between two regular levels of a normalised Morse function
with distinct critical values, with at most one critical point, is planar: it has a slab chart.
The thick slab is the union of finitely many cylinders and at most one elementary piece (a disc,
a cap, a pair of pants or a reversed pair of pants); the essential piece gives a band chart,
which becomes a slab chart with two free bands, and the other pieces are added as islands in
the free bands.

## Main results

* `BordismB.IsSlabChartOn.exists_add_islands`: adding finitely many islands.
* `BordismB.exists_isSlabChart_of_pieces`: from the pieces to a slab chart.
* `BordismB.IsMorseOn.exists_isSlabChart`: slab charts exist.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A slab chart of a part which contains everything between the levels is a slab chart. -/
theorem IsSlabChartOn.isSlabChart {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {Q : Set W.carrier} {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier}
    (h : IsSlabChartOn W f a b Q g ψ) (hQ : f ⁻¹' Ioo a b ⊆ Q) : IsSlabChart W f a b g ψ := by
  refine ⟨h.isAnnulusHeight, h.apply_add_deck, h.apply_eq, h.exists_eq_add_deck, fun x hx => ?_,
    h.isStripDiffeoAt⟩
  have hmem : x ∈ Q ∩ f ⁻¹' Ioo a b := ⟨hQ hx, hx⟩
  rw [← h.image_eq] at hmem
  obtain ⟨p, hp, rfl⟩ := hmem
  exact ⟨p, hp, rfl⟩

/-- The island chart of the empty part: a constant height. -/
theorem isIslandChart_empty (W : BordismB M N) (f : W.carrier → ℝ) {a b c : ℝ}
    (hc : c ∉ Ioo a b) (hc' : c ∈ Ioo (0 : ℝ) 1) (d : ℂ → W.carrier) :
    IsIslandChart W f a b c ∅ (fun _ => c) d := by
  refine ⟨contDiff_const, fun _ _ => rfl, fun _ => hc', fun z hz => absurd hz hc,
    fun z hz => absurd hz hc, ?_, fun z hz => absurd hz hc⟩
  rw [empty_inter]
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨z, hz, -⟩
  exact hc hz

/-- **Adding islands.**  A slab chart of a part `Q` with a free low band and a free high band
extends over finitely many pairwise disjoint parts with island charts whose outside heights
are the constants of the two bands. -/
theorem IsSlabChartOn.exists_add_islands {W : BordismB M N} {f : W.carrier → ℝ} {a b c₀ c₁ : ℝ}
    (hc₀ : c₀ ∉ Ioo a b) (hc₁ : c₁ ∉ Ioo a b) (l : List (Set W.carrier)) :
    ∀ {Q : Set W.carrier} {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier} {v v' w w' : ℝ},
      IsSlabChartOn W f a b Q g ψ → 0 < v → v < v' → v' < 1 → 0 < w → w < w' → w' < 1 →
      (∀ p : ℝ × ℝ, p.2 ∈ Ioo v v' → g p = c₀) → (∀ p : ℝ × ℝ, p.2 ∈ Ioo w w' → g p = c₁) →
      Disjoint (Ioo v v') (Ioo w w') → (∀ Q' ∈ l, Disjoint Q Q') → l.Pairwise Disjoint →
      (∀ Q' ∈ l, ∃ (G : ℂ → ℝ) (d : ℂ → W.carrier),
        IsIslandChart W f a b c₀ Q' G d ∨ IsIslandChart W f a b c₁ Q' G d) →
      ∃ (g' : ℝ × ℝ → ℝ) (ψ' : ℝ × ℝ → W.carrier),
        IsSlabChartOn W f a b (Q ∪ ⋃ Q' ∈ l, Q') g' ψ' := by
  induction l with
  | nil =>
    intro Q g ψ v v' w w' h _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨g, ψ, ?_⟩
    simpa using h
  | cons Q₁ l ih =>
    intro Q g ψ v v' w w' h hv hvv' hv' hw hww' hw' hlow hhigh hbands hdisj hpw hisl
    have hQ₁ : Disjoint Q Q₁ := hdisj Q₁ List.mem_cons_self
    have hpw' := List.pairwise_cons.1 hpw
    have hset : (Q ∪ Q₁) ∪ ⋃ Q' ∈ l, Q' = Q ∪ ⋃ Q' ∈ Q₁ :: l, Q' := by
      ext x
      simp only [mem_union, mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro ((hx | hx) | ⟨Q', hQ', hx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Q₁, Or.inl rfl, hx⟩
        · exact Or.inr ⟨Q', Or.inr hQ', hx⟩
      · rintro (hx | ⟨Q', rfl | hQ', hx⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨Q', hQ', hx⟩
    have hdisj' : ∀ Q' ∈ l, Disjoint (Q ∪ Q₁) Q' := fun Q' hQ' =>
      Disjoint.union_left (hdisj Q' (List.mem_cons_of_mem _ hQ')) (hpw'.1 Q' hQ')
    have hisl' : ∀ Q' ∈ l, ∃ (G : ℂ → ℝ) (d : ℂ → W.carrier),
        IsIslandChart W f a b c₀ Q' G d ∨ IsIslandChart W f a b c₁ Q' G d := fun Q' hQ' =>
      hisl Q' (List.mem_cons_of_mem _ hQ')
    obtain ⟨G, d, h₀ | h₁⟩ := hisl Q₁ List.mem_cons_self
    · obtain ⟨g', ψ', hch, hoff⟩ := h.exists_add_island hc₀ hv hvv' hv' hlow h₀ hQ₁
      have hlow' : ∀ p : ℝ × ℝ, p.2 ∈ Ioo ((v + v') / 2) v' → g' p = c₀ := fun p hp => by
        rw [hoff p fun hp' => by linarith [hp.1, hp'.2]]
        exact hlow p ⟨by linarith [hp.1], hp.2⟩
      have hhigh' : ∀ p : ℝ × ℝ, p.2 ∈ Ioo w w' → g' p = c₁ := fun p hp => by
        rw [hoff p fun hp' =>
          Set.disjoint_left.1 hbands ⟨hp'.1, by linarith [hp'.2]⟩ hp]
        exact hhigh p hp
      have hbands' : Disjoint (Ioo ((v + v') / 2) v') (Ioo w w') :=
        hbands.mono_left (Ioo_subset_Ioo (by linarith) le_rfl)
      obtain ⟨g'', ψ'', hfin⟩ := ih hch (by linarith) (by linarith) hv' hw hww' hw' hlow' hhigh'
        hbands' hdisj' hpw'.2 hisl'
      exact ⟨g'', ψ'', hset ▸ hfin⟩
    · obtain ⟨g', ψ', hch, hoff⟩ := h.exists_add_island hc₁ hw hww' hw' hhigh h₁ hQ₁
      have hhigh' : ∀ p : ℝ × ℝ, p.2 ∈ Ioo ((w + w') / 2) w' → g' p = c₁ := fun p hp => by
        rw [hoff p fun hp' => by linarith [hp.1, hp'.2]]
        exact hhigh p ⟨by linarith [hp.1], hp.2⟩
      have hlow' : ∀ p : ℝ × ℝ, p.2 ∈ Ioo v v' → g' p = c₀ := fun p hp => by
        rw [hoff p fun hp' =>
          Set.disjoint_left.1 hbands hp ⟨hp'.1, by linarith [hp'.2]⟩]
        exact hlow p hp
      have hbands' : Disjoint (Ioo v v') (Ioo ((w + w') / 2) w') :=
        hbands.mono_right (Ioo_subset_Ioo (by linarith) le_rfl)
      obtain ⟨g'', ψ'', hfin⟩ := ih hch hv hvv' hv' (by linarith) (by linarith) hw' hlow' hhigh'
        hbands' hdisj' hpw'.2 hisl'
      exact ⟨g'', ψ'', hset ▸ hfin⟩

/-- **From an essential band and islands to a slab chart.** -/
theorem IsBandChart.exists_isSlabChart {W : BordismB M N} {f : W.carrier → ℝ} {a b c₀ c₁ : ℝ}
    (h₀ : c₀ ≤ a) (h₁ : b ≤ c₁) {Q₀ : Set W.carrier} {g₀ : ℝ × ℝ → ℝ}
    {ψ₀ : ℝ × ℝ → W.carrier} (hess : IsBandChart W f a b c₀ c₁ Q₀ g₀ ψ₀)
    (l : List (Set W.carrier)) (hl : ∀ Q' ∈ l, Disjoint Q₀ Q') (hpw : l.Pairwise Disjoint)
    (hisl : ∀ Q' ∈ l, ∃ (G : ℂ → ℝ) (d : ℂ → W.carrier),
      IsIslandChart W f a b c₀ Q' G d ∨ IsIslandChart W f a b c₁ Q' G d)
    (hcover : f ⁻¹' Ioo a b ⊆ Q₀ ∪ ⋃ Q' ∈ l, Q') :
    ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier), IsSlabChart W f a b g ψ := by
  obtain ⟨g₁, ψ₁, hch, hlow, hhigh⟩ := hess.exists_isSlabChartOn h₀ h₁
  have hbands : Disjoint (Ioo (1 / 6 : ℝ) (1 / 3)) (Ioo (2 / 3 : ℝ) (5 / 6)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  obtain ⟨g, ψ, h⟩ := hch.exists_add_islands (fun h => absurd h.1 (not_lt.2 h₀))
    (fun h => absurd h.2 (not_lt.2 h₁)) l (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlow hhigh hbands hl hpw hisl
  exact ⟨g, ψ, h.isSlabChart hcover⟩

/-- **From the pieces to a slab chart.**  Finitely many pairwise disjoint parts with band
charts and one more part `S`, disjoint from them, which has a band chart, or has an island
chart while there is at least one of the other parts, give a slab chart as soon as they
contain everything between the levels. -/
theorem exists_isSlabChart_of_pieces {W : BordismB M N} {f : W.carrier → ℝ} {a b c₀ c₁ : ℝ}
    (h₀ : c₀ ≤ a) (h₁ : b ≤ c₁) {n : ℕ} (Qc : Fin n → Set W.carrier)
    (hQc : ∀ i j, i ≠ j → Disjoint (Qc i) (Qc j))
    (hband : ∀ i, ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier),
      IsBandChart W f a b c₀ c₁ (Qc i) g ψ)
    (S : Set W.carrier) (hS : ∀ i, Disjoint (Qc i) S)
    (hcover : f ⁻¹' Ioo a b ⊆ S ∪ ⋃ i, Qc i)
    (hshape : (∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier), IsBandChart W f a b c₀ c₁ S g ψ) ∨
      (0 < n ∧ ∃ (G : ℂ → ℝ) (d : ℂ → W.carrier),
        IsIslandChart W f a b c₀ S G d ∨ IsIslandChart W f a b c₁ S G d)) :
    ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier), IsSlabChart W f a b g ψ := by
  have hc₁ : c₁ ∉ Ioo a b := fun h => absurd h.2 (not_lt.2 h₁)
  have hisl : ∀ i, ∃ (G : ℂ → ℝ) (d : ℂ → W.carrier),
      IsIslandChart W f a b c₀ (Qc i) G d ∨ IsIslandChart W f a b c₁ (Qc i) G d := fun i => by
    obtain ⟨g, ψ, hg⟩ := hband i
    obtain ⟨G, d, hG⟩ := hg.exists_isIslandChart hc₁
    exact ⟨G, d, Or.inl hG⟩
  rcases hshape with ⟨g₀, ψ₀, hess⟩ | ⟨hn, G, d, hSisl⟩
  · refine hess.exists_isSlabChart h₀ h₁ ((List.finRange n).map Qc) ?_ ?_ ?_ ?_
    · intro Q' hQ'
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ'
      exact (hS i).symm
    · rw [List.pairwise_map]
      exact (List.nodup_finRange n).imp fun {i j} hij => hQc i j hij
    · intro Q' hQ'
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ'
      exact hisl i
    · intro x hx
      rcases hcover hx with hx | hx
      · exact Or.inl hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨Qc i, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩)
  · obtain ⟨g₀, ψ₀, hess⟩ := hband ⟨0, hn⟩
    refine hess.exists_isSlabChart h₀ h₁
      (S :: ((List.finRange n).filter (· ≠ (⟨0, hn⟩ : Fin n))).map Qc) ?_ ?_ ?_ ?_
    · intro Q' hQ'
      rcases List.mem_cons.1 hQ' with rfl | hQ'
      · exact hS _
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hQ'
        have hi' : i ≠ ⟨0, hn⟩ := by simpa using (List.mem_filter.1 hi).2
        exact hQc _ _ (Ne.symm hi')
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro Q' hQ'
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ'
        exact (hS i).symm
      · rw [List.pairwise_map]
        exact ((List.nodup_finRange n).sublist List.filter_sublist).imp
          fun {i j} hij => hQc i j hij
    · intro Q' hQ'
      rcases List.mem_cons.1 hQ' with rfl | hQ'
      · exact ⟨G, d, hSisl⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ'
        exact hisl i
    · intro x hx
      rcases hcover hx with hx | hx
      · exact Or.inr (mem_iUnion₂.2 ⟨S, List.mem_cons_self, hx⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        by_cases hi0 : i = ⟨0, hn⟩
        · exact Or.inl (hi0 ▸ hi)
        · refine Or.inr (mem_iUnion₂.2 ⟨Qc i, List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, ?_, rfl⟩),
            hi⟩)
          exact List.mem_filter.2 ⟨List.mem_finRange i, by simpa using hi0⟩

/-- **Slab charts exist.**  Let `f` be a normalised Morse function with distinct
critical values on the two-dimensional bordism `W` and `0 < a' < a < b < b' < 1`, such that `a'`
and `b'` are regular values which are taken by `f`, and at most one critical point of `f` has
its value in `[a', b']`.  Then `f` has a slab chart between the levels `a` and `b`. -/
theorem IsMorseOn.exists_isSlabChart {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : IsMorseOn W f 0 1) (hinj : InjOn f (criticalSet W f)) {a' a b b' : ℝ} (h0 : 0 < a')
    (ha : a' < a) (hab : a < b) (hb : b < b') (h1 : b' < 1)
    (hcrit : (criticalSet W f ∩ f ⁻¹' Icc a' b').Subsingleton)
    (hreg : ∀ x ∈ criticalSet W f, f x ≠ a' ∧ f x ≠ b')
    (hne : (∃ x, f x = a') ∧ ∃ x, f x = b') :
    ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier), IsSlabChart W f a b g ψ := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (a' + a) / 2 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (b + b') / 2 := ⟨_, rfl⟩
  have h₀ : a' < c₀ := by rw [hc₀]; linarith
  have h₀' : c₀ < a := by rw [hc₀]; linarith
  have h₁ : b < c₁ := by rw [hc₁]; linarith
  have h₁' : c₁ < b' := by rw [hc₁]; linarith
  have hc₀I : c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc₁I : c₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc₀n : c₀ ∉ Ioo a b := fun h => absurd h.1 (not_lt.2 h₀'.le)
  obtain ⟨M₁, K, t₀, t₁, ht₀, ht₁, hKc, hKi, hKl, hK0, hK1, hshape⟩ :=
    hf.exists_slab_model hinj h0 (by linarith) h1 hcrit hreg
  obtain ⟨n, C, hC, hCd, hCu⟩ := exists_rawCylinders (f := f) (lo := a') (hi := b') hKc hKi hKl
    (fun y => by rw [hK0]; exact ht₀) (fun y => by rw [hK1]; exact ht₁)
  have hband : ∀ i, ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier),
      IsBandChart W f a b c₀ c₁ (C i '' {p | p.2 ∈ Icc (0 : ℝ) 1}) g ψ := fun i => by
    obtain ⟨g, hg⟩ := (hC i).exists_isBandChart hf.contMDiff h0 h₀ h₀' hab h₁ h₁' h1
    exact ⟨g, C i, hg⟩
  have hsub : f ⁻¹' Ioo a b ⊆ f ⁻¹' Icc a' b' := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hn_of : ∀ x, x ∈ range K → 0 < n := fun x hx => by
    rw [← hCu] at hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.pos
  rcases hshape with hcov | ⟨S, L₀, P, ε₁, ε₂, jP, hP, hjc, hji, hjl, hjin, hjout, hdisj, hcov,
    hdisc, hcap⟩
  · -- the slab is a product
    obtain ⟨x, hx⟩ := hne.1
    have hxK : x ∈ range K := hcov ⟨by rw [hx], by rw [hx]; linarith⟩
    refine exists_isSlabChart_of_pieces h₀'.le h₁.le _ hCd hband ∅
      (fun i => disjoint_empty _) ?_ (Or.inr ⟨hn_of x hxK, fun _ => c₀, fun _ => x,
        Or.inl (isIslandChart_empty W f hc₀n hc₀I _)⟩)
    rw [empty_union, hCu]
    exact fun y hy => hcov (hsub hy)
  · have hSd : ∀ i, Disjoint (C i '' {p | p.2 ∈ Icc (0 : ℝ) 1}) (range jP) := fun i =>
      hdisj.mono_left (by
        rw [← hCu]
        exact subset_iUnion (fun i => C i '' {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1}) i)
    have hcover : f ⁻¹' Ioo a b ⊆ range jP ∪ ⋃ i, C i '' {p | p.2 ∈ Icc (0 : ℝ) 1} := by
      rw [hCu, union_comm]
      exact fun y hy => hcov (hsub hy)
    cases hP with
    | disc =>
      obtain ⟨d, hd, hdr, hde⟩ := exists_isRawDisc_disc hjc hji hjl
      obtain ⟨G, hG⟩ := hd.exists_isIslandChart_high hf.contMDiff h0 h₀ h₀' hab h₁ h₁' h1
        (fun z hz => by
          obtain ⟨q, hq, hqz⟩ := hde z hz
          rw [hqz, hjout q hq]
          exact ht₁)
      obtain ⟨x, hx⟩ := hne.1
      have hxK : x ∈ range K := by
        rcases hcov ⟨by rw [hx], by rw [hx]; linarith⟩ with h | ⟨w, rfl⟩
        · exact h
        · exact absurd hx (hdisc rfl w).ne'
      exact exists_isSlabChart_of_pieces h₀'.le h₁.le _ hCd hband (range jP) hSd hcover
        (Or.inr ⟨hn_of x hxK, G, d, Or.inr (hdr ▸ hG)⟩)
    | cap =>
      obtain ⟨d, hd, hdr, hde⟩ := exists_isRawDisc_cap hjc hji hjl
      obtain ⟨G, hG⟩ := hd.exists_isIslandChart_low hf.contMDiff h0 h₀ h₀' hab h₁ h₁' h1
        (fun z hz => by
          obtain ⟨q, hq, hqz⟩ := hde z hz
          rw [hqz, hjin q hq]
          exact ht₀)
      obtain ⟨x, hx⟩ := hne.2
      have hxK : x ∈ range K := by
        rcases hcov ⟨by rw [hx]; linarith, by rw [hx]⟩ with h | ⟨w, rfl⟩
        · exact h
        · exact absurd hx (hcap rfl w).ne
      exact exists_isSlabChart_of_pieces h₀'.le h₁.le _ hCd hband (range jP) hSd hcover
        (Or.inr ⟨hn_of x hxK, G, d, Or.inl (hdr ▸ hG)⟩)
    | pants =>
      obtain ⟨d, hd, hdr, hdi, hdo⟩ := exists_isRawPants_pants hjc hji hjl
      obtain ⟨g, ψ, hg⟩ := hd.exists_isBandChart hf.contMDiff h0 h₀ h₀' hab h₁ h₁' h1
        (fun z hz hz' => by
          obtain ⟨q, hq, hqz⟩ := hdi z hz hz'
          rw [hqz, hjin q hq]
          exact ht₀)
        (fun z hz => by
          obtain ⟨q, hq, hqz⟩ := hdo z hz
          rw [hqz, hjout q hq]
          exact ht₁)
      exact exists_isSlabChart_of_pieces h₀'.le h₁.le _ hCd hband (range jP) hSd hcover
        (Or.inl ⟨g, ψ, hdr ▸ hg⟩)
    | copants =>
      obtain ⟨d, hd, hdr, hdi, hdo⟩ := exists_isRawPants_copants hjc hji hjl
      obtain ⟨g, ψ, hg⟩ := hd.exists_isBandChart_reverse hf.contMDiff h0 h₀ h₀' hab h₁ h₁' h1
        (fun z hz hz' => by
          obtain ⟨q, hq, hqz⟩ := hdi z hz hz'
          rw [hqz, hjout q hq]
          exact ht₁)
        (fun z hz => by
          obtain ⟨q, hq, hqz⟩ := hdo z hz
          rw [hqz, hjin q hq]
          exact ht₀)
      exact exists_isSlabChart_of_pieces h₀'.le h₁.le _ hCd hband (range jP) hSd hcover
        (Or.inl ⟨g, ψ, hdr ▸ hg⟩)

end BordismB
