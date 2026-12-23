/-
Two levels without defect and excess give a two-story end.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelChords

/-!
# Two levels

If late curves of a class settle in two levels without defect, with no height lost and no excess,
and both levels have weight one, the levels are the stories of a two-story end: the chords of a
level are the sets of the heights in it, the first ones below and the others above.

## Main results

* `BorderedFloer.Strips.LimitLevels.chordList_eq_of_full`: the chords of a level.
* `BorderedFloer.Strips.LimitLevels.exists_twoStory`: the two-story end.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.LimitLevels

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {V : H.Surface → ℂ} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {U : Set H.Surface}

/-- **The chords of a level without loss and excess** are the sets of the heights in it. -/
theorem chordList_eq_of_full (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hlen : ∑ i, (D.ρl i).length = ρs.length) (hex : D.excess = 0) (i : Fin D.m)
    {ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {f : Fin ρ.length → Fin ρs.length}
    (hf : StrictMono f) (hget : ∀ a : Fin ρ.length, ρ[(a : ℕ)] = ρs[(f a : ℕ)])
    (hmem : ∀ l, D.blk l = i ↔ ∃ a, f a = l) : D.ρl i = ρ := by
  refine D.chordList_eq i (t := fun a => D.τ (f a)) (fun a b hab => ?_) (fun s => ?_) fun a d => ?_
  · have ha := (hmem _).2 ⟨a, rfl⟩
    have hb := (hmem _).2 ⟨b, rfl⟩
    exact lt_of_le_of_ne (D.τ_le _ _ (hf hab).le (ha.trans hb.symm)) fun he =>
      (hf hab).ne (D.eq_of_length_eq hlen (ha.trans hb.symm) he)
  · refine ⟨fun ⟨a, ha⟩ => ⟨f a, (hmem _).2 ⟨a, rfl⟩, ha⟩, fun ⟨l, hl, hs⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := (hmem l).1 hl
    exact ⟨a, hs⟩
  · obtain rfl := (hmem _).2 ⟨a, rfl⟩
    rw [hget a]
    exact D.mem_iff_of_full hU hpU hJ (fun l hb hτ => D.eq_of_length_eq hlen hb hτ)
      (D.exists_full hex _) d

/-- **Two levels.**  The levels are the stories of a two-story end, in the chain of the late
curves. -/
theorem exists_twoStory (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hm : D.m = 2) (hd : ∀ i, D.δ i = 0)
    (hw : ∀ i, levelWeight H V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) (D.Pml i) (D.Ppl i)
      (D.vl i) = 1)
    (hlen : ∑ i, (D.ρl i).length = ρs.length) (hex : D.excess = 0) :
    ∃ (s : H.imageStoryEnds J x y n ρs)
      (v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (n₁ n₂ : H.Surface → ℤ) (ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (z z' z'' : H.Generator) (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
      (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
      v₁ ∈ tautMaps H J x z n₁ ρ₁ ∧ v₂ ∈ tautMaps H J z' z'' n₂ ρ₂ ∧
      H.translates (graph H v₁) = s.1.2.2.1 ∧ H.translates (graph H v₂) = s.1.2.2.2 ∧
      IsChainLimit (fun j q => e (stripForm (w j) q)) 2 (e ∘ Q) (fun i q => e (W i q)) c ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        stripForm v₁ q = W 0 q ∧ stripForm v₂ q = W 1 q := by
  classical
  set i₀ : Fin D.m := ⟨0, by omega⟩
  set i₁ : Fin D.m := ⟨1, by omega⟩
  have hor : ∀ i : Fin D.m, i = i₀ ∨ i = i₁ := fun i => by
    rcases Nat.lt_or_ge (i : ℕ) 1 with h | h
    · exact .inl (Fin.ext (by simp [i₀]; omega))
    · exact .inr (Fin.ext (by have := i.2; simp [i₁]; omega))
  have hne : i₁ ≠ i₀ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  -- the cut
  set S := Finset.univ.filter fun l : Fin ρs.length => D.blk l = i₀
  set cut := S.card
  have hcut : cut ≤ ρs.length := (Finset.card_le_univ S).trans (by simp)
  have hblk : ∀ l : Fin ρs.length, D.blk l = i₀ ↔ (l : ℕ) < cut := by
    have hdown : ∀ l l' : Fin ρs.length, l ≤ l' → D.blk l' = i₀ → D.blk l = i₀ := fun l l' h h' =>
      Fin.ext (Nat.le_zero.1 (by simpa [h', i₀] using Fin.le_def.1 (D.monotone_blk h)))
    intro l
    refine ⟨fun hl => ?_, fun hl => by_contra fun h => ?_⟩
    · have hsub : Finset.Iic l ⊆ S := fun a ha =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown a l (Finset.mem_Iic.1 ha) hl⟩
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      exact this
    · have hsub : S ⊆ Finset.Iio l := fun a ha => Finset.mem_Iio.2 <| not_le.1 fun hla =>
        h (hdown l a hla (Finset.mem_filter.1 ha).2)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  -- the chords of the two levels
  have hlen₀ : (ρs.take cut).length = cut := by simp [hcut]
  have hρ₀ : D.ρl i₀ = ρs.take cut := D.chordList_eq_of_full hU hpU hJ hlen hex i₀
    (f := Fin.castLE (hlen₀.le.trans hcut)) (fun a b h => h) (fun a => by simp) fun l =>
      (hblk l).trans ⟨fun h => ⟨⟨l, by omega⟩, rfl⟩, fun ⟨a, ha⟩ => by
        rw [← ha]
        exact lt_of_lt_of_eq a.2 hlen₀⟩
  have hlen₁ : (ρs.drop cut).length = ρs.length - cut := by simp
  have hsplit : ∀ a : Fin (ρs.drop cut).length, cut + (a : ℕ) < ρs.length := fun a => by
    have := lt_of_lt_of_eq a.2 hlen₁
    omega
  have hρ₁ : D.ρl i₁ = ρs.drop cut := D.chordList_eq_of_full hU hpU hJ hlen hex i₁
    (f := fun a => ⟨cut + a, hsplit a⟩)
    (fun a b h => Nat.add_lt_add_left h cut) (fun a => by simp) fun l => by
      refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩
      · have h' : ¬ (l : ℕ) < cut := fun h'' => hne (h.symm.trans ((hblk l).2 h''))
        exact ⟨⟨(l : ℕ) - cut, by have := l.2; omega⟩, Fin.ext (by simp; omega)⟩
      · refine (hor _).resolve_left fun h' => ?_
        have h'' := (hblk l).1 h'
        rw [← ha] at h''
        simp at h''
  -- their generators
  have hz₀ : D.z i₀.castSucc = x := (congrArg D.z (Fin.ext (by simp [i₀]))).trans D.z_zero
  have hz₁ : D.z i₁.succ = y := (congrArg D.z (Fin.ext (by simp [i₁, hm]))).trans D.z_last
  have hz : D.z i₁.castSucc = D.z i₀.succ := congrArg D.z (Fin.ext (by simp [i₀, i₁]))
  have hi₀ := (D.index_level i₀ (hd i₀)).trans (hw i₀)
  have hi₁ := (D.index_level i₁ (hd i₁)).trans (hw i₁)
  rw [hz₀, hρ₀] at hi₀
  rw [hz₁, hz, hρ₁] at hi₁
  have hm₀ := D.mem_tautMaps_level i₀ (hd i₀)
  have hm₁ := D.mem_tautMaps_level i₁ (hd i₁)
  rw [hz₀, hρ₀] at hm₀
  rw [hz₁, hz, hρ₁] at hm₁
  have hsum : ∀ a ∉ H.alphaSet ∪ H.betaSet, D.nl i₀ a + D.nl i₁ a = n a := fun a ha => by
    rw [D.eqOn_sum ha, Finset.sum_apply, Fintype.sum_eq_add i₀ i₁ hne.symm fun i hi =>
      absurd (hor i) (not_or.2 hi)]
  let s : H.imageStoryEnds J x y n ρs :=
    ⟨(D.z i₀.succ, cut, H.translates (graph H (D.wl i₀)), H.translates (graph H (D.wl i₁))),
      hcut, D.nl i₀, D.nl i₁, hsum, by exact_mod_cast hi₀, by exact_mod_cast hi₁,
      ⟨_, graph_mem_curves hm₀, rfl⟩, ⟨_, graph_mem_curves hm₁, rfl⟩⟩
  -- the chain of two
  have hchain : ∀ {m : ℕ} {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
      {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {c : ℕ → Fin m → ℝ}
      (hm : m = 2),
      IsChainLimit (fun j q => e (stripForm (w j) q)) m (e ∘ Q) (fun i q => e (W i q)) c →
      ∃ (Q' : Fin 3 → SymmetricProductSpace H.Surface H.genus)
        (W' : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c' : ℕ → Fin 2 → ℝ),
        IsChainLimit (fun j q => e (stripForm (w j) q)) 2 (e ∘ Q') (fun i q => e (W' i q)) c' ∧
          W' 0 = W ⟨0, by omega⟩ ∧ W' 1 = W ⟨1, by omega⟩ := by
    intro m Q W c hm h
    subst hm
    exact ⟨Q, W, c, h, rfl, rfl⟩
  obtain ⟨Q, W, c, hc, hW₀, hW₁⟩ := hchain hm D.system.chain
  exact ⟨s, D.wl i₀, D.wl i₁, _, _, _, _, _, _, _, Q, W, c, hm₀, hm₁, rfl, rfl, hc, fun q hq =>
    ⟨hW₀ ▸ D.stripForm_eq i₀ q hq, hW₁ ▸ D.stripForm_eq i₁ q hq⟩⟩

end BorderedFloer.Strips.LimitLevels

end
