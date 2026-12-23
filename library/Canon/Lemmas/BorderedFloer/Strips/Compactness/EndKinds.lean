/-
The limits of sequences of curves of index one and two.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.Strips.Compactness.EastEnds
import Canon.Lemmas.BorderedFloer.Strips.Compactness.OneLevel
import Canon.Lemmas.BorderedFloer.Strips.Compactness.TwoLevels

/-!
# The kinds of limits

Where every non-trivial simple curve has weight at least one, the levels, the levels of chords
lost, the excess and twice the defects are at most the index.  So in index one the translates
converge in the space, and in index two they do, or break into two curves of index one, or tend
to a curve with the chords changed at east infinity.

## Main results

* `BorderedFloer.Strips.LimitLevels.count_le`: the count.
* `BorderedFloer.Strips.exists_translate_tendsto_of_index_one`: compactness in index one.
* `BorderedFloer.Strips.exists_end_of_index_two`: the ends in index two.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {V : H.Surface → ℂ} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G} {U : Set H.Surface}

variable (H) in
/-- A neighbourhood of the puncture over which a structure is split may be taken open. -/
theorem exists_isOpen_structuresSplitOver {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hU : U ∈ 𝓝 H.puncture) (hJ : J ∈ H.structuresSplitOver U) :
    ∃ U', IsOpen U' ∧ H.puncture ∈ U' ∧ J ∈ H.structuresSplitOver U' := by
  obtain ⟨U', hsub, hU', hp⟩ := _root_.mem_nhds_iff.1 hU
  exact ⟨U', hU', hp, hJ.1, fun s hs => ⟨(hJ.2 s hs).1, fun a ha => (hJ.2 s hs).2 a (hsub ha)⟩⟩

namespace LimitLevels

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- With index not zero there is a level. -/
theorem levels_ne_zero (D : LimitLevels H J V x y n ρs e w)
    (hi : H.embeddedIndex x y n ρs ≠ 0) : D.m ≠ 0 := by
  intro hm
  have : IsEmpty (Fin D.m) := ⟨fun i => absurd i.2 (by omega)⟩
  have : IsEmpty (Fin ρs.length) := Function.isEmpty D.blk
  have hρ : ρs = [] := by
    by_contra hne
    exact this.false ⟨0, List.length_pos_iff.2 hne⟩
  refine hi ?_
  rw [H.embeddedIndex_eq_of_eq_zero (fun a ha => by rw [D.eqOn_sum ha]; simp) x y ρs, hρ]
  simp [twiceIotaSequence]

/-- **The count.**  With weights at least one the levels, the levels of chords lost, the excess
and twice the defects are at most the index; if equal, every weight is one. -/
theorem count_le (D : LimitLevels H J V x y n ρs e w)
    (hw : ∀ i, 1 ≤ levelWeight H V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) (D.Pml i)
      (D.Ppl i) (D.vl i))
    {K : ℕ} (hK : H.embeddedIndex x y n ρs = K) :
    D.m + (ρs.length - ∑ i, (D.ρl i).length) + D.excess + 2 * ∑ i, D.δ i ≤ K ∧
      (D.m + (ρs.length - ∑ i, (D.ρl i).length) + D.excess + 2 * ∑ i, D.δ i = K →
        ∀ i, levelWeight H V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) (D.Pml i)
          (D.Ppl i) (D.vl i) = 1) := by
  have hsum : (D.m : ℚ) ≤ ∑ i, levelWeight H V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i)
      (D.Pml i) (D.Ppl i) (D.vl i) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.m))) (f := fun _ => (1 : ℚ))
      fun i _ => hw i
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le D.length_le
  have hdq : (ρs.length : ℚ) = ∑ i, ((D.ρl i).length : ℚ) + d := by exact_mod_cast hd
  have key := D.index_eq
  rw [hK, hdq] at key
  have hd' : ρs.length - ∑ i, (D.ρl i).length = d := by omega
  rw [hd']
  constructor
  · have : ((D.m + d + D.excess + 2 * ∑ i, D.δ i : ℕ) : ℚ) ≤ (K : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro heq i
    have hq : (D.m : ℚ) + d + D.excess + 2 * ∑ i, (D.δ i : ℚ) = K := by exact_mod_cast heq
    exact ((Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin D.m)))
      (f := fun _ => (1 : ℚ)) fun j _ => hw j).1 (by simp; linarith) i (Finset.mem_univ i)).symm

/-- **No loss.**  With one level, no defect, no excess and no level lost, the translates converge
in the space of tautological maps. -/
theorem exists_tendsto_of_no_loss (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U) (he : Continuous e)
    (he' : Function.Injective e) (hm : D.m = 1) (hδ : ∀ i, D.δ i = 0)
    (hlen : ∑ i, (D.ρl i).length = ρs.length) (hex : D.excess = 0) :
    ∃ (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs),
      Tendsto (fun j => translate (τ j) (w j)) atTop (𝓝 v.1) := by
  obtain ⟨i, hone, hmem, -, hlim⟩ := D.exists_tendsto_of_one_level hm he he' hδ
  have hb : ∀ l, D.blk l = i := fun l => hone _
  have hinj : ∀ {l l'}, D.τ l' = D.τ l → l' = l := fun h =>
    D.eq_of_length_eq hlen (by rw [hb, hb]) h
  have hρ : D.ρl i = ρs := by
    refine D.chordList_eq i (t := D.τ) (fun a b hab =>
      (D.τ_le a b hab.le (by rw [hb, hb])).lt_of_ne fun h => hab.ne (hinj h))
      (fun s => exists_congr fun l => (and_iff_right (hb l)).symm) fun l d => ?_
    have h := D.mem_iff_of_full hU hpU hJ (l := l) (fun l' _ h => hinj h) (D.exists_full hex l) d
    rw [h, hb l]
  exact ⟨_, ⟨D.wl i, by rwa [hρ] at hmem⟩, hlim⟩

end LimitLevels

/-- **Compactness in index one.**  Where non-trivial simple curves have weight at least one,
translates of a subsequence converge in the space. -/
theorem exists_translate_tendsto_of_index_one (hU : U ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hV : IsAngularField H V) (he : Continuous e) (he' : Function.Injective e)
    (hgen : ∀ (a b : H.Generator) (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ)
      (wX : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (m : H.Surface → ℤ), IsSimpleCurve H J a b σ Pm Pp E u v →
      IsTautological H Pm Pp u v wX → H.IsDomain u m → (∀ ρ ∈ σ, ρ.Nonempty) →
      (∃ q, u q ∉ a.1) → 1 ≤ levelWeight H V a b m σ Pm Pp v)
    (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (hi : H.embeddedIndex x y n ρs = 1) (w : ℕ → tautMaps H J x y n ρs) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs),
      StrictMono φ ∧ Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1) := by
  obtain ⟨U', hU', hpU', hJ'⟩ := exists_isOpen_structuresSplitOver H hU hJ
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_limitLevels (x := x) (y := y) (n := n) (ρs := ρs) hU' hpU' hJ' hV
    he he' w
  have hw := fun i => hgen _ _ _ _ _ _ _ _ _ _ _ (D.isSimpleCurve i) (D.isTautological_level i)
    (D.isDomain_level i) (D.nonempty i) (D.nontrivial i)
  obtain ⟨hle, -⟩ := D.count_le hw (K := 1) (by simpa using hi)
  have h0 := D.levels_ne_zero (by rw [hi]; norm_num)
  have hlen := D.length_le
  obtain ⟨τ, v, hv⟩ := D.exists_tendsto_of_no_loss hU' hpU' hJ' he he' (by omega)
    (fun i => by
      have := Finset.single_le_sum (f := D.δ) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
      omega)
    (by omega) (by omega)
  exact ⟨φ, τ, v, hφ, hv⟩

/-- **The ends in index two.**  Where non-trivial simple curves have weight at least one, a
subsequence has translates converging in the space, breaks into two stories, or has translates
converging to a curve of one of the ends at east infinity. -/
theorem exists_end_of_index_two (hU : U ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hV : IsAngularField H V) (he : Continuous e) (he' : Function.Injective e)
    (hgen : ∀ (a b : H.Generator) (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ)
      (wX : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (m : H.Surface → ℤ), IsSimpleCurve H J a b σ Pm Pp E u v →
      IsTautological H Pm Pp u v wX → H.IsDomain u m → (∀ ρ ∈ σ, ρ.Nonempty) →
      (∃ q, u q ∉ a.1) → 1 ≤ levelWeight H V a b m σ Pm Pp v)
    (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (hi : H.embeddedIndex x y n ρs = 2)
    (w : ℕ → tautMaps H J x y n ρs) :
    (∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs), StrictMono φ ∧
      Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1)) ∨
    (∃ (s : H.imageStoryEnds J x y n ρs) (φ : ℕ → ℕ)
      (v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (n₁ n₂ : H.Surface → ℤ) (ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (z z' z'' : H.Generator) (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
      (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
      StrictMono φ ∧ v₁ ∈ tautMaps H J x z n₁ ρ₁ ∧ v₂ ∈ tautMaps H J z' z'' n₂ ρ₂ ∧
      H.translates (graph H v₁) = s.1.2.2.1 ∧ H.translates (graph H v₂) = s.1.2.2.2 ∧
      IsChainLimit (fun j q => e (stripForm (w (φ j)).1 q)) 2 (e ∘ Q)
        (fun i q => e (W i q)) c ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm v₁ q = W 0 q ∧ stripForm v₂ q = W 1 q) ∨
    ∃ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ)
      (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ ∧
      Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1) ∧
      ((∃ l τ', ρ = ρs.set l τ' ∧
          ((l, τ', H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
            (l, τ', H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
        ∃ (l : ℕ) (hl : l + 1 < ρs.length),
          ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
          (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs) := by
  obtain ⟨U', hU', hpU', hJ'⟩ := exists_isOpen_structuresSplitOver H hU hJ
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_limitLevels (x := x) (y := y) (n := n) (ρs := ρs) hU' hpU' hJ' hV
    he he' w
  have hw := fun i => hgen _ _ _ _ _ _ _ _ _ _ _ (D.isSimpleCurve i) (D.isTautological_level i)
    (D.isDomain_level i) (D.nonempty i) (D.nontrivial i)
  obtain ⟨hle, heq⟩ := D.count_le hw (K := 2) (by simpa using hi)
  have h0 := D.levels_ne_zero (by rw [hi]; norm_num)
  have hlen := D.length_le
  have hδ : ∀ i, D.δ i = 0 := fun i => by
    have := Finset.single_le_sum (f := D.δ) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hδ' : ∑ i, D.δ i = 0 := Finset.sum_eq_zero fun i _ => hδ i
  by_cases hm : D.m = 2
  · obtain ⟨s, v₁, v₂, n₁, n₂, ρ₁, ρ₂, z, z', z'', Q, W, c, h⟩ :=
      D.exists_twoStory hU' hpU' hJ' hm hδ (heq (by omega)) (by omega) (by omega)
    exact .inr (.inl ⟨s, φ, v₁, v₂, n₁, n₂, ρ₁, ρ₂, z, z', z'', Q, W, c, hφ, h⟩)
  by_cases hno : ∑ i, (D.ρl i).length = ρs.length ∧ D.excess = 0
  · obtain ⟨τ, v, hv⟩ := D.exists_tendsto_of_no_loss hU' hpU' hJ' he he' (by omega) hδ hno.1 hno.2
    exact .inl ⟨φ, τ, v, hφ, hv⟩
  obtain ⟨ρ, v, ψ, τ, hψ, hv, hkind⟩ := D.exists_eastEnd hU' hpU' hJ' he he' hi (by omega) hδ
    (heq (by omega)) (by omega)
  exact .inr (.inr ⟨ρ, v, φ ∘ ψ, τ, hφ.comp hψ, hv, hkind⟩)

end BorderedFloer.Strips

end
