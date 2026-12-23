/-
The common points of two families of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSectors
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxLoops

/-!
# Where two families of the quadruple meet

Each of the four families is a graph in every band and one curve in the inner cross.  The curves of
the auxiliary and the middle family meet twice, those of the five other pairs once.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.auxMeets`: the common points on the torus.
* `FloerAnalysis.Surgery.auxMeetCoord`: their coordinates, next to the crossing in the window.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.mem_auxMeets_iff`: the common points.
* `FloerAnalysis.Surgery.TriangleFrame.mem_band_or_auxMeets`: there are no others off the bands.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The coordinates of the crossing of the lines `a < b`; of the auxiliary and the middle line it
is the one outside the window. -/
def auxMeetCoord (a b : Fin 4) : ℝ × ℝ :=
  ![![0, (0, -(7 / 20)), (33 / 40, 19 / 40), (7 / 20, 0)],
    ![0, 0, (0, 3 / 10), 0], ![0, 0, 0, (3 / 10, 0)], 0] a b

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The points of one of the four families. -/
theorem circleSet_auxFamilies (hε : 0 < ε) (hε' : ε ≤ 1) (c : Fin 4) :
    circleSet (F.auxFamilies hε hε' c) = (⋃ i, range fun s => F.band i (s, auxGraphs ε c s)) ∪
      range (F.auxFamilies hε hε' c (Fin.last t)) := by
  ext x
  simp only [circleSet, mem_union, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    induction k using Fin.lastCases with
    | last => exact Or.inr hk
    | cast i => exact Or.inl ⟨i, F.range_auxFamilies_castSucc hε hε' c i ▸ hk⟩
  · rintro (⟨i, hi⟩ | h)
    · exact ⟨i.castSucc, (F.range_auxFamilies_castSucc hε hε' c i).symm ▸ hi⟩
    · exact ⟨_, h⟩

/-- A point of a family in the cross is on its last circle. -/
theorem mem_range_last_of_mem_cross (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) {x : ℝ × ℝ}
    (hx : x ∈ cross F.radius) {c : Fin 4} (h : F.torus x ∈ circleSet (F.auxFamilies hε hε' c)) :
    F.torus x ∈ range (F.auxFamilies hε hε' c (Fin.last t)) := by
  rw [F.circleSet_auxFamilies] at h
  refine h.resolve_left fun hb => ?_
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hb
  exact F.band_ne_torus i (s, auxGraphs ε c s) (by linarith [abs_auxGraphs_lt hε hε4 c s]) x hx hs

/-- Every point has squeezed coordinates. -/
theorem exists_squeezePair_eq (ε : ℝ) (x : ℝ × ℝ) : ∃ p, squeezePair ε p = x := by
  obtain ⟨v, hv⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) x.1
  obtain ⟨v', hv'⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) x.2
  exact ⟨(v, v'), Prod.ext hv hv'⟩

/-- The points of the four lines are in the bands of the model. -/
theorem mem_bands_of_auxLine {p : ℝ × ℝ} {c : Fin 4} {m : ℤ}
    (h : auxAlong c * p.1 + auxAcross c * p.2 = auxOffset c + m) :
    p ∈ TorusModel.bands (1 / 8) := by
  fin_cases c <;> simp [auxAlong, auxAcross, auxOffset] at h
  · exact mem_bands_of_sub_eq (m := m) (by linarith)
  · exact mem_bands_of_mem_curves ⟨m, Or.inl h⟩
  · exact mem_bands_of_mem_curves ⟨m, Or.inr (Or.inr h)⟩
  · exact mem_bands_of_mem_curves ⟨m, Or.inr (Or.inl h)⟩

/-- **The curves of the torus** lie in the inner cross. -/
theorem range_auxFamilies_last_subset_half (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) (c : Fin 4) :
    range (F.auxFamilies hε hε' c (Fin.last t)) ⊆ F.torus '' cross (F.radius / 2) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := F.range_auxFamilies_last_subset hε hε' hr c hy
  obtain ⟨p, rfl⟩ := exists_squeezePair_eq ε x
  obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hx c).1
    (mem_iUnion.2 ⟨_, hy⟩)
  exact mem_image_of_mem _ (squeezePair_mem_cross hε (by linarith) (mem_bands_of_auxLine hm))

/-- The common points of the curves of the torus of the families `a` and `b`. -/
def auxMeets (hε : 0 < ε) (hε' : ε ≤ 1) (a b : Fin 4) : Set S :=
  range (F.auxFamilies hε hε' a (Fin.last t)) ∩ range (F.auxFamilies hε hε' b (Fin.last t))

/-- **The common points on the torus**: two for the auxiliary and the middle family, else one. -/
theorem mem_auxMeets_iff (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    {a b : Fin 4} (hab : a < b) {x : S} :
    x ∈ F.auxMeets hε hε' a b ↔
      x = F.squeezedTorus ε (auxMeetCoord a b) ∨ (a = 0 ∧ b = 2) ∧ x = F.lowCrossing ε := by
  have hε2 : ε < 1 / 2 := by linarith
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨y, hy, rfl⟩ := F.range_auxFamilies_last_subset hε hε' hr a ha
    obtain ⟨p, rfl⟩ := exists_squeezePair_eq ε y
    obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hy a).1
      (mem_iUnion.2 ⟨_, ha⟩)
    obtain ⟨n, hn⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hy b).1
      (mem_iUnion.2 ⟨_, hb⟩)
    have hper : ∀ {α β : ℝ} (i k : ℤ), p.1 = α + i → p.2 = β + k →
        F.torus (squeezePair ε p) = F.squeezedTorus ε (α, β) := fun {α β} i k h1 h2 => by
      rw [show p = ((α, β).1 + (i : ℝ), (α, β).2 + (k : ℝ)) from Prod.ext h1 h2]
      exact F.squeezedTorus_periodic (ε := ε) (α, β) i k
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp [auxAlong, auxAcross, auxOffset] at hm hn
    · exact Or.inl (hper n (n - m) (by linarith) (by push_cast; linarith))
    · obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (m + n) <;>
        have hk' := congrArg (Int.cast : ℤ → ℝ) hk <;> push_cast at hk'
      · exact Or.inr ⟨⟨rfl, rfl⟩, hper k (k - m) (by linarith) (by push_cast; linarith)⟩
      · exact Or.inl (hper k (k - m) (by linarith) (by push_cast; linarith))
    · exact Or.inl (hper (m + n) n (by push_cast; linarith) (by linarith))
    · exact Or.inl (hper m (n - m) (by linarith) (by push_cast; linarith))
    · exact Or.inl (hper m n (by linarith) (by linarith))
    · exact Or.inl (hper (m - n) n (by push_cast; linarith) (by linarith))
  · intro h
    obtain ⟨p, rfl, ⟨n, hn⟩, m, hm⟩ : ∃ p : ℝ × ℝ, x = F.squeezedTorus ε p ∧
        (∃ n : ℤ, auxAlong a * p.1 + auxAcross a * p.2 = auxOffset a + n) ∧
        ∃ m : ℤ, auxAlong b * p.1 + auxAcross b * p.2 = auxOffset b + m := by
      rcases h with rfl | ⟨⟨rfl, rfl⟩, rfl⟩
      · by_cases h02 : a = 0 ∧ b = 2
        · obtain ⟨rfl, rfl⟩ := h02
          rw [show auxMeetCoord 0 2 = (33 / 40, 19 / 40) from rfl]
          refine ⟨_, rfl, ⟨0, ?_⟩, 1, ?_⟩
          · norm_num [auxAlong, auxAcross, auxOffset]
          · rw [show auxAlong 2 = 1 from rfl, show auxAcross 2 = 1 from rfl,
              show auxOffset 2 = 3 / 10 from rfl]
            norm_num
        · refine ⟨_, rfl, ⟨0, ?_⟩, 0, ?_⟩ <;>
            fin_cases a <;> fin_cases b <;> simp at hab h02 <;>
            norm_num [auxMeetCoord, auxAlong, auxAcross, auxOffset]
      · refine ⟨_, rfl, ⟨0, ?_⟩, 0, ?_⟩
        · norm_num [auxAlong, auxAcross, auxOffset]
        · rw [show auxAlong 2 = 1 from rfl, show auxAcross 2 = 1 from rfl,
            show auxOffset 2 = 3 / 10 from rfl]
          norm_num
    have hx : squeezePair ε p ∈ cross F.radius :=
      squeezePair_mem_cross hε (by linarith) (mem_bands_of_auxLine hm)
    exact ⟨F.mem_range_last_of_mem_cross hε hε' hε4 hx
        ((F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hx a).2 ⟨n, hn⟩),
      F.mem_range_last_of_mem_cross hε hε' hε4 hx
        ((F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hx b).2 ⟨m, hm⟩)⟩

/-- The two common points of the auxiliary and the middle curve differ. -/
theorem auxMeet_ne_lowCrossing (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) :
    F.squeezedTorus ε (auxMeetCoord 0 2) ≠ F.lowCrossing ε := by
  have h2 : auxMeetCoord 0 2 = (33 / 40, 19 / 40) := rfl
  rw [h2]
  intro e
  obtain ⟨⟨m, hm⟩, -⟩ := F.squeezedTorus_injective hε hε'
    (squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_sub_eq (m := 0) (by norm_num)))
    (squeezePair_mem_cross hε (by linarith) (mem_bands_of_sub_eq (m := 0) (by norm_num))) e
  norm_num at hm
  have h1 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : 2 * m = 1 := by exact_mod_cast h1
  omega

/-- **No other common points**: one is in a band at an angle where the waves agree, or on the
curves of the torus. -/
theorem mem_band_or_auxMeets (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    {a b : Fin 4} {x : S}
    (hx : x ∈ circleSet (F.auxFamilies hε hε' a) ∩ circleSet (F.auxFamilies hε hε' b)) :
    (∃ i s, auxGraphs ε a s = auxGraphs ε b s ∧ x = F.band i (s, auxGraphs ε a s)) ∨
      x ∈ F.auxMeets hε hε' a b := by
  obtain ⟨ha, hb⟩ := hx
  rw [F.circleSet_auxFamilies] at ha
  rcases ha with ha | ha
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ha
    exact Or.inl ⟨i, s, (F.band_mem_auxFamilies_iff hε hε' hε4 hr i
      (by linarith [abs_auxGraphs_lt hε hε4 a s]) b).1 hb, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := F.range_auxFamilies_last_subset hε hε' hr a ha
    exact Or.inr ⟨ha, F.mem_range_last_of_mem_cross hε hε' hε4 hy hb⟩

end TriangleFrame

end FloerAnalysis.Surgery

end
