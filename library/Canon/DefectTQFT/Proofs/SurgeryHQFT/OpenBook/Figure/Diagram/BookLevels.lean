/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowLegs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassageSlabs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedSlabs

/-!
# The levels of the picture of a book

The picture of a book of `F` flips is cut at twelve levels for each window: the two outer ones and
between them the ten levels of the germ of its spider.  A later window is lower.  So the cube falls
into the gaps between the windows, with the ones above the first and below the last, and eleven
slabs in each window.  Windows inside the slabs that hold their double points then hold all of
them and meet no level, and the slab value from the bottom to the top is the value of the picture.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.timeHeight`: the height on the screen of a time.
* `DefectTQFT.SurgeryHQFT.OpenBook.BookLevels`: the levels.
* `DefectTQFT.SurgeryHQFT.OpenBook.BookLevels.slabLo`, `slabHi`: the two ends of a slab.
* `DefectTQFT.SurgeryHQFT.OpenBook.BookLevels.ofGerms`: those of the germs of the windows.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.BookLevels.exists_slab`: the slabs cover the cube.
* `DefectTQFT.SurgeryHQFT.OpenBook.BookLevels.windows_notMem`, `exists_window`: the windows.
* `DefectTQFT.SurgeryHQFT.OpenBook.BookLevels.presentedVal_eq`: the value of the picture.
* `RibbonGraphB.Diagram.StagedGerm.deriv_ne_zero_rowHeight`: a level of a germ has no horizontal
  point.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsShownBook.deriv_height_ne_zero_outer`: the same for the
  two outer levels of a window.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The levels of a germ come strictly nearer to the middle. -/
theorem StagedPlaces.level_succ_lt (G : StagedPlaces D) (n : ℕ) :
    G.level (n + 1) < G.level n := by
  have hP := (G.pass 0).one_lt_ratio
  have hξ := (G.pass 0).scale_pos
  have hP₀ := G.ratio_pos
  have hw : ∀ m, 0 < G.width m := ScreenShear.width_pos hP₀ hξ
  have hle : G.width 0 ≤ G.range := div_le_self hξ.le (one_le_pow₀ hP.le)
  cases n with
  | zero =>
    exact ((div_lt_self (hw 0) hP).trans_le hle).trans_le G.range_le_edge
  | succ n =>
    refine div_lt_div_of_pos_right ?_ hP₀
    show G.width (n + 1) < G.width n
    rw [show G.width n = G.ratio ^ 2 * (G.ratio ^ 2 * G.width (n + 1)) by
      rw [← ScreenShear.reach_eq hP₀]; exact ScreenShear.width_eq hP₀ n, ← mul_assoc]
    exact lt_mul_of_one_lt_left (hw _) (one_lt_mul_of_lt_of_le (one_lt_pow₀ hP two_ne_zero)
      (one_le_pow₀ hP.le))

/-- **A level of a germ has no horizontal point.** -/
theorem StagedGerm.deriv_ne_zero_rowHeight (G : StagedGerm D) (σ : Bool) {n : ℕ} (hn : n ≤ 4)
    (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hm : (D.strand r s).2.2 = G.rowHeight σ n) : (deriv (D.strand r) s).2.2 ≠ 0 := by
  refine G.toGerm.deriv_height_ne_zero (z := G.rowHeight σ n) (z' := G.rowHeight σ n)
    (by rw [Icc_self, singleton_subset_iff]; exact G.rowHeight_mem σ n) (fun p t ht hm' => ?_)
    r s hs ⟨hm.ge, hm.le⟩
  exact G.deriv_end_ne_zero hn le_rfl (fun _ _ _ h h' => absurd (h.trans_le h') (lt_irrefl n)) p t
    ht (by rwa [uIcc_self, ← Icc_self])

end RibbonGraphB.Diagram

namespace DefectTQFT.SurgeryHQFT.OpenBook

open RibbonGraphB RibbonGraphB.Diagram

/-- The height on the screen of the time `t`. -/
def timeHeight (ε t : ℝ) : ℝ :=
  (1 - ε - t) / (1 - 2 * ε)

/-- The height of a point of the screen is that of its time. -/
theorem screen_height (n : ℕ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (Coordinates.screen n ε p).2.2 = timeHeight ε p.2.2 :=
  rfl

theorem timeHeight_add (ε t d : ℝ) :
    timeHeight ε (t + d) = timeHeight ε t - d / (1 - 2 * ε) := by
  rw [timeHeight, timeHeight, ← sub_div, ← sub_sub]

theorem timeHeight_lt {ε t t' : ℝ} (hε : ε < 1 / 2) (h : t < t') :
    timeHeight ε t' < timeHeight ε t :=
  div_lt_div_of_pos_right (by linarith) (by linarith)

theorem lt_half_of_le {ε : ℝ} {F : ℕ} (hF : 0 < F) (hε : ε ≤ 1 / (4 * F)) : ε < 1 / 2 := by
  have : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have : (1 : ℝ) / (4 * F) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem timeHeight_mem {ε t : ℝ} (hε : ε < 1 / 2) (ht : t ∈ Ioo ε (1 - ε)) :
    timeHeight ε t ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith [ht.2]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [ht.1])⟩

/-- The middle of a window on the screen has the height of the middle of its time. -/
theorem windowCentre_height {n : ℕ} (ε : ℝ) {F : ℕ} (k : ℕ) {B : Coordinates.SpiderMove}
    (hB : B.origin.2.2 = Cell.windowTime F k 0) :
    (Cell.windowCentre n ε B).2 = timeHeight ε ((k + 1 / 2) / F) := by
  show timeHeight ε B.origin.2.2 = _
  simp [hB, Cell.windowTime]

/-- **The levels of the windows of a book**: twelve for each window, a later window lower. -/
structure BookLevels (F : ℕ) where
  /-- The levels of a window, from below. -/
  level : Fin F → Fin 12 → ℝ
  level_strictMono : ∀ k, StrictMono (level k)
  level_below : ∀ k k', k < k' → level k' 11 < level k 0
  level_mem : ∀ k i, level k i ∈ Ioo (0 : ℝ) 1

namespace BookLevels

variable {F : ℕ} (l : BookLevels F)

/-- All levels. -/
def levels : Set ℝ :=
  range fun p : Fin F × Fin 12 => l.level p.1 p.2

theorem levels_finite : l.levels.Finite :=
  finite_range _

theorem levels_subset : l.levels ⊆ Ioo 0 1 := by
  rintro _ ⟨p, rfl⟩
  exact l.level_mem _ _

theorem level_mem_levels (k : Fin F) (i : Fin 12) : l.level k i ∈ l.levels :=
  ⟨(k, i), rfl⟩

/-- The levels of a later window are lower. -/
theorem level_lt_level {k k' : Fin F} (h : k < k') (i j : Fin 12) :
    l.level k' j < l.level k i :=
  ((l.level_strictMono k').monotone j.le_last).trans_lt
    ((l.level_below k k' h).trans_le ((l.level_strictMono k).monotone i.zero_le))

/-- The lowest level of a window is below those of the windows before it. -/
theorem level_zero_le {k j : Fin F} (h : k ≤ j) (i : Fin 12) : l.level j 0 ≤ l.level k i :=
  h.eq_or_lt.elim (fun e => e ▸ (l.level_strictMono k).monotone i.zero_le)
    fun h => (l.level_lt_level h i 0).le

/-- The highest level of a window is above those of the windows after it. -/
theorem level_le_last {j k : Fin F} (h : j ≤ k) (i : Fin 12) : l.level k i ≤ l.level j 11 :=
  h.eq_or_lt.elim (fun e => e ▸ (l.level_strictMono j).monotone i.le_last)
    fun h => (l.level_lt_level h 11 i).le

/-! ### Slabs -/

/-- The slabs: the gap above each window and that below the last, and those inside the windows. -/
abbrev Slab (F : ℕ) : Type :=
  Fin (F + 1) ⊕ Fin F × Fin 11

/-- The lower end of a slab. -/
def slabLo : Slab F → ℝ :=
  Sum.elim (Fin.lastCases 0 fun k => l.level k 11) fun p => l.level p.1 p.2.castSucc

/-- The upper end of a slab. -/
def slabHi : Slab F → ℝ :=
  Sum.elim (Fin.cases 1 fun k => l.level k 0) fun p => l.level p.1 p.2.succ

@[simp] theorem slabLo_inner (k : Fin F) (i : Fin 11) :
    l.slabLo (.inr (k, i)) = l.level k i.castSucc := rfl

@[simp] theorem slabHi_inner (k : Fin F) (i : Fin 11) :
    l.slabHi (.inr (k, i)) = l.level k i.succ := rfl

@[simp] theorem slabLo_gap (k : Fin F) : l.slabLo (.inl k.castSucc) = l.level k 11 := by
  simp [slabLo]

@[simp] theorem slabLo_bottom : l.slabLo (.inl (Fin.last F)) = 0 := by
  simp [slabLo]

@[simp] theorem slabHi_gap (k : Fin F) : l.slabHi (.inl k.succ) = l.level k 0 := rfl

@[simp] theorem slabHi_top : l.slabHi (.inl 0) = 1 := rfl

theorem slabLo_mem : ∀ s, l.slabLo s ∈ insert 0 l.levels
  | .inl g => g.lastCases (by simp) fun k => by simp [l.level_mem_levels]
  | .inr _ => Or.inr (l.level_mem_levels _ _)

theorem slabHi_mem : ∀ s, l.slabHi s ∈ insert 1 l.levels
  | .inl g => g.cases (by simp) fun k => by simp [l.level_mem_levels]
  | .inr _ => Or.inr (l.level_mem_levels _ _)

/-- **A slab has its lower end below its upper end.** -/
theorem slabLo_lt_slabHi : ∀ s, l.slabLo s < l.slabHi s
  | .inr (k, i) => l.level_strictMono k i.castSucc_lt_succ
  | .inl g => by
    induction g using Fin.cases with
    | zero =>
      rw [slabHi_top]
      rcases l.slabLo_mem (.inl 0) with e | e
      exacts [e.trans_lt one_pos, (l.levels_subset e).2]
    | succ j =>
      rw [slabHi_gap]
      generalize hg : j.succ = g
      induction g using Fin.lastCases with
      | last => simpa using (l.level_mem j 0).1
      | cast k =>
        rw [slabLo_gap]
        refine l.level_below j k (Fin.lt_def.2 ?_)
        have := congrArg Fin.val hg
        simp at this
        omega

/-- No level is inside a slab. -/
theorem level_notMem_slab (k : Fin F) (i : Fin 12) :
    ∀ s, l.level k i ∉ Ioo (l.slabLo s) (l.slabHi s)
  | .inr (k', i'), h => by
    simp only [slabLo_inner, slabHi_inner, mem_Ioo] at h
    rcases lt_trichotomy k k' with hk | rfl | hk
    · exact h.2.not_gt (l.level_lt_level hk _ _)
    · exact ((l.level_strictMono k).lt_iff_lt.1 h.2).not_ge
        (Fin.castSucc_lt_iff_succ_le.1 ((l.level_strictMono k).lt_iff_lt.1 h.1))
    · exact h.1.not_gt (l.level_lt_level hk _ _)
  | .inl g, h => by
    rcases lt_or_ge k.castSucc g with hk | hk
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (ne_zero_of_lt hk)
      rw [slabHi_gap] at h
      exact h.2.not_ge (l.level_zero_le (Fin.castSucc_lt_succ_iff.1 hk) i)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hk.trans_lt k.castSucc_lt_last).ne
      rw [slabLo_gap] at h
      exact h.1.not_ge (l.level_le_last (Fin.castSucc_le_castSucc_iff.1 hk) i)

/-- **The slabs cover the cube.** -/
theorem exists_slab {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ s, z ∈ Icc (l.slabLo s) (l.slabHi s) := by
  obtain ⟨g, hg, hmin⟩ := wellFounded_lt.has_min {g | l.slabLo (.inl g) ≤ z}
    ⟨Fin.last F, by simpa using hz.1⟩
  induction g using Fin.cases with
  | zero => exact ⟨.inl 0, hg, hz.2⟩
  | succ j =>
    have hj : z < l.level j 11 := by
      refine not_le.1 fun h => hmin j.castSucc ?_ j.castSucc_lt_succ
      simpa using h
    rcases le_total z (l.level j 0) with h₀ | h₀
    · exact ⟨.inl j.succ, hg, h₀⟩
    obtain ⟨i, hi, himin⟩ := wellFounded_lt.has_min {i | z ≤ l.level j i} ⟨11, hj.le⟩
    induction i using Fin.cases with
    | zero => exact ⟨.inr (j, 0), h₀, hi.trans ((l.level_strictMono j).monotone (Fin.zero_le _))⟩
    | succ i =>
      exact ⟨.inr (j, i), (not_le.1 fun h => himin i.castSucc h i.castSucc_lt_succ).le, hi⟩

/-! ### Windows -/

variable {W : Slab F → Finset (ℝ × ℝ)}

/-- **Windows inside slabs meet no level.** -/
theorem windows_notMem (hW : ∀ s, ∀ w ∈ W s, Icc w.1 w.2 ⊆ Ioo (l.slabLo s) (l.slabHi s))
    {z : ℝ} (hz : z ∈ l.levels) {w : ℝ × ℝ} (hw : w ∈ Finset.univ.biUnion W) :
    z ∉ Icc w.1 w.2 := by
  obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 hw
  obtain ⟨⟨k, i⟩, rfl⟩ := hz
  exact fun h => l.level_notMem_slab k i s (hW s w hs h)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **Double points in the windows of their slabs are in the windows of all.** -/
theorem exists_window
    (hdouble : ∀ t, ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        (D.strand r s).2.2 ∈ Icc (l.slabLo t) (l.slabHi t) →
          ∃ w ∈ W t, (D.strand r s).2.2 ∈ Ioo w.1 w.2) :
    ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ Finset.univ.biUnion W, (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  intro r r' s hs s' hs' e hne
  obtain ⟨t, ht⟩ := l.exists_slab (D.strand_height_mem r hs)
  obtain ⟨w, hw, h⟩ := hdouble t r r' s hs s' hs' e hne ht
  exact ⟨w, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, hw⟩, h⟩

/-- Plaques inside slabs meet no level. -/
theorem plaque_notMem (hcoupon : ∀ c, ∃ t, ∀ q ∈ unitSquare,
      (D.plaque c q).2.2 ∈ Ioo (l.slabLo t) (l.slabHi t))
    (c : Fin D.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    (D.plaque c q).2.2 ∉ l.levels := by
  rintro ⟨⟨k, i⟩, e⟩
  obtain ⟨t, ht⟩ := hcoupon c
  have h := ht q hq
  rw [← e] at h
  exact l.level_notMem_slab k i t h

/-- **The value of a front picture cut at the levels of a book**: with windows inside the slabs
holding their double points, no horizontal points at the levels and plaques inside slabs, it is
the slab value from the bottom to the top. -/
theorem presentedVal_eq [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} (hD : D.IsFrontPicture) (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hpass : ∀ r, IsInFront (D.strand r) (D.framing r) ∨ HasPassage (D.strand r) (D.framing r))
    (hW : ∀ t, ∀ w ∈ W t, Icc w.1 w.2 ⊆ Ioo (l.slabLo t) (l.slabHi t))
    (hdouble : ∀ t, ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        (D.strand r s).2.2 ∈ Icc (l.slabLo t) (l.slabHi t) →
          ∃ w ∈ W t, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hreg : ∀ k i r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = l.level k i →
      (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∃ t, ∀ q ∈ unitSquare,
      (D.plaque c q).2.2 ∈ Ioo (l.slabLo t) (l.slabHi t))
    {P Q : D.Row} (hP : P.height = 0) (hQ : Q.height = 1)
    {g : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    (hg : HasSlabValue hθ D (Finset.univ.biUnion W) l.levels P Q g) :
    ∃ (eA : A.colWord = P.word) (eB : B.colWord = Q.word),
      D.presentedVal hθ hA hB = A.evalObjIso.hom ≫ ((castIso signedObj eA).hom ≫ g ≫
        (castIso signedObj eB).inv) ≫ B.evalObjIso.inv :=
  presentedVal_eq_of_hasSlabValue_passage hD hA hB hpass (l.exists_window hdouble) l.levels_finite
    l.levels_subset (fun _ hz _ hw => l.windows_notMem hW hz hw)
    (fun r s hs ⟨p, e⟩ => hreg p.1 p.2 r s hs e.symm) (l.plaque_notMem hcoupon) hP hQ hg

/-! ### The levels of germs -/

/-- The levels of the window `k` of `F` with its germ: the time a twentieth of a flip after its
middle, those of the germ, and the time as long before its middle. -/
def windowLevel (ε : ℝ) (F k : ℕ) (G : StagedPlaces D) : Fin 12 → ℝ :=
  ![timeHeight ε ((k + 1 / 2) / F + 1 / (20 * F)),
    G.rowHeight false 0, G.rowHeight false 1, G.rowHeight false 2, G.rowHeight false 3,
    G.rowHeight false 4, G.rowHeight true 4, G.rowHeight true 3, G.rowHeight true 2,
    G.rowHeight true 1, G.rowHeight true 0,
    timeHeight ε ((k + 1 / 2) / F + -(1 / (20 * F)))]

/-- The levels of a window increase. -/
theorem windowLevel_strictMono {ε : ℝ} {F k : ℕ} {G : StagedPlaces D} (hε : ε < 1 / 2)
    (hcentre : G.centre.2 = timeHeight ε ((k + 1 / 2) / F)) (hscale : G.scale.2 = 1 / (1 - 2 * ε))
    (hedge : G.edge < 1 / (20 * F)) : StrictMono (windowLevel ε F k G) := by
  have hs : 0 < G.scale.2 := by rw [hscale]; exact one_div_pos.2 (by linarith)
  have h0 : G.level 0 = G.edge := rfl
  have hout : G.scale.2 * G.level 0 < 1 / (20 * F) / (1 - 2 * ε) := by
    rw [h0, hscale, one_div_mul_eq_div]
    exact div_lt_div_of_pos_right hedge (by linarith)
  have hl := fun n => mul_lt_mul_of_pos_left (G.level_succ_lt n) hs
  have := mul_pos hs (G.level_pos 4)
  unfold windowLevel
  generalize 1 / (20 * (F : ℝ)) = d at hout ⊢
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;>
    simp [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, timeHeight_add, hcentre,
      neg_div] <;>
    linarith [hl 0, hl 1, hl 2, hl 3]

/-- **The levels of the germs of the windows of a book.** -/
def ofGerms {ε : ℝ} (hε : ε ≤ 1 / (4 * F)) (G : Fin F → StagedPlaces D)
    (hcentre : ∀ k, (G k).centre.2 = timeHeight ε ((k + 1 / 2) / F))
    (hscale : ∀ k, (G k).scale.2 = 1 / (1 - 2 * ε))
    (hedge : ∀ k, (G k).edge < 1 / (20 * F)) : BookLevels F where
  level k := windowLevel ε F k (G k)
  level_strictMono k :=
    windowLevel_strictMono (lt_half_of_le k.pos hε) (hcentre k) (hscale k) (hedge k)
  level_below k k' h := by
    have hF : (1 : ℝ) ≤ F := by exact_mod_cast k.pos
    have hε' := lt_half_of_le k.pos hε
    refine timeHeight_lt hε' ?_
    have hk : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast h
    field_simp
    linarith
  level_mem k i := by
    have hF : (1 : ℝ) ≤ F := by exact_mod_cast k.pos
    have hε' := lt_half_of_le k.pos hε
    have hk : (k.val : ℝ) + 1 ≤ F := by exact_mod_cast k.isLt
    have hεF : ε * (4 * F) ≤ 1 := (le_div_iff₀ (by linarith)).1 hε
    have m := (windowLevel_strictMono hε' (hcentre k) (hscale k) (hedge k)).monotone
    refine ⟨lt_of_lt_of_le ?_ (m i.zero_le), lt_of_le_of_lt (m i.le_last) ?_⟩
    · refine (timeHeight_mem hε' ⟨?_, ?_⟩).1 <;> field_simp <;>
        nlinarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ _)]
    · refine (timeHeight_mem hε' ⟨?_, ?_⟩).2 <;> field_simp <;>
        nlinarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ _)]

/-- **Only the outer levels of germs need be seen to have no horizontal point.** -/
theorem ofGerms_deriv_ne_zero {ε : ℝ} (hε : ε ≤ 1 / (4 * F)) (G : Fin F → StagedGerm D)
    (hcentre : ∀ k, (G k).centre.2 = timeHeight ε ((k + 1 / 2) / F))
    (hscale : ∀ k, (G k).scale.2 = 1 / (1 - 2 * ε))
    (hedge : ∀ k, (G k).edge < 1 / (20 * F))
    (houter : ∀ (k : Fin F) (d : ℝ), d = 1 / (20 * F) ∨ d = -(1 / (20 * F)) →
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2.2 = timeHeight ε ((k + 1 / 2) / F + d) → (deriv (D.strand r) s).2.2 ≠ 0)
    (k : Fin F) (i : Fin 12) (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hm : (D.strand r s).2.2 =
      (ofGerms hε (fun k => (G k).toStagedPlaces) hcentre hscale hedge).level k i) :
    (deriv (D.strand r) s).2.2 ≠ 0 := by
  fin_cases i
  · exact houter k _ (Or.inl rfl) r s hs hm
  all_goals first
    | exact (G k).deriv_ne_zero_rowHeight _ (by norm_num) r s hs hm
    | exact houter k _ (Or.inr rfl) r s hs hm

/-- The middle slab of a window is that between the innermost levels of its germ. -/
theorem ofGerms_middle {ε : ℝ} (hε : ε ≤ 1 / (4 * F)) (G : Fin F → StagedPlaces D)
    (hcentre : ∀ k, (G k).centre.2 = timeHeight ε ((k + 1 / 2) / F))
    (hscale : ∀ k, (G k).scale.2 = 1 / (1 - 2 * ε))
    (hedge : ∀ k, (G k).edge < 1 / (20 * F)) (k : Fin F) :
    Ioo ((ofGerms hε G hcentre hscale hedge).slabLo (.inr (k, 5)))
        ((ofGerms hε G hcentre hscale hedge).slabHi (.inr (k, 5))) =
      Ioo ((G k).rowHeight false 4) ((G k).rowHeight true 4) :=
  rfl

end BookLevels

end DefectTQFT.SurgeryHQFT.OpenBook

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open RibbonGraphB RibbonGraphB.Diagram
open Coordinates (screen screenTime)
open Stages (Ordered Flip Schedule)
open Model (Vertex centres)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)}

variable {hr : Schedule W T l} {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {B : Fin l.length → Coordinates.SpiderMove} {M ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε : ℝ}
  {slot : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- The time of a point at the height of `t` is `t`. -/
theorem screenTime_of_height {p : ℝ × ℝ × ℝ} {t : ℝ} (hε : 1 - 2 * ε ≠ 0)
    (hp : p.2.2 = timeHeight ε t) : screenTime ε p = t := by
  simp only [screenTime, hp, timeHeight]
  rw [mul_div_cancel₀ _ hε]
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A A' : Boundary C} {D : Diagram A A'}

/-- **The outer levels of a window have no horizontal point.** -/
theorem IsShownBook.deriv_height_ne_zero_outer (h : IsShownBook hr δ S B M ψ ε slot)
    (Q : D.ShowsPieces (shownCurve (centres W ∘ hr.time) l S δ ε (ψ ∘ screen n ε ∘ M) slot))
    (hann : ∀ r, D.graph.annular r = false) (k : Fin l.length) (d : ℝ)
    (hd : d = 1 / (20 * (l.length : ℝ)) ∨ d = -(1 / (20 * (l.length : ℝ))))
    (r : Fin D.graph.ribbons) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : (D.strand r t).2.2 = timeHeight ε ((k + 1 / 2) / l.length + d)) :
    (deriv (D.strand r) t).2.2 ≠ 0 := by
  have hF : (l.length : ℝ) ≠ 0 := by exact_mod_cast h.length_pos.ne'
  have hs := screenTime_of_height h.one_sub_pos.ne' hm
  rcases hd with rfl | rfl
  · refine h.deriv_height_ne_zero Q hann (k := k + 1) k.isLt ht ?_
    rw [hs, abs_le]
    push_cast
    constructor <;> field_simp <;> linarith
  · refine h.deriv_height_ne_zero Q hann (k := k) k.isLt.le ht ?_
    rw [hs, abs_le]
    constructor <;> field_simp <;> linarith

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
