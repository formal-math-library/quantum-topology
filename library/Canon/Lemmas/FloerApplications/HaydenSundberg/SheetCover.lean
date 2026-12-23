/-
Placements of the bores of the sheet model by fibre maps.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.CoveredMap
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetModel
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetPlacement

/-!
# Placements of the sheet model

The outer slab of the sheet model is covered by the outside of the middle of the thin sheet and by
the two bores.  Moves of the bores by fibre maps that are still outside the middle, stay in it and
keep apart give a placement of this region: the identity outside the middle and the move on each
bore, with a smooth inverse.  The fibre maps keep the height over the sheet, so nothing else has to
be checked.

## Main definitions and results

* `FarFloer.HaydenSundberg.SheetData.modelRegion`, `FarFloer.HaydenSundberg.BoreMoves`.
* `FarFloer.HaydenSundberg.BoreMoves.exists_placement`.
* `FarFloer.HaydenSundberg.SheetData.IsGood.isCompact_compl_outerSet`.
-/

open Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A point of the complex plane as a point along the sheet. -/
def planePoint (q : ℂ) : ℝ × ℝ :=
  (q.re, q.im)

namespace SheetData

variable {S : SheetData}

/-- The hole of a bore. -/
def boreHole (i : Fin 2) : Fin 4 :=
  Fin.natAdd 2 i

variable (S) in
/-- The domain of the thin sheet without the bores. -/
def corePlanar : ℝ × ℝ → ℝ :=
  holed 1 2 S.outerQ (fun _ => 3) (fun _ => 4) fun i : Fin 2 => S.holeQ (Fin.castAdd 2 i)

variable (S) in
/-- The outside of the middle of the thin sheet. -/
def outerSet : Set E3 :=
  {p | 1 < S.across p ^ 2 ∨ S.corePlanar (sheetPlane p) < 1}

variable (S) in
/-- The neighbourhood of a bore. -/
def boreSet (i : Fin 2) : Set E3 :=
  {p | S.holeQ (boreHole i) (sheetPlane p) < 4}

variable (S) in
/-- The region that is placed. -/
def modelRegion : Set E3 :=
  S.outerSet ∪ ⋃ i, S.boreSet i

namespace IsGood

variable (H : S.IsGood)

include H in
/-- The values of the middle. -/
theorem corePlanar_mem (v : ℝ × ℝ) : S.corePlanar v ∈ Icc (0 : ℝ) 1 :=
  holed_mem_Icc (by norm_num) (fun _ => by norm_num) (fun i => H.inside _)
    (fun i j v hi hj => Fin.castAdd_injective 2 2 (H.apart _ _ v hi hj)) v

include H in
/-- The middle is smooth. -/
theorem contDiff_corePlanar : ContDiff ℝ ∞ S.corePlanar :=
  contDiff_holed H.contDiff_outerQ fun _ => contDiff_holeQ _

include H in
/-- The outside of the middle is open. -/
theorem isOpen_outerSet : IsOpen S.outerSet :=
  (isOpen_lt continuous_const (H.contDiff_across.continuous.pow 2)).union
    (isOpen_lt (H.contDiff_corePlanar.continuous.comp sheetPlane.continuous) continuous_const)

/-- A bore is open. -/
theorem isOpen_boreSet (i : Fin 2) : IsOpen (S.boreSet i) :=
  isOpen_lt ((contDiff_holeQ _).continuous.comp sheetPlane.continuous) continuous_const

include H in
/-- In a bore the middle is full. -/
theorem corePlanar_eq_one_of_boreSet {i : Fin 2} {p : E3} (hp : p ∈ S.boreSet i) :
    S.corePlanar (sheetPlane p) = 1 :=
  holed_eq_one (by norm_num) (fun _ => by norm_num) (H.inside _ _ hp) fun j =>
    not_lt.1 fun hj => by
      have h := congrArg Fin.val (H.apart _ _ _ hj hp)
      simp only [boreHole, Fin.val_castAdd, Fin.val_natAdd] at h
      omega

include H in
/-- Two bores are apart. -/
theorem eq_of_boreSet {i j : Fin 2} {p : E3} (hi : p ∈ S.boreSet i) (hj : p ∈ S.boreSet j) :
    i = j :=
  Fin.natAdd_injective 2 2 (H.apart _ _ _ hi hj)

include H in
/-- **Below its top value the outer slab lies in the region.** -/
theorem mem_modelRegion_of_slabFun_lt {p : E3} (h : S.slabFun p < 7/2) : p ∈ S.modelRegion := by
  by_contra hn
  simp only [modelRegion, outerSet, boreSet, mem_union, mem_ofPred_eq, mem_iUnion, not_or,
    not_lt, not_exists] at hn
  obtain ⟨⟨hu, hc⟩, hb⟩ := hn
  have hc1 := le_antisymm (H.corePlanar_mem (sheetPlane p)).2 hc
  have hs : S.slabPlanar (sheetPlane p) = 1 := by
    have hz : ∀ i, hump (3 : ℝ) 4 (S.holeQ (boreHole i) (sheetPlane p)) = 0 := fun i =>
      hump_eq_zero (by norm_num) (hb i)
    rw [← hc1, slabPlanar, corePlanar, holed, holed,
      Fin.sum_univ_add (a := 2) (b := 2) (fun i => hump (3 : ℝ) 4 (S.holeQ i (sheetPlane p))),
      Finset.sum_eq_zero (s := Finset.univ)
        (f := fun i : Fin 2 => hump (3 : ℝ) 4 (S.holeQ (Fin.natAdd 2 i) (sheetPlane p)))
        fun i _ => hz i, add_zero]
  rw [slabFun, sheetBump, Function.comp_apply, hs, hump_eq_one (by norm_num) hu] at h
  norm_num at h

include H in
/-- **Below its top value the outer column lies outside the middle.** -/
theorem mem_outerSet_of_colFun_lt {p : E3} (h : S.colFun p < 7/2) : p ∈ S.outerSet := by
  by_contra hn
  simp only [outerSet, mem_ofPred_eq, not_or, not_lt] at hn
  obtain ⟨hE, hq⟩ := of_holed_pos (by norm_num : (1 : ℝ) < 2) (fun _ => by norm_num)
    (fun i => H.inside _) (fun i j v hi hj => Fin.castAdd_injective 2 2 (H.apart _ _ v hi hj))
    (zero_lt_one.trans_le hn.2)
  have hcol : S.colPlanar (sheetPlane p) = 1 :=
    holed_eq_one (by norm_num) (fun _ => by norm_num) (hE.le.trans (by norm_num)) fun i =>
      (by norm_num : (2 : ℝ) ≤ 3).trans (hq i).le
  rw [colFun, sheetBump, Function.comp_apply, hcol,
    hump_eq_one (by norm_num) (hn.1.trans (by norm_num))] at h
  norm_num at h

include H in
/-- The middle of the thin sheet is compact. -/
theorem isCompact_compl_outerSet : IsCompact S.outerSetᶜ := by
  have hlen := H.len_pos
  set I := Icc (S.mid - 2 * S.len) (S.mid + 2 * S.len)
  let Z := (fun p : ℝ × ℝ => S.L p.1 + p.2 * S.B p.1) '' (I ×ˢ Icc (-2 : ℝ) 2)
  have hI : IsCompact I := isCompact_Icc
  have hZ : IsCompact Z := (hI.prod isCompact_Icc).image
    ((H.contDiff_L.continuous.comp continuous_fst).add
      (continuous_snd.mul (H.contDiff_B.continuous.comp continuous_fst)))
  let f : ℝ × ℝ × ℝ → E3 := fun q => !₂[S.ε * q.1 + S.X q.2.1, q.2.1, q.2.2]
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    exacts [(continuous_const.mul continuous_fst).add
      (H.contDiff_X.continuous.comp (continuous_fst.comp continuous_snd)),
      continuous_fst.comp continuous_snd, continuous_snd.comp continuous_snd]
  refine ((((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (hI.prod hZ))).image
    hf).of_isClosed_subset
    H.isOpen_outerSet.isClosed_compl fun p hp => ?_
  simp only [outerSet, mem_compl_iff, mem_ofPred_eq, not_or, not_lt] at hp
  obtain ⟨hu, hc⟩ := hp
  obtain ⟨hE, -⟩ := of_holed_pos (by norm_num : (1 : ℝ) < 2) (fun _ => by norm_num)
    (fun i => H.inside _) (fun i j v hi hj => Fin.castAdd_injective 2 2 (H.apart _ _ v hi hj))
    (zero_lt_one.trans_le hc)
  simp only [outerQ, sheetPlane_apply] at hE
  set a := (p 1 - S.mid) / S.len
  set b := (p 2 - S.L (p 1)) / S.B (p 1)
  have ha : a * S.len = p 1 - S.mid := div_mul_cancel₀ _ hlen.ne'
  have hb : b * S.B (p 1) = p 2 - S.L (p 1) := div_mul_cancel₀ _ (H.B_pos _).ne'
  have hu' : |S.across p| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hu
  have ha' : |a| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hb' : |b| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [abs_le] at hu' ha' hb'
  have hy : p 1 ∈ I := ⟨by nlinarith, by nlinarith⟩
  refine ⟨(S.across p, p 1, p 2), ⟨⟨hu'.1, hu'.2⟩, hy, (p 1, b), ⟨hy, hb'.1, hb'.2⟩, ?_⟩, ?_⟩
  · show S.L (p 1) + b * S.B (p 1) = p 2
    linarith
  · ext j
    fin_cases j
    · show S.ε * S.across p + S.X (p 1) = p 0
      rw [across, mul_div_cancel₀ _ H.ε_pos.ne']
      ring
    · rfl
    · rfl

end IsGood

end SheetData

/-- Moves of the two bores of a sheet model: at each height over the sheet a turn, a scaling and
a translation round the centre of the bore. -/
structure BoreMoves (S : SheetData) where
  /-- The centres. -/
  centre : Fin 2 → ℂ
  /-- The translations. -/
  l : Fin 2 → ℝ → ℂ
  /-- The scales. -/
  r : Fin 2 → ℝ → ℝ
  /-- The angles. -/
  θ : Fin 2 → ℝ → ℝ
  /-- The translations are smooth. -/
  contDiff_l : ∀ i, ContDiff ℝ ∞ (l i)
  /-- The scales are smooth. -/
  contDiff_r : ∀ i, ContDiff ℝ ∞ (r i)
  /-- The angles are smooth. -/
  contDiff_θ : ∀ i, ContDiff ℝ ∞ (θ i)
  /-- The scales are positive. -/
  r_pos : ∀ i t, 0 < r i t
  /-- Outside the middle nothing moves. -/
  still : ∀ i t, 1 ≤ (t / S.ε) ^ 2 →
    l i t = 0 ∧ r i t = 1 ∧ Complex.exp ((θ i t : ℂ) * Complex.I) = 1
  /-- In the middle the bores stay in the middle. -/
  inside : ∀ i (t : ℝ) (q : ℂ), (t / S.ε) ^ 2 ≤ 1 →
    S.holeQ (SheetData.boreHole i) (planePoint q) < 4 →
      S.corePlanar (planePoint (fibreMove (centre i) (l i) (r i) (θ i) (t, q)).2) = 1
  /-- The two bores keep apart. -/
  apart : ∀ i j (t : ℝ) (q q' : ℂ), (t / S.ε) ^ 2 ≤ 1 → i ≠ j →
    S.holeQ (SheetData.boreHole i) (planePoint q) < 4 →
      S.holeQ (SheetData.boreHole j) (planePoint q') < 4 →
        (fibreMove (centre i) (l i) (r i) (θ i) (t, q)).2 ≠
          (fibreMove (centre j) (l j) (r j) (θ j) (t, q')).2

namespace BoreMoves

variable {S : SheetData} (M : BoreMoves S)

/-- The move of a bore, as a map of space. -/
def move (i : Fin 2) : E3 → E3 :=
  sheetMove S.X (M.centre i) (M.l i) (M.r i) (M.θ i)

/-- The height over the sheet in units of thickness. -/
theorem across_eq (p : E3) : S.across p = (sheetCoord S.X p).1 / S.ε :=
  rfl

/-- The straightened image of a point. -/
theorem sheetCoord_move (i : Fin 2) (p : E3) : sheetCoord S.X (M.move i p) =
    fibreMove (M.centre i) (M.l i) (M.r i) (M.θ i) (sheetCoord S.X p) :=
  (sheetCoord S.X).apply_symm_apply _

/-- A move keeps the height over the sheet. -/
theorem across_move (i : Fin 2) (p : E3) : S.across (M.move i p) = S.across p := by
  rw [across_eq, across_eq, M.sheetCoord_move, fibreMove_fst]

/-- The coordinates along the sheet of the image. -/
theorem sheetPlane_move (i : Fin 2) (p : E3) : sheetPlane (M.move i p) =
    planePoint (fibreMove (M.centre i) (M.l i) (M.r i) (M.θ i) (sheetCoord S.X p)).2 := by
  rw [← M.sheetCoord_move]
  rfl

/-- Outside the middle a move does nothing. -/
theorem move_eq_self (i : Fin 2) {p : E3} (hp : 1 ≤ S.across p ^ 2) : M.move i p = p := by
  obtain ⟨hl, hr, hθ⟩ := M.still i (sheetCoord S.X p).1 hp
  have : fibreMove (M.centre i) (M.l i) (M.r i) (M.θ i) (sheetCoord S.X p) = sheetCoord S.X p := by
    refine Prod.ext rfl ?_
    simp [fibreMove, hl, hr, hθ]
  rw [move, sheetMove, this, Equiv.symm_apply_apply]

/-- A move as a diffeomorphism. -/
theorem exists_diffeomorph (H : S.IsGood) (i : Fin 2) :
    ∃ Φ : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3, (Φ : E3 → E3) = M.move i := by
  obtain ⟨hs, -, M', hs', hl, hr⟩ := sheetMove_spec (c := M.centre i) H.contDiff_X (M.contDiff_l i)
    (M.contDiff_r i) (M.contDiff_θ i) fun t => (M.r_pos i t).ne'
  exact ⟨⟨⟨M.move i, M', hl, hr⟩, hs.contMDiff, hs'.contMDiff⟩, rfl⟩

include M in
/-- **The placement**: on the model region a map with a smooth inverse on an open image, the
identity outside the middle and the move on each bore. -/
theorem exists_placement (H : S.IsGood) :
    ∃ ι ι' : E3 → E3, IsOpen (ι '' S.modelRegion) ∧ EqOn ι id S.outerSet ∧
      EqOn ι' id S.outerSet ∧ (∀ i, EqOn ι (M.move i) (S.boreSet i)) ∧
      (∀ x ∈ S.modelRegion, ι' (ι x) = x ∧ ContDiffAt ℝ ∞ ι x) ∧
      ∀ y ∈ ι '' S.modelRegion, ι' y ∈ S.modelRegion ∧ ι (ι' y) = y ∧ ContDiffAt ℝ ∞ ι' y := by
  choose Φ hΦ using M.exists_diffeomorph H
  let W : Option (Fin 2) → Set E3 := fun o => o.elim S.outerSet S.boreSet
  let F : Option (Fin 2) → (E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) := fun o =>
    o.elim (Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞) Φ
  have hout : ∀ i, ∀ x ∈ S.outerSet, x ∈ S.boreSet i → M.move i x = x := fun i x hx hxi =>
    hx.elim (fun h => M.move_eq_self i h.le)
      fun h => absurd (H.corePlanar_eq_one_of_boreSet hxi) h.ne
  have hno : ∀ i, ∀ x ∈ S.boreSet i, M.move i x ∈ S.outerSet → 1 < S.across x ^ 2 := by
    intro i x hxi hmem
    by_contra hn
    rcases hmem with h | h
    · rw [M.across_move] at h
      exact hn h
    · rw [M.sheetPlane_move] at h
      exact h.ne (M.inside i _ _ (not_lt.1 hn) hxi)
  have hW : ∀ o, IsOpen (W o) := by
    rintro (_ | i)
    exacts [H.isOpen_outerSet, SheetData.IsGood.isOpen_boreSet i]
  have hagree : ∀ o o', EqOn (F o) (F o') (W o ∩ W o') := by
    rintro (_ | i) (_ | j) x ⟨hx, hx'⟩
    · rfl
    · show x = Φ j x
      rw [hΦ, hout j x hx hx']
    · show Φ i x = x
      rw [hΦ, hout i x hx' hx]
    · obtain rfl := H.eq_of_boreSet hx hx'
      rfl
  have hinj : ∀ o o', ∀ x ∈ W o, ∀ y ∈ W o', F o x = F o' y → x ∈ W o' := by
    rintro (_ | i) (_ | j) x hx y hy h
    · exact hx
    · have h' : x = M.move j y := by rw [← hΦ]; exact h
      subst h'
      show M.move j y ∈ S.boreSet j
      rw [M.move_eq_self j (hno j y hy hx).le]
      exact hy
    · have h' : M.move i x = y := by rw [← hΦ]; exact h
      subst h'
      exact Or.inl (hno i x hx hy)
    · show x ∈ S.boreSet j
      rcases eq_or_ne i j with rfl | hij
      · exact hx
      have h' : M.move i x = M.move j y := by rw [← hΦ, ← hΦ]; exact h
      have hu : S.across x = S.across y := by
        have := congrArg S.across h'
        rwa [M.across_move, M.across_move] at this
      rcases le_or_gt (S.across x ^ 2) 1 with hle | hgt
      · refine absurd ?_ (M.apart i j (sheetCoord S.X x).1 (sheetCoord S.X x).2
          (sheetCoord S.X y).2 hle hij hx hy)
        have h₁ : (sheetCoord S.X x).1 = (sheetCoord S.X y).1 := by
          rw [across_eq, across_eq, div_left_inj' H.ε_pos.ne'] at hu
          exact hu
        have := congrArg (fun p => (sheetCoord S.X p).2) h'
        simp only [M.sheetCoord_move] at this
        rw [Prod.mk.eta, h₁, Prod.mk.eta]
        exact this
      · rw [M.move_eq_self i hgt.le, M.move_eq_self j (hu ▸ hgt.le)] at h'
        exact h' ▸ hy
  obtain ⟨hop, ψ, ψ', heq, hfw, hbw⟩ := exists_inverse_of_cover W hW F hagree hinj
  have hmem : ∀ {x}, x ∈ S.modelRegion ↔ x ∈ ⋃ o, W o := fun {x} => by
    simp [W, SheetData.modelRegion, Option.exists, mem_iUnion]
  have himg : ψ '' S.modelRegion = ⋃ o, F o '' W o := by
    ext y
    simp only [mem_image, mem_iUnion, hmem]
    exact ⟨fun ⟨x, ⟨o, ho⟩, h⟩ => ⟨o, x, ho, (heq o ho).symm.trans h⟩,
      fun ⟨o, x, ho, h⟩ => ⟨x, ⟨o, ho⟩, (heq o ho).trans h⟩⟩
  refine ⟨ψ, ψ', himg ▸ hop, fun x hx => heq none hx, fun x hx => ?_,
    fun i x hx => (heq (some i) hx).trans (congrFun (hΦ i) x),
    fun x hx => (hfw x (hmem.1 hx)).2, fun y hy => ?_⟩
  · have h₁ : ψ x = x := heq none hx
    have h₂ := (hfw x (mem_iUnion.2 ⟨none, hx⟩)).2.1
    rwa [h₁] at h₂
  · obtain ⟨h₁, h₂, h₃⟩ := hbw y (himg ▸ hy)
    exact ⟨hmem.2 h₁, h₂, h₃⟩

end BoreMoves

end FarFloer.HaydenSundberg

end
