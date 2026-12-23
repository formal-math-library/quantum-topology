/-
The four tiles of the zigzag of a fold.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Fold.Collar

/-!
# The tiles of a zigzag

For a bordism `S`, four maps of `[0, 1] × S` into itself tile it: two cylinders over `S`, a fold
and a cofold of `S`, with the identifications of `BordismPresentation.Fold.IsFoldMap` and
`BordismPresentation.Fold.IsCofoldMap`.  The lower cylinder and the fold meet along a side over
the incoming end, the cofold and the upper cylinder along a side over the outgoing end, and the
first pair meets the second along three copies of `S`, as in a zigzag.

## Main definitions

* `BordismPresentation.Fold.tileBottom`, `tileFold`, `tileCofold`, `tileTop`: the four tiles.

## Main results

* `tileFold_eq_iff`, `tileCofold_eq_iff`: the collapses of the tiles.
* `tileFold_eq_tileBottom_iff`, `tileFold_eq_tileCofold_iff`, `tileBottom_eq_tileCofold_iff`,
  `tileFold_eq_tileTop_iff`, `tileCofold_eq_tileTop_iff`, `tileBottom_ne_tileTop`: the seams.
* `tile_cover`: the tiles cover `[0, 1] × S`.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

/-- The lower cylinder near the incoming end. -/
def bottomBand : BandMap where
  toFun := zigzagBottom
  continuous_toFun := continuous_zigzagBottom
  mapsTo _ hp := (zigzag_mem hp).1
  band σ := σ / 4
  map_top σ _ := by
    simp only [zigzagBottom, Prod.mk.injEq, true_and]
    ring
  snd_eq_one _ hp := (zigzag_snd_eq_one hp).1.1

/-- The cofold near the incoming end. -/
def cofoldBand : BandMap where
  toFun := zigzagCofold
  continuous_toFun := continuous_zigzagCofold
  mapsTo _ hp := (zigzag_mem hp).2.1
  band σ := 1 / 2 - σ / 4
  map_top σ _ := by
    simp only [zigzagCofold, Prod.mk.injEq]
    constructor <;> ring
  snd_eq_one _ hp := (zigzag_snd_eq_one hp).2.1.1

/-- The fold near the incoming end. -/
def foldBand : BandMap where
  toFun := zigzagFold
  continuous_toFun := continuous_zigzagFold
  mapsTo p hp := by
    obtain ⟨ht, hs₀, hs₁⟩ := zigzagFold_mem hp
    exact ⟨⟨(zigzagLow_mem ht.2).1.trans hs₀, hs₁.trans (by norm_num)⟩, ht⟩
  band σ := 3 / 4 - σ / 4
  map_top σ _ := zigzagFold_top σ
  snd_eq_one _ hp := (zigzagFold_snd_eq_one hp).1

/-- The upper cylinder near the incoming end. -/
def topBand : BandMap where
  toFun := zigzagTop
  continuous_toFun := continuous_zigzagTop
  mapsTo _ hp := (zigzag_mem hp).2.2
  band σ := (3 + σ) / 4
  map_top _ _ := rfl
  snd_eq_one _ hp := (zigzag_snd_eq_one hp).2.2.1

/-- Near the two ends the lower cylinder has one band. -/
theorem bottom_band (σ : Icc (0 : ℝ) 1) : bottomBand.bandIcc σ = topBand.mirror.bandIcc σ :=
  Subtype.ext (by simp [BandMap.bandIcc, BandMap.mirror, bottomBand, topBand]; ring)

/-- Near the two ends the fold has one band. -/
theorem fold_band (σ : Icc (0 : ℝ) 1) : foldBand.bandIcc σ = cofoldBand.mirror.bandIcc σ :=
  Subtype.ext (by simp [BandMap.bandIcc, BandMap.mirror, foldBand, cofoldBand]; ring)

/-- Near the two ends the cofold has one band. -/
theorem cofold_band (σ : Icc (0 : ℝ) 1) : cofoldBand.bandIcc σ = foldBand.mirror.bandIcc σ :=
  Subtype.ext (by simp [BandMap.bandIcc, BandMap.mirror, foldBand, cofoldBand]; ring)

/-- Near the two ends the upper cylinder has one band. -/
theorem top_band (σ : Icc (0 : ℝ) 1) : topBand.bandIcc σ = bottomBand.mirror.bandIcc σ :=
  Subtype.ext (by simp [BandMap.bandIcc, BandMap.mirror, bottomBand, topBand]; ring)

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

/-- The tile of the lower cylinder. -/
def tileBottom : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S bottomBand topBand.mirror bottom_band

/-- The tile of the fold. -/
def tileFold : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S foldBand cofoldBand.mirror fold_band

/-- The tile of the cofold. -/
def tileCofold : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S cofoldBand foldBand.mirror cofold_band

/-- The tile of the upper cylinder. -/
def tileTop : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S topBand bottomBand.mirror top_band

/-- The tiles are continuous. -/
theorem continuous_tiles :
    Continuous (tileBottom S) ∧ Continuous (tileFold S) ∧ Continuous (tileCofold S) ∧
      Continuous (tileTop S) :=
  ⟨continuous_collarLift, continuous_collarLift, continuous_collarLift, continuous_collarLift⟩

section Square

variable {σ σ' t t' : Icc (0 : ℝ) 1}

/-- Equal values of band maps in coordinates. -/
theorem square_eq_iff {b c : BandMap} :
    b.square (σ, t) = c.square (σ', t') ↔
      b.toFun ((σ : ℝ), (t : ℝ)) = c.toFun ((σ' : ℝ), (t' : ℝ)) :=
  ⟨fun h => congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => ((p.1 : ℝ), (p.2 : ℝ))) h,
    fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (Subtype.ext (congrArg Prod.snd h :))⟩

/-- Equal values of mirror images in coordinates. -/
theorem square_mirror_eq_iff {b c : BandMap} :
    b.mirror.square (σ, t) = c.mirror.square (σ', t') ↔
      b.toFun (1 - (σ : ℝ), (t : ℝ)) = c.toFun (1 - (σ' : ℝ), (t' : ℝ)) := by
  rw [square_eq_iff]
  simp [BandMap.mirror, Prod.ext_iff]

/-- The parameters of the square of subtypes lie in the square. -/
theorem mem_square : ((σ : ℝ), (t : ℝ)) ∈ unitSquare := ⟨σ.2, t.2⟩

/-- The reversed parameters lie in the square. -/
theorem mirror_mem_square : (1 - (σ : ℝ), (t : ℝ)) ∈ unitSquare :=
  ⟨⟨by linarith [σ.2.2], by linarith [σ.2.1]⟩, t.2⟩

end Square

variable {S}

/-- The tile of the lower cylinder is injective. -/
theorem injective_tileBottom : Injective (tileBottom S) := fun a b h => by
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · refine Prod.ext (Subtype.ext ?_) hp.symm
    have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, bottomBand] at this
    linarith
  · have := injOn_zigzagBottom mem_square mem_square (square_eq_iff.1 he)
    simp only [Prod.mk.injEq, ← Subtype.ext_iff] at this
    exact Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm))
  · have := injective_zigzagTop (square_mirror_eq_iff.1 he)
    simp only [Prod.mk.injEq, sub_right_inj, ← Subtype.ext_iff] at this
    exact Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm))

/-- The tile of the upper cylinder is injective. -/
theorem injective_tileTop : Injective (tileTop S) := fun a b h => by
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · refine Prod.ext (Subtype.ext ?_) hp.symm
    have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, topBand] at this
    linarith
  · have := injective_zigzagTop (square_eq_iff.1 he)
    simp only [Prod.mk.injEq, ← Subtype.ext_iff] at this
    exact Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm))
  · have := injOn_zigzagBottom mirror_mem_square mirror_mem_square (square_mirror_eq_iff.1 he)
    simp only [Prod.mk.injEq, sub_right_inj, ← Subtype.ext_iff] at this
    exact Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm))

/-- The height zero of a collar of height one. -/
theorem colIn_zero (x : M.carrier) : colIn S (left, x) = S.inCollar (halfLineMk 0, x) := rfl

/-- The height zero of the outgoing collar of height one. -/
theorem colOut_zero (y : N.carrier) : colOut S (left, y) = S.outCollar (halfLineMk 0, y) := rfl

/-- The tile of the fold collapses exactly the segments over the outgoing end. -/
theorem tileFold_eq_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileFold S a = tileFold S b ↔
      a = b ∨ ∃ y, a.2 = S.outCollar (halfLineMk 0, y) ∧ b.2 = S.outCollar (halfLineMk 0, y) := by
  constructor
  · intro h
    rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
      ⟨t, t', y, ha, hb, he⟩
    · refine .inl (Prod.ext (Subtype.ext ?_) hp.symm)
      have := congrArg Subtype.val hσ
      simp only [BandMap.bandIcc, foldBand] at this
      linarith
    · have := injOn_zigzagFold mem_square mem_square (square_eq_iff.1 he)
      simp only [Prod.mk.injEq, ← Subtype.ext_iff] at this
      exact .inl (Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm)))
    · rcases (zigzagCofold_eq_iff _ _).1 (square_mirror_eq_iff.1 he) with h' | ⟨h₁, h₂⟩
      · simp only [Prod.mk.injEq, sub_right_inj, ← Subtype.ext_iff] at h'
        exact .inl (Prod.ext h'.1 (ha.trans (h'.2 ▸ hb.symm)))
      · exact .inr ⟨y, by rw [ha, show t = left from Subtype.ext h₁, colOut_zero],
          by rw [hb, show t' = left from Subtype.ext h₂, colOut_zero]⟩
  · rintro (rfl | ⟨y, ha, hb⟩)
    · rfl
    · exact (collarLift_eq_iff a b).2 (.inr (.inr ⟨left, left, y, ha, hb,
        square_mirror_eq_iff.2 ((zigzagCofold_eq_iff _ _).2 (.inr ⟨rfl, rfl⟩))⟩))

/-- The tile of the cofold collapses exactly the segments over the incoming end. -/
theorem tileCofold_eq_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileCofold S a = tileCofold S b ↔
      a = b ∨ ∃ x, a.2 = S.inCollar (halfLineMk 0, x) ∧ b.2 = S.inCollar (halfLineMk 0, x) := by
  constructor
  · intro h
    rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
      ⟨t, t', y, ha, hb, he⟩
    · refine .inl (Prod.ext (Subtype.ext ?_) hp.symm)
      have := congrArg Subtype.val hσ
      simp only [BandMap.bandIcc, cofoldBand] at this
      linarith
    · rcases (zigzagCofold_eq_iff _ _).1 (square_eq_iff.1 he) with h' | ⟨h₁, h₂⟩
      · simp only [Prod.mk.injEq, ← Subtype.ext_iff] at h'
        exact .inl (Prod.ext h'.1 (ha.trans (h'.2 ▸ hb.symm)))
      · exact .inr ⟨x, by rw [ha, show t = left from Subtype.ext h₁, colIn_zero],
          by rw [hb, show t' = left from Subtype.ext h₂, colIn_zero]⟩
    · have := injOn_zigzagFold mirror_mem_square mirror_mem_square (square_mirror_eq_iff.1 he)
      simp only [Prod.mk.injEq, sub_right_inj, ← Subtype.ext_iff] at this
      exact .inl (Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm)))
  · rintro (rfl | ⟨x, ha, hb⟩)
    · rfl
    · exact (collarLift_eq_iff a b).2 (.inr (.inl ⟨left, left, x, ha, hb,
        square_eq_iff.2 ((zigzagCofold_eq_iff _ _).2 (.inr ⟨rfl, rfl⟩))⟩))

/-- The fold and the lower cylinder meet exactly along the last quarter of the segments over the
incoming end, read as a side of the cylinder. -/
theorem tileFold_eq_tileBottom_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileFold S a = tileBottom S b ↔ ∃ v x,
      a = (upArm v, S.inCollar (halfLineMk 0, x)) ∧ b = (v, S.inCollar (halfLineMk 0, x)) := by
  constructor
  · intro h
    rcases (collarLift_eq_iff a b).1 h with ⟨-, -, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
      ⟨t, t', y, ha, hb, he⟩
    · have := congrArg Subtype.val hσ
      simp only [BandMap.bandIcc, foldBand, bottomBand] at this
      linarith [a.1.2.2, b.1.2.2]
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := zigzagFold_eq_bottom mem_square mem_square (square_eq_iff.1 he)
      refine ⟨b.1, x, Prod.ext (Subtype.ext ?_) ?_, Prod.ext rfl ?_⟩
      · simp only [upArm] at h₄ ⊢
        linarith
      · rw [ha, show t = left from Subtype.ext h₁, colIn_zero]
      · rw [hb, show t' = left from Subtype.ext h₂, colIn_zero]
    · exact absurd (square_mirror_eq_iff.1 he).symm
        (zigzagTop_ne mirror_mem_square mirror_mem_square).1
  · rintro ⟨v, x, rfl, rfl⟩
    refine (collarLift_eq_iff _ _).2 (.inr (.inl ⟨left, left, x, rfl, rfl, square_eq_iff.2 ?_⟩))
    show zigzagFold ((3 + (v : ℝ)) / 4, 0) = zigzagBottom ((v : ℝ), 0)
    rw [zigzagFold_seam ⟨by linarith [v.2.1], by linarith [v.2.2]⟩]
    ring_nf

/-- The fold and the cofold meet exactly along the end `σ = 1` of the one and the end `σ = 0` of
the other. -/
theorem tileFold_eq_tileCofold_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileFold S a = tileCofold S b ↔ ∃ p,
      tileFold S a = tileFold S (right, p) ∧ tileCofold S b = tileCofold S (left, p) := by
  have seam : ∀ p, tileFold S (right, p) = tileCofold S (left, p) := fun p => by
    rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · exact (collarLift_eq_iff _ _).2 (.inr (.inl ⟨t, t, x, rfl, rfl,
        square_eq_iff.2 (zigzagFold_right t.2)⟩))
    · refine (collarLift_eq_iff _ _).2 (.inr (.inr ⟨t, t, y, rfl, rfl,
        square_mirror_eq_iff.2 ?_⟩))
      show zigzagCofold (1 - 1, (t : ℝ)) = zigzagFold (1 - 0, (t : ℝ))
      rw [sub_self, sub_zero, zigzagFold_right t.2]
    · exact (collarLift_eq_iff _ _).2 (.inl ⟨hp, rfl,
        Subtype.ext (by simp [BandMap.bandIcc, foldBand, cofoldBand]; norm_num)⟩)
  refine ⟨fun h => ⟨a.2, ?_⟩, fun ⟨p, ha, hb⟩ => ha.trans ((seam p).trans hb.symm)⟩
  rw [tileFold_eq_iff, tileCofold_eq_iff]
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, foldBand, cofoldBand] at this
    exact ⟨.inl (Prod.ext (Subtype.ext (by show _ = (1 : ℝ); linarith [a.1.2.2, b.1.2.1])) rfl),
      .inl (Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith [a.1.2.2, b.1.2.1])) hp)⟩
  · obtain ⟨h₁, h₂, h₃⟩ := zigzagFold_eq_cofold mem_square mem_square (square_eq_iff.1 he)
    obtain rfl : t = t' := Subtype.ext h₂
    refine ⟨.inl (Prod.ext (Subtype.ext h₁) rfl), ?_⟩
    rcases h₃ with h₃ | h₃
    · exact .inl (Prod.ext (Subtype.ext h₃) (hb.trans ha.symm))
    · exact .inr ⟨x, by rw [hb, show t = left from Subtype.ext h₃, colIn_zero],
        by rw [ha, show t = left from Subtype.ext h₃, colIn_zero]⟩
  · obtain ⟨h₁, h₂, h₃⟩ := zigzagFold_eq_cofold mirror_mem_square mirror_mem_square
      (square_mirror_eq_iff.1 he).symm
    obtain rfl : t' = t := Subtype.ext h₂
    refine ⟨?_, .inl (Prod.ext (Subtype.ext (by show _ = (0 : ℝ); simp only at h₁; linarith))
      (hb.trans ha.symm))⟩
    rcases h₃ with h₃ | h₃
    · exact .inl (Prod.ext (Subtype.ext (by show _ = (1 : ℝ); simp only at h₃; linarith)) rfl)
    · exact .inr ⟨y, by rw [ha, show t' = left from Subtype.ext h₃, colOut_zero],
        by rw [ha, show t' = left from Subtype.ext h₃, colOut_zero]⟩

/-- The lower cylinder and the cofold meet exactly along the upper end of the one and the end
`σ = 1` of the other. -/
theorem tileBottom_eq_tileCofold_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileBottom S a = tileCofold S b ↔
      ∃ p, a = (right, p) ∧ tileCofold S b = tileCofold S (right, p) := by
  have seam : ∀ p, tileBottom S (right, p) = tileCofold S (right, p) := fun p => by
    rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · exact (collarLift_eq_iff _ _).2 (.inr (.inl ⟨t, t, x, rfl, rfl,
        square_eq_iff.2 (zigzagBottom_top t)⟩))
    · refine (collarLift_eq_iff _ _).2 (.inr (.inr ⟨t, t, y, rfl, rfl,
        square_mirror_eq_iff.2 ?_⟩))
      show zigzagTop (1 - 1, (t : ℝ)) = zigzagFold (1 - 1, (t : ℝ))
      rw [sub_self, zigzagFold_left]
    · exact (collarLift_eq_iff _ _).2 (.inl ⟨hp, rfl,
        Subtype.ext (by simp [BandMap.bandIcc, bottomBand, cofoldBand]; norm_num)⟩)
  refine ⟨fun h => ⟨a.2, ?_⟩, fun ⟨p, ha, hb⟩ => ha ▸ (seam p).trans hb.symm⟩
  rw [tileCofold_eq_iff]
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, bottomBand, cofoldBand] at this
    exact ⟨Prod.ext (Subtype.ext (by show _ = (1 : ℝ); linarith [a.1.2.2, b.1.2.2])) rfl,
      .inl (Prod.ext (Subtype.ext (by show _ = (1 : ℝ); linarith [a.1.2.2, b.1.2.2])) hp)⟩
  · obtain ⟨h₁, h₂, h₃⟩ := zigzagCofold_eq_bottom mem_square mem_square (square_eq_iff.1 he).symm
    obtain rfl : t' = t := Subtype.ext h₂
    refine ⟨Prod.ext (Subtype.ext h₁) rfl, ?_⟩
    rcases h₃ with h₃ | h₃
    · exact .inl (Prod.ext (Subtype.ext h₃) (hb.trans ha.symm))
    · exact .inr ⟨x, by rw [hb, show t' = left from Subtype.ext h₃, colIn_zero],
        by rw [ha, show t' = left from Subtype.ext h₃, colIn_zero]⟩
  · obtain ⟨h₁, h₂, h₃⟩ := zigzagFold_eq_top mirror_mem_square mirror_mem_square
      (square_mirror_eq_iff.1 he).symm
    obtain rfl : t' = t := Subtype.ext h₃
    simp only at h₁ h₂
    exact ⟨Prod.ext (Subtype.ext (by show _ = (1 : ℝ); linarith)) rfl,
      .inl (Prod.ext (Subtype.ext (by show _ = (1 : ℝ); linarith)) (hb.trans ha.symm))⟩

/-- The fold and the upper cylinder meet exactly along the end `σ = 0` of the one and the lower
end of the other. -/
theorem tileFold_eq_tileTop_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileFold S a = tileTop S b ↔
      ∃ p, tileFold S a = tileFold S (left, p) ∧ b = (left, p) := by
  have seam : ∀ p, tileFold S (left, p) = tileTop S (left, p) := fun p => by
    rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · exact (collarLift_eq_iff _ _).2 (.inr (.inl ⟨t, t, x, rfl, rfl,
        square_eq_iff.2 (zigzagFold_left t)⟩))
    · refine (collarLift_eq_iff _ _).2 (.inr (.inr ⟨t, t, y, rfl, rfl,
        square_mirror_eq_iff.2 ?_⟩))
      show zigzagCofold (1 - 0, (t : ℝ)) = zigzagBottom (1 - 0, (t : ℝ))
      rw [sub_zero, zigzagBottom_top]
    · exact (collarLift_eq_iff _ _).2 (.inl ⟨hp, rfl,
        Subtype.ext (by simp [BandMap.bandIcc, foldBand, topBand])⟩)
  refine ⟨fun h => ⟨b.2, ?_⟩, fun ⟨p, ha, hb⟩ => ha.trans (hb ▸ seam p)⟩
  rw [tileFold_eq_iff]
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, foldBand, topBand] at this
    exact ⟨.inl (Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith [a.1.2.1, b.1.2.1])) hp.symm),
      Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith [a.1.2.1, b.1.2.1])) rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ := zigzagFold_eq_top mem_square mem_square (square_eq_iff.1 he)
    obtain rfl : t = t' := Subtype.ext h₃
    exact ⟨.inl (Prod.ext (Subtype.ext h₁) (ha.trans hb.symm)), Prod.ext (Subtype.ext h₂) rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ := zigzagCofold_eq_bottom mirror_mem_square mirror_mem_square
      (square_mirror_eq_iff.1 he)
    obtain rfl : t = t' := Subtype.ext h₂
    simp only at h₁ h₃
    refine ⟨?_, Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith)) rfl⟩
    rcases h₃ with h₃ | h₃
    · exact .inl (Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith)) (ha.trans hb.symm))
    · exact .inr ⟨y, by rw [ha, show t = left from Subtype.ext h₃, colOut_zero],
        by rw [hb, show t = left from Subtype.ext h₃, colOut_zero]⟩

/-- The cofold and the upper cylinder meet exactly along the first quarter of the segments over
the outgoing end, read as a side of the cylinder. -/
theorem tileCofold_eq_tileTop_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileCofold S a = tileTop S b ↔ ∃ v y,
      a = (lowArm v, S.outCollar (halfLineMk 0, y)) ∧ b = (v, S.outCollar (halfLineMk 0, y)) := by
  constructor
  · intro h
    rcases (collarLift_eq_iff a b).1 h with ⟨-, -, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
      ⟨t, t', y, ha, hb, he⟩
    · have := congrArg Subtype.val hσ
      simp only [BandMap.bandIcc, cofoldBand, topBand] at this
      linarith [a.1.2.1, b.1.2.1]
    · exact absurd (square_eq_iff.1 he).symm (zigzagTop_ne mem_square mem_square).1
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := zigzagFold_eq_bottom mirror_mem_square mirror_mem_square
        (square_mirror_eq_iff.1 he)
      refine ⟨b.1, y, Prod.ext (Subtype.ext ?_) ?_, Prod.ext rfl ?_⟩
      · simp only [lowArm] at h₄ ⊢
        linarith
      · rw [ha, show t = left from Subtype.ext h₁, colOut_zero]
      · rw [hb, show t' = left from Subtype.ext h₂, colOut_zero]
  · rintro ⟨v, y, rfl, rfl⟩
    refine (collarLift_eq_iff _ _).2 (.inr (.inr ⟨left, left, y, rfl, rfl,
      square_mirror_eq_iff.2 ?_⟩))
    show zigzagFold (1 - (v : ℝ) / 4, 0) = zigzagBottom (1 - (v : ℝ), 0)
    rw [zigzagFold_seam ⟨by linarith [v.2.2], by linarith [v.2.1]⟩]
    ring_nf

/-- The two cylinders do not meet. -/
theorem tileBottom_ne_tileTop (a b : Icc (0 : ℝ) 1 × S.carrier) :
    tileBottom S a ≠ tileTop S b := fun h => by
  rcases (collarLift_eq_iff a b).1 h with ⟨-, -, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, bottomBand, topBand] at this
    linarith [a.1.2.2, b.1.2.1]
  · exact (zigzagTop_ne mem_square mem_square).2 (square_eq_iff.1 he).symm
  · exact (zigzagTop_ne mirror_mem_square mirror_mem_square).2 (square_mirror_eq_iff.1 he)

/-- The four tiles cover `[0, 1] × S`. -/
theorem tile_cover (c : Icc (0 : ℝ) 1 × S.carrier) :
    c ∈ range (tileBottom S) ∪ range (tileFold S) ∪ (range (tileCofold S) ∪ range (tileTop S)) := by
  obtain ⟨s, p⟩ := c
  have hband : p ∈ core S → (s, p) ∈ range (tileBottom S) ∪ range (tileFold S) ∪
      (range (tileCofold S) ∪ range (tileTop S)) := fun hp => by
    have hs₀ : (0 : ℝ) ≤ s := s.2.1
    have hs₁ : (s : ℝ) ≤ 1 := s.2.2
    rcases le_total (s : ℝ) (1 / 4) with h | h
    · refine .inl (.inl ⟨(⟨4 * s, by constructor <;> linarith⟩, p), ?_⟩)
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, bottomBand])) rfl)
    rcases le_total (s : ℝ) (1 / 2) with h' | h'
    · refine .inr (.inl ⟨(⟨2 - 4 * s, by constructor <;> linarith⟩, p), ?_⟩)
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, cofoldBand]; ring)) rfl)
    rcases le_total (s : ℝ) (3 / 4) with h'' | h''
    · refine .inl (.inr ⟨(⟨3 - 4 * s, by constructor <;> linarith⟩, p), ?_⟩)
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, foldBand]; ring)) rfl)
    · refine .inr (.inr ⟨(⟨4 * s - 3, by constructor <;> linarith⟩, p), ?_⟩)
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, topBand])) rfl)
  rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
  · have key : ∀ {b b' : BandMap} {h} {q : ℝ × ℝ}, q ∈ unitSquare →
        b.toFun q = ((s : ℝ), (t : ℝ)) →
        (s, colIn S (t, x)) ∈ range (collarLift S b b' h) := fun {b b' h q} hq he => by
      refine ⟨(⟨q.1, hq.1⟩, colIn S (⟨q.2, hq.2⟩, x)), ?_⟩
      have e : b.square (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩) = (s, t) :=
        Prod.ext (Subtype.ext (congrArg Prod.fst he :)) (Subtype.ext (congrArg Prod.snd he :))
      rw [collarLift_colIn, e]
    rcases zigzag_cover s.2 t.2 with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    · exact .inl (.inl (key hq he))
    · exact .inr (.inl (key hq he))
    · exact .inl (.inr (key hq he))
    · exact .inr (.inr (key hq he))
  · have key : ∀ {b b' : BandMap} {h} {q : ℝ × ℝ}, q ∈ unitSquare →
        b'.toFun q = (1 - (s : ℝ), (t : ℝ)) →
        (s, colOut S (t, y)) ∈ range (collarLift S b b'.mirror h) := fun {b b' h q} hq he => by
      refine ⟨(⟨1 - q.1, by linarith [hq.1.2], by linarith [hq.1.1]⟩,
        colOut S (⟨q.2, hq.2⟩, y)), ?_⟩
      have e : b'.mirror.square (⟨1 - q.1, by linarith [hq.1.2], by linarith [hq.1.1]⟩,
          ⟨q.2, hq.2⟩) = (s, t) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show 1 - (b'.toFun (1 - (1 - q.1), q.2)).1 = s
          rw [sub_sub_cancel, he, sub_sub_cancel]
        · show (b'.toFun (1 - (1 - q.1), q.2)).2 = t
          rw [sub_sub_cancel, he]
      rw [collarLift_colOut, e]
    have hs : 1 - (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    rcases zigzag_cover hs t.2 with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    · exact .inr (.inr (key hq he))
    · exact .inl (.inr (key hq he))
    · exact .inr (.inl (key hq he))
    · exact .inl (.inl (key hq he))
  · exact hband hp

end BordismPresentation.Fold
