import Canon.CobordismProgram.Wall.Proofs.Planar.SheetReading
import Canon.CobordismProgram.Wall.Proofs.Planar.WalkReading

/-!
# A height for each chain

Over the grid with the levels at the integers and each cut of the first time at the number of
crossings before it, the function `t₁ - h t₀`, for the height `h` of all crossings of a chain, is
the height of a sheet with a rising wall for a small radius of the intervals, and it reads as the
chain.

## Main definitions

* `CobordismProgram.Walls.Planar.chainHeight c`, `chainGrid c hε`: the height and the grid.

## Main results

* `CobordismProgram.Walls.Planar.exists_sheetHeight`: every chain is read from a height.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.DimensionOne.Lists
open CobordismProgram.Chains
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} (c : Chain q)

/-- The number of crossings of a chain up to a cut. -/
def cutTime (i : Fin ((q.unop 0).len + 1)) : ℕ :=
  (c.map (homOfLE (Fin.zero_le i))).1.length

/-- The crossings up to a later cut are those up to an earlier one and those between. -/
theorem cutTime_add {i j : Fin ((q.unop 0).len + 1)} (h : i ≤ j) :
    cutTime c j = (c.map (homOfLE h)).1.length + cutTime c i := by
  rw [cutTime, val_map_trans c (Fin.zero_le i) h, List.length_append]
  rfl

/-- Later cuts are at later times. -/
theorem monotone_cutTime : Monotone (cutTime c) := fun i j h ↦ by
  rw [cutTime_add c h]
  exact Nat.le_add_left _ _

/-- The crossings up to and beyond a cut make up all crossings of a chain. -/
theorem total_eq_append (i : Fin ((q.unop 0).len + 1)) :
    total c = (c.map (homOfLE (Fin.le_last i))).1 ++ (c.map (homOfLE (Fin.zero_le i))).1 :=
  val_map_trans c (Fin.zero_le i) (Fin.le_last i)

/-- The height of a chain. -/
def chainHeight : ℝ → ℝ := wallHeight (total c) (c.obj 0).slab

/-- The slab of a side is a slab. -/
theorem slab_le {k : ℕ} (a : Walks k) : a.slab ≤ k + 1 := by
  rcases a.isEnd_slab with e | e <;> omega

/-- The slab at a cut is the side of the chain there. -/
theorem heightSlab_cutTime (i : Fin ((q.unop 0).len + 1)) :
    heightSlab (total c) (c.obj 0).slab (cutTime c i) = (c.obj i).slab := by
  rw [total_eq_append c i]
  exact heightSlab_near (slab_le (c.obj (Fin.last _))) (c.map (homOfLE (Fin.le_last i))).2
    (c.map (homOfLE (Fin.zero_le i))).2 (by simp [cutTime])

/-- The slab read between two cuts gives the walk of the chain between them. -/
theorem readBetween_chain {i j : Fin ((q.unop 0).len + 1)} (h : i ≤ j) :
    readBetween (q.unop 1).len (heightSlab (total c) (c.obj 0).slab) (cutTime c i) (cutTime c j) =
      (c.map (homOfLE h)).1 := by
  rw [total_eq_append c j, val_map_trans c (Fin.zero_le i) h,
    show (cutTime c j : ℝ) = ((c.map (homOfLE h)).1.length : ℕ) + (cutTime c i : ℝ) by
      rw [cutTime_add c h, Nat.cast_add]]
  exact (readBetween_heightSlab (slab_le (c.obj (Fin.last _))) _
    (c.map (homOfLE (Fin.le_last j))).2 (c.map (homOfLE h)).2
    (c.map (homOfLE (Fin.zero_le i))).2).2

variable {ε : ℝ}

/-- The intervals of a given radius about given monotone centres. -/
def constIntervals {k : ℕ} (f : Fin (k + 1) → ℝ) (hf : Monotone f) (hε : 0 < ε) :
    IntervalFamily k 0 where
  lo j _ := f j - ε
  hi j _ := f j + ε
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi j _ := by linarith
  monotone_lo _ _ _ h := sub_le_sub_right (hf h) ε
  monotone_hi _ _ _ h := add_le_add_left (hf h) ε

/-- The cuts of a chain at the numbers of crossings, the levels at the integers. -/
def chainGrid (hε : 0 < ε) : IntervalGrid (fun i ↦ (q.unop i).len) 0 :=
  Fin.cons (α := fun i : Fin 2 ↦ IntervalFamily (q.unop i).len 0)
    (constIntervals (fun i ↦ (cutTime c i : ℝ))
      (fun _ _ h ↦ Nat.cast_le.2 (monotone_cutTime c h)) hε)
    (Fin.cons (α := fun i : Fin 1 ↦ IntervalFamily (q.unop i.succ).len 0)
      (constIntervals (fun j ↦ ((j : ℕ) : ℝ)) (fun _ _ h ↦ Nat.cast_le.2 h) hε) finZeroElim)

/-- The centres of the levels of the grid are the integers. -/
theorem mid_chainGrid_one (hε : 0 < ε) (j : Fin ((q.unop 1).len + 1))
    (s : TopologicalSimplex 0) : IntervalFamily.mid (chainGrid c hε 1) j s = (j : ℕ) := by
  change ((((j : ℕ) : ℝ) - ε) + (((j : ℕ) : ℝ) + ε)) / 2 = _
  ring

/-- The centres of the cuts of the grid are the numbers of crossings. -/
theorem mid_chainGrid_zero (hε : 0 < ε) (i : Fin ((q.unop 0).len + 1))
    (s : TopologicalSimplex 0) : IntervalFamily.mid (chainGrid c hε 0) i s = cutTime c i := by
  change (((cutTime c i : ℝ) - ε) + ((cutTime c i : ℝ) + ε)) / 2 = _
  ring

/-- The first coordinate of the sheet of a height. -/
def sheetFunction (h : ℝ → ℝ) (z : (Fin 2 → ℝ) × TopologicalSimplex 0) : ℝ :=
  z.1 1 - h (z.1 0)

/-- Its slopes: minus the derivative of the height, and one. -/
theorem timeSlope_sheetFunction {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (z : (Fin 2 → ℝ) × TopologicalSimplex 0) :
    timeSlope 0 (sheetFunction h) z = -deriv h (z.1 0) ∧
      timeSlope 1 (sheetFunction h) z = 1 := by
  let P : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hh' : HasDerivAt h (deriv h (z.1 0)) (z.1 0) :=
    (hh.differentiable (by simp) (z.1 0)).hasDerivAt
  have hd : HasFDerivAt (fun t : Fin 2 → ℝ ↦ sheetFunction h (t, z.2))
      (P 1 - deriv h (z.1 0) • P 0) z.1 :=
    (P 1).hasFDerivAt.sub
      (hh'.comp_hasFDerivAt (f := fun t : Fin 2 → ℝ ↦ t 0) z.1 (P 0).hasFDerivAt)
  have e : ∀ i, timeSlope i (sheetFunction h) z =
      fderiv ℝ (fun t : Fin 2 → ℝ ↦ sheetFunction h (t, z.2)) z.1 (Pi.single i 1) := fun _ ↦ rfl
  rw [e, e, hd.fderiv]
  constructor <;> simp [P]

/-- The values of that of a chain on the levels have the slab of the height. -/
theorem slabAt_levelValues (hε : 0 < ε) (s : TopologicalSimplex 0) :
    slabAt (levelValues (chainGrid c hε) (sheetFunction (chainHeight c))) s =
      heightSlab (total c) (c.obj 0).slab := by
  funext t
  refine congrArg positiveCount (funext fun j ↦ ?_)
  simp [levelValues, levelPoint, sheetFunction, chainHeight, mid_chainGrid_one]

/-- **Every chain is read from the height of a sheet with a rising wall.** -/
theorem exists_sheetHeight (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : Chain q) :
    ∃ (I : IntervalGrid (fun i ↦ (q.unop i).len) 0)
      (F : (Fin 2 → ℝ) × TopologicalSimplex 0 → ℝ) (h : IsSheetHeight I F),
      Bornology.IsBounded (F '' I.box) ∧ ∀ s, readHeight h s = c := by
  have hh : ContDiff ℝ ∞ (chainHeight c) := contDiff_wallHeight _ _
  have hwalk : Walk (c.obj (Fin.last _)).slab (total c) (c.obj 0).slab :=
    (c.map' 0 (q.unop 0).len).2
  obtain ⟨ε, ⟨hε, hε'⟩, hout⟩ := exists_radius hwalk (Finset.univ.image (cutTime c))
    fun n hn ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn
      exact ⟨_, _, _, total_eq_append c i, rfl, (c.map (homOfLE (Fin.le_last i))).2,
        (c.map (homOfLE (Fin.zero_le i))).2, (c.obj i).isEnd_slab⟩
  set I := chainGrid c hε
  set F := sheetFunction (chainHeight c)
  have hsmooth : ContDiff ℝ ∞ fun t : Fin 2 → ℝ ↦ t 1 - chainHeight c (t 0) :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).sub (hh.comp (contDiff_apply ℝ ℝ (0 : Fin 2)))
  have hzero : ∀ z, F z = 0 → z.1 1 = chainHeight c (z.1 0) := fun z hz ↦ by
    simpa [F, sheetFunction, sub_eq_zero] using hz
  have h : IsSheetHeight I F :=
    { smooth := IsSmoothAlongFibres.of_contDiff hsmooth
      rises := fun z _ _ ↦ by
        rw [(timeSlope_sheetFunction hh z).2]
        exact one_pos
      cut₀ := fun z hz i hi h0 ↦ by
        change z.1 0 ∈ Icc ((cutTime c i : ℝ) - ε) ((cutTime c i : ℝ) + ε) at hi
        have h1 : z.1 1 ∈ Ioo (((0 : Fin ((q.unop 1).len + 1)) : ℕ) - ε)
            (((Fin.last (q.unop 1).len : ℕ) : ℝ) + ε) := hz 1
        rw [hzero z h0] at h1
        refine hout _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (z.1 0)
          (abs_sub_le_iff.2 ⟨by linarith [hi.2], by linarith [hi.1]⟩) ⟨?_, ?_⟩
        · simpa [chainHeight] using h1.1.le
        · simpa [chainHeight] using h1.2.le
      cut₁ := fun z _ j hj h0 ↦ by
        change z.1 1 ∈ Icc (((j : ℕ) : ℝ) - ε) (((j : ℕ) : ℝ) + ε) at hj
        rw [hzero z h0] at hj
        rw [(timeSlope_sheetFunction hh z).1, neg_ne_zero]
        unfold chainHeight at hj
        exact deriv_wallHeight_ne_zero hwalk (c.obj 0).isEnd_slab j
          (abs_sub_le_iff.2 ⟨by linarith [hj.2], by linarith [hj.1]⟩) }
  refine ⟨I, F, h, ?_, fun s ↦ ?_⟩
  · set v : TopologicalSimplex 0 := stdSimplex.vertex 0
    refine ((isCompact_Icc (a := fun i ↦ (I i).lo 0 v) (b := fun i ↦ (I i).hi (Fin.last _) v)
      ).image (show Continuous fun t ↦ F (t, v) from hsmooth.continuous)).isBounded.subset ?_
    rintro _ ⟨⟨t, s⟩, hz, rfl⟩
    obtain rfl : s = v := Subtype.ext (funext fun i ↦ by
      obtain rfl : i = 0 := Fin.ext (by omega)
      simpa using s.2.2.trans v.2.2.symm)
    exact ⟨t, ⟨fun i ↦ (hz i).1.le, fun i ↦ (hz i).2.le⟩, rfl⟩
  · have hobj : ∀ i, sideAt I F i s = c.obj i := fun i ↦ Walks.slab_injective <| by
      rw [← h.slabAt_centre i s, slabAt_levelValues, mid_chainGrid_zero, heightSlab_cutTime]
    refine Chains.Chain.ext_of_val (congrArg Walks.top (hobj 0)) fun i ↦ ?_
    rw [IsSheetHeight.val_map_readHeight, slabAt_levelValues, mid_chainGrid_zero,
      mid_chainGrid_zero, readBetween_chain c (Fin.zero_le i)]

end CobordismProgram.Walls.Planar
