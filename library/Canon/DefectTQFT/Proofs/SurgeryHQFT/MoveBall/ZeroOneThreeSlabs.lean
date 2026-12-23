/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ChainsTurned
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnBranches
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThree

/-!
# The turns and coupons over the three cells of `{0, 1}`

The eleven rows over the three cells form a chain.  Of the ten slabs between them four have a
turn, three a coupon and three are left to crossings; the words of the rows are read off the
table, and the slabs with a turn or a coupon have the values of these events.

## Main definitions

* `DefectTQFT.MoveBall.zeroOneThreeLevels`: the inner levels in the column.
* `DefectTQFT.MoveBall.zeroOneTurnSlab`, `DefectTQFT.MoveBall.zeroOneCouponSlab`: in which slab a
  turn and a coupon are.

## Main results

* `DefectTQFT.MoveBall.word_zeroOneThree`: the words of the rows.
* `DefectTQFT.MoveBall.isRowChain_zeroOneThree`: the chain of the rows.
* `DefectTQFT.MoveBall.hasSlabValue_zeroOneThree1` and its fellows: the slabs of turns and coupons.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (couponSlab cupSlab capSlab)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (legAt missed_legAt)

theorem strictMono_zeroOneThreeHeight : StrictMono zeroOneThreeHeight :=
  Fin.strictMono_iff_lt_succ.2 fun n => by
    fin_cases n <;> simp [zeroOneThreeHeight] <;> norm_num

/-- **The inner levels of the side of three cells**, in the column. -/
def zeroOneThreeLevels : Finset ℝ :=
  Finset.univ.image fun n : Fin 9 => columnLevel (zeroOneThreeHeight n.succ.castSucc)

theorem zeroOneThreeLevels_subset : ↑zeroOneThreeLevels ⊆ Ioo (0 : ℝ) 1 := by
  intro w hw
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
  have h₀ := strictMono_zeroOneThreeHeight
    (show (0 : Fin 11) < n.succ.castSucc by simp [Fin.lt_def])
  have h₁ := strictMono_zeroOneThreeHeight
    (show n.succ.castSucc < Fin.last 10 by simp [Fin.lt_def]; omega)
  exact ⟨PatternPlan.columnLevel_floor.symm.trans_lt (PatternPlan.strictMono_columnLevel h₀),
    (PatternPlan.strictMono_columnLevel h₁).trans_eq PatternPlan.columnLevel_roof⟩

/-- The slab of a turn. -/
def zeroOneTurnSlab : Fin 5 → Fin 4 → Fin 10 :=
  ![fun _ => 0, fun _ => 0, fun _ => 0, ![3, 0, 0, 0], ![6, 0, 0, 9]]

/-- The slab of a coupon. -/
def zeroOneCouponSlab : Fin 5 → Fin 10 :=
  ![0, 0, 5, 1, 8]

theorem two_mem_three : (2 : Fin 5) ∈ sideSet ({0, 1} : Finset (Fin 5)) true := by
  decide

theorem three_mem_three : (3 : Fin 5) ∈ sideSet ({0, 1} : Finset (Fin 5)) true := by
  decide

theorem four_mem_three : (4 : Fin 5) ∈ sideSet ({0, 1} : Finset (Fin 5)) true := by
  decide

/-- What is within one slab is outside another. -/
theorem out_of_zeroOneSlab {a b : Fin 10} (hne : a ≠ b) {x y : ℝ}
    (hxy : zeroOneThreeHeight a.castSucc < x ∧ y < zeroOneThreeHeight a.succ) :
    y < zeroOneThreeHeight b.castSucc ∨ zeroOneThreeHeight b.succ < x := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hxy.2.trans_le (strictMono_zeroOneThreeHeight.monotone
      (Fin.succ_le_castSucc_iff.2 h)))
  · exact Or.inr ((strictMono_zeroOneThreeHeight.monotone
      (Fin.succ_le_castSucc_iff.2 h)).trans_lt hxy.1)

/-- A coupon in its slab. -/
theorem coupon_mem_zeroOneSlab {k : Fin 5} (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true) :
    zeroOneThreeHeight (zeroOneCouponSlab k).castSucc < zeroOneMiddle k - zeroOneRate k ∧
      zeroOneMiddle k + zeroOneRate k < zeroOneThreeHeight (zeroOneCouponSlab k).succ := by
  fin_cases k <;> first
    | exact absurd hk (by decide)
    | (simp [zeroOneCouponSlab, zeroOneThreeHeight, zeroOneMiddle, zeroOneRate]; norm_num)

theorem abs_rate_div_zeroOnePlan (k : Fin 5) :
    |zeroOnePlan.couponRate (zeroOnePlan.places.symm k)| / 1000 = zeroOneRate k :=
  keyRate_zeroOnePlan (k, 0, true)

/-- A turn in its slab. -/
theorem turn_mem_zeroOneSlab {k : Fin 5} (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true)
    {j : Fin 4} (hn : zeroOnePlan.IsTurned k j) :
    zeroOnePlan.legZ k j (zeroOnePlan.turnTime k j) ∈
      Ioo (zeroOneThreeHeight (zeroOneTurnSlab k j).castSucc)
        (zeroOneThreeHeight (zeroOneTurnSlab k j).succ) := by
  have q₀ := le_peak_zeroOnePlan k j hn
  have q₁ := PatternPlan.loopHeight_turnTime_le isCoreTilt_zeroOnePlan isSteep_zeroOnePlan hn
  rw [PatternPlan.loopHeight, slotSign_zeroOnePlan, middleLevel_zeroOnePlan] at q₀ q₁
  rw [isTurned_zeroOnePlan] at hn
  fin_cases k <;> fin_cases j <;> first
    | exact absurd hk (by decide)
    | exact absurd hn (by decide)
    | (simp [zeroOneTurnSlab, zeroOneThreeHeight, zeroOneMiddle, zeroOneUp, zeroOnePeak,
          outward] at q₀ q₁ ⊢
       constructor <;> linarith)

/-- A slab without turn keeps them out. -/
theorem turn_notMem_zeroOneSlab (n : Fin 10)
    (hn : ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) true, ∀ j, zeroOneTurned k j = true →
      zeroOneTurnSlab k j ≠ n)
    (c : Fin ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true
      true).card × Fin 4)
    (hc : zeroOnePlan.IsTurned (missed {0, 1} true c.1) c.2) :
    zeroOnePlan.legZ (missed {0, 1} true c.1) c.2
        (zeroOnePlan.turnTime (missed {0, 1} true c.1) c.2) ∉
      Icc (zeroOneThreeHeight n.castSucc) (zeroOneThreeHeight n.succ) := by
  rintro ⟨h₀, h₁⟩
  rcases out_of_zeroOneSlab (hn _ (missed_mem {0, 1} true c.1) _
      ((isTurned_zeroOnePlan _ _).1 hc))
    (turn_mem_zeroOneSlab (missed_mem {0, 1} true c.1) hc) with h' | h' <;> linarith

/-- The slab of a turn has no other. -/
theorem turn_notMem_zeroOne_other {k : Fin 5}
    (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true) {j : Fin 4}
    (hj : zeroOneTurned k j = true)
    (c : Fin ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true
      true).card × Fin 4)
    (hne : c ≠ legAt zeroOne_places_mem true hk j)
    (hc : zeroOnePlan.IsTurned (missed {0, 1} true c.1) c.2) :
    zeroOnePlan.legZ (missed {0, 1} true c.1) c.2
        (zeroOnePlan.turnTime (missed {0, 1} true c.1) c.2) ∉
      Icc (zeroOneThreeHeight (zeroOneTurnSlab k j).castSucc)
        (zeroOneThreeHeight (zeroOneTurnSlab k j).succ) := by
  have key : ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) true, ∀ j, zeroOneTurned k j = true →
      ∀ k' ∈ sideSet ({0, 1} : Finset (Fin 5)) true, ∀ j', zeroOneTurned k' j' = true →
        zeroOneTurnSlab k j = zeroOneTurnSlab k' j' → k = k' ∧ j = j' := by decide
  have hslab : zeroOneTurnSlab (missed {0, 1} true c.1) c.2 ≠ zeroOneTurnSlab k j := fun e => by
    obtain ⟨e₁, e₂⟩ := key _ (missed_mem {0, 1} true c.1) _ ((isTurned_zeroOnePlan _ _).1 hc) k hk
      j hj e
    exact hne (Prod.ext ((missed {0, 1} true).injective
      (e₁.trans (missed_legAt zeroOne_places_mem true hk j).symm)) e₂)
  rintro ⟨h₀, h₁⟩
  rcases out_of_zeroOneSlab hslab
    (turn_mem_zeroOneSlab (missed_mem {0, 1} true c.1) hc) with h' | h' <;> linarith

/-- A slab without coupon keeps their bands out. -/
theorem bands_notMem_zeroOneSlab (n : Fin 10)
    (hn : ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) true, zeroOneCouponSlab k ≠ n)
    (t : Fin ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true
      true).card) :
    middleLevel (zeroOnePlan.places.symm (missed {0, 1} true t)) +
        |zeroOnePlan.couponRate (zeroOnePlan.places.symm (missed {0, 1} true t))| / 1000 <
          zeroOneThreeHeight n.castSucc ∨
      zeroOneThreeHeight n.succ < middleLevel (zeroOnePlan.places.symm (missed {0, 1} true t)) -
        |zeroOnePlan.couponRate (zeroOnePlan.places.symm (missed {0, 1} true t))| / 1000 := by
  rw [middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
  exact out_of_zeroOneSlab (hn _ (missed_mem {0, 1} true t))
    (coupon_mem_zeroOneSlab (missed_mem {0, 1} true t))

/-- The slab of a coupon has no other. -/
theorem coupon_notMem_zeroOne_other {k : Fin 5}
    (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true)
    (t : Fin ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).card)
    (hne : t ≠ (legAt zeroOne_places_mem true hk 0).1) :
    middleLevel (zeroOnePlan.places.symm (missed {0, 1} true t)) +
        |zeroOnePlan.couponRate (zeroOnePlan.places.symm (missed {0, 1} true t))| / 1000 <
          zeroOneThreeHeight (zeroOneCouponSlab k).castSucc ∨
      zeroOneThreeHeight (zeroOneCouponSlab k).succ <
        middleLevel (zeroOnePlan.places.symm (missed {0, 1} true t)) -
          |zeroOnePlan.couponRate (zeroOnePlan.places.symm (missed {0, 1} true t))| / 1000 := by
  have key : ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) true,
      ∀ k' ∈ sideSet ({0, 1} : Finset (Fin 5)) true,
        zeroOneCouponSlab k = zeroOneCouponSlab k' → k = k' := by decide
  rw [middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
  exact out_of_zeroOneSlab (fun e => hne ((missed {0, 1} true).injective
    ((key _ (missed_mem {0, 1} true t) k hk e).trans
      (missed_legAt zeroOne_places_mem true hk 0).symm)))
    (coupon_mem_zeroOneSlab (missed_mem {0, 1} true t))

/-- The faces on the two sides of a coupon. -/
theorem port_zeroOneThree {k : Fin 5} (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true)
    (top : Bool) (x : Fin 2) :
    ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).port
        (legAt zeroOne_places_mem true hk 0).1 top x =
      if cellSign true true k == top then ![1, 3] x else ![2, 0] x := by
  show _ = if cellSign true true k == top then _ else _
  conv_rhs => rw [← missed_legAt zeroOne_places_mem true hk 0]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).DualData C}
  {A B : Boundary C}
  (h : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots true) d A B)

/-- **The eleven rows.** -/
abbrev zeroOneThreeRows (r : Fin 11) : h.drawing.Row :=
  (isRowOf_zeroOneThree h r).row

theorem height_zeroOneThreeRows (r : Fin 11) :
    (zeroOneThreeRows h r).height = columnLevel (zeroOneThreeHeight r) :=
  rfl

/-- **The chain of the rows.** -/
theorem isRowChain_zeroOneThree :
    h.drawing.IsRowChain ↑zeroOneThreeLevels (zeroOneThreeRows h) where
  bottom := (height_zeroOneThreeRows h 0).trans PatternPlan.columnLevel_floor
  top := (height_zeroOneThreeRows h (Fin.last 10)).trans PatternPlan.columnLevel_roof
  levels n h₀ h₁ := by
    rw [height_zeroOneThreeRows]
    obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 h₁
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 (fun e : m = 0 => h₀ (by rw [e]; rfl))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  strictMono := fun a b hab => by
    simp only [height_zeroOneThreeRows]
    exact PatternPlan.strictMono_columnLevel (strictMono_zeroOneThreeHeight hab)
  subset := zeroOneThreeLevels_subset

/-- **The words of the rows**, in colours given by cell and face. -/
theorem word_zeroOneThree {col : Fin 5 → Fin 4 → C}
    (hcol : ∀ c, d.obj c = col (missed {0, 1} true c.1) c.2) (r : Fin 11) :
    (zeroOneThreeRows h r).word =
      (zeroOneThreeRow r).map fun x => (col x.1 x.2.1, x.2.2) := by
  refine (PatternPlan.row_word_keys zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan _
    h (isRowOf_zeroOneThree h r) hcol).trans ?_
  refine List.ext_getElem (by simp) fun a ha ha' => ?_
  simp [List.get_eq_getElem]

/-! ### The slabs -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A' B' E F G Q S T Z : C} {W : Finset (ℝ × ℝ)}

/-- **The slab of the turn down of `Z`.** -/
theorem hasSlabValue_zeroOneThree1
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 0) ∨
      columnLevel (zeroOneThreeHeight 1) < w.1)
    (e₀ : (zeroOneThreeRows h 0).word = [(E, true), (T, false), (S, true)])
    (e₁ : (zeroOneThreeRows h 1).word =
      [(E, true), (Z, true), (Z, false), (T, false), (S, true)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 0)
      (zeroOneThreeRows h 1) ((castIso signedObj e₀).hom ≫
        cupSlab θ [(E, true)] Z true [(T, false), (S, true)] ≫ (castIso signedObj e₁).inv) := by
  refine PatternPlan.hasSlabValue_cup_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (0 : Fin 11) < 1 by decide))
    (isRowOf_zeroOneThree h 0) (isRowOf_zeroOneThree h 1) hW
    (bands_notMem_zeroOneSlab 0 (by decide))
    (c := legAt zeroOne_places_mem true three_mem_three 3)
    (Lc := [(E, true)]) (Rc := [(T, false), (S, true)]) ?_ ?_
    (turn_notMem_zeroOne_other three_mem_three (j := 3) rfl) Z true e₀ e₁ fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 3 3).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab three_mem_three ((isTurned_zeroOnePlan 3 3).2 rfl)
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

/-- **The slab of the coupon of the cell `3`.** -/
theorem hasSlabValue_zeroOneThree2
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 1) ∨
      columnLevel (zeroOneThreeHeight 2) < w.1)
    (t : E ⊗ Z ⟶ G ⊗ T)
    (ht : Arrow.mk t = Arrow.mk (d.coupon (legAt zeroOne_places_mem true three_mem_three 0).1))
    (h₁ : d.obj (legAt zeroOne_places_mem true three_mem_three 1) = E)
    (h₃ : d.obj (legAt zeroOne_places_mem true three_mem_three 3) = Z)
    (h₂ : d.obj (legAt zeroOne_places_mem true three_mem_three 2) = G)
    (h₀ : d.obj (legAt zeroOne_places_mem true three_mem_three 0) = T)
    (e₁ : (zeroOneThreeRows h 1).word =
      [(E, true), (Z, true), (Z, false), (T, false), (S, true)])
    (e₂ : (zeroOneThreeRows h 2).word =
      [(G, true), (T, true), (Z, false), (T, false), (S, true)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 1)
      (zeroOneThreeRows h 2) ((castIso signedObj e₁).hom ≫
        couponSlab [] [(E, true), (Z, true)] [(G, true), (T, true)]
          [(Z, false), (T, false), (S, true)] t ≫ (castIso signedObj e₂).inv) := by
  refine PatternPlan.hasSlabValue_coupon_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (1 : Fin 11) < 2 by decide))
    (isRowOf_zeroOneThree h 1) (isRowOf_zeroOneThree h 2) hW
    (legAt zeroOne_places_mem true three_mem_three 0).1
    (Lc := []) (Rc := [(Z, false), (T, false), (S, true)]) ?_ ?_
    (coupon_notMem_zeroOne_other three_mem_three) (turn_notMem_zeroOneSlab 1 (by decide)) t ht
    (by rw [port_zeroOneThree]; exact h₁) (by rw [port_zeroOneThree]; exact h₃)
    (by rw [port_zeroOneThree]; exact h₂) (by rw [port_zeroOneThree]; exact h₀)
    e₁ e₂ fun a ha => ?_
  iterate 2
    rw [missed_legAt, middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    first
      | exact (coupon_mem_zeroOneSlab three_mem_three).1
      | exact (coupon_mem_zeroOneSlab three_mem_three).2
  rcases ha with ha | ha
  · obtain rfl : a = ⟨0, by decide⟩ := Fin.ext ha
    exact ⟨0, by rw [port_zeroOneThree]; rfl⟩
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    exact ⟨1, by rw [port_zeroOneThree]; rfl⟩

/-- **The slab of the turn up of `T`.** -/
theorem hasSlabValue_zeroOneThree4
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 3) ∨
      columnLevel (zeroOneThreeHeight 4) < w.1)
    (e₃ : (zeroOneThreeRows h 3).word =
      [(G, true), (T, true), (T, false), (Z, false), (S, true)])
    (e₄ : (zeroOneThreeRows h 4).word = [(G, true), (Z, false), (S, true)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 3)
      (zeroOneThreeRows h 4) ((castIso signedObj e₃).hom ≫
        capSlab θ [(G, true)] T false [(Z, false), (S, true)] ≫
          (castIso signedObj e₄).inv) := by
  refine PatternPlan.hasSlabValue_cap_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (3 : Fin 11) < 4 by decide))
    (isRowOf_zeroOneThree h 3) (isRowOf_zeroOneThree h 4) hW
    (bands_notMem_zeroOneSlab 3 (by decide))
    (c := legAt zeroOne_places_mem true three_mem_three 0)
    (Lc := [(G, true)]) (Rc := [(Z, false), (S, true)]) ?_ ?_
    (turn_notMem_zeroOne_other three_mem_three (j := 0) rfl) T false e₃ e₄ fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 3 0).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab three_mem_three ((isTurned_zeroOnePlan 3 0).2 rfl)
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

/-- **The slab of the coupon of the cell `2`.** -/
theorem hasSlabValue_zeroOneThree6
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 5) ∨
      columnLevel (zeroOneThreeHeight 6) < w.1)
    (t : G ⊗ S ⟶ A' ⊗ F)
    (ht : Arrow.mk t = Arrow.mk (d.coupon (legAt zeroOne_places_mem true two_mem_three 0).1))
    (h₂ : d.obj (legAt zeroOne_places_mem true two_mem_three 2) = G)
    (h₀ : d.obj (legAt zeroOne_places_mem true two_mem_three 0) = S)
    (h₁ : d.obj (legAt zeroOne_places_mem true two_mem_three 1) = A')
    (h₃ : d.obj (legAt zeroOne_places_mem true two_mem_three 3) = F)
    (e₅ : (zeroOneThreeRows h 5).word = [(G, true), (S, true), (Z, false)])
    (e₆ : (zeroOneThreeRows h 6).word = [(A', true), (F, true), (Z, false)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 5)
      (zeroOneThreeRows h 6) ((castIso signedObj e₅).hom ≫
        couponSlab [] [(G, true), (S, true)] [(A', true), (F, true)] [(Z, false)] t ≫
          (castIso signedObj e₆).inv) := by
  refine PatternPlan.hasSlabValue_coupon_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (5 : Fin 11) < 6 by decide))
    (isRowOf_zeroOneThree h 5) (isRowOf_zeroOneThree h 6) hW
    (legAt zeroOne_places_mem true two_mem_three 0).1
    (Lc := []) (Rc := [(Z, false)]) ?_ ?_
    (coupon_notMem_zeroOne_other two_mem_three) (turn_notMem_zeroOneSlab 5 (by decide)) t ht
    (by rw [port_zeroOneThree]; exact h₂) (by rw [port_zeroOneThree]; exact h₀)
    (by rw [port_zeroOneThree]; exact h₁) (by rw [port_zeroOneThree]; exact h₃)
    e₅ e₆ fun a ha => ?_
  iterate 2
    rw [missed_legAt, middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    first
      | exact (coupon_mem_zeroOneSlab two_mem_three).1
      | exact (coupon_mem_zeroOneSlab two_mem_three).2
  rcases ha with ha | ha
  · obtain rfl : a = ⟨0, by decide⟩ := Fin.ext ha
    exact ⟨0, by rw [port_zeroOneThree]; rfl⟩
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    exact ⟨1, by rw [port_zeroOneThree]; rfl⟩

/-- **The slab of the turn down of `Q`.** -/
theorem hasSlabValue_zeroOneThree7
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 6) ∨
      columnLevel (zeroOneThreeHeight 7) < w.1)
    (e₆ : (zeroOneThreeRows h 6).word = [(A', true), (F, true), (Z, false)])
    (e₇ : (zeroOneThreeRows h 7).word =
      [(A', true), (F, true), (Z, false), (Q, true), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 6)
      (zeroOneThreeRows h 7) ((castIso signedObj e₆).hom ≫
        cupSlab θ [(A', true), (F, true), (Z, false)] Q true [] ≫
          (castIso signedObj e₇).inv) := by
  refine PatternPlan.hasSlabValue_cup_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (6 : Fin 11) < 7 by decide))
    (isRowOf_zeroOneThree h 6) (isRowOf_zeroOneThree h 7) hW
    (bands_notMem_zeroOneSlab 6 (by decide))
    (c := legAt zeroOne_places_mem true four_mem_three 0)
    (Lc := [(A', true), (F, true), (Z, false)]) (Rc := []) ?_ ?_
    (turn_notMem_zeroOne_other four_mem_three (j := 0) rfl) Q true e₆ e₇ fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 4 0).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab four_mem_three ((isTurned_zeroOnePlan 4 0).2 rfl)
  · obtain rfl : a = ⟨3, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨4, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

/-- **The slab of the coupon of the cell `4`.** -/
theorem hasSlabValue_zeroOneThree9
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 8) ∨
      columnLevel (zeroOneThreeHeight 9) < w.1)
    (t : F ⊗ Q ⟶ B' ⊗ Z)
    (ht : Arrow.mk t = Arrow.mk (d.coupon (legAt zeroOne_places_mem true four_mem_three 0).1))
    (h₂ : d.obj (legAt zeroOne_places_mem true four_mem_three 2) = F)
    (h₀ : d.obj (legAt zeroOne_places_mem true four_mem_three 0) = Q)
    (h₁ : d.obj (legAt zeroOne_places_mem true four_mem_three 1) = B')
    (h₃ : d.obj (legAt zeroOne_places_mem true four_mem_three 3) = Z)
    (e₈ : (zeroOneThreeRows h 8).word =
      [(A', true), (F, true), (Q, true), (Z, false), (Q, false)])
    (e₉ : (zeroOneThreeRows h 9).word =
      [(A', true), (B', true), (Z, true), (Z, false), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 8)
      (zeroOneThreeRows h 9) ((castIso signedObj e₈).hom ≫
        couponSlab [(A', true)] [(F, true), (Q, true)] [(B', true), (Z, true)]
          [(Z, false), (Q, false)] t ≫ (castIso signedObj e₉).inv) := by
  refine PatternPlan.hasSlabValue_coupon_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (8 : Fin 11) < 9 by decide))
    (isRowOf_zeroOneThree h 8) (isRowOf_zeroOneThree h 9) hW
    (legAt zeroOne_places_mem true four_mem_three 0).1
    (Lc := [(A', true)]) (Rc := [(Z, false), (Q, false)]) ?_ ?_
    (coupon_notMem_zeroOne_other four_mem_three) (turn_notMem_zeroOneSlab 8 (by decide)) t ht
    (by rw [port_zeroOneThree]; exact h₂) (by rw [port_zeroOneThree]; exact h₀)
    (by rw [port_zeroOneThree]; exact h₁) (by rw [port_zeroOneThree]; exact h₃)
    e₈ e₉ fun a ha => ?_
  iterate 2
    rw [missed_legAt, middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    first
      | exact (coupon_mem_zeroOneSlab four_mem_three).1
      | exact (coupon_mem_zeroOneSlab four_mem_three).2
  rcases ha with ha | ha
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    exact ⟨0, by rw [port_zeroOneThree]; rfl⟩
  · obtain rfl : a = ⟨2, by decide⟩ := Fin.ext ha
    exact ⟨1, by rw [port_zeroOneThree]; rfl⟩

/-- **The slab of the turn up of `Z`.** -/
theorem hasSlabValue_zeroOneThree10
    (hW : ∀ w ∈ W, w.2 < columnLevel (zeroOneThreeHeight 9) ∨
      columnLevel (zeroOneThreeHeight 10) < w.1)
    (e₉ : (zeroOneThreeRows h 9).word =
      [(A', true), (B', true), (Z, true), (Z, false), (Q, false)])
    (e₁₀ : (zeroOneThreeRows h 10).word = [(A', true), (B', true), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing W ↑zeroOneThreeLevels (zeroOneThreeRows h 9)
      (zeroOneThreeRows h 10) ((castIso signedObj e₉).hom ≫
        capSlab θ [(A', true), (B', true)] Z false [(Q, false)] ≫
          (castIso signedObj e₁₀).inv) := by
  refine PatternPlan.hasSlabValue_cap_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (9 : Fin 11) < 10 by decide))
    (isRowOf_zeroOneThree h 9) (isRowOf_zeroOneThree h 10) hW
    (bands_notMem_zeroOneSlab 9 (by decide))
    (c := legAt zeroOne_places_mem true four_mem_three 3)
    (Lc := [(A', true), (B', true)]) (Rc := [(Q, false)]) ?_ ?_
    (turn_notMem_zeroOne_other four_mem_three (j := 3) rfl) Z false e₉ e₁₀ fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 4 3).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab four_mem_three ((isTurned_zeroOnePlan 4 3).2 rfl)
  · obtain rfl : a = ⟨2, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨3, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

end DefectTQFT.MoveBall

end
