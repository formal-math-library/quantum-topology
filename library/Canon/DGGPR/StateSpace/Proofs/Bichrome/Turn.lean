import Canon.DGGPR.StateSpace.Proofs.Bichrome.Boxes
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Word
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Shade

/-!
# The turn of a pair of ends

In the turn of a pair of ends of a red cycle, an arc and a coupon join the new ends to the old ones.

## Main results

* `DGGPR.hangs_turn`: each point of the cycle can be joined to an end of the old pair.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonDiagramB (places ends rowIso obj point)

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : C}
  {A : Set (Arrow C)} {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)} {y s y' s' : ℝ}

/-! ### Paths in the plane of a word -/

theorem joinedIn_comp_left {f : RibbonDiagramB C X Y} (g : RibbonDiagramB C Y Z)
    (h : JoinedIn (shade V A f.figure) (1 / 2, y, s) (1 / 2, y', s')) :
    JoinedIn (shade V A (f.comp g).figure) (1 / 2, y, s / 2) (1 / 2, y', s' / 2) := by
  rw [shade_comp]
  have := (h.map (continuous_squeeze false)).mono
    (subset_union_left (t := squeeze true '' shade V A g.figure))
  simpa [squeeze, level] using this

theorem joinedIn_comp_right (f : RibbonDiagramB C X Y) {g : RibbonDiagramB C Y Z}
    (h : JoinedIn (shade V A g.figure) (1 / 2, y, s) (1 / 2, y', s')) :
    JoinedIn (shade V A (f.comp g).figure) (1 / 2, y, (1 + s) / 2) (1 / 2, y', (1 + s') / 2) := by
  rw [shade_comp]
  have := (h.map (continuous_squeeze true)).mono
    (subset_union_right (s := squeeze false '' shade V A f.figure))
  simpa [squeeze, level] using this

theorem joinedIn_tensor_left {f : RibbonDiagramB C X Y} (g : RibbonDiagramB C X' Y')
    (h : JoinedIn (shade V A f.figure) (1 / 2, y, s) (1 / 2, y', s')) :
    JoinedIn (shade V A (f.tensor g).figure) (1 / 2, y / 2, s) (1 / 2, y' / 2, s') := by
  rw [shade_tensor, tube_lHalf_eq_boxPlace]
  have := (h.map (contDiff_boxPlace 0 (1 / 2) 0 1).continuous).mono
    (subset_union_left (t := (Block.tube fun _ => Block.rHalf) '' shade V A g.figure))
  simpa [boxPlace, div_eq_inv_mul] using this

theorem joinedIn_tensor_right (f : RibbonDiagramB C X Y) {g : RibbonDiagramB C X' Y'}
    (h : JoinedIn (shade V A g.figure) (1 / 2, y, s) (1 / 2, y', s')) :
    JoinedIn (shade V A (f.tensor g).figure) (1 / 2, (1 + y) / 2, s) (1 / 2, (1 + y') / 2, s') := by
  rw [shade_tensor, tube_rHalf_eq_boxPlace]
  have := (h.map (contDiff_boxPlace (1 / 2) (1 / 2) 0 1).continuous).mono
    (subset_union_right (s := (Block.tube fun _ => Block.lHalf) '' shade V A f.figure))
  simpa [boxPlace, div_eq_inv_mul, mul_add] using this

theorem joinedIn_struct (r : X ⟶ Y) {m m' : Block} {a : C × Bool}
    (h : ((m, m'), a) ∈ ((places X).zip (places Y)).zip (ends X)) (ha : a.1 = V)
    (hy : (m.app (1 / 2, 1 / 2)).2 = y) (hy' : (m'.app (1 / 2, 1 / 2)).2 = y') :
    JoinedIn (shade V A (RibbonDiagramB.struct r : RibbonDiagramB C X Y).figure)
      (1 / 2, y, 0) (1 / 2, y', 1) := by
  subst hy hy' ha
  have h0 : Block.tube (Block.slide m m') (1 / 2, 1 / 2, 0) ∈
      shade a.1 A ((point a).tubeFigure (Block.slide m m')) := by
    rw [Boundary.tubeFigure, shade_map]
    exact ⟨_, Or.inl ⟨((1 / 2, 1 / 2, 0), (0, 0, 1 * outward a.2), ((1 : ℝ) * 1, (1 : ℝ) * 0, 0),
      a.1), ⟨((1 / 2, 1 / 2), (1, 0), a.1, a.2), rfl, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩,
      rfl, rfl⟩, rfl⟩
  obtain ⟨q, ⟨b, rfl, -, rfl⟩, hpq⟩ := reaches_tubeFigure (V := a.1) (A := A) (point a)
    (Block.contDiff_slide m m').continuous (t₀ := 1) (by simp) _ h0
  have h1 := hpq.mono (shade_slide_subset r h)
  have hm := List.of_mem_zip (List.of_mem_zip h).1
  simp only [Block.tube, Block.slide_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
    Block.slide_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)] at h1
  rw [(RibbonDiagramB.app_lin_of_mem_places X hm.1).1,
    (RibbonDiagramB.app_lin_of_mem_places Y hm.2).1] at h1 ⊢
  exact h1

theorem joinedIn_id {a : C × Bool} (ha : a.1 = V) :
    JoinedIn (shade V A (RibbonDiagramB.id (.of a) : RibbonDiagramB C _ _).figure)
      (1 / 2, 1 / 2, 0) (1 / 2, 1 / 2, 1) := by
  have h0 : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ face V (.of a) (level false) := by
    rw [face_of]
    exact ⟨ha, rfl⟩
  obtain ⟨q, hq, h⟩ := hangs_id (V := V) (A := A) (.of a) true _
    (face_subset_shade (V := V) (A := A) (RibbonDiagramB.id (.of a)) false h0)
  rw [if_pos rfl, face_of] at hq
  obtain ⟨-, rfl⟩ := hq
  exact h

/-! ### The turn -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_face_pair (d d' b : Bool) (t : ℝ) :
    ((1 / 2, if b then 3 / 4 else 1 / 4, t) : ℝ × ℝ × ℝ) ∈
      face V ((FreeMonoidalCategory.of (V, d)).tensor (.of (V, d'))) t := by
  rw [face_tensor, face_of, face_of]
  cases b
  · exact Or.inl ⟨_, ⟨rfl, rfl⟩, by rw [tube_lHalf_eq_boxPlace]; norm_num [boxPlace]⟩
  · exact Or.inr ⟨_, ⟨rfl, rfl⟩, by rw [tube_rHalf_eq_boxPlace]; norm_num [boxPlace]⟩

/-- **The turn of a pair.** Each of its points is joined to an end of the old pair. -/
theorem hangs_turn {F : C} (φ : obj (cyclePair V) ⟶ obj (.of (F, true)))
    (hφ : Arrow.mk ((rowIso (cyclePair V)).hom ≫ φ ≫ (rowIso (.of (F, true))).inv) ∈ A)
    (r : FreeMonoidalCategory.of (V, true) ⟶ FreeMonoidalCategory.unit.tensor (.of (V, true)))
    (r' : (FreeMonoidalCategory.of (V, false)).tensor
        (((FreeMonoidalCategory.of (V, true)).tensor (.of (V, false))).tensor (.of (V, true))) ⟶
      (cyclePair V).tensor (cyclePair V)) :
    Hangs V A false ((((RibbonDiagramB.id (.of (V, false))).tensor
      ((RibbonDiagramB.struct r).comp
        ((RibbonDiagramB.cup V).tensor (RibbonDiagramB.id (.of (V, true)))))).comp
      (RibbonDiagramB.struct r')).comp
      ((RibbonDiagramB.coupon (cyclePair V) (.of (F, true)) φ).tensor
        (RibbonDiagramB.id (cyclePair V)))) := by
  set e := (RibbonDiagramB.struct r : RibbonDiagramB C _ _).comp
    ((RibbonDiagramB.cup V).tensor (RibbonDiagramB.id (.of (V, true))))
  set f := ((RibbonDiagramB.id (.of (V, false))).tensor e).comp (RibbonDiagramB.struct r')
  set g := (RibbonDiagramB.coupon (cyclePair V) (.of (F, true)) φ).tensor
    (RibbonDiagramB.id (cyclePair V))
  have hcoupon : IsPathConnected (shade V A (RibbonDiagramB.coupon (cyclePair V)
    (.of (F, true)) φ).figure) := isPathConnected_coupon hφ
  have hf : Hangs V A true f := ((hangs_id _ _).tensor ((hangs_struct _ _).comp
    ((hangs_of_isPathConnected isPathConnected_cup ⟨_, mem_face_pair true false false _⟩).tensor
      (hangs_id _ _)))).comp (hangs_struct _ _)
  have hg : Hangs V A false g :=
    (hangs_of_isPathConnected hcoupon ⟨_, mem_face_pair false true false _⟩).tensor (hangs_id _ _)
  -- The first end of the old pair.
  have h1 : JoinedIn (shade V A (f.comp g).figure) (1 / 2, 1 / 8, 1 / 2) (1 / 2, 1 / 4, 0) := by
    have k1 : JoinedIn (shade V A (RibbonDiagramB.struct r' : RibbonDiagramB C _ _).figure)
        (1 / 2, 1 / 4, 0) (1 / 2, 1 / 8, 1) :=
      joinedIn_struct r' (m := Block.lHalf.comp Block.one)
        (m' := Block.lHalf.comp (Block.lHalf.comp Block.one)) (a := (V, false))
        (by simp [places, ends]) rfl (by simp [Block.lHalf, Block.app_rect]; norm_num)
        (by simp [Block.lHalf, Block.app_comp, Block.app_rect]; norm_num)
    have k2 := joinedIn_comp_left (RibbonDiagramB.struct r')
      (joinedIn_tensor_left e (joinedIn_id (V := V) (A := A) (a := (V, false)) rfl))
    have k3 := joinedIn_comp_right ((RibbonDiagramB.id (.of (V, false))).tensor e) k1
    norm_num at k2 k3
    have k4 := joinedIn_comp_left g (k2.trans k3)
    norm_num at k4
    exact k4.symm
  -- The second end of the old pair.
  have h4 : JoinedIn (shade V A (f.comp g).figure) (1 / 2, 7 / 8, 1 / 2) (1 / 2, 3 / 4, 0) := by
    have k1 : JoinedIn (shade V A (RibbonDiagramB.struct r' : RibbonDiagramB C _ _).figure)
        (1 / 2, 7 / 8, 0) (1 / 2, 7 / 8, 1) :=
      joinedIn_struct r' (m := Block.rHalf.comp (Block.rHalf.comp Block.one))
        (m' := Block.rHalf.comp (Block.rHalf.comp Block.one)) (a := (V, true))
        (by simp [places, ends]) rfl
        (by simp [Block.rHalf, Block.app_comp, Block.app_rect]; norm_num)
        (by simp [Block.rHalf, Block.app_comp, Block.app_rect]; norm_num)
    have k2 : JoinedIn (shade V A (RibbonDiagramB.struct r : RibbonDiagramB C _ _).figure)
        (1 / 2, 1 / 2, 0) (1 / 2, 3 / 4, 1) :=
      joinedIn_struct r (m := Block.one) (m' := Block.rHalf.comp Block.one) (a := (V, true))
        (by simp [places, ends]) rfl (by simp) (by simp [Block.rHalf, Block.app_rect]; norm_num)
    have k3 := joinedIn_comp_left
      ((RibbonDiagramB.cup V).tensor (RibbonDiagramB.id (.of (V, true)))) k2
    have k4 := joinedIn_comp_right (RibbonDiagramB.struct r) (joinedIn_tensor_right
      (RibbonDiagramB.cup V) (joinedIn_id (V := V) (A := A) (a := (V, true)) rfl))
    norm_num at k3 k4
    have k5 := joinedIn_comp_left (RibbonDiagramB.struct r')
      (joinedIn_tensor_right (RibbonDiagramB.id (.of (V, false))) (k3.trans k4))
    have k6 := joinedIn_comp_right ((RibbonDiagramB.id (.of (V, false))).tensor e) k1
    norm_num at k5 k6
    have k7 := joinedIn_comp_left g (k5.trans k6)
    norm_num at k7
    exact k7.symm
  -- The coupon.
  have h2 : JoinedIn (shade V A (f.comp g).figure) (1 / 2, 3 / 8, 1 / 2) (1 / 2, 1 / 8, 1 / 2) := by
    have k := joinedIn_comp_right f (joinedIn_tensor_left (RibbonDiagramB.id (cyclePair V))
      (hcoupon.joinedIn _ (face_subset_shade _ false (mem_face_pair false true true _)) _
        (face_subset_shade _ false (mem_face_pair false true false _))))
    norm_num [level] at k
    exact k
  -- The new arc.
  have h3 : JoinedIn (shade V A (f.comp g).figure) (1 / 2, 5 / 8, 1 / 2) (1 / 2, 3 / 8, 1 / 2) := by
    have k1 := joinedIn_comp_left (RibbonDiagramB.struct r') (joinedIn_tensor_right
      (RibbonDiagramB.id (.of (V, false))) (joinedIn_comp_right (RibbonDiagramB.struct r)
        (joinedIn_tensor_left (RibbonDiagramB.id (.of (V, true))) (isPathConnected_cup.joinedIn _
          (face_subset_shade (V := V) (A := A) (RibbonDiagramB.cup V) true
            (mem_face_pair true false true _)) _
          (face_subset_shade (RibbonDiagramB.cup V) true (mem_face_pair true false false _))))))
    have k2 : JoinedIn (shade V A (RibbonDiagramB.struct r' : RibbonDiagramB C _ _).figure)
        (1 / 2, 9 / 16, 0) (1 / 2, 3 / 8, 1) :=
      joinedIn_struct r' (m := Block.rHalf.comp (Block.lHalf.comp (Block.lHalf.comp Block.one)))
        (m' := Block.lHalf.comp (Block.rHalf.comp Block.one)) (a := (V, true))
        (by simp [places, ends]) rfl
        (by simp [Block.lHalf, Block.rHalf, Block.app_comp, Block.app_rect]; norm_num)
        (by simp [Block.lHalf, Block.rHalf, Block.app_comp, Block.app_rect]; norm_num)
    have k3 : JoinedIn (shade V A (RibbonDiagramB.struct r' : RibbonDiagramB C _ _).figure)
        (1 / 2, 11 / 16, 0) (1 / 2, 5 / 8, 1) :=
      joinedIn_struct r' (m := Block.rHalf.comp (Block.lHalf.comp (Block.rHalf.comp Block.one)))
        (m' := Block.rHalf.comp (Block.lHalf.comp Block.one)) (a := (V, false))
        (by simp [places, ends]) rfl
        (by simp [Block.lHalf, Block.rHalf, Block.app_comp, Block.app_rect]; norm_num)
        (by simp [Block.lHalf, Block.rHalf, Block.app_comp, Block.app_rect]; norm_num)
    have k4 := joinedIn_comp_right ((RibbonDiagramB.id (.of (V, false))).tensor e) k2
    have k5 := joinedIn_comp_right ((RibbonDiagramB.id (.of (V, false))).tensor e) k3
    norm_num [level] at k1 k4 k5
    have k6 := joinedIn_comp_left g (k5.symm.trans (k1.trans k4))
    norm_num at k6
    exact k6
  have key : ∀ q ∈ face V ((cyclePair V).tensor (cyclePair V)) (1 / 2),
      ∃ r ∈ face V (cyclePair V) 0, JoinedIn (shade V A (f.comp g).figure) q r := by
    rw [face_tensor, face_tensor, face_of, face_of, tube_lHalf_eq_boxPlace, tube_rHalf_eq_boxPlace]
    have l0 := mem_face_pair (V := V) false true false 0
    have l1 := mem_face_pair (V := V) false true true 0
    simp only [Bool.false_eq_true, if_false, if_true] at l0 l1
    intro q hq
    have hq' : q = (1 / 2, 1 / 8, 1 / 2) ∨ q = (1 / 2, 3 / 8, 1 / 2) ∨ q = (1 / 2, 5 / 8, 1 / 2) ∨
        q = (1 / 2, 7 / 8, 1 / 2) := by
      rcases hq with ⟨_, ⟨_, ⟨-, rfl⟩, rfl⟩ | ⟨_, ⟨-, rfl⟩, rfl⟩, rfl⟩ |
        ⟨_, ⟨_, ⟨-, rfl⟩, rfl⟩ | ⟨_, ⟨-, rfl⟩, rfl⟩, rfl⟩ <;> norm_num [boxPlace]
    rcases hq' with rfl | rfl | rfl | rfl
    exacts [⟨_, l0, h1⟩, ⟨_, l0, h2.trans h1⟩, ⟨_, l0, h3.trans (h2.trans h1)⟩, ⟨_, l1, h4⟩]
  have hall : Reaches (shade V A (f.comp g).figure)
      (face V ((cyclePair V).tensor (cyclePair V)) (1 / 2)) := by
    have k1 := Reaches.image hf (continuous_squeeze false)
    have k2 := Reaches.image hg (continuous_squeeze true)
    rw [image_squeeze_face] at k1 k2
    simp only [level, if_true, Bool.false_eq_true, if_false, zero_add, add_zero] at k1 k2
    rw [shade_comp, ← union_self (face V _ (1 / 2))]
    exact k1.union k2
  intro p hp
  obtain ⟨q, hq, hpq⟩ := hall p hp
  obtain ⟨r, hr, hqr⟩ := key q hq
  exact ⟨r, hr, hpq.trans hqr⟩

end DGGPR

end
