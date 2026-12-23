/-
The places of a row in the column, and columns with given abscissae.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDiagram
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnCoordinates
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Columns with given abscissae

A row `L ⊗ (P ⊗ R)` has its middle part about `5/8` on the centre line.  There is a column which
takes the places of the row to given increasing abscissae and is affine about the middle part.

## Main definitions

* `FieldTheoryResults.DGGPR.rowTree`: the bracketing to the right of a list.
* `FieldTheoryResults.DGGPR.rowObjIso`: the object of a list and of a row with these ends.
* `FieldTheoryResults.DGGPR.IsColumn`: the normalisation of the coordinates of a column.

## Main results

* `FieldTheoryResults.DGGPR.exists_isColumn`.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u}

/-- A list, bracketed to the right. -/
def rowTree : List (C × Bool) → FreeMonoidalCategory (C × Bool)
  | [] => .unit
  | a :: l => .tensor (.of a) (rowTree l)

theorem ends_rowTree : ∀ l : List (C × Bool), RibbonDiagramB.ends (rowTree l) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (ends_rowTree l)

/-- The places of a juxtaposition. -/
theorem rowSpots_tensor (A B : FreeMonoidalCategory (C × Bool)) :
    rowSpots (A.tensor B) = (rowSpots A).map (fun b => (b.1 / 2, b.2)) ++
      (rowSpots B).map (fun b => (1 / 2 + b.1 / 2, b.2)) := by
  have h : ∀ T : FreeMonoidalCategory (C × Bool),
      (RibbonDiagramB.places T).length = (RibbonDiagramB.ends T).length :=
    RibbonDiagramB.length_places
  simp only [rowSpots, RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_map_left,
    List.map_map, List.zip_append (show ((RibbonDiagramB.places A).map Block.lHalf.comp).length =
      (RibbonDiagramB.ends A).length by rw [List.length_map, h]), List.map_append]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun z _ => ?_) (List.map_congr_left fun z _ => ?_)
  all_goals
    obtain ⟨z₁, z₂⟩ := z
    simp [Block.app, Block.comp, Block.lin, Block.lHalf, Block.rHalf, Block.rect]
    ring

theorem map_snd_rowSpots (Y : FreeMonoidalCategory (C × Bool)) :
    (rowSpots Y).map Prod.snd = RibbonDiagramB.ends Y := by
  rw [rowSpots, List.map_map,
    show (Prod.snd ∘ fun z : Block × C × Bool => ((z.1.app (1 / 2, 1 / 2)).2, z.2)) = Prod.snd from
      rfl, List.map_snd_zip (RibbonDiagramB.length_places Y).ge]

/-- The places of a row increase. -/
theorem pairwise_rowSpots : ∀ Y : FreeMonoidalCategory (C × Bool),
    (rowSpots Y).Pairwise fun a b => a.1 < b.1
  | .of a => List.pairwise_singleton _ _
  | .unit => List.Pairwise.nil
  | .tensor A B => by
    rw [rowSpots_tensor, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(pairwise_rowSpots A).imp fun h => by linarith,
      (pairwise_rowSpots B).imp fun h => by linarith, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    linarith [(rowSpots_mem ha).2, (rowSpots_mem hb).1]

section Objects

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem endObjs_eq_map_endColour (Y : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB.endObjs Y = (RibbonDiagramB.ends Y).map endColour := by
  rw [RibbonDiagramB.endObjs_eq_map]
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨a, _ | _⟩ := a <;> rfl

/-- The object of a list is that of a row with these ends. -/
def rowObjIso (Y : FreeMonoidalCategory (C × Bool)) {l : List (C × Bool)}
    (h : RibbonDiagramB.ends Y = l) : rowObj l ≅ RibbonDiagramB.obj Y :=
  eqToIso (congrArg tensorList (h ▸ (endObjs_eq_map_endColour Y).symm)) ≪≫ RibbonDiagramB.rowIso Y

/-- The colour of a coupon read on a list. -/
theorem arrow_rowObjIso (Y : FreeMonoidalCategory (C × Bool)) {l : List (C × Bool)}
    (h : RibbonDiagramB.ends Y = l) (φ : 𝟙_ C ⟶ rowObj l) :
    Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫
      (φ ≫ (rowObjIso Y h).hom) ≫ (RibbonDiagramB.rowIso Y).inv) = Arrow.mk φ := by
  subst h
  refine Arrow.ext rfl (congrArg tensorList (endObjs_eq_map_endColour Y)) ?_
  show 𝟙 (𝟙_ C) ≫ (φ ≫ eqToHom (congrArg tensorList (endObjs_eq_map_endColour Y).symm) ≫
      (RibbonDiagramB.rowIso Y).hom) ≫ (RibbonDiagramB.rowIso Y).inv =
    𝟙 (𝟙_ C) ≫ φ ≫ eqToHom (congrArg tensorList (endObjs_eq_map_endColour Y).symm)
  simp

end Objects

/-! ### Columns -/

variable (g : ℕ)

/-- The coordinates of a column: increasing, with the ends of the coupon at `-6/5` and
`3g + 447/100`, its bases at the ordinates `-21/10` and `-2`, and the column reaching a little
farther. -/
structure IsColumn (X h : ℝ → ℝ) : Prop where
  contDiff_abscissa : ContDiff ℝ ∞ X
  deriv_abscissa_pos : ∀ t, 0 < deriv X t
  contDiff_level : ContDiff ℝ ∞ h
  deriv_level_pos : ∀ t, 0 < deriv h t
  abscissa_values : X (-(1 / 2)) = -(13 / 10) ∧ X 0 = -(6 / 5) ∧ X 1 = 3 * g + 447 / 100 ∧
    X (3 / 2) = 3 * g + 4471 / 1000
  level_values : h (-1) = -(2109 / 1000) ∧ h (1 / 6) = -(21 / 10) ∧ h (1 / 3) = -2 ∧
    h (1 / 2) = -(9 / 5) ∧ h 1 = -(5 / 4) ∧ h 2 = -(1246 / 1000)

/-- An increasing function through a list of points. -/
theorem exists_increasing_through_list (l : List (ℝ × ℝ))
    (hl : l.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t, 0 < deriv v t) ∧ ∀ a ∈ l, v a.1 = a.2 := by
  have : Std.Symm fun a b : ℝ × ℝ => (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2) :=
    ⟨fun _ _ => Or.symm⟩
  have hor := (hl.imp fun {a b} h =>
    (Or.inl h : (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2))).forall
  have hfun : ∀ a ∈ l, ∀ b ∈ l, a.1 ≤ b.1 → a.2 ≤ b.2 ∧ (a.1 = b.1 → a.2 = b.2) := by
    intro a ha b hb hab
    rcases eq_or_ne a b with rfl | hne
    · exact ⟨le_rfl, fun _ => rfl⟩
    rcases hor ha hb hne with h | h
    · exact ⟨h.2.le, fun e => absurd e h.1.ne⟩
    · linarith [h.1]
  classical
  let f : ℝ → ℝ := fun x => if h : ∃ a ∈ l, a.1 = x then h.choose.2 else 0
  have hf : ∀ a ∈ l, f a.1 = a.2 := fun a ha => by
    have h : ∃ b ∈ l, b.1 = a.1 := ⟨a, ha, rfl⟩
    simp only [f, dif_pos h]
    exact (hfun _ h.choose_spec.1 _ ha h.choose_spec.2.le).2 h.choose_spec.2
  obtain ⟨v, hv, hv', hval⟩ := exists_increasing_through (l.map Prod.fst).toFinset (f := f)
    fun x hx y hy hxy => by
      simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hf a ha, hf b hb]
      have hne : a ≠ b := fun e => hxy.ne (congrArg Prod.fst e)
      rcases hor ha hb hne with h | h
      · exact h.2
      · linarith [h.1]
  exact ⟨v, hv, hv', fun a ha => by
    rw [hval _ (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)), hf a ha]⟩

/-- **A column with given abscissae**, affine about the middle part of the row. -/
theorem exists_isColumn (L P R : FreeMonoidalCategory (C × Bool)) (m : ℝ)
    (lL lR : List (ℝ × C × Bool)) (hL : lL.map Prod.snd = RibbonDiagramB.ends L)
    (hR : lR.map Prod.snd = RibbonDiagramB.ends R)
    (hL' : lL.Pairwise fun a b => a.1 < b.1) (hR' : lR.Pairwise fun a b => a.1 < b.1)
    (hLb : ∀ a ∈ lL, -(6 / 5) < a.1 ∧ a.1 < m - 7 / 100)
    (hRb : ∀ a ∈ lR, m + 7 / 100 < a.1 ∧ a.1 < 3 * g + 447 / 100)
    (hm : -(113 / 100) < m ∧ m < 3 * g + 440 / 100)
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ X h : ℝ → ℝ, IsColumn g X h ∧
      (∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), X y = m + 4 / 5 * (y - 5 / 8)) ∧
      (rowSpots (L.tensor (P.tensor R))).map (fun b => (X b.1, b.2)) =
        lL ++ ((rowSpots P).map fun b => (m + (b.1 - 1 / 2) / 5, b.2)) ++ lR := by
  have hg := Nat.cast_nonneg (α := ℝ) g
  set sL := (rowSpots L).map fun b => b.1 / 2
  set sR := (rowSpots R).map fun b => 3 / 4 + b.1 / 4
  have lenL : sL.length = (lL.map Prod.fst).length := by
    have := congrArg List.length (hL.trans (map_snd_rowSpots L).symm)
    simpa [sL] using this.symm
  have lenR : sR.length = (lR.map Prod.fst).length := by
    have := congrArg List.length (hR.trans (map_snd_rowSpots R).symm)
    simpa [sR] using this.symm
  have hsL : sL.Pairwise (· < ·) :=
    List.pairwise_map.2 ((pairwise_rowSpots L).imp fun h => by linarith)
  have hsR : sR.Pairwise (· < ·) :=
    List.pairwise_map.2 ((pairwise_rowSpots R).imp fun h => by linarith)
  have zipPair : ∀ (s : List ℝ) (a : List ℝ), s.Pairwise (· < ·) → a.Pairwise (· < ·) →
      (s.zip a).Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2 := by
    intro s
    induction s with
    | nil => intros; simp
    | cons x s ih =>
      intro a hs ha
      cases a with
      | nil => simp
      | cons y a =>
        rw [List.zip_cons_cons, List.pairwise_cons]
        rw [List.pairwise_cons] at hs ha
        exact ⟨fun p hp => ⟨hs.1 _ (List.of_mem_zip hp).1, ha.1 _ (List.of_mem_zip hp).2⟩,
          ih a hs.2 ha.2⟩
  have memL : ∀ p ∈ sL.zip (lL.map Prod.fst),
      (0 < p.1 ∧ p.1 < 1 / 2) ∧ -(6 / 5) < p.2 ∧ p.2 < m - 7 / 100 := fun p hp => by
    obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h1
    obtain ⟨a, ha, e'⟩ := List.mem_map.1 h2
    obtain ⟨b1, b2⟩ := rowSpots_mem hb
    exact ⟨⟨by rw [← e]; linarith, by rw [← e]; linarith⟩, e' ▸ hLb a ha⟩
  have memR : ∀ p ∈ sR.zip (lR.map Prod.fst),
      (3 / 4 < p.1 ∧ p.1 < 1) ∧ m + 7 / 100 < p.2 ∧ p.2 < 3 * g + 447 / 100 := fun p hp => by
    obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h1
    obtain ⟨a, ha, e'⟩ := List.mem_map.1 h2
    obtain ⟨b1, b2⟩ := rowSpots_mem hb
    exact ⟨⟨by rw [← e]; linarith, by rw [← e]; linarith⟩, e' ▸ hRb a ha⟩
  -- the places and abscissae away from the middle part
  obtain ⟨v, hv, hv', hval⟩ := exists_increasing_through_list
    ([(-(1 / 2), -(13 / 10)), (0, -(6 / 5))] ++ sL.zip (lL.map Prod.fst) ++
      [(1 / 2, m - 7 / 100), (3 / 4, m + 7 / 100)] ++ sR.zip (lR.map Prod.fst) ++
      [(1, 3 * (g : ℝ) + 447 / 100), (3 / 2, 3 * g + 4471 / 1000)]) (by
    simp only [List.pairwise_append, List.pairwise_pair, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, zipPair _ _ hsL (List.pairwise_map.2 hL'), ?_⟩,
      ⟨by norm_num, by linarith⟩, ?_⟩, zipPair _ _ hsR (List.pairwise_map.2 hR'), ?_⟩,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    · intro a ha p hp
      obtain ⟨⟨p1, p2⟩, p3, p4⟩ := memL p hp
      rcases ha with rfl | rfl <;> constructor <;> linarith
    · intro a ha b hb
      have a2 : a.1 < 1 / 2 ∧ a.2 < m - 7 / 100 := by
        rcases ha with (rfl | rfl) | ha
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨(memL a ha).1.2, (memL a ha).2.2⟩
      rcases hb with rfl | rfl <;> constructor <;> linarith [a2.1, a2.2]
    · intro a ha b hb
      obtain ⟨⟨b1, -⟩, b3, -⟩ := memR b hb
      rcases ha with ((rfl | rfl) | ha) | (rfl | rfl)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · obtain ⟨⟨-, a2⟩, -, a4⟩ := memL a ha
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · intro a ha b hb
      have a2 : a.1 < 1 ∧ a.2 < 3 * (g : ℝ) + 447 / 100 := by
        rcases ha with (((rfl | rfl) | ha) | (rfl | rfl)) | ha
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨by linarith [(memL a ha).1.2], by linarith [(memL a ha).2.2]⟩
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨(memR a ha).1.2, (memR a ha).2.2⟩
      rcases hb with rfl | rfl <;> constructor <;> linarith [a2.1, a2.2])
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hval
  have v0 : v (1 / 2) = m - 7 / 100 := hval _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have v1 : v (3 / 4) = m + 7 / 100 := hval _ (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
  -- affine about the middle part
  have hd : ∀ t : ℝ, deriv (fun y : ℝ => m + 4 / 5 * (y - 5 / 8)) t = 4 / 5 := fun t => by simp
  obtain ⟨w, hw, hw', wl, wr⟩ := Real.exists_increasing_join (f := v)
    (g := fun y => m + 4 / 5 * (y - 5 / 8)) (p := -2) (q := 1) (p' := 1 / 4) (q' := 1)
    (a₀ := -1) (a := 1 / 2) (b := 11 / 20) (b₀ := 7 / 10) hv.contDiffOn (fun t _ => hv' t)
    (by fun_prop) (fun t _ => by rw [hd]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [v0]; linarith)
  obtain ⟨X, hX, hX', Xl, Xr⟩ := Real.exists_increasing_join (f := w) (g := v) (p := -2) (q := 1)
    (p' := 0) (q' := 3) (a₀ := -1) (a := 7 / 10) (b := 3 / 4) (b₀ := 2) hw.contDiffOn
    (fun t _ => hw' t) hv.contDiffOn (fun t _ => hv' t) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [wr _ ⟨by norm_num, le_rfl⟩, v1]; norm_num)
  have xl : ∀ y ∈ Icc (-1 : ℝ) (1 / 2), X y = v y := fun y hy =>
    (Xl y ⟨hy.1, hy.2.trans (by norm_num)⟩).trans (wl y hy)
  have xm : ∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), X y = m + 4 / 5 * (y - 5 / 8) := fun y hy =>
    (Xl y ⟨by linarith [hy.1], hy.2⟩).trans (wr y hy)
  obtain ⟨h, hh, hh', hhval⟩ := exists_increasing_through_list
    [((-1 : ℝ), -(2109 / 1000 : ℝ)), (1 / 6, -(21 / 10)), (1 / 3, -2), (1 / 2, -(9 / 5)),
      (1, -(5 / 4)), (2, -(1246 / 1000))] (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hhval
  refine ⟨X, h, ⟨hX, hX', hh, hh', ⟨?_, ?_, ?_, ?_⟩, ⟨hhval _ (Or.inl rfl),
    hhval _ (Or.inr (Or.inl rfl)), hhval _ (Or.inr (Or.inr (Or.inl rfl))),
    hhval _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    hhval _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    hhval _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩⟩, xm, ?_⟩
  · rw [xl _ ⟨by norm_num, by norm_num⟩]
    exact hval _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
  · rw [xl _ ⟨by norm_num, by norm_num⟩]
    exact hval _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  · rw [Xr _ ⟨by norm_num, by norm_num⟩]
    exact hval _ (Or.inr (Or.inl rfl))
  · rw [Xr _ ⟨by norm_num, by norm_num⟩]
    exact hval _ (Or.inr (Or.inr rfl))
  -- the places of the row
  have step : ∀ (k : ℝ → ℝ) (t l : List (ℝ × C × Bool)), l.map Prod.snd = t.map Prod.snd →
      (∀ p ∈ (t.map fun b => k b.1).zip (l.map Prod.fst), X p.1 = p.2) →
      t.map (fun b => (X (k b.1), b.2)) = l := by
    intro k t
    induction t with
    | nil => exact fun l e _ => by simpa using (List.map_eq_nil_iff.1 e).symm
    | cons b bs ih =>
      intro l e hX
      cases l with
      | nil => simp at e
      | cons a l =>
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
          List.cons.injEq] at e hX ⊢
        exact ⟨Prod.ext hX.1 e.1.symm, ih l e.2 hX.2⟩
  have side : ∀ (T : FreeMonoidalCategory (C × Bool)) (l : List (ℝ × C × Bool)) (k : ℝ → ℝ),
      l.map Prod.snd = RibbonDiagramB.ends T →
      (∀ p ∈ ((rowSpots T).map fun b => k b.1).zip (l.map Prod.fst), X p.1 = p.2) →
      (rowSpots T).map (fun b => (X (k b.1), b.2)) = l := fun T l k h2 hX =>
    step k _ l (h2.trans (map_snd_rowSpots T).symm) hX
  rw [rowSpots_tensor, rowSpots_tensor, List.map_append, List.map_append, List.map_map,
    List.map_append, List.map_map, List.map_map, List.map_map, List.append_assoc]
  refine congrArg₂ (· ++ ·) (side L lL (fun y => y / 2) hL fun p hp => ?_)
    (congrArg₂ (· ++ ·) (List.map_congr_left fun b hb => Prod.ext ?_ rfl) ?_)
  · obtain ⟨⟨p1, p2⟩, -⟩ := memL p hp
    rw [xl _ ⟨by linarith, p2.le⟩]
    exact hval _ (Or.inl (Or.inl (Or.inl (Or.inr hp))))
  · obtain ⟨b1, b2⟩ := hP b hb
    show X (1 / 2 + b.1 / 2 / 2) = _
    rw [xm _ ⟨by linarith, by linarith⟩]
    ring
  · rw [List.map_map]
    refine (List.map_congr_left fun b _ => ?_).trans
      (side R lR (fun y => 3 / 4 + y / 4) hR fun p hp => ?_)
    · show (X (1 / 2 + (1 / 2 + b.1 / 2) / 2), b.2) = _
      rw [show (1 : ℝ) / 2 + (1 / 2 + b.1 / 2) / 2 = 3 / 4 + b.1 / 4 by ring]
    · obtain ⟨⟨p1, p2⟩, -⟩ := memR p hp
      rw [Xr _ ⟨p1.le, by linarith⟩]
      exact hval _ (Or.inl (Or.inr hp))

end FieldTheoryResults.DGGPR

end
