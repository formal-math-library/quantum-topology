/-
The squash of the two caps of a cut interval and the coupon of the handle, in one column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PolePiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Levelled

/-!
# The column join of the two caps of an interval

In windows of the two half-discs let a figure consist of the line, the leg and the coupon of the
picture of the two caps.  Its squash, cut short under the poles, with the coupon of the handle
across the middle disc consists of the lines of the two modules beyond a column and, in the
column, an upright diagram with the value of the handle.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.squashed_caps`: the column join.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The rectangle of a field is a rectangle of the picture. -/
theorem capSquare_eq (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (a τ : ℝ) (b : Bool) (x : ℝ × ℝ) :
    capSquare r b x =
      (pictureCurves r q a τ).square (if b then (2 : Fin 3) else (0 : Fin 3)) x := by
  cases b <;> simp [capSquare, PlanarCurves.square, pictureCurves, gridCurves, pictureBox] <;> ring

/-- The point of a box of the picture in the coordinates of its half-disc. -/
theorem capPlanePoint_pictureBox (ρ : ℝ → ℝ) (q : Bool → ℝ → ℝ) (a τ : ℝ) (b : Bool) (x : ℝ × ℝ) :
    (poleSquare b x 0, poleSquare b x 1) = capPlanePoint b
      ((pictureCurves ρ q a τ).square (if b then (2 : Fin 3) else (0 : Fin 3)) x) := by
  simp only [PlanarCurves.square, pictureCurves, gridCurves, poleSquare_apply, capPlanePoint]
  cases b <;>
    simp [pictureBox, poleWidth, poleBottom, poleTop, side] <;>
      constructor <;> ring

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The points of the moved picture lie over the unit interval. -/
theorem fst_mem_of_mem_shiftedLines {ρ : ℝ → ℝ} {q : Bool → ℝ → ℝ} {τ a h₀ : ℝ}
    {M N U U' : C} {f' : N ⊗ U' ⟶ M} {g₀ : (U'ᘁ : C) ⟶ U}
    {f : M ⊗ U ⟶ N} {T : Diagram (stripEnds M N) (stripEnds M N)}
    (hT : T.shape = (pictureCurves ρ q a τ).shape (handleColouring f' g₀ f))
    {e : (ℝ × ℝ) × (ℝ × ℝ) × C}
    (he' : e ∈ mapLines (planeShift h₀) (pictureLines ρ q τ (pictureColours M N U U'))) :
    e.1.1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨e, he, rfl⟩ := he'
  have hTs : T.strandFigure = spaceRibbons (pictureLines ρ q τ (pictureColours M N U U')) :=
    strandFigure_of_shape (fun _ => rfl) hT
  obtain ⟨i, σ, hσ, l, hl, rfl⟩ := mem_iUnion.1 he
  have hz : ((1 / 2, pictureCurve ρ q τ i σ), (0, l • deriv (pictureCurve ρ q τ i) σ),
      ((1 : ℝ), (0 : ℝ) • l • deriv (pictureCurve ρ q τ i) σ),
      pictureColours M N U U' i) ∈ T.figure.1 := by
    show _ ∈ T.strandFigure
    rw [hTs]
    exact ⟨_, he, 1, one_pos, 0, rfl⟩
  exact Ioo_subset_Icc_self (support_across_mem T (T.fst_mem_support_of_mem_figure hz))

/-- The coupons of the column of the moved picture. -/
theorem image_coupons_shifted (Γ : ColumnChart X) {ρ : ℝ → ℝ} {q : Bool → ℝ → ℝ} {τ δ : ℝ}
    {M N U U' : C} {f' : N ⊗ U' ⟶ M} {g₀ : (U'ᘁ : C) ⟶ U}
    {f : M ⊗ U ⟶ N} {a : ℝ}
    {T T' : Diagram (stripEnds M N) (stripEnds M N)}
    (hT : T.shape = (pictureCurves ρ q a τ).shape (handleColouring f' g₀ f))
    (hT' : T'.figure = T.figure.map (columnShift (handleHalf ρ τ))) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
        (drawingColumn (stripEnds M N) (stripEnds M N) T'.figure)).2 =
      {w | ∃ i : Fin 3, w.2 = Arrow.mk ((handleColouring f' g₀ f).coupon i) ∧
        IsSameCoupon (fun x : unitSquare => (Γ (planeShift (handleHalf ρ τ)
          ((pictureCurves ρ q a τ).square i x)), (0 : ℝ))) w.1} := by
  set sh := handleHalf ρ τ
  have hpt : ∀ i : Fin 3, (fun x : unitSquare => columnMap Γ δ (columnShift sh
      ((1 / 2 : ℝ), (pictureCurves ρ q a τ).square i x))) = fun x : unitSquare =>
        (Γ (planeShift sh ((pictureCurves ρ q a τ).square i x)), (0 : ℝ)) := fun i =>
    funext fun x => by simp [columnMap, columnShift_eq]
  show {w | ∃ w₀ ∈ T'.figure.2, _} = _
  rw [hT', ← T.ofShape_eq _ hT]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hw, hs⟩
    refine ⟨i, hw, ?_⟩
    rw [← hpt i]
    exact hs
  · rintro ⟨i, hw, hs⟩
    rw [← hpt i] at hs
    exact ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hw, hs⟩

namespace IntervalCut.IsSquashData

variable {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f r M N U U' ψ ψ'} {h : X.carrier → ℝ}
  {h' : Y.sheet.carrier → ℝ} {c : ℝ} {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ}
  {m : X.carrier → ℝ} (hd : Y.IsSquashData h h' c S κ κ' m)

include hd

omit [RightRigidCategory C] in
/-- A point above the lowest fixed height is squashed into the slab of the column. -/
theorem squashColumn_mem_slab (hc : c ≤ 4 / 27) (b : Bool) {p : ℝ × ℝ}
    (hin : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1)
    (hlow : -(27 * c / 8) < side b * (capPlanePoint b p).2) :
    (squashColumn S (3 * c / 4) b p).2 ∈ Ioo (-1 : ℝ) 2 := by
  have hc0 := hd.profile.width.1
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  set x := (capPlanePoint b p).1
  set ζ := (capPlanePoint b p).2
  obtain ⟨h1, h2⟩ := hd.profile.sq_squashHeight_lt b (x := x) (y := 0) (z := ζ) (by linarith)
  set z := squashHeight S b x 0 ζ
  have h3 : -(27 * c / 8) < side b * z := by
    by_contra! hle
    have hfix := hd.profile.squashHeight_eq_self b (x := x) (y := 0) (z := z) h1.le
      (hle.trans (by linarith))
    have := hd.profile.squashHeight_injOn b h1.le (z' := ζ) (by linarith) hfix
    rw [this] at hle
    linarith
  have hv : side b * ((squashColumn S (3 * c / 4) b p).2 - 1 / 2) =
      -(side b * z) / (3 * (3 * c / 4)) := by
    simp only [squashColumn]
    ring
  have h4 : side b * ((squashColumn S (3 * c / 4) b p).2 - 1 / 2) ∈ Ioo (0 : ℝ) (3 / 2) := by
    rw [hv]
    refine ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith)).2 (by linarith)⟩
  cases b <;> simp [side] at h4 <;> constructor <;> linarith [h4.1, h4.2]

omit [RightRigidCategory C] in
/-- Below the lowest fixed height a point of a half-disc is not moved. -/
theorem squashColumn_of_le (b : Bool) {p : ℝ × ℝ}
    (hin : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1)
    (hlow : side b * (capPlanePoint b p).2 ≤ -(27 * c / 8)) :
    squashColumn S (3 * c / 4) b p =
      (p.1, 1 / 2 - (capPlanePoint b p).2 / (3 * (3 * c / 4))) := by
  have hfix := hd.profile.squashHeight_eq_self b (x := (capPlanePoint b p).1) (y := 0)
    (z := (capPlanePoint b p).2) (by linarith) (by linarith [hd.profile.width.1])
  simp only [squashColumn, hfix]

omit [RightRigidCategory C] in
/-- The squashed point of a window lies in the domain of the chart. -/
theorem squashColumn_mem_dom {Γ : ColumnChart X} {w : ℝ} (hc : c ≤ 4 / 27)
    (hdom : ∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (3 * (3 * c / 4) * (p.2 - 1 / 2)) ^ 2 < 1 →
      |3 * (3 * c / 4) * (p.2 - 1 / 2)| < r → p ∈ Γ.dom)
    (hcw : 27 * c / 8 ≤ w) (hwr : w < r) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ capWindow w b) :
    squashColumn S (3 * c / 4) b p ∈ Γ.dom := by
  have hc0 := hd.profile.width.1
  obtain ⟨hin, hlow⟩ := hp
  obtain ⟨h1, -⟩ := hd.profile.sq_squashHeight_lt b (x := (capPlanePoint b p).1) (y := 0)
    (z := (capPlanePoint b p).2) (by linarith)
  have e : 3 * (3 * c / 4) * ((squashColumn S (3 * c / 4) b p).2 - 1 / 2) =
      -squashHeight S b (capPlanePoint b p).1 0 (capPlanePoint b p).2 := by
    simp only [squashColumn]
    field_simp
    ring
  refine hdom _ ?_ ?_
  · rw [e, neg_sq]
    show (capPlanePoint b p).1 ^ 2 + _ < 1
    linarith
  rw [abs_lt]
  rcases le_or_gt (side b * (capPlanePoint b p).2) (-(27 * c / 8)) with h | h
  · rw [hd.squashColumn_of_le b hin h]
    field_simp
    cases b <;> simp [side] at h hlow <;> constructor <;> linarith
  · obtain ⟨h2, h3⟩ := hd.squashColumn_mem_slab hc b hin h
    constructor <;> nlinarith

/-- The squashed lines of the windows, cut short under the poles, are the lines of the band. -/
theorem iUnion_squashed_lines {ρ : ℝ → ℝ} (hρ : IsHandleRadius ρ) {q : Bool → ℝ → ℝ}
    (hlin : ∀ s ∈ Icc (0 : ℝ) 1, S s = 3 * c / 4 * (s - 1)) {w : ℝ} (hcw : 27 * c / 8 ≤ w)
    (hw : w ≤ 1 / 2) (hq : ∀ b, IsLegCot b (q b)) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 16))
    {g₀ : (U'ᘁ : C) ⟶ U} {a : ℝ} {T : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X)}
    (hT : T.shape = (pictureCurves ρ q a τ).shape (handleColouring ψ'.1 g₀ ψ.1)) :
    (⋃ b, mapLines (squashColumn S (3 * c / 4) b)
        {e ∈ sideLines ρ q 0 (pictureColours M.X N.X U U') b |
          e.1 ∈ capWindow w b ∧ ¬IsLegStub ρ τ b e.1}) =
      {e ∈ bandLines M.X N.X (4 * w / (9 * c)) | e.1.2 ∉ Ioo (-1 : ℝ) 2} ∪
      {e ∈ mapLines (planeShift (handleHalf ρ τ))
          (pictureLines ρ q τ (pictureColours M.X N.X U U')) ∪
            {e ∈ moduleLines M.X N.X | e.1.2 ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2} | e.1 ∈ columnSlice} := by
  have hc0 := hd.profile.width.1
  have hc : c ≤ 4 / 27 := by linarith
  have hiff := @squashed_lines_iff C ρ q τ S c hρ hq hτ hd.profile hlin w hcw hw M.X N.X U U'
  have hsd : ∀ b : Bool, side b * side b = 1 := fun b => by cases b <;> simp [side]
  have hlow : ∀ b, {e ∈ sideLines ρ q 0 (pictureColours M.X N.X U U') b |
      side b * (capPlanePoint b e.1).2 ≤ 0} = {e ∈ moduleLines M.X N.X |
        side b * (capPlanePoint b e.1).2 ∈ Icc (-(1 / 2) : ℝ) 0} :=
    fun b => sideLines_low hρ.toIsLineRadius ⟨le_rfl, by norm_num⟩ b
  have hu : ∀ e ∈ moduleLines M.X N.X, e.1.1 ∈ Icc (0 : ℝ) 1 ∧
      (8 / 5 * (e.1.1 - 1 / 2)) ^ 2 = 4 / 25 := fun e he => by
    rcases he.2 with ⟨hu, -⟩ | ⟨hu, -⟩ <;> rw [hu] <;> norm_num
  refine Set.ext fun e => ?_
  by_cases hs : e.1.2 ∈ Ioo (-1 : ℝ) 2
  · refine ⟨fun he => Or.inr ?_, ?_⟩
    · obtain ⟨b, he⟩ := mem_iUnion.1 he
      rcases (hiff hs).1 ⟨b, he⟩ with h1 | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, fst_mem_of_mem_shiftedLines hT h1, hs⟩
      · exact ⟨Or.inr ⟨h1, h2.imp (fun h => ⟨hs.1.le, h⟩) fun h => ⟨h, hs.2.le⟩⟩,
          (hu e h1).1, hs⟩
    · rintro (⟨-, hns⟩ | ⟨he, -⟩)
      · exact absurd hs hns
      · exact mem_iUnion.2 ((hiff hs).2
          (he.imp id fun ⟨h1, h2⟩ => ⟨h1, h2.imp (fun h => h.2) fun h => h.1⟩))
  refine ⟨fun he => Or.inl ⟨?_, hs⟩, ?_⟩
  · obtain ⟨b, ⟨p, ⟨d₁, d₂⟩, Z⟩, ⟨hp, ⟨hin, hwin⟩, -⟩, rfl⟩ := mem_iUnion.1 he
    simp only at hs hin hwin
    have hz : side b * (capPlanePoint b p).2 ≤ -(27 * c / 8) :=
      le_of_not_gt fun h => hs (hd.squashColumn_mem_slab hc b hin h)
    obtain ⟨⟨h0, hcase⟩, -⟩ := (hlow b).subset ⟨hp, show side b * _ ≤ 0 by linarith⟩
    simp only at h0
    subst h0
    obtain ⟨k, hk, hD⟩ := fderiv_squashColumn_vertical hd.profile (show 0 < 3 * c / 4 by linarith) b
      (p := p) (by linarith [sq_nonneg (capPlanePoint b p).2])
    have hfix := hd.squashColumn_of_le b hin hz
    rw [hfix] at hs
    have habs : |1 / 2 - (capPlanePoint b p).2 / (3 * (3 * c / 4)) - 1 / 2| ≤
        4 * w / (9 * c) := by
      rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (show 0 < 3 * (3 * c / 4) by linarith),
        div_le_div_iff₀ (by linarith) (by linarith),
        show |(capPlanePoint b p).2| = -(side b * (capPlanePoint b p).2) by
          cases b <;> simp [side] at hz ⊢ <;> linarith]
      nlinarith
    show (squashColumn S (3 * c / 4) b p, fderiv ℝ (squashColumn S (3 * c / 4) b) p (0, d₂), Z) ∈ _
    rw [hfix, hD]
    refine ⟨⟨rfl, ?_⟩, habs, ?_⟩
    · exact hcase.imp (fun ⟨a, b, c⟩ => ⟨a, mul_neg_of_pos_of_neg hk b, c⟩)
        fun ⟨a, b, c⟩ => ⟨a, mul_pos hk b, c⟩
    · rcases not_and_or.1 hs with h | h
      · exact Or.inl (le_trans (not_lt.1 h) (by norm_num))
      · exact Or.inr (le_trans (by norm_num) (not_lt.1 h))
  · rintro (⟨⟨hm, ha, -⟩, -⟩ | ⟨-, hslice⟩)
    swap
    · exact absurd hslice.2 hs
    obtain ⟨⟨u, v⟩, ⟨d₁, d₂⟩, Z⟩ := e
    obtain ⟨h0, hcase⟩ := id hm
    simp only at h0 hcase ha hs
    subst h0
    obtain ⟨b, hb⟩ : ∃ b, 3 / 2 ≤ side b * (v - 1 / 2) := by
      rcases not_and_or.1 hs with h | h
      · exact ⟨false, by simp [side]; linarith [not_lt.1 h]⟩
      · exact ⟨true, by simp [side]; linarith [not_lt.1 h]⟩
    set p : ℝ × ℝ := (u, 1 / 2 + (side b + 3 * (3 * c / 4) * (v - 1 / 2)) / 3) with hp
    have hζ : (capPlanePoint b p).2 = -(3 * (3 * c / 4) * (v - 1 / 2)) := by
      simp only [capPlanePoint, hp]
      ring
    have hsv : side b * (v - 1 / 2) ≤ 4 * w / (9 * c) :=
      le_trans (by cases b <;> simp [side] <;> linarith [abs_le.1 ha |>.1, abs_le.1 ha |>.2])
        le_rfl
    rw [le_div_iff₀ (by linarith)] at hsv
    have hz : side b * (capPlanePoint b p).2 ≤ -(27 * c / 8) ∧
        -w ≤ side b * (capPlanePoint b p).2 := by
      rw [hζ]
      constructor <;> nlinarith
    have hx : (capPlanePoint b p).1 ^ 2 = 4 / 25 := (hu _ hm).2
    have hin : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1 := by
      have : (capPlanePoint b p).2 ^ 2 = (side b * (capPlanePoint b p).2) ^ 2 := by
        rw [mul_pow, sq (side b), hsd, _root_.one_mul]
      rw [this, hx]
      nlinarith
    obtain ⟨k, hk, hD⟩ := fderiv_squashColumn_vertical hd.profile (show 0 < 3 * c / 4 by linarith) b
      (p := p) (by linarith)
    refine mem_iUnion.2 ⟨b, (p, ((0 : ℝ), d₂ / k), Z), ⟨?_, ⟨hin, hz.2⟩, fun h => ?_⟩, ?_⟩
    · refine ((hlow b).symm.subset ⟨⟨rfl, ?_⟩, ?_⟩).1
      · exact hcase.imp (fun ⟨a, b, c⟩ => ⟨a, div_neg_of_neg_of_pos b hk, c⟩)
          fun ⟨a, b, c⟩ => ⟨a, div_pos b hk, c⟩
      · exact ⟨by linarith, by linarith⟩
    · rw [h.1] at hx
      norm_num at hx
    · show (squashColumn S (3 * c / 4) b p, fderiv ℝ (squashColumn S (3 * c / 4) b) p
        ((0 : ℝ), d₂ / k), Z) = _
      rw [hd.squashColumn_of_le b hin hz.1, hD, hζ, mul_div_cancel₀ _ hk.ne', hp]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      field_simp
      ring

omit [RightRigidCategory C] in
/-- The points of a half-disc under the depth `s` below the pole. -/
theorem mem_stub_iff {ρ : ℝ → ℝ} {τ : ℝ} (hs1 : τ * (1 - ρ (π / 2)) ≤ 1) (b : Bool)
    {p : ℝ × ℝ} (hin : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1)
    (hlow : -r < side b * (capPlanePoint b p).2) :
    ((Y.cap b ∘ capPlanePoint b) p, (0 : ℝ)) ∈ ⋃ b, (fun σ =>
        (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) '' Ico 0 (τ * (1 - ρ (π / 2))) ↔
      IsLegStub ρ τ b p := by
  have hsd : ∀ b : Bool, side b * side b = 1 := fun b => by cases b <;> simp [side]
  refine ⟨fun hz => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · obtain ⟨b', σ, hσ, he⟩ := mem_iUnion.1 hz
    obtain ⟨rfl, e⟩ := Y.cap_injective b' b (0, side b' * (1 - σ)) (capPlanePoint b p)
      ⟨by
        show (0 : ℝ) ^ 2 + (side b' * (1 - σ)) ^ 2 ≤ 1
        rw [mul_pow, sq (side b'), hsd]
        nlinarith [hσ.1, hσ.2], by
        show -r < side b' * (side b' * (1 - σ))
        rw [← _root_.mul_assoc, hsd, _root_.one_mul]
        linarith [hσ.2, hd.collar.width.1]⟩
      ⟨hin.le, hlow⟩ (congrArg Prod.fst he)
    refine ⟨(congrArg Prod.fst e).symm, ?_⟩
    rw [← e, ← _root_.mul_assoc, hsd, _root_.one_mul]
    linarith [hσ.2]
  · have hζ : side b * (capPlanePoint b p).2 ≤ 1 := by
      rw [hx] at hin
      have : (side b * (capPlanePoint b p).2) ^ 2 < 1 := by
        rw [mul_pow, sq (side b), hsd]
        linarith
      nlinarith
    refine mem_iUnion.2 ⟨b, 1 - side b * (capPlanePoint b p).2, ⟨by linarith, by linarith⟩, ?_⟩
    refine Prod.ext (congrArg (Y.cap b) (Prod.ext hx.symm ?_)) rfl
    show side b * (1 - (1 - side b * (capPlanePoint b p).2)) = _
    linear_combination (capPlanePoint b p).2 * hsd b

/-- The coupon of a field is squashed onto its moved box. -/
theorem squashRegion_poleSquare {Γ : ColumnChart X}
    (hlin : ∀ s ∈ Icc (0 : ℝ) 1, S s = 3 * c / 4 * (s - 1))
    (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * (3 * c / 4) * (p.2 - 1 / 2))))
    {ρ : ℝ → ℝ} (hρ : IsHandleRadius ρ) {q : Bool → ℝ → ℝ}
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 16)) (hcr : 27 * c / 8 < r) {g₀ : (U'ᘁ : C) ⟶ U} {a : ℝ}
    {T T' : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X)}
    (hT : T.shape = (pictureCurves ρ q a τ).shape (handleColouring ψ'.1 g₀ ψ.1))
    (hT' : T'.figure = T.figure.map (columnShift (handleHalf ρ τ)))
    (b : Bool) (x : unitSquare) :
    Y.squashRegion S κ κ' m (Y.capDraw b (poleSquare b x), 0) =
      (Γ (planeShift (handleHalf ρ τ)
        ((pictureCurves ρ q a τ).square (if b then (2 : Fin 3) else (0 : Fin 3)) x)), 0) := by
  have hc0 := hd.profile.width.1
  set g := Y.squashRegion S κ κ' m
  set lam := 3 * c / 4 with hlam
  have hlam0 : lam ≠ 0 := by rw [hlam]; linarith
  set sh := handleHalf ρ τ
  obtain ⟨hρ1, hρ2⟩ := hρ.mem (π / 2)
  have hτρ : 0 < τ * (1 - ρ (π / 2)) := mul_pos hτ.1 (sub_pos.2 hρ2)
  have hτρ1 : τ * (1 - ρ (π / 2)) ≤ 3 / 80 := by
    have := mul_le_mul hτ.2 (show 1 - ρ (π / 2) ≤ 3 / 5 by linarith) (sub_pos.2 hρ2).le
      (by norm_num : (0 : ℝ) ≤ 1 / 16)
    linarith
  have hsd : ∀ b : Bool, side b * side b = 1 := fun b => by cases b <;> simp [side]
  obtain ⟨p, hp⟩ : ∃ p, p =
      (pictureCurves ρ q a τ).square (if b then (2 : Fin 3) else (0 : Fin 3)) x := ⟨_, rfl⟩
  rw [← hp]
  have hP : capPlanePoint b p = (poleSquare b x 0, poleSquare b x 1) :=
    hp ▸ (capPlanePoint_pictureBox ρ q a τ b x).symm
  obtain ⟨⟨hx0, hx1⟩, hz0, hz1⟩ := poleSquare_bounds b x.2
  have hw := poleWidth_le b
  have hlow : 3 / 20 ≤ poleLow b := by cases b <;> norm_num [poleLow]
  have hin : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1 := by
    rw [hP]
    have e1 : (poleSquare b x 0) ^ 2 ≤ (27 / 50) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have e2 : (side b * poleSquare b x 1) ^ 2 ≤ (3 / 8) ^ 2 :=
      sq_le_sq' (by linarith) hz1
    rw [mul_pow, sq (side b), hsd, _root_.one_mul] at e2
    linarith
  obtain ⟨e1, -⟩ := squash_eq_shift hlin hlam0 (hρ.handleHalf_mem
    ⟨hτ.1, hτ.2.trans (by norm_num)⟩).1 b (p := p) (by rw [hP]; linarith) hin
    (by rw [hP, abs_lt]; constructor <;> linarith) (Or.inr (by
      rw [hP]
      show 3 * (40 / 3 * (τ * (1 - ρ (π / 2)))) < 40 / 3 * (1 - side b * poleSquare b x 1)
      linarith))
  have hmem : ((1 / 2 : ℝ), planeShift sh p) ∈ openCube := by
    obtain ⟨c', hc'⟩ : ((fun y => columnShift sh ((1 / 2 : ℝ),
        (pictureCurves ρ q a τ).square (if b then (2 : Fin 3) else (0 : Fin 3)) y)) ∘
          Subtype.val, Arrow.mk ((handleColouring ψ'.1 g₀ ψ.1).coupon
            (if b then (2 : Fin 3) else (0 : Fin 3)))) ∈ T'.figure.2 := by
      rw [hT', ← T.ofShape_eq _ hT]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    have := T'.plaque_mem_openCube c' x x.2
    rw [show T'.plaque c' x = _ from congrFun (congrArg Prod.fst hc') x] at this
    simpa [columnShift_eq, ← hp] using this
  have h1 := (hd.mfderiv_squashRegion_slice hlam0 hΓ b hin
    (by rw [hP]; linarith) (e1 ▸ Γ.rect_subset
      (openSquare_subset_columnRect ⟨hmem.1.2, hmem.2⟩))).1
  rw [hP, e1] at h1
  exact h1

omit [RightRigidCategory C] in
/-- The coupon of the handle lies on its box, which the move fixes. -/
theorem lensPoint_middle {Γ : ColumnChart X} (hc : c ≤ 4 / 27)
    (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * (3 * c / 4) * (p.2 - 1 / 2))))
    {ρ : ℝ → ℝ} (hρ : IsHandleRadius ρ) {q : Bool → ℝ → ℝ}
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 16)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (x : unitSquare) :
    lensPoint (f ∘ flatCoord) κ (a * ((x : ℝ × ℝ).1 - 1 / 2), 0,
        -(3 * c / 4 * (τ * (1 - ρ (π / 2)) * (2 * (x : ℝ × ℝ).2 - 1)))) =
      (Γ (planeShift (handleHalf ρ τ) ((pictureCurves ρ q a τ).square (1 : Fin 3) x)), 0) := by
  have hc0 := hd.profile.width.1
  set lam := 3 * c / 4 with hlam
  set sh := handleHalf ρ τ
  obtain ⟨hρ1, hρ2⟩ := hρ.mem (π / 2)
  have hτρ : 0 < τ * (1 - ρ (π / 2)) := mul_pos hτ.1 (sub_pos.2 hρ2)
  have hτρ1 : τ * (1 - ρ (π / 2)) ≤ 3 / 80 := by
    have := mul_le_mul hτ.2 (show 1 - ρ (π / 2) ≤ 3 / 5 by linarith) (sub_pos.2 hρ2).le
      (by norm_num : (0 : ℝ) ≤ 1 / 16)
    linarith
  obtain ⟨⟨h0, h1⟩, h0', h1'⟩ := x.2
  have hfix : sideWeight sh (40 * ((pictureCurves ρ q a τ).square (1 : Fin 3) x).2) = 0 := by
    refine sideWeight_middle (hρ.handleHalf_mem ⟨hτ.1, hτ.2.trans (by norm_num)⟩).1 ?_
    simp only [PlanarCurves.square, pictureCurves, gridCurves, pictureBox]
    rw [abs_le]
    have hh : 0 < sh := (hρ.handleHalf_mem ⟨hτ.1, hτ.2.trans (by norm_num)⟩).1
    constructor <;> nlinarith
  simp only [lensPoint, zero_mul, Function.comp_apply, planeShift, hfix, sub_zero, hΓ]
  refine Prod.ext (congrArg f ?_) rfl
  have hmul : |τ * (1 - ρ (π / 2)) * (2 * (x : ℝ × ℝ).2 - 1)| ≤ τ * (1 - ρ (π / 2)) := by
    rw [abs_mul, abs_of_pos hτρ]
    exact mul_le_of_le_one_right hτρ.le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [flatCoord_flatPt (show (a * ((x : ℝ × ℝ).1 - 1 / 2),
      -(lam * (τ * (1 - ρ (π / 2)) * (2 * (x : ℝ × ℝ).2 - 1)))) ∈ FlatDisc.disc by
    show _ ^ 2 + _ ^ 2 ≤ (1 : ℝ)
    have e1 : (a * ((x : ℝ × ℝ).1 - 1 / 2)) ^ 2 ≤ (1 / 2) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> nlinarith [ha.1, ha.2]
    have e2 : (-(lam * (τ * (1 - ρ (π / 2)) * (2 * (x : ℝ × ℝ).2 - 1)))) ^ 2 ≤ (1 / 2) ^ 2 := by
      obtain ⟨m1, m2⟩ := abs_le.1 hmul
      refine sq_le_sq' ?_ ?_ <;> rw [hlam] <;> nlinarith
    linarith)]
  simp only [PlanarCurves.square, pictureCurves, gridCurves, pictureBox]
  refine Prod.ext (by ring) ?_
  rw [show handleHalf ρ τ = 40 / 3 * (τ * (1 - ρ (π / 2))) from rfl]
  ring

/-- **The column join.**  The squash of the two windows without the stubs and with the coupon of
the handle is the band beyond the column and in the column a diagram with the value of the handle.
The depth `τ (1 - ρ (π / 2))` of the stubs gives that coupon the half height of the picture. -/
theorem squashed_caps {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hlin : ∀ s ∈ Icc (0 : ℝ) 1, S s = 3 * c / 4 * (s - 1)) {Γ : ColumnChart X} {w : ℝ}
    (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * (3 * c / 4) * (p.2 - 1 / 2))))
    (hdom : ∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (3 * (3 * c / 4) * (p.2 - 1 / 2)) ^ 2 < 1 →
      |3 * (3 * c / 4) * (p.2 - 1 / 2)| < r → p ∈ Γ.dom)
    (hcw : 27 * c / 8 ≤ w) (hw : w ≤ 1 / 2) (hwr : w < r) {ρ : ℝ → ℝ} {q : Bool → ℝ → ℝ}
    (hρ : IsHandleRadius ρ) (hq : ∀ b, IsLegCot b (q b)) (g₀ : (U'ᘁ : C) ⟶ U) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Ioc 0 τ₀, ∀ a ∈ Ioo (0 : ℝ) 1,
      ∃ T : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X),
        (∀ d, ∀ z ∈ unitSquare, (T.plaque d z).1 = 1 / 2 ∧
          ∃ s : ℝ, 0 < s ∧ fderiv ℝ (T.plaque d) z (0, 1) = (0, 0, s)) ∧
        T.presentedVal hθ (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) =
          (handleDrawing ψ'.1 g₀ ψ.1).presentedVal hθ (isCentred_stripEnds M.X N.X)
            (isCentred_stripEnds M.X N.X) ∧
        ∀ δ > (0 : ℝ),
        pushRead (Y.squashRegion S κ κ' m)
            (⋃ b, {z ∈ planarRibbons (Y.cap b ∘ capPlanePoint b)
                {e ∈ sideLines ρ q 0 (pictureColours M.X N.X U U') b | e.1 ∈ capWindow w b} |
              z.1 ∉ ⋃ b, (fun σ => (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) ''
                Ico 0 (τ * (1 - ρ (π / 2)))},
              ⋃ b, planarCoupons (Y.cap b ∘ capPlanePoint b)
                {((fun z : unitSquare => capSquare ρ b z),
                  bif b then Arrow.mk ψ.1 else Arrow.mk ψ'.1)}) ⊔
            (∅, {x | x.2 = Arrow.mk g₀ ∧
              IsSameCoupon (fun z : unitSquare => lensPoint (f ∘ flatCoord) κ
                (a * ((z : ℝ × ℝ).1 - 1 / 2), 0,
                  -(3 * c / 4 * (τ * (1 - ρ (π / 2)) * (2 * (z : ℝ × ℝ).2 - 1))))) x.1}) =
          (planarRibbons Γ
              {e ∈ bandLines M.X N.X (4 * w / (9 * c)) | e.1.2 ∉ Ioo (-1 : ℝ) 2}, ∅) ⊔
            Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
              (drawingColumn (stripEnds M.X N.X) (stripEnds M.X N.X) T.figure) := by
  have hc0 := hd.profile.width.1
  have hc : c ≤ 4 / 27 := by linarith
  have hcr : 27 * c / 8 < r := by linarith
  obtain ⟨τ₀, hτ₀, hshift⟩ := exists_shifted_picture (f' := ψ'.1) (g := g₀) (f := ψ.1) hθ
    hρ.toIsLineRadius hq
  refine ⟨min τ₀ (1 / 16), lt_min hτ₀ (by norm_num), fun τ hτ' a ha => ?_⟩
  have hτ : τ ∈ Ioc (0 : ℝ) (1 / 16) := ⟨hτ'.1, hτ'.2.trans (min_le_right _ _)⟩
  have hτ8 : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ.1, hτ.2.trans (by norm_num)⟩
  obtain ⟨T, hT⟩ := (pictureCurves_isGood ψ'.1 g₀ ψ.1 hρ hq ha hτ8).exists_diagram
    (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X)
  obtain ⟨T', hT', hup, hval⟩ := hshift τ ⟨hτ.1, hτ'.2.trans (min_le_left _ _)⟩ a T hT
  refine ⟨T', hup, hval.trans (presentedVal_pictureCurves_eq_handle hθ hρ hq hτ8 ha hT),
    fun δ hδ => ?_⟩
  set g := Y.squashRegion S κ κ' m
  set lam := 3 * c / 4 with hlam
  set sh := handleHalf ρ τ
  set col := pictureColours M.X N.X U U'
  set L : Bool → Set ((ℝ × ℝ) × (ℝ × ℝ) × C) := fun b =>
    {e ∈ sideLines ρ q 0 col b | e.1 ∈ capWindow w b ∧ ¬IsLegStub ρ τ b e.1}
  set Dcol : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) := {e ∈ mapLines (planeShift sh)
    (pictureLines ρ q τ col) ∪ {e ∈ moduleLines M.X N.X | e.1.2 ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2} |
      e.1 ∈ columnSlice}
  have hlines := hd.iUnion_squashed_lines hρ hlin hcw hw hq hτ hT
  refine Prod.ext ?_ ?_
  · show (pushRead g _).1 ∪ ∅ = _ ∪ _
    have hcolumn : (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
        (drawingColumn (stripEnds M.X N.X) (stripEnds M.X N.X) T'.figure)).1 =
          planarRibbons Γ Dcol := by
      rw [← image_columnMap_spaceRibbons Γ hδ
        (fun e he => Γ.rect_subset (columnSlice_subset he.2)) (F := (∅ : Set _))]
      refine congrArg (image _) ?_
      rw [drawingColumn_map_columnShift hT'
        (strandFigure_of_shape (fun _ => rfl) hT : T.strandFigure = spaceRibbons _)]
      refine Set.ext fun z => ⟨fun ⟨⟨e, he, β, hβ, l, hz⟩, hz'⟩ => ?_, ?_⟩
      · subst hz
        exact ⟨e, ⟨he, snd_mem_columnSlice hz'⟩, β, hβ, l, rfl⟩
      · rintro ⟨e, ⟨he, hs⟩, β, hβ, l, rfl⟩
        exact ⟨⟨e, he, β, hβ, l, rfl⟩, ⟨⟨by norm_num, by norm_num⟩, hs.1⟩, hs.2⟩
    have hstubs : ∀ b, {z ∈ planarRibbons (Y.cap b ∘ capPlanePoint b)
        {e ∈ sideLines ρ q 0 col b | e.1 ∈ capWindow w b} |
          z.1 ∉ ⋃ b, (fun σ => (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) ''
            Ico 0 (τ * (1 - ρ (π / 2)))} =
        planarRibbons (Y.cap b ∘ capPlanePoint b) (L b) := by
      have h1 : τ * (1 - ρ (π / 2)) ≤ 1 := by
        nlinarith [hτ.1, hτ.2, (hρ.mem (π / 2)).1, (hρ.mem (π / 2)).2]
      intro b
      refine Set.ext fun z => ⟨fun ⟨⟨e, ⟨he, hwin⟩, β, hβ, l, hz⟩, hK⟩ => ?_, ?_⟩
      · subst hz
        exact ⟨e, ⟨he, hwin, fun hst => hK ((hd.mem_stub_iff h1 b hwin.1
          (by linarith [hwin.2])).2 hst)⟩, β, hβ, l, rfl⟩
      · rintro ⟨e, ⟨he, hwin, hst⟩, β, hβ, l, rfl⟩
        exact ⟨⟨e, ⟨he, hwin⟩, β, hβ, l, rfl⟩,
          fun hK => hst ((hd.mem_stub_iff h1 b hwin.1 (by linarith [hwin.2])).1 hK)⟩
    have hpush : ∀ b (F : Set _), (pushRead g (planarRibbons (Y.cap b ∘ capPlanePoint b) (L b),
        F)).1 = planarRibbons Γ (mapLines (squashColumn S lam b) (L b)) := fun b F =>
      hd.pushRead_planarRibbons (by rw [hlam]; linarith) hΓ b (fun e he =>
        ⟨he.2.1.1, by linarith [he.2.1.2], hd.squashColumn_mem_dom hc hdom hcw hwr b he.2.1⟩) F
    rw [union_empty, hcolumn, ← planarRibbons_union, ← hlines, iUnion_congr hstubs]
    refine (image_iUnion.trans (iUnion_congr fun b => hpush b ∅)).trans (Set.ext fun z => ?_)
    exact ⟨fun hz => let ⟨b, e, hb, hr⟩ := mem_iUnion.1 hz; ⟨e, mem_iUnion.2 ⟨b, hb⟩, hr⟩,
      fun ⟨e, he, hr⟩ => let ⟨b, hb⟩ := mem_iUnion.1 he; mem_iUnion.2 ⟨b, e, hb, hr⟩⟩
  · have hbox : ∀ b, (fun z : unitSquare =>
        g ((Y.cap b ∘ capPlanePoint b) (capSquare ρ b z), 0)) = fun z : unitSquare =>
          (Γ (planeShift sh ((pictureCurves ρ q a τ).square
            (if b then (2 : Fin 3) else (0 : Fin 3)) z)), (0 : ℝ)) := fun b => funext fun z => by
      rw [← hd.squashRegion_poleSquare hlin hΓ hρ hτ hcr hT hT' b z, Function.comp_apply,
        capSquare_eq ρ q a τ b, ← capPlanePoint_pictureBox ρ q a τ b z]
      rfl
    have hmid := fun x => hd.lensPoint_middle (q := q) hc hΓ hρ hτ ha x
    show _ ∪ _ = ∅ ∪ _
    rw [empty_union, image_coupons_shifted Γ hT hT']
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro (⟨x₀, hx₀, rfl⟩ | ⟨hx, hs⟩)
      · obtain ⟨b, β, rfl, hc', hs⟩ := mem_iUnion.1 hx₀
        refine ⟨if b then (2 : Fin 3) else (0 : Fin 3), ?_, ?_⟩
        · cases b <;> exact hc'
        · exact hbox b ▸ hs.comp_left g
      · exact ⟨1, hx, funext hmid ▸ hs⟩
    · rintro ⟨i, hx, hs⟩
      have hcap : ∀ b : Bool, i = (if b then (2 : Fin 3) else (0 : Fin 3)) →
          x.2 = (bif b then Arrow.mk ψ.1 else Arrow.mk ψ'.1) →
          x ∈ (fun x : (unitSquare → Y.sheet.carrier × ℝ) × Arrow C => (g ∘ x.1, x.2)) ''
            ⋃ b, planarCoupons (Y.cap b ∘ capPlanePoint b)
              {((fun z : unitSquare => capSquare ρ b z),
                bif b then Arrow.mk ψ.1 else Arrow.mk ψ'.1)} := by
        rintro b rfl hb
        obtain ⟨σ, hσ, hσ'⟩ := (hbox b).symm ▸ hs
        exact ⟨((fun z : unitSquare =>
            ((Y.cap b ∘ capPlanePoint b) (capSquare ρ b z), (0 : ℝ))) ∘ ⇑σ, x.2),
          mem_iUnion.2 ⟨b, _, rfl, hb, σ, fun _ => rfl, hσ'⟩,
          Prod.ext (funext fun z => (hσ z).symm) rfl⟩
      fin_cases i
      · exact Or.inl (hcap false rfl hx)
      · exact Or.inr ⟨hx, (funext hmid).symm ▸ hs⟩
      · exact Or.inl (hcap true rfl hx)

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
