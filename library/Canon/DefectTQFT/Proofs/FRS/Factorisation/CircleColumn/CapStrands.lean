/-
The ribbons of a glued filling of a cut sheet inside the tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapLine
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapStrandFigure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.CapLoop
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure

/-!
# The ribbons in the tube

Inside the tube of radius one the folded filling of a cut sheet has the ribbons of the picture of
the two caps: the loop, the line to the band and the columns, these up to what is absorbed over
the centres of the caps.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.capStrands_inside`: the ribbons inside.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Manifold Real
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- The loop in a window has its period. -/
theorem windowLoop_periodic (b : Bool) (c o : ℝ) {T t : ℝ}
    (e : CapPiece.loop T = CapPiece.loop t) :
    windowPlace b c o (CapPiece.loop T) = windowPlace b c o (CapPiece.loop t) ∧
      deriv (fun u => windowPlace b c o (CapPiece.loop u)) T =
        deriv (fun u => windowPlace b c o (CapPiece.loop u)) t := by
  refine ⟨by rw [e], ?_⟩
  obtain ⟨q, rfl⟩ := CapPiece.loop_eq_loop_iff.1 e
  have h : (fun u => (fun v => windowPlace b c o (CapPiece.loop v)) (u + q * (2 * π))) =
      fun u => windowPlace b c o (CapPiece.loop u) := funext fun u => by
    simp only [(CapPiece.loop_add_int_mul u q).1]
  conv_lhs => rw [← h]
  exact deriv_comp_add_const (fun v => windowPlace b c o (CapPiece.loop v)) (q * (2 * π)) T

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- A ribbon along the loop in one sense is in the loop of the window. -/
theorem mem_windowLoop_of_sign {b : Bool} {c o σ : ℝ} {S : Set Plane} {X : C} (hσ : σ * σ = 1)
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (h : w ∈ (curveFigureOn {t | CapPiece.loop t ∉ S ∧ 0 < σ * CapPiece.loopVel t 1}
      (fun t => windowPlace b c o (CapPiece.loop t)) (fun _ => windowFraming b) σ X).1) :
    w ∈ (windowLoop b c o S X).1 := by
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := h
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · exact Or.inl ⟨t, ⟨h1, by linarith⟩, h3⟩
  · exact Or.inr ⟨t, ⟨h1, by linarith⟩, h3⟩

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- A point of the loop of a window runs in one sense. -/
theorem exists_sign_of_mem_windowLoop {b : Bool} {c o : ℝ} {S : Set Plane} {X : C}
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : w ∈ (windowLoop b c o S X).1) :
    ∃ σ, σ * σ = 1 ∧
      w ∈ (curveFigureOn {t | CapPiece.loop t ∉ S ∧ 0 < σ * CapPiece.loopVel t 1}
        (fun t => windowPlace b c o (CapPiece.loop t)) (fun _ => windowFraming b) σ X).1 := by
  rcases h with ⟨t, ⟨h1, h2⟩, h3⟩ | ⟨t, ⟨h1, h2⟩, h3⟩
  · exact ⟨1, one_mul 1, t, ⟨h1, by linarith⟩, h3⟩
  · exact ⟨-1, by norm_num, t, ⟨h1, by linarith⟩, h3⟩

/-- The ribbons of the picture in the cap `c`. -/
def capPictureStrands (Y : CircleCut X f ε i j i' j' φ φ') (l s₀ s : ℝ) (c : Bool) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  (windowLoop c (l / 16) 0
      ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f) A).1 ∪
    (windowLine c (l / 16) 0 (Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
    ⋃ above, (curveFigureOn (columnTimes s) (columnStrand c above l s₀)
      (columnFraming c above s₀) 1 (BandFill.columnColour Y c above)).1

namespace CircleCut

variable {Y : CircleCut X f ε i j i' j' φ φ'} {D' : Double Y.sheet}

/-- The ribbons of the picture of a sheet that is cut are those of its two caps. -/
theorem fieldPicture_fst (h : (i'ᘁ : C) ⟶ i) (l s₀ s δ : ℝ)
    (W : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) :
    (fieldPicture A φ.1 φ'.1 h l s₀ s δ ⊔ (∅, W)).1 =
      capPictureStrands Y l s₀ s true ∪ capPictureStrands Y l s₀ s false := by
  have key : ∀ (c : Bool) {U V : C} (χ : (U ⊗ A) ⊗ V ⟶ A),
      U = BandFill.columnColour Y c true → V = BandFill.columnColour Y c false →
      (capPicture A c χ l s₀ s).1 = capPictureStrands Y l s₀ s c := by
    rintro c U V χ rfl rfl
    show _ ∪ _ ∪ _ ∪ _ ∪ ∅ = _
    rw [capPictureStrands, union_empty, union_assoc]
    exact congrArg _ (union_eq_iUnion.trans (iUnion_congr fun b => by cases b <;> rfl))
  show _ ∪ _ ∪ ∅ ∪ ∅ = _
  rw [union_empty, union_empty, key true φ.1 Y.upper_field.1.symm Y.upper_field.2.1.symm,
    key false φ'.1 Y.lower_field.1.symm Y.lower_field.2.1.symm]

/-- What is absorbed lies over the poles at the levels near the ends. -/
theorem IsFoldedData.mem_absorbed_iff {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ}
    {e₂ : j ≅ j'ᘁ} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {e' : W'.carrier → Y.sheet.carrier × ℝ} (he' : D'.IsConnectingManifold W' e')
    {d : ℝ} (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      e' (W'.outCollar (halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    {s : ℝ} (hsd : s ≤ d) (z : W'.carrier) :
    z ∈ W'.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres} ↔
      ∃ c b, ∃ σ ∈ Ico 0 s,
        e' z = (Y.cap c (pole c), side b * ((1 - σ) * √(D'.height (Y.cap c (pole c))))) := by
  obtain ⟨hnum, hcap, -⟩ := hH
  have hmem : ∀ c, pole c ∈ hemisphere c := fun c =>
    ⟨by cases c <;> simp [pole, roundSphere], by cases c <;> simp [pole]⟩
  have hflip : ∀ c : Bool, ((pole c).1, -(pole c).2.1, (pole c).2.2) = pole c := fun c => by
    cases c <;> simp [pole]
  have hincl : ∀ (c b : Bool),
      D'.incl (P.cap (Fin.cast hnum.symm (if b then 0 else 1)) c (pole c)) =
        (Y.cap c (pole c), side b * √(D'.height (Y.cap c (pole c)))) := fun c b => by
    obtain ⟨h0, h1⟩ := hcap c _ (hmem c)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [h1, hflip]
      simp [side]
    · rw [h0]
      simp [side]
  have hev : ∀ c b, ∀ σ ∈ Ico 0 s,
      e' (W'.outCollar (halfLineMk σ, P.cap (Fin.cast hnum.symm (if b then 0 else 1)) c (pole c))) =
        (Y.cap c (pole c), side b * ((1 - σ) * √(D'.height (Y.cap c (pole c))))) := by
    intro c b σ hσ
    rw [hv σ ⟨hσ.1, hσ.2.le.trans hsd⟩ _ ⟨c, _, hmem c, by rw [hincl]⟩, hincl, mul_left_comm]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, ⟨m, c⟩, rfl⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Bool, m = Fin.cast hnum.symm (if b then 0 else 1) := by
      rcases m with ⟨_ | _ | m, hm⟩
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩, absurd hm (by omega)]
    refine ⟨c, b, halfLineCoord x, ⟨halfLineCoord_nonneg x, hx⟩, ?_⟩
    have h := hev c b _ ⟨halfLineCoord_nonneg x, hx⟩
    rwa [show halfLineMk (halfLineCoord x) = x from halfLine_ext
      (by rw [halfLineCoord_mk, max_eq_left (halfLineCoord_nonneg x)])] at h
  · rintro ⟨c, b, σ, hσ, e⟩
    refine ⟨(halfLineMk σ, P.cap (Fin.cast hnum.symm (if b then 0 else 1)) c (pole c)), ⟨?_,
      ⟨(_, c), rfl⟩⟩, he'.injective ((hev c b σ hσ).trans e.symm)⟩
    show halfLineCoord (halfLineMk σ) < s
    rw [halfLineCoord_mk, max_eq_left hσ.1]
    exact hσ.2

omit [RightRigidCategory C] in
/-- A point of a column is absorbed exactly outside the times of the picture. -/
theorem column_absorbed_iff {l s₀ s : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hl' : l ≤ 1 / 32) (hs : s ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (c above : Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ c' b, ∃ σ ∈ Ico 0 s,
        CircleColumn.columnLift D'.height (Y.capFrame l c ∘ CapPiece.fieldMap) above s₀ t =
          (Y.cap c' (pole c'), side b * ((1 - σ) * √(D'.height (Y.cap c' (pole c')))))) ↔
      t ∉ columnTimes s := by
  have h0 : (0 : Plane) ∈ CapPiece.box :=
    show (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 ∧ (0 : ℝ) ∈ Ioo (-2 : ℝ) 8 from
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hsqrt : √(1 - s) ≤ 1 := sqrt_le_one.2 (by linarith [hs.1])
  have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs₀.1], hs₀.2⟩
  have hx := CircleColumn.fieldMap_columnLevel_mem_box above hs₀' ht
  have hpos : ∀ c, 0 < √(D'.height (Y.cap c (pole c))) := fun c => by
    rw [← Y.capFrame_zero l c]
    exact sqrt_pos.2 (D'.height_pos (Y.capFrame_mem_interior hε hl hl' h0))
  show _ ↔ ¬(t ∈ Icc (0 : ℝ) 1 ∧ (1 - t) ^ 2 ≤ 1 - s)
  rw [not_and, not_le]
  constructor
  · rintro ⟨c', b, σ, hσ, e⟩ -
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e1' : Y.capFrame l c (CapPiece.fieldMap (CircleColumn.columnLevel above s₀ t).1) =
        Y.capFrame l c' 0 := e1.trans (Y.capFrame_zero l c').symm
    obtain ⟨rfl, e3⟩ := (Y.capFrame_eq_iff hε hl hl' hx h0).1 e1'
    have e4 : side above * (1 - t) ^ 2 = side b * (1 - σ) := by
      refine mul_right_cancel₀ (hpos c).ne' ?_
      rw [mul_assoc (side b)]
      refine Eq.trans ?_ e2
      show _ = side above * (1 - t) ^ 2 *
        √(D'.height (Y.capFrame l c (CapPiece.fieldMap (CircleColumn.columnLevel above s₀ t).1)))
      rw [e3, Y.capFrame_zero]
    have hA := sq_nonneg (1 - t)
    cases above <;> cases b <;> simp [side] at e4 <;> nlinarith [hσ.2, hs.2]
  · intro h
    have hlt := h ht
    have hts : t ≤ s₀ := by
      by_contra hgt
      have h1 : 1 - t < √(1 - s) := by linarith [hs₀.1, not_le.1 hgt]
      nlinarith [sq_sqrt (show 0 ≤ 1 - s by linarith [hs.2]), ht.2, sqrt_nonneg (1 - s)]
    refine ⟨c, above, 1 - (1 - t) ^ 2, ⟨?_, by linarith⟩, ?_⟩
    · nlinarith [ht.1, ht.2]
    have hF : CapPiece.fieldMap (0, 0) = 0 := by
      rw [← CapPiece.fieldPlane_toPlane, show BulkPiece.toPlane (0, 0) = 0 by
        simp [BulkPiece.toPlane_apply], CapPiece.fieldPlane_zero]
    have hlev : (CircleColumn.columnLevel above s₀ t).1 = (0, 0) := by
      simp [CircleColumn.columnLevel, columnReach_of_le hs₀.2 hts]
    show (Y.capFrame l c (CapPiece.fieldMap (CircleColumn.columnLevel above s₀ t).1),
      side above * (1 - t) ^ 2 * √(D'.height (Y.capFrame l c
        (CapPiece.fieldMap (CircleColumn.columnLevel above s₀ t).1)))) = _
    rw [hlev, hF, Y.capFrame_zero, mul_assoc, sub_sub_cancel]

end CircleCut

namespace CircleColumn

variable {r : ℝ} {Y : CircleCut X f r i j i' j' φ φ'} {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

omit [RightRigidCategory C] in
/-- A ribbon of the slice along the loop, run through as `T`. -/
theorem isFoldedRibbon_loop (hf : IsCircleCollar X f r)
    (he : D.IsConnectingManifold W eX) (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
    (he' : D'.IsConnectingManifold W' eY) {b : Bool} {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32)
    {T : ℝ → ℝ} {d σ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hT : HasDerivAt T d s) (hσ : σ * σ = 1)
    (hd : 0 < d * σ) :
    IsFoldedRibbon eX S eY (fun u => (Y.capFrame l b (CapPiece.loop (T u)), (0 : ℝ)))
      (fun _ => (0, 1)) s (fun t => windowPlace b (l / 16) 0 (CapPiece.loop t))
      (fun _ => windowFraming b) σ (T s) := by
  refine isFoldedRibbon_window hf he hτ he' hl hl' (c := fun u => CapPiece.loop (T u))
    (c' := CapPiece.loop) (κ := d * σ) hs (CapPiece.loop_mem_box _)
    (CapPiece.hasDerivAt_loop _) ?_ rfl hd ?_ EventuallyEq.rfl
  · rw [mul_assoc, hσ, mul_one]
    exact (CapPiece.hasDerivAt_loop _).scomp s hT
  · rintro rfl
    simp at hσ

end CircleColumn

namespace BandFill.IsCap

variable {B : BandLayout hf D} {Y : CircleCut X f ε i j i' j' φ φ'} {D' : Double Y.sheet}
  {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} {F : BandFill B (B.cutPart Y) hc}
  {l : ℝ} {n : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l n)
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e)
  {τ : Circle × ℂ → W.carrier} (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
  (hw : B.width ≤ ε) (Sg : RT.TubeSurgery W τ) (hl : 0 < l) (hl' : l ≤ 1 / 32)
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {e' : W'.carrier → Y.sheet.carrier × ℝ}

include hF hl hl'

omit [RightRigidCategory C] in
/-- The top of the line of a cap. -/
theorem top_props (b : Bool) :
    side b * F.top b = -(√(1 - (l * (5 + CapPiece.apexHeight 1)) ^ 2) / (B.width / 2)) ∧
      l * (5 + CapPiece.apexHeight 1) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      √(1 - (l * (5 + CapPiece.apexHeight 1)) ^ 2) < 1 := by
  have hy : CapPiece.apexHeight 1 = 48 / 625 := rfl
  have hx : l * (5 + CapPiece.apexHeight 1) ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨mul_pos hl (by rw [hy]; norm_num), by rw [hy]; linarith⟩
  refine ⟨by rw [hF.top_eq, side_mul_capTop], hx, (sqrt_lt' one_pos).2 ?_⟩
  nlinarith [hx.1]

include he hτ

omit [RightRigidCategory C] in
/-- **The line of a cap near the band**, as a ribbon folded to the line of the window. -/
theorem isFoldedRibbon_line {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : side b * between (F.top b) (B.lineStop (some b)) t ≤ 3 / 8) :
    let R := CircleColumn.meridianRadius B.width
      (side (!b) * (B.width / 2 * between (F.top b) (B.lineStop (some b)) t))
    5 + CapPiece.apexHeight 1 ≤ 16 * R / l ∧
      CircleColumn.IsFoldedRibbon (Y := Y.narrow hf B.width_pos hw) (D' := D') e Sg e'
        (fun u => (((B.cutPart Y).mapCollar B.collar hc).push (F.lineSeg (some b) u), (0 : ℝ)))
        (fun _ => (0, 1)) t (fun v => windowPlace (!b) (l / 16) 0 !₂[0, v])
        (fun _ => windowFraming (!b)) 1 (16 * R / l) := by
  intro R
  obtain ⟨hr, hr1⟩ := (hf.narrow B.width_pos hw).width
  obtain ⟨htop, hx, hlt⟩ := hF.top_props hl hl' b
  set a := between (F.top b) (B.lineStop (some b)) with hadef
  set x := l * (5 + CapPiece.apexHeight 1)
  have hspan := F.between_mem_bandLineSpan (some b) ht
  have hζ' : side (!b) * (B.width / 2 * a t) = -(B.width / 2 * (side b * a t)) := by
    rw [side_not]
    ring
  have hup : side (!b) * (B.width / 2 * a t) ≤ √(1 - x ^ 2) := by
    have h1 : side b * F.top b ≤ side b * a t := hspan.1
    rw [htop, ← neg_div, div_le_iff₀ (half_pos hr)] at h1
    rw [hζ']
    linarith
  have hlo : -(3 / 16 * B.width) ≤ side (!b) * (B.width / 2 * a t) := by
    rw [hζ']
    nlinarith
  have hgap : CircleFold.gap B.width (side (!b) * (B.width / 2 * a t)) ≤ 3 / 8 := by
    refine CircleColumn.gap_le_of_band_le hr ⟨by linarith, hup.trans hlt.le⟩ (by norm_num)
      (by linarith) ?_
    rw [CircleFold.band, div_le_iff₀ hr, hζ']
    nlinarith
  refine ⟨?_, ?_⟩
  · have h := CircleColumn.meridianRadius_anti hr
      ⟨by linarith, hup.trans hlt.le⟩ ⟨by linarith [sqrt_nonneg (1 - x ^ 2)], hlt.le⟩ hup
      (hgap.trans_lt (by norm_num))
    rw [CircleColumn.meridianRadius_sqrt hr hx.1.le hx.2] at h
    rw [le_div_iff₀ hl]
    show _ ≤ 16 * R
    linarith
  · refine CircleColumn.isFoldedRibbon_meridian (Y := Y.narrow hf B.width_pos hw)
      (hf.narrow B.width_pos hw) he hτ hl (a := fun u => B.width / 2 * a u) ht
      ((hasDerivAt_between _ _ t).const_mul _) ?_ ⟨by linarith, hup.trans_lt hlt⟩
      (hgap.trans_lt (by norm_num)) ?_
    · have h : 0 < side b * (B.lineStop (some b) - F.top b) := F.lineSign_mul_pos (some b)
      rw [side_not]
      nlinarith
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_const.mul
        (contDiff_between (F.top b)
          (B.lineStop (some b))).continuous).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show side b * a t < 13 / 16 by linarith)))] with u hu hu'
      refine Prod.ext ?_ rfl
      show ((B.cutPart Y).mapCollar B.collar hc).push (F.line b (a u)) =
        Y.meridian (!b) (B.width / 2 * a u)
      rw [← congrFun (hF.line_eq b) (a u)]
      rcases le_or_gt (side b * a u) (1 / 4) with h | h
      · exact push_eq_self_of_notMem_target
          (F.line_outside b _ (F.between_mem_bandLineSpan (some b) hu) h)
      · have hio : side b * a u ∈ Ioo (1 / 4) 1 := ⟨h, lt_trans hu' (by norm_num)⟩
        rw [F.push_line_eq hio, F.line_old b _ hio, BandLayout.pushedArc]
        congr 1
        refine Manifold.collarTwist_of_notMem_range (fun hr => disjoint_left.1 B.collar_free hr
          (bandMap_mem_bandSet f B.width (q := (crossingAngle (a u), a u)) ?_)) _
        show |a u| ≤ 13 / 16
        rw [← abs_side_mul b, abs_of_pos (by linarith)]
        exact le_of_lt hu'

end BandFill.IsCap

section Inside

variable {B : BandLayout hf D} {Y : CircleCut X f ε i j i' j' φ φ'} {D' : Double Y.sheet}
  {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} {F : BandFill B (B.cutPart Y) hc}
  {l s₀ : ℝ} {n : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l n)
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e)
  {τ : Circle × ℂ → W.carrier} (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
  (hw : B.width ≤ ε) (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
  (Sg : RT.TubeSurgery W τ) (hl : 0 < l) (hl' : l ≤ 1 / 32)
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {e' : W'.carrier → Y.sheet.carrier × ℝ} (he' : D'.IsConnectingManifold W' e')
  {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (c : Bool)

include hF he hτ hh hl hl' he' hs hs₀

omit [RightRigidCategory C] in
/-- The fold takes a ribbon of a cap which is not absorbed, in the tube, to one of the picture. -/
theorem foldPoint_mem_capPictureStrands
    {z : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : CircleColumn.readPoint e' z ∈ F.capRibbons D' l s₀ c)
    (hnot : ¬ ∃ c' b, ∃ σ ∈ Ico 0 s, e' z.1 =
      (Y.cap c' (pole c'), side b * ((1 - σ) * √(D'.height (Y.cap c' (pole c'))))))
    (hin : CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' z.1 ∈ tubeBall Sg 1) :
    CircleColumn.foldPoint (CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e') z ∈
      pushPoint (tubePlace Sg) '' capPictureStrands Y l s₀ s c := by
  have hfw := hf.narrow B.width_pos hw
  rcases hz with ⟨σ, t, ht, -, a, ha, b, hb, q, hz⟩ | ⟨t, ht, -, a, ha, b, hb, q, hz⟩ |
    ⟨t, ht, -, a, ha, b, hb, q, hz⟩ | ⟨above, t, ht, -, a, ha, b, hb, q, hz⟩
  · obtain ⟨hout, hdir⟩ := CapPiece.loop_segTime_outside σ ht
    have hσ : CapPiece.segDir σ * CapPiece.segDir σ = 1 := by
      fin_cases σ <;> simp [CapPiece.segDir]
    have hR := CircleColumn.isFoldedRibbon_loop (Y := Y.narrow hf B.width_pos hw) (S := Sg) (b := c)
      hfw he hτ he' hl hl' (T := CapPiece.segTime false σ)
      (d := CapPiece.segDir σ * CapPiece.segLength false σ) ht
      (((hasDerivAt_id' t).const_mul _).const_add _ |>.congr_deriv (mul_one _)) hσ
      (by rw [mul_right_comm, hσ, one_mul]; exact CapPiece.segLength_pos false σ)
    exact image_mono (fun _ h => Or.inl (Or.inl (mem_windowLoop_of_sign hσ h)))
      (CircleColumn.foldPoint_mem_curveFigure hfw he hτ hh he' hR
        (J := {v | CapPiece.loop v ∉ ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪
          ⋃ f, fieldInside f) ∧ 0 < CapPiece.segDir σ * CapPiece.loopVel v 1})
        ⟨hout, hdir⟩ ha hb hz)
  · obtain ⟨hout, hdir⟩ := CapPiece.loop_linkTime_outside ht
    have hR := CircleColumn.isFoldedRibbon_loop (Y := Y.narrow hf B.width_pos hw) (S := Sg) (b := c)
      hfw he hτ he' hl hl' (T := CapPiece.linkTime) (σ := -1)
      (d := CapPiece.linkEnd - CapPiece.linkStart) ht
      (((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (one_mul _)) (by norm_num)
      (by linarith [CapPiece.field_times.2.1])
    exact image_mono (fun _ h => Or.inl (Or.inl (mem_windowLoop_of_sign (by norm_num) h)))
      (CircleColumn.foldPoint_mem_curveFigure hfw he hτ hh he' hR
        (J := {v | CapPiece.loop v ∉ ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪
          ⋃ f, fieldInside f) ∧ 0 < (-1 : ℝ) * CapPiece.loopVel v 1})
        ⟨hout, by linarith⟩ ha hb hz)
  · have hpt : e' z.1 = (((B.cutPart Y).mapCollar B.collar hc).push (F.lineSeg (some (!c)) t), 0) :=
      congrArg Sigma.fst hz
    set a' := between (F.top (!c)) (B.lineStop (some (!c))) t
    have hle : side (!c) * a' ≤ 9 / 25 := by
      by_contra hgt
      have hgt' := not_le.1 hgt
      have hmem := (F.mem_lineHeights_iff (some (!c)) (between_mem_uIcc ht)).2
        (show 1 / 4 < side (!c) * a' by linarith)
      obtain ⟨hio, -, h3⟩ := B.abs_of_mem_lineHeights hmem
      refine B.foldGlue_notMem_tubeBall_of_notMem_bandSet Y hw he hτ hh (a := (B.pushedArc a', 0))
        (B.pushedArc_mem_outside hmem) (fun hb' => ?_)
        (by rw [zero_pow two_ne_zero]; exact D.isBoundaryDefining.nonneg _)
        (hpt.trans (Prod.ext (F.push_line_eq hio) rfl)) hin
      have hmono : bandSet f B.width (9 / 25) ⊆ bandSet f B.width (13 / 16) :=
        image_mono fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
      rw [BandLayout.pushedArc, show B.collar.push (B.arc a') = B.arc a' from
        B.push_eq_self_of_mem_band (hmono hb')] at hb'
      obtain ⟨p, hp, hp'⟩ := hb'
      obtain ⟨e₂, -⟩ := B.eq_of_bandMap_eq (q' := (crossingAngle a', a'))
        (hp.2.trans (by norm_num)) h3 hp'
      have habs : |p.2| ≤ 9 / 25 := hp.2
      rw [show p.2 = a' from e₂, ← abs_side_mul (!c), abs_of_pos (by linarith)] at habs
      exact hgt habs
    obtain ⟨hJ, hR⟩ := hF.isFoldedRibbon_line he hτ hw Sg hl hl' (e' := e') ht
      (hle.trans (by norm_num))
    rw [Bool.not_not] at hJ hR
    exact image_mono (fun _ h => Or.inl (Or.inr h))
      (CircleColumn.foldPoint_mem_curveFigure hfw he hτ hh he' hR hJ ha hb hz)
  · have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hs₀.1, sqrt_le_one.2 (show 1 - s ≤ 1 by linarith [hs.1])], hs₀.2⟩
    have hJ : t ∈ columnTimes s := by
      by_contra h
      obtain ⟨c', b', σ, hσ, e₁⟩ := (CircleCut.column_absorbed_iff (Y := Y) (D' := D')
        hf.width.1 hl hl' hs hs₀ c above ht).2 h
      exact hnot ⟨c', b', σ, hσ, (congrArg Sigma.fst hz).trans e₁⟩
    have hone := CircleColumn.fieldMap_columnLevel_mem_box above hs₀' (right_mem_Icc.2 zero_le_one)
    simp only [CircleColumn.columnLevel, columnReach_one hs₀.2, mul_one] at hone
    have hR := CircleColumn.isFoldedRibbon_column (Y := Y.narrow hf B.width_pos hw) (S := Sg)
      (b := c) hfw he hτ he' hl hl' ht
      (CircleColumn.fieldMap_columnLevel_mem_box above hs₀' ht) hone (s := t) (by
        rcases ht.1.eq_or_lt with rfl | h
        · exact absurd hJ.2 (by norm_num; linarith [hs.1])
        · exact h)
    exact image_mono (fun _ h => Or.inr (mem_iUnion.2 ⟨above, h⟩))
      (CircleColumn.foldPoint_mem_curveFigure hfw he hτ hh he' hR hJ ha hb hz)

omit [RightRigidCategory C] in
/-- Every ribbon of the picture, in the tube, is the fold of one of the cap which is not
absorbed. -/
theorem exists_capRibbon_of_capPicture {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hwp : w ∈ capPictureStrands Y l s₀ s c) (hin : tubePlace Sg w.1 ∈ tubeBall Sg 1) :
    ∃ y ∈ F.capRibbons D' l s₀ c,
      (¬ ∃ c' b, ∃ σ ∈ Ico 0 s, y.1 =
        (Y.cap c' (pole c'), side b * ((1 - σ) * √(D'.height (Y.cap c' (pole c')))))) ∧
      ∀ z, CircleColumn.readPoint e' z = y →
        CircleColumn.foldPoint (CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e') z =
          pushPoint (tubePlace Sg) w := by
  have hfw := hf.narrow B.width_pos hw
  have h0 : (0 : Plane) ∈ CapPiece.box :=
    show (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 ∧ (0 : ℝ) ∈ Ioo (-2 : ℝ) 8 from
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hslice : ∀ {y : Y.sheet.carrier × ℝ}, y.2 = 0 → ¬ ∃ c' b, ∃ σ ∈ Ico 0 s,
      y = (Y.cap c' (pole c'), side b * ((1 - σ) * √(D'.height (Y.cap c' (pole c'))))) := by
    rintro y hy ⟨c', b, σ, hσ, rfl⟩
    rw [← Y.capFrame_zero l c'] at hy
    exact mul_ne_zero (by cases b <;> simp [side]) (mul_ne_zero (by linarith [hσ.2, hs.2])
      (sqrt_pos.2 (D'.height_pos (Y.capFrame_mem_interior hf.width.1 hl hl' h0))).ne') hy
  rcases hwp with (hwp | hwp) | hwp
  · obtain ⟨sg, hsg, t, ⟨hout, hdir⟩, a, ha, b, hb, q, rfl⟩ := exists_sign_of_mem_windowLoop hwp
    have hvel : CapPiece.loopVel t 1 ≠ 0 := fun h => by simp [h] at hdir
    have key : ∀ {T : ℝ → ℝ} {d t' : ℝ}, t' ∈ Icc (0 : ℝ) 1 → HasDerivAt T d t' →
        0 < d * CapPiece.loopVel (T t') 1 → CapPiece.loop (T t') = CapPiece.loop t →
        ∃ y ∈ ribbonPoints D'.height
            (fun u => (Y.capFrame l c (CapPiece.loop (T u)), (0 : ℝ))) (fun _ => (0, 1)) A,
          y.1.2 = 0 ∧ ∀ z, CircleColumn.readPoint e' z = y →
            CircleColumn.foldPoint
                (CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e') z =
              pushPoint (tubePlace Sg) (windowPlace c (l / 16) 0 (CapPiece.loop t),
                (a * sg) • deriv (fun v => windowPlace c (l / 16) 0 (CapPiece.loop v)) t,
                b • windowFraming c +
                  q • deriv (fun v => windowPlace c (l / 16) 0 (CapPiece.loop v)) t, A) := by
      intro T d t' ht hT hd he₁
      have hv : CapPiece.loopVel (T t') = CapPiece.loopVel t := by
        obtain ⟨q', rfl⟩ := CapPiece.loop_eq_loop_iff.1 he₁
        exact (CapPiece.loop_add_int_mul _ q').2.symm
      have hpos : 0 < d * sg := by
        rw [hv] at hd
        have h : 0 < d * sg * (CapPiece.loopVel t 1 * CapPiece.loopVel t 1) := by
          have := mul_pos hd hdir
          linarith
        exact pos_of_mul_pos_left h (mul_self_nonneg _)
      obtain ⟨y, hy, hy₁, hfold⟩ := CircleColumn.exists_ribbonPoint_of_curveFigure
        (Y := Y.narrow hf B.width_pos hw) (col := A) (a := a) (b := b) (e := q) hfw he hτ hh he'
        (CircleColumn.isFoldedRibbon_loop (Y := Y.narrow hf B.width_pos hw) (S := Sg) (b := c)
          hfw he hτ he' hl hl' ht hT hsg hpos) ht ha hb
      obtain ⟨e₁, e₂⟩ := windowLoop_periodic c (l / 16) 0 he₁
      exact ⟨y, hy, congrArg Prod.snd hy₁, fun z hz =>
        (hfold z hz).trans (congrArg _ (by rw [e₁, e₂]))⟩
    rcases CapPiece.exists_of_loop_outside hout hvel with ⟨σ, t', ht, he₁⟩ | ⟨t', ht, he₁⟩
    · obtain ⟨y, hy, hy₂, hfold⟩ := key (T := CapPiece.segTime false σ) ht
        (((hasDerivAt_id' t').const_mul _).const_add _ |>.congr_deriv (mul_one _)) (by
          rw [mul_right_comm]
          exact mul_pos (CapPiece.loop_segTime_outside σ ht).2 (CapPiece.segLength_pos false σ))
        he₁
      exact ⟨y, Or.inl ⟨σ, hy⟩, hslice hy₂, hfold⟩
    · obtain ⟨y, hy, hy₂, hfold⟩ := key (T := CapPiece.linkTime) ht
        (((hasDerivAt_id' t').mul_const _).const_add _ |>.congr_deriv (one_mul _))
        (mul_pos_of_neg_of_neg (by linarith [CapPiece.field_times.2.1])
          (CapPiece.loop_linkTime_outside ht).2) he₁
      exact ⟨y, Or.inr (Or.inl hy), hslice hy₂, hfold⟩
  · obtain ⟨T, hT, a, ha, b, hb, q, rfl⟩ := hwp
    obtain ⟨hr, hr1⟩ := hfw.width
    obtain ⟨htop, hx, -⟩ := hF.top_props hl hl' (!c)
    have hT1 : l / 16 * T ≤ 1 := by
      refine le_trans ?_ ((Complex.abs_re_le_norm _).trans (newTube_mem_tubeBall_iff.1 hin))
      simp [windowPlace]
      rw [show |side c| = 1 by cases c <;> simp [side], one_mul, ← abs_mul]
      exact le_abs_self _
    have hlT : l * (5 + CapPiece.apexHeight 1) / 16 ≤ l / 16 * T := by
      rw [div_mul_eq_mul_div]
      gcongr
      exact hT
    obtain ⟨ζ, ⟨hζ, hζ'⟩, hR⟩ := CircleColumn.exists_meridianRadius_eq hr hr1.le
      ⟨hx.1.le, hx.2⟩ ⟨hlT, hT1⟩
    set a₀ := side (!c) * (-(2 * ζ / B.width)) with ha₀
    have hside : side (!c) * a₀ = -(2 * ζ / B.width) := by
      rw [ha₀, ← mul_assoc, side_mul_self, one_mul]
    have hζeq : side c * (B.width / 2 * a₀) = ζ := by
      rw [ha₀, side_not]
      field_simp
      linear_combination ζ * side_mul_self c
    have hhi : side (!c) * a₀ ≤ 3 / 8 := by
      rw [hside, ← neg_div, div_le_iff₀ hr]
      linarith
    have hlo : side (!c) * F.top (!c) ≤ side (!c) * a₀ := by
      rw [hside, htop, neg_le_neg_iff, div_le_div_iff₀ hr (half_pos hr)]
      nlinarith
    obtain ⟨t, ht, hat⟩ := exists_between_eq (show a₀ ∈
        uIcc (F.top (!c)) (B.lineStop (some (!c))) by
      have h1 := B.height_one
      have he0 := BandFill.edge_a_mem (B := B) 0
      generalize (!c) = b' at hhi hlo
      cases b' <;> simp [side, BandLayout.lineStop] at hhi hlo ⊢ <;> rw [mem_uIcc]
      · exact Or.inr ⟨by linarith [he0.2], hlo⟩
      · exact Or.inl ⟨hlo, by linarith [h1.1]⟩)
    obtain ⟨-, hline⟩ := hF.isFoldedRibbon_line he hτ hw Sg hl hl' (e' := e') ht
      (by rw [hat]; exact hhi)
    rw [Bool.not_not] at hline
    rw [hat, hζeq, hR, show 16 * (l / 16 * T) / l = T by field_simp] at hline
    obtain ⟨y, hy, hy₁, hfold⟩ := CircleColumn.exists_ribbonPoint_of_curveFigure
      (Y := Y.narrow hf B.width_pos hw) (col := A) (a := a) (b := b) (e := q)
      hfw he hτ hh he' hline ht ha hb
    exact ⟨y, Or.inr (Or.inr (Or.inl hy)), hslice (congrArg Prod.snd hy₁), hfold⟩
  · obtain ⟨above, t, hJ, a, ha, b, hb, q, rfl⟩ := mem_iUnion.1 hwp
    have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hs₀.1, sqrt_le_one.2 (show 1 - s ≤ 1 by linarith [hs.1])], hs₀.2⟩
    have ht : t ∈ Icc (0 : ℝ) 1 := hJ.1
    have hone := CircleColumn.fieldMap_columnLevel_mem_box above hs₀' (right_mem_Icc.2 zero_le_one)
    simp only [CircleColumn.columnLevel, columnReach_one hs₀.2, mul_one] at hone
    have hR := CircleColumn.isFoldedRibbon_column (Y := Y.narrow hf B.width_pos hw) (S := Sg)
      (b := c) hfw he hτ he' hl hl' ht
      (CircleColumn.fieldMap_columnLevel_mem_box above hs₀' ht) hone (s := t) (by
        rcases ht.1.eq_or_lt with rfl | h
        · exact absurd hJ.2 (by norm_num; linarith [hs.1])
        · exact h)
    obtain ⟨y, hy, hy₁, hfold⟩ := CircleColumn.exists_ribbonPoint_of_curveFigure
      (Y := Y.narrow hf B.width_pos hw) (col := BandFill.columnColour Y c above) (a := a)
      (b := b) (e := q)
      hfw he hτ hh he' hR ht ha hb
    refine ⟨y, Or.inr (Or.inr (Or.inr ⟨above, hy⟩)), fun h => ?_, hfold⟩
    obtain ⟨c', b', σ, hσ, e₁⟩ := h
    exact (CircleCut.column_absorbed_iff hf.width.1 hl hl' hs hs₀ c above ht).1
      ⟨c', b', σ, hσ, hy₁.symm.trans e₁⟩ hJ

end Inside

variable {B : BandLayout hf D} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (Y : CircleCut X f ε i j i' j' φ φ') {D' : Double Y.sheet}

/-- **The ribbons of a glued filling in the tube are those of the picture.** -/
theorem capStrands_inside (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hw : B.width ≤ ε) (hP : (Y.sheetPart hf).toSheetPatch.Matches D D')
    {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F : BandFill B (B.cutPart Y) hc)
    (T : F.splice.NewDrawing D') {l s₀ : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32)
    {n : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l n)
    (hcols : ∀ m, (n m).2 = 0 → ∀ above r₀,
      (F.piece m).part.IsVertical (Y.bulkEquiv (Sum.inr (n m).1)) above r₀ →
      T.curve (some m) r₀ = CircleColumn.columnLift D'.height
          (Y.capFrame l (n m).1 ∘ CapPiece.fieldMap) above s₀ ∧
        T.framing (some m) r₀ = CircleColumn.columnLiftFraming D'.height
          (Y.capFrame l (n m).1 ∘ CapPiece.fieldMap) l above s₀)
    {M' : DecoratedCobordism DecoratedSurface.empty D'.surface}
    {e' : M'.toBordismB.carrier → Y.sheet.carrier × ℝ}
    (he' : D'.IsConnectingManifold M'.toBordismB e')
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (hM : HasFigureOf M' e'
      (F.splice.splicedNetwork ((Y.sheetPart hf).matches_restrict _ _ _ _ hP)
        B.chart_apart B.isFieldChart (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T))
    {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ} (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      e' (M'.toBordismB.outCollar (halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (Sg : RT.TubeSurgery M.toBordismB τ) {s δ : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hsd : s ≤ d)
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) :
    let g' := CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e'
    {z ∈ (BordismFigure.map g' ({z ∈ M'.graph.figure.1 | z.1 ∉ M'.toBordismB.outCollar ''
        {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, M'.graph.figure.2)).1 |
        z.1 ∈ tubeBall Sg 1} =
      {z ∈ (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (fieldPicture A φ.1 φ'.1 ((TensorCat.ribbonScalarDim k θ i)⁻¹ • e₁.inv) l s₀ s δ ⊔
          (∅, {((fun q : unitSquare => ((3 * π / 2 - π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2,
              δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0) : ℝ × ℝ × ℝ)),
            Arrow.mk ((TensorCat.ribbonScalarDim k θ j)⁻¹ • e₂.inv))}))).1 |
        z.1 ∈ tubeBall Sg 1} := by
  intro g'
  have hs₁ : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hM' : CircleColumn.readPoint e' '' M'.graph.figure.1 = (F.splice.splicedNetwork
      ((Y.sheetPart hf).matches_restrict _ _ _ _ hP) B.chart_apart B.isFieldChart
      (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T).strandFigure D'.height := hM
  have habs : ∀ z, z ∈ M'.toBordismB.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres} ↔
      _ := fun z => hH.mem_absorbed_iff he' hv hsd z
  show {z ∈ CircleColumn.foldPoint g' '' {z ∈ M'.graph.figure.1 | z.1 ∉ _} | z.1 ∈ tubeBall Sg 1} =
    {z ∈ pushPoint (tubePlace Sg) '' (fieldPicture A φ.1 φ'.1 _ l s₀ s δ ⊔ (∅, _)).1 |
      z.1 ∈ tubeBall Sg 1}
  rw [CircleCut.fieldPicture_fst]
  ext w
  constructor
  · rintro ⟨⟨z, ⟨hz, hnot⟩, rfl⟩, hball⟩
    refine ⟨?_, hball⟩
    rcases hF.strandFigure_inside h hP T hl hl' hcols (hM'.subset (mem_image_of_mem _ hz)) with
      ⟨c, hc'⟩ | ⟨a, ha, hband, hta, hpt⟩
    · obtain ⟨w₀, hw₀, e₀⟩ := foldPoint_mem_capPictureStrands hF he hτ hw hh Sg hl hl' he' hs₁ hs₀
        c hc' (fun h => hnot ((habs _).2 h)) hball
      exact ⟨w₀, by cases c <;> [exact Or.inr hw₀; exact Or.inl hw₀], e₀⟩
    · exact absurd hball
        (B.foldGlue_notMem_tubeBall_of_notMem_bandSet Y hw he hτ hh ha hband hta hpt)
  · rintro ⟨⟨w₀, hw₀, rfl⟩, hball⟩
    obtain ⟨c, hc'⟩ : ∃ c, w₀ ∈ capPictureStrands Y l s₀ s c := by
      rcases hw₀ with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩]
    obtain ⟨y, hy, hnot, hfold⟩ :=
      exists_capRibbon_of_capPicture hF he hτ hw hh Sg hl hl' he' hs₁ hs₀ c hc' hball
    obtain ⟨z, hz, rfl⟩ := hM'.symm.subset (hF.capRibbons_subset h hP T hl hl' hcols c hy)
    exact ⟨⟨z, ⟨hz, fun h => hnot ((habs _).1 h)⟩, hfold z rfl⟩, hball⟩

end DefectTQFT.FRS

end
