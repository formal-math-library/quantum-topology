/-
The middle band of the handle in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Handle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Pieces
import Canon.Lemmas.LatticeConjectures.Skein.Loop.StraightCoupon

/-!
# The middle band of the handle

Between the heights `18` and `22` (in fortieths) the handle shows its middle coupon with two
straight legs, one of them running downwards out of the bottom base. The piece there is drawn
directly, and its value is the colour of the coupon.

## Main results

* `DefectTQFT.FrobeniusNetwork.isPiece_of_mem_figure`: a piece from the figures.
* `DefectTQFT.FRS.exists_handleMiddle`: the piece and its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open DefectTQFT.FrobeniusNetwork (IsPiece scaleHeight planarValue)
open scoped ContDiff

universe v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y B B' : Boundary C} {T : Diagram X Y} {D : Diagram B B'} {a b : ℝ}

/-- A piece, from the figures: the ribbons are the stretched ones between the heights, and the
coupons are the stretched coupons that meet them. -/
theorem isPiece_of_mem_figure
    (h₁ : ∀ z, z ∈ T.figure.1 ↔ ∃ z₀ ∈ D.figure.1, z₀.1.2.2 ∈ Icc a b ∧
      z = (scaleHeight a b z₀.1, slabDeriv a b z₀.2.1, slabDeriv a b z₀.2.2.1, z₀.2.2.2))
    (h₂ : ∀ w, w ∈ T.figure.2 ↔ ∃ w₀ ∈ D.figure.2, (∃ q, (w₀.1 q).2.2 ∈ Icc a b) ∧
      w = (scaleHeight a b ∘ w₀.1, w₀.2)) :
    IsPiece T D a b := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [SurfaceFigure.slabPart, SurfaceFigure.mapSpace, SurfaceFigure.inside, mem_image,
      mem_ofPred_eq, spaceMapDeriv_slabMap]
    constructor
    · rintro ⟨z', hz', rfl⟩
      obtain ⟨z₀, hz₀, hab, rfl⟩ := (h₁ z').1 hz'
      exact ⟨_, ⟨⟨z₀, hz₀, rfl⟩, mem_univ _, hab⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z₀, hz₀, rfl⟩, -, hab⟩, rfl⟩
      exact ⟨_, (h₁ _).2 ⟨z₀, hz₀, hab, rfl⟩, rfl⟩
  · simp only [SurfaceFigure.slabPart, SurfaceFigure.mapSpace, SurfaceFigure.inside, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨w', hw', rfl⟩
      obtain ⟨w₀, hw₀, ⟨q, hab⟩, rfl⟩ := (h₂ w').1 hw'
      exact ⟨_, ⟨⟨w₀, hw₀, rfl⟩, _, ⟨q, rfl⟩, mem_univ _, hab⟩, rfl⟩
    · rintro ⟨_, ⟨⟨w₀, hw₀, rfl⟩, _, ⟨q, rfl⟩, -, hab⟩, rfl⟩
      exact ⟨_, (h₂ _).2 ⟨w₀, hw₀, ⟨q, hab⟩, rfl⟩, rfl⟩

end DefectTQFT.FrobeniusNetwork

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N U U' : C} (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N)

/-- The handle is flat. -/
theorem handleDrawing_isFlat : (handleDrawing f' h f).IsFlat :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The graph of the middle band: the leg below runs downwards. -/
def middleGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir := ![false, true]
  annular _ := false
  legs _ top := bif top then [(1, false)] else [(0, true)]
  legs_nodup := by decide
  legs_disjoint c top c' top' hne b hb hb' := by
    have key : ∀ (c : Fin 1) top (c' : Fin 1) top', (c, top) ≠ (c', top') →
        ∀ b ∈ (bif top then [((1 : Fin 2), false)] else [((0 : Fin 2), true)]),
          b ∉ (bif top' then [((1 : Fin 2), false)] else [((0 : Fin 2), true)]) := by decide
    exact key c top c' top' hne b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

/-- The colours of the middle band. -/
def middleColouring : middleGraph.Colouring C where
  ribbon := ![U', U]
  coupon _ := h

/-- The heights along the legs of the middle band. -/
def middleHeight : Fin 2 → ℝ → ℝ
  | 0 => quadHeight 0 10 0
  | 1 => quadHeight 30 10 0

/-- The curves and square of the middle band, stretched to the square. -/
def middleCurves : PlanarCurves middleGraph :=
  gridCurves middleGraph (fun _ _ => 20) middleHeight fun _ => ⟨18, 10, 4, 20⟩

theorem middle_isFree_iff (b : Fin 2 × Bool) :
    middleGraph.IsFree b ↔ b = (0, false) ∨ b = (1, true) := by
  have key : ∀ b : Fin 2 × Bool, (∀ (_ : Fin 1) (top : Bool),
      b ∉ (bif top then [((1 : Fin 2), false)] else [((0 : Fin 2), true)])) ↔
      b = (0, false) ∨ b = (1, true) := by decide
  exact (and_iff_right rfl).trans (key b)

/-- **The middle band is a diagram** between two rows with one point at the middle. -/
theorem middleCurves_isGood {P Q : Boundary C}
    (hP : P.pointList = [((1 / 2, 1 / 2), (1, 0), U', false)])
    (hQ : Q.pointList = [((1 / 2, 1 / 2), (1, 0), U, true)]) :
    middleCurves.IsGood (middleColouring h) P Q := by
  have hPQ : ∀ top : Bool, ∀ a, a ∈ (if top then Q else P).pts ↔
      a = (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)),
        if top then (U, true) else (U', false)) := by
    intro top a
    cases top
    · simp [← Boundary.mem_pointList, hP]
    · simp [← Boundary.mem_pointList, hQ]
  have hw : ∀ r, ContDiff ℝ ∞ (middleHeight r) := fun r => by
    fin_cases r <;> exact contDiff_quadHeight _ _ _
  refine isGood_gridCurves (fun _ => rfl) (fun _ => contDiff_const) hw (fun r s _ h0 => ?_)
    (fun r r' s hs s' hs' _ e => ?_) (fun _ => by norm_num) (fun c c' hne => ?_)
    (fun r c s hs _ hv => ?_) ?_ (fun r s hs => ?_) ?_ ?_
  · exfalso
    fin_cases r <;> simp [middleHeight, deriv_quadHeight] at h0
  · fin_cases r <;> fin_cases r' <;> simp [middleHeight, quadHeight] at e ⊢ <;>
      linarith [hs.1, hs.2, hs'.1, hs'.2]
  · exact absurd (Subsingleton.elim (α := Fin 1) c c') hne
  · fin_cases r <;> simp [middleHeight, quadHeight] at hv
    · exact ⟨true, false, List.mem_cons_self, by simp [level]; linarith [hs.2],
        by simp [level, middleHeight, quadHeight, GridBox.base]; linarith [hs.2]⟩
    · exact ⟨false, true, List.mem_cons_self, by simp [level]; linarith [hs.1],
        by simp [level, middleHeight, quadHeight, GridBox.base]; linarith [hs.1]⟩
  · show ∀ (c : Fin 1) (top : Bool), _
    intro c top
    cases top
    all_goals
      refine ⟨[20], List.Pairwise.sortedLT (by simp), by norm_num, .cons ⟨rfl, ?_, ?_⟩ .nil⟩ <;>
        norm_num [GridBox.base, level, outward, middleHeight, deriv_quadHeight] <;>
        norm_num [quadHeight]
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    fin_cases r
    · rcases hs.1.eq_or_lt with h0 | h0
      · exact Or.inr ⟨false, (middle_isFree_iff _).2 (Or.inl rfl), h0.symm⟩
      · exact Or.inl ⟨by simp [middleHeight, quadHeight]; linarith,
          by simp [middleHeight, quadHeight]; linarith [hs.2]⟩
    · rcases hs.2.eq_or_lt with h1 | h1
      · exact Or.inr ⟨true, (middle_isFree_iff _).2 (Or.inr rfl), h1⟩
      · exact Or.inl ⟨by simp [middleHeight, quadHeight]; linarith [hs.1],
          by simp [middleHeight, quadHeight]; linarith⟩
  · intro b hb
    rcases (middle_isFree_iff b).1 hb with rfl | rfl
    · refine ⟨false, _, (hPQ false _).2 rfl, rfl, rfl, ?_, ?_, Filter.Eventually.of_forall
        fun _ => ?_⟩ <;> norm_num [middleHeight, quadHeight, level]
    · refine ⟨true, _, (hPQ true _).2 rfl, rfl, rfl, ?_, ?_, Filter.Eventually.of_forall
        fun _ => ?_⟩ <;> norm_num [middleHeight, quadHeight, level]
  · intro top a ha
    obtain rfl := (hPQ top a).1 ha
    cases top
    · refine ⟨((0 : Fin 2), false), (middle_isFree_iff _).2 (Or.inl rfl), ?_, ?_⟩ <;>
        norm_num [middleHeight, quadHeight, level]
    · refine ⟨((1 : Fin 2), true), (middle_isFree_iff _).2 (Or.inr rfl), ?_, ?_⟩ <;>
        norm_num [middleHeight, quadHeight, level]

/-- The velocity of a straight curve in the plane of the centres. -/
theorem deriv_vertical (u a b c s : ℝ) :
    deriv (fun s => ((1 / 2 : ℝ), u, quadHeight a b c s / 40)) s =
      (0, 0, (b + 2 * c * s) / 40) := by
  have h : HasDerivAt (quadHeight a b c) (b + 2 * c * s) s :=
    deriv_quadHeight a b c s ▸
      ((contDiff_quadHeight a b c).differentiable (by simp) s).hasDerivAt
  exact ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    ((hasDerivAt_const s u).prodMk (h.div_const 40))).deriv

/-- The lower arc of the handle near the middle coupon. -/
theorem handle_lower_middle {s : ℝ} (hs : s < 1 / 30) :
    (handleDrawing f' h f).strand (1 : Fin 6) s =
        ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 19 (-40) 29 s / 40) ∧
      deriv ((handleDrawing f' h f).strand (1 : Fin 6)) s = (0, 0, (-40 + 2 * 29 * s) / 40) := by
  have key : ∀ u < (1 / 30 : ℝ), (handleDrawing f' h f).strand (1 : Fin 6) u =
      ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 19 (-40) 29 u / 40) := fun u hu => by
    show ((1 / 2 : ℝ), handleAcross 1 u / 40, handleHeight 1 u / 40) = _
    simp only [handleAcross, handleHeight,
      smoothStep_of_le (a := (1 / 30 : ℝ)) (b := 1 / 16) (by norm_num) hu.le,
      smoothStep_of_le (a := (20 / 29 - 1 / 10 : ℝ)) (b := 20 / 29 + 1 / 10) (t := u)
        (by norm_num) (by linarith)]
    norm_num
  exact ⟨key s hs, (Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds hs).mono key)).trans
    (deriv_vertical _ _ _ _ s)⟩

/-- The upper arc of the handle near the middle coupon. -/
theorem handle_upper_middle {s : ℝ} (hs : s < 1 / 6) :
    (handleDrawing f' h f).strand (3 : Fin 6) s =
        ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 21 7 0 s / 40) ∧
      deriv ((handleDrawing f' h f).strand (3 : Fin 6)) s = (0, 0, (7 + 2 * 0 * s) / 40) := by
  have key : ∀ u < (1 / 6 : ℝ), (handleDrawing f' h f).strand (3 : Fin 6) u =
      ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 21 7 0 u / 40) := fun u hu => by
    show ((1 / 2 : ℝ), handleAcross 3 u / 40, handleHeight 3 u / 40) = _
    simp only [handleAcross, handleHeight,
      smoothStep_of_le (a := (1 / 6 : ℝ)) (b := 2 / 5) (by norm_num) hu.le]
    norm_num
  exact ⟨key s hs, (Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds hs).mono key)).trans
    (deriv_vertical _ _ _ _ s)⟩

/-- The stretching of the middle band. -/
theorem scaleHeight_middle (x y v : ℝ) :
    scaleHeight (18 / 40) (22 / 40) (x, y, v / 40) = (x, y, (v - 18) / 4) := by
  simp only [scaleHeight, Prod.mk.injEq, true_and]
  ring

/-- The stretched velocities of the middle band. -/
theorem slabDeriv_middle (x y v : ℝ) :
    slabDeriv (18 / 40) (22 / 40) (x, y, v) = (x, y, 10 * v) := by
  simp only [slabDeriv_apply, Prod.mk.injEq, true_and]
  ring

/-- **The piece of the handle in the middle band**, with the colour of its coupon as value. -/
theorem exists_handleMiddle [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {P Q : Boundary C} (hPc : P.IsCentred)
    (hQc : Q.IsCentred) (hP : P.pointList = [((1 / 2, 1 / 2), (1, 0), U', false)])
    (hQ : Q.pointList = [((1 / 2, 1 / 2), (1, 0), U, true)]) :
    ∃ E : Diagram P Q, IsPiece E (handleDrawing f' h f) (18 / 40) (22 / 40) ∧
      Arrow.mk (E.presentedVal hθ hPc hQc) = Arrow.mk h := by
  obtain ⟨E₀, hE₀⟩ := (middleCurves_isGood h hP hQ).exists_diagram hPc hQc
  set D := handleDrawing f' h f
  have hlevel : ∀ v : ℝ, v / 40 ∈ Icc (18 / 40 : ℝ) (22 / 40) ↔ v ∈ Icc (18 : ℝ) 22 := fun v => by
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  refine ⟨E₀.ofShape _ hE₀, DefectTQFT.FrobeniusNetwork.isPiece_of_mem_figure (fun z => ?_)
    (fun w => ?_), ?_⟩
  · constructor
    · rintro ⟨r, σ, hσ, x, hx, y, hy, w, rfl⟩
      simp only [mem_Icc] at hσ
      fin_cases r
      · -- the leg below is a part of the arc that leaves the coupon downwards
        obtain ⟨s, hs, hv⟩ : ∃ s ∈ Icc (0 : ℝ) (1 / 30), quadHeight 19 (-40) 29 s = 18 + σ :=
          intermediate_value_Icc' (by norm_num) (contDiff_quadHeight _ _ _).continuous.continuousOn
            (show 18 + σ ∈ Icc (quadHeight 19 (-40) 29 (1 / 30)) (quadHeight 19 (-40) 29 0) by
              norm_num [quadHeight]; constructor <;> linarith)
        have hs' : s < 1 / 30 := hs.2.lt_of_ne fun e => by
          subst e
          norm_num [quadHeight] at hv
          linarith
        obtain ⟨hpt, hd⟩ := handle_lower_middle f' h f hs'
        have hk : 0 < 40 - 58 * s := by linarith
        refine ⟨_, ⟨(1 : Fin 6), s, ⟨hs.1, by linarith⟩, x / (40 - 58 * s), div_pos hx hk,
          y, hy, -w / (40 - 58 * s), rfl⟩, ?_, ?_⟩
        · show (D.strand (1 : Fin 6) s).2.2 ∈ _
          rw [hpt, hlevel, hv]
          constructor <;> linarith
        · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
          · show ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 0 10 0 σ / 40) =
              scaleHeight (18 / 40) (22 / 40) (D.strand (1 : Fin 6) s)
            rw [hpt, scaleHeight_middle, hv]
            simp only [quadHeight, Prod.mk.injEq, true_and]
            ring
          · show (x * outward false) • deriv (fun u => ((1 / 2 : ℝ), (20 : ℝ) / 40,
                quadHeight 0 10 0 u / 40)) σ = slabDeriv (18 / 40) (22 / 40)
              ((x / (40 - 58 * s) * outward true) • deriv (D.strand (1 : Fin 6)) s)
            rw [deriv_vertical, hd, map_smul, slabDeriv_middle]
            simp [outward]
            field_simp
            ring
          · show y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • deriv (fun u => ((1 / 2 : ℝ), (20 : ℝ) / 40,
                quadHeight 0 10 0 u / 40)) σ = slabDeriv (18 / 40) (22 / 40)
              (y • D.framing (1 : Fin 6) s +
                (-w / (40 - 58 * s)) • deriv (D.strand (1 : Fin 6)) s)
            rw [deriv_vertical, hd, show D.framing (1 : Fin 6) s = (1, 0, 0) from rfl, map_add,
              map_smul, map_smul, slabDeriv_middle, slabDeriv_middle]
            simp
            field_simp
            ring
      · -- the leg above is a part of the upper arc
        have hs' : σ / 7 < 1 / 6 := by linarith
        obtain ⟨hpt, hd⟩ := handle_upper_middle f' h f hs'
        refine ⟨_, ⟨(3 : Fin 6), σ / 7, ⟨by linarith, by linarith⟩, x / 7,
          div_pos hx (by norm_num), y, hy, w / 7, rfl⟩, ?_, ?_⟩
        · show (D.strand (3 : Fin 6) (σ / 7)).2.2 ∈ _
          rw [hpt, hlevel]
          simp only [quadHeight, mem_Icc]
          constructor <;> linarith
        · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
          · show ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 30 10 0 σ / 40) =
              scaleHeight (18 / 40) (22 / 40) (D.strand (3 : Fin 6) (σ / 7))
            rw [hpt, scaleHeight_middle]
            simp only [quadHeight, Prod.mk.injEq, true_and]
            ring
          · show (x * outward true) • deriv (fun u => ((1 / 2 : ℝ), (20 : ℝ) / 40,
                quadHeight 30 10 0 u / 40)) σ = slabDeriv (18 / 40) (22 / 40)
              ((x / 7 * outward true) • deriv (D.strand (3 : Fin 6)) (σ / 7))
            rw [deriv_vertical, hd, map_smul, slabDeriv_middle]
            simp [outward]
            ring
          · show y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • deriv (fun u => ((1 / 2 : ℝ), (20 : ℝ) / 40,
                quadHeight 30 10 0 u / 40)) σ = slabDeriv (18 / 40) (22 / 40)
              (y • D.framing (3 : Fin 6) (σ / 7) + (w / 7) • deriv (D.strand (3 : Fin 6)) (σ / 7))
            rw [deriv_vertical, hd, show D.framing (3 : Fin 6) (σ / 7) = (1, 0, 0) from rfl,
              map_add, map_smul, map_smul, slabDeriv_middle, slabDeriv_middle]
            simp
            ring
    · rintro ⟨_, ⟨r, s, hs, x, hx, y, hy, w, rfl⟩, hv, rfl⟩
      change Fin 6 at r
      have hv' : handleHeight r s ∈ Icc (18 : ℝ) 22 := (hlevel _).1 hv
      simp only [mem_Icc] at hv'
      fin_cases r
      · simp [handleHeight, quadHeight] at hv'
        linarith [hs.2]
      · have hs' : s < 1 / 30 := by
          by_contra hc
          simp [handleHeight, quadHeight] at hv'
          nlinarith [hs.2]
        obtain ⟨hpt, hd⟩ := handle_lower_middle f' h f hs'
        have hk : 0 < 40 - 58 * s := by linarith
        simp only [handleHeight] at hv'
        refine ⟨(0 : Fin 2), quadHeight 19 (-40) 29 s - 18,
          ⟨by linarith [hv'.1], by simp [quadHeight]; nlinarith [hs.1]⟩, x * (40 - 58 * s),
          mul_pos hx hk, y, hy, -(w * (40 - 58 * s)), ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show scaleHeight (18 / 40) (22 / 40) (D.strand (1 : Fin 6) s) =
            ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 0 10 0 (quadHeight 19 (-40) 29 s - 18) / 40)
          rw [hpt, scaleHeight_middle]
          simp only [quadHeight, Prod.mk.injEq, true_and]
          ring
        · show slabDeriv (18 / 40) (22 / 40) ((x * outward true) • deriv (D.strand (1 : Fin 6)) s) =
            (x * (40 - 58 * s) * outward false) • deriv (fun u => ((1 / 2 : ℝ), (20 : ℝ) / 40,
              quadHeight 0 10 0 u / 40)) (quadHeight 19 (-40) 29 s - 18)
          rw [deriv_vertical, hd, map_smul, slabDeriv_middle]
          simp [outward]
          ring
        · show slabDeriv (18 / 40) (22 / 40)
              (y • D.framing (1 : Fin 6) s + w • deriv (D.strand (1 : Fin 6)) s) =
            y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (-(w * (40 - 58 * s))) • deriv (fun u =>
              ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 0 10 0 u / 40))
                (quadHeight 19 (-40) 29 s - 18)
          rw [deriv_vertical, hd, show D.framing (1 : Fin 6) s = (1, 0, 0) from rfl, map_add,
            map_smul, map_smul, slabDeriv_middle, slabDeriv_middle]
          simp
          ring
      · simp [handleHeight, quadHeight] at hv'
        nlinarith [sq_nonneg (13 * s - 4)]
      · have hs' : s < 1 / 6 := by
          simp [handleHeight, quadHeight] at hv'
          linarith
        obtain ⟨hpt, hd⟩ := handle_upper_middle f' h f hs'
        simp [handleHeight, quadHeight] at hv'
        refine ⟨(1 : Fin 2), 7 * s, ⟨by linarith [hs.1], by linarith⟩, x * 7,
          mul_pos hx (by norm_num), y, hy, w * 7, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show scaleHeight (18 / 40) (22 / 40) (D.strand (3 : Fin 6) s) =
            ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 30 10 0 (7 * s) / 40)
          rw [hpt, scaleHeight_middle]
          simp only [quadHeight, Prod.mk.injEq, true_and]
          ring
        · show slabDeriv (18 / 40) (22 / 40) ((x * outward true) • deriv (D.strand (3 : Fin 6)) s) =
            (x * 7 * outward true) • deriv (fun u => ((1 / 2 : ℝ), (20 : ℝ) / 40,
              quadHeight 30 10 0 u / 40)) (7 * s)
          rw [deriv_vertical, hd, map_smul, slabDeriv_middle]
          simp [outward]
          ring
        · show slabDeriv (18 / 40) (22 / 40)
              (y • D.framing (3 : Fin 6) s + w • deriv (D.strand (3 : Fin 6)) s) =
            y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (w * 7) • deriv (fun u =>
              ((1 / 2 : ℝ), (20 : ℝ) / 40, quadHeight 30 10 0 u / 40)) (7 * s)
          rw [deriv_vertical, hd, show D.framing (3 : Fin 6) s = (1, 0, 0) from rfl, map_add,
            map_smul, map_smul, slabDeriv_middle, slabDeriv_middle]
          simp
          ring
      · simp [handleHeight, quadHeight] at hv'
        nlinarith [sq_nonneg (16 * s - 11)]
      · simp [handleHeight, quadHeight] at hv'
        linarith [hs.1]
  · -- the coupon
    have hsq : ∀ q : ℝ × ℝ, scaleHeight (18 / 40) (22 / 40) (D.plaque (1 : Fin 3) q) =
        (1 / 2, middleCurves.square (0 : Fin 1) q) := fun q => by
      show scaleHeight (18 / 40) (22 / 40) (1 / 2, handleCurves.square (1 : Fin 3) q) = _
      rw [show handleCurves.square (1 : Fin 3) q =
          ((18 + 4 * q.1) / 40, (19 + 2 * q.2) / 40) from square_gridCurves _ _,
        scaleHeight_middle, show middleCurves.square (0 : Fin 1) q =
          ((18 + 4 * q.1) / 40, (10 + 20 * q.2) / 40) from square_gridCurves _ _]
      simp only [Prod.mk.injEq, true_and]
      ring
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨_, ⟨(1 : Fin 3), rfl⟩, ⟨⟨(0, 0), by simp [unitSquare]⟩, ?_⟩, ?_⟩
      · show (handleCurves.square (1 : Fin 3) (0, 0)).2 ∈ _
        rw [show handleCurves.square (1 : Fin 3) (0, 0) =
          ((18 + 4 * (0 : ℝ)) / 40, (19 + 2 * (0 : ℝ)) / 40) from square_gridCurves _ _]
        norm_num
      · obtain rfl := Subsingleton.elim (α := Fin 1) c 0
        exact Prod.ext (funext fun q => (hsq q).symm) rfl
    · rintro ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩
      have hlow : (handleBox c).bottom ≤ 22 ∧ 18 ≤ (handleBox c).bottom + (handleBox c).height := by
        have e : (D.plaque c q).2.2 = ((handleBox c).bottom + (handleBox c).height * q.1.2) / 40 :=
          congrArg Prod.snd (square_gridCurves (u := handleAcross) (w := handleHeight) c q.1)
        obtain ⟨h1, h2⟩ := (hlevel _).1 (e ▸ hq)
        have hp : 0 ≤ (handleBox c).height := by
          revert c; show ∀ c : Fin 3, _; intro c; fin_cases c <;> simp [handleBox]
        exact ⟨by nlinarith [q.2.2.1], by nlinarith [q.2.2.2]⟩
      refine ⟨(0 : Fin 1), ?_⟩
      revert hlow
      revert c
      show ∀ c : Fin 3, _
      intro c _ hlow
      fin_cases c
      · simp [handleBox] at hlow
        linarith
      · exact Prod.ext (funext fun q => (hsq q).symm) rfl
      · simp [handleBox] at hlow
        linarith
  · refine LatticeConjectures.Skein.arrow_presentedVal_of_straightCoupon hθ hPc hQc
      (E₀.ofShape _ hE₀) (c := (0 : Fin 1)) (fun c => Subsingleton.elim (α := Fin 1) c 0) ?_
      (y := fun _ => 20 / 40) (h := fun r s => middleHeight r s / 40)
      (ρ := fun q => (18 + 4 * q) / 40) (η := fun q => (10 + 20 * q) / 40) (fun r => ?_)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (fun q _ => ?_)
    · show ∀ r : Fin 2, _
      intro r
      fin_cases r
      · exact Or.inr List.mem_cons_self
      · exact Or.inl List.mem_cons_self
    · intro a _ b _ hab
      revert r
      show ∀ r : Fin 2, _
      intro r
      fin_cases r <;> simp [middleHeight, quadHeight] <;> linarith
    · intro a _ b _ hab
      show (18 + 4 * a) / 40 < (18 + 4 * b) / 40
      linarith
    · show ((1 / 2 : ℝ), middleCurves.square (0 : Fin 1) q) = _
      rw [show middleCurves.square (0 : Fin 1) q =
        ((18 + 4 * q.1) / 40, (10 + 20 * q.2) / 40) from square_gridCurves _ _]

end DefectTQFT.FRS

end
