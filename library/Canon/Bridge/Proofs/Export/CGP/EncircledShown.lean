import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.Export.CGP.EncircledPicture
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Faces
import Canon.Lemmas.Tangle.ProductClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WidthMap

/-!
# The circle round a bundle shown by the expression of the encircling word

After the lanes are moved to the places of a nested row by an increasing map of the first
coordinate, the graph of the circle round a bundle in the chart is moved inside the closed cube to
a graph that shows there a figure of the expression of the encircling word, with nothing changed
outside the open cube.

## Main results

* `Export.Encircled.exists_lanes`
* `Export.Encircled.exists_shown`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Export.Encircled

open Canon Canon.Skein Canon.Skein.Encircled Canon.Skein.RibbonLevel Canon.CylinderProfile
  Canon.RibbonValue
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)
open RibbonSkein.OtherBridge
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression forgetSlice Draws)

universe v u

/-- An increasing diffeomorphism of the line that fixes both ends of the width and carries the
places of a nested row to the lanes. -/
theorem exists_lanes (n : ℕ) : ∃ f : ℝ → ℝ, TangleB.IsIncrDiffeo f ∧ f (-1) = -1 ∧ f 1 = 1 ∧
    ∀ k : Fin n, f (nestPlace k) = lane n k := by
  have hnest : ∀ k : ℕ, -1 < nestPlace k ∧ nestPlace k < 1 := fun k => by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have h2 : 3 / (2 * 2 ^ k) ≤ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : (0 : ℝ) < 3 / (2 * 2 ^ k) := by positivity
    simp only [nestPlace]
    constructor <;> linarith
  have hmono : ∀ i j : ℕ, i < j → nestPlace i < nestPlace j := fun i j hij => by
    have h : (2 : ℝ) ^ i < 2 ^ j := pow_lt_pow_right₀ one_lt_two hij
    simp only [nestPlace]
    gcongr
  have hpair : ∀ y : Fin n → ℝ, StrictMono y → (∀ i, -1 < y i ∧ y i < 1) →
      ((-1 : ℝ) :: (List.ofFn y ++ [1])).Pairwise (· < ·) := fun y hy hyb => by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun t ht => ?_, List.pairwise_ofFn.2 fun i j hij => hy hij,
      List.pairwise_singleton _ _, fun t ht v hv => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
        exact (hyb i).1
      · rw [List.mem_singleton.1 ht]
        norm_num
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      rw [List.mem_singleton.1 hv]
      exact (hyb i).2
  obtain ⟨f, hf, hf0, hfm⟩ := TangleB.exists_isIncrDiffeo_map_eq
    (List.ofFn (fun k : Fin n => nestPlace k) ++ [1]) (List.ofFn (lane n) ++ [1]) (-1) (by simp)
    (hpair _ (fun i j hij => hmono i j hij) fun i => hnest i)
    (hpair _ (fun i j hij => by
      rw [lane_eq, lane_eq]
      linarith [gap_lt_gap (n := n) (show (i : ℕ) < j from hij)])
      fun i => abs_lt.1 ((abs_lane_lt i).trans (by norm_num)))
  rw [List.map_append] at hfm
  obtain ⟨e1, e2⟩ := List.append_inj hfm (by simp)
  rw [List.map_ofFn, List.ofFn_inj] at e1
  exact ⟨f, hf, hf0 _ le_rfl, by simpa using e2, fun k => congrFun e1 k⟩

/-- An increasing diffeomorphism of the width is a positive embedding of space. -/
theorem isPositiveEmbedding_widthMap {f : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) :
    IsPositiveEmbedding (standardOrientation 3) (widthMap f) := by
  refine isPositiveEmbedding_of_isOrientationPreserving (contMDiff_widthMap hf.contDiff)
    (widthMap_injective hf.deriv_pos) fun p => ?_
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have e : ∀ w : Space, (fderiv ℝ (widthMap f) p w) =
      !₂[deriv f (p 0) * w 0, w 1, w 2] := fun w => by
    obtain ⟨h0, h1, h2⟩ := coord_tangentMap_widthMap hf.contDiff (⟨p, w⟩ : TangentBundle (𝓡 3) Space)
    have hv : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) (widthMap f)
        (⟨p, w⟩ : TangentBundle (𝓡 3) Space)) = fderiv ℝ (widthMap f) p w i := fun i => by
      show EuclideanSpace.proj i (mfderiv (𝓡 3) (𝓡 3) (widthMap f) p w : Space) = _
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hv] at h0 h1 h2
    ext i
    fin_cases i
    exacts [by simpa [coord] using h0, by simpa [coord] using h1, by simpa [coord] using h2]
  have hd : differential (𝓡 3) (𝓡 3) (widthMap f) p = fderiv ℝ (widthMap f) p := mfderiv_eq_fderiv
  rw [hd, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, e]
  exact hf.deriv_pos _

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

variable [BraidedCategory V] [Canon.RibbonCategory V]

/-- Forgetting the rows of coupons commutes with whiskering. -/
theorem map_whisker_map_forgetSlice (l r : List (TangleEnd V))
    (w : List (SlicedTangle.Slice V (BracketedColour V))) :
    (w.map (SlicedTangle.Slice.whisker · l r)).map forgetSlice =
      (w.map forgetSlice).map (SlicedTangle.Slice.whisker · l r) := by
  simp [forgetSlice, SlicedTangle.Slice.whisker, Function.comp_def]

/-- The encircling word with coupons that remember their rows is the encircling word. -/
theorem map_forgetSlice_encirclingWord (o : Bool) (s : List (TangleEnd V)) (U : V) :
    (SlicedTangle.encirclingWord (Coupon := BracketedColour V) o s U).map forgetSlice =
      SlicedTangle.encirclingWord o s U := by
  have hpass : ∀ (o : Bool) (x : TangleEnd V) (b : List (TangleEnd V)),
      (SlicedTangle.passRight (Coupon := BracketedColour V) x o b).map forgetSlice =
        SlicedTangle.passRight x o b := by
    intro o x b
    induction b with
    | nil => rfl
    | cons a b ih =>
      simp only [SlicedTangle.passRight, List.map_cons, map_whisker_map_forgetSlice, ih]
      rfl
  have hbraid : ∀ (o : Bool) (a b : List (TangleEnd V)),
      (SlicedTangle.braidWord (Coupon := BracketedColour V) o a b).map forgetSlice =
        SlicedTangle.braidWord o a b := by
    intro o a b
    induction a with
    | nil => rfl
    | cons x a ih =>
      simp only [SlicedTangle.braidWord, List.map_append, map_whisker_map_forgetSlice, ih, hpass]
  simp only [SlicedTangle.encirclingWord, List.map_cons, List.map_append,
    map_whisker_map_forgetSlice, hbraid]
  rfl

/-- **The encircled bundle shown.** A unit framed bundle with the radially framed flat circle round
it is isotopic to a graph that shows, outside the open cube, what the bundle shows in the chart,
straight rows below and above the cube, and inside the cube, with the lanes moved to the places
of a nested row, a figure of the expression of the encircling word. -/
theorem exists_shown (o : Bool) (R : ClosedGraph V) {s : List (TangleEnd V)}
    (h : R.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((R.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (U : V)
    (hd : Disjoint ((flat (fun _ => π) 0 contDiff_const (by simp)).toLink o).toFramedLink.image
      R.1.image) :
    ∃ (S : ClosedGraph V) (f : ℝ → ℝ),
      (withLoops R _ (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ ∧
      (∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b) ∧
      TangleB.IsIncrDiffeo f ∧ f (-1) = -1 ∧ f 1 = 1 ∧
      (∀ k : Fin s.length, f (nestPlace k) = lane s.length k) ∧
      ∃ F : RibbonGraphB.Figure V,
        Draws F (rowsExpression (SlicedTangle.encirclingWord (Coupon := BracketedColour V) o s U)
          (SlicedTangle.isPath_encirclingWord o s U)) ∧
        ShowsFigure (widthMap f) (-1) 1 S F := by
  obtain ⟨S, hiso, hout, hin, hrows⟩ := exists_picture o R h hu U hd
  obtain ⟨f, hf, hf0, hf1, hfk⟩ := exists_lanes s.length
  set g := Function.invFun f with hg
  have hgf : widthMap g ∘ widthMap f = id := funext fun z => by
    ext i; fin_cases i <;> simp [widthMap, hg, hf.invFun_apply]
  have hfg : ∀ z, widthMap f (widthMap g z) = z := fun z => by
    ext i; fin_cases i <;> simp [widthMap, hg, hf.apply_invFun]
  have hφ := isPositiveEmbedding_widthMap hf
  have hrange : range (widthMap f) = univ := eq_univ_of_forall fun z => ⟨_, hfg z⟩
  have hbox : ∀ z, widthMap f z ∈ closedBox ↔ z ∈ columnBox (-1) 1 := fun z => by
    rw [closedBox_eq_columnBox]
    have h0 : |f (z 0)| ≤ 1 ↔ |z 0| ≤ 1 := by
      rw [abs_le, abs_le, ← hf.strictMono.le_iff_le (a := -1) (b := z 0),
        ← hf.strictMono.le_iff_le (a := z 0) (b := 1), hf0, hf1]
    simp [columnBox, widthMap, h0]
  -- the picture in the coordinates of nested rows
  set P : SpacePicture V (CouponColour V) := picture o s (fun _ => 1) chartField U
  set P' : SpacePicture V (CouponColour V) := P.map (widthMap g)
  have hgc : ContDiff ℝ ∞ g := hf.invFun.contDiff
  have hd' : IsDrawing P' (SlicedTangle.encircling o s U) :=
    (Encircled.isDrawing (fun _ => one_pos) (isPlanarFraming_chartField o)).map_widthMap
      hf.invFun.deriv_pos hgc (fun e he => by
        rcases he with he | ⟨t, _, q, _, rfl⟩
        · obtain ⟨j, t, _, q, _, rfl⟩ := mem_iUnion.1 he
          rfl
        · rfl) rfl
      (fun x hx => abs_lt.2 ⟨by
          have := hf.invFun.strictMono (abs_lt.1 hx).1
          exact (show g (-1) = -1 from (congrArg g hf0).symm.trans (hf.invFun_apply _)).symm.trans_lt this, by
          have := hf.invFun.strictMono (abs_lt.1 hx).2
          exact this.trans_eq ((congrArg g hf1).symm.trans (hf.invFun_apply _))⟩)
  have hmove : ∀ d : RibbonPoint V (𝓡 3) Space,
      movePoint (widthMap g) (mapPoint (I := 𝓡 3) (widthMap f) d) = d := fun d => by
    have e : ∀ v : TangentBundle (𝓡 3) Space,
        tangentMap (𝓡 3) (𝓡 3) (widthMap g) (tangentMap (𝓡 3) (𝓡 3) (widthMap f) v) = v :=
      fun v => by
        have := congrFun (tangentMap_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
          ((contMDiff_widthMap hgc).mdifferentiable (by simp))
          ((contMDiff_widthMap hf.contDiff).mdifferentiable (by simp))) v
        rw [hgf, tangentMap_id] at this
        exact this.symm
    exact Prod.ext (e _) (Prod.ext (e _) rfl)
  have hmove' : ∀ d : RibbonPoint V (𝓡 3) Space,
      mapPoint (I := 𝓡 3) (widthMap f) (movePoint (widthMap g) d) = d := fun d => by
    have hfg' : widthMap f ∘ widthMap g = id := funext hfg
    have e : ∀ v : TangentBundle (𝓡 3) Space,
        tangentMap (𝓡 3) (𝓡 3) (widthMap f) (tangentMap (𝓡 3) (𝓡 3) (widthMap g) v) = v :=
      fun v => by
        have := congrFun (tangentMap_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
          ((contMDiff_widthMap hf.contDiff).mdifferentiable (by simp))
          ((contMDiff_widthMap hgc).mdifferentiable (by simp))) v
        rw [hfg', tangentMap_id] at this
        exact this.symm
    exact Prod.ext (e _) (Prod.ext (e _) rfl)
  have hP : (spacePicture (widthMap f) S).restrict (columnBox (-1) 1) = P' := by
    refine Prod.ext (Set.ext fun d => ?_) ?_
    · constructor
      · rintro ⟨hd₁, hd₂⟩
        refine ⟨mapPoint (widthMap f) d, ?_, hmove d⟩
        exact ((congrArg RibbonPicture.ribbons hin).subset ⟨hd₁, (hbox _).2 hd₂⟩)
      · rintro ⟨e, he, rfl⟩
        obtain ⟨he₁, he₂⟩ := (congrArg RibbonPicture.ribbons hin).symm.subset he
        refine ⟨(congrArg (· ∈ (RibbonPicture.ofGraph S.1).ribbons) (hmove' e)).mpr he₁,
          (hbox _).1 ?_⟩
        show widthMap f (widthMap g e.framed.proj) ∈ closedBox
        rw [hfg]
        exact he₂
    · refine Eq.trans ?_ (image_empty _).symm
      refine eq_empty_of_forall_notMem fun c ⟨hc, p, hp⟩ => ?_
      exact notMem_empty _ ((congrArg RibbonPicture.coupons hin).subset
        ⟨hc, p, (hbox _).2 hp⟩)
  have hleft : ∀ e ∈ P'.ribbons, IsFramedLeft e := fun e he =>
    Canon.Skein.RibbonLevel.isFramedLeft_of_isWordPicture hd'.2.1 e he
      (abs_le.1 (hd'.1 _ (.inl ⟨e, he, rfl⟩)).2.1)
  have hslab : slabPicture (widthMap f) S (-1) 1 = P' := by
    rw [slabPicture, hP, flatten_eq_self hleft]
  have hnest : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → b ≤ -(1 / 3) ∨ 1 / 3 ≤ a →
      IsNestRow (widthMap f) S s a b := by
    intro a b ha hb hab
    have hsub : columnBox a b ⊆ columnBox (-1 : ℝ) 1 := columnBox_subset ha hb
    have hrow := hrows a b (by linarith) (by linarith) hab
    have hz : ∀ z : Space, z ∈ columnBox a b → widthMap f z ∈ columnBox a b := fun z hz => by
      have := closedBox_eq_columnBox ▸ (hbox z).2 (hsub hz)
      exact ⟨this.1, this.2.1, by simpa [widthMap] using hz.2.2⟩
    have hslab' : slabPicture (widthMap f) S a b =
        P'.restrict (columnBox a b) := by
      rw [slabPicture, ← RibbonPicture.restrict_restrict _ hsub, hP]
      exact flatten_eq_self fun e he => hleft e he.1
    unfold IsNestRow
    rw [hslab']
    refine ⟨fun i j hij => ?_, fun j => ?_, ?_, fun j y hy => ?_, fun d hd hm => ?_⟩
    · refine hf.strictMono.lt_iff_lt.1 ?_
      rw [hfk, hfk]
      exact hrow.strictMono hij
    · rw [abs_lt, ← hf.strictMono.lt_iff_lt, ← hf.strictMono.lt_iff_lt (b := 1), hf0, hf1, hfk,
        ← abs_lt]
      exact hrow.abs_lt j
    · refine subset_empty_iff.1 fun c hc => ?_
      have hc' : c ∈ P'.coupons := hc.1.1
      obtain ⟨c', hc', -⟩ := hc'
      exact absurd hc' (notMem_empty c')
    · obtain ⟨e, he, hep⟩ := hrow.covered j y hy
      have hq : widthMap g e.framed.proj = !₂[nestPlace j, y, 0] := by
        rw [show e.framed.proj = !₂[lane s.length j, y, 0] from hep, ← hfk]
        ext i; fin_cases i <;> simp [widthMap, hg, hf.invFun_apply]
      have hm : (!₂[nestPlace j, y, 0] : Space) ∈ columnBox a b := by
        refine ⟨?_, by simp, by simpa using hy⟩
        rw [← hq]
        have := abs_lt.1 (hrow.abs_lt j)
        rw [← hfk, ← hf0, hf.strictMono.lt_iff_lt] at this
        rw [abs_le]
        simp only [widthMap, PiLp.toLp_apply, Matrix.cons_val_zero,
          show e.framed.proj 0 = lane s.length j by rw [show e.framed.proj = _ from hep]; simp,
          ← hfk, hg, hf.invFun_apply]
        exact ⟨this.1.le, (hf.strictMono.lt_iff_lt.1 (hf1.symm ▸
          (hfk j).symm ▸ (abs_lt.1 (hrow.abs_lt j)).2)).le⟩
      refine ⟨movePoint (widthMap g) e, ⟨⟨e, ?_, rfl⟩, ?_⟩, hq⟩
      · refine (congrArg RibbonPicture.ribbons hin).subset ⟨he, ?_⟩
        rw [← hfg e.framed.proj, hq]
        exact (hbox _).2 (hsub hm)
      · show widthMap g e.framed.proj ∈ columnBox a b
        rw [hq]
        exact hm
    · obtain ⟨⟨e, he, rfl⟩, hm'⟩ := hd
      have he' : e ∈ (RibbonPicture.ofGraph S.1).ribbons ∧ e.framed.proj ∈ columnBox a b := by
        refine ⟨((congrArg RibbonPicture.ribbons hin).symm.subset he).1, ?_⟩
        rw [← hfg e.framed.proj]
        exact hz _ hm
      obtain ⟨j, h0, h2, -, hend, v0, v2⟩ := hrow.straight e he'.1 he'.2
      obtain ⟨w0, w1, w2⟩ := coord_tangentMap_widthMap hgc e.direction
      refine ⟨j, ?_, h2, hleft _ ⟨e, he, rfl⟩, ⟨hend.1, ?_⟩, ?_, w2.trans v2⟩
      · show g (e.framed.proj 0) = nestPlace j
        rw [h0, ← hfk, hg, hf.invFun_apply]
      · show bif (s.get j).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap g) e.direction)
          else coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap g) e.direction) < 0
        rw [w1]
        exact hend.2
      · show coord 0 (tangentMap (𝓡 3) (𝓡 3) (widthMap g) e.direction) = 0
        rw [w0, v0, mul_zero]
  have hcol : IsColumnWord (widthMap f) S
      ((SlicedTangle.encirclingWord (Coupon := BracketedColour V) o s U).map forgetSlice)
      s s (-1) 1 := by
    rw [map_forgetSlice_encirclingWord]
    refine ⟨by norm_num, SlicedTangle.isPath_encirclingWord o s U, hslab ▸ hd'.2.1,
      fun q hq hm => ?_, fun c ⟨p, hp, hm⟩ => ?_, hslab ▸ hleft, 1 / 2, by norm_num, by norm_num,
      hnest _ _ le_rfl (by norm_num) (.inl (by norm_num)),
      hnest _ _ (by norm_num) le_rfl (.inr (by norm_num))⟩
    · have := hd'.1 q (.inl (by rw [← hP, restrict_ribbonSet, ribbonSet_spacePicture hφ]
                                exact ⟨hq, hm⟩))
      exact ⟨this.1, this.2.2⟩
    · obtain ⟨z, hz, hze⟩ := hm
      refine absurd ((congrArg RibbonPicture.coupons hin).subset
        ⟨⟨c, rfl⟩, ⟨p, hp⟩, ?_⟩) (notMem_empty _)
      show S.1.coupon c p ∈ closedBox
      rw [← hze]
      exact (hbox z).2 hz
  obtain ⟨T₁, η, hη, hm₁, hword⟩ := hcol.exists_straightWord hφ
  obtain ⟨T₂, hm₂, F, hF, hshow⟩ := exists_showsFigure_rowsExpression hφ
    (fun x => (exists_showsFigure_bracketedSlice hφ x).imp fun G hG =>
      ⟨hG.1, fun T hab hx => hG.2 T hab hx fun c p _ _ p' _ => hrange ▸ mem_univ _⟩)
    _ (SlicedTangle.isPath_encirclingWord o s U) (a := -1) (b := 1) (by norm_num) hword
  obtain ⟨D, -, hD, -⟩ := id hF
  -- outside the open cube nothing has changed
  have hin' : columnBox (-1 + η) (1 - η) ⊆ columnBox (-1 : ℝ) 1 :=
    columnBox_subset (by linarith) (by linarith)
  have hm₃ : IsMovedIn (widthMap f) (columnBox (-1) 1) S T₂ := (hm₁.mono hin').trans hm₂
  have hD' : ShowsFigure (widthMap f) (-1) 1 T₂ D.figure := hD ▸ hshow
  have hkeep : (spacePicture (widthMap f) T₂).restrict (widthMap f ⁻¹' modelBoxᶜ) =
      (spacePicture (widthMap f) S).restrict (widthMap f ⁻¹' modelBoxᶜ) := by
    refine restrict_spacePicture_eq_of_limits hφ hm₃ (fun q hq hqC hqT => ?_) ?_ ?_
    · obtain ⟨k, top, hk⟩ : ∃ (k : Fin s.length) (top : Bool),
          q = !₂[nestPlace k, if top then 1 else -1, 0] := by
        have hside : |q 0| < 1 ∧ |q 2| < 1 := by
          rcases hqT with hqT | hqT
          · have := hd'.1 q (.inl (by rw [← hP, restrict_ribbonSet, ribbonSet_spacePicture hφ]
                                      exact ⟨hqT, hqC⟩))
            exact ⟨this.1, this.2.2⟩
          · have hmem : q ∈ (spacePicture (widthMap f) T₂).ribbonSet ∩ columnBox (-1) 1 :=
              ⟨(ribbonSet_spacePicture hφ).symm.subset hqT, hqC⟩
            rw [← restrict_ribbonSet, hD'.ribbonSet_eq] at hmem
            obtain ⟨z, hz, rfl⟩ := hmem
            obtain ⟨ρ, t, ht, a, -, b, -, c, rfl⟩ := hz
            by_cases hfree : ∀ e, D.graph.IsFree (ρ, e) → t ≠ RibbonGraphB.level e
            · obtain ⟨hsq, -⟩ := D.strand_mem_openCube ρ t ht hfree
              simp only [RibbonGraphB.openSquare, mem_prod, mem_Ioo] at hsq
              simp only [slabChart, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val]
              rw [abs_lt, abs_lt]
              refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hsq.1.1, hsq.1.2, hsq.2.1, hsq.2.2]
            push Not at hfree
            obtain ⟨e, he, rfl⟩ := hfree
            obtain ⟨top, p, hp, -, -, hv⟩ := D.free_end (ρ, e) he
            have hsq := (show _ ∈ RibbonGraphB.openSquare from
              RibbonGraphB.Boundary.mem_openSquare _ p hp)
            simp only [RibbonGraphB.openSquare, mem_prod, mem_Ioo] at hsq
            simp only [slabChart, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val, hv.1]
            rw [abs_lt, abs_lt]
            refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hsq.1.1, hsq.1.2, hsq.2.1, hsq.2.2]
        have hface : q 1 = -1 ∨ q 1 = 1 := by
          by_contra hne
          push Not at hne
          refine hq fun i => ?_
          fin_cases i
          · show |f (q 0)| < 1
            rw [abs_lt]
            constructor
            · rw [← hf0]; exact hf.strictMono (abs_lt.1 hside.1).1
            · rw [← hf1]; exact hf.strictMono (abs_lt.1 hside.1).2
          · show |q 1| < 1
            exact abs_lt.2 ⟨hqC.2.2.1.lt_of_ne' hne.1, hqC.2.2.2.lt_of_ne hne.2⟩
          · exact hside.2
        rcases hqT with hqT | hqT
        · rcases hface with hy | hy
          · obtain ⟨k, hk⟩ := (hnest (-1) (-1) le_rfl (by norm_num) (.inl (by norm_num))).exists_place
              ((ribbonSet_slabPicture_eq hφ).symm.subset
                ⟨hqT, hqC.1, hqC.2.1, hy.ge, hy.le⟩) ⟨hqC.1, hqC.2.1, hy.ge, hy.le⟩
            exact ⟨k, false, by simpa [hy] using hk⟩
          · obtain ⟨k, hk⟩ := (hnest 1 1 (by norm_num) le_rfl (.inr (by norm_num))).exists_place
              ((ribbonSet_slabPicture_eq hφ).symm.subset
                ⟨hqT, hqC.1, hqC.2.1, hy.ge, hy.le⟩) ⟨hqC.1, hqC.2.1, hy.ge, hy.le⟩
            exact ⟨k, true, by simpa [hy] using hk⟩
        · rcases hface with hy | hy
          · obtain ⟨k, hk⟩ := hD'.exists_place hφ (by norm_num) false hqT hqC hy
            exact ⟨k, false, by simpa [hy] using hk⟩
          · obtain ⟨k, hk⟩ := hD'.exists_place hφ (by norm_num) true hqT hqC hy
            exact ⟨k, true, by simpa [hy] using hk⟩
      rw [hk]
      have hline : ∀ y : ℝ, (y ∈ Icc (-(4 / 3)) (-1) ∨ y ∈ Icc (1 : ℝ) (4 / 3)) →
          !₂[nestPlace k, y, 0] ∈ strandSet (widthMap f) S := fun y hy => by
        have hrow := hrows y y (by rcases hy with hy | hy <;> linarith [hy.1])
          (by rcases hy with hy | hy <;> linarith [hy.2])
          (by rcases hy with hy | hy <;> [left; right] <;> linarith [hy.1, hy.2])
        obtain ⟨e, he, hep⟩ := hrow.covered k y (left_mem_Icc.2 le_rfl)
        obtain ⟨a, t, ht, r, hr, rfl⟩ := he
        refine mem_iUnion.2 ⟨a, t, ht, ?_⟩
        show S.1.curve a t = widthMap f !₂[nestPlace k, y, 0]
        rw [show S.1.curve a t = _ from hep, ← hfk]
        ext i; fin_cases i <;> simp [widthMap]
      refine map_mem_closure (f := fun y : ℝ => (!₂[nestPlace k, y, 0] : Space)) (by fun_prop)
        (s := if top then Ioc 1 (4 / 3) else Ico (-(4 / 3)) (-1)) ?_ fun y hy => ?_
      · cases top <;> simp only [Bool.false_eq_true, if_true, if_false]
        · rw [closure_Ico (by norm_num)]; norm_num
        · rw [closure_Ioc (by norm_num)]; norm_num
      · cases top <;> simp only [Bool.false_eq_true, if_true, if_false] at hy
        · exact ⟨hline y (.inl ⟨hy.1, hy.2.le⟩), fun hm => by
            have := hm.2.2.1; simp at this; linarith [hy.2]⟩
        · exact ⟨hline y (.inr ⟨hy.1.le, hy.2⟩), fun hm => by
            have := hm.2.2.2; simp at this; linarith [hy.1]⟩
    · intro c hc
      by_contra hall
      push Not at hall
      obtain ⟨c', hc', -⟩ := (congrArg RibbonPicture.coupons hP).subset
        ⟨hc.1, ⟨⟨0, 0⟩, le_rfl, zero_le_one⟩, hall _⟩
      exact absurd hc' (notMem_empty c')
    · intro c hc
      by_contra hall
      push Not at hall
      obtain ⟨p, hp⟩ := hc.2
      refine hp fun i => ?_
      have h1 := hD'.coupon_inner (by norm_num) ⟨hc.1, p, hall p⟩ p
      obtain ⟨w, hw, -, hsame⟩ := hD'.coupon_subset c ⟨hc.1, p, hall p⟩
      obtain ⟨ρ, hρ, -, -⟩ := hsame
      obtain ⟨k, rfl⟩ := hw
      have hp' := hρ (⟨p.1, ⟨⟨p.2.1.1, p.2.2.1⟩, p.2.1.2, p.2.2.2⟩⟩ : RibbonGraphB.unitSquare)
      have hcube := D.plaque_mem_openCube k _
        (ρ ⟨p.1, ⟨⟨p.2.1.1, p.2.2.1⟩, p.2.1.2, p.2.2.2⟩⟩).2
      simp only [RibbonGraphB.openCube, RibbonGraphB.openSquare, mem_prod, mem_Ioo] at hcube
      have e0 := congrArg (fun z : Space => z 0) hp'
      have e2 := congrArg (fun z : Space => z 2) hp'
      simp [slabChart, squarePoint] at e0 e2
      fin_cases i
      · show |f (c.1 p 0)| < 1
        rw [abs_lt]
        constructor
        · rw [← hf0]; exact hf.strictMono (by linarith [hcube.1.2.1])
        · rw [← hf1]; exact hf.strictMono (by linarith [hcube.1.2.2])
      · exact abs_lt.2 h1
      · show |c.1 p 2| < 1
        rw [show (c.1 p) 2 = _ from e2]
        exact abs_lt.2 ⟨by linarith [hcube.1.1.1], by linarith [hcube.1.1.2]⟩
  have hout₂ : (RibbonPicture.ofGraph T₂.1).restrict modelBoxᶜ =
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ := by
    refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
    · have key := Set.ext_iff.1 (congrArg RibbonPicture.ribbons hkeep) (movePoint (widthMap g) d)
      have e1 : (movePoint (widthMap g) d).framed.proj = widthMap g d.framed.proj := rfl
      simp only [RibbonPicture.restrict, RibbonPicture.ribbons, spacePicture, mem_ofPred_eq,
        mem_preimage, e1, hmove', hfg] at key ⊢
      exact key
    · have key := Set.ext_iff.1 (congrArg RibbonPicture.coupons hkeep) (widthMap g ∘ c.1, c.2)
      have e : widthMap f ∘ widthMap g ∘ c.1 = c.1 := funext fun p => hfg _
      simp only [RibbonPicture.restrict, RibbonPicture.coupons, spacePicture, mem_ofPred_eq,
        mem_preimage, e, Function.comp_apply, hfg] at key ⊢
      exact key
  refine ⟨T₂, f, Relation.EqvGen.trans _ _ _ hiso hm₃.1, hout₂.trans hout,
    fun a b ha hb hab => ?_, hf, hf0, hf1, hfk, F, hF, hshow⟩
  refine (hrows a b ha hb (hab.imp (fun h => by linarith) fun h => by linarith)).congr ?_
  have hK : columnBox a b ⊆ modelBoxᶜ := fun z hz hm => by
    have := abs_lt.1 (hm 1)
    rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]
  rw [← RibbonPicture.restrict_restrict _ hK, hout₂, RibbonPicture.restrict_restrict _ hK]

end Export.Encircled

end
