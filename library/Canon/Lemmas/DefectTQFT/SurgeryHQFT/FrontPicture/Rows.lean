/-
Values between the rows of sliced front pictures.
-/
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Sliced

/-!
# Values between rows

Rows of a front picture are numbered passes at their heights; a sliced picture shows each of them
by a boundary with its word and with the pushed places.  A morphism is the slab value between two
rows when every such picture has it as the value of its piece between them.  Slab values compose,
and the one from the row at the bottom to the row at the top is the value of the picture.

## Main definitions

* `RibbonGraphB.Diagram.Row`: a row with its height and its passes.
* `RibbonGraphB.Diagram.Row.IsShownBy`: a boundary that shows a row.
* `RibbonGraphB.Diagram.IsSlicing`: a sliced picture with the rows at given levels.
* `RibbonGraphB.Diagram.HasSlabValue`: slab values.

## Main results

* `RibbonGraphB.Diagram.HasSlabValue.trans`: slab values compose.
* `RibbonGraphB.Diagram.presentedVal_eq_of_hasSlabValue`: the value of the picture.
-/

open CategoryTheory MonoidalCategory Set Filter Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue edgePoints)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A row with its height and its passes. -/
structure Row (D : Diagram A B) where
  /-- The height. -/
  height : ℝ
  /-- The number of the passes. -/
  card : ℕ
  /-- The ribbons that pass, from left to right. -/
  ribbon : Fin card → Fin D.graph.ribbons
  /-- The times of the passes. -/
  time : Fin card → ℝ
  isRow : D.IsRowAt height ribbon time

/-- The word of a row. -/
abbrev Row.word {D : Diagram A B} (P : D.Row) : List (C × Bool) :=
  D.rowWord P.ribbon P.time

/-- A boundary shows a row in the picture `E` pushed from `D` by `φ` and `γ`. -/
structure Row.IsShownBy {D : Diagram A B} (P : D.Row) (φ : ℝ → ℝ) (γ : ℝ × ℝ → ℝ)
    (E : Diagram A B) (X : Boundary C) : Prop where
  centred : X.IsCentred
  section_eq : X.toSurface.IsSection E.toSurface.figure P.height
  word_eq : X.colWord = P.word
  places : ∀ top i, ∃ hi : i.1 < P.card, edgePoints X top i =
    ((pushPoint φ γ (D.strand (P.ribbon ⟨i.1, hi⟩) (P.time ⟨i.1, hi⟩))).2.1, level top)

/-- A sliced picture of `D` which shows the rows at the levels `L`. -/
structure IsSlicing (D : Diagram A B) (W : Finset (ℝ × ℝ)) (L : Set ℝ) (γ : ℝ × ℝ → ℝ)
    (E : Diagram A B) : Prop where
  push : D.IsDepthPush (windowWeight W) γ
  shape_eq : E.shape = D.slicedShape W γ
  front : (E.ofShape _ shape_eq).IsFrontPicture
  rows : ∀ P : D.Row, P.height ∈ L → (E.ofShape _ shape_eq).toSurface.IsCut P.height ∧
    ∃ X, P.IsShownBy (windowWeight W) γ (E.ofShape _ shape_eq) X

/-! ### The rows at the ends -/

/-- At a free end a ribbon leaves the cube across its face. -/
theorem outward_mul_deriv_pos_of_free (D : Diagram A B) (r : Fin D.graph.ribbons) {e top : Bool}
    {p v : ℝ × ℝ} (h : IsVerticalEnd (D.strand r) (D.framing r) e top p v) :
    0 < outward top * outward e * (deriv (D.strand r) (level e)).2.2 := by
  obtain ⟨h1, -, hev⟩ := h
  have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hd := ((D.strand_contDiff r).differentiable (by simp) (level e)).hasDerivAt
  have hud := uniqueDiffOn_Icc zero_lt_one (level e) hs
  have hx : (deriv (D.strand r) (level e)).1 = 0 := hud.eq_deriv _
    (hasFDerivAt_fst.comp_hasDerivAt _ hd).hasDerivWithinAt
    ((hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) p.1).congr_of_eventuallyEq
      (hev.mono fun s hs => hs.1) (by simp [h1]))
  have hy : (deriv (D.strand r) (level e)).2.1 = 0 := hud.eq_deriv _
    (hasFDerivAt_fst.comp_hasDerivAt _
      (hasFDerivAt_snd.comp_hasDerivAt _ hd)).hasDerivWithinAt
    ((hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) p.2).congr_of_eventuallyEq
      (hev.mono fun s hs => hs.2.1) (by simp [h1]))
  have hz := (hasFDerivAt_snd.comp_hasDerivAt _
    (hasFDerivAt_snd.comp_hasDerivAt _ hd)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hne : (deriv (D.strand r) (level e)).2.2 ≠ 0 := fun hz0 =>
    (D.framing_independent r _ hs).ne_zero 0 (Prod.ext hx (Prod.ext hy hz0))
  refine lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero (mul_ne_zero ?_ ?_) hne))
  · rw [hasDerivWithinAt_iff_tendsto_slope] at hz
    have := mem_closure_iff_nhdsWithin_neBot.1 (show level e ∈ closure (Icc (0 : ℝ) 1 \ {level e}) by
      cases e <;> simp [level, closure_Ioc, closure_Ico])
    refine ge_of_tendsto (hz.const_mul (outward top * outward e))
      (eventually_mem_nhdsWithin.mono fun s hs => ?_)
    obtain ⟨hsI, hse⟩ := hs
    have hle := D.strand_height_mem r hsI
    have hne' : s - level e ≠ 0 := sub_ne_zero.2 hse
    simp only [slope_def_field, Function.comp_apply, h1, ge_iff_le]
    cases e <;> cases top <;> simp [outward, level] at hne' hle hsI ⊢
    · exact div_nonneg hle.1 hsI.1
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hle.2]) hsI.1
    · exact div_nonpos_of_nonneg_of_nonpos hle.1 (by linarith [hsI.2])
    · exact div_nonneg_of_nonpos (by linarith [hle.2]) (by linarith [hsI.2])
  · cases top <;> simp [outward]
  · cases e <;> simp [outward]

/-- The list of the points of the bottom or the top through the passes of a row there. -/
theorem Row.pointList_of_level {D : Diagram A B} (P : D.Row) {top : Bool}
    (hP : P.height = level top) (hZ : (if top then B else A).IsCentred) :
    (if top then B else A).pointList = List.ofFn fun i =>
      (((1 : ℝ) / 2, (D.strand (P.ribbon i) (P.time i)).2.1), ((1 : ℝ), (0 : ℝ)),
        D.colouring.ribbon (P.ribbon i), D.rowSign (P.ribbon i) (P.time i)) := by
  set Z : Boundary C := if top then B else A
  have hkey : ∀ i, ((((1 : ℝ) / 2, (D.strand (P.ribbon i) (P.time i)).2.1), ((1 : ℝ), (0 : ℝ)),
      D.colouring.ribbon (P.ribbon i), D.rowSign (P.ribbon i) (P.time i)) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) ∈ Z.pts := by
    intro i
    obtain ⟨e, hfree, he⟩ : ∃ e, D.graph.IsFree (P.ribbon i, e) ∧ P.time i = level e := by
      by_contra hcon
      push Not at hcon
      have := (D.strand_mem_openCube (P.ribbon i) (P.time i) (P.isRow.mem i) hcon).2
      rw [P.isRow.height i, hP] at this
      cases top <;> simp [level] at this
    obtain ⟨t, a, ha, hcol, hdir, hv⟩ := D.free_end (P.ribbon i, e) hfree
    have hz := P.isRow.height i
    rw [he, hP, hv.1] at hz
    obtain rfl : t = top := by cases t <;> cases top <;> simp [level] at hz ⊢
    convert ha using 1
    refine Prod.ext (Prod.ext (hZ a ha).1.symm ?_) (Prod.ext (hZ a ha).2.symm
      (Prod.ext hcol ?_))
    · rw [he, hv.1]
    · rw [hdir, rowSign, he]
      have := outward_mul_deriv_pos_of_free D _ hv
      simp only [RibbonGraphB.upward]
      cases e <;> cases t <;> simp only [outward, level, Bool.false_eq_true, if_false, if_true,
        one_mul, mul_one, mul_neg, neg_mul, neg_neg, Left.neg_pos_iff] at this ⊢ <;>
        first
          | rw [if_pos this]; cases D.graph.dir (P.ribbon i) <;> rfl
          | rw [if_neg (not_lt.2 this.le)]; cases D.graph.dir (P.ribbon i) <;> rfl
  refine (Z.eq_pointList ?_ fun a => ?_).symm
  · exact List.pairwise_ofFn.2 fun i j hij => Or.inl (P.isRow.ordered hij)
  · rw [List.mem_ofFn]
    refine ⟨fun ⟨i, hi⟩ => hi ▸ hkey i, fun ha => ?_⟩
    obtain ⟨b, hb, hba⟩ := D.boundary_covered top a ha
    obtain ⟨i, hi₁, hi₂⟩ := P.isRow.all b.1 (level b.2) (by cases b.2 <;> simp [level])
      (by rw [hba, hP])
    refine ⟨i, Z.position_injective _ (hkey i) _ ha (Prod.ext ?_ ?_)⟩
    · exact (hZ a ha).1.symm
    · show (D.strand _ _).2.1 = _
      rw [← hi₁, ← hi₂, hba]

/-- The bottom and the top show the rows there. -/
theorem Row.isShownBy_of_level {D : Diagram A B} (P : D.Row) {top : Bool}
    (hP : P.height = level top) (hZ : (if top then B else A).IsCentred) {φ : ℝ → ℝ} {γ : ℝ × ℝ → ℝ}
    (hγ : D.IsDepthPush φ γ) (E : Diagram A B) :
    P.IsShownBy φ γ E (if top then B else A) := by
  have hl := P.pointList_of_level hP hZ
  refine ⟨hZ, hP ▸ E.toSurface.isSection_level top |> fun h => ?_, ?_, fun t i => ?_⟩
  · cases top <;> exact h
  · rw [Boundary.colWord, hl, List.map_ofFn]
    rfl
  · have hlen : i.1 < P.card := by
      have := i.2
      simpa [Boundary.colWord, hl] using this
    refine ⟨hlen, Prod.ext ?_ rfl⟩
    simp only [edgePoints, pushPoint, List.get_eq_getElem, Fin.val_cast, hl, List.getElem_ofFn]
    have hz := P.isRow.height ⟨i.1, hlen⟩
    rw [hγ.slide_eq_zero (fun hm => by
      have h2 := hm.1.2
      rw [hz, hP] at h2
      cases top <;> simp [level] at h2), add_zero]

/-! ### Slab values -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The morphism `f` is the value between the rows `P` and `Q` in all slicings at the levels
`L`. -/
def HasSlabValue (hθ : TensorCat.IsRibbon θ) (D : Diagram A B) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    (P Q : D.Row) (f : listObj signedObj P.word ⟶ listObj signedObj Q.word) : Prop :=
  ∀ γ (E : Diagram A B) (h : D.IsSlicing W L γ E) (X Y : Boundary C)
    (hX : P.IsShownBy (windowWeight W) γ (E.ofShape _ h.shape_eq) X)
    (hY : Q.IsShownBy (windowWeight W) γ (E.ofShape _ h.shape_eq) Y) (T : Diagram X Y),
    IsPiece T (E.ofShape _ h.shape_eq) P.height Q.height →
      planarValue hθ T hX.centred hY.centred = (castIso signedObj hX.word_eq).hom ≫ f ≫
        (castIso signedObj hY.word_eq).inv

variable {hθ : TensorCat.IsRibbon θ} {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {P Q R : D.Row}

/-- **Slab values compose.** -/
theorem HasSlabValue.trans {f : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    {g : listObj signedObj Q.word ⟶ listObj signedObj R.word}
    (hf : HasSlabValue hθ D W L P Q f) (hg : HasSlabValue hθ D W L Q R g)
    (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L)
    (hL : L ⊆ Ioo 0 1) (hPQ : P.height < Q.height) (hQR : Q.height < R.height) :
    HasSlabValue hθ D W L P R (f ≫ g) := by
  intro γ E h X Z hX hZ T hT
  obtain ⟨hcQ, Y, hY⟩ := h.rows Q hQ
  have hcP : (E.ofShape _ h.shape_eq).toSurface.IsCut P.height := by
    rcases hP with e | e
    · rw [e]
      simpa [level] using (E.ofShape _ h.shape_eq).toSurface.isCut_level false
    · exact (h.rows P e).1
  have hcR : (E.ofShape _ h.shape_eq).toSurface.IsCut R.height := by
    rcases hR with e | e
    · rw [e]
      simpa [level] using (E.ofShape _ h.shape_eq).toSurface.isCut_level true
    · exact (h.rows R e).1
  have h0 : 0 ≤ P.height := by
    rcases hP with e | e
    exacts [e.ge, (hL e).1.le]
  have h1 : R.height ≤ 1 := by
    rcases hR with e | e
    exacts [e.le, (hL e).2.le]
  rw [planarValue_of_cuts hθ h0 hPQ hQR h1 hcP hcQ hcR hX.centred hY.centred hZ.centred
    hX.section_eq hY.section_eq hZ.section_eq (fun T hT => hf γ E h X Y hX hY T hT)
    (fun T hT => hg γ E h Y Z hY hZ T hT) hT]
  simp

/-- Slab values read between named words compose to the composite between the words. -/
theorem HasSlabValue.trans_of_words {u v w : List (C × Bool)} {hu : P.word = u} {hv : Q.word = v}
    {hw : R.word = w} {f : listObj signedObj u ⟶ listObj signedObj v}
    {g : listObj signedObj v ⟶ listObj signedObj w}
    (hf : HasSlabValue hθ D W L P Q
      ((castIso signedObj hu).hom ≫ f ≫ (castIso signedObj hv).inv))
    (hg : HasSlabValue hθ D W L Q R
      ((castIso signedObj hv).hom ≫ g ≫ (castIso signedObj hw).inv))
    (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L)
    (hL : L ⊆ Ioo 0 1) (hPQ : P.height < Q.height) (hQR : Q.height < R.height) :
    HasSlabValue hθ D W L P R
      ((castIso signedObj hu).hom ≫ (f ≫ g) ≫ (castIso signedObj hw).inv) := by
  have h := hf.trans hg hQ hP hR hL hPQ hQR
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- **The value of a front picture** from the slab value between its bottom and its top. -/
theorem presentedVal_eq_of_hasSlabValue (hD : D.IsFrontPicture) (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hfront : D.IsFramedToViewer)
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L)
    (hP : P.height = 0) (hQ : Q.height = 1)
    {f : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    (hf : HasSlabValue hθ D W L P Q f) :
    ∃ (eA : A.colWord = P.word) (eB : B.colWord = Q.word),
      D.presentedVal hθ hA hB = A.evalObjIso.hom ≫ ((castIso signedObj eA).hom ≫ f ≫
        (castIso signedObj eB).inv) ≫ B.evalObjIso.inv := by
  obtain ⟨γ, hp, E, hE, hval, hfr, hrows⟩ :=
    hD.exists_sliced hθ hA hB hfront W hdouble hL hL01 hLW hreg hcoupon
  have hS : D.IsSlicing W L γ E := ⟨hp, hE, hfr, fun P' hP' => by
    obtain ⟨hc, X, hX, hs, hw, hpl⟩ := hrows _ hP' P'.ribbon P'.time P'.isRow
    exact ⟨hc, X, hX, hs, hw, hpl⟩⟩
  set E' := E.ofShape _ hE
  have sA : P.IsShownBy (windowWeight W) γ E' A :=
    P.isShownBy_of_level (top := false) hP hA hp E'
  have sB : Q.IsShownBy (windowWeight W) γ E' B :=
    Q.isShownBy_of_level (top := true) hQ hB hp E'
  have hpiece : IsPiece E' E' P.height Q.height := by
    rw [hP, hQ, IsPiece, ← E'.figure_toSurface, SurfaceDiagram.slabPart_figure]
  have h := hf γ E hS A B sA sB E' hpiece
  refine ⟨sA.word_eq, sB.word_eq, ?_⟩
  rw [hval, ← h]
  simp [planarValue, E']

end RibbonGraphB.Diagram

end
