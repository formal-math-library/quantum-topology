/-
The values of the pieces of a flat drawing between straight levels.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Sections
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Assembly
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponValue
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleTurn
import Canon.Lemmas.DefectTQFT.FRS.Slicing.RisingPieces

/-!
# Pieces of a flat drawing

Between two straight levels a flat drawing has a piece. Every ribbon of the piece lies on one
ribbon of the drawing, so the labels of the crossings tell which neighbours a turn joins, and the
piece with one cup or cap has the value of that cup or cap between the passive strands. A piece with
one coupon has the value of the coupon between the passive strands, of which the first leg tells
the number on the left.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_ribbon`: the ribbon of a ribbon of a piece.
* `DefectTQFT.FrobeniusNetwork.ribbon_eq_of_edgePoint`: the label of an edge point.
* `DefectTQFT.FrobeniusNetwork.planarValue_glue`: pieces compose.
* `DefectTQFT.FrobeniusNetwork.IsPiece.planarValue_eq_cup`,
  `DefectTQFT.FrobeniusNetwork.IsPiece.planarValue_eq_cap`: pieces with one turn.
* `DefectTQFT.FrobeniusNetwork.IsPiece.planarValue_eq_coupon`: pieces with one coupon.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB TangleB.RibbonCat Autonomous
  Autonomous.WordCat

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B B' X Y : Boundary C} {T : Diagram X Y} {D : Diagram B B'} {a b : ℝ}

/-- **A ribbon of a piece lies on one ribbon of the diagram.** -/
theorem IsPiece.exists_ribbon (h : IsPiece T D a b) (hab : a < b) (r : Fin T.graph.ribbons) :
    ∃ r', ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      T.strand r s = scaleHeight a b (D.strand r' s') := by
  let W : Fin D.graph.ribbons → Set ℝ := fun r' =>
    T.strand r ⁻¹' (scaleHeight a b '' (D.strand r' '' Icc 0 1))
  have hscale : Continuous (scaleHeight a b) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((continuous_snd.snd.sub continuous_const).div_const _))
  have hW : ∀ r', IsClosed (W r') := fun r' =>
    (((isCompact_Icc.image (D.strand_contDiff r').continuous).image hscale).isClosed).preimage
      (T.strand_contDiff r).continuous
  have hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ r', s ∈ W r' := fun s hs => by
    obtain ⟨r', s', hs', -, e, -⟩ := h.exists_point r hs
    exact ⟨r', _, ⟨s', hs', rfl⟩, e.symm⟩
  have hdisj : ∀ r₁ r₂ s, s ∈ W r₁ → s ∈ W r₂ → r₁ = r₂ := by
    rintro r₁ r₂ s ⟨_, ⟨s₁, hs₁, rfl⟩, e₁⟩ ⟨_, ⟨s₂, hs₂, rfl⟩, e₂⟩
    exact (D.strand_injective r₁ r₂ s₁ s₂ hs₁ hs₂
      (scaleHeight_injective hab (e₁.trans e₂.symm))).1
  obtain ⟨r₀, hr₀⟩ := hcov 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨r₀, fun s hs => ?_⟩
  have hU : IsClosed (⋃ r' ∈ {r' | r' ≠ r₀}, W r') :=
    (toFinite _).isClosed_biUnion fun r' _ => hW r'
  rcases hcov s hs with ⟨r₁, hr₁⟩
  by_cases e : r₁ = r₀
  · subst e
    obtain ⟨_, ⟨s', hs', rfl⟩, e'⟩ := hr₁
    exact ⟨s', hs', e'.symm⟩
  · exfalso
    obtain ⟨x, -, hx₀, hx₁⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hW r₀) hU
      (fun x hx => by
        obtain ⟨r', hr'⟩ := hcov x hx
        by_cases e' : r' = r₀
        · exact Or.inl (e' ▸ hr')
        · exact Or.inr (mem_biUnion (show r' ∈ {r' | r' ≠ r₀} from e') hr'))
      ⟨0, left_mem_Icc.2 zero_le_one, hr₀⟩ ⟨s, hs, mem_biUnion
        (show r₁ ∈ {r' | r' ≠ r₀} from e) hr₁⟩
    obtain ⟨r', hr', hx'⟩ := mem_iUnion₂.1 hx₁
    exact hr' (hdisj r' r₀ x hx' hx₀)

/-- The label of an edge point of a piece is the ribbon of the crossing there. -/
theorem ribbon_eq_of_edgePoint (hab : a < b) (hD : D.IsFlat)
    (top : Bool) {xs : List (Fin D.graph.ribbons × ℝ)}
    (hxs : D.IsCrossingList (if top then b else a) xs)
    (hlist : (if top then Y else X).pointList = xs.map fun p =>
      (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p))
    {r : Fin T.graph.ribbons} {e : Bool} {r' : Fin D.graph.ribbons}
    (hr' : ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      T.strand r s = scaleHeight a b (D.strand r' s'))
    {i : Fin (if top then Y else X).colWord.length} (hi : i.1 < xs.length)
    (hpt : (T.strand r (level e)).2 = edgePoints (if top then Y else X) top i) :
    (xs[i.1]).1 = r' := by
  obtain ⟨s', hs', e'⟩ := hr' (level e) (by cases e <;> simp [level])
  obtain ⟨hs, hh, -, -⟩ := hxs.mem _ (List.getElem_mem hi)
  have hy : edgePoints (if top then Y else X) top i =
      ((D.strand (xs[i.1]).1 (xs[i.1]).2).2.1, level top) := by
    simp only [edgePoints, List.get_eq_getElem, Fin.val_cast, hlist, List.getElem_map]
  rw [e', hy] at hpt
  obtain ⟨hu, hv⟩ := Prod.mk.inj hpt
  change _ = _ at hu
  change ((D.strand r' s').2.2 - a) / (b - a) = _ at hv
  have hv' : (D.strand r' s').2.2 = if top then b else a := by
    rw [div_eq_iff (sub_pos.2 hab).ne'] at hv
    cases top <;> simp [level] at hv ⊢ <;> linarith
  exact ((D.strand_injective r' _ s' _ hs' hs (Prod.ext
    ((hD.strand_fst _ _).trans (hD.strand_fst _ _).symm) (Prod.ext hu (hv'.trans hh.symm)))).1).symm

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Pieces compose.** -/
theorem planarValue_glue (hθ : TensorCat.IsRibbon θ) {c : ℝ} {Z : Boundary C}
    {T₀ : Diagram X Y} {T₁ : Diagram Y Z} {T : Diagram X Z} (hab : a < b) (hbc : b < c)
    (h₀ : IsPiece T₀ D a b) (h₁ : IsPiece T₁ D b c) (h : IsPiece T D a c) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hZ : Z.IsCentred) :
    planarValue hθ T hX hZ = planarValue hθ T₀ hX hY ≫ planarValue hθ T₁ hY hZ := by
  obtain ⟨E, hE, hiso⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := D.toSurface) hab hbc
    (T₀ := T₀.toSurface) (T₁ := T₁.toSurface) (T := T.toSurface)
    (by rw [T₀.figure_toSurface, D.figure_toSurface]; exact h₀)
    (by rw [T₁.figure_toSurface, D.figure_toSurface]; exact h₁)
    (by rw [T.figure_toSurface, D.figure_toSurface]; exact h)
  obtain ⟨E', rfl⟩ := Diagram.surfaceEquiv.surjective E
  rw [planarValue, planarValue, planarValue,
    ((Diagram.isomorphic_of_toSurface hiso.isomorphic).isDeformableTo hX hZ).presentedVal_eq
      hθ hX hZ,
    ((Diagram.isStack_toSurface_iff _ _ _).1 hE).presentedVal_eq hθ hX hY hZ]
  simp

/-- The word of slabs of a piece without coupons, and the ribbons at its edge points. -/
theorem IsPiece.exists_turn_reading (h : IsPiece T D a b) (hD : D.IsFlat) (hab : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween D a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hne : X.colWord.length ≠ Y.colWord.length) (hθ : TensorCat.IsRibbon θ) :
    ∃ (g : Gen RibbonCat.sig) (l r : List Bool),
      (∃ s, g = .cup s ∨ g = .cap s) ∧ X.signs = l ++ (g.dom ++ r) ∧ Y.signs = l ++ (g.cod ++ r) ∧
      (FramedHom.stacking.slabClass ⟨l, g, r⟩).NoCircles ∧
      planarValue hθ T hX hY =
        (FramedHom.stacking.slabClass ⟨l, g, r⟩).cval hθ X.colWord Y.colWord ∧
      ∃ ρ : Bool → List (Fin D.graph.ribbons),
        (∀ top, (ρ top).length = (if top then Y else X).colWord.length ∧
          ∀ (xs : List (Fin D.graph.ribbons × ℝ)),
            D.IsCrossingList (if top then b else a) xs →
            (if top then Y else X).pointList = (xs.map fun p =>
              (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p)) →
            ρ top = xs.map Prod.fst) ∧
        ∃ L M M' R, ρ false = L ++ (M ++ R) ∧ ρ true = L ++ (M' ++ R) ∧ L.length = l.length ∧
          R.length = r.length ∧ GenAdmits g M M' := by
  obtain ⟨T', hfig, -, hu, h0, hturn⟩ :=
    h.exists_turn_upright (fun _ h' => h'.inCentrePlane hD.inCentrePlane) hD.annular hab hc hone
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  have hne' : Nonempty (Fin T'.graph.ribbons) := by
    rcases Nat.eq_zero_or_pos X.colWord.length with h1 | h1
    · have h2 : 0 < Y.colWord.length := by omega
      rw [Boundary.colWord, List.length_map] at h2
      obtain ⟨p, -⟩ := T'.boundary_covered true _ (Y.mem_pointList.1 (List.getElem_mem h2))
      exact ⟨p.1⟩
    · rw [Boundary.colWord, List.length_map] at h1
      obtain ⟨p, -⟩ := T'.boundary_covered false _ (X.mem_pointList.1 (List.getElem_mem h1))
      exact ⟨p.1⟩
  obtain ⟨W, hW, hshape⟩ := hu.inPlane.exists_isMorseWord h0 hX hY hu.annular hturn
  obtain ⟨hp, hclass⟩ := hu.inPlane.exists_tangleClass_eq_wordClass h0 hX hY hu.annular hW
  have hnc : (FramedHom.stacking.wordClass W hp).NoCircles :=
    hclass ▸ T'.noCircles_tangleClass h0 hX hY hu.annular
  obtain ⟨ρ, hρ, hadm⟩ := exists_edgeRibbons h0 hX hY
  rcases hshape with rfl | ⟨l, s, r, hW'⟩
  · refine absurd ?_ hne
    simpa [hX.signs_eq, hY.signs_eq] using congrArg List.length (hp : X.signs = Y.signs)
  obtain ⟨g, hg, rfl⟩ : ∃ g : Gen RibbonCat.sig, (∃ s, g = .cup s ∨ g = .cap s) ∧
      W = [⟨l, g, r⟩] := by
    rcases hW' with rfl | rfl
    exacts [⟨_, ⟨s, Or.inl rfl⟩, rfl⟩, ⟨_, ⟨s, Or.inr rfl⟩, rfl⟩]
  rw [hclass] at hadm
  obtain ⟨L, M, M', R, eX, eY, hL, hR, hM⟩ :=
    (admits_slabClass_iff _ _).1 ((admits_wordClass_one _ hp).1 hadm)
  change L.length = l.length at hL
  change R.length = r.length at hR
  change GenAdmits g M M' at hM
  have key : ∀ (v w : List Bool) (hp : IsPath v [(⟨l, g, r⟩ : Slab RibbonCat.sig)] w),
      (FramedHom.stacking.wordClass _ hp).NoCircles → ∀ vb vt : List (C × Bool),
      (FramedHom.stacking.slabClass ⟨l, g, r⟩).NoCircles ∧
        (FramedHom.stacking.wordClass _ hp).cval hθ vb vt =
          (FramedHom.stacking.slabClass ⟨l, g, r⟩).cval hθ vb vt := by
    intro v w hp hnc vb vt
    obtain rfl : v = Slab.src ⟨l, g, r⟩ := hp.1
    obtain rfl : Slab.tgt ⟨l, g, r⟩ = w := hp.2
    rw [FramedHom.stacking.wordClass_singleton] at hnc ⊢
    exact ⟨hnc, rfl⟩
  have hval : planarValue hθ T hX hY =
      (FramedHom.stacking.slabClass ⟨l, g, r⟩).cval hθ X.colWord Y.colWord := by
    rw [planarValue, ← Diagram.presentedVal_eq_of_figure_eq hθ hX hY hfig,
      Diagram.presentedVal_eq_val hθ hX hY hu.annular, Diagram.val_eq_freeVal hθ h0 hX hY,
      Diagram.freeVal, hclass, ← (key _ _ hp hnc _ _).2]
    simp
  choose q hq using h'.exists_ribbon hab
  refine ⟨g, l, r, hg, hp.1, hp.2.symm, (key _ _ hp hnc [] []).1, hval,
    fun top => (ρ top).map q, fun top => ⟨?_, fun xs hxs hlist => ?_⟩,
    L.map q, M.map q, M'.map q, R.map q, by simp [eX], by simp [eY], by simpa using hL,
    by simpa using hR, ?_⟩
  · simpa using congrArg List.length (hρ top).1
  · have hlen : (ρ top).length = xs.length := by
      have h1 := congrArg List.length (hρ top).1
      have h2 := congrArg List.length hlist
      simp only [List.length_map, Boundary.colWord] at h1 h2
      omega
    refine List.ext_getElem (by simpa using hlen) fun n h₁ h₂ => ?_
    simp only [List.length_map] at h₁
    have hn : n < (if top then Y else X).colWord.length := by
      have h1 := congrArg List.length (hρ top).1
      simp only [List.length_map] at h1
      omega
    obtain ⟨e, he⟩ := (hρ top).2 ⟨n, hn⟩ h₁
    simp only [List.getElem_map]
    exact (ribbon_eq_of_edgePoint hab hD top hxs hlist (hq _) (hlen ▸ h₁) he).symm
  · obtain ⟨s, rfl | rfl⟩ := hg <;> obtain ⟨x, rfl, rfl⟩ := hM <;> exact ⟨q x, rfl, rfl⟩

/-- The value of a slab with passive colours on both sides. -/
theorem cval_slabClass_words (hθ : TensorCat.IsRibbon θ) {g : Gen RibbonCat.sig} {l r : List Bool}
    {L R M M' vb vt : List (C × Bool)}
    (hnc : (FramedHom.stacking.slabClass ⟨l, g, r⟩).NoCircles) (hl : L.map Prod.snd = l)
    (hr : R.map Prod.snd = r) (hm : M.map Prod.snd = g.dom) (hm' : M'.map Prod.snd = g.cod)
    (hg : (genClass g).Admits (M.map Prod.fst) (M'.map Prod.fst))
    (eb : vb = L ++ (M ++ R)) (et : vt = L ++ (M' ++ R)) :
    (FramedHom.stacking.slabClass ⟨l, g, r⟩).cval hθ vb vt =
      (castIso signedObj eb).hom ≫ listWhiskerLeft signedObj L ((appIso signedObj M R).hom ≫
        (genClass g).cval hθ M M' ▷ listObj signedObj R ≫ (appIso signedObj M' R).inv) ≫
          (castIso signedObj et).inv := by
  subst eb et
  rw [FramedHom.cval_slabClass hθ ⟨l, g, r⟩ hnc L M M' R hl hr hm hm' hg]
  simp

/-- Only one place of a list has the label of the next, so a doubled label is there. -/
theorem length_eq_of_labels {α β : Type*} {xs : List α} {L R : List α} {L' R' : List β} {x : α}
    (hxs : xs = L ++ ([x, x] ++ R)) (hlen : xs.length = L'.length + (2 + R'.length))
    (hpair : ∀ i (h : i + 1 < xs.length), xs[i] = xs[i + 1] → i = L'.length) :
    L.length = L'.length ∧ R.length = R'.length := by
  subst hxs
  have h := hpair L.length (by simp) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

/-- **A piece with one cup.** -/
theorem IsPiece.planarValue_eq_cup (hθ : TensorCat.IsRibbon θ) (h : IsPiece T D a b)
    (hD : D.IsFlat) (hab : a < b) (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween D a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    {xs : List (Fin D.graph.ribbons × ℝ)} (hxs : D.IsCrossingList b xs)
    (hlist : Y.pointList = xs.map fun p =>
      (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p))
    (L R : List (C × Bool)) (c : C) (s : Bool) (hXw : X.colWord = L ++ ([] ++ R))
    (hYw : Y.colWord = L ++ ([(c, s), (c, !s)] ++ R))
    (hpair : ∀ i (h : i + 1 < xs.length), (xs[i]).1 = (xs[i + 1]).1 → i = L.length) :
    planarValue hθ T hX hY = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj [] R).hom ≫
        (valuation θ c).gen (.cup s) ▷ listObj signedObj R ≫
          (appIso signedObj [(c, s), (c, !s)] R).inv) ≫ (castIso signedObj hYw).inv := by
  have : Nonempty C := ⟨c⟩
  obtain ⟨g, l, r, ⟨s', hg⟩, hsX, hsY, hnc, hval, ρ, hρ, L₀, M, M', R₀, eX, eY, hL₀, hR₀, hM⟩ :=
    h.exists_turn_reading hD hab hc hone hX hY (by simp [hXw, hYw]; omega) hθ
  rcases hg with rfl | rfl
  swap
  · have hx := congrArg List.length hsX
    have hy := congrArg List.length hsY
    simp [hX.signs_eq, hY.signs_eq, hXw, hYw, Gen.dom, Gen.cod] at hx hy
    omega
  obtain ⟨x, rfl, rfl⟩ := hM
  have hρt := (hρ true).2 xs hxs hlist
  obtain ⟨hl, hr⟩ := length_eq_of_labels (L' := L) (R' := R) (xs := xs.map Prod.fst) (L := L₀)
    (R := R₀) (x := x) (hρt.symm.trans eY)
    (by rw [← hρt, (hρ true).1]; simp [hYw]; omega)
    (fun i hi => by simpa using hpair i (by simpa using hi))
  rw [hY.signs_eq, hYw] at hsY
  simp only [List.map_append] at hsY
  obtain ⟨e₁, e₂⟩ := List.append_inj hsY (by simp; omega)
  obtain ⟨e₃, e₄⟩ := List.append_inj e₂ rfl
  obtain rfl : s = s' := (List.cons.inj (e₃ : [s, !s] = [s', !s'])).1
  rw [hval, cval_slabClass_words hθ hnc e₁ e₄ rfl rfl
    (by rw [admits_genClass_iff]; exact ⟨c, rfl, rfl⟩) hXw hYw]
  rw [show (genClass (Gen.cup s : Gen RibbonCat.sig)).cval hθ [] [(c, s), (c, !s)] =
    (valuation θ c).gen (.cup s) from FramedHom.cval_cup hθ s c]
  rfl

/-- **A piece with one cap.** -/
theorem IsPiece.planarValue_eq_cap (hθ : TensorCat.IsRibbon θ) (h : IsPiece T D a b)
    (hD : D.IsFlat) (hab : a < b) (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween D a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    {xs : List (Fin D.graph.ribbons × ℝ)} (hxs : D.IsCrossingList a xs)
    (hlist : X.pointList = xs.map fun p =>
      (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p))
    (L R : List (C × Bool)) (c : C) (s : Bool)
    (hXw : X.colWord = L ++ ([(c, !s), (c, s)] ++ R)) (hYw : Y.colWord = L ++ ([] ++ R))
    (hpair : ∀ i (h : i + 1 < xs.length), (xs[i]).1 = (xs[i + 1]).1 → i = L.length) :
    planarValue hθ T hX hY = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj [(c, !s), (c, s)] R).hom ≫
        (valuation θ c).gen (.cap s) ▷ listObj signedObj R ≫
          (appIso signedObj [] R).inv) ≫ (castIso signedObj hYw).inv := by
  have : Nonempty C := ⟨c⟩
  obtain ⟨g, l, r, ⟨s', hg⟩, hsX, hsY, hnc, hval, ρ, hρ, L₀, M, M', R₀, eX, eY, hL₀, hR₀, hM⟩ :=
    h.exists_turn_reading hD hab hc hone hX hY (by simp [hXw, hYw]; omega) hθ
  rcases hg with rfl | rfl
  · have hx := congrArg List.length hsX
    have hy := congrArg List.length hsY
    simp [hX.signs_eq, hY.signs_eq, hXw, hYw, Gen.dom, Gen.cod] at hx hy
    omega
  obtain ⟨x, rfl, rfl⟩ := hM
  have hρt := (hρ false).2 xs hxs hlist
  obtain ⟨hl, hr⟩ := length_eq_of_labels (L' := L) (R' := R) (xs := xs.map Prod.fst) (L := L₀)
    (R := R₀) (x := x) (hρt.symm.trans eX)
    (by rw [← hρt, (hρ false).1]; simp [hXw]; omega)
    (fun i hi => by simpa using hpair i (by simpa using hi))
  rw [hX.signs_eq, hXw] at hsX
  simp only [List.map_append] at hsX
  obtain ⟨e₁, e₂⟩ := List.append_inj hsX (by simp; omega)
  obtain ⟨e₃, e₄⟩ := List.append_inj e₂ rfl
  obtain rfl : s = s' := by
    have := (List.cons.inj (e₃ : [!s, s] = [!s', s'])).2
    exact (List.cons.inj this).1
  rw [hval, cval_slabClass_words hθ hnc e₁ e₄ rfl rfl
    (by rw [admits_genClass_iff]; exact ⟨c, rfl, rfl⟩) hXw hYw]
  rw [show (genClass (Gen.cap s : Gen RibbonCat.sig)).cval hθ [(c, !s), (c, s)] [] =
    (valuation θ c).gen (.cap s) from FramedHom.cval_cap hθ s c]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A morphism between passive words, for equal words and equal morphisms. -/
theorem whiskered_congr {l l' m m' n n' r r' vb vt : List (C × Bool)}
    (g : tensorList (m.map signedObj) ⟶ tensorList (n.map signedObj))
    (g' : tensorList (m'.map signedObj) ⟶ tensorList (n'.map signedObj))
    (el : l = l') (em : m = m') (en : n = n') (er : r = r') (hg : Arrow.mk g = Arrow.mk g')
    (eb : vb = l ++ (m ++ r)) (et : vt = l ++ (n ++ r)) (eb' : vb = l' ++ (m' ++ r'))
    (et' : vt = l' ++ (n' ++ r')) :
    (castIso signedObj eb).hom ≫ listWhiskerLeft signedObj l ((appIso signedObj m r).hom ≫
        ((tensorListIso signedObj m).inv ≫ g ≫ (tensorListIso signedObj n).hom) ▷
          listObj signedObj r ≫ (appIso signedObj n r).inv) ≫ (castIso signedObj et).inv =
      (castIso signedObj eb').hom ≫ listWhiskerLeft signedObj l' ((appIso signedObj m' r').hom ≫
        ((tensorListIso signedObj m').inv ≫ g' ≫ (tensorListIso signedObj n').hom) ▷
          listObj signedObj r' ≫ (appIso signedObj n' r').inv) ≫
        (castIso signedObj et').inv := by
  subst el em en er
  obtain rfl : g = g' := Arrow.mk_injective _ _ hg
  rfl

/-- **A piece with one coupon and without horizontal points.** -/
theorem IsPiece.planarValue_eq_coupon (hθ : TensorCat.IsRibbon θ) (h : IsPiece T D a b)
    (hD : D.IsFlat) (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons} (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b → c = c₀)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hX : X.IsCentred) (hY : Y.IsCentred) (top : Bool)
    {xs : List (Fin D.graph.ribbons × ℝ)} (hxs : D.IsCrossingList (if top then b else a) xs)
    (hlist : (if top then Y else X).pointList = xs.map fun p =>
      (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p))
    {p₀ : Fin D.graph.ribbons × Bool} {ps : List (Fin D.graph.ribbons × Bool)}
    (hp₀ : D.graph.legs c₀ top = p₀ :: ps) (L M M' R : List (C × Bool))
    (hfirst : ∀ i (h : i < xs.length), (xs[i]).1 = p₀.1 → i = L.length)
    (hM : M.length = (D.graph.legs c₀ false).length)
    (hM' : M'.length = (D.graph.legs c₀ true).length)
    (hXw : X.colWord = L ++ (M ++ R)) (hYw : Y.colWord = L ++ (M' ++ R))
    (g : tensorList (M.map signedObj) ⟶ tensorList (M'.map signedObj))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon c₀)) :
    planarValue hθ T hX hY = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj M R).hom ≫
        ((tensorListIso signedObj M).inv ≫ g ≫ (tensorListIso signedObj M').hom) ▷
          listObj signedObj R ≫ (appIso signedObj M' R).inv) ≫ (castIso signedObj hYw).inv := by
  obtain ⟨T', hfig, hu, h1, hmono', hcp⟩ := h.exists_coupon_rising hD.inCentrePlane hab hmono
    hin honly hrect ⟨top, by rw [hp₀]; exact List.cons_ne_nil _ _⟩
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  obtain ⟨Λ⟩ := exists_couponLanes hu h1 hmono'
  obtain ⟨harr, hlegs⟩ := hcp Λ.coupon
  have hb : Λ.below.length = M.length := by
    rw [hM, ← (hlegs false).length_eq, Λ.legs_false, List.length_map]
  have ha : Λ.above.length = M'.length := by
    rw [hM', ← (hlegs true).length_eq, Λ.legs_true, List.length_map]
  -- the first leg tells the number of strands on the left
  have hleft : Λ.lefts.length = L.length := by
    obtain ⟨ρ, ρs, hρ⟩ : ∃ ρ ρs, (if top then Λ.above else Λ.below) = ρ :: ρs := by
      have hl := (hlegs top).length_eq
      rw [hp₀] at hl
      cases hc : (if top then Λ.above else Λ.below) with
      | nil => cases top <;> simp_all [Λ.legs_false, Λ.legs_true]
      | cons ρ ρs => exact ⟨ρ, ρs, rfl⟩
    have hface : Λ.face top = Λ.lefts ++ (ρ :: ρs ++ Λ.rights) := by
      rw [CouponLanes.face, hρ, List.append_assoc]
    have hlen : (if top then Y else X).colWord.length = (Λ.face top).length := by
      rw [Λ.colWord_face hu hX hY top, List.length_map]
    have hxl : xs.length = (Λ.face top).length := by
      rw [← hlen, Boundary.colWord, List.length_map, hlist, List.length_map]
    have hn : Λ.lefts.length < (Λ.face top).length := by simp [hface]
    obtain ⟨e, he⟩ := (Λ.mem_face_iff top ρ).1 (by simp [hface])
    obtain ⟨r', hr'⟩ := h'.exists_ribbon hab ρ
    have hpt : (T'.strand ρ (level e)).2 =
        edgePoints (if top then Y else X) top ⟨Λ.lefts.length, by rw [hlen]; exact hn⟩ := by
      rw [Λ.strand_eq ρ _ (by cases e <;> simp [level]), he]
      simp [edgePoints, Λ.pointList_face hu hX hY top, hface]
    have hn' : Λ.lefts.length < xs.length := by rw [hxl]; exact hn
    refine hfirst _ hn' ((ribbon_eq_of_edgePoint hab hD top hxs hlist hr' hn' hpt).trans ?_)
    have hF := hlegs top
    rw [hp₀, show T'.graph.legs Λ.coupon top = (ρ :: ρs).map (fun r => (r, !top)) by
      rw [← hρ]; cases top <;> [exact Λ.legs_false; exact Λ.legs_true]] at hF
    obtain ⟨⟨hs, -⟩, -⟩ := List.forall₂_cons.1 hF
    obtain ⟨s', hs', e'⟩ := hr' (level !top) (by cases top <;> simp [level])
    exact (D.strand_injective r' p₀.1 s' (level p₀.2) hs'
      (by cases p₀.2 <;> simp [level]) (scaleHeight_injective hab (e'.symm.trans hs))).1
  have hX' := (Λ.colWord_face_split hu hX hY).1
  have hY' := (Λ.colWord_face_split hu hX hY).2
  obtain ⟨el, e₁⟩ := List.append_inj (hX'.symm.trans hXw) (by simpa using hleft)
  obtain ⟨em, er⟩ := List.append_inj e₁ (by simpa using hb)
  obtain ⟨-, e₂⟩ := List.append_inj (hY'.symm.trans hYw) (by simpa using hleft)
  obtain ⟨en, -⟩ := List.append_inj e₂ (by simpa using ha)
  rw [planarValue, ← Diagram.presentedVal_eq_of_figure_eq hθ hX hY hfig, ← planarValue]
  have key : ∀ {P P' Q Q' : C} (eP : P' = P) (eQ : Q = Q') (f : P ⟶ Q),
      Arrow.mk (eqToHom eP ≫ f ≫ eqToHom eQ) = Arrow.mk f := by
    intro P P' Q Q' eP eQ f
    subst eP eQ
    simp
  have eP := congrArg (fun w : List (C × Bool) => tensorList (w.map signedObj)) em
  have eQ := congrArg (fun w : List (C × Bool) => tensorList (w.map signedObj)) en.symm
  exact (Λ.planarValue_eq hθ hu hX hY hmono' (eqToHom eP ≫ g ≫ eqToHom eQ)
    ((key eP eQ g).trans (hg.trans harr.symm))).trans
      (whiskered_congr _ g el em en er (key eP eQ g) _ _ _ _)

end DefectTQFT.FrobeniusNetwork

end
