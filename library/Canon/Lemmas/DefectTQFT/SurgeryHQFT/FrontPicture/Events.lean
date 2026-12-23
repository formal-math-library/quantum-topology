/-
Slab values of front pictures with one event.
-/
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Crossing
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Rows

/-!
# Slabs with one event

Between two rows a front picture has one turn, one coupon, or crossings in layers.  Where
they sit is read from the arcs of the picture itself between the passes of the two rows.

## Main results

* `RibbonGraphB.Diagram.hasSlabValue_cup`, `RibbonGraphB.Diagram.hasSlabValue_cap`: turns.
* `RibbonGraphB.Diagram.hasSlabValue_coupon`: a coupon.
* `RibbonGraphB.Diagram.hasSlabValue_braid`: crossings in layers.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat
open TangleB.RibbonCat
open TangleB (FramedHom)
open DefectTQFT.FrobeniusNetwork

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {P Q : D.Row}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A pass of a shown row is a stretched point of the pushed picture. -/
theorem Row.IsShownBy.edgePoints_eq {φ : ℝ → ℝ} {γ : ℝ × ℝ → ℝ} {E : Diagram A B}
    {X : Boundary C} (hX : P.IsShownBy φ γ E X) (top : Bool) {a b : ℝ}
    (ha : (P.height - a) / (b - a) = level top) (i : Fin X.colWord.length) :
    ∃ hi : i.1 < P.card, edgePoints X top i =
      scaleTrace a b (pushPoint φ γ (D.strand (P.ribbon ⟨i.1, hi⟩) (P.time ⟨i.1, hi⟩))).2 := by
  obtain ⟨hi, e⟩ := hX.places top i
  refine ⟨hi, e.trans (Prod.ext rfl ?_)⟩
  show _ = ((D.strand _ _).2.2 - a) / (b - a)
  rw [P.isRow.height, ha]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A pushed picture has the horizontal points of the picture. -/
theorem hasOneHorizontalBetween_sliced {γ : ℝ × ℝ → ℝ} {E : Diagram A B}
    (h : D.IsSlicing W L γ E) {a b : ℝ} (hone : HasOneHorizontalBetween D a b) :
    HasOneHorizontalBetween (E.ofShape _ h.shape_eq) a b := by
  intro r s hs hm hz
  obtain ⟨h1, h2, h3⟩ :=
    hone r s hs hm ((sliced_deriv_height h.shape_eq h.push r s).symm.trans hz)
  exact ⟨h1, h2, fun r' s' hs' hm' hz' =>
    h3 r' s' hs' hm' ((sliced_deriv_height h.shape_eq h.push r' s').symm.trans hz')⟩

/-- **A slab with one cup**, between the places that an arc joins. -/
theorem hasSlabValue_cup (hPQ : P.height < Q.height)
    (hW : ∀ z ∈ Icc P.height Q.height, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc P.height Q.height)
    (hone : HasOneHorizontalBetween D P.height Q.height) {Lc Rc : List (C × Bool)} (V : C)
    (d : Bool) (hp : P.word = Lc ++ ([] ++ Rc)) (hq : Q.word = Lc ++ ([(V, d), (V, !d)] ++ Rc))
    (harc : ∀ i j : Fin Q.card, i.1 = Lc.length → j.1 = Lc.length + 1 →
      Q.ribbon i = Q.ribbon j ∧ ∀ s ∈ uIcc (Q.time i) (Q.time j),
        (D.strand (Q.ribbon i) s).2.2 ∈ Icc P.height Q.height) :
    HasSlabValue hθ D W L P Q ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [] Rc).hom ≫
        ((valuation θ V).gen (.cup d) : listObj signedObj [] ⟶
            listObj signedObj [(V, d), (V, !d)]) ▷ listObj signedObj Rc ≫
          (appIso signedObj [(V, d), (V, !d)] Rc).inv) ≫ (castIso signedObj hq).inv) := by
  intro γ E h X Y hX hY T hT
  have hcard : Q.card = Lc.length + (2 + Rc.length) := by
    simpa [Row.word, rowWord, Nat.add_comm, Nat.add_left_comm] using congrArg List.length hq
  let i₀ : Fin Q.card := ⟨Lc.length, by omega⟩
  let i₁ : Fin Q.card := ⟨Lc.length + 1, by omega⟩
  obtain ⟨hr, hmem⟩ := harc i₀ i₁ rfl rfl
  have htop : (Q.height - P.height) / (Q.height - P.height) = level true :=
    div_self (sub_ne_zero.2 hPQ.ne')
  rw [planarValue_cup_of_arc hθ hT (fun T' hT' => inCentrePlane_piece h.shape_eq hT' hW) hPQ
    hX.centred hY.centred h.front.annular hc (hasOneHorizontalBetween_sliced h hone)
    (Lc := Lc) (Mc' := [(V, d), (V, !d)]) (Rc := Rc) d rfl
    ((admits_genClass_iff _).2 ⟨V, rfl, rfl⟩) (Q.ribbon i₀) (Q.isRow.mem i₀) (Q.isRow.mem i₁)
    hmem (fun i hi => ?_) (fun i hi => ?_) (hX.word_eq.trans hp) (hY.word_eq.trans hq)]
  · erw [FramedHom.cval_cup hθ d V]
    simp only [Category.assoc, castIso_inv, castIso_hom_trans, castIso_hom_trans_assoc]
    rfl
  · obtain ⟨hi', e⟩ := hY.edgePoints_eq true htop i
    rw [e, show (⟨i.1, hi'⟩ : Fin Q.card) = i₀ from Fin.ext hi]
    rfl
  · obtain ⟨hi', e⟩ := hY.edgePoints_eq true htop i
    rw [e, show (⟨i.1, hi'⟩ : Fin Q.card) = i₁ from Fin.ext hi, hr]
    rfl

/-- **A slab with one cap**, between the places that an arc joins. -/
theorem hasSlabValue_cap (hPQ : P.height < Q.height)
    (hW : ∀ z ∈ Icc P.height Q.height, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc P.height Q.height)
    (hone : HasOneHorizontalBetween D P.height Q.height) {Lc Rc : List (C × Bool)} (V : C)
    (d : Bool) (hp : P.word = Lc ++ ([(V, !d), (V, d)] ++ Rc)) (hq : Q.word = Lc ++ ([] ++ Rc))
    (harc : ∀ i j : Fin P.card, i.1 = Lc.length → j.1 = Lc.length + 1 →
      P.ribbon i = P.ribbon j ∧ ∀ s ∈ uIcc (P.time i) (P.time j),
        (D.strand (P.ribbon i) s).2.2 ∈ Icc P.height Q.height) :
    HasSlabValue hθ D W L P Q ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [(V, !d), (V, d)] Rc).hom ≫
        ((valuation θ V).gen (.cap d) : listObj signedObj [(V, !d), (V, d)] ⟶
            listObj signedObj []) ▷ listObj signedObj Rc ≫
          (appIso signedObj [] Rc).inv) ≫ (castIso signedObj hq).inv) := by
  intro γ E h X Y hX hY T hT
  have hcard : P.card = Lc.length + (2 + Rc.length) := by
    simpa [Row.word, rowWord, Nat.add_comm, Nat.add_left_comm] using congrArg List.length hp
  let i₀ : Fin P.card := ⟨Lc.length, by omega⟩
  let i₁ : Fin P.card := ⟨Lc.length + 1, by omega⟩
  obtain ⟨hr, hmem⟩ := harc i₀ i₁ rfl rfl
  have hbot : (P.height - P.height) / (Q.height - P.height) = level false := by simp [level]
  rw [planarValue_cap_of_arc hθ hT (fun T' hT' => inCentrePlane_piece h.shape_eq hT' hW) hPQ
    hX.centred hY.centred h.front.annular hc (hasOneHorizontalBetween_sliced h hone)
    (Lc := Lc) (Mc := [(V, !d), (V, d)]) (Rc := Rc) d rfl
    ((admits_genClass_iff _).2 ⟨V, rfl, rfl⟩) (P.ribbon i₀) (P.isRow.mem i₀) (P.isRow.mem i₁)
    hmem (fun i hi => ?_) (fun i hi => ?_) (hX.word_eq.trans hp) (hY.word_eq.trans hq)]
  · erw [FramedHom.cval_cap hθ d V]
    simp only [Category.assoc, castIso_inv, castIso_hom_trans, castIso_hom_trans_assoc]
    rfl
  · obtain ⟨hi', e⟩ := hX.edgePoints_eq false hbot i
    rw [e, show (⟨i.1, hi'⟩ : Fin P.card) = i₀ from Fin.ext hi]
    rfl
  · obtain ⟨hi', e⟩ := hX.edgePoints_eq false hbot i
    rw [e, show (⟨i.1, hi'⟩ : Fin P.card) = i₁ from Fin.ext hi, hr]
    rfl

/-- **A slab with one coupon**, over the places from which arcs run into it. -/
theorem hasSlabValue_coupon (hPQ : P.height < Q.height)
    (hW : ∀ z ∈ Icc P.height Q.height, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc P.height Q.height →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons}
    (hends : ∀ r e top, (r, e) ∈ D.graph.legs c₀ top → e = !top ∧ D.graph.dir r = true)
    (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo P.height Q.height)
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc P.height Q.height → c = c₀)
    {Lc Mc Mc' Rc : List (C × Bool)}
    (f : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hf : Arrow.mk f = Arrow.mk (D.colouring.coupon c₀))
    (hlegs : ∀ top, (D.graph.legs c₀ top).map (fun p => (D.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (hMc : Mc ≠ []) (hp : P.word = Lc ++ (Mc ++ Rc)) (hq : Q.word = Lc ++ (Mc' ++ Rc))
    (harc : ∀ i : Fin P.card, i.1 = Lc.length ∨ i.1 + 1 = Lc.length + Mc.length →
      (P.ribbon i, true) ∈ D.graph.legs c₀ false ∧
        ∀ s ∈ Icc (P.time i) 1, (D.strand (P.ribbon i) s).2.2 ∈ Icc P.height Q.height) :
    HasSlabValue hθ D W L P Q ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        ((tensorListIso signedObj Mc).inv ≫ f ≫ (tensorListIso signedObj Mc').hom) ▷
          listObj signedObj Rc ≫ (appIso signedObj Mc' Rc).inv) ≫
      (castIso signedObj hq).inv) := by
  intro γ E h X Y hX hY T hT
  have hcard : P.card = Lc.length + (Mc.length + Rc.length) := by
    simpa [Row.word, rowWord] using congrArg List.length hp
  have hne₀ : ∃ top, D.graph.legs c₀ top ≠ [] := ⟨false, fun e => hMc (by simpa [e] using
    (hlegs false).symm)⟩
  have hbot : (P.height - P.height) / (Q.height - P.height) = level false := by simp [level]
  rw [planarValue_coupon_of_arcs hθ hT (fun T' hT' => inCentrePlane_piece h.shape_eq hT' hW) hPQ
    hX.centred hY.centred
    (fun r s hs hm hz => hmono r s hs hm ((sliced_deriv_height h.shape_eq h.push r s).symm.trans hz))
    (c₀ := c₀) hends (h.front.upright c₀) hne₀ hin honly (Lc := Lc) (Rc := Rc) f hf hlegs hMc
    (fun k hk => ?_) (hX.word_eq.trans hp) (hY.word_eq.trans hq)]
  · simp only [Category.assoc, castIso_inv, castIso_hom_trans, castIso_hom_trans_assoc]
  · have hpos : 0 < Mc.length := List.length_pos_iff.2 hMc
    let i : Fin P.card := ⟨Lc.length + k, by omega⟩
    obtain ⟨hleg, hmem⟩ := harc i (by simp only [i]; omega)
    refine ⟨P.ribbon i, hleg, P.time i, P.isRow.mem i, hmem, fun j hj => ?_⟩
    obtain ⟨hj', e⟩ := hX.edgePoints_eq false hbot j
    rw [e, show (⟨j.1, hj'⟩ : Fin P.card) = i from Fin.ext hj]
    rfl

/-- **A slab of crossings in layers**: the passes of the upper row are those of the lower one in
the order of the word, and of two arcs seen at one point the one of smaller depth is in front. -/
theorem hasSlabValue_braid (hPQ : P.height < Q.height)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc P.height Q.height)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc P.height Q.height →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {d : Fin P.card → ℕ} {w : List (ℕ × Bool)}
    (hw : IsLayered d w (List.finRange P.card) = true) (hy : braidList w P.word = Q.word)
    (harc : ∀ (i : Fin P.card) (j : Fin Q.card),
      (braidList w (List.finRange P.card))[j.1]? = some i → P.ribbon i = Q.ribbon j ∧
        ∀ s ∈ uIcc (P.time i) (Q.time j),
          (D.strand (P.ribbon i) s).2.2 ∈ Icc P.height Q.height)
    (hfront : ∀ (i i' : Fin P.card) (j j' : Fin Q.card),
      (braidList w (List.finRange P.card))[j.1]? = some i →
      (braidList w (List.finRange P.card))[j'.1]? = some i' →
      ∀ s ∈ uIcc (P.time i) (Q.time j), ∀ s' ∈ uIcc (P.time i') (Q.time j'),
        (D.strand (P.ribbon i) s).2 = (D.strand (P.ribbon i') s').2 →
          (D.strand (P.ribbon i) s).1 < (D.strand (P.ribbon i') s').1 → d i' < d i) :
    HasSlabValue hθ D W L P Q (braidTo signedObj w hy) := by
  intro γ E h X Y hX hY T hT
  have lX : X.colWord.length = P.card := by simp [hX.word_eq, Row.word, rowWord]
  -- the word, read on the places of the boundary
  obtain ⟨hwX, htop⟩ : ∃ _ : IsLayered (d ∘ Fin.cast lX) w (List.finRange _) = true,
      ∀ (j : ℕ) (i : Fin X.colWord.length),
        (braidList w (List.finRange X.colWord.length))[j]? = some i →
          (braidList w (List.finRange P.card))[j]? = some (i.cast lX) := by
    have : ∀ {k : ℕ} (e : k = P.card), ∃ _ : IsLayered (d ∘ Fin.cast e) w (List.finRange k) = true,
        ∀ (j : ℕ) (i : Fin k), (braidList w (List.finRange k))[j]? = some i →
          (braidList w (List.finRange P.card))[j]? = some (i.cast e) := by
      rintro k rfl
      exact ⟨hw, fun j i hj => hj⟩
    exact this lX
  set m := braidList w (List.finRange P.card)
  have hσ : ∀ i : Fin P.card, ∃ j : Fin Q.card, m[j.1]? = some i := fun i => by
    have hm : i ∈ m := (perm_braidList w _).mem_iff.2 (List.mem_finRange i)
    have hlt := List.idxOf_lt_length_iff.2 hm
    refine ⟨⟨m.idxOf i, ?_⟩, by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]⟩
    have := congrArg List.length hy
    simp only [length_braidList, Row.word, rowWord, List.length_ofFn] at this
    simpa [m, ← this] using hlt
  choose σ hσ using hσ
  have hbot : (P.height - P.height) / (Q.height - P.height) = level false := by simp [level]
  have htop' : (Q.height - P.height) / (Q.height - P.height) = level true :=
    div_self (sub_ne_zero.2 hPQ.ne')
  rw [planarValue_braid_of_arcs hθ hT hPQ hX.centred hY.centred hc
    (fun r s hs hm hz => hmono r s hs hm ((sliced_deriv_height h.shape_eq h.push r s).symm.trans hz))
    (fun _ _ _ => rfl) hwX (show braidList w X.colWord = Y.colWord by
      rw [hX.word_eq, hy, hY.word_eq])
    (fun i => P.ribbon (i.cast lX)) (fun i => P.time (i.cast lX))
    (fun i => Q.time (σ (i.cast lX))) (fun i => ?_) (fun i i' s hs s' hs' e hlt' => ?_)]
  · have cast : ∀ {u u' v v' : List (C × Bool)} (hu : u' = u) (hv : v' = v)
        (h : braidList w u = v) (h' : braidList w u' = v'),
        braidTo signedObj w h' = (castIso signedObj hu).hom ≫ braidTo signedObj w h ≫
          (castIso signedObj hv).inv := by
      intro u u' v v' hu hv h h'
      subst hu hv
      simp
    exact cast _ _ _ _
  · obtain ⟨hr, hmem⟩ := harc (i.cast lX) (σ (i.cast lX)) (hσ _)
    refine ⟨P.isRow.mem _, Q.isRow.mem _, hmem, ?_, fun j hj => ?_⟩
    · obtain ⟨hi, e⟩ := hX.edgePoints_eq false hbot i
      rw [e, show (⟨i.1, hi⟩ : Fin P.card) = i.cast lX from Fin.ext rfl]
      rfl
    · obtain ⟨hj', e⟩ := hY.edgePoints_eq true htop' j
      have ej : (⟨j.1, hj'⟩ : Fin Q.card) = σ (i.cast lX) := by
        obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.1 (htop _ _ hj)
        obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.1 (hσ (i.cast lX))
        exact Fin.ext (((perm_braidList w _).nodup_iff.2 (List.nodup_finRange _)).getElem_inj_iff.1
          (e₁.trans e₂.symm))
      rw [e, ej, hr]
      rfl
  · -- the push keeps who is in front
    set u := D.strand (P.ribbon (i.cast lX)) s with hu
    set v := D.strand (P.ribbon (i'.cast lX)) s' with hv
    change (pushPoint (windowWeight W) γ u).2 = (pushPoint (windowWeight W) γ v).2 at e
    have hz : u.2.2 = v.2.2 := (congrArg Prod.snd e :)
    have hyz : u.2 = v.2 := by
      refine Prod.ext ?_ hz
      have e₁ : u.2.1 + γ (u.2.1, u.2.2) = v.2.1 + γ (v.2.1, v.2.2) := congrArg Prod.fst e
      rw [← hz] at e₁
      exact (h.push.strictMono_slide u.2.2).injective e₁
    change (1 / 2 + windowWeight W u.2.2 * (u.1 - 1 / 2) : ℝ) <
      1 / 2 + windowWeight W v.2.2 * (v.1 - 1 / 2) at hlt'
    rw [hyz] at hlt'
    have hw : 0 ≤ windowWeight W v.2.2 := (h.push.weight_mem _).1
    exact hfront (i.cast lX) (i'.cast lX) (σ _) (σ _) (hσ _) (hσ _) s hs s' hs' hyz (by nlinarith)

end RibbonGraphB.Diagram

end
