/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredPlaces
import Canon.Lemmas.DefectTQFT.LaneEnds
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.CrossingModel

/-!
# Lanes for a layered word of crossings

For a word of crossings that is layered for depths of its strands there are lanes with these
strands, those of smaller depth in front, that begin in the order of the word's beginning and end
in the order of its end, and whose diagrams have the braid of the word as value.

## Main definitions

* `RibbonGraphB.Lanes.StandsAt`: the order of lanes at a time.

## Main results

* `RibbonGraphB.Lanes.exists_braidLanes`: the lanes of a word and their value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

universe v u

noncomputable section

namespace RibbonGraphB.Lanes

variable {n : ℕ}

/-- The lanes stand at a time in the order of a list, from left to right. -/
structure StandsAt (L : Lanes n) (t : ℝ) (l : List (Fin n)) : Prop where
  mem : ∀ i, i ∈ l
  ordered : l.Pairwise fun i j => (L.pos i t).2 < (L.pos j t).2

/-- Lanes that stand in one order have the same order. -/
theorem StandsAt.sameOrder {L M : Lanes n} {s t : ℝ} {l : List (Fin n)} (h : L.StandsAt s l)
    (h' : M.StandsAt t l) (hs : ∀ i, (L.pos i s).1 = 1 / 2) (ht : ∀ i, (M.pos i t).1 = 1 / 2) :
    SameOrder L M s t := by
  refine ⟨hs, ht, fun i j hij => ?_⟩
  set R := fun i j : Fin n => ((L.pos i s).2 < (L.pos j s).2 → (M.pos i t).2 < (M.pos j t).2) ∧
    ((L.pos j s).2 < (L.pos i s).2 → (M.pos j t).2 < (M.pos i t).2)
  have hR : l.Pairwise R := (h.ordered.and h'.ordered).imp fun {i j} ⟨a, b⟩ =>
    ⟨fun _ => b, fun c => absurd c a.not_gt⟩
  have hsym : Std.Symm R := ⟨fun _ _ r => ⟨r.2, r.1⟩⟩
  exact (hR.forall (h.mem i) (h.mem j) fun e => hij.ne (by rw [e])).1 hij

/-- Lanes numbered anew. -/
theorem exists_relabel {V : Type u} [Category.{v} V] {k : ℕ} (K : Lanes k) (e : Fin n ≃ Fin k)
    (col : Fin n → V) (dir : Fin n → Bool) (col' : Fin k → V) (dir' : Fin k → Bool)
    (hcol : ∀ i, col' (e i) = col i) (hdir : ∀ i, dir' (e i) = dir i) :
    ∃ M : Lanes n, (∀ i, M.pos i = K.pos (e i)) ∧
      (M.tracks col dir).figure = (K.tracks col' dir').figure ∧
      ∀ t, ((M.tracks col dir).boundary t).pts = ((K.tracks col' dir').boundary t).pts := by
  obtain rfl : n = k := by simpa using Fintype.card_congr e
  obtain rfl : col = col' ∘ e := funext fun i => (hcol i).symm
  obtain rfl : dir = dir' ∘ e := funext fun i => (hdir i).symm
  exact ⟨K.reindex e, fun _ => rfl, (K.tracks col' dir').figure_reindex e,
    fun t => MovingPoints.boundary_reindex (K.tracks col' dir') e t⟩

variable {C : Type u}

/-- The word of lanes at a time at which they stand in the order of a list. -/
theorem colWord_of_standsAt [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (L : Lanes n) (col : Fin n → C × Bool) {t : ℝ} {l : List (Fin n)} (h : L.StandsAt t l)
    {X : Boundary C}
    (hX : X.pts = ((L.tracks (fun i => (col i).1) fun i => (col i).2).boundary t).pts) :
    X.colWord = l.map col := by
  have hl : l.map (fun i => (L.pos i t, ((1 : ℝ), (0 : ℝ)), (col i).1, (col i).2)) =
      X.pointList := by
    refine Boundary.eq_pointList _ (List.pairwise_map.2 (h.ordered.imp fun hij => Or.inl hij))
      fun a => ?_
    simp [hX, tracks, MovingPoints.boundary, h.mem]
  rw [Boundary.colWord, ← hl, List.map_map]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Diagrams with one figure have one value. -/
theorem planarValue_congr (hθ : TensorCat.IsRibbon θ) {X Y X' Y' : Boundary C} {hX : X.IsCentred}
    {hY : Y.IsCentred} {hX' : X'.IsCentred} {hY' : Y'.IsCentred} (eX : X = X') (eY : Y = Y')
    {F : Diagram X Y} {G : Diagram X' Y'} (h : F.figure = G.figure) :
    planarValue hθ F hX hY = (castIso signedObj (congrArg Boundary.colWord eX)).hom ≫
      planarValue hθ G hX' hY' ≫ (castIso signedObj (congrArg Boundary.colWord eY.symm)).hom := by
  subst eX eY
  simp [planarValue, Diagram.presentedVal_eq_of_figure_eq hθ hX hY h]

/-- **Lanes after a slide after lanes** have the composite of the two values as value. -/
theorem exists_glue (hθ : TensorCat.IsRibbon θ) (col : Fin n → C × Bool) (L M : Lanes n)
    {rank : Fin n → ℝ} (hL : L.Layered rank) (hM : M.Layered rank) {l : List (Fin n)}
    (hl : L.StandsAt 1 l) (hl' : M.StandsAt 0 l) :
    ∃ N : Lanes n, N.Layered rank ∧ (∀ i, N.pos i 0 = L.pos i 0) ∧
      (∀ i, N.pos i 1 = M.pos i 1) ∧
      ∀ (X Y : Boundary C) (hX : X.IsCentred) (hY : Y.IsCentred) (T : Diagram X Y),
        X.pts = ((N.tracks (fun i => (col i).1) fun i => (col i).2).boundary 0).pts →
        Y.pts = ((N.tracks (fun i => (col i).1) fun i => (col i).2).boundary 1).pts →
        T.figure = (N.tracks (fun i => (col i).1) fun i => (col i).2).figure →
        ∃ ex em ey, planarValue hθ T hX hY = (castIso signedObj ex).hom ≫
          planarValue hθ (L.tracks (fun i => (col i).1) fun i => (col i).2).diagram
            (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _) ≫
          (castIso signedObj em).hom ≫
          planarValue hθ (M.tracks (fun i => (col i).1) fun i => (col i).2).diagram
            (M.isCentred_tracks_zero _ _) (M.isCentred_tracks_one _ _) ≫
          (castIso signedObj ey).hom := by
  set c := fun i => (col i).1
  set dd := fun i => (col i).2
  obtain ⟨-, -, hlt⟩ := hl.sameOrder hl' L.fst_one M.fst_zero
  set S := slide (fun i => (L.pos i 1).2) (fun i => (M.pos i 0).2) (fun i => (L.pos_mem i 1).2)
    (fun i => (M.pos_mem i 0).2) (snd_injective_of_fst L.fst_one) hlt with hS
  have hSM : ∀ i, S.pos i 1 = M.pos i 0 := fun i => by
    rw [hS, slide_pos_one]
    exact Prod.ext (M.fst_zero i).symm rfl
  have hS0 : ∀ i, S.pos i 0 = L.pos i 1 := fun i => by
    rw [hS, slide_pos_zero]
    exact Prod.ext (L.fst_one i).symm rfl
  set U := S.concat M hSM
  have hLU : ∀ i, L.pos i 1 = U.pos i 0 := fun i => by rw [concat_pos_zero, hS0]
  set N := L.concat U hLU
  refine ⟨N, hL.concat ((layered_slide _ _ _ _ _).concat hM hSM) hLU,
    fun i => concat_pos_zero _ _ _ i,
    fun i => (concat_pos_one _ _ _ i).trans (concat_pos_one _ _ _ i), ?_⟩
  intro X Y hX hY T hXp hYp hT
  obtain rfl : X = (N.tracks c dd).boundary 0 := Boundary.eq_of_pts_eq hXp
  obtain rfl : Y = (N.tracks c dd).boundary 1 := Boundary.eq_of_pts_eq hYp
  have hw : ((S.tracks c dd).boundary 0).pointList.map Boundary.ptObj =
      ((S.tracks c dd).boundary 1).pointList.map Boundary.ptObj :=
    map_ptObj_eq_of_order c dd ⟨S.fst_zero, S.fst_one, fun i j hij => by
      rw [hS0, hS0] at hij
      rw [hSM, hSM]
      exact hlt i j hij⟩
  obtain ⟨a₀, -, a₂⟩ := boundary_concat c dd L U hLU
  obtain ⟨-, -, b₂⟩ := boundary_concat c dd S M hSM
  have key : ∀ {A X₁ Y₁ X₂ Y₂ B : Boundary C} (f : X₁.evalObj ⟶ Y₁.evalObj)
      (g : X₂.evalObj ⟶ Y₂.evalObj) (e₀ : A.evalObj = X₁.evalObj) (e₁ : Y₁.evalObj = X₂.evalObj)
      (e₂ : Y₂.evalObj = B.evalObj) (w₀ : A.colWord = X₁.colWord) (w₁ : Y₁.colWord = X₂.colWord)
      (w₂ : Y₂.colWord = B.colWord),
      A.evalObjIso.inv ≫ (eqToHom e₀ ≫ f ≫ eqToHom e₁ ≫ g ≫ eqToHom e₂) ≫ B.evalObjIso.hom =
        (castIso signedObj w₀).hom ≫ (X₁.evalObjIso.inv ≫ f ≫ Y₁.evalObjIso.hom) ≫
          (castIso signedObj w₁).hom ≫ (X₂.evalObjIso.inv ≫ g ≫ Y₂.evalObjIso.hom) ≫
            (castIso signedObj w₂).hom := by
    intro A X₁ Y₁ X₂ Y₂ B f g e₀ e₁ e₂ w₀ w₁ w₂
    rw [← evalObjIso_inv_eqToHom_hom w₀ e₀, ← evalObjIso_inv_eqToHom_hom w₁ e₁,
      ← evalObjIso_inv_eqToHom_hom w₂ e₂]
    simp
  have em : ((L.tracks c dd).boundary 1).colWord = ((M.tracks c dd).boundary 0).colWord :=
    (colWord_of_standsAt L col hl rfl).trans (colWord_of_standsAt M col hl' rfl).symm
  refine ⟨congrArg Boundary.colWord a₀, em, congrArg Boundary.colWord (b₂.trans a₂), ?_⟩
  rw [planarValue, Diagram.presentedVal_eq_of_figure_eq hθ hX hY
    (hT.trans (N.tracks c dd).figure_diagram.symm), presentedVal_concat hθ c dd,
    presentedVal_concat hθ c dd,
    presentedVal_slide hθ c dd (fun i => (L.pos_mem i 1).2) (fun i => (M.pos_mem i 0).2)
      (snd_injective_of_fst L.fst_one) hlt hw]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  simpa only [Category.assoc, planarValue] using
    key _ _ _ _ _ (congrArg Boundary.colWord a₀) em (congrArg Boundary.colWord (b₂.trans a₂))

/-- **Lanes of a layered word of crossings**, with the braid of the word as value. -/
theorem exists_braidLanes (hθ : TensorCat.IsRibbon θ) (col : Fin n → C × Bool) {d : Fin n → ℕ} :
    ∀ (w : List (ℕ × Bool)) (l : List (Fin n)), (∀ i, i ∈ l) → l.Nodup →
      IsLayered d w l = true →
      ∃ M : Lanes n, M.Layered (fun i => -(d i : ℝ)) ∧ M.StandsAt 0 l ∧
        M.StandsAt 1 (braidList w l) ∧
        ∀ (X Y : Boundary C) (hX : X.IsCentred) (hY : Y.IsCentred) (T : Diagram X Y),
          X.pts = ((M.tracks (fun i => (col i).1) fun i => (col i).2).boundary 0).pts →
          Y.pts = ((M.tracks (fun i => (col i).1) fun i => (col i).2).boundary 1).pts →
          T.figure = (M.tracks (fun i => (col i).1) fun i => (col i).2).figure →
          ∀ (ex : X.colWord = l.map col) (ey : (braidList w l).map col = Y.colWord),
            planarValue hθ T hX hY = (castIso signedObj ex).hom ≫
              braidTo signedObj w (braidList_map col w l) ≫ (castIso signedObj ey).hom
  | [], l, hall, hnd, _ => by
    set a : Fin n → ℝ := fun i => ((l.idxOf i : ℝ) + 1) / (l.length + 1) with ha'
    have ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := fun i => by
      have : (l.idxOf i : ℝ) < l.length := by exact_mod_cast List.idxOf_lt_length_iff.2 (hall i)
      exact ⟨by simp only [a]; positivity, by
        simp only [a]; rw [div_lt_one (by positivity)]; linarith⟩
    have hainj : Function.Injective a := fun i j h => by
      have : l.idxOf i = l.idxOf j := by
        simp only [a] at h
        rw [div_left_inj' (by positivity), add_left_inj] at h
        exact_mod_cast h
      exact (List.idxOf_inj (hall i)).1 this
    set S := slide a a ha ha hainj fun _ _ h => h with hS
    have hstand : ∀ t, (∀ i, (S.pos i t).2 = a i) → S.StandsAt t l := fun t ht => ⟨hall, by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [ht, ht]
      simp only [a, hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj]
      gcongr⟩
    have h0 : S.StandsAt 0 l := hstand 0 fun i => by rw [hS, slide_pos_zero]
    have h1 : S.StandsAt 1 l := hstand 1 fun i => by rw [hS, slide_pos_one]
    refine ⟨S, layered_slide _ _ _ _ _, h0, h1, ?_⟩
    intro X Y hX hY T hXp hYp hT ex ey
    obtain rfl := Boundary.eq_of_pts_eq hXp
    obtain rfl := Boundary.eq_of_pts_eq hYp
    have hw := map_ptObj_eq_of_order (fun i => (col i).1) (fun i => (col i).2)
      (h0.sameOrder h1 S.fst_zero S.fst_one)
    rw [planarValue, Diagram.presentedVal_eq_of_figure_eq hθ hX hY
      (hT.trans (MovingPoints.figure_diagram _).symm),
      presentedVal_slide hθ _ _ ha ha hainj (fun _ _ h => h) hw,
      evalObjIso_inv_eqToHom_hom (ex.trans ey)]
    simp only [braidTo, braidMap, braidList, Category.id_comp]
    exact ((castIso_hom_trans signedObj ex ey).symm).trans
      (congrArg (_ ≫ ·) (by simp))
  | s :: w, l, hall, hnd, hlay => by
    obtain ⟨lc, a, b, rc, rfl, hlen, hne, hs, hlay'⟩ := IsLayered.exists_cons hlay
    obtain ⟨i, p⟩ := s
    simp only at hlen hs
    subst hlen
    set L₀ := lc ++ a :: b :: rc with hL₀
    have hperm : (lc ++ b :: a :: rc).Perm L₀ := List.Perm.append_left _ (List.Perm.swap a b rc)
    obtain ⟨M, hM, hM0, hM1, hMv⟩ := exists_braidLanes hθ col w (lc ++ b :: a :: rc)
      (fun x => hperm.mem_iff.2 (hall x)) (hperm.nodup_iff.2 hnd) hlay'
    -- the crossing, numbered by the strands
    have hn : L₀.length = n := by
      rw [← List.toFinset_card_of_nodup hnd, Finset.eq_univ_of_forall
        (s := L₀.toFinset) fun x => List.mem_toFinset.2 (hall x), Finset.card_univ, Fintype.card_fin]
    have hk : crossingSize (lc.map col) (rc.map col) = L₀.length := by
      simp [crossingSize, RibbonDiagramB.ends_listRow, L₀]
      omega
    let f : Fin n → Fin (crossingSize (lc.map col) (rc.map col)) := fun x =>
      ⟨L₀.idxOf x, by rw [hk]; exact List.idxOf_lt_length_iff.2 (hall x)⟩
    have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
      ⟨fun x y h => (List.idxOf_inj (hall x)).1 (congrArg Fin.val h), by simp [hk, hn]⟩
    set e := Equiv.ofBijective f hf
    have hmap : L₀.map col = lc.map col ++ col a :: col b :: rc.map col := by simp [L₀]
    have hcol : ∀ x, crossingColour (col a) (col b) (lc.map col) (rc.map col) (e x) = col x := by
      intro x
      have hx := List.idxOf_lt_length_iff.2 (hall x)
      rw [crossingColour_eq_getElem _ _ _ _ _ (by rw [← hmap, List.length_map]; exact hx)]
      simp only [← hmap, List.getElem_map]
      exact congrArg col (List.getElem_idxOf hx)
    obtain ⟨K, hKpos, hKfig, hKpts⟩ := exists_relabel
      (crossingLanes p (lc.map col) (rc.map col)) e (fun x => (col x).1) (fun x => (col x).2)
      (fun q => (crossingColour (col a) (col b) (lc.map col) (rc.map col) q).1)
      (fun q => (crossingColour (col a) (col b) (lc.map col) (rc.map col) q).2)
      (fun x => congrArg Prod.fst (hcol x)) (fun x => congrArg Prod.snd (hcol x))
    have hl : (RibbonDiagramB.ends (RibbonDiagramB.listRow (lc.map col))).length = lc.length := by
      rw [RibbonDiagramB.ends_listRow, List.length_map]
    have hK : K.Layered fun x => -(d x : ℝ) := by
      have hb : ∀ (j : ℕ) (hj : j < L₀.length) q, q.1 = j → e.symm q = L₀[j] := by
        intro j hj q hq
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (hq.trans (hnd.idxOf_getElem j hj).symm)
      have hlayered : (crossingLanes p (lc.map col) (rc.map col)).Layered
          fun q => -(d (e.symm q) : ℝ) := by
        refine layered_crossingLanes p _ _ ?_
        have mid : ∀ m : Fin 2, (Fin.castAdd (RibbonDiagramB.ends
            (RibbonDiagramB.listRow (rc.map col))).length (Fin.natAdd (RibbonDiagramB.ends
              (RibbonDiagramB.listRow (lc.map col))).length m) :
                Fin (crossingSize (lc.map col) (rc.map col))).1 = lc.length + m.1 := fun m => by
          simp [hl]
        rw [hb lc.length (by simp [L₀]) _ (mid 0), hb (lc.length + 1) (by simp [L₀]) _ (mid 1)]
        simp only [L₀, List.getElem_append_right le_rfl,
          List.getElem_append_right (Nat.le_succ _), Nat.sub_self,
          List.getElem_cons_zero, neg_lt_neg_iff, Nat.cast_lt]
        cases p
        · simpa using lt_of_le_of_ne (not_lt.1 (of_decide_eq_false hs.symm)) hne.symm
        · simpa using of_decide_eq_true hs.symm
      intro t x y
      simpa only [hKpos, Equiv.symm_apply_apply] using hlayered t (e x) (e y)
    have hK0 : K.StandsAt 0 L₀ := ⟨hall, by
      rw [List.pairwise_iff_getElem]
      intro j j' hj hj' hjj'
      rw [hKpos, hKpos]
      refine snd_crossingLanes_zero_lt p _ _ _ _ ?_
      show L₀.idxOf _ < L₀.idxOf _
      rw [hnd.idxOf_getElem j hj, hnd.idxOf_getElem j' hj']
      exact hjj'⟩
    have hK1 : K.StandsAt 1 (lc ++ b :: a :: rc) := ⟨fun x => hperm.mem_iff.2 (hall x), by
      rw [List.pairwise_iff_getElem]
      intro j j' hj hj' hjj'
      rw [hKpos, hKpos]
      refine snd_crossingLanes_lt p _ _ _ _ ?_
      have pos : ∀ (q : ℕ) (hq : q < (lc ++ b :: a :: rc).length),
          Equiv.swap lc.length (lc.length + 1) (L₀.idxOf ((lc ++ b :: a :: rc)[q])) = q := by
        intro q hq
        have e := getElem?_exchange lc a b rc q
        rw [List.getElem?_eq_getElem hq, eq_comm, List.getElem?_eq_some_iff] at e
        obtain ⟨hq', e⟩ := e
        rw [← e, hnd.idxOf_getElem _ hq', Equiv.swap_apply_self]
      show Equiv.swap (lc.map col).length ((lc.map col).length + 1) (L₀.idxOf _) <
        Equiv.swap (lc.map col).length ((lc.map col).length + 1) (L₀.idxOf _)
      rw [List.length_map, pos j hj, pos j' hj']
      exact hjj'⟩
    obtain ⟨N, hN, hN0, hN1, hNv⟩ := exists_glue hθ col K M hK hM hK1 hM0
    have hbl : braidList ((lc.length, p) :: w) L₀ = braidList w (lc ++ b :: a :: rc) :=
      congrArg (braidList w) (swapAt_append lc a b rc)
    refine ⟨N, hN, ⟨hall, hK0.ordered.imp fun {i j} h => by rwa [hN0, hN0]⟩,
      ⟨fun x => (perm_braidList _ L₀).mem_iff.2 (hall x),
        hbl ▸ hM1.ordered.imp fun {i j} h => by rwa [hN1, hN1]⟩, ?_⟩
    intro X Y hX hY T hXp hYp hT ex ey
    obtain ⟨ex', em, ey', hv⟩ := hNv X Y hX hY T hXp hYp hT
    obtain ⟨eX, eY, E, hE, hval⟩ :=
      exists_crossingDiagram p (col a) (col b) (lc.map col) (rc.map col) hθ
    have hKd : planarValue hθ (K.tracks (fun i => (col i).1) fun i => (col i).2).diagram
        (K.isCentred_tracks_zero _ _) (K.isCentred_tracks_one _ _) = _ :=
      (planarValue_congr hθ
        (Boundary.eq_of_pts_eq ((hKpts 0).trans (boundary_crossingLanes_zero p _ _ _ _).symm))
        (Boundary.eq_of_pts_eq ((hKpts 1).trans (boundary_crossingLanes_one p _ _ _ _).symm))
        (((MovingPoints.figure_diagram _).trans hKfig).trans hE.symm)).trans
          (congrArg (fun z => _ ≫ z ≫ _) hval)
    have hMd := hMv _ _ (M.isCentred_tracks_zero _ _) (M.isCentred_tracks_one _ _)
      (M.tracks (fun i => (col i).1) fun i => (col i).2).diagram rfl rfl
      (MovingPoints.figure_diagram _) (colWord_of_standsAt M col hM0 rfl)
      (colWord_of_standsAt M col hM1 rfl).symm
    rw [hv, hKd, hMd]
    have fin : ∀ {lc' rc' u u' v v' k z : List (C × Bool)} {a' b' : C × Bool} {i : ℕ}
        (_ : i = lc'.length) (hu : u' = u) (hx : u = lc' ++ a' :: b' :: rc')
        (hw : lc' ++ b' :: a' :: rc' = v) (h' : braidList w v = v')
        (h : braidList ((i, p) :: w) u = k) (hy : v' = z) (hy' : k = z),
        (castIso signedObj (hu.trans hx)).hom ≫
          listWhiskerLeft signedObj lc' (passMap signedObj p a' [b'] rc') ≫
            (castIso signedObj hw).hom ≫ braidTo signedObj w h' ≫ (castIso signedObj hy).hom =
        (castIso signedObj hu).hom ≫ braidTo signedObj ((i, p) :: w) h ≫
          (castIso signedObj hy').hom := by
      intro lc' rc' u u' v v' k z a' b' i hi hu hx hw h' h hy hy'
      subst hi hu hx hw hy hy'
      simp [braidTo_cons signedObj p w h h']
    simp only [Category.assoc, castIso_inv, castIso_hom_trans_assoc, castIso_hom_trans]
    exact fin (List.length_map _).symm ex hmap _ _ _ _ _

end RibbonGraphB.Lanes

end
