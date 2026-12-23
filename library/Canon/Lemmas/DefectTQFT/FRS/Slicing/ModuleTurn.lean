/-
A piece without coupons of a planar diagram with a line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleCoupon

/-!
# Turns beside the line

In a piece without coupons and with at most one turn of a planar diagram with a line, the ribbon
with the turn is off the tail, which passes on its right.  So the description of the row below
the piece by an absorbed word gives one of the row above.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_edgeRibbons`: the ribbons at the edge points.
* `DefectTQFT.FrobeniusNetwork.IsModulePlane.isFilledTo_turn`: the step.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB TangleB TangleB.RibbonCat
  Autonomous Autonomous.WordCat

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

/-- **The ribbons at the edge points**, with colours that the tangle admits. -/
theorem exists_edgeRibbons [Nonempty (Fin D.graph.ribbons)] (h0 : D.graph.coupons = 0) (hX : X.IsCentred) (hY : Y.IsCentred) :
    ∃ ρ : Bool → List (Fin D.graph.ribbons),
      (∀ top, (ρ top).map D.colouring.ribbon = (if top then Y else X).colWord.map Prod.fst ∧
        ∀ (i : Fin (if top then Y else X).colWord.length) (hi : i.1 < (ρ top).length),
          ∃ e, (D.strand (ρ top)[i.1] (level e)).2 = edgePoints (if top then Y else X) top i) ∧
      (D.tangleClass h0 hX hY).Admits (ρ false) (ρ true) := by
  let col : Fin D.graph.numArcs → Fin D.graph.ribbons := fun i => (D.graph.arcEquiv i).1
  refine ⟨fun top => ((D.tangle h0 hX hY).toTangleB.colWord col top).map Prod.fst,
    fun top => ⟨?_, fun i hi => ?_⟩,
    (TangleB.FramedHom.isClassOf_mk _ _).admits_iff.2
      ((TangleB.admits_iff_exists_colWord _).2 ⟨col, rfl, rfl⟩)⟩
  · have hB : (if top then Y else X).IsCentred := by cases top <;> assumption
    have h := congrArg (List.map Prod.fst) (D.map_ends_eq_map_points h0 hX hY D.graph.arcEquiv
      D.graph.circleEquiv top (TangleB.mem_faceEnds _ top) (TangleB.pairwise_faceEnds _ top)
      (fun a => (if top then Y else X).mem_pointList) hB.pairwise_pointList)
    simp only [TangleB.colWord, List.map_map] at h ⊢
    exact h.trans (List.map_map).symm
  · have hl : ((D.tangle h0 hX hY).toTangleB.colWord col top).map Prod.fst =
        ((D.tangle h0 hX hY).toTangleB.faceEnds top).map fun e => col e.1 := by
      rw [TangleB.colWord, List.map_map]
      rfl
    have h := List.getElem_of_eq (map_endTrace_faceEnds h0 hX hY top).symm (i := i.1) (by simp)
    rw [List.getElem_ofFn, List.getElem_map] at h
    have hj : i.1 < ((D.tangle h0 hX hY).toTangleB.faceEnds top).length := by
      simpa [hl] using hi
    set fe := ((D.tangle h0 hX hY).toTangleB.faceEnds top)[i.1]'hj with hfe
    refine ⟨xor fe.2 (D.graph.dir (col fe.1)), ?_⟩
    rw [h]
    simp only [hl, List.getElem_map]
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Coloured points with colours and signs given in two parts. -/
theorem eq_row_append {α : Type*} (A : C) {v : List (C × Bool)} {ρ₀ ρ₁ : List α}
    {σ₀ σ₁ : List Bool} (col : α → C) (hf : v.map Prod.fst = (ρ₀ ++ ρ₁).map col)
    (hs : v.map Prod.snd = σ₀ ++ σ₁) (h₀ : ∀ x ∈ ρ₀, col x = A) (hl : σ₀.length = ρ₀.length) :
    v = row A σ₀ ++ (ρ₁.map col).zip σ₁ := by
  have e : v = (v.map Prod.fst).zip (v.map Prod.snd) := by
    rw [List.zip_map', List.map_id']
  rw [e, hf, hs, List.map_append, List.zip_append (by simp [hl])]
  refine congrArg (· ++ _) (List.ext_getElem (by simp [row, hl]) fun n h₁ h₂ => ?_)
  simp only [row, List.getElem_zip, List.getElem_map, Prod.mk.injEq, and_true]
  exact h₀ _ (List.getElem_mem _)

/-- The colours admitted by the class of the empty word. -/
theorem admits_wordClass_nil {S : Type*} [Nonempty S] {v w : List Bool}
    (hp : IsPath (S := RibbonCat.sig) v [] w) {α β : List S} :
    (FramedHom.stacking.wordClass [] hp).Admits α β ↔ α = β ∧ α.length = v.length := by
  obtain rfl : v = w := hp
  exact FramedHom.admits_strands_iff v

/-- The colours admitted by the class of a word with one slab. -/
theorem admits_wordClass_one {S : Type*} {v w : List Bool} (t : Slab RibbonCat.sig)
    (hp : IsPath (S := RibbonCat.sig) v [t] w) {α β : List S} :
    (FramedHom.stacking.wordClass [t] hp).Admits α β ↔
      (FramedHom.stacking.slabClass t).Admits α β := by
  obtain rfl : v = t.src := hp.1
  obtain rfl : t.tgt = w := hp.2
  rw [FramedHom.stacking.wordClass_singleton]

variable {A : C} [FrobeniusObj A] {u : List (C × Bool)}
  {Absorbs : ∀ τ : List (C × Bool), (A ⊗ listObj signedObj u ⟶ listObj signedObj τ) → Prop}

/-- A reading between equal words. -/
theorem Reads.of_eq {v v' w w' : List (C × Bool)} {p q : ℕ}
    {f : listObj signedObj v ⟶ listObj signedObj w} {g : pow A p ⟶ pow A q} (h : Reads A f g)
    (e : v' = v) (e' : w' = w) :
    Reads A ((castIso signedObj e).hom ≫ f ≫ (castIso signedObj e').inv) g := by
  subst e e'
  simpa using h

/-- A description up to a height moved along an equality of the rows. -/
theorem IsFilledTo.of_eq {v v' : List (C × Bool)} {f : listObj signedObj u ⟶ listObj signedObj v}
    {onTail : Fin v.length → Prop} {K : (Fin v.length → Bool) → ℕ}
    (h : IsFilledTo A Absorbs f onTail K) (e : v = v')
    {F : listObj signedObj v ⟶ listObj signedObj v'} (hF : F = (castIso signedObj e).hom)
    {onTail' : Fin v'.length → Prop}
    (htag : ∀ i, onTail' i ↔ onTail (i.cast (congrArg List.length e.symm)))
    {K' : (Fin v'.length → Bool) → ℕ}
    (hK : ∀ t, K' t = K fun i => t (i.cast (congrArg List.length e))) :
    IsFilledTo A Absorbs (f ≫ F) onTail' K' := by
  subst e
  obtain rfl : onTail' = onTail := funext fun i => propext (htag i)
  obtain rfl : K' = K := funext hK
  rw [hF, castIso_refl, Iso.refl_hom, Category.comp_id]
  exact h

variable {tail : Fin D.graph.ribbons → Prop}

/-- A tail ribbon meets an edge in one point. -/
theorem IsModulePlane.level_injective (hD : IsModulePlane A D tail Absorbs)
    {r : Fin D.graph.ribbons} (hr : tail r) {e e' : Bool}
    (h : (D.strand r (level e)).2.2 = (D.strand r (level e')).2.2) : e = e' := by
  have hm : StrictMonoOn (fun s => (D.strand r s).2.2) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (D.strand_contDiff r).continuous.snd.snd.continuousOn fun s hs => ?_
    rw [← TangleB.Curve.deriv_snd_snd ((D.strand_contDiff r).differentiable (by simp) s)]
    exact (hD.rises r hr).2 s (interior_subset hs)
  have := hm.injOn (by cases e <;> simp [level]) (by cases e' <;> simp [level]) h
  cases e <;> cases e' <;> simp [level] at this ⊢

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of a class between equal words. -/
theorem cval_congr (hθ : TensorCat.IsRibbon θ) {v w : List Bool} (F : FramedHom v w)
    {vb vb' vt vt' : List (C × Bool)} (e : vb = vb') (e' : vt = vt') :
    F.cval hθ vb vt =
      (castIso signedObj e).hom ≫ F.cval hθ vb' vt' ≫ (castIso signedObj e').inv := by
  subst e e'
  simp

open Classical in
/-- **A piece without coupons beside the line.** -/
theorem IsModulePlane.isFilledTo_turn (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hD : IsModulePlane A D tail Absorbs)
    (h0 : D.graph.coupons = 0) (hX : X.IsCentred) (hY : Y.IsCentred) (hone : D.HasAtMostOneTurn)
    {f : listObj signedObj u ⟶ listObj signedObj X.colWord}
    {K : (Fin X.colWord.length → Bool) → ℕ}
    (h : IsFilledTo A Absorbs f (fun i => edgePoints X false i ∈ tailTrace D tail) K) :
    IsFilledTo A Absorbs (f ≫ planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => ∑ s, K s * Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim s t)) := by
  obtain ⟨τ, φ, m, w, habs, hτ, hf, htag, hK⟩ := id h
  have : Nonempty (Fin D.graph.ribbons) := by
    have hl : 0 < X.colWord.length := by
      have := hf.length_eq
      have := List.length_pos_iff.2 hτ
      omega
    rw [Boundary.colWord, List.length_map] at hl
    obtain ⟨b, -⟩ := D.boundary_covered false _ (X.mem_pointList.1 (List.getElem_mem hl))
    exact ⟨b.1⟩
  obtain ⟨ρ, hρ, hadm⟩ := exists_edgeRibbons h0 hX hY
  have hlen : ∀ top, (ρ top).length = (if top then Y else X).colWord.length := fun top => by
    simpa using congrArg List.length (hρ top).1
  have hsort : ∀ top, (ρ top).Pairwise fun r r' => tail r → tail r' := fun top => by
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij ht => by_contra fun ht' => ?_
    have hB : (if top then Y else X).IsCentred := by cases top <;> assumption
    obtain ⟨e, he⟩ := (hρ top).2 ⟨i, hlen top ▸ hi⟩ hi
    obtain ⟨e', he'⟩ := (hρ top).2 ⟨j, hlen top ▸ hj⟩ hj
    have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
    have h := hD.side _ _ ht ht' _ (hlev e) _ (hlev e') (by rw [he, he']; rfl)
    rw [he, he'] at h
    exact lt_asymm h (List.pairwise_iff_getElem.1 hB.pairwise_pointList i j
      (by rw [hlen top, Boundary.colWord, List.length_map] at hi; exact hi)
      (by rw [hlen top, Boundary.colWord, List.length_map] at hj; exact hj) hij)
  have hmem : ∀ top (i : Fin (if top then Y else X).colWord.length),
      edgePoints (if top then Y else X) top i ∈ tailTrace D tail ↔
        tail ((ρ top)[i.1]'((hlen top).symm ▸ i.2)) := fun top i => by
    obtain ⟨e, he⟩ := (hρ top).2 i ((hlen top).symm ▸ i.2)
    rw [← he, hD.mem_tailTrace_iff _ (by cases e <;> simp [level])]
  -- the ribbons at a turn are off the tail
  have hturn : ∀ top (L R : List (Fin D.graph.ribbons)) x, ρ top = L ++ ([x, x] ++ R) →
      (∀ y ∈ L, ¬ tail y) ∧ ¬ tail x := by
    intro top L R x e
    have hx : ¬ tail x := fun hx => by
      have hB : (if top then Y else X).IsCentred := by cases top <;> assumption
      have hL : L.length + 1 < (ρ top).length := by simp [e]
      obtain ⟨e₁, he₁⟩ := (hρ top).2 ⟨L.length, by rw [← hlen]; omega⟩ (show L.length < _ by omega)
      obtain ⟨e₂, he₂⟩ := (hρ top).2 ⟨L.length + 1, by rw [← hlen]; omega⟩ hL
      have g₁ : (ρ top)[L.length]'(by omega) = x := by simp [e]
      have g₂ : (ρ top)[L.length + 1]'hL = x := by simp [e]
      simp only [g₁] at he₁
      simp only [g₂] at he₂
      obtain rfl := hD.level_injective hx (e := e₁) (e' := e₂) (by rw [he₁, he₂]; rfl)
      exact absurd (congrArg Prod.fst (he₁.symm.trans he₂)) (List.pairwise_iff_getElem.1
        hB.pairwise_pointList L.length (L.length + 1)
        (by rw [hlen top, Boundary.colWord, List.length_map] at hL; omega)
        (by rw [hlen top, Boundary.colWord, List.length_map] at hL; exact hL)
        L.length.lt_succ_self).ne
    refine ⟨fun y hy hyt => hx ?_, hx⟩
    have hp := hsort top
    rw [e] at hp
    exact (List.pairwise_append.1 hp).2.2 y hy x (by simp) hyt
  have hval : planarValue hθ D hX hY =
      (D.tangleClass h0 hX hY).cval hθ X.colWord Y.colWord := by
    rw [planarValue, Diagram.presentedVal_eq_val hθ hX hY hD.isUpright.annular,
      Diagram.val_eq_freeVal hθ h0 hX hY, Diagram.freeVal]
    simp
  simp only [card_colourings_free h0 hX hY hD.isUpright.inPlane hD.isUpright.annular, hval]
  obtain ⟨W, hW, hshape⟩ :=
    hD.isUpright.inPlane.exists_isMorseWord h0 hX hY hD.isUpright.annular hone
  obtain ⟨hp, hclass⟩ :=
    hD.isUpright.inPlane.exists_tangleClass_eq_wordClass h0 hX hY hD.isUpright.annular hW
  have hnc : (FramedHom.stacking.wordClass W hp).NoCircles :=
    hclass ▸ D.noCircles_tangleClass h0 hX hY hD.isUpright.annular
  rw [hclass] at hadm ⊢
  have : Nonempty C := ⟨A⟩
  rcases hshape with rfl | ⟨l, s, r, hW'⟩
  · -- no turn
    have hsigns : X.signs = Y.signs := hp
    have hρeq : ρ false = ρ true := ((admits_wordClass_nil hp).1 hadm).1
    have hword : X.colWord = Y.colWord := by
      have hzip : ∀ v : List (C × Bool), (v.map Prod.fst).zip (v.map Prod.snd) = v := fun v => by
        rw [List.zip_map', List.map_id']
      rw [← hzip X.colWord, ← hzip Y.colWord,
        show X.colWord.map Prod.fst = Y.colWord.map Prod.fst from
          (hρ false).1.symm.trans ((congrArg (List.map _) hρeq).trans (hρ true).1),
        show X.colWord.map Prod.snd = Y.colWord.map Prod.snd from
          hX.signs_eq.symm.trans (hsigns.trans hY.signs_eq)]
    refine h.of_eq hword ?_ (fun i => ?_) fun t => ?_
    · have : ∀ (u₀ u₁ : List Bool) (vb vt : List (C × Bool))
          (hp : IsPath (S := RibbonCat.sig) u₀ [] u₁) (e : vb = vt), vb.map Prod.snd = u₀ →
          (FramedHom.stacking.wordClass [] hp).cval hθ vb vt = (castIso signedObj e).hom := by
        rintro u₀ u₁ vb _ hp rfl hu
        cases (hp : u₀ = u₁)
        exact FramedHom.cval_strands_of_eq hθ vb hu
      exact this _ _ _ _ hp hword hX.signs_eq.symm
    · rw [show (edgePoints Y true i ∈ _) ↔ _ from hmem true i,
        show (edgePoints X false _ ∈ _) ↔ _ from hmem false (i.cast _)]
      simp only [hρeq]
      rfl
    · rw [Finset.sum_eq_single fun i => t (i.cast (congrArg List.length hword))]
      · rw [if_pos, _root_.mul_one]
        refine (admits_wordClass_nil hp).2 ⟨?_, ?_⟩
        · exact List.ext_getElem (by simp [hword]) fun n _ _ => by simp
        · simp [hX.signs_eq]
      · intro s _ hne
        rw [if_neg, Nat.mul_zero]
        intro hA
        refine hne (funext fun i => ?_)
        have h := List.getElem_of_eq ((admits_wordClass_nil hp).1 hA).1 (i := i.1) (by simp)
        simp only [List.getElem_ofFn] at h
        exact h
      · simp
  -- one turn
  obtain ⟨g, hg, rfl⟩ : ∃ g : Gen RibbonCat.sig, (∃ s, g = .cup s ∨ g = .cap s) ∧
      W = [⟨l, g, r⟩] := by
    rcases hW' with rfl | rfl
    exacts [⟨_, ⟨s, Or.inl rfl⟩, rfl⟩, ⟨_, ⟨s, Or.inr rfl⟩, rfl⟩]
  have hsrc : X.signs = l ++ (g.dom ++ r) := hp.1
  have htgt : Y.signs = l ++ (g.cod ++ r) := hp.2.symm
  obtain ⟨L, M, M', R, eX, eY, hL, hR, hM⟩ := (admits_slabClass_iff _ _).1 ((admits_wordClass_one _ hp).1 hadm)
  change L.length = l.length at hL
  change R.length = r.length at hR
  change GenAdmits g M M' at hM
  obtain ⟨x, top₀, eM, hMx, hlM, hlM'⟩ : ∃ x top₀, ρ top₀ = L ++ ([x, x] ++ R) ∧
      (∀ y ∈ M ++ M', y = x) ∧ M.length = g.dom.length ∧ M'.length = g.cod.length := by
    obtain ⟨s, rfl | rfl⟩ := hg <;> obtain ⟨x, rfl, rfl⟩ := hM
    · exact ⟨x, true, eY, by simp, rfl, rfl⟩
    · exact ⟨x, false, eX, by simp, rfl, rfl⟩
  obtain ⟨hL0, hx⟩ := hturn top₀ L R x eM
  have hsortR : R.Pairwise fun r r' => tail r → tail r' := by
    have := hsort top₀
    rw [eM] at this
    exact (List.pairwise_append.1 (List.pairwise_append.1 this).2.1).2.1
  obtain ⟨R₀, Rt, rfl, hR₀, hRt⟩ := exists_split_pairwise (P := tail) hsortR
  obtain ⟨r₀, rt, rfl, hr₀⟩ : ∃ r₀ rt, r = r₀ ++ rt ∧ r₀.length = R₀.length :=
    ⟨r.take R₀.length, r.drop R₀.length, (List.take_append_drop _ _).symm, by
      rw [List.length_take, ← hR]; simp⟩
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc L M] at eX
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc L M'] at eY
  have hoff : ∀ (N : List (Fin D.graph.ribbons)), (∀ y ∈ N, y ∈ M ++ M') →
      ∀ y ∈ L ++ (N ++ R₀), ¬ tail y := fun N hN y hy => by
    simp only [List.mem_append] at hy
    rcases hy with hy | hy | hy
    exacts [hL0 y hy, (hMx y (hN y hy)) ▸ hx, hR₀ y hy]
  have hno₀ := hoff M fun y hy => List.mem_append_left _ hy
  have hno₁ := hoff M' fun y hy => List.mem_append_right _ hy
  have hm : (L ++ (M ++ R₀)).length = m := by
    refine length_eq_of_split eX hno₀ hRt (fun i => ?_) (by
      have := hf.length_eq
      have := hlen false
      simp only [Bool.false_eq_true, if_false] at this
      omega)
    have hi : i.1 < X.colWord.length := by
      have := hlen false
      simp only [Bool.false_eq_true, if_false] at this
      omega
    exact (hmem false ⟨i.1, hi⟩).symm.trans (htag ⟨i.1, hi⟩)
  have hfst : ∀ top, (if top then Y else X).colWord.map Prod.fst =
      ((ρ top).map D.colouring.ribbon) := fun top => (hρ top).1.symm
  have hXv : X.colWord = row A (l ++ (g.dom ++ r₀)) ++ (Rt.map D.colouring.ribbon).zip rt :=
    eq_row_append A D.colouring.ribbon ((hfst false).trans (congrArg _ eX))
      (hX.signs_eq.symm.trans (hsrc.trans (by simp))) (fun y hy => hD.colour y (hno₀ y hy))
      (by simp [hL, hlM, hr₀])
  have hYv : Y.colWord = row A (l ++ (g.cod ++ r₀)) ++ (Rt.map D.colouring.ribbon).zip rt :=
    eq_row_append A D.colouring.ribbon ((hfst true).trans (congrArg _ eY))
      (hY.signs_eq.symm.trans (htgt.trans (by simp))) (fun y hy => hD.colour y (hno₁ y hy))
      (by simp [hL, hlM', hr₀])
  have hlen₀ : (l ++ (g.dom ++ r₀)).length = m := by
    rw [← hm]; simp [hL, hlM, hr₀]
  obtain ⟨l₀, hv, hl₀, -⟩ := id hf
  obtain ⟨e₁, rfl⟩ := List.append_inj (hv.symm.trans hXv) (by simp [row, hl₀, ← hlen₀])
  obtain ⟨π, hπ, hk⟩ := exists_path_genClass A hθ hs g hg l r₀
  have sX : row A (l ++ (g.dom ++ r₀)) = row A l ++ (row A g.dom ++ row A r₀) := by simp [row]
  have sY : row A (l ++ (g.cod ++ r₀)) = row A l ++ (row A g.cod ++ row A r₀) := by simp [row]
  obtain ⟨π', hπ', hk'⟩ := exists_path_cast A (p' := m) (q' := (l ++ (g.cod ++ r₀)).length)
    hlen₀ rfl _ ⟨π, hπ.of_eq sX sY, hk⟩
  refine exists_filled_beside A Absorbs habs hτ hf hK hlen₀ hXv hYv hπ'
    (a := l.length) (r := r₀.length) (p := g.dom.length) (q := g.cod.length)
    (M := GenAdmits g) (fun ν ν' hν => ?_) (by rw [← hlen₀]; simp; omega) (fun H T => ?_)
    ?_ (fun i => ?_) fun s t => ?_
  · obtain ⟨s, rfl | rfl⟩ := hg <;> obtain ⟨y, rfl, rfl⟩ := hν <;> simp [Gen.dom, Gen.cod]
  · rw [hk']
    exact if_congr (admits_slabClass_iff _ _) rfl rfl
  · have key : ∀ (u₀ u₁ : List Bool) (hp : IsPath (S := RibbonCat.sig) u₀ [⟨l, g, r₀ ++ rt⟩] u₁),
        (FramedHom.stacking.wordClass _ hp).NoCircles →
        (FramedHom.stacking.wordClass _ hp).cval hθ X.colWord Y.colWord =
          (FramedHom.stacking.slabClass ⟨l, g, r₀ ++ rt⟩).cval hθ X.colWord Y.colWord ∧
          (FramedHom.stacking.slabClass ⟨l, g, r₀ ++ rt⟩).NoCircles := by
      intro u₀ u₁ hp hnc
      obtain rfl : u₀ = (⟨l, g, r₀ ++ rt⟩ : Slab RibbonCat.sig).src := hp.1
      obtain rfl : (⟨l, g, r₀ ++ rt⟩ : Slab RibbonCat.sig).tgt = u₁ := hp.2
      rw [FramedHom.stacking.wordClass_singleton] at hnc ⊢
      exact ⟨rfl, hnc⟩
    obtain ⟨e, hnc'⟩ := key _ _ hp hnc
    set τ : List (C × Bool) := (Rt.map D.colouring.ribbon).zip rt with hτdef
    have hrt : τ.map Prod.snd = rt := by
      have := hX.signs_eq.symm.trans hsrc
      rw [hXv] at this
      simp only [List.map_append, List.map_map, Function.comp_def, row, List.map_id'] at this
      simpa [List.append_assoc] using this
    have hrow : ∀ k : List Bool, (row A k).map Prod.snd = k := fun k => by
      simp [row, List.map_map, Function.comp_def]
    have hg' : (genClass g).Admits ((row A g.dom).map Prod.fst) ((row A g.cod).map Prod.fst) := by
      rw [admits_genClass_iff]
      obtain ⟨s, rfl | rfl⟩ := hg
      · exact ⟨A, rfl, rfl⟩
      · exact ⟨A, rfl, rfl⟩
    have h₁ : X.colWord = row A l ++ (row A g.dom ++ (row A r₀ ++ τ)) := by
      rw [hXv]; simp [row]
    have h₂ : Y.colWord = row A l ++ (row A g.cod ++ (row A r₀ ++ τ)) := by
      rw [hYv]; simp [row]
    rw [e, cval_congr hθ _ h₁ h₂, FramedHom.cval_slabClass hθ ⟨l, g, r₀ ++ rt⟩ hnc' (row A l)
      (row A g.dom) (row A g.cod) (row A r₀ ++ τ) (hrow l)
      (by rw [List.map_append, hrow, hrt]) (hrow _) (hrow _) hg']
    exact slab_append _ sX sY hXv hYv h₁ h₂
  · refine (hmem true i).trans ((getElem_split_iff eY hno₁ hRt
      ⟨i.1, (hlen true).symm ▸ i.2⟩).trans ?_)
    simp [hL, hlM', hr₀]
  · refine if_congr ((admits_wordClass_one _ hp).trans (admits_slabClass_iff _ _)) rfl rfl |>.trans ?_
    have : ((Rt.map D.colouring.ribbon).zip rt).length = rt.length := by
      have := congrArg List.length (hX.signs_eq.symm.trans hsrc)
      rw [hXv] at this
      simp [row] at this ⊢
      omega
    simp only [List.length_append, this]
    rfl

end DefectTQFT.FrobeniusNetwork

end
