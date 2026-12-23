/-
The value of a planar piece without coupons and with at most one turn.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.FreeCount
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Insertion
import Canon.Lemmas.DefectTQFT.FRS.Slicing.TurnWord
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.Tangle.Ribbon.WordClass
import Canon.Lemmas.Tangle.Coloured.ValueSlab

/-!
# Planar pieces with at most one turn

A planar piece of a symmetric Frobenius object without coupons and with at most one turn reads as
a path of pieces whose kernel counts the colourings of its trace.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_path_slabClass`: a cup or cap between passive strands.
* `DefectTQFT.FrobeniusNetwork.exists_path_of_turn`: a planar piece with at most one turn.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB TangleB TangleB.RibbonCat Autonomous
  Autonomous.WordCat

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The colours admitted behind a further passive strand. -/
theorem admits_slabClass_cons {S : Type*} [Nonempty S] (b : Bool) (l r : List Bool)
    (g : Gen RibbonCat.sig) {α β : List S} :
    (FramedHom.stacking.slabClass ⟨b :: l, g, r⟩).Admits α β ↔ ∃ a α' β', α = a :: α' ∧
      β = a :: β' ∧ (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits α' β' := by
  simp only [admits_slabClass_iff]
  constructor
  · rintro ⟨L, m, m', R, rfl, rfl, hL, hR, hg⟩
    obtain ⟨a, L', rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    exact ⟨a, _, _, rfl, rfl, L', m, m', R, rfl, rfl, Nat.succ_injective hL, hR, hg⟩
  · rintro ⟨a, _, _, rfl, rfl, L, m, m', R, rfl, rfl, hL, hR, hg⟩
    exact ⟨a :: L, m, m', R, rfl, rfl, congrArg Nat.succ hL, hR, hg⟩

theorem ofFn_ofCol_cons {n : ℕ} (a : Bool) (c : Col n) :
    List.ofFn (ofCol (n := n + 1) (a, c)) = a :: List.ofFn (ofCol c) := by
  rw [List.ofFn_succ]
  rfl

theorem ofFn_ofCol_injective {n : ℕ} {c d : Col n} (h : List.ofFn (ofCol c) = List.ofFn (ofCol d)) :
    c = d :=
  (colEquiv n).injective (List.ofFn_injective h)

/-- A nonempty colouring read at its start. -/
theorem exists_eq_col {n : ℕ} (H : Col (n + 1)) : ∃ (a : Bool) (h : Col n), H = (a, h) :=
  ⟨H.1, H.2, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (A : C) [FrobeniusObj A]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
open Classical in
/-- A piece between passive strands, from the piece at the start of the row. -/
theorem exists_path_whisker (g : Gen RibbonCat.sig) (r : List Bool) :
    ∀ (l : List Bool) {f : listObj signedObj (row A g.dom ++ row A r) ⟶
      listObj signedObj (row A g.cod ++ row A r)}
    (π : Path (g.dom ++ r).length (g.cod ++ r).length), Reads A f (π.eval A) →
    (∀ H T, π.kernel H T = if (FramedHom.stacking.slabClass ⟨[], g, r⟩).Admits
      (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0) →
    ∃ π' : Path (l ++ (g.dom ++ r)).length (l ++ (g.cod ++ r)).length,
      Reads A (listWhiskerLeft signedObj (row A l) f) (π'.eval A) ∧
      ∀ H T, π'.kernel H T = if (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits
        (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0
  | [], _, π, hf, hk => ⟨π, hf, hk⟩
  | b :: l, f, π, hf, hk => by
    obtain ⟨π', h', hk'⟩ := exists_path_whisker g r l π hf hk
    refine ⟨π'.cons, ?_, fun H T => ?_⟩
    · rw [Path.eval_cons]
      exact h'.cons A b
    · obtain ⟨a, h, rfl⟩ := exists_eq_col H
      obtain ⟨a', t, rfl⟩ := exists_eq_col T
      refine (Path.kernel_cons π' a a' h t).trans ?_
      erw [hk' h t, ofFn_ofCol_cons a h, ofFn_ofCol_cons a' t, ← ite_and]
      congr 1
      rw [admits_slabClass_cons, eq_iff_iff]
      constructor
      · rintro ⟨rfl, hA⟩
        exact ⟨a', _, _, rfl, rfl, hA⟩
      · rintro ⟨c, α, β, h₁, h₂, hA⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
        obtain ⟨rfl, rfl⟩ := List.cons.inj h₂
        exact ⟨rfl, hA⟩

variable (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
include hs

open Classical in
/-- **The value of a cup or cap between passive strands.** -/
theorem exists_path_genClass (g : Gen RibbonCat.sig) (hg : ∃ s, g = .cup s ∨ g = .cap s)
    (l r : List Bool) :
    ∃ π : Path (l ++ (g.dom ++ r)).length (l ++ (g.cod ++ r)).length,
      Reads A (listWhiskerLeft signedObj (row A l) ((appIso signedObj (row A g.dom) (row A r)).hom ≫
        (genClass g).cval hθ (row A g.dom) (row A g.cod) ▷ listObj signedObj (row A r) ≫
          (appIso signedObj (row A g.cod) (row A r)).inv)) (π.eval A) ∧
      ∀ H T, π.kernel H T = if (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits
        (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0 := by
  have : Nonempty C := ⟨A⟩
  obtain ⟨s, rfl | rfl⟩ := hg
  · refine exists_path_whisker A (.cup s) r l (Path.cup r.length) ?_ fun H T => ?_
    · rw [show (genClass (Gen.cup s : Gen RibbonCat.sig)).cval hθ (row A (Gen.dom (.cup s)))
        (row A (Gen.cod (.cup s))) = (valuation θ A).gen (.cup s) from FramedHom.cval_cup hθ s A]
      exact reads_cup A hθ hs s r
    · obtain ⟨a, T₁, rfl⟩ := exists_eq_col T
      obtain ⟨b, t, rfl⟩ := exists_eq_col T₁
      refine (Path.kernel_cup r.length H t a b).trans ?_
      congr 1
      simp only [eq_iff_iff, admits_slabClass_iff, List.length_nil, List.length_eq_zero_iff]
      constructor
      · rintro ⟨rfl, e⟩
        refine ⟨[], [], [a, a], List.ofFn (ofCol H), rfl, ?_, rfl, List.length_ofFn, a, rfl, rfl⟩
        rw [← e]
        exact (ofFn_ofCol_cons _ _).trans (congrArg _ (ofFn_ofCol_cons _ _))
      · rintro ⟨_, m, m', R, h₁, h₂, rfl, -, x, rfl, rfl⟩
        rw [List.nil_append, List.nil_append] at h₁
        have e := ((ofFn_ofCol_cons a (n := r.length + 1) (b, t)).trans
          (congrArg (a :: ·) (ofFn_ofCol_cons b t))).symm.trans h₂
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
        exact ⟨e.1.trans e.2.1.symm, ofFn_ofCol_injective (e.2.2.trans h₁.symm)⟩
  · refine exists_path_whisker A (.cap s) r l (Path.cap r.length) ?_ fun H T => ?_
    · rw [show (genClass (Gen.cap s : Gen RibbonCat.sig)).cval hθ (row A (Gen.dom (.cap s)))
        (row A (Gen.cod (.cap s))) = (valuation θ A).gen (.cap s) from FramedHom.cval_cap hθ s A]
      exact reads_cap A hθ hs s r
    · obtain ⟨a, H₁, rfl⟩ := exists_eq_col H
      obtain ⟨b, h, rfl⟩ := exists_eq_col H₁
      refine (Path.kernel_cap r.length h T a b).trans ?_
      congr 1
      simp only [eq_iff_iff, admits_slabClass_iff, List.length_nil, List.length_eq_zero_iff]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨[], [a, a], [], List.ofFn (ofCol T), ?_, rfl, rfl, List.length_ofFn, a, rfl, rfl⟩
        exact (ofFn_ofCol_cons _ _).trans (congrArg _ (ofFn_ofCol_cons _ _))
      · rintro ⟨_, m, m', R, h₁, h₂, rfl, -, x, rfl, rfl⟩
        rw [List.nil_append, List.nil_append] at h₂
        have e := ((ofFn_ofCol_cons a (n := r.length + 1) (b, h)).trans
          (congrArg (a :: ·) (ofFn_ofCol_cons b h))).symm.trans h₁
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
        exact ⟨e.1.trans e.2.1.symm, (ofFn_ofCol_injective (e.2.2.trans h₂.symm)).symm⟩

open Classical in
/-- **A cup or cap between passive strands.** -/
theorem exists_path_slabClass (g : Gen RibbonCat.sig) (hg : ∃ s, g = .cup s ∨ g = .cap s)
    (l r : List Bool) (hc : (FramedHom.stacking.slabClass ⟨l, g, r⟩).NoCircles) :
    ∃ π : Path (l ++ (g.dom ++ r)).length (l ++ (g.cod ++ r)).length,
      Reads A ((FramedHom.stacking.slabClass ⟨l, g, r⟩).cval hθ (row A l ++ (row A g.dom ++ row A r))
        (row A l ++ (row A g.cod ++ row A r))) (π.eval A) ∧
      ∀ H T, π.kernel H T = if (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits
        (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0 := by
  have : Nonempty C := ⟨A⟩
  have hrow : ∀ m : List Bool, (row A m).map Prod.snd = m := fun m => by
    simp [List.map_map, Function.comp_def]
  have hg' : (genClass g).Admits ((row A g.dom).map Prod.fst) ((row A g.cod).map Prod.fst) := by
    rw [admits_genClass_iff]
    obtain ⟨s, rfl | rfl⟩ := hg
    · exact ⟨A, rfl, rfl⟩
    · exact ⟨A, rfl, rfl⟩
  rw [FramedHom.cval_slabClass hθ ⟨l, g, r⟩ hc (row A l) (row A g.dom) (row A g.cod) (row A r)
    (hrow l) (hrow r) (hrow _) (hrow _) hg']
  exact exists_path_genClass A hθ hs g hg l r

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [FrobeniusObj A] hs in
/-- The word of a boundary of a planar piece is a row of signed copies of the object. -/
theorem colWord_eq_row {X Y : Boundary C} {D : Diagram X Y}
    (hcol : ∀ r, D.colouring.ribbon r = A) (h0 : D.graph.coupons = 0) (hX : X.IsCentred)
    (hY : Y.IsCentred) (top : Bool) :
    (if top then Y else X).colWord = row A (if top then Y else X).signs := by
  have hB : (if top then Y else X).IsCentred := by cases top <;> assumption
  rw [hB.signs_eq, row, List.map_map]
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simp only [Boundary.colWord, List.getElem_map, Function.comp_apply, Prod.mk.injEq, and_true]
  obtain ⟨e, -, hc, -⟩ := D.exists_end_of_point h0 hX hY D.graph.arcEquiv D.graph.circleEquiv
    top ((if top then Y else X).mem_pointList.1 (List.getElem_mem _))
  rw [← hc, hcol]

open Classical in
/-- **A planar piece without coupons and with at most one turn** reads as a path whose kernel
counts the colourings of its trace. -/
theorem exists_path_of_turn {X Y : Boundary C} {D : Diagram X Y} (hD : IsPlanarNetwork A D)
    (h0 : D.graph.coupons = 0) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hone : D.HasAtMostOneTurn) :
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ D hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))) := by
  have hval : planarValue hθ D hX hY =
      (D.tangleClass h0 hX hY).cval hθ X.colWord Y.colWord := by
    rw [planarValue, Diagram.presentedVal_eq_val hθ hX hY hD.annular,
      Diagram.val_eq_freeVal hθ h0 hX hY, Diagram.freeVal]
    simp
  simp only [card_colourings_free h0 hX hY hD.inPlane hD.annular, hval]
  obtain ⟨W, hW, hshape⟩ := hD.inPlane.exists_isMorseWord h0 hX hY hD.annular hone
  obtain ⟨hp, hclass⟩ := hD.inPlane.exists_tangleClass_eq_wordClass h0 hX hY hD.annular hW
  rw [hclass]
  have hXw : X.colWord = row A X.signs := colWord_eq_row A hD.colour h0 hX hY false
  have hYw : Y.colWord = row A Y.signs := colWord_eq_row A hD.colour h0 hX hY true
  have hnc : (FramedHom.stacking.wordClass W hp).NoCircles :=
    hclass ▸ D.noCircles_tangleClass h0 hX hY hD.annular
  have key : ∀ (v w : List Bool) (vb vt : List (C × Bool)) (hp : IsPath v W w)
      (_ : (FramedHom.stacking.wordClass W hp).NoCircles), vb = row A v → vt = row A w →
      ∃ π : Path vb.length vt.length,
        Reads A ((FramedHom.stacking.wordClass W hp).cval hθ vb vt) (π.eval A) ∧
        ∀ h t, π.kernel h t = if (FramedHom.stacking.wordClass W hp).Admits
          (List.ofFn (ofCol h)) (List.ofFn (ofCol t)) then 1 else 0 := by
    intro v w vb vt hp hnc hv hw
    have hlen : ∀ m : List Bool, m.length = (row A m).length := fun m => List.length_map _ |>.symm
    rcases hshape with rfl | ⟨l, s, r, hW'⟩
    · obtain rfl : v = w := hp
      obtain rfl : vb = vt := hv.trans hw.symm
      subst hv
      erw [FramedHom.stacking.wordClass_nil v (rfl : IsPath (S := RibbonCat.sig) v [] v)]
      refine ⟨.nil, ?_, fun h t => ?_⟩
      · have e : (FramedHom.strands v).cval hθ (row A v) (row A v) = 𝟙 _ := by
          have e := FramedHom.cval_strands hθ (row A v)
          rwa [show (row A v).map Prod.snd = v by simp [List.map_map, Function.comp_def]] at e
        rw [e]
        refine ⟨v, v, rfl, rfl, hlen v, hlen v, ?_⟩
        show 𝟙 _ = _
        simp [Path.eval]
      · show (if t = h then 1 else 0) = _
        congr 1
        rw [eq_iff_iff, FramedHom.admits_strands_iff]
        exact ⟨fun e => ⟨by rw [e], by simp⟩, fun e => (ofFn_ofCol_injective e.1).symm⟩
    · obtain ⟨g, hg, rfl⟩ : ∃ g : Gen RibbonCat.sig, (∃ s, g = .cup s ∨ g = .cap s) ∧
          W = [⟨l, g, r⟩] := by
        rcases hW' with rfl | rfl
        exacts [⟨_, ⟨s, Or.inl rfl⟩, rfl⟩, ⟨_, ⟨s, Or.inr rfl⟩, rfl⟩]
      have h1 : v = (⟨l, g, r⟩ : Slab RibbonCat.sig).src := hp.1
      have h2 : (⟨l, g, r⟩ : Slab RibbonCat.sig).tgt = w := hp.2
      subst h1 h2
      rw [show row A (⟨l, g, r⟩ : Slab RibbonCat.sig).src = row A l ++ (row A g.dom ++ row A r) by
        simp [Slab.src, row]] at hv
      rw [show row A (⟨l, g, r⟩ : Slab RibbonCat.sig).tgt = row A l ++ (row A g.cod ++ row A r) by
        simp [Slab.tgt, row]] at hw
      subst hv hw
      rw [FramedHom.stacking.wordClass_singleton] at hnc ⊢
      obtain ⟨π, hπ, hk⟩ := exists_path_slabClass A hθ hs g hg l r hnc
      have e : ∀ d : List Bool, (l ++ (d ++ r)).length =
          (row A l ++ (row A d ++ row A r)).length := fun d => by simp
      have cast : ∀ {p p' q q' : ℕ} (_ : p = p') (_ : q = q') (π : Path p q)
          {v' w' : List (C × Bool)} {f : listObj signedObj v' ⟶ listObj signedObj w'},
          Reads A f (π.eval A) →
          (∀ H T, π.kernel H T = if (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits
            (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0) →
          ∃ π' : Path p' q', Reads A f (π'.eval A) ∧
            ∀ H T, π'.kernel H T = if (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits
              (List.ofFn (ofCol H)) (List.ofFn (ofCol T)) then 1 else 0 := by
        rintro p _ q _ rfl rfl π v' w' f h1 h2
        exact ⟨π, h1, h2⟩
      exact cast (e g.dom) (e g.cod) π hπ hk
  exact key _ _ _ _ hp hnc hXw hYw

end DefectTQFT.FrobeniusNetwork

end
