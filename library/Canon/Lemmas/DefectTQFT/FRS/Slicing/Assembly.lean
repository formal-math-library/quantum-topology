/-
Sliced planar networks read as words.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Glue
import Canon.Lemmas.DefectTQFT.FRS.Slicing.PieceNetwork
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Section
import Canon.Lemmas.DefectTQFT.FRS.Slicing.TurnSlab
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Stack
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Mathlib.Data.Fintype.Basic

/-!
# Sliced planar networks

A planar network without bottom points that is cut at heights with one event at most between
consecutive ones reads as a word whose counts are the numbers of colourings of its trace.

## Main results

* `RibbonGraphB.Diagram.exists_piece`: the piece between two cuts.
* `DefectTQFT.FrobeniusNetwork.exists_word_of_pieces`: a word from paths for the pieces.
* `DefectTQFT.FrobeniusNetwork.exists_word_of_isSliced`: the word.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **The piece between two cuts.** -/
theorem exists_piece (D : Diagram A B) {a b : ℝ} (ha : D.toSurface.IsCut a)
    (hb : D.toSurface.IsCut b) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) {X Y : Boundary C}
    (hX : X.toSurface.IsSection D.toSurface.figure a)
    (hY : Y.toSurface.IsSection D.toSurface.figure b) :
    ∃ T : Diagram X Y, DefectTQFT.FrobeniusNetwork.IsPiece T D a b := by
  obtain ⟨T, hT⟩ := D.toSurface.exists_figure_eq_slabPart ha hb ha0 hab hb1
    (fun x hx _ => SurfaceDiagram.fst_mem_of_mem_support D.toSurface hx) hX hY
  obtain ⟨T', rfl⟩ := Diagram.surfaceEquiv.surjective T
  exact ⟨T', by rw [DefectTQFT.FrobeniusNetwork.IsPiece, ← T'.figure_toSurface,
    ← D.figure_toSurface]; exact hT⟩

end RibbonGraphB.Diagram

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C}

/-- The coupons of a diagram are separated by cuts. -/
theorem couponsSeparated_of_isCut {D : Diagram X Y} {a b : ℝ} (ha : D.toSurface.IsCut a)
    (hb : D.toSurface.IsCut b) : CouponsSeparated D a b := by
  have key : ∀ {t : ℝ}, D.toSurface.IsCut t → ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ≠ t := by
    rintro t ⟨_, δ, hδ, -, h2⟩ c q hq e
    have := h2 _ ⟨c, rfl⟩ ⟨q, hq⟩
    change δ < |(D.plaque c q).2.2 - t| at this
    rw [e, sub_self, abs_zero] at this
    exact absurd this hδ.not_gt
  intro c q hq hmem q' hq'
  have hpre : _root_.IsPreconnected ((fun p => (D.plaque c p).2.2) '' unitSquare) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (D.plaque_contDiff c).continuous.snd.snd.continuousOn
  constructor
  · by_contra h
    obtain ⟨p, hp, e⟩ := hpre.Icc_subset (mem_image_of_mem _ hq') (mem_image_of_mem _ hq)
      ⟨(not_le.1 h).le, hmem.1⟩
    exact key ha c p hp e
  · by_contra h
    obtain ⟨p, hp, e⟩ := hpre.Icc_subset (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
      ⟨hmem.2, (not_le.1 h).le⟩
    exact key hb c p hp e

theorem planarTrace_eq_of_figure_eq {X' Y' : Boundary C} {T : Diagram X Y} {T' : Diagram X' Y'}
    (h : T'.figure = T.figure) : planarTrace T' = planarTrace T := by
  have key : ∀ {P Q : Boundary C} (S : Diagram P Q),
      planarTrace S = (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)) '' S.toSurface.support := fun S => by
    simp only [planarTrace, S.support_toSurface, Diagram.support, image_union, image_iUnion,
      image_image]
  rw [key, key, SurfaceDiagram.support_eq_figure, SurfaceDiagram.support_eq_figure,
    T.figure_toSurface, T'.figure_toSurface, h]

variable (A : C) [FrobeniusObj A]

/-- A path from the empty row as a word. -/
theorem Path.exists_word {p q : ℕ} (hp : p = 0) (π : Path p q) :
    ∃ w : Word q, (∀ {u v : List (C × Bool)} (f : Autonomous.listObj
        TangleB.RibbonCat.signedObj u ⟶ Autonomous.listObj TangleB.RibbonCat.signedObj v),
      Reads A f (π.eval A) → Reads (p := 0) A f (w.eval A)) ∧
      ∀ h t, w.count t = π.kernel h t := by
  subst hp
  refine ⟨Word.nil.append π, fun f hf => ?_, fun h t => ?_⟩
  · have e : (Word.nil.append π).eval A = π.eval A :=
      (Word.eval_append A _ π).trans (Category.id_comp _)
    rw [e]
    exact hf
  · rw [Word.count_append, Path.count_eq_sum]
    obtain rfl : h = () := rfl
    exact (Fintype.sum_unique (fun u : Unit => 1 * π.kernel u t)).trans (one_mul _)

omit [FrobeniusObj A] in
/-- Colourings see no bottom edge without points. -/
theorem colourings_sumElim_of_isEmpty {α β : Type*} [IsEmpty α] (T : Set (ℝ × ℝ))
    (e : α → ℝ × ℝ) (e' : β → ℝ × ℝ) (g : α → Bool) (g' : β → Bool) :
    colourings T (Sum.elim e e') (Sum.elim g g') = colourings T e' g' := by
  ext f
  simp only [colourings, mem_ofPred_eq]
  exact and_congr_right fun _ =>
    ⟨fun h i => h (Sum.inr i), fun h i => i.rec (fun a => isEmptyElim a) h⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hcoupon : ∀ {X Y : Boundary C} {D : Diagram X Y}, IsPlanarNetwork A D →
    D.graph.coupons = 1 → ∀ (hX : X.IsCentred) (hY : Y.IsCentred),
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) →
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ D hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))))

include hs hcoupon in
/-- A piece with one event at most reads as a path with the counts of its trace. -/
theorem exists_path_of_isSlicedBetween {B B' : Boundary C} {T : Diagram X Y} {D : Diagram B B'}
    {a b : ℝ} (hD : IsPlanarNetwork A D) (h : IsPiece T D a b) (hab : a < b)
    (hS : IsSlicedBetween D a b) (hX : X.IsCentred) (hY : Y.IsCentred) :
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ T hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace T)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))) := by
  have key : ∀ T' : Diagram X Y, T'.figure = T.figure →
      planarValue hθ T' hX hY = planarValue hθ T hX hY ∧ planarTrace T' = planarTrace T :=
    fun T' e => ⟨by rw [planarValue, planarValue,
      Diagram.presentedVal_eq_of_figure_eq hθ hX hY e], planarTrace_eq_of_figure_eq e⟩
  rcases hS with ⟨hc, hone⟩ | ⟨hmono, c, hin, honly⟩
  · obtain ⟨T', e, hT', h0, hturn⟩ := h.exists_turn_network A hD hab hc hone
    obtain ⟨e₁, e₂⟩ := key T' e
    rw [← e₁, ← e₂]
    exact exists_path_of_turn A hθ hs hT' h0 hX hY hturn
  · obtain ⟨T', e, hT', h1, hmono'⟩ := h.exists_coupon_network A hD hab hmono hin honly
    obtain ⟨e₁, e₂⟩ := key T' e
    rw [← e₁, ← e₂]
    exact hcoupon hT' h1 hX hY hmono'

/-- A diagram in the plane without bottom points reads as a word with the counts of its trace, if it
is cut into pieces that read as paths with the counts of theirs. -/
theorem exists_word_of_pieces {D : Diagram X Y} (hplane : D.InCentrePlane)
    (hfr : D.IsPlanarFramed) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hX0 : X.colWord.length = 0) {n : ℕ} (z : Fin (n + 2) → ℝ) (hz : StrictMono z)
    (h0 : z 0 = 0) (h1 : z (Fin.last (n + 1)) = 1) (hcut : ∀ i, D.toSurface.IsCut (z i))
    (hpath : ∀ (i : Fin (n + 1)) {V W : Boundary C} {T : Diagram V W} (hV : V.IsCentred)
      (hW : W.IsCentred), IsPiece T D (z i.castSucc) (z i.succ) →
      ∃ π : Path V.colWord.length W.colWord.length,
        Reads A (planarValue hθ T hV hW) (π.eval A) ∧
        ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace T)
          (Sum.elim (edgePoints V false) (edgePoints W true)) (Sum.elim (ofCol h) (ofCol t)))) :
    ∃ w : Word Y.colWord.length, Reads (p := 0) A (planarValue hθ D hX hY) (w.eval A) ∧
      ∀ t, w.count t =
        Nat.card (colourings (planarTrace D) (edgePoints Y true) (ofCol t)) := by
  have hsec0 : X.toSurface.IsSection D.toSurface.figure (z 0) := by
    simpa [h0, level] using D.toSurface.isSection_level false
  have hz01 : ∀ i, z i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨h0 ▸ hz.monotone (Fin.zero_le i), h1 ▸ hz.monotone (Fin.le_last i)⟩
  have : IsEmpty (Fin X.colWord.length) := by rw [hX0]; exact Fin.isEmpty
  -- the piece below each cut
  suffices key : ∀ i : Fin (n + 1), ∀ Z : Boundary C, ∀ hZ : Z.IsCentred,
      Z.toSurface.IsSection D.toSurface.figure (z i.succ) → ∀ T : Diagram X Z,
      IsPiece T D 0 (z i.succ) →
      ∃ w : Word Z.colWord.length, Reads (p := 0) A (planarValue hθ T hX hZ) (w.eval A) ∧
        ∀ t, w.count t =
          Nat.card (colourings (planarTrace T) (edgePoints Z true) (ofCol t)) by
    have hlast : z (Fin.last n).succ = 1 := by rw [Fin.succ_last]; exact h1
    refine key (Fin.last n) Y hY ?_ D ?_
    · rw [hlast]
      simpa [level] using D.toSurface.isSection_level true
    · rw [IsPiece, hlast, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  intro i
  induction i using Fin.induction with
  | zero =>
    intro Z hZ _ T hT
    obtain ⟨π, hr, hk⟩ := hpath 0 hX hZ (by simpa [h0] using hT)
    obtain ⟨w, hw, hc⟩ := π.exists_word A hX0
    refine ⟨w, hw _ hr, fun t => ?_⟩
    rw [hc (toCol fun i => isEmptyElim i) t, hk, colourings_sumElim_of_isEmpty]
  | succ j ih =>
    intro Z hZ hsecZ T hT
    obtain ⟨W, hW, hsecW⟩ := D.exists_centred_section hplane hfr
      (hz01 j.castSucc.succ) (hcut _)
    have hlt : z j.castSucc.succ < z j.succ.succ :=
      hz (Fin.succ_lt_succ_iff.2 Fin.castSucc_lt_succ)
    have hpos : (0 : ℝ) < z j.castSucc.succ := h0 ▸ hz (Fin.succ_pos _)
    obtain ⟨T₀, hT₀⟩ := D.exists_piece (h0 ▸ hcut 0) (hcut _) le_rfl hpos
      (hz01 _).2 (h0 ▸ hsec0) hsecW
    obtain ⟨T₁, hT₁⟩ := D.exists_piece (hcut _) (hcut _) (hz01 _).1 hlt (hz01 _).2 hsecW hsecZ
    obtain ⟨w, hw, hwc⟩ := ih W hW hsecW T₀ hT₀
    obtain ⟨π, hπ, hπc⟩ := hpath j.succ hW hZ (by rw [← Fin.succ_castSucc]; exact hT₁)
    obtain ⟨E, hE, hiso⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := D.toSurface) hpos hlt
      (T₀ := T₀.toSurface) (T₁ := T₁.toSurface) (T := T.toSurface)
      (by rw [T₀.figure_toSurface, D.figure_toSurface]; exact hT₀)
      (by rw [T₁.figure_toSurface, D.figure_toSurface]; exact hT₁)
      (by rw [T.figure_toSurface, D.figure_toSurface]; exact hT)
    obtain ⟨E', rfl⟩ := Diagram.surfaceEquiv.surjective E
    have hval : planarValue hθ T hX hZ =
        planarValue hθ T₀ hX hW ≫ planarValue hθ T₁ hW hZ := by
      rw [planarValue, planarValue, planarValue,
        ((Diagram.isomorphic_of_toSurface hiso.isomorphic).isDeformableTo hX hZ).presentedVal_eq
          hθ hX hZ,
        ((Diagram.isStack_toSurface_iff _ _ _).1 hE).presentedVal_eq hθ hX hW hZ]
      simp
    refine ⟨w.append π, ?_, fun t => ?_⟩
    · rw [hval, Word.eval_append]
      exact hw.comp A hπ
    rw [Word.count_append, Path.count_eq_sum,
      IsPiece.card_colourings_glue hpos hlt hT₀ hT₁ hT
        (couponsSeparated_of_isCut (h0 ▸ hcut 0) (hcut _))
        (couponsSeparated_of_isCut (hcut _) (hcut _))
        (couponsSeparated_of_isCut (h0 ▸ hcut 0) (hcut _))]
    refine Fintype.sum_equiv (colEquiv _) _ _ fun m => ?_
    rw [hwc, hπc]
    rfl

include hs hcoupon in
/-- **A sliced planar network without bottom points reads as a word.** -/
theorem exists_word_of_isSliced {D : Diagram X Y} (hD : IsPlanarNetwork A D)
    (hfr : D.IsPlanarFramed) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hX0 : X.colWord.length = 0) {n : ℕ} (z : Fin (n + 2) → ℝ) (hz : StrictMono z)
    (h0 : z 0 = 0) (h1 : z (Fin.last (n + 1)) = 1) (hcut : ∀ i, D.toSurface.IsCut (z i))
    (hS : ∀ i : Fin (n + 1), IsSlicedBetween D (z i.castSucc) (z i.succ)) :
    ∃ w : Word Y.colWord.length, Reads (p := 0) A (planarValue hθ D hX hY) (w.eval A) ∧
      ∀ t, w.count t =
        Nat.card (colourings (planarTrace D) (edgePoints Y true) (ofCol t)) :=
  exists_word_of_pieces A hθ hD.inPlane hfr hX hY hX0 z hz h0 h1 hcut fun i _ _ _ hV hW hT =>
    exists_path_of_isSlicedBetween A hθ hs hcoupon hD hT (hz Fin.castSucc_lt_succ) (hS i) hV hW

end DefectTQFT.FrobeniusNetwork

end
