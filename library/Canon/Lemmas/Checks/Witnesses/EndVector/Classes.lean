/-
The classes of tangles framed with the vector `(1, 0, 0)` at the end points are the classes of
framed tangles, by a quarter turn of the end vectors.
-/
import Canon.Lemmas.Checks.Witnesses.EndVector.Framings
import Canon.Models.EndFraming.Classes
import Canon.Lemmas.Tangle.FramedClass

/-!
# The end vectors `(1, 0, 0)` and `(0, -1, 0)` give the same classes

The morphisms `TangleB.FramedHom v w` are classes of tangles whose framing is `(0, -1, 0)` at the
end points. Here the classes of the tangles whose framing is `(1, 0, 0)` there are formed in the
same way, in a box of any given size, and a quarter turn of the end vectors about the vertical is
shown to be a bijection between the two sets of classes.

## Main definitions and results

* `quarterTurn`: the bijection, given by turning space about the end points, between the tangles
  framed with `(1, 0, 0)` and the framed tangles of the library; `isIsotopic_iff`: it respects
  isotopy in both directions.
* `fixedEndIsotopic_quarterTurn`: for a tangle that meets the faces transversally one may as well
  leave the tangle fixed and turn its framing near the two faces.
* `SideHom W H v w`: the classes of tangles framed with `(1, 0, 0)` in the box of width `W` and
  height `H`.
* `existsUnique_isQuarterTurnMap`, `IsQuarterTurnMap.bijective`: quarter turns give exactly one
  map from these classes to the morphisms from `v` to `w`, and this map is bijective.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.EndVector

variable {a c : ℕ}

/-! ### The quarter turn of framed tangles -/

/-- The tangles framed with the vector `(0, -1, 0)` at the end points are the framed tangles of
the library. -/
noncomputable def framedEquiv (a c : ℕ) : EndFramed (0, -1, 0) a c ≃ FramedTangleB a c where
  toFun X := X.isFraming.framedTangle
  invFun G := ⟨G.toTangleB, G.arcFrame, G.circleFrame, G.isFraming⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The quarter turn.** The tangles framed with the vector `(1, 0, 0)` at the end points
correspond to the framed tangles of the library, by the clockwise quarter turn of space about the
end points. -/
noncomputable def quarterTurn (a c : ℕ) : EndFramed (1, 0, 0) a c ≃ FramedTangleB a c :=
  (turnedEquiv a c (-(Real.pi / 2)) Curve.turn_neg_pi_div_two).trans (framedEquiv a c)

/-- The quarter turn does not change the box. -/
theorem quarterTurn_box (X : EndFramed (1, 0, 0) a c) :
    (quarterTurn a c X).width = X.tangle.width ∧ (quarterTurn a c X).height = X.tangle.height :=
  ⟨rfl, rfl⟩

/-- The quarter turn does not change the words on the two end lines. -/
theorem hasEnds_quarterTurn (X : EndFramed (1, 0, 0) a c) :
    (quarterTurn a c X).HasEnds X.tangle.botWord X.tangle.topWord := by
  have h : X.tangle.EndsMatch (quarterTurn a c X).toTangleB (Equiv.refl _) :=
    endsMatch_of_endPoint_eq (T := X.tangle) (T' := (quarterTurn a c X).toTangleB)
      (σ := Equiv.refl _) rfl fun b => endPoint_image_aboutEnds X.tangle _ b
  exact ⟨h.botWord_eq.symm, h.topWord_eq.symm⟩

/-- Isotopy in one box of tangles framed with `(0, -1, 0)` is isotopy with free ends of framed
tangles in boxes of one size. -/
theorem isIsotopic_iff_framedEquiv {X Y : EndFramed (0, -1, 0) a c} :
    X.IsIsotopic Y ↔ X.tangle.width = Y.tangle.width ∧ X.tangle.height = Y.tangle.height ∧
      (framedEquiv a c X).FreeEndIsotopic (framedEquiv a c Y) := by
  constructor
  · rintro ⟨F, hF, h0, h1⟩
    have h2 : (F 1).tangle.width = (F 0).tangle.width := hF.1.1 1
    have h3 : (F 1).tangle.height = (F 0).tangle.height := hF.1.2.1 1
    exact ⟨h0.tangle.width_eq.trans (h2.symm.trans h1.tangle.width_eq),
      h0.tangle.height_eq.trans (h3.symm.trans h1.tangle.height_eq),
      _, FramedTangleB.IsRescaling.refl _, fun s => framedEquiv a c (F s), hF, h0, h1⟩
  · rintro ⟨hw, hh, h⟩
    obtain ⟨F, hF, h0, h1⟩ := h.exists_isSmoothFamily hw hh
    exact ⟨fun s => (framedEquiv a c).symm (F s), hF, h0, h1⟩

/-- **Isotopy is the same for the two end vectors.** Two tangles framed with `(1, 0, 0)` are
isotopic in their box exactly when the boxes have the same size and the quarter turns are isotopic
with free ends. -/
theorem isIsotopic_iff {X Y : EndFramed (1, 0, 0) a c} :
    X.IsIsotopic Y ↔ X.tangle.width = Y.tangle.width ∧ X.tangle.height = Y.tangle.height ∧
      (quarterTurn a c X).FreeEndIsotopic (quarterTurn a c Y) := by
  rw [← EndFramed.isIsotopic_turned_iff (-(Real.pi / 2)) Curve.turn_neg_pi_div_two,
    isIsotopic_iff_framedEquiv]
  rfl

/-! ### Turning the framing alone -/

/-- **Turning the framing alone gives the same class.** Let a framed tangle be obtained from a
tangle framed with `(1, 0, 0)` by a quarter turn of the framing near the two faces, the tangle
being left as it is. It is fixed-end isotopic to the quarter turn of the tangle about its end
points. -/
theorem fixedEndIsotopic_quarterTurn (X : EndFramed (1, 0, 0) a c) {G : FramedTangleB a c}
    (hG : G.IsQuarterTurnOf X.tangle X.arcFrame X.circleFrame) :
    G.FixedEndIsotopic (quarterTurn a c X) := by
  obtain ⟨hT, Θ, ⟨hΘ, hΘA, hΘC⟩, h0, h1, hA, hC⟩ := hG
  have hinj := X.tangle.endPoint_injective
  have hmem := X.tangle.endPoint_mem_endLines
  have hprof : ∀ u : ℝ, X.tangle.IsTurnProfile X.arcFrame X.circleFrame
      fun z => (1 - u) * Θ z := fun u =>
    ⟨contDiff_const.mul hΘ, fun i t ht hz => hΘA i t ht (right_ne_zero_of_mul hz),
      fun j t hz => hΘC j t (right_ne_zero_of_mul hz)⟩
  -- the framing is turned by a part of the quarter turn and space by the rest
  let Y : ∀ u : ℝ, EndFramed (Curve.turn ((1 - u) * -(Real.pi / 2)) (1, 0, 0)) a c := fun u =>
    ⟨X.tangle, X.tangle.turnArc (fun z => (1 - u) * Θ z) X.arcFrame,
      X.tangle.turnCircle (fun z => (1 - u) * Θ z) X.circleFrame,
      X.isFraming.turn (hprof u) (by rw [h0]) (by rw [h1])⟩
  have hturn : ∀ u : ℝ, Curve.turn (u * -(Real.pi / 2))
      (Curve.turn ((1 - u) * -(Real.pi / 2)) (1, 0, 0)) = (0, -1, 0) := fun u => by
    rw [Curve.turn_turn, ← add_mul, add_sub_cancel, one_mul, Curve.turn_neg_pi_div_two]
  let K : ℝ → FramedTangleB a c := fun u =>
    framedEquiv a c ((Y u).turned (u * -(Real.pi / 2)) (hturn u))
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * -(Real.pi / 2) := contDiff_fst.mul contDiff_const
  have hv : ∀ {γ ν : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ν →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => Curve.turn ((1 - p.1) * Θ (γ p.2).2.2) (ν p.2) := by
    intro γ ν hγ hν
    exact Curve.contDiff_turn ((contDiff_const.sub contDiff_fst).mul (hΘ.comp
      (contDiff_snd.comp (contDiff_snd.comp (hγ.comp contDiff_snd))))) (hν.comp contDiff_snd)
  refine ⟨K, ⟨⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩,
    fun u i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact contDiff_spaceTurn (E := ℝ × ℝ) (P := fun _ => X.tangle.endPoint)
      (fun _ => contDiff_const) (fun _ => hinj) (fun _ => hmem) hu
      ((X.tangle.arc_contDiff i).comp contDiff_snd)
  · exact contDiff_spaceTurn (E := ℝ × ℝ) (P := fun _ => X.tangle.endPoint)
      (fun _ => contDiff_const) (fun _ => hinj) (fun _ => hmem) hu
      ((X.tangle.circle_contDiff j).comp contDiff_snd)
  · exact contDiff_fderiv_spaceTurn (E := ℝ × ℝ) (P := fun _ => X.tangle.endPoint)
      (fun _ => contDiff_const) (fun _ => hinj) (fun _ => hmem) hu
      ((X.tangle.arc_contDiff i).comp contDiff_snd)
      (hv (X.tangle.arc_contDiff i) (X.isFraming.2.2.2.1 i))
  · exact contDiff_fderiv_spaceTurn (E := ℝ × ℝ) (P := fun _ => X.tangle.endPoint)
      (fun _ => contDiff_const) (fun _ => hinj) (fun _ => hmem) hu
      ((X.tangle.circle_contDiff j).comp contDiff_snd)
      (hv (X.tangle.circle_contDiff j) (X.isFraming.2.2.2.2.2.2 j))
  · exact (spaceTurn_end hinj _ (i, false)).trans (spaceTurn_end hinj _ (i, false)).symm
  · exact (spaceTurn_end hinj _ (i, true)).trans (spaceTurn_end hinj _ (i, true)).symm
  · have e0 : aboutEnds X.tangle (0 * -(Real.pi / 2)) = fun x => x := funext fun x => by
      rw [zero_mul]
      exact spaceTurn_zero _ _ x
    have e1 : ∀ x v, fderiv ℝ (aboutEnds X.tangle (0 * -(Real.pi / 2))) x v = v := fun x v => by
      rw [zero_mul]
      exact fderiv_spaceTurn_zero _ _ x v
    refine FramedTangleB.isReparam_of_eqOn
      (show G.toTangleB.width = X.tangle.width by rw [hT])
      (show G.toTangleB.height = X.tangle.height by rw [hT]) (fun i t ht => ?_) (fun j t => ?_)
      (fun i t ht => ?_) fun j t => ?_
    · show aboutEnds X.tangle (0 * -(Real.pi / 2)) (X.tangle.arc i t) = G.toTangleB.arc i t
      rw [e0, hT]
    · show aboutEnds X.tangle (0 * -(Real.pi / 2)) (X.tangle.circle j t) = G.toTangleB.circle j t
      rw [e0, hT]
    · show fderiv ℝ (aboutEnds X.tangle (0 * -(Real.pi / 2))) (X.tangle.arc i t)
        (X.tangle.turnArc (fun z => (1 - 0) * Θ z) X.arcFrame i t) = G.arcFrame i t
      rw [e1, hA i t ht]
      simp only [sub_zero, one_mul]
    · show fderiv ℝ (aboutEnds X.tangle (0 * -(Real.pi / 2))) (X.tangle.circle j t)
        (X.tangle.turnCircle (fun z => (1 - 0) * Θ z) X.circleFrame j t) = G.circleFrame j t
      rw [e1, hC j t]
      simp only [sub_zero, one_mul]
  · refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun i t ht => ?_) (fun j t => ?_)
      (fun i t ht => ?_) fun j t => ?_
    · show aboutEnds X.tangle (-(Real.pi / 2)) (X.tangle.arc i t) =
        aboutEnds X.tangle (1 * -(Real.pi / 2)) (X.tangle.arc i t)
      rw [one_mul]
    · show aboutEnds X.tangle (-(Real.pi / 2)) (X.tangle.circle j t) =
        aboutEnds X.tangle (1 * -(Real.pi / 2)) (X.tangle.circle j t)
      rw [one_mul]
    · show fderiv ℝ (aboutEnds X.tangle (-(Real.pi / 2))) (X.tangle.arc i t) (X.arcFrame i t) =
        fderiv ℝ (aboutEnds X.tangle (1 * -(Real.pi / 2))) (X.tangle.arc i t)
          (Curve.turn ((1 - 1) * Θ (X.tangle.arc i t).2.2) (X.arcFrame i t))
      rw [one_mul, sub_self, zero_mul, Curve.turn_zero]
    · show fderiv ℝ (aboutEnds X.tangle (-(Real.pi / 2))) (X.tangle.circle j t)
          (X.circleFrame j t) =
        fderiv ℝ (aboutEnds X.tangle (1 * -(Real.pi / 2))) (X.tangle.circle j t)
          (Curve.turn ((1 - 1) * Θ (X.tangle.circle j t).2.2) (X.circleFrame j t))
      rw [one_mul, sub_self, zero_mul, Curve.turn_zero]

/-! ### The classes -/

/-- The tangles in the box of width `W` and height `H` from the word `v` to the word `w` with a
framing that has the vector `(1, 0, 0)` at the end points, with any numbers of components. -/
def SideTangle (W H : ℝ) (v w : List Bool) : Type :=
  {X : Σ a c : ℕ, EndFramed (1, 0, 0) a c // X.2.2.tangle.width = W ∧ X.2.2.tangle.height = H ∧
    X.2.2.tangle.botWord = v ∧ X.2.2.tangle.topWord = w}

/-- The classes of the tangles framed with the vector `(1, 0, 0)` at the end points, in the box of
width `W` and height `H` and from the word `v` to the word `w`, up to isotopy in this box. -/
def SideHom (W H : ℝ) (v w : List Bool) : Type :=
  Quot fun S S' : SideTangle W H v w => ∃ (a c : ℕ) (X Y : EndFramed (1, 0, 0) a c),
    S.1 = ⟨a, c, X⟩ ∧ S'.1 = ⟨a, c, Y⟩ ∧ X.IsIsotopic Y

/-- The map `f` carries the class of a tangle framed with `(1, 0, 0)` at the end points to the
class of each framed tangle obtained from it by a quarter turn of the framing near the two
faces. -/
def IsQuarterTurnMap {W H : ℝ} {v w : List Bool} (f : SideHom W H v w → FramedHom v w) : Prop :=
  ∀ (a c : ℕ) (X : EndFramed (1, 0, 0) a c) (hX : X.tangle.width = W ∧ X.tangle.height = H ∧
    X.tangle.botWord = v ∧ X.tangle.topWord = w) (G : FramedTangleB a c),
    G.IsQuarterTurnOf X.tangle X.arcFrame X.circleFrame →
      (f (Quot.mk _ ⟨⟨a, c, X⟩, hX⟩)).IsClassOf G

variable {W H : ℝ} {v w : List Bool}

/-- The quarter turn about the end points, on classes. -/
noncomputable def quarterTurnMap (W H : ℝ) (v w : List Bool) : SideHom W H v w → FramedHom v w :=
  Quot.lift
    (fun S => FramedHom.mk (quarterTurn _ _ S.1.2.2) (by
      obtain ⟨h1, h2⟩ := hasEnds_quarterTurn S.1.2.2
      exact ⟨h1.trans S.2.2.2.1, h2.trans S.2.2.2.2⟩))
    (by
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨a, c, X, Y, rfl, rfl, h⟩
      exact FramedHom.mk_eq_mk_of_freeEndIsotopic _ _ (isIsotopic_iff.1 h).2.2)

/-- The quarter turn about the end points agrees on classes with the quarter turns of the
framing. -/
theorem isQuarterTurnMap_quarterTurnMap : IsQuarterTurnMap (quarterTurnMap W H v w) :=
  fun a c X _ _ hG => (FramedHom.isClassOf_mk (quarterTurn a c X) _).of_freeEndIsotopic
    (fixedEndIsotopic_quarterTurn X hG).symm.isotopic.freeEndIsotopic

/-- Every tangle framed with `(1, 0, 0)` at the end points is isotopic in its box to one whose
framing has a quarter turn near the two faces. -/
theorem exists_isIsotopic_isQuarterTurnOf (X : EndFramed (1, 0, 0) a c) :
    ∃ (Y : EndFramed (1, 0, 0) a c) (G : FramedTangleB a c), X.IsIsotopic Y ∧
      G.IsQuarterTurnOf Y.tangle Y.arcFrame Y.circleFrame := by
  obtain ⟨G, hG, ht⟩ := (quarterTurn a c X).exists_fixedEndIsotopic_transversal
  obtain ⟨ν, μ, hfr, hq⟩ := G.exists_isQuarterTurnOf ht
  refine ⟨⟨G.toTangleB, ν, μ, hfr⟩, G, isIsotopic_iff.2 ⟨?_, ?_, ?_⟩, hq⟩
  · exact hG.toTangleB.width_eq
  · exact hG.toTangleB.height_eq
  · exact (hG.trans (fixedEndIsotopic_quarterTurn ⟨G.toTangleB, ν, μ, hfr⟩ hq)).isotopic
      |>.freeEndIsotopic

/-- An isotopy in a box keeps the words on the two end lines. -/
theorem word_eq_of_isIsotopic {X Y : EndFramed (1, 0, 0) a c} (h : X.IsIsotopic Y) :
    Y.tangle.botWord = X.tangle.botWord ∧ Y.tangle.topWord = X.tangle.topWord := by
  have h1 := (isIsotopic_iff.1 h).2.2
  obtain ⟨b0, t0⟩ := hasEnds_quarterTurn X
  obtain ⟨b1, t1⟩ := hasEnds_quarterTurn Y
  exact ⟨b1.symm.trans (h1.botWord_eq.symm.trans b0), t1.symm.trans (h1.topWord_eq.symm.trans t0)⟩

/-- **Quarter turns of the framing give exactly one map** from the classes of the tangles framed
with `(1, 0, 0)` at the end points to the classes of framed tangles. -/
theorem existsUnique_isQuarterTurnMap (W H : ℝ) (v w : List Bool) :
    ∃! f : SideHom W H v w → FramedHom v w, IsQuarterTurnMap f := by
  refine ⟨quarterTurnMap W H v w, isQuarterTurnMap_quarterTurnMap, fun f hf => funext fun q => ?_⟩
  obtain ⟨⟨⟨a, c, X⟩, hX⟩, rfl⟩ := Quot.exists_rep q
  obtain ⟨Y, G, hXY, hG⟩ := exists_isIsotopic_isQuarterTurnOf X
  obtain ⟨hw, hh, -⟩ := isIsotopic_iff.1 hXY
  obtain ⟨hb, ht⟩ := word_eq_of_isIsotopic hXY
  have hY : Y.tangle.width = W ∧ Y.tangle.height = H ∧ Y.tangle.botWord = v ∧
      Y.tangle.topWord = w :=
    ⟨hw.symm.trans hX.1, hh.symm.trans hX.2.1, hb.trans hX.2.2.1, ht.trans hX.2.2.2⟩
  have e : (Quot.mk _ ⟨⟨a, c, X⟩, hX⟩ : SideHom W H v w) = Quot.mk _ ⟨⟨a, c, Y⟩, hY⟩ :=
    Quot.sound ⟨a, c, X, Y, rfl, rfl, hXY⟩
  rw [e]
  exact (hf a c Y hY G hG).eq (isQuarterTurnMap_quarterTurnMap a c Y hY G hG)

/-- **The quarter turn of the end vectors is bijective on classes.** The classes of the tangles
from `v` to `w` framed with `(1, 0, 0)` at the end points, in a box of any given size, correspond
to the morphisms from `v` to `w` in the category of framed tangles. -/
theorem IsQuarterTurnMap.bijective (hW : 0 < W) (hH : 0 < H) {f : SideHom W H v w → FramedHom v w}
    (hf : IsQuarterTurnMap f) : Function.Bijective f := by
  rw [(existsUnique_isQuarterTurnMap W H v w).unique hf isQuarterTurnMap_quarterTurnMap]
  constructor
  · intro q q' h
    obtain ⟨⟨⟨a, c, X⟩, hX⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨⟨⟨a', c', Y⟩, hY⟩, rfl⟩ := Quot.exists_rep q'
    obtain ⟨rfl, rfl⟩ := FramedHom.mk_components _ _ h
    exact Quot.sound ⟨a, c, X, Y, rfl, rfl, isIsotopic_iff.2 ⟨hX.1.trans hY.1.symm,
      hX.2.1.trans hY.2.1.symm, (FramedHom.mk_eq_mk_iff _ _).1 h⟩⟩
  · intro g
    obtain ⟨a, c, G, hG, rfl⟩ := FramedHom.exists_isClassOf g
    have hGw := G.width_pos
    have hGh := G.height_pos
    obtain ⟨G', hG'⟩ : ∃ G' : FramedTangleB a c, G' = G.rescale (fun x => W / G.width * x)
      (fun x => H / G.height * x) (FramedTangleB.isIncrDiffeo_const_mul (by positivity))
      (FramedTangleB.isIncrDiffeo_const_mul (by positivity)) (mul_zero _) (mul_zero _) := ⟨_, rfl⟩
    have hiso : G.FreeEndIsotopic G' := by
      rw [hG']
      exact (FramedTangleB.isotopic_rescale G _ _ _ _).freeEndIsotopic
    have hw : G'.width = W := by
      rw [hG']
      exact div_mul_cancel₀ W hGw.ne'
    have hh : G'.height = H := by
      rw [hG']
      exact div_mul_cancel₀ H hGh.ne'
    obtain ⟨X, rfl⟩ := (quarterTurn a c).surjective G'
    obtain ⟨hb, ht⟩ := hasEnds_quarterTurn X
    refine ⟨Quot.mk _ ⟨⟨a, c, X⟩, hw, hh, hb.symm.trans (hiso.botWord_eq.symm.trans hG.1),
      ht.symm.trans (hiso.topWord_eq.symm.trans hG.2)⟩, ?_⟩
    exact (FramedHom.mk_eq_mk_of_freeEndIsotopic _ _ hiso).symm

end Checks.EndVector
