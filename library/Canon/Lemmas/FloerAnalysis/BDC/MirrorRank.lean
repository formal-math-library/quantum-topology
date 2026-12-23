/-
The rank of reduced Khovanov homology of the mirror image of a diagram.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.FloerAnalysis.BDC.KhovanovPage
import Canon.Lemmas.Homology.DegreeTotal
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Reduced Khovanov homology of the mirror image

A smoothing of the mirror image is the smoothing of the opposite state of the diagram, with the
same circles.  Exchanging the two labels on every circle turns multiplication into the transpose
of comultiplication, so modulo two the reduced complex of the mirror image is the dual of the
reduced complex: its matrix is the transpose.  Hence the two homologies have the same dimension.

## Main results

* `FloerAnalysis.BDC.edgeIncidence_mirrorState`: the maps of the edges are transposes.
* `FloerAnalysis.BDC.finrank_reducedHomology_mirror`: the equality of the dimensions.
-/

namespace FloerAnalysis.BDC

open Diagram KhovanovB CubeCommutes

section Circles

variable (D : PD)

/-- The smoothing of the mirror image at the opposite state is that of the diagram. -/
theorem smooth_mirror (s : D.State) : D.mirror.smooth (fun c => !s c) = D.smooth s := by
  funext d
  change (if (!D.isOver d) = (!s d.1) then _ else _) = if D.isOver d = s d.1 then _ else _
  exact if_congr ⟨Bool.not_inj, congrArg _⟩ rfl rfl

/-- A circle of a state of the diagram, as a circle of the opposite state of the mirror image. -/
def mirrorCircle (s : D.State) : D.Circle s ≃ D.mirror.Circle (fun c => !s c) :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun d => by
    change D.IsFirstOnCircle s d ↔
      IsLeast (D.dartRank '' {d' | StateCircles.circleSetoid D.edge
        (D.mirror.smooth fun c => !s c) d d'}) (D.dartRank d)
    rw [smooth_mirror]
    rfl) (Equiv.refl _)

/-- The circle through a dart in the mirror image. -/
theorem mirrorCircle_dartCircle (s : D.State) (d : D.Dart) :
    mirrorCircle D s (D.dartCircle s d) = D.mirror.dartCircle (fun c => !s c) d := by
  refine congrArg Sum.inl (Subtype.ext ?_)
  change InvolutionPair.circleFirst D.edge (D.smooth s) D.dartRank (4 * D.numCrossings) d =
    InvolutionPair.circleFirst D.edge (D.mirror.smooth fun c => !s c) D.dartRank
      (4 * D.numCrossings) d
  rw [smooth_mirror]

/-- The circle of an arc in the mirror image. -/
theorem mirrorCircle_circleOf (s : D.State) (z : D.Edge) :
    mirrorCircle D s (D.circleOf s z) = D.mirror.circleOf (fun c => !s c) z := by
  induction z using D.edge_cases with
  | dart d => exact mirrorCircle_dartCircle D s d
  | loop l => rfl

/-- Two darts are on one circle of the mirror image exactly when they are on one circle of the
opposite state of the diagram. -/
theorem dartCircle_mirror_eq_iff (s : D.State) (d d' : D.Dart) :
    D.mirror.dartCircle (fun c => !s c) d = D.mirror.dartCircle (fun c => !s c) d' ↔
      D.dartCircle s d = D.dartCircle s d' := by
  rw [← mirrorCircle_dartCircle, ← mirrorCircle_dartCircle]
  exact (mirrorCircle D s).injective.eq_iff

variable {D}

/-- The dual of an enhanced state: the opposite state, with every label exchanged. -/
def mirrorState (x : EnhancedState D) : EnhancedState D.mirror :=
  ⟨fun c => !x.state c, fun C => !x.label ((mirrorCircle D x.state).symm C)⟩

/-- The label of the dual state at an arc. -/
theorem mirrorState_label (x : EnhancedState D) (z : D.Edge) :
    (mirrorState x).label (D.mirror.circleOf (mirrorState x).state z) =
      !x.label (D.circleOf x.state z) := by
  change (!x.label ((mirrorCircle D x.state).symm (D.mirror.circleOf (fun c => !x.state c) z))) = _
  rw [← mirrorCircle_circleOf, Equiv.symm_apply_apply]

/-- Dualising is a bijection of the enhanced states. -/
theorem mirrorState_bijective : Function.Bijective (mirrorState (D := D)) := by
  constructor
  · rintro ⟨s, l⟩ ⟨t, m⟩ h
    obtain rfl : s = t :=
      funext fun c => Bool.not_inj (congrFun (congrArg EnhancedState.state h) c)
    have h' := eq_of_heq (EnhancedState.mk.inj h).2
    refine congrArg _ (funext fun C => Bool.not_inj ?_)
    simpa using congrFun h' (mirrorCircle D s C)
  · rintro ⟨t, m⟩
    obtain ⟨s, rfl⟩ : ∃ s : D.State, t = fun c => !s c :=
      ⟨fun c => !t c, funext fun c => (Bool.not_not (t c)).symm⟩
    refine ⟨⟨s, fun C => !m (mirrorCircle D s C)⟩, ?_⟩
    refine congrArg (EnhancedState.mk (D := D.mirror) fun c => !s c) (funext fun C => ?_)
    exact (Bool.not_not _).trans (congrArg m ((mirrorCircle D s).apply_symm_apply C))

/-- **The maps of the edges are transposes.**  An edge of the mirror image between dual states
has the entry of the edge of the diagram. -/
theorem edgeIncidence_mirrorState (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D.mirror c (mirrorState y)
        (mirrorState x) =
      edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y := by
  have hdual : ∀ a b e : Bool,
      KhovanovB.comulCoeff (!e) (!a) (!b) = KhovanovB.mulCoeff a b e ∧
        KhovanovB.mulCoeff (!b) (!e) (!a) = KhovanovB.comulCoeff a b e := by decide
  have hcongr : ∀ (f : Bool → Bool → Bool → ℤ) {a a' b b' e e' : Bool},
      a = a' → b = b' → e = e' → f a b e = f a' b' e' := by
    rintro f a a' b b' e e' rfl rfl rfl
    rfl
  have hlab : ∀ (z : EnhancedState D) (d : D.Dart),
      (mirrorState z).label (D.mirror.dartCircle (mirrorState z).state d) =
        !z.label (D.dartCircle z.state d) := fun z d => mirrorState_label z (D.edgeOf d)
  have hloop : ∀ (z : EnhancedState D) (l : Fin D.loops),
      (mirrorState z).label (D.mirror.loopCircle (mirrorState z).state l) =
        !z.label (D.loopCircle z.state l) := fun z l => mirrorState_label z (Sum.inr l)
  have heq : ∀ (z : EnhancedState D) (d d' : D.Dart),
      D.mirror.dartCircle (mirrorState z).state d = D.mirror.dartCircle (mirrorState z).state d' ↔
        D.dartCircle z.state d = D.dartCircle z.state d' := fun z =>
    dartCircle_mirror_eq_iff D z.state
  unfold edgeIncidence
  by_cases hs : x.state c = false ∧ y.state = Function.update x.state c true
  · obtain ⟨hx, hy⟩ := hs
    have hx' : (mirrorState y).state c = false :=
      (congrArg (!·) ((congrFun hy c).trans (Function.update_self ..))).trans rfl
    have hy' : (mirrorState x).state = Function.update (mirrorState y).state c true := by
      have h : ∀ i : D.Crossing,
          (!x.state i) = Function.update (fun j => !y.state j) c true i := by
        intro i
        rcases eq_or_ne i c with rfl | hi
        · rw [Function.update_self, hx]
          rfl
        · rw [Function.update_of_ne hi, hy, Function.update_of_ne hi]
      exact funext h
    have hms : MergeOrSplit (D.dartCircle x.state) (D.dartCircle y.state) ((c, 0) : D.Dart)
        (c, 2) := by
      have h := D.isPlanar.circleOf_merge_or_split x.state c hx
      rw [← hy] at h
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, fun u v => h3 (D.edgeOf u) (D.edgeOf v)⟩
      · exact Or.inr ⟨h2, h1, fun u v => h3 (D.edgeOf u) (D.edgeOf v)⟩
    have hon : ∀ d, (D.dartCircle y.state d = D.dartCircle y.state (c, 0) ∨
          D.dartCircle y.state d = D.dartCircle y.state (c, 2)) ↔
        (D.dartCircle x.state d = D.dartCircle x.state (c, 0) ∨
          D.dartCircle x.state d = D.dartCircle x.state (c, 2)) := by
      intro d
      rcases hms with R | R
      · rw [← R.2.1, or_self]
        exact R.coarse_eq_iff d
      · rw [← R.2.1, or_self]
        exact (R.coarse_eq_iff d).symm
    by_cases hC : (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
            D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
            y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
          ∀ l : Fin D.loops,
            y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)
    · refine (if_pos ?_).trans (Eq.trans ?_ (if_pos ?_).symm)
      · refine ⟨hx', hy', fun d h0 h2 => ?_, fun l => ?_⟩
        · have hne : ¬ (D.dartCircle x.state d = D.dartCircle x.state (c, 0) ∨
              D.dartCircle x.state d = D.dartCircle x.state (c, 2)) := fun h =>
            ((hon d).2 h).elim (fun e => h0 ((heq y d _).2 e)) fun e => h2 ((heq y d _).2 e)
          rw [not_or] at hne
          exact ((hlab x d).trans (congrArg (!·) (hC.1 d hne.1 hne.2).symm)).trans (hlab y d).symm
        · exact ((hloop x l).trans (congrArg (!·) (hC.2 l).symm)).trans (hloop y l).symm
      swap
      · exact ⟨hx, hy, hC⟩
      rcases hms with R | R
      · refine (if_neg ?_).trans ((if_pos ?_).trans (Eq.trans ?_ (if_pos ?_).symm))
        · exact fun h => h.1 ((heq y _ _).2 R.2.1)
        · exact ⟨(heq y _ _).2 R.2.1, fun e => R.1 ((heq x _ _).1 e)⟩
        swap
        · exact ⟨R.1, R.2.1⟩
        exact (hcongr _ (hlab y _) (hlab x _) (hlab x _)).trans (hdual _ _ _).1
      · refine (if_pos ?_).trans (Eq.trans ?_ ((if_neg ?_).trans (if_pos ?_)).symm)
        · exact ⟨fun e => R.1 ((heq y _ _).1 e), (heq x _ _).2 R.2.1⟩
        swap
        · exact fun h => h.1 R.2.1
        swap
        · exact ⟨R.2.1, R.1⟩
        exact (hcongr _ (hlab y _) (hlab y _) (hlab x _)).trans (hdual _ _ _).2
    · refine (if_neg ?_).trans (if_neg fun h => hC ⟨h.2.2.1, h.2.2.2⟩).symm
      rintro ⟨-, -, hd, hl⟩
      refine hC ⟨fun d h0 h2 => ?_, fun l => ?_⟩
      · have hne : ¬ (D.dartCircle y.state d = D.dartCircle y.state (c, 0) ∨
            D.dartCircle y.state d = D.dartCircle y.state (c, 2)) := fun h =>
          ((hon d).1 h).elim h0 h2
        exact (Bool.not_inj ((hlab x d).symm.trans ((hd d (fun e => hne (Or.inl ((heq y d _).1 e)))
          fun e => hne (Or.inr ((heq y d _).1 e))).trans (hlab y d)))).symm
      · exact (Bool.not_inj ((hloop x l).symm.trans ((hl l).trans (hloop y l)))).symm
  · refine (if_neg ?_).trans (if_neg fun h => hs ⟨h.1, h.2.1⟩).symm
    rintro ⟨hx', hy', -⟩
    replace hx' : (!y.state c) = false := hx'
    have hy'' : ∀ i : D.Crossing, (!x.state i) = Function.update (fun j => !y.state j) c true i :=
      congrFun hy'
    refine hs ⟨?_, funext fun i => ?_⟩
    · simpa using hy'' c
    · rcases eq_or_ne i c with rfl | hi
      · rw [Function.update_self]
        simpa using hx'
      · rw [Function.update_of_ne hi]
        have := hy'' i
        rw [Function.update_of_ne hi] at this
        exact (Bool.not_inj this).symm

/-- Modulo two the incidence numbers between dual states are those of the diagram. -/
theorem incidence_mirrorState (x y : EnhancedState D) :
    ((incidence D.mirror (mirrorState y) (mirrorState x) : ℤ) : ZMod 2) =
      ((incidence D x y : ℤ) : ZMod 2) := by
  rw [KhovanovPage.incidence_eq_sum_edgeIncidence, KhovanovPage.incidence_eq_sum_edgeIncidence]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (edgeIncidence_mirrorState (D := D) c x y)

end Circles

variable {D : PD} (p : D.Edge)

/-- An arc of a diagram as an arc of the mirror image, which has the same arcs. -/
def mirrorEdge : D.mirror.Edge :=
  p

/-- The state of the reduced complex of the mirror image that is dual to a state of the reduced
complex: relabel the marked circle `x`, then dualise. -/
def mirrorReduced (x : ReducedState D p) : ReducedState D.mirror (mirrorEdge p) :=
  ⟨mirrorState ⟨x.1.state, Function.update x.1.label (D.circleOf x.1.state p) true⟩,
    (mirrorState_label _ p).trans
      (congrArg (!·) (Function.update_self (f := x.1.label) (D.circleOf x.1.state p) true))⟩

/-- The duality of the reduced states is a bijection. -/
theorem mirrorReduced_bijective : Function.Bijective (mirrorReduced p) := by
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨⟨s, l⟩, hl⟩ ⟨⟨t, m⟩, hm⟩ h
    have h' := mirrorState_bijective.1 (congrArg Subtype.val h)
    obtain rfl : s = t := congrArg EnhancedState.state h'
    have he := eq_of_heq (EnhancedState.mk.inj h').2
    refine Subtype.ext (congrArg (EnhancedState.mk s) ?_)
    calc l = Function.update (Function.update l (D.circleOf s p) true) (D.circleOf s p) false := by
          rw [Function.update_idem, Function.update_eq_self_iff.2 hl.symm]
      _ = m := by
          rw [show Function.update l (D.circleOf s p) true =
            Function.update m (D.circleOf s p) true from he,
            Function.update_idem, Function.update_eq_self_iff.2 hm.symm]
  · obtain ⟨⟨s, l⟩, ha⟩ := mirrorState_bijective.2 y.1
    have hy := y.2
    rw [← ha] at hy
    have hl : l (D.circleOf s p) = true := by
      simpa using (mirrorState_label ⟨s, l⟩ p).symm.trans hy
    refine ⟨⟨⟨s, Function.update l (D.circleOf s p) false⟩, Function.update_self ..⟩,
      Subtype.ext (Eq.trans (congrArg (fun f => mirrorState (EnhancedState.mk s f)) ?_) ha)⟩
    change Function.update (Function.update l (D.circleOf s p) false) (D.circleOf s p) true = l
    rw [Function.update_idem, Function.update_eq_self_iff.2 hl.symm]

/-- Modulo two the matrix of the reduced complex of the mirror image is the transpose. -/
theorem reducedIncidence_mirrorReduced (x y : ReducedState D p) :
    ((reducedIncidence D.mirror (mirrorEdge p) (mirrorReduced p y) (mirrorReduced p x) : ℤ) :
        ZMod 2) = ((reducedIncidence D p x y : ℤ) : ZMod 2) := by
  obtain ⟨⟨s, l⟩, hl⟩ := x
  obtain ⟨⟨t, m⟩, hm⟩ := y
  refine (incidence_mirrorState _ _).trans (congrArg _ ((incidence_eq_update_marked D.isPlanar p
    _ _ (Function.update_self ..) (Function.update_self ..)).trans ?_))
  dsimp only
  rw [Function.update_idem, Function.update_idem, Function.update_eq_self_iff.2 hl.symm,
    Function.update_eq_self_iff.2 hm.symm]
  rfl

/-- The differential of the reduced complex of a diagram squares to zero. -/
theorem range_reducedDifferential_le_ker :
    LinearMap.range (reducedDifferential (ZMod 2) D p) ≤
      LinearMap.ker (reducedDifferential (ZMod 2) D p) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨f, rfl⟩ :
      ∃ f : EnhancedState D → ZMod 2, (fun z : ReducedState D p => f z.1) = g :=
    ⟨fun x => if h : x.label (D.circleOf x.state p) = false then g ⟨x, h⟩ else 0,
      funext fun z => dif_pos z.2⟩
  have hstep : ∀ f : EnhancedState D → ZMod 2,
      reducedDifferential (ZMod 2) D p (fun z => f z.1) = fun z => differential (ZMod 2) D f z.1 :=
    differential_comp_val D.isPlanar p (reducedDifferential (ZMod 2) D p) fun _ _ => rfl
  rw [LinearMap.mem_ker, hstep, hstep]
  exact funext fun z => congrFun
    (LinearMap.congr_fun (differential_comp_differential (ZMod 2) D.isPlanar) f) z.1

/-- The sum over the bidegrees of the reduced homology is the homology of the reduced complex. -/
theorem nonempty_directSum_reducedHomology_equiv (o : D.Orientation) :
    Nonempty (
      DirectSum (ℤ × ℤ) (fun ij => reducedHomology (ZMod 2) D o p ij.1 ij.2) ≃ₗ[ZMod 2]
      (↥(LinearMap.ker (reducedDifferential (ZMod 2) D p)) ⧸
        (LinearMap.range (reducedDifferential (ZMod 2) D p)).submoduleOf
          (LinearMap.ker (reducedDifferential (ZMod 2) D p)))) := by
  let a : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
  let b : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card
  let t : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun q => (q.1 + a, q.2 - b + 2 * a), fun q => (q.1 - a, q.2 + b - 2 * a),
      fun q => Prod.ext (by simp) (by simp only; ring),
      fun q => Prod.ext (by simp) (by simp only; ring)⟩
  have hP : ∀ (q : ℤ × ℤ) (f : ReducedState D p → ZMod 2),
      f ∈ reducedPiece (ZMod 2) D p q.1 q.2 ↔
        ∀ x, f x ≠ 0 → (x.1.height, x.1.qDegree - 1) = q :=
    fun q f => forall₂_congr fun x _ =>
      ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  have hd : ∀ q : ℤ × ℤ, ∀ f ∈ reducedPiece (ZMod 2) D p q.1 q.2,
      reducedDifferential (ZMod 2) D p f ∈ reducedPiece (ZMod 2) D p
        ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ) q).1
        ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ) q).2 := by
    intro q f hf y hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x, f x * (reducedIncidence D p x y : ZMod 2) ≠ 0 from hy)
    obtain ⟨h1, h2⟩ := hf x (left_ne_zero_of_mul hx)
    obtain ⟨h3, h4⟩ := incidence_ne_zero D.isPlanar (x := x.1) (y := y.1) fun h =>
      right_ne_zero_of_mul hx (by rw [show reducedIncidence D p x y = 0 from h, Int.cast_zero])
    exact ⟨by rw [h3, h1]; rfl, by rw [h4, h2]; rfl⟩
  exact ⟨(DirectSum.lequivCongrLeft (ZMod 2) t.symm).symm.trans
    (DegreeTotal.piecesEquiv
      (P := fun q : ℤ × ℤ => reducedPiece (ZMod 2) D p q.1 q.2) hP hd)⟩

/-- The sum of the reduced homologies is the number of states less twice the rank of the
differential. -/
theorem finrank_reducedHomology_add (o : D.Orientation) :
    Module.finrank (ZMod 2)
        (DirectSum (ℤ × ℤ) fun ij => reducedHomology (ZMod 2) D o p ij.1 ij.2) +
      2 * (Matrix.of fun x y => ((reducedIncidence D p x y : ℤ) : ZMod 2)).rank =
      Fintype.card (ReducedState D p) := by
  obtain ⟨e⟩ := nonempty_directSum_reducedHomology_equiv p o
  rw [e.finrank_eq]
  set f := reducedDifferential (ZMod 2) D p with hf
  have hle : LinearMap.range f ≤ LinearMap.ker f := range_reducedDifferential_le_ker p
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).submoduleOf (LinearMap.ker f))
  have h2 := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have h3 := f.finrank_range_add_finrank_ker
  have h4 : Module.finrank (ZMod 2) (LinearMap.range f) =
      (Matrix.of fun x y => ((reducedIncidence D p x y : ℤ) : ZMod 2)).rank := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
    rfl
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

/-- **Mirror invariance of the rank.**  A diagram and its mirror image have reduced Khovanov
homology modulo two of the same total dimension, for any marked arcs and orientations. -/
theorem finrank_reducedHomology_mirror (o : D.Orientation) (o' : D.mirror.Orientation)
    (p' : D.mirror.Edge) :
    Module.finrank (ZMod 2)
        (DirectSum (ℤ × ℤ) fun ij => reducedHomology (ZMod 2) D.mirror o' p' ij.1 ij.2) =
      Module.finrank (ZMod 2)
        (DirectSum (ℤ × ℤ) fun ij => reducedHomology (ZMod 2) D o p ij.1 ij.2) := by
  have hp : Module.finrank (ZMod 2)
        (DirectSum (ℤ × ℤ) fun ij => reducedHomology (ZMod 2) D.mirror o' p' ij.1 ij.2) =
      Module.finrank (ZMod 2)
        (DirectSum (ℤ × ℤ) fun ij =>
          reducedHomology (ZMod 2) D.mirror o' (mirrorEdge p) ij.1 ij.2) :=
    (DFinsupp.mapRange.linearEquiv fun ij : ℤ × ℤ =>
      Nonempty.some (α := reducedHomology (ZMod 2) D.mirror o' p' ij.1 ij.2 ≃ₗ[ZMod 2]
          reducedHomology (ZMod 2) D.mirror o' (mirrorEdge p) ij.1 ij.2)
        (nonempty_subquotient_marked_linearEquiv_of_two_eq_zero (by decide) D.mirror.isPlanar
          p' (mirrorEdge p) (reducedDifferential (ZMod 2) D.mirror p') (fun _ _ => rfl)
          (reducedDifferential (ZMod 2) D.mirror (mirrorEdge p)) (fun _ _ => rfl) _ _ _
          (reducedPiece (ZMod 2) D.mirror p' _ _) (reducedPiece (ZMod 2) D.mirror p' _ _)
          (reducedPiece (ZMod 2) D.mirror (mirrorEdge p) _ _)
          (reducedPiece (ZMod 2) D.mirror (mirrorEdge p) _ _)
          (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          fun _ => Iff.rfl)).finrank_eq
  let φ := Equiv.ofBijective _ (mirrorReduced_bijective p)
  have hM : (Matrix.of fun x y =>
      ((reducedIncidence D.mirror (mirrorEdge p) x y : ℤ) : ZMod 2)).submatrix φ φ =
      (Matrix.of fun x y => ((reducedIncidence D p x y : ℤ) : ZMod 2)).transpose :=
    Matrix.ext fun y x => reducedIncidence_mirrorReduced p x y
  have hrank := congrArg Matrix.rank hM
  rw [Matrix.rank_submatrix, Matrix.rank_transpose] at hrank
  have h1 := finrank_reducedHomology_add (D := D) p o
  have h2 := finrank_reducedHomology_add (D := D.mirror) (mirrorEdge p) o'
  have h3 := Fintype.card_congr φ
  omega

end FloerAnalysis.BDC
