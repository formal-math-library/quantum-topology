/-
The value of a saddle at the winding colours.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MovieValue
import Canon.Bridge.Proofs.LevineZemke.PullbackClosure
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip
import Canon.Bridge.Proofs.LevineZemke.StepValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColour

/-!
# The value of a saddle

Between colourings that it keeps, a saddle has as value the weight of the colour at its band for
degree `-1`: the cylinders weigh one.

## Main results

* `Canon.BarNatan.cobordismColour_connecting`,
  `Canon.LinkHomology.MovieStep.colourEntry_saddleEntry`;
* `Knot.exists_value_of_saddle_movie`: the value of a movie of a relabelling, a saddle and a
  relabelling.
-/

noncomputable section

open Sum CategoryTheory
open scoped Manifold

attribute [local instance] Mat_.linear

namespace Canon.BarNatan

variable {S T : Smoothing 0}

section Connecting

open LinkHomology

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {f : Z → S.Circle} {g : Z → T.Circle}

omit [Fintype Z] [DecidableEq Z] in
/-- Where one family of circles merges two of the other, it has one circle through each class, and
the other two through the merged class and one through the others. -/
theorem card_image_of_isMerge {A B : Type*} [DecidableEq A] [DecidableEq B] {a : Z → A}
    {b : Z → B} {p q : Z} (hm : IsMerge (Setoid.ker a) (Setoid.ker b) p q) {s : Finset Z} {z : Z}
    (hs : ∀ w, w ∈ s ↔ b w = b z) :
    (s.image a).card = (if b z = b p then 2 else 1) ∧ (s.image b).card = 1 := by
  have hrel : ∀ u v, b u = b v ↔ a u = a v ∨ ((a u = a p ∨ a u = a q) ∧ (a v = a p ∨ a v = a q)) :=
    fun u v => by
      show Setoid.ker b u v ↔ _
      rw [hm.eq_joinPair]
      rfl
  refine ⟨?_, ?_⟩
  · split_ifs with hz
    · rw [show s.image a = {a p, a q} from Finset.ext fun c => ?_,
        Finset.card_pair hm.not_rel]
      simp only [Finset.mem_image, hs, Finset.mem_insert, Finset.mem_singleton, hz]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, rfl⟩
        rcases (hrel w p).1 hw with e | ⟨e, -⟩
        exacts [.inl e, e]
      · rintro (rfl | rfl)
        exacts [⟨p, rfl, rfl⟩, ⟨q, (hrel q p).2 (.inr ⟨.inr rfl, .inl rfl⟩), rfl⟩]
    · rw [show s.image a = {a z} from Finset.ext fun c => ?_, Finset.card_singleton]
      simp only [Finset.mem_image, hs, Finset.mem_singleton]
      refine ⟨?_, fun e => ⟨z, rfl, e.symm⟩⟩
      rintro ⟨w, hw, rfl⟩
      rcases (hrel w z).1 hw with e | ⟨-, e⟩
      · exact e
      · exact absurd ((hrel z p).2 (.inr ⟨e, .inl rfl⟩)) hz
  · rw [show s.image b = {b z} from Finset.ext fun c => ?_, Finset.card_singleton]
    simp only [Finset.mem_image, hs, Finset.mem_singleton]
    exact ⟨fun ⟨w, hw, e⟩ => e.symm.trans hw, fun e => ⟨z, rfl, e.symm⟩⟩

omit [DecidableEq Z] in
/-- **A saddle between colours that correspond has the weight of degree `-1` of the colour at its
band.** -/
theorem cobordismColour_connecting (hf : Function.Surjective f) (hg : Function.Surjective g)
    {p q : Z} (hs : IsSaddle (Setoid.ker f) (Setoid.ker g) p q) {x : S.Circle → Bool}
    {y : T.Circle → Bool} (h : ∀ z, x (f z) = y (g z)) :
    cobordismColour (Cobordism.connecting f g hf hg) x y Fin.elim0 =
      colourWeight (x (f p)) (-1) := by
  classical
  set j := Setoid.ker f ⊔ Setoid.ker g
  have hj : j ≤ Setoid.ker fun z => x (f z) := sup_le (fun u v e => congrArg x e) fun u v e =>
    ((h u).trans (congrArg y e)).trans (h v).symm
  have hcard : ∀ z, (Cobordism.classBoundary f g (Quotient.mk j z)).card =
      if Quotient.mk j z = Quotient.mk j p then 3 else 2 := fun z => by
    rw [Cobordism.classBoundary, Finset.card_disjSum, Finset.card_disjSum, Finset.card_empty,
      add_zero]
    rcases hs with hm | hm
    · have hjg : j = Setoid.ker g := sup_eq_right.2 (hm.eq_joinPair ▸ le_joinPair _ _ _)
      have hmk : ∀ w v, Quotient.mk j w = Quotient.mk j v ↔ g w = g v := fun w v => by
        rw [Quotient.eq]
        exact hjg ▸ Iff.rfl
      obtain ⟨h₁, h₂⟩ := card_image_of_isMerge hm (z := z)
        (s := Finset.univ.filter fun w => Quotient.mk j w = Quotient.mk j z) fun w => by
          rw [Finset.mem_filter, hmk, and_iff_right (Finset.mem_univ w)]
      rw [h₁, h₂]
      simp only [hmk]
      split_ifs <;> rfl
    · have hjf : j = Setoid.ker f := sup_eq_left.2 (hm.eq_joinPair ▸ le_joinPair _ _ _)
      have hmk : ∀ w v, Quotient.mk j w = Quotient.mk j v ↔ f w = f v := fun w v => by
        rw [Quotient.eq]
        exact hjf ▸ Iff.rfl
      obtain ⟨h₁, h₂⟩ := card_image_of_isMerge hm (z := z)
        (s := Finset.univ.filter fun w => Quotient.mk j w = Quotient.mk j z) fun w => by
          rw [Finset.mem_filter, hmk, and_iff_right (Finset.mem_univ w)]
      rw [h₁, h₂]
      simp only [hmk]
      split_ifs <;> rfl
  have hval : ∀ z, componentColourValue (boundaryColour x y Fin.elim0)
      (⟨Cobordism.classBoundary f g (Quotient.mk j z),
        2 - (Cobordism.classBoundary f g (Quotient.mk j z)).card, 0⟩ : ComponentData (Atom S T)) =
      colourWeight (x (f z)) (2 - (Cobordism.classBoundary f g (Quotient.mk j z)).card) :=
      fun z => by
    rw [componentColourValue_of_mem _ (a := inl (f z))
      (by
        simp only [Cobordism.classBoundary, Finset.inl_mem_disjSum, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨z, rfl, rfl⟩), if_pos]
    · rfl
    rintro (C | C | i) hC
    · simp only [Cobordism.classBoundary, Finset.inl_mem_disjSum, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨w, hw, rfl⟩ := hC
      exact hj (Quotient.exact hw)
    · simp only [Cobordism.classBoundary, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨w, hw, rfl⟩ := hC
      exact (h w).symm.trans (hj (Quotient.exact hw))
    · exact i.elim0
  rw [cobordismColour, colourValue, Cobordism.connecting, Multiset.map_map]
  show ∏ c : Quotient j, componentColourValue _ _ = _
  rw [Fintype.prod_eq_single (Quotient.mk j p) fun c hc => ?_]
  · refine (hval p).trans ?_
    rw [hcard, if_pos rfl]
    rfl
  · induction c using Quotient.ind with
    | _ z =>
      refine (hval z).trans ?_
      rw [hcard, if_neg hc]
      exact LinkHomology.colourWeight_zero _

end Connecting

end Canon.BarNatan

namespace Canon.LinkHomology

open Canon.BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {k : PointColouring D}
  {B : Finset (Fin D.numCrossings)}

namespace MovieStep

section Saddle

variable (b : D.SaddleBand) {hE : (ofLinkDiagram (D.saddle b)).IsPlanar}
  {k₁ : PointColouring (D.saddle b)} {B₁ : Finset (Fin D.numCrossings)}

/-- The surface of a saddle in a state is the one that connects the circles through common
points. -/
theorem saddle_spanned_eq_connecting (B : Finset (Fin D.numCrossings))
    (handles) (hh : ∀ a, handles a = 0) :
    Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hE B)
      (fun C C' => ∃ p q, (q = b.point p ∨
        ((p = b.ends.1 ∨ p = b.ends.2) ∧ (q = b.newEnds.1 ∨ q = b.newEnds.2))) ∧
          closedCircleOf hD B p = C ∧ closedCircleOf hE B q = C') handles =
      Cobordism.connecting (closedCircleOf hD B ∘ pointBefore b)
        (closedCircleOf hE B ∘ pointAfter b)
        ((closedCircleOf_surjective hD).comp (pointBefore_surjective b))
        ((closedCircleOf_surjective hE).comp (pointAfter_surjective b)) := by
  set f := closedCircleOf hD B ∘ pointBefore b
  set g := closedCircleOf hE B ∘ pointAfter b
  have hs := isSaddle_band b (isPlanar_of_ofLinkDiagram hD) (isPlanar_of_ofLinkDiagram hE) B
  rw [show circlesBefore b B = Setoid.ker f by rw [circlesBefore, ← ker_closedCircleOf hD B]; rfl,
    show circlesAfter b B = Setoid.ker g by rw [circlesAfter, ← ker_closedCircleOf hE B]; rfl]
    at hs
  refine Cobordism.spanned_eq_connecting _ _ _ ?_ ?_ _ hh
  · rintro (v | _ | _)
    exacts [⟨v, _, .inl rfl, rfl, rfl⟩, ⟨_, _, .inr ⟨.inl rfl, .inl rfl⟩, rfl, rfl⟩,
      ⟨_, _, .inr ⟨.inr rfl, .inr rfl⟩, rfl, rfl⟩]
  · rintro e e' ⟨v, w, hvw, hv, hw⟩
    set J := Setoid.ker f ⊔ Setoid.ker g
    have hb : ∀ z, f z = closedCircleOf hD B v → J e z := fun z hz =>
      (le_sup_left : Setoid.ker f ≤ J) (hv.symm.trans hz.symm :)
    have he : ∀ z, g z = closedCircleOf hE B w → J z e' := fun z hz =>
      (le_sup_right : Setoid.ker g ≤ J) (hz.trans hw :)
    rcases hvw with rfl | ⟨hv', hw'⟩
    · exact J.trans (hb (.inl v) rfl) (he (.inl v) rfl)
    · have hside : ∀ a c, J (.inr a) (.inr c) := fun a c => by
        cases a <;> cases c
        exacts [J.refl _, hs.rel_sup, J.symm hs.rel_sup, J.refl _]
      obtain ⟨a, ha⟩ : ∃ a, pointBefore b (.inr a) = v := by
        rcases hv' with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨c, hc⟩ : ∃ c, pointAfter b (.inr c) = w := by
        rcases hw' with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      exact J.trans (hb (.inr a) (congrArg _ ha)) (J.trans (hside a c)
        (he (.inr c) (congrArg _ hc)))

/-- **A saddle has as value the weight of degree `-1` of the colour at its band.** -/
theorem colourEntry_saddleEntry (hk : IsCanonicalColour D B k)
    (hk₁ : IsCanonicalColour (D.saddle b) B₁ k₁) (e : ∀ p, k₁ (b.point p) = k p)
    (ee : ∀ p q, (p = b.ends.1 ∨ p = b.ends.2) →
      (q = b.newEnds.1 ∨ q = b.newEnds.2) → k₁ q = k p) :
    colourEntry k k₁ (saddleEntry ℤ hD b hE B B₁) = colourWeight (k b.ends.1) (-1) := by
  classical
  obtain rfl : B₁ = B := Finset.ext fun c => hk.mem_iff_mem (c' := c) hk₁ fun s => by
    have := e (inl (c, s))
    rwa [point_inl] at this
  rw [saddleEntry, if_pos rfl]
  refine (colourEntry_pointSurface k k₁ _ ∅).trans ((congrArg
    (fun S : Cobordism (stateSmoothing hD B₁) (stateSmoothing hE B₁) => colourValue
      (boundaryColour (circleValue hD B₁ k) (circleValue hE B₁ k₁) Fin.elim0) S.components)
    (saddle_spanned_eq_connecting b B₁ _ fun a => by rcases a with a | a | a <;> rfl)).trans ?_)
  have hs := isSaddle_band b (isPlanar_of_ofLinkDiagram hD) (isPlanar_of_ofLinkDiagram hE) B₁
  rw [circlesBefore, circlesAfter, ← ker_closedCircleOf hD B₁, ← ker_closedCircleOf hE B₁] at hs
  refine (cobordismColour_connecting (p := .inr false) (q := .inr true) _ _ hs fun z => ?_).trans
    (congrArg (colourWeight · (-1)) ?_)
  · refine (hk.toIsColoured.circleValue_closedCircleOf _).trans
      (Eq.trans ?_ (hk₁.toIsColoured.circleValue_closedCircleOf _).symm)
    rcases z with v | (_ | _)
    exacts [(e v).symm, (ee _ _ (.inl rfl) (.inl rfl)).symm, (ee _ _ (.inr rfl) (.inr rfl)).symm]
  · exact hk.toIsColoured.circleValue_closedCircleOf _

end Saddle

end MovieStep


section Drawn

variable {X Y : DrawnDiagram}

/-- A saddle that keeps the winding colour has the weight of degree `-1` of the colour at its
band as pairing. -/
theorem MovieStep.colourPairing_saddle {L L' : Link} {C : LinkDiagram} {b : C.SaddleBand}
    {V : C.Drawing L} {V' : (C.saddle b).Drawing L'} {φ : _}
    (hφ : (MovieStep.saddle C b).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ)
    (e : (MovieStep.saddle C b).KeepsColours (windingColour ⟨L, C, V⟩)
      (windingColour ⟨L', C.saddle b, V'⟩)) :
    colourPairing (windingCycle ⟨L, C, V⟩) (windingCycle ⟨L', C.saddle b, V'⟩) φ =
      colourWeight (windingColour ⟨L, C, V⟩ b.ends.1) (-1) :=
  ((IsCanonicalColour.colourPairing_eq _ _ φ).trans (congrArg _ (hφ 0 _ _))).trans
    (MovieStep.colourEntry_saddleEntry b (isCanonicalColour_windingColour ⟨L, C, V⟩)
      (isCanonicalColour_windingColour ⟨L', C.saddle b, V'⟩) (fun p => e p _ (.inl rfl))
      fun p q hp hq => e p q (.inr ⟨hp, hq⟩))

end Drawn

end Canon.LinkHomology

namespace Knot

open Canon Canon.BarNatan Canon.ClarkMorrisonWalker Canon.LinkHomology
open Canon.VirtualTangleDiagram (ofLinkDiagram gaussianClass gaussianClass_comp)
open Canon.LinkCobordism (drawnBracket)

variable
  {κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
  (hκ : ∀ Z : Canon.DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
    (κ Z).IsTwistedAt (ofLinkDiagram Z.diagram).orientedLayer.1 (windingCycle Z).colour)
  {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

variable {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne} {C : Canon.LinkDiagram}
  {b : C.SaddleBand} {L L' : Canon.Link} {V : C.Drawing L} {V' : (C.saddle b).Drawing L'}
  {pre : (X.1.toLinkDiagram X.2).Relabelling C}
  {post : (C.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)} {a a' : ℝ}

include hκ in
/-- **The value of a movie of a relabelling, a saddle and a relabelling**: a multiple of the
composite of their chain maps, such that the multiple times the reordering sign of the oriented
crossings and the weight of degree `-1` of the colour at the band is one. The colours are kept. -/
theorem exists_value_of_saddle_movie (hT : E.toSlab.IsIsotopicRelBoundary T) (ha : 0 < a)
    (hab : a < a') (hb : a' < 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt a' L')
    (hw₁ : (Canon.LinkHomology.MovieStep.relabel pre).IsSweptOut T 0 a F.toDrawing V)
    (hw₂ : (Canon.LinkHomology.MovieStep.saddle C b).IsSweptOut T a a' V V')
    (hw₃ : (Canon.LinkHomology.MovieStep.relabel post).IsSweptOut T a' 1 V' G.toDrawing) :
    ∃ (φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram) (c : GaussianInt),
      E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
        ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram) (c • gaussianClass φ)) ∧
      formalChains GaussianInt φ = relabelChains GaussianInt post ∘ₗ
        saddleChains GaussianInt 0 0 b ∘ₗ relabelChains GaussianInt pre ∧
      c * ((-1) ^ inversionsOn (fun i => post.crossing (pre.crossing i))
          (ofLinkDiagram F.drawnDiagram.diagram).orientedLayer.1 *
        colourWeight (windingColour F.drawnDiagram (pre.inverse.point b.ends.1)) (-1)) = 1 ∧
      (ofLinkDiagram G.drawnDiagram.diagram).orientedLayer.1 =
        (ofLinkDiagram F.drawnDiagram.diagram).orientedLayer.1.image
          (fun i => post.crossing (pre.crossing i)) ∧
      ∀ p q, b.IsEndPlace (pre.point p) → b.IsSidePlace q →
        windingColour G.drawnDiagram (post.point q) = windingColour F.drawnDiagram p ∧
        windingColour F.drawnDiagram p =
          windingColour F.drawnDiagram (pre.inverse.point b.ends.1) := by
  have ha' : a' ≤ 1 := hb.le
  have hs₁ : Set.Icc 0 a ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl (hab.le.trans ha')
  have hs₂ : Set.Icc a a' ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.le ha'
  have hs₃ : Set.Icc a' 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc (ha.le.trans hab.le) le_rfl
  obtain ⟨χ₁, ρ₁, hχ₁, hρ₁, e₁⟩ :=
    Canon.LinkHomology.MovieStep.IsSweptOut.exists_class hκ hw₁ ha hs₁ T.slice_zero hL
  obtain ⟨χ₂, ρ₂, hχ₂, hρ₂, e₂⟩ :=
    Canon.LinkHomology.MovieStep.IsSweptOut.exists_class hκ hw₂ hab hs₂ hL hL'
  obtain ⟨χ₃, ρ₃, hχ₃, hρ₃, e₃⟩ :=
    Canon.LinkHomology.MovieStep.IsSweptOut.exists_class hκ hw₃ hb hs₃ hL' T.slice_one
  have k₁ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₁ ha hs₁
    T.slice_zero hL
  have k₂ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₂ hab hs₂ hL hL'
  have k₃ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₃ hb hs₃ hL'
    T.slice_one
  set kF := windingColour F.drawnDiagram
  set kV := windingColour ⟨L, C, V⟩
  set kV' := windingColour ⟨L', C.saddle b, V'⟩
  set OF := (ofLinkDiagram F.drawnDiagram.diagram).orientedLayer.1
  obtain ⟨hO₁, hv₁⟩ := colourPairing_relabel hρ₁ k₁
  have hO₂ : (ofLinkDiagram (C.saddle b)).orientedLayer.1 =
      ((OF.image pre.crossing : Finset (Fin C.numCrossings)) :
        Finset (Fin (C.saddle b).numCrossings)) := by
    refine Eq.trans (Finset.ext fun i => ?_) hO₁
    exact (isCanonicalColour_windingColour ⟨L, C, V⟩).mem_iff_mem (c' := i)
      (isCanonicalColour_windingColour ⟨L', C.saddle b, V'⟩) fun s => by
        have := k₂ (.inl (i, s)) _ (.inl rfl)
        rwa [point_inl] at this
  have hO₃ : (ofLinkDiagram G.drawnDiagram.diagram).orientedLayer.1 =
      OF.image (fun i => post.crossing (pre.crossing i)) :=
    (colourPairing_relabel hρ₃ k₃).1.trans
      ((congrArg (fun S => Finset.image post.crossing S) hO₂).trans Finset.image_image)
  have hend : kV b.ends.1 = kF (pre.inverse.point b.ends.1) :=
    (congrArg kV (pre.point_point_inverse b.ends.1).symm).trans (k₁ _)
  have hv₂ := MovieStep.colourPairing_saddle hρ₂ k₂
  obtain ⟨-, hv₃⟩ := colourPairing_relabel hρ₃ k₃
  have hsign : (-1 : GaussianInt) ^ inversionsOn pre.crossing OF *
      (-1) ^ inversionsOn post.crossing (ofLinkDiagram (C.saddle b)).orientedLayer.1 =
        (-1) ^ inversionsOn (fun i => post.crossing (pre.crossing i)) OF := by
    rw [hO₂, ← pow_add]
    refine neg_one_pow_congr ?_
    have h := even_inversionsOn_comp pre.crossing.injective
      (g := fun i : Fin C.numCrossings => post.crossing i) post.crossing.injective OF
    rw [Nat.even_add] at h
    exact h
  refine ⟨ρ₁ ≫ ρ₂ ≫ ρ₃, Ring.inverse (colourPairing (windingCycle F.drawnDiagram)
      (windingCycle ⟨L, C, V⟩) ρ₁) * (Ring.inverse (colourPairing (windingCycle ⟨L, C, V⟩)
      (windingCycle ⟨L', C.saddle b, V'⟩) ρ₂) * Ring.inverse (colourPairing
      (windingCycle ⟨L', C.saddle b, V'⟩) (windingCycle G.drawnDiagram) ρ₃)),
    ?_, ?_, ?_, hO₃, fun p q hp hq => ?_⟩
  · have hv := MovieStep.isDisorientedValue_of_movie ⟨C, C.saddle b, pre, .saddle C b, post⟩
      hχ₁ hχ₂ hχ₃ hT V V' ha hab hb hL hL' hw₁ hw₂ hw₃
    rw [Functor.map_comp, Functor.map_comp, e₁, e₂, e₃] at hv
    rw [gaussianClass_comp, gaussianClass_comp]
    refine Eq.subst (motive := fun Φ => E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ) ?_ hv
    refine (((κ _).liftClass_comp (κ _) (κ _) _ _).symm ▸ ?_)
    refine (((κ _).liftClass_comp (κ _) (κ _) _ _).trans (congrArg ((κ _).liftClass (κ _)) ?_))
    rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
      smul_smul, smul_smul, mul_assoc]
  · rw [formalChains_comp, formalChains_comp,
      Canon.LinkHomology.MovieStep.formalChains_relabel pre hρ₁,
      Canon.LinkHomology.MovieStep.formalChains_saddle b hρ₂,
      Canon.LinkHomology.MovieStep.formalChains_relabel post hρ₃]
    rfl
  · rw [hv₁, hv₂, hv₃, show windingColour ⟨L, C, V⟩ b.ends.1 = _ from hend, ← hsign]
    have hu : ∀ n : ℕ, IsUnit ((-1 : GaussianInt) ^ n) := fun n => isUnit_one.neg.pow n
    calc _ = (Ring.inverse ((-1 : GaussianInt) ^ inversionsOn pre.crossing OF) *
              (-1) ^ inversionsOn pre.crossing OF) *
          (Ring.inverse (colourWeight (kF (pre.inverse.point b.ends.1)) (-1)) *
              colourWeight (kF (pre.inverse.point b.ends.1)) (-1)) *
          (Ring.inverse ((-1 : GaussianInt) ^
              inversionsOn post.crossing (ofLinkDiagram (C.saddle b)).orientedLayer.1) *
            (-1) ^ inversionsOn post.crossing (ofLinkDiagram (C.saddle b)).orientedLayer.1) := by
          ring
      _ = 1 := by
          rw [Ring.inverse_mul_cancel _ (hu _), Ring.inverse_mul_cancel _ (hu _),
            Ring.inverse_mul_cancel _ (isUnit_colourWeight _ _), one_mul, one_mul]
  · have hV : ∀ p q, C.SamePlace p q → kV p = kV q := by
      rintro p q (rfl | ⟨z, rfl, rfl⟩)
      exacts [rfl, windingColour_edge ⟨L, C, V⟩ z]
    have hV' : ∀ p q, (C.saddle b).SamePlace p q → kV' p = kV' q := by
      rintro p q (rfl | ⟨z, rfl, rfl⟩)
      exacts [rfl, windingColour_edge ⟨L', C.saddle b, V'⟩ z]
    have h₁₁ : kV' b.newEnds.1 = kV b.ends.1 := k₂ _ _ (.inr ⟨.inl rfl, .inl rfl⟩)
    have h₁₂ : kV' b.newEnds.1 = kV b.ends.2 := k₂ _ _ (.inr ⟨.inr rfl, .inl rfl⟩)
    have h₂₁ : kV' b.newEnds.2 = kV b.ends.1 := k₂ _ _ (.inr ⟨.inl rfl, .inr rfl⟩)
    have hp' : kF p = kV b.ends.1 := (k₁ p).symm.trans (((b.isEndPlace_iff _).1 hp).elim
      (fun h => (hV _ _ h).symm) fun h => (hV _ _ h).symm.trans (h₁₂.symm.trans h₁₁))
    have hq' : kV' q = kV b.ends.1 := ((b.isSidePlace_iff _).1 hq).elim
      (fun h => (hV' _ _ h).symm.trans h₁₁) fun h => (hV' _ _ h).symm.trans h₂₁
    exact ⟨((k₃ q).trans hq').trans hp'.symm, hp'.trans hend⟩

end Knot

end
