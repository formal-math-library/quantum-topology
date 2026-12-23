/-
Crossings on disjoint pairs of strands exchange, and a crossing passes a cap on other strands.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.StackExchange
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands
import Canon.Lemmas.TemperleyLieb.CapAt

/-!
# Far commutation

A complex placed in a crossing stacked on a complex placed in a tangle whose two strands below it
run straight is isomorphic to the product in the other order.  Hence crossings on disjoint pairs of
strands exchange, and a crossing passes a cap on other strands.

## Main results

* `BarNatan.nonempty_stackComplex_slide`: the general exchange.
* `BarNatan.nonempty_stackComplex_far`: exchange of far crossings of any kinds.
* `BarNatan.nonempty_stackComplex_farCap`: a crossing past a cap.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ}

section Slide

variable {n m k l : ℕ}

/-- A complex bounded above is carried to one by an additive functor. -/
theorem boundedAbove_mapMat (G : ShiftedDotted R k ⥤ ShiftedDotted R l) [G.Additive]
    {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh} (hK : boundedAbove K) :
    boundedAbove ((G.mapMat_.mapHomologicalComplex sh).obj K) :=
  hK.imp fun _ h i hi => G.mapMat_.map_isZero (h i hi)

variable {P : ArcDiagram (Fin 1) (fun _ => l) (n + m)} {j j' : ℕ}

/-- **A crossing slides along straight strands**, on complexes: a complex in a crossing above the
straight strands of `P` gives the same product as the one in the crossing below them. -/
theorem nonempty_stackComplex_slide (hc : StepsByOne sh) (hS : IsStraightAt P j j')
    (hP : P.IsDrawable) (K : HomologicalComplex (Mat_ (ShiftedDotted R 4)) sh) (hK : boundedAbove K)
    (L : HomologicalComplex (Mat_ (ShiftedDotted R l)) sh) (hL : boundedAbove L) :
    Nonempty (stackComplex hc
      (((oneHoleOp (crossingArcs j' hS.lt_top)
        (isDrawable_crossingArcs j' hS.lt_top)).mapMat_.mapHomologicalComplex sh).obj K)
      (((oneHoleOp P hP).mapMat_.mapHomologicalComplex sh).obj L)
      (boundedAbove_mapMat _ hK) (boundedAbove_mapMat _ hL) ≅
      stackComplex hc (((oneHoleOp P hP).mapMat_.mapHomologicalComplex sh).obj L)
        (((oneHoleOp (crossingArcs j hS.lt_bottom)
          (isDrawable_crossingArcs j hS.lt_bottom)).mapMat_.mapHomologicalComplex sh).obj K)
        (boundedAbove_mapMat _ hL) (boundedAbove_mapMat _ hK)) := by
  refine nonempty_stackComplex_exchange hc _ _ _ _ (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
    (fun p x q y => slideExchange hS hP ((K.X p).X x) ((L.X q).X y)) (fun p p' x x' q y => ?_)
    (fun p x q q' y y' => ?_)
  · have h := slideExchange_naturality hS hP (K.d p p' x x') (𝟙 ((L.X q).X y))
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  · have h := slideExchange_naturality hS hP (𝟙 ((K.X p).X x)) (L.d q q' y y')
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
    exact h

end Slide

variable {n : ℕ}

/-- The complex of a crossing is that of its hole, placed into it. -/
theorem nonempty_mapped_holeEdge_iso (hc : StepsByOne sh) (i : ℕ) (h : i + 1 < n) (o : Bool)
    (s : ℤ) {p q : ℤ} (hpq : sh.Rel p q) :
    Nonempty (((oneHoleOp (crossingArcs i h)
        (isDrawable_crossingArcs i h)).mapMat_.mapHomologicalComplex sh).obj
      (twoTermOf (holeEdge R o s 0) hpq) ≅ signedCrossing R i h o s hpq) :=
  ⟨mapTwoTermIso (oneHoleOp (crossingArcs i h) (isDrawable_crossingArcs i h)) (holeEdge R o s 0)
    hpq (hc.ne_of_rel hpq)⟩

/-- A crossing elsewhere leaves two neighbouring strands straight. -/
theorem isStraightAt_crossingArcs {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : i + 1 < j ∨ j + 1 < i) : IsStraightAt (crossingArcs i hi) j j where
  lt_bottom := hj
  lt_top := hj
  left := (crossingArcs_pair_straight i hi ⟨j, by omega⟩ (show j ≠ i by omega)
    (show j ≠ i + 1 by omega)).1
  right := (crossingArcs_pair_straight i hi ⟨j + 1, hj⟩ (show j + 1 ≠ i by omega)
    (show j + 1 ≠ i + 1 by omega)).1

/-- **Far crossings exchange.** -/
theorem nonempty_stackComplex_far (hc : StepsByOne sh) {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : j + 1 < i ∨ i + 1 < j) (o o' : Bool) (s s' : ℤ) {p q p' q' : ℤ} (hpq : sh.Rel p q)
    (hpq' : sh.Rel p' q') (hX : boundedAbove (signedCrossing R j hj o s hpq))
    (hY : boundedAbove (signedCrossing R i hi o' s' hpq')) :
    Nonempty (stackComplex hc (signedCrossing R j hj o s hpq) (signedCrossing R i hi o' s' hpq')
        hX hY ≅
      stackComplex hc (signedCrossing R i hi o' s' hpq') (signedCrossing R j hj o s hpq)
        hY hX) := by
  obtain ⟨e⟩ := nonempty_stackComplex_slide hc (isStraightAt_crossingArcs hi hj h.symm)
    (isDrawable_crossingArcs i hi) (twoTermOf (holeEdge R o s 0) hpq) (boundedAbove_twoTermOf _ hpq)
    (twoTermOf (holeEdge R o' s' 0) hpq') (boundedAbove_twoTermOf _ hpq')
  obtain ⟨ej⟩ := nonempty_mapped_holeEdge_iso (R := R) hc j hj o s hpq
  obtain ⟨ei⟩ := nonempty_mapped_holeEdge_iso (R := R) hc i hi o' s' hpq'
  exact ⟨(stackComplexMapIso hc _ _ hX hY ej ei).symm ≪≫ e ≪≫
    stackComplexMapIso hc _ _ hY hX ei ej⟩

/-- The value of the cap at a place below a straight strand. -/
theorem capDiagram_apply_inl {i u : ℕ} (hi : i + 1 < n) (hu : u < n) (v : Fin (n - 2))
    (h : (u < i ∧ (v : ℕ) = u) ∨ (i + 1 < u ∧ (v : ℕ) + 2 = u)) :
    (capDiagram n i hi).1 (Sum.inl ⟨u, hu⟩) = Sum.inr v := by
  match n, hi with
  | 0, hi => exact absurd hi (Nat.not_lt_zero _)
  | 1, hi => omega
  | k + 2, hi =>
    refine (congrFun (congrArg Subtype.val (show capDiagram (k + 2) i hi =
      Diagram.capAt i (by omega) from rfl)) _).trans ?_
    change TemperleyLiebB.capAtPartner (n := k) i (by omega) (Sum.inl ⟨u, hu⟩) = Sum.inr v
    simp only [TemperleyLiebB.capAtPartner]
    rw [dif_neg (show u ≠ i by omega), dif_neg (show u ≠ i + 1 by omega)]
    rcases h with ⟨h, e⟩ | ⟨h, e⟩
    · rw [dif_pos h]
      exact congrArg Sum.inr (Fin.ext e.symm)
    · rw [dif_neg (show ¬ u < i by omega)]
      exact congrArg Sum.inr (Fin.ext (show u - 2 = (v : ℕ) by omega))

/-- A cap elsewhere leaves two neighbouring strands straight. -/
theorem isStraightAt_capDiagram {i j j' : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : (j + 1 < i ∧ j' = j) ∨ (i + 1 < j ∧ j' + 2 = j)) :
    IsStraightAt (Smoothing.ofDiagram (capDiagram n i hi)).aroundHole j j' where
  lt_bottom := hj
  lt_top := by omega
  left := by
    refine congrArg Sum.inl (congrArg (boundaryEquiv n (n - 2)) ?_)
    rw [Equiv.symm_apply_apply]
    refine capDiagram_apply_inl hi _ _ ?_
    simp only
    omega
  right := by
    refine congrArg Sum.inl (congrArg (boundaryEquiv n (n - 2)) ?_)
    rw [Equiv.symm_apply_apply]
    refine capDiagram_apply_inl hi _ _ ?_
    simp only
    omega

/-- An additive functor carries a complex of one summand to the complex of the image. -/
def mapOneSummandIso {k l : ℕ} (G : ShiftedDotted R k ⥤ ShiftedDotted R l) [G.Additive] (r : ℤ)
    (X : ShiftedDotted R k) :
    (G.mapMat_.mapHomologicalComplex sh).obj (oneSummand sh r X) ≅ oneSummand sh r (G.obj X) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
    comp_zero.trans (((congrArg (· ≫ _) (G.mapMat_.map_zero _ _)).trans zero_comp).symm)

/-- The empty tangle placed into the hole of a pairing is that pairing. -/
def intoHoleEmptyIso {k : ℕ} (D : Smoothing k) [IsEmpty D.Loop] (t : ℤ) :
    (oneHoleOp D.aroundHole D.aroundHole_isDrawable).obj
      (ShiftedDotted.of R (Smoothing.circles 0) t) ≅ ShiftedDotted.of R D t :=
  ShiftedDotted.isoOfIso R
    (D.aroundHoleIso (Smoothing.circles 0) (fun _ => rfl) (Equiv.equivOfIsEmpty (Fin 0) D.Loop))
    (Fin.sum_univ_one fun _ => t)

/-- **A crossing passes a cap on other strands.** -/
theorem nonempty_stackComplex_farCap (hc : StepsByOne sh) {i j j' : ℕ} (hi : i + 1 < n)
    (hj : j + 1 < n) (hj' : j' + 1 < n - 2)
    (h : (j + 1 < i ∧ j' = j) ∨ (i + 1 < j ∧ j' + 2 = j)) (o : Bool) (s : ℤ) {p q : ℤ}
    (hpq : sh.Rel p q) (r t : ℤ) (hX : boundedAbove (signedCrossing R j hj o s hpq))
    (hX' : boundedAbove (signedCrossing R j' hj' o s hpq)) :
    Nonempty (stackComplex hc (oneSummand sh r (capObj R i hi t)) (signedCrossing R j hj o s hpq)
        (boundedAbove_oneSummand r _) hX ≅
      stackComplex hc (signedCrossing R j' hj' o s hpq) (oneSummand sh r (capObj R i hi t))
        hX' (boundedAbove_oneSummand r _)) := by
  let O := Smoothing.ofDiagram (capDiagram n i hi)
  have : IsEmpty O.Loop := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨e⟩ := nonempty_stackComplex_slide hc (isStraightAt_capDiagram hi hj h)
    O.aroundHole_isDrawable (twoTermOf (holeEdge R o s 0) hpq) (boundedAbove_twoTermOf _ hpq)
    (oneSummand sh r (ShiftedDotted.of R (Smoothing.circles 0) t)) (boundedAbove_oneSummand r _)
  obtain ⟨ej⟩ := nonempty_mapped_holeEdge_iso (R := R) hc j hj o s hpq
  obtain ⟨ej'⟩ := nonempty_mapped_holeEdge_iso (R := R) hc j' hj' o s hpq
  let eC := mapOneSummandIso (sh := sh) (oneHoleOp O.aroundHole O.aroundHole_isDrawable) r
      (ShiftedDotted.of R (Smoothing.circles 0) t) ≪≫
    oneSummandMapIso r (intoHoleEmptyIso (R := R) O t)
  exact ⟨(stackComplexMapIso hc _ _ (boundedAbove_oneSummand r _) hX eC ej).symm ≪≫ e.symm ≪≫
    stackComplexMapIso hc _ _ hX' (boundedAbove_oneSummand r _) ej' eC⟩

end BarNatan

end
