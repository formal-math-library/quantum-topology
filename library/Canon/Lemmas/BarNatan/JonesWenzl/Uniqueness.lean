/-
Complexes killed by caps or cups, absorption, and uniqueness of categorified projectors.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.StackAbsorption
import Canon.Lemmas.BarNatan.JonesWenzl.StackAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams

/-!
# Uniqueness of categorified projectors

A complex that becomes contractible when a cup is attached below becomes contractible when any
tangle with an arc between two top points is attached below, since such a tangle is a cup stacked
on another one.  So if `A` is killed by caps, `B` by cups, and both are zero in positive degrees
with the identity tangle once in degree `0` and all other summands turning back, then `B ⊗ A` is
homotopy equivalent to `A` and to `B`.

## Main results

* `BarNatan.isContractibleOn_stackBot_of_topArc`, `BarNatan.isContractibleOn_stackTop_of_bottomArc`.
* `BarNatan.nonempty_homotopyEquiv_of_cap_cup`: the comparison of `A` and `B`.
* `BarNatan.IsCategorifiedProjector.nonempty_homotopyEquiv`: categorified projectors are homotopy
  equivalent; `BarNatan.IsCategorifiedProjector.idempotent`: they are idempotent.
* `BarNatan.IsCategorifiedProjector.turnback_contractible`,
  `BarNatan.IsContractibleUnderTurnbacks.turnback_contractible`: turnbacks make them contractible.
-/

open CategoryTheory Limits HomologicalComplex

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {c : ComplexShape ℤ}

attribute [local instance] additive_mapMat

section Composite

universe v u

variable {A B D : Type u} [Category.{v} A] [Preadditive A] [Category.{v} B] [Preadditive B]
  [Category.{v} D] [Preadditive D]

/-- An additive functor keeps a complex of formal direct sums contractible, also after another
functor that it is composed with up to isomorphism. -/
theorem isContractibleOn_mapMat_of_comp {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ D} [F.Additive]
    [G.Additive] [H.Additive] (η : F ⋙ G ≅ H) {K : HomologicalComplex (Mat_ A) c}
    (h : ((F.mapMat_.mapHomologicalComplex c).obj K).IsContractibleOn Set.univ) :
    ((H.mapMat_.mapHomologicalComplex c).obj K).IsContractibleOn Set.univ := by
  obtain ⟨s, hs⟩ := h
  refine IsContractibleOn.of_homotopyEquiv ?_ (HomotopyEquiv.ofIso (mapSummandsIso η K))
  refine ⟨fun i j => G.mapMat_.map (s i j), fun i hi => ?_⟩
  have h' := congrArg G.mapMat_.map (hs i hi)
  rw [nullHomotopicMap_f_apply, Functor.map_add, Functor.map_comp, Functor.map_comp] at h'
  exact (nullHomotopicMap_f_apply _ i).trans (h'.trans (G.mapMat_.map_id _))

end Composite

section Turnback

variable {n d : ℕ}

/-- A complex killed by every cup below is killed by every tangle below with an arc between two
top points. -/
theorem isContractibleOn_stackBot_of_topArc (hc : StepsByOne c) {a : ℕ}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + d))) c} (hC : boundedAbove C)
    (hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc C (diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h)))
        hC (boundedAbove_diagramComplex R c _)))
    (Y : ShiftedDotted R (a + n))
    (hY : ∃ i j, Y.smoothing.toDiagram.1 (Sum.inr i) = Sum.inr j) :
    (((stackBot d Y).mapMat_.mapHomologicalComplex c).obj C).IsContractibleOn Set.univ := by
  obtain ⟨i, hi, Z, -, -, ⟨e⟩⟩ := exists_iso_stack_cupDiagram Y hY
  obtain ⟨H⟩ := hcup i hi
  obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_bot hc
    (Smoothing.ofDiagram (cupDiagram n i hi)) C hC (boundedAbove_diagramComplex R c _)
  exact isContractibleOn_mapMat_of_comp (stackBotCompIso _ Z ≪≫ stackBotMapIso d e)
    ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv (HomotopyEquiv.ofIso col))

/-- A complex killed by every cap on top is killed by every tangle on top with an arc between two
bottom points. -/
theorem isContractibleOn_stackTop_of_bottomArc (hc : StepsByOne c) {m : ℕ}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (d + n))) c} (hC : boundedAbove C)
    (hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))) C
        (boundedAbove_diagramComplex R c _) hC))
    (X : ShiftedDotted R (n + m))
    (hX : ∃ i j, X.smoothing.toDiagram.1 (Sum.inl i) = Sum.inl j) :
    (((stackTop d X).mapMat_.mapHomologicalComplex c).obj C).IsContractibleOn Set.univ := by
  obtain ⟨i, hi, Z, -, -, ⟨e⟩⟩ := exists_iso_stack_capDiagram X hX
  obtain ⟨H⟩ := hcap i hi
  obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top hc
    (Smoothing.ofDiagram (capDiagram n i hi)) C (boundedAbove_diagramComplex R c _) hC
  exact isContractibleOn_mapMat_of_comp (stackTopCompIso Z _ ≪≫ stackTopMapIso d e)
    ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv (HomotopyEquiv.ofIso col))

/-- An unshifted identity tangle is the identity smoothing. -/
theorem nonempty_iso_id {X : ShiftedDotted R (n + n)} (h : IsIdentityTangle X)
    (hs : X.shift = 0) :
    Nonempty (X ≅ ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) 0) :=
  ⟨ShiftedDotted.isoOfDiagram _ _ (h.1.trans (Smoothing.toDiagram_ofDiagram _).symm)
    (h.2.trans (Smoothing.loopCount_ofDiagram _).symm) hs⟩

end Turnback

section Comparison

variable {n d : ℕ}

/-- **Absorption below.**  If `X` is killed by cups and `A` is zero in positive degrees with the
unshifted identity once in degree `0`, all other summands turning back, then `X ⊗ A ≃ X`. -/
theorem nonempty_homotopyEquiv_stack_of_cup (hc : StepsByOne c)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (n + d))) c} (hX : boundedAbove X)
    (hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc X (diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h)))
        hX (boundedAbove_diagramComplex R c _)))
    {A : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} (hA : boundedAbove A)
    (hpos : ∀ p, 0 < p → IsZero (A.X p))
    (hid : ∃ z : (A.X 0).ι, ((A.X 0).X z).shift = 0 ∧ IsIdentityTangle ((A.X 0).X z) ∧
      ∀ y : Σ p, (A.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((A.X y.1).X y.2).smoothing.toDiagram) :
    Nonempty (HomotopyEquiv (stackComplex hc X A hX hA) X) := by
  obtain ⟨z, hs, hz, hy⟩ := hid
  obtain ⟨e⟩ := nonempty_iso_id hz hs
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex_bot hc hX hA hpos z fun y hne =>
    isContractibleOn_stackBot_of_topArc hc hX hcup _ (hy y hne).both.2
  exact ⟨E.trans (HomotopyEquiv.ofIso
    (mapSummandsIso (stackBotMapIso d e ≪≫ stackBotIdIso) X ≪≫ mapSummandsIdIso X))⟩

/-- **Absorption above.**  If `Y` is killed by caps and `A` is zero in positive degrees with the
unshifted identity once in degree `0`, all other summands turning back, then `A ⊗ Y ≃ Y`. -/
theorem nonempty_homotopyEquiv_stack_of_cap (hc : StepsByOne c)
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (d + n))) c} (hY : boundedAbove Y)
    (hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))) Y
        (boundedAbove_diagramComplex R c _) hY))
    {A : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} (hA : boundedAbove A)
    (hpos : ∀ p, 0 < p → IsZero (A.X p))
    (hid : ∃ z : (A.X 0).ι, ((A.X 0).X z).shift = 0 ∧ IsIdentityTangle ((A.X 0).X z) ∧
      ∀ y : Σ p, (A.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((A.X y.1).X y.2).smoothing.toDiagram) :
    Nonempty (HomotopyEquiv (stackComplex hc A Y hA hY) Y) := by
  obtain ⟨z, hs, hz, hy⟩ := hid
  obtain ⟨e⟩ := nonempty_iso_id hz hs
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex_top hc hA hY hpos z fun y hne =>
    isContractibleOn_stackTop_of_bottomArc hc hY hcap _ (hy y hne).both.1
  exact ⟨E.trans (HomotopyEquiv.ofIso
    (mapSummandsIso (stackTopMapIso d e ≪≫ stackTopIdIso) Y ≪≫ mapSummandsIdIso Y))⟩

/-- **Comparison.**  If `A` is killed by caps and `B` by cups, both zero in positive degrees with
the unshifted identity once in degree `0` and all other summands turning back, then `A` and `B`
are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_cap_cup (hc : StepsByOne c)
    {A B : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hA : ∀ p, 0 < p → IsZero (A.X p)) (hB : ∀ p, 0 < p → IsZero (B.X p))
    (hidA : ∃ z : (A.X 0).ι, ((A.X 0).X z).shift = 0 ∧ IsIdentityTangle ((A.X 0).X z) ∧
      ∀ y : Σ p, (A.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((A.X y.1).X y.2).smoothing.toDiagram)
    (hidB : ∃ z : (B.X 0).ι, ((B.X 0).X z).shift = 0 ∧ IsIdentityTangle ((B.X 0).X z) ∧
      ∀ y : Σ p, (B.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((B.X y.1).X y.2).smoothing.toDiagram)
    (hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))) A
        (boundedAbove_diagramComplex R c _) ⟨0, hA⟩))
    (hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc B (diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h)))
        ⟨0, hB⟩ (boundedAbove_diagramComplex R c _))) :
    Nonempty (HomotopyEquiv A B) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_stack_of_cap hc ⟨0, hA⟩ hcap ⟨0, hB⟩ hB hidB
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_stack_of_cup hc ⟨0, hB⟩ hcup ⟨0, hA⟩ hA hidA
  exact ⟨e.symm.trans e'⟩

namespace IsCategorifiedProjector

variable {hc : StepsByOne c} {C C' : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}

/-- The identity summand of a categorified projector, in degree `0`. -/
theorem exists_identity_zero (hC : IsCategorifiedProjector hc C) :
    ∃ z : (C.X 0).ι, ((C.X 0).X z).shift = 0 ∧ IsIdentityTangle ((C.X 0).X z) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((C.X y.1).X y.2).smoothing.toDiagram := by
  obtain ⟨⟨p, z⟩, hp, h⟩ := hC.exists_identity
  subst hp
  exact ⟨z, h⟩

/-- **Categorified projectors are unique up to homotopy equivalence.** -/
theorem nonempty_homotopyEquiv (hC : IsCategorifiedProjector hc C)
    (hC' : IsCategorifiedProjector hc C') : Nonempty (HomotopyEquiv C C') :=
  nonempty_homotopyEquiv_of_cap_cup hc hC.isZero_of_pos hC'.isZero_of_pos hC.exists_identity_zero
    hC'.exists_identity_zero hC.cap_contractible hC'.cup_contractible

/-- **A categorified projector is idempotent.** -/
theorem idempotent (hC : IsCategorifiedProjector hc C) :
    Nonempty (HomotopyEquiv (stackComplex hc C C hC.boundedAbove hC.boundedAbove) C) :=
  nonempty_homotopyEquiv_stack_of_cup hc hC.boundedAbove hC.cup_contractible hC.boundedAbove
    hC.isZero_of_pos hC.exists_identity_zero

/-- A categorified projector is contractible under turnbacks. -/
theorem isContractibleUnderTurnbacks (hC : IsCategorifiedProjector hc C) :
    IsContractibleUnderTurnbacks hc C hC.boundedAbove :=
  ⟨hC.cap_contractible, hC.cup_contractible⟩

end IsCategorifiedProjector

namespace IsContractibleUnderTurnbacks

variable {hc : StepsByOne c} {C C' : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}

/-- **Universal projectors are unique up to homotopy equivalence**: two complexes zero in positive
degrees with the unshifted identity once, in degree `0`, all other summands turning back, and
contractible under turnbacks, are homotopy equivalent. -/
theorem nonempty_homotopyEquiv (hpos : ∀ p, 0 < p → IsZero (C.X p))
    (hpos' : ∀ p, 0 < p → IsZero (C'.X p))
    (hC : IsContractibleUnderTurnbacks hc C ⟨0, hpos⟩)
    (hC' : IsContractibleUnderTurnbacks hc C' ⟨0, hpos'⟩)
    (hid : ∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2))
    (hid' : ∃ x : Σ p, (C'.X p).ι, x.1 = 0 ∧ ((C'.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C'.X x.1).X x.2) ∧
      ∀ y : Σ p, (C'.X p).ι, y ≠ x → IsTurnbackTangle ((C'.X y.1).X y.2)) :
    Nonempty (HomotopyEquiv C C') := by
  obtain ⟨⟨p, z⟩, hp, h⟩ := hid
  subst hp
  obtain ⟨⟨p, z'⟩, hp, h'⟩ := hid'
  subst hp
  exact nonempty_homotopyEquiv_of_cap_cup hc hpos hpos' ⟨z, h⟩ ⟨z', h'⟩ hC.1 hC'.2

/-- A turnback above or below makes a complex contractible under turnbacks contractible. -/
theorem turnback_contractible {hb : boundedAbove C}
    (hC : IsContractibleUnderTurnbacks hc C hb) (i : ℕ) (h : i + 1 < n) :
    IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
        (boundedAbove_turnbackComplex c i h) hb) ∧
      IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) hb
        (boundedAbove_turnbackComplex c i h)) := by
  have harc : ∃ a b, (Smoothing.ofDiagram (Diagram.cupCap i h)).toDiagram.1 (Sum.inl a) =
      Sum.inl b :=
    ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, by
      rw [Smoothing.toDiagram_ofDiagram]
      simp [Diagram.cupCap, TemperleyLiebB.cupCapPartner]⟩
  have hboth := HasTurnback.both (n := n) (Or.inl harc)
  obtain ⟨e⟩ := nonempty_stackComplex_diagramComplex_top hc
    (Smoothing.ofDiagram (Diagram.cupCap i h)) C (boundedAbove_turnbackComplex c i h) hb
  obtain ⟨e'⟩ := nonempty_stackComplex_diagramComplex_bot hc
    (Smoothing.ofDiagram (Diagram.cupCap i h)) C hb (boundedAbove_turnbackComplex c i h)
  exact ⟨((isContractibleOn_stackTop_of_bottomArc hc hb hC.1
      (ShiftedDotted.of R _ 0) hboth.1).of_homotopyEquiv
        (HomotopyEquiv.ofIso e.symm)).nonempty_homotopy,
    ((isContractibleOn_stackBot_of_topArc hc hb hC.2
      (ShiftedDotted.of R _ 0) hboth.2).of_homotopyEquiv
        (HomotopyEquiv.ofIso e'.symm)).nonempty_homotopy⟩

end IsContractibleUnderTurnbacks

/-- A turnback above or below makes a categorified projector contractible. -/
theorem IsCategorifiedProjector.turnback_contractible {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) (i : ℕ) (h : i + 1 < n) :
    IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
        (boundedAbove_turnbackComplex c i h) hC.boundedAbove) ∧
      IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) hC.boundedAbove
        (boundedAbove_turnbackComplex c i h)) :=
  hC.isContractibleUnderTurnbacks.turnback_contractible i h

end Comparison

end BarNatan
