/-
Categorified projectors against Cooper and Krushkal's axioms.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.IdentitySummands
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness

/-!
# Cooper and Krushkal's axioms of a universal projector

Cooper and Krushkal ask that `P₀` be isomorphic to the identity tangle, that the identity tangle be
a direct summand of no other `P_k`, and that the turnbacks `e_i` kill `P` on both sides.  Over a
nonzero ring this is what `BarNatan.IsCategorifiedProjector` says of the summands themselves and of
caps and cups.

## Main results

* `BarNatan.isContractibleUnderTurnbacks_iff`: caps and cups against the turnbacks `e_i`.
* `BarNatan.isCategorifiedProjector_iff_cooperKrushkal`: the axioms of the source.
-/

open CategoryTheory Limits

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {n : ℕ} {c : ComplexShape ℤ}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- A natural retract of a functor that makes a complex contractible does so too. -/
theorem isContractibleOn_of_natural_retract {A : Type 1} [Category.{0} A] [Preadditive A]
    {B : Type 1} [Category.{0} B] [Preadditive B] {F G : A ⥤ B} [F.Additive] [G.Additive]
    (η : F ⟶ G) (r : G ⟶ F) (hηr : ∀ X, η.app X ≫ r.app X = 𝟙 _)
    {K : HomologicalComplex (Mat_ A) c}
    (h : ((G.mapMat_.mapHomologicalComplex c).obj K).IsContractibleOn Set.univ) :
    ((F.mapMat_.mapHomologicalComplex c).obj K).IsContractibleOn Set.univ := by
  obtain ⟨s, hs⟩ := h
  let t : ∀ (i j : ℤ) (x : (K.X i).ι) (y : (K.X j).ι),
      G.obj ((K.X i).X x) ⟶ G.obj ((K.X j).X y) := fun i j x y => s i j x y
  refine ⟨fun i j x y => η.app ((K.X i).X x) ≫ t i j x y ≫ r.app ((K.X j).X y), fun i hi => ?_⟩
  refine (HomologicalComplex.nullHomotopicMap_f_apply _ i).trans ?_
  have h' := (HomologicalComplex.nullHomotopicMap_f_apply s i).symm.trans (hs i hi)
  funext x y
  have e : η.app ((K.X i).X x) ≫
      ((∑ z : (K.X (c.next i)).ι, G.map (K.d i (c.next i) x z) ≫ t (c.next i) i z y) +
        ∑ z : (K.X (c.prev i)).ι, t i (c.prev i) x z ≫ G.map (K.d (c.prev i) i z y)) ≫
        r.app ((K.X i).X y) =
      η.app ((K.X i).X x) ≫
        ((𝟙 (((G.mapMat_.mapHomologicalComplex c).obj K).X i) :
          Mat_.Hom _ _) x y) ≫ r.app ((K.X i).X y) :=
    congrArg (fun φ : G.obj ((K.X i).X x) ⟶ G.obj ((K.X i).X y) =>
      η.app ((K.X i).X x) ≫ φ ≫ r.app ((K.X i).X y)) (congrFun (congrFun h' x) y)
  change (∑ z : (K.X (c.next i)).ι, F.map (K.d i (c.next i) x z) ≫
      η.app ((K.X (c.next i)).X z) ≫ t (c.next i) i z y ≫ r.app ((K.X i).X y)) +
    ∑ z : (K.X (c.prev i)).ι, (η.app ((K.X i).X x) ≫ t i (c.prev i) x z ≫
      r.app ((K.X (c.prev i)).X z)) ≫ F.map (K.d (c.prev i) i z y) =
      (𝟙 (((F.mapMat_.mapHomologicalComplex c).obj K).X i) : Mat_.Hom _ _) x y
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, ← NatTrans.naturality, ← NatTrans.naturality_assoc]
    at e ⊢
  refine e.trans ?_
  rcases eq_or_ne x y with rfl | hxy
  · refine Eq.trans ?_ (Mat_.id_apply_self (((F.mapMat_.mapHomologicalComplex c).obj K).X i) x).symm
    refine (congrArg (fun φ : G.obj ((K.X i).X x) ⟶ G.obj ((K.X i).X x) =>
      η.app ((K.X i).X x) ≫ φ ≫ r.app ((K.X i).X x))
      (Mat_.id_apply_self (((G.mapMat_.mapHomologicalComplex c).obj K).X i) x)).trans ?_
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (hηr _)
  · refine Eq.trans ?_
      (Mat_.id_apply_of_ne (((F.mapMat_.mapHomologicalComplex c).obj K).X i) x y hxy).symm
    refine (congrArg (fun φ : G.obj ((K.X i).X x) ⟶ G.obj ((K.X i).X y) =>
      η.app ((K.X i).X x) ≫ φ ≫ r.app ((K.X i).X y))
      (Mat_.id_apply_of_ne (((G.mapMat_.mapHomologicalComplex c).obj K).X i) x y hxy)).trans ?_
    exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero

/-- A complex is contractible under turnbacks exactly when every turnback `e_i` kills it, above and
below. -/
theorem isContractibleUnderTurnbacks_iff {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} {hb : boundedAbove C} :
    IsContractibleUnderTurnbacks hc C hb ↔ ∀ (i : ℕ) (h : i + 1 < n),
      IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
          (boundedAbove_turnbackComplex c i h) hb) ∧
        IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) hb
          (boundedAbove_turnbackComplex c i h)) := by
  refine ⟨fun hk i h => hk.turnback_contractible i h, fun hk => ⟨fun i h => ?_, fun i h => ?_⟩⟩
  · obtain ⟨H⟩ := (hk i h).1
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top hc
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) C
      (boundedAbove_turnbackComplex c i h) hb
    obtain ⟨col'⟩ := nonempty_stackComplex_diagramComplex_top hc
      (Smoothing.ofDiagram (capDiagram n i h)) C (boundedAbove_diagramComplex R c _) hb
    obtain ⟨ρ, hρ⟩ := exists_cap_turnUp (R := R) h
    obtain ⟨r, hr⟩ := exists_natural_retraction_top (capObj R i h 0) (turnUp R h) ρ hρ
    have hX := stackObj_of_diagrams (capObj_diagram (R := R) h 0)
      (crossingObj_diagram (R := R) h false true (0 + 1)) ⟨rfl, rfl⟩
    have hY := stackObj_of_diagrams (capObj_diagram (R := R) h 1)
      (Y := ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) 0)
      ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩ ⟨rfl, rfl⟩
    let e := ShiftedDotted.isoOfDiagram
      (stackObj (capObj R i h 1)
        (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) 0))
      (stackObj (capObj R i h 0) (crossingObj R i h false true (0 + 1)))
      (hY.1.trans hX.1.symm) (hY.2.trans hX.2.symm)
      (by simp [shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of])
    have hA := isContractibleOn_mapMat_of_comp
      (stackTopCompIso (capObj R i h 1) _ ≪≫ stackTopMapIso n e ≪≫
        (stackTopCompIso (capObj R i h 0) (crossingObj R i h false true (0 + 1))).symm)
      ((HomologicalComplex.IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
        (HomotopyEquiv.ofIso col))
    exact ((isContractibleOn_of_natural_retract
      (Functor.whiskerRight (turnUpTop h) (stackTop n (capObj R i h 0))) r hr hA).of_homotopyEquiv
        (HomotopyEquiv.ofIso col'.symm)).nonempty_homotopy
  · obtain ⟨H⟩ := (hk i h).2
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_bot hc
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) C hb
      (boundedAbove_turnbackComplex c i h)
    obtain ⟨col'⟩ := nonempty_stackComplex_diagramComplex_bot hc
      (Smoothing.ofDiagram (cupDiagram n i h)) C hb (boundedAbove_diagramComplex R c _)
    obtain ⟨ρ, hρ⟩ := exists_cup_turnUp (R := R) h
    obtain ⟨r, hr⟩ := exists_natural_retraction_bot (cupObj R i h 0) (turnUp R h) ρ hρ
    have hX := stackObj_of_diagrams (crossingObj_diagram (R := R) h false true (0 + 1))
      (cupObj_diagram (R := R) h 0) ⟨rfl, rfl⟩
    have hY := stackObj_of_diagrams (cupObj_diagram (R := R) h 1)
      (X := ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) 0)
      (hX := ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩) (h := ⟨rfl, rfl⟩)
    let e := ShiftedDotted.isoOfDiagram
      (stackObj (ShiftedDotted.of R
          (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) 0) (cupObj R i h 1))
      (stackObj (crossingObj R i h false true (0 + 1)) (cupObj R i h 0))
      (hY.1.trans hX.1.symm) (hY.2.trans hX.2.symm)
      (by simp [shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of])
    have hA := isContractibleOn_mapMat_of_comp
      (stackBotCompIso _ (cupObj R i h 1) ≪≫ stackBotMapIso n e ≪≫
        (stackBotCompIso (crossingObj R i h false true (0 + 1)) (cupObj R i h 0)).symm)
      ((HomologicalComplex.IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
        (HomotopyEquiv.ofIso col))
    exact ((isContractibleOn_of_natural_retract
      (Functor.whiskerRight (turnUpBot h) (stackBot n (cupObj R i h 0))) r hr hA).of_homotopyEquiv
        (HomotopyEquiv.ofIso col'.symm)).nonempty_homotopy

/-- **Cooper and Krushkal's axioms of a universal projector.**  A complex `C` without terms in
positive degrees is a categorified projector exactly when its term in degree `0` is isomorphic to
the identity tangle, no other term has the identity tangle as a direct summand, the shifts have the
sign that goes with the differentials, and `C ⊗ e_i` and `e_i ⊗ C` are contractible for every
turnback `e_i`.  The differentials have degree `0` by construction.  The identity tangle counts as a
summand whatever its shift: it is to appear in degree `0` only. -/
theorem isCategorifiedProjector_iff_cooperKrushkal [Nontrivial R] {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} (hC : ∀ p, 0 < p → IsZero (C.X p)) :
    IsCategorifiedProjector hc C ↔
      Nonempty (C.X 0 ≅ (Mat_.embedding _).obj (.of R (.ofDiagram (.id n)) 0)) ∧
      (∀ p ≠ 0, ∀ s D,
        IsEmpty (C.X p ≅ (Mat_.embedding _).obj (.of R (.ofDiagram (.id n)) s) ⊞ D)) ∧
      (∀ x : Σ p, (C.X p).ι, (c.Rel 0 (-1) → 0 ≤ ((C.X x.1).X x.2).shift) ∧
        (c.Rel (-1) 0 → ((C.X x.1).X x.2).shift ≤ 0)) ∧
      ∀ (i : ℕ) (h : i + 1 < n),
        IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
          (boundedAbove_turnbackComplex c i h) ⟨0, hC⟩) ∧
        IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) ⟨0, hC⟩
          (boundedAbove_turnbackComplex c i h)) := by
  have : IsEmpty (Smoothing.ofDiagram (Diagram.id n)).Loop := inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨fun h => ?_, fun ⟨h0, h1, h2, h3⟩ => ?_⟩
  · obtain ⟨⟨p, z⟩, hp, hs, hz, hy⟩ := h.exists_identity
    obtain rfl : p = 0 := hp
    refine ⟨(ShiftedDotted.nonempty_iso_embedding_iff R).2 ⟨z,
      fun y => h.subsingleton_zero.elim y z, pair_eq_id_iff.2 hz.1,
      Fintype.card_eq_zero_iff.1 hz.2, hs⟩, fun p hp s D => ⟨fun e => ?_⟩,
      fun x => ⟨fun h' => h.shift_nonneg h' x, fun h' => h.shift_nonpos h' x⟩,
      h.turnback_contractible⟩
    obtain ⟨x, hx⟩ := (ShiftedDotted.exists_iso_biprod_iff R).1 ⟨s, D, ⟨e⟩⟩
    exact (hy ⟨p, x⟩ fun e => hp (congrArg Sigma.fst e)).ne_id (pair_eq_id_iff.1 hx)
  · have hk : IsContractibleUnderTurnbacks hc C ⟨0, hC⟩ := isContractibleUnderTurnbacks_iff.2 h3
    obtain ⟨x, hx, hp, hl, hs⟩ := (ShiftedDotted.nonempty_iso_embedding_iff R).1 h0
    refine ⟨hC, ⟨fun i j => (hx i).trans (hx j).symm⟩, ⟨⟨0, x⟩, rfl, hs, ⟨pair_eq_id_iff.1 hp,
      Fintype.card_eq_zero_iff.2 hl⟩, ?_⟩, fun h y => (h2 y).1 h, fun h y => (h2 y).2 h, hk.1, hk.2⟩
    rintro ⟨p, y⟩ hne
    obtain rfl | hp := eq_or_ne p 0
    · exact absurd (congrArg (Sigma.mk (0 : ℤ)) (hx y)) hne
    · by_contra ht
      have hd : ((C.X p).X y).smoothing.toDiagram = Diagram.id n := by
        by_contra hd
        obtain ⟨i, hi, h'⟩ := Diagram.exists_inr_succ_of_ne_id hd
        exact ht (Or.inr ⟨_, _, h'⟩)
      obtain ⟨s, D, ⟨e⟩⟩ := (ShiftedDotted.exists_iso_biprod_iff R).2 ⟨y, pair_eq_id_iff.2 hd⟩
      exact (h1 p hp s D).false e

end BarNatan
