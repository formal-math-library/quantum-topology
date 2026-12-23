/-
The colouring of tangle diagrams does not extend to complexes of flat diagrams.
-/
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandTrace
import Canon.Lemmas.BarNatan.SkeinTrace
import Canon.Lemmas.Homology.CochainReading

/-!
# Coloured complexes and complexes of flat diagrams

The coloured complex of an oriented tangle diagram is defined for diagrams.  No additive functor
from flat diagrams and their cobordisms to complexes up to homotopy extends it, since a circle is
the sum of two shifts of the empty diagram: the coloured complex of the empty diagram lives in one
degree, and that of the circle has homology in infinitely many.

## Main results

* `BarNatan.OrientedTangleDiagram.not_exists_additive_colouredTangleComplex`: there is no such
  functor.
-/

noncomputable section

namespace BarNatan

open CategoryTheory TwoStrand ArcDiagram Diagram Diagram.PD Limits

namespace FlatColouring

variable {s : List Bool}

/-- Cooper and Krushkal's projector, with falling differentials. -/
abbrev fallingProjector (R : Type) [CommRing R] (m : ℕ) :
    ChainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ :=
  categorifiedProjector R (Or.inr rfl) m

/-- A complex with falling differentials in the opposite degrees, where they rise. -/
abbrev rising {V : Type*} [Category V] [Preadditive V] (K : ChainComplex V ℤ) :
    CochainComplex V ℤ :=
  (ChainComplex.cochainComplexEquivalence V).functor.obj K

/-- **A diagram without crossings**: no shift is added and the coloured complex is the planar
composition, along the cable of the diagram, of the projector on every strand, whatever would be
put at a crossing.  So on crossingless tangles it replaces each strand by `m` parallel strands
composed with the projector and does nothing else. -/
theorem nonempty_colouredTangleComplex_iso_flat {R : Type} [CommRing R]
    (T : OrientedTangleDiagram s) (hT : T.numCrossings = 0) (m : ℕ)
    (G : Bool → ChainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ) (hG : ∀ ov, boundedAbove (G ov)) :
    Nonempty (T.colouredTangleComplex R m ≅ rising (T.boxedBracketAlong R m G
      (fallingProjector R m) (Or.inr rfl) hG (boundedAbove_categorifiedProjector R _ m))) := by
  let C := fallingProjector R m
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  let hb := boundedAbove_categorifiedProjector R hd m
  have : IsEmpty (Fin T.numCrossings) := by rw [hT]; infer_instance
  have hneg : T.numNegative = 0 := by simp [OrientedTangleDiagram.numNegative]
  have hpos : T.numPositive = 0 := by simp [OrientedTangleDiagram.numPositive]
  have hholes : T.colouredHoles R m (fun ov => readAlong hd (cabledCrossing R m ov)) C =
      T.colouredHoles R m G C := funext fun
    | Sum.inl x => isEmptyElim x
    | Sum.inr _ => rfl
  have e : T.boxedBracketAlong R m (fun ov => readAlong hd (cabledCrossing R m ov)) C hd
      (boundedAbove_readAlong_cabledCrossing R hd m) hb = T.boxedBracketAlong R m G C hd hG hb := by
    simp only [OrientedTangleDiagram.boxedBracketAlong]
    congr 1
  have key : ∀ a b : ℤ, a = 0 → b = 0 → Nonempty (shiftedComplex
      (ShiftedDotted.shiftBy R (s.length * m) a) b hd (T.boxedBracketAlong R m G C hd hG hb) ≅
        T.boxedBracketAlong R m G C hd hG hb) := by
    rintro _ _ rfl rfl
    exact nonempty_shiftedComplex_zero _ hd _
  obtain ⟨i⟩ := key ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative))
    ((ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative)) (by simp [hneg, hpos])
    (by simp [hneg])
  exact ⟨(ChainComplex.cochainComplexEquivalence _).functor.mapIso
    (eqToIso (congrArg (shiftedComplex _ _ hd) e) ≪≫ i)⟩

/-! ### Smoothings of examples -/

/-- One circle as a flat diagram. -/
abbrev loop : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 1 fun _ => true

/-- The holes of its cable: one box. -/
abbrev LoopHole : Type := Fin loop.numCrossings ⊕ₗ loop.ArcBox

/-- The box. -/
def loopBox : LoopHole := toLex (Sum.inr (toLex (Sum.inr (0 : Fin 1))))

theorem eq_loopBox : ∀ i : LoopHole, i = loopBox := by decide +kernel

/-- The box of the tangle is the box of the link. -/
def loopHoleEquiv : (Σ _ : TraceHole, Fin 1) ≃ LoopHole where
  toFun _ := loopBox
  invFun _ := ⟨toLex (Sum.inr 0), 0⟩
  left_inv := fun ⟨i, j⟩ => by
    obtain rfl := eq_box i
    obtain rfl := Subsingleton.elim j 0
    rfl
  right_inv i := (eq_loopBox i).symm

theorem loopSizes (c : LoopHole) :
    cutSizes (fun _ => 4) colourTwo (loopHoleEquiv.symm c).1 = loop.colouredSizes 2 c := by
  rw [eq_loopBox c]
  rfl

/-- The marked points of the cable of the circle. -/
abbrev LoopEnd : Type := ArcEnd LoopHole (loop.colouredSizes 2) (([] : List Bool).length * 2)

instance : DecidableEq LoopEnd := fun a b => instDecidableEqSum a b

/-- The marked points of the cut cable of the link, as marked points of the cable of the tangle. -/
abbrev loopEnd (x : ArcEnd (Σ _ : TraceHole, Fin 1)
    (fun x => cutSizes (fun _ => 4) colourTwo x.1) 0) : LoopEnd :=
  joinEnd (ls := fun (i : TraceHole) (_ : Fin 1) => cutSizes (fun _ => 4) colourTwo i)
    loopHoleEquiv loopSizes x

/-- The radial disk in the hole of the cut cable. -/
abbrev loopUnits (i : TraceHole) := radial (cutSizes (fun _ => 4) colourTwo i)

theorem colouredArcs_loop :
    (∀ x, (loop.colouredArcs 2).pair (loopEnd x) =
      loopEnd ((traceDiagram.subst loopUnits).pair x)) ∧
      (loop.colouredArcs 2).loops = (traceDiagram.subst loopUnits).loops := by
  refine ⟨?_, by decide +kernel⟩
  rintro (q | ⟨⟨i, j⟩, p⟩)
  · exact q.elim0
  · obtain rfl := eq_box i
    obtain rfl := Subsingleton.elim j 0
    exact (show ∀ p : Fin 4, (loop.colouredArcs 2).pair
      (loopEnd (Sum.inr ⟨⟨toLex (Sum.inr 0), 0⟩, p⟩)) = loopEnd ((traceDiagram.subst loopUnits).pair
        (Sum.inr ⟨⟨toLex (Sum.inr 0), 0⟩, p⟩)) by decide +kernel) p

/-- **The circle as a tangle and as a link**: its coloured complex for the colour two is the
complex of the link with that colour, the closed projector. -/
theorem nonempty_colouredTangleComplex_loop_iso (R : Type) [CommRing R] :
    Nonempty (loop.colouredTangleComplex R 2 ≅ rising
      (colouredComplex R loopComponent colourTwo (fun _ => Nat.two_pos) loopCut (Or.inr rfl))) := by
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  let Ω := cableHoles R doubleCircle colourTwo (rel_next_of_stepsByOne hd 0)
    fun j => categorifiedProjector R hd (colourTwo j)
  have hΩ : ∀ i, boundedAbove (Ω i) :=
    boundedAbove_cableHoles R _ _ _ fun j => boundedAbove_categorifiedProjector R hd (colourTwo j)
  have hG := boundedAbove_readAlong_cabledCrossing R hd 2
  obtain ⟨e₁⟩ := nonempty_colouredTangleComplex_iso_flat loop rfl 2 _ hG
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_compose (R := R) traceDiagram
    (isDrawable_cutCable _ _ _ _) loopUnits (fun i => isDrawable_radial _) loopHoleEquiv loopSizes
    (loop.colouredArcs 2) (loop.isDrawable_colouredArcs 2) colouredArcs_loop.1 colouredArcs_loop.2
    hd (fun i _ => Ω i) (fun i _ => hΩ i)
    (loop.colouredHoles R 2 _ (categorifiedProjector R hd 2))
    (loop.boundedAbove_colouredHoles R 2 _ _ hG (boundedAbove_categorifiedProjector R hd 2))
    fun c => by rw [eq_loopBox c]; exact HEq.rfl
  exact ⟨e₁ ≪≫ (ChainComplex.cochainComplexEquivalence _).functor.mapIso
    (e₂ ≪≫ boundedAboveMapIso _ _ _ hd fun i =>
      (nonempty_boundedAboveOperation_radial (isDrawable_radial _) hd (Ω i) (hΩ i)).some)⟩

/-- Khovanov's field theory in the quantum degree `q`. -/
abbrev fieldTheory (q : ℤ) : Mat_ (ShiftedDotted ℚ 0) ⥤ ModuleCat.{0} ℚ :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval q)

/-- The homology in degree `i` and quantum degree `q` of a complex of circles up to homotopy. -/
abbrev homologyAt (q i : ℤ) :
    HomotopyCategory (Mat_ (ShiftedDotted ℚ 0)) (ComplexShape.up ℤ) ⥤ ModuleCat.{0} ℚ :=
  (fieldTheory q).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ HomotopyCategory.homologyFunctor _ _ i

/-- It is the homology of the complex. -/
def homologyAtIso (q i : ℤ) (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ) :
    (homologyAt q i).obj ((HomotopyCategory.quotient _ _).obj K) ≅
      (((fieldTheory q).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i :=
  (HomotopyCategory.homologyFunctorFactors _ _ i).app _

/-- The homology of a moved complex is that of the complex, moved. -/
theorem nonempty_homologyAt_shiftedComplex (a b q i : ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ) :
    Nonempty ((homologyAt q i).obj ((HomotopyCategory.quotient _ _).obj
        (shiftedComplex (ShiftedDotted.shiftBy ℚ 0 a) b (Or.inl rfl) K)) ≅
      (homologyAt (q - a) (i - b)).obj ((HomotopyCategory.quotient _ _).obj K)) := by
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have := additive_mapMat (ShiftedDotted.shiftBy ℚ 0 a)
  let β : (ShiftedDotted.shiftBy ℚ 0 a).mapMat_ ⋙ fieldTheory q ≅ fieldTheory (q - a) :=
    Mat_.liftUnique (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval (q - a))
      ((ShiftedDotted.shiftBy ℚ 0 a).mapMat_ ⋙ fieldTheory q)
      (NatIso.ofComponents (fun X => CategoryTheory.Iso.refl _) (fun f => (Category.comp_id _).trans
          (Category.id_comp _).symm) ≪≫
        Functor.isoWhiskerLeft (ShiftedDotted.shiftBy ℚ 0 a)
          (Mat_.embeddingLiftIso (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval q)) ≪≫
        ShiftedDotted.tqftPartShiftIso a q)
  exact ⟨homologyAtIso q i _ ≪≫
    HomologicalComplex.homologyIsoSc' _ (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (β.app _) (β.app _) (β.app _)
      (β.hom.naturality (K.d (i - 1 - b) (i - b))).symm
      (β.hom.naturality (K.d (i - b) (i + 1 - b))).symm) ≪≫
    (HomologicalComplex.homologyIsoSc'
      (((fieldTheory (q - a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (i - 1 - b) (i - b) (i + 1 - b) (by simp; omega) (by simp; omega)).symm ≪≫
    (homologyAtIso (q - a) (i - b) K).symm⟩

/-- **The homology of the circle of colour two** has infinite rank, as the source computes it: rank
one in the degrees `k + 2` and `2 k + 2` for every even `k`. -/
theorem finrank_colouredTangleComplex_loop {k : ℕ} (hk : Even k) :
    Module.finrank ℚ ((((fieldTheory (2 * (k : ℤ) + 2)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (loop.colouredTangleComplex ℚ 2)).homology ((k : ℤ) + 2)) = 1 := by
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  let C := fun j : Fin 1 =>
    categorifiedProjector ℚ (c := ComplexShape.down ℤ) (Or.inr rfl) (colourTwo j)
  have hb : ∀ j, boundedAbove (C j) := fun j => boundedAbove_categorifiedProjector ℚ _ _
  have hP : ∀ j, ∃ Q, IsCategorifiedProjector (Or.inr rfl) Q ∧ Nonempty (HomotopyEquiv (C j) Q) :=
    fun j => ⟨_, isCategorifiedProjector_categorifiedProjector ℚ _ _, ⟨HomotopyEquiv.refl _⟩⟩
  obtain ⟨e⟩ := nonempty_colouredTangleComplex_loop_iso ℚ
  obtain ⟨E⟩ := nonempty_homotopyEquiv_traceComplex C hb hP
  let F := fieldTheory (2 * (k : ℤ) + 2)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (TwoStrand.traceComplex ℚ)
  let i₁ := (F.mapHomotopyEquiv
    ((HomotopyEquiv.ofIso e).trans E.cochainReading)).toHomologyIso ((k : ℤ) + 2)
  let i₂ := K.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt ((k : ℤ) + 1) ((k : ℤ) + 2)
    ((k : ℤ) + 3) (by simp; omega) (by simp; omega) rfl rfl rfl (by simp; omega) (by simp; omega)
  refine (i₁ ≪≫ i₂).toLinearEquiv.finrank_eq.trans ?_
  exact (finrank_homologyPart loopComponent loopCut C hb hP).symm.trans
    (finrank_homologyPart_next loopComponent loopCut C hb hP hk)

/-- The coloured complex of the empty diagram lives in degree `0`. -/
theorem isZero_colouredTangleComplex_empty {p : ℤ} (hp : p ≠ 0) :
    IsZero (((OrientedTangleDiagram.circles 0 fun _ => true).colouredTangleComplex ℚ 2).X p) := by
  let T := OrientedTangleDiagram.circles 0 fun _ => true
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  have hG := boundedAbove_readAlong_cabledCrossing ℚ hd 2
  have : IsEmpty (Fin T.numCrossings ⊕ₗ T.ArcBox) :=
    ⟨(by decide +kernel : ∀ x : Fin T.numCrossings ⊕ₗ T.ArcBox, False)⟩
  obtain ⟨e₁⟩ := nonempty_colouredTangleComplex_iso_flat (R := ℚ) T rfl 2 _ hG
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_isEmpty
    (isSlotAdditive_shiftedDotOp ℚ _ (T.isDrawable_colouredArcs 2)) hd _
    (T.boundedAbove_colouredHoles ℚ 2 _ _ hG (boundedAbove_categorifiedProjector ℚ hd 2))
  exact (isZero_oneSummand (c := ComplexShape.down ℤ) _ (neg_ne_zero.2 hp)).of_iso
    ((HomologicalComplex.eval _ _ p).mapIso e₁ ≪≫ (HomologicalComplex.eval _ _ (-p)).mapIso e₂)

end FlatColouring

open FlatColouring in
/-- **Cabling has no value on complexes of flat diagrams.**  To replace every diagram of a complex
by its coloured complex one needs an additive functor from flat diagrams, with their cobordisms, to
complexes, if only up to homotopy.  For closed diagrams and the colour two there is none, whatever
it does with the shifts: a circle is the sum of two shifts of the empty diagram, and its coloured
complex is not.  So the assignment is made for diagrams. -/
theorem OrientedTangleDiagram.not_exists_additive_colouredTangleComplex :
    ¬ ∃ G : ShiftedDotted ℚ 0 ⥤ HomotopyCategory (Mat_ (ShiftedDotted ℚ 0)) (ComplexShape.up ℤ),
      G.Additive ∧ ∀ (n : ℕ) (j : ℤ), ∃ a b : ℤ,
        Nonempty (G.obj (ShiftedDotted.of ℚ (Smoothing.circles n) j) ≅
          (HomotopyCategory.quotient _ _).obj
            (shiftedComplex (ShiftedDotted.shiftBy ℚ 0 a) b (Or.inl rfl)
              ((OrientedTangleDiagram.circles n fun _ => true).colouredTangleComplex ℚ 2))) := by
  rintro ⟨G, hG, h⟩
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have hz : ∀ j : ℤ, ∃ b : ℤ, ∀ q i : ℤ, i ≠ b →
      IsZero ((homologyAt q i).obj (G.obj (ShiftedDotted.of ℚ (Smoothing.circles 0) j))) :=
    fun j => by
      obtain ⟨a, b, ⟨e⟩⟩ := h 0 j
      refine ⟨b, fun q i hi => IsZero.of_iso ?_ ((homologyAt q i).mapIso e ≪≫
        (nonempty_homologyAt_shiftedComplex a b q i _).some ≪≫ homologyAtIso _ _ _)⟩
      exact ShortComplex.isZero_homology_of_isZero_X₂ _
        ((fieldTheory (q - a)).map_isZero (isZero_colouredTangleComplex_empty (sub_ne_zero.2 hi)))
  obtain ⟨b₁, h₁⟩ := hz (0 + 1)
  obtain ⟨b₂, h₂⟩ := hz (0 - 1)
  have hc : ∀ q i : ℤ, i ≠ b₁ → i ≠ b₂ →
      IsZero ((homologyAt q i).obj (G.obj (ShiftedDotted.of ℚ (Smoothing.circles 1) 0))) :=
    fun q i hi₁ hi₂ => by
      obtain ⟨x, z, y, w, -, -, e⟩ := ShiftedDotted.exists_deloop ℚ (O := Smoothing.circles 0)
        (O' := Smoothing.circles 1) rfl rfl 0
      let H := G ⋙ homologyAt q i
      have : H.Additive := inferInstance
      refine (IsZero.iff_id_eq_zero (H.obj _)).2 ?_
      rw [← CategoryTheory.Functor.map_id, ← e, H.map_add, H.map_comp, H.map_comp,
        (h₁ q i hi₁).eq_of_tgt (H.map x) 0, (h₂ q i hi₂).eq_of_tgt (H.map y) 0, zero_comp,
        zero_comp, add_zero]
  obtain ⟨a, b, ⟨e⟩⟩ := h 1 0
  let k : ℕ := 2 * ((b₁ - b).natAbs + (b₂ - b).natAbs)
  have hk := (homologyAtIso _ _ _).toLinearEquiv.finrank_eq.trans
    (finrank_colouredTangleComplex_loop (k := k) (even_two_mul _))
  obtain ⟨f⟩ := nonempty_homologyAt_shiftedComplex a b (2 * (k : ℤ) + 2 + a) ((k : ℤ) + 2 + b)
    (loop.colouredTangleComplex ℚ 2)
  rw [add_sub_cancel_right, add_sub_cancel_right] at f
  have := ModuleCat.isZero_iff_subsingleton.1
    ((hc (2 * (k : ℤ) + 2 + a) ((k : ℤ) + 2 + b) (by omega) (by omega)).of_iso
      (f.symm ≪≫ (homologyAt _ _).mapIso e.symm))
  exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hk)

end BarNatan
