/-
Tests for comparisons with the formal complex, their colours and lifts.
-/
import Canon.BarNatan.LinkCode.Sanity
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.ClarkMorrisonWalker.EmptyObject
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.Export.LinkHom.CirclesSmoothing
import Canon.Lemmas.Export.LinkHom.ClosedCurl
import Canon.Lemmas.Export.LinkHom.ClosedCurlComparison
import Canon.Lemmas.Export.LinkHom.ClosedCurlScalars
import Canon.Lemmas.Export.LinkHom.ColouredByLaws
import Canon.Lemmas.Export.LinkHom.ComparisonLift
import Canon.Lemmas.Export.LinkHom.ComparisonSaddles
import Canon.Lemmas.Export.LinkHom.FormalComparison
import Canon.Lemmas.Export.LinkHom.TwistedAnnuli

/-!
# Tests for comparisons with the formal complex

* **Theorem 4.1.** Comparisons are the isomorphisms of complexes, from the alternately oriented
  formal complex to the disoriented one, that are made state by state in degree zero.
* **Sprinkling units.** Isomorphisms at the states that carry saddles to unit multiples of saddles
  become a comparison after multiplication by units.
* A chain map is a lift up to a unit of a step of a movie if it forms a commuting square with the
  formal chain map of the step, up to a unit.
* Circles and a curl have comparisons with alternating colours.
-/

namespace Export.FormalComparisonSanity

open CategoryTheory BarNatan ClarkMorrisonWalker Sum Circles

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **Comparisons are isomorphisms of complexes** from the alternately oriented formal complex of
the diagram to its disoriented complex: one isomorphism at each state, and no entry between two
states. -/
theorem exists_complexIso {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (so : LinearOrder X.State) :
    ∃ e : alternatingComplex R ω X so ≅ recordComplex R ω X, ∀ r a,
      e.hom.f r a (summandEquiv so r a) = (κ.iso (summandState so r a).1).hom ∧
        ∀ b, summandEquiv so r a ≠ b → e.hom.f r a b = 0 :=
  ⟨κ.complexIso so, fun r a =>
    ⟨κ.complexIso_hom_f_self so r a, κ.complexIso_hom_f_of_ne so r a⟩⟩

/-- Conversely, every isomorphism of the two complexes that is made state by state, in degree zero,
comes from one comparison. -/
theorem existsUnique_of_complexIso {X : OrientedTangleDiagram []} (so : LinearOrder X.State)
    (e : alternatingComplex R ω X so ≅ recordComplex R ω X)
    (hne : ∀ r a b, summandEquiv so r a ≠ b → e.hom.f r a b = 0)
    (hdeg : ∀ r a, e.hom.f r a (summandEquiv so r a) ∈ DisCob.ofDegree R ω 0 _ _)
    (hdeg' : ∀ r a, e.inv.f r (summandEquiv so r a) a ∈ DisCob.ofDegree R ω 0 _ _) :
    ∃! κ : FormalComparison R ω X, κ.complexIso so = e :=
  existsUnique_complexIso_eq so e hne hdeg hdeg'

/-- **Sprinkling units.** Isomorphisms of degree zero at the states that carry each saddle to a unit
multiple of the saddle become a comparison after multiplication by units, if no scalar but zero
kills two saddles in a row. -/
theorem exists_of_units {X : OrientedTangleDiagram []} (i : ∀ s : X.State,
      (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
        stateObject R ω X s)
    (h₀ : ∀ s, (i s).hom ∈ DisCob.ofDegree R ω 0 _ _ ∧ (i s).inv ∈ DisCob.ofDegree R ω 0 _ _)
    (hu : ∀ s t, IsCubeEdge s t → ∃ u : Rˣ, formalSaddle R ω X s t ≫ (i t).hom =
      (u : R) • ((i s).hom ≫ disorientedSaddle R ω X s t))
    (hne : ∀ s s₁ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t →
      ∀ c : R, c • disorientedSaddle R ω X s t = 0 → c = 0) :
    ∃ (κ : FormalComparison R ω X) (v : X.State → Rˣ),
      ∀ s, (κ.iso s).hom = (v s : R) • (i s).hom :=
  exists_comparison_of_units i h₀ hu hne

attribute [local instance] TensorCat.matCompletionLinear in
/-- **Lifts as commuting squares.** A chain map of disoriented complexes is a lift up to a unit of a
step of a movie exactly if, under the comparisons, it is a unit multiple of the formal chain map of
the step. -/
theorem isLiftUpToUnit_iff_square {X Y : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (κ' : FormalComparison R ω Y) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) (σ : MovieStep X Y) :
    IsLiftUpToUnit κ κ' φ σ.entry ↔ ∃ u : Rˣ, (κ.complexIso so).hom ≫ φ =
      (u : R) • (alternatingMap R ω (σ.map so so') ≫ (κ'.complexIso so').hom) :=
  isLiftUpToUnit_iff κ κ' φ σ

/-- A circle without crossings has one point. -/
theorem point_unique (n : ℕ) (k : Bool) (s : (circles n).State)
    (C : ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s).Circle)
    (p : CodePoint (circles n).toCode)
    (hp : (circles n).toCode.1.LiesOnPiece (circles n).toCode.2 s p (inl C)) :
    (fun _ => k) (cellPointOf (circles n) s (inl C)) = (fun _ => k) p ∧
      loopThrough (circles n) s (cellPointOf (circles n) s (inl C)) =
        loopThrough (circles n) s p := by
  refine ⟨rfl, congrArg _ ?_⟩
  have hq := isPointOf_cellPointOf (X := circles n) s (inl C)
  generalize cellPointOf (circles n) s (inl C) = q at hq
  rcases p with d | j
  · exact Fin.elim0 d.1
  rcases q with d | i
  · exact Fin.elim0 d.1
  exact congrArg inr (Sum.inr_injective (Eq.trans hq (Eq.symm hp)))

/-- Circles without crossings have a comparison, made of annuli without seams: it is coloured
`false` everywhere. -/
theorem exists_circles : ∀ (R : Type) [CommRing R] (ω : Rˣ) (n : ℕ),
    ∃ κ : FormalComparison R ω (circles n), κ.IsColouredBy fun _ => false := by
  intro R _ ω n
  refine ⟨{ iso := fun s => iso n s, hom_mem := fun s => ?_, inv_mem := fun s => ?_,
            comm := fun s t h => absurd h (not_isCubeEdge n s t) },
    FormalComparison.isColouredBy_of_surfaces (point_unique n false) fun s => ⟨?_, ?_⟩⟩
  · exact Submodule.subset_span ⟨DisorientedCobordism.mk (cylinder n s),
      (degree_cylinder n s).1, rfl⟩
  · exact Submodule.subset_span ⟨DisorientedCobordism.mk (cylinderBack n s),
      (degree_cylinder n s).2, rfl⟩
  · refine ⟨1, cylinder n s, (one_smul R _).symm, fun _ => rfl, (degree_cylinder n s).1,
      ⟨⟨fun _ => false, fun z => z.elim PEmpty.elim PEmpty.elim⟩,
        ⟨fun _ => rfl, fun m => m.elim PEmpty.elim PEmpty.elim⟩, fun C => ?_,
        fun m => isEmptyElim m⟩, ⟨fun l l' h => ?_, fun C => ?_⟩, fun a => ?_⟩
    · rfl
    · exact Sum.inl_injective (congrArg
        (Quot.lift id fun r r' ⟨z, _⟩ => z.elim PEmpty.elim PEmpty.elim) h)
    · induction C using Quot.ind with
      | mk r => rcases r with l | ⟨x, -⟩; exacts [⟨l, rfl⟩, x.elim]
    · rcases a with C | ⟨m, -⟩
      · obtain ⟨l, rfl⟩ := (circleOf_bijective n s).2 C
        obtain ⟨i, rfl⟩ := exists_eq_inl n s l
        show Quot.mk _ (inl ((sameCircles n s).circle.symm (circleOf n s (inl i)))) =
          Quot.mk _ (inl (loopThrough (circles n) s
            ((circles n).toCode.1.pieceRep (circles n).toCode.2 s (inl (circleOf n s (inl i))))))
        exact congrArg (fun l => Quot.mk _ (inl l))
          (((sameCircles n s).circle.symm_apply_apply _).trans
            (congrArg (loopThrough (circles n) s) (pieceRep_circleOf n s i)).symm)
      · exact isEmptyElim m
  · refine ⟨1, cylinderBack n s, (one_smul R _).symm, fun _ => rfl, (degree_cylinder n s).2,
      ⟨⟨fun _ => false, fun z => z.elim PEmpty.elim PEmpty.elim⟩,
        ⟨fun C => ?_, fun m => isEmptyElim m⟩, fun _ => rfl,
        fun m => m.elim PEmpty.elim PEmpty.elim⟩, ⟨fun l l' h => ?_, fun C => ?_⟩, fun a => ?_⟩
    · rfl
    · exact Sum.inl_injective (congrArg
        (Quot.lift id fun r r' ⟨z, _⟩ => z.elim PEmpty.elim PEmpty.elim) h)
    · induction C using Quot.ind with
      | mk r => rcases r with l | ⟨x, -⟩; exacts [⟨l, rfl⟩, x.elim]
    · rcases a with C | ⟨m, -⟩
      · obtain ⟨l, rfl⟩ := (circleOf_bijective n s).2 C
        obtain ⟨i, rfl⟩ := exists_eq_inl n s l
        show Quot.mk _ (inl ((sameCircles n s).circle.symm (circleOf n s (inl i)))) =
          Quot.mk _ (inl (loopThrough (circles n) s
            ((circles n).toCode.1.pieceRep (circles n).toCode.2 s (inl (circleOf n s (inl i))))))
        exact congrArg (fun l => Quot.mk _ (inl l))
          (((sameCircles n s).circle.symm_apply_apply _).trans
            (congrArg (loopThrough (circles n) s) (pieceRep_circleOf n s i)).symm)
      · exact isEmptyElim m

/-- The colour `true` asks for seams: one closed seam parallel to the ends in each annulus.  Where
all morphisms vanish every family of annuli is a comparison, so circles have one so coloured. -/
theorem exists_seamed : ∀ n : ℕ,
    ∃ κ : FormalComparison PUnit.{1} 1 (circles n), κ.IsColouredBy fun _ => true := by
  intro n
  have sub : ∀ S T : DisCob PUnit.{1} 1, Subsingleton (S ⟶ T) := fun S T =>
    Module.subsingleton PUnit.{1} _
  refine ⟨{ iso := fun s => iso n s
            hom_mem := fun s => (Subsingleton.elim (h := sub _ _) 0 (iso n s).hom) ▸ zero_mem _
            inv_mem := fun s => (Subsingleton.elim (h := sub _ _) 0 (iso n s).inv) ▸ zero_mem _
            comm := fun s t h => absurd h (not_isCubeEdge n s t) },
    FormalComparison.isColouredBy_of_surfaces (point_unique n true) fun s => ⟨?_, ?_⟩⟩
  · refine ⟨1, TwistedAnnuli.surface (sameCircles n s).circle, Subsingleton.elim (h := sub _ _) _ _,
      fun _ => rfl, TwistedAnnuli.degree_surface _,
      ⟨⟨fun r => r.2, fun _ => rfl⟩, ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun _ => rfl,
        fun m => isEmptyElim m⟩, ⟨fun l l' h => ?_, fun C => ?_⟩, fun a => ?_⟩
    · exact congrArg (Quot.lift Prod.fst fun r r' ⟨z, hr, hr'⟩ => by subst hr hr'; rfl) h
    · induction C using Quot.ind with
      | mk r =>
        obtain ⟨l, b⟩ := r
        cases b
        exacts [⟨l, rfl⟩, ⟨l, (Quot.sound ⟨l, rfl, rfl⟩).symm⟩]
    · rcases a with C | ⟨m, -⟩
      · obtain ⟨l, rfl⟩ := (circleOf_bijective n s).2 C
        obtain ⟨i, rfl⟩ := exists_eq_inl n s l
        refine (Quot.sound ⟨_, rfl, rfl⟩).trans ?_
        exact congrArg (fun l => Quot.mk _ (l, false))
          (((sameCircles n s).circle.symm_apply_apply _).trans
            (congrArg (loopThrough (circles n) s) (pieceRep_circleOf n s i)).symm)
      · exact isEmptyElim m
  · refine ⟨1, TwistedAnnuli.surface (sameCircles n s).circle.symm,
      Subsingleton.elim (h := sub _ _) _ _, fun _ => rfl, TwistedAnnuli.degree_surface _,
      ⟨⟨fun r => !r.2, fun _ => rfl⟩, ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun _ => rfl,
        fun m => isEmptyElim m⟩, ⟨fun l l' h => ?_, fun C => ?_⟩, fun a => ?_⟩
    · exact (sameCircles n s).circle.injective
        (congrArg (Quot.lift Prod.fst fun r r' ⟨z, hr, hr'⟩ => by subst hr hr'; rfl) h)
    · induction C using Quot.ind with
      | mk r =>
        obtain ⟨l, b⟩ := r
        obtain ⟨i, rfl⟩ := (sameCircles n s).circle.surjective l
        cases b
        exacts [⟨i, Quot.sound ⟨_, rfl, rfl⟩⟩, ⟨i, rfl⟩]
    · rcases a with C | ⟨m, -⟩
      · obtain ⟨l, rfl⟩ := (circleOf_bijective n s).2 C
        obtain ⟨i, rfl⟩ := exists_eq_inl n s l
        refine (Quot.sound ⟨_, rfl, rfl⟩).symm.trans ?_
        exact congrArg (fun l => Quot.mk _ ((sameCircles n s).circle l, true))
          (congrArg (loopThrough (circles n) s) (pieceRep_circleOf n s i)).symm
      · exact isEmptyElim m

/-- Carried back through a comparison, an edge of the formal cube is that of the disoriented
one. -/
theorem conj_edge {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X) (s t : X.State) :
    (κ.iso s).inv ≫ (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
        ((Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫
          (κ.iso t).hom =
      X.toCode.1.edgeMap X.toCode.2 R ω s t :=
  (congrArg ((κ.iso s).inv ≫ ·) (κ.comm_all s t)).trans (Iso.inv_hom_id_assoc _ _)

/-- The two complexes put a state in one degree: its `1`-smoothings less the negative crossings. -/
theorem stateHeight_eq (X : OrientedTangleDiagram []) (s : X.State) :
    X.toCode.1.stateHeight X.toCode.2 s = (cubeHeight s : ℤ) - X.numNegative := by
  unfold Diagram.PD.stateHeight cubeHeight OrientedTangleDiagram.numNegative
  rw [Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
  push_cast
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun c _ => ?_)
  have h := LinkCodeSanity.sign_toCode X c
  rcases (show X.sign c = 1 ∨ X.sign c = -1 by unfold OrientedTangleDiagram.sign; split <;> simp)
    with e | e <;> simp [h, e]

/-- A comparison is not canonical: multiplied by one unit at all states it is a comparison again. -/
theorem exists_smul {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X) (v : Rˣ) :
    ∃ κ' : FormalComparison R ω X, ∀ s, (κ'.iso s).hom = (v : R) • (κ.iso s).hom := by
  refine ⟨{ iso := fun s =>
              { hom := (v : R) • (κ.iso s).hom
                inv := ((v⁻¹ : Rˣ) : R) • (κ.iso s).inv
                hom_inv_id := ?_, inv_hom_id := ?_ }
            hom_mem := fun s => Submodule.smul_mem _ _ (κ.hom_mem s)
            inv_mem := fun s => Submodule.smul_mem _ _ (κ.inv_mem s)
            comm := fun s t h => ?_ }, fun s => rfl⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Iso.hom_inv_id, Units.mul_inv, one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Iso.inv_hom_id, Units.inv_mul, one_smul]
  · exact (Linear.comp_smul _ _ _ _ (v : R) _).trans
      ((congrArg ((v : R) • ·) (κ.comm s t h)).trans (Linear.smul_comp _ _ _ (v : R) _ _).symm)

/-- An identity carried through a comparison is an identity. -/
theorem conj_id {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X) (s : X.State) :
    (κ.iso s).inv ≫
      (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (𝟙 (Cob3l.of (X.smoothing s))) ≫
        (κ.iso s).hom = 𝟙 _ :=
  (congrArg ((κ.iso s).inv ≫ ·) ((congrArg (· ≫ (κ.iso s).hom)
    ((Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map_id _)).trans (Category.id_comp _))).trans
      (Iso.inv_hom_id _)

/-- The formal identity of circles lifts to the identity. -/
theorem isLiftUpToUnit_id (n : ℕ) (κ : FormalComparison R ω (circles n)) :
    IsLiftUpToUnit κ κ (𝟙 _) fun a a' => eqToHom (congrArg
      (fun b : (circles n).State => Cob3l.of ((circles n).smoothing b))
      (Subsingleton.elim (h := ⟨fun _ _ => funext fun c => Fin.elim0 c⟩) a a')) := by
  refine ⟨1, fun a a' => ?_⟩
  obtain rfl : a = a' := funext fun c => Fin.elim0 c
  refine Eq.trans ?_ ((congrArg (((1 : Rˣ) : R) • ·) (conj_id κ a)).trans
    (by rw [Units.val_one, one_smul])).symm
  exact (dif_pos rfl).trans (Mat_.id_apply_self _ _)

/-- Nothing times a unit is the identity: the zero map is no lift of the formal identity. -/
theorem not_isLiftUpToUnit_zero : ∀ κ : FormalComparison (ZMod 2) 1 (circles 0),
    ¬ IsLiftUpToUnit κ κ 0 fun a a' => eqToHom (congrArg
      (fun b : (circles 0).State => Cob3l.of ((circles 0).smoothing b))
      (Subsingleton.elim (h := ⟨fun _ _ => funext fun c => Fin.elim0 c⟩) a a')) := by
  rintro κ ⟨u, hu⟩
  let a : (circles 0).State := fun c => Fin.elim0 c
  have h := (hu a a).trans (congrArg (((u : (ZMod 2)ˣ) : ZMod 2) • ·) (conj_id κ a))
  have h0 : chainEntry (0 : recordComplex (ZMod 2) 1 (circles 0) ⟶ _) a a = 0 := by
    exact (dif_pos rfl).trans rfl
  rw [h0] at h
  have : IsEmpty ((circles 0).toCode.1.disorientedSmoothing (circles 0).toCode.2 a).Circle :=
    ⟨fun C => by
      obtain ⟨l, -⟩ := (circleOf_bijective 0 a).2 C
      obtain ⟨i, -⟩ := exists_eq_inl 0 a l
      exact i.elim0⟩
  refine DisCob.id_ne_zero_of_isEmpty (R := ZMod 2) 1
    ((circles 0).toCode.1.disorientedSmoothing (circles 0).toCode.2 a) ?_
  have e := congrArg (fun x => ((u⁻¹ : (ZMod 2)ˣ) : ZMod 2) • x) h
  simp only [smul_zero, smul_smul, Units.inv_mul, one_smul] at e
  exact e.symm

/-- The colour of a comparison is the alternating one: it is constant along edges and along the arcs
of the oriented resolution, and the two strands at every crossing differ. -/
theorem colour_alternates {X : OrientedTangleDiagram []} {κ : FormalComparison R ω X}
    {k : CodePoint X.toCode → Bool} (h : κ.IsColouredBy k) (d : X.toCode.1.Dart) :
    k (inl (X.toCode.1.edge d)) = k (inl d) ∧
      k (inl (X.toCode.1.smooth (X.toCode.1.orientedState X.toCode.2) d)) = k (inl d) ∧
      k (inl (X.toCode.1.opp d)) ≠ k (inl d) :=
  ⟨h.edge_eq d, h.smooth_eq d, h.opp_ne d⟩

/-- Non-example.  No comparison of the closed curl is coloured by one colour on all its points:
the two circles of its oriented resolution meet at the crossing and have different colours. -/
theorem not_isColouredBy_const (b v : Bool) (κ : FormalComparison R ω (ClosedCurl.diagram b)) :
    ¬ κ.IsColouredBy fun _ => v :=
  fun h => (colour_alternates h (⟨0, by cases b <;> decide⟩, 0)).2.2 rfl

/-- The colour that does alternate on the closed curl is not constant. -/
theorem colour_closedCurl (b : Bool) :
    ClosedCurl.colour b (inl (⟨0, by cases b <;> decide⟩, (1 : ZMod 4))) = true ∧
      ClosedCurl.colour b (inl (⟨0, by cases b <;> decide⟩, (3 : ZMod 4))) = false := by
  cases b <;> decide

/-- Example with a crossing.  Over every ring and unit the closed curl has a comparison coloured by
its alternating colour: at the oriented state the circle of the curl is turned round by one seam,
at the other state one seam leads into the marked circle. -/
theorem exists_closedCurl : ∀ (R : Type) [CommRing R] (ω : Rˣ),
    ∃ κ : FormalComparison R ω (ClosedCurl.diagram false),
      κ.IsColouredBy (ClosedCurl.colour false) :=
  fun R _ ω => ⟨ClosedCurl.comparison R ω, ClosedCurl.comparison_isColouredBy R ω⟩

/-- Of the colours of the points of the closed curl only that one and its opposite colour a
comparison: the inner circle has one colour, the outer one the other. -/
theorem colours_closedCurl {κ : FormalComparison R ω (ClosedCurl.diagram false)}
    {k : CodePoint (ClosedCurl.diagram false).toCode → Bool} (h : κ.IsColouredBy k) :
    k (inl (⟨0, by decide⟩, 1)) = k (inl (⟨0, by decide⟩, 2)) ∧
      k (inl (⟨0, by decide⟩, 3)) ≠ k (inl (⟨0, by decide⟩, 1)) := by
  refine ⟨?_, ?_⟩
  · have h₁ := (colour_alternates h (⟨0, by decide⟩, 2)).1
    exact (congrArg (fun d => k (inl d)) (by decide +kernel)).trans h₁
  · have h₁ := (colour_alternates h (⟨0, by decide⟩, 1)).2.2
    exact fun e => h₁ ((congrArg (fun d => k (inl d)) (by decide +kernel)).trans e)

/-- The edge of the closed curl does not vanish in either cube, so there is something that its
comparisons have to carry. -/
theorem edgeMap_closedCurl_ne_zero :
    IsCubeEdge (fun _ : Fin (ClosedCurl.diagram false).numCrossings => false) (fun _ => true) ∧
      (ClosedCurl.diagram false).toCode.1.edgeMap (ClosedCurl.diagram false).toCode.2 GaussianInt
        gaussianI (fun _ => false) (fun _ => true) ≠ 0 := by
  refine ⟨by decide, fun h => one_ne_zero
    (ClosedCurl.eq_zero_of_smul_edge ((one_smul _ _).trans ?_))⟩
  let κ := ClosedCurl.comparison GaussianInt gaussianI
  exact (cancel_mono (κ.iso fun _ => true).hom).1 ((κ.comm _ _ (by decide)).trans
    (((congrArg (_ ≫ ·) h).trans Limits.comp_zero).trans Limits.zero_comp.symm))

/-- Non-example.  Edges must go to edges: a comparison of the closed curl with the sign changed at
one state has isomorphisms of degree zero at both states, but is no comparison. -/
theorem not_exists_signTwist :
    ∀ κ : FormalComparison GaussianInt gaussianI (ClosedCurl.diagram false),
      ¬ ∃ κ' : FormalComparison GaussianInt gaussianI (ClosedCurl.diagram false),
        ∀ s, (κ'.iso s).hom =
          (if cubeHeight s = 0 then (1 : GaussianInt) else -1) • (κ.iso s).hom := by
  rintro κ ⟨κ', hκ⟩
  have h := κ.comm (fun _ => false) (fun _ => true) (by decide)
  have h' := κ'.comm (fun _ => false) (fun _ => true) (by decide)
  rw [hκ, hκ, if_pos (show cubeHeight (fun _ : Fin (ClosedCurl.diagram false).numCrossings =>
      false) = 0 by decide), if_neg (show cubeHeight (fun _ : Fin
      (ClosedCurl.diagram false).numCrossings => true) ≠ 0 by decide), one_smul] at h'
  refine (show ((-1 : GaussianInt) - 1) ≠ 0 by decide) (ClosedCurl.eq_zero_of_smul_edge
    ((cancel_mono (κ.iso fun _ => true).hom).1 ?_))
  refine (Linear.smul_comp _ _ _ _ _ _).trans (Eq.trans ?_ Limits.zero_comp.symm)
  rw [sub_smul, one_smul, sub_eq_zero]
  exact (Linear.comp_smul _ _ _ _ _ _).symm.trans (h'.trans h.symm)

/-- Formal identities at all states lift to the identity. -/
theorem isLiftUpToUnit_diagonal {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X) :
    IsLiftUpToUnit κ κ (𝟙 _) fun a a' => if h : a = a' then
      eqToHom (congrArg (fun s : X.State => Cob3l.of (X.smoothing s)) h) else 0 := by
  refine ⟨1, fun a a' => ?_⟩
  rw [Units.val_one, one_smul]
  by_cases h : a = a'
  · subst h
    exact (chainEntry_id_self a).trans ((conj_id κ a).symm.trans (congrArg (fun z =>
      (κ.iso a).inv ≫ (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map z ≫ (κ.iso a).hom)
        (dif_pos rfl : (if _h : a = a then 𝟙 (Cob3l.of (X.smoothing a)) else 0) = _).symm))
  · refine (chainEntry_id_of_ne h).trans (Eq.symm ?_)
    refine (congrArg (fun z => (κ.iso a).inv ≫ z ≫ (κ.iso a').hom)
      ((congrArg (LinkHom.seamlessCob R ω).map (dif_neg h)).trans
        ((LinkHom.seamlessCob R ω).map_zero _ _))).trans ?_
    exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero

/-- The unit is free: between a comparison and its multiple by any unit `v` the formal identities
lift to the identity, by the unit inverse to `v`. -/
theorem isLiftUpToUnit_rescaled {X : OrientedTangleDiagram []} (κ κ' : FormalComparison R ω X)
    (v : Rˣ) (h : ∀ s, (κ'.iso s).hom = (v : R) • (κ.iso s).hom) :
    IsLiftUpToUnit κ κ' (𝟙 _) fun a a' => if h : a = a' then
      eqToHom (congrArg (fun s : X.State => Cob3l.of (X.smoothing s)) h) else 0 := by
  obtain ⟨u, hu⟩ := isLiftUpToUnit_diagonal κ
  refine ⟨u * v⁻¹, fun a a' => (hu a a').trans ?_⟩
  refine Eq.trans ?_ (congrArg (((u * v⁻¹ : Rˣ) : R) • ·) (congrArg ((κ.iso a).inv ≫ ·)
    (congrArg (_ ≫ ·) (h a')))).symm
  refine Eq.trans ?_ (congrArg (((u * v⁻¹ : Rˣ) : R) • ·)
    ((congrArg ((κ.iso a).inv ≫ ·) (Linear.comp_smul _ _ _ _ _ _)).trans
      (Linear.comp_smul _ _ _ _ _ _))).symm
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel_right]
  rfl

/-- Non-example of an exact lift: over the Gaussian integers the comparison of the closed curl and
its multiple by `i` need a unit other than one. -/
theorem exists_lift_unit_ne_one :
    ∃ κ κ' : FormalComparison GaussianInt gaussianI (ClosedCurl.diagram false),
      IsLiftUpToUnit κ κ' (𝟙 _) (fun a a' => if h : a = a' then
        eqToHom (congrArg (fun s => Cob3l.of ((ClosedCurl.diagram false).smoothing s)) h) else 0) ∧
      ∀ s, (κ'.iso s).hom = (gaussianI : GaussianInt) • (κ.iso s).hom := by
  obtain ⟨κ', h⟩ := exists_smul (ClosedCurl.comparison GaussianInt gaussianI) gaussianI
  exact ⟨_, κ', isLiftUpToUnit_rescaled _ κ' gaussianI h, h⟩

/-- Non-example.  One unit serves all states: formal identities with opposite signs at the two
states of the closed curl do not lift to the identity, though each alone does. -/
theorem not_isLiftUpToUnit_signs :
    ∀ κ : FormalComparison GaussianInt gaussianI (ClosedCurl.diagram false),
      ¬ IsLiftUpToUnit κ κ (𝟙 _) fun a a' => if h : a = a' then
        (if cubeHeight a = 0 then (1 : ℤ) else -1) • eqToHom
          (congrArg (fun s => Cob3l.of ((ClosedCurl.diagram false).smoothing s)) h) else 0 := by
  rintro κ ⟨u, hu⟩
  have key : ∀ (s : (ClosedCurl.diagram false).State) (e : ℤ),
      (if cubeHeight s = 0 then (1 : ℤ) else -1) = e → (u : GaussianInt) * e = 1 := by
    intro s e he
    have h := (chainEntry_id_self (R := GaussianInt) (ω := gaussianI) s).symm.trans (hu s s)
    have hf : (if h : s = s then (if cubeHeight s = 0 then (1 : ℤ) else -1) • eqToHom
        (congrArg (fun a => Cob3l.of ((ClosedCurl.diagram false).smoothing a)) h) else 0) =
        e • 𝟙 (Cob3l.of ((ClosedCurl.diagram false).smoothing s)) :=
      (dif_pos rfl).trans (by rw [he]; rfl)
    have hconj : (κ.iso s).inv ≫ (Cob3l.toDotted GaussianInt 0 ⋙
        alternatingFunctor GaussianInt gaussianI).map
          (e • 𝟙 (Cob3l.of ((ClosedCurl.diagram false).smoothing s))) ≫ (κ.iso s).hom =
          (e : GaussianInt) • 𝟙 (DisCob.of ((ClosedCurl.diagram false).toCode.1.disorientedSmoothing
            (ClosedCurl.diagram false).toCode.2 s) : DisCob GaussianInt gaussianI) := by
      refine (congrArg (fun z => (κ.iso s).inv ≫ z ≫ (κ.iso s).hom)
        ((LinkHom.seamlessCob GaussianInt gaussianI).map_zsmul)).trans ?_
      rw [← Int.cast_smul_eq_zsmul GaussianInt e]
      exact ((congrArg ((κ.iso s).inv ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
        (Linear.comp_smul _ _ _ _ _ _)).trans (congrArg ((e : GaussianInt) • ·) (conj_id κ s))
    have h' := h.trans ((congrArg (fun z => (u : GaussianInt) • ((κ.iso s).inv ≫
      (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map z ≫
        (κ.iso s).hom)) hf).trans
      ((congrArg ((u : GaussianInt) • ·) hconj).trans (smul_smul _ _ _)))
    refine sub_eq_zero.1 (ClosedCurl.eq_zero_of_smul_id_state s ?_)
    refine (cancel_mono (κ.iso s).hom).1 (Eq.trans ?_ Limits.zero_comp.symm)
    rw [sub_smul, one_smul, Preadditive.sub_comp, sub_eq_zero, Linear.smul_comp, Category.id_comp]
    exact ((Linear.comp_smul _ _ _ (κ.iso s).hom _ _).trans
      (congrArg (_ • ·) (Category.comp_id _))).symm.trans
        ((congrArg ((κ.iso s).hom ≫ ·) h'.symm).trans (Category.comp_id _))
  have h₀ := key (fun _ => false) 1 (by decide)
  have h₁ := key (fun _ => true) (-1) (by decide)
  simp at h₀ h₁
  rw [h₀] at h₁
  exact absurd h₁ (by decide)

end Export.FormalComparisonSanity
