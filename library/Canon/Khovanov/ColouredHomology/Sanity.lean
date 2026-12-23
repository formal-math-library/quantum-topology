/-
Tests for coloured Khovanov homology.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.Homology.Sanity
import Canon.Diagram.BlackboardDiagram.Sanity
import Canon.Khovanov.ColouredHomology.KauffmanLins.Sanity
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Sanity
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Boxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlSigns
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CutCableArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.InverseExpansion
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PlainCable
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.StackAbsorption
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandTrace
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.Diagram.CableFamilyDarts
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Homology.CochainReading
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Models.FurtherTheory.ColouredCircle.Homology
import Canon.Models.FurtherTheory.ColouredLink.FramedMove
import Canon.Models.FurtherNotions.ColouredMirror.Evaluation
import Canon.Models.FurtherNotions.CurveCount
import Canon.Models.FurtherNotions.CutCable.ColouredMarks

/-!
# Tests for coloured Khovanov homology

With a crossingless tangle in every box the formal complex is the cube of the states of the cable:
its part in homological degree `r` and quantum degree `j` has the dimension of the enhanced states
of these degrees.  From this the homology is found where the neighbouring terms vanish: the
circle of colour one has rank one in the bidegrees `(0, ±1)` and nothing else, and the kinks of
colour one have rank one in the bidegrees of the extreme classes of the circle.  The circle of
colour two tells straight strands in the box from strands that turn back.  The strand is a
categorified projector of colour one, so the coloured homology of colour one has these values; at
colour two the circle has Euler characteristic `q ^ 2 + 1 + q ^ (-2)`, and a contractible box
kills the homology.  The positive Hopf link with the colours one and two has Euler characteristic
`q + q ^ 3 + q ^ 5 + q ^ 7 + q ^ 9 + q ^ 11`.  With falling differentials the circle of colour two,
the trace of Cooper and Krushkal's `P₂`, has homology in infinitely many bidegrees, with torsion
over the integers.

A link diagram is a tangle diagram without ends, so an object of the category of coloured tangles:
its complex there is the one of the link.  So the complex is an invariant of framed links.  The
projectors may stand anywhere on their components, in any number.
-/

namespace Diagram

namespace PD

namespace ColouredHomologySanity

open BarNatan Example CategoryTheory FurtherNotions.CurveCount

/-! ### The signs of the crossings of a cable -/

/-- Every crossing of a cable is positive or negative, and none is both. -/
theorem cableNum_add (P : PD) (o : P.Orientation) (m : P.Component → ℕ) :
    cableNumPositive P o m + cableNumNegative P o m = (P.cable m).numCrossings := by
  rw [cableNumPositive, cableNumNegative, ← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_or, Finset.filter_true_of_mem fun x _ => P.sign_eq_one_or o _]
    exact Fintype.card_fin _
  · exact Finset.disjoint_filter.2 fun x _ h h' => by rw [h] at h'; exact absurd h' (by decide)

/-- Two strands turn a crossing into four crossings of its sign. -/
theorem cableNum_kink :
    cableNumPositive kink Example.kinkOrientation (fun _ => 2) = 4 ∧
      cableNumNegative kink Example.kinkOrientation (fun _ => 2) = 0 ∧
      cableNumPositive kinkNeg kinkNegOrientation (fun _ => 2) = 0 ∧
      cableNumNegative kinkNeg kinkNegOrientation (fun _ => 2) = 4 := by
  decide +kernel

/-- The orientation of one component of the Hopf link decides the sign of all crossings. -/
theorem cableNum_hopf :
    cableNumPositive hopf hopfOrientation (fun _ => 3) = 18 ∧
      cableNumNegative hopf hopfOrientation (fun _ => 3) = 0 ∧
      cableNumPositive hopf hopfOrientationNeg (fun _ => 3) = 0 ∧
      cableNumNegative hopf hopfOrientationNeg (fun _ => 3) = 18 := by
  decide +kernel

/-- **The products of the colours**: a crossing between components with `a` and `b` copies gives
`a * b` crossings of its sign. -/
theorem cableNum_eq_sum (P : PD) (o : P.Orientation) (m : P.Component → ℕ) :
    cableNumPositive P o m =
        ∑ c : P.Crossing, (if P.sign o c = 1 then P.strandMult m (c, 1) * P.strandMult m (c, 0)
          else 0) ∧
      cableNumNegative P o m =
        ∑ c : P.Crossing, (if P.sign o c = -1 then P.strandMult m (c, 1) * P.strandMult m (c, 0)
          else 0) :=
  ⟨card_filter_sign_cableTriple m o 1, card_filter_sign_cableTriple m o (-1)⟩

/-- **The cable's own signs**: they are the numbers of positive and of negative crossings of the
cable with every copy oriented like its component, and such an orientation exists. -/
theorem cableNum_eq_cable_signs (P : PD) (o : P.Orientation) (m : P.Component → ℕ) :
    ∃ oE : (P.cable m).Orientation, (∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) ∧
      (Finset.univ.filter fun c => (P.cable m).sign oE c = 1).card = cableNumPositive P o m ∧
      (Finset.univ.filter fun c => (P.cable m).sign oE c = -1).card = cableNumNegative P o m := by
  obtain ⟨oE, h⟩ := exists_orientation_cable (P := P) (o := o) (m := m)
  exact ⟨oE, h, congrArg Finset.card (Finset.filter_congr fun c _ => by
      rw [sign_cable_eq_sign_cableTriple m oE h]),
    congrArg Finset.card (Finset.filter_congr fun c _ => by
      rw [sign_cable_eq_sign_cableTriple m oE h])⟩

/-- The Hopf link with two and three copies has twelve crossings of one sign. -/
theorem cableNum_hopf_unequal :
    let m : hopf.Component → ℕ := fun x =>
      if x = hopf.componentOf (⟨0, Nat.two_pos⟩, 1) then 2 else 3
    cableNumPositive hopf hopfOrientation m = 12 ∧ cableNumNegative hopf hopfOrientation m = 0 ∧
      cableNumPositive hopf hopfOrientationNeg m = 0 ∧
      cableNumNegative hopf hopfOrientationNeg m = 12 := by
  decide +kernel

/-! ### The chain groups with crossingless tangles in the boxes -/

/-- The summands of the complex of a crossing. -/
theorem exists_bracket_summand {c : ComplexShape ℤ} {δ : ℤ} (hδ : c.Rel 0 δ) (hδ0 : δ ≠ 0)
    (ov : Bool) :
    ∃ f : Bool → ComplexSummand (crossingHole ℚ hδ ov), Function.Bijective f ∧
      ∀ b, ((f b).1 : ℤ) = (if b then δ else 0) ∧
        ((crossingHole ℚ hδ ov).X (f b).1).X (f b).2 =
          ShiftedDotted.of ℚ (crossingSmoothing ov b) (if b then 1 else 0) := by
  have hX : ∀ b : Bool, (crossingHole ℚ hδ ov).X (if b then δ else 0) =
      (Mat_.embedding (ShiftedDotted ℚ 4)).obj
        (ShiftedDotted.of ℚ (crossingSmoothing ov b) (if b then 1 else 0)) := by
    intro b
    cases b
    · exact dif_pos rfl
    · simp [crossingHole, HomologicalComplex.double, hδ0]
  have key : ∀ (M : Mat_ (ShiftedDotted ℚ 4)) (Y : ShiftedDotted ℚ 4),
      M = (Mat_.embedding (ShiftedDotted ℚ 4)).obj Y →
        ∃ i : M.ι, M.X i = Y ∧ ∀ i', i' = i := by
    rintro M Y rfl
    exact ⟨PUnit.unit, rfl, fun _ => rfl⟩
  choose g hg hu using fun b => key _ _ (hX b)
  refine ⟨fun b => ⟨⟨_, not_isZero_of_summand (g b)⟩, g b⟩, ⟨fun b b' h => ?_, ?_⟩,
    fun b => ⟨rfl, hg b⟩⟩
  · have h' := congrArg (fun x : ComplexSummand (crossingHole ℚ hδ ov) => (x.1 : ℤ)) h
    cases b <;> cases b' <;> simp_all
  · rintro ⟨⟨p, hp⟩, i⟩
    have h01 : p = 0 ∨ p = δ := by
      by_contra h
      exact hp (HomologicalComplex.isZero_double_X _ _ p (fun h' => h (Or.inl h'))
        fun h' => h (Or.inr h'))
    rcases h01 with rfl | rfl
    · exact ⟨false, congrArg (Sigma.mk _) (hu false i).symm⟩
    · exact ⟨true, congrArg (Sigma.mk _) (hu true i).symm⟩

/-- The summand of the complex of a smoothing. -/
theorem exists_diagramComplex_summand (c : ComplexShape ℤ) {k : ℕ} (O : Smoothing k) :
    ∃ z : ComplexSummand (diagramComplex ℚ c O), (z.1 : ℤ) = 0 ∧
      ((diagramComplex ℚ c O).X z.1).X z.2 = ShiftedDotted.of ℚ O 0 ∧
      ∀ y, y = z := by
  obtain ⟨⟨p, i⟩, hp, hX, hu⟩ := diagramComplex_summands (R := ℚ) c O
  refine ⟨⟨⟨p, not_isZero_of_summand i⟩, i⟩, hp, hX, ?_⟩
  rintro ⟨⟨q, hq⟩, i'⟩
  have h := hu ⟨q, i'⟩
  rw [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

theorem boundedAbove_diagramComplex {c : ComplexShape ℤ} {k : ℕ} (O : Smoothing k) :
    boundedAbove (diagramComplex ℚ c O) :=
  ⟨0, fun p hp => HomologicalComplex.isZero_single_obj_X _ 0 _ p hp.ne'⟩

/-- The smoothing in each hole of a cut cable given by a state of the crossings and tangles for
the boxes. -/
def slots {k : ℕ} (Q : PD) {n : Fin k → ℕ} (s : Q.State) (O : ∀ j, Smoothing (n j + n j)) :
    ∀ i : Fin Q.numCrossings ⊕ₗ Fin k, Smoothing (ArcDiagram.cutSizes (fun _ => 4) n i)
  | Sum.inl c => crossingSmoothing (Q.oddOver c) (s c)
  | Sum.inr j => O j

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) (O : ∀ j, Smoothing (n j + n j))

/-- The number of `1`-smoothings of a state. -/
def weight {Q : PD} (s : Q.State) : ℕ := (Finset.univ.filter fun c => s c = true).card

/-- The number of enhanced states of quantum degree `j` over the states with `r` many
`1`-smoothings. -/
def enhancedCount (r j : ℤ) : ℕ :=
  ∑ s ∈ (Finset.univ.filter fun s : (P.cable (colourMult e n)).State => (weight s : ℤ) = r),
    (Finset.univ.filter fun T :
        Finset ((cutCable e n hn cut).smoothing (slots _ s O)).Loop =>
      (((cutCable e n hn cut).smoothing (slots _ s O)).loopCount : ℤ) - 2 * T.card =
        j - weight s).card

/-- The enhanced states are counted by the numbers of circles of the states: a state with `L` many
circles has `L.choose t` enhancements by `t` circles. -/
theorem enhancedCount_eq (r j : ℤ) : enhancedCount e n hn cut O r j =
    ∑ s ∈ (Finset.univ.filter fun s : (P.cable (colourMult e n)).State => (weight s : ℤ) = r),
      evalNat (circleCount (cutHoles _ k) (cutCable e n hn cut) (slots _ s O)
          fun i => (slots _ s O i).loopCount) fun L =>
        ∑ t ∈ Finset.range (L + 1), if (L : ℤ) - 2 * t = j - weight s then L.choose t else 0 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [evalNat_eq, ← loopCount_cut, Finset.card_filter, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card fun t => if (((cutCable e n hn cut).smoothing
      (slots _ s O)).loopCount : ℤ) - 2 * t = j - weight s then 1 else 0]
  exact Finset.sum_congr rfl fun t _ => by
    rw [smul_eq_mul, mul_ite, mul_one, mul_zero]
    rfl

/-- The formal complex with the tangles `O` in the boxes. -/
noncomputable def stateComplex {c : ComplexShape ℤ} (hc : StepsByOne c) {δ : ℤ}
    (hδ : c.Rel 0 δ) : HomologicalComplex (Mat_ (ShiftedDotted ℚ 0)) c :=
  cableBoxComplex e n hn cut hc hδ (fun j => diagramComplex ℚ c (O j))
    fun j => boundedAbove_diagramComplex (O j)

variable {c : ComplexShape ℤ} (hc : StepsByOne c) {δ : ℤ} (hδ : c.Rel 0 δ)

/-- The summands in degree `δ * r` are the states with `r` many `1`-smoothings, and the summand of a
state is its circles shifted by that number. -/
theorem exists_summands (hδ0 : δ ≠ 0) (r : ℤ) :
    ∃ E : {s : (P.cable (colourMult e n)).State // (weight s : ℤ) = r} ≃
        ((stateComplex e n hn cut O hc hδ).X (δ * r)).ι,
      ∀ s, ((stateComplex e n hn cut O hc hδ).X (δ * r)).X (E s) =
        ShiftedDotted.of ℚ ((cutCable e n hn cut).smoothing (slots _ s.1 O))
          (weight s.1) := by
  classical
  let Q := P.cable (colourMult e n)
  let C := fun j => diagramComplex ℚ c (O j)
  choose f hf hf' using fun v => exists_bracket_summand hδ hδ0 (Q.oddOver v)
  choose z hz hz' hzu using fun j => exists_diagramComplex_summand c (O j)
  let pick : Q.State → ∀ i, ComplexSummand (cableHoles ℚ Q n hδ C i) := fun s i =>
    match i with
    | Sum.inl v => f v (s v)
    | Sum.inr j => z j
  let m : Q.State → Fin Q.numCrossings ⊕ₗ Fin k → ℤ := fun s i =>
    match i with
    | Sum.inl v => if s v then 1 else 0
    | Sum.inr _ => 0
  have hm : ∀ s i, ((pick s i).1 : ℤ) = δ * m s i := by
    intro s i
    rcases i with v | j
    · refine (hf' v (s v)).1.trans ?_
      show _ = δ * (if s v then (1 : ℤ) else 0)
      split_ifs <;> simp
    · exact (hz j).trans (mul_zero δ).symm
  have hsum : ∀ s, ∑ i, m s i = (weight s : ℤ) := by
    intro s
    refine ((Equiv.sum_comp toLex (m s)).symm.trans (Fintype.sum_sum_type _)).trans ?_
    rw [show ∑ j : Fin k, m s (toLex (Sum.inr j)) = 0 from Finset.sum_eq_zero fun j _ => rfl,
      add_zero, weight, Finset.natCast_card_filter]
    rfl
  have hinj : Function.Injective pick := fun s s' h =>
    funext fun v => (hf v).1 (congrFun h (toLex (Sum.inl v)))
  have hsurj : ∀ x, ∃ s, pick s = x := by
    intro x
    choose s hs using fun v => (hf v).2 (x (toLex (Sum.inl v)))
    refine ⟨s, funext fun i => ?_⟩
    rcases i with v | j
    · exact hs v
    · exact (hzu j _).symm
  have htot : ∀ s, ∑ i, ((pick s i).1 : ℤ) = δ * (weight s : ℤ) := fun s =>
    ((Finset.sum_congr rfl fun i _ => hm s i).trans (Finset.mul_sum _ _ _).symm).trans
      (congrArg (δ * ·) (hsum s))
  let E : {s : Q.State // (weight s : ℤ) = r} → AboveIndex (cableHoles ℚ Q n hδ C) (δ * r) :=
      fun s =>
    ⟨pick s.1, (htot s.1).trans (congrArg (δ * ·) s.2)⟩
  have hE : Function.Bijective E := by
    refine ⟨fun s s' h => Subtype.ext (hinj (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨s, hs⟩ := hsurj x.1
    exact ⟨⟨s, mul_left_cancel₀ hδ0 ((htot s).symm.trans (hs ▸ x.2))⟩, Subtype.ext hs⟩
  refine ⟨Equiv.ofBijective E hE, fun s => ?_⟩
  change ((cutCable e n hn cut).shiftedDotOp (isDrawable_cutCable e n hn cut)).obj
    (fun i => ((cableHoles ℚ Q n hδ C i).X (pick s.1 i).1).X (pick s.1 i).2) = _
  have hobj : (fun i => ((cableHoles ℚ Q n hδ C i).X (pick s.1 i).1).X (pick s.1 i).2) =
      fun i => ShiftedDotted.of ℚ (slots Q s.1 O i) (m s.1 i) := by
    funext i
    rcases i with v | j
    · exact (hf' v (s.1 v)).2
    · exact hz' j
  rw [hobj]
  exact congrArg (ShiftedDotted.of ℚ _) (hsum s.1)

/-- The part of quantum degree `j` of the chain object in degree `δ * r`. -/
noncomputable def chainPart (r j : ℤ) : ModuleCat.{0} ℚ :=
  haveI : Limits.HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  (Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j)).obj
      ((stateComplex e n hn cut O hc hδ).X (δ * r))

/-- Its dimension counts the enhanced states of these degrees. -/
theorem finrank_chainPart (hδ0 : δ ≠ 0) (r j : ℤ) :
    Module.Finite ℚ (chainPart e n hn cut O hc hδ r j) ∧
      Module.finrank ℚ (chainPart e n hn cut O hc hδ r j) = enhancedCount e n hn cut O r j := by
  classical
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  let M := (stateComplex e n hn cut O hc hδ).X (δ * r)
  have : ∀ i, Module.Finite ℚ ((ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j).obj (M.X i)) :=
      fun i =>
    Module.Finite.of_basis (ShiftedDotted.closedHomBasis ℚ j (M.X i))
  have i₀ : chainPart e n hn cut O hc hδ r j ≅
      ModuleCat.of ℚ (∀ i, (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j).obj (M.X i)) :=
    ModuleCat.biproductIsoPi _
  refine ⟨Module.Finite.equiv i₀.toLinearEquiv.symm, ?_⟩
  rw [i₀.toLinearEquiv.finrank_eq]
  refine (Module.finrank_pi_fintype ℚ).trans ?_
  obtain ⟨E, hE⟩ := exists_summands e n hn cut O hc hδ hδ0 r
  rw [← E.sum_comp, enhancedCount, Finset.sum_subtype _ (p := fun s => (weight s : ℤ) = r)
    (fun s => by simp)]
  refine Fintype.sum_congr _ _ fun s => ?_
  rw [hE]
  refine (Module.finrank_eq_card_basis (ShiftedDotted.closedHomBasis ℚ j _)).trans ?_
  rw [← Fintype.card_subtype]
  rfl

theorem isZero_chainPart (hδ0 : δ ≠ 0) {r j : ℤ} (h : enhancedCount e n hn cut O r j = 0) :
    Limits.IsZero (chainPart e n hn cut O hc hδ r j) := by
  obtain ⟨hfin, hr⟩ := finrank_chainPart e n hn cut O hc hδ hδ0 r j
  have : Subsingleton (chainPart e n hn cut O hc hδ r j) :=
    Module.finrank_zero_iff.1 (hr.trans h)
  exact ModuleCat.isZero_of_subsingleton _

/-- Where the two neighbouring terms vanish the homology has the dimension of the term. -/
theorem finrank_homologyPart (hδ0 : δ ≠ 0) (idx : ℤ → ℤ) (hidx : ∀ r, idx r = δ * r)
    (i j r q : ℤ) (m : ℕ) (hr : i + cableNumNegative P o (colourMult e n) = r)
    (hq : j - cableNumPositive P o (colourMult e n) +
      2 * cableNumNegative P o (colourMult e n) = q)
    (hm : enhancedCount e n hn cut O r q = m)
    (h₁ : enhancedCount e n hn cut O (r - 1) q = 0)
    (h₂ : enhancedCount e n hn cut O (r + 1) q = 0) :
    Module.finrank ℚ (homologyPart (o := o) e n (cableBoxComplex e n hn cut hc hδ
        (fun j => diagramComplex ℚ c (O j)) fun j => boundedAbove_diagramComplex (O j))
      idx i j) = m := by
  subst hr hq hm
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  set q := j - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n)
  set r := i + cableNumNegative P o (colourMult e n)
  let K := ((Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval q)).mapHomologicalComplex
      c).obj
    (stateComplex e n hn cut O hc hδ)
  have hrel : ∀ t, c.Rel (δ * t) (δ * (t + 1)) := by
    intro t
    rcases hc with rfl | rfl <;> simp at hδ
    · subst hδ
      simp
    · obtain rfl : δ = -1 := by omega
      simp
  have z₁ : Limits.IsZero (K.X (c.prev (δ * r))) := by
    have h := hrel (r - 1)
    rw [sub_add_cancel] at h
    rw [c.prev_eq' h]
    exact isZero_chainPart e n hn cut O hc hδ hδ0 h₁
  have z₂ : Limits.IsZero (K.X (c.next (δ * r))) := by
    rw [c.next_eq' (hrel r)]
    exact isZero_chainPart e n hn cut O hc hδ hδ0 h₂
  let i₁ : (K.sc (δ * r)).homology ≅ (K.sc (δ * r)).X₂ :=
    (ShortComplex.HomologyData.ofZeros (K.sc (δ * r)) (z₁.eq_of_src _ _)
      (z₂.eq_of_tgt _ _)).left.homologyIso
  change Module.finrank ℚ (K.homology (idx r)) = _
  rw [hidx r]
  exact i₁.toLinearEquiv.finrank_eq.trans (finrank_chainPart e n hn cut O hc hδ hδ0 r q).2

/-- The same with rising differentials. -/
theorem finrank_boxedHomology_eq (i j r q : ℤ) (m : ℕ)
    (hr : i + cableNumNegative P o (colourMult e n) = r)
    (hq : j - cableNumPositive P o (colourMult e n) +
      2 * cableNumNegative P o (colourMult e n) = q)
    (hm : enhancedCount e n hn cut O r q = m)
    (h₁ : enhancedCount e n hn cut O (r - 1) q = 0)
    (h₂ : enhancedCount e n hn cut O (r + 1) q = 0) :
    Module.finrank ℚ (boxedHomology e n hn cut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (O j))
        (fun j => boundedAbove_diagramComplex (O j)) i j) = m :=
  finrank_homologyPart e n hn cut O (Or.inl rfl) _ one_ne_zero id (fun r => (one_mul r).symm)
    i j r q m hr hq hm h₁ h₂

/-! ### Colour one: the circle and the kinks -/

/-- One strand. -/
def strand : ∀ j : Fin 1, Smoothing ((fun _ => 1 : Fin 1 → ℕ) j + (fun _ => 1 : Fin 1 → ℕ) j) :=
  fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1)

/-- The one component of the circle. -/
def circleComponents : (unlink 1).Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := Sum.inr ⟨0, Nat.one_pos⟩
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => d.1.elim0
    | Sum.inr i => congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 i.isLt).symm)
  right_inv _ := Subsingleton.elim _ _

/-- Nothing to choose on the circle. -/
def circleCut : (unlink 1).CutPoints (unlinkOrientation 1 fun _ => true) where
  dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  mk_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  out_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim

/-- The numbering of the component of a diagram whose component through a dart is the only one. -/
def oneComponent (P : PD) (d₀ : P.Dart) (h : ∀ d, P.componentOf d = P.componentOf d₀)
    (hl : P.loops = 0) : P.Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := P.componentOf d₀
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => (h d).symm
    | Sum.inr i => (Fin.cast hl i).elim0
  right_inv _ := Subsingleton.elim _ _

/-- A cut at a dart of such a diagram. -/
def oneCut (P : PD) (o : P.Orientation) (d₀ : P.Dart)
    (h : ∀ d, P.componentOf d = P.componentOf d₀) (ho : o.out d₀ = true) : P.CutPoints o where
  dart _ := d₀
  mk_dart q := Quotient.inductionOn q fun d => (Sum.inl_injective (h d)).symm
  out_dart _ := ho

/-- The kink numbered and cut. -/
def kinkEquiv : kink.Component ≃ Fin 1 :=
  oneComponent kink (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) rfl

/-- The cut of the positive kink. -/
def kinkCut : kink.CutPoints Example.kinkOrientation :=
  oneCut kink Example.kinkOrientation (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) (by decide)

/-- The negative kink numbered. -/
def kinkNegEquiv : kinkNeg.Component ≃ Fin 1 :=
  oneComponent kinkNeg (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) rfl

/-- The cut of the negative kink. -/
def kinkNegCut : kinkNeg.CutPoints kinkNegOrientation :=
  oneCut kinkNeg kinkNegOrientation (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) (by decide)

/-- The positive kink of colour one has rank one in bidegree `(0, -1)`. -/
theorem finrank_kink :
    Module.finrank ℚ (boxedHomology kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut
      (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
      (fun j => boundedAbove_diagramComplex (strand j)) 0 (-1)) = 1 :=
  finrank_boxedHomology_eq _ _ _ _ strand 0 (-1) 0 (-2) 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The negative kink of colour one has rank one in bidegree `(0, 1)`. -/
theorem finrank_boxedHomology_kinkNeg :
    Module.finrank ℚ (boxedHomology kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkNegCut
      (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
      (fun j => boundedAbove_diagramComplex (strand j)) 0 1) = 1 :=
  finrank_boxedHomology_eq _ _ _ _ strand 0 1 1 3 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The circle of colour one has rank one in the bidegrees `(0, 1)` and `(0, -1)` and rank zero
in `(0, 0)` and in `(1, 1)`. -/
theorem finrank_circle :
    Module.finrank ℚ (boxedHomology circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
        (fun j => boundedAbove_diagramComplex (strand j)) 0 1) = 1 ∧
      Module.finrank ℚ (boxedHomology circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
        (fun j => boundedAbove_diagramComplex (strand j)) 0 (-1)) = 1 ∧
      Module.finrank ℚ (boxedHomology circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
        (fun j => boundedAbove_diagramComplex (strand j)) 0 0) = 0 :=
  ⟨finrank_boxedHomology_eq _ _ _ _ strand 0 1 0 1 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finrank_boxedHomology_eq _ _ _ _ strand 0 (-1) 0 (-1) 1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finrank_boxedHomology_eq _ _ _ _ strand 0 0 0 0 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The formal complex of the positive kink of colour one: the two circles of the oriented
smoothing in degree `0`, one circle shifted up by one in degree `1`. -/
theorem enhancedCount_kink :
    enhancedCount kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut strand 0 2 = 1 ∧
      enhancedCount kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut strand 0 0 = 2 ∧
      enhancedCount kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut strand 1 2 = 1 ∧
      enhancedCount kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut strand 1 (-2) = 0 := by
  decide +kernel

/-- The strand is a categorified projector of colour one. -/
theorem strand_projector {c : ComplexShape ℤ} (hc : StepsByOne c) (j : Fin 1) :
    IsCategorifiedProjector (R := ℚ) (n := 1) hc
      (diagramComplex ℚ c (strand j)) :=
    { isZero_of_pos := fun p hp => HomologicalComplex.isZero_single_obj_X _ 0 _ p hp.ne'
      subsingleton_zero := by
        obtain ⟨x, -, -, hx⟩ := diagramComplex_summands (R := ℚ) c (strand j)
        exact ⟨fun a b =>
          eq_of_heq (Sigma.mk.inj ((hx ⟨0, a⟩).trans (hx ⟨0, b⟩).symm)).2⟩
      exists_identity := by
        obtain ⟨x, h0, hX, hx⟩ := diagramComplex_summands (R := ℚ) c (strand j)
        refine ⟨x, h0, congrArg ShiftedDotted.shift hX, ?_, fun y hy => absurd (hx y) hy⟩
        rw [hX]
        exact UniversalProjectorSanity.isIdentityTangle_id 0
      shift_nonneg := fun _ y => by
        obtain ⟨x, -, hX, hx⟩ := diagramComplex_summands (R := ℚ) c (strand j)
        obtain rfl : y = x := hx y
        exact (congrArg ShiftedDotted.shift hX).ge
      shift_nonpos := fun _ y => by
        obtain ⟨x, -, hX, hx⟩ := diagramComplex_summands (R := ℚ) c (strand j)
        obtain rfl : y = x := hx y
        exact (congrArg ShiftedDotted.shift hX).le
      cap_contractible := fun i h => absurd h (by omega)
      cup_contractible := fun i h => absurd h (by omega) }

/-- So it is a model of the projector of colour one. -/
theorem exists_projector_strand {c : ComplexShape ℤ} (hc : StepsByOne c) (j : Fin 1) :
    ∃ Q, IsCategorifiedProjector hc Q ∧
      Nonempty (HomotopyEquiv (diagramComplex ℚ c (strand j)) Q) :=
  ⟨_, strand_projector hc j, ⟨HomotopyEquiv.refl _⟩⟩

/-! ### Boxes and projectors -/

section Boxes

variable {R : Type} [CommRing R]

/-- Homotopy equivalent boxes give homotopy equivalent complexes. -/
theorem nonempty_homotopyEquiv_cableBoxComplex {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    {c : ComplexShape ℤ} (hc : StepsByOne c) {δ : ℤ} (hδ : c.Rel 0 δ)
    {C C' : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c}
    (hC : ∀ j, boundedAbove (C j)) (hC' : ∀ j, boundedAbove (C' j))
    (h : ∀ j, Nonempty (HomotopyEquiv (C j) (C' j))) :
    Nonempty (HomotopyEquiv (cableBoxComplex e n hn cut hc hδ C hC)
      (cableBoxComplex e n hn cut hc hδ C' hC')) :=
  nonempty_homotopyEquiv_boundedAboveOperation _ _
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable e n hn cut)) hc fun
    | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
    | Sum.inr j => h j

/-- **The coloured complex holds projectors, and which models does not matter**, in either
convention: any complexes that are projectors up to homotopy equivalence, put into the boxes, give
a complex equivalent to it. -/
theorem nonempty_homotopyEquiv_colouredComplex {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    {c : ComplexShape ℤ} (hc : StepsByOne c)
    {C : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c}
    (hb : ∀ j, boundedAbove (C j))
    (hC : ∀ j, ∃ Q, IsCategorifiedProjector hc Q ∧ Nonempty (HomotopyEquiv (C j) Q)) :
    Nonempty (HomotopyEquiv (cableBoxComplex e n hn cut hc (rel_next_of_stepsByOne hc 0) C hb)
      (colouredComplex R e n hn cut hc)) :=
  nonempty_homotopyEquiv_cableBoxComplex e n hn cut hc _ hb
      (fun j => boundedAbove_categorifiedProjector R hc (n j)) fun j => by
    obtain ⟨Q, hQ, ⟨f⟩⟩ := hC j
    obtain ⟨g⟩ := hQ.nonempty_homotopyEquiv
      (isCategorifiedProjector_categorifiedProjector R hc (n j))
    exact ⟨f.trans g⟩

/-- **One box stands for projectors all along a component**: two projectors on a band, one after
the other, give the complex with one. -/
theorem nonempty_homotopyEquiv_colouredComplex_stack {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    {c : ComplexShape ℤ} (hc : StepsByOne c)
    (C : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c)
    (hC : ∀ j, IsCategorifiedProjector hc (C j))
    (hb : ∀ j, boundedAbove (stackComplex hc (C j) (C j) (hC j).boundedAbove (hC j).boundedAbove)) :
    Nonempty (HomotopyEquiv
      (cableBoxComplex e n hn cut hc (rel_next_of_stepsByOne hc 0)
        (fun j => stackComplex hc (C j) (C j) (hC j).boundedAbove (hC j).boundedAbove) hb)
      (colouredComplex R e n hn cut hc)) :=
  nonempty_homotopyEquiv_colouredComplex e n hn cut hc hb
    fun j => ⟨C j, hC j, (hC j).idempotent⟩

/-! ### A component without crossings -/

/-- The closure of a tangle with `n` points below and `n` above: an arc around the annulus joins
every point below to the point above it. -/
def closureArcs (n : ℕ) : ArcDiagram (Fin 1) (fun _ => n + n) 0 where
  pair
    | Sum.inl q => q.elim0
    | Sum.inr ⟨i, q⟩ => Sum.inr ⟨i, q.rev⟩
  pair_pair
    | Sum.inl q => q.elim0
    | Sum.inr ⟨i, q⟩ => congrArg (fun q : Fin (n + n) =>
        (Sum.inr ⟨i, q⟩ : ArcEnd (Fin 1) (fun _ => n + n) 0)) (Fin.rev_rev q)
  pair_ne
    | Sum.inl q => q.elim0
    | Sum.inr ⟨i, (q : Fin (n + n))⟩ => fun h => by
        have h' : (q.rev : ℕ) = q :=
          congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
        have := q.isLt
        rw [Fin.val_rev] at h'
        omega
  loops := 0

/-- The circle cabled has no crossing, so its cut cable has the box and no other hole. -/
def circleHole (n : ℕ) : Fin 1 ≃
    Fin ((unlink 1).cable (colourMult circleComponents fun _ => n)).numCrossings ⊕ₗ Fin 1 where
  toFun j := toLex (Sum.inr j)
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv
    | Sum.inl x =>
      ((unlink 1).cableTriple (colourMult circleComponents fun _ => n) x).1.elim0
    | Sum.inr j => congrArg (fun j => toLex (Sum.inr j)) (Subsingleton.elim 0 j)

/-- The circle of colour `n` cut open is the closure of its box. -/
theorem closureArcs_eq (n : ℕ) (hn : 0 < n) :
    closureArcs n = (cutCable circleComponents (fun _ => n) (fun _ => hn) circleCut).reindex
      (circleHole n).symm := by
  refine ArcDiagram.ext ?_ rfl
  rintro (q | ⟨i, q⟩)
  · exact q.elim0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (congrArg (ArcDiagram.reindexEnd (circleHole n).symm)
      (cutCable_pair_box_none (e := circleComponents) (n := fun _ => n) (hn := fun _ => hn)
        (cut := circleCut) (j := 0) (l := ⟨0, Nat.one_pos⟩) rfl q)).symm

theorem isDrawable_closureArcs (n : ℕ) (hn : 0 < n) : (closureArcs n).IsDrawable := by
  rw [closureArcs_eq n hn]
  exact (ArcDiagram.isDrawable_reindex (circleHole n).symm _).2 (isDrawable_cutCable _ _ _ _)

/-- **A component without crossings carries its projector**: the complex of the circle of colour `n`
is the closure of the categorified projector on `n` strands. -/
theorem nonempty_colouredComplex_circle_iso (n : ℕ) (hn : 0 < n) {c : ComplexShape ℤ}
    (hc : StepsByOne c) :
    Nonempty (colouredComplex R circleComponents (fun _ => n) (fun _ => hn) circleCut hc ≅
      (closureArcs n).aboveComplexOp (isDrawable_closureArcs n hn) hc
        (fun _ => categorifiedProjector R hc n)
        fun _ => boundedAbove_categorifiedProjector R hc n) :=
  ArcDiagram.nonempty_boundedAboveOperation_reindexHoles (R := R) (circleHole n)
    (cutCable circleComponents (fun _ => n) (fun _ => hn) circleCut)
    (isDrawable_cutCable _ _ _ _) (closureArcs n) (isDrawable_closureArcs n hn)
    (closureArcs_eq n hn) hc
    (cableHoles R _ (fun _ => n) (rel_next_of_stepsByOne hc 0)
      fun _ => categorifiedProjector R hc n)
    (boundedAbove_cableHoles R _ _ _ fun _ => boundedAbove_categorifiedProjector R hc n)

/-- Homotopy equivalent complexes of circles have the same homology. -/
theorem nonempty_homologyPart_iso {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) {c : ComplexShape ℤ}
    {K K' : HomologicalComplex (Mat_ (ShiftedDotted R 0)) c} (E : HomotopyEquiv K K')
    (idx : ℤ → ℤ) (i j : ℤ) :
    Nonempty (homologyPart (o := o) e n K idx i j ≅ homologyPart (o := o) e n K' idx i j) :=
  haveI : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  ⟨((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval
    (j - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n)))
      ).mapHomotopyEquiv E).toHomologyIso _⟩

/-- **The coloured homology does not depend on the models** of the projectors, in either
convention. -/
theorem nonempty_colouredHomology_iso {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    {c : ComplexShape ℤ} (hc : StepsByOne c)
    {C : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c}
    (hb : ∀ j, boundedAbove (C j))
    (hC : ∀ j, ∃ Q, IsCategorifiedProjector hc Q ∧ Nonempty (HomotopyEquiv (C j) Q))
    (i j : ℤ) :
    Nonempty (homologyPart (o := o) e n
        (cableBoxComplex e n hn cut hc (rel_next_of_stepsByOne hc 0) C hb) (c.next 0 * ·) i j ≅
      colouredHomology R e n hn cut hc i j) :=
  have ⟨E⟩ := nonempty_homotopyEquiv_colouredComplex e n hn cut hc hb hC
  nonempty_homologyPart_iso e n E _ i j

end Boxes

/-- With rising differentials it has the dimension of the homology with any models in the
boxes. -/
theorem finrank_colouredHomology_up {P : PD} {o : P.Orientation} {k : ℕ}
    {e : P.Component ≃ Fin k} {n : Fin k → ℕ} {hn : ∀ i, 0 < n i} {cut : P.CutPoints o}
    {hc : StepsByOne (ComplexShape.up ℤ)}
    {C : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ}
    (hb : ∀ j, boundedAbove (C j))
    (hC : ∀ j, ∃ Q, IsCategorifiedProjector hc Q ∧ Nonempty (HomotopyEquiv (C j) Q)) (i j : ℤ) :
    Module.finrank ℚ (colouredHomology ℚ e n hn cut hc i j) =
      Module.finrank ℚ (boxedHomology e n hn cut C hb i j) := by
  obtain ⟨φ⟩ := nonempty_boxedHomology_iso (hn := hn) e cut hb
    (fun l => boundedAbove_categorifiedProjector ℚ hc (n l)) (fun l => by
      obtain ⟨Q, hQ, ⟨f⟩⟩ := hC l
      obtain ⟨g⟩ := hQ.nonempty_homotopyEquiv
        (isCategorifiedProjector_categorifiedProjector ℚ hc (n l))
      exact ⟨f.trans g⟩) i j
  exact (eqToIso (colouredHomology_up e n hn cut hc i j) ≪≫ φ.symm).toLinearEquiv.finrank_eq

/-- With falling differentials and the strand in the box, which at colour one is a model, it has
the dimension of the homology with the strand. -/
theorem finrank_colouredHomology_strand {P : PD} {o : P.Orientation}
    (e : P.Component ≃ Fin 1) (cut : P.CutPoints o) (i j : ℤ) :
    Module.finrank ℚ (colouredHomology ℚ e (fun _ => 1) (fun _ => Nat.one_pos) cut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j) =
      Module.finrank ℚ (homologyPart (o := o) e (fun _ => 1)
        (cableBoxComplex e (fun _ => 1) (fun _ => Nat.one_pos) cut (Or.inr rfl)
          (rel_next_of_stepsByOne (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) 0)
          (fun j => diagramComplex ℚ (ComplexShape.down ℤ) (strand j))
          fun j => boundedAbove_diagramComplex (strand j))
        ((ComplexShape.down ℤ).next 0 * ·) i j) :=
  (nonempty_colouredHomology_iso e _ _ cut _
    (fun j => boundedAbove_diagramComplex (strand j)) (exists_projector_strand _) i
      j).some.toLinearEquiv.finrank_eq.symm

/-- **Coloured Khovanov homology of colour one**: the unknot has rank one in `(0, 1)` and
`(0, -1)` and none in `(0, 0)`; the positive kink has rank one in `(0, -1)` and the negative kink
in `(0, 1)`. -/
theorem finrank_colour_one :
    Module.finrank ℚ (colouredHomology ℚ circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (c := ComplexShape.up ℤ) (Or.inl rfl) 0 1) = 1 ∧
      Module.finrank ℚ (colouredHomology ℚ circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (c := ComplexShape.up ℤ) (Or.inl rfl) 0 (-1)) = 1 ∧
      Module.finrank ℚ (colouredHomology ℚ circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (c := ComplexShape.up ℤ) (Or.inl rfl) 0 0) = 0 ∧
      Module.finrank ℚ (colouredHomology ℚ kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos)
        kinkCut (c := ComplexShape.up ℤ) (Or.inl rfl) 0 (-1)) = 1 ∧
      Module.finrank ℚ (colouredHomology ℚ kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos)
        kinkNegCut (c := ComplexShape.up ℤ) (Or.inl rfl) 0 1) = 1 :=
  ⟨(finrank_colouredHomology_up _ (exists_projector_strand _) _ _).trans finrank_circle.1,
    (finrank_colouredHomology_up _ (exists_projector_strand _) _ _).trans finrank_circle.2.1,
    (finrank_colouredHomology_up _ (exists_projector_strand _) _ _).trans finrank_circle.2.2,
    (finrank_colouredHomology_up _ (exists_projector_strand _) _ _).trans finrank_kink,
    (finrank_colouredHomology_up _ (exists_projector_strand _) _ _).trans
      finrank_boxedHomology_kinkNeg⟩

/-- **The mirror image and the shifts**: the negative kink of colour one has rank one in bidegree
`(0, 1)`, with the strand in its box and with the projector. -/
theorem finrank_kinkNeg :
    Module.finrank ℚ (boxedHomology kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkNegCut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
        (fun j => boundedAbove_diagramComplex (strand j)) 0 1) = 1 ∧
      Module.finrank ℚ (colouredHomology ℚ kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos)
        kinkNegCut (c := ComplexShape.up ℤ) (Or.inl rfl) 0 1) = 1 :=
  ⟨finrank_boxedHomology_kinkNeg, finrank_colour_one.2.2.2.2⟩

/-- **Cooper–Krushkal's convention**: with falling differentials the negative kink of colour one
has rank one in `(0, 1)`. -/
theorem finrank_kinkNeg_falling :
    Module.finrank ℚ (colouredHomology ℚ kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos)
        kinkNegCut (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) 0 1) = 1 := by
  have hd : (ComplexShape.down ℤ).next 0 = -1 := (ComplexShape.down ℤ).next_eq' (by simp)
  exact (finrank_colouredHomology_strand _ _ _ _).trans (finrank_homologyPart _ _ _ _ strand
    (Or.inr rfl) _ (by omega) _ (fun _ => rfl) 0 1 1 3 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- In that convention the unknot of colour one has rank one in `(0, 1)` and none in `(0, 0)`. -/
theorem finrank_circle_falling :
    Module.finrank ℚ (colouredHomology ℚ circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) 0 1) = 1 ∧
      Module.finrank ℚ (colouredHomology ℚ circleComponents (fun _ => 1) (fun _ => Nat.one_pos)
        circleCut (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) 0 0) = 0 := by
  have hd : (ComplexShape.down ℤ).next 0 = -1 := (ComplexShape.down ℤ).next_eq' (by simp)
  exact ⟨(finrank_colouredHomology_strand _ _ _ _).trans (finrank_homologyPart _ _ _ _ strand
      (Or.inr rfl) _ (by omega) _ (fun _ => rfl) 0 1 0 1 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    (finrank_colouredHomology_strand _ _ _ _).trans (finrank_homologyPart _ _ _ _ strand
      (Or.inr rfl) _ (by omega) _ (fun _ => rfl) 0 0 0 0 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩

/-- The cable of the kink of colour one, directed as the kink. -/
def kinkCableOrientation : (kink.cable (colourMult kinkEquiv fun _ => 1)).Orientation where
  out x := Example.kinkOrientation.out
    ((kink.cableTriple (colourMult kinkEquiv fun _ => 1) x.1).1, x.2)
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- **The differential cancels**: the positive kink has chains but no homology in `(0, 3)`. -/
theorem finrank_kink_cancel :
    enhancedCount kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut strand 0 2 = 1 ∧
      Module.finrank ℚ (boxedHomology kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (strand j))
        (fun j => boundedAbove_diagramComplex (strand j)) 0 3) = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨φ⟩ := nonempty_colouredHomology_curlPow_zero_linearEquiv kinkEquiv (fun _ => 1)
    (fun _ => Nat.one_pos) kinkCut kinkCableOrientation (fun _ => rfl) 0 3
  obtain ⟨ψ⟩ := KhovanovB.nonempty_homologyEquiv_of_isoCarrying ℚ (D := kink)
    (D' := kink.cable (colourMult kinkEquiv fun _ => 1)) (o := Example.kinkOrientation)
    (o' := kinkCableOrientation) (by decide +kernel) (by decide) 0 3
  have := (KhovanovB.HomologySanity.homology_kink ℚ).2.2.1
  exact (φ.trans ψ).finrank_eq.trans Module.finrank_zero_of_subsingleton

/-! ### Colour two: the box is read with its strands along the band -/

/-- Two strands. -/
abbrev two : Fin 1 → ℕ := fun _ => 2

/-- Two strands straight through a box. -/
def throughTwo : ∀ j : Fin 1, Smoothing (two j + two j) :=
  fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 2)

/-- Two strands that turn back in a box. -/
def turnTwo : ∀ j : Fin 1, Smoothing (two j + two j) :=
  fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1))

/-- **The circle of colour two**: strands straight through the box close up to two circles, of
ranks one, two and one in the quantum degrees `2`, `0` and `-2`; strands that turn back close up
to one circle. -/
theorem finrank_circle_two :
    Module.finrank ℚ (boxedHomology circleComponents two (fun _ => Nat.two_pos) circleCut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (throughTwo j))
        (fun j => boundedAbove_diagramComplex (throughTwo j)) 0 0) = 2 ∧
      Module.finrank ℚ (boxedHomology circleComponents two (fun _ => Nat.two_pos) circleCut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (throughTwo j))
        (fun j => boundedAbove_diagramComplex (throughTwo j)) 0 2) = 1 ∧
      Module.finrank ℚ (boxedHomology circleComponents two (fun _ => Nat.two_pos) circleCut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (turnTwo j))
        (fun j => boundedAbove_diagramComplex (turnTwo j)) 0 1) = 1 ∧
      Module.finrank ℚ (boxedHomology circleComponents two (fun _ => Nat.two_pos) circleCut
        (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (turnTwo j))
        (fun j => boundedAbove_diagramComplex (turnTwo j)) 0 0) = 0 :=
  ⟨finrank_boxedHomology_eq _ _ _ _ throughTwo 0 0 0 0 2
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finrank_boxedHomology_eq _ _ _ _ throughTwo 0 2 0 2 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finrank_boxedHomology_eq _ _ _ _ turnTwo 0 1 0 1 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    finrank_boxedHomology_eq _ _ _ _ turnTwo 0 0 0 0 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- In the cut kink of colour two the oriented state has four circles when the strands go
straight through the box and three when they turn back. -/
theorem loopCount_kink_two :
    ((cutCable kinkEquiv two (fun _ => Nat.two_pos) kinkCut).smoothing
        (slots _ (fun _ => false) throughTwo)).loopCount = 4 ∧
      ((cutCable kinkEquiv two (fun _ => Nat.two_pos) kinkCut).smoothing
        (slots _ (fun _ => false) turnTwo)).loopCount = 3 := by
  rw [loopCount_cut, loopCount_cut]
  decide +kernel

/-! ### Boxes with differentials and projectors of colour two -/

/-- Two straight strands in degree `-1`, mapped by the identity to two straight strands in degree
`0`: a contractible box with nonzero differential. -/
noncomputable def identityBox :
    ∀ j : Fin 1, CochainComplex (Mat_ (ShiftedDotted ℚ (two j + two j))) ℤ := fun j =>
  HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
    (𝟙 ((Mat_.embedding _).obj (ShiftedDotted.of ℚ (throughTwo j) 0))) (by simp)

theorem boundedAbove_identityBox (j : Fin 1) : boundedAbove (identityBox j) :=
  ⟨0, fun p hp => HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)⟩

/-- The box is contractible. -/
theorem isContractibleComplex_identityBox (j : Fin 1) : IsContractibleComplex (identityBox j) := by
  let E := (Mat_.embedding (ShiftedDotted ℚ (two j + two j))).obj
    (ShiftedDotted.of ℚ (throughTwo j) 0)
  have hr : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  let d := HomologicalComplex.double (c := ComplexShape.up ℤ) (𝟙 E) hr
  let h : ∀ a b, d.X a ⟶ d.X b := fun a b =>
    if hh : a = 0 ∧ b = -1 then
      eqToHom (congrArg d.X hh.1) ≫
        (HomologicalComplex.doubleXIso₁ (𝟙 E) hr (by decide)).hom ≫
        (HomologicalComplex.doubleXIso₀ (𝟙 E) hr).inv ≫ eqToHom (congrArg d.X hh.2.symm)
    else 0
  have hzero : ∀ a b, ¬ (ComplexShape.up ℤ).Rel b a → h a b = 0 := fun a b hab =>
    dif_neg fun hh => hab (by rw [hh.1, hh.2]; exact hr)
  have e : Homotopy.nullHomotopicMap h = 𝟙 d := by
    refine HomologicalComplex.from_double_hom_ext ?_ ?_
    · rw [HomologicalComplex.nullHomotopicMap_f_apply, HomologicalComplex.id_f]
      have h1 : (ComplexShape.up ℤ).next (-1 : ℤ) = 0 := (ComplexShape.up ℤ).next_eq' hr
      rw [h1]
      rw [HomologicalComplex.double_d_eq_zero₁ _ _ _ (-1) (by decide), Limits.comp_zero, add_zero]
      simp [h, d, HomologicalComplex.double_d (hi₀₁ := hr) (h := (by decide : (-1 : ℤ) ≠ 0))]
    · rw [HomologicalComplex.nullHomotopicMap_f_apply, HomologicalComplex.id_f]
      have h1 : (ComplexShape.up ℤ).prev (0 : ℤ) = -1 := (ComplexShape.up ℤ).prev_eq' hr
      rw [h1]
      rw [HomologicalComplex.double_d_eq_zero₀ _ _ (0 : ℤ) _ (by decide), Limits.zero_comp,
        zero_add]
      simp [h, d, HomologicalComplex.double_d (hi₀₁ := hr) (h := (by decide : (-1 : ℤ) ≠ 0))]
  exact ⟨(Homotopy.ofEq e.symm).trans (Homotopy.nullHomotopy h hzero)⟩

section Contractible

/-- **Contractible boxes give a contractible complex.** -/
theorem isContractibleComplex_cutCableComplex {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ)
    (hC : ∀ j, boundedAbove (C j)) (hk : 0 < k) (h : ∀ j, IsContractibleComplex (C j)) :
    IsContractibleComplex (cutCableComplex e n hn cut C hC) := by
  let Z : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ := fun j =>
    { X := fun _ => ⟨Fin 0, Fin.elim0⟩
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp }
  have hz : ∀ j p, Limits.IsZero ((Z j).X p) := fun j p =>
    haveI : IsEmpty ((Z j).X p).ι := inferInstanceAs (IsEmpty (Fin 0))
    isZero_mat_of_isEmpty _
  have hZ : ∀ j, boundedAbove (Z j) := fun j => ⟨0, fun p _ => hz j p⟩
  obtain ⟨E⟩ := nonempty_homotopyEquiv_cutCableComplex e n hn cut hC hZ fun j =>
    nonempty_homotopyEquiv_of_isContractibleOn_univ
      (HomologicalComplex.IsContractibleOn.of_homotopy (h j).some _)
      (HomologicalComplex.IsContractibleOn.of_isZero fun p _ => hz j p)
  have h0 : (cutCableComplex e n hn cut Z hZ).IsContractibleOn Set.univ :=
    HomologicalComplex.IsContractibleOn.of_isZero fun r _ =>
      haveI : IsEmpty ((cutCableComplex e n hn cut Z hZ).X r).ι :=
        ⟨fun (x : AboveIndex (cutSlots ℚ (P.cable (colourMult e n)) n Z) r) =>
          (x.1 (toLex (Sum.inr ⟨0, hk⟩))).1.2 (hz _ _)⟩
      isZero_mat_of_isEmpty _
  exact (h0.of_homotopyEquiv E.symm).nonempty_homotopy

/-- Contractible boxes give no homology. -/
theorem finrank_boxedHomology_of_contractible {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ)
    (hC : ∀ j, boundedAbove (C j)) (h : ∀ j, IsContractibleComplex (C j)) (hk : 0 < k)
    (i j : ℤ) :
    Module.finrank ℚ (boxedHomology e n hn cut C hC i j) = 0 := by
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  obtain ⟨H⟩ := isContractibleComplex_cutCableComplex e n hn cut C hC hk h
  let F := Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval
    (j - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n)))
  have e1 := (F.mapHomotopy H).homologyMap_eq (i + cableNumNegative P o (colourMult e n))
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_zero,
    HomologicalComplex.homologyMap_zero] at e1
  have hz : Limits.IsZero (boxedHomology e n hn cut C hC i j) :=
    (Limits.IsZero.iff_id_eq_zero _).2 e1
  have := ModuleCat.subsingleton_of_isZero hz
  exact Module.finrank_zero_of_subsingleton

/-- **The differential of a box counts**: the circle of colour two with a contractible box has no
homology, though its complex has summands in degree `0`. -/
theorem finrank_circle_identityBox :
    (∀ i j, Module.finrank ℚ (boxedHomology circleComponents two (fun _ => Nat.two_pos)
        circleCut identityBox boundedAbove_identityBox i j) = 0) ∧
      Nonempty ((cutCableComplex circleComponents two (fun _ => Nat.two_pos) circleCut
        identityBox boundedAbove_identityBox).X 0).ι := by
  refine ⟨fun i j => finrank_boxedHomology_of_contractible _ _ _ _ _ _
    isContractibleComplex_identityBox Nat.one_pos i j, ?_⟩
  let Q := (unlink 1).cable (colourMult circleComponents two)
  have hx : ∀ i, ∃ x : ComplexSummand (cutSlots ℚ Q two identityBox i), (x.1 : ℤ) = 0 := by
    intro i
    rcases i with c | j
    · exact absurd c.2 (by simp [Q, show ((unlink 1).cable
        (colourMult circleComponents two)).numCrossings = 0 by decide +kernel])
    · let u : ((identityBox j).X 0).ι :=
        (show (identityBox j).X 0 =
            (Mat_.embedding _).obj (ShiftedDotted.of ℚ (throughTwo j) 0) by
          simp [identityBox, HomologicalComplex.double]) ▸ PUnit.unit
      exact ⟨⟨⟨0, not_isZero_of_summand u⟩, u⟩, rfl⟩
  choose x hx using hx
  exact ⟨(⟨x, Finset.sum_eq_zero fun i _ => hx i⟩ : AboveIndex (cutSlots ℚ Q two identityBox) 0)⟩

end Contractible

/-- Categorified projectors of colour two. -/
noncomputable def projectorTwo :
    ∀ j : Fin 1, CochainComplex (Mat_ (ShiftedDotted ℚ (two j + two j))) ℤ :=
  fun j => categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) (two j)

theorem boundedAbove_projectorTwo (j : Fin 1) : boundedAbove (projectorTwo j) :=
  boundedAbove_categorifiedProjector ℚ _ (two j)

theorem exists_projector_projectorTwo (j : Fin 1) :
    ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv (projectorTwo j) Q) :=
  ⟨_, isCategorifiedProjector_categorifiedProjector ℚ _ (two j), ⟨HomotopyEquiv.refl _⟩⟩

/-- **The circle of colour two**: the Euler characteristic is the quantum integer three, so the
homology is not zero in the quantum degrees `2`, `0` and `-2`. -/
theorem eulerChar_circle_two_projector (j : ℤ) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ (colouredHomology ℚ circleComponents two
        (fun _ => Nat.two_pos) circleCut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)) =
      if j = 2 ∨ j = 0 ∨ j = -2 then 1 else 0 := by
  obtain ⟨p, hp, hc⟩ := exists_eulerChar_colouredHomology_projector (n := two)
    (hn := fun _ => Nat.two_pos)
    (BlackboardDiagramSanity.isBlackboardDiagramOf_inwardUnknot (unlinkOrientation 1 fun _ => true))
    circleCut projectorTwo
    fun l => isCategorifiedProjector_categorifiedProjector ℚ _ (two l)
  rw [show kauffmanLins BlackboardDiagramSanity.circleComponents two (fun _ => Nat.two_pos)
      circleCut = RatFunc.X ^ 2 + 1 + (RatFunc.X⁻¹) ^ 2 from
      KauffmanLinsSanity.kauffmanLins_circle_two] at hp
  have h := coeff_inverseExpand_sum p.coeff j
  rw [hp, map_add, map_add, map_one, inv_pow, ← zpow_natCast RatFunc.X 2, ← zpow_neg,
    inverseExpand_X_zpow, inverseExpand_X_zpow] at h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_single,
    Nat.cast_ofNat, neg_neg] at h
  refine ((finsum_congr fun i => congrArg (fun m : ℕ => (i.negOnePow : ℤ) * (m : ℤ))
    (finrank_colouredHomology_up boundedAbove_projectorTwo exists_projector_projectorTwo i
      j)).trans (hc j).symm).trans ?_
  rcases eq_or_ne j 2 with rfl | h2
  · simp at h ⊢; exact_mod_cast h.symm
  rcases eq_or_ne j 0 with rfl | h0
  · simp at h ⊢; exact_mod_cast h.symm
  rcases eq_or_ne j (-2) with rfl | hm2
  · simp at h ⊢; exact_mod_cast h.symm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  rw [if_neg (by omega)]
  exact_mod_cast (h.symm.trans (by norm_num) : (p.coeff j : ℚ) = 0)

/-- The homology of the circle of colour two is not zero. -/
theorem nontrivial_circle_two :
    ∀ j ∈ ({2, 0, -2} : Finset ℤ),
      ∃ i, Nontrivial (colouredHomology ℚ circleComponents two (fun _ => Nat.two_pos) circleCut
        (c := ComplexShape.up ℤ) (Or.inl rfl) i j) := by
  intro j hj
  by_contra hne
  push Not at hne
  have h := eulerChar_circle_two_projector j
  rw [if_pos (by simpa using hj), finsum_eq_zero_of_forall_eq_zero fun i => by
    have := hne i
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]] at h
  exact zero_ne_one h

/-- **Categorification**: with rising differentials the alternating sums of the dimensions, for
any framed link and any colours, are the coefficients of the Kauffman–Lins evaluation, the
coloured Jones polynomial. -/
theorem eulerChar_eq_kauffmanLins {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) {P : PD} {o : P.Orientation} {e : P.Component ≃ Fin k}
    (hP : P.IsBlackboardDiagramOf o L e) (cut : P.CutPoints o) :
    ∃ p : LaurentPolynomial ℤ,
      (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
        ∀ j, p.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j) := by
  let C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ :=
    fun l => categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) (n l)
  have hC : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l) := fun l =>
    isCategorifiedProjector_categorifiedProjector ℚ _ (n l)
  obtain ⟨p, hp, hq⟩ := exists_eulerChar_colouredHomology_projector (hn := hn) hP cut C hC
  exact ⟨p, hp, fun j => (hq j).trans (finsum_congr fun i =>
    congrArg (fun d : ℕ => (i.negOnePow : ℤ) * (d : ℤ)) (finrank_colouredHomology_up
      (fun l => (hC l).boundedAbove) (fun l => ⟨_, hC l, ⟨HomotopyEquiv.refl _⟩⟩) i j).symm)⟩

open KauffmanLinsSanity (hopfEquiv hopfPosCut hopf_one_two) in
/-- **Two colours**: the positive Hopf link with the colours one and two has the Euler
characteristic `q + q ^ 3 + q ^ 5 + q ^ 7 + q ^ 9 + q ^ 11`. -/
theorem eulerChar_hopf_one_two (j : ℤ) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ (colouredHomology ℚ hopfEquiv ![1, 2]
        (by decide) hopfPosCut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)) =
      if Odd j ∧ 0 < j ∧ j < 12 then 1 else 0 := by
  obtain ⟨L, hL⟩ := FurtherTheory.exists_isBlackboardDiagramOf hopfOrientation hopfEquiv
  obtain ⟨p, hp, hc⟩ := eulerChar_eq_kauffmanLins (n := ![1, 2]) (by decide) hL hopfPosCut
  rw [← hc]
  have h := coeff_inverseExpand_sum p.coeff j
  rw [hp, hopf_one_two, map_sum, HahnSeries.coeff_sum] at h
  simp only [← zpow_natCast, inverseExpand_X_zpow, HahnSeries.coeff_single, neg_inj] at h
  by_cases hj : Odd j ∧ 0 < j ∧ j < 12
  · obtain ⟨⟨k, rfl⟩, h0, h1⟩ := hj
    lift k to ℕ using by omega
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (by omega)) fun x _ hx =>
      if_neg (by omega), if_pos (by push_cast; rfl)] at h
    rw [if_pos ⟨⟨k, rfl⟩, h0, h1⟩]
    exact_mod_cast h.symm
  · rw [if_neg hj]
    exact_mod_cast h.symm.trans (Finset.sum_eq_zero fun x hx => if_neg fun hx' => hj
      ⟨⟨x, by omega⟩, by omega, by have := Finset.mem_range.1 hx; omega⟩)

/-- **Framed isotopies and cut points**: with rising differentials the complexes of any two
blackboard diagrams of isotopic framed links, cut anywhere, have the same homology.  So a projector
may be moved along its component, over and under the other strands. -/
theorem nonempty_homologyPart_colouredComplex_iso {k : ℕ}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {e : P.Component ≃ Fin k}
    {e' : P'.Component ≃ Fin k} (hL : L.IsotopicB L') (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' L' e') (cut : P.CutPoints o) (cut' : P'.CutPoints o')
    (i j : ℤ) :
    Nonempty (
      homologyPart (o := o) e n
          (colouredComplex ℚ e n hn cut (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)))
          ((ComplexShape.up ℤ).next 0 * ·) i j ≃ₗ[ℚ]
        homologyPart (o := o') e' n
          (colouredComplex ℚ e' n hn cut' (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)))
          ((ComplexShape.up ℤ).next 0 * ·) i j) := by
  let C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ :=
    fun l => categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) (n l)
  have hC : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l) := fun l =>
    isCategorifiedProjector_categorifiedProjector ℚ _ (n l)
  obtain ⟨g⟩ := nonempty_colouredHomology_linearEquiv (hn := hn) hP cut C hC cut' C hC hL hP' i j
  exact ⟨(eqToIso (colouredHomology_up e n hn cut _ i j)).toLinearEquiv ≪≫ₗ g ≪≫ₗ
    (eqToIso (colouredHomology_up e' n hn cut' _ i j)).toLinearEquiv.symm⟩

/-- **The kink of colour two** with straight strands in the box has rank one in bidegree
`(0, 0)`. -/
theorem finrank_kink_two :
    Module.finrank ℚ (boxedHomology kinkEquiv two (fun _ => Nat.two_pos) kinkCut
      (fun j => diagramComplex ℚ (ComplexShape.up ℤ) (throughTwo j))
      (fun j => boundedAbove_diagramComplex (throughTwo j)) 0 0) = 1 :=
  finrank_boxedHomology_eq _ _ _ _ throughTwo 0 0 0 (-4) 1 (by decide +kernel)
    (by decide +kernel) (by rw [enhancedCount_eq]; decide +kernel)
    (by rw [enhancedCount_eq]; decide +kernel) (by rw [enhancedCount_eq]; decide +kernel)

/-! ### Colour two with falling differentials: the trace of Cooper–Krushkal's `P₂` -/

/-- Cooper and Krushkal's projector on two strands. -/
noncomputable def projectorTwoFalling :
    ∀ j : Fin 1, ChainComplex (Mat_ (ShiftedDotted ℚ (two j + two j))) ℤ :=
  fun j => categorifiedProjector ℚ (c := ComplexShape.down ℤ) (Or.inr rfl) (two j)

theorem exists_projector_projectorTwoFalling (j : Fin 1) :
    ∃ Q, IsCategorifiedProjector (Or.inr rfl) Q ∧
      Nonempty (HomotopyEquiv (projectorTwoFalling j) Q) :=
  ⟨_, isCategorifiedProjector_categorifiedProjector ℚ _ (two j), ⟨HomotopyEquiv.refl _⟩⟩

/-- **`H(tr P₂)` is not concentrated in degree `0`**: the circle of colour two has rank one in
`(2, 2)`, and in `(k + 2, 2 k + 2)` for every even `k`. -/
theorem finrank_circle_two_falling {k : ℕ} (hk : Even k) :
    Module.finrank ℚ (colouredHomology ℚ circleComponents two (fun _ => Nat.two_pos) circleCut
      (Or.inr rfl : StepsByOne (ComplexShape.down ℤ))
      ((k : ℤ) + 2) (2 * (k : ℤ) + 2)) = 1 :=
  TwoStrand.finrank_homologyPart_next (R := ℚ) circleComponents circleCut projectorTwoFalling
    (fun j => boundedAbove_categorifiedProjector ℚ _ (two j))
    exists_projector_projectorTwoFalling hk

/-- **`H(tr P₂)` has infinite rank.** -/
theorem infinite_circle_two_falling :
    {b : ℤ × ℤ | Nontrivial (colouredHomology ℚ circleComponents two (fun _ => Nat.two_pos)
      circleCut (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) b.1 b.2)}.Infinite :=
  TwoStrand.infinite_homologyPart (R := ℚ) circleComponents circleCut projectorTwoFalling
    (fun j => boundedAbove_categorifiedProjector ℚ _ (two j)) exists_projector_projectorTwoFalling

/-- **The complex `tr P₂`** of the circle of colour two: two circles, then one circle shifted by
`1`, `3`, `5` and so on, and the maps are the merging, then `0` and twice the dot in turn. -/
theorem nonempty_homotopyEquiv_circle_two_falling (R : Type) [CommRing R] :
    Nonempty (HomotopyEquiv
      (colouredComplex R circleComponents two (fun _ => Nat.two_pos) circleCut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)))
      (Mat_.sequenceComplex (FurtherTheory.ColouredCircle.loopObj R)
        (FurtherTheory.ColouredCircle.loopDiff R)
        (FurtherTheory.ColouredCircle.loopDiff_comp R))) :=
  FurtherTheory.ColouredCircle.nonempty_homotopyEquiv_colouredComplex R circleComponents circleCut

/-- **`H(tr P₂)` over the integers**, Cooper and Krushkal's table: the integers in the bidegrees
`(0, -2)`, `(0, 0)`, `(2 k, 4 k - 2)` and `(2 k + 1, 4 k + 2)`, the integers modulo `2` in
`(2 k + 1, 4 k)`, for all `k ≥ 1`, and nothing else. -/
theorem colouredHomology_circle_two_int :
    let H := colouredHomology ℤ circleComponents two (fun _ => Nat.two_pos) circleCut
      (Or.inr rfl : StepsByOne (ComplexShape.down ℤ))
    (Nonempty (H 0 (-2) ≃ₗ[ℤ] ℤ) ∧ Nonempty (H 0 0 ≃ₗ[ℤ] ℤ)) ∧
      (∀ k : ℕ, 0 < k → Nonempty (H (2 * k) (4 * k - 2) ≃ₗ[ℤ] ℤ) ∧
        Nonempty (H (2 * k + 1) (4 * k + 2) ≃ₗ[ℤ] ℤ) ∧
        Nonempty (H (2 * k + 1) (4 * k) ≃ₗ[ℤ] ZMod 2)) ∧
      ∀ i j : ℤ, ¬ (i = 0 ∧ (j = -2 ∨ j = 0)) →
        (∀ k : ℕ, 0 < k → ¬ (i = 2 * k ∧ j = 4 * k - 2) ∧
          ¬ (i = 2 * k + 1 ∧ (j = 4 * k + 2 ∨ j = 4 * k))) → Subsingleton (H i j) :=
  FurtherTheory.ColouredCircle.colouredHomology_int circleComponents circleCut

/-- The ranks of `H(tr P₂)` over the integers. -/
theorem finrank_circle_two_int (i j : ℤ) :
    Module.finrank ℤ (colouredHomology ℤ circleComponents two (fun _ => Nat.two_pos) circleCut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j) =
      if i = 0 ∧ (j = -2 ∨ j = 0) ∨ 0 < i ∧ Even i ∧ j = 2 * i - 2 ∨
        1 < i ∧ Odd i ∧ j = 2 * i then 1 else 0 := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, h, h'⟩ := colouredHomology_circle_two_int
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl | rfl⟩ | ⟨hi, ⟨k, rfl⟩, rfl⟩ | ⟨hi, ⟨k, rfl⟩, rfl⟩
    · exact a.finrank_eq.trans (Module.finrank_self ℤ)
    · exact b.finrank_eq.trans (Module.finrank_self ℤ)
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
      obtain ⟨⟨e⟩, -, -⟩ := h l (by omega)
      rw [show (l : ℤ) + l = 2 * l by ring, show 2 * (2 * (l : ℤ)) - 2 = 4 * l - 2 by ring]
      exact e.finrank_eq.trans (Module.finrank_self ℤ)
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
      obtain ⟨-, ⟨e⟩, -⟩ := h l (by omega)
      rw [show 2 * (2 * (l : ℤ) + 1) = 4 * l + 2 by ring]
      exact e.finrank_eq.trans (Module.finrank_self ℤ)
  · by_cases ht : ∃ k : ℕ, 0 < k ∧ i = 2 * k + 1 ∧ j = 4 * k
    · obtain ⟨k, hk, rfl, rfl⟩ := ht
      obtain ⟨-, -, ⟨e⟩⟩ := h k hk
      exact e.finrank_eq.trans (Module.finrank_eq_zero_of_rank_eq_zero (by
        rw [rank_eq_zero_iff]
        exact fun x => ⟨2, two_ne_zero, by revert x; decide⟩))
    · have := h' i j (by tauto) fun k hk => ⟨fun hk' => hij (Or.inr (Or.inl
        ⟨by omega, ⟨k, by omega⟩, by omega⟩)), fun hk' => ?_⟩
      · exact Module.finrank_zero_of_subsingleton
      · rcases hk' with ⟨h1, h2 | h2⟩
        · exact hij (Or.inr (Or.inr ⟨by omega, ⟨k, by omega⟩, by omega⟩))
        · exact ht ⟨k, hk, h1, h2⟩

/-- **The Euler characteristic in Cooper and Krushkal's convention**: that of `H(tr P₂)` is the
quantum integer three. -/
theorem eulerChar_circle_two_falling (j : ℤ) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℤ (colouredHomology ℤ circleComponents two
        (fun _ => Nat.two_pos) circleCut (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j)) =
      if j = 2 ∨ j = 0 ∨ j = -2 then 1 else 0 := by
  simp only [finrank_circle_two_int]
  split_ifs with hj
  · rcases hj with rfl | rfl | rfl
    · rw [finsum_eq_single _ 2 fun i hi => by rw [if_neg (by omega)]; simp, if_pos (by decide)]
      rfl
    · rw [finsum_eq_single _ 0 fun i hi => by rw [if_neg (by grind)]; simp]
      rfl
    · rw [finsum_eq_single _ 0 fun i hi => by rw [if_neg (by omega)]; simp]
      rfl
  by_cases hm : ∃ m, 1 < m ∧ Odd m ∧ j = 2 * m
  · obtain ⟨m, hm, ho, rfl⟩ := hm
    rw [finsum_eq_sum_of_support_subset (s := {m, m + 1}) _ ?_, Finset.sum_pair (by omega),
      if_pos (by grind), if_pos (by grind),
      Int.negOnePow_odd m ho, Int.negOnePow_even _ ho.add_one]
    · rfl
    · intro i hi
      by_contra hne
      refine hi ?_
      beta_reduce
      rw [if_neg (by grind)]
      simp
  · refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
    have h1 : ¬ (1 < i ∧ Odd i ∧ j = 2 * i) := fun h => hm ⟨i, h⟩
    have h2 : ¬ (1 < i - 1 ∧ Odd (i - 1) ∧ j = 2 * (i - 1)) := fun h => hm ⟨i - 1, h⟩
    rw [if_neg (by grind)]
    simp

/-! ### The two directions of the differentials -/

section Mirror

open FurtherTheory.CutCable FurtherNotions.ColouredMirror

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- **Cooper and Krushkal's projectors and Rozansky's**: over a field the homology with rising
differentials is the dual of that of the mirror image with falling ones, in the opposite degrees. -/
theorem nonempty_dual_mirror (K : Type) [Field K] (i j : ℤ) :
    Nonempty (colouredHomology K e n hn cut (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) i j ≃ₗ[K]
      Module.Dual K (colouredHomology (P := P.mirror) K e n hn (mirrorCut cut)
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) (-i) (-j))) :=
  nonempty_colouredHomology_mirror e n hn cut K _ _ i j

variable {e} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}

/-- With falling differentials the homology is finite-dimensional in every bidegree and, in every
quantum degree, not zero in finitely many homological degrees only; the quantum degrees are bounded
below, those of a series in positive powers of `q`. -/
theorem finite_falling (hP : P.IsBlackboardDiagramOf o L e) :
    (∀ i j, Module.Finite ℚ (colouredHomology ℚ e n hn cut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j)) ∧
      (∀ j, {i | Nontrivial (colouredHomology ℚ e n hn cut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j)}.Finite) ∧
      BddBelow {j | ∃ i, Nontrivial (colouredHomology ℚ e n hn cut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j)} :=
  finite_colouredHomology_falling e n hn cut hP _

/-- **Categorification in Cooper and Krushkal's convention**: with falling differentials too the
alternating sums of the dimensions, for any framed link and any colours, are the coefficients of the
coloured Jones polynomial. -/
theorem eulerChar_falling_eq_kauffmanLins (hP : P.IsBlackboardDiagramOf o L e) :
    ∃ p : LaurentPolynomial ℤ,
      (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
        ∀ j, p.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ
          (colouredHomology ℚ e n hn cut (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j) :=
  exists_eulerChar_colouredHomology_falling e n hn cut hP _

end Mirror

/-! ### Links as tangles without ends -/

section Tangle

open OrientedTangleDiagram FurtherTheory.ColouredLink

variable (R : Type) [CommRing R] {m : ℕ} (hm : 0 < m)

/-- **A link is an object of the category of coloured tangles without ends**: for every object `T`
of this category, a link diagram, the coloured complex of `T` as a tangle, which has a projector on
every arc, is that of the link diagram for falling differentials, its degrees negated. -/
theorem nonempty_homotopyEquiv_forget_obj (T : ColouredTangleCategory [] R m) {k : ℕ}
    (e : (toPD T).Component ≃ Fin k) (cut : (toPD T).CutPoints (toOrientation T)) :
    Nonempty (HomotopyEquiv ((ChainComplex.cochainComplexEquivalence _).functor.obj
        (shiftedLinkComplex R e hm cut (Or.inr rfl)))
      (Nat.zero_mul m ▸ ColouredTangleCategory.forget.obj T :
        CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ)) := by
  obtain ⟨f⟩ := nonempty_homotopyEquiv_projectorComplex R T hm e cut (Or.inr rfl)
  have key : ∀ (n n' : ℕ) (h : n = n') (K : ChainComplex (Mat_ (ShiftedDotted R n)) ℤ),
      (ChainComplex.cochainComplexEquivalence _).functor.obj (h ▸ K) =
        (h ▸ (ChainComplex.cochainComplexEquivalence _).functor.obj K :
          CochainComplex (Mat_ (ShiftedDotted R n')) ℤ) := by
    rintro n _ rfl K
    rfl
  exact ⟨f.cochainReading.symm.trans (.ofIso (eqToIso (key _ _ _ _)))⟩

/-- **Framed isotopies**: a Reidemeister move that keeps the writhe does not change the complex,
wherever the projectors stand in the two diagrams. -/
theorem nonempty_homotopyEquiv_of_framed_move {c : ComplexShape ℤ} (hc : StepsByOne c)
    {T T' : OrientedTangleDiagram []}
    (h : T.RMove T' ∧ (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative)
    {k k' : ℕ} (e : (toPD T).Component ≃ Fin k) (e' : (toPD T').Component ≃ Fin k')
    (cut : (toPD T).CutPoints (toOrientation T)) (cut' : (toPD T').CutPoints (toOrientation T')) :
    Nonempty (HomotopyEquiv (shiftedLinkComplex R e hm cut hc)
      (shiftedLinkComplex R e' hm cut' hc)) :=
  nonempty_homotopyEquiv_shiftedLinkComplex_of_step R hm hc (Or.inr h) e e' cut cut'

end Tangle

/-! ### The places of the projectors -/

section Marks

open FurtherNotions.CutCable

variable {R : Type} [CommRing R] {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k)
  (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut cut' : P.CutPoints o) {c : ComplexShape ℤ}
  (hc : StepsByOne c)

/-- **Neither the places of the projectors nor their number matter**: projectors at any marked
points, at least one on each component, give the complex with one on each, for any colours. -/
theorem nonempty_homotopyEquiv_of_marks
    (Ω : Σ (r : ℕ) (l : Fin r → ℕ), MarkedPoints o (colourMult e n) l) :
    Nonempty (HomotopyEquiv (colouredComplex R e n hn cut hc Ω)
      (colouredComplex R e n hn cut hc)) :=
  nonempty_homotopyEquiv_colouredComplex_marks hn cut Ω hc _

/-- **Projector isotopy**: the projector of a component may be moved along it, over and under the
other strands, and the components may be numbered in another way. -/
theorem nonempty_homotopyEquiv_of_cutPoints (f : Equiv.Perm (Fin k)) :
    Nonempty (HomotopyEquiv (colouredComplex R (e.trans f) n hn cut hc)
      (colouredComplex R e (n ∘ f) (fun i => hn (f i)) cut' hc)) :=
  nonempty_homotopyEquiv_colouredComplex_marks (fun i => hn (f i)) cut'
    ⟨k, n, cutMarks (e.trans f) n hn cut⟩ hc _

/-- So the coloured homology depends on neither. -/
theorem nonempty_colouredHomology_iso_of_cutPoints (f : Equiv.Perm (Fin k)) (i j : ℤ) :
    Nonempty (colouredHomology R (e.trans f) n hn cut hc i j ≅
      colouredHomology R e (n ∘ f) (fun i => hn (f i)) cut' hc i j) :=
  have ⟨E⟩ := nonempty_homotopyEquiv_of_cutPoints e n hn cut cut' hc f
  nonempty_homologyPart_iso e (n ∘ f) E _ i j

end Marks

end ColouredHomologySanity

end PD

end Diagram
