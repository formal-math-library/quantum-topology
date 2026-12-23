/-
The homology of the closed projector on two strands, for falling differentials.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.DegreeComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandProjector

/-!
# The closure of the projector on two strands

Closed up, `1 → e{1} → e{3} → ⋯` becomes `○○ → ○{1} → ○{3} → ⋯`.  Both dots of the difference
lie on the one circle, so the maps out of the degrees `-(k + 1)` with `k` even are zero, and the
class of the disk survives there and in the next degree that of the dotted disk.  So with any
models of the projector in the box, the circle of colour two has homology of rank one in the
bidegrees `(k + 1, 2 k + 2)` for even `k ≥ 2` and `(k + 2, 2 k + 2)` for even `k`, infinitely
many.

## Main results

* `BarNatan.TwoStrand.finrank_homologyPart_next`: rank one in `(k + 2, 2 k + 2)`, `(2, 2)` first.
* `BarNatan.TwoStrand.finrank_homologyPart_self`: rank one in `(k + 1, 2 k + 2)`.
* `BarNatan.TwoStrand.infinite_homologyPart`: infinitely many nonzero bidegrees.
-/

open CategoryTheory Limits Diagram Diagram.PD

noncomputable section

namespace BarNatan

namespace TwoStrand

/-- The colour two. -/
abbrev colourTwo : Fin 1 → ℕ := fun _ => 2

/-- The code of one circle without crossings. -/
def circle : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, PD.overOfOdd (fun c => c.elim0),
    PD.overOfOdd_rot _, 1⟩

/-- Its orientation. -/
def circleOrientation : circle.Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩

/-- The one component of the circle. -/
def loopComponent : circle.Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := Sum.inr ⟨0, Nat.one_pos⟩
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => d.1.elim0
    | Sum.inr i => congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 i.isLt).symm)
  right_inv _ := Subsingleton.elim _ _

/-- Nothing to choose on the circle. -/
def loopCut : circle.CutPoints circleOrientation where
  dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  mk_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  out_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim

/-- The circle doubled. -/
abbrev doubleCircle : PD := circle.cable (colourMult loopComponent colourTwo)

/-- The holes of the doubled circle cut open: one box. -/
abbrev TraceHole : Type := Fin doubleCircle.numCrossings ⊕ₗ Fin 1

/-- The doubled circle cut open. -/
abbrev traceDiagram : ArcDiagram TraceHole (ArcDiagram.cutSizes (fun _ => 4) colourTwo) 0 :=
  cutCable loopComponent colourTwo (fun _ => Nat.two_pos) loopCut

/-- The doubled circle has no crossing. -/
theorem numCrossings_doubleCircle : doubleCircle.numCrossings = 0 := by decide +kernel

/-- Turnbacks in the box. -/
def turnBox : ∀ i : TraceHole, Smoothing (ArcDiagram.cutSizes (fun _ => 4) colourTwo i)
  | Sum.inl v => (Fin.cast numCrossings_doubleCircle v).elim0
  | Sum.inr _ => turn

/-- A cobordism in the box. -/
def turnBoxCob (C : DottedCobordism turn turn) :
    ∀ i : TraceHole, DottedCobordism (turnBox i) (turnBox i)
  | Sum.inl v => (Fin.cast numCrossings_doubleCircle v).elim0
  | Sum.inr _ => C

/-- The closed turnback is one circle. -/
theorem loopCount_traceTurn : (traceDiagram.smoothing turnBox).loopCount = 1 := by decide +kernel

/-- Both dots lie on the one circle. -/
theorem dotMap_turnBox :
    traceDiagram.dotMap (turnBoxCob dotUpper) = traceDiagram.dotMap (turnBoxCob dotLower) := by
  decide +kernel

/-- The hole of the box is the only one. -/
theorem eq_box : ∀ i : TraceHole, i = toLex (Sum.inr 0)
  | Sum.inl v => (Fin.cast numCrossings_doubleCircle v).elim0
  | Sum.inr j => congrArg (fun j => toLex (Sum.inr j)) (Subsingleton.elim j 0)

/-- What is put into the holes. -/
abbrev traceHoles (R : Type) [CommRing R] :
    ∀ i : TraceHole, ChainComplex (Mat_ (ShiftedDotted R
      (ArcDiagram.cutSizes (fun _ => 4) colourTwo i))) ℤ :=
  cableHoles R doubleCircle colourTwo (rel_next_of_stepsByOne (Or.inr rfl) 0)
    fun _ => twoStrandProjector R

/-- The complex of the closure. -/
abbrev traceComplex (R : Type) [CommRing R] : ChainComplex (Mat_ (ShiftedDotted R 0)) ℤ :=
  cableBoxComplex loopComponent colourTwo (fun _ => Nat.two_pos) loopCut (Or.inr rfl)
    (rel_next_of_stepsByOne (Or.inr rfl) 0) (fun _ => twoStrandProjector R)
    fun _ => ⟨0, fun _ => isZero_twoStrandProjector R⟩

variable {R : Type} [CommRing R]

/-- The degree of a summand is that of its box. -/
theorem degree_box {r : ℤ} (x : AboveIndex (traceHoles R) r) :
    ((x.1 (toLex (Sum.inr 0))).1 : ℤ) = r :=
  (Fintype.sum_eq_single (f := fun i => ((x.1 i).1 : ℤ)) (toLex (Sum.inr 0)) fun i hi =>
    absurd (eq_box i) hi).symm.trans x.2

/-- The position of a summand in the sequence. -/
theorem position_box {r : ℤ} (x : AboveIndex (traceHoles R) r) :
    ∃ k : ℕ, (k : ℤ) = -r ∧
      ((traceHoles R (toLex (Sum.inr 0))).X (x.1 (toLex (Sum.inr 0))).1).X
        (x.1 (toLex (Sum.inr 0))).2 = obj R k := by
  have hd := degree_box x
  revert hd
  generalize x.1 (toLex (Sum.inr 0)) = u
  intro hd
  obtain ⟨⟨p, hp⟩, ⟨k, hk⟩⟩ := u
  exact ⟨k, hk.trans (congrArg Neg.neg (show p = r from hd)), rfl⟩

/-- In a negative degree a summand is one circle. -/
theorem summand_traceComplex {k : ℕ} (x : ((traceComplex R).X (-((k : ℤ) + 1))).ι) :
    ((traceComplex R).X (-((k : ℤ) + 1))).X x =
      ShiftedDotted.of R (traceDiagram.smoothing turnBox) (2 * k + 1) := by
  have x' : AboveIndex (traceHoles R) (-((k : ℤ) + 1)) := x
  obtain ⟨m, hm, hX⟩ := position_box (R := R) (r := -((k : ℤ) + 1)) x
  obtain rfl : m = k + 1 := by omega
  have hW : (fun i => ((traceHoles R i).X (x.1 i).1).X (x.1 i).2) =
      fun i : TraceHole => ShiftedDotted.of R (turnBox i) (2 * k + 1) := funext fun i => by
    obtain rfl := eq_box i
    exact hX
  change (traceDiagram.shiftedDotOp (isDrawable_cutCable _ _ _ _)).obj (fun i =>
      ((traceHoles R i).X (x.1 i).1).X (x.1 i).2) = _
  rw [hW]
  refine ShiftedDotted.eq_of_obj_eq rfl ?_
  exact Fintype.sum_eq_single (f := fun _ : TraceHole => (2 * (k : ℤ) + 1)) (toLex (Sum.inr 0))
    fun i hi => absurd (eq_box i) hi

/-- Families of morphisms that are the two dots in the box have one image. -/
theorem dotlMap_upper_eq_lower {A B : ∀ i : TraceHole,
      Cob3Dotl R (ArcDiagram.cutSizes (fun _ => 4) colourTwo i)}
    (hA : A = fun i => Cob3Dotl.of R (turnBox i)) (hB : B = fun i => Cob3Dotl.of R (turnBox i))
    (f g : ∀ i, A i ⟶ B i) (hf : ∀ i, HEq (f i) (Cob3Dotl.homMk R (turnBoxCob dotUpper i)))
    (hg : ∀ i, HEq (g i) (Cob3Dotl.homMk R (turnBoxCob dotLower i))) :
    traceDiagram.dotlMap R (isDrawable_cutCable _ _ _ _) f =
      traceDiagram.dotlMap R (isDrawable_cutCable _ _ _ _) g := by
  subst hA hB
  rw [show f = fun i => Cob3Dotl.homMk R (turnBoxCob dotUpper i) from
      funext fun i => eq_of_heq (hf i),
    show g = fun i => Cob3Dotl.homMk R (turnBoxCob dotLower i) from
      funext fun i => eq_of_heq (hg i),
    ArcDiagram.dotlMap_homMk, ArcDiagram.dotlMap_homMk, dotMap_turnBox]

/-- In the closure a difference of the two dots is zero. -/
theorem map_upper_sub_lower (k : ℕ)
    {X Y : ∀ i : TraceHole, ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) colourTwo i)}
    (hX : X (toLex (Sum.inr 0)) = obj R (k + 1)) (hY : Y (toLex (Sum.inr 0)) = obj R (k + 2))
    (φ : ∀ i, X i ⟶ Y i)
    (hφ : φ (toLex (Sum.inr 0)) = eqToHom hX ≫ (upper R k - lower R k) ≫ eqToHom hY.symm) :
    (traceDiagram.shiftedDotOp (R := R) (isDrawable_cutCable _ _ _ _)).map (X := X) (Y := Y) φ
      = 0 := by
  classical
  let F := traceDiagram.shiftedDotOp (R := R) (isDrawable_cutCable loopComponent colourTwo
    (fun _ => Nat.two_pos) loopCut)
  let L : (X (toLex (Sum.inr 0)) ⟶ Y (toLex (Sum.inr 0))) →+ (F.obj X ⟶ F.obj Y) :=
    AddMonoidHom.mk' (fun u => F.map (Function.update φ (toLex (Sum.inr 0)) u : X ⟶ Y))
      fun u v => ArcDiagram.isSlotAdditive_shiftedDotOp R traceDiagram _ X Y φ _ u v
  have hL : F.map (X := X) (Y := Y) φ = L (φ (toLex (Sum.inr 0))) :=
    congrArg (F.map (X := X) (Y := Y)) (Function.update_eq_self _ _).symm
  refine hL.trans ((congrArg L (hφ.trans ((congrArg (eqToHom hX ≫ ·)
    (Preadditive.sub_comp _ _ _)).trans (Preadditive.comp_sub _ _ _)))).trans
      ((map_sub L _ _).trans (sub_eq_zero.2 ?_)))
  have hXs : (fun i => (X i).obj.obj) = fun i => Cob3Dotl.of R (turnBox i) := funext fun i => by
    obtain rfl := eq_box i
    exact congrArg (fun Z : ShiftedDotted R (2 + 2) => Z.obj.obj) hX
  have hYs : (fun i => (Y i).obj.obj) = fun i => Cob3Dotl.of R (turnBox i) := funext fun i => by
    obtain rfl := eq_box i
    exact congrArg (fun Z : ShiftedDotted R (2 + 2) => Z.obj.obj) hY
  have key : ∀ (d : DottedCobordism turn turn) (u : obj R (k + 1) ⟶ obj R (k + 2)),
      u.hom = Cob3Dotl.homMk R d → ∀ i, HEq
        (Function.update φ (toLex (Sum.inr 0)) (eqToHom hX ≫ u ≫ eqToHom hY.symm) i).hom
        (Cob3Dotl.homMk R (turnBoxCob d i)) := by
    intro d u hu i
    obtain rfl := eq_box i
    rw [Function.update_self]
    refine HEq.trans ?_ (heq_of_eq hu)
    have : ∀ {A A' B B' : ShiftedDotted R (2 + 2)} (a : A = A') (b : B = B') (v : A' ⟶ B'),
        HEq (eqToHom a ≫ v ≫ eqToHom b.symm).hom v.hom := by
      rintro A A' B B' rfl rfl v
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact this hX hY u
  exact WideSubcategory.hom_ext _ (dotlMap_upper_eq_lower hXs hYs _ _
    (key dotUpper (upper R k) rfl) (key dotLower (lower R k) rfl))

/-- The maps out of the degrees `-(k + 1)` with `k` even are zero in the closure. -/
theorem d_traceComplex_eq_zero {k : ℕ} (hk : Even k) :
    (traceComplex R).d (-((k : ℤ) + 1)) (-((k : ℤ) + 2)) = 0 := by
  classical
  funext x y
  refine (boundedAboveOperation_d_eq
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable _ _ _ _)) (Or.inr rfl)
    (boundedAbove_cableHoles R _ _ _ fun _ => ⟨0, fun _ =>
        isZero_twoStrandProjector R⟩) x y).trans ?_
  rw [aboveEntry, Fintype.sum_eq_single (toLex (Sum.inr 0)) fun i hi => absurd (eq_box i) hi]
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  obtain ⟨m, hm, hX⟩ := position_box (R := R) (r := -((k : ℤ) + 1)) x
  obtain ⟨m', hm', hY⟩ := position_box (R := R) (r := -((k : ℤ) + 2)) y
  obtain rfl : m = k + 1 := by omega
  obtain rfl : m' = k + 2 := by omega
  refine map_upper_sub_lower k hX hY _ ((if_pos rfl).trans ?_)
  have hd := degree_box (R := R) (r := -((k : ℤ) + 1)) x
  have hd' := degree_box (R := R) (r := -((k : ℤ) + 2)) y
  revert hX hY hd hd'
  generalize x.1 (toLex (Sum.inr 0)) = u, y.1 (toLex (Sum.inr 0)) = v
  intro hX hY hd hd'
  obtain ⟨⟨p, hp⟩, ⟨a, ha⟩⟩ := u
  obtain ⟨⟨q, hq⟩, ⟨b, hb⟩⟩ := v
  obtain rfl : p = -((k : ℤ) + 1) := hd
  obtain rfl : q = -((k : ℤ) + 2) := hd'
  have ha' : (a : ℤ) = - -((k : ℤ) + 1) := ha
  have hb' : (b : ℤ) = - -((k : ℤ) + 2) := hb
  obtain rfl : a = k + 1 := by omega
  obtain rfl : b = k + 2 := by omega
  exact (((dif_pos rfl).trans (Category.comp_id _)).trans (if_pos hk)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A part of the field theory is zero where no state has the degree. -/
theorem subsingleton_tqftPart_obj (j : ℤ) (Y : ShiftedDotted R 0)
    (h : ∀ T : Finset Y.smoothing.Loop, Y.smoothing.stateDegree T ≠ j - Y.shift) :
    Subsingleton ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj Y) := by
  have : IsEmpty ((Cob3Dotl.smoothing R Y.obj.obj).StatesOfDegree (j - Y.obj.shift)) :=
    ⟨fun T => h T.1 T.2⟩
  exact (ShiftedDotted.closedHomBasis R j Y).repr.toEquiv.subsingleton

/-- The chain part of one degree of the closure. -/
abbrev tracePart (R : Type) [CommRing R] (q : ℤ) : ChainComplex (ModuleCat.{0} R) ℤ :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  ((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj (traceComplex R)

/-- The chain part is the product of the parts of the summands. -/
def tracePartEquiv (q r : ℤ) :
    (tracePart R q).X r ≃ₗ[R] ∀ x : ((traceComplex R).X r).ι,
      (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).obj (((traceComplex R).X r).X x) :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  (ModuleCat.biproductIsoPi fun x : ((traceComplex R).X r).ι =>
    (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).obj
      (((traceComplex R).X r).X x)).toLinearEquiv

/-- The chain part in the degree `-(k + 1)` vanishes away from the degrees `2 k` and `2 k + 2`. -/
theorem isZero_tracePart {k : ℕ} {q : ℤ} (h₁ : q ≠ 2 * k) (h₂ : q ≠ 2 * k + 2) :
    IsZero ((tracePart R q).X (-((k : ℤ) + 1))) := by
  suffices Subsingleton ((tracePart R q).X (-((k : ℤ) + 1))) from
    ModuleCat.isZero_of_subsingleton _
  have : ∀ x, Subsingleton ((ShiftedDotted.tqftPart R ⋙
      GradedObject.eval q).obj (((traceComplex R).X (-((k : ℤ) + 1))).X x)) := fun x => by
    rw [summand_traceComplex]
    refine subsingleton_tqftPart_obj _ _ fun T hT => ?_
    have h3 : Fintype.card (ShiftedDotted.of R (traceDiagram.smoothing turnBox)
        (2 * (k : ℤ) + 1)).smoothing.Loop = 1 := loopCount_traceTurn
    have h4 := Finset.card_le_univ T
    simp only [ShiftedDotted.shift_of, Smoothing.stateDegree, h3] at hT h4
    omega
  exact (tracePartEquiv _ _).toEquiv.subsingleton

/-- The chain part in the degree `-(k + 1)` has rank one in the degrees `2 k` and `2 k + 2`. -/
theorem finrank_tracePart [Nontrivial R] {k : ℕ} {q : ℤ} (h : q = 2 * k ∨ q = 2 * k + 2) :
    Module.finrank R ((tracePart R q).X (-((k : ℤ) + 1))) = 1 := by
  classical
  have hbox : ¬ IsZero ((twoStrandProjector R).X (-((k : ℤ) + 1))) :=
    not_isZero_of_summand
      (⟨k + 1, by push_cast; ring⟩ : Mat_.SequenceIndex (-((k : ℤ) + 1)))
  let x₀ : AboveIndex (traceHoles R) (-((k : ℤ) + 1)) :=
    ⟨fun
      | Sum.inl v => (Fin.cast numCrossings_doubleCircle v).elim0
      | Sum.inr _ => ⟨⟨_, hbox⟩, ⟨k + 1, by push_cast; ring⟩⟩,
    (Fintype.sum_eq_single (toLex (Sum.inr 0)) fun i hi => absurd (eq_box i) hi).trans rfl⟩
  have hall : ∀ x : AboveIndex (traceHoles R) (-((k : ℤ) + 1)), x = x₀ := fun x => by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl := eq_box i
    have hd := degree_box x
    revert hd
    generalize x.1 (toLex (Sum.inr 0)) = u
    intro hd
    obtain ⟨⟨p, hp⟩, z⟩ := u
    obtain rfl : p = -((k : ℤ) + 1) := hd
    exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Mat_.SequenceIndex _) _ _)
  let ι₀ := ((traceComplex R).X (-((k : ℤ) + 1))).ι
  have hU : Unique ι₀ := ⟨⟨x₀⟩, hall⟩
  refine (((tracePartEquiv _ _).trans (LinearEquiv.piUnique R _)).finrank_eq).trans ?_
  rw [summand_traceComplex]
  let Y : ShiftedDotted R 0 := ShiftedDotted.of R (traceDiagram.smoothing turnBox) (2 * k + 1)
  refine (Module.finrank_eq_card_basis (ShiftedDotted.closedHomBasis R q Y)).trans ?_
  have h1 : Fintype.card (traceDiagram.smoothing turnBox).Loop = 1 := loopCount_traceTurn
  rw [Fintype.card_eq_one_iff]
  have key : ∀ T : Finset (traceDiagram.smoothing turnBox).Loop,
      T = ∅ ∨ T = Finset.univ := fun T => by
    rcases T.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ((Finset.card_eq_iff_eq_univ T).1
        (le_antisymm (Finset.card_le_univ T) (h1.le.trans h0.card_pos)))
  rcases h with rfl | rfl
  · refine ⟨⟨Finset.univ, ?_⟩, fun T => Subtype.ext ?_⟩
    · change (traceDiagram.smoothing turnBox).stateDegree Finset.univ = 2 * (k : ℤ) - (2 * k + 1)
      simp [Smoothing.stateDegree, h1]
    · rcases key T.1 with h0 | h0
      · have h2 : (traceDiagram.smoothing turnBox).stateDegree T.1 = 2 * (k : ℤ) - (2 * k + 1) :=
            T.2
        rw [h0] at h2
        simp [Smoothing.stateDegree, h1] at h2
      · exact h0
  · refine ⟨⟨∅, ?_⟩, fun T => Subtype.ext ?_⟩
    · change (traceDiagram.smoothing turnBox).stateDegree ∅ = 2 * (k : ℤ) + 2 - (2 * k + 1)
      simp [Smoothing.stateDegree, h1]
    · rcases key T.1 with h0 | h0
      · exact h0
      · have h2 : (traceDiagram.smoothing turnBox).stateDegree T.1 =
            2 * (k : ℤ) + 2 - (2 * k + 1) := T.2
        rw [h0] at h2
        simp [Smoothing.stateDegree, h1] at h2

/-- The differential out of the degree `-(k + 1)` of a chain part is zero for even `k`. -/
theorem d_tracePart_eq_zero {k : ℕ} (hk : Even k) (q : ℤ) :
    (tracePart R q).d (-((k : ℤ) + 1)) (-((k : ℤ) + 2)) = 0 := by
  have : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  change (Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)).map
    ((traceComplex R).d _ _) = 0
  rw [d_traceComplex_eq_zero hk, Functor.map_zero]

/-- Between zero maps the homology of a chain part is the chain part. -/
theorem finrank_homology_tracePart [Nontrivial R] {k : ℕ} {q r : ℤ}
    (h : q = 2 * k ∨ q = 2 * k + 2) (hr : r = -((k : ℤ) + 1))
    (hin : (tracePart R q).d (r + 1) r = 0) (hout : (tracePart R q).d r (r - 1) = 0) :
    Module.finrank R ((tracePart R q).homology r) = 1 := by
  let K := tracePart R q
  have hf : (K.sc r).f = 0 := by
    change K.d ((ComplexShape.down ℤ).prev r) r = 0
    rw [ChainComplex.prev]
    exact hin
  have hg : (K.sc r).g = 0 := by
    change K.d r ((ComplexShape.down ℤ).next r) = 0
    rw [ChainComplex.next]
    exact hout
  let i₁ : (K.sc r).homology ≅ (K.sc r).X₂ :=
    (ShortComplex.HomologyData.ofZeros (K.sc r) hf hg).left.homologyIso
  subst hr
  exact i₁.toLinearEquiv.finrank_eq.trans (finrank_tracePart h)

/-- With models of the projector in the box the complex is the closure. -/
theorem nonempty_homotopyEquiv_traceComplex
    (C : ∀ j : Fin 1, ChainComplex (Mat_ (ShiftedDotted R (colourTwo j + colourTwo j))) ℤ)
    (hb : ∀ j, boundedAbove (C j))
    (hC : ∀ j, ∃ Q, IsCategorifiedProjector (Or.inr rfl) Q ∧
      Nonempty (HomotopyEquiv (C j) Q)) :
    Nonempty (HomotopyEquiv
      (cableBoxComplex loopComponent colourTwo (fun _ => Nat.two_pos) loopCut (Or.inr rfl)
        (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)
      (traceComplex R)) :=
  nonempty_homotopyEquiv_boundedAboveOperation _ _
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable _ _ _ _)) (Or.inr rfl) fun
    | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
    | Sum.inr j => by
      obtain ⟨Q, hQ, ⟨E⟩⟩ := hC j
      obtain ⟨G⟩ := hQ.nonempty_homotopyEquiv (isCategorifiedProjector_twoStrandProjector R)
      exact ⟨E.trans G⟩

section Models

variable (e : circle.Component ≃ Fin 1) (cut : circle.CutPoints circleOrientation)
  (C : ∀ j : Fin 1, ChainComplex (Mat_ (ShiftedDotted R (colourTwo j + colourTwo j))) ℤ)
  (hb : ∀ j, boundedAbove (C j))
  (hC : ∀ j, ∃ Q, IsCategorifiedProjector (Or.inr rfl) Q ∧ Nonempty (HomotopyEquiv (C j) Q))

include hC in
/-- The homology in a bidegree is that of the closure. -/
theorem finrank_homologyPart {i j : ℤ} :
    Module.finrank R (homologyPart (o := circleOrientation) e colourTwo
      (cableBoxComplex e colourTwo (fun _ => Nat.two_pos) cut (Or.inr rfl)
        (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)
      ((ComplexShape.down ℤ).next 0 * ·) i j) =
      Module.finrank R ((tracePart R j).homology (-i)) := by
  obtain rfl : e = loopComponent := Equiv.ext fun _ => Subsingleton.elim _ _
  obtain rfl : cut = loopCut := by
    obtain ⟨d, h₁, h₂⟩ := cut
    obtain rfl : d = loopCut.dart :=
      funext fun q => (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
    rfl
  have : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  obtain ⟨E⟩ := nonempty_homotopyEquiv_traceComplex C hb hC
  have hP : cableNumPositive circle circleOrientation
      (colourMult loopComponent colourTwo) = 0 := by decide +kernel
  have hN : cableNumNegative circle circleOrientation
      (colourMult loopComponent colourTwo) = 0 := by decide +kernel
  have key : ∀ (q r : ℤ), q = j → r = -i →
      Module.finrank R ((((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)
        ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
          (cableBoxComplex loopComponent colourTwo (fun _ => Nat.two_pos) loopCut (Or.inr rfl)
            (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)).homology r) =
        Module.finrank R ((tracePart R j).homology (-i)) := by
    rintro q r rfl rfl
    exact (((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)
      ).mapHomotopyEquiv E).toHomologyIso _).toLinearEquiv.finrank_eq
  refine key _ _ (by simp [hP, hN]) ?_
  simp only [hN, ChainComplex.next]
  push_cast
  ring

include hC in
/-- **Rank one in `(k + 2, 2 k + 2)`**, `k` even: the class of the dotted disk.  For `k = 0` this
is `H^{2,2}`. -/
theorem finrank_homologyPart_next [Nontrivial R] {k : ℕ} (hk : Even k) :
    Module.finrank R (homologyPart (o := circleOrientation) e colourTwo
      (cableBoxComplex e colourTwo (fun _ => Nat.two_pos) cut (Or.inr rfl)
        (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)
      ((ComplexShape.down ℤ).next 0 * ·) ((k : ℤ) + 2) (2 * (k : ℤ) + 2)) = 1 := by
  rw [finrank_homologyPart e cut C hb hC]
  refine finrank_homology_tracePart (k := k + 1) (Or.inl (by push_cast; ring)) (by push_cast; ring)
    ?_ ?_
  · rw [show -((k : ℤ) + 2) + 1 = -((k : ℤ) + 1) by ring]
    exact d_tracePart_eq_zero hk _
  · refine IsZero.eq_of_tgt ?_ _ _
    rw [show -((k : ℤ) + 2) - 1 = -(((k + 2 : ℕ) : ℤ) + 1) by push_cast; ring]
    exact isZero_tracePart (by omega) (by omega)

include hC in
/-- **Rank one in `(k + 1, 2 k + 2)`**, `k ≥ 2` even: the class of the disk. -/
theorem finrank_homologyPart_self [Nontrivial R] {k : ℕ} (hk : Even k) (h1 : 1 ≤ k) :
    Module.finrank R (homologyPart (o := circleOrientation) e colourTwo
      (cableBoxComplex e colourTwo (fun _ => Nat.two_pos) cut (Or.inr rfl)
        (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)
      ((ComplexShape.down ℤ).next 0 * ·) ((k : ℤ) + 1) (2 * (k : ℤ) + 2)) = 1 := by
  rw [finrank_homologyPart e cut C hb hC]
  refine finrank_homology_tracePart (k := k) (Or.inr rfl) rfl ?_ ?_
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine IsZero.eq_of_src ?_ _ _
    rw [show -((m.succ : ℕ) + 1 : ℤ) + 1 = -((m : ℤ) + 1) by push_cast; ring]
    exact isZero_tracePart (by omega) (by omega)
  · rw [show -((k : ℤ) + 1) - 1 = -((k : ℤ) + 2) by ring]
    exact d_tracePart_eq_zero hk _

include hC in
/-- **The homology has infinitely many bidegrees.** -/
theorem infinite_homologyPart [Nontrivial R] :
    {b : ℤ × ℤ | Nontrivial (homologyPart (o := circleOrientation) e colourTwo
      (cableBoxComplex e colourTwo (fun _ => Nat.two_pos) cut (Or.inr rfl)
        (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)
      ((ComplexShape.down ℤ).next 0 * ·) b.1 b.2)}.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun a : ℕ => ((((2 * a : ℕ) : ℤ) + 2), 2 * ((2 * a : ℕ) : ℤ) + 2))
    (fun a b h => by simp only [Prod.mk.injEq] at h; push_cast at h; omega)
    fun a => by
      rw [Set.mem_ofPred_eq]
      by_contra hn
      have : Subsingleton (homologyPart (o := circleOrientation) e colourTwo
          (cableBoxComplex e colourTwo (fun _ => Nat.two_pos) cut (Or.inr rfl)
            (rel_next_of_stepsByOne (Or.inr rfl) 0) C hb)
          ((ComplexShape.down ℤ).next 0 * ·) (((2 * a : ℕ) : ℤ) + 2)
          (2 * ((2 * a : ℕ) : ℤ) + 2)) := not_nontrivial_iff_subsingleton.1 hn
      exact one_ne_zero ((finrank_homologyPart_next e cut C hb hC (k := 2 * a)
        (even_two_mul a)).symm.trans Module.finrank_zero_of_subsingleton)

end Models

end TwoStrand

end BarNatan

end
