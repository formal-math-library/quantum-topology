/-
Tests of the formal complex of a crossing.
-/
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.BarNatan.DotlOperation.Sanity
import Canon.BarNatan.DottedShifted.Sanity
import Canon.BarNatan.DottedPlanar.Sanity
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.JonesWenzl.AboveShift
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.BarNatan.SlotAdditive

/-!
# Tests for the formal complex of a crossing

* Its two terms are the `0`-smoothing in degree `0` and the `1`-smoothing, shifted up by one, in
  degree `1`; all other terms are zero.
* Numbering the points counterclockwise, with the strand through `1` and `3` passing over when
  `oddOver` holds, the `0`-smoothing joins each end of the overstrand to the next point clockwise
  and the `1`-smoothing to the next counterclockwise, so the two crossings have different brackets.
* The saddle enters with coefficient one, and the differential is not zero: closed up into a
  diagram of the unknot with one crossing it is a merge or a split of circles.
* The Khovanov complex of any oriented tangle diagram with one crossing, positive or negative, is
  this bracket placed in the hole of the crossing, with the sign-dependent shifts applied: the
  same summands, the grading shifts moved by `n₊ - 2 n₋`, the same saddle as differential.
* With those shifts it is the skein relation: degrees `0`, `1` and shifts `1`, `2` for a positive
  crossing, degrees `-1`, `0` and shifts `-2`, `-1` for a negative one; and the moved bracket is
  isomorphic to the Khovanov complex of the diagram of one positive or negative crossing.
-/

namespace BarNatan

namespace CrossingBracketSanity

open CategoryTheory

/-- The term in degree `0`: the `0`-smoothing without shift. -/
theorem crossingBracket_X_zero (ov : Bool) :
    (crossingBracket ℚ ov).X 0 = (Mat_.embedding (ShiftedDotted ℚ 4)).obj
      (ShiftedDotted.of ℚ (crossingSmoothing ov false) 0) :=
  dif_pos rfl

/-- The term in degree `1`: the `1`-smoothing shifted up by one. -/
theorem crossingBracket_X_one (ov : Bool) :
    (crossingBracket ℚ ov).X 1 = (Mat_.embedding (ShiftedDotted ℚ 4)).obj
      (ShiftedDotted.of ℚ (crossingSmoothing ov true) 1) := by
  dsimp only [crossingBracket, HomologicalComplex.double]
  rw [if_neg (by decide : ¬ (1 : ℤ) = 0), if_pos rfl]

/-- A term that is a formal sum of one summand has that summand. -/
theorem nonempty_and_forall_eq {M : Mat_ (ShiftedDotted ℚ 4)} {A : ShiftedDotted ℚ 4}
    (h : M = (Mat_.embedding (ShiftedDotted ℚ 4)).obj A) :
    Nonempty M.ι ∧ ∀ x, M.X x = A := by
  subst h
  exact ⟨⟨PUnit.unit⟩, fun _ => rfl⟩

/-- **Which points the smoothings join.**  When the strand through `0` and `2` passes over, the
term in degree `0` joins `0` to `3` and `1` to `2`, and the one in degree `1`, shifted by one,
joins `0` to `1` and `2` to `3`; when the strand through `1` and `3` passes over it is the other
way round. -/
theorem crossingBracket_pairs :
    let HasPairs := fun (ov : Bool) (p : ℤ) (π : Fin 4 → Fin 4) =>
      Nonempty ((crossingBracket ℚ ov).X p).ι ∧ ∀ x : ((crossingBracket ℚ ov).X p).ι,
        (((crossingBracket ℚ ov).X p).X x).obj.shift = p ∧
          (Cob3Dotl.smoothing ℚ (((crossingBracket ℚ ov).X p).X x).obj.obj).pair = π
    HasPairs false 0 ![3, 2, 1, 0] ∧ HasPairs false 1 ![1, 0, 3, 2] ∧
      HasPairs true 0 ![1, 0, 3, 2] ∧ HasPairs true 1 ![3, 2, 1, 0] := by
  intro HasPairs
  have key : ∀ (ov b : Bool) (p : ℤ) (π : Fin 4 → Fin 4),
      (crossingBracket ℚ ov).X p = (Mat_.embedding (ShiftedDotted ℚ 4)).obj
        (ShiftedDotted.of ℚ (crossingSmoothing ov b) p) →
      (∀ i, (crossingSmoothing ov b).pair i = π i) → HasPairs ov p π := by
    intro ov b p π h hπ
    obtain ⟨hne, hX⟩ := nonempty_and_forall_eq h
    exact ⟨hne, fun x => by rw [hX x]; exact ⟨rfl, funext hπ⟩⟩
  exact ⟨key _ _ _ _ (crossingBracket_X_zero false) (by decide),
    key _ _ _ _ (crossingBracket_X_one false) (by decide),
    key _ _ _ _ (crossingBracket_X_zero true) (by decide),
    key _ _ _ _ (crossingBracket_X_one true) (by decide)⟩

/-- The brackets of the two crossings differ. -/
theorem crossingBracket_true_ne_false : crossingBracket ℚ true ≠ crossingBracket ℚ false := by
  intro h
  obtain ⟨h₀, -, h₂, -⟩ := crossingBracket_pairs
  rw [h] at h₂
  obtain ⟨⟨x⟩, hx⟩ := h₀
  exact absurd ((hx x).2.symm.trans (h₂.2 x).2) (by decide)

/-- No term outside the degrees `0` and `1`. -/
theorem crossingBracket_isZero (ov : Bool) (p : ℤ) (h₀ : p ≠ 0) (h₁ : p ≠ 1) :
    Limits.IsZero ((crossingBracket ℚ ov).X p) :=
  HomologicalComplex.isZero_double_X _ _ p h₀ h₁

/-- The diagram of the unknot with one crossing, as a disk with one hole. -/
def curlArcs : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair x := Sum.elim Fin.elim0 (fun y => Sum.inr ⟨0, (![1, 0, 3, 2] : Fin 4 → Fin 4) y.2⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- It is planar. -/
theorem curlArcs_isDrawable : curlArcs.IsDrawable := by decide

/-- The saddle enters with coefficient one: forgetting the shifts gives the saddle cobordism. -/
theorem forget_bracketSaddle (R : Type) [CommRing R] (ov : Bool) :
    (ShiftedDotted.forget R 4).map (bracketSaddle R ov) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob ov false true)) := rfl

/-- The saddle of a crossing is not zero. -/
theorem bracketSaddle_ne_zero (ov : Bool) : bracketSaddle ℚ ov ≠ 0 := by
  intro h0
  have key : ∀ o, ∃ S S',
      (curlArcs.map fun _ => crossingCob o false true).khovanovEntry S S' ≠ 0 := by
    decide +kernel
  refine (DotlOperationSanity.homMk_ne_neg _ (key ov)).1 ?_
  rw [← DottedPlanarSanity.dotMap_ofCobordism, ← ArcDiagram.dotlMap_homMk ℚ curlArcs
    curlArcs_isDrawable]
  have h1 := congrArg InducedWideCategory.Hom.hom h0
  have h2 := (ArcDiagram.isSlotAdditive_shiftedDotOp ℚ curlArcs curlArcs_isDrawable).map_eq_zero
    (X := fun _ => ShiftedDotted.of ℚ (crossingSmoothing ov false) 0)
    (Y := fun _ => ShiftedDotted.of ℚ (crossingSmoothing ov true) 1)
    (fun _ => bracketSaddle ℚ ov) 0 h0
  exact congrArg InducedWideCategory.Hom.hom h2

/-- The differential of the complex of a crossing is not zero. -/
theorem crossingBracket_d_ne_zero (ov : Bool) : (crossingBracket ℚ ov).d 0 1 ≠ 0 := by
  intro h
  rw [crossingBracket, HomologicalComplex.double_d _ _ (by decide : (0 : ℤ) ≠ 1)] at h
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h
  exact bracketSaddle_ne_zero ov
    ((Mat_.embedding (ShiftedDotted ℚ 4)).map_injective (h.trans (Functor.map_zero _ _ _).symm))

/-- The two linked copies: the complex of a crossing in either direction is, for rising
differentials, the bracket. -/
theorem crossingHole_up (ov : Bool) :
    crossingHole ℚ (show (ComplexShape.up ℤ).Rel 0 1 by simp) ov = crossingBracket ℚ ov :=
  rfl

variable (R : Type) [CommRing R] {s : List Bool}

/-- The height of a state of a diagram with one crossing. -/
theorem cubeHeight_unique {ι : Type} [Fintype ι] [Unique ι] (t : ι → Bool) :
    cubeHeight t = if t default = true then 1 else 0 := by
  unfold cubeHeight
  rw [Finset.univ_unique, Finset.filter_singleton]
  split_ifs <;> simp

/-- **The source's complex back, objects.**  For an oriented diagram with one crossing the
Khovanov complex has one summand in the degree `p - n₋` for `p = 0` and `p = 1`, and it is the
smoothing of the bracket in degree `p` placed in the hole of the crossing, shifted further by
`n₊ - 2 n₋`. -/
theorem crossingBracket_eq_khovanov_X (T : OrientedTangleDiagram s) [Unique T.Crossing]
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (e : Bool) :
    let Kh := (dottedKhovanovComplex R T lo so).obj.X (cond e 1 0 - T.numNegative)
    let B := (crossingBracket R (T.oddOver default)).X (cond e 1 0)
    Fintype.card Kh.ι = 1 ∧ Fintype.card B.ι = 1 ∧ ∀ (i : Kh.ι) (j : B.ι),
      (Kh.X i).obj.shift = (B.X j).obj.shift + T.numPositive - 2 * T.numNegative ∧
        Cob3Dotl.smoothing R (Kh.X i).obj.obj =
          T.arcs.smoothing fun _ => Cob3Dotl.smoothing R (B.X j).obj.obj := by
  intro Kh B
  have hB : B = (Mat_.embedding (ShiftedDotted R 4)).obj (ShiftedDotted.of R
      (crossingSmoothing (T.oddOver default) e) (cond e 1 0)) := by
    cases e
    · exact dif_pos rfl
    · dsimp only [B, crossingBracket, HomologicalComplex.double, cond_true]
      rw [if_neg (by decide : ¬ (1 : ℤ) = 0), if_pos rfl]
  clear_value B
  subst hB
  refine ⟨?_, rfl, fun i j => ?_⟩
  · refine (DottedShiftedSanity.card_dottedKhovanovComplex_X R T lo so _).trans ?_
    rw [sub_add_cancel]
    refine Finset.card_eq_one.2 ⟨fun _ => e, Finset.ext fun t => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, cubeHeight_unique]
    constructor
    · rintro ⟨-, ht⟩
      funext x
      rw [Subsingleton.elim x default]
      cases e <;> cases h' : t default <;> simp [h'] at ht ⊢
    · rintro rfl
      cases e <;> simp
  · obtain ⟨hi, hh⟩ := DottedShiftedSanity.dottedKhovanovComplex_X_apply R T lo so _ i
    rw [sub_add_cancel, cubeHeight_unique] at hh
    change Kh.X i = _ at hi
    rw [hi]
    refine ⟨?_, congrArg (fun f => T.arcs.smoothing f) (funext fun x => ?_)⟩
    · show cond e 1 0 - (T.numNegative : ℤ) + T.numPositive - T.numNegative =
        cond e 1 0 + T.numPositive - 2 * T.numNegative
      omega
    · show crossingSmoothing (T.oddOver x) _ = crossingSmoothing (T.oddOver default) e
      rw [Subsingleton.elim x default]
      congr 1
      revert hh
      cases cubeVertex so T.numNegative _ i default <;> cases e <;> simp

/-- **The source's complex back, differential.**  Its one differential is the saddle of the
bracket placed in the hole of the crossing, with coefficient one. -/
theorem crossingBracket_eq_khovanov_d (T : OrientedTangleDiagram s) [Unique T.Crossing]
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (a : Fin (cubeLayer T.Crossing T.numNegative (-T.numNegative)).card)
    (b : Fin (cubeLayer T.Crossing T.numNegative (-T.numNegative + 1)).card) :
    (ShiftedDotted.forget R s.length).map
        ((dottedKhovanovComplex R T lo so).obj.d (-T.numNegative) (-T.numNegative + 1) a b) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism
        (T.cubeCob (cubeVertex so T.numNegative (-T.numNegative) a)
          (cubeVertex so T.numNegative (-T.numNegative + 1) b))) ∧
      cubeVertex so T.numNegative (-T.numNegative) a = (fun _ => false) ∧
      cubeVertex so T.numNegative (-T.numNegative + 1) b = fun _ => true := by
  have ha := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so _ _ a)
  have hb := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so _ _ b)
  rw [cubeHeight_unique] at ha hb
  have hu : cubeVertex so T.numNegative (-T.numNegative) a default = false := by
    cases h : cubeVertex so T.numNegative (-T.numNegative) a default <;> simp [h] at ha ⊢
  have hv : cubeVertex so T.numNegative (-T.numNegative + 1) b default = true := by
    cases h : cubeVertex so T.numNegative (-T.numNegative + 1) b default <;> simp [h] at hb ⊢
  refine ⟨?_, funext fun x => by rw [Subsingleton.elim x default, hu], funext fun x => by
    rw [Subsingleton.elim x default, hv]⟩
  rw [DottedShiftedSanity.dottedKhovanovComplex_d_apply, cubeEdge, if_pos]
  · have hs : cubeSign lo (cubeVertex so T.numNegative (-T.numNegative) a)
        (cubeVertex so T.numNegative (-T.numNegative + 1) b) = 1 := by
      have hz : ∀ x, ¬ cubeVertex so T.numNegative (-T.numNegative) a x = true := fun x h => by
        rw [Subsingleton.elim x default, hu] at h; exact Bool.false_ne_true h
      simp [cubeSign, hz]
    rw [hs, one_smul]
  · refine ⟨fun x _ => ?_, ?_⟩
    · rw [Subsingleton.elim x default, hv]
    · rw [cubeHeight_unique, cubeHeight_unique, hu, hv]
      rfl

/-! ### Both signs -/

/-- The bracket moved by the shifts of Definition 6.4 for `n₊` positive and `n₋` negative
crossings: by `-n₋` in the homological and by `n₊ - 2 n₋` in the quantum degree. -/
noncomputable abbrev normalised (R : Type) [CommRing R] (ov : Bool) (np nn : ℕ) :
    CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ :=
  shiftedComplex (ShiftedDotted.shiftBy R 4 ((np : ℤ) - 2 * nn)) (-(nn : ℤ)) (Or.inl rfl)
    (crossingBracket R ov)

/-- Moving a formal sum of one summand. -/
theorem mapMat_shiftBy_embedding (s m : ℤ) (O : Smoothing 4) :
    (ShiftedDotted.shiftBy R 4 s).mapMat_.obj
        ((Mat_.embedding (ShiftedDotted R 4)).obj (ShiftedDotted.of R O m)) =
      (Mat_.embedding (ShiftedDotted R 4)).obj (ShiftedDotted.of R O (m + s)) := rfl

/-- The two terms after the shifts. -/
theorem normalised_X (ov e : Bool) (np nn : ℕ) :
    (normalised R ov np nn).X (cond e 1 0 - nn) = (Mat_.embedding (ShiftedDotted R 4)).obj
      (ShiftedDotted.of R (crossingSmoothing ov e) (cond e 1 0 + ((np : ℤ) - 2 * nn))) := by
  refine Eq.trans (congrArg (ShiftedDotted.shiftBy R 4 _).mapMat_.obj ?_)
    (mapMat_shiftBy_embedding R _ (cond e 1 0) _)
  rw [sub_neg_eq_add, sub_add_cancel]
  cases e
  · exact dif_pos rfl
  · dsimp only [crossingBracket, HomologicalComplex.double, cond_true]
    rw [if_neg (by decide : ¬ (1 : ℤ) = 0), if_pos rfl]

/-- **The two crossings of the skein relation.**  With the shifts of a positive crossing the
smoothings sit in the degrees `0`, `1` with the quantum shifts `1`, `2`, and with those of a
negative crossing in the degrees `-1`, `0` with the shifts `-2`, `-1`. -/
theorem normalised_sign (ov : Bool) :
    let M := fun (b : Bool) (m : ℤ) => (Mat_.embedding (ShiftedDotted R 4)).obj
      (ShiftedDotted.of R (crossingSmoothing ov b) m)
    (normalised R ov 1 0).X 0 = M false 1 ∧ (normalised R ov 1 0).X 1 = M true 2 ∧
      (normalised R ov 0 1).X (-1) = M false (-2) ∧ (normalised R ov 0 1).X 0 = M true (-1) :=
  ⟨normalised_X R ov false 1 0, normalised_X R ov true 1 0, normalised_X R ov false 0 1,
    normalised_X R ov true 0 1⟩

/-- Two strands that cross in the middle of the disk, entering at the ends `0` and `1`; the
crossing is negative when the strand through the ends `1` and `3` is on top. -/
def crossingTangle (ov : Bool) : OrientedTangleDiagram [true, true, false, false] where
  numCrossings := 1
  arcs := ArcDiagram.radial 4
  oddOver := fun _ => ov
  regions := 4
  region := Sum.elim ![1, 2, 3, 0] fun y => ![0, 1, 2, 3] y.2
  base := fun _ => 0
  sides := Fin.elim0
  isRegions := by unfold ArcDiagram.IsRegions; decide +kernel
  start := Sum.elim ![true, true, false, false] fun y => ![false, false, true, true] y.2
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- No term outside the degrees `0` and `1`, over any ring. -/
theorem isZero_crossingBracket_X (ov : Bool) (p : ℤ) (h₀ : p ≠ 0) (h₁ : p ≠ 1) :
    Limits.IsZero ((crossingBracket R ov).X p) :=
  HomologicalComplex.isZero_double_X _ _ p h₀ h₁

/-- Both signs occur. -/
theorem numPositive_crossingTangle :
    (crossingTangle false).numPositive = 1 ∧ (crossingTangle false).numNegative = 0 ∧
      (crossingTangle true).numPositive = 0 ∧ (crossingTangle true).numNegative = 1 := by
  decide +kernel

local instance (ov : Bool) : Unique (crossingTangle ov).Crossing := inferInstanceAs (Unique (Fin 1))

/-- Outside two degrees the complex of a diagram with one crossing vanishes. -/
theorem isZero_khovanov (ov : Bool) (lo : LinearOrder (crossingTangle ov).Crossing)
    (so : LinearOrder (crossingTangle ov).State) (j : ℤ)
    (hj : ¬ ∃ e : Bool, j = cond e 1 0 - (crossingTangle ov).numNegative) :
    Limits.IsZero ((dottedKhovanovComplex R (crossingTangle ov) lo so).obj.X j) := by
  have : IsEmpty ((dottedKhovanovComplex R (crossingTangle ov) lo so).obj.X j).ι := by
    refine ⟨fun i => hj ?_⟩
    obtain ⟨-, hh⟩ := DottedShiftedSanity.dottedKhovanovComplex_X_apply R _ lo so j i
    rw [cubeHeight_unique] at hh
    refine ⟨cubeVertex so _ j i default, ?_⟩
    revert hh
    cases cubeVertex so (crossingTangle ov).numNegative j i default <;> simp <;> omega
  exact isZero_mat_of_isEmpty _

/-- A complex with two terms in neighbouring degrees is the complex of one morphism. -/
theorem nonempty_iso_double {C : Type*} [Category C] [Preadditive C] [Limits.HasZeroObject C]
    (K : CochainComplex C ℤ) (a : ℤ) {X₀ X₁ : C} (g : X₀ ⟶ X₁) (e₀ : K.X a ≅ X₀)
    (e₁ : K.X (a + 1) ≅ X₁) (hz : ∀ j, j ≠ a → j ≠ a + 1 → Limits.IsZero (K.X j))
    (comm : K.d a (a + 1) ≫ e₁.hom = e₀.hom ≫ g) :
    Nonempty (K ≅ HomologicalComplex.double g (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl)) := by
  classical
  have h : a ≠ a + 1 := by omega
  let φ := HomologicalComplex.mkHomFromDouble (K := K) (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl)
    h e₀.inv e₁.inv (by rw [Iso.inv_comp_eq, ← Category.assoc, ← comm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
    (fun b hb => (hz b (by rintro rfl; simp at hb; omega)
      (by rintro rfl; simp at hb)).eq_of_tgt _ _)
  have : ∀ j, IsIso (φ.f j) := fun j => by
    by_cases h₀ : j = a
    · subst h₀
      rw [HomologicalComplex.mkHomFromDouble_f₀]
      infer_instance
    by_cases h₁ : j = a + 1
    · subst h₁
      rw [HomologicalComplex.mkHomFromDouble_f₁]
      infer_instance
    exact Limits.isIso_of_source_target_iso_zero _
      (HomologicalComplex.isZero_double_X _ _ j h₀ h₁).isoZero (hz j h₀ h₁).isoZero
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨(asIso φ).symm⟩

/-- The differential of the moved bracket is the moved saddle. -/
theorem mapMat_shiftBy_d (ov : Bool) (s : ℤ) {p q : ℤ} (hp : p = 0) (hq : q = 1)
    (h₀ : (ShiftedDotted.shiftBy R 4 s).mapMat_.obj ((crossingBracket R ov).X p) =
      (Mat_.embedding (ShiftedDotted R 4)).obj
        (ShiftedDotted.of R (crossingSmoothing ov false) (0 + s)))
    (h₁ : (ShiftedDotted.shiftBy R 4 s).mapMat_.obj ((crossingBracket R ov).X q) =
      (Mat_.embedding (ShiftedDotted R 4)).obj
        (ShiftedDotted.of R (crossingSmoothing ov true) (1 + s))) :
    (ShiftedDotted.shiftBy R 4 s).mapMat_.map ((crossingBracket R ov).d p q) ≫ eqToHom h₁ =
      eqToHom h₀ ≫ (Mat_.embedding (ShiftedDotted R 4)).map
        ((ShiftedDotted.shiftBy R 4 s).map (bracketSaddle R ov)) := by
  subst hp hq
  have key : ∀ {M N : Mat_ (ShiftedDotted R 4)} (A B : ShiftedDotted R 4) (f : A ⟶ B)
      (eM : M = (Mat_.embedding _).obj A) (eN : N = (Mat_.embedding _).obj B)
      (h₀ : (ShiftedDotted.shiftBy R 4 s).mapMat_.obj M =
        (Mat_.embedding _).obj ((ShiftedDotted.shiftBy R 4 s).obj A))
      (h₁ : (ShiftedDotted.shiftBy R 4 s).mapMat_.obj N =
        (Mat_.embedding _).obj ((ShiftedDotted.shiftBy R 4 s).obj B)),
      (ShiftedDotted.shiftBy R 4 s).mapMat_.map
          (eqToHom eM ≫ (Mat_.embedding _).map f ≫ eqToHom eN.symm) ≫ eqToHom h₁ =
        eqToHom h₀ ≫ (Mat_.embedding _).map ((ShiftedDotted.shiftBy R 4 s).map f) := by
    rintro M N A B f rfl rfl h₀ h₁
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hd : (crossingBracket R ov).d 0 1 = _ :=
    HomologicalComplex.double_d ((Mat_.embedding (ShiftedDotted R 4)).map (bracketSaddle R ov))
      (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide : (0 : ℤ) ≠ 1)
  exact (congrArg (fun f => (ShiftedDotted.shiftBy R 4 s).mapMat_.map f ≫ eqToHom h₁) hd).trans
    (key _ _ (bracketSaddle R ov) (dif_pos rfl) (by
      dsimp only [crossingBracket, HomologicalComplex.double]
      rw [if_neg (by decide : ¬ (1 : ℤ) = 0), if_pos rfl]) h₀ h₁)

/-- An isomorphism of formal sums of one summand. -/
noncomputable def oneSummandIso {M : Mat_ (ShiftedDotted R 4)} {A : ShiftedDotted R 4}
    (hM : Fintype.card M.ι = 1) (u : ∀ i, M.X i ≅ A) :
    M ≅ (Mat_.embedding (ShiftedDotted R 4)).obj A :=
  matIsoOfEquiv (N := (Mat_.embedding (ShiftedDotted R 4)).obj A)
    (Fintype.equivOfCardEq (β := PUnit.{1}) (hM.trans Fintype.card_punit.symm)) u

/-- The moved bracket is the complex of the moved saddle. -/
theorem nonempty_normalised_iso_double (ov : Bool) (np nn : ℕ) :
    Nonempty (normalised R ov np nn ≅ HomologicalComplex.double
      ((Mat_.embedding (ShiftedDotted R 4)).map
        ((ShiftedDotted.shiftBy R 4 ((np : ℤ) - 2 * nn)).map (bracketSaddle R ov)))
      (show (ComplexShape.up ℤ).Rel (-(nn : ℤ)) (-(nn : ℤ) + 1) from rfl)) := by
  have h₀ := (congrArg (normalised R ov np nn).X
    (show -(nn : ℤ) = cond false 1 0 - nn by simp)).trans (normalised_X R ov false np nn)
  have h₁ := (congrArg (normalised R ov np nn).X
    (show -(nn : ℤ) + 1 = cond true 1 0 - nn by simp; omega)).trans (normalised_X R ov true np nn)
  refine nonempty_iso_double _ _ _ (eqToIso h₀) (eqToIso h₁)
    (fun j h₀ h₁ => ?_) (mapMat_shiftBy_d R ov _ (by omega) (by omega) h₀ h₁)
  have := additive_mapMat (ShiftedDotted.shiftBy R 4 ((np : ℤ) - 2 * nn))
  exact Functor.map_isZero (ShiftedDotted.shiftBy R 4 ((np : ℤ) - 2 * nn)).mapMat_ (isZero_crossingBracket_X R ov (j - -(nn : ℤ)) (by omega) (by omega))

variable (ov : Bool) (lo : LinearOrder (crossingTangle ov).Crossing)
  (so : LinearOrder (crossingTangle ov).State)

/-- The states and the terms of the complex of one crossing. -/
theorem khovanov_X (e : Bool) (j : ℤ) (hj : j = cond e 1 0 - (crossingTangle ov).numNegative)
    (i : ((dottedKhovanovComplex R (crossingTangle ov) lo so).obj.X j).ι) :
    cubeVertex so (crossingTangle ov).numNegative j i = (fun _ => e) ∧
      ((dottedKhovanovComplex R (crossingTangle ov) lo so).obj.X j).X i = ShiftedDotted.of R
        ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing ov e)
        (cond e 1 0 + ((crossingTangle ov).numPositive - 2 * (crossingTangle ov).numNegative)) := by
  subst hj
  obtain ⟨hi, hh⟩ := DottedShiftedSanity.dottedKhovanovComplex_X_apply R _ lo so _ i
  rw [sub_add_cancel, cubeHeight_unique] at hh
  have hv : cubeVertex so (crossingTangle ov).numNegative _ i = fun _ => e := funext fun x => by
    rw [Subsingleton.elim x default]
    revert hh
    cases cubeVertex so (crossingTangle ov).numNegative _ i default <;> cases e <;> simp
  refine ⟨hv, hi.trans ?_⟩
  rw [hv]
  exact congrArg (ShiftedDotted.of R _) (by omega)

/-- The saddle of the crossing placed into the radial disk, between shifted smoothings. -/
noncomputable def radialSaddle (s : ℤ) :
    ShiftedDotted.of R ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing ov false)
        (0 + s) ⟶
      ShiftedDotted.of R ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing ov true)
        (1 + s) :=
  (ShiftedDotted.shiftBy R 4 s).map
    (ShiftedDotted.homMk R
      (X := ShiftedDotted.of R ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing ov false) 0)
      (Y := ShiftedDotted.of R ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing ov true) 1)
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism
        ((ArcDiagram.radial 4).map fun _ => crossingCob ov false true)))
      (by
        have hd : (DottedCobordism.ofCobordism
            ((ArcDiagram.radial 4).map fun _ => crossingCob ov false true)).deg = -1 := by
          rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism]
          exact ((crossingTangle ov).toTangleDiagram.degree_cubeCob_of_isCubeEdge
            (s := fun _ => false) (s' := fun _ => true) (by
              refine ⟨fun x _ => rfl, ?_⟩
              rw [cubeHeight_unique, cubeHeight_unique]; rfl)).trans (by
              rw [cubeHeight_unique, cubeHeight_unique]; rfl)
        have hm := Cob3Dotl.homMk_mem_homogeneous (R := R) (DottedCobordism.ofCobordism
          ((ArcDiagram.radial 4).map fun _ => crossingCob ov false true))
        rw [hd] at hm
        exact hm))

/-- The planar unit carries the placed saddle to the saddle. -/
theorem radialSaddle_comp (s : ℤ) :
    radialSaddle R ov s ≫ (ShiftedDotted.isoOfIso R
        (ArcDiagram.radialIso (crossingSmoothing ov true)) (rfl : 1 + s = 1 + s)).hom =
      (ShiftedDotted.isoOfIso R (ArcDiagram.radialIso (crossingSmoothing ov false))
        (rfl : 0 + s = 0 + s)).hom ≫ (ShiftedDotted.shiftBy R 4 s).map (bracketSaddle R ov) := by
  refine (ShiftedDotted.forget R 4).map_injective ?_
  refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (Functor.map_comp _ _ _).symm)
  refine Eq.trans (congrArg (· ≫ _) ?_) (ArcDiagram.dotlMap_radial_comp R
    (ArcDiagram.isDrawable_radial 4)
    (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob ov false true))))
  rw [ArcDiagram.dotlMap_homMk, DottedPlanarSanity.dotMap_ofCobordism]
  rfl

/-- Morphisms of shifted smoothings with the same cobordism are the same. -/
theorem heq_of_forget {A A' B B' : ShiftedDotted R 4} (hA : A = A') (hB : B = B') (f : A ⟶ B)
    (g : A' ⟶ B') (h : HEq ((ShiftedDotted.forget R 4).map f) ((ShiftedDotted.forget R 4).map g)) :
    HEq f g := by
  subst hA hB
  exact heq_of_eq ((ShiftedDotted.forget R 4).map_injective (eq_of_heq h))

/-- Equal states have equal edges. -/
theorem heq_cubeCob {k : ℕ} (T : TangleDiagram k) {t t' u u' : T.State} (ht : t = u)
    (ht' : t' = u') :
    HEq (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob t t')))
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob u u'))) := by
  subst ht ht'
  rfl

/-- A morphism between formal sums of one summand, read in renamed summands. -/
theorem comp_oneSummandIso {M N : Mat_ (ShiftedDotted R 4)} {A A' B B' : ShiftedDotted R 4}
    (hM : ∀ i, M.X i = A) (hN : ∀ i, N.X i = B) (cM : Fintype.card M.ι = 1)
    (cN : Fintype.card N.ι = 1) (d : M ⟶ N) (F : A ⟶ B) (hF : ∀ i w, HEq (d i w) F)
    (p : A ≅ A') (q : B ≅ B') (g : A' ⟶ B') (h : F ≫ q.hom = p.hom ≫ g) :
    d ≫ (oneSummandIso R cN fun i => eqToIso (hN i) ≪≫ q).hom =
      (oneSummandIso R cM fun i => eqToIso (hM i) ≪≫ p).hom ≫
        (Mat_.embedding (ShiftedDotted R 4)).map g := by
  classical
  ext i ⟨⟩
  obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.1 cN
  refine (Mat_.comp_apply _ _ i _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ i _).symm)
  refine (Fintype.sum_eq_single w fun x hx => absurd (hw x) hx).trans
    (Eq.trans ?_ (Fintype.sum_eq_single PUnit.unit fun x hx => absurd rfl hx).symm)
  refine Eq.trans (congrArg (_ ≫ ·) (matIsoOfEquiv_hom_apply _ _ w)) (Eq.trans ?_
    (congrArg (· ≫ _) (matIsoOfEquiv_hom_apply _ _ i)).symm)
  have key : ∀ {X Y : ShiftedDotted R 4} (f : X ⟶ Y) (hX : X = A) (hY : Y = B), HEq f F →
      f ≫ (eqToIso hY ≪≫ q).hom = (eqToIso hX ≪≫ p).hom ≫ g := by
    rintro X Y f rfl rfl hf
    rw [eq_of_heq hf]
    simpa using h
  exact key _ (hM i) (hN w) (hF i w)

/-- The complex of one crossing is the complex of the moved saddle. -/
theorem nonempty_khovanov_iso_double :
    Nonempty ((dottedKhovanovComplex R (crossingTangle ov) lo so).obj ≅ HomologicalComplex.double
      ((Mat_.embedding (ShiftedDotted R 4)).map
        ((ShiftedDotted.shiftBy R 4
          ((crossingTangle ov).numPositive - 2 * (crossingTangle ov).numNegative)).map
            (bracketSaddle R ov)))
      (show (ComplexShape.up ℤ).Rel (-((crossingTangle ov).numNegative : ℤ))
        (-((crossingTangle ov).numNegative : ℤ) + 1) from rfl)) := by
  have ha : -((crossingTangle ov).numNegative : ℤ) =
      cond false 1 0 - (crossingTangle ov).numNegative := by simp
  have hb : -((crossingTangle ov).numNegative : ℤ) + 1 =
      cond true 1 0 - (crossingTangle ov).numNegative := by simp; omega
  refine nonempty_iso_double _ _ _ _ _ (fun j h₀ h₁ => isZero_khovanov R ov lo so j (by
      rintro ⟨e, rfl⟩
      cases e <;> simp at h₀ h₁
      all_goals omega))
    (comp_oneSummandIso R (fun i => (khovanov_X R ov lo so false _ ha i).2)
      (fun i => (khovanov_X R ov lo so true _ hb i).2)
      (by rw [ha]; exact (crossingBracket_eq_khovanov_X R _ lo so false).1)
      (by rw [hb]; exact (crossingBracket_eq_khovanov_X R _ lo so true).1) _
      (radialSaddle R ov _) (fun i w => ?_) _ _ _ (radialSaddle_comp R ov _))
  have hd := (crossingBracket_eq_khovanov_d R (crossingTangle ov) lo so i w).1
  exact heq_of_forget R (khovanov_X R ov lo so false _ ha i).2
    (khovanov_X R ov lo so true _ hb w).2 _ _ ((heq_of_eq hd).trans
      (heq_cubeCob R _ (khovanov_X R ov lo so false _ ha i).1
        (khovanov_X R ov lo so true _ hb w).1))

/-- **Definition 6.4 back, for both signs**: the Khovanov complex of the diagram of one positive
or negative crossing is the bracket moved by the shifts of that definition, saddle included. -/
theorem nonempty_khovanov_iso_normalised :
    Nonempty ((dottedKhovanovComplex R (crossingTangle ov) lo so).obj ≅
      normalised R ov (crossingTangle ov).numPositive (crossingTangle ov).numNegative) := by
  obtain ⟨eL⟩ := nonempty_normalised_iso_double R ov (crossingTangle ov).numPositive
    (crossingTangle ov).numNegative
  obtain ⟨eK⟩ := nonempty_khovanov_iso_double R ov lo so
  exact ⟨eK ≪≫ eL.symm⟩

end CrossingBracketSanity

end BarNatan
