/-
Tests for stacking of crossingless tangles, shifts and complexes of single tangles.
-/
import Canon.BarNatan.DottedShifted.Sanity
import Canon.KTheory.Functoriality
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandProjector
import Canon.Lemmas.Bicategory.Hcomp
import Mathlib.Algebra.Polynomial.Laurent
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.SummandBound
import Canon.Lemmas.BarNatan.TwoTermComplex
import Canon.Lemmas.TemperleyLieb.ComposeLaws

/-!
# Tests for stacking

Stacking two shifted smoothings stacks their Temperley–Lieb diagrams, the first on top, adds the
circles closed on the seam and adds the shifts; on complexes the degrees add up and the
differential of the lower factor carries the sign of the degree of the upper summand.  The shift is
the power of `q` of a class: the split Grothendieck group is acted on by the Laurent polynomials,
`q` moving shifts up by one, and the shift of a smoothing can be read off its class.
-/

namespace BarNatan

open CategoryTheory

namespace StackingSanity

variable {R : Type} [CommRing R] {m n a b c : ℕ}

/-- A diagram read as a smoothing gives the diagram back. -/
theorem toDiagram_ofDiagram (D : TemperleyLiebB.Diagram m n) :
    (Smoothing.ofDiagram D).toDiagram = D :=
  Subtype.ext (funext fun x => by simp [Smoothing.toDiagram, Smoothing.ofDiagram])

/-- A diagram read as a smoothing has no circle. -/
theorem loopCount_ofDiagram (D : TemperleyLiebB.Diagram m n) :
    (Smoothing.ofDiagram D).loopCount = 0 :=
  Fintype.card_fin 0

/-- The shift of `O{m}` is `m`. -/
theorem shift_of {k : ℕ} (O : Smoothing k) (s : ℤ) : (ShiftedDotted.of R O s).shift = s :=
  rfl

/-- Two tangles that differ by their shift only have different shifts. -/
theorem shift_of_injective {k : ℕ} (O : Smoothing k) {s t : ℤ}
    (h : (ShiftedDotted.of R O s).shift = (ShiftedDotted.of R O t).shift) : s = t :=
  h

/-- A morphism from `O{m}` to `O'{m'}` is homogeneous of degree `m - m'`. -/
theorem hom_mem_homogeneous_shift {k : ℕ} {O O' : Smoothing k} {s t : ℤ}
    (f : ShiftedDotted.of R O s ⟶ ShiftedDotted.of R O' t) :
    f.hom ∈ Cob3Dotl.homogeneous R O O'
      ((ShiftedDotted.of R O s).shift - (ShiftedDotted.of R O' t).shift) :=
  f.property

/-- A single arc. -/
def capSmoothing : Smoothing (2 + 0) :=
  Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt 0 (le_refl 0))

/-- One dot on an arc has degree `-2`, so it maps `O{s}` to `O{t}` with `s - t = -2`. -/
theorem exists_dot_hom (s : ℤ) :
    let C : DottedCobordism capSmoothing capSmoothing :=
      { DottedCobordism.id capSmoothing with dots := fun _ => 1, dots_congr := fun _ _ _ => rfl }
    ∃ f : ShiftedDotted.of R capSmoothing s ⟶ ShiftedDotted.of R capSmoothing (s + 2),
      f.hom = Cob3Dotl.homMk R C ∧
        (ShiftedDotted.of R capSmoothing s).shift -
          (ShiftedDotted.of R capSmoothing (s + 2)).shift = C.deg := by
  intro C
  have hC : C.deg = -2 := by decide +kernel
  refine ⟨ShiftedDotted.homMk R (Cob3Dotl.homMk R C) ?_, rfl, ?_⟩
  · have h := Cob3Dotl.homMk_mem_homogeneous (R := R) C
    have e : C.deg = s - (s + 2) := by omega
    rw [e] at h
    exact h
  · rw [hC]
    show s - (s + 2) = -2
    omega

/-- **The disk fixes the shift**: it is a morphism between the empty smoothing and the circle exactly
when the shift falls by its degree `1`, and the disk with one dot exactly when it rises by `1`. -/
theorem exists_cup_hom_iff_shift [Nontrivial R] (m m' : ℤ) :
    let X := ShiftedDotted.of R (Smoothing.circles 0) m
    let Y := ShiftedDotted.of R (Smoothing.circles 1) m'
    ((∃ g : X ⟶ Y, g.hom = Cob3Dotl.homMk R (DottedCobordism.cup 0)) ↔
      X.shift - Y.shift = 1) ∧
    ((∃ g : X ⟶ Y, g.hom = Cob3Dotl.homMk R (DottedCobordism.cup 1)) ↔
      X.shift - Y.shift = -1) :=
  DottedShiftedSanity.exists_map_eq_homMk_cup_iff R m m'

/-- **Delooping**: a circle is the direct sum of two empty smoothings whose shifts are one above
and one below its own. -/
theorem exists_delooping_shift (m : ℤ) :
    let X := ShiftedDotted.of R (Smoothing.circles 1) m
    ∃ (Y Z : ShiftedDotted R 0) (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) (i₁ : Y ⟶ X) (i₂ : Z ⟶ X),
      Y.smoothing.loopCount = 0 ∧ Z.smoothing.loopCount = 0 ∧
        Y.shift = X.shift + 1 ∧ Z.shift = X.shift - 1 ∧
        i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₁ ≫ p₂ = 0 ∧ i₂ ≫ p₁ = 0 ∧
          p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
  obtain ⟨a, b, a', b', -, h⟩ := DottedShiftedSanity.exists_delooping R m
  exact ⟨_, _, a, b, a', b', Fintype.card_fin 0, Fintype.card_fin 0, rfl, rfl, h⟩

/-- **No morphism changes the shift for free**: the identity cobordism of the empty smoothing is a
morphism between two shifts of it exactly when they are equal. -/
theorem exists_id_hom_iff_shift [Nontrivial R] (m m' : ℤ) :
    let X := ShiftedDotted.of R (Smoothing.circles 0) m
    let Y := ShiftedDotted.of R (Smoothing.circles 0) m'
    (∃ g : X ⟶ Y, g.hom = 𝟙 (Cob3Dotl.of R (Smoothing.circles 0))) ↔ X.shift = Y.shift := by
  refine ⟨fun ⟨g, hg⟩ => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := DottedShiftedSanity.exists_map_eq_homMk R
      (DottedCobordism.cup 0) m' (m' - 1) (DottedCobordism.deg_cup_zero.trans (by ring))
    have h := ((DottedShiftedSanity.exists_map_eq_homMk_cup_iff R m (m' - 1)).1).1
      ⟨g ≫ d, ((ShiftedDotted.forget R 0).map_comp g d).trans
        ((congrArg₂ (· ≫ ·) hg hd).trans (Category.id_comp (Cob3Dotl.homMk R (DottedCobordism.cup 0))))⟩
    show m = m'
    omega
  · intro h
    obtain rfl : m = m' := h
    exact ⟨𝟙 _, rfl⟩

/-! ### The shift as the grading of morphisms and as a power of `q` -/

/-- A nonzero cobordism is a morphism of degree `0` exactly when the shift of its source less
that of its target is its degree. -/
theorem exists_hom_iff_shift {k : ℕ} (X Y : ShiftedDotted R k)
    (C : DottedCobordism X.smoothing Y.smoothing) (hC : Cob3Dotl.homMk R C ≠ 0) :
    (∃ f : X ⟶ Y, f.hom = Cob3Dotl.homMk R C) ↔ X.shift - Y.shift = C.deg := by
  have hd : Cob3Dotl.homMk R C ∈ Cob3Dotl.homDeg R X.smoothing Y.smoothing C.deg := by
    rw [← Cob3Dotl.homogeneous_eq_homDeg]
    exact Cob3Dotl.homMk_mem_homogeneous C
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h => ?_⟩
  · by_contra hne
    have hm : Cob3Dotl.homMk R C ∈
        Cob3Dotl.homDeg R X.smoothing Y.smoothing (X.shift - Y.shift) := by
      rw [← Cob3Dotl.homogeneous_eq_homDeg, ← hf]
      exact f.property
    exact hC ((Cob3Dotl.degPart_of_mem R hd).symm.trans
      (Cob3Dotl.degPart_of_mem_of_ne R hm hne))
  · refine ⟨ShiftedDotted.homMk R (Cob3Dotl.homMk R C) ?_, rfl⟩
    show Cob3Dotl.homMk R C ∈
      Cob3Dotl.homogeneous R X.smoothing Y.smoothing (X.shift - Y.shift)
    rw [h]
    exact Cob3Dotl.homMk_mem_homogeneous C

/-- The saddle out of two vertical strands is not zero. -/
theorem homMk_saddle_ne_zero [Nontrivial R] : Cob3Dotl.homMk R TwoStrand.saddle ≠ 0 := by
  intro h
  obtain ⟨f, hf, hfh⟩ := TwoStrand.stackTop_diff R 0
  have h0 : TwoStrand.diff R 0 = 0 := WideSubcategory.hom_ext _ h
  rw [h0, Functor.map_zero] at hf
  have hf0 : f = 0 := by
    rw [← cancel_epi (eqToHom (TwoStrand.stackTop_obj R 0)),
      ← cancel_mono (eqToHom (TwoStrand.stackTop_obj R (0 + 1)).symm), Category.assoc, ← hf]
    simp
  have hd : TwoStrand.cappedDiff R 0 = 0 :=
    hfh.symm.trans (congrArg (fun g => InducedWideCategory.Hom.hom g) hf0)
  have h1 := (TwoStrand.cappedDiff_back R).1
  rw [hd, Limits.zero_comp] at h1
  exact id_shiftedDotted_ne_zero (R := R) (TwoStrand.cappedObj R 0)
    (WideSubcategory.hom_ext _ h1.symm)

/-- **The saddle raises the power of `q` by one**: `1 → q e` has degree `0`, and no other shift
of the two ends does. -/
theorem exists_saddle_hom_iff_shift [Nontrivial R] (s t : ℤ) :
    (∃ f : ShiftedDotted.of R TwoStrand.strands s ⟶ ShiftedDotted.of R TwoStrand.turn t,
      f.hom = Cob3Dotl.homMk R TwoStrand.saddle) ↔
      (ShiftedDotted.of R TwoStrand.turn t).shift =
        (ShiftedDotted.of R TwoStrand.strands s).shift + 1 := by
  refine (exists_hom_iff_shift (ShiftedDotted.of R TwoStrand.strands s)
    (ShiftedDotted.of R TwoStrand.turn t) TwoStrand.saddle homMk_saddle_ne_zero).trans ?_
  show s - t = TwoStrand.saddle.deg ↔ t = s + 1
  rw [TwoStrand.deg_saddle]
  omega

/-- **The chain groups of the second projector**: `q ^ 0` times two strands in the homological
degree `0`, and `q ^ (2 n - 1)` times the turnback `n` steps on, for `n > 0`. -/
theorem twoStrandProjector_chainGroup (n : ℕ) (z : ((twoStrandProjector R).X (-(n : ℤ))).ι) :
    (((twoStrandProjector R).X (-(n : ℤ))).X z).smoothing =
        (if n = 0 then TwoStrand.strands else TwoStrand.turn) ∧
      (((twoStrandProjector R).X (-(n : ℤ))).X z).shift =
        if n = 0 then 0 else 2 * (n : ℤ) - 1 := by
  obtain ⟨i, hi⟩ := z
  obtain rfl : i = n := by omega
  cases i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i =>
    refine ⟨rfl, ?_⟩
    show 2 * (i : ℤ) + 1 = _
    rw [if_neg i.succ_ne_zero]
    push_cast
    ring

section Classes

open KTheory LaurentPolynomial

variable {k : ℕ}

attribute [local instance] additive_mapMat

/-- A shifted smoothing in the split Grothendieck group of the formal direct sums. -/
noncomputable def shiftedClass (X : ShiftedDotted R k) : SplitK0 (Mat_ (ShiftedDotted R k)) :=
  SplitK0.of ((Mat_.embedding _).obj X)

/-- Moving the shifts of all summands, on the split Grothendieck group. -/
noncomputable def moveShift (R : Type) [CommRing R] (k : ℕ) :
    Multiplicative ℤ →* AddMonoid.End (SplitK0 (Mat_ (ShiftedDotted R k))) where
  toFun s := SplitK0.map (ShiftedDotted.shiftBy R k s.toAdd).mapMat_
  map_one' := SplitK0.hom_ext fun M => by
    refine (SplitK0.map_of _ M).trans (congrArg SplitK0.of ?_)
    exact congrArg (Mat_.mk M.ι) (funext fun i =>
      ShiftedDotted.eq_of_obj_eq rfl (add_zero _))
  map_mul' s t := SplitK0.hom_ext fun M => by
    refine (SplitK0.map_of _ M).trans ?_
    show _ = SplitK0.map _ (SplitK0.map _ (SplitK0.of M))
    rw [SplitK0.map_of, SplitK0.map_of]
    refine congrArg SplitK0.of (congrArg (Mat_.mk M.ι) (funext fun i => ?_))
    refine ShiftedDotted.eq_of_obj_eq rfl ?_
    show (M.X i).obj.shift + (s.toAdd + t.toAdd) = (M.X i).obj.shift + t.toAdd + s.toAdd
    ring

/-- **Classes form a module over `ℤ[q, q⁻¹]` in which the shift is the power of `q`**: there is a
ring of operators in which `q ^ s` adds `s` to the shift, so that every shifted smoothing is
`q` to its shift times the unshifted smoothing. -/
theorem exists_laurent_action :
    ∃ φ : LaurentPolynomial ℤ →+* AddMonoid.End (SplitK0 (Mat_ (ShiftedDotted R k))),
      (∀ (X Y : ShiftedDotted R k) (s : ℤ), Y.smoothing = X.smoothing →
        Y.shift = X.shift + s → φ (T s) (shiftedClass X) = shiftedClass Y) ∧
      ∀ X : ShiftedDotted R k,
        φ (T X.shift) (shiftedClass (ShiftedDotted.of R X.smoothing 0)) = shiftedClass X := by
  refine ⟨(AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitK0 (Mat_ (ShiftedDotted R k)))) ℤ
    (moveShift R k)).toRingHom, ?_⟩
  have key : ∀ (X Y : ShiftedDotted R k) (s : ℤ), Y.smoothing = X.smoothing →
      Y.shift = X.shift + s →
      AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitK0 (Mat_ (ShiftedDotted R k)))) ℤ
        (moveShift R k) (T s) (shiftedClass X) = shiftedClass Y := by
    intro X Y s hO hs
    rw [T, AddMonoidAlgebra.lift_single, one_smul]
    refine (SplitK0.map_of _ _).trans (congrArg SplitK0.of ?_)
    exact congrArg (Mat_.mk PUnit) (funext fun _ =>
      ShiftedDotted.eq_of_obj_eq (congrArg (Cob3Dotl.of R) hO).symm hs.symm)
  exact ⟨key, fun X => key _ X X.shift rfl (zero_add X.shift).symm⟩

/-- **A circle is `q + q⁻¹`**: its class is that of two empty smoothings, the shifts one above
and one below its own. -/
theorem shiftedClass_circle (X : ShiftedDotted R 0) (hX : X.smoothing = Smoothing.circles 1) :
    ∃ Y Z : ShiftedDotted R 0, Y.smoothing = Smoothing.circles 0 ∧
      Z.smoothing = Smoothing.circles 0 ∧ Y.shift = X.shift + 1 ∧ Z.shift = X.shift - 1 ∧
        shiftedClass X = shiftedClass Y + shiftedClass Z := by
  obtain ⟨m, rfl⟩ : ∃ m, X = ShiftedDotted.of R (Smoothing.circles 1) m :=
    ⟨X.shift, ShiftedDotted.eq_of_obj_eq (congrArg (Cob3Dotl.of R) hX) rfl⟩
  obtain ⟨a, b, a', b', -, h1, h2, h3, h4, h5⟩ :=
    DottedShiftedSanity.exists_delooping R m
  let e := Mat_.embedding (ShiftedDotted R 0)
  refine ⟨_, _, rfl, rfl, rfl, rfl, SplitK0.of_eq_add_of_isBilimit
    { pt := e.obj (ShiftedDotted.of R (Smoothing.circles 1) m)
      fst := e.map a
      snd := e.map b
      inl := e.map a'
      inr := e.map b'
      inl_fst := by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]
      inl_snd := by rw [← Functor.map_comp, h3, Functor.map_zero]
      inr_fst := by rw [← Functor.map_comp, h4, Functor.map_zero]
      inr_snd := by rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id] }
    (Limits.isBinaryBilimitOfTotal _ ?_)⟩
  show e.map a ≫ e.map a' + e.map b ≫ e.map b' = 𝟙 _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, h5,
    CategoryTheory.Functor.map_id]

/-- The coefficient of `q ^ j` in the graded rank of a class, closed by `Q`. -/
noncomputable def classCoeff (Q : Smoothing k) (j : ℤ) :
    SplitK0 (Mat_ (ShiftedDotted R k)) →+ R :=
  SplitK0.traceHom (matTrace fun X => ShiftedDotted.closingTrace R Q j X)
    (matTrace_comm _ fun f g => ShiftedDotted.closingTrace_comm R Q j f g)

/-- **The shift is determined by the class**, over a nonzero ring: two shifts of one smoothing
have the same class, so in particular are isomorphic, only if they are equal. -/
theorem shift_eq_iff_shiftedClass_eq [Nontrivial R] (X Y : ShiftedDotted R k)
    (h : X.smoothing = Y.smoothing) :
    shiftedClass X = shiftedClass Y ↔ X.shift = Y.shift := by
  refine ⟨fun hc => ?_, fun hs => congrArg shiftedClass
    (ShiftedDotted.eq_of_obj_eq (congrArg (Cob3Dotl.of R) h) hs)⟩
  let O := X.smoothing
  let N := Fintype.card O.Loop + (Fintype.card O.Loop + O.closingCircles O)
  have hval : ∀ (Z : ShiftedDotted R k) (j : ℤ), Z.smoothing = O →
      classCoeff O j (shiftedClass Z) =
        ((HahnSeries.single (1 : ℤ) (1 : R) + HahnSeries.single (-1) 1) ^ N).coeff
          (j - Z.shift) := by
    intro Z j hZ
    obtain ⟨m, rfl⟩ : ∃ m, Z = ShiftedDotted.of R O m :=
      ⟨Z.shift, ShiftedDotted.eq_of_obj_eq (congrArg (Cob3Dotl.of R) hZ) rfl⟩
    unfold classCoeff shiftedClass
    refine (SplitK0.traceHom_of (matTrace fun X => ShiftedDotted.closingTrace R O j X)
      (matTrace_comm _ fun f g => ShiftedDotted.closingTrace_comm R O j f g) _).trans ?_
    show (∑ i : PUnit, ShiftedDotted.closingTrace R O j (ShiftedDotted.of R O m)
      ((𝟙 ((Mat_.embedding (ShiftedDotted R k)).obj (ShiftedDotted.of R O m)) :
        (Mat_.embedding (ShiftedDotted R k)).obj (ShiftedDotted.of R O m) ⟶ _) i i)) = _
    refine ((Finset.sum_eq_single_of_mem PUnit.unit (Finset.mem_univ _) fun b _ hb =>
        absurd (Subsingleton.elim (α := PUnit) b PUnit.unit) hb).trans ?_)
    refine Eq.trans ?_ (ShiftedDotted.closingTrace_id R O O j m)
    exact congrArg (ShiftedDotted.closingTrace R O j (ShiftedDotted.of R O m))
      (Mat_.id_apply_self _ _)
  have key : ∀ j, ((HahnSeries.single (1 : ℤ) (1 : R) + HahnSeries.single (-1) 1) ^ N).coeff
      (j - X.shift) = ((HahnSeries.single (1 : ℤ) (1 : R) + HahnSeries.single (-1) 1) ^ N).coeff
      (j - Y.shift) := fun j => by rw [← hval X j rfl, ← hval Y j h.symm, hc]
  rcases lt_trichotomy X.shift Y.shift with hlt | heq | hgt
  · have h1 := key (N + Y.shift)
    rw [add_sub_cancel_right, (coeff_loop_pow_top (R := R) N).1,
      (coeff_loop_pow_top (R := R) N).2 _ (by omega)] at h1
    exact absurd h1.symm one_ne_zero
  · exact heq
  · have h1 := key (N + X.shift)
    rw [add_sub_cancel_right, (coeff_loop_pow_top (R := R) N).1,
      (coeff_loop_pow_top (R := R) N).2 _ (by omega)] at h1
    exact absurd h1 one_ne_zero

end Classes

/-- The diagram of a stack is the upper diagram composed on top of the lower one. -/
theorem toDiagram_stackOp (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    ((stackOp a b c R).obj (stackSlots X Y)).smoothing.toDiagram =
      Y.smoothing.toDiagram.comp X.smoothing.toDiagram := by
  refine Subtype.ext (funext fun x => ?_)
  have h := (ArcDiagram.stacking_smoothing (stackArcs a b c)
    (fun i => Cob3Dotl.smoothing R (stackSlots X Y i).obj.obj)
    (isPairing_toDiagram (a := a) (b := b) Y.smoothing)
    (isPairing_toDiagram (a := b) (b := c) X.smoothing)
    (boundaryEquiv b c) (boundaryEquiv a b) (boundaryEquiv a c)
    (stackArcs_pair_outer_bottom a b c) (stackArcs_pair_outer_top a b c)
    (stackArcs_pair_lower_top a b c)
    (fun x => ((boundaryEquiv b c).apply_symm_apply _).symm)
    (fun x => ((boundaryEquiv a b).apply_symm_apply _).symm)).2 x
  show (boundaryEquiv a c).symm
      (((stackArcs a b c).smoothing fun i => Cob3Dotl.smoothing R
        (stackSlots X Y i).obj.obj).pair (boundaryEquiv a c x)) = _
  refine ((boundaryEquiv a c).symm_apply_eq).2 ?_
  rw [(isDrawable_stackArcs a b c).smoothing_pair]
  exact h

/-- The circles of a stack are those of the two tangles and those closed on the seam. -/
theorem loopCount_stackOp (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    ((stackOp a b c R).obj (stackSlots X Y)).smoothing.loopCount =
      X.smoothing.loopCount + Y.smoothing.loopCount +
        Y.smoothing.toDiagram.loops X.smoothing.toDiagram := by
  have h := (ArcDiagram.stacking_smoothing (stackArcs a b c)
    (fun i => Cob3Dotl.smoothing R (stackSlots X Y i).obj.obj)
    (isPairing_toDiagram (a := a) (b := b) Y.smoothing)
    (isPairing_toDiagram (a := b) (b := c) X.smoothing)
    (boundaryEquiv b c) (boundaryEquiv a b) (boundaryEquiv a c)
    (stackArcs_pair_outer_bottom a b c) (stackArcs_pair_outer_top a b c)
    (stackArcs_pair_lower_top a b c)
    (fun x => ((boundaryEquiv b c).apply_symm_apply _).symm)
    (fun x => ((boundaryEquiv a b).apply_symm_apply _).symm)).1
  simp only [Smoothing.loopCount, TemperleyLiebB.Diagram.loops, ← Nat.card_eq_fintype_card]
    at h ⊢
  change Nat.card (Fin 0 ⊕ (Σ i, (Cob3Dotl.smoothing R (stackSlots X Y i).obj.obj).Loop) ⊕
    (stackArcs a b c).SubstLoop fun i => (Cob3Dotl.smoothing R _).toArcDiagram) = _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_sigma, Fin.sum_univ_two, h]
  show 0 + (Nat.card X.smoothing.Loop + Nat.card Y.smoothing.Loop + _) = _
  exact Nat.zero_add _

/-- The shift of a stack is the sum of the shifts. -/
theorem shift_stackOp (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    ((stackOp a b c R).obj (stackSlots X Y)).shift = X.shift + Y.shift :=
  Fin.sum_univ_two fun i => (stackSlots X Y i).obj.shift

/-- Stacking `D{s}` on `D'{t}` gives the product `D' · D` of the diagrams with their loops,
shifted by `s + t`. -/
theorem stackOp_diagrams (D : TemperleyLiebB.Diagram b c) (D' : TemperleyLiebB.Diagram a b)
    (s t : ℤ) :
    let Z := (stackOp a b c R).obj (stackSlots (ShiftedDotted.of R (Smoothing.ofDiagram D) s)
      (ShiftedDotted.of R (Smoothing.ofDiagram D') t))
    Z.smoothing.toDiagram = D'.comp D ∧ Z.smoothing.loopCount = D'.loops D ∧ Z.shift = s + t := by
  refine ⟨?_, ?_, shift_stackOp _ _⟩
  · rw [toDiagram_stackOp]
    exact congrArg₂ TemperleyLiebB.Diagram.comp (toDiagram_ofDiagram D') (toDiagram_ofDiagram D)
  · rw [loopCount_stackOp]
    show (Smoothing.ofDiagram D).loopCount + (Smoothing.ofDiagram D').loopCount +
      (Smoothing.ofDiagram D').toDiagram.loops (Smoothing.ofDiagram D).toDiagram = _
    rw [loopCount_ofDiagram, loopCount_ofDiagram, toDiagram_ofDiagram, toDiagram_ofDiagram]
    simp

/-- The diagram of the turnback `e_1`, or `e_0` here, on two strands. -/
abbrev e2 : TemperleyLiebB.Diagram 2 2 := TemperleyLiebB.Diagram.cupCap 0 (by decide)

/-- `e ⊗ e` is `e` with one circle, so not `e`. -/
theorem stackOp_cupCap_cupCap :
    let Z := (stackOp 2 2 2 ℤ).obj (stackSlots (ShiftedDotted.of ℤ (Smoothing.ofDiagram e2) 3)
      (ShiftedDotted.of ℤ (Smoothing.ofDiagram e2) (-1)))
    Z.smoothing.toDiagram = e2 ∧ Z.smoothing.loopCount = 1 ∧ Z.shift = 2 := by
  obtain ⟨h1, h2, h3⟩ := stackOp_diagrams (R := ℤ) e2 e2 3 (-1)
  exact ⟨h1.trans (by decide), h2.trans (by decide), h3.trans (by decide)⟩

/-- The first factor is on top: on three strands `e_0 ⊗ e_1` joins the top points `0`, `1` and
the bottom points `1`, `2`. -/
theorem stackOp_upper_first :
    let Z := (stackOp 3 3 3 ℤ).obj (stackSlots
      (ShiftedDotted.of ℤ (Smoothing.ofDiagram
        (TemperleyLiebB.Diagram.cupCap 0 (by decide : 0 + 1 < 3))) 0)
      (ShiftedDotted.of ℤ (Smoothing.ofDiagram
        (TemperleyLiebB.Diagram.cupCap 1 (by decide : 1 + 1 < 3))) 0))
    Z.smoothing.toDiagram.1 (Sum.inr 0) = Sum.inr 1 ∧
      Z.smoothing.toDiagram.1 (Sum.inl 1) = Sum.inl 2 ∧
      Z.smoothing.toDiagram.1 (Sum.inl 0) = Sum.inr 2 := by
  obtain ⟨h1, -, -⟩ := stackOp_diagrams (R := ℤ)
    (TemperleyLiebB.Diagram.cupCap 0 (by decide : 0 + 1 < 3))
    (TemperleyLiebB.Diagram.cupCap 1 (by decide : 1 + 1 < 3)) 0 0
  dsimp only at h1 ⊢
  rw [h1]
  decide

/-- A cap on top of a cup closes a circle and leaves the empty tangle. -/
theorem stackOp_cap_cup :
    let D : TemperleyLiebB.Diagram 2 0 := TemperleyLiebB.Diagram.capAt 0 (le_refl 0)
    let Z := (stackOp 0 2 0 ℤ).obj (stackSlots (ShiftedDotted.of ℤ (Smoothing.ofDiagram D) 0)
      (ShiftedDotted.of ℤ (Smoothing.ofDiagram D.flip) 0))
    Z.smoothing.loopCount = 1 := by
  obtain ⟨-, h2, -⟩ := stackOp_diagrams (R := ℤ)
    (TemperleyLiebB.Diagram.capAt 0 (le_refl 0) : TemperleyLiebB.Diagram 2 0)
    (TemperleyLiebB.Diagram.capAt 0 (le_refl 0) : TemperleyLiebB.Diagram 2 0).flip 0 0
  exact h2.trans (by decide)

/-- In the diagram of stacking alone a cap on a cup closes one circle. -/
theorem stackArcs_cap_cup :
    ((stackArcs 0 2 0).smoothing
      (Fin.cons (Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt 0 (le_refl 0) :
          TemperleyLiebB.Diagram 2 0))
        (Fin.cons (Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt 0 (le_refl 0) :
          TemperleyLiebB.Diagram 2 0).flip) finZeroElim))).loopCount = 1 := by
  decide +kernel

/-- In the diagram of stacking alone `e_0` on top of `e_1` joins the top points `0`, `1` and the
bottom points `1`, `2`. -/
theorem stackArcs_upper_first :
    let Z : Smoothing (3 + 3) := (stackArcs 3 3 3).smoothing
      (Fin.cons (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap 0 (by decide : 0 + 1 < 3)))
        (Fin.cons (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap 1 (by decide : 1 + 1 < 3)))
          finZeroElim))
    Z.toDiagram.1 (Sum.inr 0) = Sum.inr 1 ∧ Z.toDiagram.1 (Sum.inl 1) = Sum.inl 2 ∧
      Z.toDiagram.1 (Sum.inl 0) = Sum.inr 2 := by
  decide +kernel

/-- Stacking respects identities. -/
theorem stackOp_map_id (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    stackMap (𝟙 X) (𝟙 Y) = 𝟙 ((stackOp a b c R).obj (stackSlots X Y)) :=
  stackMap_id X Y

/-- Two smoothings as the contents of the two holes of `stackArcs`, the first in the hole `0`. -/
def smoothingSlots (O : Smoothing (b + c)) (P : Smoothing (a + b)) :
    ∀ i, Smoothing (stackSizes a b c i)
  | ⟨0, _⟩ => O
  | ⟨1, _⟩ => P

/-- Two dotted cobordisms as the contents of the two holes of `stackArcs`. -/
def cobordismSlots {O O' : Smoothing (b + c)} {P P' : Smoothing (a + b)} (C : DottedCobordism O O')
    (D : DottedCobordism P P') :
    ∀ i, DottedCobordism (smoothingSlots O P i) (smoothingSlots O' P' i)
  | ⟨0, _⟩ => C
  | ⟨1, _⟩ => D

/-- Stacking sends the classes of an upper and a lower dotted cobordism of degree `0`, between
shifted smoothings, to the class of the cobordism glued from them, with coefficient `1`. -/
theorem stackOp_map_cobordisms {O O' : ∀ i, Smoothing (stackSizes a b c i)} {s s' : Fin 2 → ℤ}
    (C : ∀ i, DottedCobordism (O i) (O' i))
    (f : ∀ i, ShiftedDotted.of R (O i) (s i) ⟶ ShiftedDotted.of R (O' i) (s' i))
    (hf : ∀ i, (f i).hom = Cob3Dotl.homMk R (C i)) :
    ((stackOp a b c R).map (f : (fun i => ShiftedDotted.of R (O i) (s i)) ⟶
      fun i => ShiftedDotted.of R (O' i) (s' i))).hom =
      Cob3Dotl.homMk R ((stackArcs a b c).dotMap C) :=
  (congrArg ((stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c)) (funext hf)).trans
    ((stackArcs a b c).dotlMap_homMk R (isDrawable_stackArcs a b c) C)

/-- A dot on a cap stacked on the identity of a cup is one dot on the circle that they close, of
genus `0`, and no further component. -/
theorem stackArcs_dot :
    let A : Smoothing (2 + 0) := Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt 0 (le_refl 0))
    let B : Smoothing (0 + 2) :=
      Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt 0 (le_refl 0)).flip
    let C : DottedCobordism A A :=
      { DottedCobordism.id A with dots := fun _ => 1, dots_congr := fun _ _ _ => rfl }
    let G := (stackArcs 0 2 0).dotMap (cobordismSlots C (DottedCobordism.id B))
    (∀ x, G.dots x = 1) ∧ (∀ x, G.genus x = 0) ∧ G.closed = 0 := by
  decide +kernel

variable {sh : ComplexShape ℤ}

/-- The complex of one smoothing has one summand, that smoothing unshifted in degree `0`. -/
theorem diagramComplex_unique_summand (O : Smoothing n) :
    ∃ x : Σ p, ((diagramComplex ℤ sh O).X p).ι,
      x.1 = 0 ∧ ((diagramComplex ℤ sh O).X x.1).X x.2 = ShiftedDotted.of ℤ O 0 ∧ ∀ y, y = x :=
  diagramComplex_summands sh O

/-- The complex of one smoothing has no differential. -/
theorem diagramComplex_d (O : Smoothing n) (p q : ℤ) : (diagramComplex R sh O).d p q = 0 :=
  HomologicalComplex.single_obj_d sh 0 _ p q

variable (hc : StepsByOne sh) {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
  {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
  (hY : boundedAbove Y)

/-- A summand of `X ⊗ Y` is a summand of `X` stacked on one of `Y`, and the degrees add up. -/
theorem stackComplex_summand (z : Σ r, ((stackComplex hc X Y hX hY).X r).ι) :
    ∃ (x : Σ p, (X.X p).ι) (y : Σ p, (Y.X p).ι), z.1 = x.1 + y.1 ∧
      ((stackComplex hc X Y hX hY).X z.1).X z.2 =
        (stackOp a b c R).obj (stackSlots ((X.X x.1).X x.2) ((Y.X y.1).X y.2)) := by
  obtain ⟨r, w, hw⟩ := z
  refine ⟨⟨(w 0).1, (w 0).2⟩, ⟨(w 1).1, (w 1).2⟩, hw.symm.trans (Fin.sum_univ_two _),
    congrArg (stackOp a b c R).obj (funext fun i => ?_)⟩
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Two nonzero summands give a summand of the product. -/
theorem exists_stackComplex_summand (x : ComplexSummand X) (y : ComplexSummand Y) :
    ∃ z : ((stackComplex hc X Y hX hY).X ((x.1 : ℤ) + y.1)).ι,
      ((stackComplex hc X Y hX hY).X _).X z =
        (stackOp a b c R).obj (stackSlots ((X.X x.1).X x.2) ((Y.X y.1).X y.2)) := by
  let w : ∀ i, ComplexSummand (stackFamily X Y i) := fun
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
  refine ⟨⟨w, Fin.sum_univ_two fun i => ((w i).1 : ℤ)⟩,
    congrArg (stackOp a b c R).obj (funext fun i => ?_)⟩
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The differential of the upper factor carries no sign and that of the lower factor the sign of
the degree of the upper summand. -/
theorem stackComplex_d_entry {r s : ℤ} (h : sh.Rel r s)
    (z : ((stackComplex hc X Y hX hY).X r).ι) (w : ((stackComplex hc X Y hX hY).X s).ι) :
    (stackComplex hc X Y hX hY).d r s z w =
      (stackOp a b c R).map (fun i => match i with
        | ⟨0, _⟩ => summandD X (z.1 0) (w.1 0)
        | ⟨1, _⟩ => summandId Y (z.1 1) (w.1 1)) +
      (-1 : ℤ) ^ (((z.1 0).1 : ℤ)).natAbs • (stackOp a b c R).map (fun i => match i with
        | ⟨0, _⟩ => summandId X (z.1 0) (w.1 0)
        | ⟨1, _⟩ => summandD Y (z.1 1) (w.1 1)) := by
  have h0 : operationSign (fun l => ((z.1 l).1 : ℤ)) 0 = 1 := by
    simp [operationSign]
  have h1 : operationSign (fun l => ((z.1 l).1 : ℤ)) 1 =
      (-1 : ℤ) ^ (((z.1 0).1 : ℤ)).natAbs := by
    have : Finset.univ.filter (fun l : Fin 2 => l < 1) = {0} := by decide
    rw [operationSign, this, Finset.sum_singleton]
  classical
  rw [show (stackComplex hc X Y hX hY).d r s =
    aboveD (stackOp a b c R) (stackFamily X Y) (boundedAbove_stackFamily hX hY) r s from if_pos h]
  show aboveEntry (stackOp a b c R) (stackFamily X Y) z.1 w.1 = _
  rw [aboveEntry, Fin.sum_univ_two, h0, h1, one_smul]
  congr 2
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- In a product of the turnbacks `e_0` and `e_1` on three strands, as complexes, the first is on
top. -/
theorem stackComplex_first_on_top :
    let E : Bool → Smoothing (3 + 3) := fun b => Smoothing.ofDiagram
      (if b then TemperleyLiebB.Diagram.cupCap 1 (by decide : 1 + 1 < 3)
        else TemperleyLiebB.Diagram.cupCap 0 (by decide : 0 + 1 < 3))
    let T := stackComplex (Or.inl rfl) (diagramComplex ℤ (ComplexShape.up ℤ) (E false))
      (diagramComplex ℤ (ComplexShape.up ℤ) (E true)) (boundedAbove_diagramComplex ℤ _ _)
      (boundedAbove_diagramComplex ℤ _ _)
    ∀ z : Σ r, (T.X r).ι, ((T.X z.1).X z.2).smoothing.toDiagram =
      TemperleyLiebB.Diagram.comp (TemperleyLiebB.Diagram.cupCap 1 (by decide : 1 + 1 < 3))
        (TemperleyLiebB.Diagram.cupCap 0 (by decide : 0 + 1 < 3)) := by
  intro E T z
  obtain ⟨x, y, -, h⟩ := stackComplex_summand (Or.inl rfl) (boundedAbove_diagramComplex ℤ _ _)
    (boundedAbove_diagramComplex ℤ _ _) z
  obtain ⟨_, -, hx, hux⟩ := diagramComplex_unique_summand (sh := ComplexShape.up ℤ) (E false)
  obtain ⟨_, -, hy, huy⟩ := diagramComplex_unique_summand (sh := ComplexShape.up ℤ) (E true)
  rw [h, toDiagram_stackOp, hux x, huy y, hx, hy]
  exact congrArg₂ TemperleyLiebB.Diagram.comp (toDiagram_ofDiagram _) (toDiagram_ofDiagram _)

/-- **A product with a cut factor is cut**: if no summand of one of two square factors has the
identity diagram, no summand of their product has it. -/
theorem stackComplex_ne_id {n : ℕ} {X Y : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh}
    (hX : boundedAbove X) (hY : boundedAbove Y)
    (h : (∀ p i, ((X.X p).X i).smoothing.toDiagram ≠ TemperleyLiebB.Diagram.id n) ∨
      ∀ p i, ((Y.X p).X i).smoothing.toDiagram ≠ TemperleyLiebB.Diagram.id n)
    (z : Σ r, ((stackComplex hc X Y hX hY).X r).ι) :
    (((stackComplex hc X Y hX hY).X z.1).X z.2).smoothing.toDiagram ≠
      TemperleyLiebB.Diagram.id n := by
  obtain ⟨x, y, -, hz⟩ := stackComplex_summand hc hX hY z
  rw [hz, toDiagram_stackOp]
  intro hid
  rcases h with h | h
  · obtain ⟨i, j, hij⟩ := TemperleyLiebB.Diagram.exists_inr_inr_of_ne_id _ (h x.1 x.2)
    have e := TemperleyLiebB.stack_inr_of_inr
      (Smoothing.toDiagram (m := n) (n := n) ((Y.X y.1).X y.2).smoothing).1 _ hij
    exact Sum.inl_ne_inr ((congrFun (congrArg Subtype.val hid) (Sum.inr i)).symm.trans e)
  · obtain ⟨i, j, hij⟩ := TemperleyLiebB.Diagram.exists_inl_inl_of_ne_id _ (h y.1 y.2)
    have e := TemperleyLiebB.stack_inl_of_inl _
      (Smoothing.toDiagram (m := n) (n := n) ((X.X x.1).X x.2).smoothing).1 hij
    exact Sum.inr_ne_inl ((congrFun (congrArg Subtype.val hid) (Sum.inl i)).symm.trans e)

/-- **A cap below changes no grading**: a summand of a complex with a cap stacked below it has the
degree, the shift and the number of circles of a summand of that complex, as no circle closes on
a seam where the lower tangle has no cup. -/
theorem stackComplex_cap_below [Nontrivial R] {n m j : ℕ} (hj : j ≤ n)
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (n + m))) sh) (hX : boundedAbove X) :
    let E := diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt j hj))
    ∀ z : Σ r, ((stackComplex hc X E hX (boundedAbove_diagramComplex R sh _)).X r).ι,
      ∃ x : Σ p, (X.X p).ι, z.1 = x.1 ∧
        (((stackComplex hc X E hX (boundedAbove_diagramComplex R sh _)).X z.1).X z.2).shift =
          ((X.X x.1).X x.2).shift ∧
        (((stackComplex hc X E hX (boundedAbove_diagramComplex R sh _)).X z.1).X z.2).smoothing.loopCount =
          ((X.X x.1).X x.2).smoothing.loopCount := by
  intro E z
  obtain ⟨x, y, hd, hz⟩ := stackComplex_summand hc hX (boundedAbove_diagramComplex R sh _) z
  obtain ⟨u, hu, hO, huniq⟩ := diagramComplex_summands (R := R) sh
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt j hj))
  obtain rfl := huniq y
  refine ⟨x, by rw [hd, hu, add_zero], ?_, ?_⟩
  · rw [hz, shift_stackOp, hO, shift_of, add_zero]
  · rw [hz, loopCount_stackOp, hO]
    show _ + (Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt j hj)).loopCount +
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt j hj)).toDiagram.loops _ = _
    rw [loopCount_ofDiagram, toDiagram_ofDiagram, add_zero]
    refine Nat.add_eq_left.2 ?_
    exact (TemperleyLiebB.capAtPartner_stack_spec hj
      (g := ((X.X x.1).X x.2).smoothing.toDiagram.1) (isPairing_toDiagram _)).2.2

/-- The identity tangle is a unit on either side. -/
theorem stackComplex_id (hc : StepsByOne sh) {a b : ℕ}
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) (hK : boundedAbove K) :
    Nonempty (stackComplex hc
        (diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id b))) K
        (boundedAbove_diagramComplex R sh _) hK ≅ K) ∧
      Nonempty (stackComplex hc K
        (diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id a))) hK
        (boundedAbove_diagramComplex R sh _) ≅ K) :=
  ⟨nonempty_stackComplex_id_left hc K _ hK, nonempty_stackComplex_id_right hc K hK _⟩

/-- The product is associative up to isomorphism of complexes, signs included. -/
theorem stackComplex_assoc (hc : StepsByOne sh) {d : ℕ}
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (c + d))) sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh)
    (Z : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) (hX : boundedAbove X)
    (hY : boundedAbove Y) (hZ : boundedAbove Z) :
    Nonempty (stackComplex hc (stackComplex hc X Y hX hY) Z (boundedAbove_stackComplex hc hX hY)
        hZ ≅
      stackComplex hc X (stackComplex hc Y Z hY hZ) hX (boundedAbove_stackComplex hc hY hZ)) :=
  nonempty_stackComplex_assoc hX hY hZ

/-! ### Products of two-term complexes -/

section TwoTerm

variable {A : ShiftedDotted R (b + c)} {B : ShiftedDotted R (a + b)}

/-- Stacking a family of identities, up to equalities of objects, is such an identity. -/
theorem map_eq_eqToHom {F G : ∀ i, ShiftedDotted R (stackSizes a b c i)} (φ : F ⟶ G)
    (e : ∀ i, F i = G i) (h : ∀ i, φ i = eqToHom (e i)) :
    ∃ he : (stackOp a b c R).obj F = (stackOp a b c R).obj G,
      (stackOp a b c R).map φ = eqToHom he := by
  obtain rfl : F = G := funext e
  refine ⟨rfl, ?_⟩
  obtain rfl : φ = 𝟙 F := funext fun i => h i
  exact (stackOp a b c R).map_id F

/-- In the product of `A → A` and `B → B`, both by identities in the degrees `-1` and `0`, an
entry into degree `0` is the identity. -/
theorem stackComplex_twoTerm_top :
    let T := stackComplex (Or.inl rfl) (twoTerm (𝟙 A)) (twoTerm (𝟙 B))
      (boundedAbove_twoTerm _) (boundedAbove_twoTerm _)
    ∀ (z : (T.X (-1)).ι) (w : (T.X 0).ι),
      ∃ h : (T.X (-1)).X z = (T.X 0).X w, T.d (-1) 0 z w = eqToHom h := by
  intro T z w
  classical
  have hz : ((z.1 0).1 : ℤ) + (z.1 1).1 = -1 := (Fin.sum_univ_two _).symm.trans z.2
  have hw : ((w.1 0).1 : ℤ) + (w.1 1).1 = 0 := (Fin.sum_univ_two _).symm.trans w.2
  have hw0 := twoTerm_degree (𝟙 A) (w.1 0)
  have hw1 := twoTerm_degree (𝟙 B) (w.1 1)
  rw [stackComplex_d_entry (Or.inl rfl) (boundedAbove_twoTerm _) (boundedAbove_twoTerm _)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) z w]
  rcases twoTerm_degree (𝟙 A) (z.1 0) with hz0 | hz0
  · obtain ⟨h, e⟩ := map_eq_eqToHom (F := fun i => ((stackFamily (twoTerm (𝟙 A)) (twoTerm (𝟙 B))
        i).X (z.1 i).1).X (z.1 i).2) (G := fun i => ((stackFamily (twoTerm (𝟙 A))
        (twoTerm (𝟙 B)) i).X (w.1 i).1).X (w.1 i).2) (fun i => match i with
          | ⟨0, _⟩ => summandD (twoTerm (𝟙 A)) (z.1 0) (w.1 0)
          | ⟨1, _⟩ => summandId (twoTerm (𝟙 B)) (z.1 1) (w.1 1))
      (fun i => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
      (fun i => match i with
        | ⟨0, _⟩ => if_pos (by omega)
        | ⟨1, _⟩ => dif_pos (twoTerm_ext _ (by omega)))
    refine ⟨h, ?_⟩
    rw [e, isSlotAdditive_stackOp.map_eq_zero _ (0 : Fin 2)
      (dif_neg fun h' => by
        have := congrArg (fun x : ComplexSummand (twoTerm (𝟙 A)) => (x.1 : ℤ)) h'
        omega)]
    exact (congrArg (_ + ·) (smul_zero _)).trans (add_zero _)
  · obtain ⟨h, e⟩ := map_eq_eqToHom (F := fun i => ((stackFamily (twoTerm (𝟙 A)) (twoTerm (𝟙 B))
        i).X (z.1 i).1).X (z.1 i).2) (G := fun i => ((stackFamily (twoTerm (𝟙 A))
        (twoTerm (𝟙 B)) i).X (w.1 i).1).X (w.1 i).2) (fun i => match i with
          | ⟨0, _⟩ => summandId (twoTerm (𝟙 A)) (z.1 0) (w.1 0)
          | ⟨1, _⟩ => summandD (twoTerm (𝟙 B)) (z.1 1) (w.1 1))
      (fun i => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
      (fun i => match i with
        | ⟨0, _⟩ => dif_pos (twoTerm_ext _ (by omega))
        | ⟨1, _⟩ => if_pos (by omega))
    refine ⟨h, ?_⟩
    rw [e, isSlotAdditive_stackOp.map_eq_zero _ (0 : Fin 2) (if_neg (by omega)), hz0]
    exact (zero_add _).trans (one_smul ℤ _)

/-- In the same product an entry out of degree `-2` is the identity with the sign of the upper
degree that it reaches, so that the square anticommutes. -/
theorem stackComplex_twoTerm_bottom :
    let T := stackComplex (Or.inl rfl) (twoTerm (𝟙 A)) (twoTerm (𝟙 B))
      (boundedAbove_twoTerm _) (boundedAbove_twoTerm _)
    ∀ (z : (T.X (-2)).ι) (w : (T.X (-1)).ι),
      ∃ h : (T.X (-2)).X z = (T.X (-1)).X w,
        T.d (-2) (-1) z w = (((w.1 0).1 : ℤ).negOnePow : ℤ) • eqToHom h := by
  intro T z w
  classical
  have hz : ((z.1 0).1 : ℤ) + (z.1 1).1 = -2 := (Fin.sum_univ_two _).symm.trans z.2
  have hw : ((w.1 0).1 : ℤ) + (w.1 1).1 = -1 := (Fin.sum_univ_two _).symm.trans w.2
  have hz0' := twoTerm_degree (𝟙 A) (z.1 0)
  have hz1 := twoTerm_degree (𝟙 B) (z.1 1)
  have hw1 := twoTerm_degree (𝟙 B) (w.1 1)
  have hz0 : ((z.1 0).1 : ℤ) = -1 := by omega
  rw [stackComplex_d_entry (Or.inl rfl) (boundedAbove_twoTerm _) (boundedAbove_twoTerm _)
    (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp) z w]
  rcases twoTerm_degree (𝟙 A) (w.1 0) with hw0 | hw0
  · obtain ⟨h, e⟩ := map_eq_eqToHom (F := fun i => ((stackFamily (twoTerm (𝟙 A)) (twoTerm (𝟙 B))
        i).X (z.1 i).1).X (z.1 i).2) (G := fun i => ((stackFamily (twoTerm (𝟙 A))
        (twoTerm (𝟙 B)) i).X (w.1 i).1).X (w.1 i).2) (fun i => match i with
          | ⟨0, _⟩ => summandId (twoTerm (𝟙 A)) (z.1 0) (w.1 0)
          | ⟨1, _⟩ => summandD (twoTerm (𝟙 B)) (z.1 1) (w.1 1))
      (fun i => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
      (fun i => match i with
        | ⟨0, _⟩ => dif_pos (twoTerm_ext _ (by omega))
        | ⟨1, _⟩ => if_pos (by omega))
    refine ⟨h, ?_⟩
    rw [e, isSlotAdditive_stackOp.map_eq_zero _ (0 : Fin 2) (if_neg (by omega)), hz0, hw0]
    exact zero_add _
  · obtain ⟨h, e⟩ := map_eq_eqToHom (F := fun i => ((stackFamily (twoTerm (𝟙 A)) (twoTerm (𝟙 B))
        i).X (z.1 i).1).X (z.1 i).2) (G := fun i => ((stackFamily (twoTerm (𝟙 A))
        (twoTerm (𝟙 B)) i).X (w.1 i).1).X (w.1 i).2) (fun i => match i with
          | ⟨0, _⟩ => summandD (twoTerm (𝟙 A)) (z.1 0) (w.1 0)
          | ⟨1, _⟩ => summandId (twoTerm (𝟙 B)) (z.1 1) (w.1 1))
      (fun i => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
      (fun i => match i with
        | ⟨0, _⟩ => if_pos (by omega)
        | ⟨1, _⟩ => dif_pos (twoTerm_ext _ (by omega)))
    refine ⟨h, ?_⟩
    rw [e, isSlotAdditive_stackOp.map_eq_zero _ (0 : Fin 2)
      (dif_neg fun h' => by
        have := congrArg (fun x : ComplexSummand (twoTerm (𝟙 A)) => (x.1 : ℤ)) h'
        omega), hw0]
    exact ((congrArg (_ + ·) (smul_zero _)).trans (add_zero _)).trans (one_smul ℤ _).symm

/-- `(e → e) ⊗ (e → e)` for the turnback `e` on two strands is `e` with a circle in every
summand, one in degree `-2`, two in degree `-1` and one in degree `0`. -/
theorem stackComplex_turnback_square :
    let E : ShiftedDotted ℤ (2 + 2) := ShiftedDotted.of ℤ (Smoothing.ofDiagram e2) 0
    let T := stackComplex (Or.inl rfl) (twoTerm (𝟙 E)) (twoTerm (𝟙 E))
      (boundedAbove_twoTerm _) (boundedAbove_twoTerm _)
    (Nat.card (T.X (-2)).ι = 1 ∧ Nat.card (T.X (-1)).ι = 2 ∧ Nat.card (T.X 0).ι = 1) ∧
      ∀ (p : ℤ) (z : (T.X p).ι), ((T.X p).X z).smoothing.toDiagram = e2 ∧
        ((T.X p).X z).smoothing.loopCount = 1 ∧ ((T.X p).X z).shift = 0 := by
  intro E T
  classical
  have hE : 𝟙 E ≠ 0 := id_shiftedDotted_ne_zero E
  let pick : ∀ p : ℤ, p = -1 ∨ p = 0 → ComplexSummand (twoTerm (𝟙 E)) := fun p hp =>
    ⟨⟨p, not_isZero_twoTerm (𝟙 E) hE hp⟩, ⟨hp⟩⟩
  let pair : ∀ (p q r : ℤ), (p = -1 ∨ p = 0) → (q = -1 ∨ q = 0) → p + q = r → (T.X r).ι :=
    fun p q r hp hq h => ⟨fun i => match i with
      | ⟨0, _⟩ => pick p hp
      | ⟨1, _⟩ => pick q hq, (Fin.sum_univ_two _).trans h⟩
  have pext : ∀ {r : ℤ} (z w : (T.X r).ι), ((z.1 0).1 : ℤ) = (w.1 0).1 → z = w := fun z w h =>
    Subtype.ext (funext fun i => match i with
      | ⟨0, _⟩ => twoTerm_ext _ h
      | ⟨1, _⟩ => twoTerm_ext _ (by
          show ((z.1 1).1 : ℤ) = (w.1 1).1
          have hz : ((z.1 0).1 : ℤ) + (z.1 1).1 = _ := (Fin.sum_univ_two _).symm.trans z.2
          have hw : ((w.1 0).1 : ℤ) + (w.1 1).1 = _ := (Fin.sum_univ_two _).symm.trans w.2
          omega))
  have hdeg : ∀ {r : ℤ} (z : (T.X r).ι), (((z.1 0).1 : ℤ) = -1 ∨ ((z.1 0).1 : ℤ) = 0) ∧
      (((z.1 1).1 : ℤ) = -1 ∨ ((z.1 1).1 : ℤ) = 0) ∧ ((z.1 0).1 : ℤ) + (z.1 1).1 = r := fun z =>
    ⟨twoTerm_degree _ (z.1 0), twoTerm_degree _ (z.1 1), (Fin.sum_univ_two _).symm.trans z.2⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun p z => ?_⟩
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun z w => pext z w ?_⟩,
      ⟨pair (-1) (-1) (-2) (Or.inl rfl) (Or.inl rfl) (by norm_num)⟩⟩
    have := hdeg z; have := hdeg w; omega
  · refine (Nat.card_eq_two_iff).2 ⟨pair (-1) 0 (-1) (Or.inl rfl) (Or.inr rfl) (by norm_num),
      pair 0 (-1) (-1) (Or.inr rfl) (Or.inl rfl) (by norm_num), fun h => ?_,
      Set.eq_univ_of_forall fun z => ?_⟩
    · exact absurd (congrArg (fun x : (T.X (-1)).ι => ((x.1 0).1 : ℤ)) h) (by decide : (-1 : ℤ) ≠ 0)
    · rcases (hdeg z).1 with h | h
      · exact Or.inl (pext _ _ h)
      · exact Or.inr (pext _ _ h)
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun z w => pext z w ?_⟩,
      ⟨pair 0 0 0 (Or.inr rfl) (Or.inr rfl) (by norm_num)⟩⟩
    have := hdeg z; have := hdeg w; omega
  · obtain ⟨x, y, -, hz⟩ := stackComplex_summand (Or.inl rfl) (boundedAbove_twoTerm (𝟙 E))
      (boundedAbove_twoTerm (𝟙 E)) ⟨p, z⟩
    obtain ⟨h1, h2, h3⟩ := stackOp_diagrams (R := ℤ) e2 e2 0 0
    dsimp only at hz
    rw [hz]
    exact ⟨h1.trans (by decide), h2.trans (by decide), h3⟩

end TwoTerm

end StackingSanity

end BarNatan
