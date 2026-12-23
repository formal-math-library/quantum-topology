/-
Tests for the basepoint action on Khovanov homology.
-/
import Canon.Khovanov.BasepointAction
import Canon.Khovanov.Homology.Sanity
import Canon.Khovanov.Reduced
import Canon.Lemmas.Khovanov.Thin.MarkMul
import Canon.Lemmas.Khovanov.TotalHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Tests for the basepoint action

Multiplication by `x` is computed on basis vectors: on the round circle it sends `1` to `x` and
`x` to zero.  The total homology is the sum of the homologies of all bidegrees, and a boundary
of a diagram with a crossing vanishes in it.  For the crossingless diagram of the unlink with `k`
components and one point on each, the module is free of rank one on the class of `1 ⊗ ⋯ ⊗ 1`,
so that no product of different variables vanishes; for two points on one circle it is not free.
Multiplication by `x` lowers the quantum degree by two, and the chains modulo its image are the
reduced complex.  Two points on either side of a crossing of one strand act equally, and over one
variable the homology of the Hopf link is free: the kernel of the action is its image.
-/

namespace KhovanovB

namespace BasepointActionSanity

open Diagram Diagram.Example BasicSanity MvPolynomial

universe u

/-! ### Multiplication by `x` -/

/-- Value. A basis vector with the label `1` at the arc goes to the one with the label `x`. -/
theorem basepointMap_single_one (R : Type u) [CommRing R] (D : PD) (a : D.Edge)
    (S : EnhancedState D) (h : S.label (D.circleOf S.state a) = false) :
    basepointMap R D a (Pi.single S 1) =
      Pi.single ⟨S.state, Function.update S.label (D.circleOf S.state a) true⟩ 1 := by
  funext y
  obtain ⟨s, f⟩ := S
  obtain ⟨t, g⟩ := y
  simp only at h
  rw [basepointMap_apply, Pi.single_apply, Pi.single_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, he⟩
    obtain ⟨rfl, he'⟩ := (EnhancedState.mk.injEq ..).mp he
    obtain rfl := eq_of_heq he'
    simp only at hy
    rw [Function.update_idem, ← hy, Function.update_eq_self]
  · intro he
    obtain ⟨rfl, he'⟩ := (EnhancedState.mk.injEq ..).mp he
    obtain rfl := eq_of_heq he'
    simp only
    refine ⟨Function.update_self .., ?_⟩
    rw [Function.update_idem, ← h, Function.update_eq_self]

/-- Value. A basis vector with the label `x` at the arc goes to zero. -/
theorem basepointMap_single_x (R : Type u) [CommRing R] (D : PD) (a : D.Edge)
    (S : EnhancedState D) (h : S.label (D.circleOf S.state a) = true) :
    basepointMap R D a (Pi.single S 1) = 0 := by
  funext y
  rw [basepointMap_apply]
  split_ifs
  · refine Pi.single_eq_of_ne (fun h' => ?_) _
    subst h'
    simp at h
  · rfl

/-- The arc of the round circle. -/
def loopArc : unknot.Edge := Sum.inr loop

/-- Value. On the round circle multiplication by `x` sends `1` to `x` and `x` to zero. -/
theorem basepointMap_unknot :
    basepointMap ℤ unknot loopArc (Pi.single (mk unknot (st0 1) [] []) 1) =
        Pi.single (mk unknot (st0 1) [] [loop]) 1 ∧
      basepointMap ℤ unknot loopArc (Pi.single (mk unknot (st0 1) [] [loop]) 1) = 0 := by
  refine ⟨?_, basepointMap_single_x _ _ _ _ (by decide)⟩
  rw [basepointMap_single_one _ _ _ _ (by decide)]
  congr 1
  decide

/-- Value. On the diagram of the unknot with one crossing multiplication by `x` at one of the two
arcs changes only the circle through that arc. -/
theorem basepointMap_kink :
    basepointMap ℤ kink (kink.edgeOf (kd 0)) (Pi.single (mk kink (kst false) [] []) 1) =
        Pi.single (mk kink (kst false) [kd 0] []) 1 ∧
      basepointMap ℤ kink (kink.edgeOf (kd 0)) (Pi.single (mk kink (kst false) [kd 2] []) 1) =
        Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1 := by
  constructor <;> rw [basepointMap_single_one _ _ _ _ (by decide)] <;> congr 1 <;> decide

/-! ### The total homology -/

/-- Property. The total homology is the direct sum of the homologies in all bidegrees. -/
theorem totalHomology_equiv (R : Type) [CommRing R] (D : PD) (o : D.Orientation) :
    Nonempty
      ((DirectSum (ℤ × ℤ) fun b => homology R D o b.1 b.2) ≃ₗ[R] TotalHomology R D) :=
  nonempty_directSum_homology_equiv_totalHomology R D.isPlanar o

/-- Value. A boundary is zero in the total homology: on the diagram with one crossing the class
of `x` after the merge vanishes, since it is the image of `x ⊗ 1`. -/
theorem mk_boundary_kink
    (h : (Pi.single (mk kink (kst true) [kd 0] []) 1 : EnhancedState kink → ℤ) ∈
      LinearMap.ker (differential ℤ kink)) :
    TotalHomology.mk ℤ kink ⟨_, h⟩ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨_, HomologySanity.differential_kink.1⟩

/-- Property. On homology the action of a point is induced by multiplication by `x`. -/
theorem basepointAction_class (R : Type u) [CommRing R] (D : PD) (a : D.Edge)
    (z w : LinearMap.ker (differential R D)) (h : basepointMap R D a z = w) :
    basepointAction R D a (TotalHomology.mk R D z) = TotalHomology.mk R D w :=
  congrArg (TotalHomology.mk R D) (Subtype.ext h)

/-! ### The algebra and the module -/

/-- Property. The variables square to zero. -/
theorem gen_sq {ι : Type} (R : Type) [CommRing R] (i : ι) :
    (Ideal.Quotient.mk _ (X i) : BasepointAlgebra R ι) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)

/-- Property. The variable `X i` acts by the point `p i`. -/
theorem gen_smul {ι : Type} (R : Type u) [CommRing R] (D : PD) (p : ι → D.Edge) (i : ι)
    (z : TotalHomology R D) :
    letI := basepointModule R D p
    (Ideal.Quotient.mk _ (X i) : BasepointAlgebra R ι) • z = basepointAction R D (p i) z :=
  LinearMap.congr_fun (basepointHom_X R D p i) z

/-- Property. The constants act by the scalars. -/
theorem const_smul {ι : Type} (R : Type u) [CommRing R] (D : PD) (p : ι → D.Edge) (r : R)
    (z : TotalHomology R D) :
    letI := basepointModule R D p
    (Ideal.Quotient.mk _ (C r) : BasepointAlgebra R ι) • z = r • z :=
  LinearMap.congr_fun ((basepointHom R D p).commutes r) z

/-! ### The unlink -/

/-- The differential of a diagram without crossings is zero. -/
theorem differential_unlink (R : Type u) [CommRing R] (k : ℕ) :
    differential R (unlink k) = 0 := by
  refine LinearMap.ext fun f => funext fun y => ?_
  rw [differential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h0 : incidence (unlink k) x y = 0 := by
    unfold incidence cubeIncidence
    exact Finset.sum_eq_zero fun (c : Fin 0) _ => c.elim0
  rw [h0, Int.cast_zero, mul_zero]

/-- Value. On the homology of the round circle over the integers the variable of the point is
not zero. -/
theorem exists_gen_smul_ne_zero :
    letI := basepointModule ℤ unknot (fun _ : Fin 1 => loopArc)
    ∃ z : TotalHomology ℤ unknot,
      (Ideal.Quotient.mk _ (X 0) : BasepointAlgebra ℤ (Fin 1)) • z ≠ 0 := by
  letI := basepointModule ℤ unknot (fun _ : Fin 1 => loopArc)
  have hd : differential ℤ unknot = 0 := differential_unlink ℤ 1
  refine ⟨TotalHomology.mk ℤ unknot ⟨Pi.single (mk unknot (st0 1) [] []) 1, by simp [hd]⟩,
    fun h => ?_⟩
  rw [gen_smul, basepointAction_mk] at h
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h1 := congrFun (hg.symm.trans (LinearMap.congr_fun hd g)) (mk unknot (st0 1) [] [loop])
  simp only [Submodule.coe_subtype] at h1
  rw [basepointMap_unknot.1, Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- The points of the crossingless diagram of the unlink: one on each circle. -/
def loopPoints (k : ℕ) : Fin k → (unlink k).Edge := fun l => Sum.inr l

/-- The class of a chain of the crossingless diagram of the unlink. -/
noncomputable def cls (k : ℕ) :
    (EnhancedState (unlink k) → ZMod 2) ≃ₗ[ZMod 2] TotalHomology (ZMod 2) (unlink k) :=
  (LinearEquiv.ofTop _ (by rw [differential_unlink, LinearMap.ker_zero])).symm.trans
    (Submodule.quotEquivOfEqBot _ (by
      rw [eq_bot_iff]
      intro z hz
      have hz' : z.1 ∈ LinearMap.range (differential (ZMod 2) (unlink k)) := hz
      simp only [differential_unlink, LinearMap.range_zero, Submodule.mem_bot] at hz'
      exact Subtype.ext hz')).symm

/-- The action of a point on the classes of the unlink. -/
theorem basepointAction_cls (k : ℕ) (a : (unlink k).Edge)
    (f : EnhancedState (unlink k) → ZMod 2) :
    basepointAction (ZMod 2) (unlink k) a (cls k f) =
      cls k (basepointMap (ZMod 2) (unlink k) a f) :=
  rfl

/-- The circle of the crossingless diagram as a number. -/
def circleNumber {k : ℕ} (t : (unlink k).State) : (unlink k).Circle t → Fin k :=
  Sum.elim (fun d => d.1.1.elim0) id

/-- The enhanced state of the unlink with the circles of `s` labelled `x`. -/
def stateOn {k : ℕ} (s : Finset (Fin k)) : EnhancedState (unlink k) :=
  ⟨st0 k, fun C => decide (circleNumber (st0 k) C ∈ s)⟩

/-- The circles of an enhanced state of the unlink that are labelled `x`. -/
def markedSet {k : ℕ} (S : EnhancedState (unlink k)) : Finset (Fin k) :=
  Finset.univ.filter fun l => S.label ((unlink k).loopCircle S.state l) = true

/-- An enhanced state of the unlink is given by the circles labelled `x`. -/
theorem stateOn_markedSet {k : ℕ} (S : EnhancedState (unlink k)) : stateOn (markedSet S) = S := by
  refine (EnhancedState.eq_iff_label _ _).2
    ⟨funext fun c => c.elim0, fun d => d.1.elim0, fun l => ?_⟩
  revert l
  show ∀ l : Fin k, decide (l ∈ markedSet S) = S.label _
  intro l
  rw [Bool.eq_iff_iff, decide_eq_true_iff, markedSet, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ l)

/-- The circles labelled `x` of the enhanced state of a set of circles. -/
theorem markedSet_stateOn {k : ℕ} (s : Finset (Fin k)) : markedSet (stateOn s) = s := by
  ext l
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ l))).trans decide_eq_true_iff

/-- The action of a point on a basis vector of the unlink. -/
theorem basepointMap_stateOn {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :
    basepointMap (ZMod 2) (unlink k) (loopPoints k i) (Pi.single (stateOn s) 1) =
      if i ∈ s then 0 else Pi.single (stateOn (insert i s)) 1 := by
  by_cases h : i ∈ s
  · rw [if_pos h]
    exact basepointMap_single_x _ _ _ _ (decide_eq_true h)
  · rw [if_neg h, basepointMap_single_one _ _ _ _ (decide_eq_false h)]
    congr 1
    refine (EnhancedState.eq_iff_label _ _).2 ⟨rfl, fun d => d.1.elim0, fun l => ?_⟩
    revert l
    show ∀ l : Fin k,
      Function.update (stateOn s).label _ true _ = decide (l ∈ insert i s)
    intro l
    by_cases hl : l = i
    · subst hl
      exact (Function.update_self ..).trans (decide_eq_true (Finset.mem_insert_self l s)).symm
    · refine (Function.update_of_ne (fun h' => hl (Sum.inr.inj h')) _ _).trans ?_
      exact decide_eq_decide.2 (Finset.mem_insert.trans (or_iff_right hl)).symm

/-- The monomial of a set of variables. -/
noncomputable def monomialOn {k : ℕ} (s : Finset (Fin k)) : BasepointAlgebra (ZMod 2) (Fin k) :=
  ∏ l ∈ s, Ideal.Quotient.mk _ (X l)

/-- The classes of the basis vectors of the unlink are the monomials times the class of
`1 ⊗ ⋯ ⊗ 1`. -/
theorem monomialOn_smul {k : ℕ} (s : Finset (Fin k)) :
    letI := basepointModule (ZMod 2) (unlink k) (loopPoints k)
    monomialOn s • cls k (Pi.single (stateOn ∅) 1) = cls k (Pi.single (stateOn s) 1) := by
  letI := basepointModule (ZMod 2) (unlink k) (loopPoints k)
  induction s using Finset.induction_on with
  | empty => rw [monomialOn, Finset.prod_empty, one_smul]
  | insert i s hi ih =>
    rw [monomialOn, Finset.prod_insert hi, mul_smul]
    change _ • (monomialOn s • _) = _
    rw [ih, gen_smul, basepointAction_cls, basepointMap_stateOn, if_neg hi]

/-- The coordinates of a class of the unlink in the monomials. -/
noncomputable def coord (k : ℕ) :
    TotalHomology (ZMod 2) (unlink k) →ₗ[ZMod 2] BasepointAlgebra (ZMod 2) (Fin k) :=
  (∑ S : EnhancedState (unlink k),
    (LinearMap.proj S).smulRight (monomialOn (markedSet S))).comp (cls k).symm.toLinearMap

/-- The coordinates of the class of a basis vector. -/
theorem coord_cls {k : ℕ} (s : Finset (Fin k)) :
    coord k (cls k (Pi.single (stateOn s) 1)) = monomialOn s := by
  rw [coord, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.sum_apply, Finset.sum_eq_single (stateOn s)]
  · rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same, one_smul,
      markedSet_stateOn]
  · intro S _ hS
    rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hS, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coordinates commute with the action. -/
theorem coord_action {k : ℕ} (i : Fin k) (z : TotalHomology (ZMod 2) (unlink k)) :
    coord k (basepointAction (ZMod 2) (unlink k) (loopPoints k i) z) =
      Ideal.Quotient.mk _ (X i) * coord k z := by
  obtain ⟨f, rfl⟩ := (cls k).surjective z
  rw [pi_eq_sum_univ' f]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun S _ => congrArg _ ?_
  rw [← stateOn_markedSet S, basepointAction_cls, basepointMap_stateOn, coord_cls]
  by_cases h : i ∈ markedSet S
  · rw [if_pos h, map_zero, map_zero, monomialOn, ← Finset.mul_prod_erase _ _ h, ← mul_assoc,
      ← pow_two, gen_sq, zero_mul]
  · rw [if_neg h, coord_cls, monomialOn, Finset.prod_insert h]
    rfl

/-- Value. The Khovanov homology of the unlink with one point on each component is free of rank
one over the algebra, generated by the class of `1 ⊗ ⋯ ⊗ 1`. -/
theorem bijective_smul_unlink (k : ℕ) :
    letI := basepointModule (ZMod 2) (unlink k) (loopPoints k)
    Function.Bijective fun a : BasepointAlgebra (ZMod 2) (Fin k) =>
      a • cls k (Pi.single (stateOn ∅) 1) := by
  letI := basepointModule (ZMod 2) (unlink k) (loopPoints k)
  have hleft : ∀ a : BasepointAlgebra (ZMod 2) (Fin k),
      coord k (a • cls k (Pi.single (stateOn ∅) 1)) = a := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [const_smul, map_smul, coord_cls, monomialOn, Finset.prod_empty]
      exact (Algebra.algebraMap_eq_smul_one r).symm
    | add f g hf hg => rw [map_add, add_smul, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, mul_comm, mul_smul, gen_smul, coord_action, hf]
  refine ⟨Function.LeftInverse.injective hleft, fun z => ?_⟩
  obtain ⟨f, rfl⟩ := (cls k).surjective z
  refine ⟨∑ S : EnhancedState (unlink k),
    Ideal.Quotient.mk _ (C (f S)) * monomialOn (markedSet S), ?_⟩
  show (∑ S : EnhancedState (unlink k), _) • _ = _
  conv_rhs => rw [pi_eq_sum_univ' f]
  rw [Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_smul, monomialOn_smul, const_smul, map_smul, stateOn_markedSet]

/-- Value. The algebra of one point over the field of two elements has four elements. -/
theorem card_algebra_one_point : Nat.card (BasepointAlgebra (ZMod 2) (Fin 1)) = 4 := by
  rw [Nat.card_congr ((Equiv.ofBijective _ (bijective_smul_unlink 1)).trans
      (cls 1).symm.toEquiv), Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    show Fintype.card (EnhancedState (unlink 1)) = 2 from by decide +kernel]
  norm_num

/-- Example. The Khovanov module of the unlink is free. -/
theorem free_unlink (k : ℕ) :
    letI := basepointModule (ZMod 2) (unlink k) (loopPoints k)
    Module.Free (BasepointAlgebra (ZMod 2) (Fin k)) (TotalHomology (ZMod 2) (unlink k)) := by
  letI := basepointModule (ZMod 2) (unlink k) (loopPoints k)
  exact Module.Free.of_equiv (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (BasepointAlgebra (ZMod 2) (Fin k)) _
      (cls k (Pi.single (stateOn ∅) 1))) (bijective_smul_unlink k))

/-- Value. Two variables of the algebra of two points are different, and their product is not
zero. -/
theorem gen_ne : (Ideal.Quotient.mk _ (X 0) : BasepointAlgebra (ZMod 2) (Fin 2)) ≠
      Ideal.Quotient.mk _ (X 1) ∧
    (Ideal.Quotient.mk _ (X 0) : BasepointAlgebra (ZMod 2) (Fin 2)) * Ideal.Quotient.mk _ (X 1) ≠
      0 := by
  letI := basepointModule (ZMod 2) (unlink 2) (loopPoints 2)
  have key : ∀ i : Fin 2,
      (Ideal.Quotient.mk _ (X i) : BasepointAlgebra (ZMod 2) (Fin 2)) = monomialOn {i} :=
    fun i => (Finset.prod_singleton _ _).symm
  have hinj : ∀ s t : Finset (Fin 2), monomialOn s = monomialOn t → s = t := by
    intro s t h
    have h1 := monomialOn_smul s
    rw [h, monomialOn_smul] at h1
    have h2 : stateOn t = stateOn s := by
      by_contra hne
      simpa [Pi.single_eq_of_ne hne] using congrFun ((cls 2).injective h1) (stateOn t)
    rw [← markedSet_stateOn s, ← markedSet_stateOn t, h2]
  refine ⟨fun h => absurd (hinj {0} {1} (by rw [← key, ← key, h])) (by decide), fun h => ?_⟩
  have h1 := monomialOn_smul (k := 2) {0, 1}
  rw [monomialOn, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), h] at h1
  have hz : (0 : BasepointAlgebra (ZMod 2) (Fin 2)) • cls 2 (Pi.single (stateOn ∅) 1) = 0 :=
    Module.zero_smul _
  have h1 := hz.symm.trans h1
  simpa using congrFun ((cls 2).injective ((map_zero (cls 2)).trans h1)) (stateOn {0, 1})

/-- Non-example. With both points on one of the two circles of the unlink the module is not
free. -/
theorem not_free_unlink_same :
    letI := basepointModule (ZMod 2) (unlink 2) ![loopPoints 2 0, loopPoints 2 0]
    ¬ Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) (unlink 2)) := by
  letI := basepointModule (ZMod 2) (unlink 2) ![loopPoints 2 0, loopPoints 2 0]
  intro hfree
  have hann : ∀ z : TotalHomology (ZMod 2) (unlink 2),
      ((Ideal.Quotient.mk _ (X 0) : BasepointAlgebra (ZMod 2) (Fin 2)) -
        Ideal.Quotient.mk _ (X 1)) • z = 0 := by
    intro z
    rw [sub_smul, gen_smul, gen_smul]
    exact sub_self _
  obtain ⟨⟨ι, b⟩⟩ := hfree
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have := b.repr.toEquiv.subsingleton
    have h1 := (cls 2).injective (Subsingleton.elim (cls 2 (Pi.single (stateOn ∅) 1)) (cls 2 0))
    simpa using congrFun h1 (stateOn ∅)
  · have h1 := congrArg b.repr (hann (b i))
    rw [map_smul, b.repr_self, map_zero, Finsupp.smul_single, Finsupp.single_eq_zero,
      smul_eq_mul, mul_one, sub_eq_zero] at h1
    exact gen_ne.1 h1

/-! ### The Hopf link -/

/-- A chain homotopy on the standard diagram of the Hopf link between multiplication by `x` at
points of its two components, over the field of two elements: on three enhanced states of height
two it changes the smoothing at the first crossing, and on the others it is zero. -/
def hopfHomotopy : Module.End (ZMod 2) (EnhancedState hopf → ZMod 2) :=
  ((LinearMap.proj (mk hopf (hst true true) [hd 0 0] [])).smulRight
      (Pi.single (mk hopf (hst false true) [hd 0 0] []) 1) +
    (LinearMap.proj (mk hopf (hst true true) [hd 0 1] [])).smulRight
      (Pi.single (mk hopf (hst false true) [hd 0 0] []) 1)) +
    (LinearMap.proj (mk hopf (hst true true) [] [])).smulRight
      (Pi.single (mk hopf (hst false true) [] []) 1)

/-- One point on each component of the standard diagram of the Hopf link. -/
def hopfPoints : Fin 2 → hopf.Edge := ![hopf.edgeOf (hd 0 0), hopf.edgeOf (hd 0 1)]

/-- Value. On the Hopf link the points of the two components act in the same way on Khovanov
homology over the field of two elements. -/
theorem basepointAction_hopf :
    basepointAction (ZMod 2) hopf (hopfPoints 0) =
      basepointAction (ZMod 2) hopf (hopfPoints 1) := by
  have key :
      basepointMap (ZMod 2) hopf (hopfPoints 0) + basepointMap (ZMod 2) hopf (hopfPoints 1) =
      differential (ZMod 2) hopf ∘ₗ hopfHomotopy +
        hopfHomotopy ∘ₗ differential (ZMod 2) hopf := by
    refine (Pi.basisFun (ZMod 2) (EnhancedState hopf)).ext fun x => funext fun y => ?_
    simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.comp_apply, hopfHomotopy,
      LinearMap.smulRight_apply, LinearMap.proj_apply, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, basepointMap_apply, HomologySanity.differential_single, Pi.single_apply]
    revert x y
    decide +kernel
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective (ZMod 2) hopf z
  rw [basepointAction_mk, basepointAction_mk]
  refine (Submodule.Quotient.eq _).2 ⟨hopfHomotopy z.1, ?_⟩
  have h := LinearMap.congr_fun key z.1
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.1 z.2, map_zero, add_zero] at h
  rw [← h]
  exact (ZModModule.sub_eq_add _ _).symm

/-- Non-example. The Khovanov module of the Hopf link is not free: the two variables act in the
same way, and `x ⊗ x` over the first smoothing is a class that is not zero. -/
theorem not_free_hopf :
    letI := basepointModule (ZMod 2) hopf hopfPoints
    ¬ Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) hopf) := by
  letI := basepointModule (ZMod 2) hopf hopfPoints
  intro hfree
  obtain ⟨⟨ι, b⟩⟩ := hfree
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have := b.repr.toEquiv.subsingleton
    let x₀ : EnhancedState hopf := mk hopf (hst false false) [hd 0 0, hd 0 1, hd 0 2, hd 0 3] []
    have hx : (Pi.single x₀ 1 : EnhancedState hopf → ZMod 2) ∈
        LinearMap.ker (differential (ZMod 2) hopf) := by
      refine LinearMap.mem_ker.2 (funext fun y => ?_)
      rw [HomologySanity.differential_single]
      revert y
      decide +kernel
    have h0 : TotalHomology.mk (ZMod 2) hopf ⟨_, hx⟩ = TotalHomology.mk (ZMod 2) hopf 0 :=
      Subsingleton.elim _ _
    rw [map_zero] at h0
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    have h1 := congrFun hg x₀
    rw [differential_apply, Finset.sum_eq_zero fun x _ => ?_] at h1
    · simp at h1
    · have h2 : incidence hopf x x₀ = 0 := by
        revert x
        decide +kernel
      rw [h2, Int.cast_zero, mul_zero]
  · have h1 : ((Ideal.Quotient.mk _ (X 0) : BasepointAlgebra (ZMod 2) (Fin 2)) -
        Ideal.Quotient.mk _ (X 1)) • b i = 0 := by
      rw [sub_smul, gen_smul, gen_smul, basepointAction_hopf]
      exact sub_self _
    have h2 := congrArg b.repr h1
    rw [map_smul, b.repr_self, map_zero, Finsupp.smul_single, Finsupp.single_eq_zero,
      smul_eq_mul, mul_one, sub_eq_zero] at h2
    exact gen_ne.1 h2

/-! ### Degree, reduced complex, and points on one strand -/

/-- Property. Multiplication by `x` keeps the height and lowers the quantum degree by two. -/
theorem basepointMap_mem_bracketPiece (R : Type u) [CommRing R] (D : PD) (a : D.Edge)
    {f : EnhancedState D → R} {i j : ℤ} (hf : f ∈ bracketPiece R D i j) :
    basepointMap R D a f ∈ bracketPiece R D i (j - 2) :=
  markMul_mem_bracketPiece a hf

/-- Property. The complex of the chains tensored over `R[X] / (X²)` with the ring, `X` acting by
zero, is the reduced complex: forgetting the states labelled `x` at the point is a surjective
chain map onto it, and its kernel is the image of multiplication by `x`, which is also the kernel
of that multiplication. -/
theorem reduced_complex_basepointMap (R : Type u) [CommRing R] (D : PD) (a : D.Edge) :
    let r : (EnhancedState D → R) →ₗ[R] (ReducedState D a → R) :=
      LinearMap.funLeft R R fun z => z.1
    Function.Surjective r ∧ LinearMap.ker r = LinearMap.range (basepointMap R D a) ∧
      LinearMap.ker (basepointMap R D a) = LinearMap.range (basepointMap R D a) ∧
      r ∘ₗ differential R D = reducedDifferential R D a ∘ₗ r := by
  intro r
  have hker : ∀ f, r f = 0 ↔ basepointMap R D a f = 0 := fun f =>
    (Iff.intro (fun h y hy => congrFun h ⟨y, hy⟩)
      (fun h => funext fun z => h z.1 z.2)).trans (markMul_eq_zero_iff a f).symm
  have hrange : LinearMap.ker (basepointMap R D a) = LinearMap.range (basepointMap R D a) := by
    refine le_antisymm (fun f hf => ?_) ?_
    · let g : EnhancedState D → R := fun y =>
        f ⟨y.state, Function.update y.label (D.circleOf y.state a) true⟩
      refine ⟨g, funext fun y => ?_⟩
      rw [basepointMap_apply]
      cases hy : y.label (D.circleOf y.state a)
      · exact ((markMul_eq_zero_iff a f).1 hf y hy).symm
      · simp only [g, if_true, Function.update_idem]
        rw [← hy, Function.update_eq_self]
    · rintro f ⟨g, rfl⟩
      exact markMul_markMul a g
  refine ⟨fun g => ⟨fun y => if h : y.label (D.circleOf y.state a) = false then g ⟨y, h⟩ else 0,
    funext fun z => dif_pos z.2⟩, ?_, hrange, LinearMap.ext fun f => funext fun z => ?_⟩
  · rw [← hrange]
    exact SetLike.ext hker
  · exact (congrFun (funext (reducedDifferential_restrict R a D.isPlanar f)) z).symm

/-- A chain homotopy on the diagram of the unknot with one crossing: the coproduct, from the
circle of one smoothing to the two circles of the other. -/
def kinkHomotopy : Module.End (ZMod 2) (EnhancedState kink → ZMod 2) :=
  (LinearMap.proj (mk kink (kst true) [] [])).smulRight
      (Pi.single (mk kink (kst false) [kd 0] []) 1 + Pi.single (mk kink (kst false) [kd 2] []) 1) +
    (LinearMap.proj (mk kink (kst true) [kd 0] [])).smulRight
      (Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1)

/-- Value. Across the crossing of the one-crossing diagram of the unknot the two points of the
strand differ, but their multiplications by `x` are chain homotopic by `kinkHomotopy`, so they act
equally on the homology over the field of two elements. -/
theorem basepointAction_kink :
    kink.edgeOf (kd 0) ≠ kink.edgeOf (kd 2) ∧
    basepointMap (ZMod 2) kink (kink.edgeOf (kd 0)) +
        basepointMap (ZMod 2) kink (kink.edgeOf (kd 2)) =
      differential (ZMod 2) kink ∘ₗ kinkHomotopy + kinkHomotopy ∘ₗ differential (ZMod 2) kink ∧
    basepointAction (ZMod 2) kink (kink.edgeOf (kd 0)) =
      basepointAction (ZMod 2) kink (kink.edgeOf (kd 2)) := by
  have key : basepointMap (ZMod 2) kink (kink.edgeOf (kd 0)) +
        basepointMap (ZMod 2) kink (kink.edgeOf (kd 2)) =
      differential (ZMod 2) kink ∘ₗ kinkHomotopy +
        kinkHomotopy ∘ₗ differential (ZMod 2) kink := by
    refine (Pi.basisFun (ZMod 2) (EnhancedState kink)).ext fun x => funext fun y => ?_
    simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.comp_apply, kinkHomotopy,
      LinearMap.smulRight_apply, LinearMap.proj_apply, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, basepointMap_apply, HomologySanity.differential_single,
      Pi.single_apply]
    revert x y
    decide +kernel
  refine ⟨by decide, key, LinearMap.ext fun z => ?_⟩
  obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective (ZMod 2) kink z
  rw [basepointAction_mk, basepointAction_mk]
  refine (Submodule.Quotient.eq _).2 ⟨kinkHomotopy z.1, ?_⟩
  have h := LinearMap.congr_fun key z.1
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.1 z.2, map_zero, add_zero] at h
  rw [← h]
  exact (ZModModule.sub_eq_add _ _).symm

/-- The derivative in `x` of the labels: a basis vector goes to the sum of those with one label
`x` changed to `1`. -/
def labelDerivative (D : PD) : Module.End (ZMod 2) (EnhancedState D → ZMod 2) where
  toFun f y := ∑ C : D.Circle y.state,
    if y.label C = false then f ⟨y.state, Function.update y.label C true⟩ else 0
  map_add' f g := by
    funext y
    simp [← Finset.sum_add_distrib, ite_add_ite]
  map_smul' r f := by
    funext y
    simp [Finset.mul_sum, mul_ite]

/-- The derivative of the labels is a chain map on the diagram of the Hopf link. -/
theorem differential_labelDerivative_hopf :
    differential (ZMod 2) hopf ∘ₗ labelDerivative hopf =
      labelDerivative hopf ∘ₗ differential (ZMod 2) hopf := by
  refine (Pi.basisFun (ZMod 2) (EnhancedState hopf)).ext fun x => funext fun y => ?_
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, HomologySanity.differential_single,
    differential_apply, labelDerivative, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  revert x y
  decide +kernel

/-- On the diagram of the Hopf link the derivative of the labels inverts multiplication by `x`. -/
theorem labelDerivative_basepointMap_hopf (a : hopf.Edge) (f : EnhancedState hopf → ZMod 2) :
    labelDerivative hopf (basepointMap (ZMod 2) hopf a f) =
      f + basepointMap (ZMod 2) hopf a (labelDerivative hopf f) := by
  refine LinearMap.congr_fun (f := labelDerivative hopf ∘ₗ basepointMap (ZMod 2) hopf a)
    (g := LinearMap.id + basepointMap (ZMod 2) hopf a ∘ₗ labelDerivative hopf) ?_ f
  refine (Pi.basisFun (ZMod 2) (EnhancedState hopf)).ext fun x => funext fun y => ?_
  simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.comp_apply, labelDerivative,
    LinearMap.coe_mk, AddHom.coe_mk, basepointMap_apply, LinearMap.id_apply, Pi.add_apply,
    Pi.single_apply]
  revert a x y
  decide +kernel

/-- Value. Over one variable `F₂[X] / (X²)` the homology of the Hopf link is free: the kernel of
the action of a point is its image. -/
theorem ker_basepointAction_hopf (a : hopf.Edge) :
    LinearMap.ker (basepointAction (ZMod 2) hopf a) =
      LinearMap.range (basepointAction (ZMod 2) hopf a) := by
  refine le_antisymm (fun w hw => ?_) ?_
  · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective (ZMod 2) hopf w
    rw [LinearMap.mem_ker, basepointAction_mk] at hw
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 hw
    have hg' : differential (ZMod 2) hopf g = basepointMap (ZMod 2) hopf a z.1 := hg
    have hN : differential (ZMod 2) hopf (labelDerivative hopf z.1) = 0 :=
      (LinearMap.congr_fun differential_labelDerivative_hopf z.1).trans
        ((congrArg (labelDerivative hopf) (LinearMap.mem_ker.1 z.2)).trans (map_zero _))
    have e : differential (ZMod 2) hopf (labelDerivative hopf g) =
        basepointMap (ZMod 2) hopf a (labelDerivative hopf z.1) - z.1 := by
      rw [← LinearMap.comp_apply, differential_labelDerivative_hopf, LinearMap.comp_apply, hg',
        labelDerivative_basepointMap_hopf, ZModModule.sub_eq_add, add_comm]
    refine ⟨TotalHomology.mk (ZMod 2) hopf ⟨labelDerivative hopf z.1, hN⟩, ?_⟩
    rw [basepointAction_mk]
    exact (Submodule.Quotient.eq _).2 ⟨labelDerivative hopf g, e⟩
  · rintro _ ⟨w, rfl⟩
    exact LinearMap.congr_fun (basepointAction_sq (ZMod 2) hopf a) w

/-! ### One point on each component -/

/-- The numbering of the components of the crossingless diagram of the unlink by its circles. -/
def loopNumbering (k : ℕ) : (unlink k).Component ≃ Fin k where
  toFun := Sum.elim (Quotient.lift (fun d => d.1.elim0) fun d => d.1.elim0) id
  invFun := Sum.inr
  left_inv C := by
    rcases C with q | l
    · induction q using Quotient.ind with
      | _ d => exact d.1.elim0
    · rfl
  right_inv _ := rfl

/-- Example. One point on each circle of the unlink is a family of base points. -/
theorem isBasepointFamily_unlink (k : ℕ) :
    IsBasepointFamily (unlink k) (loopNumbering k) (loopPoints k) :=
  fun _ => rfl

/-- Value. On the unlink with three circles the point numbered `i` is on the circle `i`. -/
theorem isBasepointFamily_unlink_three :
    IsBasepointFamily (unlink 3) (loopNumbering 3)
      ![loopPoints 3 0, loopPoints 3 1, loopPoints 3 2] := by
  intro i
  fin_cases i <;> rfl

/-- Non-example. The two points in the other order, and two points on one circle, are not such
families for the same numbering. -/
theorem not_isBasepointFamily_unlink :
    ¬ IsBasepointFamily (unlink 2) (loopNumbering 2) ![loopPoints 2 1, loopPoints 2 0] ∧
      ¬ IsBasepointFamily (unlink 2) (loopNumbering 2) ![loopPoints 2 0, loopPoints 2 0] :=
  ⟨fun h => absurd (h 0) (by decide), fun h => absurd (h 1) (by decide)⟩

/-- Property. On a diagram with crossings the point at the arc of a dart lies on the component
of that dart. -/
theorem isBasepointFamily_iff_dart {n : ℕ} (D : PD) (e : D.Component ≃ Fin n)
    (d : Fin n → D.Dart) :
    IsBasepointFamily D e (fun i => D.edgeOf (d i)) ↔ ∀ i, e (D.componentOf (d i)) = i :=
  Iff.rfl

end BasepointActionSanity

end KhovanovB
