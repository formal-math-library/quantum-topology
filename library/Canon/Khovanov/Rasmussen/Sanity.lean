/-
Tests for the `q`-filtration of Lee homology and Rasmussen's invariant.
-/
import Canon.Khovanov.Rasmussen
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Khovanov.ExtremeGradings
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Lee.Examples
import Canon.Lemmas.Khovanov.Incidence

/-!
# Tests for the `q`-filtration of Lee homology, `s_min`, `s_max` and Rasmussen's invariant

The tests are carried by oriented diagrams of `Canon/Lemmas/Homfly/Examples.lean`:

* `loops 1`, the circle without crossings, the standard diagram of the unknot, and `loops 2`, two
  circles without crossings, a diagram of the unlink with two components;
* `kinkPos` and `kinkNeg`, the diagrams of the unknot with one positive and one negative
  crossing;
* `trefoilRight`, the standard diagram of the right-handed trefoil, with three positive
  crossings;
* `knot819`, the standard diagram of the knot `8_19`, the torus knot of type `(3, 4)`, with eight
  positive crossings.

They cover

* the `q`-filtration: its terms by supports, the formula `q = p + gr + n₊ - n₋` of the source,
  the grading of a generator, that it decreases, has finite length, is preserved by Lee's
  differential and does not depend on the orientation of a knot diagram; that Khovanov's
  differential preserves the `q`-grading and the rest of Lee's differential raises it by four;
* the induced filtration of Lee homology: its terms by representatives, that it decreases and has
  finite length, that every nonzero class has exactly one grading, the gradings of explicit
  classes of the unknot, that a filtered chain map of degree `k` induces a map of degree `k`;
* `s_min` and `s_max`: that they are the least and the greatest grading, the values `-1`, `1` of
  the unknot on three diagrams, `1`, `3` for the right-handed trefoil, `5`, `7` for `8_19`,
  `-2`, `2` for the unlink with two components, the relation `s_max = s_min + 2` and the parity
  for diagrams of knots, and that the classes of Lee's canonical cycles of a positive diagram of
  a knot have grading `s_min`;
* Rasmussen's invariant: the values `0`, `2` and `6` (twice the genus of the trefoil and of
  `8_19`), `s = s_min + 1` and evenness for diagrams of knots, the failure of both for the
  unlink, and the value `n - k + 1` for a diagram of a knot with `n` crossings, all positive, and
  `k` Seifert circles.
-/

namespace KhovanovB

namespace RasmussenSanity

open Diagram FilteredComplex LinkPoly.HomflyExample

/-! ### The `q`-filtration of Lee's complex -/

section QFiltration

variable (D : PD) (o : D.Orientation)

/-- Definition read back. A chain lies in the `n`-th term of the `q`-filtration exactly when
every enhanced state in its support has `q`-grading at least `n`, the `q`-grading being the
degree of the enhanced state plus `n₊ - 2 n₋`. -/
theorem mem_qFiltration_iff_support (n : ℤ) (f : EnhancedState D → ℚ) :
    f ∈ qFiltration D o n ↔ ∀ x, f x ≠ 0 → n ≤ x.qDegree
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) :=
  mem_qFiltration_iff D o n f

/-- The formula of the source. The generator of an enhanced state `x` lies in the `n`-th term
exactly when `n ≤ p(x) + gr(x) + n₊ - n₋`, where `p(x)` is the number of circles labelled `v₊`
minus the number of circles labelled `v₋` and `gr(x)` is the number of crossings with the
1-smoothing minus `n₋`. -/
theorem basis_mem_qFiltration_iff (n : ℤ) (x : EnhancedState D) :
    Pi.basisFun ℚ (EnhancedState D) x ∈ qFiltration D o n ↔
      n ≤ (((Finset.univ.filter fun C => x.label C = false).card : ℤ)
            - ((Finset.univ.filter fun C => x.label C = true).card : ℤ))
          + (((Finset.univ.filter fun c => x.state c = true).card : ℤ)
            - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
          + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
          - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
  rw [mem_qFiltration_iff]
  have hq : x.qDegree = ((Finset.univ.filter fun C => x.label C = false).card : ℤ)
      - ((Finset.univ.filter fun C => x.label C = true).card : ℤ)
      + ((Finset.univ.filter fun c => x.state c = true).card : ℤ) := rfl
  constructor
  · intro h
    have h1 := h x (by simp)
    rw [hq] at h1
    linarith
  · intro h y hy
    have hxy : y = x := by
      by_contra hne
      exact hy (by simp [Pi.basisFun_apply, hne])
    rw [hxy, hq]
    linarith

/-- The generator of an enhanced state has a grading for the `q`-filtration, its `q`-grading. -/
theorem hasGrading_basis_qFiltration (x : EnhancedState D) :
    HasGrading (qFiltration D o) (Pi.basisFun ℚ (EnhancedState D) x) (x.qDegree
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  rw [qFiltration_eq_degreeFiltration]
  exact hasGrading_basis _ _ x

/-- The `q`-filtration is decreasing. -/
theorem qFiltration_antitone : Antitone (qFiltration D o) := by
  rw [qFiltration_eq_degreeFiltration]
  exact degreeFiltration_antitone _ _

/-- The `q`-filtration has finite length: it starts with the whole complex and ends with zero. -/
theorem qFiltration_finite_length :
    ∃ a b : ℤ, qFiltration D o a = ⊤ ∧ qFiltration D o b = ⊥ := by
  rw [qFiltration_eq_degreeFiltration]
  exact exists_degreeFiltration_bounds _ _

variable {D}

/-- For a planar diagram, every generator that occurs in Lee's differential of a generator `x`
has the `q`-grading of `x` or that grading plus four; in particular it is not smaller. -/
theorem qDegree_of_leeIncidence_ne_zero (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : leeIncidence D x y ≠ 0) : y.qDegree = x.qDegree ∨ y.qDegree = x.qDegree + 4 := by
  rw [leeIncidence, cubeIncidence_eq_of_isPlanar hD] at h
  have := CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => hD.circleOf_merge_or_split s c hs))
    leeMulCoeff leeComulCoeff (by decide) (by decide) h
  rw [qDegree_equivSigma, qDegree_equivSigma] at this
  exact this.2

/-- The `q`-filtration is a filtration of Lee's complex: for a planar diagram, Lee's differential
maps every term of the `q`-filtration into itself. -/
theorem leeDifferential_mem_qFiltration (hD : D.IsPlanar) (n : ℤ) (f : EnhancedState D → ℚ)
    (hf : f ∈ qFiltration D o n) : leeDifferential D f ∈ qFiltration D o n := by
  rw [mem_qFiltration_iff] at hf ⊢
  intro y hy
  rw [leeDifferential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := left_ne_zero_of_mul hx
  have hxy : leeIncidence D x y ≠ 0 := by
    intro h0
    exact hx (by rw [h0, Int.cast_zero, mul_zero])
  have h1 := hf x hfx
  rcases qDegree_of_leeIncidence_ne_zero hD hxy with h | h <;> rw [h] <;> linarith

/-- Khovanov's differential preserves the `q`-grading: for a planar diagram, every generator
that occurs in the Khovanov differential of a generator of `q`-grading `i` has `q`-grading
`i`. -/
theorem hasGrading_of_incidence_ne_zero (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : incidence D x y ≠ 0) {i : ℤ}
    (hx : HasGrading (qFiltration D o) (Pi.basisFun ℚ (EnhancedState D) x) i) :
    HasGrading (qFiltration D o) (Pi.basisFun ℚ (EnhancedState D) y) i := by
  have hi := hx.unique (qFiltration_antitone D o) (hasGrading_basis_qFiltration D o x)
  have hy := hasGrading_basis_qFiltration D o y
  rw [(incidence_ne_zero hD h).2, ← hi] at hy
  exact hy

/-- The part `Φ` of Lee's differential that is not in Khovanov's raises the `q`-grading by four:
for a planar diagram, if the coefficients of a generator `y` in Lee's differential and in
Khovanov's differential of a generator `x` of `q`-grading `i` differ, then `y` has `q`-grading
`i + 4`. -/
theorem hasGrading_of_leeIncidence_ne_incidence (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : leeIncidence D x y ≠ incidence D x y) {i : ℤ}
    (hx : HasGrading (qFiltration D o) (Pi.basisFun ℚ (EnhancedState D) x) i) :
    HasGrading (qFiltration D o) (Pi.basisFun ℚ (EnhancedState D) y) (i + 4) := by
  have hq : y.qDegree = x.qDegree + 4 := by
    have hsub : leeIncidence D x y - incidence D x y =
        CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) (fun a b c => leeMulCoeff a b c - mulCoeff a b c)
          (fun a b c => leeComulCoeff a b c - comulCoeff a b c)
          (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
      rw [leeIncidence, incidence, cubeIncidence_eq_of_isPlanar hD,
        cubeIncidence_eq_of_isPlanar hD]
      unfold CubeCommutes.cubeIncidence
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    have hne : CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) (fun a b c => leeMulCoeff a b c - mulCoeff a b c)
          (fun a b c => leeComulCoeff a b c - comulCoeff a b c)
          (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) ≠ 0 := by
      rw [← hsub]
      exact sub_ne_zero.2 h
    obtain ⟨c, hc, hy, hcase⟩ := CubeDegree.labelSum_of_cubeIncidence_ne_zero D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
      (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) (fun s c hs => hD.circleOf_merge_or_split s c hs))
      _ _ (fun b => if b then -1 else 1) hne
    have hh := CubeDegree.height_of_update hc hy
    rw [qDegree_eq_cube, qDegree_eq_cube]
    unfold CubeDegree.qDegree
    rcases hcase with ⟨hne, hsum⟩ | ⟨hne, hsum⟩
    · obtain ⟨ha, hb, hc'⟩ := (by decide : ∀ a b c : Bool,
        leeMulCoeff a b c - mulCoeff a b c ≠ 0 → a = true ∧ b = true ∧ c = false) _ _ _ hne
      rw [ha, hb, hc'] at hsum
      revert hsum
      simp only [if_true, Bool.false_eq_true, if_false]
      intro hsum
      omega
    · obtain ⟨ha, hb, hc'⟩ := (by decide : ∀ a b c : Bool,
        leeComulCoeff a b c - comulCoeff a b c ≠ 0 → a = true ∧ b = false ∧ c = false) _ _ _ hne
      rw [ha, hb, hc'] at hsum
      revert hsum
      simp only [if_true, Bool.false_eq_true, if_false]
      intro hsum
      omega
  have hi := hx.unique (qFiltration_antitone D o) (hasGrading_basis_qFiltration D o x)
  have hy := hasGrading_basis_qFiltration D o y
  rw [hq] at hy
  have he : x.qDegree + 4
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i + 4 := by
    rw [hi]
    ring
  rw [he] at hy
  exact hy

/-- The `q`-filtration of a diagram with one component, a diagram of a knot, does not depend on
its orientation. -/
theorem qFiltration_eq_of_numComponents_eq_one (h1 : D.numComponentsB = 1)
    (o₁ o₂ : D.Orientation) : qFiltration D o₁ = qFiltration D o₂ := by
  unfold qFiltration
  rw [D.card_filter_sign_eq_of_numComponents_eq_one h1 o₁ o₂ 1,
    D.card_filter_sign_eq_of_numComponents_eq_one h1 o₁ o₂ (-1)]

end QFiltration

/-- The enhanced state of the circle without crossings whose circle has the label `a`. -/
def circleState (a : Bool) : EnhancedState (loops 1) :=
  ⟨fun c => c.elim0, fun _ => a⟩

/-- Value. On the circle without crossings the generator labelled `v₊` has `q`-grading `1`. -/
theorem hasGrading_circleState_plus :
    HasGrading (qFiltration (loops 1) (loopsO 1))
      (Pi.basisFun ℚ (EnhancedState (loops 1)) (circleState false)) 1 := by
  have h := hasGrading_basis_qFiltration (loops 1) (loopsO 1) (circleState false)
  have hq : (circleState false).qDegree = 1 := by decide +kernel
  have hp : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = 1).card = 0 := by decide
  have hn : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = -1).card = 0 := by decide
  rw [hq, hp, hn] at h
  exact h

/-- Value. On the circle without crossings the generator labelled `v₋` has `q`-grading `-1`. -/
theorem hasGrading_circleState_minus :
    HasGrading (qFiltration (loops 1) (loopsO 1))
      (Pi.basisFun ℚ (EnhancedState (loops 1)) (circleState true)) (-1) := by
  have h := hasGrading_basis_qFiltration (loops 1) (loopsO 1) (circleState true)
  have hq : (circleState true).qDegree = -1 := by decide +kernel
  have hp : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = 1).card = 0 := by decide
  have hn : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = -1).card = 0 := by decide
  rw [hq, hp, hn] at h
  exact h

/-- Non-example. On the circle without crossings the generator labelled `v₋` does not lie in the
term of index `0` of the `q`-filtration. -/
theorem basis_circleState_minus_notMem :
    Pi.basisFun ℚ (EnhancedState (loops 1)) (circleState true) ∉
      qFiltration (loops 1) (loopsO 1) 0 := by
  have h := hasGrading_circleState_minus
  exact h.2

/-! ### The filtration of Lee homology -/

section LeeFiltration

variable (D : PD) (o : D.Orientation)

/-- Definition read back. A class of Lee homology lies in the `n`-th term of the induced
filtration exactly when it is represented by a cycle all of whose enhanced states have
`q`-grading at least `n`. -/
theorem mem_leeFiltration_iff (n : ℤ) (x : LeeHomology D) :
    x ∈ leeFiltration D o n ↔ ∃ z : LinearMap.ker (leeDifferential D),
      (∀ y, (z : EnhancedState D → ℚ) y ≠ 0 → n ≤ y.qDegree
        + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) ∧
      (Submodule.Quotient.mk z : LinearMap.ker (leeDifferential D) ⧸
        (LinearMap.range (leeDifferential D)).submoduleOf (LinearMap.ker (leeDifferential D))) =
        x := by
  have h := mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o) (n := n) (x := x)
  simp only [mem_qFiltration_iff] at h
  exact h

/-- The induced filtration of Lee homology is decreasing. -/
theorem leeFiltration_antitone : Antitone (leeFiltration D o) :=
  inducedFiltration_antitone _ _ (qFiltration_antitone D o)

/-- The induced filtration of Lee homology has finite length. -/
theorem leeFiltration_finite_length :
    ∃ a b : ℤ, leeFiltration D o a = ⊤ ∧ leeFiltration D o b = ⊥ := by
  obtain ⟨a, b, ha, hb⟩ := qFiltration_finite_length D o
  exact ⟨a, b, inducedFiltration_eq_top _ _ ha, inducedFiltration_eq_bot _ _ hb⟩

/-- Every nonzero class of Lee homology has exactly one grading. -/
theorem existsUnique_hasGrading (x : LeeHomology D) (hx : x ≠ 0) :
    ∃! i, HasGrading (leeFiltration D o) x i := by
  obtain ⟨a, b, ha, hb⟩ := leeFiltration_finite_length D o
  obtain ⟨i, hi⟩ := exists_hasGrading (leeFiltration_antitone D o) ha hb hx
  exact ⟨i, hi, fun j hj => hj.unique (leeFiltration_antitone D o) hi⟩

/-- The zero class has no grading. -/
theorem not_hasGrading_zero_class (i : ℤ) :
    ¬ HasGrading (leeFiltration D o) (0 : LeeHomology D) i :=
  not_hasGrading_zero i

/-- A chain map between the Lee complexes of two diagrams that is filtered of degree `k` for the
`q`-filtrations induces a map of degree `k` for the induced filtrations: it carries a cycle
whose class lies in the `n`-th term to a cycle whose class lies in the `(n + k)`-th term. -/
theorem map_mem_leeFiltration {D' : PD} (o' : D'.Orientation)
    (f : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D' → ℚ))
    (hf : f ∘ₗ leeDifferential D = leeDifferential D' ∘ₗ f) (k : ℤ)
    (hk : ∀ n, ∀ v ∈ qFiltration D o n, f v ∈ qFiltration D' o' (n + k)) (n : ℤ)
    (z : LinearMap.ker (leeDifferential D))
    (hz : (Submodule.Quotient.mk z : LeeHomology D) ∈ leeFiltration D o n) :
    (Submodule.Quotient.mk ⟨f z, map_mem_ker hf z⟩ : LeeHomology D') ∈
      leeFiltration D' o' (n + k) :=
  homologyMap_mem_inducedFiltration hf (hk n) hz

end LeeFiltration

/-- The class in the Lee homology of the circle without crossings of the generator whose circle
has the label `a`; the differential is zero, so every chain is a cycle. -/
noncomputable def circleClass (a : Bool) : LeeHomology (loops 1) :=
  Submodule.Quotient.mk ⟨Pi.basisFun ℚ (EnhancedState (loops 1)) (circleState a), by
    show _ ∈ LinearMap.ker (leeDifferential (loops 1))
    rw [leeDifferential_eq_zero rfl]
    exact LinearMap.mem_ker.2 rfl⟩

/-- Value. In the Lee homology of the circle without crossings the class of the generator
labelled `v₊` has grading `1`. -/
theorem hasGrading_circleClass_plus :
    HasGrading (leeFiltration (loops 1) (loopsO 1)) (circleClass false) 1 :=
  (hasGrading_mk_iff_of_eq_zero (leeDifferential_eq_zero rfl) _ _).2 hasGrading_circleState_plus

/-- Value. In the Lee homology of the circle without crossings the class of the generator
labelled `v₋` has grading `-1`. -/
theorem hasGrading_circleClass_minus :
    HasGrading (leeFiltration (loops 1) (loopsO 1)) (circleClass true) (-1) :=
  (hasGrading_mk_iff_of_eq_zero (leeDifferential_eq_zero rfl) _ _).2 hasGrading_circleState_minus

/-- Non-example. The class of the generator labelled `v₋` of the circle without crossings does
not lie in the term of index `0` of the induced filtration. -/
theorem circleClass_minus_notMem :
    circleClass true ∉ leeFiltration (loops 1) (loopsO 1) 0 :=
  hasGrading_circleClass_minus.2

/-- Value. The sum of the two classes of the circle without crossings has the smaller of their
gradings. -/
theorem hasGrading_circleClass_add :
    HasGrading (leeFiltration (loops 1) (loopsO 1)) (circleClass true + circleClass false)
      (-1) := by
  have h := HasGrading.combination (leeFiltration_antitone (loops 1) (loopsO 1))
    hasGrading_circleClass_minus hasGrading_circleClass_plus (by norm_num) (a := (1 : ℚ))
    one_ne_zero 1
  simpa using h

/-! ### The numbers `s_min` and `s_max` -/

section Extremes

variable (D : PD) (o : D.Orientation)

/-- The gradings that the induced filtration gives to the nonzero classes of Lee homology are
the gradings computed from the degree of the enhanced states shifted by `n₊ - 2 n₋`. -/
theorem gradings_eq_leeGradings :
    {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} =
      leeGradings D (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  have h : qFiltration D o = degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) (fun x =>
      x.qDegree + (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) := by
    rw [qFiltration_eq_degreeFiltration]
    congr 1
    funext x
    ring
  unfold leeGradings
  rw [← h]
  rfl

/-- The gradings of the nonzero classes of Lee homology are bounded. -/
theorem gradings_bounded :
    BddBelow {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} ∧
      BddAbove {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} := by
  obtain ⟨a, b, ha, hb⟩ := leeFiltration_finite_length D o
  have h := gradings_subset_Ico (leeFiltration_antitone D o) ha hb
  exact ⟨⟨a, fun i hi => (h hi).1⟩, ⟨b, fun i hi => (h hi).2.le⟩⟩

/-- `s_min` is a lower bound of the gradings of the nonzero classes. -/
theorem sMin_le_of_hasGrading {x : LeeHomology D} {i : ℤ}
    (h : HasGrading (leeFiltration D o) x i) : sMin D o ≤ i :=
  csInf_le (gradings_bounded D o).1 ⟨x, h.ne_zero, h⟩

/-- `s_max` is an upper bound of the gradings of the nonzero classes. -/
theorem le_sMax_of_hasGrading {x : LeeHomology D} {i : ℤ}
    (h : HasGrading (leeFiltration D o) x i) : i ≤ sMax D o :=
  le_csSup (gradings_bounded D o).2 ⟨x, h.ne_zero, h⟩

/-- If Lee homology is not zero, `s_min` is the grading of a nonzero class: it is the least
grading. -/
theorem exists_hasGrading_sMin [Nontrivial (LeeHomology D)] :
    ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x (sMin D o) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : LeeHomology D)
  obtain ⟨i, hi, -⟩ := existsUnique_hasGrading D o x hx
  have hne : {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i}.Nonempty :=
    ⟨i, x, hx, hi⟩
  exact Int.csInf_mem hne (gradings_bounded D o).1

/-- If Lee homology is not zero, `s_max` is the grading of a nonzero class: it is the greatest
grading. -/
theorem exists_hasGrading_sMax [Nontrivial (LeeHomology D)] :
    ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x (sMax D o) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : LeeHomology D)
  obtain ⟨i, hi, -⟩ := existsUnique_hasGrading D o x hx
  have hne : {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i}.Nonempty :=
    ⟨i, x, hx, hi⟩
  exact Int.csSup_mem hne (gradings_bounded D o).2

/-- The value outside the domain. If Lee homology is zero, `s_min` and `s_max` are `0`. -/
theorem sMin_sMax_of_subsingleton [Subsingleton (LeeHomology D)] :
    sMin D o = 0 ∧ sMax D o = 0 := by
  have h : {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, -⟩
    exact hx (Subsingleton.elim x 0)
  rw [sMin_eq_sInf_gradings, sMax_eq_sSup_gradings]
  rw [h]
  exact ⟨Int.csInf_empty, Int.csSup_empty⟩

variable {D}

/-- Proposition 3.3 of the source for diagrams: for a planar diagram with one component,
`s_max = s_min + 2`. -/
theorem sMax_eq_sMin_add_two (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    sMax D o = sMin D o + 2 :=
  (rasmussen_of_isPlanar o hD h1).2.1

/-- For a planar diagram with one component, `s_min` and `s_max` are odd. -/
theorem odd_sMin_sMax (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    Odd (sMin D o) ∧ Odd (sMax D o) :=
  ⟨(rasmussen_of_isPlanar o hD h1).2.2.1, (rasmussen_of_isPlanar o hD h1).2.2.2.1⟩

/-- For a diagram with one component, `s_min` and `s_max` do not depend on the orientation. -/
theorem sMin_sMax_eq_of_numComponents_eq_one (h1 : D.numComponentsB = 1)
    (o₁ o₂ : D.Orientation) : sMin D o₁ = sMin D o₂ ∧ sMax D o₁ = sMax D o₂ := by
  unfold sMin sMax leeFiltration
  rw [qFiltration_eq_of_numComponents_eq_one h1 o₁ o₂]
  exact ⟨rfl, rfl⟩

/-- The computation for positive diagrams. Let `D` be a planar diagram with one component whose
all-zero smoothing has `k` circles, coloured so that the two arcs at every crossing lie on
circles of different colours (for a diagram with only positive crossings the all-zero smoothing
is the oriented one and such a colouring exists). Then `s_min = n₊ - 2 n₋ - k` and
`s_max = n₊ - 2 n₋ - k + 2`. -/
theorem sMin_sMax_of_alternating_corner (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (κ : D.Circle (fun _ => false) → Bool)
    (hκ : ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2)))) :
    sMin D o = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
        - D.numCircles (fun _ => false) ∧
      sMax D o = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
        - D.numCircles (fun _ => false) + 2 := by
  rw [sMin_eq_sInf_gradings, sMax_eq_sSup_gradings]
  rw [gradings_eq_leeGradings, leeGradings_of_alternating_corner hD h1 κ hκ, csInf_pair,
    csSup_pair]
  constructor
  · exact min_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- Corollary 3.6 of the source, for a diagram of a knot whose canonical generators sit in the
all-zero smoothing.  Let `κ` colour the circles of the all-zero smoothing, with different colours
on the two arcs at every crossing.  The canonical chain of `κ` is the tensor product over these
circles of `v₊ + v₋` on the circles coloured `false` and of `v₊ - v₋` on those coloured `true`,
expanded in the generators; these two vectors are, up to sign, the basis `a`, `b` of the source.
The class of a cycle equal to this chain has grading `s_min`. -/
theorem hasGrading_canonical_sMin (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (κ : D.Circle (fun _ => false) → Bool)
    (hκ : ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2))))
    (z : LinearMap.ker (leeDifferential D))
    (hz : (z : EnhancedState D → ℚ) = ∑ ε : D.Circle (fun _ => false) → Bool,
      (∏ C, if κ C && ε C then (-1 : ℚ) else 1) •
        Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩) :
    HasGrading (leeFiltration D o) (Submodule.Quotient.mk z : LeeHomology D) (sMin D o) := by
  have h : qFiltration D o = degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) (fun x =>
      x.qDegree + (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) := by
    rw [qFiltration_eq_degreeFiltration]
    congr 1
    funext x
    ring
  rw [(sMin_sMax_of_alternating_corner o hD h1 κ hκ).1]
  unfold leeFiltration
  rw [h]
  exact hasGrading_mk_sum_corner hD κ _ z hz

/-- Corollary 3.6 of the source for a positive diagram of a knot, `s(s_o) = s(s_ō) = s_min`:
the all-zero smoothing is the oriented resolution, its circles carry a colouring `κ` with
different colours on the two arcs at every crossing, the canonical chains of `κ` and of the
opposite colouring are cycles of Lee's differential, and their classes both have grading
`s_min`. -/
theorem exists_canonical_sMin_of_positive (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (hpos : ∀ c, D.sign o c = 1) :
    ∃ (κ : D.Circle (fun _ => false) → Bool) (z z' : LinearMap.ker (leeDifferential D)),
      (∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
        κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2)))) ∧
      (z : EnhancedState D → ℚ) = ∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ C, if κ C && ε C then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩ ∧
      (z' : EnhancedState D → ℚ) = ∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ C, if !κ C && ε C then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩ ∧
      HasGrading (leeFiltration D o) (Submodule.Quotient.mk z : LeeHomology D) (sMin D o) ∧
      HasGrading (leeFiltration D o) (Submodule.Quotient.mk z' : LeeHomology D) (sMin D o) := by
  obtain ⟨κ, hκ⟩ := hD.exists_alternating_of_positive o hpos
  have hκ' : ∀ c, (fun C => !κ C) (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      (fun C => !κ C) (D.circleOf (fun _ => false) (D.edgeOf (c, 2))) := by
    intro c h
    apply hκ c
    simpa using h
  exact ⟨κ, ⟨_, LinearMap.mem_ker.2 (leeDifferential_sum_corner hD κ hκ)⟩,
    ⟨_, LinearMap.mem_ker.2 (leeDifferential_sum_corner hD _ hκ')⟩, hκ, rfl, rfl,
    hasGrading_canonical_sMin o hD h1 κ hκ _ rfl,
    hasGrading_canonical_sMin o hD h1 _ hκ' _ rfl⟩

end Extremes

/-! ### Values of `s_min` and `s_max` -/

/-- Value. The gradings of the nonzero classes of the Lee homology of the circle without crossings
are `-1` and `1`. -/
theorem gradings_unknot :
    {i | ∃ x : LeeHomology (loops 1), x ≠ 0 ∧ HasGrading (leeFiltration (loops 1) (loopsO 1)) x i} =
      {-1, 1} := by
  have hp : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = 1).card = 0 := by decide
  have hn : (Finset.univ.filter fun c => (loops 1).sign (loopsO 1) c = -1).card = 0 := by decide
  rw [gradings_eq_leeGradings, leeGradings_loops_one, hp, hn]
  norm_num

/-- Value. The value of the source: `s_min` of the unknot is `-1`. -/
theorem sMin_unknot : sMin (loops 1) (loopsO 1) = -1 := by
  rw [sMin_eq_sInf_gradings]
  rw [gradings_unknot, csInf_pair]
  norm_num

/-- Value. The value of the source: `s_max` of the unknot is `1`. -/
theorem sMax_unknot : sMax (loops 1) (loopsO 1) = 1 := by
  rw [sMax_eq_sSup_gradings]
  rw [gradings_unknot, csSup_pair]
  norm_num

/-- Value. The diagram of the unknot with one positive crossing has the gradings of the circle; here
`n₊ = 1` enters. -/
theorem gradings_kinkPos :
    {i | ∃ x : LeeHomology kinkPos, x ≠ 0 ∧ HasGrading (leeFiltration kinkPos kinkPosO) x i} =
      {-1, 1} := by
  have hp : (Finset.univ.filter fun c => kinkPos.sign kinkPosO c = 1).card = 1 := by decide
  have hn : (Finset.univ.filter fun c => kinkPos.sign kinkPosO c = -1).card = 0 := by decide
  rw [gradings_eq_leeGradings, leeGradings_kinkPos, hp, hn]
  norm_num

/-- Value. `s_min` of the diagram of the unknot with one positive crossing is `-1`. -/
theorem sMin_kinkPos : sMin kinkPos kinkPosO = -1 := by
  rw [sMin_eq_sInf_gradings]
  rw [gradings_kinkPos, csInf_pair]
  norm_num

/-- Value. `s_max` of the diagram of the unknot with one positive crossing is `1`. -/
theorem sMax_kinkPos : sMax kinkPos kinkPosO = 1 := by
  rw [sMax_eq_sSup_gradings]
  rw [gradings_kinkPos, csSup_pair]
  norm_num

/-- Value. The diagram of the unknot with one negative crossing has the gradings of the circle; here
`- 2 n₋ = -2` enters. -/
theorem gradings_kinkNeg :
    {i | ∃ x : LeeHomology kinkNeg, x ≠ 0 ∧ HasGrading (leeFiltration kinkNeg kinkNegO) x i} =
      {-1, 1} := by
  have hp : (Finset.univ.filter fun c => kinkNeg.sign kinkNegO c = 1).card = 0 := by decide
  have hn : (Finset.univ.filter fun c => kinkNeg.sign kinkNegO c = -1).card = 1 := by decide
  rw [gradings_eq_leeGradings, leeGradings_kinkNeg, hp, hn]
  norm_num

/-- Value. `s_min` of the diagram of the unknot with one negative crossing is `-1`. -/
theorem sMin_kinkNeg : sMin kinkNeg kinkNegO = -1 := by
  rw [sMin_eq_sInf_gradings]
  rw [gradings_kinkNeg, csInf_pair]
  norm_num

/-- Value. `s_max` of the diagram of the unknot with one negative crossing is `1`. -/
theorem sMax_kinkNeg : sMax kinkNeg kinkNegO = 1 := by
  rw [sMax_eq_sSup_gradings]
  rw [gradings_kinkNeg, csSup_pair]
  norm_num

/-- Value. The gradings of the nonzero classes of the Lee homology of the right-handed trefoil are
`1` and `3`. -/
theorem gradings_trefoilRight :
    {i | ∃ x : LeeHomology trefoilRight,
        x ≠ 0 ∧ HasGrading (leeFiltration trefoilRight trefoilRightO) x i} =
      {1, 3} := by
  have hp : (Finset.univ.filter fun c => trefoilRight.sign trefoilRightO c = 1).card = 3 := by
    decide
  have hn : (Finset.univ.filter fun c => trefoilRight.sign trefoilRightO c = -1).card = 0 := by
    decide
  rw [gradings_eq_leeGradings, leeGradings_trefoilRight, hp, hn]
  norm_num

/-- Value. `s_min` of the right-handed trefoil is `1`. -/
theorem sMin_trefoilRight : sMin trefoilRight trefoilRightO = 1 := by
  rw [sMin_eq_sInf_gradings]
  rw [gradings_trefoilRight, csInf_pair]
  norm_num

/-- Value. `s_max` of the right-handed trefoil is `3`. -/
theorem sMax_trefoilRight : sMax trefoilRight trefoilRightO = 3 := by
  rw [sMax_eq_sSup_gradings]
  rw [gradings_trefoilRight, csSup_pair]
  norm_num

/-- Value. The gradings of the nonzero classes of the Lee homology of the knot `8_19` are `5` and
`7`. -/
theorem gradings_knot819 :
    {i | ∃ x : LeeHomology knot819, x ≠ 0 ∧ HasGrading (leeFiltration knot819 knot819O) x i} =
      {5, 7} := by
  have hp : (Finset.univ.filter fun c => knot819.sign knot819O c = 1).card = 8 := by decide +kernel
  have hn : (Finset.univ.filter fun c => knot819.sign knot819O c = -1).card = 0 := by decide +kernel
  rw [gradings_eq_leeGradings, leeGradings_knot819, hp, hn]
  norm_num

/-- Value. `s_min` of the knot `8_19` is `5`. -/
theorem sMin_knot819 : sMin knot819 knot819O = 5 := by
  rw [sMin_eq_sInf_gradings]
  rw [gradings_knot819, csInf_pair]
  norm_num

/-- Value. `s_max` of the knot `8_19` is `7`. -/
theorem sMax_knot819 : sMax knot819 knot819O = 7 := by
  rw [sMax_eq_sSup_gradings]
  rw [gradings_knot819, csSup_pair]
  norm_num

/-- Value. The gradings of the nonzero classes of the Lee homology of two circles without
crossings, a diagram of the unlink with two components, are `-2`, `0` and `2`. -/
theorem gradings_unlink :
    {i | ∃ x : LeeHomology (loops 2), x ≠ 0 ∧ HasGrading (leeFiltration (loops 2) (loopsO 2)) x i} =
      {-2, 0, 2} := by
  have hp : (Finset.univ.filter fun c => (loops 2).sign (loopsO 2) c = 1).card = 0 := by decide
  have hn : (Finset.univ.filter fun c => (loops 2).sign (loopsO 2) c = -1).card = 0 := by decide
  rw [gradings_eq_leeGradings, leeGradings_loops_two, hp, hn]
  norm_num

/-- Value. `s_min` of the diagram of the unlink with two components is `-2`. -/
theorem sMin_unlink : sMin (loops 2) (loopsO 2) = -2 := by
  rw [sMin_eq_sInf_gradings]
  rw [gradings_unlink]
  exact IsLeast.csInf_eq ⟨by simp, by
    intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    omega⟩

/-- Value. `s_max` of the diagram of the unlink with two components is `2`. -/
theorem sMax_unlink : sMax (loops 2) (loopsO 2) = 2 := by
  rw [sMax_eq_sSup_gradings]
  rw [gradings_unlink]
  exact IsGreatest.csSup_eq ⟨by simp, by
    intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    omega⟩

/-- Non-example. The relation `s_max = s_min + 2` of knots fails for the unlink with two
components. -/
theorem sMax_unlink_ne : sMax (loops 2) (loopsO 2) ≠ sMin (loops 2) (loopsO 2) + 2 := by
  rw [sMax_unlink, sMin_unlink]
  norm_num

/-! ### Rasmussen's invariant -/

section Invariant

variable {D : PD} (o : D.Orientation)

/-- Definition 3.4 of the source: for a planar diagram with one component, Rasmussen's invariant
is also `s_min + 1`. -/
theorem rasmussenS_eq_sMin_add_one (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    rasmussenS D o = sMin D o + 1 :=
  (rasmussen_of_isPlanar o hD h1).2.2.2.2.1

/-- For a planar diagram with one component, Rasmussen's invariant is even. -/
theorem even_rasmussenS (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) : Even (rasmussenS D o) :=
  (rasmussen_of_isPlanar o hD h1).2.2.2.2.2

/-- The value outside the domain. If Lee homology is zero, where `s_max` has its default value
`0`, Rasmussen's invariant is `-1`. -/
theorem rasmussenS_of_subsingleton [Subsingleton (LeeHomology D)] : rasmussenS D o = -1 := by
  unfold rasmussenS
  rw [(sMin_sMax_of_subsingleton D o).2]
  norm_num

/-- For a diagram with one component, Rasmussen's invariant does not depend on the
orientation. -/
theorem rasmussenS_eq_of_numComponents_eq_one (h1 : D.numComponentsB = 1)
    (o₁ o₂ : D.Orientation) : rasmussenS D o₁ = rasmussenS D o₂ := by
  unfold rasmussenS
  rw [(sMin_sMax_eq_of_numComponents_eq_one h1 o₁ o₂).2]

/-- The computation for positive diagrams. Let `D` be a planar diagram with one component whose
all-zero smoothing has `k` circles, coloured so that the two arcs at every crossing lie on
circles of different colours. Then Rasmussen's invariant is `n₊ - 2 n₋ - k + 1`; for a diagram
with `n` crossings, all positive, this is `n - k + 1`, twice the genus of the surface that
Seifert's algorithm builds from the diagram. -/
theorem rasmussenS_of_alternating_corner (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (κ : D.Circle (fun _ => false) → Bool)
    (hκ : ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2)))) :
    rasmussenS D o = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
        - D.numCircles (fun _ => false) + 1 := by
  unfold rasmussenS
  rw [(sMin_sMax_of_alternating_corner o hD h1 κ hκ).2]
  ring

/-- Positive diagrams. For an oriented planar diagram with one component, `n` crossings, all of
them positive, and `k` circles in its all-zero smoothing (its oriented resolution, so `k` is the
number of Seifert circles), Rasmussen's invariant is `n - k + 1`, twice the genus of the surface
that Seifert's algorithm builds from the diagram. -/
theorem rasmussenS_of_positive (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (hpos : ∀ c, D.sign o c = 1) :
    rasmussenS D o = (D.numCrossings : ℤ) - D.numCircles (fun _ => false) + 1 := by
  obtain ⟨κ, hκ⟩ := hD.exists_alternating_of_positive o hpos
  have hp : (Finset.univ.filter fun c => D.sign o c = 1).card = D.numCrossings := by
    rw [Finset.filter_true_of_mem fun c _ => hpos c, Finset.card_univ]
    exact Fintype.card_fin _
  have hn : (Finset.univ.filter fun c => D.sign o c = -1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    rw [hpos c] at hc
    exact absurd hc (by norm_num)
  rw [rasmussenS_of_alternating_corner o hD h1 κ hκ, hp, hn]
  norm_num

end Invariant

/-- Value. Rasmussen's invariant of the unknot is `0`. -/
theorem rasmussenS_unknot : rasmussenS (loops 1) (loopsO 1) = 0 := by
  unfold rasmussenS
  rw [sMax_unknot]
  norm_num

/-- Value. Rasmussen's invariant of the diagram of the unknot with one positive crossing
is `0`. -/
theorem rasmussenS_kinkPos : rasmussenS kinkPos kinkPosO = 0 := by
  unfold rasmussenS
  rw [sMax_kinkPos]
  norm_num

/-- Value. Rasmussen's invariant of the diagram of the unknot with one negative crossing
is `0`. -/
theorem rasmussenS_kinkNeg : rasmussenS kinkNeg kinkNegO = 0 := by
  unfold rasmussenS
  rw [sMax_kinkNeg]
  norm_num

/-- Value. Rasmussen's invariant of the right-handed trefoil is `2`, twice its genus. -/
theorem rasmussenS_trefoilRight : rasmussenS trefoilRight trefoilRightO = 2 := by
  unfold rasmussenS
  rw [sMax_trefoilRight]
  norm_num

/-- Value. Rasmussen's invariant of the knot `8_19`, the torus knot of type `(3, 4)`, is `6`,
twice its genus `(3 - 1) (4 - 1) / 2 = 3`. -/
theorem rasmussenS_knot819 : rasmussenS knot819 knot819O = 6 := by
  unfold rasmussenS
  rw [sMax_knot819]
  norm_num

/-- Non-example. For the unlink with two components `s_max - 1` is `1`: it is odd and it is not
`s_min + 1`. -/
theorem rasmussenS_unlink :
    rasmussenS (loops 2) (loopsO 2) = 1 ∧ ¬ Even (rasmussenS (loops 2) (loopsO 2)) ∧
      rasmussenS (loops 2) (loopsO 2) ≠ sMin (loops 2) (loopsO 2) + 1 := by
  have h : rasmussenS (loops 2) (loopsO 2) = 1 := by
    unfold rasmussenS
    rw [sMax_unlink]
    norm_num
  rw [h, sMin_unlink]
  exact ⟨rfl, by decide, by norm_num⟩

end RasmussenSanity

end KhovanovB
