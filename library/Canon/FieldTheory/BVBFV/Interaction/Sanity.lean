/-
Tests for interactions of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.Interaction
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.LocalCohomology.Duality
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.FurtherNotions.BVBFVTests.CotangentLie
import Canon.Lemmas.FurtherNotions.BVBFVTests.SplitGeneralLinear

/-!
# Tests for `BVBFV.Interaction`, the master equation and unimodularity

* the monomials of BF and split Chern–Simons theory and their coefficients;
* both theories of an abelian Lie algebra satisfy the master equation and are unimodular;
* a monomial without fields has a coefficient of top degree, the six orders of split Chern–Simons
  theory collect to the pairing with the bracket, and the bracket is graded symmetric;
* BF theory of any Lie algebra satisfies the master equation, and is unimodular if the traces of
  the adjoint representation vanish;
* in BF theory a short loop puts the trace of the adjoint representation, so a Lie algebra with
  such a trace non-zero is not unimodular;
* the factor of a short loop may be a form of positive degree, as for `dx A B` on the half-line;
* the fields beside a short loop anticommute, so that the loops of two monomials may cancel;
* a derivative passes a coefficient of odd degree with a sign, so that in an interaction with `dx`
  on the half-plane, and in one on the half-line, two contractions cancel;
* the coefficients of the two factors are multiplied in their order: `dx dy` from one contraction
  cancels `dy dx` from another;
* split Chern–Simons theory satisfies the master equation for dual bases of isotropic subspaces, and
  for the sum of a Lie algebra and its dual it is BF theory;
* Yang–Mills theory on a surface has its area form as a coefficient, while coefficients of degree
  zero are constants.
-/

namespace BVBFV

noncomputable section

open scoped Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)

/-- The monomials of BF theory are `B_a A^j A^k` with half the structure constant. -/
theorem bf_monomial (a j k : ι) :
    List.ofFn ((Interaction.bf n M b).field (a, j, k)) = [Sum.inr a, Sum.inl j, Sum.inl k] ∧
      (Interaction.bf n M b).coeff (a, j, k) = constantForm (2⁻¹ * b.repr ⁅b j, b k⁆ a) := by
  refine ⟨?_, rfl⟩
  simp [Interaction.bf, List.ofFn_succ]

/-- The monomials of split Chern–Simons theory are a sixth of `(e_x, [e_y, e_z])`. -/
theorem splitChernSimons_monomial {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (x y z : ι ⊕ ι) :
    List.ofFn ((Interaction.splitChernSimons M B e).field (x, y, z)) = [x, y, z] ∧
      (Interaction.splitChernSimons M B e).coeff (x, y, z) =
        constantForm (6⁻¹ * B (e x) ⁅e y, e z⁆) := by
  refine ⟨?_, rfl⟩
  simp [Interaction.splitChernSimons, List.ofFn_succ]

/-- The value of a constant of degree zero. -/
theorem wedgeValue_singleton_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (v : Fin 0 → V) :
    wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c⟩ : HomForm V)]
      v = c := by
  rw [wedgeValue, dif_pos (show degreeSum [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c⟩ : HomForm V)] = 0 from rfl)]
  exact (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans (by
    show _ • ∑ σ : Equiv.Perm (Fin 0), _ = c
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} from by decide, Finset.sum_singleton]
    simp [degreeSum, wedgeList]
    show (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 0)) : ℤˣ) : ℤ) : ℝ) * (c * 1) = c
    simp)

/-- The value of the coefficient of a constant monomial. -/
theorem wedgeValue_constantForm (c : ℝ) (x : M) (v : Fin 0 → EuclideanSpace ℝ (Fin (n+1))) :
    wedgeValue [(⟨0, constantForm (n := n) (M := M) c x⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] v = c :=
  wedgeValue_singleton_const c v

variable [DecidableEq ι]

/-- A list with a vanishing coefficient among its forms has product zero in degree zero. -/
theorem wedgeValue_constantForm_zero {q : ℕ} (x : M)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [(⟨0, constantForm (n := n) (M := M) 0 x⟩ :
      HomForm (EuclideanSpace ℝ (Fin (n + 1))))] v = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact wedgeValue_constantForm 0 x v
  · exact dif_neg (fun h => by simp [degreeSum] at h; omega)

/-- Two vanishing coefficients have product zero. -/
theorem wedgeValue_two_constantForm_zero {q : ℕ} (x : M)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [(⟨0, constantForm (n := n) (M := M) 0 x⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)))), ⟨0, constantForm (n := n) (M := M) 0 x⟩] v
      = 0 := by
  unfold wedgeValue
  split
  · exact (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans
      (by simp [Manifold.WedgeAlgebra.altSum, constantForm])
  · rfl

/-- BF theory of an abelian Lie algebra satisfies the master equation and is unimodular. -/
theorem bf_abelian (h : ∀ u v : 𝔤, ⁅u, v⁆ = 0) :
    (Interaction.bf n M b).SatisfiesCME ∧ (Interaction.bf n M b).IsUnimodular := by
  have hc : ∀ (t : (Interaction.bf n M b).Monomial) (x : M), (Interaction.bf n M b).coeffAt t x =
      ⟨0, constantForm (n := n) (M := M) 0 x⟩ := by
    intro t x
    simp [Interaction.coeffAt, Interaction.bf, h]
  refine ⟨fun w x q v => ?_, fun w x q v => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero
      fun t _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun σ _ => ?_
    split_ifs
    · rw [hc, hc, wedgeValue_two_constantForm_zero, mul_zero]
    · rfl
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs
    · rw [hc, wedgeValue_constantForm_zero, mul_zero]
    · rfl

/-- BF theory of every Lie algebra satisfies the master equation, by the Jacobi identity. -/
theorem bf_satisfiesCME : (Interaction.bf n M b).SatisfiesCME :=
  satisfiesCME_bf b

/-- BF theory of a unimodular Lie algebra is unimodular. -/
theorem bf_isUnimodular (h : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    (Interaction.bf n M b).IsUnimodular :=
  isUnimodular_bf b h

/-- In BF theory the short loop puts the trace `tr ad e_m` of the Lie algebra, up to a sign. -/
theorem loopCoefficient_bf (m : ι) (x : M) (v : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) :
    (Interaction.bf n M b).loopCoefficient [Sum.inl m] x v =
      (-1) ^ n * ∑ i : ι, b.repr ⁅b m, b i⁆ i := by
  show ∑ i : ι, ∑ t : ι × ι × ι, ∑ p : Fin 3, ∑ q : Fin 3, ∑ σ : {r : Fin 3 // r ≠ p ∧ r ≠ q} → Fin 1,
    (if (![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2] p : ι ⊕ ι) = Sum.inl i ∧ (![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2] q : ι ⊕ ι) = Sum.inr i ∧ Function.Bijective σ ∧
          (∀ r, [Sum.inl m].get (σ r) = (![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2] r.1 : ι ⊕ ι)) then
        ((sortingSign (α := WithBot (WithBot (WithBot (Fin 1))))
            ((((Interaction.bf n M b).coeffDegree t : ℤ), WithBot.some (WithBot.some ⊥)) ::
              (List.finRange 3).map fun r : Fin 3 => (fieldDegree n (![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2] r : ι ⊕ ι),
                if h : r ≠ p ∧ r ≠ q then WithBot.some (WithBot.some (WithBot.some (σ ⟨r, h⟩)))
                else if r = p then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) *
          wedgeValue [(Interaction.bf n M b).coeffAt t x] v
      else 0) = _
  have h1 : Fintype.card { r : Fin 3 // ¬r = 1 ∧ ¬r = 0 } = 1 := by decide
  have h2 : Fintype.card { r : Fin 3 // ¬r = 2 ∧ ¬r = 0 } = 1 := by decide
  simp [Fin.sum_univ_three, h1, h2, Fin.forall_fin_succ, Interaction.termList, List.finRange, Interaction.coeffAt, Interaction.bf, fieldDegree, sortingSign, sortingParity]
  simp only [wedgeValue_constantForm]
  have hsgn : ((-1 : ℝ)) ^ ((n : ℤ) - 1).natAbs = -(-1) ^ n := by
    cases n with
    | zero => norm_num
    | succ k => simp [pow_succ]
  simp [hsgn, Fintype.sum_prod_type, Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsk : b.repr ⁅b i, b m⁆ i = - b.repr ⁅b m, b i⁆ i := by
    have e : ⁅b i, b m⁆ = -⁅b m, b i⁆ := (lie_skew _ _).symm
    calc b.repr ⁅b i, b m⁆ i = b.repr (-⁅b m, b i⁆) i := by rw [e]
      _ = - b.repr ⁅b m, b i⁆ i := by rw [map_neg]; rfl
  rw [hsk]; ring
/-- A Lie algebra whose adjoint representation has a non-zero trace gives a BF theory that is not
unimodular. -/
theorem not_isUnimodular_bf [Nonempty M] (m : ι) (hm : ∑ i : ι, b.repr ⁅b m, b i⁆ i ≠ 0) :
    ¬ (Interaction.bf n M b).IsUnimodular := fun h => by
  obtain ⟨x⟩ := ‹Nonempty M›
  have := h [Sum.inl m] x 0 Fin.elim0
  rw [loopCoefficient_bf] at this
  exact hm ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num)))

/-- The interaction on a one-dimensional manifold with the constant monomials of the list `L`,
each of degree one. -/
abbrev lineInteraction {ι : Type} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] (L : List (List (ι ⊕ ι)))
    (hL : ∀ t : Fin L.length, ∑ p, fieldDegree 0 ((L.get t).get p) = 1) : Interaction 0 M ι where
  Monomial := Fin L.length
  arity t := (L.get t).length
  field t := (L.get t).get
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq t := by simpa using hL t
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

/-- The monomials `A⁰, A¹, A²A³B₀, A³A²B₁`. -/
def cancellingWords : List (List (Fin 4 ⊕ Fin 4)) :=
  [[Sum.inl 0], [Sum.inl 1], [Sum.inl 2, Sum.inl 3, Sum.inr 0],
    [Sum.inl 3, Sum.inl 2, Sum.inr 1]]

/-- The monomials `A⁰, A¹A²B₀`. -/
def failingWords : List (List (Fin 3 ⊕ Fin 3)) :=
  [[Sum.inl 0], [Sum.inl 1, Sum.inl 2, Sum.inr 0]]

theorem cancellingWords_degree (t : Fin cancellingWords.length) :
    ∑ p, fieldDegree 0 ((cancellingWords.get t).get p) = 1 := by
  revert t; decide

theorem failingWords_degree (t : Fin failingWords.length) :
    ∑ p, fieldDegree 0 ((failingWords.get t).get p) = 1 := by
  revert t; decide


set_option maxHeartbeats 2000000 in
-- the kernel computes the finite sum over all words of two letters
/-- In `A⁰ + A¹ + A²A³B₀ + A³A²B₁` the two contractions cancel, as the `A` anticommute, so the
master equation holds. -/
theorem cancelling_satisfiesCME :
    (lineInteraction (EuclideanHalfSpace (0 + 1)) cancellingWords cancellingWords_degree).SatisfiesCME := by
  intro w x q v
  have hh : ∀ (c : Prop) [Decidable c] (z : ℤ) (W : ℝ),
      (if c then (z : ℝ) * W else 0) = ((if c then z else 0 : ℤ) : ℝ) * W := by
    intro c _ z W; split_ifs <;> simp
  unfold Interaction.bracketCoefficient
  dsimp only [lineInteraction, Interaction.coeffAt, Interaction.termList]
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum]
  refine mul_eq_zero.2 (Or.inl (Int.cast_eq_zero.2 ?_))
  by_cases hw : w.length = 2
  · obtain ⟨p, r, rfl⟩ := List.length_eq_two.1 hw
    clear hw
    revert p r
    decide +kernel
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero
      fun t _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hw ?_
    have hcard := Fintype.card_of_bijective hσ.2.2.1
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_unique] at hcard
    have key : ∀ (i : Fin 4) (s t : Fin cancellingWords.length) (a : Fin (cancellingWords.get s).length)
        (c : Fin (cancellingWords.get t).length), (cancellingWords.get s).get a = Sum.inl i →
        (cancellingWords.get t).get c = Sum.inr i →
        ((cancellingWords.get s).length - 1) + ((cancellingWords.get t).length - 1) = 2 := by
      decide +kernel
    rw [← hcard]
    exact key i s t a c hσ.1 hσ.2.1

/-- In `A⁰ + A¹A²B₀` the contraction leaves `A¹A²`. -/
theorem failing_bracketCoefficient_ne_zero (x : EuclideanHalfSpace (0 + 1)) :
    (lineInteraction (EuclideanHalfSpace (0 + 1)) failingWords
      failingWords_degree).bracketCoefficient [Sum.inl 1, Sum.inl 2] x
        (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) ≠ 0 := by
  intro hv
  have hh : ∀ (c : Prop) [Decidable c] (z : ℤ) (W : ℝ),
      (if c then (z : ℝ) * W else 0) = ((if c then z else 0 : ℤ) : ℝ) * W := by
    intro c _ z W; split_ifs <;> simp
  unfold Interaction.bracketCoefficient at hv
  dsimp only [lineInteraction, Interaction.coeffAt, Interaction.termList] at hv
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum] at hv
  refine (mul_ne_zero (Int.cast_ne_zero.2 ?_) ?_) hv
  · decide +kernel
  · intro hW
    rw [wedgeValue, dif_pos (by rfl)] at hW
    erw [Manifold.WedgeAlgebra.wedgeAt_apply] at hW
    revert hW
    simp [Manifold.WedgeAlgebra.altSum, constantForm, degreeSum, wedgeList]
    erw [Fintype.sum_unique]
    erw [Manifold.WedgeAlgebra.wedgeAt_apply]
    simp [Manifold.WedgeAlgebra.altSum]
/-- In `A⁰ + A¹A²B₀` the master equation fails. -/
theorem failing_not_satisfiesCME :
    ¬ (lineInteraction (EuclideanHalfSpace (0 + 1)) failingWords failingWords_degree).SatisfiesCME :=
  fun h => failing_bracketCoefficient_ne_zero ⟨0, le_refl _⟩ (h _ _ 0 _)

/-- The monomial `A⁰A¹B₀`. -/
def loopWords : List (List (Fin 2 ⊕ Fin 2)) :=
  [[Sum.inl 0, Sum.inl 1, Sum.inr 0]]

theorem loopWords_degree (t : Fin loopWords.length) :
    ∑ p, fieldDegree 0 ((loopWords.get t).get p) = 1 := by
  revert t; decide

/-- A short loop on `A⁰A¹B₀` leaves `A¹`. -/
theorem loop_loopCoefficient_ne_zero (x : EuclideanHalfSpace (0 + 1)) :
    (lineInteraction (EuclideanHalfSpace (0 + 1)) loopWords
      loopWords_degree).loopCoefficient [Sum.inl 1] x
        (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) ≠ 0 := by
  intro hv
  have hh : ∀ (c : Prop) [Decidable c] (z : ℤ) (W : ℝ),
      (if c then (z : ℝ) * W else 0) = ((if c then z else 0 : ℤ) : ℝ) * W := by
    intro c _ z W; split_ifs <;> simp
  unfold Interaction.loopCoefficient at hv
  dsimp only [lineInteraction, Interaction.coeffAt, Interaction.termList] at hv
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum] at hv
  refine (mul_ne_zero (Int.cast_ne_zero.2 ?_) ?_) hv
  · decide +kernel
  · rw [wedgeValue_constantForm]; norm_num

/-- The form `dx` on the half-line. -/
def halfLineForm : (x : EuclideanHalfSpace (0 + 1)) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 0)

/-- The interaction `dx A B` on the half-line. -/
abbrev formLoop : Interaction 0 (EuclideanHalfSpace (0 + 1)) Unit where
  Monomial := Unit
  arity _ := 2
  field _ := ![Sum.inl (), Sum.inr ()]
  coeffDegree _ := 1
  coeff _ := halfLineForm
  degree_eq _ := by simp [Fin.sum_univ_two, fieldDegree]
  isSmooth _ := (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (0 + 1)) _).2 contDiffOn_const
  closed _ := Manifold.eq_zero_of_finrank_lt (by simp) _

/-- A short loop on `dx A B` leaves the form `dx`. -/
theorem loopCoefficient_formLoop (x : EuclideanHalfSpace (0 + 1))
    (v : Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))) :
    formLoop.loopCoefficient [] x v = v 0 0 := by
  have hW : wedgeValue [formLoop.coeffAt () x] v = v 0 0 := by
    rw [wedgeValue, dif_pos (show degreeSum [formLoop.coeffAt () x] = 1 from rfl)]
    refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
    show _ • ∑ σ : Equiv.Perm (Fin 1), _ = _
    rw [Fintype.sum_unique]
    simp only [degreeSum, wedgeList]
    show ((Nat.factorial 1 : ℝ) * Nat.factorial 0)⁻¹ *
      (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : ℤˣ) : ℤ) * (v 0 0 * 1)) = v 0 0
    simp
  rw [Interaction.loopCoefficient, Fintype.sum_unique, Fintype.sum_unique,
    Finset.sum_eq_single_of_mem (0 : Fin 2) (Finset.mem_univ _) fun a _ ha =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ => if_neg fun h => ?_,
    Finset.sum_eq_single_of_mem (1 : Fin 2) (Finset.mem_univ _) fun b _ hb =>
      Finset.sum_eq_zero fun σ _ => if_neg fun h => ?_]
  · have : IsEmpty {p : Fin 2 // p ≠ 0 ∧ p ≠ 1} := ⟨fun p => by
      obtain ⟨p, hp⟩ := p
      fin_cases p <;> simp at hp⟩
    have hs : ∀ σ : {p : Fin 2 // p ≠ 0 ∧ p ≠ 1} → Fin 0, Function.Bijective σ := fun σ =>
      ⟨fun p => isEmptyElim p, fun q => q.elim0⟩
    rw [Fintype.sum_unique, if_pos ⟨rfl, rfl, hs _, fun p => isEmptyElim p⟩, hW]
    refine (congrArg (fun s : ℤˣ => ((s : ℤ) : ℝ) * v 0 0) (a₂ := 1) ?_).trans (by simp)
    rfl
  · obtain rfl : b = 0 := by omega
    exact Sum.inl_ne_inr h.2.1
  · obtain rfl : a = 1 := by omega
    exact Sum.inr_ne_inl h.1

/-- **A loop factor of positive degree**: on `dx A B` it has no part of degree zero, but the
interaction is not unimodular. -/
theorem not_isUnimodular_formLoop : ¬ formLoop.IsUnimodular := fun h => by
  have h1 := h [] ⟨0, le_rfl⟩ 1 fun _ => EuclideanSpace.single 0 1
  rw [loopCoefficient_formLoop] at h1
  simp at h1

/-- The fields of `dx (A⁰B₀A²B₃ + A¹B₁B₃A²)`. -/
def twoLoopWords : List (List (Fin 4 ⊕ Fin 4)) :=
  [[Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 3], [Sum.inl 1, Sum.inr 1, Sum.inr 3, Sum.inl 2]]

/-- The interaction `dx (A⁰B₀A²B₃ + A¹B₁B₃A²)` on the half-line. -/
abbrev twoLoops : Interaction 0 (EuclideanHalfSpace (0 + 1)) (Fin 4) where
  Monomial := Fin twoLoopWords.length
  arity t := (twoLoopWords.get t).length
  field t := (twoLoopWords.get t).get
  coeffDegree _ := 1
  coeff _ := halfLineForm
  degree_eq := by decide
  isSmooth _ := (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (0 + 1)) _).2 contDiffOn_const
  closed _ := Manifold.eq_zero_of_finrank_lt (by simp) _

/-- Each of the two short loops leaves `A²` and `B₃`. -/
theorem twoLoopWords_rest (i : Fin 4) (t : Fin twoLoopWords.length)
    (a b : Fin (twoLoopWords.get t).length) : (twoLoopWords.get t).get a = Sum.inl i →
      (twoLoopWords.get t).get b = Sum.inr i → Fintype.card {p // p ≠ a ∧ p ≠ b} = 2 ∧
        ∃ y z : {p // p ≠ a ∧ p ≠ b}, y ≠ z ∧ (twoLoopWords.get t).get y.1 = Sum.inl 2 ∧
          (twoLoopWords.get t).get z.1 = Sum.inr 3 := by
  revert i t a b
  decide +kernel

/-- **The fields beside a short loop anticommute:** in `dx (A⁰B₀A²B₃ + A¹B₁B₃A²)` the two loops
leave `A²B₃` and `B₃A²`, which cancel, so that the interaction is unimodular. -/
theorem twoLoops_isUnimodular : twoLoops.IsUnimodular := by
  intro w x q v
  have hh : ∀ (c : Prop) [Decidable c] (z : ℤ) (W : ℝ),
      (if c then (z : ℝ) * W else 0) = ((if c then z else 0 : ℤ) : ℝ) * W := by
    intro c _ z W; split_ifs <;> simp
  unfold Interaction.loopCoefficient
  dsimp only [twoLoops, Interaction.coeffAt]
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum]
  refine mul_eq_zero.2 (Or.inl (Int.cast_eq_zero.2 ?_))
  by_cases hw : w = [Sum.inl 2, Sum.inr 3] ∨ w = [Sum.inr 3, Sum.inl 2]
  · obtain rfl | rfl := hw <;> decide +kernel
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun σ _ =>
      if_neg fun ⟨ha, hc, hσ, hs⟩ => hw ?_
    obtain ⟨hcard, y, z, hyz, hy, hz⟩ := twoLoopWords_rest i t a c ha hc
    obtain ⟨p, r, rfl⟩ := List.length_eq_two.1
      ((Fintype.card_fin _).symm.trans ((Fintype.card_of_bijective hσ).symm.trans hcard))
    have key : ∀ y z : Fin 2, y ≠ z → [p, r].get y = Sum.inl 2 → [p, r].get z = Sum.inr 3 →
        [p, r] = [Sum.inl 2, Sum.inr 3] ∨ [p, r] = [Sum.inr 3, Sum.inl 2] := by
      simp +contextual [Fin.forall_fin_two]
    exact key _ _ (hσ.1.ne hyz) ((hs y).trans hy) ((hs z).trans hz)

section Collected

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

omit [Fintype ι] in
/-- A monomial without fields has a coefficient of top degree. -/
theorem coeffDegree_of_arity_zero (V : Interaction n M ι) (t : V.Monomial) (h : V.arity t = 0) :
    V.coeffDegree t = n + 1 := by
  have he : IsEmpty (Fin (V.arity t)) := by rw [h]; infer_instance
  have := V.degree_eq t
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
  exact_mod_cast this

/-- With an invariant symmetric pairing the six orders of three components together give
`(e_x, [e_y, e_z])`. -/
theorem splitChernSimons_collected {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hsymm : ∀ u v, B u v = B v u)
    (hinv : ∀ u v w, B ⁅u, v⁆ w = B u ⁅v, w⁆) (x y z : ι ⊕ ι) (p : M)
    (v : Fin 0 → TangentSpace (𝓡∂ (2 + 1)) p) :
    (Interaction.splitChernSimons M B e).coeff (x, y, z) p v +
        (Interaction.splitChernSimons M B e).coeff (y, z, x) p v +
        (Interaction.splitChernSimons M B e).coeff (z, x, y) p v -
        (Interaction.splitChernSimons M B e).coeff (y, x, z) p v -
        (Interaction.splitChernSimons M B e).coeff (x, z, y) p v -
        (Interaction.splitChernSimons M B e).coeff (z, y, x) p v = B (e x) ⁅e y, e z⁆ := by
  have h1 : ∀ a b c : 𝔤, B b ⁅c, a⁆ = B a ⁅b, c⁆ := fun a b c => by rw [← hinv, hsymm]
  have h2 : ∀ a b c : 𝔤, B a ⁅c, b⁆ = -B a ⁅b, c⁆ := fun a b c => by
    rw [← lie_skew c b, map_neg]
  show 6⁻¹ * B (e x) ⁅e y, e z⁆ + 6⁻¹ * B (e y) ⁅e z, e x⁆ + 6⁻¹ * B (e z) ⁅e x, e y⁆ -
    6⁻¹ * B (e y) ⁅e x, e z⁆ - 6⁻¹ * B (e x) ⁅e z, e y⁆ - 6⁻¹ * B (e z) ⁅e y, e x⁆ = _
  rw [h1 (e y) (e z) (e x), h1 (e x) (e y) (e z), h2 (e y) (e z) (e x), h2 (e x) (e y) (e z),
    h2 (e z) (e x) (e y), h1 (e y) (e z) (e x), h1 (e x) (e y) (e z)]
  ring

/-- The monomials `A⁰A¹B₁, A²A³B₀`. -/
def mixedWords : List (List (Fin 4 ⊕ Fin 4)) :=
  [[Sum.inl 0, Sum.inl 1, Sum.inr 1], [Sum.inl 2, Sum.inl 3, Sum.inr 0]]

theorem mixedWords_degree (t : Fin mixedWords.length) :
    ∑ p, fieldDegree 0 ((mixedWords.get t).get p) = 1 := by
  revert t; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- the kernel computes the finite sums over two words of four letters
/-- In the bracket of `A⁰A¹B₁ + A²A³B₀` moving `A²` past `A¹B₁` costs no sign. -/
theorem bracketCoefficient_mixed (x : EuclideanHalfSpace (0 + 1))
    (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    (lineInteraction (EuclideanHalfSpace (0 + 1)) mixedWords mixedWords_degree).bracketCoefficient
        [Sum.inl 2, Sum.inl 1, Sum.inr 1, Sum.inl 3] x v =
      (lineInteraction (EuclideanHalfSpace (0 + 1)) mixedWords mixedWords_degree).bracketCoefficient
        [Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inl 3] x v := by
  have hh : ∀ (c : Prop) [Decidable c] (z : ℤ) (W : ℝ),
      (if c then (z : ℝ) * W else 0) = ((if c then z else 0 : ℤ) : ℝ) * W := by
    intro c _ z W; split_ifs <;> simp
  unfold Interaction.bracketCoefficient
  dsimp only [lineInteraction, Interaction.coeffAt, Interaction.termList]
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum]
  refine congrArg (fun z : ℤ => (z : ℝ) * _) ?_
  decide +kernel

end Collected

section FormSigns

open scoped ContDiff

/-- The form `dx` on the half-plane. -/
def halfPlaneForm : (x : EuclideanHalfSpace (1 + 1)) →
    TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  show EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 0)

/-- It is closed. -/
theorem extDeriv_halfPlaneForm : Manifold.extDeriv (𝓡∂ (1 + 1)) halfPlaneForm = 0 := by
  funext x
  refine (Manifold.extDeriv_modelSpace (𝓡∂ (1 + 1)) halfPlaneForm x).trans ?_
  simp [extDerivWithin, halfPlaneForm]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ _)

/-- The fields of `A⁰A¹ + A²A¹B₃ + dx A²B₀ + dx A³`, the monomials with `dx` last. -/
def planeWords : Fin 2 ⊕ Fin 2 → List (Fin 4 ⊕ Fin 4) :=
  Sum.elim ![[Sum.inl 0, Sum.inl 1], [Sum.inl 2, Sum.inl 1, Sum.inr 3]]
    ![[Sum.inl 2, Sum.inr 0], [Sum.inl 3]]

/-- The interaction `A⁰A¹ + A²A¹B₃ + dx A²B₀ + dx A³` on the half-plane. -/
abbrev planeInteraction : Interaction 1 (EuclideanHalfSpace (1 + 1)) (Fin 4) where
  Monomial := Fin 2 ⊕ Fin 2
  arity t := (planeWords t).length
  field t := (planeWords t).get
  coeffDegree := Sum.elim (fun _ => 0) fun _ => 1
  coeff := Sum.rec (fun _ => constantForm 1) fun _ => halfPlaneForm
  degree_eq := by decide
  isSmooth := by
    rintro _ (t | t)
    · exact isSmoothForm_constantForm _
    · exact (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (1 + 1)) _).2 contDiffOn_const
  closed := by
    rintro _ (t | t)
    · exact extDeriv_constantForm _
    · exact extDeriv_halfPlaneForm

/-- There are two contractions, and each leaves `A¹` and `A²`. -/
theorem planeWords_pairs (s t : Fin 2 ⊕ Fin 2) (a : Fin (planeWords s).length)
    (c : Fin (planeWords t).length) (i : Fin 4) : (planeWords s).get a = Sum.inl i →
      (planeWords t).get c = Sum.inr i →
        (s = Sum.inl 0 ∧ t = Sum.inr 0 ∨ s = Sum.inr 1 ∧ t = Sum.inl 1) ∧
        Fintype.card ({p // p ≠ a} ⊕ {p // p ≠ c}) = 2 ∧
        ∃ y z : {p // p ≠ a} ⊕ {p // p ≠ c}, y ≠ z ∧
          Sum.elim (fun p => (planeWords s).get p.1) (fun p => (planeWords t).get p.1) y =
            Sum.inl 1 ∧
          Sum.elim (fun p => (planeWords s).get p.1) (fun p => (planeWords t).get p.1) z =
            Sum.inl 2 := by
  revert s t a c i
  set_option synthInstance.maxHeartbeats 400000 in
  set_option synthInstance.maxSize 1000 in
  decide +kernel

/-- In `A⁰A¹ + A²A¹B₃ + dx A²B₀ + dx A³` the derivative by `A³` passes `dx` with a sign, so that the
two contractions cancel and the master equation holds. -/
theorem planeInteraction_satisfiesCME : planeInteraction.SatisfiesCME := by
  intro w x q v
  have hh (s t : Fin 2 ⊕ Fin 2) (a : Fin (planeWords s).length) (b : Fin (planeWords t).length)
      (i : Fin 4) (p : Prop) [Decidable p] (z : ℤ) :
      (if (planeWords s).get a = Sum.inl i ∧ (planeWords t).get b = Sum.inr i ∧ p then
        (z : ℝ) * wedgeValue [planeInteraction.coeffAt s x, planeInteraction.coeffAt t x] v
        else 0) =
      ((if (planeWords s).get a = Sum.inl i ∧ (planeWords t).get b = Sum.inr i ∧ p then
        z else 0 : ℤ) : ℝ) * wedgeValue [planeInteraction.coeffAt (Sum.inr 0) x,
          planeInteraction.coeffAt (Sum.inl 0) x] v := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (planeWords_pairs s t a b i h.1 h.2.1).1
      · rw [wedgeValue_swap, show (planeInteraction.coeffAt (Sum.inl 0) x).1 *
          (planeInteraction.coeffAt (Sum.inr 0) x).1 = 0 from rfl, pow_zero, one_mul]
      · rfl
    · simp
  unfold Interaction.bracketCoefficient
  dsimp only [Interaction.termList]
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum]
  refine mul_eq_zero.2 (Or.inl (Int.cast_eq_zero.2 ?_))
  by_cases hw : w = [Sum.inl 1, Sum.inl 2] ∨ w = [Sum.inl 2, Sum.inl 1]
  · obtain rfl | rfl := hw <;> decide +kernel
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero
      fun t _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun σ _ => if_neg fun ⟨ha, hc, hσ, hs, ht⟩ => hw ?_
    obtain ⟨-, hcard, y, z, hyz, hy, hz⟩ := planeWords_pairs s t a c i ha hc
    obtain ⟨p, r, rfl⟩ := List.length_eq_two.1
      ((Fintype.card_fin _).symm.trans ((Fintype.card_of_bijective hσ).symm.trans hcard))
    have hw (y) : [p, r].get (σ y) =
        Sum.elim (fun p => (planeWords s).get p.1) (fun p => (planeWords t).get p.1) y := by
      rcases y with y | y
      exacts [hs y, ht y]
    have key : ∀ y z : Fin 2, y ≠ z → [p, r].get y = Sum.inl 1 → [p, r].get z = Sum.inl 2 →
        [p, r] = [Sum.inl 1, Sum.inl 2] ∨ [p, r] = [Sum.inl 2, Sum.inl 1] := by
      simp +contextual [Fin.forall_fin_two]
    exact key _ _ (hσ.1.ne hyz) ((hw y).trans hy) ((hw z).trans hz)

/-- The fields of `A⁰A¹B₂ + A¹A³B₄ + dx A³B₀ + dx B₂A⁴`, the monomials with `dx` last. -/
def lineWords : Fin 2 ⊕ Fin 2 → List (Fin 5 ⊕ Fin 5) :=
  Sum.elim ![[Sum.inl 0, Sum.inl 1, Sum.inr 2], [Sum.inl 1, Sum.inl 3, Sum.inr 4]]
    ![[Sum.inl 3, Sum.inr 0], [Sum.inr 2, Sum.inl 4]]

/-- The interaction `A⁰A¹B₂ + A¹A³B₄ + dx A³B₀ + dx B₂A⁴` on the half-line. -/
abbrev lineForms : Interaction 0 (EuclideanHalfSpace (0 + 1)) (Fin 5) where
  Monomial := Fin 2 ⊕ Fin 2
  arity t := (lineWords t).length
  field t := (lineWords t).get
  coeffDegree := Sum.elim (fun _ => 0) fun _ => 1
  coeff := Sum.rec (fun _ => constantForm 1) fun _ => halfLineForm
  degree_eq := by decide
  isSmooth := by
    rintro _ (t | t)
    · exact isSmoothForm_constantForm _
    · exact (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (0 + 1)) _).2 contDiffOn_const
  closed := by
    rintro _ (t | t)
    · exact extDeriv_constantForm _
    · exact Manifold.eq_zero_of_finrank_lt (by simp) _

/-- There are two contractions, and each leaves `A¹`, `A³` and `B₂`. -/
theorem lineWords_pairs (s t : Fin 2 ⊕ Fin 2) (a : Fin (lineWords s).length)
    (c : Fin (lineWords t).length) (i : Fin 5) : (lineWords s).get a = Sum.inl i →
      (lineWords t).get c = Sum.inr i →
        (s = Sum.inl 0 ∧ t = Sum.inr 0 ∨ s = Sum.inr 1 ∧ t = Sum.inl 1) ∧
        Fintype.card ({p // p ≠ a} ⊕ {p // p ≠ c}) = 3 ∧
        ∀ f ∈ [Sum.inl 1, Sum.inl 3, Sum.inr 2], ∃ y : {p // p ≠ a} ⊕ {p // p ≠ c},
          Sum.elim (fun p => (lineWords s).get p.1) (fun p => (lineWords t).get p.1) y = f := by
  revert s t a c i
  set_option synthInstance.maxHeartbeats 400000 in
  set_option synthInstance.maxSize 1000 in
  decide +kernel

/-- In `A⁰A¹B₂ + A¹A³B₄ + dx A³B₀ + dx B₂A⁴` the derivative by `B₀` passes `dx` with a sign, so that
the two contractions cancel and the master equation holds. -/
theorem lineForms_satisfiesCME : lineForms.SatisfiesCME := by
  intro w x q v
  have hh (s t : Fin 2 ⊕ Fin 2) (a : Fin (lineWords s).length) (b : Fin (lineWords t).length)
      (i : Fin 5) (p : Prop) [Decidable p] (z : ℤ) :
      (if (lineWords s).get a = Sum.inl i ∧ (lineWords t).get b = Sum.inr i ∧ p then
        (z : ℝ) * wedgeValue [lineForms.coeffAt s x, lineForms.coeffAt t x] v
        else 0) =
      ((if (lineWords s).get a = Sum.inl i ∧ (lineWords t).get b = Sum.inr i then
        if p then z else 0 else 0 : ℤ) : ℝ) * wedgeValue [lineForms.coeffAt (Sum.inr 0) x,
          lineForms.coeffAt (Sum.inl 0) x] v := by
    split_ifs with h h' hp hp
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (lineWords_pairs s t a b i h.1 h.2.1).1
      · rw [wedgeValue_swap, show (lineForms.coeffAt (Sum.inl 0) x).1 *
          (lineForms.coeffAt (Sum.inr 0) x).1 = 0 from rfl, pow_zero, one_mul]
      · rfl
    all_goals first | tauto | simp
  unfold Interaction.bracketCoefficient
  dsimp only [Interaction.termList]
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine mul_eq_zero.2 (Or.inl (Int.cast_eq_zero.2 ?_))
  by_cases hw : w ∈ [Sum.inl 1, Sum.inl 3, Sum.inr 2].permutations'
  · revert w
    decide +kernel
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero
      fun t _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      ite_eq_right_iff.2 fun ⟨ha, hc⟩ => Finset.sum_eq_zero fun σ _ =>
      if_neg fun ⟨hσ, hs, ht⟩ => hw ?_
    obtain ⟨-, hcard, hf⟩ := lineWords_pairs s t a c i ha hc
    refine List.mem_permutations'.2 (List.Subperm.perm_of_length_le (List.subperm_of_subset
      (by decide) fun f h => ?_) (((Fintype.card_fin _).symm.trans
        (Fintype.card_of_bijective hσ).symm).trans hcard).le).symm
    obtain ⟨y | y, rfl⟩ := hf f h
    exacts [(hs y).subst (motive := (· ∈ w)) (List.get_mem _ _),
      (ht y).subst (motive := (· ∈ w)) (List.get_mem _ _)]

/-- The fields of `A⁰ + dx A¹B₀`, the monomial with `dx` last. -/
def halfLineWords : Unit ⊕ Unit → List (Fin 2 ⊕ Fin 2) :=
  Sum.elim (fun _ => [Sum.inl 0]) fun _ => [Sum.inl 1, Sum.inr 0]

/-- The interaction `A⁰ + dx A¹B₀` on the half-line. -/
abbrev formContraction : Interaction 0 (EuclideanHalfSpace (0 + 1)) (Fin 2) where
  Monomial := Unit ⊕ Unit
  arity t := (halfLineWords t).length
  field t := (halfLineWords t).get
  coeffDegree := Sum.elim (fun _ => 0) fun _ => 1
  coeff := Sum.rec (fun _ => constantForm 1) fun _ => halfLineForm
  degree_eq := by decide
  isSmooth := by
    rintro _ (t | t)
    · exact isSmoothForm_constantForm _
    · exact (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (0 + 1)) _).2 contDiffOn_const
  closed := by
    rintro _ (t | t)
    · exact extDeriv_constantForm _
    · exact Manifold.eq_zero_of_finrank_lt (by simp) _

/-- **A failure of positive degree:** in `A⁰ + dx A¹B₀` the contraction leaves `dx A¹`, which has no
part of degree zero, so that the master equation fails. -/
theorem not_satisfiesCME_formContraction : ¬ formContraction.SatisfiesCME := fun h => by
  have hx := h [Sum.inl 1] ⟨0, le_rfl⟩ 1 fun _ => EuclideanSpace.single 0 1
  have hpair : ∀ (s t : Unit ⊕ Unit) (a : Fin (halfLineWords s).length)
      (b : Fin (halfLineWords t).length) (i : Fin 2), (halfLineWords s).get a = Sum.inl i →
        (halfLineWords t).get b = Sum.inr i → s = Sum.inl () ∧ t = Sum.inr () := by
    decide
  have hh (s t : Unit ⊕ Unit) (a : Fin (halfLineWords s).length)
      (b : Fin (halfLineWords t).length) (i : Fin 2) (p : Prop) [Decidable p] (z : ℤ) :
      (if (halfLineWords s).get a = Sum.inl i ∧ (halfLineWords t).get b = Sum.inr i ∧ p then
        (z : ℝ) * wedgeValue [formContraction.coeffAt s ⟨0, le_rfl⟩,
          formContraction.coeffAt t ⟨0, le_rfl⟩] fun _ : Fin 1 => EuclideanSpace.single 0 1
        else 0) =
      ((if (halfLineWords s).get a = Sum.inl i ∧ (halfLineWords t).get b = Sum.inr i ∧ p then
        z else 0 : ℤ) : ℝ) * wedgeValue [formContraction.coeffAt (Sum.inl ()) ⟨0, le_rfl⟩,
          formContraction.coeffAt (Sum.inr ()) ⟨0, le_rfl⟩]
            fun _ : Fin 1 => EuclideanSpace.single 0 1 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := hpair s t a b i h.1 h.2.1
      rfl
    · simp
  unfold Interaction.bracketCoefficient at hx
  dsimp only [Interaction.termList] at hx
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum] at hx
  refine (mul_ne_zero (Int.cast_ne_zero.2 ?_) ?_) hx
  · decide +kernel
  · rw [wedgeValue, dif_pos (show degreeSum [formContraction.coeffAt (Sum.inl ()) ⟨0, le_rfl⟩,
      formContraction.coeffAt (Sum.inr ()) ⟨0, le_rfl⟩] = 1 from rfl)]
    have h1 : Manifold.wedgeAt (halfLineForm ⟨0, le_rfl⟩)
        (wedgeList ([] : List (HomForm (EuclideanSpace ℝ (Fin (0 + 1))))))
        (fun _ : Fin 1 => EuclideanSpace.single 0 1) = 1 := by
      refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
      show _ • ∑ σ : Equiv.Perm (Fin 1), _ = _
      rw [Fintype.sum_unique]
      show ((Nat.factorial 1 : ℝ) * Nat.factorial 0)⁻¹ *
        (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : ℤˣ) : ℤ) *
          ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 * 1)) = 1
      simp
    refine ne_of_eq_of_ne ((Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_) one_ne_zero
    show _ • ∑ σ : Equiv.Perm (Fin 1), _ = _
    rw [Fintype.sum_unique]
    refine (congrArg (fun z : ℝ => ((Nat.factorial 0 : ℝ) * Nat.factorial 1)⁻¹ *
      (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : ℤˣ) : ℤ) * (1 * z))) h1).trans ?_
    simp

/-- The linear forms `dx` and `dy` of the plane. -/
def dxyForm (i : Fin (1 + 1)) : EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- The fields of `A¹A² + dx A⁰ + dy A¹B₀ + dy dx B₂`. -/
def oddWords : Unit ⊕ Fin 2 ⊕ Unit → List (Fin 3 ⊕ Fin 3) :=
  Sum.elim (fun _ => [Sum.inl 1, Sum.inl 2])
    (Sum.elim ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0]] fun _ => [Sum.inr 2])

/-- The interaction `A¹A² + dx A⁰ + dy A¹B₀ + dy dx B₂` on the half-plane. -/
abbrev oddForms : Interaction 1 (EuclideanHalfSpace (1 + 1)) (Fin 3) where
  Monomial := Unit ⊕ Fin 2 ⊕ Unit
  arity t := (oddWords t).length
  field t := (oddWords t).get
  coeffDegree := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)
  coeff := Sum.rec (fun _ => constantForm 1) (Sum.rec (fun i _ => dxyForm i)
    fun _ _ => Manifold.wedgeAt (dxyForm 1) (dxyForm 0))
  degree_eq := by decide
  isSmooth := by
    rintro _ (t | t | t)
    · exact isSmoothForm_constantForm _
    all_goals exact (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (1 + 1)) _).2 contDiffOn_const
  closed := by
    rintro _ (t | t | t)
    · exact extDeriv_constantForm _
    · funext x
      refine (Manifold.extDeriv_modelSpace (𝓡∂ (1 + 1)) (fun _ => dxyForm t) x).trans ?_
      simp [extDerivWithin, dxyForm]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ _)
    · exact Manifold.eq_zero_of_finrank_lt (by simp) _

/-- There are two contractions, and each leaves `A¹`. -/
theorem oddWords_pairs (s t : Unit ⊕ Fin 2 ⊕ Unit) (a : Fin (oddWords s).length)
    (c : Fin (oddWords t).length) (i : Fin 3) : (oddWords s).get a = Sum.inl i →
      (oddWords t).get c = Sum.inr i →
        (s = Sum.inr (Sum.inl 0) ∧ t = Sum.inr (Sum.inl 1) ∨
          s = Sum.inl () ∧ t = Sum.inr (Sum.inr ())) ∧
        Fintype.card ({p // p ≠ a} ⊕ {p // p ≠ c}) = 1 ∧
        ∃ y : {p // p ≠ a} ⊕ {p // p ≠ c},
          Sum.elim (fun p => (oddWords s).get p.1) (fun p => (oddWords t).get p.1) y =
            Sum.inl 1 := by
  revert s t a c i
  set_option synthInstance.maxHeartbeats 400000 in
  set_option synthInstance.maxSize 1000 in
  decide +kernel

/-- The product of two forms. -/
theorem wedgeValue_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q : ℕ}
    (a : V [⋀^Fin p]→L[ℝ] ℝ) (b : V [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (p + q) → V) :
    wedgeValue [(⟨p, a⟩ : HomForm V), ⟨q, b⟩] v = Manifold.wedgeAt a b v := by
  have h : Manifold.wedgeAt b (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ)) = b := by
    ext u
    rw [Manifold.WedgeAlgebra.wedgeAt_comm, Nat.mul_zero, pow_zero, one_smul,
      Manifold.LocalCohomology.wedgeAt_degree_zero]
    exact (one_mul _).trans (congrArg b (funext fun i => congrArg u (Fin.ext rfl)))
  rw [wedgeValue, dif_pos (show degreeSum [(⟨p, a⟩ : HomForm V), ⟨q, b⟩] = p + q from rfl)]
  show Manifold.wedgeAt a (Manifold.wedgeAt b
    (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ))) _ = _
  rw [h]
  rfl

/-- The product of `1` with `a b` is the product of `a` with `b`. -/
theorem wedgeValue_one_wedgeAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V [⋀^Fin 1]→L[ℝ] ℝ) {q : ℕ} (v : Fin q → V) :
    wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1⟩ : HomForm V),
      ⟨2, Manifold.wedgeAt a b⟩] v = wedgeValue [(⟨1, a⟩ : HomForm V), ⟨1, b⟩] v := by
  by_cases h : 2 = q
  · subst h
    refine (wedgeValue_two (p := 0) (q := 2) _ _ v).trans
      (Eq.trans ?_ (wedgeValue_two (p := 1) (q := 1) a b v).symm)
    exact (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).trans (one_mul _)
  · exact (wedgeValue_of_degreeSum_ne (by exact h) v).trans
      (wedgeValue_of_degreeSum_ne (by exact h) v).symm

/-- **The forms of the two factors stay in their order:** in `A¹A² + dx A⁰ + dy A¹B₀ + dy dx B₂`
the contraction of the one-forms leaves `-dx dy A¹` and that of the others `-dy dx A¹`, so that
the master equation holds. -/
theorem oddForms_satisfiesCME : oddForms.SatisfiesCME := by
  intro w x q v
  have hW : wedgeValue [oddForms.coeffAt (Sum.inl ()) x,
      oddForms.coeffAt (Sum.inr (Sum.inr ())) x] v =
        -wedgeValue [oddForms.coeffAt (Sum.inr (Sum.inl 0)) x,
          oddForms.coeffAt (Sum.inr (Sum.inl 1)) x] v := by
    rw [wedgeValue_swap (oddForms.coeffAt (Sum.inr (Sum.inl 0)) x),
      show (oddForms.coeffAt (Sum.inr (Sum.inl 0)) x).1 *
        (oddForms.coeffAt (Sum.inr (Sum.inl 1)) x).1 = 1 from rfl, pow_one, neg_one_mul, neg_neg]
    exact wedgeValue_one_wedgeAt _ _ v
  have hh (s t : Unit ⊕ Fin 2 ⊕ Unit) (a : Fin (oddWords s).length) (b : Fin (oddWords t).length)
      (i : Fin 3) (p : Prop) [Decidable p] (z : ℤ) :
      (if (oddWords s).get a = Sum.inl i ∧ (oddWords t).get b = Sum.inr i ∧ p then
        (z : ℝ) * wedgeValue [oddForms.coeffAt s x, oddForms.coeffAt t x] v else 0) =
      ((if (oddWords s).get a = Sum.inl i ∧ (oddWords t).get b = Sum.inr i ∧ p then
        if s = Sum.inl () then -z else z else 0 : ℤ) : ℝ) *
          wedgeValue [oddForms.coeffAt (Sum.inr (Sum.inl 0)) x,
            oddForms.coeffAt (Sum.inr (Sum.inl 1)) x] v := by
    by_cases h : (oddWords s).get a = Sum.inl i ∧ (oddWords t).get b = Sum.inr i ∧ p
    · rw [if_pos h, if_pos h]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (oddWords_pairs s t a b i h.1 h.2.1).1
      · rw [if_neg Sum.inr_ne_inl]
      · rw [if_pos rfl, hW]
        push_cast
        ring
    · rw [if_neg h, if_neg h, Int.cast_zero, zero_mul]
  unfold Interaction.bracketCoefficient
  dsimp only [Interaction.termList]
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum]
  refine mul_eq_zero.2 (Or.inl (Int.cast_eq_zero.2 ?_))
  by_cases hw : w = [Sum.inl 1]
  · subst hw
    decide +kernel
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero
      fun t _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun σ _ => if_neg fun ⟨ha, hc, hσ, hs, ht⟩ => hw ?_
    obtain ⟨-, hcard, y, hy⟩ := oddWords_pairs s t a c i ha hc
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1
      ((Fintype.card_fin _).symm.trans ((Fintype.card_of_bijective hσ).symm.trans hcard))
    have h0 : [p].get (σ y) = Sum.inl 1 := by
      rcases y with y | y
      exacts [(hs y).trans hy, (ht y).trans hy]
    simpa using h0

end FormSigns

section Split

open FurtherNotions.BVBFVTests

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Split Chern–Simons theory satisfies the master equation** for an invariant symmetric pairing
and dual bases of two isotropic subspaces. -/
theorem splitChernSimons_satisfiesCME (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hl : ∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0)
    (hr : ∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0)
    (hd : ∀ i j, B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0) :
    (Interaction.splitChernSimons M B e).SatisfiesCME :=
  satisfiesCME_splitChernSimons B e hsymm hinv hl hr hd

open Cotangent in
/-- **Split Chern–Simons theory of the sum of a Lie algebra and its dual is BF theory:** at
anticommuting fields `A^i = θ (inl i)` and `B_i = θ (inr i)` the interactions have the same
value. -/
theorem splitChernSimons_eq_bf (b : Module.Basis ι ℝ 𝔤) {R : Type} [Ring R] [Algebra ℝ R]
    (θ : ι ⊕ ι → R) (hθ : ∀ p q, θ p * θ q = -(θ q * θ p)) (x : M)
    (v : Fin 0 → TangentSpace (𝓡∂ (2 + 1)) x) :
    let V := Interaction.splitChernSimons M (pairing 𝔤) (basis b)
    let W := Interaction.bf 2 M b
    ∑ t, V.coeff t x v • (List.ofFn fun i => θ (V.field t i)).prod =
      ∑ t, W.coeff t x v • (List.ofFn fun i => θ (W.field t i)).prod :=
  (Finset.sum_congr rfl fun _ _ => rfl).trans
    ((polynomial_splitChernSimons b θ hθ x).trans (Finset.sum_congr rfl fun _ _ => rfl))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Two by two matrices** with the pairing `tr (x y) - tr x tr y`, split into their rows: the
theory satisfies the master equation, and `A⁰ A¹ B₁` has the coefficient `1/6`. -/
theorem exists_splitChernSimons_matrices :
    ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (e : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
      (∀ x y, B x y = (x * y).trace - x.trace * y.trace) ∧
        (∀ c, e c =
          Sum.elim ![!![1, 0; 0, 0], !![0, 1; 0, 0]] ![!![0, 0; 0, -1], !![0, 0; 1, 0]] c) ∧
        (Interaction.splitChernSimons M B e).SatisfiesCME ∧
        (Interaction.splitChernSimons M B e).coeff (.inl 0, .inl 1, .inr 1) = constantForm 6⁻¹ :=
  ⟨rowForm, rowBasis, rowForm_apply, rowBasis_apply, satisfiesCME_rowBasis, coeff_rowBasis⟩

end Split

section YangMills

open scoped ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + 1)) M]
  [IsManifold (𝓡∂ (1 + 1)) ∞ M]
  {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The interaction `½ ⟨B, [A, A]⟩ + ½ g² v (B, B)` of **Yang–Mills theory** on a surface with the
area form `v`, for a pairing `β` on the dual of the Lie algebra `𝔤`, written in a basis `b`. -/
def yangMills (b : Module.Basis ι ℝ 𝔤) (β : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)) (g : ℝ)
    {v : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hv : Manifold.IsSmoothForm (𝓡∂ (1 + 1)) v) : Interaction 1 M ι where
  Monomial := (ι × ι × ι) ⊕ (ι × ι)
  arity := Sum.elim (fun _ => 3) fun _ => 2
  field := Sum.rec (Interaction.bf 1 M b).field fun t => ![Sum.inr t.1, Sum.inr t.2]
  coeffDegree := Sum.elim (fun _ => 0) fun _ => 2
  coeff := Sum.rec (Interaction.bf 1 M b).coeff
    fun t x => (2⁻¹ * g ^ 2 * β (b.coord t.1) (b.coord t.2)) • v x
  degree_eq := by
    rintro (t | t)
    · exact (Interaction.bf 1 M b).degree_eq t
    · change (2 : ℤ) + ∑ p, fieldDegree 1 ((![Sum.inr t.1, Sum.inr t.2] : Fin 2 → ι ⊕ ι) p) = 1 + 1
      simp [Fin.sum_univ_two, fieldDegree]
  isSmooth := by
    rintro _ (t | t)
    · exact (Interaction.bf 1 M b).isSmooth t
    · exact hv.const_smul _
  closed := by
    rintro _ (t | t)
    · exact (Interaction.bf 1 M b).closed t
    · exact Manifold.eq_zero_of_finrank_lt (by simp) _

/-- **Yang–Mills theory on a surface:** the monomials of BF theory, and `½ g² (b^i, b^j) v B_i B_j`
with the area form `v` as coefficient. -/
theorem exists_yangMills (b : Module.Basis ι ℝ 𝔤) (β : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤))
    (g : ℝ) (v : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hv : Manifold.IsSmoothForm (𝓡∂ (1 + 1)) v) :
    ∃ (V : Interaction 1 M ι) (e : (ι × ι × ι) ⊕ (ι × ι) ≃ V.Monomial),
      (∀ t x, List.ofFn (V.field (e (Sum.inl t))) = List.ofFn ((Interaction.bf 1 M b).field t) ∧
        V.coeffAt (e (Sum.inl t)) x = (Interaction.bf 1 M b).coeffAt t x) ∧
      ∀ i j x, List.ofFn (V.field (e (Sum.inr (i, j)))) = [Sum.inr i, Sum.inr j] ∧
        V.coeffAt (e (Sum.inr (i, j))) x =
          ⟨2, (2⁻¹ * g ^ 2 * β (b.coord i) (b.coord j)) • v x⟩ :=
  ⟨yangMills b β g hv, Equiv.refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

omit [Fintype ι] in
/-- On a connected manifold a coefficient of degree zero is a constant. -/
theorem coeff_eq_of_coeffDegree_eq_zero {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [PreconnectedSpace M] (V : Interaction n M ι) (t : V.Monomial) (h : V.coeffDegree t = 0)
    (x y : M) (u : Fin (V.coeffDegree t) → TangentSpace (𝓡∂ (n + 1)) x)
    (w : Fin (V.coeffDegree t) → TangentSpace (𝓡∂ (n + 1)) y) :
    V.coeff t x u = V.coeff t y w := by
  have key : ∀ (k : ℕ) (η : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ), k = 0 →
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) η → Manifold.extDeriv (𝓡∂ (n + 1)) η = 0 →
        ∀ (u : Fin k → TangentSpace (𝓡∂ (n + 1)) x) (w : Fin k → TangentSpace (𝓡∂ (n + 1)) y),
          η x u = η y w := by
    rintro _ η rfl hη hd u w
    rw [Subsingleton.elim u ![], Subsingleton.elim w ![]]
    exact Manifold.eq_of_extDeriv_eq_zero hη hd x y
  exact key _ _ h (V.isSmooth t) (V.closed t) u w

variable [DecidableEq ι]

omit [IsManifold (𝓡∂ (1 + 1)) ∞ M] [Fintype ι] [DecidableEq ι] in
/-- A vanishing function times a form is zero. -/
theorem wedgeValue_zero_pair {q : ℕ} (x : M) (F : HomForm (EuclideanSpace ℝ (Fin (1 + 1))))
    (v : Fin q → EuclideanSpace ℝ (Fin (1 + 1))) :
    wedgeValue [(⟨0, constantForm (n := 1) (M := M) 0 x⟩ :
        HomForm (EuclideanSpace ℝ (Fin (1 + 1)))), F] v = 0 := by
  unfold wedgeValue
  split
  · exact (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans
      (by simp [Manifold.WedgeAlgebra.altSum, constantForm])
  · rfl

/-- Yang–Mills theory of an abelian Lie algebra satisfies the master equation and is
unimodular. -/
theorem yangMills_abelian (b : Module.Basis ι ℝ 𝔤)
    (β : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)) (g : ℝ)
    {v : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hv : Manifold.IsSmoothForm (𝓡∂ (1 + 1)) v) (h : ∀ u v : 𝔤, ⁅u, v⁆ = 0) :
    (yangMills b β g hv).SatisfiesCME ∧ (yangMills b β g hv).IsUnimodular := by
  have hc : ∀ (t : ι × ι × ι) (x : M), (yangMills b β g hv).coeffAt (Sum.inl t) x =
      ⟨0, constantForm (n := 1) (M := M) 0 x⟩ := by
    intro t x
    change (⟨0, constantForm (n := 1) (M := M) (2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1) x⟩ :
      HomForm (EuclideanSpace ℝ (Fin (1 + 1)))) = _
    simp [h]
  have hB : ∀ (t : ι × ι) (a : Fin 2) (i : ι),
      (yangMills b β g hv).field (Sum.inr t) a ≠ Sum.inl i := by
    intro t a i
    fin_cases a <;> exact Sum.inr_ne_inl
  refine ⟨fun w x q u => ?_, fun w x q u => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero
      fun t _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hs
    · rcases s with s | s
      · rw [hc, wedgeValue_zero_pair, mul_zero]
      · exact absurd hs.1 (hB s a i)
    · rfl
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hs
    · rcases t with t | t
      · rw [hc, wedgeValue_constantForm_zero, mul_zero]
      · exact absurd hs.1 (hB t a i)
    · rfl

end YangMills

end

end BVBFV
