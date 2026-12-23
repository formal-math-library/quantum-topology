import Canon.FieldTheory.BV.Functional.Sanity
import Canon.FieldTheory.BV.Models.FreeFieldLine
import Canon.FieldTheory.BV.Models.PairMass
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.FreePair
import Canon.Lemmas.FieldTheory.BV.Point
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.ClassicalLimitDifferential
import Canon.Lemmas.FieldTheory.BV.Quantum.EveryScale
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.ExistsInteraction
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Square
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FurtherTheory.BV.FlowLaws
import Canon.Lemmas.FurtherTheory.BV.ObservableProduct
import Canon.Lemmas.FurtherTheory.BV.RegularisedBracket
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for BV quantisations

On a point with a field `φ` and its antifield `ψ`: renormalisation group flows of polynomials in
`φ`, the free theory with its observable `φ² + ħ c` and the interacting theory `φ³`, without
propagators with the quantum correction `ħ a φ`, with them with the trees that the flow adds modulo
`ħ`.  On two points: an interaction between them is not local, a mass at one of them carries an
observable of the other there at large scales only, and a classical limit sees the supports of the
parametrices.  On the line: proper support and the free field.  On every manifold: the laws of
bracket, differential and product.
-/

namespace BVTheory.QuantisationTests

open scoped Manifold ContDiff Matrix Topology
open MeasureTheory Finset Filter PointModel

noncomputable section

/-- An even field and an odd antifield. -/
abbrev doubleBundle : FieldBundle 0 Pt := bundle ![0, 1]

/-- The pairing of the field with its antifield. -/
def omega : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Its inverse. -/
def omegaInv : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]

/-- The matrix of `Q`: the field `φ` goes to `q` times the antifield. -/
def qMat (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; q, 0]

/-- The coefficients of `φ^d`: the `d`-th derivative is `d!`. -/
def powCoeff (d k : ℕ) (α : Fin k → Fin 2) : ℝ :=
  if k = d ∧ ∀ i, α i = 0 then (d.factorial : ℝ) else 0

/-- The interaction `φ^d`. -/
def powJet (d : ℕ) : Jet doubleBundle := fun k => ofCoeff (powCoeff d k)

/-- The derivative of the functional of the coefficients `c` in the first place. -/
def derivCoeff {k : ℕ} (c : (Fin (1 + k) → Fin 2) → ℝ) :
    Pt → Fin 2 → Functional doubleBundle k :=
  fun _ a => ofCoeff fun β => c (Fin.append ![a] β)

theorem sum_split {k : ℕ} (f : (Fin (1 + k) → Fin 2) → ℝ) :
    ∑ α, f α = ∑ a : Fin 2, ∑ β : Fin k → Fin 2, f (Fin.append ![a] β) := by
  rw [← Fintype.sum_prod_type' (fun a β => f (Fin.append ![a] β))]
  refine (Fintype.sum_equiv
    (((Equiv.funUnique (Fin 1) (Fin 2)).symm.prodCongr (Equiv.refl _)).trans
      (Fin.appendEquiv 1 k)) _ _ fun p => ?_).symm
  congr 1
  simp [Fin.appendEquiv]
  congr 1
  funext i
  fin_cases i
  rfl

theorem sum_word_one (f : (Fin 1 → Fin 2) → ℝ) :
    ∑ α, f α = f (fun _ => 0) + f (fun _ => 1) := by
  rw [show (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ => 0, fun _ => 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Evaluating the slice at the base point. -/
theorem sliceFirst_origin {k : ℕ} (a : Fin 2) (s : Kernel doubleBundle (1 + k))
    (β : Fin k → Fin 2) :
    sliceFirst (0 : Pt) a s (origin k) β = s (origin (1 + k)) (Fin.append ![a] β) := by
  show s _ _ = _
  rw [Subsingleton.elim (Fin.append ![(0 : Pt)] (origin k)) (origin (1 + k))]

/-- A functional given by coefficients has their first slot as its first derivative. -/
theorem isFirstDerivative_derivCoeff {k : ℕ} (c : (Fin (1 + k) → Fin 2) → ℝ) :
    IsFirstDerivative volume (ofCoeff (deg := ![0, 1]) c) (derivCoeff c) where
  isDistribution _ _ := isDistribution_ofCoeff _
  contMDiff_apply _ _ _ := contMDiff_point _
  apply_eq s _ := by
    rw [integral_point]
    show ∑ α, c α * s (origin _) α = _
    rw [sum_split]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
    rw [sliceFirst_origin]

/-- It is the only one. -/
theorem firstDerivative_ofCoeff {k : ℕ} (c : (Fin (1 + k) → Fin 2) → ℝ) :
    firstDerivative volume (ofCoeff (deg := ![0, 1]) c) = derivCoeff c := by
  set δ := firstDerivative volume (ofCoeff (deg := ![0, 1]) c) with hδ
  have h : IsFirstDerivative volume (ofCoeff (deg := ![0, 1]) c) δ :=
    Classical.epsilon_spec (p := IsFirstDerivative volume (ofCoeff (deg := ![0, 1]) c))
      ⟨derivCoeff c, isFirstDerivative_derivCoeff c⟩
  funext x a w
  obtain rfl : x = 0 := Subsingleton.elim _ _
  let s : Kernel doubleBundle (1 + k) := fun y α =>
    if α (Fin.castAdd k 0) = a then w (y ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1) else 0
  have hs : ∀ b, sliceFirst (0 : Pt) b s = if b = a then w else 0 := by
    intro b
    funext z β
    by_cases hb : b = a <;> simp [sliceFirst, s, hb, Function.comp_def]
  have e1 := h.apply_eq s (isTestKernel _)
  have e2 := (isFirstDerivative_derivCoeff c).apply_eq s (isTestKernel _)
  have hz : ∀ (F : Functional doubleBundle k), IsDistribution F → F 0 = 0 := fun F hF => by
    simpa using hF.map_smul 0 0 (isAdmissible F 0)
  rw [integral_point, Finset.sum_eq_single a (fun b _ hb => by
      rw [hs, if_neg hb]; exact hz _ (h.isDistribution _ _)) (by simp), hs, if_pos rfl] at e1
  rw [integral_point, Finset.sum_eq_single a (fun b _ hb => by
      rw [hs, if_neg hb]; exact hz _ (isDistribution_ofCoeff _)) (by simp), hs, if_pos rfl] at e2
  exact e1.symm.trans e2

theorem crossId_ofCoeff {k l : ℕ} (c : (Fin (1 + k) → Fin 2) → ℝ)
    (d : (Fin (1 + l) → Fin 2) → ℝ) (w : Kernel doubleBundle (k + l)) :
    crossId volume (fun _ => omegaInv) (ofCoeff (deg := ![0, 1]) c) (ofCoeff (deg := ![0, 1]) d) w =
      ∑ π ∈ shuffles k l, ∑ γ, d γ * ∑ a, omegaInv a (γ (Fin.castAdd l 0)) *
        ∑ β, c (Fin.append ![a] β) * ((-1 : ℝ) ^ (1 + doubleBundle.degree (γ (Fin.castAdd l 0)) +
          doubleBundle.degree (γ (Fin.castAdd l 0)) * doubleBundle.wordDegree (γ ∘ Fin.natAdd 1) +
          doubleBundle.wordDegree β * doubleBundle.wordDegree (γ ∘ Fin.natAdd 1)) *
            reindex π w (origin _) (Fin.append β (γ ∘ Fin.natAdd 1))) := by
  simp only [crossId, firstDerivative_ofCoeff]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun β _ => ?_))
  show c _ * (_ * reindex π w (Fin.append (origin k) (origin (1 + l) ∘ Fin.natAdd 1)) _) = _
  rw [Subsingleton.elim (Fin.append (origin k) (origin (1 + l) ∘ Fin.natAdd 1)) (origin (k + l))]

theorem powCoeff_append_one {d k : ℕ} (β : Fin k → Fin 2) :
    powCoeff d (1 + k) (Fin.append ![1] β) = 0 := by
  refine if_neg fun h => ?_
  simpa using h.2 (Fin.castAdd k 0)

/-- The bracket of a power of `φ` with itself vanishes. -/
theorem bracketId_powJet (d m : ℕ) (w : Kernel doubleBundle m) :
    bracketId volume (fun _ => omegaInv) (powJet d) (powJet d) m w = 0 := by
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  show crossId _ _ _ _ _ = 0
  rw [show powJet d (1 + p.1.1) = ofCoeff (powCoeff d _) from rfl,
    show powJet d (1 + p.1.2) = ofCoeff (powCoeff d _) from rfl, crossId_ofCoeff]
  refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun γ _ => ?_
  by_cases hγ : γ (Fin.castAdd _ 0) = 0
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    fin_cases a
    · simp [hγ, omegaInv]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => ?_)
      exact mul_eq_zero_of_left (powCoeff_append_one β) _
  · exact mul_eq_zero_of_left (if_neg fun h => hγ (h.2 _)) _

/-- A power of `φ` does not change under `Q`, which takes `φ` to the antifield. -/
theorem opDerivation_powJet (q : ℝ) (d m : ℕ) (w : Kernel doubleBundle m) :
    opDerivation (matOp (qMat q)) (powJet d m) w = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
  by_cases h : α i = 0
  · refine mul_eq_zero_of_right _ ?_
    simp only [applyAt, matOp]
    refine mul_eq_zero_of_right _ ?_
    simp [h, Matrix.mulVec, dotProduct, qMat, Fin.sum_univ_two]
  · exact mul_eq_zero_of_left (if_neg fun hh => h (hh.2 i)) _

theorem isLocalFunctional_ofCoeff {k : ℕ} (c : (Fin k → Fin 2) → ℝ) :
    IsLocalFunctional volume (ofCoeff (deg := ![0, 1]) c) := by
  refine ⟨fun s x => ∑ α, c α * s x α, ⟨0, ?_, ?_, ?_, ?_⟩, fun s _ => ?_⟩
  · exact fun u _ => contMDiff_pow _
  · intro u v _ _
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  · intro a u _
    funext x
    simp [Finset.mul_sum, mul_left_comm]
  · intro fs hl _ u _
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, commutator, Finset.mul_sum, mul_left_comm]
  · rw [integral_point]
    rfl

/-- The field and its antifield, paired. -/
abbrev pointFields : PairedBundle 0 Pt where
  bundle := doubleBundle
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_volume
  pairing _ := omega
  coevaluation _ := omegaInv
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by fin_cases a <;> fin_cases b <;> simp [omega] at h ⊢
  pairing_swap _ a b := by fin_cases a <;> fin_cases b <;> simp [omega]
  coevaluation_pairing _ a c := by
    change ∑ b : Fin 2, _ = _
    fin_cases a <;> fin_cases c <;> simp [omega, omegaInv, Fin.sum_univ_two]

/-- The theory of a field on a point with `S = q φ² / 2 + φ³`. -/
abbrev phiCubed (q : ℝ) : ClassicalTheory 0 Pt where
  toPairedBundle := pointFields
  differential := matOp (qMat q)
  isEllipticComplex := isEllipticComplex_matOp _
    (fun a c h => by fin_cases a <;> fin_cases c <;> simp [qMat] at h ⊢)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [qMat, Matrix.mul_apply, Fin.sum_univ_two])
  pairing_differential p u v _ _ _ _ hu := by
    show ∫ x, _ = -(_ * ∫ x, _)
    rw [integral_point, integral_point]
    show ∑ a : Fin 2, ∑ b : Fin 2, _ = -(_ * ∑ a : Fin 2, ∑ b : Fin 2, _)
    by_cases hp : p = 0
    · subst hp
      have h1 : u 0 (1 : Fin 2) = 0 := hu 0 (1 : Fin 2) (by simp)
      simp [omega, matOp, qMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h1]
      ring
    · have h0 : u 0 (0 : Fin 2) = 0 := hu 0 (0 : Fin 2) (by simpa [pointFields] using Ne.symm hp)
      simp [omega, matOp, qMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h0]
  interaction := powJet 3
  interaction_eq_zero k hk := by
    funext s
    refine Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left (if_neg fun h => ?_) _
    omega
  isDistribution_interaction k := isDistribution_ofCoeff _
  isSymmetric_interaction k π s _ := by
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : k = 3 ∧ ∀ i, α i = 0
    · have ha : α ∘ π = α := funext fun i => by simp [h.2]
      have hs : koszulSign (E := doubleBundle) π α = 1 :=
        Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by
          simp [h.2]
      simp only [reindex]
      rw [hs, one_mul, ha, Subsingleton.elim (origin k ∘ π) (origin k)]
    · exact (mul_eq_zero_of_left (if_neg h) _).trans (mul_eq_zero_of_left (if_neg h) _).symm
  isOfDegree_interaction k s _ hs := by
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h : k = 3 ∧ ∀ i, α i = 0
    · exact mul_eq_zero_of_right _ (hs _ _ (by simp [FieldBundle.wordDegree, h.2]))
    · exact mul_eq_zero_of_left (if_neg h) _
  isLocalFunctional_interaction k := isLocalFunctional_ofCoeff _
  master_equation m w _ := by
    show opDerivation _ (powJet 3 m) w +
      _ * bracketId volume (fun _ => omegaInv) (powJet 3) (powJet 3) m w = 0
    rw [opDerivation_powJet, bracketId_powJet]
    simp

/-- The Taylor sequence of one coordinate. -/
def coordJet (a : Fin 2) : Jet doubleBundle :=
  fun k => ofCoeff fun α => if k = 1 ∧ ∀ i, α i = a then 1 else 0

theorem shuffles_zero_zero : shuffles 0 0 = {1} := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by decide
  rw [shuffles, Finset.filter_true_of_mem fun π _ =>
    ⟨Subsingleton.strictMono _, Subsingleton.strictMono _⟩]
  exact hu

/-- `{φ, ψ} = 1` and `{ψ, φ} = -1` for the field `φ` and the antifield coordinate `ψ`. -/
theorem bracketId_coordinates :
    bracketId volume (fun _ => omegaInv) (coordJet 0) (coordJet 1) 0 (fun _ _ => 1) = 1 ∧
      bracketId volume (fun _ => omegaInv) (coordJet 1) (coordJet 0) 0 (fun _ _ => 1) = -1 := by
  constructor <;>
  · simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨(0, 0), by simp⟩ (fun p _ hp => absurd (Subtype.ext (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      ext <;> simp at this ⊢ <;> omega)) hp) (fun h => absurd (Finset.mem_univ _) h)]
    show -crossId _ _ _ _ _ = _
    simp only [coordJet]
    rw [crossId_ofCoeff, shuffles_zero_zero, Finset.sum_singleton, sum_split]
    simp [omegaInv, FieldBundle.wordDegree, reindex, koszulSign,
      Fin.append, Fin.addCases, castKernel]

/-- The coefficient of a monomial in `φ` alone. -/
def pureCoeff {k : ℕ} (a : ℝ) (α : Fin k → Fin 2) : ℝ := if ∀ i, α i = 0 then a else 0

/-- The functional with value `a` on the word of `k` fields. -/
def pure (k : ℕ) (a : ℝ) : Functional doubleBundle k := ofCoeff (pureCoeff a)

/-- A series in `φ` alone with derivative `f i k` in order `i` and degree `k`. -/
def pureSeries (f : ℕ → ℕ → ℝ) : Series doubleBundle := fun i k => pure k (f i k)

/-- The array of the word `α`. -/
def word {k : ℕ} (α : Fin k → Fin 2) : Kernel doubleBundle k := fun _ β => if β = α then 1 else 0

theorem pure_apply {k : ℕ} (a : ℝ) (s : Kernel doubleBundle k) :
    pure k a s = a * s (origin k) fun _ => 0 := by
  show ∑ α : Fin k → Fin 2, pureCoeff a α * s (origin k) α = _
  rw [Finset.sum_eq_single fun _ => 0]
  · simp [pureCoeff]
  · intro α _ hα
    exact mul_eq_zero_of_left (if_neg fun h => hα (funext h)) _
  · simp

theorem pure_zero (k : ℕ) : pure k 0 = 0 := by
  funext s
  simp [pure_apply]

theorem isSymmetric_pure (k : ℕ) (a : ℝ) : IsSymmetric (pure k a) := by
  intro π s _
  have hs : koszulSign (E := doubleBundle) π (fun _ => 0) = 1 :=
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp
  simp only [pure_apply, reindex]
  rw [hs, one_mul, Subsingleton.elim (origin k ∘ π) (origin k)]
  rfl

theorem isOfDegree_pure (k : ℕ) (a : ℝ) : IsOfDegree (pure k a) 0 := by
  intro s _ hs
  rw [pure_apply, hs _ _ (by simp [FieldBundle.wordDegree]), mul_zero]

/-- A series in `φ` that starts in degree three modulo `ħ` is an interaction. -/
theorem isInteraction_pureSeries (f : ℕ → ℕ → ℝ) (h0 : ∀ i, f i 0 = 0)
    (h3 : ∀ k < 3, f 0 k = 0) : IsInteraction (pureSeries f) where
  isDistribution _ _ := isDistribution_ofCoeff _
  isSymmetric _ _ := isSymmetric_pure _ _
  isOfDegree _ _ := isOfDegree_pure _ _
  hasProperSupport _ _ := hasProperSupport_ofCoeff _
  apply_zero i := by show pure 0 (f i 0) = 0; rw [h0, pure_zero]
  apply_of_lt k hk := by show pure k (f 0 k) = 0; rw [h3 k hk, pure_zero]

theorem insertKernel_pure (P : Kernel doubleBundle 2) {m : ℕ} (w : Kernel doubleBundle m) :
    insertKernel P w (origin (2 + m)) (fun _ => 0) =
      P (origin 2) (fun _ => 0) * w (origin m) fun _ => 0 :=
  rfl

/-- The contraction of a monomial in `φ`. -/
theorem contract_pure (P : Kernel doubleBundle 2) {m : ℕ} (a : ℝ) :
    contract P (pure (2 + m) a) = pure m (1 / 2 * a * P (origin 2) fun _ => 0) := by
  funext w
  simp only [contract, pure_apply, insertKernel_pure]
  ring

open scoped Classical in
/-- The shuffles in which one derivative falls on each factor. -/
def crossing (k l : ℕ) : Finset (Equiv.Perm (Fin (1 + k + (1 + l)))) :=
  (shuffles (1 + k) (1 + l)).filter fun π =>
    ¬((π ⟨0, by omega⟩ : ℕ) < 1 + k ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + k)

/-- The cross terms of two monomials in `φ`. -/
theorem crossContract_pure (P : Kernel doubleBundle 2) {k l : ℕ} (a b : ℝ) :
    crossContract P (pure (1 + k) a) (pure (1 + l) b) =
      pure (k + l) (1 / 2 * (crossing k l).card * a * b * P (origin 2) fun _ => 0) := by
  funext w
  have key : ∀ π : Equiv.Perm (Fin (1 + k + (1 + l))), ∀ h : 2 + (k + l) = 1 + k + (1 + l),
      tensor (pure (1 + k) a) (pure (1 + l) b)
          (reindex π (castKernel h (insertKernel P w))) =
        a * b * (P (origin 2) fun _ => 0) * w (origin (k + l)) fun _ => 0 := by
    intro π h
    simp only [tensor, pure_apply]
    have hs : koszulSign (E := doubleBundle) π (fun _ => 0) = 1 :=
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp
    have ha : (Fin.append (fun _ : Fin (1 + k) => (0 : Fin 2)) fun _ : Fin (1 + l) => 0) =
        fun _ => 0 := funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
    simp only [ha, reindex, hs, castKernel]
    have hx : ∀ x : Fin (2 + (k + l)) → Pt, x = origin (2 + (k + l)) :=
      fun x => Subsingleton.elim _ _
    rw [show ((fun _ => 0 : Fin (1 + k + (1 + l)) → Fin 2) ∘ π) ∘ Fin.cast h = fun _ => 0 from rfl,
      hx (_ ∘ Fin.cast h)]
    simp [insertKernel_pure, FieldBundle.wordDegree]
    ring
  simp only [crossContract, pure_apply]
  rw [Finset.sum_congr rfl fun π _ => key π _, Finset.sum_const, nsmul_eq_mul]
  simp only [crossing]
  ring

theorem castFunctional_pure {k l : ℕ} (h : k = l) (a : ℝ) :
    castFunctional h (pure k a) = pure l a := by
  subst h
  rfl

theorem sum_pure {ι : Type*} (t : Finset ι) (m : ℕ) (a : ι → ℝ) :
    ∑ i ∈ t, pure m (a i) = pure m (∑ i ∈ t, a i) := by
  funext w
  simp [pure_apply, Finset.sum_apply, Finset.sum_mul]

/-- The cross terms of two series in `φ`. -/
theorem seriesCross_pureSeries (P : Kernel doubleBundle 2) (f g : ℕ → ℕ → ℝ) (i m : ℕ) :
    seriesCross P (pureSeries f) (pureSeries g) i m =
      pure m (∑ q ∈ antidiagonal i, ∑ p : antidiagonal m, 1 / 2 * (crossing p.1.1 p.1.2).card *
        f q.1 (1 + p.1.1) * g q.2 (1 + p.1.2) * P (origin 2) fun _ => 0) := by
  simp only [seriesCross, Finset.sum_apply, jetCross, pureSeries, crossContract_pure,
    castFunctional_pure, sum_pure]

/-- The derivative of a flow of series in `φ` alone. -/
def pureVelocity (p : ℝ) (f : ℕ → ℕ → ℝ) (i m : ℕ) : ℝ :=
  (match i with
    | 0 => 0
    | i + 1 => 1 / 2 * f i (2 + m) * p) +
  1 / 2 * ∑ q ∈ antidiagonal i, ∑ p' : antidiagonal m,
    1 / 2 * (crossing p'.1.1 p'.1.2).card * f q.1 (1 + p'.1.1) * f q.2 (1 + p'.1.2) * p

theorem velocity_pureSeries (P : Kernel doubleBundle 2) (f : ℕ → ℕ → ℝ) (i m : ℕ)
    (w : Kernel doubleBundle m) :
    hbarShift (fun _ => contract P) (pureSeries f) i m w +
        1 / 2 * seriesCross P (pureSeries f) (pureSeries f) i m w =
      pureVelocity (P (origin 2) fun _ => 0) f i m * w (origin m) fun _ => 0 := by
  rw [seriesCross_pureSeries, pure_apply]
  unfold pureVelocity
  cases i with
  | zero => simp [hbarShift]; ring
  | succ i =>
    simp only [hbarShift, pureSeries, contract_pure, pure_apply]
    ring

/-- A functional of degree `0` sees the fields `φ` alone. -/
theorem eq_pure {k : ℕ} {F : Functional doubleBundle k} (hF : IsDistribution F)
    (hd : IsOfDegree F 0) : F = pure k (F (word fun _ => 0)) := by
  funext s
  have h0 : F (s - (s (origin k) fun _ => 0) • word fun _ => 0) = 0 := by
    refine hd _ (isTestKernel _) fun x α hα => ?_
    have hz : α = fun _ => 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).1 (by simpa [FieldBundle.wordDegree] using hα) i (by simp)
      · revert this
        generalize α i = a
        fin_cases a <;> simp
      · generalize α j = a
        fin_cases a <;> simp
    rw [Subsingleton.elim x (origin k), hz]
    simp [word]
  have := hF.map_add (s - (s (origin k) fun _ => 0) • word fun _ => 0)
    ((s (origin k) fun _ => 0) • word fun _ => 0) (isAdmissible _ _) (isAdmissible _ _)
  rw [sub_add_cancel, h0, zero_add, hF.map_smul _ _ (isAdmissible _ _)] at this
  rw [this, pure_apply]
  ring

/-- The derivative coefficients of a series. -/
def coeffs (A : Series doubleBundle) (i k : ℕ) : ℝ := A i k (word fun _ => 0)

theorem coeffs_pureSeries (f : ℕ → ℕ → ℝ) : coeffs (pureSeries f) = f := by
  funext i k
  simp [coeffs, pureSeries, pure_apply, word]

theorem eq_pureSeries {A : Series doubleBundle} (h : IsInteraction A) :
    A = pureSeries (coeffs A) :=
  funext fun i => funext fun k => eq_pure (h.isDistribution i k) (h.isOfDegree i k)

theorem coeffs_low {A : Series doubleBundle} (h : IsInteraction A) :
    (∀ i, coeffs A i 0 = 0) ∧ ∀ k < 3, coeffs A 0 k = 0 :=
  ⟨fun i => by simp [coeffs, h.apply_zero i], fun k hk => by simp [coeffs, h.apply_of_lt k hk]⟩

/-- On the point the flow is a system of equations for the coefficients. -/
theorem hasDerivAt_coeffs (P : Kernel doubleBundle 2) {γ : ℝ → Series doubleBundle}
    (hint : ∀ t, IsInteraction (γ t))
    (h : ∀ i m, 0 < m → ∀ (w : Kernel doubleBundle m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) (i m : ℕ) (hm : 0 < m) (t : ℝ) :
    HasDerivAt (fun t => coeffs (γ t) i m)
      (pureVelocity (P (origin 2) fun _ => 0) (coeffs (γ t)) i m) t := by
  have := h i m hm (word fun _ => 0) (isTestKernel _) t
  rw [eq_pureSeries (hint t), velocity_pureSeries] at this
  simpa [coeffs, word] using this

theorem eq_initial {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

theorem eq_linear {f : ℝ → ℝ} {v : ℝ} (h : ∀ t, HasDerivAt f v t) : f 1 = f 0 + v := by
  have := eq_initial (f := fun t => f t - t * v)
    (fun t => by simpa [Pi.sub_def] using (h t).sub ((hasDerivAt_id t).mul_const v)) 1
  simp at this
  linarith

/-- Modulo `ħ` a flow that starts from a series in which `m`-th coefficients vanish keeps them. -/
theorem coeffs_zero_const {p : ℝ} {f : ℝ → ℕ → ℕ → ℝ} (low : ∀ t k, k < 3 → f t 0 k = 0)
    (h : ∀ m, 0 < m → ∀ t, HasDerivAt (fun t => f t 0 m) (pureVelocity p (f t) 0 m) t) :
    ∀ N, (∀ k < N, f 0 0 k = 0) → ∀ k < N + 1, ∀ t, f t 0 k = f 0 0 k := by
  intro N h0 k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk t
    by_cases hk3 : k < 3
    · rw [low t k hk3, low 0 k hk3]
    · refine eq_initial (f := fun t => f t 0 k) (fun s => ?_) t
      convert h k (by omega) s using 1
      simp only [pureVelocity, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
      rw [Finset.sum_eq_zero, mul_zero]
      intro p' _
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      have hz : f s 0 (1 + p'.1.1) = 0 ∨ f s 0 (1 + p'.1.2) = 0 := by
        by_cases ha : 1 + p'.1.1 < k
        · left
          rw [ih _ ha (by omega) s, h0 _ (by omega)]
        · right
          exact low s _ (by omega)
      rcases hz with hz | hz <;> rw [hz] <;> ring

/-- The crossings of two linear forms, and of two squares. -/
theorem card_crossing :
    (crossing 0 0).card = 2 ∧ (crossing 1 1).card = 4 := by
  constructor <;> simp only [crossing, shuffles, StrictMono] <;> decide

/-- The crossings of a cube with a linear form. -/
theorem card_crossing_two : (crossing 2 0).card = 2 := by
  simp only [crossing, shuffles, StrictMono]
  decide

/-- The crossings of a square with a linear form. -/
theorem card_crossing_mixed : (crossing 1 0).card = 2 := by
  simp only [crossing, shuffles, StrictMono]
  decide

/-- The coefficients of `ħ φ² / (1 - 2 ħ p)`. -/
def geometric (p : ℝ) (i k : ℕ) : ℝ :=
  if k = 2 ∧ 1 ≤ i then 2 * (2 * p) ^ (i - 1) else 0

/-- The coefficients of `φ³`. -/
def cubic (i k : ℕ) : ℝ := if i = 0 ∧ k = 3 then 6 else 0

theorem isInteraction_geometric (p : ℝ) : IsInteraction (pureSeries (geometric p)) :=
  isInteraction_pureSeries _ (fun i => by simp [geometric]) fun k _ => by simp [geometric]

/-- The velocity of `ħ φ² / (1 - 2 ħ x)`. -/
theorem pureVelocity_geometric (p x : ℝ) (i m : ℕ) (hm : 0 < m) :
    pureVelocity p (geometric x) i m =
      if m = 2 ∧ 2 ≤ i then 4 * p * ((i : ℝ) - 1) * (2 * x) ^ (i - 2) else 0 := by
  unfold pureVelocity
  have h1 : (match i with
      | 0 => (0 : ℝ)
      | i + 1 => 1 / 2 * geometric x i (2 + m) * p) = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp [geometric, show m ≠ 0 by omega]
  rw [h1, zero_add]
  by_cases hm2 : m = 2
  · subst hm2
    have inner : ∀ q : ℕ × ℕ, (∑ p' : antidiagonal 2, 1 / 2 * ((crossing p'.1.1 p'.1.2).card : ℝ) *
        geometric x q.1 (1 + p'.1.1) * geometric x q.2 (1 + p'.1.2) * p) =
        2 * geometric x q.1 2 * geometric x q.2 2 * p := by
      intro q
      rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
      · simp only [card_crossing.2]; norm_num
      · intro p' _ hp'
        have : 1 + p'.1.1 ≠ 2 := fun h => hp' (Subtype.ext (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
          ext <;> simp at this ⊢ <;> omega))
        simp [geometric, this]
      · simp
    simp only [inner]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => 2 * geometric x a 2 * geometric x b 2 * p) i]
    rcases i with _ | _ | i
    · simp [geometric]
    · simp [geometric, Finset.sum_range_succ]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have : ∀ a ∈ Finset.range (i + 1),
          2 * geometric x (a + 1) 2 * geometric x (i + 2 - (a + 1)) 2 * p =
            8 * p * (2 * x) ^ i := by
        intro a ha
        have ha' := Finset.mem_range.1 ha
        simp only [geometric, true_and]
        rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel]
        calc _ = 8 * p * ((2 * x) ^ a * (2 * x) ^ (i + 2 - (a + 1) - 1)) := by ring
          _ = _ := by rw [← pow_add, show a + (i + 2 - (a + 1) - 1) = i by omega]
      rw [Finset.sum_congr rfl this]
      simp [geometric]
      ring
  · have : ∀ (q : ℕ × ℕ) (p' : antidiagonal m),
        1 / 2 * ((crossing p'.1.1 p'.1.2).card : ℝ) * geometric x q.1 (1 + p'.1.1) *
          geometric x q.2 (1 + p'.1.2) * p = 0 := by
      intro q p'
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      by_cases ha : 1 + p'.1.1 = 2
      · simp [geometric, show 1 + p'.1.2 ≠ 2 by omega]
      · simp [geometric, ha]
    rw [Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p' _ => this q p', if_neg fun h => hm2 h.1,
      mul_zero]

/-- The derivative of its coefficients along a line. -/
theorem hasDerivAt_geometric (p c t : ℝ) (i m : ℕ) :
    HasDerivAt (fun t => geometric (c + t * p) i m)
      (if m = 2 ∧ 2 ≤ i then 4 * p * ((i : ℝ) - 1) * (2 * (c + t * p)) ^ (i - 2) else 0) t := by
  by_cases hi : m = 2 ∧ 1 ≤ i
  · obtain ⟨rfl, hi⟩ := hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [show (fun t => geometric (c + t * p) (j + 1) 2) =
        fun y => 2 * (2 * (c + id y * p)) ^ j by funext y; simp [geometric]]
    refine (((((hasDerivAt_id t).mul_const p).const_add c).const_mul (2 : ℝ)).pow j |>.const_mul
      (2 : ℝ)).congr_deriv ?_
    rcases j with _ | j
    · simp
    · rw [if_pos ⟨rfl, by omega⟩]
      push_cast
      simp
      ring
  · rw [if_neg fun h => hi ⟨h.1, by omega⟩]
    simp only [geometric, if_neg hi]
    exact hasDerivAt_const _ _

/-- `W(P, ħ φ² / (1 - 2 ħ c)) = ħ φ² / (1 - 2 ħ (c + p))`. -/
theorem isRGFlow_geometric (P : Kernel doubleBundle 2) (c : ℝ) :
    IsRGFlow P (pureSeries (geometric c))
      (pureSeries (geometric (c + P (origin 2) fun _ => 0))) := by
  set p := P (origin 2) fun _ => 0
  refine ⟨fun t => pureSeries (geometric (c + t * p)), by simp, by simp,
    fun t => isInteraction_geometric _, fun i m hm w _ t => ?_⟩
  rw [velocity_pureSeries]
  simp only [pureSeries, pure_apply]
  refine HasDerivAt.mul_const ?_ _
  rw [pureVelocity_geometric p (c + t * p) i m hm]
  exact hasDerivAt_geometric p c t i m

/-- Every flow of `ħ φ²` has the second derivative `4 p` in order `ħ²`. -/
theorem isRGFlow_geometric_value {P : Kernel doubleBundle 2} {B : Series doubleBundle}
    (h : IsRGFlow P (pureSeries (geometric 0)) B) :
    coeffs B 2 2 = 4 * P (origin 2) fun _ => 0 := by
  obtain ⟨γ, h0, h1, hint, hder⟩ := h
  set p := P (origin 2) fun _ => 0
  have hd := hasDerivAt_coeffs P hint hder
  have h00 : ∀ i k, coeffs (γ 0) i k = geometric 0 i k := by simp [h0, coeffs_pureSeries]
  have z0 : ∀ k t, coeffs (γ t) 0 k = 0 := by
    intro k t
    rw [coeffs_zero_const (fun t k hk => (coeffs_low (hint t)).2 k hk) (hd 0) (k + 1)
      (fun j _ => by simp [h00, geometric]) k (by omega) t, h00]
    simp [geometric]
  have z1 : ∀ k t, coeffs (γ t) 1 k = geometric 0 1 k := by
    intro k t
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [(coeffs_low (hint t)).1, geometric]
    · rw [← h00]
      refine eq_initial (f := fun t => coeffs (γ t) 1 k) (fun s => ?_) t
      convert hd 1 k hk s using 1
      simp [pureVelocity, Finset.Nat.sum_antidiagonal_succ, z0]
  have hv : ∀ t, HasDerivAt (fun t => coeffs (γ t) 2 2) (4 * p) t := by
    intro t
    convert hd 2 2 two_pos t using 1
    simp only [pureVelocity, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, z0, z1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
    · simp only [card_crossing.2]
      norm_num [geometric]
      ring
    · intro p' _ hp'
      have : 1 + p'.1.1 ≠ 2 := fun h => hp' (Subtype.ext (by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
        ext <;> simp at this ⊢ <;> omega))
      simp [geometric, this]
    · simp
  rw [← h1, eq_linear hv]
  simp [h00, geometric]

/-- Every flow of `φ³` has the first derivative `3 p` in order `ħ`. -/
theorem isRGFlow_cubic_value {P : Kernel doubleBundle 2} {B : Series doubleBundle}
    (h : IsRGFlow P (pureSeries cubic) B) : coeffs B 1 1 = 3 * P (origin 2) fun _ => 0 := by
  obtain ⟨γ, h0, h1, hint, hder⟩ := h
  have hd := hasDerivAt_coeffs P hint hder
  have h00 : ∀ i k, coeffs (γ 0) i k = cubic i k := by simp [h0, coeffs_pureSeries]
  have low : ∀ t k, k < 3 → coeffs (γ t) 0 k = 0 := fun t k hk => (coeffs_low (hint t)).2 k hk
  have c3 : ∀ t, coeffs (γ t) 0 3 = 6 := fun t => by
    rw [coeffs_zero_const low (hd 0) 3 (fun k hk => by simp [h00, cubic]; omega) 3 (by omega) t,
      h00]
    simp [cubic]
  have hv : ∀ t, HasDerivAt (fun t => coeffs (γ t) 1 1) (3 * P (origin 2) fun _ => 0) t := by
    intro t
    convert hd 1 1 one_pos t using 1
    simp only [pureVelocity, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, show 2 + 1 = 3 from rfl, c3]
    · ring
    all_goals
      intro p' _
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      first
        | (rw [low t (1 + p'.1.1) (by omega)]; ring)
        | (rw [low t (1 + p'.1.2) (by omega)]; ring)
  rw [← h1, eq_linear hv]
  simp [h00, cubic]

/-- Every flow of `φ⁵` has the second derivative `15 p²` in order `ħ²`. -/
theorem isRGFlow_quintic_value {P : Kernel doubleBundle 2} {B : Series doubleBundle}
    (h : IsRGFlow P (pureSeries fun i k => if i = 0 ∧ k = 5 then 120 else 0) B) :
    coeffs B 2 1 = 15 * (P (origin 2) fun _ => 0) ^ 2 := by
  obtain ⟨γ, h0, h1, hint, hder⟩ := h
  set p := P (origin 2) fun _ => 0
  have hd := hasDerivAt_coeffs P hint hder
  let f := fun t => coeffs (γ t)
  have h00 : ∀ i k, f 0 i k = if i = 0 ∧ k = 5 then (120 : ℝ) else 0 := by
    simp [f, h0, coeffs_pureSeries]
  have low := fun t => (coeffs_low (hint t)).2
  have c : ∀ k < 6, ∀ t, f t 0 k = f 0 0 k := coeffs_zero_const low (hd 0) 5
    fun k hk => (h00 0 k).trans (if_neg (by omega))
  have cross : ∀ t m, m ≤ 3 → ∑ p' : antidiagonal m,
      1 / 2 * (crossing p'.1.1 p'.1.2).card * f t 0 (1 + p'.1.1) * f t 1 (1 + p'.1.2) * p = 0 ∧
      ∑ p' : antidiagonal m,
      1 / 2 * (crossing p'.1.1 p'.1.2).card * f t 1 (1 + p'.1.1) * f t 0 (1 + p'.1.2) * p = 0 :=
    fun t m hm => ⟨Finset.sum_eq_zero fun p' _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      rw [c (1 + p'.1.1) (by omega) t, h00, if_neg (by omega)]; ring,
    Finset.sum_eq_zero fun p' _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      rw [c (1 + p'.1.2) (by omega) t, h00, if_neg (by omega)]; ring⟩
  have e1 : ∀ m, 0 < m → m ≤ 3 → ∀ t, f t 1 m = t * (1 / 2 * f 0 0 (2 + m) * p) := fun m h' hm t => by
    have := eq_initial (f := fun t => f t 1 m - t * (1 / 2 * f 0 0 (2 + m) * p)) (fun s => by
      refine ((hd 1 m h' s).sub
        ((hasDerivAt_id s).mul_const (1 / 2 * f 0 0 (2 + m) * p))).congr_deriv ?_
      simp only [pureVelocity, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, zero_add]
      erw [(cross s m hm).1, (cross s m hm).2]
      have := c (2 + m) (by omega) s
      simp only [f, p] at this ⊢
      rw [this]
      ring) t
    simp [h00] at this ⊢
    linarith
  have := eq_initial (f := fun t => f t 2 1 - 15 * p ^ 2 * t ^ 2) (fun s => by
    refine ((hd 2 1 one_pos s).sub ((hasDerivAt_pow 2 s).const_mul (15 * p ^ 2))).congr_deriv ?_
    simp only [pureVelocity, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · have := e1 3 three_pos le_rfl s
      simp only [f, p] at this h00 ⊢
      rw [this, h00]
      norm_num
      ring
    all_goals
      intro p' _
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      first
        | (rw [low s (1 + p'.1.1) (by omega)]; ring)
        | (rw [low s (1 + p'.1.2) (by omega)]; ring)
        | (show _ * f s 1 (1 + p'.1.1) * f s 1 (1 + p'.1.2) * p = 0
           rw [e1 (1 + p'.1.1) (by omega) (by omega), h00, if_neg (by omega)]; ring)) 1
  simp [f, h1] at this
  rw [show coeffs (γ 0) 2 1 = 0 from (h00 2 1).trans (if_neg (by omega))] at this
  linarith

/-- There are `2 (k + l)! / (k! l!)` crossings. -/
theorem card_crossing_mul (k l : ℕ) :
    ((crossing k l).card : ℝ) * (k.factorial * l.factorial) = 2 * (k + l).factorial := by
  classical
  let g : Fin (1 + k + (1 + l)) → Fin (1 + k + (1 + l)) → ℝ := crossWeight (1 + k)
  let S := fun a b => ∑ ρ : Equiv.Perm (Fin (1 + k + (1 + l))), g (ρ a) (ρ b)
  have hS : ∀ a b c d, a ≠ b → c ≠ d → S a b = S c d := fun a b c d hab hcd => by
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (1 + k + (1 + l))), σ a = c ∧ σ b = d := by
      refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hcd]
        exact fun h => hab ((Equiv.swap a c).injective ((Equiv.swap_apply_left a c).trans h))
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [← hσ.1, ← hσ.2]
    exact (Equiv.sum_comp (Equiv.mulRight σ) fun ρ => g (ρ a) (ρ b)).symm
  let a₀ : Fin (1 + k + (1 + l)) := ⟨0, by omega⟩
  let b₀ : Fin (1 + k + (1 + l)) := ⟨1, by omega⟩
  have h₁ : ∑ a, ∑ b, S a b = (k + l + 2) * (k + l + 1) * S a₀ b₀ := by
    have h : ∀ a, ∑ b, S a b = (k + l + 1) * S a₀ b₀ := fun a => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        Finset.sum_congr rfl fun b hb => hS a b a₀ b₀ (Finset.ne_of_mem_erase hb).symm (by
          simp [a₀, b₀])]
      simp [S, g, crossWeight]
      left
      ring
    simp only [h]
    simp
    ring
  have h₂ : ∑ a, ∑ b, S a b = (k + l + 2).factorial * (2 * ((1 + k) * (1 + l))) := by
    have h : ∑ a, ∑ b, S a b = ∑ ρ : Equiv.Perm (Fin (1 + k + (1 + l))), ∑ i, ∑ j, g i j := by
      simp only [S]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => (Finset.sum_congr rfl fun a _ =>
        Equiv.sum_comp ρ (g (ρ a))).trans (Equiv.sum_comp ρ fun i => ∑ j, g i j)
    have h' := sum_crossWeight (k := 1 + k) (l := 1 + l) fun _ _ => 1
    simp only [mul_one] at h'
    rw [h, h']
    simp [Fintype.card_perm, show 1 + k + (1 + l) = k + l + 2 by omega]
    ring
  have h₃ : ((crossing k l).card : ℝ) =
      (((1 + k).factorial * (1 + l).factorial : ℕ) : ℝ)⁻¹ * S a₀ b₀ := by
    rw [← sum_shuffles_eq_inv_mul (fun ρ => g (ρ a₀) (ρ b₀)) fun σ τ ρ => by
      simp only [g, crossWeight, Equiv.Perm.mul_apply, val_blockPerm_lt]]
    simp only [crossing, g, crossWeight, Finset.natCast_card_filter]
    rfl
  rw [h₃, show (1 + k).factorial = (k + 1) * k.factorial by rw [add_comm, Nat.factorial_succ],
    show (1 + l).factorial = (l + 1) * l.factorial by rw [add_comm, Nat.factorial_succ]]
  rw [h₁, Nat.factorial_succ, Nat.factorial_succ] at h₂
  push_cast at h₂ ⊢
  have h₄ : S a₀ b₀ = 2 * ((1 + k) * (1 + l)) * (k + l).factorial := by
    have h : ((k : ℝ) + l + 2) * (k + l + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ h (by linear_combination h₂)
  have := Nat.cast_ne_zero (R := ℝ).2 k.factorial_ne_zero
  have := Nat.cast_ne_zero (R := ℝ).2 l.factorial_ne_zero
  rw [h₄]
  field_simp
  ring

/-- The coefficients of `ħ log (1 + x φ)`. -/
def logarithm (x : ℝ) (i k : ℕ) : ℝ :=
  if i = 1 ∧ 0 < k then (-1) ^ (k + 1) * (k - 1).factorial * x ^ k else 0

theorem pureVelocity_logarithm (p x : ℝ) (i m : ℕ) : pureVelocity p (logarithm x) i m = 0 := by
  unfold pureVelocity
  rcases i with _ | _ | _ | i
  · simp [logarithm]
  · simp [logarithm, Finset.Nat.sum_antidiagonal_succ]
  · have h : ∀ q : antidiagonal m, 1 / 2 * ((crossing q.1.1 q.1.2).card : ℝ) *
        logarithm x 1 (1 + q.1.1) * logarithm x 1 (1 + q.1.2) * p =
          (-1) ^ m * m.factorial * x ^ (m + 2) * p := by
      rintro ⟨⟨a, b⟩, hab⟩
      obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have h := card_crossing_mul a b
      simp only [logarithm, true_and, if_pos (show 0 < 1 + a by omega),
        if_pos (show 0 < 1 + b by omega), Nat.add_sub_cancel_left]
      linear_combination (1 / 2 * (-1) ^ (a + b) * x ^ (a + b + 2) * p) * h
    have h0 : ∀ k, logarithm x 0 k = 0 ∧ logarithm x 2 k = 0 := by simp [logarithm]
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add, h0, h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [logarithm, true_and, if_pos (show 0 < 2 + m by omega), Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
      show 2 + m - 1 = m + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  · rw [Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r _ => ?_]
    · simp [logarithm]
    · have hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have h : q.1 ≠ 1 ∨ q.2 ≠ 1 := by omega
      rcases h with h | h <;> simp [logarithm, h]

/-- `W(P, ħ log (1 + x φ)) = ħ log (1 + x φ)`, as `∂_P` kills `exp (A / ħ) = 1 + x φ`: the trees
cancel the loops. -/
theorem isRGFlow_logarithm (P : Kernel doubleBundle 2) (x : ℝ) :
    IsRGFlow P (pureSeries (logarithm x)) (pureSeries (logarithm x)) := by
  refine ⟨fun _ => pureSeries (logarithm x), rfl, rfl, fun _ => isInteraction_pureSeries _
    (fun i => by simp [logarithm]) fun k _ => by simp [logarithm], fun i m hm w _ t => ?_⟩
  rw [velocity_pureSeries, pureVelocity_logarithm, zero_mul]
  exact hasDerivAt_const t _

/-- A flow with a propagator moves `φ³`. -/
theorem not_isRGFlow_cubic_self :
    ¬IsRGFlow (word (fun _ => 0) : Kernel doubleBundle 2) (pureSeries cubic) (pureSeries cubic) := by
  intro h
  have := isRGFlow_cubic_value h
  simp [coeffs_pureSeries, cubic, word] at this

/-- Without propagator nothing flows. -/
theorem isRGFlow_self {P : Kernel doubleBundle 2} (hP : P (origin 2) (fun _ => 0) = 0)
    {A : Series doubleBundle} (hA : IsInteraction A) : IsRGFlow P A A := by
  refine ⟨fun _ => A, rfl, rfl, fun _ => hA, fun i m _ w _ t => ?_⟩
  rw [eq_pureSeries hA, velocity_pureSeries, hP, show pureVelocity 0 (coeffs A) i m = 0 by
    unfold pureVelocity
    cases i <;> simp, zero_mul]
  exact hasDerivAt_const t _

/-- `ħ φ²` is an interaction, `φ²` and the constant `ħ` are not, nor is the antifield. -/
theorem isInteraction_values :
    IsInteraction (pureSeries cubic) ∧ IsInteraction (pureSeries (geometric 1)) ∧
      ¬IsInteraction (pureSeries fun i k => if i = 0 ∧ k = 2 then 2 else 0) ∧
      ¬IsInteraction (pureSeries fun i k => if i = 1 ∧ k = 0 then 1 else 0) ∧
      ¬IsInteraction (fun i => if i = 1 then coordJet 1 else 0 : Series doubleBundle) := by
  refine ⟨isInteraction_pureSeries _ (fun i => by simp [cubic]) (fun k hk => by simp [cubic]; omega),
    isInteraction_geometric 1, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [coeffs_pureSeries] using (coeffs_low h).2 2 (by omega)
  · simpa [coeffs_pureSeries] using (coeffs_low h).1 1
  · have := h.isOfDegree 1 1 (word fun _ => 1) (isTestKernel _)
      (fun x α hα => if_neg fun hh => by simp [FieldBundle.wordDegree, hh] at hα)
    simp [word, coordJet, ofCoeff] at this

theorem hasCompactSupport_point {V : Type*} [Zero V] (f : Pt → V) : HasCompactSupport f :=
  (Set.toFinite (Set.univ : Set Pt)).isCompact.of_isClosed_subset (isClosed_tsupport _)
    (Set.subset_univ _)

/-- On the point the formal transpose of a matrix is the transposed matrix. -/
theorem transpose_matOp (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Pt → Fin 2 → ℝ) :
    transpose volume (matOp (deg := ![0, 1]) A) u = matOp (deg := ![0, 1]) Aᵀ u := by
  have hex : IsTranspose volume (matOp (deg := ![0, 1]) A) (matOp (deg := ![0, 1]) Aᵀ) :=
    ⟨⟨0, isDiffOpOfOrder_matOp _ 0⟩, fun u v _ _ _ _ => by
      rw [integral_point, integral_point]
      simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring⟩
  have hsp : IsTranspose volume (matOp (deg := ![0, 1]) A)
      (transpose volume (matOp (deg := ![0, 1]) A)) :=
    Classical.epsilon_spec (p := IsTranspose volume (matOp (deg := ![0, 1]) A)) ⟨_, hex⟩
  funext x a
  obtain rfl : x = 0 := Subsingleton.elim _ _
  have e1 := hsp.2 (fun _ => Pi.single a 1) u (contMDiff_point _) (hasCompactSupport_point _)
    (contMDiff_point _) (hasCompactSupport_point _)
  have e2 := hex.2 (fun _ => Pi.single a 1) u (contMDiff_point _) (hasCompactSupport_point _)
    (contMDiff_point _) (hasCompactSupport_point _)
  rw [integral_point, integral_point] at e1 e2
  have := e1.symm.trans e2
  simp [Pi.single_apply, ite_mul] at this
  simpa using this

/-- The gauge fixing takes the antifield to `g` times the field. -/
def gMat (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, g; 0, 0]

/-- The free theory with `S = q φ² / 2`. -/
abbrev free (q : ℝ) : ClassicalTheory 0 Pt where
  toPairedBundle := pointFields
  differential := matOp (qMat q)
  isEllipticComplex := (phiCubed q).isEllipticComplex
  pairing_differential := (phiCubed q).pairing_differential
  interaction := fun k => pure k 0
  interaction_eq_zero k _ := pure_zero k
  isDistribution_interaction _ := isDistribution_ofCoeff _
  isSymmetric_interaction _ := isSymmetric_pure _ _
  isOfDegree_interaction _ := isOfDegree_pure _ _
  isLocalFunctional_interaction k := isLocalFunctional_ofCoeff (pureCoeff 0)
  master_equation m w _ := by
    have h : (fun k => pure k 0 : Jet doubleBundle) = fun k => ofCoeff fun α =>
        0 * powCoeff 3 k α := by
      funext k s; simp [pure_apply, ofCoeff]
    have hc : ∀ {a b : ℕ}, crossId volume (fun _ => omegaInv) (pure (1 + a) 0) (pure (1 + b) 0)
        = (0 : Functional doubleBundle (a + b)) := by
      intro a b; funext v; simp [crossId, pure_apply]
    show opDerivation _ (pure m 0) w +
      _ * bracketId volume (fun _ => omegaInv) (fun k => pure k 0) (fun k => pure k 0) m w = 0
    simp [opDerivation, pure_apply, bracketId, hc, castFunctional]

theorem isFieldOperator_gMat (g : ℝ) :
    IsFieldOperator (-1) (matOp (deg := ![0, 1]) (gMat g)) :=
  isFieldOperator_matOp _ (-1) fun a c h => by
    fin_cases a <;> fin_cases c <;> simp [gMat] at h ⊢

theorem pairing_gMat (g : ℝ) (p : ℤ) (u v : Pt → Fin 2 → ℝ)
    (hu : ∀ x a, doubleBundle.degree a ≠ p → u x a = 0) :
    pairingIntegral (E := doubleBundle) volume (fun _ => omega) (matOp (deg := ![0, 1]) (gMat g) u)
        v =
      (-1 : ℝ) ^ p * pairingIntegral (E := doubleBundle) volume (fun _ => omega) u
        (matOp (deg := ![0, 1]) (gMat g) v) := by
  simp only [pairingIntegral, integral_point]
  by_cases hp : p = 1
  · subst hp
    have h0 : u 0 (0 : Fin 2) = 0 := hu 0 (0 : Fin 2) (by simp)
    simp [omega, matOp, gMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h0]
    ring
  · have h1 : u 0 (1 : Fin 2) = 0 := hu 0 (1 : Fin 2) (by simpa using Ne.symm hp)
    simp [omega, matOp, gMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h1]

theorem isGeneralisedLaplacian_point (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : (A * B + B * A) 0 1 = 0) (h10 : (A * B + B * A) 1 0 = 0) :
    IsGeneralisedLaplacian (E := doubleBundle)
      fun u => matOp (deg := ![0, 1]) A (matOp (deg := ![0, 1]) B u) +
        matOp (deg := ![0, 1]) B (matOp (deg := ![0, 1]) A u) := by
  have h : (fun u => matOp (deg := ![0, 1]) A (matOp (deg := ![0, 1]) B u) +
      matOp (deg := ![0, 1]) B (matOp (deg := ![0, 1]) A u)) =
      matOp (deg := ![0, 1]) (A * B + B * A) := by
    funext u x
    simp only [matOp, Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [h]
  refine ⟨isFieldOperator_matOp _ 0 fun a c hac => ?_, isDiffOpOfOrder_matOp _ 2,
    fun x => ⟨0, fun y hy => absurd ?_ hy, fun f _ v => ?_⟩⟩
  · fin_cases a <;> fin_cases c <;> first | exact absurd h01 hac | exact absurd h10 hac | simp
  · refine ContinuousLinearMap.ext fun (z : Pt) => ?_
    rw [Subsingleton.elim z 0]
    exact y.map_zero
  · show iteratedCommutator [f, f] _ _ x = _
    rw [iteratedCommutator_matOp]
    simp
    exact Or.inl rfl

/-- A gauge fixing of a theory on the point with the differential of `qMat`. -/
abbrev gaugeFree (q g : ℝ) : GaugeFixing (free q) where
  op := matOp (gMat g)
  isFieldOperator := isFieldOperator_gMat g
  op_op u _ := by
    funext x
    simp only [matOp, gMat, Matrix.mulVec_mulVec]
    rw [show (!![0, g; 0, 0] * !![0, g; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]]
    exact Matrix.zero_mulVec _
  pairing_op p u v _ _ _ _ hu := pairing_gMat g p u v hu
  isGeneralisedLaplacian := isGeneralisedLaplacian_point _ _
    (by simp [gMat, qMat]) (by simp [gMat, qMat])

/-- The gauge fixing of the interacting theory by the zero operator. -/
abbrev gaugeCubed (q : ℝ) : GaugeFixing (phiCubed q) where
  op := matOp (gMat 0)
  isFieldOperator := isFieldOperator_gMat 0
  op_op := (gaugeFree q 0).op_op
  pairing_op p u v _ _ _ _ hu := pairing_gMat 0 p u v hu
  isGeneralisedLaplacian := isGeneralisedLaplacian_point _ _
    (by simp [gMat, qMat]) (by simp [gMat, qMat])

/-- The coefficient of the two mixed words. -/
def mixed (c : ℝ) : Functional doubleBundle 2 :=
  ofCoeff fun α => if α = ![0, 1] ∨ α = ![1, 0] then c else 0

theorem sum_word_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem mixed_apply (c : ℝ) (s : Kernel doubleBundle 2) :
    mixed c s = c * (s (origin 2) ![0, 1] + s (origin 2) ![1, 0]) := by
  simp only [mixed, ofCoeff]
  rw [sum_word_two]
  simp [mul_add]

/-- The sum over the two places of a matrix that exchanges field and antifield. -/
theorem mixed_applyAt (c a b : ℝ) (s : Kernel doubleBundle 2) :
    ∑ i, mixed c (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) !![0, a; b, 0])) i s) =
      2 * c * a * s (origin 2) ![0, 0] := by
  rw [Fin.sum_univ_two]
  simp only [mixed_apply, applyAt, transpose_matOp]
  simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_filter,
    Matrix.transpose_apply]
  rw [show Function.update (![0, 1] : Fin 2 → Fin 2) 0 1 = ![1, 1] by decide,
    show Function.update (![1, 0] : Fin 2 → Fin 2) 1 1 = ![1, 1] by decide,
    show Function.update (![1, 0] : Fin 2 → Fin 2) 0 0 = ![0, 0] by decide,
    show Function.update (![0, 1] : Fin 2 → Fin 2) 1 0 = ![0, 0] by decide]
  ring

/-- The coevaluation as a kernel, times `c`. -/
def oddKernel (c : ℝ) : Kernel doubleBundle 2 :=
  fun _ α => if α = ![0, 1] ∨ α = ![1, 0] then c else 0

/-- The kernel on two fields. -/
def evenKernel (c : ℝ) : Kernel doubleBundle 2 := fun _ α => if α = fun _ => 0 then c else 0

theorem diagonalIntegral_omegaInv (t : Kernel doubleBundle 2) :
    diagonalIntegral volume (fun _ => omegaInv) t =
      -(t (origin 2) ![0, 1] + t (origin 2) ![1, 0]) := by
  rw [diagonalIntegral, integral_point]
  simp [omegaInv, Fin.sum_univ_two, Subsingleton.elim (![(0 : Pt), 0] : Fin 2 → Pt) (origin 2)]
  ring

theorem kernelIntegral_point (K t : Kernel doubleBundle 2) :
    kernelIntegral volume K t = ∑ α : Fin 2 → Fin 2, K (origin 2) α * t (origin 2) α := by
  rw [kernelIntegral, integral_point, integral_point,
    Subsingleton.elim (![(0 : Pt), 0] : Fin 2 → Pt) (origin 2)]

theorem isSymmetric_mixed (c : ℝ) : IsSymmetric (mixed c) := by
  intro π s _
  have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
  rcases hπ with rfl | rfl
  · rw [mixed_apply, mixed_apply]
    simp [reindex, koszulSign]
  · rw [mixed_apply, mixed_apply]
    simp [reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def]
    exact Or.inl (add_comm _ _)

/-- Every multiple of the mixed coefficient is a parametrix of the free theory. -/
theorem isParametrix_mixed (q g c : ℝ) : IsParametrix (gaugeFree q g) (mixed c) where
  isDistribution := isDistribution_ofCoeff _
  isSymmetric := isSymmetric_mixed c
  isOfDegree s _ hs := by
    rw [mixed_apply, hs _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two]),
      hs _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two])]
    simp
  hasProperSupport := hasProperSupport_ofCoeff _
  closed t _ := by
    show ∑ i, mixed c (applyAt 1 (transpose volume (matOp (qMat q))) i t) = 0
    rw [qMat, mixed_applyAt]
    ring
  exists_smooth := by
    have hD : ∀ u, (gaugeFree q g).laplacian u = matOp (deg := ![0, 1]) ((q * g) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u := by
      intro u
      funext x a
      simp [GaugeFixing.laplacian, matOp, qMat, gMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases a <;> simp [Matrix.one_apply] <;> ring
    refine ⟨fun _ α => if α = ![0, 1] ∨ α = ![1, 0] then c * (q * g) + 1 else 0,
      contMDiff_pow _, fun t _ => ?_⟩
    show mixed c (applyAt 0 (transpose (free q).density (gaugeFree q g).laplacian) 0 t) -
      diagonalIntegral (free q).density (free q).coevaluation t = _
    rw [show (gaugeFree q g).laplacian = matOp (deg := ![0, 1]) ((q * g) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) from funext hD,
      kernelIntegral_point, sum_word_two, diagonalIntegral_omegaInv]
    simp [mixed_apply, applyAt, transpose_matOp, matOp, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
    rw [show Function.update (![0, 1] : Fin 2 → Fin 2) 0 0 = ![0, 1] by decide,
      show Function.update (![1, 0] : Fin 2 → Fin 2) 0 1 = ![1, 0] by decide]
    ring

/-- The parametrix with coefficient `c`. -/
def param (q g c : ℝ) : Parametrix (gaugeFree q g) := ⟨mixed c, isParametrix_mixed q g c⟩

/-- A parametrix of a theory on the point is the mixed coefficient of its value. -/
theorem parametrix_eq {F : Functional doubleBundle 2} (hF : IsDistribution F) (hs : IsSymmetric F)
    (hd : IsOfDegree F (-1)) : F = mixed (F (word ![0, 1])) := by
  funext s
  have h10 : F (word ![1, 0]) = F (word ![0, 1]) := by
    rw [← hs (Equiv.swap 0 1) (word ![1, 0]) (isTestKernel _)]
    congr 1
    funext x α
    simp [reindex, word, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def, Function.comp_def,
      funext_iff, Fin.forall_fin_two]
    by_cases h : α 0 = 0 ∧ α 1 = 1
    · simp [h.1, h.2]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]
  have hr : F (s - (s (origin 2) ![0, 1]) • word ![0, 1] - (s (origin 2) ![1, 0]) • word ![1, 0])
      = 0 := by
    refine hd _ (isTestKernel _) fun x α hα => ?_
    have hz : α = ![0, 1] ∨ α = ![1, 0] := by
      revert hα
      simp [FieldBundle.wordDegree, Fin.sum_univ_two]
      revert α
      decide
    rw [Subsingleton.elim x (origin 2)]
    rcases hz with rfl | rfl <;> simp [word]
  set a := s (origin 2) ![0, 1] • word ![0, 1]
  set b := s (origin 2) ![1, 0] • word ![1, 0]
  have e1 := hF.map_add (s - a - b) b (isAdmissible _ _) (isAdmissible _ _)
  have e2 := hF.map_add (s - a) a (isAdmissible _ _) (isAdmissible _ _)
  rw [sub_add_cancel, hr, zero_add] at e1
  rw [sub_add_cancel, e1, hF.map_smul _ _ (isAdmissible _ _),
    hF.map_smul _ _ (isAdmissible _ _)] at e2
  rw [e2, mixed_apply, h10]
  ring

/-- The scale of a parametrix: the value of its propagator on two fields. -/
def scale {q g : ℝ} (Φ : Parametrix (gaugeFree q g)) : ℝ := g * Φ.1 (word ![0, 1])

theorem propagator_eq {q g : ℝ} (Φ : Parametrix (gaugeFree q g)) (t : Kernel doubleBundle 2) :
    propagator Φ t = scale Φ * t (origin 2) fun _ => 0 := by
  rw [propagator, parametrix_eq Φ.2.isDistribution Φ.2.isSymmetric Φ.2.isOfDegree]
  show 1 / 2 * ∑ i, mixed _ (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) (gMat g))) i t) = _
  rw [gMat, mixed_applyAt, scale, show (![0, 0] : Fin 2 → Fin 2) = fun _ => 0 by decide]
  ring

theorem scale_param (q g c : ℝ) : scale (param q g c) = g * c := by
  simp [scale, param, mixed_apply, word]

/-- The smooth propagator between two scales. -/
theorem isPropagatorDifference_eq {q g : ℝ} {Φ Ψ : Parametrix (gaugeFree q g)}
    {P : Kernel doubleBundle 2} (h : IsPropagatorDifference Φ Ψ P) :
    (P (origin 2) fun _ => 0) = scale Ψ - scale Φ := by
  have := h.2 (word fun _ => 0) (isTestKernel _)
  rw [propagator_eq, propagator_eq] at this
  change _ = kernelIntegral volume P _ at this
  rw [kernelIntegral_point] at this
  simp [word] at this
  exact this.symm

theorem isPropagatorDifference_evenKernel {q g : ℝ} (Φ Ψ : Parametrix (gaugeFree q g)) :
    IsPropagatorDifference Φ Ψ (evenKernel (scale Ψ - scale Φ)) := by
  refine ⟨contMDiff_pow _, fun t _ => ?_⟩
  rw [propagator_eq, propagator_eq]
  show _ = kernelIntegral volume _ t
  rw [kernelIntegral_point]
  simp [evenKernel, sub_mul]

/-- The regularised kernel at a scale: `-1 - q` times the propagator, off the diagonal. -/
theorem isRegularisedKernel_oddKernel {q g : ℝ} (Φ : Parametrix (gaugeFree q g)) :
    IsRegularisedKernel Φ (oddKernel (-1 - q * scale Φ)) := by
  refine ⟨contMDiff_pow _, fun t _ => ?_⟩
  show diagonalIntegral volume (fun _ => omegaInv) t -
    ∑ j, propagator Φ (applyAt 1 (transpose volume (matOp (qMat q))) j t) =
      kernelIntegral volume _ t
  rw [kernelIntegral_point, sum_word_two, diagonalIntegral_omegaInv, Fin.sum_univ_two]
  simp [propagator_eq, applyAt, transpose_matOp, matOp, qMat, oddKernel, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  rw [show Function.update (fun _ => 0 : Fin 2 → Fin 2) 0 1 = ![1, 0] by decide,
    show Function.update (fun _ => 0 : Fin 2 → Fin 2) 1 1 = ![0, 1] by decide]
  ring

/-- It is the only one. -/
theorem isRegularisedKernel_eq {q g : ℝ} {Φ : Parametrix (gaugeFree q g)}
    {K : Kernel doubleBundle 2} (h : IsRegularisedKernel Φ K) :
    K = oddKernel (-1 - q * scale Φ) := by
  funext x α
  obtain rfl := Subsingleton.elim x (origin 2)
  have h1 := h.2 (word α) (isTestKernel _)
  have h2 := (isRegularisedKernel_oddKernel Φ).2 (word α) (isTestKernel _)
  have := h1.symm.trans h2
  change kernelIntegral volume _ _ = kernelIntegral volume _ _ at this
  rw [kernelIntegral_point, kernelIntegral_point] at this
  simpa [word] using this

theorem oddKernel_zero_word (c : ℝ) : oddKernel c (origin 2) (fun _ => 0) = 0 :=
  if_neg (by decide)

theorem opDerivation_pure (q : ℝ) {m : ℕ} (a : ℝ) (w : Kernel doubleBundle m) :
    opDerivation (matOp (qMat q)) (pure m a) w = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pure_apply]
  simp [applyAt, matOp, qMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem bvLaplacian_pure {K : Kernel doubleBundle 2} (hK : K (origin 2) (fun _ => 0) = 0) {m : ℕ}
    (a : ℝ) (w : Kernel doubleBundle m) : bvLaplacian K (pure (2 + m) a) w = 0 := by
  simp [bvLaplacian, contract_pure, hK, pure_apply]

theorem regularisedBracket_pure {K : Kernel doubleBundle 2} (hK : K (origin 2) (fun _ => 0) = 0)
    (f h : ℕ → ℕ → ℝ) (i m : ℕ) (w : Kernel doubleBundle m) :
    regularisedBracket K (pureSeries f) (pureSeries h) i m w = 0 := by
  simp [regularisedBracket, seriesCross_pureSeries, hK, pure_apply]

/-- On the point every functional lies in every neighbourhood of the diagonal. -/
theorem subset_diagonalNhd {k : ℕ} {W : Set (Fin k → Pt)} (hW : IsDiagonalNhd W)
    (S : Set (Fin k → Pt)) : S ⊆ W := fun x _ => by
  rw [show x = fun _ => 0 from Subsingleton.elim _ _]
  exact hW.2 0

theorem hasDiffOp_zero {r : ℕ} {L : (Pt → Fin 2 → ℝ) → Pt → ℝ} (hL : IsDiffOpOfOrder (𝓡 0) r L) :
    L (0 : Pt → Fin 2 → ℝ) = 0 := by
  simpa using hL.map_smul 0 0 (contMDiff_point _)

/-- A constant sequence without propagator tends to zero. -/
theorem tendsToZero_const (q g : ℝ) :
    TendsToZero (fun _ => param q g 0 : ℕ → Parametrix (gaugeFree q g)) ∧
      PropagatorsTendToZero (fun _ => param q g 0 : ℕ → Parametrix (gaugeFree q g)) := by
  refine ⟨fun W K hW _ => Filter.Eventually.of_forall fun _ => subset_diagonalNhd hW _,
    fun u _ _ => ⟨fun _ => 0, fun _ => contMDiff_point _, fun j u' _ _ => ?_,
      fun r L hL C _ => ?_⟩⟩
  · rw [propagator_eq, scale_param]
    show _ = ∫ x, _
    rw [integral_point]
    simp
  · show TendstoUniformlyOn (fun _ : ℕ => L (0 : Pt → Fin 2 → ℝ)) 0 atTop C
    rw [hasDiffOp_zero hL, Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Filter.Eventually.of_forall fun _ _ _ => by simpa using hε

/-- Scales tending to zero give parametrices tending to zero. -/
theorem tendsToZero_param (q g : ℝ) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendsToZero (fun j => param q g (c j)) ∧ PropagatorsTendToZero (fun j => param q g (c j)) := by
  refine ⟨fun W K hW _ => Filter.Eventually.of_forall fun _ => subset_diagonalNhd hW _,
    fun u _ _ => ⟨fun j => c j • fun _ => Pi.single 0 (g * u 0 0), fun _ => contMDiff_point _,
      fun j u' _ _ => ?_, fun r L hL C _ => ?_⟩⟩
  · rw [propagator_eq, scale_param]
    show _ = ∫ x, _
    rw [integral_point]
    simp [pairKernel, origin, Fin.sum_univ_two]
    ring
  · simp only [hL.map_smul _ _ (contMDiff_point _)]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := (hc.smul_const (L (fun _ => Pi.single 0 (g * u 0 0)) 0))
    rw [zero_smul, Metric.tendsto_nhds] at h
    filter_upwards [h ε hε] with j hj x _
    rw [Subsingleton.elim x 0, dist_comm]
    exact hj

/-- Along parametrices tending to zero the scales tend to zero. -/
theorem tendsto_scale {q g : ℝ} {Φ : ℕ → Parametrix (gaugeFree q g)} (h : PropagatorsTendToZero Φ) :
    Tendsto (fun j => scale (Φ j)) atTop (𝓝 0) := by
  obtain ⟨v, -, hv, hlim⟩ := h (fun _ => Pi.single 0 1) (contMDiff_point _)
    (hasCompactSupport_point _)
  have e : ∀ j, scale (Φ j) = v j 0 0 := fun j => by
    have := hv j (fun _ => Pi.single 0 1) (contMDiff_point _) (hasCompactSupport_point _)
    rw [propagator_eq] at this
    change _ = ∫ x, _ at this
    rw [integral_point] at this
    simpa [pairKernel, origin, Fin.sum_univ_two] using this
  have hL : IsDiffOpOfOrder (𝓡 0) 0 (fun (u : Pt → Fin 2 → ℝ) x => u x 0) :=
    ⟨fun u _ => contMDiff_point _, fun u v _ _ => rfl, fun c u _ => rfl,
      fun fs hl _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
        funext x
        simp [iteratedCommutator, commutator]⟩
  have := (hlim 0 _ hL {0} isCompact_singleton).tendsto_at (Set.mem_singleton 0)
  simpa [e] using this

/-- The quantisation of the free theory with the running term `ħ φ² / (1 - 2 ħ s)`, `s` the
scale of the parametrix. -/
def runningMass (q g : ℝ) : Quantisation (gaugeFree q g) where
  interaction Φ := pureSeries (geometric (scale Φ))
  isInteraction _ := isInteraction_geometric _
  exists_firstDerivative _ _ _ := ⟨_, isFirstDerivative_derivCoeff _⟩
  isRGFlow Φ Ψ P hP := by
    have := isRGFlow_geometric P (scale Φ)
    rwa [isPropagatorDifference_eq hP, add_sub_cancel] at this
  master_equation Φ K hK i m _ w _ := by
    have h0 : K (origin 2) (fun _ => 0) = 0 := by
      rw [isRegularisedKernel_eq hK, oddKernel_zero_word]
    show opDerivation (matOp (qMat q)) (pure m _) w + _ + _ = 0
    rw [opDerivation_pure, regularisedBracket_pure h0]
    cases i <;> simp [hbarShift, pureSeries, bvLaplacian_pure h0]
  locality _ _ W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
    fun _ _ => subset_diagonalNhd hW _⟩
  tendsto_interaction Φ _ _ k w _ := by
    show Tendsto (fun j => pure k (geometric _ 0 k) w) atTop (𝓝 (pure k 0 w))
    simp [geometric]

/-- The running term is a quantisation. -/
theorem exists_runningMass :
    ∃ I : Quantisation (gaugeFree 0 1), ∀ Φ, I.interaction Φ = pureSeries (geometric (scale Φ)) :=
  ⟨runningMass 0 1, fun _ => rfl⟩

/-- A term `ħ φ²` that does not run is no quantisation when the propagators are not zero. -/
theorem not_constantMass :
    ¬∃ I : Quantisation (gaugeFree 0 1), ∀ Φ, I.interaction Φ = pureSeries (geometric 0) := by
  rintro ⟨I, hI⟩
  have h := I.isRGFlow (param 0 1 0) (param 0 1 1) _
    (isPropagatorDifference_evenKernel (param 0 1 0) (param 0 1 1))
  rw [hI, hI] at h
  have := isRGFlow_geometric_value h
  simp [coeffs_pureSeries, geometric, scale_param, evenKernel] at this

/-- The coefficients of `φ³ + ħ a φ`. -/
def corrected (a : ℝ) (i k : ℕ) : ℝ :=
  if i = 0 ∧ k = 3 then 6 else if i = 1 ∧ k = 1 then a else 0

theorem powJet_three (k : ℕ) : powJet 3 k = pure k (corrected 0 0 k) := by
  refine congrArg ofCoeff (funext fun α => ?_)
  by_cases hk : k = 3 <;> by_cases hα : ∀ i, α i = 0 <;>
    simp [powCoeff, pureCoeff, corrected, hk, hα, Nat.factorial]

theorem isParametrix_cubed (q c : ℝ) : IsParametrix (gaugeCubed q) (mixed c) :=
  have h := isParametrix_mixed q 0 c
  ⟨h.isDistribution, h.isSymmetric, h.isOfDegree, h.hasProperSupport, h.closed, h.exists_smooth⟩

/-- A parametrix of the interacting theory as one of the free theory. -/
def toFree {q : ℝ} (Φ : Parametrix (gaugeCubed q)) : Parametrix (gaugeFree q 0) :=
  ⟨Φ.1, ⟨Φ.2.isDistribution, Φ.2.isSymmetric, Φ.2.isOfDegree, Φ.2.hasProperSupport, Φ.2.closed,
    Φ.2.exists_smooth⟩⟩

theorem propagator_cubed {q : ℝ} (Φ : Parametrix (gaugeCubed q)) (t : Kernel doubleBundle 2) :
    propagator Φ t = 0 := by
  show propagator (toFree Φ) t = 0
  simp [propagator_eq, scale]

theorem propagatorDifference_cubed {q : ℝ} {Φ Ψ : Parametrix (gaugeCubed q)}
    {P : Kernel doubleBundle 2} (h : IsPropagatorDifference Φ Ψ P) :
    P (origin 2) (fun _ => 0) = 0 := by
  rw [isPropagatorDifference_eq (Φ := toFree Φ) (Ψ := toFree Ψ) h]
  simp [scale]

theorem isRegularisedKernel_cubed {q : ℝ} {Φ : Parametrix (gaugeCubed q)}
    {K : Kernel doubleBundle 2} (h : IsRegularisedKernel Φ K) : K = oddKernel (-1) := by
  rw [isRegularisedKernel_eq (Φ := toFree Φ) h]
  simp [scale]

/-- The quantisation `φ³ + ħ a φ` of the theory with the interaction `φ³`. -/
def quantumCubed (q a : ℝ) : Quantisation (gaugeCubed q) where
  interaction _ := pureSeries (corrected a)
  isInteraction _ := isInteraction_pureSeries _ (fun i => by simp [corrected])
    fun k hk => by simp [corrected]; omega
  exists_firstDerivative _ _ _ := ⟨_, isFirstDerivative_derivCoeff _⟩
  isRGFlow Φ Ψ P hP := isRGFlow_self (propagatorDifference_cubed hP)
    (isInteraction_pureSeries _ (fun i => by simp [corrected]) fun k hk => by simp [corrected]; omega)
  master_equation Φ K hK i m _ w _ := by
    have h0 : K (origin 2) (fun _ => 0) = 0 := by
      rw [isRegularisedKernel_cubed hK, oddKernel_zero_word]
    show opDerivation (matOp (qMat q)) (pure m _) w + _ + _ = 0
    rw [opDerivation_pure, regularisedBracket_pure h0]
    cases i <;> simp [hbarShift, pureSeries, bvLaplacian_pure h0]
  locality _ _ W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
    fun _ _ => subset_diagonalNhd hW _⟩
  tendsto_interaction Φ _ _ k w _ := by
    show Tendsto (fun j => pure k (corrected a 0 k) w) atTop (𝓝 (powJet 3 k w))
    rw [powJet_three]
    simp [corrected]

/-- The term of order zero is forced: `φ⁴` does not quantise `φ³`. -/
theorem not_quartic (q : ℝ) :
    ¬∃ I : Quantisation (gaugeCubed q), ∀ Φ,
      I.interaction Φ = pureSeries fun i k => if i = 0 ∧ k = 4 then 24 else 0 := by
  rintro ⟨I, hI⟩
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices (gaugeCubed q)
  have := I.tendsto_interaction Φ hΦ hΦp 3 (word fun _ => 0) (isTestKernel _)
  simp only [hI] at this
  change Tendsto _ _ (𝓝 (powJet 3 3 _)) at this
  simp [powJet_three, pureSeries, pure_apply, word, corrected] at this

/-- The velocity in order `i` and degree `m` sees the coefficients with `3 i' + k < 3 i + m` alone,
as series start in degree three modulo `ħ`. -/
theorem pureVelocity_congr {p : ℝ} {f g : ℕ → ℕ → ℝ} (hf : ∀ k < 3, f 0 k = 0)
    (hg : ∀ k < 3, g 0 k = 0) {i m : ℕ} (h : ∀ j k, 0 < k → 3 * j + k < 3 * i + m → f j k = g j k) :
    pureVelocity p f i m = pureVelocity p g i m := by
  unfold pureVelocity
  congr 1
  · cases i with
    | zero => rfl
    | succ i => simp only [h i (2 + m) (by omega) (by omega)]
  · refine congrArg _ (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r _ => ?_)
    have hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hr := Finset.HasAntidiagonal.mem_antidiagonal.mp r.2
    by_cases h₁ : q.1 = 0 ∧ 1 + r.1.1 < 3
    · simp [h₁.1, hf _ h₁.2, hg _ h₁.2]
    by_cases h₂ : q.2 = 0 ∧ 1 + r.1.2 < 3
    · simp [h₂.1, hf _ h₂.2, hg _ h₂.2]
    rw [h q.1 (1 + r.1.1) (by omega) (by omega), h q.2 (1 + r.1.2) (by omega) (by omega)]

theorem pureVelocity_low {p : ℝ} {f : ℕ → ℕ → ℝ} (hf : ∀ k < 3, f 0 k = 0) {m : ℕ} (hm : m < 3) :
    pureVelocity p f 0 m = 0 := by
  rw [pureVelocity_congr (g := fun _ _ => 0) hf (fun _ _ => rfl) fun j k _ h => ?_]
  · simp [pureVelocity]
  · obtain rfl : j = 0 := by omega
    exact hf k (by omega)

theorem pureVelocity_eq_mul (p : ℝ) (f : ℕ → ℕ → ℝ) (i m : ℕ) :
    pureVelocity p f i m = pureVelocity 1 f i m * p := by
  unfold pureVelocity
  cases i <;> simp [add_mul, Finset.sum_mul, mul_assoc]

/-- The velocities depend continuously on the coefficients. -/
theorem continuous_pureVelocity {p : ℝ} {f : ℝ → ℕ → ℕ → ℝ}
    (hf : ∀ i k, Continuous fun t => f t i k) (i m : ℕ) :
    Continuous fun t => pureVelocity p (f t) i m := by
  unfold pureVelocity
  cases i <;> fun_prop

/-- **Every interaction in `φ` flows**: the coefficients solve their system of equations. -/
theorem exists_pureFlow (f : ℕ → ℕ → ℝ) (h0 : ∀ i, f i 0 = 0) (h3 : ∀ k < 3, f 0 k = 0) :
    ∃ F : ℝ → ℕ → ℕ → ℝ, F 0 = f ∧ (∀ t i, F t i 0 = 0) ∧ (∀ t, ∀ k < 3, F t 0 k = 0) ∧
      ∀ i m, 0 < m → ∀ t, HasDerivAt (fun t => F t i m) (pureVelocity 1 (F t) i m) t := by
  obtain ⟨G, hG₀, hG⟩ : ∃ G : ℕ → ℝ → ℕ → ℕ → ℝ, (∀ t, G 0 t = f) ∧ ∀ N t i m, G (N + 1) t i m =
      if m = 0 then 0 else f i m + ∫ s in (0 : ℝ)..t, pureVelocity 1 (G N s) i m :=
    ⟨fun N => N.rec (fun _ => f) fun _ g t i m =>
      if m = 0 then 0 else f i m + ∫ s in (0 : ℝ)..t, pureVelocity 1 (g s) i m,
      fun _ => rfl, fun _ _ _ _ => rfl⟩
  have low (N t) : ∀ k < 3, G N t 0 k = 0 := by
    induction N generalizing t with
    | zero => rwa [hG₀]
    | succ N ih =>
      intro k hk
      rw [hG]
      split_ifs
      · rfl
      · simp [h3 k hk, pureVelocity_low (ih _) hk]
  have cont (N) : ∀ i m, Continuous fun t => G N t i m := by
    induction N with
    | zero => simp only [hG₀, continuous_const, implies_true]
    | succ N ih =>
      intro i m
      simp only [hG]
      split_ifs
      · exact continuous_const
      · exact continuous_const.add (intervalIntegral.continuous_primitive
          (fun a b => (continuous_pureVelocity ih i m).intervalIntegrable a b) 0)
  have stable (N) : ∀ i m, 3 * i + m ≤ N → ∀ t, G (N + 1) t i m = G N t i m := by
    induction N with
    | zero =>
      intro i m h t
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 0 := by omega
      rw [hG, if_pos rfl, hG₀, h0]
    | succ N ih =>
      intro i m h t
      rw [hG (N + 1), hG N]
      congr 2
      exact intervalIntegral.integral_congr fun s _ =>
        pureVelocity_congr (low _ s) (low _ s) fun j k _ hj => ih j k (by omega) s
  have stable' (i m t) : ∀ N, 3 * i + m ≤ N → G N t i m = G (3 * i + m) t i m := fun N h => by
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ N h ih => exact (stable N i m h t).trans ih
  refine ⟨fun t i m => G (3 * i + m) t i m, ?_, fun t i => ?_, fun t k hk => low _ t k hk,
    fun i m hm t => ?_⟩
  · funext i m
    show G _ 0 i m = _
    rw [← stable _ i m le_rfl, hG]
    split_ifs with h
    · rw [h, h0]
    · simp
  · show G _ t i 0 = 0
    rw [← stable _ i 0 le_rfl, hG, if_pos rfl]
  · have e : (fun t => G (3 * i + m) t i m) = fun t =>
        f i m + ∫ s in (0 : ℝ)..t, pureVelocity 1 (G (3 * i + m) s) i m := funext fun t => by
      rw [← stable _ i m le_rfl, hG, if_neg hm.ne']
    have hc := continuous_pureVelocity (p := 1) (cont (3 * i + m)) i m
    show HasDerivAt (fun t => G (3 * i + m) t i m) _ t
    rw [e]
    refine ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _).congr_deriv ?_
    exact pureVelocity_congr (low (3 * i + m) t) (fun k => low (3 * 0 + k) t k) fun j k _ h =>
      stable' j k t _ h.le

/-- The gauge fixing of the interacting theory that has propagators. -/
abbrev gaugeTrees : GaugeFixing (phiCubed 0) where
  op := (gaugeFree 0 1).op
  isFieldOperator := (gaugeFree 0 1).isFieldOperator
  op_op := (gaugeFree 0 1).op_op
  pairing_op := (gaugeFree 0 1).pairing_op
  isGeneralisedLaplacian := (gaugeFree 0 1).isGeneralisedLaplacian

/-- Its parametrices are those of the free theory. -/
def treeEquiv : Parametrix gaugeTrees ≃ Parametrix (gaugeFree 0 1) :=
  Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => ⟨h.isDistribution, h.isSymmetric, h.isOfDegree, h.hasProperSupport, h.closed,
      h.exists_smooth⟩, fun h => ⟨h.isDistribution, h.isSymmetric, h.isOfDegree,
        h.hasProperSupport, h.closed, h.exists_smooth⟩⟩

/-- **The classical interaction is a limit alone.**  With propagators `φ³` has a quantisation whose
interaction at the scale `s` has the tree `9 s φ⁴ / 2` modulo `ħ`. -/
theorem exists_quantisation_trees : ∃ I : Quantisation gaugeTrees, ∀ Φ,
    I.interaction Φ 0 4 = pure 4 (108 * scale (treeEquiv Φ)) := by
  have h3 : ∀ k < 3, corrected 0 0 k = 0 := fun k hk => by simp [corrected]; omega
  obtain ⟨F, hF, hF0, hF3, hd⟩ := exists_pureFlow (corrected 0) (fun i => by simp [corrected]) h3
  have hint (t) : IsInteraction (pureSeries (F t)) := isInteraction_pureSeries _ (hF0 t) (hF3 t)
  refine ⟨{
    interaction := fun Φ => pureSeries (F (scale (treeEquiv Φ)))
    isInteraction := fun _ => hint _
    exists_firstDerivative := fun _ _ _ => ⟨_, isFirstDerivative_derivCoeff _⟩
    isRGFlow := fun Φ Ψ P hP => ?_
    master_equation := fun Φ K hK i m _ w _ => ?_
    locality := fun _ _ W hW => ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
      fun _ _ => subset_diagonalNhd hW _⟩
    tendsto_interaction := fun Φ _ hΦ k w _ => ?_ }, fun Φ => ?_⟩
  · have hp : P (origin 2) (fun _ => 0) = scale (treeEquiv Ψ) - scale (treeEquiv Φ) :=
      isPropagatorDifference_eq (Φ := treeEquiv Φ) (Ψ := treeEquiv Ψ) hP
    refine ⟨fun t => pureSeries (F (scale (treeEquiv Φ) +
      t * (scale (treeEquiv Ψ) - scale (treeEquiv Φ)))), by simp, by simp, fun _ => hint _,
      fun i m hm w _ t => ?_⟩
    rw [velocity_pureSeries, hp]
    simp only [pureSeries, pure_apply]
    refine HasDerivAt.mul_const ?_ _
    refine ((hd i m hm _).comp t (((hasDerivAt_id t).mul_const _).const_add _)).congr_deriv ?_
    rw [pureVelocity_eq_mul (_ - _)]
    simp
  · have h0 : K (origin 2) (fun _ => 0) = 0 := by
      rw [isRegularisedKernel_eq (Φ := treeEquiv Φ) hK, oddKernel_zero_word]
    show opDerivation (matOp (qMat 0)) (pure m _) w + _ + _ = 0
    rw [opDerivation_pure, regularisedBracket_pure h0]
    cases i <;> simp [hbarShift, pureSeries, bvLaplacian_pure h0]
  · show Tendsto (fun j => pure k (F (scale (treeEquiv (Φ j))) 0 k) w) atTop (𝓝 (powJet 3 k w))
    rw [powJet_three]
    simp only [pure_apply]
    refine Tendsto.mul_const _ ?_
    have hc : ContinuousAt (fun t => F t 0 k) 0 := by
      rcases k.eq_zero_or_pos with rfl | hk
      · simp only [hF0, continuousAt_const]
      · exact (hd 0 k hk 0).continuousAt
    rw [← hF]
    exact hc.tendsto.comp (tendsto_scale (Φ := fun j => treeEquiv (Φ j)) hΦ)
  · refine congrArg (pure 4) ?_
    have hc (t) : F t 0 3 = 6 := by
      rw [coeffs_zero_const hF3 (hd 0) 3 (fun k hk => hF3 0 k hk) 3 (by omega) t, hF]
      simp [corrected]
    have hv (t) : pureVelocity 1 (F t) 0 4 = 108 := by
      have h12 : ((crossing 2 2).card : ℝ) = 12 := by
        have := card_crossing_mul 2 2
        norm_num [Nat.factorial] at this
        linarith
      simp only [pureVelocity, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
      rw [Finset.sum_eq_single ⟨(2, 2), by simp⟩ (fun r _ hr => ?_) (by simp)]
      · show 1 / 2 * (1 / 2 * ((crossing 2 2).card : ℝ) * F t 0 3 * F t 0 3 * 1) = 108
        rw [hc, h12]
        norm_num
      · have := Finset.HasAntidiagonal.mem_antidiagonal.mp r.2
        have hr' : r.1.1 < 2 ∨ r.1.2 < 2 := by
          by_contra! h
          exact hr (Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)))
        rcases hr' with h | h
        · simp [hF3 t (1 + r.1.1) (by omega)]
        · simp [hF3 t (1 + r.1.2) (by omega)]
    have := eq_initial (f := fun t => F t 0 4 - t * 108) (fun t =>
      ((hd 0 4 (by omega) t).sub ((hasDerivAt_id t).mul_const 108)).congr_deriv (by simp [hv]))
      (scale (treeEquiv Φ))
    simp [hF, corrected] at this
    linarith

/-- The interaction at a scale need not be the classical one modulo `ħ`. -/
theorem exists_interaction_ne_classical :
    ∃ (T : ClassicalTheory 0 Pt) (G : GaugeFixing T) (I : Quantisation G) (Φ : Parametrix G)
      (w : Kernel T.bundle 4), IsTestKernel w ∧ I.interaction Φ 0 4 w ≠ T.interaction 4 w := by
  obtain ⟨I, hI⟩ := exists_quantisation_trees
  refine ⟨_, _, I, treeEquiv.symm (param 0 1 1), word fun _ => 0, isTestKernel _, ?_⟩
  rw [hI]
  show pure 4 _ _ ≠ powJet 3 4 _
  rw [powJet_three, Equiv.apply_symm_apply]
  simp [pure_apply, word, corrected, scale_param]

theorem crossContract_zero_left (P : Kernel doubleBundle 2) {k l : ℕ}
    (G : Functional doubleBundle (1 + l)) :
    crossContract P (0 : Functional doubleBundle (1 + k)) G = 0 := by
  funext w
  simp [crossContract, tensor]

/-- The cross terms of the zero series vanish. -/
theorem seriesCross_zero_left (P : Kernel doubleBundle 2) {A : Series doubleBundle}
    (B : Series doubleBundle) (i m : ℕ) (h : ∀ j ≤ i, A j = 0) (w : Kernel doubleBundle m) :
    seriesCross P A B i m w = 0 := by
  simp only [seriesCross, Finset.sum_apply, jetCross]
  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
  rw [h q.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega)]
  simp [castFunctional, crossContract_zero_left]

/-- A flow that starts at zero stays there. -/
theorem flow_zero {P : Kernel doubleBundle 2} {γ : ℝ → Series doubleBundle}
    (hint : ∀ t, IsInteraction (γ t)) (h0 : γ 0 = pureSeries fun _ _ => 0)
    (h : ∀ i m, 0 < m → ∀ (w : Kernel doubleBundle m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) (t : ℝ) (i : ℕ) : γ t i = 0 := by
  have hd := hasDerivAt_coeffs P hint h
  have h00 : ∀ i k, coeffs (γ 0) i k = 0 := by simp [h0, coeffs_pureSeries]
  suffices hs : ∀ i k t, coeffs (γ t) i k = 0 by
    funext k
    rw [eq_pureSeries (hint t)]
    show pure k (coeffs (γ t) i k) = 0
    rw [hs, pure_zero]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro k t
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (coeffs_low (hint t)).1 i
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [coeffs_zero_const (fun t k hk => (coeffs_low (hint t)).2 k hk) (hd 0) (k + 1)
          (fun j _ => h00 0 j) k (by omega) t, h00]
      · rw [← h00 i k]
        refine eq_initial (f := fun t => coeffs (γ t) i k) (fun s => ?_) t
        convert hd i k hk s using 1
        unfold pureVelocity
        rw [Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp [ih j (by omega)]
        · have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          rcases Nat.lt_or_ge q.1 i with h1 | h1
          · rw [ih q.1 h1]; ring
          · rw [ih q.2 (by omega)]; ring

/-- Along the zero interaction the linearised flow contracts the previous order. -/
theorem hasDerivAt_free {P : Kernel doubleBundle 2} {γ η : ℝ → Series doubleBundle}
    (hint : ∀ t, IsInteraction (γ t)) (h0 : γ 0 = pureSeries fun _ _ => 0)
    (hγ : ∀ i m, 0 < m → ∀ (w : Kernel doubleBundle m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ i m, ∀ (w : Kernel doubleBundle m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t)
    (i m : ℕ) (w : Kernel doubleBundle m) (t : ℝ) :
    HasDerivAt (fun t => η t i m w) (hbarShift (fun _ => contract P) (η t) i m w) t := by
  have := hη i m w (isTestKernel _) t
  rwa [seriesCross_zero_left P _ i m (fun j _ => flow_zero hint h0 hγ t j), add_zero] at this

/-- The linearised flow of the zero interaction in orders `0` and `1`. -/
theorem isObservableFlow_free_value {P : Kernel doubleBundle 2} {O R : Series doubleBundle}
    (h : IsObservableFlow P (pureSeries fun _ _ => 0) O R) (m : ℕ) :
    R 0 m = O 0 m ∧ ∀ w, R 1 m w = O 1 m w + contract P (O 0 (2 + m)) w := by
  obtain ⟨γ, η, h0, hint, hη0, hη1, -, hγ, hη⟩ := h
  have hd := hasDerivAt_free hint h0 hγ hη
  have z : ∀ t m, η t 0 m = O 0 m := fun t m => funext fun w => by
    rw [← hη0 0 m w (isTestKernel _)]
    exact eq_initial (f := fun t => η t 0 m w) (fun s => hd 0 m w s) t
  refine ⟨by rw [← hη1, z], fun w => ?_⟩
  rw [← hη1, ← hη0 1 m w (isTestKernel _)]
  refine eq_linear (f := fun t => η t 1 m w) fun t => ?_
  simpa [hbarShift, z] using hd 1 m w t

/-- If the contraction kills a series in `φ`, its linearised flow along zero is constant. -/
theorem isObservableFlow_free_const {P : Kernel doubleBundle 2} {f : ℕ → ℕ → ℝ}
    (hf : ∀ i m, f i (2 + m) * (P (origin 2) fun _ => 0) = 0) {R : Series doubleBundle}
    (h : IsObservableFlow P (pureSeries fun _ _ => 0) (pureSeries f) R) : R = pureSeries f := by
  obtain ⟨γ, η, h0, hint, hη0, hη1, -, hγ, hη⟩ := h
  have hd := hasDerivAt_free hint h0 hγ hη
  suffices hs : ∀ i m t, η t i m = pureSeries f i m by
    rw [← hη1]; exact funext fun i => funext fun m => hs i m 1
  intro i
  induction i with
  | zero =>
    exact fun m t => funext fun w => by
      rw [← hη0 0 m w (isTestKernel _)]
      exact eq_initial (f := fun t => η t 0 m w) (fun s => hd 0 m w s) t
  | succ i ih =>
    exact fun m t => funext fun w => by
      rw [← hη0 (i + 1) m w (isTestKernel _)]
      refine eq_initial (f := fun t => η t (i + 1) m w) (fun s => ?_) t
      convert hd (i + 1) m w s using 1
      simp only [hbarShift, ih (2 + m) s, pureSeries, contract_pure, pure_apply]
      rw [show 1 / 2 * f i (2 + m) * P (origin 2) (fun _ => 0) = 0 by rw [mul_assoc, hf, mul_zero],
        zero_mul]

/-- The coefficients of `φ² + ħ c`. -/
def square (c : ℝ) (i k : ℕ) : ℝ :=
  if i = 0 ∧ k = 2 then 2 else if i = 1 ∧ k = 0 then c else 0

theorem observableTerms_pure (f : ℕ → ℕ → ℝ) (i k : ℕ) :
    IsDistribution (pureSeries f i k) ∧ IsSymmetric (pureSeries f i k) ∧
      HasCompactSupportIn (pureSeries f i k) Set.univ :=
  ⟨isDistribution_ofCoeff _, isSymmetric_pure _ _, hasCompactSupportIn_univ _⟩

/-- `φ² + ħ c` flows to `φ² + ħ (c + p)`. -/
theorem isObservableFlow_square (P : Kernel doubleBundle 2) (c : ℝ) :
    IsObservableFlow P (pureSeries fun _ _ => 0) (pureSeries (square c))
      (pureSeries (square (c + P (origin 2) fun _ => 0))) := by
  set p := P (origin 2) fun _ => 0
  refine ⟨fun _ => pureSeries fun _ _ => 0, fun t => pureSeries (square (c + t * p)), rfl,
    fun _ => isInteraction_pureSeries _ (fun _ => rfl) fun _ _ => rfl, fun i m w _ => by simp,
    by simp, fun t => observableTerms_pure _, fun i m _ w _ t => ?_, fun i m w _ t => ?_⟩
  · rw [velocity_pureSeries, show pureVelocity _ (fun _ _ => (0 : ℝ)) i m = 0 by
      unfold pureVelocity; cases i <;> simp, zero_mul]
    exact hasDerivAt_const t _
  · simp only []
    rw [seriesCross_zero_left P (A := pureSeries fun _ _ => 0) _ i m
      (fun j _ => funext fun k => pure_zero k), add_zero]
    by_cases hi : i = 1 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hi
      simp only [hbarShift, pureSeries, contract_pure, pure_apply]
      have := (((hasDerivAt_id t).mul_const p).const_add c).mul_const (w (origin 0) fun _ => 0)
      simpa [square, p] using this
    · rw [show hbarShift (fun _ => contract P) (pureSeries (square (c + t * p))) i m w = 0 by
        rcases i with _ | _ | i
        · rfl
        · have : m ≠ 0 := fun h => hi ⟨rfl, h⟩
          simp [hbarShift, pureSeries, contract_pure, pure_apply, square, this]
        · simp [hbarShift, pureSeries, contract_pure, pure_apply, square]]
      simp only [pureSeries, pure_apply, square, if_neg hi]
      exact hasDerivAt_const t _

/-- A series in `φ` without terms of degree two or more flows along zero to itself. -/
theorem isObservableFlow_const_pure (P : Kernel doubleBundle 2) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i m, f i (2 + m) = 0) :
    IsObservableFlow P (pureSeries fun _ _ => 0) (pureSeries f) (pureSeries f) := by
  refine ⟨fun _ => pureSeries fun _ _ => 0, fun _ => pureSeries f, rfl,
    fun _ => isInteraction_pureSeries _ (fun _ => rfl) fun _ _ => rfl, fun i m w _ => rfl, rfl,
    fun _ => observableTerms_pure _, fun i m _ w _ t => ?_, fun i m w _ t => ?_⟩
  · rw [velocity_pureSeries, show pureVelocity _ (fun _ _ => (0 : ℝ)) i m = 0 by
      unfold pureVelocity; cases i <;> simp, zero_mul]
    exact hasDerivAt_const t _
  · refine (hasDerivAt_const t _).congr_deriv (Eq.symm ?_)
    rw [seriesCross_zero_left P (A := pureSeries fun _ _ => 0) _ i m
      (fun j _ => funext fun k => pure_zero k), add_zero]
    cases i <;> simp [hbarShift, pureSeries, contract_pure, pure_apply, hf]

/-- The flow of `φ²` is not trivial. -/
theorem not_isObservableFlow_square_self :
    ¬IsObservableFlow (word (fun _ => 0) : Kernel doubleBundle 2) (pureSeries fun _ _ => 0)
      (pureSeries (square 0)) (pureSeries (square 0)) := by
  intro h
  have := (isObservableFlow_free_value h 0).2 (word fun _ => 0)
  simp only [pureSeries, square] at this
  simp [contract, pure_apply, insertKernel, word, Function.comp_def] at this

/-- Along the flow of `ħ φ²` the field `φ` becomes `φ / (1 - 2 ħ p)`: to second order, it gains
`ħ · 2 p φ + ħ² · 4 p² φ`. -/
theorem isObservableFlow_coordinate_value {P : Kernel doubleBundle 2} {R : Series doubleBundle}
    (h : IsObservableFlow P (pureSeries (geometric 0))
      (pureSeries fun i k => if i = 0 ∧ k = 1 then 1 else 0) R) :
    (coeffs R 1 1 = 2 * P (origin 2) fun _ => 0) ∧
      coeffs R 2 1 = 4 * (P (origin 2) fun _ => 0) ^ 2 := by
  obtain ⟨γ, η, h0, hint, hη0, hη1, -, hγ, hη⟩ := h
  set p := P (origin 2) fun _ => 0
  have hd := hasDerivAt_coeffs P hint hγ
  have h00 : ∀ i k, coeffs (γ 0) i k = geometric 0 i k := by simp [h0, coeffs_pureSeries]
  have z0 : ∀ t, γ t 0 = pureSeries (fun _ _ => 0) 0 := fun t => funext fun k => by
    rw [eq_pureSeries (hint t)]
    show pure k (coeffs (γ t) 0 k) = pure k 0
    rw [coeffs_zero_const (fun t k hk => (coeffs_low (hint t)).2 k hk) (hd 0) (k + 1)
      (fun j _ => by simp [h00, geometric]) k (by omega) t, h00]
    simp [geometric]
  have z1 : ∀ t k, coeffs (γ t) 1 k = geometric 0 1 k := fun t k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [(coeffs_low (hint t)).1, geometric]
    · rw [← h00]
      refine eq_initial (f := fun t => coeffs (γ t) 1 k) (fun s => ?_) t
      convert hd 1 k hk s using 1
      have c0 : ∀ j, coeffs (γ s) 0 j = 0 := fun j => by
        simp [coeffs, z0 s, pureSeries, pure_apply]
      simp [pureVelocity, Finset.Nat.sum_antidiagonal_succ, c0]
  set o : ℕ → ℕ → ℝ := fun i k => if i = 0 ∧ k = 1 then 1 else 0
  have e0 : ∀ t m, η t 0 m = pureSeries o 0 m := fun t m => funext fun w => by
    rw [← hη0 0 m w (isTestKernel _)]
    refine eq_initial (f := fun t => η t 0 m w) (fun s => ?_) t
    have := hη 0 m w (isTestKernel _) s
    rwa [seriesCross_zero_left P _ 0 m (fun j hj => by
      rw [Nat.le_zero.mp hj, z0]; exact funext fun k => pure_zero k),
      show hbarShift (fun _ => contract P) (η s) 0 m w = 0 from rfl, add_zero] at this
  have hq : ∀ t m (B : Jet doubleBundle), jetCross P (γ t 0) B m = 0 := fun t m B => by
    rw [z0]
    funext w
    simp [jetCross, castFunctional, pureSeries, pure_zero, crossContract_zero_left]
  have h1 : ∀ t, γ t 1 = pureSeries (geometric 0) 1 := fun t => funext fun k => by
    rw [eq_pureSeries (hint t)]
    exact congrArg (pure k) (z1 t k)
  have e1 : ∀ t m, η t 1 m = pure m (if m = 1 then 2 * p * t else 0) := by
    intro t m
    funext w
    have key := eq_initial (f := fun t => η t 1 m w -
        t * ((if m = 1 then 2 * p else 0) * w (origin m) fun _ => 0)) (fun s => ?_) t
    · simp [hη0 1 m w (isTestKernel _), pureSeries, pure_apply, o] at key
      rw [pure_apply]
      by_cases hm : m = 1 <;> simp [hm] at key ⊢ <;> linarith
    · refine (((hη 1 m w (isTestKernel _) s).sub ((hasDerivAt_id s).mul_const _))).congr_deriv ?_
      simp only [hbarShift, e0, seriesCross, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hq, Pi.zero_apply,
        zero_add, contract_pure, pure_apply, pureSeries, Finset.sum_apply]
      rw [show jetCross P (γ s 1) (η s 0) m = ∑ p' : antidiagonal m,
          castFunctional (Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2)
            (crossContract P (γ s 1 (1 + p'.1.1)) (η s 0 (1 + p'.1.2))) from rfl]
      simp only [h1, e0, pureSeries, crossContract_pure, castFunctional_pure, sum_pure, pure_apply]
      by_cases hm : m = 1
      · subst hm
        rw [Finset.sum_eq_single ⟨(1, 0), by simp⟩]
        · rw [show #(crossing 1 0) = 2 from card_crossing_mixed]
          simp [geometric, o, p]
        · intro p' _ hp'
          have : p'.1.2 ≠ 0 := fun h => hp' (Subtype.ext (by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
            ext <;> simp at this ⊢ <;> omega))
          simp [o, this]
        · simp
      · rw [Finset.sum_eq_zero fun p' _ => ?_]
        · simp [o, hm, show ¬(2 + m = 1) by omega]
        · by_cases hb : p'.1.2 = 0
          · have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
            simp [geometric, show ¬1 + p'.1.1 = 2 by omega]
          · simp [o, hb]
  have z2 : ∀ t, coeffs (γ t) 2 2 = t * (4 * p) := by
    intro t
    have key := eq_initial (f := fun t => coeffs (γ t) 2 2 - t * (4 * p)) (fun s => ?_) t
    · simp [h00, geometric] at key
      linarith
    · refine ((hd 2 2 two_pos s).sub ((hasDerivAt_id s).mul_const _)).congr_deriv ?_
      have c0 : ∀ j, coeffs (γ s) 0 j = 0 := fun j => by
        simp [coeffs, z0 s, pureSeries, pure_apply]
      simp only [pureVelocity, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, c0, z1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
      · simp only [card_crossing.2]
        norm_num [geometric, p]
        ring
      · intro p' _ hp'
        have : 1 + p'.1.1 ≠ 2 := fun h => hp' (Subtype.ext (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
          ext <;> simp at this ⊢ <;> omega))
        simp [geometric, this]
      · simp
  refine ⟨?_, ?_⟩
  · rw [← hη1, coeffs, e1]
    simp [pure_apply, word, p]
  have hv : ∀ t, HasDerivAt (fun t => η t 2 1 (word fun _ => 0)) (t * (8 * p ^ 2)) t := by
    intro t
    convert hη 2 1 (word fun _ => 0) (isTestKernel _) t using 1
    have h2 : ∀ k, γ t 2 k = pure k (coeffs (γ t) 2 k) := fun k => by
      conv_lhs => rw [eq_pureSeries (hint t)]
      rfl
    simp only [hbarShift, seriesCross, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hq, Pi.zero_apply, zero_add,
      Finset.sum_apply]
    simp only [jetCross, Finset.sum_apply, e1, e0, h1, h2, pureSeries, contract_pure,
      crossContract_pure, castFunctional_pure, pure_apply]
    simp only [geometric, o]
    rw [Finset.sum_eq_single ⟨(1, 0), by simp⟩, Finset.sum_eq_single ⟨(1, 0), by simp⟩]
    · rw [show #(crossing 1 0) = 2 from card_crossing_mixed]
      simp [z2, word, p]
      ring
    all_goals first
      | (simp; done)
      | (intro p' _ hp'
         have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
         have hb : p'.1.2 = 1 := by
           by_contra hb
           exact hp' (Subtype.ext (by ext <;> simp at hab ⊢ <;> omega))
         simp [hb])
  have key := eq_initial (f := fun t => η t 2 1 (word fun _ => 0) - t * t * (4 * p ^ 2))
    (fun s => ((hv s).sub (((hasDerivAt_id s).mul (hasDerivAt_id s)).mul_const _)).congr_deriv
      (by simp; ring)) 1
  simp [hη0 2 1 _ (isTestKernel _), pureSeries, pure_apply, o] at key
  rw [← hη1, coeffs]
  linarith

/-- The coefficients of `φ / (1 - 2 ħ s)`. -/
def resummed (s : ℝ) (i k : ℕ) : ℝ := if k = 1 then (2 * s) ^ i else 0

/-- Along the flow of `ħ φ²` the field becomes `φ / (1 - 2 ħ p)`. -/
theorem isObservableFlow_coordinate (P : Kernel doubleBundle 2) :
    IsObservableFlow P (pureSeries (geometric 0))
      (pureSeries fun i k => if i = 0 ∧ k = 1 then 1 else 0)
      (pureSeries (resummed (P (origin 2) fun _ => 0))) := by
  set p := P (origin 2) fun _ => 0
  have hpath : ∀ i m, 0 < m → ∀ (w : Kernel doubleBundle m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => pureSeries (geometric (t * p)) i m w)
        (hbarShift (fun _ => contract P) (pureSeries (geometric (t * p))) i m w +
          (1 / 2 : ℝ) * seriesCross P (pureSeries (geometric (t * p)))
            (pureSeries (geometric (t * p))) i m w) t := by
    intro i m hm w _ t
    rw [velocity_pureSeries, pureVelocity_geometric p (t * p) i m hm]
    simp only [pureSeries, pure_apply]
    exact (by simpa using hasDerivAt_geometric p 0 t i m : HasDerivAt _ _ t).mul_const _
  refine ⟨fun t => pureSeries (geometric (t * p)), fun t => pureSeries (resummed (t * p)),
    by simp, fun t => isInteraction_geometric _, fun i m w _ => ?_, by simp,
    fun t => observableTerms_pure _, hpath, fun i m w _ t => ?_⟩
  · simp only [pureSeries, resummed, zero_mul, mul_zero, pure_apply]
    rcases i with _ | i <;> simp
  · rw [show hbarShift (fun _ => contract P) (pureSeries (resummed (t * p))) i m w = 0 by
      rcases i with _ | i
      · rfl
      · simp [hbarShift, pureSeries, contract_pure, pure_apply, resummed]; omega,
      zero_add, seriesCross_pureSeries, pure_apply]
    simp only [pureSeries, pure_apply]
    refine HasDerivAt.mul_const ?_ _
    by_cases hm : m = 1
    · subst hm
      have inner : ∀ q : ℕ × ℕ, (∑ p' : antidiagonal 1, 1 / 2 * ((crossing p'.1.1 p'.1.2).card : ℝ) *
          geometric (t * p) q.1 (1 + p'.1.1) * resummed (t * p) q.2 (1 + p'.1.2) * p) =
          geometric (t * p) q.1 2 * resummed (t * p) q.2 1 * p := by
        intro q
        rw [Finset.sum_eq_single ⟨(1, 0), by simp⟩]
        · rw [show #(crossing 1 0) = 2 from card_crossing_mixed]
          norm_num
        · intro p' _ hp'
          have hb : p'.1.2 ≠ 0 := fun h => hp' (Subtype.ext (by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
            ext <;> simp at this ⊢ <;> omega))
          simp [resummed, hb]
        · simp
      rw [Finset.sum_congr rfl fun q _ => inner q,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => geometric (t * p) a 2 * resummed (t * p) b 1 * p) i]
      rcases i with _ | i
      · simp [geometric, resummed]
        exact hasDerivAt_const t _
      · rw [Finset.sum_range_succ']
        have : ∀ a ∈ Finset.range (i + 1),
            geometric (t * p) (a + 1) 2 * resummed (t * p) (i + 1 - (a + 1)) 1 * p =
              2 * p * (2 * (t * p)) ^ i := by
          intro a ha
          have := Finset.mem_range.1 ha
          simp only [geometric, resummed, true_and, if_true]
          rw [if_pos (by omega), Nat.add_sub_cancel]
          calc _ = 2 * p * ((2 * (t * p)) ^ a * (2 * (t * p)) ^ (i + 1 - (a + 1))) := by ring
            _ = _ := by rw [← pow_add, show a + (i + 1 - (a + 1)) = i by omega]
        rw [Finset.sum_congr rfl this]
        refine ((((hasDerivAt_id t).mul_const p).const_mul (2 : ℝ)).pow (i + 1)).congr_deriv ?_
        simp [geometric, resummed]
        ring
    · simp only [resummed, if_neg hm]
      refine (hasDerivAt_const t (0 : ℝ)).congr_deriv (Eq.symm ?_)
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p' _ => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      by_cases hb : p'.1.2 = 0
      · simp [geometric, show ¬1 + p'.1.1 = 2 by omega]
      · simp [hb]

/-- The quantisation of the free theory by zero. -/
def freeQuantisation (q g : ℝ) : Quantisation (gaugeFree q g) where
  interaction _ := pureSeries fun _ _ => 0
  isInteraction _ := isInteraction_pureSeries _ (fun _ => rfl) fun _ _ => rfl
  exists_firstDerivative _ _ _ := ⟨_, isFirstDerivative_derivCoeff _⟩
  isRGFlow Φ Ψ P _ := by
    refine ⟨fun _ => pureSeries fun _ _ => 0, rfl, rfl,
      fun _ => isInteraction_pureSeries _ (fun _ => rfl) fun _ _ => rfl, fun i m _ w _ t => ?_⟩
    rw [velocity_pureSeries, show pureVelocity _ (fun _ _ => (0 : ℝ)) i m = 0 by
      unfold pureVelocity; cases i <;> simp, zero_mul]
    exact hasDerivAt_const t _
  master_equation Φ K hK i m _ w _ := by
    have h0 : K (origin 2) (fun _ => 0) = 0 := by
      rw [isRegularisedKernel_eq hK, oddKernel_zero_word]
    show opDerivation (matOp (qMat q)) (pure m _) w + _ + _ = 0
    rw [opDerivation_pure, regularisedBracket_pure h0]
    cases i <;> simp [hbarShift, pureSeries, bvLaplacian_pure h0]
  locality _ _ W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
    fun _ _ => subset_diagonalNhd hW _⟩
  tendsto_interaction _ _ _ _ _ _ := tendsto_const_nhds

/-- The observable `φ² + ħ s` of the free theory, `s` the scale. -/
def squareFamily (q g : ℝ) : (freeQuantisation q g).Family :=
  fun Φ => pureSeries (square (scale Φ))

/-- Every parametrix lies within every neighbourhood of the diagonal. -/
theorem exists_diagonalNhd {k : ℕ} : ∃ W : Set (Fin k → Pt), IsDiagonalNhd W :=
  ⟨Set.univ, isOpen_univ, fun _ => trivial⟩

theorem isOfDegree_pureSeries (f : ℕ → ℕ → ℝ) (i k : ℕ) : IsOfDegree (pureSeries f i k) 0 :=
  isOfDegree_pure _ _

/-- It is an observable of degree `0` on the point. -/
theorem isObservable_square (q g : ℝ) :
    (freeQuantisation q g).IsObservable Set.univ 0 (squareFamily q g) where
  isOpen := isOpen_univ
  isDistribution Φ i k := (observableTerms_pure _ i k).1
  isSymmetric Φ i k := (observableTerms_pure _ i k).2.1
  isOfDegree Φ i k := isOfDegree_pureSeries _ i k
  hasCompactSupportIn Φ i k := (observableTerms_pure _ i k).2.2
  isObservableFlow Φ Ψ P hP := by
    have := isObservableFlow_square P (scale Φ)
    rwa [isPropagatorDifference_eq hP, add_sub_cancel] at this
  support i k := ⟨Set.univ, subset_rfl, (Set.toFinite _).isCompact, exists_diagonalNhd.choose,
    exists_diagonalNhd.choose_spec, fun _ _ _ _ _ _ => trivial⟩

/-- It is not supported in the empty set, it has not degree `1`, and `φ²` alone is no
observable. -/
theorem not_isObservable_square :
    ¬(freeQuantisation 0 1).IsObservable ∅ 0 (squareFamily 0 1) ∧
      ¬(freeQuantisation 0 1).IsObservable Set.univ 1 (squareFamily 0 1) ∧
      ¬(freeQuantisation 0 1).IsObservable Set.univ 0 (fun _ => pureSeries (square 0)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨C, hC, -, W, hW, hs⟩ := h.support 0 2
    have hm : origin 2 ∈ distSupport (squareFamily 0 1 (param 0 1 0) 0 2) := fun V _ hV =>
      ⟨word fun _ => 0, isTestKernel _, fun x _ => by rwa [Subsingleton.elim x (origin 2)], by
        simp [squareFamily, pureSeries, pure_apply, square, word]⟩
    exact hC (hs _ (subset_diagonalNhd hW _) hm 0 trivial)
  · have := h.isOfDegree (param 0 1 0) 0 2 (word fun _ => 0) (isTestKernel _)
      (fun x α hα => if_neg fun hh => by simp [FieldBundle.wordDegree, hh] at hα)
    simp [squareFamily, pureSeries, pure_apply, square, word] at this
  · have := h.isObservableFlow (param 0 1 0) (param 0 1 1) _
      (isPropagatorDifference_evenKernel _ _)
    have := (isObservableFlow_free_value this 0).2 (word fun _ => 0)
    simp only [pureSeries, square, scale_param] at this
    simp [contract, pure_apply, insertKernel, evenKernel, word, Function.comp_def] at this

/-- Modulo `ħ` it is `φ²`. -/
theorem isClassicalLimit_square (q g : ℝ) :
    (freeQuantisation q g).IsClassicalLimit (squareFamily q g) (fun k => pure k (square 0 0 k)) ∧
      ¬(freeQuantisation q g).IsClassicalLimit (squareFamily q g) (fun k => pure k 0) := by
  refine ⟨fun Φ _ _ k w _ => ?_, fun h => ?_⟩
  · show Tendsto (fun j => pure k (square (scale (Φ j)) 0 k) w) atTop _
    simp [square]
  · have := h _ (tendsToZero_const q g).1 (tendsToZero_const q g).2 2
      (word fun _ => 0) (isTestKernel _)
    simp [squareFamily, pureSeries, pure_apply, square, word] at this

/-- A constant that follows the scale tends to zero. -/
theorem isClassicalLimit_scale :
    (freeQuantisation 0 1).IsClassicalLimit
        (fun Φ => pureSeries fun i k => if i = 0 ∧ k = 0 then scale Φ else 0)
        (fun k => pure k 0) ∧
      ¬(freeQuantisation 0 1).IsClassicalLimit
        (fun Φ => pureSeries fun i k => if i = 0 ∧ k = 0 then scale Φ else 0)
        (fun k => pure k (if k = 0 then 1 else 0)) := by
  refine ⟨fun Φ _ hΦ k w _ => ?_, fun h => ?_⟩
  · show Tendsto (fun j => pure k _ w) atTop _
    simp only [pure_apply, true_and]
    by_cases hk : k = 0
    · simpa [hk] using ((tendsto_scale hΦ).mul_const (w (origin k) fun _ => 0))
    · simp [hk]
  · have := h _ (tendsToZero_const 0 1).1 (tendsToZero_const 0 1).2 0
      (word fun _ => 0) (isTestKernel _)
    simp [pureSeries, pure_apply, word, scale_param] at this

/-- A family with a jump at the scale zero converges along the parametrices of scale zero, but it
has no classical limit. -/
theorem exists_tendsto_not_isClassicalLimit :
    ∃ (T : ClassicalTheory 0 Pt) (G : GaugeFixing T) (I : Quantisation G) (O : I.Family)
      (o : Jet T.bundle) (Φ : ℕ → Parametrix G), TendsToZero Φ ∧ PropagatorsTendToZero Φ ∧
      (∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
        Tendsto (fun j => O (Φ j) 0 k w) atTop (𝓝 (o k w))) ∧ ¬I.IsClassicalLimit O o := by
  let O : (freeQuantisation 0 1).Family := fun Φ =>
    pureSeries fun i _ => if i = 0 ∧ scale Φ = 0 then 1 else 0
  refine ⟨_, _, freeQuantisation 0 1, O, O (param 0 1 0) 0, fun _ => param 0 1 0,
    (tendsToZero_const 0 1).1, (tendsToZero_const 0 1).2, fun _ _ _ => tendsto_const_nhds,
    fun h => ?_⟩
  have hc := tendsToZero_param 0 1 tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ := h _ hc.1 hc.2 0 (word fun _ => 0) (isTestKernel _)
  have hne : ∀ j : ℕ, (j : ℝ) + 1 ≠ 0 := fun j => by positivity
  simp [O, pureSeries, pure_apply, word, scale_param, hne] at h₁

/-- Unit and linear observables. -/
def basicFamily (q g : ℝ) (d : ℕ) : (freeQuantisation q g).Family :=
  fun _ => pureSeries fun i k => if i = 0 ∧ k = d then 1 else 0

theorem shuffleProduct_pure {k l : ℕ} (a b : ℝ) :
    shuffleProduct (pure k a) (pure l b) = pure (k + l) ((shuffles k l).card * a * b) := by
  funext s
  have key : ∀ π : Equiv.Perm (Fin (k + l)),
      tensor (pure k a) (pure l b) (reindex π s) = a * b * s (origin (k + l)) fun _ => 0 := by
    intro π
    simp only [tensor, pure_apply]
    have hs : koszulSign (E := doubleBundle) π (fun _ => 0) = 1 :=
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp
    have ha : (Fin.append (fun _ : Fin k => (0 : Fin 2)) fun _ : Fin l => 0) = fun _ => 0 :=
      funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
    have hx : ∀ x : Fin (k + l) → Pt, x = origin (k + l) := fun x => Subsingleton.elim _ _
    simp only [ha, reindex, hs]
    rw [hx (_ ∘ _)]
    simp [FieldBundle.wordDegree, Function.comp_def]
    ring
  rw [shuffleProduct, Finset.sum_congr rfl fun π _ => key π, Finset.sum_const, nsmul_eq_mul,
    pure_apply]
  ring

theorem seriesMul_pureSeries (f h : ℕ → ℕ → ℝ) (i m : ℕ) :
    seriesMul (pureSeries f) (pureSeries h) i m =
      pure m (∑ q ∈ antidiagonal i, ∑ p : antidiagonal m,
        (shuffles p.1.1 p.1.2).card * f q.1 p.1.1 * h q.2 p.1.2) := by
  simp only [seriesMul, Finset.sum_apply, jetMul, pureSeries, shuffleProduct_pure,
    castFunctional_pure, sum_pure]

theorem card_shuffles : (shuffles 1 1).card = 2 ∧ (shuffles 0 1).card = 1 := by
  constructor <;> simp only [shuffles, StrictMono] <;> decide

/-- The product of two fields without propagator. -/
theorem seriesMul_coordinate (i m : ℕ) :
    seriesMul (basicFamily 0 0 1 (param 0 0 0)) (basicFamily 0 0 1 (param 0 0 0)) i m =
      pureSeries (square 0) i m := by
  simp only [basicFamily, seriesMul_pureSeries]
  refine congrArg (pure m) ?_
  rcases i with _ | i
  · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, true_and]
    by_cases hm : m = 2
    · subst hm
      rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
      · simp [square, card_shuffles.1]
      · intro p _ hp
        have : p.1.1 ≠ 1 := fun h => hp (Subtype.ext (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
          ext <;> simp at this ⊢ <;> omega))
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero fun p _ => ?_]
      · simp [square, hm]
      · have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
        by_cases h1 : p.1.1 = 1
        · simp [h1, show p.1.2 ≠ 1 by omega]
        · simp [h1]
  · rw [Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_]
    · simp [square]
    · have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      by_cases h1 : q.1 = 0
      · simp [h1, show q.2 ≠ 0 by omega]
      · simp [h1]

/-- Without propagator the product of `φ` with itself is `φ²`, and not `2 φ²`. -/
theorem isObservableProduct_coordinate :
    (freeQuantisation 0 0).IsObservableProduct (basicFamily 0 0 1) (basicFamily 0 0 1)
        (fun _ => pureSeries (square 0)) ∧
      ¬(freeQuantisation 0 0).IsObservableProduct (basicFamily 0 0 1) (basicFamily 0 0 1)
        (fun _ => pureSeries fun i k => 2 * square 0 i k) := by
  have hprod : ∀ Ψ, seriesMul (basicFamily 0 0 1 Ψ) (basicFamily 0 0 1 Ψ) = pureSeries (square 0) :=
    fun Ψ => funext fun i => funext fun m => seriesMul_coordinate i m
  have hp : ∀ {Φ Ψ : Parametrix (gaugeFree 0 0)} {P : Kernel doubleBundle 2},
      IsPropagatorDifference Ψ Φ P → (P (origin 2) fun _ => 0) = 0 := fun h => by
    rw [isPropagatorDifference_eq h]; simp [scale]
  refine ⟨fun Φ i m => ⟨_, exists_diagonalNhd.choose_spec,
      ⟨param 0 0 0, subset_diagonalNhd exists_diagonalNhd.choose_spec _⟩,
      fun Ψ _ => ⟨⟨_, _, isPropagatorDifference_evenKernel Ψ Φ,
        (hprod Ψ).symm ▸ isObservableFlow_square _ 0⟩, fun P hP R hR w _ => ?_⟩⟩,
    fun h => ?_⟩
  · rw [hprod] at hR
    rw [isObservableFlow_free_const (fun i m => by rw [hp hP, mul_zero]) hR]
  · obtain ⟨W, hW, -, hR⟩ := h (param 0 0 0) 0 2
    have hf := isObservableFlow_square (evenKernel 0) 0
    rw [show evenKernel 0 (origin 2) (fun _ => 0) = 0 by simp [evenKernel], add_zero] at hf
    have hd := isPropagatorDifference_evenKernel (param 0 0 0) (param 0 0 0)
    rw [sub_self] at hd
    have := (hR (param 0 0 0) (subset_diagonalNhd hW _)).2 _ hd _ (by rw [hprod]; exact hf)
      (word fun _ => 0) (isTestKernel _)
    simp [pureSeries, pure_apply, square, word] at this

/-- Observables with the same support need not multiply: with a propagator `φ` has no square. -/
theorem not_isObservableProduct_coordinate :
    ¬∃ O, (freeQuantisation 0 1).IsObservableProduct (basicFamily 0 1 1) (basicFamily 0 1 1) O := by
  rintro ⟨O, h⟩
  obtain ⟨W, hW, -, hR⟩ := h (param 0 1 0) 1 0
  have hprod : ∀ Ψ, seriesMul (basicFamily 0 1 1 Ψ) (basicFamily 0 1 1 Ψ) = pureSeries (square 0) :=
    fun Ψ => funext fun i => funext fun m => seriesMul_coordinate i m
  have key : ∀ c, O (param 0 1 0) 1 0 (word fun _ => 0) = -c := fun c => by
    have := (hR (param 0 1 c) (subset_diagonalNhd hW _)).2 _ (isPropagatorDifference_evenKernel _ _) _
      (by rw [hprod]; exact isObservableFlow_square _ 0) (word fun _ => 0) (isTestKernel _)
    simpa [pureSeries, pure_apply, square, word, evenKernel, scale_param] using this.symm
  have := (key 0).symm.trans (key 1)
  norm_num at this

/-- The unit multiplies as a unit. -/
theorem isObservableProduct_unit (q g : ℝ) :
    (freeQuantisation q g).IsObservableProduct (basicFamily q g 0) (basicFamily q g 1)
      (basicFamily q g 1) := by
  intro Φ i m
  have hprod : ∀ Ψ, seriesMul (basicFamily q g 0 Ψ) (basicFamily q g 1 Ψ) = basicFamily q g 1 Φ := by
    intro Ψ
    funext i m
    simp only [basicFamily, seriesMul_pureSeries]
    refine congrArg (pure m) ?_
    by_cases hi : i = 0 ∧ m = 1
    · obtain ⟨rfl, rfl⟩ := hi
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, true_and]
      rw [Finset.sum_eq_single ⟨(0, 1), by simp⟩]
      · simp [card_shuffles.2]
      · intro p _ hp
        have : p.1.1 ≠ 0 := fun h => hp (Subtype.ext (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
          ext <;> simp at this ⊢ <;> omega))
        simp [this]
      · simp
    · simp only [if_neg hi]
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      by_cases ha : q.1 = 0 ∧ p.1.1 = 0
      · rw [if_neg (c := q.2 = 0 ∧ p.1.2 = 1) (fun hb => hi ⟨by omega, by omega⟩), mul_zero]
      · rw [if_neg ha]; ring
  refine ⟨_, exists_diagonalNhd.choose_spec,
    ⟨param q g 0, subset_diagonalNhd exists_diagonalNhd.choose_spec _⟩,
    fun Ψ _ => ⟨?_, fun P hP R hR w _ => ?_⟩⟩
  · refine ⟨_, basicFamily q g 1 Φ, isPropagatorDifference_evenKernel Ψ Φ, ?_⟩
    rw [hprod Ψ]
    exact isObservableFlow_const_pure _ fun i m => if_neg fun h => by omega
  rw [hprod] at hR
  rw [isObservableFlow_free_const (fun i m => by simp; omega) hR]
  rfl

/-- The antifield coordinate. -/
def psi : Functional doubleBundle 1 := ofCoeff fun α => if α = fun _ => 1 then 1 else 0

theorem psi_apply (s : Kernel doubleBundle 1) : psi s = s (origin 1) fun _ => 1 := by
  simp [psi, ofCoeff]

theorem coordJet_one (k : ℕ) (h : k = 1) :
    coordJet 1 k = castFunctional h.symm psi := by
  subst h
  funext s
  show ofCoeff _ s = _
  simp [ofCoeff, castFunctional, castKernel, psi, sum_word_one]

/-- The word with the antifield last. -/
def psiLast (k : ℕ) : Fin (1 + k + (1 + 0)) → Fin 2 :=
  Fin.append (fun _ => 0) (fun _ => 1)

theorem psiLast_apply (k : ℕ) (x : Fin (1 + k + (1 + 0))) :
    psiLast k x = if (x : ℕ) < 1 + k then 0 else 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · simp [psiLast, i.isLt]
  · simp [psiLast]

theorem koszulSign_psiLast (k : ℕ) (π : Equiv.Perm (Fin (1 + k + (1 + 0)))) :
    koszulSign (E := doubleBundle) π (psiLast k) = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs with h
  · have hne : (π i : ℕ) ≠ π j := fun e => h.1.ne (π.injective (Fin.ext e))
    simp only [psiLast_apply]
    have hi := (π i).isLt
    have hj := (π j).isLt
    by_cases h1 : (π i : ℕ) < 1 + k
    · simp [h1]
    · simp [h1, show (π j : ℕ) < 1 + k by omega]
  · rfl

/-- The cross terms of a monomial in `φ` with `ψ` for a kernel off the diagonal. -/
theorem crossContract_pure_psi (c : ℝ) {k : ℕ} (a : ℝ) :
    crossContract (oddKernel c) (pure (1 + k) a) (psi : Functional doubleBundle (1 + 0)) =
      pure (k + 0) (1 / 2 * (crossing k 0).card * a * c) := by
  funext w
  have key : ∀ π ∈ crossing k 0, ∀ h : 2 + (k + 0) = 1 + k + (1 + 0),
      tensor (pure (1 + k) a) (psi : Functional doubleBundle (1 + 0))
          (reindex π (castKernel h (insertKernel (oddKernel c) w))) =
        a * c * w (origin (k + 0)) fun _ => 0 := by
    intro π hπ h
    simp only [crossing, Finset.mem_filter] at hπ
    simp only [tensor, pure_apply]
    refine Eq.trans (congrArg (a * ·) (psi_apply _)) ?_
    simp only [reindex, castKernel]
    rw [show Fin.append (fun _ : Fin (1 + k) => (0 : Fin 2)) (fun _ : Fin (1 + 0) => 1) = psiLast k
      from rfl, koszulSign_psiLast]
    have hx : ∀ x : Fin (2 + (k + 0)) → Pt, x = origin (2 + (k + 0)) :=
      fun x => Subsingleton.elim _ _
    rw [hx (_ ∘ Fin.cast h)]
    have p0 : (π ⟨0, by omega⟩ : ℕ) < 1 + k + (1 + 0) := (π _).isLt
    have p1 : (π ⟨1, by omega⟩ : ℕ) < 1 + k + (1 + 0) := (π _).isLt
    have hne : (π ⟨0, by omega⟩ : ℕ) ≠ π ⟨1, by omega⟩ := fun e => by
      simpa using π.injective (Fin.ext e)
    have hK : oddKernel c (origin (2 + (k + 0)) ∘ Fin.castAdd (k + 0))
        (((psiLast k ∘ π) ∘ Fin.cast h) ∘ Fin.castAdd (k + 0)) = c := by
      refine if_pos ?_
      by_cases h1 : (π ⟨0, by omega⟩ : ℕ) < 1 + k
      · left
        funext i
        fin_cases i
        · exact (psiLast_apply k _).trans (if_pos h1)
        · exact (psiLast_apply k _).trans (if_neg fun h2 => hπ.2 ⟨fun _ => h2, fun _ => h1⟩)
      · right
        funext i
        fin_cases i
        · exact (psiLast_apply k _).trans (if_neg h1)
        · exact (psiLast_apply k _).trans (if_pos (show (π ⟨1, _⟩ : ℕ) < 1 + k by omega))
    have hw : ((psiLast k ∘ π) ∘ Fin.cast h) ∘ Fin.natAdd 2 = fun _ => 0 := by
      funext i
      refine (psiLast_apply k _).trans (if_pos ?_)
      have hb := (π (Fin.cast h (Fin.natAdd 2 i))).isLt
      have d0 : (π (Fin.cast h (Fin.natAdd 2 i)) : ℕ) ≠ π ⟨0, by omega⟩ := fun e => by
        have := π.injective (Fin.ext e)
        simp [Fin.ext_iff] at this
        try omega
      have d1 : (π (Fin.cast h (Fin.natAdd 2 i)) : ℕ) ≠ π ⟨1, by omega⟩ := fun e => by
        have := π.injective (Fin.ext e)
        simp [Fin.ext_iff] at this
        try omega
      have := hπ.2
      by_cases h1 : (π ⟨0, by omega⟩ : ℕ) < 1 + k
      · have : ¬(π ⟨1, by omega⟩ : ℕ) < 1 + k := fun h2 => hπ.2 ⟨fun _ => h2, fun _ => h1⟩
        omega
      · omega
    show a * ((-1 : ℝ) ^ _ * (1 * (oddKernel c _ _ * w _ _))) = _
    rw [hK, hw]
    simp [FieldBundle.wordDegree, Function.comp_def, origin]
    exact (mul_assoc a c _).symm
  simp only [crossContract, pure_apply]
  rw [Finset.sum_congr rfl fun π hπ => key π (by simpa [crossing] using hπ) _, Finset.sum_const,
    nsmul_eq_mul]
  simp only [crossing]
  ring

/-- The antifield as a series. -/
def psiSeries : Series doubleBundle
  | 0, 1 => psi
  | _, _ => 0

theorem crossContract_pure_zero (K : Kernel doubleBundle 2) {k l : ℕ} (a : ℝ) :
    crossContract K (pure (1 + k) a) (0 : Functional doubleBundle (1 + l)) = 0 := by
  funext w
  simp [crossContract, tensor, pure_apply]

/-- The bracket of a series in `φ` with `ψ`. -/
theorem regularisedBracket_psi (c : ℝ) (f : ℕ → ℕ → ℝ) (i m : ℕ) (w : Kernel doubleBundle m) :
    regularisedBracket (oddKernel c) (pureSeries f) psiSeries i m w =
      -(1 / 2 * (crossing m 0).card * f i (1 + m) * c) * w (origin m) fun _ => 0 := by
  have h : seriesCross (oddKernel c) (pureSeries f) psiSeries i m =
      pure m (1 / 2 * (crossing m 0).card * f i (1 + m) * c) := by
    simp only [seriesCross, Finset.sum_apply]
    rw [Finset.sum_eq_single (i, 0)]
    · show ∑ p : antidiagonal m, _ = _
      rw [Finset.sum_eq_single ⟨(m, 0), by simp⟩]
      · show castFunctional _ (crossContract (k := m) (l := 0) _ (pure (1 + m) (f i (1 + m))) psi)
          = _
        rw [crossContract_pure_psi, castFunctional_pure]
      · rintro ⟨⟨a, b⟩, hab⟩ _ hp
        rcases b with _ | b
        · exact absurd (Subtype.ext (by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            ext <;> simp at this ⊢ <;> omega)) hp
        · show castFunctional _ (crossContract _ _ (psiSeries 0 (1 + (b + 1)))) = _
          rw [show psiSeries 0 (1 + (b + 1)) = 0 by
            rw [show 1 + (b + 1) = b + 2 by omega]; rfl]
          show castFunctional _ (crossContract _ (pure _ _) _) = _
          rw [crossContract_pure_zero]
          rfl
      · simp
    · rintro ⟨a, b⟩ hab hne
      have hb : b ≠ 0 := by
        rintro rfl
        exact hne (by simpa using hab)
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      show ∑ p : antidiagonal m, _ = _
      refine Finset.sum_eq_zero fun p _ => ?_
      show castFunctional _ (crossContract _ (pure _ _) 0) = _
      rw [crossContract_pure_zero]
      rfl
    · simp
  show -seriesCross _ _ _ i m (parity w) = _
  rw [h, pure_apply]
  simp [parity, FieldBundle.wordDegree]

/-- The bracket of `φ³` with `ψ` at the kernel of the pairing is `3 φ²`, as for `bracketId`. -/
theorem regularisedBracket_cubic :
    regularisedBracket (oddKernel (-1)) (pureSeries cubic) psiSeries 0 2 (word fun _ => 0) = 6 ∧
      regularisedBracket (oddKernel (-1)) (pureSeries fun i k => if i = 0 ∧ k = 1 then 1 else 0)
        psiSeries 0 0 (word fun _ => 0) =
      bracketId volume (fun _ => omegaInv) (coordJet 0) (coordJet 1) 0 (fun _ _ => 1) := by
  refine ⟨?_, ?_⟩
  · rw [regularisedBracket_psi]
    simp [cubic, word]
    rw [show #(crossing 2 0) = 2 from card_crossing_two]
    norm_num
  · rw [regularisedBracket_psi, bracketId_coordinates.1]
    simp [word, card_crossing.1]

/-- The bracket is what the Laplacian of a product leaves over: `φ` and `ψ` have none alone, and
`Δ (φ ψ) = {φ, ψ}`. -/
theorem regularisedBracket_product (c : ℝ) :
    regularisedBracket (oddKernel c) (pureSeries fun i k => if i = 0 ∧ k = 1 then 1 else 0)
        psiSeries 0 0 (word fun _ => 0) =
      bvLaplacian (oddKernel c) (m := 0) (shuffleProduct (k := 1) (l := 1) (pure 1 1) psi)
        (word fun _ => 0) := by
  rw [regularisedBracket_psi, card_crossing.1]
  have hu : shuffles 1 1 = ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by decide
  simp only [bvLaplacian, contract, shuffleProduct, hu]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [tensor, pure_apply, psi_apply, insertKernel, oddKernel, reindex, koszulSign, parity, word,
    FieldBundle.wordDegree, Fin.prod_univ_two, Fin.append, Fin.addCases, funext_iff,
    Fin.forall_fin_two, Equiv.swap_apply_def]
  ring

/-- The differential of the antifield: `q φ + 3 φ² + ħ a`. -/
theorem isObservableDifferential_psi (q a : ℝ) :
    (quantumCubed q a).IsObservableDifferential (fun _ => psiSeries)
        (fun _ => pureSeries fun i k =>
          if i = 0 ∧ k = 1 then q else if i = 0 ∧ k = 2 then 6 else if i = 1 ∧ k = 0 then a else 0) ∧
      ¬(quantumCubed 1 a).IsObservableDifferential (fun _ => psiSeries) (fun _ => 0) := by
  have hB : ∀ Φ K, IsRegularisedKernel (G := gaugeCubed q) Φ K → ∀ i m (w : Kernel doubleBundle m),
      opDerivation (matOp (qMat q)) (psiSeries i m) w +
          regularisedBracket K (pureSeries (corrected a)) psiSeries i m w +
        hbarShift (fun _ => bvLaplacian K) psiSeries i m w =
      pure m (if i = 0 ∧ m = 1 then q else if i = 0 ∧ m = 2 then 6 else
        if i = 1 ∧ m = 0 then a else 0) w := by
    intro Φ K hK i m w
    have hQ : opDerivation (matOp (qMat q)) (psiSeries i m) w =
        pure m (if i = 0 ∧ m = 1 then q else 0) w := by
      rcases i with _ | i
      · rcases m with _ | _ | m
        · simp [opDerivation, pure_apply]
        · simp [opDerivation, psiSeries, psi_apply, applyAt, matOp, qMat, parity, pure_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, FieldBundle.wordDegree, Function.update]
          exact Or.inl (congrArg _ (funext fun i => by fin_cases i; simp))
        · simp [opDerivation, psiSeries, pure_apply]
      · simp [opDerivation, psiSeries, pure_apply]
    have hL : hbarShift (fun _ => bvLaplacian K) psiSeries i m w = 0 := by
      rcases i with _ | i
      · rfl
      · have : psiSeries i (2 + m) = 0 := by
          rw [show 2 + m = m + 2 by omega]
          rcases i with _ | i <;> rfl
        simp [hbarShift, this, bvLaplacian, contract]
    rw [hQ, hL, isRegularisedKernel_cubed hK, regularisedBracket_psi, add_zero]
    simp only [pure_apply, ← add_mul]
    congr 1
    by_cases h2 : i = 0 ∧ m = 2
    · obtain ⟨rfl, rfl⟩ := h2
      simp [corrected]
      rw [show #(crossing 2 0) = 2 from card_crossing_two]
      norm_num
    · by_cases h0 : i = 1 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp [corrected, card_crossing.1]
      · have : corrected a i (1 + m) = 0 := by
          simp only [corrected]
          rw [if_neg fun h => h2 ⟨h.1, by omega⟩, if_neg fun h => h0 ⟨h.1, by omega⟩]
        simp [this, h2, h0]
  refine ⟨fun Φ K hK i m w _ => (hB Φ K hK i m w).symm, fun h => ?_⟩
  have h2 := h ⟨mixed 0, isParametrix_cubed 1 0⟩ (oddKernel (-1)) ?_ 0 2 (word fun _ => 0)
    (isTestKernel _)
  · change (0 : ℝ) = opDerivation (matOp (qMat 1)) (psiSeries 0 2) _ +
      regularisedBracket _ (pureSeries (corrected a)) psiSeries 0 2 _ + 0 at h2
    rw [regularisedBracket_psi] at h2
    simp [opDerivation, psiSeries, corrected, word] at h2
    simpa [h2] using card_crossing_two
  · have := isRegularisedKernel_oddKernel (toFree (⟨mixed 0, isParametrix_cubed 1 0⟩ :
      Parametrix (gaugeCubed 1)))
    simp only [scale, zero_mul, mul_zero, sub_zero] at this
    exact this

/-- `φψ`. -/
def mixedSeries : Series doubleBundle
  | 0, 2 => mixed 1
  | _, _ => 0

/-- The BV Laplacian takes `φψ` to `ħ`. -/
theorem isObservableDifferential_mixed {O' : (freeQuantisation 0 0).Family}
    (h : (freeQuantisation 0 0).IsObservableDifferential (fun _ => mixedSeries) O') :
    O' (param 0 0 0) 1 0 (fun _ _ => 1) = 1 := by
  have hk := isRegularisedKernel_oddKernel (param 0 0 0)
  rw [scale_param, mul_zero, mul_zero, sub_zero] at hk
  rw [h _ _ hk 1 0 _ (isTestKernel _)]
  have hb : regularisedBracket (oddKernel (-1)) (pureSeries fun _ _ => 0) mixedSeries 1 0
      (fun _ _ => 1) = 0 := by
    simp only [regularisedBracket, neg_eq_zero]
    exact seriesCross_zero_left _ _ _ _ (fun j _ => funext fun k => pure_zero k) _
  show opDerivation _ (mixedSeries 1 0) _ + regularisedBracket _ (pureSeries fun _ _ => 0) _ 1 0 _ +
    bvLaplacian _ (m := 0) (mixedSeries 0 2) _ = 1
  rw [hb]
  simp only [opDerivation, bvLaplacian, contract]
  rw [show mixedSeries 0 2 = mixed 1 from rfl]
  simp [mixed_apply, insertKernel, oddKernel, parity, FieldBundle.wordDegree,
    funext_iff, Fin.forall_fin_two]
  norm_num

/-- The sign of an odd argument: `{φ, φψ}` on the kernel of two fields takes `ψ` to `1`. -/
theorem regularisedBracket_parity :
    regularisedBracket (evenKernel 1) (pureSeries fun i k => if i = 0 ∧ k = 1 then 1 else 0)
      mixedSeries 0 1 (word fun _ => 1) = 1 := by
  have hd : crossing 0 1 =
      ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin (1 + 0 + (1 + 1))))) := by
    simp only [crossing, shuffles, StrictMono]
    decide
  simp only [regularisedBracket, seriesCross, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    jetCross, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨(0, 1), by simp⟩]
  · show -crossContract (k := 0) (l := 1) (evenKernel 1) (pure (1 + 0) 1) (mixed 1)
      (parity (word fun _ => 1)) = 1
    have hm : ∀ t : Kernel doubleBundle (1 + 1), (mixed 1 : Functional doubleBundle (1 + 1)) t =
        t (origin 2) ![0, 1] + t (origin 2) ![1, 0] := fun t =>
      (mixed_apply 1 t).trans (one_mul _)
    rw [show crossContract (k := 0) (l := 1) (evenKernel 1) (pure (1 + 0) 1) (mixed 1)
        (parity (word fun _ => 1)) =
      1 / 2 * ∑ π ∈ crossing 0 1, tensor (k := 1 + 0) (l := 1 + 1) (pure (1 + 0) 1) (mixed 1)
        (reindex π (castKernel (show 2 + (0 + 1) = 1 + 0 + (1 + 1) by omega) (insertKernel (evenKernel 1)
          (parity (word fun _ => 1))))) from by simp only [crossContract, crossing], hd]
    simp only [tensor, pure_apply, one_mul, hm]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [reindex, koszulSign, castKernel, insertKernel, evenKernel, parity, word,
      FieldBundle.wordDegree, Fin.prod_univ_three, Fin.sum_univ_two, Equiv.swap_apply_def,
      Function.comp_def, funext_iff, Fin.forall_fin_succ, Fin.append,
      Fin.addCases, Fin.castAdd, Fin.natAdd, Fin.cast, Fin.castLE]
    norm_num
  · intro p _ hp
    have : p.1.2 = 0 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      by_contra h
      exact hp (Subtype.ext (by ext <;> simp at this ⊢ <;> omega))
    obtain ⟨⟨a, b⟩, hab⟩ := p
    obtain rfl : b = 0 := this
    show castFunctional _ (crossContract _ (pure _ _) (0 : Functional doubleBundle (1 + 0))) _ = 0
    rw [crossContract_pure_zero]
    rfl
  · simp

/-- The words `ψψ` and `φψψ`, without symmetrising. -/
def antifieldWords : Series doubleBundle
  | 0, 2 => ofCoeff fun α => if α = ![1, 1] then 1 else 0
  | 0, 3 => ofCoeff fun α => if α = ![0, 1, 1] then 1 else 0
  | _, _ => 0

/-- On odd arguments both `Q` and `Δ` carry the parity sign. -/
theorem isObservableDifferential_parity (q : ℝ) {O' : (freeQuantisation q 0).Family}
    (h : (freeQuantisation q 0).IsObservableDifferential (fun _ => antifieldWords) O') :
    O' (param q 0 0) 0 2 (word ![0, 1]) = -q ∧ O' (param q 0 0) 1 1 (word ![1]) = -1 / 2 := by
  have hk := isRegularisedKernel_oddKernel (param q 0 0)
  rw [scale_param, zero_mul, mul_zero, sub_zero] at hk
  refine ⟨(h _ _ hk 0 2 _ (isTestKernel _)).trans ?_, (h _ _ hk 1 1 _ (isTestKernel _)).trans ?_⟩
  all_goals
    simp only [regularisedBracket, freeQuantisation]
    rw [seriesCross_zero_left (A := pureSeries fun _ _ => 0) _ _ _ _
      (fun j _ => funext fun k => pure_zero k) _]
  · simp [hbarShift, opDerivation, applyAt, antifieldWords, matOp, qMat, parity, word, ofCoeff,
      FieldBundle.wordDegree, Fin.sum_univ_two, sum_word_two, Matrix.mulVec, dotProduct,
      funext_iff, Fin.forall_fin_two, Finset.sum_filter]
  · simp [hbarShift, opDerivation, antifieldWords, bvLaplacian, contract, insertKernel,
      oddKernel, parity, word, ofCoeff, FieldBundle.wordDegree, funext_iff, Fin.forall_fin_succ]
    rw [Finset.sum_eq_single ![0, 1, 1]]
    · rw [show (![0, 1, 1] : Fin 3 → Fin 2) 2 = 1 from rfl]
      norm_num
    · intro x _ hx
      split_ifs with h2 h01 h3 <;> first | rfl | simp
      exact absurd (funext fun i => by fin_cases i <;> simp [h3.1, h3.2.1, h2]) hx
    · simp

/-- The square of the value on the field, a functional that is not linear. -/
def notLinear : Series doubleBundle
  | 1, 1 => fun s => (s (origin 1) fun _ => 0) * (s (origin 1) fun _ => 0)
  | _, _ => 0

/-- A series that is not linear in the test kernels is no interaction. -/
theorem not_isInteraction_notLinear : ¬IsInteraction notLinear := by
  intro h
  have := (h.isDistribution 1 1).map_smul 2 (word fun _ => 0) (isAdmissible _ _)
  simp [notLinear, word] at this

/-- A mass term modulo `ħ` is no interaction. -/
theorem not_isInteraction_mass :
    ¬IsInteraction (pureSeries fun i k => if i = 0 ∧ k = 2 then 1 else 0) := by
  intro h
  have := congrFun (h.apply_of_lt 2 (by norm_num)) (fun _ _ => 1)
  simp [pureSeries, pure_apply] at this

/-- The term `ħ ψ` of the antifield. -/
def antifieldTerm : Series doubleBundle
  | 1, 1 => ofCoeff fun α => if α = ![1] then 1 else 0
  | _, _ => 0

/-- A term of degree other than zero is no interaction. -/
theorem not_isInteraction_antifieldTerm : ¬IsInteraction antifieldTerm := by
  intro h
  have := h.isOfDegree 1 1 (fun _ α => if α = ![1] then 1 else 0) (isTestKernel _)
    fun x α hα => if_neg fun he => by
      subst he
      simp [FieldBundle.wordDegree] at hα
  simp [antifieldTerm, ofCoeff] at this

/-- A constant in order one is no interaction. -/
theorem not_isInteraction_constant :
    ¬IsInteraction (pureSeries fun i k => if i = 1 ∧ k = 0 then 1 else 0) := by
  intro h
  have := congrFun (h.apply_zero 1) (fun _ _ => 1)
  simp [pureSeries, pure_apply] at this

/-- Two fields of degree zero. -/
abbrev evenBundle : FieldBundle 0 Pt := bundle ![0, 0]

/-- The word `01` without the word `10`. -/
def asymmetric : Series evenBundle
  | 1, 2 => ofCoeff fun α => if α = ![0, 1] then 1 else 0
  | _, _ => 0

/-- A series that is not symmetric is no interaction. -/
theorem not_isInteraction_asymmetric : ¬IsInteraction asymmetric := by
  intro h
  have := h.isSymmetric 1 2 (Equiv.swap 0 1)
    (fun _ α => if α = ![0, 1] then 1 else 0) (isTestKernel _)
  simp [asymmetric, ofCoeff, sum_word_two, reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def,
    Function.comp_def, funext_iff, Fin.forall_fin_two] at this

/-- The gauge of the free field on the line. -/
abbrev lineGauge : GaugeFixing Models.lineTheory where
  op := Models.lineGauge
  isFieldOperator := Models.isFieldOperator_lineGauge
  op_op u _ := Models.lineGauge_lineGauge u
  pairing_op p u v _ _ _ _ hu := Models.pairingIntegral_lineGauge p u v hu
  isGeneralisedLaplacian := by
    have h := Models.isGeneralisedLaplacian_componentOp_one
    rw [← Models.laplacian_eq] at h
    exact h

theorem isDistribution_lineZero (k : ℕ) :
    IsDistribution (0 : Functional Models.lineFields k) :=
  Models.lineTheory.isDistribution_interaction k

theorem seriesCross_lineZero (K : Kernel Models.lineFields 2) (A : Series Models.lineFields)
    (i m : ℕ) (w : Kernel Models.lineFields m) : seriesCross K 0 A i m w = 0 := by
  simp [seriesCross, jetCross, castFunctional, crossContract, tensor]

theorem distSupport_lineZero {E : FieldBundle 1 Models.Line} (k : ℕ) :
    distSupport (0 : Functional E k) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx =>
    let ⟨_, _, _, hne⟩ := hx Set.univ isOpen_univ trivial; hne rfl

theorem isInteraction_lineZero : IsInteraction (0 : Series Models.lineFields) where
  isDistribution _ := isDistribution_lineZero
  isSymmetric _ _ _ _ _ := rfl
  isOfDegree _ _ _ _ _ := rfl
  hasProperSupport i k j C _ := by
    rw [show distSupport ((0 : Series Models.lineFields) i k) = ∅ from distSupport_lineZero k]
    simp
  apply_zero _ := rfl
  apply_of_lt _ _ := rfl

/-- The free field on the line quantised by zero. -/
def lineQuantisation : Quantisation lineGauge where
  interaction _ := 0
  isInteraction _ := isInteraction_lineZero
  exists_firstDerivative _ _ k := ⟨fun _ _ => 0, fun _ _ => isDistribution_lineZero k,
    fun _ _ _ => contMDiff_const, fun _ _ => by simp⟩
  isRGFlow _ _ P _ := ⟨fun _ => 0, rfl, rfl, fun _ => isInteraction_lineZero,
    fun i m _ w _ t => by
      cases i <;> simpa [hbarShift, contract, seriesCross_lineZero] using hasDerivAt_const t (0 : ℝ)⟩
  master_equation _ K _ i m _ w _ := by
    cases i <;>
      simp [opDerivation, hbarShift, bvLaplacian, contract, regularisedBracket, seriesCross_lineZero]
  locality _ k W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, fun _ _ x hx =>
    let ⟨_, _, _, hne⟩ := hx Set.univ isOpen_univ trivial; absurd rfl hne⟩
  tendsto_interaction _ _ _ _ _ _ := tendsto_const_nhds

theorem continuous_coord : Continuous Models.coord :=
  (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)

theorem isOpen_coord : IsOpen {x | |Models.coord x| < 1} :=
  isOpen_lt continuous_coord.abs continuous_const

/-- Observables live on open sets: zero is one on an open interval, and not on a closed one. -/
theorem isObservable_zero :
    lineQuantisation.IsObservable {x | |Models.coord x| < 1} 0 (fun _ => 0) ∧
      ¬lineQuantisation.IsObservable {x | |Models.coord x| ≤ 1} 0 (fun _ => 0) := by
  have hd (i k : ℕ) : distSupport ((0 : Series Models.lineFields) i k) ⊆ Set.univ.pi fun _ => ∅ :=
    (distSupport_lineZero k).trans_subset (Set.empty_subset _)
  refine ⟨⟨isOpen_coord, fun _ _ => isDistribution_lineZero, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ i k => ⟨∅, Set.empty_subset _, isCompact_empty, hd i k⟩,
    fun _ _ P _ => ⟨fun _ => 0, fun _ => 0, rfl, fun _ => isInteraction_lineZero,
      fun _ _ _ _ => rfl, rfl, fun _ i k => ⟨isDistribution_lineZero k, fun _ _ _ => rfl, ∅,
        Set.empty_subset _, isCompact_empty, hd i k⟩, fun i m _ w _ t => ?_, fun i m w _ t => ?_⟩,
    fun i k => ⟨∅, Set.empty_subset _, isCompact_empty, Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
      fun _ _ => hd i k⟩⟩, fun h => ?_⟩
  · cases i <;> simpa [hbarShift, contract, seriesCross_lineZero] using hasDerivAt_const t (0 : ℝ)
  · cases i <;> simpa [hbarShift, contract, seriesCross_lineZero] using hasDerivAt_const t (0 : ℝ)
  · rcases isClopen_iff.1 ⟨isClosed_le continuous_coord.abs continuous_const, h.isOpen⟩ with h | h
    · exact h.subset (show |Models.coord 0| ≤ 1 by simp [Models.coord])
    · have : |Models.coord (Models.linePoint 2)| ≤ 1 := h.superset trivial
      norm_num [Models.coord, Models.linePoint] at this

/-- The value of the field at the origin of the line, at every scale. -/
def fieldAtZero : lineQuantisation.Family
  | _, 0, 1 => FunctionalTests.evalAt (fun _ => 0) fun α => if α = ![0] then 1 else 0
  | _, _, _ => 0

/-- The field at `0` is an observable on an interval around `0`, on no half-line beside it. -/
theorem isObservable_fieldAtZero :
    lineQuantisation.IsObservable {x | |Models.coord x| < 1} 0 fieldAtZero ∧
      ¬lineQuantisation.IsObservable {x | 0 < Models.coord x} 0 fieldAtZero := by
  let δ := FunctionalTests.evalAt (deg := ![0, 1]) (fun _ : Fin 1 => (0 : Models.Line))
    (if · = ![0] then 1 else 0)
  have hcases : ∀ (Φ : Parametrix lineGauge) i k,
      (i = 0 ∧ k = 1) ∨ fieldAtZero Φ i k = 0 := fun Φ i k => by
    rcases i with _ | i <;> rcases k with _ | _ | k <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr rfl
  have hd : ∀ Φ i k, IsDistribution (fieldAtZero Φ i k) := fun Φ i k => by
    rcases hcases Φ i k with ⟨rfl, rfl⟩ | h
    · exact FunctionalTests.isDistribution_evalAt _ _
    · exact h ▸ isDistribution_lineZero k
  have hs : ∀ Φ i k, IsSymmetric (fieldAtZero Φ i k) := fun Φ i k π s _ => by
    rcases hcases Φ i k with ⟨rfl, rfl⟩ | h
    · rw [Subsingleton.elim π 1]
      congr 1
      funext x α
      simp [reindex, koszulSign]
    · rw [h]; rfl
  have hsub : ∀ Φ i k, distSupport (fieldAtZero Φ i k) ⊆ Set.univ.pi fun _ => ({0} : Set _) :=
    fun Φ i k x hx j _ => by
      rcases hcases Φ i k with ⟨rfl, rfl⟩ | h
      · rw [FunctionalTests.distSupport_evalAt_subset _ _ hx]
        rfl
      · rw [h, distSupport_lineZero] at hx
        exact hx.elim
  have hcompact : ∀ Φ i k, HasCompactSupportIn (fieldAtZero Φ i k) Set.univ := fun Φ i k =>
    ⟨_, Set.subset_univ _, isCompact_singleton, hsub Φ i k⟩
  refine ⟨⟨isOpen_coord, hd, hs, fun Φ i k s hst hw => ?_, hcompact, fun Φ Ψ P _ => ?_,
    fun i k => ⟨_, by simp [Models.coord], isCompact_singleton, Set.univ,
      ⟨isOpen_univ, fun _ => trivial⟩, fun Φ _ => hsub Φ i k⟩⟩, fun h => ?_⟩
  · rcases hcases Φ i k with ⟨rfl, rfl⟩ | h
    · show δ s = 0
      rw [show δ s = _ from FunctionalTests.evalAt_apply _ _ hst.1]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases hα : α = ![0]
      · subst hα
        simp [hw _ ![0] (by simp [FieldBundle.wordDegree])]
      · simp [hα]
    · rw [h]; rfl
  · refine ⟨fun _ => 0, fun _ => fieldAtZero Φ, rfl, fun _ => isInteraction_lineZero,
      fun _ _ _ _ => rfl, funext fun i => funext fun k => by
        rcases i with _ | i <;> rcases k with _ | _ | k <;> rfl, fun _ i k => ⟨hd Φ i k, hs Φ i k, hcompact Φ i k⟩,
      fun i m _ w _ t => ?_, fun i m w _ t => ?_⟩
    · cases i <;> simpa [hbarShift, contract, seriesCross_lineZero] using hasDerivAt_const t (0 : ℝ)
    · have hz : hbarShift (fun _ => contract P) (fieldAtZero Φ) i m w = 0 := by
        rcases i with _ | j
        · rfl
        · rcases hcases Φ j (2 + m) with ⟨-, h⟩ | h
          · omega
          · simp [hbarShift, contract, h]
      simpa [hz, seriesCross_lineZero] using hasDerivAt_const t (fieldAtZero Φ i m w)
  · obtain ⟨C, hCU, -, W, hW, hC⟩ := h.support 0 1
    obtain ⟨Φ, hΦ⟩ := lineGauge.exists_isWithin hW
    have h1 : (fun _ : Fin 1 => (0 : Models.Line)) ∈ distSupport (fieldAtZero Φ 0 1) := by
      show _ ∈ distSupport δ
      rw [FunctionalTests.distSupport_evalAt (α := ![0]) _ _ (by simp)]
      rfl
    have := hCU (hC Φ hΦ h1 0 trivial)
    simp [Models.coord] at this

/-- The field at `0` has no smooth first derivative: observables may be any distributions. -/
theorem not_isFirstDerivative_fieldAtZero (Φ : Parametrix lineGauge) :
    ¬∃ δ, IsFirstDerivative Models.lineTheory.density (fieldAtZero Φ 0 (1 + 0)) δ := by
  rintro ⟨δ, hδ⟩
  let one : Kernel Models.lineFields 0 := fun _ _ => 1
  have hone : IsTestKernel one := ⟨contMDiff_const, (Set.toFinite _).isCompact.of_isClosed_subset
    (isClosed_tsupport _) (Set.subset_univ _)⟩
  have hg : Continuous fun x => δ x (0 : Fin 2) one :=
    (hδ.contMDiff_apply (0 : Fin 2) one hone).continuous
  have key : ∀ f : Models.Line → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, f x • δ x (0 : Fin 2) one = f 0 := by
    intro f hf hc
    let s : Kernel Models.lineFields (1 + 0) :=
      fun y (α : Fin 1 → Fin 2) => if α 0 = 0 then f (y 0) else 0
    have hs : IsTestKernel s := by
      refine ⟨(Models.isSmoothKernel_iff _).mpr (contDiff_pi.mpr fun α => ?_),
        .intro (isCompact_univ_pi fun _ : Fin 1 => hc.isCompact) fun y hy => funext fun α => ?_⟩
      · by_cases hα : α 0 = (0 : Fin 2)
        · simp only [s, if_pos hα]
          exact hf.comp (contDiff_apply ℝ Models.Line (0 : Fin 1))
        · simp only [s, if_neg hα]
          exact contDiff_const
      · have : f (y 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => hy fun i _ => by
          rwa [show i = 0 from Fin.ext (by omega)]
        simp [s, this]
    have hv : ∀ x (c : Fin 2),
        δ x c (sliceFirst x c s) = if c = 0 then f x • δ x (0 : Fin 2) one else 0 := fun x c => by
      have e : sliceFirst x c s = (if c = 0 then f x else 0) • one := by
        funext y α
        simp [sliceFirst, s, one, Fin.append, Fin.addCases]
      rw [e, (hδ.isDistribution x c).map_smul _ _ (hone.isAdmissible _)]
      by_cases hc : c = 0 <;> simp [hc]
    have h := hδ.apply_eq s hs
    have h0 : fieldAtZero Φ 0 (1 + 0) s = f 0 := by
      show FunctionalTests.evalAt (deg := ![0, 1]) (fun _ : Fin 1 => (0 : Models.Line)) _ s = _
      rw [FunctionalTests.evalAt_apply _ _ hs.1, Finset.sum_eq_single ![0]]
      · simp [s]
      · intro α _ hα
        simp [hα]
      · simp
    rw [h0] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (Eq.trans (Finset.sum_congr rfl fun c _ => hv x c) (by simp)).symm
  have hzero : ∀ᵐ x : Models.Line, x ∈ ({0}ᶜ : Set Models.Line) → δ x (0 : Fin 2) one = 0 :=
    isOpen_compl_singleton.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn _) fun f hf hc hsub => by
        rw [key f hf hc]
        exact image_eq_zero_of_notMem_tsupport fun h => hsub h rfl
  let f : ContDiffBump (0 : Models.Line) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 := key f f.contDiff f.hasCompactSupport
  rw [integral_eq_zero_of_ae] at h1
  · simp [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)] at h1
  · filter_upwards [hzero, measure_eq_zero_iff_ae_notMem.mp
      (measure_singleton (μ := (volume : Measure Models.Line)) 0)] with x hx hx0
    simp [hx hx0]

/-- No quantisation of the free field on the line has the correction `ħ φ(0)`: it solves all the
equations, but its first derivative is a delta function. -/
theorem not_exists_quantisation_delta : ¬∃ I : Quantisation lineGauge, ∀ Φ w, IsTestKernel w →
    I.interaction Φ 1 1 w = w (fun _ => 0) fun _ => (0 : Fin 2) := by
  rintro ⟨I, hI⟩
  obtain ⟨Φ, -⟩ := lineGauge.exists_isWithin ⟨isOpen_univ, fun _ => trivial⟩
  obtain ⟨δ, hδ⟩ := I.exists_firstDerivative Φ 1 0
  refine not_isFirstDerivative_fieldAtZero Φ ⟨δ, hδ.1, hδ.2, fun s hs => ?_⟩
  rw [← hδ.apply_eq s hs, hI Φ s hs]
  refine (FunctionalTests.evalAt_apply (deg := ![0, 1]) _ _ hs.1).trans ?_
  rw [Finset.sum_eq_single fun _ => 0]
  · simp [funext_iff]
  · intro α _ hα
    have : α ≠ ![0] := fun h => hα (h.trans (by ext; simp))
    simp [this]
  · simp

/-- A scalar field on the line. -/
abbrev lineBundle : FieldBundle 1 (FunctionalTests.Space 1) := FunctionalTests.trivialBundle 1 ![0]

/-- The term `ħ ∫ φ` on the line. -/
def lineTadpole : Series lineBundle
  | 1, 1 => FunctionalTests.pairing fun _ _ => 1
  | _, _ => 0

/-- `ħ ∫ φ` on the line is an interaction, though its support is not compact. -/
theorem isInteraction_lineTadpole :
    IsInteraction lineTadpole ∧ ¬HasCompactSupportIn (lineTadpole 1 1) Set.univ := by
  have hs : distSupport (lineTadpole 1 1) = Set.univ := FunctionalTests.pairing_one.2.1
  have hz : ∀ k, IsDistribution (0 : Functional lineBundle k) := fun k =>
    ⟨fun _ _ _ _ => (add_zero _).symm, fun _ _ _ => (mul_zero _).symm, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  have hcases : ∀ i k, (i = 1 ∧ k = 1) ∨ lineTadpole i k = 0 := fun i k => by
    rcases i with _ | _ | i <;> rcases k with _ | _ | k <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr rfl
  refine ⟨⟨fun i k => ?_, fun i k π s _ => ?_, fun i k s _ hw => ?_, fun i k j C hC => ?_,
    fun i => ?_, fun k hk => ?_⟩, FunctionalTests.pairing_one.2.2.1⟩
  · rcases hcases i k with ⟨rfl, rfl⟩ | h
    · exact FunctionalTests.pairing_one.1
    · exact h ▸ hz k
  · rcases hcases i k with ⟨rfl, rfl⟩ | h
    · rw [Subsingleton.elim π 1]
      congr 1
      funext x α
      simp [reindex, koszulSign]
    · rw [h]; rfl
  · have e : s = 0 := funext fun x => funext fun α =>
      hw x α (by simp [FieldBundle.wordDegree, Subsingleton.elim _ (0 : Fin 1)])
    rcases hcases i k with ⟨rfl, rfl⟩ | h
    · subst e
      show FunctionalTests.pairing _ (0 : Kernel lineBundle 1) = 0
      simp [FunctionalTests.pairing]
    · rw [h]; rfl
  · rcases hcases i k with ⟨rfl, rfl⟩ | h
    · rw [hs, Set.univ_inter, show {x : Fin 1 → FunctionalTests.Space 1 | x j ∈ C} =
        (fun a (_ : Fin 1) => a) '' C from Set.ext fun x =>
        ⟨fun hx => ⟨x j, hx, funext fun l => by rw [Subsingleton.elim l j]⟩,
          fun ⟨a, ha, e⟩ => e ▸ ha⟩]
      exact hC.image (continuous_pi fun _ => continuous_id)
    · rw [h, distSupport_lineZero, Set.empty_inter]
      exact isCompact_empty
  · rcases hcases i 0 with ⟨-, h⟩ | h
    · cases h
    · exact h
  · rcases hcases 0 k with ⟨h, -⟩ | h
    · cases h
    · exact h

/-- Observables have compact support at every scale: `ħ ∫ φ` over the whole line does not flow,
not even along `0`. -/
theorem not_isObservableFlow_lineTadpole : ¬∃ R, IsObservableFlow 0 0 lineTadpole R := by
  rintro ⟨R, γ, η, -, -, h0, -, hη, -, -⟩
  obtain ⟨C, hC, hc, h⟩ := (hη 0 1 1).2.2
  exact isInteraction_lineTadpole.2 ⟨C, hC, hc, fun x hx => h fun W hW hxW =>
    let ⟨s, hs, hsW, hne⟩ := hx W hW hxW; ⟨s, hs, hsW, (h0 1 1 s hs).trans_ne hne⟩⟩

/-- The term `ħ (∫ φ)²` on the line. -/
def lineSquare : Series lineBundle
  | 1, 2 => FunctionalTests.pairing fun _ _ => 1
  | _, _ => 0

/-- `ħ (∫ φ)²` is made of symmetric functionals, but its support is not proper. -/
theorem not_isInteraction_lineSquare :
    IsDistribution (lineSquare 1 2) ∧ IsSymmetric (lineSquare 1 2) ∧ ¬IsInteraction lineSquare := by
  have hd := FunctionalTests.distSupport_pairing (n := 1) (deg := ![0]) (k := 2)
    (f := fun _ _ => (1 : ℝ)) continuous_const
  have hu : tsupport (fun (_ : Fin 2 → FunctionalTests.Space 1) (_ : Fin 2 → Fin 1) => (1 : ℝ)) =
      Set.univ := Set.eq_univ_of_forall fun x => subset_tsupport _ fun h =>
        one_ne_zero (congrFun h fun _ => (0 : Fin 1))
  refine ⟨FunctionalTests.isDistribution_pairing continuous_const, fun π s hs => ?_, fun h => ?_⟩
  · have e : reindex π s = fun x α => s (x ∘ π) α := funext fun x => funext fun α => by
      simp [reindex, koszulSign, Subsingleton.elim (α ∘ π) α]
    have he : MeasurableEmbedding fun x : Fin 2 → FunctionalTests.Space 1 => x ∘ π :=
      (MeasurableEquiv.piCongrLeft (fun _ => FunctionalTests.Space 1) π).symm.measurableEmbedding
    show FunctionalTests.pairing _ _ = FunctionalTests.pairing _ s
    have hsπ := FurtherTheory.QuantumObservables.isTestKernel_reindex_perm hs π
    rw [FunctionalTests.pairing_apply _ hs.1 (hs.2.inter_right (isClosed_tsupport _)),
      FunctionalTests.pairing_apply _ hsπ.1 (hsπ.2.inter_right (isClosed_tsupport _)), e]
    exact ((volume_measurePreserving_piCongrLeft (fun _ => FunctionalTests.Space 1) π).symm
      _).integral_comp he fun x => ∑ α, (1 : ℝ) * s x α
  · have hc := h.hasProperSupport 1 2 0 {0} isCompact_singleton
    rw [show lineSquare 1 2 = FunctionalTests.pairing fun _ _ => 1 from rfl, hd, hu,
      Set.univ_inter] at hc
    have hi := hc.image (continuous_apply 1)
    rw [show (fun x : Fin 2 → FunctionalTests.Space 1 => x 1) '' {x | x 0 ∈ ({0} : Set _)} =
      Set.univ from Set.eq_univ_of_forall fun a => ⟨![0, a], rfl, rfl⟩] at hi
    exact noncompact_univ _ hi

/-- A ghost, a field and their antifields. -/
abbrev ghostBundle : FieldBundle 0 Pt := bundle ![-1, 0, 1, 2]

/-- Their pairing. -/
def ghostOmega : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- Its inverse. -/
def ghostInv : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

/-- A functional on the four fields that vanishes. -/
def ghostZero (k : ℕ) : Functional ghostBundle k := ofCoeff 0

theorem ghostZero_apply {k : ℕ} (s : Kernel ghostBundle k) : ghostZero k s = 0 := by
  simp [ghostZero, ofCoeff]

/-- The four fields without action. -/
abbrev ghosts : ClassicalTheory 0 Pt where
  bundle := ghostBundle
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_volume
  pairing _ := ghostOmega
  coevaluation _ := ghostInv
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by fin_cases a <;> fin_cases b <;> simp [ghostOmega] at h ⊢
  pairing_swap _ a b := by fin_cases a <;> fin_cases b <;> simp [ghostOmega]
  coevaluation_pairing _ a c := by
    change ∑ b : Fin 4, _ = _
    fin_cases a <;> fin_cases c <;> simp [ghostOmega, ghostInv, Fin.sum_univ_four]
  differential := matOp 0
  isEllipticComplex := isEllipticComplex_matOp _ (fun a c h => absurd rfl h) (mul_zero _)
  pairing_differential p u v _ _ _ _ _ := by simp [pairingIntegral, matOp]
  interaction := ghostZero
  interaction_eq_zero k _ := funext ghostZero_apply
  isDistribution_interaction k := isDistribution_ofCoeff _
  isSymmetric_interaction k π s _ := by simp [ghostZero_apply]
  isOfDegree_interaction k s _ _ := ghostZero_apply s
  isLocalFunctional_interaction k := ⟨0, ⟨0, fun u _ => contMDiff_pow _, fun u v _ _ => by simp,
    fun c u _ => by simp, fun fs hl _ u _ => by
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      simp [iteratedCommutator, commutator]⟩, fun s _ => by simp [ghostZero_apply]⟩
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional, ghostZero_apply]

/-- Their gauge fixing by zero. -/
abbrev gaugeGhosts : GaugeFixing ghosts where
  op := matOp 0
  isFieldOperator := isFieldOperator_matOp _ (-1) fun a c h => absurd rfl h
  op_op u _ := funext fun x => by simp [matOp]
  pairing_op p u v _ _ _ _ _ := by simp [pairingIntegral, matOp]
  isGeneralisedLaplacian :=
    ⟨by
      have h : (fun u => ghosts.differential (matOp (deg := ![-1, 0, 1, 2]) 0 u) +
          matOp (deg := ![-1, 0, 1, 2]) 0 (ghosts.differential u)) =
          matOp (deg := ![-1, 0, 1, 2]) 0 := by funext u x; simp [matOp]
      rw [h]; exact isFieldOperator_matOp 0 0 fun _ _ hac => absurd rfl hac,
    by
      have h : (fun u => ghosts.differential (matOp (deg := ![-1, 0, 1, 2]) 0 u) +
          matOp (deg := ![-1, 0, 1, 2]) 0 (ghosts.differential u)) =
          matOp (deg := ![-1, 0, 1, 2]) 0 := by funext u x; simp [matOp]
      rw [h]; exact isDiffOpOfOrder_matOp 0 2,
    fun x => ⟨0, fun y hy => absurd (by
      refine ContinuousLinearMap.ext fun (z : Pt) => ?_
      rw [Subsingleton.elim z 0]
      exact y.map_zero) hy, fun f _ v => by
      simp [FieldOp.symbol, iteratedCommutator, commutator, matOp]
      exact Or.inl rfl⟩⟩

theorem transpose_zero (u : Pt → Fin 4 → ℝ) :
    transpose volume (matOp (deg := ![-1, 0, 1, 2]) 0) u = 0 := by
  have hex : IsTranspose volume (matOp (deg := ![-1, 0, 1, 2]) 0)
      (matOp (deg := ![-1, 0, 1, 2]) 0) :=
    ⟨⟨0, isDiffOpOfOrder_matOp _ 0⟩, fun u v _ _ _ _ => by simp [matOp]⟩
  have hsp : IsTranspose volume (matOp (deg := ![-1, 0, 1, 2]) 0)
      (transpose volume (matOp (deg := ![-1, 0, 1, 2]) 0)) :=
    Classical.epsilon_spec (p := IsTranspose volume (matOp (deg := ![-1, 0, 1, 2]) 0)) ⟨_, hex⟩
  funext x a
  obtain rfl : x = 0 := Subsingleton.elim _ _
  have e1 := hsp.2 (fun _ => Pi.single a 1) u (contMDiff_point _) (hasCompactSupport_point _)
    (contMDiff_point _) (hasCompactSupport_point _)
  simpa [matOp, integral_point, Pi.single_apply, ite_mul] using e1.symm

theorem applyAt_zero {k : ℕ} (i : Fin k) (t : Kernel ghostBundle k) :
    applyAt 1 (transpose volume (matOp (deg := ![-1, 0, 1, 2]) 0)) i t = 0 := by
  funext x α
  simp [applyAt, transpose_zero]

/-- The zero parametrix. -/
theorem isParametrix_ghosts : IsParametrix gaugeGhosts (ghostZero 2) where
  isDistribution := isDistribution_ofCoeff _
  isSymmetric π s _ := by simp [ghostZero_apply]
  isOfDegree s _ _ := ghostZero_apply s
  hasProperSupport := hasProperSupport_ofCoeff _
  closed t _ := by simp [ghostZero_apply]
  exists_smooth := by
    refine ⟨fun _ α => -ghostInv (α 0) (α 1), contMDiff_pow _, fun t _ => ?_⟩
    rw [ghostZero_apply, zero_sub, diagonalIntegral, kernelIntegral, integral_point, integral_point,
      integral_point, ← Finset.sum_neg_distrib]
    rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp
      fun α => -ghostInv (α 0) (α 1) * t ![0, 0] α, Fintype.sum_prod_type]
    simp [finTwoArrowEquiv, ← Finset.sum_neg_distrib]

/-- The zero parametrix of the four fields. -/
def ghostParam : Parametrix gaugeGhosts := ⟨ghostZero 2, isParametrix_ghosts⟩

/-- The inverse pairing as a kernel. -/
def ghostKernel : Kernel ghostBundle 2 := fun _ α => ghostInv (α 0) (α 1)

theorem propagator_ghosts (Φ : Parametrix gaugeGhosts) (t : Kernel ghostBundle 2) :
    propagator Φ t = 0 := by
  show 1 / 2 * ∑ i, Φ.1 (applyAt 1 (transpose volume (matOp (deg := ![-1, 0, 1, 2]) 0)) i t) = 0
  simp only [applyAt_zero]
  have h := Φ.2.isDistribution.map_smul 0 0 (isAdmissible _ _)
  simp at h
  simp [h]

theorem isRegularisedKernel_ghosts (Φ : Parametrix gaugeGhosts) :
    IsRegularisedKernel Φ ghostKernel := by
  refine ⟨contMDiff_pow _, fun t _ => ?_⟩
  simp only [propagator_ghosts, Finset.sum_const_zero, sub_zero]
  show diagonalIntegral volume (fun _ => ghostInv) t = kernelIntegral volume ghostKernel t
  rw [diagonalIntegral, kernelIntegral, integral_point, integral_point, integral_point]
  rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp
    fun α => ghostKernel ![0, 0] α * t ![0, 0] α, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv, ghostKernel]

/-- The coefficient of `c φ φ*` on a word. -/
def anomalyCoeff (α : Fin 3 → Fin 4) : ℝ :=
  if α = ![0, 1, 2] ∨ α = ![0, 2, 1] ∨ α = ![1, 0, 2] then 1
  else if α = ![2, 0, 1] ∨ α = ![1, 2, 0] ∨ α = ![2, 1, 0] then -1 else 0

/-- The term `ħ c φ φ*`. -/
def anomalous : Series ghostBundle
  | 1, 3 => ofCoeff anomalyCoeff
  | _, k => ghostZero k

/-- A term whose BV Laplacian is not zero does not quantise. -/
theorem not_anomalous :
    ¬∃ I : Quantisation gaugeGhosts, ∀ Φ, I.interaction Φ = anomalous := by
  rintro ⟨I, hI⟩
  have h := I.master_equation ghostParam ghostKernel (isRegularisedKernel_ghosts _) 2 1 one_pos
    (fun _ α => if α = ![0] then 1 else 0) (isTestKernel _)
  rw [hI] at h
  change opDerivation (matOp 0) (anomalous 2 1) _ +
    bvLaplacian ghostKernel (m := 1) (anomalous 1 3) _ + _ = 0 at h
  have hb : ∀ p : antidiagonal 1, ∀ q ∈ antidiagonal 2,
      anomalous q.1 (1 + p.1.1) = ghostZero _ := by
    intro p q _
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    rcases Nat.lt_or_ge (1 + p.1.1) 3 with h3 | h3
    · generalize 1 + p.1.1 = k at h3 ⊢
      generalize q.1 = j
      rcases j with _ | _ | j <;> rcases k with _ | _ | _ | k <;> first | omega | rfl
    · omega
  have hc : regularisedBracket ghostKernel anomalous anomalous 2 1
      (fun _ α => if α = ![0] then 1 else 0) = 0 := by
    simp only [regularisedBracket, seriesCross, Finset.sum_apply, jetCross, neg_eq_zero]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
    simp [hb p q hq, castFunctional, crossContract, tensor, ghostZero_apply]
  rw [hc] at h
  simp only [anomalous, opDerivation, bvLaplacian, contract] at h
  rw [show ∀ f : (Fin 1 → Fin 4) → ℝ, ∀ s, ofCoeff (deg := ![-1, 0, 1, 2]) anomalyCoeff s =
    ∑ α : Fin 3 → Fin 4, anomalyCoeff α * s (origin 3) α from fun _ _ => rfl] at h
  · rw [← Finset.sum_subset (Finset.subset_univ ({![1, 2, 0], ![2, 1, 0]} :
        Finset (Fin 3 → Fin 4))), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    · simp [anomalyCoeff, ghostKernel, ghostInv, insertKernel, parity, ghostZero_apply,
        FieldBundle.wordDegree, Function.comp_def, funext_iff, Fin.forall_fin_succ] at h
    · intro α _ hα
      by_cases h0 : anomalyCoeff α = 0
      · simp [h0]
      · have : α = ![0, 1, 2] ∨ α = ![0, 2, 1] ∨ α = ![1, 0, 2] ∨ α = ![2, 0, 1] := by
          simp only [anomalyCoeff] at h0
          revert h0 hα
          split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
        rcases this with rfl | rfl | rfl | rfl <;>
          simp [ghostKernel, ghostInv, insertKernel, parity, Function.comp_def, funext_iff,
            Fin.forall_fin_succ]
  · exact 0

/-- An interaction of two separate points is not local, though zero is a parametrix. -/
theorem not_quantisation_apart :
    ¬∃ I : Quantisation FreePair.gauge, ∀ Φ, I.interaction Φ = FreePair.apartSeries := by
  rintro ⟨I, hI⟩
  obtain ⟨W', -, hW'⟩ := I.locality 1 2 {x : Fin 2 → FreePair.Pair | x 0 = x 1}
    ⟨isOpen_discrete _, fun _ => rfl⟩
  have h := hW' FreePair.zeroParametrix (FreePair.isWithin_zeroParametrix W')
  rw [hI] at h
  simpa using h FreePair.mem_distSupport_apart

/-- The support of an observable is bound at small scales only: with a mass at one of two points the
value of the field at the other is an observable on that other point, though at a scale whose
propagator joins the two points it also has a value of the field at the first. -/
theorem exists_isObservable_not_subset :
    ∃ (G : GaugeFixing FreePair.theory) (I : Quantisation G) (O : I.Family),
      I.IsObservable {.left} 0 O ∧
        ∃ Φ, ¬distSupport (O Φ 1 1) ⊆ Set.univ.pi fun _ => {FreePair.Pair.left} := by
  obtain ⟨Φ, hΦ⟩ := FreePair.exists_drift_eq_one
  refine ⟨_, FreePair.massQuantisation, _, FreePair.isObservable_drifted, Φ, fun h => ?_⟩
  simp only [hΦ, FreePair.drifted] at h
  simpa using h FreePair.right_mem_distSupport 0 trivial

/-- The propagators between two points tend to zero with their coefficients. -/
theorem propagatorsTendToZero_pair :
    PropagatorsTendToZero fun j : ℕ => FreePair.scale (1 / (j + 1)) := fun u _ _ => by
  let v : FreePair.Pair → Fin 2 → ℝ := fun x a =>
    if a = 0 then (match x with | .left => u .right | .right => u .left) (0 : Fin 2) else 0
  refine ⟨fun j => (1 / (j + 1) : ℝ) • v, fun _ => FreePair.contMDiff_of_pair _, fun j u' _ _ => ?_,
    fun r L hL C _ => ?_⟩
  · rw [FreePair.propagator_scale, FreePair.apart_apply, FreePair.integral_count]
    simp [pairKernel, v]
    ring
  · have h : ∀ x, Tendsto (fun j : ℕ => L ((1 / (j + 1) : ℝ) • v) x) atTop (𝓝 0) := fun x => by
      simp only [hL.map_smul _ v (FreePair.contMDiff_of_pair _), Pi.smul_apply, smul_eq_mul]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (L v x)
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 (h .left) ε hε, Metric.tendsto_nhds.1 (h .right) ε hε]
      with j h₁ h₂ x _
    rw [dist_comm]
    cases x
    exacts [h₁, h₂]

/-- The classical limit is seen at parametrices whose supports shrink to the diagonal: a family can
have the limit zero and be one along parametrices whose propagators tend to zero. -/
theorem exists_isClassicalLimit_zero_eq_one :
    ∃ (G : GaugeFixing FreePair.theory) (I : Quantisation G) (O : I.Family),
      I.IsClassicalLimit O 0 ∧
        ∃ Φ : ℕ → Parametrix G, PropagatorsTendToZero Φ ∧ ∀ j w, O (Φ j) 0 0 w = w ![] ![] := by
  classical
  refine ⟨_, FreePair.quantisation, fun Φ i k => if i = 0 ∧ k = 0 ∧ ¬Φ.IsWithin {x | x 0 = x 1} then
    FreePair.powers 1 0 else 0, fun Φ hΦ _ k w _ => ?_, _, propagatorsTendToZero_pair,
    fun j w => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hΦ {x | x 0 = x 1} Set.univ ⟨isOpen_discrete _, fun _ => rfl⟩
      (Set.toFinite _).isCompact] with j hj
    rw [if_neg fun h => h.2.2 fun x hx => hj ⟨hx, trivial⟩]
    rfl
  · have h : ¬(FreePair.scale (1 / (j + 1))).IsWithin {x | x 0 = x 1} := fun h => by
      have h0 := (FreePair.isParametrix_cross (1 / (j + 1))).isDistribution.apply_of_disjoint
        (fun x α => if x = ![.left, .right] ∧ α = ![0, 1] then 1 else 0)
        (FreePair.isAdmissible _ _) (Set.disjoint_left.2 fun x hx hx' => ?_)
      · rw [FreePair.cross_apply] at h0
        simp at h0
        exact (Nat.cast_add_one_pos j).ne' h0
      · have hxy : x = ![.left, .right] := by
          by_contra hne
          exact (isClosed_discrete _).closure_eq.subset hx (funext fun α => if_neg fun h => hne h.1)
        simpa [hxy] using h hx'
    refine (congrFun (if_pos ⟨rfl, rfl, h⟩) w).trans ?_
    simp only [FreePair.powers, one_mul, zero_mul, add_zero]
    exact congrArg₂ w (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The unit of series in `φ`. -/
def oneCoeff (i k : ℕ) : ℝ := if i = 0 ∧ k = 0 then 1 else 0

theorem card_shuffles_zero (m : ℕ) : (shuffles 0 m).card = 1 := by
  have : shuffles 0 m = {1} := by
    ext π
    simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hm : Monotone (π.symm : Fin (0 + m) → Fin (0 + m)) := by
        intro a b hab
        have ha : ∀ x : Fin (0 + m), x = Fin.natAdd 0 (Fin.cast (zero_add m) x) := fun x =>
          Fin.ext (by simp)
        rw [ha a, ha b]
        exact h.2.monotone (show (a : ℕ) ≤ b from hab)
      exact inv_eq_one.1 ((Equiv.Perm.monotone_iff π.symm).1 hm)
    · subst h
      exact ⟨fun a => a.elim0, fun a b hab => show (0 + (a : ℕ)) < 0 + b by
        have : (a : ℕ) < b := hab
        omega⟩
  rw [this, Finset.card_singleton]

theorem seriesMul_oneCoeff (f : ℕ → ℕ → ℝ) :
    seriesMul (pureSeries oneCoeff) (pureSeries f) = pureSeries f := by
  funext i m
  rw [seriesMul_pureSeries]
  refine congrArg (pure m) ?_
  rw [Finset.sum_eq_single (0, i), Finset.sum_eq_single ⟨(0, m), by simp⟩]
  · simp [oneCoeff, card_shuffles_zero]
  · intro p _ hp
    have : p.1.1 ≠ 0 := fun h => hp (Subtype.ext (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      ext <;> simp at this ⊢ <;> omega))
    simp [oneCoeff, this]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [oneCoeff, this]
  · simp

/-- The coefficients of the source `ħ φ`. -/
def source (i k : ℕ) : ℝ := if i = 1 ∧ k = 1 then 1 else 0

/-- The coefficients of `φ`. -/
def coordinate (i k : ℕ) : ℝ := if i = 0 ∧ k = 1 then 1 else 0

/-- The coefficients of `φ + ħ a`. -/
def shifted (a : ℝ) (i k : ℕ) : ℝ :=
  if i = 0 ∧ k = 1 then 1 else if i = 1 ∧ k = 0 then a else 0

theorem pureVelocity_source (p : ℝ) (i m : ℕ) (hm : 0 < m) : pureVelocity p source i m = 0 := by
  unfold pureVelocity
  rw [Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p' _ => ?_, mul_zero, add_zero]
  · rcases i with _ | i <;> simp [source]; omega
  · have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
    by_cases ha : p'.1.1 = 0
    · simp [source, show p'.1.2 ≠ 0 by omega]
    · simp [source, ha]

theorem seriesCross_source (P : Kernel doubleBundle 2) (a : ℝ) (i m : ℕ)
    (w : Kernel doubleBundle m) :
    seriesCross P (pureSeries source) (pureSeries (shifted a)) i m w =
      (if i = 1 ∧ m = 0 then P (origin 2) fun _ => 0 else 0) * w (origin m) fun _ => 0 := by
  rw [seriesCross_pureSeries, pure_apply]
  refine congrArg (· * _) ?_
  by_cases h : i = 1 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single (1, 0), Finset.sum_eq_single ⟨(0, 0), by simp⟩]
    · simp only [card_crossing.1]
      norm_num [source, shifted]
    · intro p' _ hp'
      exact absurd (Subtype.ext (by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
        ext <;> simp at this ⊢ <;> omega)) hp'
    · exact fun h => absurd (Finset.mem_univ _) h
    · rintro ⟨a', b'⟩ hq hne
      have : a' ≠ 1 := by
        rintro rfl
        exact hne (by simpa using hq)
      simp [source, this]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p' _ => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
    by_cases h1 : q.1 = 1 ∧ p'.1.1 = 0
    · simp [shifted, show ¬(q.2 = 0 ∧ p'.1.2 = 0) from fun h2 => h ⟨by omega, by omega⟩]
    · simp [source, h1]

/-- **The linearisation at a source**: `W(P, ħ φ + ε φ) = ħ φ + ε (φ + ħ p)` modulo constants in
the first summand. -/
theorem isObservableFlow_source (P : Kernel doubleBundle 2) :
    IsObservableFlow P (pureSeries source) (pureSeries coordinate)
      (pureSeries (shifted (P (origin 2) fun _ => 0))) := by
  set p := P (origin 2) fun _ => 0
  refine ⟨fun _ => pureSeries source, fun t => pureSeries (shifted (t * p)), rfl,
    fun _ => isInteraction_pureSeries _ (fun i => by simp [source]) fun k _ => by simp [source],
    fun i m w _ => ?_, by simp, fun t => observableTerms_pure _, fun i m hm w _ t => ?_,
    fun i m w _ t => ?_⟩
  · simp only [pureSeries, pure_apply, zero_mul]
    refine congrArg (· * _) ?_
    simp only [shifted, coordinate]
    split_ifs <;> rfl
  · rw [velocity_pureSeries, pureVelocity_source _ i m hm, zero_mul]
    exact hasDerivAt_const t _
  · simp only []
    rw [seriesCross_source, show hbarShift (fun _ => contract P)
      (pureSeries (shifted (t * p))) i m w = 0 by
      rcases i with _ | i
      · rfl
      · simp [hbarShift, pureSeries, contract_pure, pure_apply, shifted,
          show ¬2 + m = 1 by omega], zero_add]
    simp only [pureSeries, pure_apply]
    refine HasDerivAt.mul_const ?_ _
    by_cases h : i = 1 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := h
      simpa [shifted] using (hasDerivAt_id t).mul_const p
    · simp only [shifted, if_neg h]
      exact hasDerivAt_const t _

/-- Every flow of `φ` along the source `ħ φ` gains the constant `ħ p`. -/
theorem isObservableFlow_source_value :
    ∀ R : Series doubleBundle, IsObservableFlow (word (fun _ => 0) : Kernel doubleBundle 2)
      (pureSeries source) (pureSeries coordinate) R → R 1 0 (word fun _ => 0) = 1 := by
  intro R h
  rw [h.unique (isObservableFlow_source _)]
  simp [pureSeries, pure_apply, shifted, word]

/-- Along `ħ φ² / (1 - 2 ħ c)` the observable `φ / (1 - 2 ħ c)` flows to the one at `c + p`. -/
theorem isObservableFlow_resummed (P : Kernel doubleBundle 2) (c : ℝ) :
    IsObservableFlow P (pureSeries (geometric c)) (pureSeries (resummed c))
      (pureSeries (resummed (c + P (origin 2) fun _ => 0))) := by
  set p := P (origin 2) fun _ => 0
  refine ⟨fun t => pureSeries (geometric (c + t * p)), fun t => pureSeries (resummed (c + t * p)),
    by simp, fun t => isInteraction_geometric _, fun i m w _ => by simp, by simp,
    fun t => observableTerms_pure _, fun i m hm w _ t => ?_, fun i m w _ t => ?_⟩
  · rw [velocity_pureSeries, pureVelocity_geometric p (c + t * p) i m hm]
    simp only [pureSeries, pure_apply]
    exact (hasDerivAt_geometric p c t i m).mul_const _
  · rw [show hbarShift (fun _ => contract P) (pureSeries (resummed (c + t * p))) i m w = 0 by
      rcases i with _ | i
      · rfl
      · simp [hbarShift, pureSeries, contract_pure, pure_apply, resummed]; omega,
      zero_add, seriesCross_pureSeries, pure_apply]
    simp only [pureSeries, pure_apply]
    refine HasDerivAt.mul_const ?_ _
    by_cases hm : m = 1
    · subst hm
      set x := c + t * p with hx
      have inner : ∀ q : ℕ × ℕ,
          (∑ p' : antidiagonal 1, 1 / 2 * ((crossing p'.1.1 p'.1.2).card : ℝ) *
            geometric x q.1 (1 + p'.1.1) * resummed x q.2 (1 + p'.1.2) * p) =
          geometric x q.1 2 * resummed x q.2 1 * p := by
        intro q
        rw [Finset.sum_eq_single ⟨(1, 0), by simp⟩]
        · rw [show #(crossing 1 0) = 2 from card_crossing_mixed]
          norm_num
        · intro p' _ hp'
          have hb : p'.1.2 ≠ 0 := fun h => hp' (Subtype.ext (by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
            ext <;> simp at this ⊢ <;> omega))
          simp [resummed, hb]
        · simp
      rw [Finset.sum_congr rfl fun q _ => inner q,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => geometric x a 2 * resummed x b 1 * p) i]
      rcases i with _ | i
      · simp [geometric, resummed]
        exact hasDerivAt_const t _
      · rw [Finset.sum_range_succ']
        have : ∀ a ∈ Finset.range (i + 1),
            geometric x (a + 1) 2 * resummed x (i + 1 - (a + 1)) 1 * p =
              2 * p * (2 * x) ^ i := by
          intro a ha
          have := Finset.mem_range.1 ha
          simp only [geometric, resummed, true_and, if_true]
          rw [if_pos (by omega), Nat.add_sub_cancel]
          calc _ = 2 * p * ((2 * x) ^ a * (2 * x) ^ (i + 1 - (a + 1))) := by ring
            _ = _ := by rw [← pow_add, show a + (i + 1 - (a + 1)) = i by omega]
        rw [Finset.sum_congr rfl this, hx]
        refine (((((hasDerivAt_id t).mul_const p).const_add c).const_mul (2 : ℝ)).pow
          (i + 1)).congr_deriv ?_
        simp [geometric]
        ring
    · simp only [resummed, if_neg hm]
      refine (hasDerivAt_const t (0 : ℝ)).congr_deriv (Eq.symm ?_)
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p' _ => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p'.2
      by_cases hb : p'.1.2 = 0
      · simp [geometric, show ¬1 + p'.1.1 = 2 by omega]
      · simp [hb]

/-- The product is carried by the flow from small scales: the unit times `φ² + ħ s` is that
observable, though it runs with the scale. -/
theorem isObservableProduct_running_square :
    (freeQuantisation 0 1).IsObservableProduct (fun _ => pureSeries oneCoeff) (squareFamily 0 1)
      (squareFamily 0 1) := by
  intro Φ i m
  have h : ∀ Ψ (P : Kernel doubleBundle 2), IsPropagatorDifference Ψ Φ P →
      IsObservableFlow P ((freeQuantisation 0 1).interaction Ψ)
        (seriesMul (pureSeries oneCoeff) (squareFamily 0 1 Ψ)) (squareFamily 0 1 Φ) := by
    intro Ψ P hP
    show IsObservableFlow P (pureSeries fun _ _ => 0)
      (seriesMul (pureSeries oneCoeff) (pureSeries (square (scale Ψ)))) _
    rw [seriesMul_oneCoeff]
    have := isObservableFlow_square P (scale Ψ)
    rwa [isPropagatorDifference_eq hP, add_sub_cancel] at this
  exact ⟨_, exists_diagonalNhd.choose_spec,
    ⟨param 0 1 0, subset_diagonalNhd exists_diagonalNhd.choose_spec _⟩,
    fun Ψ _ => ⟨⟨_, _, isPropagatorDifference_evenKernel Ψ Φ,
      h Ψ _ (isPropagatorDifference_evenKernel Ψ Φ)⟩,
      fun P hP R hR w _ => by rw [hR.unique (h Ψ P hP)]⟩⟩

/-- The unit times the resummed field is that field: the flow is along the interaction at the
small scale. -/
theorem isObservableProduct_running_resummed :
    (runningMass 0 1).IsObservableProduct (fun _ => pureSeries oneCoeff)
      (fun Φ => pureSeries (resummed (scale Φ))) (fun Φ => pureSeries (resummed (scale Φ))) := by
  intro Φ i m
  have h : ∀ Ψ (P : Kernel doubleBundle 2), IsPropagatorDifference Ψ Φ P →
      IsObservableFlow P ((runningMass 0 1).interaction Ψ)
        (seriesMul (pureSeries oneCoeff) (pureSeries (resummed (scale Ψ))))
        (pureSeries (resummed (scale Φ))) := by
    intro Ψ P hP
    rw [seriesMul_oneCoeff]
    have := isObservableFlow_resummed P (scale Ψ)
    rwa [isPropagatorDifference_eq hP, add_sub_cancel] at this
  exact ⟨_, exists_diagonalNhd.choose_spec,
    ⟨param 0 1 0, subset_diagonalNhd exists_diagonalNhd.choose_spec _⟩,
    fun Ψ _ => ⟨⟨_, _, isPropagatorDifference_evenKernel Ψ Φ,
      h Ψ _ (isPropagatorDifference_evenKernel Ψ Φ)⟩,
      fun P hP R hR w _ => by rw [hR.unique (h Ψ P hP)]⟩⟩

/-- The bracket with the unit vanishes, though `Δ (φ ψ)` does not. -/
theorem regularisedBracket_one :
    regularisedBracket (oddKernel 1) (pureSeries oneCoeff) mixedSeries 0 0 (word fun _ => 0) =
      0 := by
  simp only [regularisedBracket, neg_eq_zero, seriesCross, Finset.sum_apply, jetCross]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
  rw [show pureSeries oneCoeff q.1 (1 + p.1.1) = 0 from by
    show pure _ (oneCoeff q.1 (1 + p.1.1)) = 0
    simp [oneCoeff, pure_zero]]
  simp [castFunctional, crossContract_zero_left]

theorem isClassicalObservable_pureSeries (f : ℕ → ℕ → ℝ) (j : ℕ) :
    IsClassicalObservable Set.univ 0 (pureSeries f j) :=
  ⟨fun _ => isDistribution_ofCoeff _, fun _ => isSymmetric_pure _ _,
    fun _ => isOfDegree_pure _ _, fun _ => hasCompactSupportIn_univ _⟩

theorem isClassicalObservable_psiSeries (j : ℕ) :
    IsClassicalObservable Set.univ (-1) (psiSeries j) := by
  refine isClassicalObservable_of_coeff fun k => ?_
  rcases j with _ | j
  · rcases k with _ | _ | k
    · exact Submodule.zero_mem _
    · show (psi : Functional doubleBundle 1) ∈ observableTerms _ _ _ _
      refine ⟨isDistribution_ofCoeff _, hasCompactSupportIn_univ _, fun π s _ => ?_,
        fun s _ hs => ?_⟩
      · show psi (reindex π s) = psi s
        rw [show π = 1 from Subsingleton.elim _ _]
        simp [psi_apply, reindex, koszulSign]
      · show psi s = 0
        rw [psi_apply]
        exact hs _ _ (by simp [FieldBundle.wordDegree])
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

theorem isSmoothKernel_point {k : ℕ} (w : Kernel doubleBundle k) : IsSmoothKernel w :=
  (isTestKernel w).1

/-- An odd first factor: `{ψ, φ}_K = {φ, ψ}_K`, which is `Δ (φ ψ)`. -/
theorem regularisedBracket_odd (c : ℝ) :
    regularisedBracket (oddKernel c) psiSeries (pureSeries coordinate) 0 0 (word fun _ => 0) =
      -c := by
  have hKe : ∀ x α, doubleBundle.wordDegree α ≠ 1 → oddKernel c x α = 0 := fun x α h =>
    if_neg fun hα => h (by rcases hα with rfl | rfl <;> simp [FieldBundle.wordDegree])
  rw [FurtherTheory.BV.regularisedBracket_comm (p := 0) (q := -1) (contMDiff_pow _) hKe
    (isClassicalObservable_pureSeries coordinate) isClassicalObservable_psiSeries 0 0
    (isSmoothKernel_point _), regularisedBracket_psi, card_crossing.1]
  simp [coordinate, word]

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- Each scale has one regularised kernel, so the master equation and the differential say
something at each scale. -/
theorem existsUnique_isRegularisedKernel (Φ : Parametrix G) :
    ∃! K, IsRegularisedKernel Φ K :=
  let ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  ⟨K, hK, fun _ hK' => hK'.unique hK⟩

/-- **The limit is along sequences that exist**, for every gauge fixing: a quantisation determines
the classical interaction, the one classical limit of its interactions. -/
theorem isClassicalLimit_interaction_iff (I : Quantisation G) (o : Jet T.bundle) :
    I.IsClassicalLimit I.interaction o ↔
      ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w → o k w = T.interaction k w := by
  refine ⟨fun h k w hw => ?_, fun h Φ hΦ hΦp k w hw => ?_⟩
  · obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
    exact tendsto_nhds_unique (h Φ hΦ hΦp k w hw) (I.tendsto_interaction Φ hΦ hΦp k w hw)
  · rw [h k w hw]
    exact I.tendsto_interaction Φ hΦ hΦp k w hw

/-- **A quantisation deforms no more than the differential**: at every scale the observables on the
manifold are the series in `ħ` of classical observables. -/
theorem isObservable_bijOn (I : Quantisation G) (Φ : Parametrix G) (p : ℤ) :
    Set.BijOn (fun O : I.Family => O Φ) {O | I.IsObservable Set.univ p O}
      {A | ∀ i, IsClassicalObservable Set.univ p (A i)} :=
  have h := I.bijOn_family Φ (p := p)
  have hmem {O : I.Family} (hO : I.IsObservable Set.univ p O) :
      FurtherTheory.BV.quantumSeries O ∈ {O | I.IsObservable Set.univ p O.family} := hO
  ⟨fun _ hO => h.mapsTo (hmem hO),
    fun _ hO _ hO' e => congrArg QuantumSeries.family (h.injOn (hmem hO) (hmem hO') e),
    fun _ hA => let ⟨O, hO, e⟩ := h.surjOn hA; ⟨O.family, hO, e⟩⟩

/-- Zero is an observable on the open sets and on no others. -/
theorem isObservable_zero_iff_isOpen (I : Quantisation G) (U : Set M) (p : ℤ) :
    I.IsObservable U p (fun _ => 0) ↔ IsOpen U :=
  ⟨fun h => h.isOpen, I.isObservable_zero fun _ _ _ h => h.isContractionKernel⟩

/-- The differential of an observable is determined on test kernels. -/
theorem isObservableDifferential_unique (I : Quantisation G) {O O₁ O₂ : I.Family}
    (h₁ : I.IsObservableDifferential O O₁) (h₂ : I.IsObservableDifferential O O₂)
    (Φ : Parametrix G) (i m : ℕ) (w : Kernel T.bundle m) (hw : IsTestKernel w) :
    O₁ Φ i m w = O₂ Φ i m w :=
  let ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  (h₁ Φ K hK i m w hw).trans (h₂ Φ K hK i m w hw).symm

/-- Every observable has a differential, an observable of one degree more. -/
theorem exists_isObservableDifferential (I : Quantisation G) {U : Set M} (hU : IsOpen U) {p : ℤ}
    {O : I.Family} (hO : I.IsObservable U p O) :
    ∃ R : I.Family, I.IsObservable U (p + 1) R ∧ I.IsObservableDifferential O R :=
  have ⟨R, hR, h⟩ := I.exists_observableDifferential hU (O := fun a Φ => O Φ a.1 a.2) hO
  ⟨R.family, hR, h⟩

/-- **The differential squares to zero.** -/
theorem isObservableDifferential_sq (I : Quantisation G) {U : Set M} {p : ℤ} {O R S : I.Family}
    (hO : I.IsObservable U p O) (hR : I.IsObservable U (p + 1) R)
    (h : I.IsObservableDifferential O R) (h' : I.IsObservableDifferential R S) (Φ : Parametrix G)
    (i m : ℕ) (w : Kernel T.bundle m) (hw : IsTestKernel w) : S Φ i m w = 0 := by
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  let O' : QuantumSeries G := fun a Φ => O Φ a.1 a.2
  let R' : QuantumSeries G := fun a Φ => R Φ a.1 a.2
  have e : R Φ = scaleDifferential T.differential K (I.interaction Φ) (O Φ) :=
    Quantisation.IsObservableDifferential.family_eq I (O := O') (R := R') hO hR h hK
  rw [h' Φ K hK i m w hw, ← scaleDifferential_apply _ _ _ _ i m hw.1, e]
  exact congrFun (scaleDifferential_scaleDifferential T.isEllipticComplex.isFieldOperator
    T.isEllipticComplex.apply_apply hK.1 hK.isProper (fun x _ => hK.apply_of_wordDegree_ne x)
    hK.sum_applyAt_differential (I.isInteraction Φ)
    (I.family_mem_observableTerms (O := O') hO Φ)
    (fun j l hl v hv => I.opDerivation_add_flowField hK j hl hv) i m) w

/-- Modulo `ħ` it tends to the differential `Q + {I, -}` of classical observables. -/
theorem isObservableDifferential_classicalLimit (I : Quantisation G)
    {U : TopologicalSpace.Opens M} {p : ℤ} {O R : I.Family} (hO : I.IsObservable U p O)
    (hR : I.IsObservable U (p + 1) R) (h : I.IsObservableDifferential O R) {o r : Jet T.bundle}
    (ho : IsClassicalObservable (U : Set M) p o)
    (hr : IsClassicalObservable (U : Set M) (p + 1) r)
    (hlo : I.IsClassicalLimit O o) (hlr : I.IsClassicalLimit R r) :
    T.IsObservableDifferential o r := by
  let O' : QuantumSeries G := fun a Φ => O Φ a.1 a.2
  let R' : QuantumSeries G := fun a Φ => R Φ a.1 a.2
  have hd : T.IsObservableDifferential (I.limitOf O') (I.limitOf (I.differentialOf O')) :=
    FurtherTheory.QuantumObservables.isObservableDifferential_limitOf T.isClassicalInteraction
      I.toQuantisationOf (fun W hW => G.exists_isWithin hW)
      (fun V q A hA => I.toQuantisationOf.exists_observableDifferential V.isOpen hA)
      (by rwa [I.isObservable_eq] at hO)
  rwa [I.differentialOf_eq exists_isRegularisedKernel (O := O') (R := R') hR h,
    I.limitOf_eq (O := O') ho hlo, I.limitOf_eq (O := R') hr hlr] at hd

omit [SecondCountableTopology M] [BorelSpace M] [MeasurableSpace M] in
/-- The flow has one end point and the opposite propagator undoes it. -/
theorem isRGFlow_laws {E : FieldBundle n M} {P : Kernel E 2} {A B B' : Series E}
    (h : IsRGFlow P A B) :
    (IsRGFlow P A B' → B = B') ∧ IsRGFlow ((-1 : ℝ) • P) B A :=
  ⟨h.unique, h.neg⟩

/-- **The flow exists**: on a compact manifold it takes every interaction at one scale to exactly one
at any other scale. -/
theorem existsUnique_isRGFlow [CompactSpace M] {Φ Ψ : Parametrix G} {P : Kernel T.bundle 2}
    (hP : IsPropagatorDifference Φ Ψ P) {A : Series T.bundle} (hA : IsInteraction A) :
    ∃! B, IsRGFlow P A B :=
  have ⟨B, hB⟩ := exists_isRGFlow_of_compactSpace hP.isContractionKernel hA
  ⟨B, hB, fun _ h => h.unique hB⟩

omit [SecondCountableTopology M] [BorelSpace M] in
/-- The linearised flow has one end point. -/
theorem isObservableFlow_unique {P : Kernel T.bundle 2} {A O R R' : Series T.bundle}
    (h : IsObservableFlow P A O R) (h' : IsObservableFlow P A O R') : R = R' :=
  h.unique h'

omit [SecondCountableTopology M] [BorelSpace M] in
/-- **The bracket is what the Laplacian of a product leaves over**, whatever the degree `p` of
the first factor. -/
theorem regularisedBracket_defining {K : Kernel T.bundle 2} (hK : IsSmoothKernel K)
    (hKe : ∀ x α, T.bundle.wordDegree α ≠ 1 → K x α = 0) {p q : ℤ} {A B : Series T.bundle}
    (hA : ∀ j, IsClassicalObservable Set.univ p (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ q (B j)) (i m : ℕ) (w : Kernel T.bundle m)
    (hw : IsTestKernel w) :
    regularisedBracket K A B i m w =
      bvLaplacian K (seriesMul A B i (2 + m)) w -
        seriesMul (fun j l => bvLaplacian K (A j (2 + l))) B i m w -
          (-1 : ℝ) ^ p * seriesMul A (fun j l => bvLaplacian K (B j (2 + l))) i m w :=
  FurtherTheory.BV.regularisedBracket_eq_bvLaplacian hK hKe hA hB i m hw.1

omit [SecondCountableTopology M] [BorelSpace M] in
/-- The bracket is graded symmetric. -/
theorem regularisedBracket_symm {K : Kernel T.bundle 2} (hK : IsSmoothKernel K)
    (hKe : ∀ x α, T.bundle.wordDegree α ≠ 1 → K x α = 0) {p q : ℤ} {A B : Series T.bundle}
    (hA : ∀ j, IsClassicalObservable Set.univ p (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ q (B j)) (i m : ℕ) (w : Kernel T.bundle m)
    (hw : IsTestKernel w) :
    regularisedBracket K B A i m w = (-1 : ℝ) ^ (p * q) * regularisedBracket K A B i m w :=
  FurtherTheory.BV.regularisedBracket_comm hK hKe hA hB i m hw.1

omit [SecondCountableTopology M] [BorelSpace M] in
/-- The bracket is a graded derivation. -/
theorem regularisedBracket_leibniz {K : Kernel T.bundle 2} (hK : IsSmoothKernel K)
    (hKe : ∀ x α, T.bundle.wordDegree α ≠ 1 → K x α = 0) {p q r : ℤ} {A B C : Series T.bundle}
    (hA : ∀ j, IsClassicalObservable Set.univ p (A j))
    (hB : ∀ j, IsClassicalObservable Set.univ q (B j))
    (hC : ∀ j, IsClassicalObservable Set.univ r (C j)) (i m : ℕ) (w : Kernel T.bundle m)
    (hw : IsTestKernel w) :
    regularisedBracket K A (seriesMul B C) i m w =
      seriesMul (regularisedBracket K A B) C i m w +
        (-1 : ℝ) ^ ((p + 1) * q) * seriesMul B (regularisedBracket K A C) i m w :=
  FurtherTheory.BV.regularisedBracket_seriesMul hK hKe hA hB hC i m hw.1

/-- **Small enough scales exist**, for every gauge fixing: the flows that give a product start
somewhere. -/
theorem exists_parametrix_isWithin (G : GaugeFixing T) {W : Set (Fin 2 → M)}
    (hW : IsDiagonalNhd W) : ∃ Ψ : Parametrix G, Ψ.IsWithin W :=
  G.exists_isWithin hW

/-- The product of observables is determined on test kernels. -/
theorem isObservableProduct_unique (I : Quantisation G) {A B O O' : I.Family}
    (h : I.IsObservableProduct A B O) (h' : I.IsObservableProduct A B O') (Φ : Parametrix G)
    (i m : ℕ) (w : Kernel T.bundle m) (hw : IsTestKernel w) : O Φ i m w = O' Φ i m w :=
  FurtherTheory.BV.isObservableProduct_apply_eq I h h' Φ i m hw

/-- The product of observables is graded commutative. -/
theorem isObservableProduct_commutative (I : Quantisation G) {U V : Set M} {p q : ℤ}
    {A B O O' : I.Family} (hA : I.IsObservable U p A) (hB : I.IsObservable V q B)
    (h : I.IsObservableProduct A B O) (h' : I.IsObservableProduct B A O') (Φ : Parametrix G)
    (i m : ℕ) (w : Kernel T.bundle m) (hw : IsTestKernel w) :
    O Φ i m w = (-1 : ℝ) ^ (p * q) * O' Φ i m w :=
  FurtherTheory.BV.isObservableProduct_comm I hA hB h h' Φ i m hw

/-- On disjoint open sets there is a product; it is an observable on their union, and
at small scales it is the product of series, order by order. -/
theorem isObservableProduct_disjoint (I : Quantisation G) {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) {p q : ℤ} {A B : I.Family}
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) :
    ∃ O, I.IsObservableProduct A B O ∧ I.IsObservable (U ∪ V) (p + q) O ∧
      ∀ i m, ∃ W, IsDiagonalNhd W ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin W →
        ∀ w : Kernel T.bundle m, IsTestKernel w →
          O Ψ i m w = seriesMul (A Ψ) (B Ψ) i m w :=
  have ⟨O, hO, hs, hp⟩ := FurtherTheory.BV.exists_isObservableProduct I hU hV hUV hA hB
  ⟨O, hp, hO _ (hU.union hV) Set.subset_union_left Set.subset_union_right, hs⟩

/-- The product of observables on disjoint open sets is associative. -/
theorem isObservableProduct_associative (I : Quantisation G) {U V W : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hW : IsOpen W) (hUV : Disjoint U V) (hUW : Disjoint U W)
    (hVW : Disjoint V W) {p q r : ℤ} {A B C AB BC O O' : I.Family}
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) (hC : I.IsObservable W r C)
    (hAB : I.IsObservableProduct A B AB) (hABmem : I.IsObservable (U ∪ V) (p + q) AB)
    (hBC : I.IsObservableProduct B C BC) (hBCmem : I.IsObservable (V ∪ W) (q + r) BC)
    (hO : I.IsObservableProduct AB C O) (hO' : I.IsObservableProduct A BC O') (Φ : Parametrix G)
    (i m : ℕ) (w : Kernel T.bundle m) (hw : IsTestKernel w) : O Φ i m w = O' Φ i m w :=
  FurtherTheory.BV.isObservableProduct_assoc I hU hV hW hUV hUW hVW hA hB hC hAB hABmem hBC
    hBCmem hO hO' Φ i m hw

end

end

end BVTheory.QuantisationTests
