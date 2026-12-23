import Canon.FieldTheory.BV.ClassicalTheory
import Canon.FieldTheory.BV.ClassicalTheory.Witnesses.BoundaryTerm
import Canon.FieldTheory.BV.Models.FreeFieldLine
import Canon.Lemmas.FieldTheory.BV.Euclidean.Bounded
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Basic
import Canon.Lemmas.FieldTheory.BV.Point
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential
import Canon.Lemmas.Manifold.TwoOriginLine
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Monotone.Odd

/-!
# Tests for classical theories

The theory with the interaction `φ³` on a point, with a field `φ` of degree `0` and its antifield
of degree `1`; the antibracket of the two coordinates; a functional on the line that is not local;
an interaction that solves no master equation; a differential that is not skew and pairings with a
wrong symmetry or degree or with a jump; bases that are not smooth Hausdorff manifolds with Borel
sets; a pairing on a turning line in a trivial bundle over the line; the first derivatives of
`∫ u v'` and `∫ u(x) v(1 / x)`; a theory with a ghost whose interaction cancels `Q I` by its
bracket, which fixes the sign; the scalar field on the line with a cubic coupling, and no theory
with zero differential there; Chern–Simons theory on the line, whose master equation fails by a
boundary term off the test arrays. On every manifold: local functionals have first derivatives at their
point, the master equation makes `Q + {I, -}` a square-zero derivation that is the bracket with the
action, and the bracket obeys the laws of a shifted Poisson bracket.
-/

namespace BVTheory.ClassicalTests

open scoped Manifold ContDiff Matrix
open MeasureTheory Finset PointModel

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

/-- The zero functionals are no first derivative of the field `φ`. -/
theorem not_isFirstDerivative_zero :
    ¬IsFirstDerivative volume (ofCoeff fun α : Fin (1 + 0) → Fin 2 => if α 0 = 0 then 1 else 0 :
      Functional doubleBundle (1 + 0)) (fun _ _ => 0) := by
  intro h
  have := h.apply_eq (fun _ α => if α 0 = 0 then 1 else 0) (isTestKernel _)
  simp [ofCoeff, sum_word_one] at this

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
      have h1 : u 0 (1 : Fin 2) = 0 := hu 0 (1 : Fin 2) (by simp [pointFields])
      simp [pointFields, omega, matOp, qMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h1]
      ring
    · have h0 : u 0 (0 : Fin 2) = 0 := hu 0 (0 : Fin 2) (by simpa [pointFields] using Ne.symm hp)
      simp [pointFields, omega, matOp, qMat, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h0]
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
          simp [h.2, pointFields]
      simp only [reindex]
      rw [hs, one_mul, ha, Subsingleton.elim (origin k ∘ π) (origin k)]
    · exact (mul_eq_zero_of_left (if_neg h) _).trans (mul_eq_zero_of_left (if_neg h) _).symm
  isOfDegree_interaction k s _ hs := by
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h : k = 3 ∧ ∀ i, α i = 0
    · exact mul_eq_zero_of_right _ (hs _ _ (by simp [FieldBundle.wordDegree, h.2, pointFields]))
    · exact mul_eq_zero_of_left (if_neg h) _
  isLocalFunctional_interaction k := isLocalFunctional_ofCoeff _
  master_equation m w _ := by
    show opDerivation _ (powJet 3 m) w +
      _ * bracketId volume (fun _ => omegaInv) (powJet 3) (powJet 3) m w = 0
    rw [opDerivation_powJet, bracketId_powJet]
    simp

/-- The third derivative of its interaction at the base point is `6`. -/
theorem phiCubed_interaction (q : ℝ) :
    (phiCubed q).interaction 3 (fun _ α => if ∀ i, α i = (0 : Fin 2) then 1 else 0) = 6 := by
  change (∑ α : Fin 3 → Fin 2, powCoeff 3 3 α * if ∀ i, α i = 0 then (1 : ℝ) else 0) = 6
  rw [Finset.sum_eq_single fun _ => 0]
  · simp [powCoeff, Nat.factorial]
  · intro α _ hα
    refine mul_eq_zero_of_left (if_neg fun h => hα (funext h.2)) _
  · simp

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
    simp [omegaInv, Fin.sum_univ_two, FieldBundle.wordDegree, reindex, koszulSign,
      Fin.append, Fin.addCases, castKernel]

/-- `ψ` goes to `q φ + 3 φ²`, the derivative of the action. -/
def dPsi (q : ℝ) : Jet doubleBundle :=
  fun k => ofCoeff fun α =>
    if ∀ i, α i = 0 then (if k = 1 then q else if k = 2 then 6 else 0) else 0

/-- The antifield coordinate is an observable of degree `-1`, on the whole point alone. -/
theorem isClassicalObservable_psi :
    IsClassicalObservable (E := doubleBundle) Set.univ (-1) (coordJet 1) ∧
      ¬IsClassicalObservable (E := doubleBundle) ∅ (-1) (coordJet 1) ∧
      ¬IsClassicalObservable (E := doubleBundle) Set.univ 0 (coordJet 1) := by
  refine ⟨⟨fun k => isDistribution_ofCoeff _, fun k π s _ => ?_, fun k s _ hs => ?_,
    fun k => hasCompactSupportIn_univ _⟩, fun h => ?_, fun h => ?_⟩
  · refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : k = 1 ∧ ∀ i, α i = 1
    · obtain rfl := h.1
      have : π = 1 := Subsingleton.elim _ _
      subst this
      simp [reindex, koszulSign]
    · exact (mul_eq_zero_of_left (if_neg h) _).trans (mul_eq_zero_of_left (if_neg h) _).symm
  · refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h : k = 1 ∧ ∀ i, α i = 1
    · obtain rfl := h.1
      exact mul_eq_zero_of_right _ (hs _ _ (by simp [FieldBundle.wordDegree, h.2]))
    · exact mul_eq_zero_of_left (if_neg h) _
  · obtain ⟨C, hC, -, hsub⟩ := h.hasCompactSupportIn 1
    have hm : origin 1 ∈ distSupport (coordJet (1 : Fin 2) 1) := fun W _ hW =>
      ⟨fun _ α => if ∀ i, α i = 1 then 1 else 0, isTestKernel _,
        fun x _ => by rwa [Subsingleton.elim x (origin 1)], by
          simp [coordJet, ofCoeff, sum_word_one]⟩
    exact hC (hsub hm 0 trivial)
  · have := h.isOfDegree 1 (fun _ α => if ∀ i, α i = 1 then 1 else 0) (isTestKernel _)
      (fun x α hα => if_neg fun hh => by simp [FieldBundle.wordDegree, hh] at hα)
    simp [coordJet, ofCoeff, sum_word_one] at this

/-- The square of the odd antifield coordinate with the coefficient one. -/
def oddSquareJet : Jet doubleBundle :=
  fun k => ofCoeff fun α => if k = 2 ∧ ∀ i, α i = 1 then 1 else 0

/-- Symmetry has the Koszul sign: two equal odd letters have no symmetric coefficient, so this is
no observable of any set. -/
theorem not_isClassicalObservable_oddSquare :
    ¬IsClassicalObservable (E := doubleBundle) Set.univ (-2) oddSquareJet := by
  intro h
  have := h.isSymmetric 2 (Equiv.swap 0 1) (fun _ α => if ∀ i, α i = 1 then 1 else 0) (isTestKernel _)
  simp [oddSquareJet, ofCoeff, reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def,
    Fin.forall_fin_two] at this
  rw [Finset.sum_eq_single (fun _ => (1 : Fin 2)) (fun α _ hα => by
        rw [if_neg fun hh => hα (funext fun i => by fin_cases i; exacts [hh.2, hh.1])]) (by simp),
    Finset.sum_eq_single (fun _ => (1 : Fin 2)) (fun α _ hα => by
        rw [if_neg fun hh => hα (funext fun i => by fin_cases i; exacts [hh.1, hh.2])]) (by simp)]
    at this
  simp at this
  norm_num at this

/-- The differential of the antifield coordinate is the derivative of the action, and is not
zero. -/
theorem isObservableDifferential_psi (q : ℝ) :
    (phiCubed q).IsObservableDifferential (coordJet 1) (dPsi q) ∧
      ¬(phiCubed q).IsObservableDifferential (coordJet 1) 0 := by
  have key : ∀ (m : ℕ) (w : Kernel doubleBundle m),
      opDerivation (matOp (qMat q)) (coordJet 1 m) w +
        bracketId volume (fun _ => omegaInv) (powJet 3) (coordJet 1) m w = dPsi q m w := by
    intro m w
    have hQ : opDerivation (matOp (qMat q)) (coordJet 1 m) w =
        ∑ α : Fin m → Fin 2, (if m = 1 ∧ ∀ i, α i = 0 then q else 0) * w (origin m) α := by
      rcases m with _ | _ | m
      · simp [opDerivation]
      · simp only [opDerivation, coordJet, ofCoeff]
        rw [Fin.sum_univ_one]
        refine (sum_word_one _).trans (Eq.trans ?_ (sum_word_one _).symm)
        simp [applyAt, matOp, qMat, parity, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
          FieldBundle.wordDegree, Function.update]
        exact Or.inl (congrArg _ (funext fun i => by fin_cases i; simp))
      · simp [opDerivation, coordJet, ofCoeff]
    have hB : bracketId volume (fun _ => omegaInv) (powJet 3) (coordJet 1) m w =
        ∑ α : Fin m → Fin 2, (if m = 2 ∧ ∀ i, α i = 0 then 6 else 0) * w (origin m) α := by
      simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single ⟨(m, 0), by simp⟩]
      · show -crossId _ _ _ _ _ = _
        rw [show powJet 3 (1 + m) = ofCoeff (powCoeff 3 _) from rfl,
          show coordJet (1 : Fin 2) (1 + 0) = ofCoeff _ from rfl, crossId_ofCoeff]
        by_cases hm : m = 2
        · subst hm
          have hp : shuffles 2 0 = {1} := by
            ext π
            simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨h, -⟩
              have := h (show (0 : Fin 2) < 1 by decide)
              revert this
              revert π
              decide
            · rintro rfl
              exact ⟨fun a b hab => hab, Subsingleton.strictMono _⟩
          rw [hp, Finset.sum_singleton, sum_split, ← Finset.sum_neg_distrib]
          simp [omegaInv, powCoeff, Nat.factorial, Fin.sum_univ_two, FieldBundle.wordDegree, reindex,
            koszulSign, Fin.forall_fin_succ, Fin.append, Fin.addCases, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          split
          · simp only [neg_neg, castKernel]
            congr 2
            funext i
            fin_cases i <;> rfl
          · simp
        · have hz : ∀ (a : Fin 2) (β : Fin m → Fin 2),
              powCoeff 3 (1 + m) (Fin.append ![a] β) = 0 := fun a β => if_neg fun h => hm (by omega)
          simp [hz, hm]
      · intro p _ hp
        have h2 : p.1.2 ≠ 0 := fun h => hp (Subtype.ext (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
          ext <;> simp at this ⊢ <;> omega))
        show crossId _ _ _ _ _ = 0
        rw [show powJet 3 (1 + p.1.1) = ofCoeff (powCoeff 3 _) from rfl,
          show coordJet (1 : Fin 2) (1 + p.1.2) = ofCoeff _ from rfl, crossId_ofCoeff]
        refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun γ _ => ?_
        exact mul_eq_zero_of_left (if_neg fun h => h2 (by omega)) _
      · simp
    rw [hQ, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : ∀ i, α i = 0
    · rcases m with _ | _ | _ | m <;> simp [h]
    · simp [h]
  refine ⟨fun m w _ => (key m w).symm, fun h => ?_⟩
  have h2 := (h 2 (fun _ α => if ∀ i, α i = (0 : Fin 2) then 1 else 0) (isTestKernel _)).trans
    (key 2 _)
  have h6 : dPsi q 2 (fun _ α => if ∀ i, α i = (0 : Fin 2) then 1 else 0) = 6 := by
    change (∑ α : Fin 2 → Fin 2, (if ∀ i, α i = 0 then (if 2 = 1 then q else if 2 = 2 then (6 : ℝ) else 0)
      else 0) * if ∀ i, α i = 0 then (1 : ℝ) else 0) = 6
    rw [Finset.sum_eq_single fun _ => 0]
    · simp
    · intro α _ hα
      exact mul_eq_zero_of_left (if_neg fun hh => hα (funext hh)) _
    · simp
  rw [h6] at h2
  simp at h2

/-- The differential raises the degree by one and squares to zero on the antifield coordinate:
its image, an observable of degree `0`, goes to `0`. -/
theorem isObservableDifferential_dPsi (q : ℝ) :
    IsClassicalObservable (E := doubleBundle) Set.univ 0 (dPsi q) ∧
      (phiCubed q).IsObservableDifferential (dPsi q) 0 := by
  refine ⟨⟨fun k => isDistribution_ofCoeff _, fun k π s _ => ?_, fun k s _ hs => ?_,
    fun k => hasCompactSupportIn_univ _⟩, fun m w _ => ?_⟩
  · refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : ∀ i, α i = 0
    · simp only [reindex]
      rw [show koszulSign (E := doubleBundle) π α = 1 from
        Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp [h], one_mul,
        show α ∘ π = α from funext fun i => by simp [h], Subsingleton.elim (origin k ∘ π) (origin k)]
    · exact (mul_eq_zero_of_left (if_neg h) _).trans (mul_eq_zero_of_left (if_neg h) _).symm
  · refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h : ∀ i, α i = 0
    · exact mul_eq_zero_of_right _ (hs _ _ (by simp [FieldBundle.wordDegree, h]))
    · exact mul_eq_zero_of_left (if_neg h) _
  · show (0 : ℝ) = opDerivation (matOp (qMat q)) (dPsi q m) w +
      bracketId volume (fun _ => omegaInv) (powJet 3) (dPsi q) m w
    have hd : opDerivation (matOp (qMat q)) (dPsi q m) w = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α i = 0
      · refine mul_eq_zero_of_right _ ?_
        simp only [applyAt, matOp]
        refine mul_eq_zero_of_right _ ?_
        simp [h, Matrix.mulVec, dotProduct, qMat, Fin.sum_univ_two]
      · exact mul_eq_zero_of_left (if_neg fun hh => h (hh i)) _
    have hb : bracketId volume (fun _ => omegaInv) (powJet 3) (dPsi q) m w = 0 := by
      simp only [bracketId, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      show crossId _ _ _ _ _ = 0
      rw [show powJet 3 (1 + p.1.1) = ofCoeff (powCoeff 3 _) from rfl,
        show dPsi q (1 + p.1.2) = ofCoeff _ from rfl, crossId_ofCoeff]
      refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun γ _ => ?_
      by_cases hγ : γ (Fin.castAdd _ 0) = 0
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
        fin_cases a
        · simp [hγ, omegaInv]
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => ?_)
          exact mul_eq_zero_of_left (powCoeff_append_one β) _
      · exact mul_eq_zero_of_left (if_neg fun h => hγ (h _)) _
    rw [hd, hb, add_zero]

/-- The interaction of every theory starts in degree three. -/
theorem interaction_two_eq_zero (T : ClassicalTheory 0 Pt) : T.interaction 2 = 0 :=
  T.interaction_eq_zero 2 (by norm_num)

/-- The density of every pairing on the point is not zero. -/
theorem density_ne_zero (P : PairedBundle 0 Pt) : P.density ≠ 0 := by
  intro h0
  obtain ⟨ρ, hs, hp, he⟩ := P.isSmoothPositiveDensity 0
  rw [h0] at he
  simp [chartAt_self_eq] at hs hp he
  have hm : AEMeasurable (fun y : Pt => ENNReal.ofReal (ρ y)) volume :=
    (contDiffOn_univ.mp hs).continuous.measurable.ennreal_ofReal.aemeasurable
  have h := (withDensity_eq_zero_iff hm).mp he.symm
  have hf : ∀ᵐ y : Pt ∂volume, False := by
    filter_upwards [h] with y hy
    exact absurd (ENNReal.ofReal_eq_zero.mp hy) (not_le.mpr (hp y))
  simp [ae_iff] at hf
  exact NeZero.ne (volume : Measure Pt) hf

/-- The pairing contracted with its inverse is the superdimension of the fibre, so the inverse
carries the Koszul sign. -/
theorem sum_coevaluation_mul_pairing (P : PairedBundle 0 Pt) (x : Pt) :
    ∑ a, ∑ b, P.coevaluation x a b * P.pairing x b a =
      ∑ a, (-1 : ℝ) ^ P.bundle.degree a * P.bundle.proj x a a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← P.coevaluation_pairing x a a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_zpow]
  simp

/-- The square of the constant term, as a Taylor sequence. -/
def squareJet : Jet doubleBundle
  | 0 => fun s => s (origin 0) Fin.elim0 * s (origin 0) Fin.elim0
  | _ + 1 => 0

/-- A Taylor sequence that is not linear is no observable. -/
theorem not_isClassicalObservable_squareJet :
    ¬IsClassicalObservable (E := doubleBundle) Set.univ 0 squareJet := by
  intro h
  have := (h.isDistribution 0).map_smul 2 (fun _ _ => 1) (isAdmissible _ _)
  simp [squareJet] at this

/-- The squares of the two components of a linear argument. -/
def squareFunctional : Functional doubleBundle (1 + 0) :=
  fun s => ∑ c : Fin 2, s (origin _) (fun _ => c) * s (origin _) (fun _ => c)

/-- Their candidate derivative. -/
def squareDerivative : Pt → Fin 2 → Functional doubleBundle 0 :=
  fun _ _ w => w (origin 0) Fin.elim0 * w (origin 0) Fin.elim0

/-- A representation by values that are not linear is no first derivative. -/
theorem not_isFirstDerivative_square :
    ¬IsFirstDerivative volume squareFunctional squareDerivative := by
  intro h
  have := (h.isDistribution 0 0).map_smul 2 (fun _ _ => 1) (isAdmissible _ _)
  simp [squareDerivative] at this

/-- The line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The scalar bundle on the line. -/
abbrev lineBundle : FieldBundle 1 Line where
  size := 1
  degree _ := 0
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := absurd rfl h

open scoped Classical in
/-- A derivative supported at one point of the line. -/
def spike : Line → Fin lineBundle.size → Functional lineBundle 0 :=
  fun x _ w => (if x = 0 then 1 else 0) * w Fin.elim0 Fin.elim0

/-- It represents zero, but it is not smooth. -/
theorem not_isFirstDerivative_spike :
    ¬IsFirstDerivative volume (0 : Functional lineBundle (1 + 0)) spike := by
  intro h
  have ht : IsTestKernel (fun _ _ => 1 : Kernel lineBundle 0) :=
    ⟨contMDiff_const, (isCompact_univ (X := Fin 0 → Line)).of_isClosed_subset
      (isClosed_tsupport _) (Set.subset_univ _)⟩
  have hc : Continuous fun x : Line => spike x ⟨0, Nat.one_pos⟩ (fun _ _ => 1) :=
    (h.contMDiff_apply ⟨0, Nat.one_pos⟩ _ ht).continuous
  have hlim := (hc.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_single (A := fun _ : Fin 1 => ℝ) 0))).tendsto 0
  have h0 : Filter.Tendsto (fun a : ℝ => spike (EuclideanSpace.single 0 a) ⟨0, Nat.one_pos⟩
      fun _ _ => 1) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have : EuclideanSpace.single (0 : Fin 1) a ≠ 0 := by
      intro hh
      exact ha (by simpa using congrArg (fun v : Line => v 0) hh)
    simp [spike, this]
  have h1 := tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds) (by
    simpa [Function.comp_def] using h0)
  simp [spike] at h1

/-- The pair of points `(1, 0)`. -/
def apart : Fin 2 → Line := ![EuclideanSpace.single 0 1, 0]

/-- The value at two distinct points. -/
def twoPoints : Functional lineBundle 2 := fun s => s apart fun _ => 0

theorem contMDiff_pow_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin 2 → Line) → V) (h : ContDiff ℝ ∞ f) : ContMDiff (powModel 1 2) 𝓘(ℝ, V) ∞ f := by
  have hc : ∀ x : Fin 2 → Line, extChartAt (powModel 1 2) x = PartialEquiv.refl _ := fun x => by
    ext <;> simp [extChartAt, ModelWithCorners.pi, piChartedSpace_chartAt,
      OpenPartialHomeomorph.pi, powModel, PartialEquiv.pi, chartAt_self_eq]
  have hr : Set.range (powModel 1 2) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  intro x
  rw [contMDiffAt_iff, hc x, hr]
  refine ⟨h.continuous.continuousAt, ?_⟩
  simpa [contDiffWithinAt_univ, chartAt_self_eq] using h.contDiffAt

/-- Only the values on test kernels decide whether a functional is local, so an integral with
constant coefficients over a manifold that is not compact is one, whatever its default. -/
theorem isLocalFunctional_congr {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] {E : FieldBundle n M}
    {μ : Measure M} {k : ℕ} {F G : Functional E k} (h : IsLocalFunctional μ F)
    (e : ∀ s, IsTestKernel s → F s = G s) : IsLocalFunctional μ G :=
  let ⟨D, hD, hF⟩ := h
  ⟨D, hD, fun s hs => (e s hs).symm.trans (hF s hs)⟩

/-- The product of the values at two distinct points is not local. -/
theorem not_isLocalFunctional_twoPoints : ¬IsLocalFunctional volume twoPoints := by
  rintro ⟨D, ⟨r, hD⟩, hF⟩
  have hne : IsOpen {x : Fin 2 → Line | x 0 ≠ x 1} :=
    isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)
  obtain ⟨g, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (hne.mem_nhds (show apart 0 ≠ apart 1 by
      intro h
      simpa [apart] using congrArg (fun v : Line => v 0) h))
  let gM : ContMDiff (powModel 1 2) 𝓘(ℝ, ℝ) ∞ g := contMDiff_pow_line g h3
  have hdiag : ∀ x : Line, g (fun _ => x) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport fun hm => (h1 hm) rfl
  let u : Kernel lineBundle 2 := fun _ _ => 1
  have step : ∀ (j m : ℕ) (x : Line),
      iteratedCommutator (List.replicate m g) D ((g ^ j) • u) (fun _ => x) =
        iteratedCommutator (List.replicate (m + j) g) D u (fun _ => x) := by
    intro j
    induction j with
    | zero => intro m x; simp
    | succ j ih =>
      intro m x
      have e : (g ^ (j + 1)) • u = g • ((g ^ j) • u) := by rw [pow_succ', mul_smul]
      rw [e, show m + (j + 1) = (m + 1) + j by omega, ← ih (m + 1) x]
      show _ = commutator g (iteratedCommutator (List.replicate m g) D) _ _
      simp [commutator, hdiag x]
  let s : Kernel lineBundle 2 := (g ^ (r + 1)) • u
  have hs : IsTestKernel s := by
    refine ⟨contMDiff_pow_line _ ((h3.pow (r + 1)).smul contDiff_const), ?_⟩
    exact h2.mono fun x hx hg => hx (by simp [s, show g x = 0 from hg])
  have hz : ∀ x : Line, D s (fun _ => x) = 0 := fun x => by
    have := (step (r + 1) 0 x).trans (congrFun
      (hD.iteratedCommutator_eq_zero (List.replicate (0 + (r + 1)) g) (by simp)
        (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact gM) u contMDiff_const) _)
    simpa [iteratedCommutator] using this
  have := hF s hs
  simp [hz, twoPoints, s, u, h5] at this

theorem contDiff_of_contMDiff_pow_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 2 → Line) → V} (h : ContMDiff (powModel 1 2) 𝓘(ℝ, V) ∞ f) : ContDiff ℝ ∞ f := by
  have hc : ∀ x : Fin 2 → Line, extChartAt (powModel 1 2) x = PartialEquiv.refl _ := fun x => by
    ext <;> simp [extChartAt, ModelWithCorners.pi, piChartedSpace_chartAt,
      OpenPartialHomeomorph.pi, powModel, PartialEquiv.pi, chartAt_self_eq]
  have hr : Set.range (powModel 1 2) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  have := (contMDiffAt_iff.mp (h x)).2
  rw [hc x, hr] at this
  simpa [contDiffWithinAt_univ, chartAt_self_eq] using this

/-- The unit vector in the second factor. -/
def secondUnit : Fin 2 → Line := ![0, EuclideanSpace.single 0 1]

/-- The derivative of the component in the second argument. -/
def secondDeriv (s : Kernel lineBundle 2) : (Fin 2 → Line) → ℝ :=
  fun z => fderiv ℝ s z secondUnit fun _ => 0

/-- The integral `∫ u v'` of the derivative in the second argument over the diagonal. -/
def derivPairing : Functional lineBundle 2 := fun s => ∫ x, secondDeriv s fun _ => x

theorem isDiffOpOfOrder_secondDeriv : IsDiffOpOfOrder (powModel 1 2) 1 secondDeriv where
  contMDiff_apply u hu := contMDiff_pow_line _ (contDiff_pi.mp
    (((contDiff_of_contMDiff_pow_line hu).fderiv_right le_rfl).clm_apply contDiff_const) _)
  map_add u v hu hv := by
    funext z
    simp [secondDeriv, fderiv_add ((contDiff_of_contMDiff_pow_line hu).differentiable (by simp) z)
      ((contDiff_of_contMDiff_pow_line hv).differentiable (by simp) z)]
  map_smul c u hu := by
    funext z
    simp [secondDeriv, fderiv_const_smul ((contDiff_of_contMDiff_pow_line hu).differentiable (by simp) z)]
  iteratedCommutator_eq_zero fs hlen hfs u hu := by
    obtain ⟨f, g, rfl⟩ := List.length_eq_two.mp hlen
    have hf := contDiff_of_contMDiff_pow_line (hfs f (by simp))
    have hg := contDiff_of_contMDiff_pow_line (hfs g (by simp))
    have hu' := contDiff_of_contMDiff_pow_line hu
    funext z
    simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator, secondDeriv,
      Pi.sub_apply, Pi.smul_apply', Pi.zero_apply]
    rw [fderiv_smul (hg.differentiable (by simp) z) ((hf.smul hu').differentiable (by simp) z),
      fderiv_smul (hf.differentiable (by simp) z) (hu'.differentiable (by simp) z),
      fderiv_smul (hg.differentiable (by simp) z) (hu'.differentiable (by simp) z)]
    simp
    ring

/-- Local functionals may differentiate: `∫ u v'` is one, and it sees more than the values on
the diagonal, as no operator of order zero would. -/
theorem isLocalFunctional_derivPairing :
    IsLocalFunctional volume derivPairing ∧
      ∃ s, IsTestKernel s ∧ (∀ x : Line, s (fun _ => x) = 0) ∧ derivPairing s ≠ 0 := by
  refine ⟨⟨secondDeriv, ⟨1, isDiffOpOfOrder_secondDeriv⟩, fun _ _ => rfl⟩, ?_⟩
  let b : ContDiffBump (0 : Fin 2 → Line) := ⟨1, 2, one_pos, one_lt_two⟩
  let d : (Fin 2 → Line) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).comp (ContinuousLinearMap.proj 1) -
      (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).comp (ContinuousLinearMap.proj 0)
  refine ⟨fun z _ => d z * b z, ⟨contMDiff_pow_line _ (contDiff_pi.mpr fun _ => d.contDiff.mul
    b.contDiff), b.hasCompactSupport.mono fun z hz hb => hz (funext fun _ => by simp [show b z = 0 from hb])⟩,
    fun x => funext fun _ => by simp [d], ?_⟩
  have hv : ∀ x : Line, secondDeriv (fun z _ => d z * b z) (fun _ => x) = b fun _ => x := fun x => by
    have hp : ∀ z, HasFDerivAt (fun z => d z * b z) (d z • fderiv ℝ b z + b z • d) z := fun z =>
      d.hasFDerivAt.mul ((b.contDiff (n := 1)).differentiable (by simp) z).hasFDerivAt
    simp only [secondDeriv]
    rw [fderiv_pi fun _ => (hp _).differentiableAt]
    simp only [ContinuousLinearMap.pi_apply]
    rw [(hp _).fderiv]
    simp [d, secondUnit]
  simp only [derivPairing, hv]
  have hd : Isometry fun x : Line => (fun _ => x : Fin 2 → Line) :=
    Isometry.of_dist_eq fun x y => dist_pi_const x y
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Line))
    (b.continuous.comp hd.continuous) (b.hasCompactSupport.comp_isClosedEmbedding hd.isClosedEmbedding)
    (fun x => b.nonneg) (by
      show b 0 ≠ 0
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
      norm_num)).ne'

/-- On every manifold the derivative that the bracket chooses has the values of any derivative of
the functional, so the choice does not matter. -/
theorem firstDerivative_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ)
    {E : FieldBundle n M} {k : ℕ} {F : Functional E (1 + k)}
    {δ : M → Fin E.size → Functional E k} (h : IsFirstDerivative μ F δ) (x : M)
    (c : Fin E.size) {w : Kernel E k} (hw : IsTestKernel w) :
    firstDerivative μ F x c w = δ x c w :=
  (Classical.epsilon_spec (p := IsFirstDerivative μ F) ⟨δ, h⟩).apply_eq_apply hμ h x c hw

/-- A ghost, a field and their antifields. -/
abbrev ghostBundle : FieldBundle 0 Pt := bundle ![-1, 0, 1, 2]

/-- The pairing of the four fields. -/
def ghostOmega : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- Its inverse. -/
def ghostInv : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

/-- The four fields with their pairing. -/
abbrev ghostFields : PairedBundle 0 Pt where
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

/-- The mass of the field. -/
def ghostMass : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]

/-- The coefficient of `c φ φ*` on a word. -/
def gaugeCoeff (α : Fin 3 → Fin 4) : ℝ :=
  if α = ![0, 1, 2] ∨ α = ![0, 2, 1] ∨ α = ![1, 0, 2] then 1
  else if α = ![2, 0, 1] ∨ α = ![1, 2, 0] ∨ α = ![2, 1, 0] then -1 else 0

/-- The term `c φ φ*`: the ghost moves the field along itself. -/
def gaugeTerm : Jet ghostBundle
  | 3 => ofCoeff gaugeCoeff
  | _ => ofCoeff 0

theorem gaugeTerm_of_ne {k : ℕ} (hk : k ≠ 3) : gaugeTerm k = ofCoeff 0 := by
  rcases k with _ | _ | _ | _ | k <;> first | rfl | exact absurd rfl hk

theorem exists_gaugeTerm_eq : ∀ k, ∃ c, gaugeTerm k = ofCoeff c
  | 3 => ⟨gaugeCoeff, rfl⟩
  | 0 | 1 | 2 | _ + 4 => ⟨0, rfl⟩

/-- The zero functional has the zero first derivative. -/
theorem firstDerivative_zero {k : ℕ} (x : Pt) (a : Fin 4) (w : Kernel ghostBundle k) :
    firstDerivative volume (ofCoeff 0 : Functional ghostBundle (1 + k)) x a w = 0 :=
  (firstDerivative_apply isSmoothPositiveDensity_volume
    (δ := fun _ _ => ofCoeff 0) ⟨fun _ _ => isDistribution_ofCoeff _,
      fun _ _ _ => contMDiff_point _, fun s _ => by simp [ofCoeff]⟩ x a (isTestKernel w)).trans
    (by simp [ofCoeff])

/-- `c φ φ*` has no bracket with itself in degree three. -/
theorem bracketId_gaugeTerm (w : Kernel ghostBundle 3) :
    bracketId volume (fun _ => ghostInv) gaugeTerm gaugeTerm 3 w = 0 := by
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
  show crossId _ _ _ _ _ = 0
  by_cases hp : 1 + p.1.2 = 3
  · rw [gaugeTerm_of_ne (k := 1 + p.1.1) (by omega)]
    obtain ⟨c, hc⟩ := exists_gaugeTerm_eq (1 + p.1.2)
    rw [hc]
    refine Finset.sum_eq_zero fun π _ => ?_
    simp [firstDerivative_zero, ofCoeff]
  · rw [gaugeTerm_of_ne (k := 1 + p.1.2) hp]
    exact Finset.sum_eq_zero fun π _ => by simp [ofCoeff]

/-- A massive field has no symmetry that scales it: `φ² / 2 + c φ φ*` solves no master
equation. -/
theorem not_theory_gaugeTerm :
    ¬∃ T : ClassicalTheory 0 Pt, T.toPairedBundle = ghostFields ∧
      HEq T.differential (matOp (deg := ![-1, 0, 1, 2]) ghostMass) ∧
        HEq T.interaction gaugeTerm := by
  rintro ⟨T, hP, hQ, hI⟩
  obtain ⟨P, Q, h1, h2, I, h3, h4, h5, h6, h7, h8⟩ := T
  dsimp only at hP hQ hI
  subst hP
  cases eq_of_heq hQ
  cases eq_of_heq hI
  have h := h8 3 (fun _ α => if α = ![0, 1, 1] then 1 else 0) (isTestKernel _)
  rw [bracketId_gaugeTerm, mul_zero, add_zero] at h
  simp only [opDerivation, gaugeTerm, ofCoeff, Fin.sum_univ_three] at h
  have e : ∀ (i : Fin 3) (α : Fin 3 → Fin 4), α ≠ Function.update ![0, 1, 1] i 2 →
      applyAt 1 (matOp (deg := ![-1, 0, 1, 2]) ghostMass) i
        (parity fun _ β => if β = ![0, 1, 1] then 1 else 0) (origin 3) α = 0 := by
    intro i α hα
    have h2 : α i = 2 → Function.update α i 1 ≠ ![0, 1, 1] := fun h2 he => hα (by
      rw [← he, Function.update_idem, ← h2, Function.update_eq_self])
    refine mul_eq_zero_of_right _ ?_
    change ghostMass.mulVec _ (α i) = 0
    simp only [Matrix.mulVec, dotProduct, parity]
    rcases eq_or_ne (α i) 2 with hi | hi
    · simp [Fin.sum_univ_four, hi, ghostMass, h2 hi]
    · revert hi
      generalize α i = a
      fin_cases a <;> simp [Fin.sum_univ_four, ghostMass]
  rw [Finset.sum_eq_single (Function.update ![0, 1, 1] (0 : Fin 3) 2)
      (fun α _ hα => mul_eq_zero_of_right _ (e 0 α hα)) (by simp),
    Finset.sum_eq_single (Function.update ![0, 1, 1] (1 : Fin 3) 2)
      (fun α _ hα => mul_eq_zero_of_right _ (e 1 α hα)) (by simp),
    Finset.sum_eq_single (Function.update ![0, 1, 1] (2 : Fin 3) 2)
      (fun α _ hα => mul_eq_zero_of_right _ (e 2 α hα)) (by simp)] at h
  simp [applyAt, matOp, parity, ghostMass, gaugeCoeff, FieldBundle.wordDegree,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Finset.sum_filter,
    funext_iff, Fin.forall_fin_succ, Function.update] at h

/-- Two fields and their antifields. -/
abbrev twoPairs : PairedBundle 0 Pt where
  bundle := bundle ![0, 0, 1, 1]
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_volume
  pairing _ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
  coevaluation _ := !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by fin_cases a <;> fin_cases b <;> simp at h ⊢
  pairing_swap _ a b := by fin_cases a <;> fin_cases b <;> simp
  coevaluation_pairing _ a c := by
    change ∑ b : Fin 4, _ = _
    fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four]

/-- The map of the first field to the second antifield alone. -/
def oneWayMass : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

/-- The differential is skew: a mass matrix has to be symmetric. -/
theorem not_theory_oneWayMass :
    ¬∃ T : ClassicalTheory 0 Pt, T.toPairedBundle = twoPairs ∧
      HEq T.differential (matOp (deg := ![0, 0, 1, 1]) oneWayMass) := by
  rintro ⟨T, hP, hQ⟩
  obtain ⟨P, Q, h1, h2⟩ := T
  dsimp only at hP hQ
  subst hP
  cases eq_of_heq hQ
  have hc : ∀ f : Pt → Fin 4 → ℝ, HasCompactSupport f := fun f =>
    (Set.toFinite _).isCompact.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _)
  have h := h2 0 (fun _ => ![1, 0, 0, 0]) (fun _ => ![0, 1, 0, 0]) (contMDiff_point _) (hc _)
    (contMDiff_point _) (hc _) fun x a ha => by fin_cases a <;> simp at ha ⊢
  simp only [pairingIntegral, integral_point] at h
  simp [matOp, oneWayMass, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h

/-- A symmetric matrix pairing a field with its antifield. -/
def symmetricPairing : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The pairing of a field with its antifield is antisymmetric. -/
theorem not_pairedBundle_symmetric :
    ¬∃ P : PairedBundle 0 Pt, P.bundle = doubleBundle ∧
      HEq P.pairing (fun _ : Pt => symmetricPairing) := by
  rintro ⟨P, hb, hp⟩
  obtain ⟨E, μ, hB, hμ, w, k, h1, h2, h3, h4, h5, h6, h7⟩ := P
  dsimp only at hb hp
  subst hb
  cases eq_of_heq hp
  have h := h6 0 0 1
  simp [symmetricPairing] at h
  norm_num at h

/-- Two fields of degree zero have no pairing of degree `-1`. -/
theorem not_pairedBundle_even :
    ¬∃ P : PairedBundle 0 Pt, P.bundle = bundle ![0, 0] ∧
      HEq P.pairing (fun _ : Pt => omega) := by
  rintro ⟨P, hb, hp⟩
  obtain ⟨E, μ, hB, hμ, w, k, h1, h2, h3, h4, h5, h6, h7⟩ := P
  dsimp only at hb hp
  subst hb
  cases eq_of_heq hp
  have h := h5 0 0 1 (by simp)
  simp [omega] at h

/-- The cross terms of two functionals given by coefficients, for any fields on the point. -/
theorem crossId_point {N : ℕ} {deg : Fin N → ℤ} {k l : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (c : (Fin (1 + k) → Fin N) → ℝ) (d : (Fin (1 + l) → Fin N) → ℝ)
    (w : Kernel (bundle deg) (k + l)) :
    crossId volume (fun _ => K) (ofCoeff (deg := deg) c) (ofCoeff (deg := deg) d) w =
      ∑ π ∈ shuffles k l, ∑ γ, d γ * ∑ a, K a (γ (Fin.castAdd l 0)) *
        ∑ β, c (Fin.append ![a] β) * ((-1 : ℝ) ^ (1 + (bundle deg).degree (γ (Fin.castAdd l 0)) +
          (bundle deg).degree (γ (Fin.castAdd l 0)) * (bundle deg).wordDegree (γ ∘ Fin.natAdd 1) +
          (bundle deg).wordDegree β * (bundle deg).wordDegree (γ ∘ Fin.natAdd 1)) *
            reindex π w (origin _) (Fin.append β (γ ∘ Fin.natAdd 1))) := by
  have hδ : IsFirstDerivative volume (ofCoeff (deg := deg) c)
      fun _ a => ofCoeff fun β => c (Fin.append ![a] β) :=
    ⟨fun _ _ => isDistribution_ofCoeff _, fun _ _ _ => contMDiff_point _, fun s _ => by
      rw [integral_point]
      show ∑ α, c α * s (origin _) α = _
      rw [← (Fin.appendEquiv 1 k).sum_comp]
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun a => ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      have ha : a = ![a 0] := by funext i; fin_cases i; rfl
      simp [Fin.appendEquiv, sliceFirst, ← ha,
        Subsingleton.elim (Fin.append ![(0 : Pt)] (origin k)) (origin (1 + k))]⟩
  simp only [crossId]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  refine (firstDerivative_apply isSmoothPositiveDensity_volume hδ _ a (isTestKernel _)).trans ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  show c _ * (_ * reindex π w (Fin.append (origin k) (origin (1 + l) ∘ Fin.natAdd 1)) _) = _
  rw [Subsingleton.elim (Fin.append (origin k) (origin (1 + l) ∘ Fin.natAdd 1)) (origin (k + l))]

/-- The product `φψ` of the field and the antifield. -/
def mixedJet : Jet doubleBundle :=
  fun k => ofCoeff fun α => if k = 2 ∧ ∃ i j, α i = 0 ∧ α j = 1 then 1 else 0

/-- `{φ², ψ} = 2φ`, `{ψ, φ²} = -2φ`, `{φψ, φ} = -φ` and `{φψ, ψ} = ψ`. -/
theorem bracketId_linear (w : Kernel doubleBundle 1) :
    bracketId volume (fun _ => omegaInv) (powJet 2) (coordJet 1) 1 w = 2 * w (origin 1) ![0] ∧
      bracketId volume (fun _ => omegaInv) (coordJet 1) (powJet 2) 1 w =
        -(2 * w (origin 1) ![0]) ∧
      bracketId volume (fun _ => omegaInv) mixedJet (coordJet 0) 1 w = -w (origin 1) ![0] ∧
      bracketId volume (fun _ => omegaInv) mixedJet (coordJet 1) 1 w = w (origin 1) ![1] := by
  have hA : (Finset.univ : Finset (antidiagonal 1)) = {⟨(0, 1), by simp⟩, ⟨(1, 0), by simp⟩} := by
    decide
  have h01 : shuffles 0 1 = {1} := by decide
  have h10 : shuffles 1 0 = {1} := by decide
  have h2 : ∀ f : (Fin 2 → Fin 2) → ℝ,
      ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f => by
    rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
    simp [Finset.sum_insert, add_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
    rw [hA, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [castFunctional, coordJet, powJet, mixedJet]
    rw [crossId_point, crossId_point]
    simp [h01, h10, h2, sum_word_one, Fin.sum_univ_two, powCoeff, omegaInv, castKernel,
      FieldBundle.wordDegree, reindex, koszulSign, Fin.append, Fin.addCases, Fin.forall_fin_two,
      Fin.exists_fin_two]
    exact congrArg (w (origin 1)) (funext fun i => by fin_cases i; rfl)

theorem shuffles_one_one_univ : shuffles 1 1 = {1, Equiv.swap 0 1} := by
  decide

/-- `{φ², φψ} = 2φ²`, whose coefficient is four: both orders of the word count. -/
theorem bracketId_shuffles :
    crossId volume (fun _ => omegaInv) (k := 1) (l := 1) (ofCoeff (powCoeff 2 2))
        (mixedJet 2) (fun _ β => if β = ![0, 0] then 1 else 0) = -4 := by
  have h2 : ∀ f : (Fin 2 → Fin 2) → ℝ,
      ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f => by
    rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
    simp [Finset.sum_insert, add_assoc]
  simp only [mixedJet]
  rw [crossId_point, shuffles_one_one_univ, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [h2, sum_word_one, powCoeff, omegaInv, FieldBundle.wordDegree, reindex,
    koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def, Fin.forall_fin_two, Fin.exists_fin_two,
    funext_iff, Fin.append, Fin.addCases]
  norm_num

/-- `φ φ*`, on words of two of the four fields. -/
def scalingTerm : Jet ghostBundle :=
  fun k => ofCoeff fun α => if k = 2 ∧
    ((∀ i, α i = if (i : ℕ) = 0 then 1 else 2) ∨ ∀ i, α i = if (i : ℕ) = 0 then 2 else 1) then 1 else 0

/-- `c φ*`, on words of two of the four fields. -/
def ghostTerm : Jet ghostBundle :=
  fun k => ofCoeff fun α => if k = 2 then
    (if ∀ i, α i = if (i : ℕ) = 0 then 0 else 2 then 1
      else if ∀ i, α i = if (i : ℕ) = 0 then 2 else 0 then -1 else 0) else 0

/-- `{φ φ*, c φ*} = c φ*`: a bracket whose sign depends on each odd letter passed. -/
theorem bracketId_ghost :
    bracketId volume (fun _ => ghostInv) scalingTerm ghostTerm 2
        (fun _ β => if β = ![2, 0] then 1 else 0) = -1 ∧
      bracketId volume (fun _ => ghostInv) scalingTerm ghostTerm 2
        (fun _ β => if β = ![0, 2] then 1 else 0) = 1 := by
  have hA : (Finset.univ : Finset (antidiagonal 2)) =
      {⟨(0, 2), by simp⟩, ⟨(1, 1), by simp⟩, ⟨(2, 0), by simp⟩} := by decide
  have h4 : (Finset.univ : Finset (Fin 1 → Fin 4)) = {![0], ![1], ![2], ![3]} := by decide
  constructor <;>
  · simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
    rw [hA, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [castFunctional, scalingTerm, ghostTerm]
    rw [crossId_point, crossId_point, crossId_point, shuffles_one_one_univ,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [← (Fin.appendEquiv 1 1).sum_comp, Fintype.sum_prod_type, h4, ghostInv,
      castKernel, FieldBundle.wordDegree, reindex, koszulSign, Fin.prod_univ_two,
      Equiv.swap_apply_def, Fin.forall_fin_two, funext_iff, Fin.append, Fin.addCases,
      Fin.appendEquiv]

/-- The kernel of the inverse of the pairing. -/
def inverseKernel : Kernel doubleBundle 2 :=
  fun _ α => omegaInv (α 0) (α 1)

/-- The bracket is `(-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B` for `Δ = -∂_K`: for two coordinates,
and for `A = φψ`, of degree `-1`, with `B = φ`. -/
theorem bracketId_laplacian :
    (∀ a b : Fin 2, bracketId volume (fun _ => omegaInv) (coordJet a) (coordJet b) 0 (fun _ _ => 1) =
      (-1 : ℝ) ^ (a : ℕ) * bvLaplacian inverseKernel (m := 0)
        (shuffleProduct (k := 1) (l := 1) (coordJet a 1) (coordJet b 1)) (fun _ _ => 1)) ∧
      ∀ w : Kernel doubleBundle 1,
        bracketId volume (fun _ => omegaInv) mixedJet (coordJet 0) 1 w =
          -(bvLaplacian inverseKernel (m := 1) (shuffleProduct (k := 2) (l := 1) (mixedJet 2) (coordJet 0 1)) w -
            shuffleProduct (k := 0) (l := 1) (bvLaplacian inverseKernel (m := 0) (mixedJet 2))
              (coordJet 0 1) w) := by
  have h2 : ∀ f : (Fin 2 → Fin 2) → ℝ,
      ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f => by
    rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
    simp [Finset.sum_insert, add_assoc]
  have h11 : shuffles 1 1 = {1, Equiv.swap 0 1} := shuffles_one_one_univ
  have h21 : shuffles 2 1 = {1, Equiv.swap 1 2, (finRotate 3).symm} := by decide
  have h01 : shuffles 0 1 = {1} := by decide
  refine ⟨fun a b => ?_, fun w => ?_⟩
  · simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨(0, 0), by simp⟩ (fun p _ hp => absurd (Subtype.ext (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      ext <;> simp at this ⊢ <;> omega)) hp) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [castFunctional, coordJet]
    rw [crossId_point, shuffles_zero_zero, Finset.sum_singleton]
    fin_cases a <;> fin_cases b <;>
      simp [bvLaplacian, contract, shuffleProduct, tensor, h11, ofCoeff, inverseKernel, insertKernel,
        parity, sum_word_one, omegaInv, castKernel, FieldBundle.wordDegree,
        reindex, koszulSign, Fin.prod_univ_two, Fin.append, Fin.addCases,
        Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide)] <;>
      norm_num
  · rw [(bracketId_linear w).2.2.1]
    obtain ⟨g, rfl⟩ : ∃ g : Fin 2 → ℝ, w = fun _ α => g (α 0) := ⟨fun a => w (origin 1) ![a],
      funext fun x => funext fun α => congrArg₂ w (Subsingleton.elim _ _)
        (funext fun i => by fin_cases i; rfl)⟩
    simp only [bvLaplacian, contract, shuffleProduct, h21, h01]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton]
    simp [tensor, mixedJet, coordJet, bvLaplacian, contract, ofCoeff, h2, sum_word_one, inverseKernel, insertKernel,
      parity, omegaInv, Fin.exists_fin_two, FieldBundle.wordDegree, reindex,
      koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def, Fin.append,
      Fin.addCases]
    ring

/-- Two points whose only measurable sets are the trivial ones. -/
def TwoPoints : Type := Bool

instance : TopologicalSpace TwoPoints := ⊥

instance : DiscreteTopology TwoPoints := ⟨rfl⟩

instance : MeasurableSpace TwoPoints := ⊥

instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) TwoPoints := ChartedSpace.ofDiscreteTopology

/-- The measurable sets under a pairing are the Borel sets: two discrete points that are not told
apart carry none. -/
theorem not_pairedBundle_trivialMeasurable : IsEmpty (PairedBundle 0 TwoPoints) := by
  refine ⟨fun P => ?_⟩
  have h : MeasurableSet ({(true : Bool)} : Set TwoPoints) := by
    have := P.borelSpace
    exact (isClosed_discrete _).measurableSet
  rcases MeasurableSpace.measurableSet_bot_iff.1 h with h | h
  · exact Set.singleton_ne_empty _ h
  · exact Bool.false_ne_true (show (false : TwoPoints) ∈ ({(true : Bool)} : Set TwoPoints) from
      h ▸ trivial)

theorem contDiff_single : ContDiff ℝ ∞ fun a : ℝ => (EuclideanSpace.single 0 a : Line) :=
  contDiff_euclidean.2 fun i => by
    rw [Subsingleton.elim i 0]
    simp only [PiLp.single_apply, if_pos]
    exact contDiff_id

/-- A chart of the line with a corner at the origin. -/
def cornerChart : Line ≃ₜ Line where
  toFun y := EuclideanSpace.single 0 (y 0 + |y 0| / 2)
  invFun y := EuclideanSpace.single 0 (min (2 * y 0) (2 * y 0 / 3))
  left_inv y := by
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    rcases le_total 0 (y 0) with h | h
    · simp [abs_of_nonneg h]; rw [min_eq_right (by linarith)]; ring
    · simp [abs_of_nonpos h]; rw [min_eq_left (by linarith)]; ring
  right_inv y := by
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    rcases le_total 0 (y 0) with h | h
    · simp [min_eq_right (show 2 * y 0 / 3 ≤ 2 * y 0 by linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * y 0 / 3 by linarith)]; ring
    · simp [min_eq_left (show 2 * y 0 ≤ 2 * y 0 / 3 by linarith),
        abs_of_nonpos (show 2 * y 0 ≤ (0 : ℝ) by linarith)]; ring
  continuous_toFun := contDiff_single.continuous.comp (by fun_prop)
  continuous_invFun := contDiff_single.continuous.comp (by fun_prop)

/-- The line with that chart beside its coordinate. -/
def CornerLine : Type := Line

instance : TopologicalSpace CornerLine := inferInstanceAs (TopologicalSpace Line)

instance : MeasurableSpace CornerLine := inferInstanceAs (MeasurableSpace Line)

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) CornerLine where
  atlas := {OpenPartialHomeomorph.refl Line, cornerChart.toOpenPartialHomeomorph}
  chartAt _ := OpenPartialHomeomorph.refl Line
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Or.inl rfl

/-- The base of a pairing is a smooth manifold: the two charts are not compatible. -/
theorem not_pairedBundle_corner : IsEmpty (PairedBundle 1 CornerLine) := by
  refine ⟨fun P => ?_⟩
  have h := P.isManifold.compatible
    (show OpenPartialHomeomorph.refl Line ∈ atlas (EuclideanSpace ℝ (Fin 1)) CornerLine from Or.inl rfl)
    (show cornerChart.toOpenPartialHomeomorph ∈ atlas (EuclideanSpace ℝ (Fin 1)) CornerLine from Or.inr rfl)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have hd : DifferentiableAt ℝ cornerChart 0 := by
    have h1 := h.1
    simp [contDiffPregroupoid] at h1
    exact ((h1 0 ⟨trivial, trivial⟩).contDiffAt (Filter.mem_of_superset Filter.univ_mem fun _ _ => ⟨trivial, trivial⟩)).differentiableAt (by simp)
  have hz : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = (0 : Line) := PiLp.ext fun i => by simp
  have hd' : DifferentiableAt ℝ cornerChart (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) := hz ▸ hd
  have h1 : DifferentiableAt ℝ (fun a : ℝ => (cornerChart (EuclideanSpace.single 0 a)) 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).differentiableAt.comp 0
      (hd'.comp 0 (contDiff_single.differentiable (by simp) 0))
  refine not_differentiableAt_abs_zero (((h1.sub differentiableAt_id).mul_const 2).congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall fun a => by simp [cornerChart]

/-- The increasing function `y ↦ y + y |y| ^ (2 k + 1)`.  It has `2 k + 1` continuous derivatives
and no more. -/
def kink (k : ℕ) (y : ℝ) : ℝ := y + y * |y| ^ (2 * k + 1)

theorem strictMono_kink (k : ℕ) : StrictMono (kink k) := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun y => by simp [kink]; ring) fun a ha b hb h => ?_
  simp only [kink, abs_of_nonneg ha.out, abs_of_nonneg hb.out]
  have := ha.out
  gcongr

theorem surjective_kink (k : ℕ) : Function.Surjective (kink k) := fun c => by
  refine mem_range_of_exists_le_of_exists_ge (by unfold kink; fun_prop) ⟨-|c|, ?_⟩ ⟨|c|, ?_⟩
  · have := neg_abs_le c
    have : 0 ≤ |c| * |c| ^ (2 * k + 1) := by positivity
    simp only [kink, abs_neg, abs_abs]
    linarith
  · have := le_abs_self c
    have : 0 ≤ |c| * |c| ^ (2 * k + 1) := by positivity
    simp only [kink, abs_abs]
    linarith

/-- On the two half-lines its derivatives of order `2 k + 2` are constants of opposite signs. -/
theorem not_contDiff_kink (k : ℕ) : ¬ContDiff ℝ ∞ (kink k) := by
  intro h
  let f : ℝ → ℝ := fun y => y * |y| ^ (2 * k + 1)
  have hf : ContDiff ℝ ∞ f := by
    simpa [f, kink, Function.comp_def] using h.sub contDiff_id
  have hc := (contDiff_infty.1 hf (2 * k + 2)).continuous_iteratedDeriv' (2 * k + 2)
  have hp (y : ℝ) : iteratedDeriv (2 * k + 2) (fun y : ℝ => y ^ (2 * k + 2)) y =
      (2 * k + 2).factorial := by
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have h1 (y : ℝ) (hy : 0 < y) : iteratedDeriv (2 * k + 2) f y = (2 * k + 2).factorial :=
    (Filter.EventuallyEq.iteratedDeriv_eq _ (by
      filter_upwards [lt_mem_nhds hy] with z hz
      simp only [f, abs_of_pos hz]
      ring)).trans (hp y)
  have h2 (y : ℝ) (hy : y < 0) : iteratedDeriv (2 * k + 2) f y = -(2 * k + 2).factorial :=
    (Filter.EventuallyEq.iteratedDeriv_eq _ (by
      filter_upwards [gt_mem_nhds hy] with z hz
      show f z = -z ^ (2 * k + 2)
      simp only [f, abs_of_neg hz, Odd.neg_pow ⟨k, rfl⟩]
      ring)).trans ((iteratedDeriv_fun_neg _ _ _).trans (congrArg _ (hp y)))
  have hk : (0 : ℝ) < (2 * k + 2).factorial := by positivity
  have key (d : ℝ) (hd : |d| < (2 * k + 2).factorial) : iteratedDeriv (2 * k + 2) f 0 = d := by
    obtain ⟨hd, hd'⟩ := abs_lt.1 hd
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc
      ⟨-1, ((h2 _ (by norm_num)).trans_lt hd).le⟩ ⟨1, (hd'.trans_eq (h1 _ one_pos).symm).le⟩
    rcases lt_trichotomy t 0 with h0 | rfl | h0
    · exact absurd ((h2 t h0).symm.trans ht) hd.ne
    · exact ht
    · exact absurd ((h1 t h0).symm.trans ht) hd'.ne'
  have := (key 0 (by simpa using hk)).symm.trans (key ((2 * k + 2).factorial / 2)
    (by rw [abs_of_pos (by linarith)]; linarith))
  linarith

/-- The same function as a chart of the line. -/
def kinkChart (k : ℕ) : Line ≃ₜ Line :=
  let φ := ((strictMono_kink k).orderIsoOfSurjective _ (surjective_kink k)).toHomeomorph
  { toFun := fun y => EuclideanSpace.single 0 (φ (y 0))
    invFun := fun y => EuclideanSpace.single 0 (φ.symm (y 0))
    left_inv := fun y => PiLp.ext fun i => by simp [Subsingleton.elim i 0]
    right_inv := fun y => PiLp.ext fun i => by simp [Subsingleton.elim i 0]
    continuous_toFun := contDiff_single.continuous.comp (by fun_prop)
    continuous_invFun := contDiff_single.continuous.comp (by fun_prop) }

/-- The line with that chart beside its coordinate. -/
def KinkLine (_k : ℕ) : Type := Line

instance (k : ℕ) : TopologicalSpace (KinkLine k) := inferInstanceAs (TopologicalSpace Line)

instance (k : ℕ) : MeasurableSpace (KinkLine k) := inferInstanceAs (MeasurableSpace Line)

instance (k : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (KinkLine k) where
  atlas := {OpenPartialHomeomorph.refl Line, (kinkChart k).toOpenPartialHomeomorph}
  chartAt _ := OpenPartialHomeomorph.refl Line
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Or.inl rfl

/-- The base of a pairing has no finite order of smoothness: two charts which are compatible only
up to some derivative are not enough. -/
theorem not_pairedBundle_kink (k : ℕ) : IsEmpty (PairedBundle 1 (KinkLine k)) := by
  refine ⟨fun P => not_contDiff_kink k ?_⟩
  have h := P.isManifold.compatible
    (show OpenPartialHomeomorph.refl Line ∈ atlas (EuclideanSpace ℝ (Fin 1)) (KinkLine k) from
      Or.inl rfl)
    (show (kinkChart k).toOpenPartialHomeomorph ∈ atlas (EuclideanSpace ℝ (Fin 1)) (KinkLine k) from
      Or.inr rfl)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simp [contDiffPregroupoid] at h1
  have hd : ContDiff ℝ ∞ (kinkChart k) := contDiff_iff_contDiffAt.2 fun x =>
    (h1 x ⟨trivial, trivial⟩).contDiffAt (Filter.univ_mem' fun _ => ⟨trivial, trivial⟩)
  have := (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).contDiff.comp (hd.comp contDiff_single)
  simpa [kinkChart, Function.comp_def] using this

instance : MeasurableSpace TwoOriginLine := borel TwoOriginLine

/-- The base of a pairing is Hausdorff: the line with two origins carries none. -/
theorem not_pairedBundle_twoOrigins : IsEmpty (PairedBundle 1 TwoOriginLine) :=
  ⟨fun P => TwoOriginLine.not_t2Space P.t2Space⟩

/-- A field and its antifield on the line. -/
abbrev linePair : FieldBundle 1 Line where
  size := 2
  degree := ![0, 1]
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ _ _ h := Matrix.one_apply_ne fun hab => h (by rw [hab])

/-- The pairing of a field with its antifield whose sign jumps at the origin. -/
def jumpingPairing (x : Line) : Matrix (Fin 2) (Fin 2) ℝ :=
  if 0 ≤ x 0 then omega else -omega

/-- A pairing is smooth: one whose sign jumps is none. -/
theorem not_pairedBundle_jump :
    ¬∃ P : PairedBundle 1 Line, P.bundle = linePair ∧ HEq P.pairing jumpingPairing := by
  rintro ⟨P, hb, hp⟩
  obtain ⟨E, μ, hB, hμ, w, k, h1, h2, h3, h4, h5, h6, h7⟩ := P
  dsimp only at hb hp
  subst hb
  cases eq_of_heq hp
  have e : ∀ t : ℝ, jumpingPairing (EuclideanSpace.single 0 t) 0 1 = if 0 ≤ t then 1 else -1 :=
    fun t => by by_cases h : 0 ≤ t <;> simp [jumpingPairing, omega, h]
  have hc : Continuous fun t : ℝ => if 0 ≤ t then (1 : ℝ) else -1 :=
    ((h1 0 1).continuous.comp contDiff_single.continuous).congr e
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0) ⟨-1, by norm_num⟩
    ⟨1, by norm_num⟩
  by_cases h : 0 ≤ t <;> simp [h] at ht

/-- The turning vector among the two fields. -/
def evenVec (x : Line) : Fin 4 → ℝ := ![Real.cos (x 0), Real.sin (x 0), 0, 0]

/-- The turning vector among the two antifields. -/
def oddVec (x : Line) : Fin 4 → ℝ := ![0, 0, Real.cos (x 0), Real.sin (x 0)]

theorem dotProduct_turning (x : Line) :
    evenVec x ⬝ᵥ evenVec x = 1 ∧ oddVec x ⬝ᵥ oddVec x = 1 ∧
      evenVec x ⬝ᵥ oddVec x = 0 ∧ oddVec x ⬝ᵥ evenVec x = 0 := by
  simp [evenVec, oddVec, dotProduct, Fin.sum_univ_four, ← sq]

theorem contMDiff_evenVec (a : Fin 4) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x => evenVec x a := by
  have h0 : ContDiff ℝ ∞ fun x : Line => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).contDiff
  fin_cases a <;> simp [evenVec] <;> first
    | exact contMDiff_const
    | exact (Real.contDiff_cos.comp h0).contMDiff
    | exact (Real.contDiff_sin.comp h0).contMDiff

theorem contMDiff_oddVec (a : Fin 4) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x => oddVec x a := by
  have h0 : ContDiff ℝ ∞ fun x : Line => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).contDiff
  fin_cases a <;> simp [oddVec] <;> first
    | exact contMDiff_const
    | exact (Real.contDiff_cos.comp h0).contMDiff
    | exact (Real.contDiff_sin.comp h0).contMDiff

/-- A line turning along the base in the fields and the same line in the antifields. -/
abbrev turningBundle : FieldBundle 1 Line where
  size := 4
  degree := ![0, 0, 1, 1]
  proj x := Matrix.vecMulVec (evenVec x) (evenVec x) + Matrix.vecMulVec (oddVec x) (oddVec x)
  contMDiff_proj a b := ((contMDiff_evenVec a).mul (contMDiff_evenVec b)).add
    ((contMDiff_oddVec a).mul (contMDiff_oddVec b))
  proj_mul_proj x := by
    simp [add_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec, dotProduct_turning x]
  proj_transpose x := by simp [Matrix.transpose_add, Matrix.transpose_vecMulVec]
  proj_eq_zero x a b h := by
    fin_cases a <;> fin_cases b <;> simp [evenVec, oddVec] at h ⊢

/-- Lebesgue measure is a smooth positive density on the line. -/
theorem isSmoothPositiveDensity_line : IsSmoothPositiveDensity 1 (volume : Measure Line) :=
  fun x => ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, by simp [chartAt_self_eq]⟩

/-- A field in the turning line paired with its antifield. -/
abbrev turningPair : PairedBundle 1 Line where
  bundle := turningBundle
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_line
  pairing x := Matrix.vecMulVec (evenVec x) (oddVec x) - Matrix.vecMulVec (oddVec x) (evenVec x)
  coevaluation x :=
    -Matrix.vecMulVec (evenVec x) (oddVec x) - Matrix.vecMulVec (oddVec x) (evenVec x)
  contMDiff_pairing a b := ((contMDiff_evenVec a).mul (contMDiff_oddVec b)).sub
    ((contMDiff_oddVec a).mul (contMDiff_evenVec b))
  contMDiff_coevaluation a b := ((contMDiff_evenVec a).mul (contMDiff_oddVec b)).neg.sub
    ((contMDiff_oddVec a).mul (contMDiff_evenVec b))
  pairing_eq x := by
    simp [add_mul, mul_add, sub_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec, dotProduct_turning x]
    abel
  coevaluation_eq x := by
    simp [add_mul, mul_add, sub_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec, dotProduct_turning x]
    abel
  pairing_eq_zero x a b h := by
    fin_cases a <;> fin_cases b <;> simp [evenVec, oddVec] at h ⊢
  pairing_swap x a b := by
    fin_cases a <;> fin_cases b <;> simp [evenVec, oddVec] <;> ring
  coevaluation_pairing x a c := by
    have e : (-Matrix.vecMulVec (evenVec x) (oddVec x) - Matrix.vecMulVec (oddVec x) (evenVec x)) *
        (Matrix.vecMulVec (evenVec x) (oddVec x) - Matrix.vecMulVec (oddVec x) (evenVec x)) =
        Matrix.vecMulVec (evenVec x) (evenVec x) - Matrix.vecMulVec (oddVec x) (oddVec x) := by
      simp [sub_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec, dotProduct_turning x]
      abel
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, e]
    fin_cases a <;> fin_cases c <;> simp [evenVec, oddVec]

/-- Its fibre is proper at every point and depends on the point. -/
theorem turningPair_proj :
    (∀ x, turningPair.bundle.proj x ≠ 1) ∧
      turningPair.bundle.proj 0 ≠ turningPair.bundle.proj (EuclideanSpace.single 0 (Real.pi / 2)) := by
  refine ⟨fun x h => ?_, fun h => ?_⟩
  · have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [evenVec, oddVec] at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq (x 0)]
  · have h0 := congrFun (congrFun h 0) 0
    simp [evenVec, oddVec] at h0

/-- The pairing of all of `ℝ⁴`. -/
def fullPairing : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The inverse of the pairing of all of `ℝ⁴`. -/
def fullInverse : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The pairing lives on the subbundle: that of all of `ℝ⁴` pairs no turning line, although it is
nondegenerate on it. -/
theorem not_pairedBundle_offBundle :
    ¬∃ P : PairedBundle 1 Line, P.bundle = turningBundle ∧
      HEq P.pairing (fun _ : Line => fullPairing) := by
  rintro ⟨P, hb, hp⟩
  obtain ⟨E, μ, hB, hμ, w, k, h1, h2, h3, h4, h5, h6, h7⟩ := P
  dsimp only at hb hp
  subst hb
  cases eq_of_heq hp
  have h := congrFun (congrFun (h3 0) 1) 3
  simp [evenVec, oddVec, fullPairing, Matrix.mul_apply, Fin.sum_univ_four] at h

/-- The inverse lives in the subbundle: that of all of `ℝ⁴` inverts no pairing of the turning
line, although it gives the fields back. -/
theorem not_pairedBundle_offBundle_inverse :
    ¬∃ P : PairedBundle 1 Line, P.bundle = turningBundle ∧
      HEq P.coevaluation (fun _ : Line => fullInverse) := by
  rintro ⟨P, hb, hp⟩
  obtain ⟨E, μ, hB, hμ, w, k, h1, h2, h3, h4, h5, h6, h7⟩ := P
  dsimp only at hb hp
  subst hb
  cases eq_of_heq hp
  have h := congrFun (congrFun (h4 0) 1) 3
  simp [evenVec, oddVec, fullInverse, Matrix.mul_apply, Fin.sum_univ_four] at h

/-- The pairing determines its inverse. -/
theorem coevaluation_unique {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] (P : PairedBundle n M) (x : M)
    (K : Matrix (Fin P.bundle.size) (Fin P.bundle.size) ℝ)
    (hK : P.bundle.proj x * K * P.bundle.proj x = K)
    (hp : ∀ a c, ∑ b, (-1 : ℝ) ^ P.bundle.degree a * K a b * P.pairing x b c =
      P.bundle.proj x a c) :
    K = P.coevaluation x := by
  set e := P.bundle.proj x with he
  set W := P.pairing x with hW
  set C := P.coevaluation x with hC
  let S : Matrix (Fin P.bundle.size) (Fin P.bundle.size) ℝ :=
    Matrix.diagonal fun a => (-1 : ℝ) ^ P.bundle.degree a
  have hmul : ∀ A : Matrix (Fin P.bundle.size) (Fin P.bundle.size) ℝ,
      (∀ a c, ∑ b, (-1 : ℝ) ^ P.bundle.degree a * A a b * W b c = e a c) → S * A * W = e :=
    fun A hA => by
      ext a c
      simpa [S, Matrix.mul_apply, Matrix.diagonal] using hA a c
  have hee : e * e = e := P.bundle.proj_mul_proj x
  have hSS : S * S = 1 := by
    simp [S, ← mul_zpow]
  have hSe : S * e = e * S := by
    ext a c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : P.bundle.degree a = P.bundle.degree c
    · rw [h, mul_comm]
    · simp [he, P.bundle.proj_eq_zero x a c h]
  have absorb : ∀ A : Matrix (Fin P.bundle.size) (Fin P.bundle.size) ℝ,
      e * A * e = A → e * A = A ∧ A * e = A := fun A hA =>
    ⟨by rw [← hA, ← mul_assoc, ← mul_assoc, hee], by rw [← hA, mul_assoc, hee]⟩
  obtain ⟨heC, hCe⟩ := absorb C (P.coevaluation_eq x)
  obtain ⟨heW, hWe⟩ := absorb W (P.pairing_eq x)
  obtain ⟨heK, hKe⟩ := absorb K hK
  have hSCW := hmul C (P.coevaluation_pairing x)
  have h1 : (S * C + (1 - e)) * (W + (1 - e)) = 1 := by
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, mul_assoc S C e, hCe, heW,
      hee, hSCW]
    abel
  have h2 : (W + (1 - e)) * (S * C + (1 - e)) = 1 := mul_eq_one_comm.mp h1
  have h3 : W * (S * C) = e := by
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, hWe, ← mul_assoc e S C,
      ← hSe, mul_assoc S e C, heC, hee] at h2
    rw [← sub_eq_zero] at h2 ⊢
    rw [← h2]
    abel
  have h4 : S * K = S * C := by
    calc S * K = S * K * (W * (S * C)) := by rw [h3, mul_assoc, hKe]
      _ = e * (S * C) := by rw [← mul_assoc, hmul K hp]
      _ = S * C := by rw [← mul_assoc, ← hSe, mul_assoc, heC]
  have := congrArg (S * ·) h4
  simpa [← mul_assoc, hSS] using this

open scoped Classical in
/-- The derivative of a smooth argument at a point of the line. -/
def lineDeriv (x : Line) (_c : Fin lineBundle.size) : Functional lineBundle 1 :=
  fun w => if IsSmoothKernel w then
    fderiv ℝ w (fun _ => x) (fun _ => EuclideanSpace.single 0 1) (fun _ => 0) else 0

theorem lineDeriv_apply {w : Kernel lineBundle 1} (hw : IsSmoothKernel w) (x : Line)
    (c : Fin lineBundle.size) :
    lineDeriv x c w = fderiv ℝ w (fun _ => x) (fun _ => EuclideanSpace.single 0 1) (fun _ => 0) :=
  if_pos hw

theorem isDistribution_lineDeriv (x : Line) (c : Fin lineBundle.size) :
    IsDistribution (lineDeriv x c) := by
  have hd : ∀ {s : Kernel lineBundle 1}, IsSmoothKernel s → Differentiable ℝ s := fun hs =>
    (isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)
  refine (isDistribution_of_bounded (H := lineDeriv x c) (L := {fun _ => x}) (N := 1) (K := 1)
    isCompact_singleton zero_le_one (fun s t hs ht => ?_) (fun a s hs => ?_) (fun s hs => if_neg hs)
    (fun s hs C hC h => ?_) fun s hs => ?_).1
  · rw [lineDeriv_apply (hs.add ht), lineDeriv_apply hs, lineDeriv_apply ht,
      fderiv_add (hd hs _) (hd ht _)]
    rfl
  · rw [lineDeriv_apply (hs.const_smul a), lineDeriv_apply hs, fderiv_const_smul (hd hs _)]
    rfl
  · rw [lineDeriv_apply hs, one_mul, ← Real.norm_eq_abs]
    have h1 := h 1 le_rfl _ rfl
    rw [norm_iteratedFDeriv_one] at h1
    refine (norm_le_pi_norm _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    simpa using h1
  · have e : lineBundle.projectKernel s = s := funext fun y => funext fun α => by
      simp [FieldBundle.projectKernel, Subsingleton.elim _ α, Matrix.one_apply]
    rw [e]

/-- `∫ u v'` on the line has a smooth first derivative, the derivative of the second argument at
the point of the first. -/
theorem isFirstDerivative_lineDeriv : IsFirstDerivative volume derivPairing lineDeriv where
  isDistribution := isDistribution_lineDeriv
  contMDiff_apply c w hw := by
    simp only [lineDeriv_apply hw.1]
    exact ((contDiff_pi.mp (((isSmoothKernel_iff_contDiff.1 hw.1).fderiv_right le_rfl).clm_apply
      contDiff_const) _).comp (contDiff_pi.mpr fun _ => contDiff_id)).contMDiff
  apply_eq s hs := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hs' := isSmoothKernel_iff_contDiff.1 hs.1
    simp only [Fin.sum_univ_one]
    rw [lineDeriv_apply (hs.1.sliceFirst x 0)]
    let z₀ : Fin 1 → Line := fun _ => x
    have ha : ∀ z : Fin 1 → Line, Fin.append ![x] z = ![x, z 0] := fun z =>
      funext fun i => by fin_cases i <;> rfl
    have hdiag : (![x, z₀ 0] : Fin 2 → Line) = fun _ => x :=
      funext fun i => by fin_cases i <;> rfl
    let A : (Fin 1 → Line) →L[ℝ] (Fin 2 → Line) :=
      ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 0]
    have hp : HasFDerivAt (fun z : Fin 1 → Line => (![x, z 0] : Fin 2 → Line)) A z₀ := by
      refine hasFDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hasFDerivAt_const x z₀
      · exact hasFDerivAt_apply 0 z₀
    have hg : HasFDerivAt (fun z : Fin 1 → Line => fun α : Fin 2 → Fin 1 => s ![x, z 0] α)
        ((fderiv ℝ s ![x, z₀ 0]).comp A) z₀ :=
      (hs'.differentiable (by simp) _).hasFDerivAt.comp z₀ hp
    have e : sliceFirst x 0 s = fun z (_ : Fin 1 → Fin 1) => s ![x, z 0] fun _ => 0 :=
      funext fun z => funext fun β => by
        simp only [sliceFirst, ha]
        exact congrArg _ (funext fun i => Subsingleton.elim _ _)
    have hg' := hasFDerivAt_pi.2 fun _ : Fin 1 → Fin 1 =>
      hasFDerivAt_pi'.1 hg fun _ => 0
    rw [e, show (fun _ : Fin 1 => x) = z₀ from rfl, hg'.fderiv, secondDeriv]
    simp [A, hdiag, secondUnit]
    refine congrFun (congrArg _ (funext fun i => ?_)) _
    fin_cases i <;> rfl

/-- It sees more than the values on the diagonal: it is one on an array that vanishes there. -/
theorem exists_lineDeriv_ne :
    ∃ w, IsTestKernel w ∧ w (fun _ => 0) = 0 ∧ lineDeriv 0 0 w = 1 := by
  let b : ContDiffBump (0 : Fin 1 → Line) := ⟨1, 2, one_pos, one_lt_two⟩
  let d : (Fin 1 → Line) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).comp (ContinuousLinearMap.proj 0)
  let w : Kernel lineBundle 1 := fun z _ => d z * b z
  have hw : IsTestKernel w := ⟨isSmoothKernel_iff_contDiff.2 (contDiff_pi.mpr fun _ =>
    d.contDiff.mul b.contDiff), b.hasCompactSupport.mono fun z hz hb =>
      hz (funext fun _ => by simp [w, show b z = 0 from hb])⟩
  refine ⟨w, hw, funext fun _ => by simp [w, d], ?_⟩
  have hp : HasFDerivAt (fun z => d z * b z) (d 0 • fderiv ℝ b 0 + b 0 • d) 0 :=
    d.hasFDerivAt.mul ((b.contDiff (n := 1)).differentiable (by simp) 0).hasFDerivAt
  rw [lineDeriv_apply hw.1, show (fun _ : Fin 1 => (0 : Line)) = 0 from rfl,
    (hasFDerivAt_pi.2 fun _ : Fin 1 → Fin 1 => hp).fderiv]
  simp [d, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]

/-- The point `1 / x` of the line. -/
def inverse (x : Line) : Line := EuclideanSpace.single 0 (x 0)⁻¹

/-- The pairing `∫ u(x) v(1 / x)` of two functions on the line. -/
def inversePairing : Functional lineBundle (1 + 1) := fun s => ∫ x, s ![x, inverse x] fun _ => 0

open scoped Classical in
/-- The value of a smooth argument at `1 / x`, zero at `x = 0`. -/
def inverseValue (x : Line) (_c : Fin lineBundle.size) : Functional lineBundle 1 :=
  fun w => if IsSmoothKernel w ∧ x ≠ 0 then w (fun _ => inverse x) fun _ => 0 else 0

/-- `∫ u(x) v(1 / x)` on the line has a smooth first derivative, the value of the second argument at
`1 / x`.  It is smooth in `x` as long as that argument vanishes far away. -/
theorem isFirstDerivative_inverseValue :
    IsFirstDerivative volume inversePairing inverseValue where
  isDistribution x c := by
    by_cases hx : x = 0
    · refine (isDistribution_of_bounded (H := inverseValue x c) (L := ∅) (N := 0) (K := 0)
        isCompact_empty le_rfl ?_ ?_ ?_ ?_ ?_).1 <;> simp [inverseValue, hx]
    · refine (isDistribution_of_bounded (H := inverseValue x c) (L := {fun _ => inverse x}) (N := 0)
        (K := 1) isCompact_singleton zero_le_one (fun s t hs ht => ?_) (fun a s hs => ?_)
        (fun s hs => if_neg fun h => hs h.1) (fun s hs C hC h => ?_) fun s hs => ?_).1
      · simp [inverseValue, hs, ht, hs.add ht, hx]
      · simp [inverseValue, hs, hs.const_smul a, hx]
      · have h0 := h 0 le_rfl _ rfl
        rw [norm_iteratedFDeriv_zero] at h0
        simpa [inverseValue, hs, hx] using (norm_le_pi_norm _ _).trans h0
      · have e : lineBundle.projectKernel s = s := funext fun y => funext fun α => by
          simp [FieldBundle.projectKernel, Subsingleton.elim _ α, Matrix.one_apply]
        rw [e]
  contMDiff_apply c w hw := by
    have hs := isSmoothKernel_iff_contDiff.1 hw.1
    refine ContDiff.contMDiff (contDiff_iff_contDiffAt.2 fun x => ?_)
    by_cases hx : x = 0
    · subst hx
      obtain ⟨R, hR, h⟩ := hw.2.exists_pos_le_norm
      refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Line) (inv_pos.2 hR)] with y hy
      by_cases hy0 : y = 0
      · simp [inverseValue, hy0]
      · have e : ‖y‖ = |y 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
        have hn : R ≤ ‖(fun _ => inverse y : Fin 1 → Line)‖ := by
          rw [pi_norm_const]
          simpa [inverse, ← e] using (lt_inv_comm₀ (norm_pos_iff.2 hy0) hR).1
            (mem_ball_zero_iff.1 hy) |>.le
        simp [inverseValue, h _ hn]
    · have hx0 : x 0 ≠ 0 := fun h => hx (PiLp.ext fun i => by simp [Subsingleton.elim i 0, h])
      have hi : ContDiffAt ℝ ∞ inverse x := contDiff_single.contDiffAt.comp x
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt.inv hx0)
      refine ContDiffAt.congr_of_eventuallyEq (f := fun y => w (fun _ => inverse y) fun _ => 0)
        ((contDiff_pi.1 hs _).contDiffAt.comp x (contDiffAt_pi.2 fun _ => hi)) ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact if_pos ⟨hw.1, hy⟩
  apply_eq s hs := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Line))] with x hx
    simp only [Fin.sum_univ_one]
    rw [inverseValue, if_pos ⟨hs.1.sliceFirst x 0, hx⟩, sliceFirst]
    congr 1
    · exact funext fun i => by fin_cases i <;> rfl
    · exact Subsingleton.elim _ _

end

end BVTheory.ClassicalTests

namespace BVTheory.ClassicalTests

open scoped Manifold ContDiff Topology
open MeasureTheory Filter
open TopologicalSpace (Opens)

noncomputable section

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- Every local functional that is a distribution has a smooth first derivative, whose value at a
point is supported at that point; the one that the bracket chooses is such a derivative. -/
theorem exists_firstDerivative_of_local {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ)
    {E : FieldBundle n M} {k : ℕ} {F : Functional E (1 + k)} (hF : IsDistribution F)
    (h : IsLocalFunctional μ F) :
    IsFirstDerivative μ F (firstDerivative μ F) ∧
      ∀ x c, distSupport (firstDerivative μ F x c) ⊆ {fun _ => x} :=
  ⟨h.isFirstDerivative_firstDerivative hμ hF, h.distSupport_firstDerivative_subset hμ hF⟩

/-- So the bracket with the interaction of a theory rests on an actual derivative. -/
theorem exists_firstDerivative_interaction (T : ClassicalTheory n M) (k : ℕ) :
    IsFirstDerivative T.density (T.interaction (1 + k))
      (firstDerivative T.density (T.interaction (1 + k))) :=
  (T.isLocalFunctional_interaction _).isFirstDerivative_firstDerivative T.isSmoothPositiveDensity
    (T.isDistribution_interaction _)

/-- Among the observables the differential of an observable is unique. -/
theorem isObservableDifferential_unique (T : ClassicalTheory n M) {U : Set M} (hU : IsOpen U)
    {p q : ℤ} {O O' : Jet T.bundle} (hO : IsClassicalObservable U p O)
    (hO' : IsClassicalObservable U q O') (h : T.IsObservableDifferential O O') :
    O' = T.observableDifferential O := funext fun m =>
  (hO'.isDistribution m).ext_testKernel
    ((ClassicalTheory.observableDifferential_mem hU hO).isDistribution m)
    (hO'.hasCompactSupportIn m).isCompact_distSupport
    ((ClassicalTheory.observableDifferential_mem hU hO).hasCompactSupportIn m).isCompact_distSupport
    fun w hw => (h m w hw).trans (T.isObservableDifferential_observableDifferential O m w hw).symm

/-- **The master equation says that `Q + {I, -}` squares to zero**, for any theory on any
manifold. -/
theorem isObservableDifferential_sq (T : ClassicalTheory n M) (U : Opens M) {p : ℤ}
    {O O' O'' : Jet T.bundle} (hO : IsClassicalObservable (U : Set M) p O)
    (hO' : IsClassicalObservable (U : Set M) (p + 1) O')
    (hO'' : IsClassicalObservable (U : Set M) (p + 2) O'')
    (h : T.IsObservableDifferential O O') (h' : T.IsObservableDifferential O' O'') : O'' = 0 := by
  rw [isObservableDifferential_unique T U.isOpen hO' hO'' h',
    isObservableDifferential_unique T U.isOpen hO hO' h]
  exact ClassicalTheory.observableDifferential_observableDifferential U.isOpen hO

/-- **The observables on an open with this differential are a commutative dg algebra.** -/
theorem classicalObservables_cdga (T : ClassicalTheory n M) (U : Opens M) :
    ∃ d : Jet T.bundle → Jet T.bundle,
      (∀ p O, IsClassicalObservable (U : Set M) p O → T.IsObservableDifferential O (d O)) ∧
      IsCommDGAlgebraOn ℝ (fun p => {O | IsClassicalObservable (U : Set M) p O})
        (observableOne T.bundle) observableMul d :=
  ⟨T.observableDifferential, fun _ O _ => T.isObservableDifferential_observableDifferential O,
    ClassicalTheory.classicalObservables_isCommDGAlgebraOn U⟩

/-- **The differential is `{S, -}` for `S = ½⟨e, Q e⟩ + I`**: each coefficient is the bracket with
a cut-off of that action, whose quadratic term near the support is given by `Q` and the pairing and
whose other terms there are those of `I`. -/
theorem isObservableDifferential_hamiltonian (T : ClassicalTheory n M) {U : Set M} (hU : IsOpen U)
    {p q : ℤ} {O O' : Jet T.bundle} (hO : IsClassicalObservable U p O)
    (hO' : IsClassicalObservable U q O') (h : T.IsObservableDifferential O O') (m : ℕ) :
    ∃ (S : Jet T.bundle) (W : Set M), IsOpen W ∧ IsClassicalObservable Set.univ 0 S ∧
      HasSmoothFirstDerivative T.density S ∧
      (∀ j ≤ m + 1, distSupport (O j) ⊆ Set.univ.pi fun _ => W) ∧
      (∀ w, IsTestKernel w → O' m w = bracketId T.density T.coevaluation S O m w) ∧
      (∀ s, IsTestKernel s → tsupport s ⊆ Set.univ.pi (fun _ => W) →
        S (1 + 1) s = -pairingFunctional T.density T.pairing (T.linearBracket 1) s) ∧
      ∀ j s, j ≠ 2 → IsTestKernel s → tsupport s ⊆ Set.univ.pi (fun _ => W) →
        S j s = T.interaction j s := by
  choose D _ hD hOD using hO.hasCompactSupportIn
  obtain ⟨φ, hφ, hφc, h1⟩ := exists_cutoff (n := n)
    ((Finset.range (m + 2)).isCompact_biUnion fun j _ => hD j)
  have hC : ∀ j ≤ m + 1, distSupport (O j) ⊆
      Set.univ.pi fun _ => ⋃ i ∈ Finset.range (m + 2), D i := fun j hj =>
    (hOD j).trans (Set.pi_mono fun _ _ =>
      Set.subset_biUnion_of_mem (u := D) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))))
  set W : Set M := interior {x | φ x = 1}
  have hW : ∀ x ∈ W, φ =ᶠ[𝓝 x] 1 := fun x hx => mem_interior_iff_mem_nhds.1 hx
  have hcut : ∀ {j : ℕ} {s : Kernel T.bundle j}, tsupport s ⊆ Set.univ.pi (fun _ => W) →
      powerCutoff φ j • s = s := fun {j} _ hs => mul_fun_eq_self (O := Set.univ.pi fun _ => W) (fun y hy =>
    Finset.prod_eq_one fun i _ => (hW _ (hy i trivial)).self_of_nhds) hs
  refine ⟨T.linearTheory.cutoffPairing φ + cutJet φ T.interaction, W, isOpen_interior, ?_, ?_,
    fun j hj => (hC j hj).trans (Set.pi_mono fun _ _ x hx => mem_interior_iff_mem_nhds.2 (h1 x hx)),
    fun w hw => ?_, fun s hs hsW => ?_, fun j s hj hs hsW => ?_⟩
  · exact isClassicalObservable_of_coeff fun j => Submodule.add_mem _
      ((LInfinityTheory.cutoffPairing_mem hφ hφc).coeff j)
      ((ClassicalTheory.isClassicalObservable_cutInteraction hφ hφc (Set.subset_univ _)).coeff j)
  · exact fun j => ⟨_, (Classical.epsilon_spec
      (LInfinityTheory.hasSmoothFirstDerivative_cutoffPairing (T := T.linearTheory) hφ j)).add T.isSmoothPositiveDensity
      ((LInfinityTheory.cutoffPairing_mem (T := T.linearTheory) hφ hφc).coeff _)
      ((ClassicalTheory.isClassicalObservable_cutInteraction hφ hφc (Set.subset_univ _)).coeff _)
      (Classical.epsilon_spec (ClassicalTheory.hasSmoothFirstDerivative_cutInteraction hφ hφc j))⟩
  · rw [isObservableDifferential_unique T hU hO hO' h,
      ClassicalTheory.observableDifferential_eq_poissonBracket hφ hφc hO h1 hC,
      LInfinityTheory.poissonBracket, onSmooth_apply _ hw.1]
  · have hflip := T.isSymmetric_pairingFunctional_linearBracket 1
    rw [Pi.add_apply, Pi.add_apply, LInfinityTheory.cutoffPairing_eq_pairingFunctional (T := T.linearTheory) hφ 1 hs.1,
      castKernel_rfl, show (fun z : Fin (1 + 1) → M => ∏ i, φ (z i)) • s = s from hcut hsW,
      hflip (flipPerm 1 1) s hs, cutJet, mulFunctional_apply hs.1, hcut hsW,
      T.interaction_eq_zero (1 + 1) (by norm_num)]
    simp
  · rw [Pi.add_apply, Pi.add_apply, cutJet, mulFunctional_apply hs.1, hcut hsW, add_eq_right]
    rcases j with _ | _ | _ | j
    · rfl
    · show T.linearTheory.cutoffPairing φ (1 + 0) s = 0
      rw [LInfinityTheory.cutoffPairing_eq_pairingFunctional (T := T.linearTheory) hφ 0 hs.1]
      simp [pairingFunctional, applyFirst, T.linearBracket_of_ne]
    · exact absurd rfl hj
    · obtain ⟨l, hl⟩ : ∃ l, j + 3 = 1 + l := ⟨j + 2, by omega⟩
      revert s
      rw [show j + 1 + 1 + 1 = 1 + l by omega]
      intro s hs hsW
      rw [LInfinityTheory.cutoffPairing_eq_pairingFunctional (T := T.linearTheory) hφ l hs.1]
      simp [pairingFunctional, applyFirst, T.linearBracket_of_ne (show l ≠ 1 by omega)]

/-- The bracket as a map of Taylor sequences. -/
abbrev antibracket (T : ClassicalTheory n M) (A B : Jet T.bundle) : Jet T.bundle :=
  fun m => onSmooth (bracketId T.density T.coevaluation A B m)

/-- **The laws of the antibracket** on observables with smooth first derivative: degree one,
shifted antisymmetry, the Leibniz rule and the Jacobi identity. -/
theorem bracketId_laws (T : ClassicalTheory n M) {U : Opens M} {p q r : ℤ} {A B C : Jet T.bundle}
    (hA : IsClassicalObservable (U : Set M) p A) (hA2 : HasSmoothFirstDerivative T.density A)
    (hB : IsClassicalObservable (U : Set M) q B) (hB2 : HasSmoothFirstDerivative T.density B)
    (hC : IsClassicalObservable (U : Set M) r C) :
    IsClassicalObservable (U : Set M) (p + q + 1) (antibracket T A B) ∧
      antibracket T A B = -(((p + 1) * (q + 1)).negOnePow • antibracket T B A) ∧
      antibracket T A (observableMul B C) = observableMul (antibracket T A B) C +
        ((p + 1) * q).negOnePow • observableMul B (antibracket T A C) ∧
      antibracket T A (antibracket T B C) = antibracket T (antibracket T A B) C +
        ((p + 1) * (q + 1)).negOnePow • antibracket T B (antibracket T A C) :=
  ⟨by
      have h := LInfinityTheory.poissonBracket_mem (T := T.linearTheory) hA hA2 hB
      rw [Set.union_self] at h
      exact h,
    LInfinityTheory.poissonBracket_comm (T := T.linearTheory) hA hA2 hB hB2,
    LInfinityTheory.poissonBracket_observableMul (T := T.linearTheory) hA hA2 hB hC,
    LInfinityTheory.poissonBracket_jacobi (T := T.linearTheory) hA hA2 hB hB2 hC⟩

/-- The linear functional that integrates a field against `f`, as a Taylor sequence. -/
def smeared {E : FieldBundle n M} (μ : Measure M) (f : M → Fin E.size → ℝ) : Jet E
  | 1 => fun s => ∫ x, ∑ a, f x a * s (fun _ => x) (fun _ => a) ∂μ
  | _ => fun _ => 0

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- Its derivative at a point is its integrand there. -/
theorem isFirstDerivative_smeared {E : FieldBundle n M} (μ : Measure M)
    {f : M → Fin E.size → ℝ} (hf : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => f x a)
    (hd : ∀ x c, IsDistribution fun w : Kernel E 0 => f x c * w Fin.elim0 Fin.elim0) :
    IsFirstDerivative μ (smeared μ f (1 + 0))
      fun x c w => f x c * w Fin.elim0 Fin.elim0 := by
  refine ⟨hd, fun c w _ => (hf c).mul contMDiff_const, fun s _ => ?_⟩
  show ∫ x, ∑ a, f x a * s (fun _ => x) (fun _ => a) ∂μ = _
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
  exact congrArg (_ * ·) (congrArg₂ s (funext fun i => by fin_cases i; rfl)
    (funext fun i => by fin_cases i; rfl))

/-- **The bracket of two smeared fields** is the integral, against the density of the pairing, of
its inverse between the two smearings, with the sign of the second. -/
theorem bracketId_smeared (P : PairedBundle n M) {f g : M → Fin P.bundle.size → ℝ}
    (hf : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => f x a) (w : Kernel P.bundle 0) :
    bracketId P.density P.coevaluation (smeared P.density f) (smeared P.density g) 0 w =
      (∫ x, ∑ b, ∑ c, (-1 : ℝ) ^ P.bundle.degree b * (f x c * P.coevaluation x c b * g x b)
        ∂P.density) * w Fin.elim0 Fin.elim0 := by
  have hd : ∀ x c, IsDistribution fun v : Kernel P.bundle 0 => f x c * v Fin.elim0 Fin.elim0 :=
    fun x c => by
      obtain ⟨h1, -⟩ := (observableOne_mem (E := P.bundle) (Set.univ : Set M)).coeff 0
      have := Submodule.smul_mem (observableTerms P.bundle 0 (Set.univ : Set M) 0) (f x c)
        ((observableOne_mem (E := P.bundle) (Set.univ : Set M)).coeff 0)
      convert this.1 using 1
      funext v
      simp [observableOne]
  have ht : ∀ v : Kernel P.bundle 0, IsTestKernel v := fun v => ⟨isSmoothKernel_zero_power v,
    (Set.Subsingleton.isCompact (Set.subsingleton_univ.anti (Set.subset_univ _)))⟩
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨(0, 0), by simp⟩ (fun r _ hr => absurd (Subtype.ext (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp r.2
      ext <;> simp at this ⊢ <;> omega)) hr) (fun h => absurd (Finset.mem_univ _) h)]
  show -crossId _ _ _ _ _ = _
  simp only [crossId, shuffles_zero_zero, Finset.sum_singleton, castKernel_rfl]
  show -(∫ x, ∑ a, g x a * _ ∂P.density) = _
  rw [← integral_neg, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [firstDerivative_apply P.isSmoothPositiveDensity
    (isFirstDerivative_smeared P.density hf hd) x c (ht _)]
  have hw : ∀ (z : Fin 0 → M) (α : Fin 0 → Fin P.bundle.size), w z α = w Fin.elim0 Fin.elim0 :=
    fun z α => congrArg₂ w (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp [FieldBundle.wordDegree, reindex, koszulSign, hw, zpow_add₀]
  ring

end General

/-- On the turning line the field and the antifield with one weight have bracket the integral of
its square, and the other order gives minus that: the inverse moves with the point and is
integrated. -/
theorem bracketId_turningPair {b : Line → ℝ} (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ b)
    (w : Kernel turningBundle 0) :
    bracketId turningPair.density turningPair.coevaluation
        (smeared turningPair.density fun x a => b x * evenVec x a)
        (smeared turningPair.density fun x a => b x * oddVec x a) 0 w =
        (∫ x, b x ^ 2 ∂(volume : Measure Line)) * w Fin.elim0 Fin.elim0 ∧
      bracketId turningPair.density turningPair.coevaluation
        (smeared turningPair.density fun x a => b x * oddVec x a)
        (smeared turningPair.density fun x a => b x * evenVec x a) 0 w =
        -(∫ x, b x ^ 2 ∂(volume : Measure Line)) * w Fin.elim0 Fin.elim0 := by
  refine ⟨?_, ?_⟩
  · rw [bracketId_smeared turningPair (f := fun x a => b x * evenVec x a)
      fun a => hb.mul (contMDiff_evenVec a)]
    refine congrArg (· * _) (integral_congr_ae (.of_forall fun x => ?_))
    show ∑ i : Fin 4, ∑ j : Fin 4, _ = _
    simp [Fin.sum_univ_four, evenVec, oddVec]
    linear_combination b x ^ 2 * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 + 1) *
      Real.sin_sq_add_cos_sq (x 0)
  · rw [bracketId_smeared turningPair (f := fun x a => b x * oddVec x a)
      fun a => hb.mul (contMDiff_oddVec a), ← integral_neg]
    refine congrArg (· * _) (integral_congr_ae (.of_forall fun x => ?_))
    show ∑ i : Fin 4, ∑ j : Fin 4, _ = _
    simp [Fin.sum_univ_four, evenVec, oddVec]
    linear_combination -(b x ^ 2 * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 + 1) *
      Real.sin_sq_add_cos_sq (x 0))

end

end BVTheory.ClassicalTests

namespace BVTheory.ClassicalTests

open scoped Manifold ContDiff Matrix
open MeasureTheory PointModel

noncomputable section

section Gauged

/-- A ghost, two fields and their antifields. -/
abbrev gaugedBundle : FieldBundle 0 Pt := bundle ![-1, 0, 0, 1, 1, 2]

/-- Their pairing. -/
def gaugedPairing : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0;
     0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; -1, 0, 0, 0, 0, 0]

/-- Its inverse. -/
def gaugedInverse : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0;
     0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 1, 0, 0, 0, 0, 0]

/-- The ghost shifts the first field and the second has a mass. -/
def gaugedQ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0]

theorem isDistribution_zero_point {N : ℕ} {deg : Fin N → ℤ} {k : ℕ} :
    IsDistribution (0 : Functional (bundle deg) k) :=
  ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩

/-- On a point every functional is local. -/
theorem isLocalFunctional_point {N : ℕ} {deg : Fin N → ℤ} {k : ℕ} {F : Functional (bundle deg) k}
    (hF : IsDistribution F) : IsLocalFunctional volume F := by
  refine ⟨fun s _ => F s, ⟨0, fun u _ => contMDiff_pow _, fun u v _ _ => funext fun x => ?_,
    fun a u _ => funext fun x => ?_, fun fs hl _ u _ => ?_⟩, fun s _ => by rw [integral_point]⟩
  · exact hF.map_add u v (isAdmissible F u) (isAdmissible F v)
  · exact hF.map_smul a u (isAdmissible F u)
  · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    have e : f • u = f x • u := funext fun y => by
      show f y • u y = f x • u y
      rw [Subsingleton.elim y x]
    simp [iteratedCommutator, commutator, e, hF.map_smul (f x) u (isAdmissible F u)]

/-- The free theory `S = ½ b² + a* c`. -/
abbrev gaugedFree : ClassicalTheory 0 Pt where
  bundle := gaugedBundle
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_volume
  pairing _ := gaugedPairing
  coevaluation _ := gaugedInverse
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by fin_cases a <;> fin_cases b <;> simp [gaugedPairing] at h ⊢
  pairing_swap _ a b := by fin_cases a <;> fin_cases b <;> simp [gaugedPairing]
  coevaluation_pairing _ a c := by
    change ∑ b : Fin 6, _ = _
    fin_cases a <;> fin_cases c <;> simp [gaugedPairing, gaugedInverse, Fin.sum_univ_six]
  differential := matOp gaugedQ
  isEllipticComplex := isEllipticComplex_matOp _
    (fun a c h => by fin_cases a <;> fin_cases c <;> simp [gaugedQ] at h ⊢)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [gaugedQ, Matrix.mul_apply, Fin.sum_univ_six])
  pairing_differential p u v _ _ _ _ hu := by
    simp only [pairingIntegral, integral_point]
    show ∑ a : Fin 6, ∑ b : Fin 6, _ = -(_ * ∑ a : Fin 6, ∑ b : Fin 6, _)
    simp [gaugedPairing, gaugedQ, matOp, Fin.sum_univ_six, Matrix.mulVec, dotProduct]
    have h := fun i (hi : (![-1, 0, 0, 1, 1, 2] : Fin 6 → ℤ) i ≠ p) => hu 0 i hi
    by_cases h1 : p = -1
    · subst h1
      simp [h 2 (by simp), h 3 (by simp)]
    by_cases h0 : p = 0
    · subst h0
      simp [h 0 (by simp), h 3 (by simp)]
    by_cases h2 : p = 1
    · subst h2
      simp [h 0 (by simp), h 2 (by simp)]
    simp [h 0 (by simpa using Ne.symm h1), h 2 (by simpa using Ne.symm h0),
      h 3 (by simpa using Ne.symm h2)]
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction _ := isDistribution_zero_point
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction _ := isLocalFunctional_point isDistribution_zero_point
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional]

/-- Its antibracket and the derivation `Q`, as maps of Taylor sequences. -/
abbrev gBr (A B : Jet gaugedBundle) : Jet gaugedBundle :=
  gaugedFree.linearTheory.poissonBracket A B

/-- The derivation of `Q`. -/
abbrev gD (A : Jet gaugedBundle) : Jet gaugedBundle :=
  gaugedFree.linearTheory.ceDifferential A

/-- The coordinate of the letter `i`. -/
def gX (i : Fin 6) : Jet gaugedBundle :=
  fun k => ofCoeff fun α => if k = 1 ∧ ∀ j, α j = i then 1 else 0

/-- Observables of this bundle. -/
abbrev GObs (d : ℤ) (X : Jet gaugedBundle) : Prop := IsClassicalObservable Set.univ d X

theorem gX_mem (i : Fin 6) : GObs (-gaugedBundle.degree i) (gX i) := by
  refine ⟨fun k => isDistribution_ofCoeff _, fun k π s _ => ?_, fun k s _ hs => ?_,
    fun k => hasCompactSupportIn_univ _⟩
  · refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : k = 1 ∧ ∀ j, α j = i
    · obtain rfl := h.1
      obtain rfl : π = 1 := Subsingleton.elim _ _
      simp [reindex, koszulSign]
    · exact (mul_eq_zero_of_left (if_neg h) _).trans (mul_eq_zero_of_left (if_neg h) _).symm
  · refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h : k = 1 ∧ ∀ j, α j = i
    · obtain rfl := h.1
      exact mul_eq_zero_of_right _ (hs _ _ (by simp [FieldBundle.wordDegree, h.2]))
    · exact mul_eq_zero_of_left (if_neg h) _

theorem gSmooth {d : ℤ} {X : Jet gaugedBundle} (h : GObs d X) :
    HasSmoothFirstDerivative volume X := fun k =>
  (isLocalFunctional_point (h.isDistribution (1 + k))).exists_isFirstDerivative
    isSmoothPositiveDensity_volume (h.isDistribution (1 + k))

theorem observableOne_point :
    observableOne gaugedBundle 0 = ofCoeff fun _ : Fin 0 → Fin 6 => 1 := by
  funext s
  simp only [ofCoeff, Fintype.sum_unique, one_mul]
  exact congrArg₂ s (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem gBr_gX (i j : Fin 6) :
    gBr (gX i) (gX j) = ((-1 : ℝ) ^ gaugedBundle.degree j * gaugedInverse i j) •
      observableOne gaugedBundle := by
  funext m w
  show onSmooth _ w = _
  rw [onSmooth_apply _ (isTestKernel w).1]
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, gX, castFunctional, crossId_point]
  rcases m with _ | m
  · rw [Finset.sum_eq_single ⟨(0, 0), by simp⟩ (fun p _ hp => absurd (Subtype.ext (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      ext <;> simp at this ⊢ <;> omega)) hp) (fun h => absurd (Finset.mem_univ _) h)]
    rw [shuffles_zero_zero, Finset.sum_singleton, Pi.smul_apply, Pi.smul_apply, observableOne_point]
    have hw : ∀ (x : Fin 0 → Pt) (α : Fin 0 → Fin 6), w x α = w (origin 0) Fin.elim0 :=
      fun x α => congrArg₂ w (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have h16 : ∀ f : (Fin (1 + 0) → Fin 6) → ℝ, ∑ γ, f γ = ∑ a, f fun _ => a := fun f =>
      ((Equiv.funUnique (Fin 1) (Fin 6)).symm.sum_comp f).symm
    simp only [h16]
    fin_cases i <;> fin_cases j <;>
      simp [gaugedInverse, FieldBundle.wordDegree, reindex, koszulSign, castKernel, ofCoeff, hw,
        Fin.append, Fin.addCases] <;> norm_num
  · rw [Pi.smul_apply, Pi.smul_apply, show observableOne gaugedBundle (m + 1) = 0 from rfl,
      Pi.zero_apply, smul_zero, neg_eq_zero]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ =>
      Finset.sum_eq_zero fun γ _ => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    by_cases hp : p.1.2 = 0
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
      exact Finset.sum_eq_zero fun β _ => mul_eq_zero_of_left (if_neg fun h => by omega) _
    · exact mul_eq_zero_of_left (if_neg fun h => by omega) _

theorem gD_gX (i : Fin 6) :
    gD (gX i) = ∑ j, (gaugedQ i j * (-1 : ℝ) ^ gaugedBundle.degree j) • gX j := by
  funext m
  rw [show gD (gX i) m = opDerivationSmooth gaugedFree.differential (gX i m) from
    gaugedFree.ceDifferential_linearTheory (gX_mem i) m]
  funext w
  rw [opDerivationSmooth_apply _ _ (isTestKernel w).1, Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, gX, ofCoeff, opDerivation]
  rcases m with _ | _ | m
  · simp
  · have hw : ∀ (x : Fin 1 → Pt) (α : Fin 1 → Fin 6), w x α = w (origin 1) ![α 0] :=
      fun x α => congrArg₂ w (Subsingleton.elim _ _) (funext fun r => by fin_cases r; rfl)
    fin_cases i <;>
      simp [← (Equiv.funUnique (Fin 1) (Fin 6)).symm.sum_comp, Fin.sum_univ_six, applyAt, matOp,
        gaugedQ, parity, Matrix.mulVec, dotProduct, FieldBundle.wordDegree, Function.update, hw]
  · simp

theorem gMul_zero {d : ℤ} {X : Jet gaugedBundle} (hX : GObs d X) : (observableMul X 0) = 0 := by
  simpa using observableMul_smul_right hX (0 : ℝ) (observableOne_mem Set.univ)

theorem gZero_mul (X : Jet gaugedBundle) : (observableMul 0 X) = 0 := by
  simpa using observableMul_smul_left (0 : ℝ) (observableOne gaugedBundle) X

theorem gBr_comm {X Y : Jet gaugedBundle} (hX : GObs 0 X) (hY : GObs 0 Y) : gBr X Y = gBr Y X := by
  simpa [Units.smul_def] using LInfinityTheory.poissonBracket_comm (T := gaugedFree.linearTheory)
    hX (gSmooth hX) hY (gSmooth hY)

theorem gBr_mul {p q r : ℤ} {X Y Z : Jet gaugedBundle} (hX : GObs p X) (hY : GObs q Y)
    (hZ : GObs r Z) :
    gBr X (observableMul Y Z) = observableMul (gBr X Y) Z +
      ((p + 1) * q).negOnePow • observableMul Y (gBr X Z) :=
  LInfinityTheory.poissonBracket_observableMul hX (gSmooth hX) hY hZ

/-- The coordinate of the ghost. -/
abbrev gC : Jet gaugedBundle := gX 0
/-- The coordinate of the first field. -/
abbrev gA : Jet gaugedBundle := gX 1
/-- The coordinate of the second field. -/
abbrev gB : Jet gaugedBundle := gX 2
/-- The coordinate of the antifield of the second field. -/
abbrev gBs : Jet gaugedBundle := gX 4
/-- `a²`. -/
abbrev gP : Jet gaugedBundle := observableMul gA gA
/-- `b* c`. -/
abbrev gZ : Jet gaugedBundle := observableMul gBs gC
/-- `½ a² - b`. -/
abbrev gW : Jet gaugedBundle := (1 / 2 : ℝ) • gP + (-1 : ℝ) • gB
/-- The interaction `½ a⁴ - a² b + 2 a b* c`. -/
abbrev gI : Jet gaugedBundle := observableMul gP gW + (2 : ℝ) • observableMul gA gZ

theorem gA_mem : GObs 0 gA := by simpa using gX_mem 1
theorem gB_mem : GObs 0 gB := by simpa using gX_mem 2
theorem gC_mem : GObs 1 gC := by simpa using gX_mem 0
theorem gBs_mem : GObs (-1) gBs := by simpa using gX_mem 4
theorem gP_mem : GObs 0 gP := by simpa using observableMul_mem gA_mem gA_mem
theorem gZ_mem : GObs 0 gZ := by simpa using observableMul_mem gBs_mem gC_mem
theorem gW_mem : GObs 0 gW :=
  isClassicalObservable_of_coeff fun k => Submodule.add_mem _
    (Submodule.smul_mem _ _ (gP_mem.coeff k)) (Submodule.smul_mem _ _ (gB_mem.coeff k))
theorem gAZ_mem : GObs 0 (observableMul gA gZ) := by simpa using observableMul_mem gA_mem gZ_mem
theorem gPW_mem : GObs 0 (observableMul gP gW) := by simpa using observableMul_mem gP_mem gW_mem
theorem gI_mem : GObs 0 gI :=
  isClassicalObservable_of_coeff fun k => Submodule.add_mem _ (gPW_mem.coeff k)
    (Submodule.smul_mem _ _ (gAZ_mem.coeff k))

theorem gBr_coordinates :
    gBr gA gA = 0 ∧ gBr gA gB = 0 ∧ gBr gA gBs = 0 ∧ gBr gA gC = 0 ∧ gBr gB gA = 0 ∧
      gBr gB gB = 0 ∧ gBr gB gC = 0 ∧ gBr gB gBs = observableOne gaugedBundle := by
  simp [gBr_gX, gaugedInverse]

theorem gBr_A : gBr gA gP = 0 ∧ gBr gA gZ = 0 ∧ gBr gA gW = 0 := by
  obtain ⟨aa, ab, as, ac, -, -, -, -⟩ := gBr_coordinates
  have hP : gBr gA gP = 0 := by
    rw [gBr_mul gA_mem gA_mem gA_mem, aa, gZero_mul gA, gMul_zero gA_mem, smul_zero, zero_add]
  refine ⟨hP, ?_, ?_⟩
  · rw [gBr_mul gA_mem gBs_mem gC_mem, as, ac, gZero_mul gC, gMul_zero gBs_mem, smul_zero,
      zero_add]
  · rw [gBr, LInfinityTheory.poissonBracket_add_right, LInfinityTheory.poissonBracket_smul_right,
      LInfinityTheory.poissonBracket_smul_right]
    show (1 / 2 : ℝ) • gBr gA gP + (-1 : ℝ) • gBr gA gB = 0
    rw [hP, ab, smul_zero, smul_zero, add_zero]

theorem gAdd_mem {d : ℤ} {X Y : Jet gaugedBundle} (hX : GObs d X) (hY : GObs d Y) :
    GObs d (X + Y) :=
  isClassicalObservable_of_coeff fun k => Submodule.add_mem _ (hX.coeff k) (hY.coeff k)

theorem gSmul_mem {d : ℤ} (r : ℝ) {X : Jet gaugedBundle} (hX : GObs d X) : GObs d (r • X) :=
  isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ r (hX.coeff k)

theorem gBr_lin (X Y Y' : Jet gaugedBundle) (r r' : ℝ) :
    gBr X (r • Y + r' • Y') = r • gBr X Y + r' • gBr X Y' := by
  rw [gBr, LInfinityTheory.poissonBracket_add_right, LInfinityTheory.poissonBracket_smul_right,
    LInfinityTheory.poissonBracket_smul_right]

theorem gBr_B : gBr gB gP = 0 ∧ gBr gB gW = 0 ∧ gBr gB gZ = gC := by
  obtain ⟨-, -, -, -, ba, bb, bc, bs⟩ := gBr_coordinates
  have hP : gBr gB gP = 0 := by
    rw [gBr_mul gB_mem gA_mem gA_mem, ba, gZero_mul gA, gMul_zero gA_mem, smul_zero, zero_add]
  refine ⟨hP, ?_, ?_⟩
  · rw [gBr_lin, hP, bb, smul_zero, smul_zero, add_zero]
  · rw [gBr_mul gB_mem gBs_mem gC_mem, bs, bc, gMul_zero gBs_mem, smul_zero, add_zero,
      observableOne_mul gC_mem]

theorem gBr_P {X : Jet gaugedBundle} (hX : GObs 0 X) (h : gBr gA X = 0) : gBr gP X = 0 := by
  rw [gBr_comm gP_mem hX, gBr_mul hX gA_mem gA_mem, gBr_comm hX gA_mem, h, gZero_mul gA,
    gMul_zero gA_mem, smul_zero, zero_add]

theorem gBr_W {X : Jet gaugedBundle} (hX : GObs 0 X) :
    gBr gW X = (1 / 2 : ℝ) • gBr gP X + (-1 : ℝ) • gBr gB X := by
  rw [gBr_comm gW_mem hX, gBr_lin, gBr_comm hX gP_mem, gBr_comm hX gB_mem]

theorem gBr_Z : gBr gZ gZ = 0 := by
  have mul : ∀ {p : ℤ} {X : Jet gaugedBundle}, GObs p X → gBr X gZ =
      (observableMul (gBr X gBs) gC) + ((p +
        1) * -1).negOnePow • (observableMul gBs (gBr X gC)) := fun hX =>
    gBr_mul hX gBs_mem gC_mem
  have swap : ∀ {p : ℤ} {X : Jet gaugedBundle}, GObs p X → gBr X gZ = 0 → gBr gZ X = 0 :=
    fun hX h => (LInfinityTheory.poissonBracket_comm gZ_mem (gSmooth gZ_mem) hX (gSmooth hX)).trans
      (by show -(_ • gBr _ gZ) = 0; rw [h, smul_zero, neg_zero])
  have z : gBr gBs gBs = 0 ∧ gBr gBs gC = 0 ∧ gBr gC gBs = 0 ∧ gBr gC gC = 0 := by
    simp [gBr_gX, gaugedInverse]
  rw [mul gZ_mem, swap gBs_mem (by rw [mul gBs_mem, z.1, z.2.1, gZero_mul gC, gMul_zero gBs_mem,
      smul_zero, zero_add]),
    swap gC_mem (by rw [mul gC_mem, z.2.2.1, z.2.2.2, gZero_mul gC, gMul_zero gBs_mem,
      smul_zero, zero_add]),
    gZero_mul gC, gMul_zero gBs_mem, smul_zero, zero_add]

theorem gBr_zero_deg {p r : ℤ} {X Y Z : Jet gaugedBundle} (hX : GObs p X) (hY : GObs 0 Y)
    (hZ : GObs r Z) : gBr X (observableMul Y Z) = (observableMul (gBr X Y) Z) +
      (observableMul Y (gBr X Z)) := by
  rw [gBr_mul hX hY hZ, mul_zero, Int.negOnePow_zero, one_smul]

theorem gBr_expand {p : ℤ} {X : Jet gaugedBundle} (hX : GObs p X) : gBr X gI =
    (observableMul (gBr X gP) gW) + (observableMul gP (gBr X gW)) +
      (2 : ℝ) • ((observableMul (gBr X gA) gZ) + (observableMul gA (gBr X gZ))) := by
  rw [gBr, LInfinityTheory.poissonBracket_add_right, LInfinityTheory.poissonBracket_smul_right]
  exact congrArg₂ (· + ·) (gBr_zero_deg hX gP_mem gW_mem)
    (congrArg _ (gBr_zero_deg hX gA_mem gZ_mem))

/-- `{I, a} = 0`, `{I, W} = -2 a c` and `{I, Z} = -a² c`. -/
theorem gBr_I : gBr gI gA = 0 ∧ gBr gI gP = 0 ∧ gBr gI gW = (-2 : ℝ) • (observableMul gA gC) ∧
    gBr gI gZ = (-1 : ℝ) • (observableMul gP gC) := by
  obtain ⟨aP, aZ, aW⟩ := gBr_A
  obtain ⟨bP, bW, bZ⟩ := gBr_B
  obtain ⟨aa, ab, -, -, ba, -, -, -⟩ := gBr_coordinates
  have PP := gBr_P gP_mem aP
  have PW := gBr_P gW_mem aW
  have PZ := gBr_P gZ_mem aZ
  have WP : gBr gW gP = 0 := by rw [gBr_comm gW_mem gP_mem, PW]
  have WW : gBr gW gW = 0 := by rw [gBr_W gW_mem, PW, bW, smul_zero, smul_zero, add_zero]
  have WZ : gBr gW gZ = (-1 : ℝ) • gC := by
    rw [gBr_W gZ_mem, PZ, bZ, smul_zero, zero_add]
  have Ia : gBr gI gA = 0 := by
    rw [gBr_comm gI_mem gA_mem, gBr_expand gA_mem, aP, aW, aa, aZ, gZero_mul gW, gMul_zero gP_mem,
      gZero_mul gZ, gMul_zero gA_mem]
    simp
  refine ⟨Ia, ?_, ?_, ?_⟩
  · rw [gBr_comm gI_mem gP_mem, gBr_P gI_mem]
    rw [← gBr_comm gI_mem gA_mem, Ia]
  · rw [gBr_comm gI_mem gW_mem, gBr_expand gW_mem, WP, WW, gBr_comm gW_mem gA_mem, aW, WZ,
      gZero_mul gW, gMul_zero gP_mem, gZero_mul gZ, observableMul_smul_right gA_mem _ gC_mem,
      zero_add, zero_add, zero_add, smul_smul]
    norm_num
  · rw [gBr_comm gI_mem gZ_mem, gBr_expand gZ_mem, gBr_comm gZ_mem gP_mem, PZ,
      gBr_comm gZ_mem gW_mem, WZ,
      gBr_comm gZ_mem gA_mem, aZ, gBr_Z, gZero_mul gW, gZero_mul gZ, gMul_zero gA_mem,
      observableMul_smul_right gP_mem _ gC_mem, zero_add, zero_add, smul_zero, add_zero]

theorem gD_lin (X Y : Jet gaugedBundle) (r r' : ℝ) :
    gD (r • X + r' • Y) = r • gD X + r' • gD Y := by
  rw [gD, LInfinityTheory.ceDifferential_add, LInfinityTheory.ceDifferential_smul,
    LInfinityTheory.ceDifferential_smul]

/-- **The master equation**, with both terms `2 a³ c` up to sign. -/
theorem gauged_master : gD gI = (2 : ℝ) • (observableMul gP (observableMul gA gC)) ∧
    gD gI + (1 / 2 : ℝ) • gBr gI gI = 0 := by
  have dA : gD gA = gC := by simp [gD_gX, Fin.sum_univ_six, gaugedQ]
  have dB : gD gB = 0 := by simp [gD_gX, Fin.sum_univ_six, gaugedQ]
  have dC : gD gC = 0 := by simp [gD_gX, Fin.sum_univ_six, gaugedQ]
  have dS : gD gBs = gB := by simp [gD_gX, Fin.sum_univ_six, gaugedQ]
  have ac : GObs 1 (observableMul gA gC) := by simpa using observableMul_mem gA_mem gC_mem
  have bc : GObs 1 (observableMul gB gC) := by simpa using observableMul_mem gB_mem gC_mem
  have Pc : GObs 1 (observableMul gP gC) := by simpa using observableMul_mem gP_mem gC_mem
  have mul : ∀ {p q : ℤ} {X Y : Jet gaugedBundle}, GObs p X → GObs q Y →
      gD (observableMul X Y) = (observableMul (gD X) Y) +
        p.negOnePow • (observableMul X (gD Y)) := fun hX hY =>
    LInfinityTheory.ceDifferential_observableMul gaugedFree.linearTheory hX hY
  have dP : gD gP = (2 : ℝ) • (observableMul gA gC) := by
    rw [mul gA_mem gA_mem, dA, Int.negOnePow_zero, one_smul,
      ← observableMul_comm_of_zero gA_mem gC_mem, two_smul]
  have dW : gD gW = (observableMul gA gC) := by
    rw [gD_lin, dP, dB, smul_smul, smul_zero, add_zero]
    norm_num
  have dZ : gD gZ = (observableMul gB gC) := by
    rw [mul gBs_mem gC_mem, dS, dC, gMul_zero gBs_mem, smul_zero, add_zero]
  have cc : (observableMul gC gC) = 0 := by
    have h := observableMul_comm gC_mem gC_mem
    rw [mul_one, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have cZ : (observableMul gC gZ) = 0 := by
    rw [← observableMul_assoc gC_mem gBs_mem gC_mem, observableMul_comm gC_mem gBs_mem,
      show ((1 : ℤ) * -1).negOnePow = -1 by simp, Units.smul_def, Units.val_neg, Units.val_one,
      ← Int.cast_smul_eq_zsmul ℝ, observableMul_smul_left,
      observableMul_assoc gBs_mem gC_mem gC_mem, cc, gMul_zero gBs_mem, smul_zero]
  have hPa : (observableMul gA (observableMul gP gC)) =
    (observableMul gP (observableMul gA gC)) := by
    rw [← observableMul_assoc gA_mem gP_mem gC_mem, observableMul_comm_of_zero gA_mem gP_mem,
      observableMul_assoc gP_mem gA_mem gC_mem]
  have hB : (observableMul (observableMul gA gC) gB) =
    (observableMul gA (observableMul gB gC)) := by
    rw [observableMul_assoc gA_mem gC_mem gB_mem, observableMul_comm_of_zero gB_mem gC_mem]
  have d1 : gD gI = (2 : ℝ) • (observableMul gP (observableMul gA gC)) := by
    rw [show gI = (1 : ℝ) • (observableMul gP gW) +
      (2 : ℝ) • (observableMul gA gZ) by rw [one_smul], gD_lin,
      mul gP_mem gW_mem, mul gA_mem gZ_mem, dP, dW, dA, dZ, cZ,
      Int.negOnePow_zero]
    simp only [one_smul]
    rw [observableMul_smul_left,
      IsClassicalObservable.observableMul_add_right ac (gSmul_mem _ gP_mem) (gSmul_mem _ gB_mem),
      observableMul_smul_right ac _ gP_mem, observableMul_smul_right ac _ gB_mem, hB,
      ← observableMul_comm_of_zero gP_mem ac]
    module
  refine ⟨d1, ?_⟩
  obtain ⟨Ia, IP, IW, IZ⟩ := gBr_I
  rw [d1, gBr_expand gI_mem, IP, IW, Ia, IZ, gZero_mul gW, gZero_mul gZ,
    observableMul_smul_right gP_mem _ ac, observableMul_smul_right gA_mem _ Pc, hPa]
  module

/-- The coordinate of the antifield of the first field. -/
abbrev gAs : Jet gaugedBundle := gX 3
/-- The coordinate of the antifield of the ghost. -/
abbrev gCs : Jet gaugedBundle := gX 5

theorem gAs_mem : GObs (-1) gAs := by simpa using gX_mem 3
theorem gCs_mem : GObs (-2) gCs := by simpa using gX_mem 5
theorem gAc_mem : GObs 1 (observableMul gA gC) := by simpa using observableMul_mem gA_mem gC_mem
theorem gAB_mem : GObs (-1) (observableMul gA gBs) :=
    by simpa using observableMul_mem gA_mem gBs_mem
theorem gPA_mem : GObs 0 (observableMul gP gA) := by simpa using observableMul_mem gP_mem gA_mem

theorem gMul_one {d : ℤ} {X : Jet gaugedBundle} (hX : GObs d X) (r : ℝ) :
    (observableMul X (r • observableOne gaugedBundle)) = r • X := by
  rw [observableMul_smul_right hX r (observableOne_mem Set.univ),
    observableMul_comm hX (observableOne_mem Set.univ), mul_zero, Int.negOnePow_zero, one_smul,
    observableOne_mul hX]

theorem gBr_As : gBr gAs gA = (-1 : ℝ) • observableOne gaugedBundle ∧
    gBr gAs gP = (-2 : ℝ) • gA ∧ gBr gAs (observableMul gP gA) = (-3 : ℝ) • gP := by
  have a : gBr gAs gA = (-1 : ℝ) • observableOne gaugedBundle := by simp [gBr_gX, gaugedInverse]
  have P : gBr gAs gP = (-2 : ℝ) • gA := by
    rw [gBr_mul gAs_mem gA_mem gA_mem, a, observableMul_smul_left, observableOne_mul gA_mem,
      gMul_one gA_mem, mul_zero, Int.negOnePow_zero]
    simp only [one_smul]
    module
  refine ⟨a, P, ?_⟩
  rw [gBr_mul gAs_mem gP_mem gA_mem, P, a, observableMul_smul_left, gMul_one gP_mem, mul_zero,
    Int.negOnePow_zero]
  simp only [one_smul]
  module

/-- `a³` is not zero. -/
theorem gPA_ne_zero : (observableMul gP gA) ≠ 0 := fun h => by
  obtain ⟨a, P, PA⟩ := gBr_As
  have z : ∀ X : Jet gaugedBundle, gBr X 0 = 0 := fun X => by
    simpa using LInfinityTheory.poissonBracket_smul_right (T := gaugedFree.linearTheory) 0 X 0
  rw [h, z, eq_comm, smul_eq_zero] at PA
  rw [PA.resolve_left (by norm_num), z, eq_comm, smul_eq_zero] at P
  rw [P.resolve_left (by norm_num), z, eq_comm, smul_eq_zero] at a
  have h1 := congrFun (congrFun (a.resolve_left (by norm_num)) 0) (fun _ _ => (1 : ℝ))
  rw [observableOne_point] at h1
  simp [ofCoeff] at h1

/-- `a³ c` is not zero. -/
theorem gPAc_ne_zero : (observableMul gP (observableMul gA gC)) ≠ 0 := fun h => by
  have sa : gBr gCs gA = 0 := by simp [gBr_gX, gaugedInverse]
  have sc : gBr gCs gC = (-1 : ℝ) • observableOne gaugedBundle := by simp [gBr_gX, gaugedInverse]
  have sP : gBr gCs gP = 0 := by
    rw [gBr_mul gCs_mem gA_mem gA_mem, sa, gZero_mul gA, gMul_zero gA_mem, smul_zero, zero_add]
  have z : gBr gCs 0 = 0 := by
    simpa using LInfinityTheory.poissonBracket_smul_right (T := gaugedFree.linearTheory) 0 gCs 0
  have := congrArg (gBr gCs) h
  rw [z, gBr_mul gCs_mem gP_mem gAc_mem, gBr_mul gCs_mem gA_mem gC_mem, sP, sa, sc,
    gZero_mul, gZero_mul, gMul_one gA_mem, mul_zero, Int.negOnePow_zero] at this
  simp only [one_smul, zero_add] at this
  rw [observableMul_smul_right gP_mem _ gA_mem, smul_eq_zero] at this
  exact gPA_ne_zero (this.resolve_left (by norm_num))

theorem gMul_low {d : ℤ} {X Y : Jet gaugedBundle} (hX : GObs d X) {i j : ℕ}
    (hx : ∀ k < i, X k = 0) (hy : ∀ k < j, Y k = 0) : ∀ m < i + j, (observableMul X Y) m = 0 :=
      fun m hm => by
  rw [observableMul_eq_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h : p.1 < i
  · simpa [hx _ h] using mulTerm_sum_left (m := m) (∅ : Finset ℕ)
      (fun _ => (0 : Functional gaugedBundle p.1)) (Y p.2)
  · rw [hy _ (by omega)]
    simpa using mulTerm_sum_right (m := m) (hX.isDistribution p.1)
      (hX.hasCompactSupportIn p.1).isCompact_distSupport (∅ : Finset ℕ)
      (G := fun _ => (0 : Functional gaugedBundle p.2)) (by simp) (by simp)

theorem gX_low (i : Fin 6) : ∀ k < 1, gX i k = 0 := fun k hk => by
  funext s
  exact Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left (if_neg fun h => by omega) _

theorem gI_low : ∀ k < 3, gI k = 0 := fun k hk => by
  have hP := gMul_low gA_mem (gX_low 1) (gX_low 1)
  have hZ := gMul_low gBs_mem (gX_low 4) (gX_low 0)
  have hW : ∀ k < 1, gW k = 0 := fun k hk => by
    simp only [Pi.add_apply, Pi.smul_apply, hP k (by omega), gX_low 2 k hk, smul_zero, add_zero]
  simp only [Pi.add_apply, Pi.smul_apply, gMul_low gP_mem hP hW k hk,
    gMul_low gA_mem (gX_low 1) hZ k (by omega), smul_zero, add_zero]

/-- The theory `S = ½ b² + a* c + ½ a⁴ - a² b + 2 a b* c` up to the signs of the pairing. -/
abbrev gauged : ClassicalTheory 0 Pt where
  __ := gaugedFree
  interaction := gI
  interaction_eq_zero := gI_low
  isDistribution_interaction := gI_mem.isDistribution
  isSymmetric_interaction := gI_mem.isSymmetric
  isOfDegree_interaction := gI_mem.isOfDegree
  isLocalFunctional_interaction k := isLocalFunctional_point (gI_mem.isDistribution k)
  master_equation m w hw := by
    have h := congrFun (congrFun gauged_master.2 m) w
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      show gD gI m = opDerivationSmooth gaugedFree.differential (gI m) from
        gaugedFree.ceDifferential_linearTheory gI_mem m,
      opDerivationSmooth_apply _ _ hw.1] at h
    have e : gBr gI gI m w = bracketId volume (fun _ => gaugedInverse) gI gI m w :=
      onSmooth_apply _ hw.1
    rwa [e] at h

/-- The interaction `½ a⁴ - a² b + 2 a b* c` extends the free theory to a theory. -/
theorem exists_gauged : ∃ T : ClassicalTheory 0 Pt,
    T.toPairedBundle = gaugedFree.toPairedBundle ∧ HEq T.differential gaugedFree.differential ∧
      HEq T.interaction gI :=
  ⟨gauged, rfl, HEq.rfl, HEq.rfl⟩

/-- **The master equation fixes the sign of the bracket**: with the opposite one it fails. -/
theorem gauged_master_sign : ∃ m w, IsTestKernel w ∧
    opDerivation gauged.differential (gauged.interaction m) w -
      (1 / 2 : ℝ) * bracketId gauged.density gauged.coevaluation gauged.interaction
        gauged.interaction m w ≠ 0 := by
  by_contra h
  refine gPAc_ne_zero ((smul_eq_zero.mp (?_ : (4 : ℝ) • (observableMul gP (observableMul gA gC))
    = 0)).resolve_left
    (by norm_num))
  obtain ⟨d1, d2⟩ := gauged_master
  rw [show (4 : ℝ) • (observableMul gP (observableMul gA gC)) = (2 : ℝ) • gD gI by rw [d1]; module]
  funext m w
  have hw := isTestKernel w
  have e1 : gD gI m w = opDerivation gaugedFree.differential (gI m) w := by
    rw [show gD gI m = opDerivationSmooth gaugedFree.differential (gI m) from
      gaugedFree.ceDifferential_linearTheory gI_mem m, opDerivationSmooth_apply _ _ hw.1]
  have h' : opDerivation gauged.differential (gauged.interaction m) w -
      (1 / 2 : ℝ) * bracketId gauged.density gauged.coevaluation gauged.interaction
        gauged.interaction m w = 0 := not_not.mp fun hn => h ⟨m, w, hw, hn⟩
  have h'' := gauged.master_equation m w hw
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e1]
  linarith

theorem gauged_differential {d : ℤ} {X : Jet gaugedBundle} (hX : GObs d X) :
    gauged.IsObservableDifferential X (gD X + gBr gI X) := fun m w hw => by
  rw [Pi.add_apply, Pi.add_apply,
    show gD X m = opDerivationSmooth gaugedFree.differential (X m) from
      gaugedFree.ceDifferential_linearTheory hX m, opDerivationSmooth_apply _ _ hw.1]
  exact congrArg _ (onSmooth_apply _ hw.1)

/-- **Both terms of the differential act**: `c*` goes to `a* + 2 a b*`, whose three contributions
cancel, and only for the plus sign. -/
theorem gauged_differential_ghost :
    gauged.IsObservableDifferential gCs (gAs + (2 : ℝ) • (observableMul gA gBs)) ∧
    gauged.IsObservableDifferential (gAs + (2 : ℝ) • (observableMul gA gBs)) 0 ∧
    gD (gD gCs - gBr gI gCs) - gBr gI (gD gCs - gBr gI gCs) ≠ 0 := by
  obtain ⟨Ia, IP, -, -⟩ := gBr_I
  obtain ⟨Aa, AP, -⟩ := gBr_As
  have swap : ∀ {q : ℤ} {X : Jet gaugedBundle}, GObs q X →
      gBr gI X = -(((0 + 1) * (q + 1)).negOnePow • gBr X gI) := fun hX =>
    LInfinityTheory.poissonBracket_comm gI_mem (gSmooth gI_mem) hX (gSmooth hX)
  have sa : gBr gCs gA = 0 := by simp [gBr_gX, gaugedInverse]
  have sb : gBr gCs gB = 0 := by simp [gBr_gX, gaugedInverse]
  have ba : gBr gBs gA = 0 := by simp [gBr_gX, gaugedInverse]
  have bb : gBr gBs gB = (-1 : ℝ) • observableOne gaugedBundle := by simp [gBr_gX, gaugedInverse]
  have ab : gBr gAs gB = 0 := by simp [gBr_gX, gaugedInverse]
  have sP : gBr gCs gP = 0 := by
    rw [gBr_zero_deg gCs_mem gA_mem gA_mem, sa, gZero_mul gA, gMul_zero gA_mem, zero_add]
  have bP : gBr gBs gP = 0 := by
    rw [gBr_zero_deg gBs_mem gA_mem gA_mem, ba, gZero_mul gA, gMul_zero gA_mem, zero_add]
  have sZ : gBr gCs gZ = gBs := by
    rw [gBr_mul gCs_mem gBs_mem gC_mem, show gBr gCs gBs = 0 by simp [gBr_gX, gaugedInverse],
      show gBr gCs gC = (-1 : ℝ) • observableOne gaugedBundle by simp [gBr_gX, gaugedInverse],
      gZero_mul gC, gMul_one gBs_mem, zero_add]
    simp [Units.smul_def]
  have bZ : gBr gBs gZ = 0 := by
    rw [gBr_mul gBs_mem gBs_mem gC_mem, show gBr gBs gBs = 0 by simp [gBr_gX, gaugedInverse],
      show gBr gBs gC = 0 by simp [gBr_gX, gaugedInverse],
      gZero_mul gC, gMul_zero gBs_mem, smul_zero, zero_add]
  have aZ : gBr gAs gZ = 0 := by
    rw [gBr_mul gAs_mem gBs_mem gC_mem, show gBr gAs gBs = 0 by simp [gBr_gX, gaugedInverse],
      show gBr gAs gC = 0 by simp [gBr_gX, gaugedInverse],
      gZero_mul gC, gMul_zero gBs_mem, smul_zero, zero_add]
  have Ic : gBr gI gCs = (2 : ℝ) • (observableMul gA gBs) := by
    rw [swap gCs_mem, gBr_expand gCs_mem, gBr_lin, sP, sa, sb, sZ, gZero_mul gW, gZero_mul gZ,
      smul_zero, smul_zero, add_zero, gMul_zero gP_mem]
    simp [Units.smul_def]
  have Ib : gBr gI gBs = (-1 : ℝ) • gP := by
    rw [swap gBs_mem, gBr_expand gBs_mem, gBr_lin, bP, ba, bb, bZ, gZero_mul gW, gZero_mul gZ,
      gMul_zero gA_mem, smul_smul]
    simp only [smul_zero, zero_add, add_zero]
    rw [gMul_one gP_mem]
    simp
  have IAs : gBr gI gAs = (2 : ℝ) • (observableMul gP gA) + (-2 : ℝ) • (observableMul gA gB) +
    (2 : ℝ) • gZ := by
    rw [swap gAs_mem, gBr_expand gAs_mem, gBr_lin, AP, Aa, ab, aZ, observableMul_smul_left,
      observableMul_smul_left, observableOne_mul gZ_mem, gMul_zero gA_mem, smul_zero, add_zero,
      smul_smul, observableMul_smul_right gP_mem _ gA_mem,
      IsClassicalObservable.observableMul_add_right gA_mem (gSmul_mem _ gP_mem)
        (gSmul_mem _ gB_mem), observableMul_smul_right gA_mem _ gP_mem,
      observableMul_smul_right gA_mem _ gB_mem, ← observableMul_comm_of_zero gP_mem gA_mem]
    simp
    module
  have IAB : gBr gI (observableMul gA gBs) = (-1 : ℝ) • (observableMul gP gA) := by
    rw [gBr_zero_deg gI_mem gA_mem gBs_mem, Ia, Ib, gZero_mul gBs,
      observableMul_smul_right gA_mem _ gP_mem, zero_add,
      observableMul_comm_of_zero gA_mem gP_mem]
  have dc : gD gCs = gAs := by simp [gD_gX, Fin.sum_univ_six, gaugedQ]
  have da : gD gAs = 0 := by simp [gD_gX, Fin.sum_univ_six, gaugedQ]
  have dAB : gD (observableMul gA gBs) = (observableMul gA gB) + (-1 : ℝ) • gZ := by
    rw [show gD (observableMul gA gBs) = (observableMul (gD gA) gBs) +
      (0 : ℤ).negOnePow • (observableMul gA (gD gBs)) from
        LInfinityTheory.ceDifferential_observableMul gaugedFree.linearTheory gA_mem gBs_mem,
      Int.negOnePow_zero, one_smul, show gD gA = gC by simp [gD_gX, Fin.sum_univ_six, gaugedQ],
      show gD gBs = gB by simp [gD_gX, Fin.sum_univ_six, gaugedQ],
      observableMul_comm gC_mem gBs_mem, mul_neg, mul_one, Int.negOnePow_neg, Int.negOnePow_one,
      add_comm]
    simp [Units.smul_def]
  have lin : ∀ r : ℝ, gD (gAs + r • (observableMul gA gBs)) + gBr gI (gAs +
    r • (observableMul gA gBs)) =
      (2 - r) • (observableMul gP gA) + (r - 2) • (observableMul gA gB) + (2 - r) • gZ :=
        fun r => by
    rw [gD, LInfinityTheory.ceDifferential_add, LInfinityTheory.ceDifferential_smul, gBr,
      LInfinityTheory.poissonBracket_add_right, LInfinityTheory.poissonBracket_smul_right]
    show gD gAs + r • gD (observableMul gA gBs) + (gBr gI gAs +
      r • gBr gI (observableMul gA gBs)) = _
    rw [da, dAB, IAs, IAB]
    module
  refine ⟨?_, ?_, ?_⟩
  · have := gauged_differential gCs_mem
    rwa [dc, Ic] at this
  · have := gauged_differential (gAdd_mem gAs_mem (gSmul_mem (2 : ℝ) gAB_mem))
    simpa only [lin 2, sub_self, zero_smul, add_zero] using this
  · refine fun h => gPA_ne_zero ((smul_eq_zero.mp (?_ : (-4 : ℝ) • (observableMul gP gA) =
    0)).resolve_left
      (by norm_num))
    rw [dc, Ic, sub_eq_add_neg gAs, ← neg_smul, gD, LInfinityTheory.ceDifferential_add,
      LInfinityTheory.ceDifferential_smul, gBr, LInfinityTheory.poissonBracket_add_right,
      LInfinityTheory.poissonBracket_smul_right] at h
    rw [← h]
    show _ = gD gAs + (-2 : ℝ) • gD (observableMul gA gBs) - (gBr gI gAs +
      (-2 : ℝ) • gBr gI (observableMul gA gBs))
    rw [da, dAB, IAs, IAB]
    module

end Gauged

end

end BVTheory.ClassicalTests

namespace BVTheory.ClassicalTests

open scoped Manifold ContDiff Topology
open MeasureTheory

noncomputable section

section LineTheory

open Models (lineTheory lineFields)

variable (b : ContDiffBump (0 : Models.Line))

/-- The integral `∫ b φ^k` of the product of the field components. -/
def couplingTerm (k : ℕ) : Functional lineFields k := by
  classical
  exact fun s => if IsSmoothKernel s then ∫ x, b x * s (fun _ => x) (fun _ => (0 : Fin 2)) else 0

theorem couplingTerm_apply {k : ℕ} {s : Kernel lineFields k} (hs : IsSmoothKernel s) :
    couplingTerm b k s = ∫ x, b x * s (fun _ => x) (fun _ => (0 : Fin 2)) := by
  simp [couplingTerm, hs]

theorem continuous_diag_apply {k : ℕ} {s : Kernel lineFields k} (hs : IsSmoothKernel s)
    (α : Fin k → Fin 2) : Continuous fun x : Models.Line => s (fun _ => x) α :=
  ((continuous_apply α).comp (isSmoothKernel_iff_contDiff.1 hs).continuous).comp
    (continuous_pi fun _ => continuous_id)

theorem integrable_coupling {k : ℕ} {s : Kernel lineFields k} (hs : IsSmoothKernel s) :
    Integrable fun x => b x * s (fun _ => x) (fun _ => (0 : Fin 2)) :=
  (b.continuous.mul (continuous_diag_apply hs _)).integrable_of_hasCompactSupport
    b.hasCompactSupport.mul_right

theorem isDistribution_couplingTerm (k : ℕ) : IsDistribution (couplingTerm b k) := by
  refine (isDistribution_of_bounded (H := couplingTerm b k)
    (L := (fun x : Models.Line => fun _ : Fin k => x) '' tsupport b)
    (N := 0) (K := ∫ x, b x)
    (b.hasCompactSupport.isCompact.image (continuous_pi fun _ => continuous_id))
    (integral_nonneg fun x => b.nonneg) (fun s t hs ht => ?_) (fun a s hs => ?_)
    (fun s hs => if_neg hs) (fun s hs C hC h => ?_) fun s hs => ?_).1
  · rw [couplingTerm_apply b (hs.add ht), couplingTerm_apply b hs, couplingTerm_apply b ht,
      ← integral_add (integrable_coupling b hs) (integrable_coupling b ht)]
    simp [mul_add]
  · rw [couplingTerm_apply b (hs.const_smul a), couplingTerm_apply b hs, ← integral_const_mul]
    simp [mul_left_comm]
  · rw [couplingTerm_apply b hs, ← Real.norm_eq_abs, ← integral_mul_const]
    refine norm_integral_le_of_norm_le
      ((b.continuous.mul continuous_const).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    by_cases hx : x ∈ tsupport b
    · refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans ?_) b.nonneg
      simpa using h 0 le_rfl _ ⟨x, hx, rfl⟩
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · rw [Models.projectKernel_trivialBundle]

theorem isLocalFunctional_couplingTerm (k : ℕ) :
    IsLocalFunctional volume (couplingTerm b (1 + k)) := by
  refine ⟨fun s z => b (z (Fin.castAdd k 0)) * s z fun _ => (0 : Fin 2),
    ⟨0, fun u hu => ?_, fun u v _ _ => funext fun z => ?_, fun a u _ => funext fun z => ?_,
      fun fs hl _ u _ => ?_⟩, fun s hs => couplingTerm_apply b hs.1⟩
  · exact (b.contDiff.contMDiff.comp (contMDiff_pow_apply _)).mul (contMDiff_pi_space.1 hu _)
  · simp [mul_add]
  · simp [mul_left_comm]
  · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext z
    simp [iteratedCommutator, commutator, mul_left_comm]

/-- Its first derivative, the product of the remaining arguments at the point. -/
def couplingDerivative (k : ℕ) (x : Models.Line) (c : Fin 2) : Functional lineFields k := by
  classical
  exact fun w => if IsSmoothKernel w then
    (if c = 0 then b x * w (fun _ => x) (fun _ => (0 : Fin 2)) else 0) else 0

theorem isFirstDerivative_couplingDerivative (k : ℕ) :
    IsFirstDerivative volume (couplingTerm b (1 + k)) (couplingDerivative b k) where
  isDistribution x c := by
    refine (isDistribution_of_bounded (H := couplingDerivative b k x c) (L := {fun _ => x}) (N := 0)
      (K := b x) isCompact_singleton b.nonneg (fun s t hs ht => ?_) (fun a s hs => ?_)
      (fun s hs => if_neg hs) (fun s hs C hC h => ?_) fun s hs => ?_).1
    · by_cases hc : c = 0 <;> simp [couplingDerivative, hs, ht, hs.add ht, hc, mul_add]
    · by_cases hc : c = 0 <;> simp [couplingDerivative, hs, hs.const_smul a, hc, mul_left_comm]
    · have hb : 0 ≤ b x * C := mul_nonneg b.nonneg hC
      by_cases hc : c = 0
      · simp only [couplingDerivative, hs, hc, if_true, abs_mul, abs_of_nonneg (b.nonneg (x := x))]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (h 0 le_rfl _ rfl)) b.nonneg
        simpa using norm_le_pi_norm (s fun _ => x) fun _ => (0 : Fin 2)
      · simp [couplingDerivative, hs, hc, hb]
    · rw [Models.projectKernel_trivialBundle]
  contMDiff_apply c w hw := by
    by_cases hc : c = 0
    · simp only [couplingDerivative, hw.1, hc, if_true]
      exact (b.contDiff.mul (((contDiff_pi.mp (isSmoothKernel_iff_contDiff.1 hw.1)) _).comp
        (contDiff_pi.mpr fun _ => contDiff_id))).contMDiff
    · simp only [couplingDerivative, hw.1, hc, if_true, if_false]
      exact contMDiff_const
  apply_eq s hs := by
    rw [couplingTerm_apply b hs.1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show _ = ∑ c : Fin 2, _
    have h1 : ∀ c, IsSmoothKernel (sliceFirst x c s) := fun c => hs.1.sliceFirst x c
    simp only [Fin.sum_univ_two, couplingDerivative, h1, if_true,
      show (1 : Fin 2) ≠ 0 from by decide, if_false, add_zero]
    refine congrArg _ (congrArg₂ s (funext fun i => ?_) (funext fun i => ?_)) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp

/-- The bracket sees only the field component of the derivative. -/
theorem firstDerivative_couplingTerm (k : ℕ) :
    firstDerivative volume (couplingTerm b (1 + k)) = couplingDerivative b k := by
  funext x c
  exact ((isLocalFunctional_couplingTerm b k).isFirstDerivative_firstDerivative
    Models.lineTheory.isSmoothPositiveDensity (isDistribution_couplingTerm b _)).isDistribution x c
      |>.ext_of_testKernel ((isFirstDerivative_couplingDerivative b k).isDistribution x c)
      fun w hw => firstDerivative_apply Models.lineTheory.isSmoothPositiveDensity
        (isFirstDerivative_couplingDerivative b k) x c hw

/-- The interaction `∫ b φ³ / 6`. -/
def cubicJet : Jet lineFields := fun k => if k = 3 then couplingTerm b k else 0

theorem couplingTerm_eq_zero {k : ℕ} {s : Kernel lineFields k}
    (h : ∀ x, s (fun _ => x) (fun _ => (0 : Fin 2)) = 0) : couplingTerm b k s = 0 := by
  simp [couplingTerm, h]

theorem firstDerivative_cubicJet_one (k : ℕ) (x : Models.Line) (w : Kernel lineFields k) :
    firstDerivative volume (cubicJet b (1 + k)) x (1 : Fin 2) w = 0 := by
  by_cases h : 1 + k = 3
  · simp only [cubicJet, if_pos h, firstDerivative_couplingTerm, couplingDerivative]
    simp
  · simp only [cubicJet, if_neg h]
    exact congrFun (congrFun (congrFun (firstDerivative_eq_zero_of_eq_zero (F := 0)
      Models.lineTheory.isSmoothPositiveDensity (lineTheory.isDistribution_interaction (1 + k)) rfl)
      x) 1) w

/-- **An interacting theory on the line**: the scalar field with coupling `b`. -/
abbrev lineCubic : ClassicalTheory 1 Models.Line where
  __ := lineTheory
  interaction := cubicJet b
  interaction_eq_zero k hk := if_neg (by omega)
  isDistribution_interaction k := by
    by_cases h : k = 3
    · subst h
      simpa [cubicJet] using isDistribution_couplingTerm b 3
    · simpa [cubicJet, h] using lineTheory.isDistribution_interaction k
  isSymmetric_interaction k π s hs := by
    by_cases h : k = 3
    · simp only [cubicJet, if_pos h]
      rw [couplingTerm_apply b (hs.1.reindex π), couplingTerm_apply b hs.1]
      simp [reindex, koszulSign, Function.comp_def]
    · simp [cubicJet, h]
  isOfDegree_interaction k s hs h0 := by
    by_cases h : k = 3
    · simp only [cubicJet, if_pos h]
      exact couplingTerm_eq_zero b fun x => h0 _ _ (by simp [FieldBundle.wordDegree])
    · simp [cubicJet, h]
  isLocalFunctional_interaction k := by
    by_cases h : k = 3
    · subst h
      show IsLocalFunctional volume (cubicJet b 3)
      rw [cubicJet, if_pos rfl]
      exact isLocalFunctional_couplingTerm b 2
    · simpa [cubicJet, h] using lineTheory.isLocalFunctional_interaction k
  master_equation m w hw := by
    have hd : opDerivation Models.lineDifferential (cubicJet b m) w = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : m = 3
      · simp only [cubicJet, if_pos h]
        refine couplingTerm_eq_zero b fun x => ?_
        simp [applyAt, Models.lineDifferential, Models.componentOp, Models.lineDifferentialMatrix]
      · simp [cubicJet, h]
    have hb : bracketId volume (fun _ => lineTheory.coevaluation 0) (cubicJet b) (cubicJet b) m w
        = 0 := by
      simp only [bracketId, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
      by_cases h : 1 + p.1.2 = 3
      · rw [cubicJet, if_pos h]
        refine couplingTerm_eq_zero b fun x => ?_
        show ∑ c : Fin 2, _ = _
        simp [Fin.sum_univ_two, firstDerivative_cubicJet_one]
      · simp [cubicJet, h]
    show opDerivation Models.lineDifferential (cubicJet b m) w +
      (1 / 2 : ℝ) *
        bracketId volume (fun _ => lineTheory.coevaluation 0) (cubicJet b) (cubicJet b) m w = 0
    rw [hd, hb, mul_zero, add_zero]

/-- Its interaction is not zero. -/
theorem lineCubic_interaction_ne :
    ∃ s, IsTestKernel s ∧ (lineCubic b).interaction 3 s ≠ 0 := by
  let B : ContDiffBump (0 : Fin 3 → Models.Line) := ⟨1, 2, one_pos, one_lt_two⟩
  have hi : Isometry fun x : Models.Line => (fun _ => x : Fin 3 → Models.Line) :=
    Isometry.of_dist_eq fun x y => dist_pi_const x y
  have hs : IsTestKernel (fun z _ => B z : Kernel lineFields 3) :=
    ⟨isSmoothKernel_iff_contDiff.2 (contDiff_pi.mpr fun _ => B.contDiff),
      B.hasCompactSupport.mono fun z hz hB => hz (funext fun _ => hB)⟩
  refine ⟨_, hs, ?_⟩
  show cubicJet b 3 _ ≠ 0
  rw [cubicJet, if_pos rfl, couplingTerm_apply b hs.1]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Models.Line))
    (b.continuous.mul (B.continuous.comp hi.continuous)) b.hasCompactSupport.mul_right
    (fun x => mul_nonneg b.nonneg B.nonneg) ?_).ne'
  show b 0 * B 0 ≠ 0
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
    B.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
  norm_num

/-- **The master equation holds up to boundary terms**, so on test arrays alone: there is a theory,
Chern–Simons theory on the line, for which it fails on an array without compact support, a step in
one argument. -/
theorem exists_boundaryTerm : ∃ (T : ClassicalTheory 1 (EuclideanSpace ℝ (Fin 1))) (m : ℕ)
    (w : Kernel T.bundle m), IsSmoothKernel w ∧ opDerivation T.differential (T.interaction m) w +
      (1 / 2 : ℝ) * bracketId T.density T.coevaluation T.interaction T.interaction m w ≠ 0 :=
  ⟨BoundaryTerm.theory, 3, BoundaryTerm.step, BoundaryTerm.isSmoothKernel_step,
    BoundaryTerm.master_step_ne_zero⟩

/-- The zero differential makes no theory on the line: ellipticity is asked. -/
theorem not_theory_lineZero : ¬∃ T : ClassicalTheory 1 Models.Line,
    T.toPairedBundle = lineTheory.toPairedBundle ∧
      HEq T.differential (fun _ => 0 : FieldOp lineFields) := by
  rintro ⟨T, hP, hQ⟩
  obtain ⟨P, Q, hell⟩ := T
  subst hP
  obtain rfl := eq_of_heq hQ
  obtain ⟨-, -, r, -, h⟩ := hell
  have hz : ∀ (fs : List (Models.Line → ℝ)) (u : Models.Line → Fin 2 → ℝ), iteratedCommutator fs
      (fun _ : Models.Line → Fin 2 → ℝ => (0 : Models.Line → Fin 2 → ℝ)) u = 0 := by
    intro fs
    induction fs with
    | nil => intro u; rfl
    | cons f fs ih =>
      intro u
      change commutator f (iteratedCommutator fs _) u = 0
      simp [commutator, ih]
  let L : Models.Line →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) L 0 ≠ 0 := by
    rw [mfderiv_eq_fderiv, L.fderiv]
    intro h0
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : Models.Line) 0 = 0 :=
      DFunLike.congr_fun h0 (EuclideanSpace.single 0 (1 : ℝ))
    simp at h1
  obtain ⟨w, hw⟩ := h 0 L (contMDiff_iff_contDiff.mpr L.contDiff) hne 0
    (![1, 0] : Fin 2 → ℝ) (Matrix.one_mulVec _)
    (fun a ha => by fin_cases a <;> first | exact absurd rfl ha | rfl) (congrFun (hz _ _) 0)
  have h2 : (0 : Fin 2 → ℝ) = ![1, 0] := (congrFun (hz _ (fun _ => w)) 0).symm.trans hw
  exact zero_ne_one (congrFun h2 0)

/-- Support on the line: `∫ b φ³` is an observable exactly on the sets that contain the support
of `b`, so on no set missing `0`. -/
theorem isClassicalObservable_cubicJet :
    (∀ U, tsupport b ⊆ U → IsClassicalObservable U 0 (cubicJet b)) ∧
      ∀ U, (0 : Models.Line) ∉ U → ¬IsClassicalObservable U 0 (cubicJet b) := by
  refine ⟨fun U hU => ⟨(lineCubic b).isDistribution_interaction,
    (lineCubic b).isSymmetric_interaction, (lineCubic b).isOfDegree_interaction, fun k => ?_⟩,
    fun U hU h => ?_⟩
  · refine ⟨tsupport b, hU, b.hasCompactSupport, fun z hz => ?_⟩
    by_contra hn
    obtain ⟨i, hi⟩ : ∃ i, z i ∉ tsupport b := by simpa using hn
    obtain ⟨s, hs, hsW, hne⟩ := hz ((fun z => z i) ⁻¹' (tsupport b)ᶜ)
      ((isClosed_tsupport b).isOpen_compl.preimage (continuous_apply i)) hi
    refine hne ?_
    by_cases h : k = 3
    · simp only [cubicJet, if_pos h, couplingTerm_apply b hs.1]
      refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport b
      · have : s (fun _ => x) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hsW hm hx
        simp [this]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [cubicJet, h]
  · obtain ⟨C, hCU, -, hC⟩ := h.hasCompactSupportIn 3
    refine hU (hCU (hC (a := fun _ => 0) (fun W hW h0 => ?_) 0 trivial))
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hW _ h0
    let B : ContDiffBump (fun _ => 0 : Fin 3 → Models.Line) :=
      ⟨ε / 4, ε / 2, by linarith, by linarith⟩
    have hs : IsTestKernel (fun z _ => B z : Kernel lineFields 3) :=
      ⟨isSmoothKernel_iff_contDiff.2 (contDiff_pi.mpr fun _ => B.contDiff),
        B.hasCompactSupport.mono fun z hz hB => hz (funext fun _ => hB)⟩
    have hi : Isometry fun x : Models.Line => (fun _ => x : Fin 3 → Models.Line) :=
      Isometry.of_dist_eq fun x y => dist_pi_const x y
    refine ⟨_, hs, (tsupport_comp_subset (g := fun a : ℝ => fun _ : Fin 3 → Fin 2 => a) rfl
      B).trans (B.tsupport_eq.trans_subset fun z hz => hb ?_), ?_⟩
    · exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by
        show ε / 2 < ε
        linarith))
    · show cubicJet b 3 _ ≠ 0
      rw [cubicJet, if_pos rfl, couplingTerm_apply b hs.1]
      refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Models.Line))
        (b.continuous.mul (B.continuous.comp hi.continuous)) b.hasCompactSupport.mul_right
        (fun x => mul_nonneg b.nonneg B.nonneg) ?_).ne'
      show b 0 * B (fun _ => 0) ≠ 0
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
        B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]
      norm_num

/-- One scalar field on the line. -/
abbrev scalarLine : FieldBundle 1 (EuclideanSpace ℝ (Fin 1)) where
  size := 1
  degree := 0
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := one_mul 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ _ _ h := (h rfl).elim

/-- The `k`-th power of the value of the field at `x`. -/
def powerAt (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ) : Functional scalarLine k := by
  classical
  exact fun s => if IsSmoothKernel s then s (fun _ => x) 0 else 0

/-- The series of the powers `φ(x_k)^k` is an observable on the line for any points `x_k`: the
supports of the coefficients may leave every compact set. -/
theorem isClassicalObservable_powerAt (x : ℕ → EuclideanSpace ℝ (Fin 1)) :
    IsClassicalObservable Set.univ 0 fun k => powerAt (x k) k := by
  have happ (k : ℕ) (s : Kernel scalarLine k) (hs : IsSmoothKernel s) :
      powerAt (x k) k s = s (fun _ => x k) 0 := if_pos hs
  have hd (k : ℕ) : IsDistribution (powerAt (x k) k) ∧
      distSupport (powerAt (x k) k) ⊆ {fun _ => x k} := by
    refine isDistribution_of_bounded (N := 0) (K := 1) isCompact_singleton zero_le_one
      (fun s t hs ht => ?_) (fun a s hs => ?_) (fun s hs => if_neg hs) (fun s hs C hC h => ?_)
      fun s hs => ?_
    · rw [happ k _ (hs.add ht), happ k _ hs, happ k _ ht]
      rfl
    · rw [happ k _ (hs.const_smul a), happ k _ hs]
      rfl
    · rw [happ k _ hs, one_mul]
      refine (norm_le_pi_norm (s fun _ => x k) 0).trans ?_
      simpa using h 0 le_rfl _ rfl
    · congr 1
      funext z α
      obtain rfl : α = fun _ => 0 := Subsingleton.elim _ _
      simp [FieldBundle.projectKernel]
  exact {
    isDistribution := fun k => (hd k).1
    isSymmetric := fun k π s hs => by
      rw [happ k _ (hs.1.reindex π), happ k _ hs.1]
      simp [reindex, koszulSign, Function.comp_def, Pi.zero_def]
    isOfDegree := fun k s hs h0 => (happ k s hs.1).trans (h0 _ _ (by simp [FieldBundle.wordDegree]))
    hasCompactSupportIn := fun k => ⟨{x k}, Set.subset_univ _, isCompact_singleton,
      fun z hz i _ => congrFun ((hd k).2 hz) i⟩ }

end LineTheory

end

end BVTheory.ClassicalTests
