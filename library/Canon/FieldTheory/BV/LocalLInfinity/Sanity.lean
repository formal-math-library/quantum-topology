/-
Tests for local L∞ algebras with invariant pairing.
-/
import Canon.FieldTheory.BV.LocalLInfinity
import Canon.FieldTheory.BV.Functional.Sanity
import Canon.FieldTheory.BV.Models.FreeFieldLine
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FieldTheory.BV.Point
import Canon.Lemmas.FurtherNotions.BV.PolyDifferentialForm
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Equivalence
import Canon.Models.FurtherTheory.BV.LineChernSimons
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField

/-!
# Sanity checks for classical theories as local L∞ algebras

The scalar theory with a potential, on Euclidean space of any dimension: a field of degree zero,
its antifield, and one bracket for each Taylor coefficient of the derivative of the potential.
A pairing may fail to be invariant, the square of a coderivation counts each shuffle once, and in
a theory the linear bracket is a derivation of the binary one, which satisfies the Jacobi identity
when there is no ternary one.  Theories in this form are the same as those in terms of a
differential and an interaction, with the same observables.  A scalar theory is one
exactly when it is expanded about a solution.  Chern–Simons theory of `𝔰𝔲(2)` on the line times a
sphere, reduced to the line, has a first order differential and a bracket whose composite with
itself is not zero: the Leibniz rule and the Jacobi identity hold with the Koszul signs.

The Lie bracket of vector fields and the pairing of two gradients are polydifferential operators,
translations and evaluations at a fixed point are not.  Polydifferential operators are linear,
local and a differential operator in each argument; on `ℝⁿ` they are the linear functions of
finitely many derivatives with smooth coefficients.
-/

namespace BVTheory.LInfinityTests

open scoped Manifold ContDiff Matrix
open MeasureTheory Finset FunctionalTests

noncomputable section

/-- A field of degree zero and one of degree one. -/
abbrev scalarBundle (n : ℕ) : FieldBundle n (Space n) := trivialBundle n ![0, 1]

/-- Lebesgue measure is a smooth positive density. -/
theorem isSmoothPositiveDensity_space (n : ℕ) :
    IsSmoothPositiveDensity n (volume : Measure (Space n)) := by
  intro x
  refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
  simp [chartAt_self_eq]

/-- The scalar field, its antifield and the standard pairing. -/
abbrev scalarPairing (n : ℕ) : PairedBundle n (Space n) where
  bundle := scalarBundle n
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_space n
  pairing _ := !![0, -1; 1, 0]
  coevaluation _ := !![0, 1; 1, 0]
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp [scalarBundle]
  coevaluation_eq _ := by simp [scalarBundle]
  pairing_eq_zero _ a b h := by
    fin_cases a <;> fin_cases b <;> simp [scalarBundle] at h ⊢
  pairing_swap _ a b := by
    fin_cases a <;> fin_cases b <;> simp [scalarBundle]
  coevaluation_pairing _ a c := by
    fin_cases a <;> fin_cases c <;> simp [scalarBundle, Fin.sum_univ_two]

/-- The brackets of a potential: `k` scalar fields go to `c k` times their product, in degree one.
-/
def potentialBracket (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : MultiOp (scalarBundle n) k :=
  fun s x a => if a = (1 : Fin 2) then c k * s (fun _ => x) (fun _ => (0 : Fin 2)) else 0

theorem isPolyDifferentialOperator_potentialBracket (n : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    IsPolyDifferentialOperator (potentialBracket n c k) := by
  refine HasFiniteOrder.isPolyDifferentialOperator
    ⟨fun s y a => if a = (1 : Fin 2) then c k * s y (fun _ => (0 : Fin 2)) else 0,
      ⟨0, ?_, ?_, ?_, ?_⟩, fun s _ x => rfl⟩
  · intro u hu
    refine contMDiff_pi_space.2 fun a => ?_
    by_cases ha : a = (1 : Fin 2)
    · simp only [if_pos ha]
      exact contMDiff_const.mul (contMDiff_pi_space.1 hu _)
    · simp only [if_neg ha]
      exact contMDiff_const
  · intro u v _ _
    funext y a
    by_cases ha : a = (1 : Fin 2) <;> simp [ha, mul_add]
  · intro r u _
    funext y a
    by_cases ha : a = (1 : Fin 2) <;> simp [ha, mul_left_comm]
  · intro fs hlen _ u _
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen
    funext y a
    by_cases ha : a = (1 : Fin 2) <;> simp [iteratedCommutator, commutator, ha, mul_left_comm]

/-- Zero order, and an isomorphism of the two degrees: elliptic. -/
theorem isEllipticComplex_mass (n : ℕ) {c : ℕ → ℝ} (h1 : c 1 ≠ 0) :
    IsEllipticComplex (potentialBracket n c 1).toFieldOp := by
  have hd : ∀ L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsDiffOpOfOrder (𝓡 n) 0 (fun (u : Space n → Fin 2 → ℝ) x => L (u x)) := fun L =>
    { contMDiff_apply := fun u hu => L.contMDiff.comp hu
      map_add := fun u v _ _ => funext fun x => map_add L (u x) (v x)
      map_smul := fun r u _ => funext fun x => map_smul L r (u x)
      iteratedCommutator_eq_zero := fun fs hlen _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen
        funext x
        simp [iteratedCommutator, commutator] }
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun a =>
      if a = (1 : Fin 2) then c 1 • ContinuousLinearMap.proj (0 : Fin 2) else 0
  let P : ℤ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun p =>
    ContinuousLinearMap.pi fun a =>
      if (![0, 1] : Fin 2 → ℤ) a = p then ContinuousLinearMap.proj a else 0
  have eL : (potentialBracket n c 1).toFieldOp = fun u x => L (u x) := by
    funext u x a
    fin_cases a <;> simp [L, MultiOp.toFieldOp, potentialBracket]
  have eP : ∀ p, FieldOp.onDegree (potentialBracket n c 1).toFieldOp p =
      fun u x => (L.comp (P p)) (u x) := by
    intro p
    funext u x a
    fin_cases a <;> by_cases hp : (0 : ℤ) = p <;>
      simp [L, P, hp, FieldOp.onDegree, MultiOp.toFieldOp, potentialBracket, scalarBundle]
  refine ⟨⟨⟨0, eL ▸ hd L⟩, fun u _ => ?_, fun u _ => ?_, fun u _ a x hu => ?_⟩, fun u _ => ?_,
    fun _ => 0, fun p => eP p ▸ hd _, fun x f _ _ p v _ hv h0 => ?_⟩
  · rw [show (scalarBundle n).projectField u = u from funext fun x => Matrix.one_mulVec _]
  · funext x
    exact Matrix.one_mulVec _
  · fin_cases a
    · simp [MultiOp.toFieldOp, potentialBracket]
    · have := hu x (0 : Fin 2) (by simp [scalarBundle])
      simp [MultiOp.toFieldOp, potentialBracket, this]
  · funext x a
    fin_cases a <;> simp [MultiOp.toFieldOp, potentialBracket]
  · simp only [FieldOp.symbol, List.replicate_zero, iteratedCommutator, List.foldr_nil, eP] at h0 ⊢
    refine ⟨![v 1 / c 1, 0], funext fun a => ?_⟩
    by_cases hp : p = 1
    · subst hp
      have h0' : v 0 = 0 := hv (0 : Fin 2) (by simp)
      fin_cases a
      · simp [L, P, h0']
      · simp [L, P]
        field_simp
    · have h1' : v 1 = 0 := hv (1 : Fin 2) (fun h => hp h.symm)
      have h0' : v 0 = 0 := by
        by_cases hp0 : p = 0
        · have := congrFun h0 (1 : Fin 2)
          simpa [L, P, hp0, h1] using this
        · exact hv (0 : Fin 2) (fun h => hp0 h.symm)
      have hw : (![v 1 / c 1, 0] : Fin 2 → ℝ) = 0 := by simp [h1']
      rw [hw, map_zero]
      fin_cases a <;> simp [h0', h1']

/-- The pairing of a bracket of the potential with a further field is `c k` times the integral of
the product of all the fields. -/
theorem pairingFunctional_potentialBracket (n : ℕ) (c : ℕ → ℝ) (k : ℕ)
    (s : Kernel (scalarBundle n) (k + 1)) :
    pairingFunctional volume (fun _ => !![0, -1; 1, 0]) (potentialBracket n c k) s =
      ∫ x, c k * s (fun _ => x) (fun _ => (0 : Fin 2)) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e1 : ∀ (y : Space n), (Fin.append (fun _ : Fin k => y) fun _ : Fin 1 => y) =
      fun _ => y := fun y => funext fun i => Fin.addCases (by simp) (by simp) i
  have e0 : (Fin.append (fun _ : Fin k => (0 : Fin 2)) fun _ : Fin 1 => (0 : Fin 2)) =
      fun _ => 0 := funext fun i => Fin.addCases (by simp) (by simp) i
  have e2 : ∀ a b : Fin 2, (Fin.append ![a] ![b] : Fin (1 + 1) → Fin 2) ∘ Fin.natAdd 1 =
      fun _ => b := fun a b => funext fun i => by
    rw [Subsingleton.elim i 0, Function.comp_apply, Fin.append_right]
    rfl
  have e3 : ∀ a b : Fin 2, (Fin.append ![a] ![b] : Fin (1 + 1) → Fin 2) (Fin.castAdd 1 0) = a :=
    fun a b => by rw [Fin.append_left]; rfl
  simp only [applyFirst, potentialBracket, e2, e3, Fin.sum_univ_two, Function.comp_def]
  simp [e0, e1]

/-- The scalar theory with a potential. -/
def potentialTheory (n : ℕ) (c : ℕ → ℝ) (h0 : c 0 = 0) (h1 : c 1 ≠ 0) :
    LInfinityTheory n (Space n) where
  toPairedBundle := scalarPairing n
  bracket := potentialBracket n c
  bracket_zero := by
    funext s x a
    simp [potentialBracket, h0]
  isPolyDifferentialOperator := isPolyDifferentialOperator_potentialBracket n c
  bracket_projectKernel k s _ := by rw [projectKernel_trivialBundle]
  projectField_bracket k s _ := by
    funext x a
    simp [FieldBundle.projectField, scalarBundle]
  bracket_eq_zero k s _ x a h := by
    by_cases ha : a = (1 : Fin 2)
    · subst ha
      have : s (fun _ => x) (fun _ => (0 : Fin 2)) = 0 :=
        h _ _ (by simp [FieldBundle.wordDegree])
      simp [potentialBracket, this]
    · simp [potentialBracket, ha]
  bracket_reindex k π s _ := by
    funext x a
    simp [potentialBracket, reindex, koszulSign, scalarBundle, Function.comp_def]
  coderivationSquare_eq_zero m s _ := by
    funext x a
    simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
    simp [potentialBracket, applyFirst]
  isEllipticComplex := isEllipticComplex_mass n h1
  isSymmetric_pairing k π s _ := by
    rw [pairingFunctional_potentialBracket, pairingFunctional_potentialBracket]
    simp [reindex, koszulSign, scalarBundle, Function.comp_def]

/-- The brackets of the cubic potential `φ² / 2 + φ³ / 6`. -/
theorem potentialBracket_cubic (s : Kernel (scalarBundle 1) 2) (x : Space 1) :
    potentialBracket 1 (fun k => if k = 1 ∨ k = 2 then 1 else 0) 2 s x =
      ![0, s (fun _ => x) (fun _ => (0 : Fin 2))] := by
  funext a
  fin_cases a <;> simp [potentialBracket]

/-- There is a theory with an interaction and an elliptic linear part. -/
theorem exists_interactingTheory :
    ∃ T : LInfinityTheory 1 (Space 1), T.bracket 2 ≠ 0 ∧ T.bracket 1 ≠ 0 := by
  refine ⟨potentialTheory 1 (fun k => if k = 1 ∨ k = 2 then 1 else 0) (by simp) (by simp),
    fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun (congrFun h fun _ _ => 1) 0) (1 : Fin 2)
    simp [potentialTheory, potentialBracket] at this
    exact one_ne_zero (α := ℝ) (this.trans rfl)
  · have := congrFun (congrFun (congrFun h fun _ _ => 1) 0) (1 : Fin 2)
    simp [potentialTheory, potentialBracket] at this
    exact one_ne_zero (α := ℝ) (this.trans rfl)

/-- The scalar field and its antifield with linear bracket zero, as for a cubic potential without
kinetic or mass term, are no theory: the complex of symbols is not exact. -/
theorem not_exists_theory_without_linearBracket :
    ¬∃ T : LInfinityTheory 1 (Space 1),
      T.toPairedBundle = scalarPairing 1 ∧ ∀ s x, T.bracket 1 s x = 0 := by
  rintro ⟨T, hP, h0⟩
  obtain ⟨r, -, hr⟩ := T.isEllipticComplex.exists_orders
  have hz : ∀ p m (f : Space 1 → ℝ) x v,
      ((T.bracket 1).toFieldOp.onDegree p).symbol m f x v = 0 := by
    intro p m f x v
    have hA : (T.bracket 1).toFieldOp.onDegree p = 0 := funext fun u => funext fun y => h0 _ y
    have : ∀ l : List (Space 1 → ℝ), iteratedCommutator l
        (0 : (Space 1 → Fin T.bundle.size → ℝ) → Space 1 → Fin T.bundle.size → ℝ) = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons g l ih =>
        funext u y
        simp only [iteratedCommutator, List.foldr_cons] at ih ⊢
        rw [ih]
        simp [commutator]
    rw [FieldOp.symbol, hA, this]
    rfl
  obtain ⟨P, B⟩ := T
  dsimp only at hP
  subst hP
  have hv : ∀ a, (scalarBundle 1).degree a ≠ 0 → (![1, 0] : Fin 2 → ℝ) a = 0 := fun a ha => by
    fin_cases a
    · exact absurd rfl ha
    · rfl
  let L : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  obtain ⟨w, hw⟩ := hr 0 L L.contMDiff (fun h => by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
      have h1 := congrArg (fun l => l (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) h
      change EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 0 at h1
      simp at h1)
    0 ![1, 0] (Matrix.one_mulVec _) hv (hz _ _ _ _ _)
  rw [hz] at hw
  simpa using congrFun hw (0 : Fin 2)

/-- The translation by the unit vector of the line. -/
def translationOp : MultiOp (trivialBundle 1 ![(0 : ℤ)]) 1 :=
  fun s x => fun a => s (fun _ => x + EuclideanSpace.single 0 1) (fun _ => a)

/-- A translation is no polydifferential operator. -/
theorem not_isPolyDifferentialOperator_translationOp :
    ¬IsPolyDifferentialOperator translationOp := by
  intro h
  let p : Space 1 := EuclideanSpace.single 0 1
  let φ : ContDiffBump (0 : Space 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hs : IsSmoothKernel (fun y _ => φ (y 0) : Kernel (trivialBundle 1 ![(0 : ℤ)]) 1) :=
    (isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ => φ.contDiff.comp (contDiff_apply ℝ _ 0))
  have h0 := FurtherNotions.PolyDifferential.apply_congr_nhds h hs isSmoothKernel_zero (x := -p) ?_
  · have := congrFun h0 (0 : Fin 1)
    simp [translationOp, p, φ.one_of_mem_closedBall
      (Metric.mem_closedBall_self φ.rIn_pos.le)] at this
  · have hp : ∀ᶠ y in nhds (fun _ : Fin 1 => -p), 1 / 2 < dist (y 0) 0 :=
      ((continuous_apply (0 : Fin 1)).dist continuous_const).continuousAt.eventually_const_lt
        (by simp [p]; norm_num)
    exact hp.mono fun y hy => funext fun α => φ.zero_of_le_dist hy.le

/-- The bracket of the potential with `k` fields at the value `1` is the coefficient. -/
theorem potentialBracket_values (c : ℕ → ℝ) (k : ℕ) :
    potentialBracket 0 c k (fun _ _ => 1) 0 = ![0, c k] := by
  funext a
  fin_cases a <;> simp [potentialBracket]

/-- A twist of the scalar brackets: two scalars, the mass term mixing them in one direction. -/
def skewMass : MultiOp (trivialBundle 0 ![(0 : ℤ), 0, 1, 1]) 1 :=
  fun s x a => if a = (3 : Fin 4) then s (fun _ => x) (fun _ => (0 : Fin 4)) else 0

/-- Mixing in one direction is not invariant. -/
theorem not_isSymmetric_skewMass :
    ¬IsSymmetric (pairingFunctional (Measure.dirac (0 : Space 0))
      (fun _ => !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]) skewMass) := by
  intro h
  have key : ∀ s : Kernel (trivialBundle 0 ![(0 : ℤ), 0, 1, 1]) 2,
      pairingFunctional (Measure.dirac (0 : Space 0))
        (fun _ => !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]) skewMass s =
          s (fun _ => 0) (Fin.append ![(0 : Fin 4)] ![1]) := by
    intro s
    simp only [pairingFunctional, integral_dirac]
    simp [Fin.sum_univ_four, applyFirst, skewMass, Fin.append, Fin.addCases, Function.comp_def]
    exact congrArg₂ s (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  have hs : IsTestKernel (fun _ β => if β = Fin.append ![(0 : Fin 4)] ![1] then (1 : ℝ) else 0 :
      Kernel (trivialBundle 0 ![(0 : ℤ), 0, 1, 1]) 2) :=
    ⟨(isSmoothKernel_iff _).mpr contDiff_const,
      (Set.toFinite (Set.univ : Set (Fin 2 → Space 0))).isCompact.of_isClosed_subset
        (isClosed_tsupport _) (Set.subset_univ _)⟩
  have h1 := h (Equiv.swap 0 1) _ hs
  simp only [key] at h1
  simp [reindex, koszulSign, Fin.prod_univ_two, Function.comp_def, Equiv.swap_apply_def,
    Fin.append, Fin.addCases, funext_iff, Fin.forall_fin_two] at h1

/-- One even field doubled by the linear operator and squared by the binary one. -/
def doubleAndSquare : (k : ℕ) → MultiOp (trivialBundle 0 ![(0 : ℤ)]) k
  | 1 => fun s x a => 2 * s (fun _ => x) (fun _ => a)
  | 2 => fun s x a => s (fun _ => x) (fun _ => a)
  | _ => 0

/-- Each shuffle counts once: `2 (e e) + (2 e) e + e (2 e)`. -/
theorem coderivationSquare_values :
    coderivationSquare doubleAndSquare 1 (fun _ _ => 1) 0 0 = 4 ∧
      coderivationSquare doubleAndSquare 2 (fun _ _ => 1) 0 0 = 6 := by
  have h1 : (Finset.univ : Finset (antidiagonal 1)) =
      {⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩} := by decide
  have h2 : (Finset.univ : Finset (antidiagonal 2)) =
      {⟨(0, 2), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩} := by decide
  have hk : ∀ (k l : ℕ) (h : l = k) (π : Equiv.Perm (Fin k)) (y : Fin k → Space 0)
      (β : Fin k → Fin 1),
      reindex π (castKernel h (fun _ _ => 1 : Kernel (trivialBundle 0 ![(0 : ℤ)]) l)) y β = 1 := by
    intro k l h π y β
    subst h
    simp [reindex, koszulSign, castKernel]
  have hs : (shuffles 1 0).card = 1 ∧ (shuffles 1 1).card = 2 ∧ (shuffles 2 0).card = 1 := by
    decide
  constructor
  · simp only [coderivationSquare, h1]
    simp [applyFirst, doubleAndSquare]
    refine (Finset.sum_congr rfl fun π _ => by rw [hk]).trans ?_
    rw [Finset.sum_const, hs.1]
    norm_num
  · simp only [coderivationSquare, h2]
    simp [applyFirst, doubleAndSquare]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => by rw [hk])
      (Finset.sum_congr rfl fun π _ => by rw [hk])).trans ?_
    rw [Finset.sum_const, Finset.sum_const, hs.2.1, hs.2.2]
    norm_num

/-- There is no curvature: the bracket without arguments vanishes. -/
theorem bracket_noArguments (T : LInfinityTheory 0 (Space 0)) (s : Kernel T.bundle 0) (x : Space 0)
    (a : Fin T.bundle.size) : T.bracket 0 s x a = 0 := by
  rw [T.bracket_zero]
  rfl

/-- Two arguments of degree zero have their bracket in degree one. -/
theorem bracket_two_degree (T : LInfinityTheory 0 (Space 0)) (s : Kernel T.bundle 2)
    (hs : IsSmoothKernel s) (h : ∀ y α, T.bundle.wordDegree α ≠ 0 → s y α = 0) (x : Space 0)
    (a : Fin T.bundle.size) (ha : T.bundle.degree a ≠ 1) : T.bracket 2 s x a = 0 :=
  T.bracket_eq_zero 2 s hs x a fun y α e => h y α (by omega)

/-- A potential with a linear term, for which zero is no solution, gives no theory. -/
theorem not_exists_tadpoleTheory :
    ¬∃ T : LInfinityTheory 0 (Space 0), T.toPairedBundle = scalarPairing 0 ∧
      HEq T.bracket (potentialBracket 0 fun k => if k = 0 then 1 else 0) := by
  rintro ⟨T, hP, hB⟩
  obtain ⟨P, B, h0⟩ := T
  dsimp only at hP hB
  subst hP
  obtain rfl := eq_of_heq hB
  have := congrFun (congrFun (congrFun h0 fun _ _ => 1) 0) (1 : Fin 2)
  simp [potentialBracket] at this

section PolyDifferential

open scoped Topology
open FurtherNotions

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {B C : MultiOp E k}

/-- On smooth arrays a polydifferential operator is linear. -/
theorem polyDifferentialOperator_linear (hB : IsPolyDifferentialOperator B) {s t : Kernel E k}
    (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) (c : ℝ) :
    B (s + t) = B s + B t ∧ B (c • s) = c • B s :=
  ⟨hB.map_add hs ht, hB.map_smul c hs⟩

/-- It is local: the value at a point depends only on the array near the point repeated. -/
theorem polyDifferentialOperator_local [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hB : IsPolyDifferentialOperator B) {s t : Kernel E k} (hs : IsSmoothKernel s)
    (ht : IsSmoothKernel t) {x : M} (he : s =ᶠ[𝓝 fun _ => x] t) : B s x = B t x :=
  PolyDifferential.apply_congr_nhds hB hs ht he

/-- In each argument, the others being fixed fields, it is a differential operator if its order is
finite. -/
theorem polyDifferentialOperator_argument (hB : HasFiniteOrder B)
    {e : Fin k → M → Fin E.size → ℝ}
    (he : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) (i : Fin k) :
    ∃ r, IsDiffOpOfOrder (𝓡 n) r fun (u : M → Fin E.size → ℝ) x =>
      B (fun y α => ∏ j, Function.update e i u j (y j) (α j)) x :=
  PolyDifferential.exists_isDiffOpOfOrder_argument hB he i

/-- Sums of polydifferential operators and operators with permuted arguments are
polydifferential. -/
theorem polyDifferentialOperator_closure (hB : IsPolyDifferentialOperator B)
    (hC : IsPolyDifferentialOperator C) (π : Equiv.Perm (Fin k)) :
    (IsPolyDifferentialOperator fun s => B s + C s) ∧
      IsPolyDifferentialOperator fun s => B (reindex π s) :=
  ⟨PolyDifferential.add hB hC, PolyDifferential.comp_reindex hB π⟩

/-- On `ℝⁿ` an operator with at least one argument has finite order exactly when its value at
`x` is a linear function of the derivatives up to some order of the array at `x` repeated, with
coefficients smooth in `x`. -/
theorem hasFiniteOrder_iff {E : FieldBundle n (Space n)} {B : MultiOp E (k + 1)} :
    HasFiniteOrder B ↔ ∃ (r : ℕ) (a : ∀ m, Space n →
        ((Fin (k + 1) → Space n) [×m]→L[ℝ] ((Fin (k + 1) → Fin E.size) → ℝ)) →L[ℝ]
          Fin E.size → ℝ), (∀ m, ContDiff ℝ ∞ (a m)) ∧ ∀ s, ContDiff ℝ ∞ s → ∀ x,
      B s x = ∑ m ∈ range (r + 1), a m x (iteratedFDeriv ℝ m s fun _ => x) :=
  PolyDifferential.hasFiniteOrder_iff_exists_form

/-- The components of vector fields on `ℝⁿ`, in degree `-1`: the local Lie algebra of vector
fields, shifted by one. -/
abbrev vectorFields (n : ℕ) : FieldBundle n (Space n) := trivialBundle n fun _ : Fin n => (-1 : ℤ)

/-- The Lie bracket of vector fields on arrays of components: `∑ X_b ∂_b Y_a - Y_b ∂_b X_a`. -/
def vectorFieldBracket (n : ℕ) : MultiOp (vectorFields n) 2 := fun s x a =>
  ∑ b : Fin n, (PolyDifferential.slotDeriv 1 (EuclideanSpace.single b 1) s (fun _ => x) ![b, a] -
    PolyDifferential.slotDeriv 0 (EuclideanSpace.single b 1) s (fun _ => x) ![a, b])

/-- The Lie bracket, with a derivative in each of its two arguments, is polydifferential. -/
theorem isPolyDifferentialOperator_vectorFieldBracket (n : ℕ) :
    IsPolyDifferentialOperator (vectorFieldBracket n) := by
  have hd := PolyDifferential.isDiffOpOfOrder_slotDeriv (E := vectorFields n) (k := 2)
  have h := PolyDifferential.sum univ fun (b : Fin n) _ => PolyDifferential.add
    (PolyDifferential.isPolyDifferentialOperator_of_linear (hd 1 (EuclideanSpace.single b 1))
      (LinearMap.funLeft ℝ ℝ fun a : Fin n => ![b, a]))
    (PolyDifferential.isPolyDifferentialOperator_of_linear (hd 0 (EuclideanSpace.single b 1))
      (-LinearMap.funLeft ℝ ℝ fun a : Fin n => ![a, b]))
  convert h using 1
  funext s x a
  simp [vectorFieldBracket, LinearMap.funLeft_apply, sub_eq_add_neg]

/-- On a pair of vector fields the operator is the Lie bracket. -/
theorem vectorFieldBracket_apply {n : ℕ} {X Y : Space n → Space n} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : Space n) (a : Fin n) :
    vectorFieldBracket n (fun y α => X (y 0) (α 0) * Y (y 1) (α 1)) x a =
      VectorField.lieBracket ℝ X Y x a := by
  let e : Fin 2 → Space n → Fin n → ℝ := ![fun y => (X y).ofLp, fun y => (Y y).ofLp]
  have hZ : ∀ {Z : Space n → Space n}, ContDiff ℝ ∞ Z → ContDiff ℝ ∞ fun y => (Z y).ofLp :=
    fun hZ => contDiff_pi.2 (contDiff_euclidean.1 hZ)
  have he : ∀ j, ContDiff ℝ ∞ (e j) := Fin.forall_fin_two.2 ⟨hZ hX, hZ hY⟩
  have hs : (fun y α => X (y 0) (α 0) * Y (y 1) (α 1) : Kernel (vectorFields n) 2) =
      fun y α => ∏ j, e j (y j) (α j) := by
    funext y α
    simp [e, Fin.prod_univ_two]
  have hd : ∀ {Z : Space n → Space n}, ContDiff ℝ ∞ Z → ∀ v,
      fderiv ℝ (fun y => (Z y).ofLp) x v = (fderiv ℝ Z x v).ofLp := fun {Z} hZ v => by
    have h := ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt.comp x
      (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (· v) h
  have hsum : ∀ {Z : Space n → Space n} (v : Space n), fderiv ℝ Z x v a =
      ∑ b, v b * fderiv ℝ Z x (EuclideanSpace.single b 1) a := fun {Z} v => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp
  rw [vectorFieldBracket, hs]
  simp only [PolyDifferential.slotDeriv_prod (E := vectorFields n) he]
  simp [e, hd hX, hd hY, Fin.prod_univ_two, VectorField.lieBracket, hsum (X x), hsum (Y x),
    mul_comm]

/-- The pairing of two gradients, with both arguments differentiated in the same term. -/
def gradientPairing (n : ℕ) : MultiOp (trivialBundle n ![(0 : ℤ)]) 2 := fun s x a =>
  ∑ b : Fin n, PolyDifferential.slotDeriv 0 (EuclideanSpace.single b 1)
    (PolyDifferential.slotDeriv 1 (EuclideanSpace.single b 1) s) (fun _ => x) fun _ => a

/-- The pairing of gradients is polydifferential, and on functions it is `∑ ∂_b u ∂_b v`. -/
theorem isPolyDifferentialOperator_gradientPairing (n : ℕ) :
    IsPolyDifferentialOperator (gradientPairing n) ∧
      ∀ u v : Space n → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ∀ x a,
        gradientPairing n (fun y _ => u (y 0) * v (y 1)) x a =
          ∑ b, fderiv ℝ u x (EuclideanSpace.single b 1) *
            fderiv ℝ v x (EuclideanSpace.single b 1) := by
  refine ⟨?_, fun u v hu hv x a => ?_⟩
  · have hd := PolyDifferential.isDiffOpOfOrder_slotDeriv (E := trivialBundle n ![(0 : ℤ)]) (k := 2)
    have h := PolyDifferential.sum univ fun (b : Fin n) _ =>
      PolyDifferential.isPolyDifferentialOperator_of_linear
        ((hd 0 (EuclideanSpace.single b 1)).comp (hd 1 (EuclideanSpace.single b 1)))
        (LinearMap.funLeft ℝ ℝ fun (a : Fin 1) (_ : Fin 2) => a)
    convert h using 1
    funext s x a
    simp [gradientPairing, LinearMap.funLeft_apply]
  · let e : Fin 2 → Space n → Fin 1 → ℝ := ![fun y _ => u y, fun y _ => v y]
    have hZ : ∀ {w : Space n → ℝ}, ContDiff ℝ ∞ w → ContDiff ℝ ∞ fun y (_ : Fin 1) => w y :=
      fun hw => contDiff_pi.2 fun _ => hw
    have he : ∀ j, ContDiff ℝ ∞ (e j) := Fin.forall_fin_two.2 ⟨hZ hu, hZ hv⟩
    have hs : (fun y _ => u (y 0) * v (y 1) : Kernel (trivialBundle n ![(0 : ℤ)]) 2) =
        fun y α => ∏ j, e j (y j) (α j) := by
      funext y α
      simp [e, Fin.prod_univ_two]
    have hd : ∀ {w : Space n → ℝ}, ContDiff ℝ ∞ w → ∀ y z,
        fderiv ℝ (fun y (_ : Fin 1) => w y) y z = fun _ => fderiv ℝ w y z := fun {w} hw y z => by
      rw [fderiv_pi fun _ => hw.differentiable (by simp) y]
      rfl
    rw [gradientPairing, hs]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [PolyDifferential.slotDeriv_prod (E := trivialBundle n ![(0 : ℤ)]) he]
    have he' : ∀ j, ContDiff ℝ ∞ (Function.update e 1
        (fun y => fderiv ℝ (e 1) y (EuclideanSpace.single b 1)) j) := Fin.forall_fin_two.2
      ⟨he 0, (hZ hv).fderiv_right (m := ∞) (by simp) |>.clm_apply contDiff_const⟩
    rw [PolyDifferential.slotDeriv_prod (E := trivialBundle n ![(0 : ℤ)]) he']
    simp [e, Fin.prod_univ_two, hd hu, hd hv]

/-- The product with the value of the second field at the origin is no polydifferential operator:
it is not local. -/
theorem not_isPolyDifferentialOperator_evalOrigin :
    ¬IsPolyDifferentialOperator fun (s : Kernel (trivialBundle 1 ![(0 : ℤ)]) 2) x a =>
      s ![x, 0] fun _ => a := by
  intro h
  let p : Space 1 := EuclideanSpace.single 0 1
  let φ : ContDiffBump (0 : Space 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hs : IsSmoothKernel (fun y _ => φ (y 1) : Kernel (trivialBundle 1 ![(0 : ℤ)]) 2) :=
    (isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ => φ.contDiff.comp (contDiff_apply ℝ _ 1))
  have h0 := PolyDifferential.apply_congr_nhds h hs isSmoothKernel_zero (x := p) ?_
  · have := congrFun h0 (0 : Fin 1)
    simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)] at this
  · have hp : ∀ᶠ y in 𝓝 (fun _ : Fin 2 => p), 1 / 2 < dist (y 1) 0 :=
      ((continuous_apply (1 : Fin 2)).dist continuous_const).continuousAt.eventually_const_lt
        (by simp [p]; norm_num)
    exact hp.mono fun y hy => funext fun α => φ.zero_of_le_dist hy.le

end PolyDifferential

section Free

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : LInfinityTheory n M)

/-- A map to the fields as an array on `M¹`. -/
theorem isSmoothKernel_lift {w : M → Fin T.bundle.size → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w) :
    IsSmoothKernel (E := T.bundle) (k := 1) fun x α => w (x 0) (α 0) :=
  contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hw (α 0)).comp (contMDiff_pow_apply 0)

/-- The linear bracket commutes with scalars. -/
theorem toFieldOp_bracket_smul (c : ℝ) {w : M → Fin T.bundle.size → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w) :
    (T.bracket 1).toFieldOp (c • w) = c • (T.bracket 1).toFieldOp w := by
  funext x
  exact congrFun ((T.isPolyDifferentialOperator 1).map_smul c (isSmoothKernel_lift T hw)) x

/-- The linear bracket on a map twisted by the parity of `p` times the degree. -/
theorem toFieldOp_bracket_twist (p : ℤ) {v : M → Fin T.bundle.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v) (x : M) (a : Fin T.bundle.size) :
    (T.bracket 1).toFieldOp (fun y c => (-1 : ℝ) ^ (p * T.bundle.degree c) * v y c) x a =
      (-1 : ℝ) ^ (p * (T.bundle.degree a - 1)) * (T.bracket 1).toFieldOp v x a := by
  have hQ := T.isEllipticComplex.isFieldOperator
  let v' : M → Fin T.bundle.size → ℝ := fun y c => (-1 : ℝ) ^ (p * T.bundle.degree c) * v y c
  let e : ℝ := (-1 : ℝ) ^ (p * (T.bundle.degree a - 1))
  have hv' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v' :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hv c)
  have hev : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (e • v) :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hv c)
  have hdiff : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (v' - e • v) := hv'.sub hev
  have h0 := hQ.apply_eq_zero (v' - e • v) hdiff a x fun y c hc => by
    have : T.bundle.degree c = T.bundle.degree a - 1 := by omega
    simp [v', e, this]
  obtain ⟨r', hr'⟩ := hQ.isDiffOp
  have hadd := hr'.map_add (v' - e • v) (e • v) hdiff hev
  rw [sub_add_cancel] at hadd
  show (T.bracket 1).toFieldOp v' x a = _
  rw [hadd, Pi.add_apply, Pi.add_apply, h0, zero_add, toFieldOp_bracket_smul T e hv]
  rfl

/-- The array of a product of two maps to the fields. -/
def productKernel (u v : M → Fin T.bundle.size → ℝ) : Kernel T.bundle (1 + 1) :=
  fun x α => u (x 0) (α 0) * v (x 1) (α 1)

/-- Without higher brackets the linear bracket is skew for the pairing: one form of the classical
theory gives the other. -/
theorem exists_classicalTheory_free [T2Space M] [IsManifold (𝓡 n) ∞ M] :
    ∃ T' : ClassicalTheory n M, T'.toPairedBundle = T.toPairedBundle ∧
      HEq T'.differential (T.bracket 1).toFieldOp ∧ T'.interaction = 0 :=
  ⟨FurtherNotions.ClassicalObservables.freeTheory T, rfl, HEq.rfl, rfl⟩

/-- Every theory given by brackets of finite order is one given by an action, on the same fields
with the same pairing: the Chevalley–Eilenberg differential of the brackets is the differential `Q
+ {I, -}` of its observables. -/
theorem exists_classicalTheory [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    [T.HasFiniteOrder] :
    ∃ (C : ClassicalTheory n M) (h : C.toPairedBundle = T.toPairedBundle),
      ∀ (U : Set M) (p : ℤ) (O : Jet C.bundle), IsClassicalObservable U p O →
        C.IsObservableDifferential O (h ▸ T.ceDifferential (h ▸ O)) :=
  FurtherNotions.ClassicalObservables.exists_classicalTheory T

/-- Conversely every theory given by an action is one given by brackets. -/
theorem exists_lInfinityTheory [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    [SigmaCompactSpace M] (C : ClassicalTheory n M) :
    ∃ (L : LInfinityTheory n M) (h : L.toPairedBundle = C.toPairedBundle),
      ∀ (U : Set M) (p : ℤ) (O : Jet C.bundle), IsClassicalObservable U p O →
        C.IsObservableDifferential O (h ▸ L.ceDifferential (h ▸ O)) :=
  FurtherNotions.ClassicalObservables.exists_lInfinityTheory C

/-- A product of two smooth maps to the fields is a smooth array. -/
theorem isSmoothKernel_productKernel {u v : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v) :
    IsSmoothKernel (productKernel T u v) :=
  contMDiff_pi_space.2 fun α => ((contMDiff_pi_space.1 hu (α 0)).comp (contMDiff_pow_apply 0)).mul
    ((contMDiff_pi_space.1 hv (α 1)).comp (contMDiff_pow_apply 1))

/-- The brackets commute with scalars on smooth arrays. -/
theorem bracket_smul (k : ℕ) (c : ℝ) {s : Kernel T.bundle k} (hs : IsSmoothKernel s) :
    T.bracket k (c • s) = c • T.bracket k s :=
  (T.isPolyDifferentialOperator k).map_smul c hs

/-- The linear bracket `Q` is a derivation of the binary one:
`Q [u, v] + [Q u, v] + (-1)^|u| [u, Q v] = 0`. -/
theorem toFieldOp_bracket_derivation {p : ℤ} {u v : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v)
    (hp : ∀ x a, T.bundle.degree a ≠ p → u x a = 0) (x : M) (a : Fin T.bundle.size) :
    (T.bracket 1).toFieldOp (T.bracket 2 (productKernel T u v)) x a +
      T.bracket 2 (productKernel T ((T.bracket 1).toFieldOp u) v) x a +
      (-1 : ℝ) ^ p * T.bracket 2 (productKernel T u ((T.bracket 1).toFieldOp v)) x a = 0 := by
  set Q := (T.bracket 1).toFieldOp with hQ
  obtain ⟨r, hr⟩ := T.isEllipticComplex.isFieldOperator.isDiffOp
  have hQu := hr.contMDiff_apply u hu
  have hQv := hr.contMDiff_apply v hv
  have hswap : ∀ β : Fin (1 + 1) → Fin T.bundle.size,
      koszulSign (E := T.bundle) (Equiv.swap 0 1) β =
        (-1 : ℝ) ^ (T.bundle.degree (β 1) * T.bundle.degree (β 0)) := fun β => by
    simp [koszulSign, Fin.prod_univ_two]
  have e1 : ∀ π : Equiv.Perm (Fin 2), π = 1 →
      applyFirst (T.bracket 1) (l := 1) (reindex π (productKernel T u v)) =
        productKernel T (Q u) v := by
    rintro π rfl
    funext y γ
    rw [BVTheory.reindex_one]
    have e : applyFirst (T.bracket 1) (l := 1) (productKernel T u v) y γ =
        Q ((v (y 1) (γ 1)) • u) (y 0) (γ 0) := by
      show T.bracket 1 _ (y 0) (γ 0) = T.bracket 1 _ (y 0) (γ 0)
      refine congrFun (congrFun (congrArg (T.bracket 1) ?_) _) _
      funext z α
      exact mul_comm (u (z 0) (α 0)) (v (y 1) (γ 1))
    rw [e, hQ, toFieldOp_bracket_smul T _ hu]
    exact mul_comm (v (y 1) (γ 1)) _
  have e2 : applyFirst (T.bracket 1) (l := 1) (reindex (Equiv.swap 0 1) (productKernel T u v)) =
      (-1 : ℝ) ^ p • reindex (Equiv.swap 0 1) (productKernel T u (Q v)) := by
    funext y γ
    let v' : M → Fin T.bundle.size → ℝ :=
      fun z c => (-1 : ℝ) ^ (T.bundle.degree (γ 1) * T.bundle.degree c) * v z c
    have hv' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v' :=
      contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hv c)
    have e : applyFirst (T.bracket 1) (l := 1)
        (reindex (Equiv.swap 0 1) (productKernel T u v)) y γ =
        Q ((u (y 1) (γ 1)) • v') (y 0) (γ 0) := by
      show T.bracket 1 _ (y 0) (γ 0) = T.bracket 1 _ (y 0) (γ 0)
      refine congrFun (congrFun (congrArg (T.bracket 1) ?_) _) _
      funext z α
      show koszulSign (E := T.bundle) (Equiv.swap 0 1) _ *
          (u (y 1) (γ 1) * v (z 0) (α 0)) =
        u (y 1) (γ 1) * ((-1 : ℝ) ^ (T.bundle.degree (γ 1) * T.bundle.degree (α 0)) *
          v (z 0) (α 0))
      rw [hswap]
      show (-1 : ℝ) ^ (T.bundle.degree (γ 1) * T.bundle.degree (α 0)) * _ = _
      ring
    rw [e, hQ, toFieldOp_bracket_smul T _ hv', Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      toFieldOp_bracket_twist T _ hv]
    show _ = (-1 : ℝ) ^ p * (koszulSign (E := T.bundle) (Equiv.swap 0 1) γ *
      (u (y 1) (γ 1) * _))
    rw [hswap]
    by_cases hc : T.bundle.degree (γ 1) = p
    · rw [hc, mul_sub, mul_one, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), div_eq_mul_inv,
        ← inv_zpow, inv_neg, inv_one]
      show _ = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ (p * T.bundle.degree (γ 0)) *
        (u (y 1) (γ 1) * Q v (y 0) (γ 0)))
      ring
    · rw [hp _ _ hc]
      ring
  have hs := isSmoothKernel_productKernel T hu hv
  have h := congrFun (congrFun (T.coderivationSquare_eq_zero 2 _ hs) x) a
  have hu2 : (Finset.univ : Finset (antidiagonal 2)) =
      {⟨(0, 2), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩} := by decide
  have hsh : shuffles 1 1 = {1, Equiv.swap 0 1} ∧ shuffles 2 0 = {1} := by decide
  have hzero : ∀ k, T.bracket k (0 : Kernel T.bundle k) = 0 := fun k => by
    have := bracket_smul T k 0 (s := (0 : Kernel T.bundle k)) contMDiff_const
    rwa [zero_smul, zero_smul] at this
  rw [coderivationSquare, hu2] at h
  simp only [Finset.sum_insert (show (⟨(0, 2), by decide⟩ : antidiagonal 2) ∉
      ({⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩} : Finset _) by decide),
    Finset.sum_insert (show (⟨(1, 1), by decide⟩ : antidiagonal 2) ∉
      ({⟨(2, 0), by decide⟩} : Finset _) by decide), Finset.sum_singleton, hsh.1, hsh.2] at h
  rw [Finset.sum_insert (show (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset _) by decide),
    Finset.sum_singleton] at h
  have hcast : ∀ h' : 2 = 2, castKernel h' (productKernel T u v) = productKernel T u v :=
    fun _ => rfl
  have e0 : ∀ π : Equiv.Perm (Fin 2), applyFirst (T.bracket 0)
      (reindex (k := 0 + 2) π (castKernel (show 2 = 0 + 2 from rfl) (productKernel T u v))) =
        0 := by
    intro π
    rw [T.bracket_zero]
    rfl
  have e3 : applyFirst (T.bracket 2) (l := 0) (reindex (k := 2 + 0) 1 (productKernel T u v)) =
      fun y γ => T.bracket 2 (productKernel T u v) (y 0) (γ 0) := by
    funext y γ
    rw [BVTheory.reindex_one]
    refine congrFun (congrFun (congrArg (T.bracket 2) ?_) _) _
    funext z α
    exact congrArg₂ (productKernel T u v) (funext fun i => Fin.append_left z _ i)
      (funext fun i => Fin.append_left α _ i)
  have hsum : ∑ π ∈ shuffles 0 2, T.bracket (1 + 2) (applyFirst (T.bracket 0) (reindex π
      (castKernel (show 2 = 0 + 2 from rfl) (productKernel T u v)))) = 0 :=
    Finset.sum_eq_zero fun π _ => by rw [e0 π]; exact hzero _
  rw [hsum, zero_add, hcast, e1 1 rfl, e2,
    bracket_smul T _ _ ((isSmoothKernel_productKernel T hu hQv).reindex _),
    T.bracket_reindex (1 + 1) _ _ (isSmoothKernel_productKernel T hu hQv), e3] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  show T.bracket (1 + 0) (fun y γ => T.bracket 2 (productKernel T u v) (y 0) (γ 0)) x a +
      T.bracket (1 + 1) (productKernel T (Q u) v) x a +
      (-1 : ℝ) ^ p *
        T.bracket (1 + 1) (productKernel T u ((T.bracket 1).toFieldOp v)) x a = 0
  linarith

/-- Without a ternary bracket the binary one satisfies the Jacobi identity with the Koszul
signs. -/
theorem bracket_bracket_jacobi (h3 : T.bracket 3 = 0) {s : Kernel T.bundle 3}
    (hs : IsSmoothKernel s) (x : M) (a : Fin T.bundle.size) :
    ∑ π ∈ shuffles 2 1, T.bracket 2 (applyFirst (T.bracket 2) (l := 1) (reindex π s)) x a = 0 := by
  have hzero : ∀ k, T.bracket k (0 : Kernel T.bundle k) = 0 := fun k => by
    have := bracket_smul T k 0 (s := (0 : Kernel T.bundle k)) contMDiff_const
    rwa [zero_smul, zero_smul] at this
  have h := congrFun (congrFun (T.coderivationSquare_eq_zero 3 s hs) x) a
  have hu3 : (Finset.univ : Finset (antidiagonal 3)) =
      {⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(3, 0), by decide⟩} := by
    decide
  simp only [coderivationSquare, hu3, Finset.sum_apply, Pi.zero_apply] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  have hf : ∀ (k l : ℕ) (t : Kernel T.bundle (k + l)), T.bracket k = 0 →
      applyFirst (T.bracket k) t = 0 := fun k l t e => by
    rw [e]
    rfl
  refine Eq.trans ?_ h
  symm
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun π _ => ?_)
    (congrArg₂ (· + ·) (Finset.sum_eq_zero fun π _ => ?_)
      (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun π _ => ?_)))).trans ?_
  · rw [hf _ _ _ T.bracket_zero, hzero]
    rfl
  · exact congrFun (congrFun (congrFun h3 _) x) a
  · rw [hf _ _ _ h3, hzero]
    rfl
  · simp only [zero_add, add_zero]
    rfl

/-- The array of a product of three maps to the fields. -/
def tripleKernel (u v w : M → Fin T.bundle.size → ℝ) : Kernel T.bundle (2 + 1) :=
  fun x α => u (x 0) (α 0) * v (x 1) (α 1) * w (x 2) (α 2)

theorem isSmoothKernel_tripleKernel {u v w : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w) :
    IsSmoothKernel (tripleKernel T u v w) :=
  contMDiff_pi_space.2 fun α =>
    (((contMDiff_pi_space.1 hu (α 0)).comp (contMDiff_pow_apply 0)).mul
      ((contMDiff_pi_space.1 hv (α 1)).comp (contMDiff_pow_apply 1))).mul
        ((contMDiff_pi_space.1 hw (α 2)).comp (contMDiff_pow_apply 2))

/-- The binary bracket in the first two of three factors. -/
theorem applyFirst_tripleKernel {u v : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v) (w : M → Fin T.bundle.size → ℝ)
    (c : ℝ) : applyFirst (T.bracket 2) (c • tripleKernel T u v w) =
      c • productKernel T (T.bracket 2 (productKernel T u v)) w := by
  funext y γ
  have e : applyFirst (T.bracket 2) (c • tripleKernel T u v w) y γ =
      T.bracket 2 ((c * w (y 1) (γ 1)) • productKernel T u v) (y 0) (γ 0) := by
    show T.bracket 2 _ (y 0) (γ 0) = T.bracket 2 _ (y 0) (γ 0)
    refine congrFun (congrFun (congrArg (T.bracket 2) ?_) _) _
    funext z α
    show c * (u (z 0) (α 0) * v (z 1) (α 1) * w (y 1) (γ 1)) =
      c * w (y 1) (γ 1) * (u (z 0) (α 0) * v (z 1) (α 1))
    ring
  rw [e, bracket_smul T _ _ (isSmoothKernel_productKernel T hu hv)]
  show c * w (y 1) (γ 1) * _ = c * (_ * w (y 1) (γ 1))
  ring

/-- **The Jacobi identity for three fields**: without a ternary bracket
`[[u, v], w] + (-1)^(|v||w|) [[u, w], v] + (-1)^(|u|(|v| + |w|)) [[v, w], u] = 0`, each of the
three ways to bracket two of the fields first occurring once. -/
theorem bracket_jacobi_fields (h3 : T.bracket 3 = 0) {p q r : ℤ}
    {u v w : M → Fin T.bundle.size → ℝ} :
    let b (u v : M → Fin T.bundle.size → ℝ) := T.bracket 2 (productKernel T u v)
    let IsField (d : ℤ) (u : M → Fin T.bundle.size → ℝ) :=
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u ∧ ∀ x a, T.bundle.degree a ≠ d → u x a = 0
    IsField p u → IsField q v → IsField r w → ∀ x a,
      b (b u v) w x a + (-1 : ℝ) ^ (q * r) * b (b u w) v x a +
        (-1 : ℝ) ^ (p * (q + r)) * b (b v w) u x a = 0 := by
  intro b IsField ⟨hu, hp⟩ ⟨hv, hq⟩ ⟨hw, hr⟩ x a
  have hs := isSmoothKernel_tripleKernel T hu hv hw
  have h := bracket_bracket_jacobi T h3 hs x a
  have hsh : shuffles 2 1 = {1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [hsh, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have e1 : reindex 1 (tripleKernel T u v w) = (1 : ℝ) • tripleKernel T u v w := by
    rw [BVTheory.reindex_one, one_smul]
  have e2 : reindex (Equiv.swap (1 : Fin (2 + 1)) 2) (tripleKernel T u v w) =
      ((-1 : ℝ) ^ (q * r)) • tripleKernel T u w v := by
    funext y α
    have hk : koszulSign (E := T.bundle) (Equiv.swap (1 : Fin (2 + 1)) 2) α =
        (-1 : ℝ) ^ (T.bundle.degree (α 2) * T.bundle.degree (α 1)) := by
      simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def]
    show koszulSign (E := T.bundle) (Equiv.swap (1 : Fin (2 + 1)) 2) α *
      (u (y 0) (α 0) * v (y 2) (α 2) * w (y 1) (α 1)) =
        (-1 : ℝ) ^ (q * r) * (u (y 0) (α 0) * w (y 1) (α 1) * v (y 2) (α 2))
    rw [hk]
    by_cases h2 : T.bundle.degree (α 2) = q
    · by_cases h1 : T.bundle.degree (α 1) = r
      · rw [h2, h1]
        ring
      · rw [hr _ _ h1]
        ring
    · rw [hq _ _ h2]
      ring
  have e3 : reindex (Equiv.swap (1 : Fin (2 + 1)) 2 * Equiv.swap 0 1) (tripleKernel T u v w) =
      ((-1 : ℝ) ^ (p * (q + r))) • tripleKernel T v w u := by
    funext y α
    have hk : koszulSign (E := T.bundle) (Equiv.swap (1 : Fin (2 + 1)) 2 * Equiv.swap 0 1) α =
        (-1 : ℝ) ^ (T.bundle.degree (α 2) * T.bundle.degree (α 0)) *
          (-1 : ℝ) ^ (T.bundle.degree (α 2) * T.bundle.degree (α 1)) := by
      simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def]
    show koszulSign (E := T.bundle) (Equiv.swap (1 : Fin (2 + 1)) 2 * Equiv.swap 0 1) α *
      (u (y 2) (α 2) * v (y 0) (α 0) * w (y 1) (α 1)) =
        (-1 : ℝ) ^ (p * (q + r)) * (v (y 0) (α 0) * w (y 1) (α 1) * u (y 2) (α 2))
    rw [hk]
    by_cases h2 : T.bundle.degree (α 2) = p
    · by_cases h1 : T.bundle.degree (α 1) = r
      · by_cases h0 : T.bundle.degree (α 0) = q
        · rw [h2, h1, h0, mul_add, zpow_add₀ (by norm_num)]
          ring
        · rw [hq _ _ h0]
          ring
      · rw [hr _ _ h1]
        ring
    · rw [hp _ _ h2]
      ring
  rw [e1, e2, e3, applyFirst_tripleKernel T hu hv, applyFirst_tripleKernel T hu hw,
    applyFirst_tripleKernel T hv hw] at h
  have hb : ∀ {u v w : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w →
      IsSmoothKernel (productKernel T (T.bracket 2 (productKernel T u v)) w) := by
    intro u v w hu hv hw
    exact isSmoothKernel_productKernel T ((T.isPolyDifferentialOperator 2).contMDiff_apply
      (isSmoothKernel_productKernel T hu hv)) hw
  rw [bracket_smul T _ _ (hb hu hv hw), bracket_smul T _ _ (hb hu hw hv),
    bracket_smul T _ _ (hb hv hw hu)] at h
  simpa [add_assoc] using h

end Free

section WaveEquation

open Models (negSecond coord linePoint contDiff_linePoint coord_linePoint linePoint_coord
  isDiffOpOfOrder_negSecond lineDifferential)

/-- The brackets of a scalar on the line with action `∫ φ (-φ'') / 2 + V(φ)`: the operator
`φ ↦ -φ''` and those of the potential. -/
def waveBracket (c : ℕ → ℝ) : (k : ℕ) → MultiOp (scalarBundle 1) k
  | 1 => fun s x a => lineDifferential (fun y b => s (fun _ => y) (fun _ => b)) x a
  | k => potentialBracket 1 c k

theorem waveBracket_eq (c : ℕ → ℝ) {k : ℕ} (hk : k ≠ 1) :
    waveBracket c k = potentialBracket 1 c k := by
  rcases k with _ | _ | k <;> first | rfl | exact absurd rfl hk

theorem waveBracket_one (c : ℕ → ℝ) (s : Kernel (scalarBundle 1) 1) (x : Space 1) (a : Fin 2) :
    waveBracket c 1 s x a =
      if a = 1 then negSecond (fun y => s (fun _ => y) fun _ => (0 : Fin 2)) x else 0 := by
  fin_cases a <;> simp [waveBracket, lineDifferential, Models.componentOp,
    Models.lineDifferentialMatrix, Fin.sum_univ_two]

theorem smooth_diagonal {N : ℕ} {deg : Fin N → ℤ} {s : Kernel (trivialBundle 1 deg) 1}
    (hs : IsSmoothKernel s) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ fun y b => s (fun _ => y) fun _ => b :=
  contMDiff_pi_space.2 fun _ => (contMDiff_pi_space.1 hs _).comp
    (contMDiff_pow_iff.2 fun _ => contMDiff_id)

theorem iteratedCommutator_diagonal {N : ℕ} {deg : Fin N → ℤ}
    (L : FieldOp (trivialBundle 1 deg)) (fs : List ((Fin 1 → Space 1) → ℝ))
    (s : Kernel (trivialBundle 1 deg) 1) (y : Fin 1 → Space 1) :
    iteratedCommutator fs (fun (t : Kernel (trivialBundle 1 deg) 1) (z : Fin 1 → Space 1) =>
        L (fun w b => t (fun _ => w) fun _ => b) (z 0)) s y =
      iteratedCommutator (fs.map fun f w => f fun _ => w) L
        (fun w b => s (fun _ => w) fun _ => b) (y 0) := by
  induction fs generalizing s y with
  | nil => rfl
  | cons f fs ih =>
    simp only [iteratedCommutator, List.map_cons, List.foldr_cons, commutator, Pi.sub_apply,
      Pi.smul_apply'] at ih ⊢
    rw [ih, ih, show y = fun _ => y 0 from funext fun i => congrArg y (Subsingleton.elim i 0)]
    rfl

/-- A differential operator on the fields of the line gives a polydifferential operator of one
argument. -/
theorem hasFiniteOrder_diagonal {N r : ℕ} {deg : Fin N → ℤ}
    {L : FieldOp (trivialBundle 1 deg)} (hL : IsDiffOpOfOrder (𝓡 1) r L) :
    HasFiniteOrder (k := 1) fun (s : Kernel (trivialBundle 1 deg) 1) x =>
      L (fun w b => s (fun _ => w) fun _ => b) x := by
  refine ⟨fun s y => L (fun w b => s (fun _ => w) fun _ => b) (y 0),
    ⟨r, fun u hu => (hL.contMDiff_apply _ (smooth_diagonal hu)).comp (contMDiff_pow_apply 0),
      fun u v hu hv => funext fun y => congrFun
        (hL.map_add _ _ (smooth_diagonal hu) (smooth_diagonal hv)) (y 0),
      fun t u hu => funext fun y => congrFun (hL.map_smul t _ (smooth_diagonal hu)) (y 0),
      fun fs hl hf u hu => funext fun y => ?_⟩, fun s _ x => rfl⟩
  rw [iteratedCommutator_diagonal]
  refine congrFun (hL.iteratedCommutator_eq_zero _ (by simpa using hl) (fun g hg => ?_) _
    (smooth_diagonal hu)) (y 0)
  obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 hg
  exact (hf f hfm).comp (contMDiff_pow_iff.2 fun _ => contMDiff_id)

theorem isPolyDifferentialOperator_waveBracket (c : ℕ → ℝ) (k : ℕ) :
    IsPolyDifferentialOperator (waveBracket c k) := by
  by_cases hk : k = 1
  · subst hk
    obtain ⟨r, hL⟩ := Models.isFieldOperator_lineDifferential.isDiffOp
    exact (hasFiniteOrder_diagonal hL).isPolyDifferentialOperator
  · rw [waveBracket_eq c hk]
    exact isPolyDifferentialOperator_potentialBracket 1 c k

theorem toFieldOp_waveBracket (c : ℕ → ℝ) :
    (waveBracket c 1).toFieldOp = lineDifferential :=
  rfl

/-- Integration by parts twice on the diagonal of the plane. -/
theorem integral_deriv2_diagonal {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∫ a, deriv (deriv fun t => g (t, a)) a = ∫ a, deriv (deriv fun t => g (a, t)) a := by
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right le_rfl
  have d1 : ∀ (p v : ℝ × ℝ) (t : ℝ),
      HasDerivAt (fun t => g (p + t • v)) (fderiv ℝ g (p + t • v) v) t := fun p v t => by
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
  have d2 : ∀ (p v w : ℝ × ℝ) (t : ℝ), HasDerivAt (fun t => fderiv ℝ g (p + t • v) w)
      (fderiv ℝ (fderiv ℝ g) (p + t • v) v w) t := fun p v w t => by
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    have h := ((hg1.differentiable (by simp) (p + t • v)).hasFDerivAt).comp_hasDerivAt t hline
    simpa using h.clm_apply (hasDerivAt_const t w)
  have e1 : ∀ a, deriv (deriv fun t => g (t, a)) a =
      fderiv ℝ (fderiv ℝ g) (a, a) (1, 0) (1, 0) := fun a => by
    have h : (deriv fun t => g (t, a)) = fun t => fderiv ℝ g ((0, a) + t • (1, 0)) (1, 0) :=
      funext fun t => by
        have := (d1 (0, a) (1, 0) t).deriv
        simpa using this
    rw [h, (d2 (0, a) (1, 0) (1, 0) a).deriv]
    simp
  have e2 : ∀ a, deriv (deriv fun t => g (a, t)) a =
      fderiv ℝ (fderiv ℝ g) (a, a) (0, 1) (0, 1) := fun a => by
    have h : (deriv fun t => g (a, t)) = fun t => fderiv ℝ g ((a, 0) + t • (0, 1)) (0, 1) :=
      funext fun t => by
        have := (d1 (a, 0) (0, 1) t).deriv
        simpa using this
    rw [h, (d2 (a, 0) (0, 1) (0, 1) a).deriv]
    simp
  simp only [e1, e2]
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1.continuous_fderiv (by simp)
  have hint : ∀ v w : ℝ × ℝ, Integrable fun a : ℝ => fderiv ℝ (fderiv ℝ g) (a, a) v w :=
    fun v w => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hc2.comp (continuous_id.prodMk continuous_id)).clm_apply continuous_const).clm_apply
        continuous_const
    · refine HasCompactSupport.intro (((hgc.fderiv ℝ).fderiv ℝ).image continuous_fst) fun a ha => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => ha ⟨(a, a), h, rfl⟩]
      rfl
  rw [← sub_eq_zero, ← integral_sub (hint _ _) (hint _ _)]
  have hW : ∀ a, HasDerivAt (fun a : ℝ => fderiv ℝ g (a, a) (1, 0) - fderiv ℝ g (a, a) (0, 1))
      (fderiv ℝ (fderiv ℝ g) (a, a) (1, 0) (1, 0) - fderiv ℝ (fderiv ℝ g) (a, a) (0, 1) (0, 1))
      a := fun a => by
    have h := (d2 0 (1, 1) (1, 0) a).sub (d2 0 (1, 1) (0, 1) a)
    have hs :=
      ((hg.contDiffAt (x := (a, a))).isSymmSndFDerivAt
        (by simp; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq (1, 0) (0, 1)
    simp only [zero_add, Prod.smul_mk, smul_eq_mul, mul_one] at h
    rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by simp, map_add] at h
    simp only [add_apply] at h
    exact h.congr_deriv (by linarith)
  refine integral_eq_zero_of_hasDerivAt_of_integrable hW ((hint _ _).sub (hint _ _)) ?_
  refine (continuous_iff_continuousAt.2
    fun a => (hW a).continuousAt).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro ((hgc.fderiv ℝ).image continuous_fst) fun a ha => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => ha ⟨(a, a), h, rfl⟩]
  simp

/-- The scalar field on the line with the action `∫ φ (-φ'') / 2 + V(φ)`, where the potential
starts in degree three. -/
def waveTheory (c : ℕ → ℝ) (h0 : c 0 = 0) : LInfinityTheory 1 (Space 1) where
  toPairedBundle := scalarPairing 1
  bracket := waveBracket c
  bracket_zero := by
    funext s x a
    simp [waveBracket, potentialBracket, h0]
  isPolyDifferentialOperator := isPolyDifferentialOperator_waveBracket c
  bracket_projectKernel k s _ := by rw [projectKernel_trivialBundle]
  projectField_bracket k s _ := by
    funext x a
    simp [FieldBundle.projectField, scalarBundle]
  bracket_eq_zero k s hs x a h := by
    by_cases hk : k = 1
    · subst hk
      rw [waveBracket_one]
      by_cases ha : a = (1 : Fin 2)
      · subst ha
        have : (fun y => s (fun _ => y) fun _ => (0 : Fin 2)) = fun _ => (0 : ℝ) :=
          funext fun y => h _ _ (by simp [FieldBundle.wordDegree])
        rw [if_pos rfl]
        refine (congrFun (congrArg negSecond this) x).trans ?_
        simp [negSecond]
      · exact if_neg ha
    · rw [waveBracket_eq c hk]
      by_cases ha : a = (1 : Fin 2)
      · subst ha
        have : s (fun _ => x) (fun _ => (0 : Fin 2)) = 0 :=
          h _ _ (by simp [FieldBundle.wordDegree])
        simp [potentialBracket, this]
      · simp [potentialBracket, ha]
  bracket_reindex k π s _ := by
    by_cases hk : k = 1
    · subst hk
      obtain rfl : π = 1 := Subsingleton.elim _ _
      exact congrArg (waveBracket c 1) (FunctionalTests.reindex_one s)
    · rw [waveBracket_eq c hk]
      funext x a
      simp [potentialBracket, reindex, koszulSign, Function.comp_def]
  coderivationSquare_eq_zero m s _ := by
    funext x a
    simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
    have h00 : ∀ (k : ℕ) (t : Kernel (scalarBundle 1) k) (y : Space 1),
        waveBracket c k t y (0 : Fin 2) = 0 := fun k t y => by
      by_cases hk : k = 1
      · subst hk; simp [waveBracket_one]
      · simp [waveBracket_eq c hk, potentialBracket]
    by_cases hl : 1 + p.1.2 = 1
    · obtain ⟨⟨k, l⟩, hp⟩ := p
      obtain rfl : l = 0 := by simpa using hl
      dsimp only
      rw [waveBracket_one]
      simp [applyFirst, h00, negSecond]
    · rw [waveBracket_eq c hl]
      simp [potentialBracket, applyFirst, h00]
  isEllipticComplex := (toFieldOp_waveBracket c).symm ▸ Models.isEllipticComplex_lineDifferential
  isSymmetric_pairing k π s hs := by
    by_cases hk : k = 1
    · subst hk
      have key : ∀ t : Kernel (scalarBundle 1) 2,
          pairingFunctional (E := scalarBundle 1) volume (fun _ => !![0, -1; 1, 0])
              (waveBracket c 1) t =
            ∫ a, -deriv (deriv fun r => t ![linePoint r, linePoint a] fun _ => (0 : Fin 2)) a := by
        intro t
        refine Eq.trans ?_ (Models.integral_line
          (fun x => negSecond (fun y => t ![y, x] fun _ => (0 : Fin 2)) x) |>.trans ?_)
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [applyFirst, waveBracket_one, Fin.sum_univ_two, Fin.append, Fin.addCases,
            Function.comp_def]
          refine congrFun (congrArg negSecond (funext fun y => ?_)) x
          exact congrArg₂ t (funext fun i => by fin_cases i <;> rfl)
            (funext fun i => by fin_cases i <;> rfl)
        · simp [negSecond, coord_linePoint]
      show pairingFunctional (E := scalarBundle 1) volume (fun _ => !![0, -1; 1, 0]) _ _ =
        pairingFunctional (E := scalarBundle 1) volume (fun _ => !![0, -1; 1, 0]) _ _
      rcases FunctionalTests.perm_two π with rfl | rfl
      · rw [FunctionalTests.reindex_one]
      · rw [key, key, integral_neg, integral_neg]
        congr 1
        let g : ℝ × ℝ → ℝ := fun p => s ![linePoint p.1, linePoint p.2] fun _ => (0 : Fin 2)
        have hpt : ContDiff ℝ ∞ fun p :
            ℝ × ℝ => (![linePoint p.1, linePoint p.2] : Fin 2 → Space 1) :=
          contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_linePoint.comp contDiff_fst
            · exact contDiff_linePoint.comp contDiff_snd
        have hg : ContDiff ℝ ∞ g := (contDiff_pi.mp
          ((FunctionalTests.isSmoothKernel_iff s).mp hs.1) _).comp hpt
        have hgc : HasCompactSupport g :=
          HasCompactSupport.intro (hs.2.image (f := fun x : Fin 2 → Space 1 =>
            (coord (x 0), coord (x 1)))
            ((Models.contDiff_coord.continuous.comp (continuous_apply (0 : Fin 2))).prodMk
              (Models.contDiff_coord.continuous.comp (continuous_apply (1 : Fin 2)))))
                fun p hp => by
            show s _ _ = 0
            rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, by simp [coord_linePoint]⟩]
            rfl
        have e : ∀ r a : ℝ, reindex (Equiv.swap (0 : Fin 2) 1) s ![linePoint r, linePoint a]
            (fun _ => (0 : Fin 2)) = g (a, r) := fun r a => by
          simp [g, reindex, koszulSign, scalarBundle, Function.comp_def]
          exact congrFun (congrArg s (funext fun i => by fin_cases i <;> rfl)) _
        simp only [e]
        exact (integral_deriv2_diagonal hg hgc).symm
    · rw [waveBracket_eq c hk, pairingFunctional_potentialBracket,
        pairingFunctional_potentialBracket]
      simp [reindex, koszulSign, scalarBundle, Function.comp_def]

/-- The `φ⁴` theory on the line: the linear bracket takes `φ` to `-φ''`, three constant fields
`1` go to `6`, and there is no bracket with two fields. -/
theorem waveTheory_values :
    let T := waveTheory (fun k => if k = 3 then 6 else 0) (by simp)
    T.bracket 1 (fun x _ => coord (x 0) ^ 2) 0 = ![0, -2] ∧
      T.bracket 3 (fun _ _ => 1) 0 = ![0, 6] ∧ T.bracket 2 (fun _ _ => 1) 0 = ![0, 0] := by
  intro T
  refine ⟨funext fun a => ?_, funext fun a => ?_, funext fun a => ?_⟩
  · refine (waveBracket_one (fun k => if k = 3 then 6 else 0) (fun x _ => coord (x 0) ^ 2) 0 a :
      T.bracket 1 (fun x _ => coord (x 0) ^ 2) 0 a = _).trans ?_
    have h : (deriv fun a : ℝ => a ^ 2) = fun a => 2 * a := funext fun a => by simp
    fin_cases a
    · exact if_neg fun e : (⟨0, _⟩ : Fin 2) = 1 => absurd (congrArg Fin.val e) (by norm_num)
    · refine (if_pos (Fin.ext rfl)).trans ?_
      simp [negSecond, coord_linePoint, h]
      rfl
  · fin_cases a <;> simp [T, waveTheory, waveBracket, potentialBracket]
  · fin_cases a <;> simp [T, waveTheory, waveBracket, potentialBracket]

end WaveEquation

section Expansion

/-- The Taylor coefficients at `φ₀` of the derivative of the potential `φ³ / 3 - φ`. -/
def expansion (φ₀ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then φ₀ ^ 2 - 1 else if k = 1 then 2 * φ₀ else if k = 2 then 2 else 0

/-- The potential `φ³ / 3 - φ` expanded at a constant field gives a theory exactly when the field
is a solution of the equation of motion `φ₀² = 1`. -/
theorem exists_theory_expansion_iff (n : ℕ) {φ₀ : ℝ} (h : φ₀ ≠ 0) :
    (∃ T : LInfinityTheory n (Space n), T.toPairedBundle = scalarPairing n ∧
      HEq T.bracket (potentialBracket n (expansion φ₀))) ↔ φ₀ ^ 2 = 1 := by
  refine ⟨fun ⟨T, hP, hB⟩ => ?_, fun h1 => ⟨potentialTheory n (expansion φ₀)
    (by simp [expansion, h1]) (by simp [expansion, h]), rfl, HEq.rfl⟩⟩
  obtain ⟨P, B, h0⟩ := T
  dsimp only at hP
  subst hP
  dsimp only at hB
  obtain rfl := eq_of_heq hB
  have := congrFun (congrFun (congrFun h0 fun _ _ => 1) 0) (1 : Fin 2)
  simp only [potentialBracket, expansion, if_true, mul_one, Pi.zero_apply] at this
  linarith

end Expansion

section ChernSimons

open FurtherTheory.LineChernSimons
open Models (linePoint coord componentOp)

theorem lineBracket_zero_array : ∀ k, lineBracket k 0 = 0
  | 1 => by
    funext x a
    rw [lineBracket_one_apply]
    refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ ?_
    exact congrFun lineDeriv_zero x
  | 2 => by
    funext x a
    simp [lineBracket]
  | 0 => rfl
  | k + 3 => rfl

theorem applyFirst_lineBracket_eq_zero {k l : ℕ} (h1 : k ≠ 1) (h2 : k ≠ 2)
    (s : Kernel fields (k + l)) : applyFirst (E := fields) (lineBracket k) s = 0 := by
  rw [lineBracket_eq_zero h1 h2]
  rfl

theorem hasFiniteOrder_lineBracket : ∀ k, HasFiniteOrder (E := fields) (lineBracket k)
  | 1 => hasFiniteOrder_diagonal
      (Models.isDiffOpOfOrder_componentOp isDiffOpOfOrder_lineDeriv _)
  | 2 => by
    refine ⟨fun s y a => ∑ b, ∑ c, (structConst b c a : ℝ) * s y ![b, c],
      ⟨0, fun u hu => contMDiff_pi_space.2 fun a => contMDiff_finsetSum fun b _ =>
        contMDiff_finsetSum fun c _ => contMDiff_const.mul (contMDiff_pi_space.1 hu _),
      fun u v _ _ => ?_, fun t u _ => ?_, fun fs hl _ u _ => ?_⟩, fun s _ x => rfl⟩
    · funext y a
      simp [mul_add, Finset.sum_add_distrib]
    · funext y a
      simp [Finset.mul_sum, mul_left_comm]
    · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      funext y a
      simp [iteratedCommutator, BVTheory.commutator, Finset.mul_sum, mul_left_comm]
  | 0 => ⟨fun _ _ => 0, ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
      fun c _ _ => (smul_zero c).symm, fun fs hl _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
        funext x
        simp [iteratedCommutator, BVTheory.commutator]⟩, fun _ _ _ => rfl⟩
  | k + 3 => ⟨fun _ _ => 0, ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
      fun c _ _ => (smul_zero c).symm, fun fs hl _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
        funext x
        simp [iteratedCommutator, BVTheory.commutator]⟩, fun _ _ _ => rfl⟩

/-- The bracket is graded symmetric. -/
theorem lineBracket_reindex : ∀ k (π : Equiv.Perm (Fin k)) (s : Kernel fields k),
    lineBracket k (reindex π s) = lineBracket k s
  | 1, π, s => by rw [Subsingleton.elim π 1, BVTheory.reindex_one]
  | 2, π, s => by
    rcases FunctionalTests.perm_two π with rfl | rfl
    · rw [BVTheory.reindex_one]
    · funext x a
      refine Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have e : (![b, c] : Fin 2 → Fin 12) ∘ Equiv.swap 0 1 = ![c, b] :=
        funext fun i => by fin_cases i <;> rfl
      show _ * (koszulSign (E := fields) (Equiv.swap 0 1) ![b, c] *
        s _ ((![b, c] : Fin 2 → Fin 12) ∘ Equiv.swap 0 1)) = _
      rw [e, ← structConst_swap c b a, Int.cast_mul, cast_sgn]
      simp [koszulSign, Fin.prod_univ_two, Function.comp_def, mul_comm, mul_left_comm, mul_assoc]
  | 0, π, s => rfl
  | k + 3, π, s => rfl

/-- The differential squares to zero. -/
theorem coderivationSquare_one_lineBracket (s : Kernel fields 1) :
    coderivationSquare (E := fields) lineBracket 1 s = 0 := by
  funext x a
  simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨⟨k, l⟩, hp⟩ := p
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  · rw [applyFirst_lineBracket_eq_zero (by norm_num) (by norm_num), lineBracket_zero_array]
    rfl
  · obtain rfl : l = 0 := by simpa using hp
    show lineBracket 1 _ x a = 0
    rw [lineBracket_one_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h : diffMat a e = 0
    · show (diffMat a e : ℝ) * _ = 0
      simp [h]
    · refine mul_eq_zero_of_right _ ((congrFun (congrArg lineDeriv (funext fun z => ?_)) x).trans
        (congrFun lineDeriv_zero x))
      show lineBracket 1 _ z e = 0
      rw [lineBracket_one_apply]
      refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left ?_ _
      show (diffMat e c : ℝ) = 0
      exact_mod_cast (mul_eq_zero.mp (diffMat_mul a e c)).resolve_left h

/-- The differential is a derivation of the bracket, with the Koszul sign. -/
theorem coderivationSquare_two_lineBracket {s : Kernel fields 2} (hs : IsSmoothKernel s) :
    coderivationSquare (E := fields) lineBracket 2 s = 0 := by
  funext x a
  let g : Fin 12 → Fin 12 → (Fin 2 → Models.Line) → ℝ := fun b c y => s y ![b, c]
  have hg : ∀ b c, ContDiff ℝ ∞ (g b c) := fun b c =>
    contDiff_pi.1 ((Models.isSmoothKernel_iff s).1 hs) _
  have t20 : lineBracket 1 (applyFirst (E := fields) (lineBracket 2) (l := 0) s) x a =
      ∑ b, ∑ c, ((∑ e, diffMat a e * structConst b c e : ℤ) : ℝ) *
        (derivFirst (g b c) x + derivSecond (g b c) x) := by
    have hd : ∀ e, lineDeriv (fun z => ∑ b, ∑ c, (structConst b c e : ℝ) * g b c fun _ => z) x =
        ∑ b, ∑ c, (structConst b c e : ℝ) * (derivFirst (g b c) x + derivSecond (g b c) x) :=
      fun e => (HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ =>
        ((derivs_eq_fderiv (hg b c) x).2.2).const_mul (structConst b c e : ℝ)).deriv
    show ∑ e, (diffMat a e : ℝ) * lineDeriv
      (fun z => applyFirst (E := fields) (lineBracket 2) (l := 0) s (fun _ => z) fun _ => e) x = _
    have e0 : ∀ z e, applyFirst (E := fields) (lineBracket 2) (l := 0) s (fun _ => z) (fun _ => e) =
        ∑ b, ∑ c, (structConst b c e : ℝ) * g b c fun _ => z := fun z e => by
      show lineBracket 2 _ z e = _
      rw [lineBracket_two_apply]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => congrArg _
        (congrArg₂ s (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
    simp only [e0, hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast
    simp only [Finset.sum_mul, mul_assoc]
  have t11 : ∀ π : Equiv.Perm (Fin 2),
      lineBracket 2 (applyFirst (E := fields) (lineBracket 1) (l := 1) (reindex π s)) x a =
        ∑ d, ∑ c, ((∑ e, diffMat e d * structConst e c a : ℤ) : ℝ) *
          lineDeriv (fun z => reindex π s ![z, x] ![d, c]) x := by
    intro π
    have e0 : ∀ e c, applyFirst (E := fields) (lineBracket 1) (l := 1) (reindex π s)
        (fun _ => x) ![e, c] =
          ∑ d, (diffMat e d : ℝ) * lineDeriv (fun z => reindex π s ![z, x] ![d, c]) x :=
            fun e c => by
      show lineBracket 1 _ x e = _
      rw [lineBracket_one_apply]
      refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
      refine congrFun (congrArg lineDeriv (funext fun z => ?_)) x
      exact congrArg₂ (reindex π s) (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
    show ∑ e, ∑ c, (structConst e c a : ℝ) *
      applyFirst (E := fields) (lineBracket 1) (l := 1) (reindex π s) (fun _ => x) ![e, c] = _
    simp only [e0, Finset.mul_sum]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hswap : ∀ d c : Fin 12,
      lineDeriv (fun z => reindex (E := fields) (Equiv.swap 0 1) s ![z, x] ![d, c]) x =
        (sgn c d : ℝ) * derivSecond (g c d) x := by
    intro d c
    have e : (fun z => reindex (E := fields) (Equiv.swap 0 1) s ![z, x] ![d, c]) =
        fun z => (sgn c d : ℝ) * g c d ![x, z] := funext fun z => by
      show koszulSign (E := fields) (Equiv.swap 0 1) ![d, c] *
        s ((![z, x] : Fin 2 → Models.Line) ∘ Equiv.swap 0 1)
          ((![d, c] : Fin 2 → Fin 12) ∘ Equiv.swap 0 1) = _
      rw [show (![z, x] : Fin 2 → Models.Line) ∘ Equiv.swap 0 1 = ![x, z] from
          funext fun i => by fin_cases i <;> rfl,
        show (![d, c] : Fin 2 → Fin 12) ∘ Equiv.swap 0 1 = ![c, d] from
          funext fun i => by fin_cases i <;> rfl, cast_sgn]
      simp [koszulSign, Fin.prod_univ_two, g]
    rw [e]
    simp [FurtherTheory.LineChernSimons.lineDeriv, derivSecond, deriv_const_mul_field]
  have hu2 : (Finset.univ : Finset (antidiagonal 2)) =
      {⟨(0, 2), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩} := by decide
  have hsh : shuffles 1 1 = {1, Equiv.swap 0 1} ∧ shuffles 2 0 = {1} := by decide
  have hcast : ∀ h' : 2 = 2, castKernel h' s = s := fun _ => rfl
  simp only [coderivationSquare, hu2, Finset.sum_apply, Pi.zero_apply]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hsh.1, hsh.2, Finset.sum_singleton]
  rw [Finset.sum_eq_zero (fun π _ => by
    rw [applyFirst_lineBracket_eq_zero (by norm_num) (by norm_num), lineBracket_zero_array]
    rfl), zero_add, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hcast, BVTheory.reindex_one]
  have h11 := t11 1
  rw [BVTheory.reindex_one] at h11
  rw [h11, t11, t20]
  simp only [hswap]
  rw [Finset.sum_comm (f := fun d c => _ * ((sgn c d : ℝ) * _)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hl : ((∑ e, diffMat a e * structConst b c e : ℤ) : ℝ) +
      ((∑ e, diffMat e b * structConst e c a : ℤ) : ℝ) = 0 := by
    exact_mod_cast derivation_left b c a
  have hr : ((∑ e, diffMat a e * structConst b c e : ℤ) : ℝ) +
      (sgn b c : ℝ) * ((∑ e, diffMat e c * structConst e b a : ℤ) : ℝ) = 0 := by
    exact_mod_cast derivation_right b c a
  show ((∑ e, diffMat e b * structConst e c a : ℤ) : ℝ) * derivFirst (g b c) x + _ + _ = 0
  linear_combination derivFirst (g b c) x * hl + derivSecond (g b c) x * hr

/-- The Jacobi identity: the three composites of the bracket with itself cancel with their
Koszul signs. -/
theorem coderivationSquare_three_lineBracket (s : Kernel fields 3) :
    coderivationSquare (E := fields) lineBracket 3 s = 0 := by
  funext x a
  let A : Fin 12 → Fin 12 → Fin 12 → ℝ := fun b c d => (compositeConst b c d a : ℝ)
  have term : ∀ π : Equiv.Perm (Fin 3),
      lineBracket 2 (applyFirst (E := fields) (lineBracket 2) (l := 1) (reindex π s)) x a =
        ∑ b, ∑ c, ∑ d, A b c d *
          (koszulSign (E := fields) π ![b, c, d] * s (fun _ => x) (![b, c, d] ∘ π)) :=
    fun π => lineBracket_two_composite (reindex π s) x a
  have hu3 : (Finset.univ : Finset (antidiagonal 3)) =
      {⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(3, 0), by decide⟩} := by
    decide
  have hsh : shuffles 2 1 = {1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  have hcast : ∀ h' : 3 = 3, castKernel h' s = s := fun _ => rfl
  simp only [coderivationSquare, hu3, Finset.sum_apply, Pi.zero_apply]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [hsh]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun π _ => rfl)
    (congrArg₂ (· + ·) (Finset.sum_eq_zero fun π _ => rfl)
      (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun π _ => by
        rw [applyFirst_lineBracket_eq_zero (by norm_num) (by norm_num), lineBracket_zero_array]
        rfl)))).trans ?_
  simp only [zero_add, add_zero]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hcast]
  rw [term, term, term]
  have e1 : ∀ b c d : Fin 12, koszulSign (E := fields) (1 : Equiv.Perm (Fin 3)) ![b, c, d] *
      s (fun _ => x) (![b, c, d] ∘ (1 : Equiv.Perm (Fin 3))) = s (fun _ => x) ![b, c, d] :=
    fun b c d => by rw [koszulSign_one, one_mul]; rfl
  have e2 : ∀ b c d : Fin 12, koszulSign (E := fields) (Equiv.swap (1 : Fin 3) 2) ![b, c, d] *
      s (fun _ => x) (![b, c, d] ∘ Equiv.swap (1 : Fin 3) 2) =
        (sgn d c : ℝ) * s (fun _ => x) ![b, d, c] := fun b c d => by
    rw [show (![b, c, d] : Fin 3 → Fin 12) ∘ Equiv.swap (1 : Fin 3) 2 = ![b, d, c] from
      funext fun i => by fin_cases i <;> rfl, cast_sgn]
    simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def]
  have e3 : ∀ b c d : Fin 12,
      koszulSign (E := fields) (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ![b, c, d] *
        s (fun _ => x) (![b, c, d] ∘ ⇑(Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) =
          (sgn d b : ℝ) * (sgn d c : ℝ) * s (fun _ => x) ![d, b, c] := fun b c d => by
    rw [show (![b, c, d] : Fin 3 → Fin 12) ∘
      ⇑(Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) =
      ![d, b, c] from funext fun i => by fin_cases i <;> rfl, cast_sgn, cast_sgn]
    simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def]
  simp only [e1, e2, e3]
  have c2 : ∀ f : Fin 12 → Fin 12 → Fin 12 → ℝ,
      ∑ b, ∑ c, ∑ d, f b c d = ∑ b, ∑ d, ∑ c, f b c d :=
    fun f => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have c3 : ∀ f : Fin 12 → Fin 12 → Fin 12 → ℝ,
      ∑ b, ∑ c, ∑ d, f b c d = ∑ d, ∑ b, ∑ c, f b c d :=
    fun f => (c2 f).trans Finset.sum_comm
  rw [c2 fun b c d => A b c d * ((sgn d c : ℝ) * s (fun _ => x) ![b, d, c]),
    c3 fun b c d => A b c d * ((sgn d b : ℝ) * (sgn d c : ℝ) * s (fun _ => x) ![d, b, c]),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hj : A p q r + (sgn q r : ℝ) * A p r q +
      (sgn p q : ℝ) * (sgn p r : ℝ) * A q r p = 0 := by
    simp only [A, compositeConst]
    exact_mod_cast structConst_jacobi p q r a
  linear_combination s (fun _ => x) ![p, q, r] * hj

/-- The Taylor coefficient of the quadratic term of the action. -/
def quadraticSum (t : Kernel fields 2) (y : Fin 2 → Models.Line) : ℝ :=
  ∑ b, ∑ c, ((∑ a, omega a c * diffMat a b : ℤ) : ℝ) * t y ![b, c]

theorem pairingFunctional_lineBracket_one {t : Kernel fields 2} (ht : IsSmoothKernel t) :
    pairingFunctional pairedFields.density pairedFields.pairing
        (lineBracket 1) t = ∫ x, derivFirst (quadraticSum t) x := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : ∀ b c : Fin 12, HasDerivAt (fun u => t ![linePoint u, x] ![b, c])
      (lineDeriv (fun z => t ![z, x] ![b, c]) x) (coord x) := fun b c =>
    (((contDiff_pi.1 ((Models.isSmoothKernel_iff t).1 ht) ![b, c]).comp
      (contDiff_pi.2 fun i => by
        fin_cases i
        · exact Models.contDiff_linePoint
        · exact contDiff_const)).differentiable (by simp) _).hasDerivAt
  have e : derivFirst (quadraticSum t) x = ∑ b, ∑ c,
      ((∑ a, omega a c * diffMat a b : ℤ) : ℝ) * lineDeriv (fun z => t ![z, x] ![b, c]) x :=
    (HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => (hd b c).const_mul _).deriv
  have e0 : ∀ a c : Fin 12,
      applyFirst (E := fields) (lineBracket 1) t (fun _ => x) (Fin.append ![a] ![c]) =
        ∑ b, (diffMat a b : ℝ) * lineDeriv (fun z => t ![z, x] ![b, c]) x := fun a c => by
    show lineBracket 1 _ x a = _
    rw [lineBracket_one_apply]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (congrFun (congrArg lineDeriv (funext fun z =>
      congrArg₂ t (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl))) x)
  show ∑ a, ∑ c, (omega a c : ℝ) *
    applyFirst (E := fields) (lineBracket 1) t (fun _ => x) (Fin.append ![a] ![c]) = _
  simp only [e, e0, Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  simp only [Finset.sum_mul, mul_assoc]

theorem pairingFunctional_lineBracket_two (t : Kernel fields 3) :
    pairingFunctional pairedFields.density pairedFields.pairing
        (lineBracket 2) t =
      ∫ x : Models.Line, ∑ p, ∑ q, ∑ r, (cubic p q r : ℝ) * t (fun _ => x) ![p, q, r] := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e0 : ∀ a r : Fin 12,
      applyFirst (E := fields) (lineBracket 2) t (fun _ => x) (Fin.append ![a] ![r]) =
        ∑ p, ∑ q, (structConst p q a : ℝ) * t (fun _ => x) ![p, q, r] := fun a r => by
    show lineBracket 2 _ x a = _
    rw [lineBracket_two_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg _
      (congrArg₂ t (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl))
  show ∑ a, ∑ r, (omega a r : ℝ) *
    applyFirst (E := fields) (lineBracket 2) t (fun _ => x) (Fin.append ![a] ![r]) = _
  simp only [e0, Finset.mul_sum]
  refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun r _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_comm)) ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [cubic]
  push_cast
  simp only [Finset.sum_mul, mul_assoc]

theorem sum_cubic_reindex (π : Equiv.Perm (Fin 3)) (x : Models.Line) :
    ∀ t : Kernel fields 3,
      ∑ p, ∑ q, ∑ r, (cubic p q r : ℝ) * reindex π t (fun _ => x) ![p, q, r] =
        ∑ p, ∑ q, ∑ r, (cubic p q r : ℝ) * t (fun _ => x) ![p, q, r] := by
  have h01 : ∀ t : Kernel fields 3, ∑ p, ∑ q, ∑ r,
      (cubic p q r : ℝ) * reindex (Equiv.swap 0 1) t (fun _ => x) ![p, q, r] =
        ∑ p, ∑ q, ∑ r, (cubic p q r : ℝ) * t (fun _ => x) ![p, q, r] := fun t => by
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    show _ * (koszulSign (E := fields) (Equiv.swap (0 : Fin 3) 1) ![p, q, r] *
      t (fun _ => x) ((![p, q, r] : Fin 3 → Fin 12) ∘ Equiv.swap (0 : Fin 3) 1)) = _
    rw [show (![p, q, r] : Fin 3 → Fin 12) ∘ Equiv.swap (0 : Fin 3) 1 = ![q, p, r] from
      funext fun i => by fin_cases i <;> rfl, ← cubic_swap_left q p r, Int.cast_mul, cast_sgn]
    simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def, mul_comm, mul_assoc]
  have h12 : ∀ t : Kernel fields 3, ∑ p, ∑ q, ∑ r,
      (cubic p q r : ℝ) * reindex (Equiv.swap 1 2) t (fun _ => x) ![p, q, r] =
        ∑ p, ∑ q, ∑ r, (cubic p q r : ℝ) * t (fun _ => x) ![p, q, r] := fun t => by
    refine Finset.sum_congr rfl fun p _ => Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    show _ * (koszulSign (E := fields) (Equiv.swap (1 : Fin 3) 2) ![p, q, r] *
      t (fun _ => x) ((![p, q, r] : Fin 3 → Fin 12) ∘ Equiv.swap (1 : Fin 3) 2)) = _
    rw [show (![p, q, r] : Fin 3 → Fin 12) ∘ Equiv.swap (1 : Fin 3) 2 = ![p, r, q] from
      funext fun i => by fin_cases i <;> rfl, ← cubic_swap_right p r q, Int.cast_mul, cast_sgn]
    simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def, mul_comm, mul_assoc]
  have hπ : π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
      π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ π = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        π = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) := by
    revert π; decide
  intro t
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [BVTheory.reindex_one]
  · exact h01 t
  · exact h12 t
  · rw [← BVTheory.reindex_reindex, h01, h12]
  · rw [← BVTheory.reindex_reindex, h12, h01]
  · rw [← BVTheory.reindex_reindex, h01, ← BVTheory.reindex_reindex, h12, h01]

/-- Chern–Simons theory of `𝔰𝔲(2)` on the line times a sphere, reduced to the line. -/
def chernSimonsTheory : LInfinityTheory 1 Models.Line where
  toPairedBundle := pairedFields
  bracket := lineBracket
  bracket_zero := rfl
  isPolyDifferentialOperator k := (hasFiniteOrder_lineBracket k).isPolyDifferentialOperator
  bracket_projectKernel k s _ := by rw [Models.projectKernel_trivialBundle]
  projectField_bracket k s _ := Models.projectField_trivialBundle _
  bracket_eq_zero k s _ x a h := by
    rcases k with _ | _ | _ | k
    · rfl
    · show lineBracket 1 s x a = 0
      rw [lineBracket_one_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : diffMat a c = 0
      · show (diffMat a c : ℝ) * _ = 0
        simp [hc]
      · refine mul_eq_zero_of_right _ ((congrFun (congrArg lineDeriv (funext fun z => ?_)) x).trans
          (congrFun lineDeriv_zero x))
        exact h _ _ (by simpa [FieldBundle.wordDegree] using deg_of_diffMat hc)
    · show lineBracket 2 s x a = 0
      rw [lineBracket_two_apply]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : structConst b c a = 0
      · simp [hc]
      · exact mul_eq_zero_of_right _ (h _ _ (by
          simpa [FieldBundle.wordDegree, Fin.sum_univ_two] using deg_of_structConst hc))
    · rfl
  bracket_reindex k π s _ := lineBracket_reindex k π s
  coderivationSquare_eq_zero m s hs := by
    rcases m with _ | _ | _ | _ | m
    · funext x a
      simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
      obtain ⟨⟨k, l⟩, hp⟩ := p
      obtain rfl : k = 0 := by
        have := Finset.mem_antidiagonal.mp hp
        omega
      rw [applyFirst_lineBracket_eq_zero (by norm_num) (by norm_num), lineBracket_zero_array]
      rfl
    · exact coderivationSquare_one_lineBracket s
    · exact coderivationSquare_two_lineBracket hs
    · exact coderivationSquare_three_lineBracket s
    · funext x a
      simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
      obtain ⟨⟨k, l⟩, hp⟩ := p
      dsimp only
      have := Finset.mem_antidiagonal.mp hp
      by_cases hl : 1 + l = 1 ∨ 1 + l = 2
      · rw [applyFirst_lineBracket_eq_zero (by omega) (by omega), lineBracket_zero_array]
        rfl
      · rw [lineBracket_eq_zero (fun e => hl (.inl e)) (fun e => hl (.inr e))]
        rfl
  isEllipticComplex := isEllipticComplex_differential
  isSymmetric_pairing k π s hs := by
    rcases k with _ | _ | _ | k
    · simp [pairingFunctional, applyFirst, lineBracket_eq_zero]
    · rcases FunctionalTests.perm_two π with rfl | rfl
      · rw [BVTheory.reindex_one]
      have hr : IsSmoothKernel (reindex (E := fields) (Equiv.swap 0 1) s) :=
        (Models.isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => contDiff_const.mul
          ((contDiff_pi.1 ((Models.isSmoothKernel_iff s).1 hs.1) _).comp
            (contDiff_pi.2 fun i => contDiff_apply ℝ Models.Line _)))
      rw [pairingFunctional_lineBracket_one hr, pairingFunctional_lineBracket_one hs.1]
      have hG : ∀ y : Fin 2 → Models.Line,
          quadraticSum (reindex (E := fields) (Equiv.swap 0 1) s) y =
            -quadraticSum s (y ∘ Equiv.swap (0 : Fin 2) 1) := by
        intro y
        rw [quadraticSum, quadraticSum, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        show _ * (koszulSign (E := fields) (Equiv.swap 0 1) ![b, c] *
          s _ ((![b, c] : Fin 2 → Fin 12) ∘ Equiv.swap 0 1)) = _
        rw [show (![b, c] : Fin 2 → Fin 12) ∘ Equiv.swap 0 1 = ![c, b] from
          funext fun i => by fin_cases i <;> rfl]
        have hq : ((∑ a, omega a b * diffMat a c : ℤ) : ℝ) +
            (sgn c b : ℝ) * ((∑ a, omega a c * diffMat a b : ℤ) : ℝ) = 0 := by
          exact_mod_cast quadratic_swap c b
        have hk : koszulSign (E := fields) (Equiv.swap 0 1) ![b, c] = (sgn c b : ℝ) := by
          rw [cast_sgn]
          simp [koszulSign, Fin.prod_univ_two]
        rw [hk]
        linear_combination s (y ∘ Equiv.swap 0 1) ![c, b] * hq
      have hsum : ContDiff ℝ ∞ (quadraticSum s) := ContDiff.sum fun b _ => ContDiff.sum fun c _ =>
        contDiff_const.mul (contDiff_pi.1 ((Models.isSmoothKernel_iff s).1 hs.1) _)
      have hsupp : HasCompactSupport (quadraticSum s) := HasCompactSupport.intro hs.2 fun y hy => by
        simp [quadraticSum, image_eq_zero_of_notMem_tsupport hy]
      have e : ∀ x, derivFirst (quadraticSum (reindex (E := fields) (Equiv.swap 0 1) s)) x =
          -derivSecond (quadraticSum s) x := fun x => by
        show lineDeriv _ x = -lineDeriv _ x
        simp only [hG, FurtherTheory.LineChernSimons.lineDeriv]
        rw [deriv.fun_neg]
        refine congrArg Neg.neg (congrArg (deriv · (coord x)) (funext fun u => ?_))
        exact congrArg (quadraticSum s) (funext fun i => by fin_cases i <;> rfl)
      simp only [e, integral_neg]
      exact (integral_derivFirst hsum hsupp).symm
    · rw [pairingFunctional_lineBracket_two, pairingFunctional_lineBracket_two]
      simp only [sum_cubic_reindex]
    · simp [pairingFunctional, applyFirst, lineBracket_eq_zero]

/-- The Chern–Simons brackets make a theory with the pairing of the fields. -/
theorem exists_chernSimonsTheory :
    ∃ T : LInfinityTheory 1 Models.Line, T.toPairedBundle = pairedFields ∧
      HEq T.bracket lineBracket :=
  ⟨chernSimonsTheory, rfl, HEq.rfl⟩

/-- The ghost `t e₁` goes to the gauge field `dt e₁`; the bracket of the ghosts `e₁`, `e₂` is
`e₃`, in the other order `-e₃`, and its bracket with `e₁` is `e₂`: no composite is trivial; a
ghost and a gauge field give a gauge field, an antifield and a gauge field an antighost. -/
theorem chernSimons_values (x : Models.Line) :
    lineBracket 1 (fun y α => coord (y 0) * wordKernel (fun _ => component 0 0) y α) x
        (component 1 0) = 1 ∧
      lineBracket 2 (wordKernel ![component 0 0, component 0 1]) x (component 0 2) = 1 ∧
      lineBracket 2 (wordKernel ![component 0 1, component 0 0]) x (component 0 2) = -1 ∧
      lineBracket 2 (wordKernel ![component 0 0, component 1 1]) x (component 1 2) = 1 ∧
      lineBracket 2 (wordKernel ![component 2 0, component 1 1]) x (component 3 2) = 1 ∧
      lineBracket 2 (applyFirst (E := fields) (lineBracket 2) (l := 1)
        (wordKernel ![component 0 0, component 0 1, component 0 0])) x (component 0 1) = 1 := by
  have h2 : ∀ b c a : Fin 12, lineBracket 2 (wordKernel ![b, c]) x a = (structConst b c a : ℝ) := by
    intro b c a
    show ∑ b', ∑ c', (structConst b' c' a : ℝ) * wordKernel ![b, c] _ ![b', c'] = _
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c]
    · simp [wordKernel]
    · intro c' _ hc
      simp [wordKernel, hc]
    · simp
    · intro b' _ hb
      simp [wordKernel, hb]
    · simp
  have hv : structConst (component 0 0) (component 0 1) (component 0 2) = 1 ∧
      structConst (component 0 1) (component 0 0) (component 0 2) = -1 ∧
      structConst (component 0 0) (component 1 1) (component 1 2) = 1 ∧
      structConst (component 2 0) (component 1 1) (component 3 2) = 1 ∧
      structConst (component 0 2) (component 0 0) (component 0 1) = 1 := by decide +kernel
  refine ⟨?_, by rw [h2, hv.1]; simp, by rw [h2, hv.2.1]; simp, by rw [h2, hv.2.2.1]; simp,
    by rw [h2, hv.2.2.2.1]; simp, ?_⟩
  · show ∑ c, (diffMat (component 1 0) c : ℝ) * lineDeriv
      (fun y => coord y * wordKernel (fun _ => component 0 0) (fun _ => y) fun _ => c) x = 1
    rw [Finset.sum_eq_single (component 0 0)]
    · rw [show diffMat (component 1 0) (component 0 0) = 1 by decide +kernel]
      simp [wordKernel, lineDeriv_eq, Models.coord_linePoint]
    · intro c _ hc
      simp [wordKernel, hc, FurtherTheory.LineChernSimons.lineDeriv, funext_iff]
    · simp
  · have e : applyFirst (E := fields) (lineBracket 2) (l := 1)
        (wordKernel ![component 0 0, component 0 1, component 0 0]) =
          fun _ γ => if γ 1 = component 0 0 then
            (structConst (component 0 0) (component 0 1) (γ 0) : ℝ) else 0 := by
      funext y γ
      show ∑ b, ∑ c, (structConst b c (γ (Fin.castAdd 1 0)) : ℝ) *
        wordKernel _ _ (Fin.append ![b, c] (γ ∘ Fin.natAdd 1)) = _
      have ew : ∀ b c, (Fin.append ![b, c] (γ ∘ Fin.natAdd 1) : Fin 3 → Fin 12) =
          ![b, c, γ 1] := fun b c => funext fun i => by fin_cases i <;> rfl
      simp only [ew]
      rw [Finset.sum_eq_single (component 0 0), Finset.sum_eq_single (component 0 1)]
      · simp [wordKernel, mul_ite]
      · intro c' _ hc
        simp [wordKernel, hc]
      · simp
      · intro b' _ hb
        simp [wordKernel, hb]
      · simp
    rw [e]
    show ∑ b, ∑ c, (structConst b c (component 0 1) : ℝ) *
      (if c = component 0 0 then (structConst (component 0 0) (component 0 1) b : ℝ) else 0) = 1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hj : ∑ b, structConst b (component 0 0) (component 0 1) *
        structConst (component 0 0) (component 0 1) b = 1 := by decide +kernel
    exact_mod_cast hj

end ChernSimons

/-! ### A theory in which binary brackets compose

`ℒ = (h ⊕ h*[-4]) ⊗ ℝ[ε]` on a point, `h` the Lie algebra with `[x, y] = y`, `d ε = 1`: the
composites of two binary brackets are not zero, so the Koszul signs of the relations matter. -/

namespace PointBF

/-- The degrees on the fields: a two dimensional Lie algebra `h` and `h*[-4]`, with `1` and with
`ε` of degree `-1`. -/
def deg : Fin 8 → ℤ := ![-1, -1, 3, 3, -2, -2, 2, 2]

/-- The fields. -/
abbrev fields : FieldBundle 0 (Space 0) := trivialBundle 0 deg

/-- `d ε = 1`. -/
def linearCoeff (a b : Fin 8) : ℤ := if (b : ℕ) = a + 4 then 1 else 0

/-- The bracket of `[x, y] = y`, its coadjoint action and `ε² = 0`, after décalage. -/
def binaryCoeff (a b c : Fin 8) : ℤ :=
  match (a : ℕ), (b : ℕ), (c : ℕ) with
  | 1, 0, 1 => 1 | 1, 1, 0 => -1
  | 3, 0, 3 => -1 | 3, 3, 0 => 1
  | 2, 1, 3 => 1 | 2, 3, 1 => -1
  | 5, 0, 5 => 1 | 5, 5, 0 => 1
  | 5, 1, 4 => -1 | 5, 4, 1 => -1
  | 7, 0, 7 => -1 | 7, 7, 0 => -1
  | 7, 3, 4 => 1 | 7, 4, 3 => 1
  | 6, 1, 7 => 1 | 6, 7, 1 => 1
  | 6, 3, 5 => -1 | 6, 5, 3 => -1
  | _, _, _ => 0

/-- The sign of exchanging two fields. -/
def swapSign (a b : Fin 8) : ℤ :=
  if Odd (deg a * deg b) then -1 else 1

theorem neg_one_zpow_deg (a b : Fin 8) : (-1 : ℝ) ^ (deg a * deg b) = (swapSign a b : ℝ) := by
  rcases Int.even_or_odd (deg a * deg b) with h | h
  · rw [h.neg_one_zpow, swapSign, if_neg (Int.not_odd_iff_even.2 h)]; simp
  · rw [h.neg_one_zpow, swapSign, if_pos h]; simp

/-- The brackets. -/
def bracket : (k : ℕ) → MultiOp fields k
  | 1 => fun s x (a : Fin 8) => ∑ b : Fin 8, (linearCoeff a b : ℝ) * s (fun _ => x) fun _ => b
  | 2 => fun s x (a : Fin 8) =>
      ∑ b : Fin 8, ∑ c : Fin 8, (binaryCoeff a b c : ℝ) * s (fun _ => x) ![b, c]
  | _ => 0

theorem bracket_apply_zero (k : ℕ) : bracket k 0 = 0 := by
  rcases k with _ | _ | _ | k <;> funext x a <;> simp [bracket]

theorem applyFirst_zero_op {k l : ℕ} (s : Kernel fields (k + l)) :
    applyFirst (0 : MultiOp fields k) s = 0 := rfl

theorem const_point {k : ℕ} (y : Fin k → Space 0) : y = fun _ => 0 := Subsingleton.elim _ _

/-- Two binary brackets. -/
theorem bracket_two_two (t : Kernel fields (2 + 1)) (x : Space 0) (a : Fin 8) :
    bracket (1 + 1) (applyFirst (bracket 2) t) x a =
      ∑ h : Fin 8, ∑ d : Fin 8, (binaryCoeff a h d : ℝ) *
        ∑ b : Fin 8, ∑ c : Fin 8, (binaryCoeff h b c : ℝ) * t (fun _ => 0) ![b, c, d] := by
  show ∑ h : Fin 8, ∑ d : Fin 8, (binaryCoeff a h d : ℝ) * applyFirst (bracket 2) t _ ![h, d] = _
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
  simp only [applyFirst, bracket]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => congrArg _ ?_
  exact congrArg₂ t (const_point _) (funext fun i => by fin_cases i <;> rfl)

theorem shuffles_two_one :
    shuffles 2 1 = ({1, Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin (2 + 1)))) := by
  simp only [shuffles, StrictMono]
  decide

theorem reindex_swap_last (s : Kernel fields (2 + 1)) (b c d : Fin 8) :
    reindex (Equiv.swap 1 2) s (fun _ => 0) ![b, c, d] =
      (swapSign d c : ℝ) * s (fun _ => 0) ![b, d, c] := by
  rw [← neg_one_zpow_deg]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ s (const_point _) (funext fun i => by
    fin_cases i <;> rfl))
  simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def]

theorem reindex_cycle (s : Kernel fields (2 + 1)) (b c d : Fin 8) :
    reindex (Equiv.swap 0 2 * Equiv.swap 1 2) s (fun _ => 0) ![b, c, d] =
      (swapSign d b * swapSign d c : ℤ) * s (fun _ => 0) ![d, b, c] := by
  rw [Int.cast_mul, ← neg_one_zpow_deg, ← neg_one_zpow_deg]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ s (const_point _) (funext fun i => by
    fin_cases i <;> rfl))
  simp [koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def]

/-- The coefficient of the word `u v w` in the three composites of two binary brackets. -/
def jacobiCoeff (a u v w : Fin 8) : ℤ :=
  ∑ h : Fin 8, (binaryCoeff a h w * binaryCoeff h u v +
    swapSign v w * (binaryCoeff a h v * binaryCoeff h u w) +
    swapSign u v * swapSign u w * (binaryCoeff a h u * binaryCoeff h v w))

theorem jacobiCoeff_eq_zero : ∀ a u v w, jacobiCoeff a u v w = 0 := by decide +kernel

theorem coderivationSquare_three (s : Kernel fields (2 + 1)) (x : Space 0) (a : Fin 8) :
    ∑ π ∈ shuffles 2 1, bracket (1 + 1) (applyFirst (bracket 2) (reindex π s)) x a =
      ∑ u : Fin 8, ∑ v : Fin 8, ∑ w : Fin 8,
        (jacobiCoeff a u v w : ℝ) * s (fun _ => 0) ![u, v, w] := by
  rw [shuffles_two_one, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, bracket_two_two, bracket_two_two, bracket_two_two]
  simp only [FunctionalTests.reindex_one, Finset.mul_sum]
  have rot : ∀ F : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ,
      ∑ h, ∑ u, ∑ v, ∑ w, F h u v w = ∑ u, ∑ v, ∑ w, ∑ h, F h u v w := fun F => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
  refine (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun h _ => ?_).trans (rot fun h u v w =>
      (binaryCoeff a h w : ℝ) * ((binaryCoeff h u v : ℝ) * s (fun _ => 0) ![u, v, w])))
    (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun h _ => ?_).trans (rot fun h u v w =>
      (binaryCoeff a h v : ℝ) * ((binaryCoeff h u w : ℝ) *
        reindex (Equiv.swap 1 2) s (fun _ => 0) ![u, w, v])))
      (rot fun h u v w => (binaryCoeff a h u : ℝ) * ((binaryCoeff h v w : ℝ) *
        reindex (Equiv.swap 0 2 * Equiv.swap 1 2) s (fun _ => 0) ![v, w, u])))).trans ?_
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  · exact Finset.sum_comm
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  simp only [jacobiCoeff, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  erw [reindex_swap_last s u w v, reindex_cycle s v w u]
  push_cast
  ring

/-- The coefficient of a word in the square at two arguments. -/
def derivationCoeff (a u v : Fin 8) : ℤ :=
  ∑ h : Fin 8, (linearCoeff a h * binaryCoeff h u v + binaryCoeff a h v * linearCoeff h u +
    swapSign u v * (binaryCoeff a h u * linearCoeff h v))

theorem derivationCoeff_eq_zero : ∀ a u v, derivationCoeff a u v = 0 := by decide +kernel

/-- The coefficient of a field in the square of `d`. -/
def squareCoeff (a u : Fin 8) : ℤ := ∑ h : Fin 8, linearCoeff a h * linearCoeff h u

theorem squareCoeff_eq_zero : ∀ a u, squareCoeff a u = 0 := by decide +kernel

theorem bracket_one_one (t : Kernel fields (1 + 0)) (x : Space 0) (a : Fin 8) :
    bracket (1 + 0) (applyFirst (bracket 1) t) x a =
      ∑ u : Fin 8, (squareCoeff a u : ℝ) * t (fun _ => 0) fun _ => u := by
  simp only [squareCoeff, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [bracket, applyFirst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc]
  exact congrArg _ (congrArg _ (congrArg₂ t (const_point _) (funext fun i => by fin_cases i; rfl)))

theorem bracket_one_two (t : Kernel fields (2 + 0)) (x : Space 0) (a : Fin 8) :
    bracket (1 + 0) (applyFirst (bracket 2) t) x a =
      ∑ h : Fin 8, (linearCoeff a h : ℝ) *
        ∑ b : Fin 8, ∑ c : Fin 8, (binaryCoeff h b c : ℝ) * t (fun _ => 0) ![b, c] := by
  simp only [bracket, applyFirst]
  refine Finset.sum_congr rfl fun h _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => congrArg _ ?_
  exact congrArg₂ t (const_point _) (funext fun i => by fin_cases i <;> rfl)

theorem bracket_two_one (t : Kernel fields (1 + 1)) (x : Space 0) (a : Fin 8) :
    bracket (1 + 1) (applyFirst (bracket 1) t) x a =
      ∑ h : Fin 8, ∑ d : Fin 8, (binaryCoeff a h d : ℝ) *
        ∑ b : Fin 8, (linearCoeff h b : ℝ) * t (fun _ => 0) ![b, d] := by
  simp only [bracket, applyFirst]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
  exact congrArg₂ t (const_point _) (funext fun i => by fin_cases i <;> rfl)

theorem coderivationSquare_two (s : Kernel fields 2) (x : Space 0) (a : Fin 8) :
    (∑ π ∈ shuffles 2 0, bracket (1 + 0) (applyFirst (bracket 2) (reindex (k := 2 + 0) π s)) x a) +
      ∑ π ∈ shuffles 1 1, bracket (1 + 1) (applyFirst (bracket 1) (reindex (k := 1 + 1) π s)) x a =
        ∑ u : Fin 8, ∑ v : Fin 8, (derivationCoeff a u v : ℝ) * s (fun _ => 0) ![u, v] := by
  rw [show shuffles 2 0 = ({1} : Finset (Equiv.Perm (Fin (2 + 0)))) by decide,
    show shuffles 1 1 = ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin (1 + 1)))) by decide,
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton, bracket_one_two,
    bracket_two_one, bracket_two_one]
  simp only [FunctionalTests.reindex_one, Finset.mul_sum]
  have hs : ∀ b d : Fin 8, reindex (k := 1 + 1) (Equiv.swap 0 1) s (fun _ => 0) ![b, d] =
      (swapSign d b : ℝ) * s (fun _ => 0) ![d, b] := fun b d => by
    rw [← neg_one_zpow_deg]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ s (const_point _) (funext fun i => by
      fin_cases i <;> rfl))
    simp [koszulSign, Fin.prod_univ_two]
  have rot : ∀ F : Fin 8 → Fin 8 → Fin 8 → ℝ,
      ∑ h, ∑ u, ∑ v, F h u v = ∑ u, ∑ v, ∑ h, F h u v := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  refine (congrArg₂ (· + ·) (rot fun h u v =>
      (linearCoeff a h : ℝ) * ((binaryCoeff h u v : ℝ) * s (fun _ => 0) ![u, v]))
    (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun h _ => Finset.sum_comm).trans (rot fun h u v =>
      (binaryCoeff a h v : ℝ) * ((linearCoeff h u : ℝ) * s (fun _ => 0) ![u, v])))
      (rot fun h u v => (binaryCoeff a h u : ℝ) * ((linearCoeff h v : ℝ) *
        reindex (k := 1 + 1) (Equiv.swap 0 1) s (fun _ => 0) ![v, u])))).trans ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [derivationCoeff, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hs]
  push_cast
  ring

theorem coderivationSquare_eq_zero (m : ℕ) (s : Kernel fields m) :
    coderivationSquare bracket m s = 0 := by
  have hB : ∀ k, 3 ≤ k → bracket k = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rfl
  have hzero : ∀ (k l : ℕ) (t : Kernel fields (k + l)), (k = 0 ∨ 3 ≤ k ∨ 2 ≤ l) →
      bracket (1 + l) (applyFirst (bracket k) t) = 0 := by
    rintro k l t (rfl | h | h)
    · exact (congrArg (bracket (1 + l)) (applyFirst_zero_op (k := 0) t)).trans
        (bracket_apply_zero _)
    · rw [hB k h, applyFirst_zero_op, bracket_apply_zero]
    · rw [hB _ (by omega)]; rfl
  funext x a
  simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
  rcases m with _ | _ | _ | _ | m
  · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      rw [hzero _ _ _ (Or.inl (by omega))]; rfl
  · rw [Finset.sum_eq_single ⟨(1, 0), by decide⟩ (fun p _ hp => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      have h1 : p.1.1 ≠ 1 := fun h => hp (Subtype.ext (Prod.ext h (by simpa [h] using this)))
      rw [hzero _ _ _ (Or.inl (by omega))]; rfl) (fun h => absurd (Finset.mem_univ _) h)]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [bracket_one_one]
    simp [squareCoeff_eq_zero]
  · rw [show (Finset.univ : Finset (antidiagonal (0 + 1 + 1))) =
      {⟨(0, 2), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(1, 1), by decide⟩} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_eq_zero (fun π _ => by rw [hzero _ _ _ (Or.inl rfl)]; rfl), zero_add]
    refine (coderivationSquare_two s x a).trans ?_
    simp [derivationCoeff_eq_zero]
  · rw [Finset.sum_eq_single ⟨(2, 1), by decide⟩ (fun p _ hp => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      have h1 : p.1.1 ≠ 2 := fun h => hp (Subtype.ext (Prod.ext h (show p.1.2 = 1 by omega)))
      rw [hzero _ _ _ (by omega)]; rfl) (fun h => absurd (Finset.mem_univ _) h)]
    refine (coderivationSquare_three s x a).trans ?_
    simp [jacobiCoeff_eq_zero]
  · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      rw [hzero _ _ _ (by omega)]; rfl

/-- The pairing of `h` with `h*` and of `1` with `ε`. -/
def pairingCoeff (a b : Fin 8) : ℤ :=
  match (a : ℕ), (b : ℕ) with
  | 0, 6 => 1 | 1, 7 => 1 | 2, 4 => 1 | 3, 5 => 1
  | 4, 2 => -1 | 5, 3 => -1 | 6, 0 => -1 | 7, 1 => -1
  | _, _ => 0

/-- The parity of a field. -/
def fieldSign (a : Fin 8) : ℤ := if Odd (deg a) then -1 else 1

theorem neg_one_zpow_fieldSign (a : Fin 8) : (-1 : ℝ) ^ deg a = (fieldSign a : ℝ) := by
  rcases Int.even_or_odd (deg a) with h | h
  · rw [h.neg_one_zpow, fieldSign, if_neg (Int.not_odd_iff_even.2 h)]; simp
  · rw [h.neg_one_zpow, fieldSign, if_pos h]; simp

/-- The fields with their pairing. -/
def paired : PairedBundle 0 (Space 0) where
  bundle := fields
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_space 0
  pairing _ := Matrix.of fun a b : Fin 8 => (pairingCoeff a b : ℝ)
  coevaluation _ := Matrix.of fun a b : Fin 8 => ((fieldSign a * pairingCoeff b a : ℤ) : ℝ)
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by
    have : ∀ a b, deg a + deg b ≠ 1 → pairingCoeff a b = 0 := by decide +kernel
    show (pairingCoeff a b : ℝ) = 0
    rw [this a b h, Int.cast_zero]
  pairing_swap _ a b := by
    have : ∀ a b, pairingCoeff b a = -(swapSign a b * pairingCoeff a b) := by decide +kernel
    show (pairingCoeff b a : ℝ) = -((-1 : ℝ) ^ (deg a * deg b) * (pairingCoeff a b : ℝ))
    rw [neg_one_zpow_deg, this a b]
    push_cast
    ring
  coevaluation_pairing _ a c := by
    have : ∀ a c : Fin 8, ∑ b : Fin 8, fieldSign a * (fieldSign a * pairingCoeff b a) *
        pairingCoeff b c = if a = c then 1 else 0 := by decide +kernel
    show ∑ b : Fin 8, (-1 : ℝ) ^ deg a * ((fieldSign a * pairingCoeff b a : ℤ) : ℝ) *
      (pairingCoeff b c : ℝ) = (1 : Matrix (Fin 8) (Fin 8) ℝ) a c
    rw [neg_one_zpow_fieldSign, Matrix.one_apply]
    exact_mod_cast this a c

/-- The Koszul sign over the integers. -/
def koszulInt {k : ℕ} (π : Equiv.Perm (Fin k)) (γ : Fin k → Fin 8) : ℤ :=
  ∏ i : Fin k, ∏ j : Fin k, if i < j ∧ π j < π i then swapSign (γ (π i)) (γ (π j)) else 1

theorem koszulSign_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (γ : Fin k → Fin 8) :
    koszulSign (E := fields) π γ = (koszulInt π γ : ℝ) := by
  rw [koszulInt, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact neg_one_zpow_deg _ _
  · simp

theorem sum_reindex {k : ℕ} (Φ : (Fin k → Fin 8) → ℤ) (π : Equiv.Perm (Fin k))
    (h : ∀ γ, Φ γ * koszulInt π γ = Φ (γ ∘ π)) (s : Kernel fields k) (y : Fin k → Space 0) :
    ∑ γ, (Φ γ : ℝ) * reindex π s y γ = ∑ γ, (Φ γ : ℝ) * s y γ := by
  refine Fintype.sum_equiv (π.arrowCongr (Equiv.refl (Fin 8))).symm _ _ fun γ => ?_
  show (Φ γ : ℝ) * (koszulSign (E := fields) π γ * s (y ∘ π) (γ ∘ π)) =
    (Φ ((π.arrowCongr (Equiv.refl (Fin 8))).symm γ) : ℝ) *
      s y ((π.arrowCongr (Equiv.refl (Fin 8))).symm γ)
  rw [show (π.arrowCongr (Equiv.refl (Fin 8))).symm γ = γ ∘ π from rfl, ← h γ, koszulSign_eq,
    show y ∘ π = y from Subsingleton.elim _ _]
  push_cast
  ring

theorem sum_word_pair (f : (Fin 2 → Fin 8) → ℝ) :
    ∑ u : Fin 8, ∑ v : Fin 8, f ![u, v] = ∑ γ, f γ := by
  rw [← Fintype.sum_prod_type' fun u v => f ![u, v]]
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 8)).symm _ _ fun p => rfl

theorem sum_word_triple (f : (Fin 3 → Fin 8) → ℝ) :
    ∑ u : Fin 8, ∑ v : Fin 8, ∑ w : Fin 8, f ![u, v, w] = ∑ γ, f γ := by
  rw [Finset.sum_congr rfl fun u _ => (Fintype.sum_prod_type' fun v w => f ![u, v, w]).symm]
  let e : Fin 8 × Fin 8 × Fin 8 ≃ (Fin 3 → Fin 8) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun γ => (γ 0, γ 1, γ 2)
      left_inv := fun p => rfl
      right_inv := fun γ => funext fun i => by fin_cases i <;> rfl }
  exact (Fintype.sum_prod_type' fun (u : Fin 8) (p : Fin 8 × Fin 8) => f ![u, p.1, p.2]).symm.trans
    (Fintype.sum_equiv e _ _ fun p => rfl)

theorem bracket_one_eq (s : Kernel fields 1) (x : Space 0) (a : Fin 8) :
    bracket 1 s x a = ∑ b : Fin 8, (linearCoeff a b : ℝ) * s (fun _ => x) fun _ => b := rfl

theorem bracket_reindex (k : ℕ) (π : Equiv.Perm (Fin k)) (s : Kernel fields k) :
    bracket k (reindex π s) = bracket k s := by
  rcases k with _ | _ | _ | k
  · rfl
  · obtain rfl : π = 1 := Equiv.ext fun i => Fin.ext (by omega)
    rw [FunctionalTests.reindex_one]
  · have : ∀ (π : Equiv.Perm (Fin 2)) (a : Fin 8) (γ : Fin 2 → Fin 8),
        binaryCoeff a (γ 0) (γ 1) * koszulInt π γ =
          binaryCoeff a ((γ ∘ π) 0) ((γ ∘ π) 1) := by decide +kernel
    funext x a
    exact ((sum_word_pair fun γ =>
        (binaryCoeff a (γ 0) (γ 1) : ℝ) * reindex π s (fun _ => x) γ).trans
      (sum_reindex (fun γ => binaryCoeff a (γ 0) (γ 1)) π (this π a) s _)).trans
      (sum_word_pair fun γ => (binaryCoeff a (γ 0) (γ 1) : ℝ) * s (fun _ => x) γ).symm
  · rfl

theorem isPolyDifferentialOperator_bracket (k : ℕ) : IsPolyDifferentialOperator (bracket k) := by
  have hc : ∀ {V W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V → (Fin k → Space 0) → W)
      (u : V), ContMDiff (powModel 0 k) 𝓘(ℝ, W) ∞ (A u) := fun A u => by
    rw [show A u = fun _ => A u (fun _ => 0) from funext fun y => by rw [const_point y]]
    exact contMDiff_const
  let D : Kernel fields k → (Fin k → Space 0) → Fin 8 → ℝ := fun s y a =>
    bracket k (fun _ => s y) 0 a
  refine HasFiniteOrder.isPolyDifferentialOperator ⟨D,
    ⟨0, fun u _ => hc D u, fun u v _ _ => ?_, fun c u _ => ?_, fun fs hl _ u _ => ?_⟩,
    fun s _ x => ?_⟩
  · funext y a
    rcases k with _ | _ | _ | k <;> simp [D, bracket, mul_add, Finset.sum_add_distrib]
  · funext y a
    rcases k with _ | _ | _ | k <;> simp [D, bracket, Finset.mul_sum, mul_left_comm]
  · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext y a
    rcases k with _ | _ | _ | k <;>
      simp [D, bracket, iteratedCommutator, commutator, Finset.mul_sum, mul_left_comm]
  · funext a
    rcases k with _ | _ | _ | k <;> rfl

theorem isEllipticComplex_bracket : IsEllipticComplex (bracket 1).toFieldOp where
  isFieldOperator := by
    refine ⟨⟨0, ⟨fun u _ => ?_, fun u v _ _ => ?_, fun c u _ => ?_, fun fs hl _ u _ => ?_⟩⟩,
      fun u _ => ?_, fun u _ => ?_, fun u _ a x h => ?_⟩
    · rw [show (bracket 1).toFieldOp u = fun _ => (bracket 1).toFieldOp u 0 from
        funext fun x => by rw [Subsingleton.elim x 0]]
      exact contMDiff_const
    · funext x a
      simp [MultiOp.toFieldOp, bracket, mul_add, Finset.sum_add_distrib]
    · funext x a
      simp [MultiOp.toFieldOp, bracket, Finset.mul_sum, mul_left_comm]
    · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      funext x a
      simp [MultiOp.toFieldOp, bracket, iteratedCommutator, commutator, Finset.mul_sum,
        mul_left_comm]
    · rw [show fields.projectField u = u from funext fun x => Matrix.one_mulVec _]
    · exact funext fun x => Matrix.one_mulVec _
    · show ∑ b : Fin 8, (linearCoeff a b : ℝ) * u x b = 0
      refine Finset.sum_eq_zero fun b _ => ?_
      have key : ∀ a b : Fin 8, linearCoeff a b ≠ 0 → deg b + 1 = deg a := by decide +kernel
      by_cases hb : linearCoeff a b = 0
      · simp [hb]
      · exact mul_eq_zero_of_right _ (h x b (key a b hb))
  apply_apply u _ := by
    funext x a
    show ∑ b : Fin 8, (linearCoeff a b : ℝ) * ∑ c : Fin 8, (linearCoeff b c : ℝ) * u x c = 0
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_mul]
    refine mul_eq_zero_of_left ?_ _
    exact_mod_cast squareCoeff_eq_zero a c
  exists_orders := by
    refine ⟨fun _ => 0, fun p => ⟨fun u _ => ?_, fun u v _ _ => ?_, fun c u _ => ?_,
      fun fs hl _ u _ => ?_⟩, fun x f _ hf => absurd ?_ hf⟩
    · rw [show (bracket 1).toFieldOp.onDegree p u = fun _ => (bracket 1).toFieldOp.onDegree p u 0
        from funext fun x => by rw [Subsingleton.elim x 0]]
      exact contMDiff_const
    · funext x a
      simp [FieldOp.onDegree, MultiOp.toFieldOp, bracket, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    · funext x a
      simp [FieldOp.onDegree, MultiOp.toFieldOp, bracket, Finset.mul_sum, mul_left_comm]
    · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      funext x a
      simp [FieldOp.onDegree, MultiOp.toFieldOp, bracket, iteratedCommutator, commutator,
        Finset.mul_sum, mul_left_comm]
    · refine ContinuousLinearMap.ext fun (v : Space 0) => ?_
      rw [Subsingleton.elim v 0]
      exact map_zero _

/-- The coefficient of a word in the pairing with a bracket of one argument. -/
def pairingOne (γ : Fin 2 → Fin 8) : ℤ :=
  ∑ a : Fin 8, pairingCoeff a (γ 1) * linearCoeff a (γ 0)

/-- The coefficient of a word in the pairing with a bracket of two arguments. -/
def pairingTwo (γ : Fin 3 → Fin 8) : ℤ :=
  ∑ a : Fin 8, pairingCoeff a (γ 2) * binaryCoeff a (γ 0) (γ 1)

theorem isSymmetric_pairing (k : ℕ) :
    IsSymmetric (pairingFunctional volume paired.pairing (bracket k : MultiOp fields k)) := by
  intro π s _
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∑ a : Fin 8, ∑ b : Fin 8, (pairingCoeff a b : ℝ) * _ =
    ∑ a : Fin 8, ∑ b : Fin 8, (pairingCoeff a b : ℝ) * _
  rcases k with _ | _ | _ | k
  · rfl
  · have h : ∀ t : Kernel fields 2, ∑ a : Fin 8, ∑ b : Fin 8, (pairingCoeff a b : ℝ) *
        applyFirst (bracket 1) (l := 1) t (fun _ => x) (Fin.append ![a] ![b]) =
          ∑ γ, (pairingOne γ : ℝ) * t (fun _ => 0) γ := fun t => by
      rw [← sum_word_pair, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [applyFirst, bracket, pairingOne, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc]
      exact congrArg _ (congrArg _ (congrArg₂ t (const_point _)
        (funext fun i => by fin_cases i <;> rfl)))
    have key : ∀ (π : Equiv.Perm (Fin 2)) γ, pairingOne γ * koszulInt π γ = pairingOne (γ ∘ π) := by
      decide +kernel
    exact ((h _).trans (sum_reindex pairingOne π (key π) s _)).trans (h s).symm
  · have h : ∀ t : Kernel fields 3, ∑ a : Fin 8, ∑ b : Fin 8, (pairingCoeff a b : ℝ) *
        applyFirst (bracket 2) (l := 1) t (fun _ => x) (Fin.append ![a] ![b]) =
          ∑ γ, (pairingTwo γ : ℝ) * t (fun _ => 0) γ := fun t => by
      rw [← sum_word_triple]
      simp only [applyFirst, bracket, pairingTwo, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc]
      exact congrArg _ (congrArg _ (congrArg₂ t (const_point _)
        (funext fun i => by fin_cases i <;> rfl)))
    have key : ∀ (π : Equiv.Perm (Fin 3)) γ, pairingTwo γ * koszulInt π γ = pairingTwo (γ ∘ π) := by
      decide +kernel
    exact ((h _).trans (sum_reindex pairingTwo π (key π) s _)).trans (h s).symm
  · rfl

/-- The theory: `h ⊕ h*[-4]` with coefficients in `ℝ[ε]`, `d ε = 1`. -/
def theory : LInfinityTheory 0 (Space 0) where
  toPairedBundle := paired
  bracket := bracket
  bracket_zero := rfl
  isPolyDifferentialOperator := isPolyDifferentialOperator_bracket
  bracket_projectKernel k s _ := by
    exact congrArg (bracket k) (projectKernel_trivialBundle (deg := deg) s)
  projectField_bracket k s _ := funext fun x => Matrix.one_mulVec _
  bracket_eq_zero k s _ x a h := by
    rcases k with _ | _ | _ | k
    · rfl
    · refine Finset.sum_eq_zero fun b _ => ?_
      have key : ∀ a b : Fin 8, linearCoeff a b ≠ 0 → deg b + 1 = deg a := by decide +kernel
      by_cases hb : linearCoeff a b = 0
      · simp [hb]
      · refine mul_eq_zero_of_right _ (h _ _ ?_)
        show ∑ i : Fin 1, deg b + 1 = deg a
        simpa using key a b hb
    · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have key : ∀ a b c : Fin 8, binaryCoeff a b c ≠ 0 → deg b + deg c + 1 = deg a := by
        decide +kernel
      by_cases hb : binaryCoeff a b c = 0
      · simp [hb]
      · refine mul_eq_zero_of_right _ (h _ _ ?_)
        show ∑ i : Fin 2, deg (![b, c] i) + 1 = deg a
        simpa [Fin.sum_univ_two] using key a b c hb
    · rfl
  bracket_reindex k π s _ := bracket_reindex k π s
  coderivationSquare_eq_zero m s _ := coderivationSquare_eq_zero m s
  isEllipticComplex := isEllipticComplex_bracket
  isSymmetric_pairing := isSymmetric_pairing

/-- The array of the word `x y x`. -/
def wordXYX : Kernel fields (2 + 1) := fun _ γ => if γ = ![0, 1, 0] then 1 else 0

/-- The binary brackets compose: `[[x, y], x]` is not zero, though the sum
over shuffles vanishes. -/
theorem composite_ne_zero :
    theory.bracket (1 + 1) (applyFirst (bracket 2) wordXYX) 0 (1 : Fin 8) = -1 ∧
      coderivationSquare theory.bracket 3 wordXYX = 0 := by
  refine ⟨?_, coderivationSquare_eq_zero 3 _⟩
  refine (bracket_two_two wordXYX 0 1).trans ?_
  simp [Fin.sum_univ_eight, wordXYX, binaryCoeff, funext_iff, Fin.forall_fin_succ]

/-- There is a theory with these fields and brackets. -/
theorem exists_theory_bracket :
    ∃ T : LInfinityTheory 0 (Space 0), T.bundle = fields ∧ HEq T.bracket bracket :=
  ⟨theory, rfl, HEq.rfl⟩

end PointBF

/-- The brackets are operators on sections of the bundle of fields: the arguments and the value may
be projected to it. -/
theorem projectField_bracket_projectKernel {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (T : LInfinityTheory n M) {k : ℕ}
    {s : Kernel T.bundle k} (hs : IsSmoothKernel s) :
    T.bundle.projectField (T.bracket k (T.bundle.projectKernel s)) = T.bracket k s := by
  rw [T.bracket_projectKernel k s hs, T.projectField_bracket k s hs]

section Source

open PointModel

/-- Two scalars at a point and their antifields. -/
abbrev scalarPair : PairedBundle 0 Pt where
  bundle := bundle ![0, 0, 1, 1]
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_volume
  pairing _ := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
  coevaluation _ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by fin_cases a <;> fin_cases b <;> simp at h ⊢
  pairing_swap _ a b := by fin_cases a <;> fin_cases b <;> simp
  coevaluation_pairing _ a c := by fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four]

/-- The square of the first scalar in the equation of motion of the second. -/
def squareSource : (k : ℕ) → MultiOp scalarPair.bundle k
  | 2 => fun s x a => if a = (3 : Fin 4) then s (fun _ => x) fun _ => (0 : Fin 4) else 0
  | _ => 0

/-- The square of one scalar in the equation of motion of another, and of none in its own, comes
from no action: the binary bracket is not invariant. -/
theorem not_exists_theory_squareSource :
    ¬∃ T : LInfinityTheory 0 Pt, T.toPairedBundle = scalarPair ∧
      HEq T.bracket squareSource := by
  rintro ⟨T, hP, hB⟩
  have h := T.isSymmetric_pairing 2 (Equiv.swap 1 2)
  obtain ⟨P, B⟩ := T
  dsimp only at hP hB
  subst hP
  obtain rfl := eq_of_heq hB
  have key : ∀ s : Kernel scalarPair.bundle 3,
      pairingFunctional scalarPair.density scalarPair.pairing (squareSource 2) s =
        s (fun _ => 0) ![(0 : Fin 4), 0, 1] := by
    intro s
    have h0 : ∀ a b : Fin 4, Fin.append ![a] ![b] (0 : Fin 2) = a := fun _ _ => rfl
    rw [pairingFunctional, integral_point]
    simp [Fin.sum_univ_four, applyFirst, squareSource, h0]
    exact congrArg₂ s (Subsingleton.elim _ _) (funext fun i => by fin_cases i <;> rfl)
  have h1 := h (fun _ β => if β = ![(0 : Fin 4), 0, 1] then (1 : ℝ) else 0) (isTestKernel _)
  have hπ : ![(0 : Fin 4), 0, 1] ∘ Equiv.swap (1 : Fin 3) 2 ≠ ![0, 0, 1] := by decide
  simp [key, reindex, hπ] at h1

end Source

end

end BVTheory.LInfinityTests
