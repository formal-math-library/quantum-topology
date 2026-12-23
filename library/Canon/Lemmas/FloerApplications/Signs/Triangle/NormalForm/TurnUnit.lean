/-
The signs of the turns of a system of orientations that is multiplicative under gluing.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnConstant

/-!
# The signs of the turns

A system of orientations that the three gluings multiply with the sign one is carried by a turn to
itself times one sign, the same for all ends.  It is multiplicative in the turn and depends on the
limits of the turn alone, so that a turn with the sign one has it with all multiples.

## Main definitions

* `FarFloer.Signs.IsTurnSign`: the sign of a turn.

## Main results

* `FarFloer.Signs.IsExactTurn.exists_isTurnSign`: exact turns have one.
* `FarFloer.Signs.IsTurnSign.add`, `FarFloer.Signs.IsTurnSign.of_limits`: its rules.
* `FarFloer.Signs.IsTurnSign.turn_eq`: the law of invariance for all multiples.
-/

open scoped Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {φ φ' : ℝ × ℝ → ℝ} {l m r l' m' r' : ℤ × ℤ} {x y z x' y' z' η η' : ℤ}

/-- `η` is the sign by which the turn by `φ` multiplies the orientations, for all ends, the ends
being shifted by `x`, `y` and `z`. -/
def IsTurnSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (φ : ℝ × ℝ → ℝ) (x y z η : ℤ) : Prop :=
  ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
    ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
      sgn (shiftEnd x a) (shiftEnd y b) (shiftEnd z c) (phasePotential φ 1 S)
          (changeBorder (phaseField φ 1) (phaseField φ (-1)) f) = η * sgn a b c S f

/-- Turns by functions with the same fields agree. -/
theorem phaseField_add_int (φ : ℝ × ℝ → ℝ) (n k : ℤ) :
    (phaseField (fun p => φ p + n) k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = phaseField φ k := by
  funext p
  rw [show (fun p => φ p + (n : ℝ)) = fun p => φ p + (fun _ => (n : ℝ)) p from rfl, phaseField_add,
    phaseField_eq_one (φ := fun _ => (n : ℝ)) ⟨n, rfl⟩, mul_one]

/-- The turn by zero changes nothing. -/
theorem phasePotential_zero (k : ℤ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) : phasePotential (fun _ => (0 : ℝ)) k S p = S p := by
  rw [phasePotential_eq contDiffOn_const k hp, phaseField_eq_one ⟨0, by simp⟩,
    phaseField_eq_one ⟨0, by simp⟩]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [phaseRate, scaleBy_mulI_apply, Complex.ext_iff]

/-- A turn sign is a sign. -/
theorem IsTurnSign.eq_one_or (h : IsTurnSign sgn φ x y z η) (hφ : IsTurnPhase φ l m r)
    (hl : l.1 = x) (hm : m.1 = y) (hr : r.1 = z) (hsgn : IsTriangleModelSigns sgn) :
    η = 1 ∨ η = -1 := by
  have ho := isGeneric_halfPi (d := d)
  obtain ⟨R, S, hS, -⟩ :=
    exists_static_trianglePotential (fun _ : Fin d => Real.pi / 2) (fun _ => Real.pi / 2)
      fun _ => Real.pi / 2
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ho ho ho hS
  have hP := hφ.isTrianglePotential (k := 1) hS
  simp only [one_mul, hl, hm, hr] at hP
  have h₁ := (hsgn _ _ _ (ho.shiftEnd x) (ho.shiftEnd y) (ho.shiftEnd z)).eq_one_or _ _ hP
    ((hφ.change 1).isFraming (hφ.intertwines hS ho ho ho) hf)
  have e := h _ _ _ ho ho ho S f hS hf
  rcases (hsgn _ _ _ ho ho ho).eq_one_or _ _ hS hf with h₂ | h₂ <;>
    · rw [h₂] at e
      rcases h₁ with h₁ | h₁ <;> rw [show changeBorder (phaseField φ 1) (phaseField φ (-1)) f =
        f.transport (hφ.change 1).out (hφ.change 1).back from rfl, h₁] at e <;> omega

/-- Composed turns multiply the signs. -/
theorem IsTurnSign.add (h : IsTurnSign sgn φ x y z η) (h' : IsTurnSign sgn φ' x' y' z' η')
    (hφ : IsTurnPhase φ l m r) (hφ' : IsTurnPhase φ' l' m' r')
    (hl : l.1 = x) (hm : m.1 = y) (hr : r.1 = z) (hl' : l'.1 = x') (hm' : m'.1 = y')
    (hr' : r'.1 = z') (hsgn : IsTriangleModelSigns sgn) :
    IsTurnSign sgn (fun p => φ p + φ' p) (x + x') (y + y') (z + z') (η' * η) := by
  intro a b c ha hb hc S f hS hf
  have hP := hφ.isTrianglePotential (k := 1) hS
  simp only [one_mul, hl, hm, hr] at hP
  have hF : IsTriangleFraming (changeBorder (phaseField φ 1) (phaseField φ (-1)) f)
      (phasePotential φ 1 S) := (hφ.change 1).isFraming (hφ.intertwines hS ha hb hc) hf
  have hQ := hφ'.isTrianglePotential (k := 1) hP
  simp only [one_mul, hl', hm', hr'] at hQ
  have hG : IsTriangleFraming (changeBorder (phaseField φ' 1) (phaseField φ' (-1))
      (changeBorder (phaseField φ 1) (phaseField φ (-1)) f))
      (phasePotential φ' 1 (phasePotential φ 1 S)) :=
    (hφ'.change 1).isFraming (hφ'.intertwines hP (ha.shiftEnd x) (hb.shiftEnd y) (hc.shiftEnd z)) hF
  have e := h' _ _ _ (ha.shiftEnd x) (hb.shiftEnd y) (hc.shiftEnd z) _ _ hP hF
  rw [h a b c ha hb hc S f hS hf, shiftEnd_add, shiftEnd_add, shiftEnd_add, add_comm x',
    add_comm y', add_comm z', ← mul_assoc] at e
  rw [← e]
  have hb' : changeBorder (phaseField (fun p => φ p + φ' p) 1)
      (phaseField (fun p => φ p + φ' p) (-1)) f = changeBorder (phaseField φ' 1)
        (phaseField φ' (-1)) (changeBorder (phaseField φ 1) (phaseField φ (-1)) f) := by
    obtain ⟨n, n', ψ, Q, M⟩ := f
    refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) ?_ ?_
    · funext j p
      simp only [fieldMul_apply]
      rw [show (fun q => φ q + φ' q) = fun q => φ' q + φ q from funext fun q => add_comm _ _,
        phaseField_add]
      rfl
    · funext u
      refine congrArg Q (funext fun p => ?_)
      simp only [fieldMul_apply, phaseField_add]
      rfl
  rw [hb']
  simp only [shiftEnd_add] at hQ
  rw [add_comm x', add_comm y', add_comm z'] at hQ
  exact (hsgn _ _ _ (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _)).congr (ha.shiftEnd _)
    (hb.shiftEnd _) (hc.shiftEnd _) hQ
    (fun p hp => phasePotential_add hφ.contDiffOn hφ'.contDiffOn 1 hp S) hG

/-- The sign depends on the limits alone. -/
theorem IsTurnSign.of_limits (h : IsTurnSign sgn φ x y z η) (hφ : IsTurnPhase φ l m r)
    (hφ' : IsTurnPhase φ' l m r) (hl : l.1 = x) (hm : m.1 = y) (hr : r.1 = z)
    (hsgn : IsTriangleModelSigns sgn) : IsTurnSign sgn φ' x y z η := by
  intro a b c ha hb hc S f hS hf
  rw [← h a b c ha hb hc S f hS hf]
  refine hφ.sign_eq hφ' (k := 1) ha hb hc ?_ hS hf
  simp only [one_mul, hl, hm, hr]
  exact hsgn _ _ _ (ha.shiftEnd x) (hb.shiftEnd y) (hc.shiftEnd z)

/-- A whole number may be added to the function. -/
theorem IsTurnSign.add_int (h : IsTurnSign sgn φ x y z η) (n : ℤ) :
    IsTurnSign sgn (fun p => φ p + n) x y z η := by
  intro a b c ha hb hc S f hS hf
  have e : phasePotential (fun p => φ p + (n : ℝ)) 1 S = phasePotential φ 1 S := by
    funext p
    simp only [phasePotential, phaseField_add_int]
  rw [e, phaseField_add_int, phaseField_add_int]
  exact h a b c ha hb hc S f hS hf

/-- The turn by zero has the sign one. -/
theorem isTurnSign_zero (hsgn : IsTriangleModelSigns sgn) :
    IsTurnSign sgn (fun _ => (0 : ℝ)) 0 0 0 1 := by
  intro a b c ha hb hc S f hS hf
  rw [shiftEnd_zero, shiftEnd_zero, shiftEnd_zero, one_mul,
    (hsgn a b c ha hb hc).congr ha hb hc hS (fun p hp => phasePotential_zero 1 S hp)]
  all_goals
    obtain ⟨n, n', ψ, Q, M⟩ := f
    simp only [changeBorder, Border.transport, fieldMul, phaseField_eq_one (φ := fun _ => (0 : ℝ))
      ⟨0, by simp⟩]
  exacts [rfl, hf]

/-- The opposite turn has the same sign. -/
theorem IsTurnSign.neg (h : IsTurnSign sgn φ x y z η)
    (h' : IsTurnSign sgn (fun p => -φ p) (-x) (-y) (-z) η') (hφ : IsTurnPhase φ l m r)
    (hl : l.1 = x) (hm : m.1 = y) (hr : r.1 = z) (hsgn : IsTriangleModelSigns sgn) : η' = η := by
  have hn : IsTurnPhase (fun p => -φ p) (-l) (-m) (-r) := by
    simpa using hφ.combination hφ (-1) 0
  have hsum := h.add h' hφ hn hl hm hr (by simp [hl]) (by simp [hm]) (by simp [hr]) hsgn
  have ho := isGeneric_halfPi (d := d)
  obtain ⟨R, S, hS, -⟩ :=
    exists_static_trianglePotential (fun _ : Fin d => Real.pi / 2) (fun _ => Real.pi / 2)
      fun _ => Real.pi / 2
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ho ho ho hS
  have e := hsum _ _ _ ho ho ho S f hS hf
  have e₀ := isTurnSign_zero hsgn _ _ _ ho ho ho S f hS hf
  simp only [add_neg_cancel] at e
  rw [e₀] at e
  rcases h.eq_one_or hφ hl hm hr hsgn with rfl | rfl <;>
    rcases h'.eq_one_or hn (by simp [hl]) (by simp [hm]) (by simp [hr]) hsgn with rfl | rfl <;>
    rcases (hsgn _ _ _ ho ho ho).eq_one_or _ _ hS hf with he | he <;> rw [he] at e <;>
    omega

/-- **Exact turns have one sign.**  Orientations that the three gluings multiply with the sign
one, for a system on the strip that the turns keep, are turned to themselves times one sign. -/
theorem IsExactTurn.exists_isTurnSign {R : ℝ} (h : IsExactTurn φ l m r R)
    {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hs : IsSignSystem s)
    (hsgn : IsTriangleModelSigns sgn)
    (hin : ∀ a' a b c, IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      IsIncomingSign a' a b c (s a' a) (sgn a b c) (sgn a' b c) 1)
    (hout : ∀ a b c c', IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric c' →
      IsOutgoingSign a b c c' (sgn a b c) (s c c') (sgn a b c') 1)
    (hcor : ∀ b' b a c, IsGeneric b' → IsGeneric b → IsGeneric a → IsGeneric c →
      IsCornerSign b' b a c (s b' b) (sgn a b c) (sgn a b' c) 1) :
    ∃ η : ℤ, IsTurnSign sgn φ l.1 m.1 r.1 η := by
  have hturn : ∀ (n : ℤ) a' a, IsGeneric a' → IsGeneric a → ∀ (S) (f : StripBorder d),
      IsPotential a' a S → IsModelFraming f S →
        s (shiftEnd (1 * n) a') (shiftEnd (1 * n) a) (turnPotential (1 * n) S)
          (f.transport (turnSection (1 * n)) (turnSection (-(1 * n)))) = s a' a S f :=
    fun n a' a ha' ha S f => hs.turn a' a ha' ha S f _
  choose! η hη using fun a b c (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) =>
    show ∃ η : ℤ, ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
        sgn (shiftEnd (1 * l.1) a) (shiftEnd (1 * m.1) b) (shiftEnd (1 * r.1) c)
          (phasePotential φ 1 S) (changeBorder (phaseField φ 1) (phaseField φ (-1)) f) =
            η * sgn a b c S f by
      obtain ⟨η, -, hη⟩ := (hsgn a b c ha hb hc).exists_eq_mul ha hb hc
        (h.toIsTurnPhase.isModelSign (k := 1) ha hb hc
          (hsgn _ _ _ (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _)))
      exact ⟨η, hη⟩
  have hM : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      IsTriangleModelSign (shiftEnd (1 * l.1) a) (shiftEnd (1 * m.1) b) (shiftEnd (1 * r.1) c)
        (sgn (shiftEnd (1 * l.1) a) (shiftEnd (1 * m.1) b) (shiftEnd (1 * r.1) c)) :=
    fun a b c ha hb hc => hsgn _ _ _ (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _)
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  refine ⟨η o o o, fun a b c ha hb hc S f hS hf => ?_⟩
  have e₁ : η o o c = η o o o := by
    have e := h.mul_outgoingSign (k := 1) ho ho ho hc ((hs.isModelSign o c ho hc))
      (hturn r.1 o c ho hc) (hsgn o o o ho ho ho) (hM o o o ho ho ho) (hM o o c ho ho hc)
      (hout o o o c ho ho ho hc) (hout _ _ _ _ (ho.shiftEnd _) (ho.shiftEnd _) (ho.shiftEnd _)
        (hc.shiftEnd _)) (hη o o o ho ho ho) (hη o o c ho ho hc)
    simpa using e
  have e₂ : η o b c = η o o c := by
    have e := h.mul_cornerSign (k := 1) hb ho ho hc (hs.isModelSign b o hb ho)
      (hturn m.1 b o hb ho) (hsgn o o c ho ho hc) (hM o o c ho ho hc) (hM o b c ho hb hc)
      (hcor b o o c hb ho ho hc) (hcor _ _ _ _ (hb.shiftEnd _) (ho.shiftEnd _) (ho.shiftEnd _)
        (hc.shiftEnd _)) (hη o o c ho ho hc) (hη o b c ho hb hc)
    simpa using e
  have e₃ : η a b c = η o b c := by
    have e := h.mul_incomingSign (k := 1) ha ho hb hc (hs.isModelSign a o ha ho)
      (hturn l.1 a o ha ho) (hsgn o b c ho hb hc) (hM o b c ho hb hc) (hM a b c ha hb hc)
      (hin a o b c ha ho hb hc) (hin _ _ _ _ (ha.shiftEnd _) (ho.shiftEnd _) (hb.shiftEnd _)
        (hc.shiftEnd _)) (hη o b c ho hb hc) (hη a b c ha hb hc)
    simpa using e
  have e := hη a b c ha hb hc S f hS hf
  rw [e₃, e₂, e₁] at e
  simpa using e

/-- **Invariance under all multiples.**  A turn with the sign one has it with every multiple. -/
theorem IsTurnSign.turn_eq (h : IsTurnSign sgn φ x y z 1) (hφ : IsTurnPhase φ l m r)
    (hl : l.1 = x) (hm : m.1 = y) (hr : r.1 = z) (hsgn : IsTriangleModelSigns sgn)
    (hneg : ∃ η, IsTurnSign sgn (fun p => -φ p) (-x) (-y) (-z) η) (k : ℤ) {a b c : Fin d → ℝ}
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
    (hS : IsTrianglePotential a b c S) (hf : IsTriangleFraming f S) :
    sgn (shiftEnd (k * x) a) (shiftEnd (k * y) b) (shiftEnd (k * z) c) (phasePotential φ k S)
      (f.transport (fieldMul (phaseField φ (-k))) (fieldMul (phaseField φ k))) = sgn a b c S f := by
  have hn : IsTurnPhase (fun p => -φ p) (-l) (-m) (-r) := by
    simpa using hφ.combination hφ (-1) 0
  have hneg' : IsTurnSign sgn (fun p => -φ p) (-x) (-y) (-z) 1 := by
    obtain ⟨η, hη⟩ := hneg
    rwa [h.neg hη hφ hl hm hr hsgn] at hη
  have key : ∀ n : ℤ, IsTurnPhase (fun p => n * φ p) (n • l) (n • m) (n • r) ∧
      IsTurnSign sgn (fun p => n * φ p) (n * x) (n * y) (n * z) 1 := by
    intro n
    refine ⟨by simpa using hφ.combination hφ n 0, ?_⟩
    induction n using Int.induction_on with
    | zero => simpa using isTurnSign_zero hsgn
    | succ n ih =>
      have hp : IsTurnPhase (fun p => ((n : ℤ) : ℝ) * φ p) ((n : ℤ) • l) ((n : ℤ) • m)
          ((n : ℤ) • r) := by simpa using hφ.combination hφ n 0
      have e := ih.add h hp hφ (by simp [hl]) (by simp [hm]) (by simp [hr]) hl hm hr hsgn
      rw [one_mul] at e
      convert e using 1
      · funext p; push_cast; ring
      all_goals ring
    | pred n ih =>
      have hp : IsTurnPhase (fun p => ((-n : ℤ) : ℝ) * φ p) ((-n : ℤ) • l) ((-n : ℤ) • m)
          ((-n : ℤ) • r) := by simpa using hφ.combination hφ (-n) 0
      have e := ih.add hneg' hp hn (by simp [hl]) (by simp [hm]) (by simp [hr]) (by simp [hl])
        (by simp [hm]) (by simp [hr]) hsgn
      rw [one_mul] at e
      convert e using 1
      · funext p; push_cast; ring
      all_goals ring
  have e := (key k).2 a b c ha hb hc S f hS hf
  rw [one_mul, ← phasePotential_smul, ← phaseField_smul] at e
  rw [show (phaseField (fun p => (k : ℝ) * φ p) (-1) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
    phaseField φ (-k) by
      rw [phaseField_smul φ (-k), phaseField_smul _ (-1)]
      simp] at e
  exact e

end FarFloer.Signs
