/-
Matrices of the arcs and of the runs on the ends of an arc system.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Strands

/-!
# Arcs and runs on ends

The short arcs are steps followed by the passage to the opposite end, and the sum of the runs of
whole turns, weighted by binomial coefficients of the depth, moves through them.  What is left
over of the composites of three short arcs telescopes.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.arcMatrix`: the arcs from lower to upper ends.
* `BorderedFloer.CurvePairing.ArcSystem.turnSum`: the weighted runs of whole turns.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.defect_eq`: what the runs leave over.
* `BorderedFloer.CurvePairing.ArcSystem.wrap_mul_cornerDefect_mul_wrap`: it telescopes.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveClassification Matrix

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The matrix of the passage to the opposite end. -/
abbrev oppMatrix : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  edgeMatrix fun e => some (B.oppEnd e, 1)

/-- An arc, from its lower to its upper end. -/
def arcStep (e : B.Arc × Bool) : Edge (B.Arc × Bool) n :=
  if e.2 then none else some ((e.1, true), (B.link e.1).1)

/-- An arc, from its upper to its lower end. -/
def arcBack (e : B.Arc × Bool) : Edge (B.Arc × Bool) n :=
  if e.2 then some ((e.1, false), ((B.link e.1)⁻¹).1) else none

/-- An arc between sides that are not neighbours, from its lower to its upper end. -/
def farStep (e : B.Arc × Bool) : Edge (B.Arc × Bool) n :=
  if B.endSideAt (e.1, true) = B.endSideAt (e.1, false) + 1 then none else B.arcStep e

/-- The matrix of the arcs. -/
abbrev arcMatrix : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  edgeMatrix B.arcStep

/-- The matrix of the arcs, backwards. -/
abbrev arcBackMatrix : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  edgeMatrix B.arcBack

/-- Forwards and backwards along the arcs is the identity. -/
theorem arcMatrix_anticomm :
    B.arcMatrix * B.arcBackMatrix + B.arcBackMatrix * B.arcMatrix = 1 := by
  refine edgeMatrix_anticomm fun ⟨p, b⟩ => ?_
  cases b
  · exact Or.inl ⟨by simp [arcStep, arcBack], by simp [arcBack]⟩
  · exact Or.inr ⟨by simp [arcStep, arcBack], by simp [arcStep]⟩

/-- The opposite of the opposite. -/
theorem oppMatrix_mul_self : B.oppMatrix * B.oppMatrix = 1 := by
  rw [edgeMatrix_mul]
  ext x y
  by_cases h : x.1 = y.1
  · obtain ⟨e, c⟩ := x
    obtain ⟨f, c'⟩ := y
    simp only at h
    subst h
    simp [edgeMatrix_apply, Edge.scale, oppEnd_oppEnd, Matrix.one_apply]
  · simp [edgeMatrix_apply, Edge.scale, oppEnd_oppEnd, Prod.ext_iff, Ne.symm h, h]

/-- A step and the passage to the opposite end lead along the arc. -/
theorem strandMatrix_mul_oppMatrix : B.strandMatrix * B.oppMatrix = edgeMatrix fun e =>
    if B.endSideAt (e.1, !e.2) = B.endSideAt e + 1 then some ((e.1, !e.2), B.transport e)
    else none := by
  rw [edgeMatrix_mul]
  congr 1
  funext e
  rw [strandStep]
  split_ifs
  · show some (B.oppEnd (B.oppEnd _), _ * (1 : Matrix (Fin n) (Fin n) (ZMod 2))) = _
    rw [oppEnd_oppEnd, Matrix.mul_one]
  · rfl

/-- Two steps cannot be taken along one arc. -/
theorem strand_opp_weight_strand (φ : ℕ → Fin 4 → ZMod 2) :
    B.strandMatrix * B.oppMatrix * B.weightMatrix φ * B.strandMatrix = 0 := by
  rw [strandMatrix_mul_oppMatrix, weightMatrix]
  ext x y
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Matrix.mul_diagonal]
  by_contra h
  obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  obtain ⟨M', hM'⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul h)
  split_ifs at hM with hx
  obtain ⟨hz, -⟩ := Prod.ext_iff.1 (Option.some.inj hM)
  have hs := (B.strandStep_eq_some hM').1
  rw [show z.1 = (x.1.1, !x.1.2) from hz.symm] at hs
  simp only [Bool.not_not, Prod.mk.eta] at hs
  revert hs hx
  generalize B.endSideAt (x.1.1, !x.1.2) = a
  generalize B.endSideAt x.1 = b
  revert a b; decide

/-- The ends that a step leaves from the top side. -/
def wrap : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  Matrix.diagonal fun x =>
    if B.endSideAt x.1 = 3 ∧ B.endSideAt (x.1.1, !x.1.2) = 0 then 1 else 0

/-- The same ends with their arcs turned. -/
def wrapBelow : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  Matrix.diagonal fun x =>
    if B.endSideAt x.1 = 0 ∧ B.endSideAt (x.1.1, !x.1.2) = 3 then 1 else 0

/-- The diagonal matrix of a set of ends. -/
theorem edgeMatrix_diagonal (P : B.Arc × Bool → Prop) [DecidablePred P] :
    (edgeMatrix fun e => if P e then some (e, (1 : Matrix (Fin n) (Fin n) (ZMod 2))) else none) =
      Matrix.diagonal fun x => if P x.1 then 1 else 0 := by
  ext ⟨e, c⟩ ⟨f, c'⟩
  rw [edgeMatrix_apply]
  by_cases hP : P e
  · by_cases hef : e = f
    · subst hef; simp [hP, Matrix.diagonal_apply, Matrix.one_apply]
    · simp [hP, hef, Ne.symm hef]
  · by_cases hef : e = f
    · subst hef; simp [hP, Matrix.diagonal_apply]
    · simp [hP, hef]

/-- A step, the opposite end and the arc. -/
theorem strand_opp_arc : B.strandMatrix * B.oppMatrix * B.arcMatrix = B.wrap := by
  rw [strandMatrix_mul_oppMatrix, edgeMatrix_mul, wrap, ← edgeMatrix_diagonal (P := fun e =>
    B.endSideAt e = 3 ∧ B.endSideAt (e.1, !e.2) = 0)]
  congr 1
  funext ⟨p, b⟩
  have hlt := B.endSideAt_lt p
  cases b
  · split_ifs with h h' <;> simp_all [arcStep]
  · by_cases h : B.endSideAt (p, false) = B.endSideAt (p, true) + 1
    · have h₃ : B.endSideAt (p, true) = 3 ∧ B.endSideAt (p, false) = 0 := by
        revert h hlt
        generalize B.endSideAt (p, true) = a
        generalize B.endSideAt (p, false) = c
        revert a c; decide
      simp [h₃, arcStep, transport]
    · have h₃ : ¬ (B.endSideAt (p, true) = 3 ∧ B.endSideAt (p, false) = 0) := fun h₃ =>
        h (by rw [h₃.1, h₃.2]; decide)
      simp [h, h₃]

/-- The arcs between neighbours and the others. -/
theorem arcMatrix_eq_add : B.arcMatrix =
    (B.weightMatrix fun _ s => if s = 3 then 0 else 1) * (B.strandMatrix * B.oppMatrix) +
      edgeMatrix B.farStep := by
  rw [strandMatrix_mul_oppMatrix]
  ext ⟨⟨p, b⟩, c⟩ y
  rw [Matrix.add_apply, weightMatrix, Matrix.diagonal_mul]
  simp only [edgeMatrix_apply]
  have hlt := B.endSideAt_lt p
  cases b
  · have h3 : B.endSideAt (p, false) ≠ 3 := fun h => absurd (h ▸ hlt) (by
      generalize B.endSideAt (p, true) = a; revert a; decide)
    by_cases h : B.endSideAt (p, true) = B.endSideAt (p, false) + 1 <;>
      simp [h, h3, farStep, arcStep, transport]
  · by_cases h : B.endSideAt (p, false) = B.endSideAt (p, true) + 1
    · have h₃ : B.endSideAt (p, true) = 3 := by
        revert h hlt
        generalize B.endSideAt (p, true) = a
        generalize B.endSideAt (p, false) = c
        revert a c; decide
      simp [h₃, farStep, arcStep]
    · simp [h, farStep, arcStep]

/-- An arc between sides that are not neighbours. -/
theorem farStep_eq_some {e f : B.Arc × Bool} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : B.farStep e = some (f, M)) :
    e.2 = false ∧ f = (e.1, true) ∧ B.endSideAt f ≠ B.endSideAt e + 1 ∧
      B.endSideAt e ≠ B.endSideAt f + 2 + 2 ∧ B.endSideAt e < B.endSideAt f := by
  obtain ⟨p, b⟩ := e
  cases b
  · rw [farStep, arcStep] at h
    split_ifs at h with h₁
    cases h
    exact ⟨rfl, rfl, h₁, fun h₂ => absurd (h₂ ▸ B.endSideAt_lt p) (by
      generalize B.endSideAt (p, true) = a; revert a; decide), B.endSideAt_lt p⟩
  · simp [farStep, arcStep] at h

/-- An end whose arc does not go up to it from the neighbour has an opposite of depth zero. -/
theorem depth_oppEnd {e : B.Arc × Bool} (h : B.endSideAt e ≠ B.endSideAt (e.1, !e.2) + 1) :
    B.depth (B.oppEnd e) = 0 := by
  refine B.depth_eq_zero fun w hw => h ?_
  simp only [nextEnd, Option.map_eq_some_iff] at hw
  obtain ⟨⟨g, M⟩, hg, hge⟩ := hw
  obtain ⟨hs, rfl, -⟩ := B.strandStep_eq_some hg
  obtain ⟨p, b⟩ := w
  have he : (p, !b) = e := by simpa [oppEnd_oppEnd] using congrArg B.oppEnd hge
  subst he
  simpa using hs

/-- A long arc leads next to depth zero. -/
theorem farStep_opp_weight (φ : ℕ → Fin 4 → ZMod 2) (hφ : ∀ s, φ 0 s = 0) :
    edgeMatrix B.farStep * B.oppMatrix * B.weightMatrix φ = 0 := by
  ext x y
  rw [weightMatrix, Matrix.mul_diagonal, edgeMatrix_mul]
  by_contra h
  obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (left_ne_zero_of_mul h)
  rcases hF : B.farStep x.1 with - | ⟨f, K⟩
  · simp [hF] at hM
  · obtain ⟨h₁, rfl, h₂, -, -⟩ := B.farStep_eq_some hF
    simp only [hF, Edge.comp_some, Edge.scale_some, Option.some.injEq, Prod.mk.injEq] at hM
    refine right_ne_zero_of_mul h ?_
    rw [← hM.1, B.depth_oppEnd, hφ]
    rcases hx : x.1 with ⟨p, b⟩
    rw [hx] at h₁ h₂
    subst h₁
    simpa using h₂

/-- Four steps raise the depth by one. -/
theorem strandMatrix_pow_four_mul (hB : B.IsAcyclic) (m : ℕ) (φ : ℕ → ZMod 2) :
    B.strandMatrix ^ (4 * m) * B.weightMatrix (fun d _ => φ d) =
      B.weightMatrix (fun d _ => φ (d + m)) * B.strandMatrix ^ (4 * m) := by
  induction m generalizing φ with
  | zero => simp
  | succ m ih =>
    have h4 : B.strandMatrix ^ 4 * B.weightMatrix (fun d _ => φ d) =
        B.weightMatrix (fun d _ => φ (d + 1)) * B.strandMatrix ^ 4 := by
      have h1 : ∀ ψ : ℕ → Fin 4 → ZMod 2, ∀ Z, B.strandMatrix * (B.weightMatrix ψ * Z) =
          B.weightMatrix (fun d s => ψ (d + if s = 3 then 1 else 0) (s - 1)) *
            (B.strandMatrix * Z) := fun ψ Z => by
        rw [← Matrix.mul_assoc, B.strandMatrix_mul_weightMatrix hB, Matrix.mul_assoc]
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc, h1,
        B.strandMatrix_mul_weightMatrix hB]
      congr 2
      funext d s
      have key : ∀ s : Fin 4, ((if s = 3 then 1 else 0) + ((if s - 1 = 3 then 1 else 0) +
          ((if s - 1 - 1 = 3 then 1 else 0) + if s - 1 - 1 - 1 = 3 then 1 else 0))) = 1 := by
        decide
      simp only [Nat.add_assoc, key s]
    rw [Nat.mul_succ, pow_add, Matrix.mul_assoc, h4, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_add]
    simp only [Nat.add_assoc]

/-- The weight of the runs of `l + 1` turns. -/
def turnWeight (l d : ℕ) : ZMod 2 :=
  ((d + l).choose (l + 1) : ℕ)

/-- The weighted runs of whole turns. -/
def turnSum : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  ∑ l ∈ Finset.range (Fintype.card (B.Arc × Bool)),
    B.weightMatrix (fun d _ => turnWeight l d) * B.strandMatrix ^ (4 * l + 4)

/-- The composite of three steps from the side two, at the opposite end. -/
def tripleStep : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  B.oppMatrix * (B.weightMatrix fun _ s => if s = 2 then 1 else 0) * B.strandMatrix ^ 3

/-- What is left over at the two outer sides. -/
def cornerDefect : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  B.tripleStep + B.tripleStep * B.turnSum + edgeMatrix B.farStep * B.turnSum +
    B.oppMatrix * B.turnSum * B.oppMatrix * B.arcMatrix

/-- The runs begin with a step. -/
theorem strand_opp_mul_turnSum :
    B.strandMatrix * B.oppMatrix * B.turnSum = 0 := by
  rw [turnSum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [show 4 * l + 4 = 4 * l + 3 + 1 from rfl, pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    B.strand_opp_weight_strand, Matrix.zero_mul]

/-- **What the runs leave over.** -/
theorem defect_eq (hB : B.IsAcyclic) :
    B.tripleStep * (1 + (B.turnSum + B.oppMatrix * B.turnSum * B.oppMatrix)) +
        B.arcMatrix * (B.turnSum + B.oppMatrix * B.turnSum * B.oppMatrix) +
        (B.turnSum + B.oppMatrix * B.turnSum * B.oppMatrix) * B.arcMatrix =
      B.cornerDefect + B.turnSum * edgeMatrix B.farStep := by
  have hGOH : B.strandMatrix * (B.oppMatrix * B.turnSum) = 0 := by
    rw [← Matrix.mul_assoc, B.strand_opp_mul_turnSum]
  have hFOH : edgeMatrix B.farStep * (B.oppMatrix * B.turnSum) = 0 := by
    rw [turnSum, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, B.farStep_opp_weight, Matrix.zero_mul]
    intro s
    simp [turnWeight]
  have hcomm : (B.weightMatrix fun _ s => if s = 3 then 0 else 1) * B.strandMatrix * B.turnSum =
      B.turnSum * ((B.weightMatrix fun _ s => if s = 3 then 0 else 1) * B.strandMatrix) := by
    rw [turnSum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hside : ∀ m : ℕ, B.strandMatrix ^ (4 * m) *
        (B.weightMatrix fun _ s => if s = 3 then 0 else 1) =
        (B.weightMatrix fun _ s => if s = 3 then 0 else 1) * B.strandMatrix ^ (4 * m) := by
      intro m
      rw [pow_mul]
      refine Commute.pow_left ?_ m
      have h1 : ∀ ψ : ℕ → Fin 4 → ZMod 2, ∀ Z, B.strandMatrix * (B.weightMatrix ψ * Z) =
          B.weightMatrix (fun d s => ψ (d + if s = 3 then 1 else 0) (s - 1)) *
            (B.strandMatrix * Z) := fun ψ Z => by
        rw [← Matrix.mul_assoc, B.strandMatrix_mul_weightMatrix hB, Matrix.mul_assoc]
      simp only [Commute, SemiconjBy, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc, h1,
        B.strandMatrix_mul_weightMatrix hB]
      congr 2
      funext d s
      have key : ∀ s : Fin 4, s - 1 - 1 - 1 - 1 = s := by decide
      rw [key s]
    calc _ = (B.weightMatrix fun _ s => if s = 3 then 0 else 1) *
          (B.strandMatrix * B.weightMatrix (fun d _ => turnWeight l d)) *
          B.strandMatrix ^ (4 * l + 4) := by simp only [Matrix.mul_assoc]
      _ = B.weightMatrix (fun d s => turnWeight l d * if s = 3 then 0 else 1) *
          B.strandMatrix ^ (4 * l + 4 + 1) := by
        rw [B.strandMatrix_mul_weightMatrix hB, ← Matrix.mul_assoc, weightMatrix_mul,
          Matrix.mul_assoc, ← pow_succ']
        congr 2
        funext d s
        by_cases hs : s = 3 <;> simp [hs, mul_comm]
      _ = _ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B.strandMatrix ^ _),
          show 4 * l + 4 = 4 * (l + 1) from rfl, hside,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, weightMatrix_mul, Matrix.mul_assoc, pow_succ]
  have hΔ : B.tripleStep * (B.oppMatrix * B.turnSum) = 0 := by
    rw [tripleStep, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc (B.strandMatrix ^ 2), hGOH,
      Matrix.mul_zero, Matrix.mul_zero]
  have hT : B.tripleStep * (B.oppMatrix * B.turnSum * B.oppMatrix) = 0 := by
    rw [← Matrix.mul_assoc, hΔ, Matrix.zero_mul]
  set S := B.weightMatrix fun _ s => if s = 3 then (0 : ZMod 2) else 1
  set H := B.turnSum
  set O := B.oppMatrix
  set G := B.strandMatrix
  set F := edgeMatrix B.farStep
  have hD : B.arcMatrix = S * (G * O) + F := B.arcMatrix_eq_add
  have hself : ∀ A : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2),
      A + A = 0 := fun A => Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  rw [cornerDefect]
  simp only [Matrix.mul_add, Matrix.mul_one, hT, add_zero, Matrix.add_mul]
  rw [show B.arcMatrix * H = F * H by
      rw [hD, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hGOH, Matrix.mul_zero, zero_add],
    show B.arcMatrix * (O * H * O) = H * (S * (G * O)) by
      rw [hD, Matrix.add_mul, ← Matrix.mul_assoc (F), hFOH, Matrix.zero_mul, add_zero]
      calc S * (G * O) * (O * H * O) = S * G * (O * O) * H * O := by simp only [Matrix.mul_assoc]
        _ = S * G * H * O := by rw [B.oppMatrix_mul_self, Matrix.mul_one]
        _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc],
    show H * B.arcMatrix = H * (S * (G * O)) + H * F by rw [hD, Matrix.mul_add]]
  calc _ = B.tripleStep + B.tripleStep * H + F * H + O * H * O * B.arcMatrix + H * F +
        (H * (S * (G * O)) + H * (S * (G * O))) := by abel
    _ = _ := by rw [hself, add_zero]

/-- A step from the top side is one of the wrapping ones. -/
theorem wrap_mul_strandMatrix : B.wrap * B.strandMatrix =
    (B.weightMatrix fun _ s => if s = 3 then 1 else 0) * B.strandMatrix := by
  ext x y
  rw [wrap, weightMatrix, Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases h : B.strandMatrix x y = 0
  · rw [h, mul_zero, mul_zero]
  · obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
    have hs := (B.strandStep_eq_some hM).1
    by_cases h₃ : B.endSideAt x.1 = 3
    · rw [hs, h₃]; simp
    · simp [h₃]

/-- Back round a wrapping arc. -/
theorem arc_weight_strand_opp : B.arcMatrix *
    ((B.weightMatrix fun _ s => if s = 3 then 1 else 0) * (B.strandMatrix * B.oppMatrix)) =
      B.wrapBelow := by
  rw [strandMatrix_mul_oppMatrix, wrapBelow, ← edgeMatrix_diagonal (P := fun e =>
    B.endSideAt e = 0 ∧ B.endSideAt (e.1, !e.2) = 3)]
  have hw : ∀ f : B.Arc × Bool → Edge (B.Arc × Bool) n,
      (B.weightMatrix fun _ s => if s = 3 then 1 else 0) * edgeMatrix f =
        edgeMatrix fun e => if B.endSideAt e = 3 then f e else none := fun f => by
    ext x y
    rw [weightMatrix, Matrix.diagonal_mul, edgeMatrix_apply, edgeMatrix_apply]
    split_ifs <;> simp
  rw [hw, edgeMatrix_mul]
  congr 1
  funext ⟨p, b⟩
  cases b
  · by_cases h : B.endSideAt (p, true) = 3
    · by_cases h' : B.endSideAt (p, false) = 0 <;>
        simp [arcStep, transport, h, h']
    · simp [arcStep, h]
  · have h : B.endSideAt (p, true) ≠ 0 := fun h =>
      Bool.noConfusion (B.eq_false_of_endSideAt_eq_zero h)
    simp [arcStep, h]

/-- **The rest at the outer sides telescopes.** -/
theorem wrap_mul_cornerDefect_mul_wrap (hB : B.IsAcyclic) :
    B.wrapBelow * B.cornerDefect * B.wrap = 0 := by
  set O := B.oppMatrix
  set G := B.strandMatrix
  set N := Fintype.card (B.Arc × Bool)
  set S := B.weightMatrix fun _ s => if s = 3 then (1 : ZMod 2) else 0
  have hO : O * O = 1 := B.oppMatrix_mul_self
  let ψ (l : ℕ) : ℕ → ZMod 2 := fun d => ((d + l).choose l : ℕ)
  have hψ : ∀ l d, turnWeight l (d + 1) = ψ (l + 1) d ∧
      turnWeight l d + turnWeight l (d + 1) = ψ l d := fun l d => by
    refine ⟨by simp only [turnWeight, ψ, Nat.add_assoc, Nat.add_comm 1 l], ?_⟩
    simp only [turnWeight, ψ, show d + 1 + l = d + l + 1 by omega, Nat.choose_succ_succ',
      Nat.cast_add]
    rw [add_comm ((((d + l).choose l : ℕ) : ZMod 2)), ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  let T (l : ℕ) := S * B.weightMatrix (fun d _ => ψ l d) * G ^ (4 * l + 4) * B.wrap
  have hSG : ∀ φ : ℕ → ZMod 2, S * (G * B.weightMatrix (fun d _ => φ d)) =
      S * (B.weightMatrix (fun d _ => φ (d + 1)) * G) := fun φ => by
    rw [B.strandMatrix_mul_weightMatrix hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      weightMatrix_mul, weightMatrix_mul]
    congr 2
    funext d s
    by_cases hs : s = 3 <;> simp [hs]
  have h₁ : S * (G * O) * B.tripleStep = S * G ^ 4 := by
    rw [tripleStep]
    calc _ = S * G * (O * O) * (B.weightMatrix fun _ s => if s = 2 then 1 else 0) * G ^ 3 := by
          simp only [Matrix.mul_assoc]; rfl
      _ = S * (G * B.weightMatrix fun _ s => if s = 2 then 1 else 0) * G ^ 3 := by
          rw [hO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S * S * (G * G ^ 3) := by
          rw [B.strandMatrix_mul_weightMatrix hB,
            show (fun (d : ℕ) (s : Fin 4) => if s - 1 = 2 then (1 : ZMod 2) else 0) =
              fun _ s => if s = 3 then 1 else 0 by funext _ s; fin_cases s <;> rfl]
          simp only [Matrix.mul_assoc]
          rfl
      _ = _ := by
          rw [show S * S = S by
            simp only [S, weightMatrix_mul]; congr 1; funext _ s; split_ifs <;> simp]
          rw [← pow_succ']
  have h₂ : ∀ l, S * (G * O) * B.tripleStep *
      (B.weightMatrix (fun d _ => turnWeight l d) * G ^ (4 * l + 4)) * B.wrap = T (l + 1) := by
    intro l
    rw [h₁, ← Matrix.mul_assoc (S * G ^ 4), Matrix.mul_assoc S (G ^ 4),
      show G ^ 4 = G ^ (4 * 1) from rfl, B.strandMatrix_pow_four_mul hB, ← Matrix.mul_assoc S,
      Matrix.mul_assoc (S * B.weightMatrix _), ← pow_add]
    simp only [T, hψ, Nat.mul_succ]
    rw [show 4 + (4 * l + 4) = 4 * l + 4 + 4 by omega]
  have h₃ : ∀ l, S * (G * O) * edgeMatrix B.farStep *
      (B.weightMatrix (fun d _ => turnWeight l d) * G ^ (4 * l + 4)) * B.wrap +
      S * (G * O) * (O * (B.weightMatrix (fun d _ => turnWeight l d) * G ^ (4 * l + 4)) * O *
        B.arcMatrix) * B.wrap = T l := by
    intro l
    have hF : edgeMatrix B.farStep = B.arcMatrix +
        (B.weightMatrix fun _ s => if s = 3 then 0 else 1) * (G * O) := by
      rw [B.arcMatrix_eq_add, add_comm _ (edgeMatrix B.farStep), add_assoc]
      exact Matrix.ext fun x y => by simp [CharTwo.add_self_eq_zero, G, O]
    have hgood : S * (G * O) * edgeMatrix B.farStep *
        (B.weightMatrix (fun d _ => turnWeight l d) * G ^ (4 * l + 4)) =
        S * B.weightMatrix (fun d _ => turnWeight l d) * G ^ (4 * l + 4) := by
      rw [hF, Matrix.mul_add,
        show S * (G * O) * ((B.weightMatrix fun _ s => if s = 3 then 0 else 1) * (G * O)) =
          S * (G * O * (B.weightMatrix fun _ s => if s = 3 then 0 else 1) * G) * O by
            simp only [Matrix.mul_assoc],
        B.strand_opp_weight_strand, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.mul_assoc S (G * O), B.strand_opp_arc, pow_succ']
      calc _ = S * (B.wrap * B.weightMatrix (fun d _ => turnWeight l d)) *
            (G * G ^ (4 * l + 3)) := by simp only [Matrix.mul_assoc]
        _ = S * (B.weightMatrix (fun d _ => turnWeight l d) * B.wrap) *
            (G * G ^ (4 * l + 3)) := by
          rw [wrap, weightMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          simp only [mul_comm]
        _ = S * B.weightMatrix (fun d _ => turnWeight l d) * (B.wrap * G) * G ^ (4 * l + 3) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [B.wrap_mul_strandMatrix, ← Matrix.mul_assoc _ S, Matrix.mul_assoc S _ S,
            weightMatrix_mul, weightMatrix_mul, weightMatrix_mul, Matrix.mul_assoc _ G,
            ← pow_succ']
          congr 2
          funext d s
          by_cases hs : s = 3 <;> simp [hs]
    have hlast : S * (G * O) * (O * (B.weightMatrix (fun d _ => turnWeight l d) *
        G ^ (4 * l + 4)) * O * B.arcMatrix) =
        S * B.weightMatrix (fun d _ => turnWeight l (d + 1)) * G ^ (4 * l + 4) * B.wrap := by
      calc _ = S * G * (O * O) * B.weightMatrix (fun d _ => turnWeight l d) *
            G ^ (4 * l + 4) * O * B.arcMatrix := by simp only [Matrix.mul_assoc]
        _ = S * (G * B.weightMatrix (fun d _ => turnWeight l d)) *
            G ^ (4 * l + 4) * O * B.arcMatrix := by
          rw [hO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * B.weightMatrix (fun d _ => turnWeight l (d + 1)) * (G * G ^ (4 * l + 4)) * O *
            B.arcMatrix := by rw [hSG]; simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [← pow_succ', pow_succ, ← B.strand_opp_arc]
          simp only [Matrix.mul_assoc]
          rfl
    have hw : B.wrap * B.wrap = B.wrap := by
      rw [wrap, Matrix.diagonal_mul_diagonal]; simp
    rw [hgood, hlast, Matrix.mul_assoc _ B.wrap B.wrap, hw, ← Matrix.add_mul, ← Matrix.add_mul,
      ← Matrix.mul_add]
    congr 3
    simp only [← (hψ l _).2]
    rw [weightMatrix, weightMatrix, Matrix.diagonal_add]
    rfl
  have hsum : S * (G * O) * B.cornerDefect * B.wrap = 0 := by
    have hT0 : S * (G * O) * B.tripleStep * B.wrap = T 0 := by
      rw [h₁]
      simp only [T, ψ, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, Nat.mul_zero, zero_add]
      rw [show (B.weightMatrix fun _ _ => (1 : ZMod 2)) = 1 from Matrix.diagonal_one,
        Matrix.mul_one]
    have hTN : T N = 0 := by
      simp only [T, G]
      rw [B.strandMatrix_pow_eq_zero hB (by omega), Matrix.mul_zero, Matrix.zero_mul]
    rw [cornerDefect, turnSum]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc] at h₂ h₃ hT0
    rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ => h₂ l,
      Finset.sum_congr rfl fun l _ => h₃ l, hT0,
      add_comm (T 0), ← Finset.sum_range_succ', Finset.sum_range_succ, hTN, add_zero]
    exact Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  calc B.wrapBelow * B.cornerDefect * B.wrap =
        B.arcMatrix * (S * (G * O) * B.cornerDefect * B.wrap) := by
        rw [← B.arc_weight_strand_opp]; simp only [Matrix.mul_assoc]; rfl
    _ = 0 := by rw [hsum, Matrix.mul_zero]

end ArcSystem

end BorderedFloer.CurvePairing
