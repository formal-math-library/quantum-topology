/-
The subdivision is homotopy equivalent to the arc system with the composites added.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Cancel
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Zigzag

/-!
# Cancelling the subdivision

Cancelling the arrows of the differential in the subdivision leaves the crossings.  The zigzags
give the arcs back and the composites of three short chords are added at `ρ₁₂₃`.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.isHomotopyEquivalent_subdivision_shortcut`: the result.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist TorusAlgebra Matrix

/-- A matrix on the rows of one idempotent. -/
def atIdem {m n : Type*} (i : m → ZMod 2) (a : ZMod 2) (M : Matrix m n (ZMod 2)) :
    Matrix m n (ZMod 2) :=
  Matrix.of fun x y => if i x = a then M x y else 0

/-- A matrix which keeps the idempotents. -/
def KeepsIdem {m n : Type*} (i : m → ZMod 2) (j : n → ZMod 2) (M : Matrix m n (ZMod 2)) : Prop :=
  ∀ x y, M x y ≠ 0 → i x = j y

section

variable {l m n : Type*} {i : m → ZMod 2} {j : n → ZMod 2} {a : ZMod 2} {M : Matrix m n (ZMod 2)}

/-- The rows of one idempotent are supported there. -/
theorem isSupported_atIdem (hM : KeepsIdem i j M) : IsSupported i j a a (atIdem i a M) :=
  fun x y h => by
    rw [atIdem, Matrix.of_apply] at h
    split_ifs at h with hx
    · exact ⟨hx, (hM x y h).symm.trans hx⟩
    · exact absurd rfl h

/-- Before a matrix from an idempotent only the rows there count. -/
theorem atIdem_mul_of_isSupported [Fintype n] {p : Type*} {k : p → ZMod 2} {e : ZMod 2}
    (hM : KeepsIdem i j M) {R : Matrix n p (ZMod 2)} (hR : IsSupported j k a e R) :
    atIdem i a M * R = M * R := by
  ext x y
  simp only [Matrix.mul_apply, atIdem, Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hx : i x = a
  · rw [if_pos hx]
  · rw [if_neg hx, zero_mul]
    by_contra hne
    exact hx ((hM x z (left_ne_zero_of_mul (Ne.symm hne))).trans
      (hR z y (right_ne_zero_of_mul (Ne.symm hne))).1)

/-- After a matrix to an idempotent only the rows there count. -/
theorem mul_atIdem_of_isSupported [Fintype m] {p : Type*} {k : p → ZMod 2} {e : ZMod 2}
    {L : Matrix p m (ZMod 2)} (hL : IsSupported k i e a L) : L * atIdem i a M = L * M := by
  ext x y
  simp only [Matrix.mul_apply, atIdem, Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : i z = a
  · rw [if_pos hz]
  · rw [if_neg hz, mul_zero, not_not.1 fun hne => hz (hL x z hne).2, zero_mul]

/-- The rows of one idempotent by projections. -/
theorem atIdem_eq_projection_mul [Fintype m] [DecidableEq m] (M : Matrix m n (ZMod 2)) :
    atIdem i a M = atIdem i a (1 : Matrix m m (ZMod 2)) * M := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hz => by simp [atIdem, Ne.symm hz])
    (by simp)]
  simp [atIdem]

/-- A matrix which keeps the idempotents commutes with the projections. -/
theorem projection_mul [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (hM : KeepsIdem i j M) :
    atIdem i a (1 : Matrix m m (ZMod 2)) * M = M * atIdem j a (1 : Matrix n n (ZMod 2)) := by
  rw [← atIdem_eq_projection_mul]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single y (fun z _ hz => by simp [atIdem, hz]) (by simp)]
  by_cases hne : M x y = 0
  · simp [atIdem, hne]
  · by_cases hx : i x = a <;> simp [atIdem, hx, ← hM x y hne]

/-- The rows of the identity. -/
theorem atIdem_one [DecidableEq m] :
    atIdem i a (1 : Matrix m m (ZMod 2)) =
      Matrix.diagonal fun x => if a = i x then 1 else 0 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [atIdem, eq_comm]
  · simp [atIdem, hxy]

end

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The idempotent at the crossing of a place. -/
theorem keepsIdem_edges :
    KeepsIdem (fun z : B.Pos × Fin n => B.idem z.1) B.pointIdem (edgeMatrix B.toPlace) ∧
      KeepsIdem B.pointIdem (fun z : B.Pos × Fin n => B.idem z.1) (edgeMatrix B.ofPlace) ∧
      KeepsIdem B.pointIdem B.pointIdem (edgeMatrix B.pointLift) := by
  have hto : ∀ (i : B.Pos) (x : B.Cut) M, B.toPlace i = some (x, M) →
      B.idem i = sideIdem x.1.2 := fun i x M h => by
    have hs := B.endSideAt_middleEnd i
    have hi : B.idem i = sideIdem (B.middleSide i) := by
      rw [middleSide]
      generalize B.idem i = z
      revert z; decide
    rw [(B.pointEdge_eq_some h).1, hi]
    rcases hm : B.middleEnd i with ⟨p, y⟩
    rw [hm] at hs
    rcases B.middleSide_cases i with hk | hk <;> cases y <;>
      (simp only [endWeight, Bool.false_eq_true, if_false, if_true] at hs ⊢; rw [hk] at hs ⊢
       rw [hs]; decide)
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
  · exact hto _ _ _ hM
  · rcases B.place_cases a.1 with ⟨u, -, -, -, h₄⟩ | ⟨u, -, -, -, h₄⟩ | ⟨u, h₁, h₂, -, -⟩
    · exact absurd (h₄.symm.trans hM) (by simp)
    · exact absurd (h₄.symm.trans hM) (by simp)
    · obtain rfl : u = b.1 := congrArg Prod.fst (Option.some.inj (h₁.symm.trans hM))
      exact (hto _ _ _ h₂).symm
  · rw [pointLift] at hM
    split_ifs at hM
    simp only [pointIdem, (B.pointEdge_eq_some hM).1]
    exact (sideIdem_add_two _).symm

variable {W : TypeD (B.Pos × Fin n)} (hW : B.IsDefined W)

/-- **Cancelling the subdivision** leaves the crossings with the composites added. -/
theorem isHomotopyEquivalent_subdivision_shortcut :
    B.subdivision.typeD.IsHomotopyEquivalent
      (shortcut W (B.block_δ_self hW 0) (B.block_δ_self hW 1)) := by
  obtain ⟨hI, hJ, hH⟩ := B.keepsIdem_edges
  obtain ⟨zId, zIH, zdJ, zHJ, zHH⟩ := B.contraction_zero
  obtain ⟨zA1H, zHA3, eA1, eA3⟩ := B.contraction_act
  obtain ⟨z01, z12, z23⟩ := B.edgeMatrix_zigzag_short
  obtain ⟨z02, z13, z03⟩ := B.edgeMatrix_zigzag_long
  have hIJ := B.toPlace_mul_ofPlace
  have hJI := B.ofPlace_mul_toPlace
  have hd : KeepsIdem B.pointIdem B.pointIdem (edgeMatrix B.pointStep) := B.subdivision.idem_d
  have s₁ := B.subdivision.isSupported₁
  have s₂ := B.subdivision.isSupported₂
  have s₃ := B.subdivision.isSupported₃
  set I := edgeMatrix B.toPlace
  set J := edgeMatrix B.ofPlace
  set H := edgeMatrix B.pointLift
  set d := edgeMatrix B.pointStep
  set A₁ := edgeMatrix B.pointStep₁
  set A₂ := edgeMatrix B.pointStep₂
  set A₃ := edgeMatrix B.pointStep₃
  replace s₁ : IsSupported B.pointIdem B.pointIdem 0 1 A₁ := s₁
  replace s₂ : IsSupported B.pointIdem B.pointIdem 1 0 A₂ := s₂
  replace s₃ : IsSupported B.pointIdem B.pointIdem 0 1 A₃ := s₃
  let j : B.Pos × Fin n → ZMod 2 := fun z => B.idem z.1
  let C := A₁ * (A₂ * A₃)
  let f : Matrix (B.Cut × Fin n) (B.Pos × Fin n) TorusAlgebra :=
    ofParts (atIdem B.pointIdem 0 J) (atIdem B.pointIdem 1 J) 0 (H * A₂ * J) (H * A₁ * J) 0
      (H * A₂ * H * A₁ * J) (H * C * J)
  let g : Matrix (B.Pos × Fin n) (B.Cut × Fin n) TorusAlgebra :=
    ofParts (atIdem j 0 I) (atIdem j 1 I) (I * A₃ * H) (I * A₂ * H) 0 (I * A₃ * H * A₂ * H) 0
      (I * C * H)
  let h : Matrix (B.Cut × Fin n) (B.Cut × Fin n) TorusAlgebra :=
    ofParts (atIdem B.pointIdem 0 H) (atIdem B.pointIdem 1 H) 0 (H * A₂ * H) 0 0 0 (H * C * H)
  have sC : IsSupported B.pointIdem B.pointIdem 0 1 C := s₁.mul (s₂.mul s₃)
  have pre : ∀ {a b : ZMod 2} {p q r : Type _} [Fintype q] {i : p → ZMod 2} {k : q → ZMod 2}
      {o : r → ZMod 2} {L : Matrix p q (ZMod 2)} {R : Matrix q r (ZMod 2)},
      KeepsIdem i k L → IsSupported k o a b R → IsSupported i o a b (L * R) :=
    fun hL hR x z hne => by
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨(hL x y (left_ne_zero_of_mul hy)).trans (hR y z (right_ne_zero_of_mul hy)).1,
        (hR y z (right_ne_zero_of_mul hy)).2⟩
  have post : ∀ {a b : ZMod 2} {p q r : Type _} [Fintype q] {i : p → ZMod 2} {k : q → ZMod 2}
      {o : r → ZMod 2} {L : Matrix p q (ZMod 2)} {R : Matrix q r (ZMod 2)},
      IsSupported i k a b L → KeepsIdem k o R → IsSupported i o a b (L * R) :=
    fun hL hR x z hne => by
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨(hL x y (left_ne_zero_of_mul hy)).1,
        (hR y z (right_ne_zero_of_mul hy)).symm.trans (hL x y (left_ne_zero_of_mul hy)).2⟩
  have hidem : ∀ z, W.idem z = j z := hW.1
  have hjW : W.idem = j := funext hidem
  have hA : ∀ {p q r : Type} [Fintype p] [Fintype q] [Fintype r] {P : Matrix p q (ZMod 2)}
      {Q : Matrix q r (ZMod 2)}, P * Q = 0 → ∀ {k : Type} (Z : Matrix r k (ZMod 2)),
        P * (Q * Z) = 0 := fun h _ Z => by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  have hB : ∀ {p q q' r : Type} [Fintype p] [Fintype q] [Fintype q'] [Fintype r]
      {P : Matrix p q (ZMod 2)} {Q : Matrix q r (ZMod 2)} {P' : Matrix p q' (ZMod 2)}
      {Q' : Matrix q' r (ZMod 2)}, P * Q = P' * Q' → ∀ {k : Type} (Z : Matrix r k (ZMod 2)),
        P * (Q * Z) = P' * (Q' * Z) := fun h _ Z => by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  let q (a : ZMod 2) : Matrix (B.Cut × Fin n) (B.Cut × Fin n) (ZMod 2) := atIdem B.pointIdem a 1
  let r (a : ZMod 2) : Matrix (B.Pos × Fin n) (B.Pos × Fin n) (ZMod 2) := atIdem j a 1
  have hp : (∀ a, atIdem B.pointIdem a J = q a * J) ∧ (∀ a, atIdem B.pointIdem a H = q a * H) ∧
      (∀ a, atIdem j a I = r a * I) ∧ (∀ a, B.subdivision.dAt a = q a * d) ∧
      B.subdivision.act₁ = A₁ ∧ B.subdivision.act₂ = A₂ ∧ B.subdivision.act₃ = A₃ :=
    ⟨fun _ => atIdem_eq_projection_mul _, fun _ => atIdem_eq_projection_mul _,
      fun _ => atIdem_eq_projection_mul _,
      fun a => atIdem_eq_projection_mul (i := B.pointIdem) (a := a) d, rfl, rfl, rfl⟩
  have absorb : ∀ {a e : ZMod 2} {A : Matrix (B.Cut × Fin n) (B.Cut × Fin n) (ZMod 2)},
      IsSupported B.pointIdem B.pointIdem a e A → q a * A = A ∧ A * q e = A := fun hS => by
    refine ⟨(atIdem_mul_of_isSupported (M := (1 : Matrix _ _ (ZMod 2))) (fun x y h => ?_) hS).trans
      (Matrix.one_mul _), (mul_atIdem_of_isSupported (M := (1 : Matrix _ _ (ZMod 2))) hS).trans
      (Matrix.mul_one _)⟩
    by_contra hne
    exact h (Matrix.one_apply_ne fun e => hne (congrArg B.pointIdem e))
  obtain ⟨a1l, a1r⟩ := absorb s₁
  obtain ⟨a2l, a2r⟩ := absorb s₂
  obtain ⟨a3l, a3r⟩ := absorb s₃
  have hL : ∀ {p q r : Type} [Fintype p] [Fintype q] [Fintype r] {P : Matrix p q (ZMod 2)}
      {Q : Matrix q r (ZMod 2)} {R : Matrix p r (ZMod 2)}, P * Q = R →
      ∀ {k : Type} (Z : Matrix r k (ZMod 2)), P * (Q * Z) = R * Z :=
    fun h _ Z => by rw [← Matrix.mul_assoc, h]
  have c : (∀ a, q a * d = d * q a) ∧ (∀ a, q a * H = H * q a) ∧ (∀ a, q a * J = J * r a) ∧
      (∀ a, r a * I = I * q a) :=
    ⟨fun _ => projection_mul hd, fun _ => projection_mul hH, fun _ => projection_mul hJ,
      fun _ => projection_mul hI⟩
  have cT : (∀ a {k : Type} (Z : Matrix (B.Cut × Fin n) k (ZMod 2)), q a * (d * Z) = d * (q a * Z)) ∧
      (∀ a {k : Type} (Z : Matrix (B.Cut × Fin n) k (ZMod 2)), q a * (H * Z) = H * (q a * Z)) ∧
      (∀ a {k : Type} (Z : Matrix (B.Pos × Fin n) k (ZMod 2)), q a * (J * Z) = J * (r a * Z)) ∧
      (∀ a {k : Type} (Z : Matrix (B.Cut × Fin n) k (ZMod 2)), r a * (I * Z) = I * (q a * Z)) :=
    ⟨fun a _ Z => hB (c.1 a) Z, fun a _ Z => hB (c.2.1 a) Z, fun a _ Z => hB (c.2.2.1 a) Z,
      fun a _ Z => hB (c.2.2.2 a) Z⟩
  have hqq : (∀ a, q a * q a = q a) ∧ ∀ a, r a * r a = r a := by
    constructor <;> intro a <;> ext x y <;>
      simp only [q, r, atIdem_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply] <;>
      split_ifs <;> simp
  have d₁ : d * A₁ = 0 := B.pointStep_mul_pointStep₁
  have d₂ : d * A₂ = 0 := B.pointStep_mul_pointStep₂
  have d₃ : d * A₃ = 0 := B.pointStep_mul_pointStep₃
  have d₁' : A₁ * d = 0 := B.pointStep₁_mul_pointStep
  have d₂' : A₂ * d = 0 := B.pointStep₂_mul_pointStep
  have d₃' : A₃ * d = 0 := B.pointStep₃_mul_pointStep
  have h21 : A₂ * A₁ = 0 := B.subdivision.act₂_mul_act₁
  have h32 : A₃ * A₂ = 0 := B.subdivision.act₃_mul_act₂
  have expand : (J * I = 1 + d * H + H * d) ∧ ∀ {k : Type} (Z : Matrix (B.Cut × Fin n) k (ZMod 2)),
      J * (I * Z) = Z + d * (H * Z) + H * (d * Z) := ⟨hJI, fun Z => by
    rw [← Matrix.mul_assoc, hJI, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc]⟩
  refine isHomotopyEquivalent_of_contraction (f := f) (g := g) (h := h) ?_ ?_ ?_ ?_ ?_ ?_
  · show ∀ x y, ι (B.pointIdem x) * f x y * ι (W.idem y) = f x y
    rw [hjW]
    exact ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts (isSupported_atIdem hJ)
      (isSupported_atIdem hJ) .zero (post (pre hH s₂) hJ) (post (pre hH s₁) hJ) .zero
      (post ((post (pre hH s₂) hH).mul s₁) hJ) (post (pre hH sC) hJ))
  · show ∀ x y, ι (W.idem x) * g x y * ι (B.pointIdem y) = g x y
    rw [hjW]
    exact ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts (isSupported_atIdem hI)
      (isSupported_atIdem hI) (post (pre hI s₃) hH) (post (pre hI s₂) hH) .zero
      (post ((post (pre hI s₃) hH).mul s₂) hH) .zero (post (pre hI sC) hH))
  · exact ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts (isSupported_atIdem hH)
      (isSupported_atIdem hH) .zero (post (pre hH s₂) hH) .zero .zero .zero (post (pre hH sC) hH))
  all_goals
    have b00 := B.block_δ_self hW 0
    have b11 := B.block_δ_self hW 1
    have b01 := (B.block_δ hW 0 1).trans z01.symm
    have b12 := (B.block_δ hW 1 2).trans z12.symm
    have b23 := (B.block_δ hW 2 3).trans z23.symm
    have b02 := (B.block_δ hW 0 2).trans z02.symm
    have b13 := (B.block_δ hW 1 3).trans z13.symm
    have b03 := (B.block_δ hW 0 3).trans z03.symm
  · show B.subdivision.typeDδ * f = f * (W.δ + shortcutPart W)
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [TorusModule.typeDδ, shortcutPart, f, C, block_mul_00, block_mul_11, block_mul_01,
        block_mul_12, block_mul_23, block_mul_02, block_mul_13, block_mul_03, block_add,
        block_ofParts_00, block_ofParts_11, block_ofParts_01, block_ofParts_12, block_ofParts_23,
        block_ofParts_02, block_ofParts_13, block_ofParts_03, b00, b11, b01, b12, b23, b02, b13,
        b03, hp, Matrix.mul_assoc, c, cT,
        hA zdJ, hA zHA3, hA d₁, hA d₂, hA d₃, hA d₁', hA d₂', hA h21,
        hL a1l, hL a2l, hL a3l, expand, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.mul_add]
    all_goals
      try simp only [← c.2.2.1, hL a1r, hL a2r, hL a3r]
      try abel
  · show f * g = B.subdivision.typeD.idMatrix + B.subdivision.typeDδ * h + h * B.subdivision.typeDδ
    have hid : B.subdivision.typeD.idMatrix = ofParts (q 0) (q 1) 0 0 0 0 0 0 := by
      rw [show B.subdivision.typeD.idMatrix = Matrix.diagonal (fun x => ι (B.pointIdem x)) from rfl]
      refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [block_diagonal_ι, q, atIdem_one, show sideIdem 0 = 0 by decide,
          show sideIdem 1 = 1 by decide]
    rw [hid]
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [TorusModule.typeDδ, f, g, h, C, block_mul_00, block_mul_11, block_mul_01,
        block_mul_12, block_mul_23, block_mul_02, block_mul_13, block_mul_03, block_add,
        block_ofParts_00, block_ofParts_11, block_ofParts_01, block_ofParts_12, block_ofParts_23,
        block_ofParts_02, block_ofParts_13, block_ofParts_03,
        hp, Matrix.mul_assoc, c, cT, zHA3,
        hA zA1H, hA zHA3, hA d₁, hA d₂, hA d₃, hA d₁', hA d₂', hA d₃',
        a1l, a1r, a2l, a2r, a3l, a3r, hL a1l, hL a2l, hL a3l, expand, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.mul_add]
    all_goals
      try simp only [hqq, ← c.2.1, hL a2r, hL a3r]
      try abel
  · show g * f = (shortcut W b00 b11).idMatrix
    have hid : (shortcut W b00 b11).idMatrix = ofParts (r 0) (r 1) 0 0 0 0 0 0 := by
      rw [show (shortcut W b00 b11).idMatrix = Matrix.diagonal (fun x => ι (j x)) from
        congrArg Matrix.diagonal (funext fun x => congrArg ι (hidem x))]
      refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [block_diagonal_ι, r, atIdem_one, show sideIdem 0 = 0 by decide,
          show sideIdem 1 = 1 by decide]
    rw [hid]
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [f, g, C, block_mul_00, block_mul_11, block_mul_01,
        block_mul_12, block_mul_23, block_mul_02, block_mul_13, block_mul_03,
        block_ofParts_00, block_ofParts_11, block_ofParts_01, block_ofParts_12, block_ofParts_23,
        block_ofParts_02, block_ofParts_13, block_ofParts_03,
        hp, Matrix.mul_assoc, c, cT,
        hA zIH, hA zHJ, hA zHH,
        hL a1l, hL a2l, hL hIJ, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.one_mul]
    all_goals simp only [hqq]

end ArcSystem

end BorderedFloer.CurvePairing
