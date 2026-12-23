/-
Tests for the quantum coordinates and the c-vectors along sequences of mutations.
-/
import Canon.Cluster.CoordinateSequence
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateRun
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for sequences of mutations

One mutation gives the formulas of Schrader and Shapiro, on both signs and with the factors on the
right; in the skew field of a quantum torus it is the monomial map followed by the conjugation by
a quantum dilogarithm and gives coordinates of the mutated quantum torus; it is an involution;
five mutations of the quiver `0 → 1` exchange the coordinates. The c-vectors follow the rule of
Gross, Hacking, Keel and Kontsevich and are those of the pentagon.
-/

namespace Cluster.CoordinateSequence.Sanity

open Cluster

variable {I : Type*} [DecidableEq I]

/-- No mutation changes nothing. -/
theorem coordinatesAlong_nil {D : Type*} [DivisionRing D] (q : D) (ε : I → I → ℚ) (X : I → D) :
    coordinatesAlong q ε X [] = X := rfl

/-- A sequence is done one part after the other, each on the mutated matrix. -/
theorem coordinatesAlong_append {D : Type*} [DivisionRing D] (q : D) (ε : I → I → ℚ) (X : I → D)
    (l₁ l₂ : List I) :
    coordinatesAlong q ε X (l₁ ++ l₂) =
      coordinatesAlong q (mutatedExchange ε l₁) (coordinatesAlong q ε X l₁) l₂ := by
  induction l₁ generalizing ε X with
  | nil => rfl
  | cons k l ih => exact ih _ _

/-- A mutation at `k` inverts `X k`. -/
theorem coordinatesAlong_self {D : Type*} [DivisionRing D] (q : D) (ε : I → I → ℚ) (X : I → D)
    (k : I) : coordinatesAlong q ε X [k] k = (X k)⁻¹ := by
  simp [coordinatesAlong]

/-- For `ε k i = -2` the coordinate `X i` is multiplied on the right by
`(1 + q X k) (1 + q³ X k)`. -/
theorem coordinatesAlong_neg_two {D : Type*} [DivisionRing D] (q : D) (ε : I → I → ℚ) (X : I → D)
    {i k : I} (hik : i ≠ k) (he : ε k i = -2) :
    coordinatesAlong q ε X [k] i = X i * ((1 + q * X k) * (1 + q ^ 3 * X k)) := by
  have hf : ⌊ε k i⌋ = -2 := by rw [he]; exact_mod_cast Int.floor_intCast (-2 : ℤ)
  have hs : Int.sign (-2) = -1 := rfl
  simp [coordinatesAlong, hik, hf, IsQuantumXVariety.mutationFactor, hs, List.range']

/-- For `ε k i = 2` the coordinate `X i` is multiplied on the right by
`(1 + q (X k)⁻¹)⁻¹ (1 + q³ (X k)⁻¹)⁻¹`. -/
theorem coordinatesAlong_two {D : Type*} [DivisionRing D] (q : D) (ε : I → I → ℚ) (X : I → D)
    {i k : I} (hik : i ≠ k) (he : ε k i = 2) :
    coordinatesAlong q ε X [k] i =
      X i * ((1 + q * (X k)⁻¹)⁻¹ * (1 + q ^ 3 * (X k)⁻¹)⁻¹) := by
  have hf : ⌊ε k i⌋ = 2 := by rw [he]; exact_mod_cast Int.floor_intCast (2 : ℤ)
  have hs : Int.sign 2 = 1 := rfl
  simp [coordinatesAlong, hik, hf, IsQuantumXVariety.mutationFactor, hs, List.range']

/-- Where there is no arrow the coordinate stays. -/
theorem coordinatesAlong_zero {D : Type*} [DivisionRing D] (q : D) (ε : I → I → ℚ) (X : I → D)
    {i k : I} (hik : i ≠ k) (he : ε k i = 0) : coordinatesAlong q ε X [k] i = X i := by
  simp [coordinatesAlong, hik, he, IsQuantumXVariety.mutationFactor]

/-- The exchange matrix of the quiver of one arrow of weight one. -/
def pairExchange : Fin 2 → Fin 2 → ℚ := ![![0, 1], ![-1, 0]]

/-- The pentagon: five mutations in turn exchange the two coordinates. -/
theorem coordinatesAlong_pentagon :
    (coordinatesAlong (1 : ℚ) pairExchange ![2, 3] [0, 1, 0, 1, 0]) = ![3, 2] := by
  decide +kernel

/-- The quiver of the pentagon: five mutations reverse the arrow. -/
theorem mutatedExchange_pentagon :
    ∀ i j, mutatedExchange pairExchange [0, 1, 0, 1, 0] i j = -pairExchange i j ∧
      mutatedExchange pairExchange [0, 0] i j = pairExchange i j := by
  decide +kernel

/-- The exchange matrix after three mutations of a path of three vertices, where the order
matters. -/
theorem mutatedExchange_order :
    let ε : Fin 3 → Fin 3 → ℚ := ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]]
    mutatedExchange ε [1, 0] 0 2 = -1 ∧ mutatedExchange ε [0, 1] 0 2 ≠ -1 := by
  decide +kernel

/-- One mutation of the path `0 → 1 → 2` at its middle closes a cycle, in both directions of the new
arrow. -/
theorem mutatedExchange_middle :
    mutatedExchange (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℚ) [1] =
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] := by
  decide +kernel

/-- The matrix of the Markov quiver is sent to its opposite, so it stays skew-symmetric and keeps
its double arrows. -/
theorem mutatedExchange_markov :
    mutatedExchange (![![0, 2, -2], ![-2, 0, 2], ![2, -2, 0]] : Fin 3 → Fin 3 → ℚ) [0] =
      ![![0, -2, 2], ![2, 0, -2], ![-2, 2, 0]] := by
  decide +kernel

/-- A factor of the mutation commutes with what commutes with its two arguments. -/
theorem commute_mutationFactor {D : Type*} [DivisionRing D] {q x y : D} (hq : Commute y q)
    (hx : Commute y x) (e : ℤ) : Commute y (IsQuantumXVariety.mutationFactor q x e) := by
  refine Commute.list_prod_right _ _ fun z hz => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
  exact ((Commute.one_right y).add_right ((hq.pow_right _).mul_right (hx.zpow_right₀ _))).zpow_right₀ _

/-- The new coordinate of `i` and that of the mutated vertex `k` q-commute with the exponent
`ε' k i = -ε k i`, for every integral `ε k i`. -/
theorem coordinatesAlong_commute_self {D : Type*} [DivisionRing D] {q : D}
    (hq : ∀ x, Commute q x) (hq0 : q ≠ 0) (ε : I → I → ℚ) (X : I → D) {i k : I} (hik : i ≠ k)
    (hk : X k ≠ 0) {e : ℤ} (he : ε k i = e) (h : X i * X k = q ^ (2 * e) * (X k * X i)) :
    mutatedExchange ε [k] k i = -(e : ℚ) ∧
      coordinatesAlong q ε X [k] i * coordinatesAlong q ε X [k] k =
        q ^ (2 * -e) * (coordinatesAlong q ε X [k] k * coordinatesAlong q ε X [k] i) := by
  refine ⟨by simp [mutatedExchange, CoordinateSeed.mutateExchange, he], ?_⟩
  simp only [coordinatesAlong, hik, if_false, if_true, he, Int.floor_intCast]
  set F := IsQuantumXVariety.mutationFactor q (X k) e with hF
  have hFk : Commute (X k)⁻¹ F :=
    (commute_mutationFactor (hq _).symm (Commute.refl _) e).inv_left₀
  have hflip : X i * (X k)⁻¹ = q ^ (2 * -e) * ((X k)⁻¹ * X i) := by
    rw [mul_inv_eq_iff_eq_mul₀ hk, mul_assoc, mul_assoc, h, ← mul_assoc (X k)⁻¹,
      ← ((hq (X k)⁻¹).zpow_left₀ (2 * e)).eq, mul_assoc, inv_mul_cancel_left₀ hk, ← mul_assoc,
      ← zpow_add₀ hq0]
    simp
  rw [mul_assoc, ← hFk.eq, ← mul_assoc, hflip]
  simp only [mul_assoc]

/-- Two mutations at one vertex give back the coordinates, as in Lemma 3.7 of Fock and Goncharov,
wherever the first factor is not zero. -/
theorem coordinatesAlong_twice {D : Type*} [DivisionRing D] {q : D} (hq : ∀ x, Commute q x)
    (ε : I → I → ℚ) (X : I → D) (k : I) (hint : ∀ i, ∃ e : ℤ, ε k i = e)
    (hX : ∀ i, IsQuantumXVariety.mutationFactor q (X k) ⌊ε k i⌋ ≠ 0) :
    coordinatesAlong q ε X [k, k] = X := by
  funext i
  obtain ⟨e, he⟩ := hint i
  simp only [coordinatesAlong]
  by_cases hi : i = k
  · simp [hi]
  have he' : ⌊CoordinateSeed.mutateExchange ε k k i⌋ = -e := by
    rw [show CoordinateSeed.mutateExchange ε k k i = ((-e : ℤ) : ℚ) by
      simp [CoordinateSeed.mutateExchange, he], Int.floor_intCast]
  have hne := hX i
  rw [he, Int.floor_intCast] at hne
  simp only [hi, if_false, if_true, he', he, Int.floor_intCast, mul_assoc]
  refine (congrArg (X i * ·) ?_).trans (mul_one _)
  unfold IsQuantumXVariety.mutationFactor at hne ⊢
  simp only [Int.natAbs_neg, Int.sign_neg, neg_neg, inv_zpow, ← zpow_neg] at hne ⊢
  generalize List.range' 1 e.natAbs = l at hne ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_ne_zero_iff] at hne
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    set b := 1 + q ^ (2 * a - 1) * X k ^ (-e.sign)
    have hb : ∀ m : ℤ, ∀ z ∈ l.map (fun a => (1 + q ^ (2 * a - 1) * X k ^ (-e.sign)) ^ m),
        Commute (b ^ e.sign) z := by
      intro m z hz
      obtain ⟨a', -, rfl⟩ := List.mem_map.1 hz
      refine (Commute.zpow_left₀ (Commute.zpow_right₀ ?_ _) _)
      exact ((Commute.one_left _).add_left (((hq _).pow_left _).mul_left
        ((Commute.one_right _).add_right
          (((hq _).symm.pow_right _).mul_right ((Commute.refl _).zpow_zpow₀ _ _)))))
    rw [mul_assoc, ← mul_assoc _ (b ^ e.sign), ← ((Commute.list_prod_right _ _ (hb _)).eq),
      mul_assoc, ih hne.2, mul_one, zpow_neg]
    exact inv_mul_cancel₀ fun h => hne.1 (by rw [zpow_neg, h, inv_zero])

open Skein FractionImage QuasiRFactorisation in
/-- In the skew field of the quantum torus of `ε`, of parameter `q = t ^ 2`, a mutation is the
monomial map of p.5 followed by the conjugation by `Ψ^q (X k)`: the new coordinate of `i` has
in the completion the image `Ψ X^(μ' e_i) Ψ⁻¹`. -/
theorem coordinatesAlong_decomposition {R : Type*} [Field R] {t : Rˣ}
    (ht : ∀ m : ℕ, 0 < m → ((t : R) ^ 2) ^ (2 * m) ≠ 1) {η : (I → ℤ) →+ (I → ℤ) →+ ℤ}
    (hη : ∀ a b, η b a = -η a b) (ε : I → I → ℚ)
    (hC : ∀ i j, (η (Pi.single i 1) (Pi.single j 1) : ℚ) = 2 * ε j i) (k : I)
    (hint : ∀ i, ∃ e : ℤ, ε k i = e) (i : I) :
    let θ : (I → ℤ) →+ ℤ := Pi.evalAddMonoidHom _ k
    let W := (isUnit_hahnDilog (t := t) (ω := η) (φ := θ) (Pi.single k 1)).unit
    IsImage (QuantumTorus.toFractionField t η) (torusToHahn t η θ)
      (coordinatesAlong (algebraMap R _ ((t ^ 2 : Rˣ) : R)) ε
        (fun a => QuantumTorus.toFractionField t η (QuantumTorus.e t η (Pi.single a 1))) [k] i)
      (W.val * hahnMono t η θ
        (if i = k then -Pi.single k 1 else Pi.single i 1 + max ⌊ε k i⌋ 0 • Pi.single k 1) *
        W⁻¹.val) := by
  intro θ W
  have hι := QuantumTorus.toFractionField_injective (R := R) (q := t) (ω := η)
  have h := isImage_mutateCoordinates (φ := θ) hι hη ht hint hC (by simp [θ]) 1 W
    (IsUnit.unit_spec _) (fun a => by
      simpa using isImage_apply (ι := QuantumTorus.toFractionField t η) (j := torusToHahn t η θ)
        (QuantumTorus.e t η (Pi.single a 1))) i
  rw [one_mul] at h
  simp only [coordinatesAlong]
  convert h using 5
  by_cases hi : i = k
  · rw [if_pos hi, hi, GreenRun.step_self]
  · obtain ⟨e, he⟩ := hint i
    rw [if_neg hi, greenStep_of_ne hη hC hi he, he, Int.floor_intCast]

open Skein FractionImage QuasiRFactorisation in
/-- The coordinates of a quantum torus mutate into coordinates of that of `ε'`: in its skew field
`X' i X' j = q ^ (2 ε' j i) X' j X' i` for all vertices `i`, `j`. -/
theorem coordinatesAlong_quantumTorus {R : Type*} [Field R] {t : Rˣ}
    (ht : ∀ m : ℕ, 0 < m → ((t : R) ^ 2) ^ (2 * m) ≠ 1) {η : (I → ℤ) →+ (I → ℤ) →+ ℤ}
    (hη : ∀ a b, η b a = -η a b) (ε : I → I → ℚ)
    (hC : ∀ i j, (η (Pi.single i 1) (Pi.single j 1) : ℚ) = 2 * ε j i) (k : I)
    (hint : ∀ i, ∃ e : ℤ, ε k i = e) (i j : I) :
    let X' := coordinatesAlong (algebraMap R _ ((t ^ 2 : Rˣ) : R)) ε
      (fun a => QuantumTorus.toFractionField t η (QuantumTorus.e t η (Pi.single a 1))) [k]
    ∃ m : ℤ, (m : ℚ) = 2 * mutatedExchange ε [k] j i ∧
      X' i * X' j = ((t ^ (2 * m) : Rˣ) : R) • (X' j * X' i) := by
  intro X'
  set θ : (I → ℤ) →+ ℤ := Pi.evalAddMonoidHom _ k
  set W := (isUnit_hahnDilog (t := t) (ω := η) (φ := θ) (Pi.single k 1)).unit
  set C' := GreenRun.step (-η) (fun a => Pi.single a (1 : ℤ)) k
  have hι := QuantumTorus.toFractionField_injective (R := R) (q := t) (ω := η)
  have S := isSetting_torusToHahn θ hι
  have hX : ∀ a, IsImage (QuantumTorus.toFractionField t η) (torusToHahn t η θ) (X' a)
      (W.val * hahnMono t η θ (C' a) * W⁻¹.val) := fun a => by
    have h := isImage_mutateCoordinates (φ := θ) hι hη ht hint hC (by simp [θ]) 1 W
      (IsUnit.unit_spec _) (fun a => by
        simpa using isImage_apply (ι := QuantumTorus.toFractionField t η) (j := torusToHahn t η θ)
          (QuantumTorus.e t η (Pi.single a 1))) a
    simpa only [X', coordinatesAlong, one_mul] using h
  refine ⟨η (C' i) (C' j), form_greenStep hη hC hint i j, ?_⟩
  refine ((hX i).mul S (hX j)).eq_of_eq S ?_
  convert ((hX j).mul S (hX i)).smul (((t ^ (2 * η (C' i) (C' j)) : Rˣ) : R)) using 1
  rw [conj_mul_conj, conj_mul_conj, hahnMono_mul, hahnMono_mul, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, smul_smul, add_comm, hη (C' i) (C' j), ← Units.val_mul,
    ← zpow_add]
  congr 3
  ring

/-- The form `2 ε j i` of the quiver `0 → 1`. -/
def pairForm : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => 2 * (a 1 * b 0 - a 0 * b 1))
    fun b c => by simp only [Pi.add_apply]; ring) fun a b => by
    refine AddMonoidHom.ext fun c => ?_
    simp only [Pi.add_apply, AddMonoidHom.add_apply, AddMonoidHom.mk'_apply]; ring

/-- The hypotheses of the two tests above hold for the quiver `0 → 1` over `ℚ` and `t = 2`. -/
theorem coordinatesAlong_quantumTorus_hypotheses :
    (∀ m : ℕ, 0 < m → ((2 : ℚ) ^ 2) ^ (2 * m) ≠ 1) ∧ (∀ a b, pairForm b a = -pairForm a b) ∧
      (∀ i j, (pairForm (Pi.single i 1) (Pi.single j 1) : ℚ) = 2 * pairExchange j i) ∧
      ∀ k i, ∃ e : ℤ, pairExchange k i = e := by
  refine ⟨fun m hm => (one_lt_pow₀ (by norm_num) (by omega)).ne', fun a b => ?_, ?_, ?_⟩
  · simp only [pairForm, AddMonoidHom.mk'_apply]; ring
  · decide +kernel
  · intro k i
    exact ⟨(pairExchange k i).num, by fin_cases k <;> fin_cases i <;> decide +kernel⟩

/-! ### c-vectors -/

/-- The c-vectors of the seed itself are the unit vectors. -/
theorem cVectors_nil (ε : I → I → ℚ) (i : I) : cVectors ε [] i = Pi.single i 1 := by
  funext j
  rcases eq_or_ne i j with rfl | h
  · simp [cVectors, mutatedExchange, principalExtension]
  · simp [cVectors, mutatedExchange, principalExtension, h, h.symm]

/-- The matrix extended by principal coefficients has `ε` as its first block, and stays so. -/
theorem mutatedExchange_principalExtension (ε : I → I → ℚ) (ks : List I) (i j : I) :
    mutatedExchange (principalExtension ε) (ks.map Sum.inl) (.inl i) (.inl j) =
      mutatedExchange ε ks i j := by
  suffices ∀ (E : I ⊕ I → I ⊕ I → ℚ) (e : I → I → ℚ), (∀ a b, E (.inl a) (.inl b) = e a b) →
      mutatedExchange E (ks.map Sum.inl) (.inl i) (.inl j) = mutatedExchange e ks i j from
    this _ _ fun a b => rfl
  induction ks with
  | nil => intro E e h; exact h i j
  | cons k ks ih =>
    intro E e h
    refine ih _ _ fun a b => ?_
    simp only [CoordinateSeed.mutateExchange, h, Sum.inl.injEq]

/-- For an integral matrix the c-vectors are the entries of the right-hand block themselves. -/
theorem cVectors_cast (ε : I → I → ℤ) (ks : List I) (i j : I) :
    (cVectors (fun a b => (ε a b : ℚ)) ks i j : ℚ) =
      mutatedExchange (principalExtension fun a b => (ε a b : ℚ)) (ks.map Sum.inl) (.inl i)
        (.inr j) := by
  suffices ∀ (ls : List (I ⊕ I)) (E : I ⊕ I → I ⊕ I → ℚ), (∀ a b, ∃ z : ℤ, E a b = z) →
      ∀ a b, ∃ z : ℤ, mutatedExchange E ls a b = z by
    obtain ⟨z, hz⟩ := this (ks.map Sum.inl) (principalExtension fun a b => (ε a b : ℚ)) (by
      rintro (a | a) (b | b)
      · exact ⟨ε a b, rfl⟩
      · exact ⟨if a = b then 1 else 0, by simp [principalExtension]⟩
      · exact ⟨if a = b then -1 else 0, by simp [principalExtension]⟩
      · exact ⟨0, by simp [principalExtension]⟩) (.inl i) (.inr j)
    rw [cVectors, hz, Int.floor_intCast]
  intro ls
  induction ls with
  | nil => exact fun E h => h
  | cons l ls ih =>
    intro E h
    refine ih _ fun a b => ?_
    obtain ⟨x, hx⟩ := h a b
    obtain ⟨y, hy⟩ := h a l
    obtain ⟨z, hz⟩ := h l b
    unfold CoordinateSeed.mutateExchange
    split_ifs
    · exact ⟨-x, by simp [hx]⟩
    · exact ⟨x + |y| * z, by simp [hx, hy, hz]⟩
    · exact ⟨x, hx⟩

/-- The rule of GHKK: a mutation at `k` changes the sign of the c-vector of `k` and adds
`[ε i k]₊ [c_k]₊ - [-ε i k]₊ [-c_k]₊` to that of another `i`. -/
theorem cVectors_append (ε : I → I → ℤ) (ks : List I) (k i j : I) :
    let C := cVectors (fun a b => (ε a b : ℚ)) ks
    (cVectors (fun a b => (ε a b : ℚ)) (ks ++ [k]) i j : ℚ) =
      if i = k then -(C k j : ℚ)
      else C i j + max (mutatedExchange (fun a b => (ε a b : ℚ)) ks i k) 0 * max (C k j : ℚ) 0 -
        max (-mutatedExchange (fun a b => (ε a b : ℚ)) ks i k) 0 * max (-(C k j : ℚ)) 0 := by
  intro C
  simp only [C, cVectors_cast]
  rw [← mutatedExchange_principalExtension _ ks i k]
  simp only [mutatedExchange, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  generalize List.foldl CoordinateSeed.mutateExchange
    (principalExtension fun a b => (ε a b : ℚ)) (ks.map Sum.inl) = E
  by_cases hi : i = k
  · simp [CoordinateSeed.mutateExchange, hi]
  simp only [CoordinateSeed.mutateExchange, Sum.inl.injEq, reduceCtorEq, hi, or_self, if_false]
  generalize E (.inl i) (.inl k) = x
  generalize E (.inl k) (.inr j) = y
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy, neg_nonneg, neg_nonpos, abs_of_nonneg,
      abs_of_nonpos] <;> split_ifs with h <;> nlinarith

/-- The c-vectors of all vertices after each prefix of the pentagon, GHKK's matrix being
`((0, -1), (1, 0))`: each is of one sign, and after five mutations they are interchanged. -/
theorem cVectors_pentagon :
    let ε : Fin 2 → Fin 2 → ℚ := ![![0, -1], ![1, 0]]
    cVectors ε [0] = ![![-1, 0], ![1, 1]] ∧ cVectors ε [0, 1] = ![![0, 1], ![-1, -1]] ∧
      cVectors ε [0, 1, 0] = ![![0, -1], ![-1, 0]] ∧
      cVectors ε [0, 1, 0, 1, 0] = ![![0, 1], ![1, 0]] ∧ cVectors ε [1] = ![![1, 0], ![0, -1]] := by
  decide +kernel

/-- The transposed matrix mutates into the transposed one. -/
theorem mutatedExchange_transpose (ε : I → I → ℚ) (ks : List I) :
    mutatedExchange (fun a b => ε b a) ks = fun a b => mutatedExchange ε ks b a := by
  induction ks generalizing ε with
  | nil => rfl
  | cons k ks ih =>
    simp only [mutatedExchange, List.foldl_cons]
    rw [show CoordinateSeed.mutateExchange (fun a b => ε b a) k =
      fun a b => CoordinateSeed.mutateExchange ε k b a from funext fun a => funext fun b => by
        simp only [CoordinateSeed.mutateExchange, mul_comm (ε k a), or_comm]
        split_ifs with _ h
        · rfl
        · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rw [abs_of_pos h₁, abs_of_pos h₂]; ring
          · rw [abs_of_neg h₁, abs_of_neg h₂]; ring
        · rfl]
    exact ih _

/-- There is one c-vector for each mutation, and the first is a unit vector. -/
theorem cVectorsAlong_cons (ε : I → I → ℚ) (k : I) (ks : List I) :
    (cVectorsAlong ε (k :: ks)).head? = some (Pi.single k 1) ∧
      (cVectorsAlong ε (k :: ks)).length = ks.length + 1 := by
  simp [cVectorsAlong, List.mapIdx_cons, cVectors_nil]

/-- While the c-vector of the mutated vertex is nonnegative, the rule is the source's monomial
map: `ε k i`, if positive, is the exponent by which `i` picks up `k`. -/
theorem cVectors_nonneg (ε : I → I → ℤ) (ks : List I) (k i j : I) (hi : i ≠ k)
    (hc : 0 ≤ cVectors (fun a b => (ε b a : ℚ)) ks k j) :
    (cVectors (fun a b => (ε b a : ℚ)) (ks ++ [k]) i j : ℚ) =
      cVectors (fun a b => (ε b a : ℚ)) ks i j +
        max (mutatedExchange (fun a b => (ε a b : ℚ)) ks k i) 0 *
          cVectors (fun a b => (ε b a : ℚ)) ks k j := by
  have h := cVectors_append (fun a b => ε b a) ks k i j
  simp only [hi, if_false] at h
  rw [h, mutatedExchange_transpose (fun a b => (ε a b : ℚ)) ks]
  have hc' : (0 : ℚ) ≤ cVectors (fun a b => (ε b a : ℚ)) ks k j := Int.cast_nonneg hc
  rw [max_eq_left hc', max_eq_right (neg_nonpos.2 hc'), mul_zero, sub_zero]

/-- The c-vectors of the pentagon, from the two ends. -/
theorem cVectorsAlong_pentagon :
    cVectorsAlong pairExchange [0, 1, 0, 1, 0] =
        [![1, 0], ![1, 1], ![0, 1], ![-1, 0], ![0, -1]] ∧
      cVectorsAlong pairExchange [1, 0, 1] = [![0, 1], ![1, 0], ![0, -1]] := by
  decide +kernel

/-- With a double arrow from `0` to `1` the monomial map of the source adds twice the vector of `0`
to that of `1`, and none the other way. -/
theorem cVectorsAlong_double :
    cVectorsAlong (![![0, 2], ![-2, 0]] : Fin 2 → Fin 2 → ℚ) [1, 0] = [![0, 1], ![1, 0]] ∧
      cVectorsAlong (![![0, 2], ![-2, 0]] : Fin 2 → Fin 2 → ℚ) [0, 1] = [![1, 0], ![2, 1]] := by
  decide +kernel

/-- On the path `0 → 1 → 2` the second mutation sees the arrow made by the first. -/
theorem cVectorsAlong_path :
    cVectorsAlong (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℚ) [1, 0, 2] =
        [![0, 1, 0], ![1, 0, 0], ![1, 1, 1]] ∧
      cVectorsAlong (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℚ) [1, 2, 0] =
        [![0, 1, 0], ![0, 1, 1], ![1, 0, 0]] := by
  decide +kernel

/-- A second mutation at the same vertex takes back what the first one added: the vector that is
negative is also added, on the other sign of the arrow. -/
theorem cVectorsAlong_twice :
    cVectorsAlong pairExchange [0, 0, 1] = [![1, 0], ![-1, 0], ![0, 1]] ∧
      cVectorsAlong pairExchange [1, 1, 0] = [![0, 1], ![0, -1], ![1, 0]] := by
  decide +kernel

end Cluster.CoordinateSequence.Sanity
