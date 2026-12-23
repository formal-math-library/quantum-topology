/-
The coefficient of Meyer's cocycle and the values of the core in genus three.
-/
import Canon.Casson.Morita.Proofs.Core.ChainRelations
import Canon.Casson.Morita.Proofs.Core.Signature
import Canon.Surface.Wajnryb.Proofs.Algebra.MeyerValue

/-!
# The core in genus three

If a rational function on the stabiliser of the surface word of genus three has coboundary
`ω(k α⁻¹, k β) + r τ(α, β)`, the chain and lantern relations give `r = 3`, the value `3` on the
chain, and the values `0`, `-8` on the twists of the first one and two handles.

## Main results

* `FiniteTypeFoundations.MoritaCore.genusThree_core`: these values.
-/

open Matrix
open Surface.Wajnryb (otherWord otherMover lanternWord shiftMover skipMover widenMover)
open Surface.Wajnryb.MeyerValue

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

/-- The real classes of the chain. -/
def realClass (j : Fin 6) : Fin 3 ⊕ Fin 3 → ℝ := fun x => (chainClass j x : ℝ)

/-- The form on real vectors with integral coordinates. -/
theorem meyerSymplecticForm_intCast (u v : Vec 3) :
    Matrix.meyerSymplecticForm (Fin 3) (fun x => (u x : ℝ)) (fun x => (v x : ℝ)) =
      (omega u v : ℝ) := by
  rw [Matrix.meyerSymplecticForm, Matrix.toBilin'_apply', omega_apply]
  simp [Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    Fin.sum_univ_three]
  ring

/-- The classes have the intersection numbers of a chain. -/
theorem form_realClass (i j : Fin 6) :
    Matrix.meyerSymplecticForm (Fin 3) (realClass i) (realClass j) = chainGram i j := by
  exact (meyerSymplecticForm_intCast (chainClass i) (chainClass j)).trans
    (by rw [omega_chainClass, chainGram])

/-- The labelled curves are the combinations of the chain. -/
theorem chainCurve_eq : ∀ i : Fin 7, ∀ x, chainCurve i x =
    ∑ j : Fin 6, curveVec i j * chainClass j x := by
  decide +kernel

/-- **The chain acts by transvections of sign `-1`.** -/
theorem actsAs_chain (i : ℕ) (hi : i ≤ 6) : ActsAs (Matrix.meyerSymplecticForm (Fin 3)) realClass
    (-1) (curveVec i) (realEquiv 3 (chain i)) := by
  intro x
  have hc : combo realClass (curveVec i) = fun y => (chainCurve ⟨i, by omega⟩ y : ℝ) := by
    funext y
    simp [combo, realClass, chainCurve_eq]
  suffices h : (realEquiv 3 (chain i)).toLinearMap = LinearMap.id +
      (((-1 : ℤ) : ℝ) • (Matrix.meyerSymplecticForm (Fin 3)).flip
        (combo realClass (curveVec i))).smulRight (combo realClass (curveVec i)) from
    LinearMap.congr_fun h x
  refine (Pi.basisFun ℝ (Fin 3 ⊕ Fin 3)).ext fun a => ?_
  have ha : (Pi.basisFun ℝ (Fin 3 ⊕ Fin 3)) a = fun y => ((Pi.single a 1 : Vec 3) y : ℝ) := by
    funext y
    simp [Pi.single_apply, apply_ite (fun z : ℤ => (z : ℝ))]
  have hd := (chain_data ⟨i, by omega⟩).2 a
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, realEquiv,
    MonoidHom.comp_apply, Matrix.linearEquivHom_apply, coe_realHom, hc, ha]
  have hmat : (chain i : Aut 3) = chainAut ⟨i, by omega⟩ := by simp [chain, show i < 7 by omega]
  funext y
  rw [hmat, show (fun z => ((Pi.single a 1 : Vec 3) z : ℝ)) =
    (Int.castRingHom ℝ) ∘ (Pi.single a 1 : Vec 3) from rfl, ← RingHom.map_mulVec, hd]
  simp [Function.comp_def, meyerSymplecticForm_intCast, sub_eq_add_neg]

/-- The coordinates of an integral vector of genus three. -/
structure Coords where
  /-- The coordinates at the first classes of the handles. -/
  (a₀ a₁ a₂ : ℤ)
  /-- The coordinates at the second classes of the handles. -/
  (b₀ b₁ b₂ : ℤ)

namespace Coords

/-- The coordinates of a vector. -/
def of (v : Vec 3) : Coords :=
  ⟨v (.inl 0), v (.inl 1), v (.inl 2), v (.inr 0), v (.inr 1), v (.inr 2)⟩

/-- The intersection number in coordinates. -/
def form (u v : Coords) : ℤ :=
  u.a₀ * v.b₀ - u.b₀ * v.a₀ + (u.a₁ * v.b₁ - u.b₁ * v.a₁) + (u.a₂ * v.b₂ - u.b₂ * v.a₂)

/-- The vector `u + r v` in coordinates. -/
def add (u : Coords) (r : ℤ) (v : Coords) : Coords :=
  ⟨u.a₀ + r * v.a₀, u.a₁ + r * v.a₁, u.a₂ + r * v.a₂,
    u.b₀ + r * v.b₀, u.b₁ + r * v.b₁, u.b₂ + r * v.b₂⟩

/-- The intersection number of vectors is that of their coordinates. -/
theorem form_of (u v : Vec 3) : (of u).form (of v) = omega u v := by
  simp only [form, of, omega_apply, Fin.sum_univ_three]

/-- The coordinates of a sum. -/
theorem add_of (u v : Vec 3) (r : ℤ) : (of u).add r (of v) = of (u + r • v) := rfl

end Coords

/-- The chain acts on integral vectors by transvections. -/
theorem classMatrix_chainAut (i : Fin 7) (w : Vec 3) :
    classMatrix (chainAut i) *ᵥ w = w - omega w (chainCurve i) • chainCurve i := by
  suffices h : (classMatrix (chainAut i)).mulVecLin =
      LinearMap.id - (omega.flip (chainCurve i)).smulRight (chainCurve i) from
    LinearMap.congr_fun h w
  exact (Pi.basisFun ℤ (Fin 3 ⊕ Fin 3)).ext fun a => by
    simpa using (chain_data i).2 a

/-- The inverses act by the inverse transvections. -/
theorem classMatrix_chainAut_inv (i : Fin 7) (w : Vec 3) :
    classMatrix (chainAut i)⁻¹ *ᵥ w = w + omega w (chainCurve i) • chainCurve i := by
  have h : classMatrix (chainAut i) *ᵥ (w + omega w (chainCurve i) • chainCurve i) = w := by
    rw [classMatrix_chainAut, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      omega_self, smul_zero, add_zero, add_sub_cancel_right]
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec, ← classMatrix_mul, inv_mul_cancel, classMatrix_one, Matrix.one_mulVec]

/-- The effect of a first letter on the crossed vector of a word. -/
def letterStep (p : Fin 7 × Bool) (w : Coords) : Coords :=
  let c := Coords.of (chainCurve p.1)
  let k := Coords.of (chainVector p.1)
  cond p.2 ((w.add (-w.form c) c).add 1 k) ((w.add (-1) k).add ((w.add (-1) k).form c) c)

/-- The crossed vector of a word in the chain, by recursion. -/
def wordVector (l : List (Fin 7 × Bool)) : Coords := l.foldr letterStep ⟨0, 0, 0, 0, 0, 0⟩

/-- A letter as an element of the stabiliser. -/
def chainElement (p : Fin 7 × Bool) : wordStabilizer 3 := cond p.2 (chain p.1) (chain p.1)⁻¹

/-- The underlying automorphism of a letter. -/
theorem coe_chainElement (p : Fin 7 × Bool) : (chainElement p : Aut 3) = chainLetter p := by
  obtain ⟨i, e⟩ := p
  cases e <;> simp [chainElement, chainLetter, chain]

/-- The effect of a first letter. -/
theorem letterStep_of (p : Fin 7 × Bool) (w : Vec 3) : letterStep p (.of w) =
    .of (crossed (chainLetter p) + classMatrix (chainLetter p) *ᵥ w) := by
  obtain ⟨i, e⟩ := p
  have hi : (chain i : Aut 3) = chainAut i := by simp [chain]
  cases e
  · have h := crossed_mul (chain i)⁻¹ (chain i)
    rw [inv_mul_cancel, Subgroup.coe_one, crossed_one, Subgroup.coe_inv, hi, (chain_data i).1] at h
    simp only [letterStep, cond_false, Coords.add_of, Coords.form_of, chainLetter,
      eq_neg_of_add_eq_zero_left h.symm]
    rw [neg_add_eq_sub, ← Matrix.mulVec_sub, classMatrix_chainAut_inv, neg_one_smul,
      ← sub_eq_add_neg]
  · simp only [letterStep, cond_true, Coords.add_of, Coords.form_of, chainLetter,
      (chain_data i).1, classMatrix_chainAut]
    rw [one_smul, neg_smul, ← sub_eq_add_neg, add_comm]

/-- The recursion computes the crossed vector. -/
theorem crossed_chainWord (l : List (Fin 7 × Bool)) :
    .of (crossed ((l.map chainElement).prod : wordStabilizer 3).1) = wordVector l := by
  induction l with
  | nil => exact congrArg Coords.of crossed_one
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, wordVector, List.foldr_cons, ← wordVector, ← ih,
      letterStep_of, crossed_mul, coe_chainElement]

/-- The prefix sum of the cocycle of `k`, on words. -/
def wordSum : List (Fin 7 × Bool) → List (List (Fin 7 × Bool)) → ℤ
  | _, [] => 0
  | p, w :: l => -(wordVector p).form (wordVector (p ++ w)) + wordSum (p ++ w) l

/-- The prefix sum of the cocycle is computed on words. -/
theorem prefixSum_pairCocycle : ∀ (p : List (Fin 7 × Bool)) (l : List (List (Fin 7 × Bool))),
    prefixSum pairCocycle (p.map chainElement).prod (l.map fun w => (w.map chainElement).prod) =
      wordSum p l
  | _, [] => rfl
  | p, w :: l => by
    rw [List.map_cons, prefixSum, wordSum, pairCocycle_eq, ← List.prod_append, ← List.map_append,
      ← Coords.form_of, crossed_chainWord, crossed_chainWord, prefixSum_pairCocycle]

/-- The prefix sum of Meyer's signature is read off the certificates. -/
theorem prefixSum_sigma (r : List (wordStabilizer 3 × (Fin 6 → ℤ))) :
    ∀ (l : List (wordStabilizer 3 × (Fin 6 → ℤ))) (ds : List (ℤ × (Fin 6 → ℤ) × ℤ)),
      (∀ p ∈ l ++ r, ActsAs (Matrix.meyerSymplecticForm (Fin 3)) realClass (-1) p.2
        (realEquiv 3 p.1)) →
      IsCertified (-1) (l.map fun p => ((-1 : ℤ), p.2)) (r.map Prod.snd) ds →
      prefixSum sigma (l.map Prod.fst).prod (r.map Prod.fst) = (ds.map fun e => e.2.2).sum := by
  induction r with
  | nil =>
    intro l ds _ h
    cases ds with
    | nil => rfl
    | cons e ds => exact h.elim
  | cons q r ih =>
    intro l ds hl h
    cases ds with
    | nil => exact h.elim
    | cons e ds =>
      obtain ⟨h₁, h₂⟩ := h
      have := ih (l ++ [q]) ds (by simpa using hl) (by simpa using h₂)
      rw [List.map_append, List.prod_append] at this
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      rw [List.map_cons, prefixSum, this, List.map_cons, List.sum_cons,
        show sigma (l.map Prod.fst).prod q.1 = e.2.2 from
          sig_eq_of_certificate (ρ := realEquiv 3) Matrix.meyerSymplecticForm_isAlt form_realClass
            (Or.inr rfl) (fun p hp => hl p (List.mem_append_left _ hp)) (hl q (by simp)) h₁]

/-- The certificates of the chain word of the twist of one handle. -/
def oneHandleCertificate : List (ℤ × (Fin 6 → ℤ) × ℤ) :=
  [(1, ![1, 0, 0, 0, 0, 0], 0),
      (1, ![-1, -1, 0, 0, 0, 0], 1),
      (2, ![1, -1, 0, 0, 0, 0], 1),
      (3, ![-2, -1, 0, 0, 0, 0], 1),
      (2, ![0, -1, 0, 0, 0, 0], 1),
      (2, ![-1, 0, 0, 0, 0, 0], 1),
      (4, ![-1, -2, 0, 0, 0, 0], 1),
      (3, ![-1, 1, 0, 0, 0, 0], 1),
      (2, ![-1, -1, 0, 0, 0, 0], 1),
      (1, ![0, 1, 0, 0, 0, 0], 0),
      (1, ![-1, 0, 0, 0, 0, 0], 0)]

/-- The certificates of the chain word of the twist of two handles. -/
def twoHandleCertificate : List (ℤ × (Fin 6 → ℤ) × ℤ) :=
  [(1, ![1, 0, 0, 0, 0, 0], 0),
      (1, ![0, 0, 0, 1, 0, 0], 0),
      (1, ![1, 0, 1, 0, 0, 0], 0),
      (1, ![-1, -1, 0, -1, 0, 0], 1),
      (2, ![1, -1, 0, 1, 0, 0], 1),
      (3, ![-2, -1, -3, -2, 0, 0], 1),
      (4, ![2, -1, 1, -2, 0, 0], 1),
      (5, ![-3, -1, 1, -2, 0, 0], 1),
      (3, ![0, -1, 1, 1, 0, 0], 1),
      (2, ![-1, -1, -1, 0, 0, 0], 1),
      (2, ![0, -1, -1, -1, 0, 0], 1),
      (1, ![0, 1, 1, 0, 0, 0], 0),
      (1, ![0, 1, 1, 0, 0, 0], 0),
      (1, ![-1, -2, -1, 1, 0, 0], -1),
      (2, ![1, 2, 3, -1, 0, 0], 1),
      (5, ![-4, -3, -2, -1, 0, 0], 1),
      (4, ![0, -3, -2, -1, 0, 0], 1),
      (3, ![0, 0, -2, -1, 0, 0], 1),
      (2, ![0, 0, 0, -1, 0, 0], 1),
      (2, ![-1, 0, 0, 0, 0, 0], 1),
      (4, ![-1, -2, 0, 0, 0, 0], 1),
      (6, ![-1, -2, -3, 0, 0, 0], 1),
      (8, ![-1, -2, -3, -4, 0, 0], 1),
      (5, ![-1, 3, 2, 1, 0, 0], 1),
      (2, ![-1, 1, 2, 1, 0, 0], -1),
      (1, ![0, -1, -1, 0, 0, 0], 0),
      (1, ![0, 1, 1, 0, 0, 0], 0),
      (1, ![-1, -1, -1, 0, 0, 0], 1),
      (1, ![0, -1, -1, -1, 0, 0], 1),
      (2, ![1, 1, -1, 0, 0, 0], 1),
      (6, ![-2, 1, -1, -3, 0, 0], 1),
      (5, ![-2, 1, -1, 2, 0, 0], 1),
      (4, ![-2, -3, -1, -2, 0, 0], 1),
      (3, ![1, 0, -1, 1, 0, 0], 1),
      (2, ![-1, 0, -1, -1, 0, 0], 1),
      (1, ![0, 1, 0, 1, 0, 0], 0),
      (1, ![-1, 0, 0, 0, 0, 0], 0),
      (1, ![0, -1, 0, 0, 0, 0], 0),
      (1, ![0, 0, -1, 0, 0, 0], 0)]

/-- The finite checks on the handle words. -/
theorem checks_handle :
    IsCertified (-1) [((-1 : ℤ), curveVec 1)]
        ((handleLetters 0).tail.map fun i : Fin 7 => curveVec i) oneHandleCertificate ∧
      IsCertified (-1) [((-1 : ℤ), curveVec 1)]
        ((handleLetters 1).tail.map fun i : Fin 7 => curveVec i) twoHandleCertificate ∧
      wordSum [(1, true)] ((handleLetters 0).tail.map fun i => [(i, true)]) = 12 ∧
      wordSum [(1, true)] ((handleLetters 1).tail.map fun i => [(i, true)]) = 40 := by
  decide +kernel

/-- The word of the shift mover. -/
def shiftLetters : List (Fin 7 × Bool) := positive [2, 3, 1, 2, 4, 5, 3, 4]

/-- The word of the skip mover. -/
def skipLetters : List (Fin 7 × Bool) := positive [4, 5, 3, 4]

/-- The word of the mover of the curve round three holes. -/
def widenLetters : List (Fin 7 × Bool) :=
  ([6, 5, 4, 0, 3, 2, 4, 3, 5, 6, 4, 5] : List (Fin 7)).map (fun i => (i, false)) ++
    positive [1, 2, 3, 4]

/-- The word of the mover of the other boundary circle. -/
def otherLettersWord : List (Fin 7 × Bool) := positive [4, 3, 2, 1, 1, 2, 3, 4]

/-- The inverse of a word. -/
def invLetters (l : List (Fin 7 × Bool)) : List (Fin 7 × Bool) :=
  (l.map fun p => (p.1, !p.2)).reverse

/-- The finite checks on the crossed vectors of the relations. -/
theorem checks_vector :
    (∀ l ∈ [shiftLetters, skipLetters, widenLetters, otherLettersWord],
      wordSum l [[(0, true)], invLetters l] = 0) ∧
    (∀ i j : Fin 7, (i.val + 1 = j.val ∧ 1 ≤ i.val ∨ i = 0 ∧ j = 4) →
      wordSum [(i, true), (j, true)] [[(i, true)], invLetters [(i, true), (j, true)]] = 0) ∧
    wordSum [(0, true)] [conjLetters skipLetters, conjLetters shiftLetters] = 0 ∧
    wordSum [(1, true)] [[(3, true)], [(5, true)], conjLetters widenLetters] = 0 ∧
    wordSum [(1, true)] ((chainLetters.map fun i => [((Fin.ofNat 7 i : Fin 7), true)])) = 12 ∧
    wordSum [(0, true)] [conjLetters otherLettersWord] = 0 := by
  decide +kernel

/-- The product of an inverse word. -/
theorem prod_invLetters (l : List (Fin 7 × Bool)) :
    ((invLetters l).map chainElement).prod = ((l.map chainElement).prod)⁻¹ := by
  induction l with
  | nil => simp [invLetters]
  | cons p l ih =>
    rw [show invLetters (p :: l) = invLetters l ++ [(p.1, !p.2)] by simp [invLetters],
      List.map_append, List.prod_append, ih, List.map_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one, _root_.mul_inv_rev]
    obtain ⟨i, e⟩ := p
    cases e <;> simp [chainElement]

/-- **The core in genus three.** -/
theorem genusThree_core {r : ℚ} {d : wordStabilizer 3 → ℚ} (hd : IsCoreFun r d) :
    r = 3 ∧ (∀ i ≤ 6, d (chain i) = 3) ∧ d (handleTwist 1 2) = 0 ∧ d (handleTwist 2 1) = -8 := by
  obtain ⟨hconj, hbraidSum, hL, hR, hC, hO⟩ := checks_vector
  obtain ⟨⟨hC', hO', hL', hR'⟩, hother, hlan⟩ := checks (-1) (by simp)
  set x := d (chain 1)
  -- conjugates of the chain have the values of the chain
  have hmove : ∀ (l : List (Fin 7 × Bool)) (i : Fin 7), wordSum l [[(i, true)], invLetters l] = 0 →
      d ((l.map chainElement).prod * chain i * ((l.map chainElement).prod)⁻¹) = d (chain i) := by
    intro l i h
    have h0 := hd.apply_conj (s := ((-1 : ℤ) : ℝ)) (by norm_num)
      (v := combo realClass (curveVec i))
      (actsAs_chain i (by omega)) (l.map chainElement).prod
    have h1 := prefixSum_pairCocycle l [[(i, true)], invLetters l]
    rw [h] at h1
    simp only [List.map_cons, List.map_nil, prod_invLetters, List.prod_cons, List.prod_nil,
      mul_one, chainElement, cond_true] at h1
    rw [h0, h1]
    simp
  have hstep : ∀ i j : Fin 7, (i.val + 1 = j.val ∧ 1 ≤ i.val ∨ i = 0 ∧ j = 4) →
      d (chain j) = d (chain i) := by
    intro i j hij
    have hb : chain i * chain j * chain i = chain j * chain i * chain j := by
      rcases hij with ⟨h₁, h₂⟩ | ⟨rfl, rfl⟩
      · have := chain_braid.1 i h₂ (by omega)
        rwa [h₁] at this
      · exact chain_braid.2
    have h := hmove [(i, true), (j, true)] i (hbraidSum i j hij)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      chainElement, cond_true] at h
    rw [← h, show chain i * chain j * chain i * (chain i * chain j)⁻¹ = chain j by
      rw [hb]; group]
  have hx : ∀ i ≤ 6, d (chain i) = x := by
    intro i hi
    have h2 : d (chain 2) = d (chain 1) := hstep 1 2 (Or.inl ⟨rfl, le_rfl⟩)
    have h3 : d (chain 3) = d (chain 2) := hstep 2 3 (Or.inl ⟨rfl, by decide⟩)
    have h4 : d (chain 4) = d (chain 3) := hstep 3 4 (Or.inl ⟨rfl, by decide⟩)
    have h5 : d (chain 5) = d (chain 4) := hstep 4 5 (Or.inl ⟨rfl, by decide⟩)
    have h6 : d (chain 6) = d (chain 5) := hstep 5 6 (Or.inl ⟨rfl, by decide⟩)
    have h0 : d (chain 4) = d (chain 0) := hstep 0 4 (Or.inr ⟨rfl, rfl⟩)
    interval_cases i <;> linarith
  -- the words
  have eW : ∀ l : List (Fin 7 × Bool), ((conjLetters l).map chainElement).prod =
      (l.map chainElement).prod * chain 0 * ((l.map chainElement).prod)⁻¹ := by
    intro l
    rw [show conjLetters l = l ++ (0, true) :: invLetters l from rfl, List.map_append,
      List.prod_append, List.map_cons, List.prod_cons, prod_invLetters, chainElement]
    simp [mul_assoc]
  have eSk : ((conjLetters skipLetters).map chainElement).prod = lanternWord chain 1 := by
    rw [eW]; simp [lanternWord, skipMover, skipLetters, positive, chainElement, mul_assoc]
  have eSh : ((conjLetters shiftLetters).map chainElement).prod = lanternWord chain 0 := by
    rw [eW]
    simp [lanternWord, shiftMover, skipMover, shiftLetters, positive, chainElement, mul_assoc]
  have eWd : ((conjLetters widenLetters).map chainElement).prod = lanternWord chain 2 := by
    rw [eW]; simp [lanternWord, widenMover, widenLetters, positive, chainElement, mul_assoc]
  have eOt : ((conjLetters otherLettersWord).map chainElement).prod = otherWord chain := by
    rw [eW]; simp [otherWord, otherMover, otherLettersWord, positive, chainElement, mul_assoc]
  have dconj : ∀ l ∈ [shiftLetters, skipLetters, widenLetters, otherLettersWord],
      d ((conjLetters l).map chainElement).prod = x := fun l hl => by
    rw [eW, ← hx 0 (by omega)]
    exact hmove l 0 (hconj l hl)
  have aconj : ∀ (l : List (Fin 7 × Bool)) (w : List (ℤ × (Fin 6 → ℤ))) (b : Fin 6 → ℤ),
      w = l.map (fun p => (cond p.2 (-1) 1, curveVec p.1)) → actWord w (curveVec 0) = b →
      ActsAs (Matrix.meyerSymplecticForm (Fin 3)) realClass (-1) b
        (realEquiv 3 ((conjLetters l).map chainElement).prod) := by
    intro l w b hw hb
    rw [eW]
    have h := actsAs_conj (ρ := realEquiv 3) Matrix.meyerSymplecticForm_isAlt form_realClass
      (actsAs_chain 0 (by omega))
      (l.map fun p => (chainElement p, (cond p.2 (-1) 1 : ℤ), curveVec p.1)) (fun p hp => by
        obtain ⟨⟨i, e⟩, -, rfl⟩ := List.mem_map.1 hp
        cases e
        · exact actsAs_inv Matrix.meyerSymplecticForm_isAlt (actsAs_chain i (by omega))
        · exact actsAs_chain i (by omega))
      (b' := b) (by rw [List.map_map]; exact hw ▸ hb)
    simpa [List.map_map, Function.comp_def] using h
  have aSh := aconj shiftLetters _ (lanternVec 0) rfl (hlan 0)
  have aSk := aconj skipLetters _ (lanternVec 1) rfl (hlan 1)
  have aWd := aconj widenLetters _ (lanternVec 2) rfl (hlan 2)
  have aOt := aconj otherLettersWord _ ![-1, 0, -1, 0, 0, 0] rfl hother
  -- the four products
  have pL := hd.apply_prod (chain 0) [lanternWord chain 1, lanternWord chain 0]
  have gL : prefixSum pairCocycle (chain 0) [lanternWord chain 1, lanternWord chain 0] = 0 := by
    rw [← hL, ← prefixSum_pairCocycle]
    simp [eSk, eSh, chainElement]
  have sL : prefixSum sigma (chain 0) [lanternWord chain 1, lanternWord chain 0] = 0 := by
    have := prefixSum_sigma [(lanternWord chain 1, lanternVec 1),
      (lanternWord chain 0, lanternVec 0)] [(chain 0, curveVec 0)] _
      (by simp [eSk ▸ aSk, eSh ▸ aSh, actsAs_chain 0 (by omega)]) hL'
    simpa using this
  have pR := hd.apply_prod (chain 1) [chain 3, chain 5, lanternWord chain 2]
  have gR : prefixSum pairCocycle (chain 1) [chain 3, chain 5, lanternWord chain 2] = 0 := by
    rw [← hR, ← prefixSum_pairCocycle]
    simp [eWd, chainElement]
  have sR : prefixSum sigma (chain 1) [chain 3, chain 5, lanternWord chain 2] = 1 := by
    have := prefixSum_sigma [(chain 3, curveVec 3), (chain 5, curveVec 5),
      (lanternWord chain 2, lanternVec 2)] [(chain 1, curveVec 1)] _
      (by simp [eWd ▸ aWd, actsAs_chain 1 (by omega), actsAs_chain 3 (by omega),
        actsAs_chain 5 (by omega)]) hR'
    simpa using this
  have pC := hd.apply_prod (chain 1) (chainLetters.map chain)
  have gC : prefixSum pairCocycle (chain 1) (chainLetters.map chain) = 12 := by
    rw [← hC, ← prefixSum_pairCocycle]
    simp [chainLetters, chainElement, Fin.ofNat]
  have sC : prefixSum sigma (chain 1) (chainLetters.map chain) = 7 := by
    have := prefixSum_sigma (chainLetters.map fun i => (chain i, curveVec i))
      [(chain 1, curveVec 1)] (chainCertificate (-1)) (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · rw [List.mem_singleton.1 hp]; exact actsAs_chain 1 (by omega)
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
          exact actsAs_chain i (by fin_cases hi <;> omega))
      (by rw [List.map_map]; exact hC')
    simpa [chainLetters, chainCertificate] using this
  have pO := hd.apply_prod (chain 0) [otherWord chain]
  have gO : prefixSum pairCocycle (chain 0) [otherWord chain] = 0 := by
    rw [← hO, ← prefixSum_pairCocycle]
    simp [eOt, chainElement]
  have sO : prefixSum sigma (chain 0) [otherWord chain] = 1 := by
    have h2 : IsCertified (-1) [((-1 : ℤ), curveVec 0)] [![-1, 0, -1, 0, 0, 0]]
        [(1, ![0, 0, 0, 1, 0, 0], 1)] := by simpa using hO'
    have := prefixSum_sigma [(otherWord chain, ![-1, 0, -1, 0, 0, 0])] [(chain 0, curveVec 0)] _
      (by simp [eOt ▸ aOt, actsAs_chain 0 (by omega)]) h2
    simpa using this
  rw [gL, sL] at pL
  rw [gR, sR] at pR
  rw [gC, sC] at pC
  rw [gO, sO] at pO
  have d1 := eSk ▸ dconj skipLetters (by simp)
  have d0 := eSh ▸ dconj shiftLetters (by simp)
  have d2 := eWd ▸ dconj widenLetters (by simp)
  have dO := eOt ▸ dconj otherLettersWord (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, mul_one, d1, d0, d2, hx 0 (by omega), hx 1 (by omega), hx 3 (by omega),
    hx 5 (by omega), dO, chainLetters, hx 2 (by omega)] at pL pR pC pO
  rw [← mul_assoc, chain_lantern] at pL
  rw [show chain 1 * (chain 3 * (chain 5 * lanternWord chain 2)) =
    chain 1 * chain 3 * chain 5 * lanternWord chain 2 by simp [mul_assoc]] at pR
  rw [show chain 1 * (chain 2 * (chain 3 * (chain 1 * (chain 2 * (chain 3 * (chain 1 * (chain 2 *
    (chain 3 * (chain 1 * (chain 2 * chain 3)))))))))) = chain 0 * otherWord chain by
      rw [← chain_chain]; simp [pow_succ, mul_assoc]] at pC
  push_cast at pL pR pC pO
  have hxv : x = 3 := by linarith
  have hr : r = 3 := by linarith
  refine ⟨hr, fun i hi => (hx i hi).trans hxv, ?_⟩
  -- the handle twists
  have hword : ∀ (l : List (Fin 7)) (ds : List (ℤ × (Fin 6 → ℤ) × ℤ)),
      IsCertified (-1) [((-1 : ℤ), curveVec 1)] (l.map fun i : Fin 7 => curveVec i) ds →
      d (((1 :: l : List (Fin 7))).map fun i : Fin 7 => chain i).prod = 3 * (l.length + 1) -
        wordSum [(1, true)] (l.map fun i => [(i, true)]) - 3 * (ds.map fun e => e.2.2).sum := by
    intro l ds hds
    have h := hd.apply_prod (chain 1) (l.map fun i : Fin 7 => chain i)
    have hg : prefixSum pairCocycle (chain 1) (l.map fun i : Fin 7 => chain i) =
        wordSum [(1, true)] (l.map fun i => [(i, true)]) := by
      rw [← prefixSum_pairCocycle]
      simp [chainElement, List.map_map, Function.comp_def]
    have hs := prefixSum_sigma (l.map fun i : Fin 7 => (chain i, curveVec i))
      [(chain 1, curveVec 1)] ds (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · rw [List.mem_singleton.1 hp]; exact actsAs_chain 1 (by omega)
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
          exact actsAs_chain i (by omega))
      (by rw [List.map_map]; exact hds)
    have hsum : ((l.map fun i : Fin 7 => chain i).map d).sum = 3 * (l.length : ℚ) := by
      rw [List.map_map, Function.comp_def, List.map_congr_left (g := fun _ : Fin 7 => (3 : ℚ))
        fun i _ => (hx i (Nat.le_of_lt_succ i.isLt)).trans hxv]
      simp [mul_comm]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_map,
      Function.comp_def] at hs
    rw [List.map_cons, List.prod_cons, show ((1 : Fin 7) : ℕ) = 1 from rfl, h, hg, hsum, hr,
      (hx 1 (by omega)).trans hxv]
    rw [show prefixSum sigma (chain 1) (l.map fun i : Fin 7 => chain i) = _ from hs]
    push_cast
    ring
  obtain ⟨k1, k2, w1, w2⟩ := checks_handle
  have e1 := hword _ _ k1
  have e2 := hword _ _ k2
  rw [w1, show (1 :: (handleLetters 0).tail : List (Fin 7)) = handleLetters 0 from rfl,
    chain_handleTwist.1, hd.apply_inv] at e1
  rw [w2, show (1 :: (handleLetters 1).tail : List (Fin 7)) = handleLetters 1 from rfl,
    chain_handleTwist.2, hd.apply_inv] at e2
  norm_num [handleLetters, oneHandleCertificate, twoHandleCertificate] at e1 e2
  constructor <;> linarith

end FiniteTypeFoundations.MoritaCore
