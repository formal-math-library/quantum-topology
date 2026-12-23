import Canon.Bridge.Proofs.KhovanovRozansky.OutsideClosure
import Canon.Lemmas.KhovanovRozansky.ForgetBijective

/-!
# Maps given by a matrix in one tensor factor

A matrix on the basis elements of one tensor factor of a marked link diagram gives a map of its
chains, tensored with the identities of the other factors.  Matrices of one factor multiply, those
of two factors that change the parity anticommute, and the differential of the factorizations is the
sum of the maps given by the matrices of the factors.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.factorMap`: the map given by a matrix.

## Main results

* `Canon.Bridge.KhovanovRozansky.factorDifferential_factorMap_add`: the anticommutator with the
  differential is the one with the matrix of the factor.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking DiscMatching)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genDeg genFinset)
open MatrixFactorization (paritySign HasDegree)

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The map given in the factor `r` by a matrix, tensored with the identities of the others. -/
def factorMap (r : m.Position)
    (A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ) :
    m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  ∑ a ∈ genFinset n (m.kind r), ∑ b ∈ genFinset n (m.kind r), A b a • m.replaceGen n r a b

/-- The value of the map given by a matrix. -/
theorem factorMap_apply (r : m.Position)
    (A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ)
    (v : m.Chain n) :
    factorMap m n r A v = ∑ a ∈ genFinset n (m.kind r), ∑ b ∈ genFinset n (m.kind r),
      A b a • m.replaceGen n r a b v := by
  simp only [factorMap, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The differential of the factorizations is the sum of the matrices of the factors. -/
theorem factorDifferential_eq_sum (v : m.Chain n) :
    m.factorDifferential n v = ∑ r, factorMap m n r (m.dEntry n r) v := by
  simp only [factorMap_apply, factorDifferential_eq_sum_replaceGen]

/-- Matrices of one factor multiply. -/
theorem factorMap_factorMap_self (r : m.Position)
    (A B : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ)
    (v : m.Chain n) :
    factorMap m n r A (factorMap m n r B v) =
      factorMap m n r (fun c a => ∑ b ∈ genFinset n (m.kind r), A c b * B b a) v := by
  classical
  have h : ∀ a c, c ∈ genFinset n (m.kind r) →
      ∑ a' ∈ genFinset n (m.kind r), ∑ b ∈ genFinset n (m.kind r), A b a' •
        m.replaceGen n r a' b (B c a • m.replaceGen n r a c v) =
      ∑ b ∈ genFinset n (m.kind r), (A b c * B c a) • m.replaceGen n r a b v := by
    intro a c hc
    rw [Finset.sum_eq_single_of_mem c hc fun a' _ ha' => Finset.sum_eq_zero fun b _ => ?_]
    · simp only [map_smul, replaceGen_replaceGen_self, if_true, smul_smul]
    · rw [map_smul, replaceGen_replaceGen_self, if_neg ha', smul_zero, smul_zero]
  simp only [factorMap_apply, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun c hc => h a c hc, Finset.sum_comm]

/-- Matrices of two factors that change the parity and keep the cohomological degree anticommute. -/
theorem factorMap_factorMap_of_ne {r c : m.Position} (hrc : r ≠ c)
    {A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    {B : FactorGen n (m.kind c) → FactorGen n (m.kind c) → MvPolynomial m.MarkVar ℚ}
    (hA : ∀ b a, A b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
      (genHeight n (m.kind r) a : ZMod 2) + (genHeight n (m.kind r) b : ZMod 2) = 0)
    (hB : ∀ b a, B b a ≠ 0 → genParity n (m.kind c) a + genParity n (m.kind c) b = 1)
    (v : m.Chain n) :
    factorMap m n r A (factorMap m n c B v) = -factorMap m n c B (factorMap m n r A v) := by
  have h : ∀ a b a' b', A b a • m.replaceGen n r a b (B b' a' • m.replaceGen n c a' b' v) =
      -(B b' a' • m.replaceGen n c a' b' (A b a • m.replaceGen n r a b v)) := by
    intro a b a' b'
    by_cases h₀ : A b a = 0
    · simp [h₀]
    by_cases h₁ : B b' a' = 0
    · simp [h₁]
    rw [map_smul, map_smul, replaceGen_replaceGen_comm m n hrc, (hA b a h₀).1, (hA b a h₀).2,
      hB b' a' h₁, one_mul, zero_mul, add_zero, show paritySign (1 : ZMod 2) = -1 from rfl,
      neg_one_zsmul, smul_neg, smul_neg, smul_comm]
  simp only [factorMap_apply, map_sum, h, Finset.sum_neg_distrib]
  refine congrArg Neg.neg ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)))

open Classical in
/-- A scalar matrix gives the multiplication by the scalar. -/
theorem factorMap_scalar (r : m.Position) (p : MvPolynomial m.MarkVar ℚ) (v : m.Chain n) :
    factorMap m n r (fun b a => if b = a then p else 0) v = p • v := by
  have h : ∀ a ∈ genFinset n (m.kind r), ∑ b ∈ genFinset n (m.kind r),
      (if b = a then p else 0) • m.replaceGen n r a b v = p • m.replaceGen n r a a v := by
    intro a ha
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hb => by rw [if_neg hb, zero_smul], if_pos rfl]
  rw [factorMap_apply, Finset.sum_congr rfl h, ← Finset.smul_sum]
  refine congrArg (p • ·) (Finsupp.ext fun γ => ?_)
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem (γ r)
    (_root_.KhovanovRozansky.LinkMarking.mem_genFinset n _) fun b _ hb => by
      rw [replaceGen_apply', if_neg hb.symm], replaceGen_apply', if_pos rfl, exchangeSign,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_mul, zero_mul, add_zero,
    Function.update_eq_self]
  exact one_smul _ _

/-- The anticommutator of the differential with the map of a matrix that changes the parity is given
by the anticommutator of the matrices. -/
theorem factorDifferential_factorMap_add (r : m.Position)
    {A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    (hA : ∀ b a, A b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
      genHeight n (m.kind r) a = genHeight n (m.kind r) b)
    (v : m.Chain n) :
    m.factorDifferential n (factorMap m n r A v) + factorMap m n r A (m.factorDifferential n v) =
      factorMap m n r (fun c a => ∑ b ∈ genFinset n (m.kind r),
        (m.dEntry n r c b * A b a + A c b * m.dEntry n r b a)) v := by
  classical
  rw [factorDifferential_eq_sum, factorDifferential_eq_sum, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single r (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ r) h]
  · rw [factorMap_factorMap_self, factorMap_factorMap_self]
    simp only [factorMap_apply, ← Finset.sum_add_distrib, ← add_smul]
  · rw [factorMap_factorMap_of_ne m n hs (dEntry_ne_zero m n s) fun b a h => (hA b a h).1,
      neg_add_cancel]

variable {m n}

/-- A homogeneous polynomial adds its degree. -/
theorem hasTridegree_polySMul {q : MvPolynomial m.MarkVar ℚ} {k : ℤ} (hq : HasDegree q k)
    {v : m.Chain n} {ε : ZMod 2} {i j : ℤ} (hv : m.HasTridegree n ε i j v) :
    m.HasTridegree n ε i (j + k) (q • v) := by
  classical
  intro γ a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul q (v γ) ha)
  obtain ⟨h₁, h₂, h₃⟩ := hv γ c hc
  refine ⟨h₁, h₂, ?_⟩
  have h := (_root_.KhovanovRozansky.weight_two_eq b).symm.trans
    (hq (MvPolynomial.mem_support_iff.1 hb))
  rw [map_add, Nat.cast_add]
  linarith

/-- The degrees of the map of a matrix that changes the parity. -/
theorem hasTridegree_factorMap {r : m.Position}
    {A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    (hA : ∀ b a, A b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
      genHeight n (m.kind r) a = genHeight n (m.kind r) b) {k : ℤ}
    (hk : ∀ b a, HasDegree (A b a) (genDeg n (m.kind r) a + k - genDeg n (m.kind r) b))
    {v : m.Chain n} {ε : ZMod 2} {i j : ℤ} (hv : m.HasTridegree n ε i j v) :
    m.HasTridegree n (ε + 1) i (j + k) (factorMap m n r A v) := by
  rw [factorMap_apply]
  refine Finset.sum_induction _ _ (fun _ _ => hasTridegree_add) (hasTridegree_zero m _ _ _)
    fun a _ => Finset.sum_induction _ _ (fun _ _ => hasTridegree_add) (hasTridegree_zero m _ _ _)
      fun b _ => ?_
  by_cases h : A b a = 0
  · rw [h, zero_smul]
    exact hasTridegree_zero m _ _ _
  obtain ⟨hp, hh⟩ := hA b a h
  have := hasTridegree_polySMul (hk b a) (hasTridegree_replaceGen m hv r a b)
  rwa [hh, sub_self, add_zero, CharTwo.sub_eq_add, add_comm (genParity n (m.kind r) b), hp,
    show j + (genDeg n (m.kind r) b - genDeg n (m.kind r) a) +
      (genDeg n (m.kind r) a + k - genDeg n (m.kind r) b) = j + k by ring] at this

/-- The map of a matrix in a factor inside is linear over the outside. -/
theorem isOutsideLinear_factorMap {P : m.Position ≃. m.Position} {M : m.MarkVar ≃. m.MarkVar}
    (hP : ∀ r r', r' ∈ P r → r' = r) (hM : ∀ x x', x' ∈ M x → x' = x) {r : m.Position}
    (hr : P r = none)
    {A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    (hA : ∀ b a, A b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
      genHeight n (m.kind r) a = genHeight n (m.kind r) b) :
    DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0
      ((factorMap m n r A).restrictScalars ℚ) := by
  refine ⟨fun x x' hx v => ?_, fun s s' hs e a b v => ?_⟩
  · obtain rfl := hM x x' hx
    exact map_smul (factorMap m n r A) _ v
  · obtain rfl := hP s s' hs
    have hne : r ≠ s' := by
      rintro rfl
      rw [hs] at hr
      exact Option.some_ne_none _ hr
    rw [one_mul, zero_mul, Int.negOnePow_zero, Units.val_one, mul_one]
    show factorMap m n r A _ = _ • m.replaceGen n s' a b (factorMap m n r A v)
    simp only [factorMap_apply, map_sum, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases h : A b' a' = 0
    · simp [h]
    obtain ⟨hp, hh⟩ := hA b' a' h
    rw [replaceGen_replaceGen_comm m n hne, hp, hh, CharTwo.add_self_eq_zero, one_mul, zero_mul,
      add_zero, smul_comm]

end Canon.Bridge.KhovanovRozansky

end
