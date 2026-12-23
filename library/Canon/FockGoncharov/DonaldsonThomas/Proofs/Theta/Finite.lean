import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence
import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ExchangeableBlock
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Reindex

/-!
# Theta functions are finite when there is a cluster Donaldson–Thomas transformation

The theta functions of the diagrams with principal coefficients of the seeds of one mutation class
correspond under mutations, by a piecewise linear change of labels.  A Donaldson–Thomas
transformation puts the negatives of the basic exponents among the cluster monomials; as the
labels of finite theta functions are closed under addition, all theta functions are then finite,
in every seed.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.thetaCoeff`: the coefficients of a theta function.
* `GarsideBaxter.DonaldsonThomas.thetaMutation`: the change of labels.

## Main statements

* `GarsideBaxter.DonaldsonThomas.thetaElement_mutation`: one element in adjacent seeds.
* `GarsideBaxter.DonaldsonThomas.hasFiniteThetas_of_dt`: all theta functions are finite.
-/

open Cluster Matrix Finset

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J}

/-- The exchangeable indices of the seed with principal coefficients. -/
abbrev exIndices (ex : Finset J) : Finset (J ⊕ J) :=
  ex.map Function.Embedding.inl

/-- An exchangeable index as one of the seed with principal coefficients. -/
def exIndex (k : ex) : exIndices ex :=
  ⟨.inl k.1, Finset.mem_map_of_mem _ k.2⟩

omit [Fintype J] [DecidableEq J] in
/-- The value of an exchangeable index. -/
theorem coe_exIndex (k : ex) : ((exIndex k : exIndices ex) : J ⊕ J) = .inl k.1 := rfl

omit [Fintype J] [DecidableEq J] in
/-- Every exchangeable index comes from one. -/
theorem exists_exIndex_eq (j : exIndices ex) : ∃ i, exIndex i = j := by
  obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
  exact ⟨⟨i, hi⟩, Subtype.ext hij⟩

omit [Fintype J] [DecidableEq J] in
/-- Different exchangeable indices stay different. -/
theorem exIndex_injective : Function.Injective (exIndex (ex := ex)) := fun _ _ h =>
  Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))

/-- The exchangeable indices of the two seeds. -/
def exEquiv (ex : Finset J) : ex ≃ exIndices ex :=
  Equiv.ofBijective exIndex ⟨exIndex_injective, exists_exIndex_eq⟩

/-- The matrix with principal coefficients of a seed with the matrix `η` and the exchangeable
indices `ex`. -/
abbrev prinMatrix (η : Matrix J J ℤ) (ex : Finset J) : Matrix (J ⊕ J) (exIndices ex) ℤ :=
  principalCoefficientMatrix (Matrix.of fun i (j : ex) => η j.1 i) fun _ => 1

/-- Without multipliers the coordinates of exponents are unchanged. -/
theorem dualBasisPoint_one {ι : Type*} [Fintype ι] (g : ι → ℤ) :
    dualBasisPoint (fun _ : ι => (1 : ℕ+)) g = g := by
  funext i
  simp [dualBasisPoint, multiplierLcm_one]

/-- Without multipliers every exponent is one of `M°`. -/
theorem isMultiplierExponent_one {ι : Type*} [Fintype ι] (g : ι → ℤ) :
    IsMultiplierExponent (fun _ : ι => (1 : ℕ+)) g := fun i => by
  simp [multiplierLcm_one]

/-- The upper part with principal coefficients. -/
theorem prinMatrix_inl (η : Matrix J J ℤ) (a : J) (j : ex) :
    prinMatrix η ex (.inl a) (exIndex j) = η j a := rfl

/-- The lower part with principal coefficients. -/
theorem prinMatrix_inr (η : Matrix J J ℤ) (a : J) (j : ex) :
    prinMatrix η ex (.inr a) (exIndex j) = if a = j.1 then 1 else 0 := by
  simp only [principalCoefficientMatrix, exIndex, multiplierLcm_one, of_apply, Sum.elim_inr,
    Sum.elim_inl, id]
  split_ifs <;> simp_all

omit [Fintype J] [DecidableEq J] in
/-- The coordinates of a degree at the exchangeable indices are its values. -/
theorem degreeCoord_eq (ν : exIndices ex →₀ ℕ) (a : ex) :
    degreeCoord ν a.1 = (ν (exIndex a) : ℤ) := by
  rw [degreeCoord, Finset.sum_eq_single (exIndex a)]
  · simp [coe_exIndex]
  · intro j _ hj
    obtain ⟨b, rfl⟩ := exists_exIndex_eq j
    rw [if_neg]
    simp only [coe_exIndex, Sum.elim_inl, id]
    exact fun h => hj (congrArg exIndex (Subtype.ext h.symm))
  · simp

omit [Fintype J] [DecidableEq J] in
/-- A degree has no coordinates at the frozen indices. -/
theorem degreeCoord_of_notMem (ν : exIndices ex →₀ ℕ) {a : J} (ha : a ∉ ex) :
    degreeCoord ν a = 0 :=
  Finset.sum_eq_zero fun j _ => by
    obtain ⟨b, rfl⟩ := exists_exIndex_eq j
    rw [if_neg]
    simp only [coe_exIndex, Sum.elim_inl, id]
    exact fun h => ha (h ▸ b.2)

omit [DecidableEq J] in
/-- A sum against a degree only has exchangeable terms. -/
theorem sum_mul_degreeCoord (f : J → ℤ) (ν : exIndices ex →₀ ℕ) :
    ∑ j, f j * degreeCoord ν j = ∑ j : ex, f j.1 * (ν (exIndex j) : ℤ) := by
  rw [← Finset.sum_subset (Finset.subset_univ ex) fun j _ hj => by
    rw [degreeCoord_of_notMem ν hj, mul_zero], ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun j _ => by rw [degreeCoord_eq]

/-- The exponent of a degree with principal coefficients. -/
theorem wallExponent_prinMatrix (η : Matrix J J ℤ) (ν : exIndices ex →₀ ℕ) :
    wallExponent (prinMatrix η ex) ν =
      Sum.elim (fun a => ∑ j, η j a * degreeCoord ν j) (degreeCoord ν) := by
  have hd : Sum.elim (fun _ : J => (1 : ℕ+)) (fun _ : J => 1) = fun _ => 1 := by
    funext i; cases i <;> rfl
  rw [wallExponent_principalCoefficientMatrix (B := Matrix.of fun i (j : ex) => η j.1 i)
    (d := fun _ => 1) (fun a j => η j a) (fun i j => by rw [dualBasisPoint_one]; rfl), hd,
    dualBasisPoint_one]
  rfl

/-- A matrix that is skew-symmetric at the exchangeable indices gives fixed data of full
rank. -/
theorem isScaledFullRank_prinMatrix {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) :
    IsScaledFullRank (fun _ => 1) (prinMatrix η ex) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [scaledMatrix_one]
  · exact principalCoefficientMatrix_skew fun i j => hη j.1 j.2 i
  · intro i j
    simp [multiplierLcm_one]
  · exact principalCoefficientMatrix_mulVec_injective _ _

/-- A chosen point on no rational hyperplane in the positive chamber exists. -/
theorem exists_isGenericOn_pos (ι : Type*) [Fintype ι] :
    ∃ Q : ι → ℝ, IsGenericOn 0 Q ∧ ∀ i, 0 < Q i := by
  obtain ⟨Q, hQ, hg⟩ := exists_isGenericOn_nhds (0 : ι → ℤ) (intPairing_zero_left (fun _ => 1))
    ((isOpen_set_pi (s := fun _ => Set.Ioi (0 : ℝ)) Set.finite_univ fun _ _ => isOpen_Ioi).mem_nhds
      (Set.mem_univ_pi.2 fun _ => Set.mem_Ioi.2 one_pos))
  exact ⟨Q, hg, fun i => hQ i trivial⟩

open Classical in
/-- The coefficient of degree `ν` of the theta function of `m` in the positive chamber of the
seed with the matrix `η` and the exchangeable indices `ex`. -/
def thetaCoeff (η : Matrix J J ℤ) (ex : Finset J) (m : J ⊕ J → ℤ) (ν : exIndices ex →₀ ℕ) : ℚ :=
  if h : ∃ 𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ, 𝔇.IsClusterDiagram fun _ => 1 then
    (h.choose.rescale fun _ => 1).lineSum 1 m (exists_isGenericOn_pos (J ⊕ J)).choose ν
  else 0

/-- The cluster diagram with principal coefficients exists. -/
theorem exists_diagram_prinMatrix {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) :
    ∃ 𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ, 𝔇.IsClusterDiagram fun _ => 1 := by
  have h := (isScaledFullRank_prinMatrix hη).exists_isClusterDiagram
  rwa [scaledMatrix_one] at h

/-- Renaming by the identity does nothing. -/
theorem reindexDegree_refl {ι : Type*} {ex : Finset ι} (ν : ex →₀ ℕ) :
    reindexDegree (Equiv.refl ι) (fun _ => Iff.rfl) ν = ν :=
  Finsupp.ext fun j => reindexDegree_apply (Equiv.refl ι) (fun _ => Iff.rfl) ν j

/-- The coefficients can be computed with every matrix with the same exchangeable block, every
diagram, every general point of the positive chamber and every exponent with the same exchangeable
coordinates. -/
theorem lineSum_eq_thetaCoeff {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {B : Matrix (J ⊕ J) (exIndices ex) ℤ} (hB : ∀ i j : ex, B (.inl i.1) (exIndex j) = η j i)
    {𝔇 : ScatteringDiagram B ℚ} (h : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : IsGenericOn 0 Q) (hpos : ∀ i ∈ exIndices ex, 0 < Q i) {m m' : J ⊕ J → ℤ}
    (hm : ∀ i ∈ ex, m' (.inl i) = m (.inl i)) (ν : exIndices ex →₀ ℕ) :
    (𝔇.rescale fun _ => 1).lineSum 1 m' Q ν = thetaCoeff η ex m ν := by
  have hex := exists_diagram_prinMatrix hη
  obtain ⟨hQ₀, hpos₀⟩ := (exists_isGenericOn_pos (J ⊕ J)).choose_spec
  rw [thetaCoeff, dif_pos hex,
    lineSum_eq_of_pos h hQ₀ (fun i _ => hpos₀ i) hQ hpos m' ν]
  conv_lhs => rw [← reindexDegree_refl ν]
  refine lineSum_reindex (Equiv.refl _) (fun _ => Iff.rfl) (fun i j => ?_) (fun _ => rfl)
    hex.choose_spec h ν (fun i hi => ?_) hQ₀
  · obtain ⟨i, rfl⟩ := exists_exIndex_eq i
    obtain ⟨j, rfl⟩ := exists_exIndex_eq j
    exact (hB i j).trans (prinMatrix_inl η i.1 j).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    exact hm a ha

/-- The coefficients of a seed with principal coefficients, with the scaled matrix. -/
theorem scaledMatrix_prinMatrix_inl (η : Matrix J J ℤ) (i j : ex) :
    scaledMatrix (fun _ => 1) (prinMatrix η ex) (.inl i.1) (exIndex j) = η j i := by
  rw [scaledMatrix_one, prinMatrix_inl]

/-- The coefficients only depend on the exchangeable block and coordinates. -/
theorem thetaCoeff_congr {η η' : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hη' : ∀ i ∈ ex, ∀ j, η' i j = -η' j i) (heq : ∀ i j : ex, η' i j = η i j)
    {m m' : J ⊕ J → ℤ} (hm : ∀ i ∈ ex, m' (.inl i) = m (.inl i)) :
    thetaCoeff η' ex m' = thetaCoeff η ex m := by
  funext ν
  obtain ⟨𝔇, h⟩ := exists_diagram_prinMatrix hη'
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  rw [← lineSum_eq_thetaCoeff hη (fun i j => (prinMatrix_inl η' _ _).trans (heq j i)) h hQ
      (fun i _ => hpos i) hm ν,
    ← lineSum_eq_thetaCoeff hη' (fun i j => prinMatrix_inl η' _ _) h hQ (fun i _ => hpos i)
      (m := m') (fun _ _ => rfl) ν]

/-- The coefficient of degree zero is one. -/
theorem thetaCoeff_zero {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (g : J ⊕ J → ℤ) : thetaCoeff η ex g 0 = 1 := by
  obtain ⟨𝔇, hD⟩ := exists_diagram_prinMatrix hη
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  rw [← lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) hD hQ (fun i _ => hpos i)
    (fun _ _ => rfl) 0, ScatteringDiagram.lineSum_eq_one_of_zero]

/-- All theta functions of the seed are finite sums. -/
def HasFiniteThetas (η : Matrix J J ℤ) (ex : Finset J) : Prop :=
  ∀ m : J ⊕ J → ℤ, (Function.support (thetaCoeff η ex m)).Finite

/-- The value of the theta function of `g` at the coordinates `z` of the seed. -/
def thetaElement {F : Type*} [Field F] [Algebra ℚ F] (η : Matrix J J ℤ) (ex : Finset J)
    (z : J ⊕ J → F) (g : J ⊕ J → ℤ) : F :=
  ∑ᶠ ν : exIndices ex →₀ ℕ,
    algebraMap ℚ F (thetaCoeff η ex g ν) * ∏ s, z s ^ (g + wallExponent (prinMatrix η ex) ν) s

/-- The change of labels of theta functions under the mutation at `k`. -/
def thetaMutation (η : Matrix J J ℤ) (k : J) (g : J ⊕ J → ℤ) : J ⊕ J → ℤ :=
  Sum.elim
    (fun a => if a = k then -g (.inl k) else
      g (.inl a) + max (η k a) 0 * g (.inl k) + η k a * max (-g (.inl k)) 0)
    fun a => if a = k then -g (.inr k) - max (g (.inl k)) 0 + ∑ j, max (η j k) 0 * g (.inr j)
      else g (.inr a)

section Mutation

variable {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (k : ex)

/-- The matrix with principal coefficients after a mutation. -/
abbrev prinMutation (η : Matrix J J ℤ) (k : ex) : Matrix (J ⊕ J) (exIndices ex) ℤ :=
  matrixMutation (fun j : exIndices ex => (j : J ⊕ J)) (prinMatrix η ex) (exIndex k)

include hη

/-- The upper part of the mutated matrix with principal coefficients is that of the mutated
matrix. -/
theorem prinMutation_inl (a : J) (j : ex) :
    prinMutation η k (.inl a) (exIndex j) = matrixMutation id η k.1 j a := by
  unfold prinMutation
  by_cases h : a = k.1 ∨ j = k
  · rw [matrixMutation_of_eq _ _ _ _ _
        (by simpa [coe_exIndex, exIndex_injective.eq_iff, or_comm] using h),
      matrixMutation_of_eq id η k.1 j.1 a (by rw [id_eq, ← Subtype.ext_iff]; exact h.symm),
      prinMatrix_inl]
  · rw [not_or] at h
    rw [matrixMutation_of_ne _ _ _ _ _ (by simp [coe_exIndex, h.1])
        (fun e => h.2 (exIndex_injective e)),
      matrixMutation_of_ne id η k.1 j.1 a (fun e => h.2 (Subtype.ext e)) h.1, prinMatrix_inl,
      prinMatrix_inl, coe_exIndex, prinMatrix_inl, id_eq]
    rw [hη k.1 k.2 a]
    rcases le_total 0 (η a k.1) with ha | ha <;> rcases le_total 0 (η j.1 k.1) with hb | hb <;>
      simp [ha, hb] <;> ring

/-- Finiteness passes from the mutated seed to the seed. -/
theorem hasFiniteThetas_of_mutation (h' : HasFiniteThetas (matrixMutation id η k.1) ex) :
    HasFiniteThetas η ex := by
  intro m
  have hB := isScaledFullRank_prinMatrix hη
  obtain ⟨𝔇, hD⟩ := hB.exists_isClusterDiagram
  obtain ⟨𝔇', hD'⟩ := (hB.matrixMutation (exIndex k)).exists_isClusterDiagram
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  have hsq' : ∀ i j : ex, scaledMatrix (fun _ => 1) (prinMutation η k) (.inl i.1) (exIndex j) =
      matrixMutation id η k.1 j i := fun i j => by
    rw [scaledMatrix_one, prinMutation_inl hη]
  have h1 := finsum_exchange hB (exIndex k) hD hD' m hQ (fun i _ => hpos i)
    (F := ℝ) (x := fun _ => 1) (y := 2) ?_ (fun _ => one_ne_zero) two_ne_zero (by norm_num)
  · refine h1.1.subset fun ν hν => ?_
    rw [Function.mem_support, lineSum_eq_thetaCoeff hη (scaledMatrix_prinMatrix_inl η) hD hQ
      (fun i _ => hpos i) (m := m) (fun i _ => by rw [dualBasisPoint_one]) ν]
    exact hν
  · refine (h' (exchangePoint (prinMatrix η ex) (exIndex k) (-1) m)).subset fun ν hν => ?_
    rw [Function.mem_support, ← lineSum_eq_thetaCoeff (matrixMutation_skew_of_mem hη k) hsq'
      hD' hQ (fun i _ => hpos i) (m := exchangePoint (prinMatrix η ex) (exIndex k) (-1) m)
      (fun i _ => congrFun (dualBasisPoint_one _) _) ν]
    exact hν

/-- Finiteness passes from the seed to the mutated seed. -/
theorem hasFiniteThetas_mutation (h : HasFiniteThetas η ex) :
    HasFiniteThetas (matrixMutation id η k.1) ex :=
  hasFiniteThetas_of_mutation (matrixMutation_skew_of_mem hη k) k
    (by rwa [matrixMutation_matrixMutation])

omit k in
/-- Finiteness passes along mutations. -/
theorem hasFiniteThetas_foldl (ks : List ex) (h : HasFiniteThetas η ex) :
    HasFiniteThetas ((ks.map Subtype.val).foldl (matrixMutation id) η) ex := by
  induction ks generalizing η with
  | nil => exact h
  | cons k ks ih => exact ih (matrixMutation_skew_of_mem hη k) (hasFiniteThetas_mutation hη k h)

omit hη in
/-- The lower part of the mutated matrix with principal coefficients. -/
theorem prinMutation_inr (a : J) (j : ex) :
    prinMutation η k (.inr a) (exIndex j) =
      if a = k.1 then (if j = k then -1 else max (η j k) 0) else if a = j.1 then 1 else 0 := by
  unfold prinMutation
  by_cases hj : j = k
  · subst hj
    rw [matrixMutation_of_eq _ _ _ _ _ (.inr rfl), prinMatrix_inr]
    by_cases ha : a = j.1 <;> simp [ha]
  · rw [matrixMutation_of_ne _ _ _ _ _ (by simp [coe_exIndex])
      (fun h => hj (exIndex_injective h)), prinMatrix_inr, prinMatrix_inr, coe_exIndex,
      prinMatrix_inl, if_neg hj]
    by_cases ha : a = k.1
    · subst ha
      rw [if_neg fun e => hj (Subtype.ext e.symm), if_pos rfl, if_pos rfl]
      have : max (-η j k) 0 = max (η j k) 0 - η j k := by
        rcases le_total 0 (η j k) with h | h <;> simp [h]
      simp only [zero_add, max_eq_left (zero_le_one' ℤ), one_mul, this]
      ring
    · simp [ha]

/-- The exponents of the mutated seed with principal coefficients, from those of the seed: the
change of the coefficient monomials. -/
theorem sum_elim_coefficient_change (ν : exIndices ex →₀ ℕ) :
    Sum.elim
        (fun a => wallExponent (prinMutation η k) ν (.inl a))
        (fun a => if a = k.1 then
            -wallExponent (prinMutation η k) ν (.inr k.1) +
            ∑ j, max (η j k) 0 * wallExponent (prinMutation η k) ν (.inr j)
          else wallExponent (prinMutation η k) ν (.inr a)) =
      wallExponent (prinMatrix (matrixMutation id η k.1) ex) ν := by
  have hk0 := apply_self_eq_zero_of_mem hη k
  have hsum : ∀ x : J ⊕ J, wallExponent (prinMutation η k) ν x =
      ∑ j, prinMutation η k x (exIndex j) * (ν (exIndex j) : ℤ) := by
    intro x
    simp only [wallExponent, mulVec, dotProduct, Function.comp_apply]
    exact (Fintype.sum_bijective exIndex ⟨exIndex_injective, exists_exIndex_eq⟩ _ _
      fun j => rfl).symm
  rw [wallExponent_prinMatrix]
  funext x
  rcases x with a | a
  · simp only [Sum.elim_inl, hsum, sum_mul_degreeCoord, prinMutation_inl hη]
  · simp only [Sum.elim_inr, hsum, prinMutation_inr]
    by_cases ha : a = k.1
    · subst ha
      simp only [if_true]
      rw [← Finset.sum_neg_distrib, degreeCoord_eq,
        ← Finset.sum_subset (Finset.subset_univ ex) (fun j _ hj => by
          have hjk : j ≠ k.1 := fun e => hj (e ▸ k.2)
          rw [Finset.sum_eq_zero fun i _ => by
            rw [if_neg hjk, if_neg fun e => hj (by rw [e]; exact i.2), zero_mul], mul_zero]),
        ← Finset.sum_coe_sort ex, ← Finset.sum_add_distrib, Finset.sum_eq_single k]
      · simp [hk0]
      · intro i _ hi
        rw [if_neg hi, Finset.sum_eq_single i (fun b _ hb => by
            rw [if_neg (fun e => hi (Subtype.ext e)), if_neg fun e => hb (Subtype.ext e.symm),
              zero_mul]) (by simp),
          if_neg (fun e => hi (Subtype.ext e)), if_pos rfl]
        ring
      · simp
    · simp only [if_neg ha]
      by_cases hmem : a ∈ ex
      · rw [degreeCoord_eq ν ⟨a, hmem⟩, Finset.sum_eq_single ⟨a, hmem⟩
          (fun b _ hb => by rw [if_neg fun e => hb (Subtype.ext e.symm), zero_mul]) (by simp),
          if_pos rfl, one_mul]
      · rw [degreeCoord_of_notMem ν hmem, Finset.sum_eq_zero fun b _ => by
          rw [if_neg fun e => hmem (by rw [e]; exact b.2), zero_mul]]

/-- The exchanged exponent in the first copy is the changed label. -/
theorem exchangePoint_prinMatrix_inl (g : J ⊕ J → ℤ) (a : J) :
    exchangePoint (prinMatrix η ex) (exIndex k) (-1) g (.inl a) =
      thetaMutation η k.1 g (.inl a) := by
  have hk0 := apply_self_eq_zero_of_mem hη k
  set B := prinMatrix η ex
  have hcol : B (.inl a) (exIndex k) = η k a := rfl
  rw [show exchangePoint B (exIndex k) (-1) g (.inl a) =
    shearPoint (.inl k.1 : J ⊕ J) (exchangeShift B (exIndex k) (-1)) g (.inl a)
    + ((-(-1 : ℤ) * g (.inl k.1)).toNat : ℤ) * B (.inl a) (exIndex k) from rfl, hcol]
  by_cases ha : a = k.1
  · subst ha
    simp [thetaMutation, hk0]
  · rw [shearPoint_of_ne (by simp [ha])]
    simp only [thetaMutation, Sum.elim_inl, ha, if_false, exchangeShift, hcol, neg_mul, one_mul,
      neg_neg, Int.toNat_eq_max]
    rcases le_total 0 (η k a) with h1 | h1 <;> rcases le_total 0 (g (.inl k.1)) with h2 | h2 <;>
      simp [h1, h2] <;> ring

omit hη in
/-- The exchanged exponent at the coefficients. -/
theorem exchangePoint_prinMatrix_inr (g : J ⊕ J → ℤ) (a : J) :
    exchangePoint (prinMatrix η ex) (exIndex k) (-1) g (.inr a) =
      if a = k.1 then g (.inr k.1) + max (g (.inl k.1)) 0 else g (.inr a) := by
  set B := prinMatrix η ex
  rw [show exchangePoint B (exIndex k) (-1) g (.inr a) =
    shearPoint (.inl k.1 : J ⊕ J) (exchangeShift B (exIndex k) (-1)) g (.inr a)
    + ((-(-1 : ℤ) * g (.inl k.1)).toNat : ℤ) * B (.inr a) (exIndex k) from rfl,
    shearPoint_of_ne (by simp)]
  by_cases ha : a = k.1
  · subst ha
    simp [exchangeShift, prinMatrix_inr, B]
  · simp [exchangeShift, prinMatrix_inr, B, ha]

omit hη in
/-- The exchange relation of the variable at `k`, with the columns of the matrix. -/
theorem mul_principalAMutation_inl {F : Type*} [Field F] {z : J ⊕ J → F} (hz : ∀ s, z s ≠ 0) :
    z (.inl k.1) * principalAMutation η k.1 z (.inl k.1) =
      ∏ i, z i ^ (prinMatrix η ex i (exIndex k)).toNat +
        ∏ i, z i ^ (-prinMatrix η ex i (exIndex k)).toNat := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [prinMatrix_inl, prinMatrix_inr, principalAMutation, Sum.elim_inl,
    Function.update_self]
  have h1 : ∏ a, z (.inr a) ^ (if a = k.1 then (1 : ℤ) else 0).toNat = z (.inr k.1) := by
    rw [Finset.prod_eq_single k.1 (fun a _ ha => by simp [ha]) (by simp)]
    simp
  have h2 : ∏ a, z (.inr a) ^ (-(if a = k.1 then (1 : ℤ) else 0)).toNat = 1 :=
    Finset.prod_eq_one fun a _ => by split_ifs <;> simp
  rw [← mul_assoc, mul_inv_cancel₀ (hz _), one_mul, h1, h2, mul_one, mul_comm (z (.inr k.1))]

/-- A monomial in the variables of the seed and the new variable at `k`, in the coordinates of
the mutated seed. -/
theorem prod_update_zpow_eq {F : Type*} [Field F] {z : J ⊕ J → F}
    (hz : ∀ s, z s ≠ 0) (e : J ⊕ J → ℤ) :
    ∏ s, Function.update z (.inl k.1) (principalAMutation η k.1 z (.inl k.1)) s ^ e s =
      ∏ s, principalAMutation η k.1 z s ^ Sum.elim (fun a => e (.inl a)) (fun a => if a = k.1 then
        -e (.inr k.1) + ∑ j, max (η j k) 0 * e (.inr j) else e (.inr a)) s := by
  set z' := principalAMutation η k.1 z
  have hk0 := apply_self_eq_zero_of_mem hη k
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a = k.1
    · subst ha; simp
    · simp only [z', principalAMutation, Sum.elim_inl, Function.update_of_ne ha,
        Function.comp_apply,
        Function.update_of_ne (show (Sum.inl a : J ⊕ J) ≠ .inl k.1 from fun h =>
          ha (Sum.inl_injective h))]
  · have hne : ∀ a, Function.update z (.inl k.1) (z' (.inl k.1)) (.inr a) = z (.inr a) := fun a =>
      Function.update_of_ne (by simp) _ _
    simp only [Sum.elim_inr, hne]
    have ht : ∀ a, z' (.inr a) = if a = k.1 then (z (.inr k.1))⁻¹ else
        z (.inr a) * z (.inr k.1) ^ (max (η a k) 0) := fun a => by
      simp only [z', principalAMutation, Sum.elim_inr]
      split_ifs
      · rfl
      · rw [← zpow_natCast, Int.toNat_eq_max]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k.1),
      ← Finset.mul_prod_erase _ (fun a => z' (.inr a) ^ (if a = k.1 then
        -e (.inr k.1) + ∑ j, max (η j k) 0 * e (.inr j) else e (.inr a))) (Finset.mem_univ k.1)]
    simp only [ht, if_true]
    rw [Finset.prod_congr rfl fun a ha => show (if a = k.1 then (z (.inr k.1))⁻¹ else
        z (.inr a) * z (.inr k.1) ^ max (η a k) 0) ^ (if a = k.1 then
        -e (.inr k.1) + ∑ j, max (η j k) 0 * e (.inr j) else e (.inr a)) =
        z (.inr a) ^ e (.inr a) * z (.inr k.1) ^ (max (η a k) 0 * e (.inr a)) by
      simp [(Finset.mem_erase.1 ha).1, mul_zpow, ← _root_.zpow_mul],
      Finset.prod_mul_distrib, ← mul_assoc, mul_right_comm]
    congr 1
    rw [prod_zpow_eq (hz _), inv_zpow', ← zpow_add₀ (hz _),
      Finset.sum_erase _ (by simp [hk0])]
    congr 1
    ring

/-- The exponents of the changed label, from those of the exchanged exponent. -/
theorem thetaMutation_add_wallExponent (g : J ⊕ J → ℤ) (ν : exIndices ex →₀ ℕ) :
    thetaMutation η k.1 g + wallExponent (prinMatrix (matrixMutation id η k.1) ex) ν =
      let e := exchangePoint (prinMatrix η ex) (exIndex k) (-1) g + wallExponent
        (prinMutation η k) ν
      Sum.elim (fun a => e (.inl a)) fun a => if a = k.1 then
        -e (.inr k.1) + ∑ j, max (η j k) 0 * e (.inr j) else e (.inr a) := by
  have hk0 := apply_self_eq_zero_of_mem hη k
  rw [← sum_elim_coefficient_change hη k ν]
  funext x
  rcases x with a | a
  · simp [exchangePoint_prinMatrix_inl hη]
  · simp only [Pi.add_apply, Sum.elim_inr, thetaMutation, exchangePoint_prinMatrix_inr]
    by_cases ha : a = k.1
    · subst ha
      simp only [if_true, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun j _ => show max (η j k) 0 * (if j = k.1 then
        g (.inr k.1) + max (g (.inl k.1)) 0 else g (.inr j)) = max (η j k) 0 * g (.inr j) by
          by_cases hj : j = k.1
          · subst hj; simp [hk0]
          · simp [hj]]
      ring
    · simp [ha]

/-- **One element in adjacent seeds.** -/
theorem thetaElement_mutation (h' : HasFiniteThetas (matrixMutation id η k.1) ex)
    {F : Type*} [Field F] [Algebra ℚ F] {z : J ⊕ J → F} (hz : ∀ s, z s ≠ 0)
    (hk : principalAMutation η k.1 z (.inl k.1) ≠ 0) (g : J ⊕ J → ℤ) :
    thetaElement η ex z g = thetaElement (matrixMutation id η k.1) ex (principalAMutation η k.1 z)
      (thetaMutation η k.1 g) := by
  classical
  set g' := exchangePoint (prinMatrix η ex) (exIndex k) (-1) g
  have hB := isScaledFullRank_prinMatrix hη
  obtain ⟨𝔇, hD⟩ := hB.exists_isClusterDiagram
  obtain ⟨𝔇', hD'⟩ := (hB.matrixMutation (exIndex k)).exists_isClusterDiagram
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  have hsq' : ∀ i j : ex, scaledMatrix (fun _ => 1) (prinMutation η k) (.inl i.1) (exIndex j) =
      matrixMutation id η k.1 j i := fun i j => by
    rw [scaledMatrix_one, prinMutation_inl hη]
  have hc : ∀ ν, (𝔇.rescale fun _ => 1).lineSum 1 (dualBasisPoint (fun _ => 1) g) Q ν =
      thetaCoeff η ex g ν := fun ν =>
    lineSum_eq_thetaCoeff hη (scaledMatrix_prinMatrix_inl η) hD hQ (fun i _ => hpos i)
      (fun i _ => by rw [dualBasisPoint_one]) ν
  have hc' : ∀ ν, (𝔇'.rescale fun _ => 1).lineSum 1 (dualBasisPoint (fun _ => 1) g') Q ν =
      thetaCoeff (matrixMutation id η k.1) ex (thetaMutation η k.1 g) ν := fun ν =>
    lineSum_eq_thetaCoeff (matrixMutation_skew_of_mem hη k) hsq' hD' hQ (fun i _ => hpos i)
      (fun i _ => by rw [dualBasisPoint_one]; exact exchangePoint_prinMatrix_inl hη k g i) ν
  obtain ⟨-, hsum⟩ := finsum_exchange hB (exIndex k) hD hD' g hQ (fun i _ => hpos i)
    ((h' (thetaMutation η k.1 g)).subset fun ν hν => by
      rwa [Function.mem_support, hc'] at hν)
    hz hk (mul_principalAMutation_inl k hz)
  simp only [g'] at hc'
  simp only [hc, hc'] at hsum
  rw [thetaElement, thetaElement]
  refine hsum.trans (finsum_congr fun ν => ?_)
  congr 1
  rw [thetaMutation_add_wallExponent hη, ← prod_update_zpow_eq hη k hz]
  rfl

end Mutation

/-- Labels of finite theta functions are closed under addition. -/
theorem finite_support_thetaCoeff_add {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {m m' : J ⊕ J → ℤ} (hm : (Function.support (thetaCoeff η ex m)).Finite)
    (hm' : (Function.support (thetaCoeff η ex m')).Finite) :
    (Function.support (thetaCoeff η ex (m + m'))).Finite := by
  obtain ⟨𝔇, h⟩ := exists_diagram_prinMatrix hη
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  have hval : ∀ r ν, (𝔇.rescale fun _ => 1).lineSum 1 r Q ν = thetaCoeff η ex r ν := fun r ν =>
    lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) h hQ (fun i _ => hpos i)
      (fun _ _ => rfl) ν
  have hκ : (𝔇.rescale fun _ => 1).productCoeff m m' 0 ≠ 0 := by
    classical
    rw [ScatteringDiagram.productCoeff, MvPowerSeries.coeff_mul]
    simp [ScatteringDiagram.coeff_lineSeries, ScatteringDiagram.lineSum_eq_one_of_zero]
  have h1 := ScatteringDiagram.finite_support_of_productCoeff_ne_zero h.skew
    (h.isConsistentFamily_rescale h.skew) (L := ⊤) (fun _ => trivial)
    (fun r _ x hx μ => h.exists_nat_lineSum h.skew (isMultiplierExponent_one r) μ x
      (hx.isArrivalPoint _)) (m := m) (m' := m') trivial trivial hκ hQ
    (hm.subset fun ν hν => by rwa [Function.mem_support, hval] at hν)
    (hm'.subset fun ν hν => by rwa [Function.mem_support, hval] at hν)
  simp only [wallExponent_zero, add_zero] at h1
  exact h1.subset fun ν hν => by rwa [Function.mem_support, hval]

/-- An exponent that is non-negative at the exchangeable indices has the monomial alone. -/
theorem thetaCoeff_of_nonneg {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {m : J ⊕ J → ℤ} (hm : ∀ i ∈ ex, 0 ≤ m (.inl i)) (ν : exIndices ex →₀ ℕ) :
    thetaCoeff η ex m ν = if ν = 0 then 1 else 0 := by
  obtain ⟨𝔇, h⟩ := exists_diagram_prinMatrix hη
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  rw [← lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) h hQ (fun i _ => hpos i)
    (m' := dualBasisPoint (fun _ => 1) m) (fun i _ => by rw [dualBasisPoint_one]) ν,
    lineSum_eq_one_of_pos h hQ (fun i _ => hpos i) fun i hi => ?_]
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
  exact hm a ha

/-- The negative basic exponents have finite theta functions: they are cluster monomials. -/
theorem finite_support_thetaCoeff_neg_single {η : Matrix J J ℤ}
    (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) {ks : List ex} {π : Equiv.Perm ex}
    (hdt : IsClusterDTSequence (η.submatrix (Subtype.val : ex → J) Subtype.val) ks π) (l : ex) :
    (Function.support (thetaCoeff η ex (Sum.elim (-Pi.single l.1 1) 0))).Finite := by
  set ε := η.submatrix (Subtype.val : ex → J) Subtype.val with hε
  set εN := ks.foldl (matrixMutation id) ε with hεN
  have hsq : ∀ i j : ex, prinMatrix η ex (exEquiv ex i) (exEquiv ex j) =
      ks.reverse.foldl (matrixMutation id) (-εN) i j := fun i j => by
    rw [foldl_matrixMutation_neg, hεN, foldl_matrixMutation_reverse]
    exact (prinMatrix_inl η i.1 j).trans (hη j.1 j.2 i.1)
  have hB := isScaledFullRank_prinMatrix hη
  obtain ⟨v, hrun, hall⟩ :=
    exists_isChamberVectors_tropicalXRun (exEquiv ex) ks.reverse (prinMatrix η ex) hB hsq
  have hv := hall (fun _ => 1) fun _ => one_pos
  obtain ⟨𝔇, h⟩ := hB.exists_isClusterDiagram
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  have h1 := (hv.finsum_eq_prod hB (a := Pi.single (.inl (π l).1) 1)
    (fun i _ => by rw [Pi.single_apply]; split_ifs <;> simp) h hQ fun i _ => hpos i).1
  have hvec : ∀ i, tropicalXRun (-εN) ks.reverse (Pi.single (π l) 1) i =
      (-Pi.single l 1 : ex → ℤ) i := by
    intro i
    have hrun' : tropicalXRun ε ks (Pi.single l 1) = -Pi.single (π l) 1 := funext fun j => by
      obtain ⟨j, rfl⟩ := π.surjective j
      simp [hdt.2 l j, Pi.single_apply]
    have h2 : tropicalXRun εN ks.reverse (-Pi.single (π l) 1) = Pi.single l 1 := by
      rw [← hrun', hεN]
      exact tropicalXRun_reverse ε ks _
    have h3 := tropicalXRun_neg εN ks.reverse (-Pi.single (π l) 1)
    rw [neg_neg, h2] at h3
    rw [h3]
  refine h1.subset fun ν hν => ?_
  rw [Function.mem_support, lineSum_eq_thetaCoeff hη (scaledMatrix_prinMatrix_inl η) h hQ
    (fun i _ => hpos i) (m := Sum.elim (-Pi.single l.1 1) 0) (fun i hi => ?_) ν]
  · exact hν
  · rw [dualBasisPoint_one, Finset.sum_eq_single (Sum.inl (π l).1)
      (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, one_smul]
    refine ((hrun (π l) ⟨i, hi⟩).trans (hvec _)).trans ?_
    simp [Pi.single_apply, Subtype.ext_iff]

/-- **All theta functions are finite** when the exchangeable block has a cluster
Donaldson–Thomas transformation. -/
theorem hasFiniteThetas_of_dt {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hdt : HasClusterDTTransformation (η.submatrix (Subtype.val : ex → J) Subtype.val)) :
    HasFiniteThetas η ex := by
  obtain ⟨ks, π, hdt⟩ := hdt
  have hmono : ∀ m : J → ℤ, (∀ i ∈ ex, 0 ≤ m i) →
      (Function.support (thetaCoeff η ex (Sum.elim m 0))).Finite := fun m hm =>
    (Set.finite_singleton 0).subset fun ν hν => by
      by_contra h
      exact hν ((thetaCoeff_of_nonneg hη hm ν).trans (if_neg h))
  let S : AddSubmonoid (J → ℤ) :=
    { carrier := {m | (Function.support (thetaCoeff η ex (Sum.elim m 0))).Finite}
      zero_mem' := hmono 0 fun _ _ => le_rfl
      add_mem' := fun {a b} ha hb => by
        have := finite_support_thetaCoeff_add hη ha hb
        rwa [← Sum.elim_add_add, add_zero] at this }
  have hone : ∀ i, Pi.single i 1 ∈ S ∧ -Pi.single i 1 ∈ S := fun i =>
    ⟨hmono _ fun a _ => by rw [Pi.single_apply]; split_ifs <;> simp, by
      by_cases hi : i ∈ ex
      · exact finite_support_thetaCoeff_neg_single hη hdt ⟨i, hi⟩
      · exact hmono _ fun a ha => by simp [show a ≠ i from fun e => hi (e ▸ ha)]⟩
  intro m
  have hmem : (fun i => m (.inl i)) ∈ S := by
    rw [← Finset.univ_sum_single (fun i => m (.inl i))]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    obtain ⟨n, hn | hn⟩ := (m (.inl i)).eq_nat_or_neg <;> rw [hn]
    · rw [show Pi.single i (n : ℤ) = n • (Pi.single i 1 : J → ℤ) by simp [← Pi.single_smul]]
      exact AddSubmonoid.nsmul_mem _ (hone i).1 n
    · rw [show Pi.single i (-(n : ℤ)) = n • (-Pi.single i 1 : J → ℤ) by
        simp [← Pi.single_smul, Pi.single_neg]]
      exact AddSubmonoid.nsmul_mem _ (hone i).2 n
  rw [thetaCoeff_congr hη hη (fun _ _ => rfl) (m := Sum.elim (fun i => m (.inl i)) 0) (m' := m)
    fun _ _ => rfl]
  exact hmem

end

end GarsideBaxter.DonaldsonThomas
