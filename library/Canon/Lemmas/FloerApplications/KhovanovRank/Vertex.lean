/-
Lemmas only: the homology of a crossingless weighted grid with a scalar, in characteristic two.
-/
import Canon.Lemmas.Dowlin.Vertex
import Canon.Lemmas.FloerApplications.KhovanovRank.OneCell

/-!
# The vertices of the cube in characteristic two

Over a field of characteristic two let the cells of a crossingless grid carry homogeneous
polynomials of the degrees of the cells, units in degree zero, let `L` be a linear form whose
square is the potential, and let `L` and the relations of the grid generate an ideal `P` of a
regular sequence of linear and quadratic forms that contains no weight of degree one.  Then the
weighted complex plus `L` has free homology over the quotient by `P`
(`FarFloer.KhovanovRank.exists_hasFreeHomology_crossingless`): commutations and destabilisations
reduce the grid to one cell extended by pairs.

## Main declarations

* `FarFloer.KhovanovRank.HasExtendedHomology`: free homology of an extension by a list of pairs.
* `FarFloer.KhovanovRank.exists_hasFreeHomology_crossingless`.
-/

open Finset MvPolynomial Grid
open scoped Matrix

universe u v

namespace FarFloer.KhovanovRank

section Extended

variable {R : Type u} [CommRing R]

/-- A homotopy equivalence stays one when a scalar is added on both sides. -/
def addScalarEquiv (h2 : (2 : R) = 0) {M M' : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {D : M →ₗ[R] M} {D' : M' →ₗ[R] M'}
    (e : D.HomotopyEquivalence D') (L : R) :
    (D + L • LinearMap.id).HomotopyEquivalence (D' + L • LinearMap.id) where
  toMap := e.toMap
  invMap := e.invMap
  homotopy := e.homotopy
  homotopy' := e.homotopy'
  toMap_comm v := by simp [e.toMap_comm]
  invMap_comm v := by simp [e.invMap_comm]
  invMap_toMap v := by
    have h : L • e.homotopy v + L • e.homotopy v = 0 := by
      rw [← two_smul R, h2, zero_smul]
    rw [e.invMap_toMap, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, LinearMap.id_apply, LinearMap.id_apply, add_add_add_comm, h,
      add_zero]
  toMap_invMap v := by
    have h : L • e.homotopy' v + L • e.homotopy' v = 0 := by
      rw [← two_smul R, h2, zero_smul]
    rw [e.toMap_invMap, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, LinearMap.id_apply, LinearMap.id_apply, add_add_add_comm, h,
      add_zero]

/-- A scalar added before an extension by a pair is added after it. -/
theorem pairExtend_add_smul (h2 : (2 : R) = 0) {M : Type v} [AddCommGroup M] [Module R M]
    (D : M →ₗ[R] M) (L f g : R) :
    (D + L • LinearMap.id).pairExtend f g = D.pairExtend f g + L • LinearMap.id := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [LinearMap.pairExtend_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Prod.fst_add, Prod.smul_fst]
    abel
  · simp only [LinearMap.pairExtend_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Prod.snd_add, Prod.smul_snd, sub_eq_add_neg, neg_add,
      neg_eq_self_of_two_eq_zero h2 (L • x.2)]
    abel

/-- The extension of `D` by the pairs of a list has free homology over the quotient by `P` on
`m` cycles. -/
def HasExtendedHomology : ∀ {M : Type v} [AddCommGroup M] [Module R M], List (R × R) →
    (M →ₗ[R] M) → Ideal R → ℕ → Prop
  | M, _, _, [], D, P, m => ∃ g : Fin m → M, HasFreeHomology D P g
  | _, _, _, p :: l, D, P, m => HasExtendedHomology l (D.pairExtend p.1 p.2) P m

/-- Free homology of an extension passes along homotopy equivalences. -/
theorem HasExtendedHomology.of_homotopyEquivalence {l : List (R × R)} {M M' : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {D : M →ₗ[R] M}
    {D' : M' →ₗ[R] M'} {P : Ideal R} {m : ℕ} (h : HasExtendedHomology l D P m)
    (e : D.HomotopyEquivalence D') : HasExtendedHomology l D' P m := by
  induction l generalizing M M' with
  | nil =>
    obtain ⟨g, hg⟩ := h
    exact ⟨_, hg.of_homotopyEquivalence e⟩
  | cons p l ih => exact ih h (e.pairExtend p.1 p.2)

end Extended

variable {K : Type*} [Field K] [CharP K 2] {σ : Type u} [Finite σ] {k q : ℕ}
  {ell : Fin k → MvPolynomial σ K} {Q : Fin q → MvPolynomial σ K}

/-- The admissible degrees of a pair. -/
def IsPairDegree (p : MvPolynomial σ K × MvPolynomial σ K) : Prop :=
  p.1.IsHomogeneous 1 ∧ p.2.IsHomogeneous 1 ∨ p.1.IsHomogeneous 2 ∧ p.2 = 0 ∨
    p.1 = 0 ∧ p.2.IsHomogeneous 2

variable (hell : ∀ e, (ell e).IsHomogeneous 1) (hQ : ∀ m, (Q m).IsHomogeneous 2)
  (hreg : ∀ e f, Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) →
    f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}))

include hell hQ hreg in
/-- A pair system extended by a list of pairs. -/
theorem exists_hasExtendedHomology_of_model (l : List (MvPolynomial σ K × MvPolynomial σ K))
    {M : Type v} [AddCommGroup M] [Module (MvPolynomial σ K) M] (D : M →ₗ[MvPolynomial σ K] M)
    {ι B : Type} [Fintype ι] [Fintype B] [DecidableEq B] (S : PairSystem ι B K)
    (e : M ≃ₗ[MvPolynomial σ K] B → MvPolynomial σ K) {L : MvPolynomial σ K}
    {f g : ι → MvPolynomial σ K}
    (he : ∀ x, e (D x) = S.total (MvPolynomial σ K) L f g *ᵥ e x) (hL : L.IsHomogeneous 1)
    (hdeg : ∀ i, IsPairDegree (f i, g i)) (hdeg' : ∀ p ∈ l, IsPairDegree p)
    (hsum : L * L + ∑ i, f i * g i + (l.map fun p => p.1 * p.2).sum = 0)
    (hP : Ideal.span (insert L (Set.range f ∪ Set.range g ∪ {x | ∃ p ∈ l, x = p.1 ∨ x = p.2})) =
      Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ m, m * 2 ^ (k + q) = Fintype.card B * 2 ^ l.length ∧
      HasExtendedHomology l D (Ideal.span (Set.range (Fin.append ell Q))) m := by
  induction l generalizing M ι B with
  | nil =>
    obtain ⟨m, gen, hm, hgen⟩ := exists_hasFreeHomology_pairs S hell hQ hreg hL hdeg
      (by simpa using hsum) (by simpa using hP)
    refine ⟨m, by simpa using hm, _, hgen.of_homotopyEquivalence
      { toMap := e.symm.toLinearMap
        invMap := e.toLinearMap
        homotopy := 0
        homotopy' := 0
        toMap_comm := fun x => e.injective (by simp [he])
        invMap_comm := fun x => by simp [he]
        invMap_toMap := fun x => by simp
        toMap_invMap := fun x => by simp }⟩
  | cons p l ih =>
    obtain ⟨e', he'⟩ := S.total_extend (CharTwo.two_eq_zero (R := MvPolynomial σ K)) e he p.1 p.2
    obtain ⟨m, hm, h⟩ := ih (D.pairExtend p.1 p.2) S.extend e' he'
      (fun o => Option.rec (hdeg' p List.mem_cons_self) hdeg o)
      (fun p' hp' => hdeg' p' (List.mem_cons_of_mem _ hp'))
      (by
        rw [List.map_cons, List.sum_cons] at hsum
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
        linear_combination hsum)
      (by
        rw [← hP]
        congr 1
        ext x
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_range, Option.exists,
          Option.elim_none, Option.elim_some, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
        aesop)
    refine ⟨m, ?_, h⟩
    rw [hm, List.length_cons, Fintype.card_prod, Fintype.card_bool, pow_succ]
    ring

include hell hQ hreg in
/-- **The homology of a crossingless weighted grid with a scalar**, extended by pairs. -/
theorem exists_hasExtendedHomology_crossingless (n : ℕ) {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (hd : IsCrossingless d) (w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ K)
    (S : SignAssignment (n + 1)) (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hu : ∀ p, d p = 0 → IsUnit (w p))
    (hone : ∀ p, d p = 1 → w p ∉ Ideal.span (Set.range (Fin.append ell Q)))
    {L : MvPolynomial σ K} (hL : L.IsHomogeneous 1)
    {l : List (MvPolynomial σ K × MvPolynomial σ K)} (hdeg : ∀ p ∈ l, IsPairDegree p)
    (hsum : potential w + L * L + (l.map fun p => p.1 * p.2).sum = 0)
    (hP : Ideal.span (insert L {x | ∃ p ∈ l, x = p.1 ∨ x = p.2}) ⊔ relationIdeal w =
      Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ m, m * 2 ^ (k + q) = 2 ^ (n + l.length) ∧ HasExtendedHomology l
      (weightedBoundary S w + L • LinearMap.id) (Ideal.span (Set.range (Fin.append ell Q))) m := by
  have h2 : (2 : MvPolynomial σ K) = 0 := CharTwo.two_eq_zero
  induction n generalizing l with
  | zero =>
    have : IsEmpty (EmptyRectB 1) := ⟨fun r => r.rect.left_ne_right (Subsingleton.elim _ _)⟩
    have hD : weightedBoundary S w = 0 :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [weightedBoundary, rectCount_single])
    have hI : relationIdeal w = ⊥ := by
      refine Ideal.span_eq_bot.2 ?_
      rintro _ ⟨v, rfl⟩
      rw [show v = (0, 0) from Prod.ext (Fin.fin_one_eq_zero v.1) (Fin.fin_one_eq_zero v.2)]
      simp [potentialDerivative]
    obtain ⟨m, hm, h⟩ := exists_hasExtendedHomology_of_model (ι := PEmpty) hell hQ hreg l
      (weightedBoundary S w + L • LinearMap.id) (PairSystem.empty (B := Equiv.Perm (Fin 1)))
      (Finsupp.linearEquivFunOnFinite _ _ _) (L := L) (f := PEmpty.elim) (g := PEmpty.elim)
      (fun x => by simp [hD, PairSystem.total, PairSystem.element, Matrix.smul_mulVec]) hL
      (fun i => i.elim) hdeg
      (by simpa [potential] using hsum)
      (by
        rw [hI, sup_bot_eq] at hP
        convert hP using 3
        ext x
        simp)
    exact ⟨m, by simpa using hm, h⟩
  | succ n ih =>
    revert w S l
    refine IsCrossingless.induction_on (P := fun d => ∀ w S, (∀ p, (w p).IsHomogeneous (d p)) →
      (∀ p, d p = 0 → IsUnit (w p)) →
      (∀ p, d p = 1 → w p ∉ Ideal.span (Set.range (Fin.append ell Q))) →
      ∀ {l : List (MvPolynomial σ K × MvPolynomial σ K)}, (∀ p ∈ l, IsPairDegree p) →
      potential w + L * L + (l.map fun p => p.1 * p.2).sum = 0 →
      Ideal.span (insert L {x | ∃ p ∈ l, x = p.1 ∨ x = p.2}) ⊔ relationIdeal w =
        Ideal.span (Set.range (Fin.append ell Q)) →
      ∃ m, m * 2 ^ (k + q) = 2 ^ (n + 1 + l.length) ∧ HasExtendedHomology l
        (weightedBoundary S w + L • LinearMap.id) (Ideal.span (Set.range (Fin.append ell Q))) m)
      ?_ ?_ hd
    · intro d hd ⟨c, j, hcj⟩ w S hw hu hone l hdeg hsum hP
      obtain ⟨up, hr⟩ : ∃ up, d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2 := by
        rcases hcj with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨zi, hz⟩ : ∃ zi, zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1 :=
        isUnit_iff_exists_inv'.1 (isUnit_rowProd hd hr hu)
      have hzi : IsUnit zi := IsUnit.of_mul_eq_one _ hz
      set f := cutFirst c j w up with hf
      set g := cutSecond c j w up zi with hg
      have hle : relationIdeal w ≤ Ideal.span (Set.range (Fin.append ell Q)) :=
        hP ▸ le_sup_right
      obtain ⟨T, E, -⟩ := exists_destabEquiv c j S w hz
      have hfg : f ∈ Ideal.span (Set.range (Fin.append ell Q)) ∧
          g ∈ Ideal.span (Set.range (Fin.append ell Q)) :=
        ⟨hle cutFirst_mem_relationIdeal, hle (cutSecond_mem_relationIdeal hz)⟩
      have hcc : ∀ x ∈ Ideal.span (Set.range (Fin.append ell Q)), constantCoeff x = 0 := by
        intro x hx
        refine RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker constantCoeff)).2 ?_ hx)
        rintro _ ⟨i, rfl⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          rw [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_eq]
        · simpa using (hell i).coeff_eq_zero (d := 0) (by simp)
        · simpa using (hQ i).coeff_eq_zero (d := 0) (by simp)
      have hfgdeg : IsPairDegree (f, g) := by
        have h1 := isHomogeneous_cutFirst hd hr hw hu
        have h2' := isHomogeneous_cutSecond hd hr hw hzi
        have hle2 : d (blockCol c up, blockRow j up) ≤ 2 := by
          have := add_blockCol_eq (c := c) (up' := up) hd hr
          omega
        have hzero : ∀ x : MvPolynomial σ K, x.IsHomogeneous 0 →
            x ∈ Ideal.span (Set.range (Fin.append ell Q)) → x = 0 := fun x hx hxP => by
          rw [Dowlin.eq_C_of_isHomogeneous_zero hx, ← constantCoeff_eq, hcc x hxP, map_zero]
        rw [← hf] at h1
        rw [← hg] at h2'
        rcases Nat.lt_trichotomy (d (blockCol c up, blockRow j up)) 1 with h | h | h
        · rw [Nat.lt_one_iff.1 h] at h1 h2'
          exact Or.inr (Or.inr ⟨hzero f h1 hfg.1, h2'⟩)
        · rw [h] at h1 h2'
          exact Or.inl ⟨h1, h2'⟩
        · rw [show d (blockCol c up, blockRow j up) = 2 by omega] at h1 h2'
          exact Or.inr (Or.inl ⟨h1, hzero g h2' hfg.2⟩)
      obtain ⟨m, hm, hH⟩ := ih (hd.deleteRowDegree hr) (deletedWeight c j w up zi) T
        (isHomogeneous_deletedWeight hd hr hw hzi) (isUnit_deletedWeight hd hr hu hzi)
        (fun p hp => deletedWeight_notMem hd hu hr hz hone hp) (l := (f, g) :: l)
        (by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hfgdeg
          · exact hdeg p hp)
        (by
          rw [List.map_cons, List.sum_cons]
          linear_combination hsum - potential_eq_add_cutFirst_mul w hz)
        (by
          have hpairs : Ideal.span (insert L {x | ∃ p ∈ (f, g) :: l, x = p.1 ∨ x = p.2}) =
              Ideal.span {f, g} ⊔ Ideal.span (insert L {x | ∃ p ∈ l, x = p.1 ∨ x = p.2}) := by
            rw [← Ideal.span_union]
            congr 1
            ext x
            simp [or_assoc]
          rw [hpairs]
          refine le_antisymm (sup_le (sup_le ?_ (hP ▸ le_sup_left)) ?_) ?_
          · exact Ideal.span_le.2 (Set.insert_subset hfg.1 (Set.singleton_subset_iff.2 hfg.2))
          · exact relationIdeal_deletedWeight_le hd hu hr hz hone hle
          · rw [← hP]
            refine sup_le (le_sup_right.trans le_sup_left)
              ((relationIdeal_le_span_sup hz).trans ?_)
            exact sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      refine ⟨m, by rw [hm, List.length_cons]; ring, ?_⟩
      rw [HasExtendedHomology, pairExtend_add_smul h2] at hH
      exact hH.of_homotopyEquivalence (addScalarEquiv h2 E L)
    · intro d i j ra rb hd hij hab hia hjb hd' hP' w S hw hu hone l hdeg hsum hP
      obtain ⟨m, hm, hH⟩ := hP' (swapWeight i j w) S (fun p => hw _) (fun p => hu _)
        (fun p => hone _) hdeg (by rw [potential_swapWeight]; exact hsum)
        (by rw [relationIdeal_swapWeight]; exact hP)
      have hU : IsUnit (hexWeight (swapWeight i j w) i j rb ra) := by
        refine isUnit_hexWeight hij hab.symm (fun ρ hρ => ?_) fun ρ hρ => ?_
        · simpa [swapWeight] using hu _ (hjb ρ hρ)
        · simpa [swapWeight] using hu _ (hia ρ hρ)
      have E := addScalarEquiv h2 (weightedBoundarySwapEquiv (T := S) hij hab.symm hU) L
      rw [swapWeight_swapWeight] at E
      exact ⟨m, hm, hH.of_homotopyEquivalence E⟩

include hell hQ hreg in
/-- **The homology of a crossingless weighted grid with a scalar.** -/
theorem exists_hasFreeHomology_crossingless {n : ℕ} {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (hd : IsCrossingless d) (w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ K)
    (S : SignAssignment (n + 1)) (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hu : ∀ p, d p = 0 → IsUnit (w p))
    (hone : ∀ p, d p = 1 → w p ∉ Ideal.span (Set.range (Fin.append ell Q)))
    {L : MvPolynomial σ K} (hL : L.IsHomogeneous 1) (hsum : potential w + L * L = 0)
    (hP : Ideal.span {L} ⊔ relationIdeal w = Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ (m : ℕ) (g : Fin m → Equiv.Perm (Fin (n + 1)) → MvPolynomial σ K),
      m * 2 ^ (k + q) = 2 ^ n ∧ HasFreeHomology (weightedMatrix S w + L • 1).vecMulLinear
        (Ideal.span (Set.range (Fin.append ell Q))) g := by
  classical
  obtain ⟨m, hm, g, hg⟩ := exists_hasExtendedHomology_crossingless hell hQ hreg n hd w S hw hu
    hone hL (l := []) (by simp) (by simpa using hsum) (by simpa using hP)
  let e := Finsupp.linearEquivFunOnFinite (MvPolynomial σ K) (MvPolynomial σ K)
    (Equiv.Perm (Fin (n + 1)))
  have he : ∀ x : Equiv.Perm (Fin (n + 1)) →₀ MvPolynomial σ K,
      e (weightedBoundary S w x) = e x ᵥ* weightedMatrix S w := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Matrix.add_vecMul]
    | single a r =>
      funext y
      rw [← Finsupp.smul_single_one a r, map_smul, map_smul, map_smul, Matrix.smul_vecMul]
      simp [e, weightedMatrix, rectMatrix, weightedBoundary]
  exact ⟨m, _, by simpa using hm, hg.of_homotopyEquivalence
    { toMap := e.toLinearMap
      invMap := e.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := fun x => by simp [he]
      invMap_comm := fun x => e.injective (by simp [he])
      invMap_toMap := fun x => by simp
      toMap_invMap := fun x => by simp }⟩

end FarFloer.KhovanovRank
