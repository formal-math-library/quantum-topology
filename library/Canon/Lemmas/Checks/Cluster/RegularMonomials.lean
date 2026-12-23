/-
Cluster monomials are Laurent polynomials in every seed.
-/
import Canon.Cluster.LaurentClusterMonomial
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalChart

/-!
# Cluster monomials are regular on the cluster variety

A cluster monomial is a monomial on the torus of one seed.  By the Laurent phenomenon it extends to
a regular function on the cluster variety, which is the union of the tori of all seeds: it is a
Laurent polynomial in the extended cluster of every seed.  This is proved here for
`Cluster.SkewSymmetrizableSeed.laurentClusterMonomials`, when the columns of the exchange matrix
are independent, the Injectivity Assumption of Gross, Hacking, Keel and Kontsevich.

## Main results

* `Checks.RegularMonomials.mem_adjoin_of_mem_laurentClusterMonomials`: a cluster monomial is a
  Laurent polynomial in every extended cluster.
-/

namespace Checks.RegularMonomials

open Cluster SkewSymmetrizableSeed LaurentPhenomenon AddMonoidAlgebra

variable (k : Type*) [Field k] [CharZero k] {F : Type*} [Field F] [Algebra k F] {m : ℕ}
  {ex : Finset (Fin m)}

/-- The rule of coefficients for seeds without coefficients: all of them are `1`. -/
def trivialRule : CoeffRule Unit k where
  h _ := 1
  h_inv _ := rfl
  ψ := 1
  add_ne_zero _ _ := by simp

/-- The labels of a seed, sorted into the exchangeable and the frozen ones. -/
def labels (ex : Finset (Fin m)) : ex ⊕ {i // i ∉ ex} ≃ Fin m :=
  Equiv.sumCompl (· ∈ ex)

/-- The seed `S` of a pattern is the labelled pair `U` of a family and an exchange matrix. -/
structure IsSeedOf (S : Seed ex {i // i ∉ ex} Unit F)
    (U : (Fin m → F) × Matrix (Fin m) ex ℤ) : Prop where
  /-- The variables are the members of the family. -/
  var : ∀ l, (S.X l : F) = U.1 (labels ex l)
  /-- The columns are those of the matrix. -/
  col : ∀ j l, S.D.col j l = U.2 (labels ex l) j

variable {S T : Seed ex {i // i ∉ ex} Unit F} {U V : (Fin m → F) × Matrix (Fin m) ex ℤ}

/-- The mutation of a pattern is the mutation of the labelled pair. -/
theorem IsSeedOf.mutationAt (h : IsSeedOf S U) {i : ex}
    (hT : S.IsStep (trivialRule k) (algebraMap k F) i T) :
    IsSeedOf T (SkewSymmetrizableSeed.mutationAt i U.1 U.2) := by
  classical
  have hi : labels ex (Sum.inl i) = i := rfl
  refine ⟨fun l => ?_, fun j l => ?_⟩
  · by_cases hl : l = Sum.inl i
    · subst hl
      have hprod (v : ex ⊕ {i // i ∉ ex} → ℤ) :
          ((∏ l, S.X l ^ posPart' v l : Fˣ) : F) =
            ∏ i, U.1 i ^ (v ((labels ex).symm i)).toNat := by
        rw [Units.coe_prod, ← (labels ex).prod_comp]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [Equiv.symm_apply_apply, Units.val_zpow_eq_zpow_val, h.var, posPart', ← zpow_natCast]
        congr 1
        omega
      rw [hi]
      refine Eq.trans ?_ (Function.update_self (i : Fin m) _ U.1).symm
      rw [hT.new, newVar, map_mul, S.ev_single_neg_single, binom, map_add, S.ev_single,
        S.ev_single, hprod, hprod, Units.val_inv_eq_inv_val, h.var, hi, div_eq_mul_inv]
      simp [trivialRule, h.col]
    · have hl' : labels ex l ≠ i := fun h' => hl ((labels ex).injective (h'.trans hi.symm))
      rw [hT.others l hl, h.var]
      exact (Function.update_of_ne hl' _ _).symm
  · rw [hT.data]
    simp only [Data.mut, mutCol, SkewSymmetrizableSeed.mutationAt, matrixMutation,
      Matrix.of_apply, h.col, hi, abs_mul_add_mul_abs_ediv_two_eq]
    by_cases hj : j = i
    · simp [hj]
    · by_cases hl : l = Sum.inl i
      · simp [hl, hj, hi]
      · have hl' : labels ex l ≠ i := fun h' => hl ((labels ex).injective (h'.trans hi.symm))
        simp [hj, hl, hl']

/-- A pair reached from a seed of a pattern is a seed of the pattern. -/
theorem IsSeedOf.exists_path (h : IsSeedOf S U) (hS : S.IsGood (algebraMap k F))
    (hV : LabelledReachable U V) :
    ∃ w T, Path (trivialRule k) (algebraMap k F) w S T ∧ IsSeedOf T V := by
  classical
  induction hV with
  | refl => exact ⟨[], S, rfl, h⟩
  | @tail V _ _ hi ih =>
    obtain ⟨i, rfl⟩ := hi
    obtain ⟨w, T, hw, hT⟩ := ih
    obtain ⟨T', hT'⟩ := T.exists_isStep (trivialRule k) (hw.isGood hS).injective i
    exact ⟨w ++ [i], T', hw.concat hT', hT.mutationAt k hT'⟩

/-- The frozen variables are the same in all seeds. -/
theorem frozen_eq_of_path {w : List ex} (h : Path (trivialRule k) (algebraMap k F) w S T)
    (l : {i // i ∉ ex}) : T.X (Sum.inr l) = S.X (Sum.inr l) := by
  classical
  induction w generalizing S with
  | nil => exact congrArg (fun S => S.X (Sum.inr l)) h
  | cons i w ih =>
    obtain ⟨V, hV, hw⟩ := h
    exact (ih hw).trans (hV.others _ (by simp))

/-- Two sequences of mutations from one seed give a sequence from the end of the first to the end
of the second. -/
theorem exists_path_of_path {w w' : List ex} {T' : Seed ex {i // i ∉ ex} Unit F}
    (hS : S.IsGood (algebraMap k F)) (h : Path (trivialRule k) (algebraMap k F) w S T)
    (h' : Path (trivialRule k) (algebraMap k F) w' S T') :
    ∃ v, Path (trivialRule k) (algebraMap k F) v T T' := by
  classical
  induction w generalizing S w' with
  | nil =>
    obtain rfl : T = S := h
    exact ⟨w', h'⟩
  | cons i w ih =>
    obtain ⟨V, hV, hw⟩ := h
    exact ih (hS.step hV) hw (w' := i :: w') ⟨S, hV.symm hS.valid, h'⟩

omit [CharZero k] in
/-- A Laurent polynomial in a seed lies in the algebra generated by its variables and their
inverses. -/
theorem IsSeedOf.mem_adjoin (h : IsSeedOf S U) {z : F} (hz : z ∈ (S.ev (algebraMap k F)).range) :
    z ∈ Algebra.adjoin k (Set.range U.1 ∪ Set.range fun i => (U.1 i)⁻¹) := by
  classical
  obtain ⟨r, rfl⟩ := hz
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_mem]
  | add r s hr hs => rw [map_add]; exact add_mem hr hs
  | single g a =>
    rw [S.ev_single, Units.coe_prod]
    refine mul_mem (Subalgebra.algebraMap_mem _ a) (prod_mem fun l _ => ?_)
    obtain ⟨n, hn | hn⟩ := (g l).eq_nat_or_neg
    · rw [hn, zpow_natCast, Units.val_pow_eq_pow_val, h.var]
      exact pow_mem (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self _))) n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, h.var]
      exact pow_mem (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self _))) n

/-- **Cluster monomials are regular functions.**  Let the variables `x` be algebraically
independent, let the columns of the exchange matrix `B` be independent and its principal part
skew-symmetrizable.  Then every cluster monomial is a Laurent polynomial in the extended cluster of
every seed, so that it extends from the torus of its own seed to the whole cluster variety. -/
theorem mem_adjoin_of_mem_laurentClusterMonomials {x : Fin m → F} (hx : AlgebraicIndependent k x)
    {B : Matrix (Fin m) ex ℤ} (hrank : Function.Injective B.mulVec) (d : ex → ℕ+)
    (hB : ∀ i j : ex, ((d i : ℕ) : ℤ) * B i j = -(((d j : ℕ) : ℤ) * B j i))
    (hU : LabelledReachable (x, B) U) {z : F} (hz : z ∈ laurentClusterMonomials (x, B)) :
    z ∈ Algebra.adjoin k (Set.range U.1 ∪ Set.range fun i => (U.1 i)⁻¹) := by
  classical
  let S : Seed ex {i // i ∉ ex} Unit F :=
    { D := ⟨fun _ => (), fun j l => B (labels ex l) j⟩
      X := fun l => Units.mk0 (x (labels ex l)) (hx.ne_zero _) }
  have hS : IsSeedOf S (x, B) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hgood : S.IsGood (algebraMap k F) := by
    refine ⟨Data.valid_of_skewSymmetrizable (d := fun i => (d i : ℕ)) (fun i => by simp)
      (fun j => ?_) fun i j => hB i j, fun c hc => ?_, ?_⟩
    · have h1 := hB j j
      have h2 : (0 : ℤ) < (d j : ℕ) := by simp
      have h3 : B j j = 0 := by nlinarith
      exact h3
    · refine hrank ?_
      rw [Matrix.mulVec_zero]
      funext l
      have h1 := hc ((labels ex).symm l)
      simp only [S, Equiv.apply_symm_apply] at h1
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1
    · rw [injective_iff_map_eq_zero]
      intro r hr
      have hli := GarsideBaxter.DonaldsonThomas.linearIndependent_prod_zpow
        (hx.comp _ (labels ex).injective)
      rw [linearIndependent_iff] at hli
      refine AddMonoidAlgebra.coeff_eq_zero.1 (hli r.coeff ?_)
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [← AddMonoidAlgebra.sum_coeff_single r, Finsupp.sum, map_sum] at hr
      rw [← hr]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [S.ev_single, Units.coe_prod, Algebra.smul_def]
      exact congrArg _ (Finset.prod_congr rfl fun l _ =>
        (Units.val_zpow_eq_zpow_val (S.X l) (g l)).symm)
  obtain ⟨W, hW, a, ha, rfl⟩ := hz
  obtain ⟨w, T, hw, hT⟩ := hS.exists_path k hgood hU
  obtain ⟨w', T', hw', hT'⟩ := hS.exists_path k hgood hW
  obtain ⟨v, hv⟩ := exists_path_of_path k hgood hw hw'
  refine hT.mem_adjoin k ?_
  rw [← (labels ex).prod_comp]
  refine prod_mem fun l _ => ?_
  rw [← hT'.var]
  rcases l with l | l
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ha (labels ex (Sum.inl l)) l.2)
    rw [hn, zpow_natCast]
    exact pow_mem (hv.mem_range (hw.isGood hgood) _) n
  · rw [frozen_eq_of_path k hv]
    obtain ⟨n, hn | hn⟩ := (a (labels ex (Sum.inr l))).eq_nat_or_neg
    · rw [hn, zpow_natCast]
      exact pow_mem (RingHom.mem_range.2 ⟨_, T.ev_single_single _ _⟩) n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, ← Units.val_inv_eq_inv_val]
      exact pow_mem (RingHom.mem_range.2 ⟨_, T.ev_single_neg_single _ _⟩) n

end Checks.RegularMonomials
