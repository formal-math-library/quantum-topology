/-
Coning off the complexes of signed tuples.
-/
import Canon.Lemmas.BlobComplex.SignedComplexZero

/-!
# A cone point for a complex of signed tuples

If an entry `a` can be put in front of every nonempty tuple that does not have it, keeping the
labels, and only tuples of distinct entries have labels, then putting `a` in front contracts the
complex of signed tuples in positive degrees.

## Main results

* `BlobComplex.SignedComplex.exists_boundary_eq_of_cone`: every cycle of positive degree bounds.
-/

open Function DirectSum

universe u v w

noncomputable section

namespace BlobComplex.SignedComplex

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  {V : ∀ m, (Fin m → β) → Submodule k L}
  (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
  (hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)),
    V (m + 1) B ≤ V m (B ∘ i.succAbove))

local instance coneDiagramsAddCommGroup (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(V m B)) fun B => (V m B).addCommGroup

variable (a : β) (hinj : ∀ {m} (B : Fin m → β), ¬ Injective B → V m B = ⊥)
  (hcone : ∀ {m} (B : Fin (m + 1) → β), a ∉ Set.range B →
    V (m + 1) B ≤ V (m + 2) (Fin.cons a B))

/-- The class of a tuple without labels is zero. -/
theorem gen_eq_zero_of_bot {m : ℕ} {B : Fin m → β} (h : V m B = ⊥) (x : L) :
    gen V hperm B x = 0 := by
  by_cases hx : x ∈ V m B
  · obtain rfl : x = 0 := (Submodule.mem_bot k).1 (h ▸ hx)
    exact gen_zero V hperm B
  · rw [gen, dif_neg hx]

include hinj in
theorem gen_cons_eq_zero {m : ℕ} {B : Fin m → β} (ha : a ∈ Set.range B) (x : L) :
    gen V hperm (Fin.cons a B) x = 0 :=
  gen_eq_zero_of_bot hperm (hinj _ fun h => by
    obtain ⟨j, hj⟩ := ha
    exact Fin.succ_ne_zero j (h (by simp [hj]))) x

/-- Putting `a` in front, on diagrams. -/
def conePre (m : ℕ) : Diagrams V (m + 1) →ₗ[k] Chains V hperm (m + 2) :=
  DirectSum.toModule k _ _ fun B =>
    if hle : V (m + 1) B ≤ V (m + 2) (Fin.cons a B) then
      (orderRelations V hperm (m + 2)).mkQ ∘ₗ
        DirectSum.lof k _ (fun B => ↥(V (m + 2) B)) (Fin.cons a B) ∘ₗ Submodule.inclusion hle
    else 0

include hinj hcone in
theorem conePre_single {m : ℕ} (B : Fin (m + 1) → β) (x : ↥(V (m + 1) B)) :
    conePre hperm a m (single V B x) = gen V hperm (Fin.cons a B) x.1 := by
  rw [conePre, single, DirectSum.toModule_lof]
  split_ifs with hle
  · exact (gen_eq V hperm (Fin.cons a B) ⟨x.1, hle x.2⟩).symm
  · rw [LinearMap.zero_apply,
      gen_cons_eq_zero hperm a hinj (by_contra fun h => hle (hcone B h))]

include hinj hcone in
/-- Putting `a` in front respects the relations. -/
theorem orderRelations_le_ker_conePre (m : ℕ) :
    orderRelations V hperm (m + 1) ≤ LinearMap.ker (conePre hperm a m) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨B, σ, x⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul,
    conePre_single hperm a hinj hcone, conePre_single hperm a hinj hcone, sub_eq_zero]
  have hfun : (Fin.cons a (B ∘ σ) : Fin (m + 2) → β) =
      Fin.cons a B ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp
  rw [hfun, gen_comp_perm, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]

include hinj hcone in
/-- Putting `a` in front. -/
def coneMap (m : ℕ) : Chains V hperm (m + 1) →ₗ[k] Chains V hperm (m + 2) :=
  (orderRelations V hperm (m + 1)).liftQ (conePre hperm a m)
    (orderRelations_le_ker_conePre hperm a hinj hcone m)

theorem coneMap_gen {m : ℕ} {B : Fin (m + 1) → β} {x : L} (hx : x ∈ V (m + 1) B) :
    coneMap hperm a hinj hcone m (gen V hperm B x) = gen V hperm (Fin.cons a B) x := by
  rw [gen_eq V hperm B ⟨x, hx⟩, coneMap, Submodule.liftQ_apply]
  exact conePre_single hperm a hinj hcone B ⟨x, hx⟩

include hcone in
/-- The boundary of a tuple with `a` in front. -/
theorem boundary_cons {m : ℕ} {B : Fin (m + 1) → β} (ha : a ∉ Set.range B) {x : L}
    (hx : x ∈ V (m + 1) B) :
    boundary V hperm hdel (m + 1) (gen V hperm (Fin.cons a B) x) =
      gen V hperm B x -
        ∑ j : Fin (m + 1), (-1 : k) ^ (j : ℕ) • gen V hperm (Fin.cons a (B ∘ j.succAbove)) x := by
  rw [boundary_gen V hperm hdel (hcone B ha hx), Fin.sum_univ_succ, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 3
    funext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp

include hinj in
/-- Forgetting `a` from a tuple and putting it back in front gives the tuple up to the sign. -/
theorem sum_cons_eq {m : ℕ} {B : Fin (m + 1) → β} {j₀ : Fin (m + 1)} (hj : B j₀ = a)
    (x : L) :
    ∑ j : Fin (m + 1), (-1 : k) ^ (j : ℕ) • gen V hperm (Fin.cons a (B ∘ j.succAbove)) x =
      gen V hperm B x := by
  rw [Finset.sum_eq_single j₀ (fun j _ hne => ?_) (by simp)]
  · have hfun : (Fin.cons a (B ∘ j₀.succAbove) : Fin (m + 1) → β) = B ∘ j₀.cycleRange.symm := by
      funext i
      refine Fin.cases ?_ (fun l => ?_) i <;>
        simp [Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, hj]
    rw [hfun, gen_comp_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [← Int.cast_smul_eq_zsmul k, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    rw [gen_cons_eq_zero hperm a hinj (B := B ∘ j.succAbove) ⟨l, by simp [hl, hj]⟩, smul_zero]

include hinj hcone in
/-- Putting `a` in front is a contraction in degrees above `1`. -/
theorem boundary_coneMap_add (m : ℕ) (z : Chains V hperm (m + 2)) :
    boundary V hperm hdel (m + 2) (coneMap hperm a hinj hcone (m + 1) z) +
      coneMap hperm a hinj hcone m (boundary V hperm hdel (m + 1) z) = z := by
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction d using DirectSum.induction_on with
  | zero => simp
  | of B x =>
    show boundary V hperm hdel (m + 2) (coneMap hperm a hinj hcone (m + 1)
        (Submodule.Quotient.mk (single V B x))) +
      coneMap hperm a hinj hcone m (boundary V hperm hdel (m + 1)
        (Submodule.Quotient.mk (single V B x))) = Submodule.Quotient.mk (single V B x)
    rw [← gen_eq, coneMap_gen hperm a hinj hcone x.2, boundary_gen V hperm hdel x.2, map_sum]
    simp only [map_smul]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1 + 1)) _ => congrArg ((-1 : k) ^ (j : ℕ) • ·)
      (coneMap_gen hperm a hinj hcone (hdel B j x.2))]
    by_cases hB : Injective B
    · by_cases ha : a ∈ Set.range B
      · obtain ⟨j₀, hj⟩ := ha
        rw [gen_cons_eq_zero hperm a hinj ⟨j₀, hj⟩, map_zero, zero_add,
          sum_cons_eq hperm a hinj hj]
      · rw [boundary_cons hperm hdel a hcone ha x.2, sub_add_cancel]
    · obtain rfl : x = 0 := Subtype.ext ((Submodule.mem_bot k).1 ((hinj B hB).le x.2))
      simp [gen_zero]
  | add u v hu hv =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, add_add_add_comm, hu, hv]

/-- The label of a chain of degree `0`. -/
def zeroLabel : Chains V hperm 0 →ₗ[k] L :=
  chainsZeroLift V hperm fun B => (V 0 B).subtype

include hinj hcone in
/-- The contraction in degree `1`: what is left is the boundary with `a` in front. -/
theorem boundary_coneMap_one (z : Chains V hperm 1) :
    zeroLabel hperm (boundary V hperm hdel 0 z) ∈ V 1 ![a] ∧
      boundary V hperm hdel 1 (coneMap hperm a hinj hcone 0 z) +
        gen V hperm ![a] (zeroLabel hperm (boundary V hperm hdel 0 z)) = z := by
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction d using DirectSum.induction_on with
  | zero => simp [gen_zero]
  | of B x =>
    show zeroLabel hperm (boundary V hperm hdel 0 (Submodule.Quotient.mk (single V B x))) ∈ _ ∧
      boundary V hperm hdel 1 (coneMap hperm a hinj hcone 0
        (Submodule.Quotient.mk (single V B x))) +
      gen V hperm ![a] (zeroLabel hperm (boundary V hperm hdel 0
        (Submodule.Quotient.mk (single V B x)))) = Submodule.Quotient.mk (single V B x)
    rw [← gen_eq, coneMap_gen hperm a hinj hcone x.2, boundary_gen V hperm hdel x.2,
      Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, zeroLabel,
      chainsZeroLift_gen V hperm _ (hdel B 0 x.2), Submodule.subtype_apply]
    by_cases ha : a ∈ Set.range B
    · obtain ⟨j, hj⟩ := ha
      have hBa : B = ![a] := funext fun i => by rw [Subsingleton.elim i j, hj]; fin_cases j; rfl
      refine ⟨hBa ▸ x.2, ?_⟩
      rw [gen_cons_eq_zero hperm a hinj ⟨j, hj⟩, map_zero, zero_add]
      subst hBa
      rfl
    · have hone : (Fin.cons a B ∘ Fin.succAbove 1 : Fin 1 → β) = ![a] :=
        funext fun i => by fin_cases i; rfl
      refine ⟨hone ▸ hdel (Fin.cons a B) 1 (hcone B ha x.2), ?_⟩
      · rw [boundary_cons hperm hdel a hcone ha x.2, Fin.sum_univ_one, Fin.val_zero,
          pow_zero, one_smul,
          show (Fin.cons a (B ∘ Fin.succAbove 0) : Fin 1 → β) = ![a] from
            funext fun i => by fin_cases i; rfl]
        exact sub_add_cancel _ _
  | add u v hu hv =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add]
    refine ⟨add_mem hu.1 hv.1, ?_⟩
    rw [gen_add V hperm ![a] hu.1 hv.1, add_add_add_comm, hu.2, hv.2]

include hinj hcone in
/-- **Coning off**: every cycle of positive degree bounds. -/
theorem exists_boundary_eq_of_cone {m : ℕ} {z : Chains V hperm (m + 1)}
    (hz : boundary V hperm hdel m z = 0) :
    ∃ r, boundary V hperm hdel (m + 1) r = z := by
  refine ⟨coneMap hperm a hinj hcone m z, ?_⟩
  match m, z, hz with
  | 0, z, hz =>
    have h := (boundary_coneMap_one hperm hdel a hinj hcone z).2
    rwa [hz, map_zero, gen_zero, add_zero] at h
  | m + 1, z, hz =>
    have h := boundary_coneMap_add hperm hdel a hinj hcone m z
    rwa [hz, map_zero, add_zero] at h

end BlobComplex.SignedComplex

end
