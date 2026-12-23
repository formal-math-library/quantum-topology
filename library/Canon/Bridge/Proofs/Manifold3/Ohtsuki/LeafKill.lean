import Canon.Bridge.Proofs.Manifold3.Ohtsuki.LeafSlide
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.PureWeights

/-!
# Killing a marked strand

A marked strand may be carried to the end, past a base braid on the strands after it. A marked
loop of the last strand is, up to the factor `-2`, the part of the doubled loop beside a clasped
unknot in which both copies take part.

## Main definitions

* `Canon.BraidGroup.tailBraids`: the braids on the strands from a position on.
* `Canon.BraidGroup.doubledPart`: the part of a doubled loop in which both copies take part.

## Main results

* `Canon.BraidGroup.markedClass_toLast`, `Canon.BraidGroup.markedClass_doubledPart`.
-/

noncomputable section

open MonoidAlgebra

namespace Canon.BraidGroup

variable {m n : ℕ}

/-- Forgetting sets of strands commutes with a homomorphism as forgetting single strands does. -/
theorem forgetStrands_map {κ : Type*} [DecidableEq κ] (h : pureBraidGroup n →* pureBraidGroup m)
    (f : κ ↪ Fin m) (g : κ ↪ Fin n)
    (hf : ∀ i x, forgetStrand (f i) (h x) = h (forgetStrand (g i) x)) (U : Finset κ)
    (x : pureBraidGroup n) :
    forgetStrands (U.map f) (h x) = h (forgetStrands (U.map g) x) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [Finset.map_insert, Finset.map_insert, forgetStrands_insert (by simpa using hi),
      forgetStrands_insert (by simpa using hi), MonoidHom.comp_apply, MonoidHom.comp_apply, ih, hf]

theorem forgetStrands_forgetStrand (U : Finset (Fin n)) (p : Fin n) (x : pureBraidGroup n) :
    forgetStrands U (forgetStrand p x) = forgetStrand p (forgetStrands U x) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [forgetStrands_insert hi, MonoidHom.comp_apply, MonoidHom.comp_apply, ih]
    exact DFunLike.congr_fun (forgetStrand_comm i p) _

theorem sum_powerset_map {κ ι M : Type*} [AddCommMonoid M] (f : κ ↪ ι) (S : Finset κ)
    (G : Finset ι → M) :
    ∑ U ∈ (S.map f).powerset, G U = ∑ U ∈ S.powerset, G (U.map f) := by
  refine (Finset.sum_bij (fun U _ => U.map f) (fun U hU => ?_) (fun U _ V _ h => ?_)
    (fun V hV => ?_) fun _ _ => rfl).symm
  · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hU))
  · exact Finset.map_injective f h
  · obtain ⟨U, hU, rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 hV)
    exact ⟨U, Finset.mem_powerset.2 hU, rfl⟩

theorem markedClass_map_of {κ : Type*} [DecidableEq κ] (φ : Fin n → ℤ) (K : BraidGroup n)
    (f : κ ↪ Fin n) (S : Finset κ) (g : pureBraidGroup n) :
    markedClass φ K (S.map f) (of ℚ _ g) = ∑ U ∈ S.powerset,
      (-1 : ℚ) ^ U.card • closureClass (K * (forgetStrands (U.map f) g : BraidGroup n)) φ := by
  rw [markedClass_of, sum_powerset_map]
  simp

/-- The braids on the strands from the position `t` on. -/
def tailBraids (n t : ℕ) : Subgroup (BraidGroup n) :=
  Subgroup.closure {x | ∃ i, t ≤ i ∧ natGen n i = x}

theorem natGen_mem_tailBraids {t i : ℕ} (h : t ≤ i) : natGen n i ∈ tailBraids n t :=
  Subgroup.subset_closure ⟨i, h, rfl⟩

theorem inclusion_mem_tailBraids (h : n ≤ m) {t : ℕ} {K : BraidGroup n}
    (hK : K ∈ tailBraids n t) : inclusion h K ∈ tailBraids m t := by
  refine (?_ : tailBraids n t ≤ (tailBraids m t).comap (inclusion h)) hK
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show inclusion h (natGen n i) ∈ tailBraids m t
  by_cases hin : i < n - 1
  · rw [inclusion_natGen _ hin]; exact natGen_mem_tailBraids hi
  · rw [show natGen n i = 1 from dif_neg hin, map_one]; exact one_mem _

/-- A braid on the strands after `a` moves one position down with either passage to the end. -/
theorem exists_tailBraids_conj {t a : ℕ} (hat : a < t) {K : BraidGroup (n + 1)}
    (hK : K ∈ tailBraids (n + 1) t) :
    ∃ K₀ ∈ tailBraids n (t - 1), toLast n a * K * (toLast n a)⁻¹ = inclusion n.le_succ K₀ ∧
      (fromLast n a)⁻¹ * K * fromLast n a = inclusion n.le_succ K₀ := by
  induction hK using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    by_cases hin : i < n
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      refine ⟨natGen n i, natGen_mem_tailBraids (by omega), ?_, ?_⟩ <;>
        rw [inclusion_natGen _ (show i < n - 1 by omega)]
      · rw [← natGen_mul_toLast n (show a ≤ i by omega) hin]; group
      · rw [mul_assoc, natGen_mul_fromLast (show a < i + 1 by omega) hin]
        group
        simp
    · refine ⟨1, one_mem _, ?_, ?_⟩ <;>
        rw [show natGen (n + 1) i = 1 from dif_neg (by omega), map_one] <;> group
  | one => exact ⟨1, one_mem _, by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨X, hX, hX₁, hX₂⟩ := hx
    obtain ⟨Y, hY, hY₁, hY₂⟩ := hy
    refine ⟨X * Y, mul_mem hX hY, ?_, ?_⟩ <;> rw [map_mul]
    · rw [← hX₁, ← hY₁]; group
    · rw [← hX₂, ← hY₂]; group
  | inv x _ hx =>
    obtain ⟨X, hX, hX₁, hX₂⟩ := hx
    refine ⟨X⁻¹, inv_mem hX, ?_, ?_⟩ <;> rw [map_inv]
    · rw [← hX₁]; group
    · rw [← hX₂]; group

theorem toPerm_toLast_inv_eq_fromLast (a : Fin (n + 1)) :
    toPerm (toLast n a)⁻¹ = toPerm (fromLast n a) := by
  obtain ⟨x, hx⟩ := exists_toLast_mul_fromLast (Nat.le_of_lt_succ a.2)
  have := congrArg toPerm hx
  rw [map_mul, toPerm_lift_lastLoop] at this
  rw [map_inv]
  exact inv_eq_of_mul_eq_one_right this

/-- A marked strand carried to the end. -/
theorem markedClass_toLast (φ : Fin (n + 1) → ℤ) (a : Fin (n + 1)) (S₀ : Finset (Fin n))
    {K : BraidGroup (n + 1)} {K₀ : BraidGroup n}
    (h₁ : toLast n a * K * (toLast n a)⁻¹ = inclusion n.le_succ K₀)
    (h₂ : (fromLast n a)⁻¹ * K * fromLast n a = inclusion n.le_succ K₀)
    (y : MonoidAlgebra ℚ (pureBraidGroup (n + 1))) :
    markedClass φ K (insert a (S₀.map a.succAboveEmb))
        (mapDomainAlgHom ℚ ℚ (conjPureHom (toLast n a)⁻¹) y) =
      markedClass (φ ∘ toPerm (toLast n a)⁻¹) (inclusion n.le_succ K₀)
        (insert (Fin.last n) (S₀.map Fin.castSuccEmb)) y := by
  rw [markedClass_insert _ _ (by simp [Fin.succAbove_ne]),
    markedClass_insert _ _ (by simp [Fin.castSucc_ne_last])]
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    simp only [mapDomainAlgHom_of, markedClass_map_of]
    have hnat : ∀ U : Finset (Fin n), forgetStrands (U.map a.succAboveEmb)
        (conjPureHom (toLast n a)⁻¹ g) = conjPureHom (toLast n a)⁻¹
          (forgetStrands (U.map Fin.castSuccEmb) g) := fun U => by
      have hinv : ∀ x, conjPureHom (toLast n a) (conjPureHom (toLast n a)⁻¹ x) = x := fun x =>
        Subtype.ext (by rw [coe_conjPure, coe_conjPure]; group)
      have h := forgetStrands_map (conjPureHom (toLast n a)) Fin.castSuccEmb a.succAboveEmb
        (fun j x => forgetStrand_conjPure_toLast a j x) U (conjPureHom (toLast n a)⁻¹ g)
      rw [hinv] at h
      rw [h]
      exact Subtype.ext (by rw [coe_conjPure, coe_conjPure]; group)
    congr 1 <;> refine Finset.sum_congr rfl fun U _ => congrArg _ ?_
    · rw [hnat, coe_conjPure, inv_inv, ← closureClass_conj (inclusion n.le_succ K₀ * _)
        (toLast n a) (φ ∘ toPerm (toLast n a)⁻¹), Function.comp_assoc, ← Equiv.Perm.coe_mul,
        ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.coe_one, Function.comp_id, ← h₁]
      congr 1
      group
    · rw [forgetStrands_forgetStrand, forgetStrands_forgetStrand, hnat, coe_forgetStrand,
        forgetStrand_last, MonoidHom.comp_apply, coe_pureInclusion,
        deleteStrand_eq_toLast a (h := forgetStrands (U.map Fin.castSuccEmb) g)
          (by rw [coe_conjPure]; group),
        ← closureClass_conj (K * _) (fromLast n a) φ, ← toPerm_toLast_inv_eq_fromLast, ← h₂]
      congr 1
      group
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [add_sub_add_comm, hx, hy, add_sub_add_comm]
  | smul c x hx =>
    simp only [map_smul] at hx ⊢
    rw [← smul_sub, hx, smul_sub]

/-- Three straight strands added. -/
def pureInclusionThree (n : ℕ) : pureBraidGroup n →* pureBraidGroup (n + 3) :=
  (pureInclusion (n + 2)).comp ((pureInclusion (n + 1)).comp (pureInclusion n))

theorem coe_pureInclusionThree (x : pureBraidGroup n) :
    (pureInclusionThree n x : BraidGroup (n + 3)) =
      inclusion (show n ≤ n + 3 by omega) x := by
  simp only [pureInclusionThree, MonoidHom.comp_apply, coe_pureInclusion, inclusion_inclusion]

/-- The old positions among three more. -/
def threeEmb (n : ℕ) : Fin n ↪ Fin (n + 3) :=
  (Fin.castSuccEmb.trans Fin.castSuccEmb).trans Fin.castSuccEmb

/-- Of a doubled loop, the part in which both copies take part. -/
def doubledPart (x : pureBraidGroup (n + 2)) : MonoidAlgebra ℚ (pureBraidGroup (n + 3)) :=
  of ℚ _ (pureDoubleLast (n + 1) x) - of ℚ _ (pureInclusion (n + 2) x) -
    of ℚ _ (outerInclusion (n + 1) x) + 1

theorem forgetStrand_doubledPart (u : FreeGroup (Fin (n + 1))) :
    mapDomainAlgHom ℚ ℚ (forgetStrand (Fin.last (n + 1)).castSucc)
        (doubledPart (pureLoop (n + 1) u)) = 0 ∧
      mapDomainAlgHom ℚ ℚ (forgetStrand (Fin.last (n + 2)))
        (doubledPart (pureLoop (n + 1) u)) = 0 := by
  have ha : forgetStrand (Fin.last (n + 1)).castSucc (pureDoubleLast (n + 1) (pureLoop (n + 1) u)) =
      outerInclusion (n + 1) (pureLoop (n + 1) u) := by
    rw [forgetStrand_pureDoubleLast_pureLoop, outerInclusion_pureLoop]
  constructor
  · rw [doubledPart, map_add, map_sub, map_sub, map_one, mapDomainAlgHom_of, mapDomainAlgHom_of,
      mapDomainAlgHom_of, forgetStrand_pureInclusion, forgetStrand_last, MonoidHom.comp_apply,
      deleteLast_pureLoop, map_one, map_one, ← ha,
      show ∀ p (x : pureBraidGroup (n + 3)), forgetStrand p (forgetStrand p x) = forgetStrand p x
        from fun p x => DFunLike.congr_fun (forgetStrand_self p) x, map_one]
    abel
  · rw [doubledPart, map_add, map_sub, map_sub, map_one, mapDomainAlgHom_of, mapDomainAlgHom_of,
      mapDomainAlgHom_of, forgetStrand_last]
    simp only [MonoidHom.comp_apply, deleteLast_pureDoubleLast, deleteLast_pureInclusion,
      outerInclusion_pureLoop, deleteLast_pureLoop, map_one]
    abel

/-- Forgetting keeps a loop of the last strand one. -/
theorem exists_forgetStrands_pureLoop (U : Finset (Fin n)) (u : FreeGroup (Fin n)) :
    ∃ v, forgetStrands (U.map Fin.castSuccEmb) (pureLoop n u) = pureLoop n v := by
  obtain ⟨v, hv⟩ :=
    exists_pureLoop_mul_deleteLast (forgetStrands (U.map Fin.castSuccEmb) (pureLoop n u))
  refine ⟨v, hv.trans ?_⟩
  have h := forgetStrands_forgetStrand (U.map Fin.castSuccEmb) (Fin.last n) (pureLoop n u)
  rw [forgetStrand_last, MonoidHom.comp_apply, MonoidHom.comp_apply, deleteLast_pureLoop, map_one,
    map_one] at h
  rw [← h, mul_one]

theorem claspPair_commute (x : BraidGroup n) :
    Commute (inclusion (show n ≤ n + 3 by omega) x) (claspPair n) := by
  have hs := inclusion_commute_natGen (show n ≤ n + 3 by omega) (le_refl n) x
  have ht := inclusion_commute_natGen (show n ≤ n + 3 by omega) (show n ≤ n + 1 by omega) x
  rw [claspPair_eq]
  exact (hs.pow_right 2).mul_right ((ht.mul_right (hs.pow_right 2)).mul_right ht.inv_right)

/-- A marked loop of the last strand is, up to the factor `-2`, the part of the doubled loop in
which both copies take part, beside a clasped unknot. -/
theorem markedClass_doubledPart (φ : Fin n → ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (K₀ : BraidGroup n)
    (S₀ : Finset (Fin n)) (u : FreeGroup (Fin n))
    (A B : MonoidAlgebra ℚ (pureBraidGroup n)) :
    markedClass (claspFraming φ ε) (inclusion (show n ≤ n + 3 by omega) K₀ * claspPair n)
        (insert (Fin.last (n + 1)).castSucc (insert (Fin.last (n + 2)) (S₀.map (threeEmb n))))
        (mapDomainAlgHom ℚ ℚ (pureInclusionThree n) A *
          doubledPart (outerInclusion n (pureLoop n u)) *
          mapDomainAlgHom ℚ ℚ (pureInclusionThree n) B) =
      (-2 : ℚ) • markedClass (Fin.snoc φ ε) (inclusion n.le_succ K₀)
        (insert (Fin.last n) (S₀.map Fin.castSuccEmb))
        (mapDomainAlgHom ℚ ℚ (pureInclusion n) A * (of ℚ _ (pureLoop n u) - 1) *
          mapDomainAlgHom ℚ ℚ (pureInclusion n) B) := by
  have hz := forgetStrand_doubledPart (FreeGroup.map Fin.castSucc u)
  rw [← outerInclusion_pureLoop] at hz
  rw [markedClass_insert_of_forget_eq_zero _ _ (by simp [threeEmb, Fin.ext_iff]; omega)
      (by rw [map_mul, map_mul, hz.1, mul_zero, zero_mul]),
    markedClass_insert_of_forget_eq_zero _ _ (by simp [threeEmb, Fin.ext_iff]; omega)
      (by rw [map_mul, map_mul, hz.2, mul_zero, zero_mul]),
    markedClass_insert_of_forget_eq_zero _ _ (by simp [Fin.castSucc_ne_last])
      (by rw [map_mul, map_mul, map_sub, map_one, mapDomainAlgHom_of, forgetStrand_last,
        MonoidHom.comp_apply, deleteLast_pureLoop, map_one, map_one, sub_self, mul_zero,
        zero_mul])]
  induction A using MonoidAlgebra.induction_on with
  | add x y hx hy => simp only [map_add, add_mul, smul_add, hx, hy]
  | smul c x hx => simp only [map_smul, smul_mul_assoc, hx, smul_comm c (-2 : ℚ)]
  | of α =>
  induction B using MonoidAlgebra.induction_on with
  | add x y hx hy => simp only [map_add, mul_add, smul_add, hx, hy]
  | smul c x hx => simp only [map_smul, mul_smul_comm, hx, smul_comm c (-2 : ℚ)]
  | of β =>
  simp only [doubledPart, mapDomainAlgHom_of, mul_add, mul_sub, add_mul, sub_mul, mul_one,
    ← map_mul, map_add, map_sub, markedClass_map_of, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [← smul_sub, ← smul_add]
  rw [smul_comm (-2 : ℚ)]
  refine congrArg _ ?_
  obtain ⟨v, hv⟩ := exists_forgetStrands_pureLoop U u
  -- forgetting commutes with all the maps
  have h3 : ∀ x, forgetStrands (U.map (threeEmb n)) (pureInclusionThree n x) =
      pureInclusionThree n (forgetStrands U x) := fun x => by
    have := forgetStrands_map (pureInclusionThree n) (threeEmb n) (Function.Embedding.refl _)
      (fun i x => by
        simp [pureInclusionThree, threeEmb, forgetStrand_pureInclusion]) U x
    rwa [Finset.map_refl] at this
  have h1 : ∀ x, forgetStrands (U.map Fin.castSuccEmb) (pureInclusion n x) =
      pureInclusion n (forgetStrands U x) := fun x => by
    have := forgetStrands_map (pureInclusion n) Fin.castSuccEmb (Function.Embedding.refl _)
      (fun i x => forgetStrand_pureInclusion i x) U x
    rwa [Finset.map_refl] at this
  have hD : forgetStrands (U.map (threeEmb n))
      (pureDoubleLast (n + 1) (outerInclusion n (pureLoop n u))) =
        pureDoubleLast (n + 1) (outerInclusion n (pureLoop n v)) := by
    rw [← hv]
    exact forgetStrands_map ((pureDoubleLast (n + 1)).comp (outerInclusion n)) (threeEmb n)
      Fin.castSuccEmb (fun i x => by
        simp [threeEmb, forgetStrand_pureDoubleLast, forgetStrand_outerInclusion]) U _
  have hA : forgetStrands (U.map (threeEmb n))
      (pureInclusion (n + 2) (outerInclusion n (pureLoop n u))) =
        pureInclusion (n + 2) (outerInclusion n (pureLoop n v)) := by
    rw [← hv]
    exact forgetStrands_map ((pureInclusion (n + 2)).comp (outerInclusion n)) (threeEmb n)
      Fin.castSuccEmb (fun i x => by
        simp [threeEmb, forgetStrand_pureInclusion, forgetStrand_outerInclusion]) U _
  have hB : forgetStrands (U.map (threeEmb n))
      (outerInclusion (n + 1) (outerInclusion n (pureLoop n u))) =
        outerInclusion (n + 1) (outerInclusion n (pureLoop n v)) := by
    rw [← hv]
    exact forgetStrands_map ((outerInclusion (n + 1)).comp (outerInclusion n)) (threeEmb n)
      Fin.castSuccEmb (fun i x => by
        simp [threeEmb, forgetStrand_outerInclusion]) U _
  simp only [map_mul, h3, h1, hD, hA, hB, hv, Subgroup.coe_mul, coe_pureInclusionThree,
    coe_pureInclusion]
  set a : BraidGroup n := (forgetStrands U α : BraidGroup n) with ha
  set b : BraidGroup n := (forgetStrands U β : BraidGroup n) with hb
  have hbp : toPerm b = 1 := MonoidHom.mem_ker.1 (forgetStrands U β).2
  -- the last factor goes round the closure
  have key : ∀ Q : BraidGroup (n + 3),
      closureClass (inclusion (show n ≤ n + 3 by omega) K₀ * claspPair n *
        (inclusion (show n ≤ n + 3 by omega) a * Q * inclusion (show n ≤ n + 3 by omega) b))
        (claspFraming φ ε) =
      closureClass (inclusion (show n ≤ n + 3 by omega) (b * K₀ * a) * claspPair n * Q)
        (claspFraming φ ε) := fun Q => by
    rw [← mul_assoc (inclusion _ K₀ * claspPair n),
      closureClass_mul_comm _ (toPerm_inclusion _ _ hbp), map_mul, map_mul]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (claspPair n), ← (claspPair_commute a).eq, mul_assoc]
  have key₁ : ∀ Q : BraidGroup (n + 1),
      closureClass (inclusion n.le_succ K₀ *
        (inclusion n.le_succ a * Q * inclusion n.le_succ b)) (Fin.snoc φ ε) =
      closureClass (inclusion n.le_succ (b * K₀ * a) * Q) (Fin.snoc φ ε) := fun Q => by
    rw [← mul_assoc, closureClass_mul_comm _ (toPerm_inclusion _ _ hbp), map_mul, map_mul]
    simp only [mul_assoc]
  have e₃ := key 1
  have e₁ := key₁ 1
  rw [mul_one] at e₃ e₁
  rw [key, key, key, e₃, key₁, e₁, mul_one]
  have hpair := closureClass_claspPair (b * K₀ * a) φ v hε
  have hone := closureClass_claspPair (b * K₀ * a) φ (1 : FreeGroup (Fin n)) hε
  have hleft := closureClass_claspPair_left (b * K₀ * a) φ v (ε := ε)
  have hright := closureClass_claspPair_right (b * K₀ * a) φ v hε
  rw [map_one, map_one, mul_one] at hone
  rw [outerInclusion_pureLoop, pureDoubleLast_pureLoop, coe_pureLoop, coe_outerInclusion,
    coe_pureLoop, ← outerLoop_eq_conj, hpair, hleft, hright, hone, coe_pureLoop, mul_one,
    closureClass_inclusion _ _ hε]
  module

end Canon.BraidGroup

end
