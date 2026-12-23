import Canon.Bridge.Proofs.Manifold3.Ohtsuki.Brunnian
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.StrandLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairCable
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Forgetting strands of pure braids

A strand of a pure braid is deleted, and put back straight at its old position, in front of the
others. This is an endomorphism of the pure braid group that sends each standard band at the
position to the identity and fixes the other standard bands, so the endomorphisms for different
positions commute and there is one for each set of positions.

## Main definitions

* `Canon.BraidGroup.deleteStrand`: deletion of the strand at a position.
* `Canon.BraidGroup.forgetStrand`, `Canon.BraidGroup.forgetStrands`: deletion and reinsertion.
* `Canon.BraidGroup.forgetSum`: the alternating sum over the sets of forgotten strands.

## Main results

* `Canon.BraidGroup.deleteStrand_standardBand`
* `Canon.BraidGroup.forgetStrands_standardBand`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The positive braid that carries the last position to `p`. -/
def fromLast : (n : ℕ) → ℕ → BraidGroup (n + 1)
  | 0, _ => 1
  | n + 1, p =>
    if p ≤ n then inclusion (n + 1).le_succ (fromLast n p) * natGen (n + 2) n else 1

/-- From a position at or beyond the last, the braid `fromLast` is trivial. -/
theorem fromLast_of_le : ∀ {n p : ℕ}, n ≤ p → fromLast n p = 1
  | 0, _, _ => rfl
  | _ + 1, _, h => if_neg (by omega)

/-- One more strand adds one generator at the end of `fromLast`. -/
theorem fromLast_succ {p : ℕ} (h : p ≤ n) :
    fromLast (n + 1) p = inclusion (n + 1).le_succ (fromLast n p) * natGen (n + 2) n :=
  if_pos h

/-- The braid `fromLast n p` permutes the last position to `p`. -/
theorem toPerm_fromLast : ∀ {n : ℕ} (p : Fin (n + 1)), toPerm (fromLast n p) (Fin.last n) = p
  | 0, p => Subsingleton.elim (α := Fin 1) _ _
  | n + 1, p => by
    induction p using Fin.lastCases with
    | last => simp [fromLast_of_le]
    | cast p =>
      rw [Fin.val_castSucc, fromLast_succ (Nat.le_of_lt_succ p.2), map_mul, Equiv.Perm.mul_apply,
        toPerm_natGen _ (Nat.lt_succ_self n)]
      refine (congrArg _ ((Equiv.swap_apply_right _ _).trans
        (Fin.ext rfl : _ = (Fin.last n).castSucc))).trans ?_
      rw [toPerm_inclusion_castSucc, toPerm_fromLast p]

/-- Passing to the last position and back in front is a loop of the last strand. -/
theorem exists_toLast_mul_fromLast : ∀ {n : ℕ} {p : ℕ}, p ≤ n →
    ∃ x : FreeGroup (Fin n), toLast n p * fromLast n p = FreeGroup.lift (lastLoop n) x
  | 0, p, _ => ⟨1, by simp [fromLast, toLast_of_le]⟩
  | n + 1, p, h => by
    rcases eq_or_lt_of_le h with rfl | h
    · exact ⟨1, by simp [fromLast_of_le, toLast_of_le]⟩
    obtain ⟨x, hx⟩ := exists_toLast_mul_fromLast (Nat.le_of_lt_succ h)
    refine ⟨FreeGroup.map Fin.castSucc x * FreeGroup.of (Fin.last n), ?_⟩
    rw [toLast_succ_left (Nat.le_of_lt_succ h), fromLast_succ (Nat.le_of_lt_succ h), map_mul,
      lift_lastLoop_map_castSucc, FreeGroup.lift_apply_of, lastLoop_last, ← hx, map_mul]
    group

/-- The standard band of the positions `k < l`: the loop of the strand at `l` around that at
`k`, among the first `l + 1` strands. -/
def standardBand (l : Fin n) (k : Fin (l : ℕ)) : pureBraidGroup n :=
  ⟨inclusion l.isLt (lastLoop l k),
    MonoidHom.mem_ker.2 (toPerm_inclusion _ _ (toPerm_lastLoop _ k))⟩

/-- A standard band is the included last loop of its two positions. -/
theorem coe_standardBand (l : Fin n) (k : Fin (l : ℕ)) :
    (standardBand l k : BraidGroup n) = inclusion l.isLt (lastLoop l k) :=
  rfl

/-- Adding no strand changes nothing. -/
theorem inclusion_le_rfl {h : n ≤ n} (g : BraidGroup n) : inclusion h g = g :=
  DFunLike.congr_fun (hom_ext (φ := inclusion h) (ψ := MonoidHom.id _) fun i => by simp) g

/-- Adding a strand sends a standard band to the standard band at the same positions. -/
theorem pureInclusion_standardBand (l : Fin n) (k : Fin (l : ℕ)) :
    pureInclusion n (standardBand l k) = standardBand l.castSucc (Fin.cast (by simp) k) :=
  Subtype.ext ((coe_pureInclusion n _).trans (inclusion_inclusion _ _ _))

/-- A generating loop of the last strand is a standard band. -/
theorem pureLoop_of_eq_standardBand (k : Fin n) :
    pureLoop n (FreeGroup.of k) = standardBand (Fin.last n) (Fin.cast (by simp) k) := by
  refine Subtype.ext ?_
  rw [coe_pureLoop, FreeGroup.lift_apply_of, coe_standardBand]
  exact (inclusion_le_rfl _).symm

/-- The standard bands generate the pure braid group. -/
theorem closure_standardBands : ∀ n : ℕ,
    Subgroup.closure (Set.range fun x : Σ l : Fin n, Fin (l : ℕ) => standardBand x.1 x.2) = ⊤
  | 0 => by
    rw [eq_top_iff]
    intro g _
    have : Subsingleton (BraidGroup 0) :=
      subsingleton_of_forall_eq 1 fun a => by
        induction a using induction_on with
        | one => rfl
        | σ_mul i _ _ => exact i.elim0
        | inv_σ_mul i _ _ => exact i.elim0
    rw [show g = 1 from Subtype.ext (Subsingleton.elim _ _)]
    exact one_mem _
  | n + 1 => by
    rw [eq_top_iff]
    intro g _
    obtain ⟨x, b, rfl⟩ := exists_combed g
    refine mul_mem ?_ ?_
    · clear * -
      induction x using FreeGroup.induction_on with
      | C1 => simp
      | of k =>
        rw [pureLoop_of_eq_standardBand]
        exact Subgroup.subset_closure ⟨⟨Fin.last n, _⟩, rfl⟩
      | inv_of k ih => rw [map_inv]; exact inv_mem ih
      | mul a c ha hc => rw [map_mul]; exact mul_mem ha hc
    · rename_i hm
      clear hm x
      induction (closure_standardBands n ▸ Subgroup.mem_top b :
          b ∈ Subgroup.closure (Set.range fun x : Σ l : Fin n, Fin (l : ℕ) =>
            standardBand x.1 x.2)) using Subgroup.closure_induction with
      | mem b hb =>
        obtain ⟨⟨l, k⟩, rfl⟩ := hb
        rw [pureInclusion_standardBand]
        exact Subgroup.subset_closure ⟨⟨l.castSucc, _⟩, rfl⟩
      | one => simp
      | mul a c _ _ ha hc => rw [map_mul]; exact mul_mem ha hc
      | inv a _ ha => rw [map_inv]; exact inv_mem ha

/-- Homomorphisms of the pure braid group that agree on the standard bands are equal. -/
theorem pureBraidGroup_hom_ext {G : Type*} [Group G] {f g : pureBraidGroup n →* G}
    (h : ∀ l k, f (standardBand l k) = g (standardBand l k)) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_standardBands n) (by
    rintro _ ⟨⟨l, k⟩, rfl⟩
    exact h l k)

/-- A loop of the last strand seen past the passage of another strand to the position before
it. -/
theorem conj_fromLast_lastLoop : ∀ {n : ℕ} (p : Fin (n + 1)) (j : Fin n),
    (fromLast (n + 1) p)⁻¹ * lastLoop (n + 1) (p.succAbove j) * fromLast (n + 1) p =
      inclusion (n + 1).le_succ (lastLoop n j)
  | 0, _, j => j.elim0
  | n + 1, p, j => by
    set t := natGen (n + 3) (n + 1) with ht
    set s := natGen (n + 3) n with hs
    have hb : s * t * s = t * s * t := natGen_braid (n := n + 3) (i := n) (by omega)
    induction p using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_last, lastLoop_castSucc, fromLast_succ (by simp), Fin.val_last,
        fromLast_of_le le_rfl, map_one, one_mul, ← ht]
      group
    | cast p =>
      have hu : fromLast (n + 2) (p.castSucc : ℕ) =
          inclusion (show n + 1 ≤ n + 3 by omega) (fromLast n p) * s * t := by
        rw [Fin.val_castSucc, fromLast_succ (show (p : ℕ) ≤ n + 1 by omega),
          fromLast_succ (show (p : ℕ) ≤ n by omega), map_mul, inclusion_inclusion,
          inclusion_natGen _ (show n < n + 2 - 1 by omega)]
      set U := inclusion (show n + 1 ≤ n + 3 by omega) (fromLast n p)
      have hUt : Commute U t := inclusion_commute_natGen _ le_rfl _
      rw [hu]
      induction j using Fin.lastCases with
      | last =>
        rw [show p.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega), Fin.succ_last],
          lastLoop_last, lastLoop_last, map_pow, inclusion_natGen _ (show n < n + 2 - 1 by omega),
          ← ht, ← hs]
        have hU : U⁻¹ * t ^ 2 * U = t ^ 2 := by
          rw [mul_assoc, ← ((hUt.pow_right 2)).eq]; group
        calc (U * s * t)⁻¹ * t ^ 2 * (U * s * t) = t⁻¹ * s⁻¹ * (U⁻¹ * t ^ 2 * U) * s * t := by
              group
          _ = t⁻¹ * s⁻¹ * t * (t * s * t) := by rw [hU, pow_two]; group
          _ = t⁻¹ * s⁻¹ * t * (s * t * s) := by rw [hb]
          _ = t⁻¹ * s⁻¹ * (t * s * t) * s := by group
          _ = t⁻¹ * s⁻¹ * (s * t * s) * s := by rw [hb]
          _ = _ := by rw [pow_two]; group
      | cast j =>
        rw [Fin.castSucc_succAbove_castSucc, lastLoop_castSucc, lastLoop_castSucc]
        have ih := congrArg (inclusion (show n + 2 ≤ n + 3 by omega))
          (conj_fromLast_lastLoop p j)
        rw [fromLast_succ (show (p : ℕ) ≤ n by omega), inclusion_inclusion] at ih
        simp only [map_mul, map_inv, mul_inv_rev, inclusion_inclusion,
          inclusion_natGen _ (show n < n + 2 - 1 by omega)] at ih
        set A := inclusion (show n + 2 ≤ n + 3 by omega) (lastLoop (n + 1) (p.succAbove j))
        simp only [map_mul, map_inv, inclusion_inclusion,
          inclusion_natGen _ (show n < n + 2 - 1 by omega)]
        rw [← ht, ← hs] at *
        set B := inclusion (show n + 1 ≤ n + 3 by omega) (lastLoop n j)
        change s⁻¹ * U⁻¹ * A * (U * s) = B at ih
        have hA : U⁻¹ * A * U = s * B * s⁻¹ := by rw [← ih]; group
        have hBt : Commute B t := inclusion_commute_natGen _ le_rfl _
        have hts : s⁻¹ * (t⁻¹ * s * t) = t * s⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq]
          calc s⁻¹ * (t⁻¹ * s * t) * s = s⁻¹ * t⁻¹ * (s * t * s) := by group
            _ = t := by rw [hb]; group
        have hUt' : U⁻¹ * t = t * U⁻¹ := hUt.inv_left.eq
        calc (U * s * t)⁻¹ * (t * A * t⁻¹) * (U * s * t)
            = t⁻¹ * s⁻¹ * (U⁻¹ * t) * A * (t⁻¹ * U) * s * t := by group
          _ = (t⁻¹ * s⁻¹ * t) * (U⁻¹ * A * U) * (t⁻¹ * s * t) := by
            rw [hUt', hUt.inv_right.symm.eq]; group
          _ = (s⁻¹ * (t⁻¹ * s * t))⁻¹ * B * (s⁻¹ * (t⁻¹ * s * t)) := by rw [hA]; group
          _ = s * (t⁻¹ * (B * t)) * s⁻¹ := by rw [hts]; group
          _ = s * B * s⁻¹ := by rw [hBt.eq]; group

/-- Deletion of the strand at the position `p` of a pure braid. -/
def deleteStrand (p : Fin (n + 1)) : pureBraidGroup (n + 1) →* pureBraidGroup n :=
  (deleteLast n).comp
    (haveI : (pureBraidGroup (n + 1)).Normal := MonoidHom.normal_ker _
    (MulAut.conjNormal (fromLast n p)⁻¹).toMonoidHom)

/-- Deleting the strand at `p` is deleting the last strand of the conjugate by `fromLast n p`. -/
theorem deleteStrand_apply (p : Fin (n + 1)) {g h : pureBraidGroup (n + 1)}
    (e : (h : BraidGroup (n + 1)) = (fromLast n p)⁻¹ * g * fromLast n p) :
    deleteStrand p g = deleteLast n h := by
  have : (pureBraidGroup (n + 1)).Normal := MonoidHom.normal_ker _
  refine congrArg (deleteLast n) (Subtype.ext ?_)
  rw [e]
  exact (MulAut.conjNormal_apply _ _).trans (by rw [inv_inv])

/-- A conjugate of a pure braid by `fromLast n p` is pure. -/
theorem conj_fromLast_mem (p : Fin (n + 1)) (g : pureBraidGroup (n + 1)) :
    (fromLast n p)⁻¹ * g * fromLast n p ∈ pureBraidGroup (n + 1) := by
  refine MonoidHom.mem_ker.2 ?_
  rw [map_mul, map_mul, MonoidHom.mem_ker.1 g.2, mul_one, map_inv, inv_mul_cancel]

/-- The strand is deleted in the same way when it is carried to the end behind the others. -/
theorem deleteStrand_eq_toLast (p : Fin (n + 1)) {g h : pureBraidGroup (n + 1)}
    (e : (h : BraidGroup (n + 1)) = toLast n p * g * (toLast n p)⁻¹) :
    deleteStrand p g = deleteLast n h := by
  obtain ⟨x, hx⟩ := exists_toLast_mul_fromLast (Nat.le_of_lt_succ p.2)
  rw [← coe_pureLoop] at hx
  rw [deleteStrand_apply p (h := ⟨_, conj_fromLast_mem p g⟩) rfl,
    show h = pureLoop n x * ⟨_, conj_fromLast_mem p g⟩ * (pureLoop n x)⁻¹ from Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hx, e]
      group)]
  simp

/-- A standard band at a position is deleted with the strand there; the others keep their
strands. -/
theorem deleteStrand_standardBand (p l : Fin (n + 1)) (k : Fin (l : ℕ)) :
    if p = l ∨ (p : ℕ) = k then deleteStrand p (standardBand l k) = 1
    else ∃ (l' : Fin n) (k' : Fin (l' : ℕ)),
      deleteStrand p (standardBand l k) = standardBand l' k' ∧
      p.succAbove l' = l ∧ (p.succAbove ⟨k', k'.2.trans l'.2⟩ : ℕ) = k ∧
      (fromLast n p)⁻¹ * standardBand l k * fromLast n p =
        inclusion n.le_succ (standardBand l' k') := by
  obtain ⟨l, hl⟩ := l
  obtain ⟨k, hk⟩ := k
  change k < l at hk
  have key : ∀ (l' : Fin n) (k' : Fin (l' : ℕ)),
      (fromLast n p)⁻¹ * standardBand ⟨l, hl⟩ ⟨k, hk⟩ * fromLast n p =
        inclusion n.le_succ (standardBand l' k') →
      deleteStrand p (standardBand ⟨l, hl⟩ ⟨k, hk⟩) = standardBand l' k' := fun l' k' e => by
    rw [deleteStrand_apply p (h := pureInclusion n (standardBand l' k'))
      ((coe_pureInclusion n _).trans e.symm), deleteLast_pureInclusion]
  split_ifs with h
  · -- a band at the position
    obtain ⟨g, hg, hb⟩ : ∃ g : pureBraidGroup (n + 1),
        g = standardBand ⟨l, hl⟩ ⟨k, hk⟩ ∧ IsBand (⟨k, by omega⟩ : Fin (n + 1)) ⟨l, hl⟩ g := by
      let u : BraidGroup (n + 1) := inclusion (show l + 1 ≤ n + 1 by omega) (toLast l (k + 1))
      let i : Fin (n + 1 - 1) := ⟨k, by omega⟩
      refine ⟨bandElement u i, Subtype.ext ?_, ?_⟩
      · show u * σ i ^ 2 * u⁻¹ = _
        rw [coe_standardBand, lastLoop, map_mul, map_mul, map_inv, map_pow,
          inclusion_natGen _ (show k < l + 1 - 1 by omega),
            natGen_of_lt (show k < n + 1 - 1 by omega)]
      · have e₁ : toPerm (toLast l (k + 1)) (⟨k, hk⟩ : Fin l).castSucc =
            (⟨k, hk⟩ : Fin l).castSucc := by
          have := toPerm_toLast_succAbove (⟨k, hk⟩ : Fin l).succ ⟨k, hk⟩
          rwa [Fin.succAbove_succ_self] at this
        have := isBand_bandElement u i
        rw [show left i = Fin.castLE (show l + 1 ≤ n + 1 by omega) (⟨k, hk⟩ : Fin l).castSucc from
            Fin.ext rfl,
          show right i = Fin.castLE (show l + 1 ≤ n + 1 by omega) (⟨k, hk⟩ : Fin l).succ from
            Fin.ext rfl,
          (toPerm_inclusion_apply _ _).1, (toPerm_inclusion_apply _ _).1, e₁] at this
        rw [show toPerm (toLast l (k + 1)) (⟨k, hk⟩ : Fin l).succ = Fin.last l from
          toPerm_toLast l (⟨k, hk⟩ : Fin l).succ] at this
        exact this
    rw [← hg, deleteStrand_apply p (h := ⟨_, conj_fromLast_mem p g⟩) rfl]
    have hband := hb.conj_of_eq (fromLast n p)⁻¹ ⟨_, conj_fromLast_mem p g⟩ (by rw [inv_inv])
    have hp : toPerm (fromLast n p)⁻¹ p = Fin.last n := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, toPerm_fromLast]
    rcases h with h | h
    · rw [← h, hp] at hband
      exact OhtsukiBrunnian.deleteLast_band_last hband
    · rw [show (⟨k, by omega⟩ : Fin (n + 1)) = p from Fin.ext h.symm, hp] at hband
      exact OhtsukiBrunnian.deleteLast_band_last hband.symm
  push Not at h
  obtain ⟨hpl, hpk⟩ := h
  have hpl' : (p : ℕ) ≠ l := fun e => hpl (Fin.ext e)
  dsimp only at hpk
  rcases lt_or_gt_of_ne hpl' with hlt | hgt
  · -- the strand passes below the loop
    obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin l,
        (⟨p, hlt⟩ : Fin (l + 1)).succAbove j = ⟨k, hk⟩ :=
      Fin.exists_succAbove_eq (by simp [Fin.ext_iff, Ne.symm hpk])
    have hu : ∀ {N : ℕ} (hN : l + 1 ≤ N), fromLast N p = inclusion (by omega) (fromLast (l + 1) p) *
        (List.ofFn fun i : Fin (N - (l + 1)) => natGen (N + 1) (l + 1 + i)).prod := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        simp only [Nat.sub_self, List.ofFn_zero, List.prod_nil, mul_one]
        exact (inclusion_le_rfl _).symm
      | succ N hN ih =>
        rw [fromLast_succ (show (p : ℕ) ≤ N by omega), ih, map_mul, inclusion_inclusion, mul_assoc,
          List.ofFn_congr (show N + 1 - (l + 1) = N - (l + 1) + 1 by omega), List.ofFn_succ',
          List.concat_eq_append, List.prod_append, List.prod_singleton, map_list_prod,
          List.map_ofFn]
        congr 1
        refine congrArg₂ (· * ·) (congrArg _ (List.ofFn_inj.2 (funext fun i => ?_))) ?_
        · exact inclusion_natGen _ (by omega)
        · exact congrArg _ (by simp; omega)
    refine ⟨⟨l, by omega⟩, j, ?_⟩
    have hcore := congrArg (inclusion (show l + 2 ≤ n + 1 by omega))
      (conj_fromLast_lastLoop (⟨p, hlt⟩ : Fin (l + 1)) j)
    simp only [map_mul, map_inv, hj, inclusion_inclusion] at hcore
    have e : (fromLast n p)⁻¹ * standardBand ⟨l + 1, hl⟩ ⟨k, hk⟩ * fromLast n p =
        inclusion n.le_succ (standardBand (⟨l, by omega⟩ : Fin n) j) := by
      have hc : Commute (inclusion (show l + 1 ≤ n + 1 by omega) (lastLoop l j))
          (List.ofFn fun i : Fin (n - (l + 1)) => natGen (n + 1) (l + 1 + i)).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          exact inclusion_commute_natGen _ (Nat.le_add_right _ _) _
      rw [coe_standardBand, coe_standardBand, inclusion_inclusion, hu (show l + 1 ≤ n by omega)]
      set V := (List.ofFn fun i : Fin (n - (l + 1)) => natGen (n + 1) (l + 1 + i)).prod
      calc _ = V⁻¹ * ((inclusion (show l + 2 ≤ n + 1 by omega) (fromLast (l + 1) p))⁻¹ *
            inclusion (show l + 2 ≤ n + 1 by omega) (lastLoop (l + 1) ⟨k, hk⟩) *
            inclusion (show l + 2 ≤ n + 1 by omega) (fromLast (l + 1) p)) * V := by group
        _ = _ := by rw [hcore, mul_assoc, hc.eq]; group
    refine ⟨key _ _ e, ?_, ?_, e⟩
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      exact Fin.ext rfl
    · have := congrArg Fin.val hj
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at this ⊢
      split_ifs at this ⊢ <;> simpa using this
  · -- the band keeps off the strand
    refine ⟨⟨l, by omega⟩, ⟨k, hk⟩, ?_⟩
    have hc : ∀ {N : ℕ} (hN : (p : ℕ) ≤ N),
        Commute (inclusion (show l + 1 ≤ N + 1 by omega) (lastLoop l ⟨k, hk⟩)) (fromLast N p) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rw [fromLast_of_le le_rfl]; exact Commute.one_right _
      | succ N hN ih =>
        rw [fromLast_succ hN]
        refine Commute.mul_right ?_ (inclusion_commute_natGen _ (by omega) _)
        have := ih.map (inclusion (N + 1).le_succ)
        rwa [inclusion_inclusion] at this
    have e : (fromLast n p)⁻¹ * standardBand ⟨l, hl⟩ ⟨k, hk⟩ * fromLast n p =
        inclusion n.le_succ (standardBand (⟨l, by omega⟩ : Fin n) ⟨k, hk⟩) := by
      rw [coe_standardBand, coe_standardBand, inclusion_inclusion, mul_assoc,
        (hc (Nat.le_of_lt_succ p.2)).eq, inv_mul_cancel_left]
    refine ⟨key _ _ e, ?_, ?_, e⟩
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
      exact Fin.ext rfl
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
      rfl

/-- Deletion of the strand at a position and reinsertion of a straight strand there. -/
def forgetStrand : {n : ℕ} → Fin n → pureBraidGroup n →* pureBraidGroup n
  | 0, p => p.elim0
  | n + 1, p =>
    haveI : (pureBraidGroup (n + 1)).Normal := MonoidHom.normal_ker _
    (MulAut.conjNormal (fromLast n p)).toMonoidHom.comp
      ((pureInclusion n).comp (deleteStrand p))

/-- Forgetting a strand conjugates the included deleted braid back to its position. -/
theorem coe_forgetStrand (p : Fin (n + 1)) (g : pureBraidGroup (n + 1)) :
    (forgetStrand p g : BraidGroup (n + 1)) =
      fromLast n p * inclusion n.le_succ (deleteStrand p g) * (fromLast n p)⁻¹ := by
  have : (pureBraidGroup (n + 1)).Normal := MonoidHom.normal_ker _
  exact (MulAut.conjNormal_apply _ _).trans (by rw [← coe_pureInclusion]; rfl)

/-- A standard band is forgotten with either of its strands and kept otherwise. -/
theorem forgetStrand_standardBand (p l : Fin n) (k : Fin (l : ℕ)) :
    forgetStrand p (standardBand l k) =
      if p = l ∨ (p : ℕ) = k then 1 else standardBand l k := by
  cases n with
  | zero => exact p.elim0
  | succ n =>
    refine Subtype.ext ?_
    have h := deleteStrand_standardBand p l k
    split_ifs with hp
    · rw [if_pos hp] at h
      simp [coe_forgetStrand, h]
    · rw [if_neg hp] at h
      obtain ⟨l', k', h₁, -, -, h₂⟩ := h
      rw [coe_forgetStrand, h₁, ← h₂]
      group

/-- Forgetting two strands does not depend on the order. -/
theorem forgetStrand_comm (p q : Fin n) :
    (forgetStrand p).comp (forgetStrand q) = (forgetStrand q).comp (forgetStrand p) := by
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrand_standardBand]
  split_ifs <;> simp_all [forgetStrand_standardBand]

/-- `forgetStrand` in the monoid of endomorphisms. -/
def forgetEnd (p : Fin n) : Monoid.End (pureBraidGroup n) :=
  forgetStrand p

/-- The endomorphisms that forget single strands commute. -/
theorem commute_forgetEnd (p q : Fin n) : Commute (forgetEnd p) (forgetEnd q) :=
  forgetStrand_comm p q

/-- The strands at the positions in `U` forgotten. -/
def forgetStrands (U : Finset (Fin n)) : pureBraidGroup n →* pureBraidGroup n :=
  let e : Monoid.End (pureBraidGroup n) :=
    U.noncommProd forgetEnd fun p _ q _ _ => commute_forgetEnd p q
  e

/-- Forgetting no strand is the identity. -/
@[simp]
theorem forgetStrands_empty : forgetStrands (∅ : Finset (Fin n)) = MonoidHom.id _ :=
  Finset.noncommProd_empty forgetEnd fun p _ q _ _ => commute_forgetEnd p q

/-- Forgetting one more strand composes with `forgetStrand` at it. -/
theorem forgetStrands_insert {p : Fin n} {U : Finset (Fin n)} (hp : p ∉ U) :
    forgetStrands (insert p U) = (forgetStrand p).comp (forgetStrands U) :=
  Finset.noncommProd_insert_of_notMem U p forgetEnd (fun p _ q _ _ => commute_forgetEnd p q) hp

/-- A standard band is forgotten with either of its strands and kept otherwise. -/
theorem forgetStrands_standardBand (U : Finset (Fin n)) (l : Fin n) (k : Fin (l : ℕ)) :
    forgetStrands U (standardBand l k) =
      if l ∈ U ∨ (⟨k, k.2.trans l.2⟩ : Fin n) ∈ U then 1 else standardBand l k := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p U hp ih =>
    rw [forgetStrands_insert hp, MonoidHom.comp_apply, ih]
    simp only [Finset.mem_insert, apply_ite (forgetStrand p), map_one, forgetStrand_standardBand]
    have : (p : ℕ) = k ↔ (⟨k, k.2.trans l.2⟩ : Fin n) = p := by simp [Fin.ext_iff, eq_comm]
    split_ifs <;> simp_all

/-- Forgetting two sets of strands is forgetting their union. -/
theorem forgetStrands_union (U V : Finset (Fin n)) :
    forgetStrands (U ∪ V) = (forgetStrands U).comp (forgetStrands V) := by
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrands_standardBand, Finset.mem_union,
    apply_ite (forgetStrands U), map_one]
  split_ifs <;> simp_all

/-- The alternating sum of a pure braid with the sets of strands in `S` forgotten. -/
def forgetSum (S : Finset (Fin n)) (β : pureBraidGroup n) : MonoidAlgebra ℚ (BraidGroup n) :=
  ∑ U ∈ S.powerset, (-1 : ℚ) ^ U.card • MonoidAlgebra.of ℚ _ (forgetStrands U β : BraidGroup n)

/-- One more position in the alternating sum subtracts the sum of the braid with that strand
forgotten. -/
theorem forgetSum_insert {p : Fin n} {S : Finset (Fin n)} (hp : p ∉ S) (β : pureBraidGroup n) :
    forgetSum (insert p S) β = forgetSum S β - forgetSum S (forgetStrand p β) := by
  rw [forgetSum, Finset.sum_powerset_insert hp, forgetSum, forgetSum, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hpU : p ∉ U := fun h => hp (Finset.mem_powerset.1 hU h)
  rw [Finset.card_insert_of_notMem hpU, pow_succ, mul_neg_one, neg_smul]
  rw [show forgetStrands (insert p U) β = forgetStrands U (forgetStrand p β) from
    DFunLike.congr_fun (g := (forgetStrands U).comp (forgetStrand p)) ?_ β]
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrands_standardBand, forgetStrand_standardBand,
    Finset.mem_insert, apply_ite (forgetStrands U), map_one]
  have : (p : ℕ) = k ↔ (⟨k, k.2.trans l.2⟩ : Fin n) = p := by simp [Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

end Canon.BraidGroup

end
