/-
Maps that respect the kept relators up to scalars respect them.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.World

/-!
# Scalars on exchanges are trivial

Let a map absorb dotted annuli, kill bare ones and turn each exchange of two like copies other
than the marked one into a scalar.  The saddle relation makes the scalars act trivially, so the
map kills all kept relators: signs need not be known.

## Main results

* `Lasagna.keptRelators_le_ker_of_scalars`: such a map kills the kept relators.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {α : Fin m → ℤ}

/-- An exchange beside a further pair, read through the exchanges with a new strand. -/
theorem CablePerm.withPair_eq_conj {k : (Fin m → ℕ) × (Fin m → ℕ)} {σ : CablePerm k}
    {a b : Strand k} (hσ : σ.onStrands = Equiv.swap a b) (hab : a ≠ b) {j : Fin m} {t : Bool}
    {τ τ' : CablePerm (addPair k j)}
    (hτ : τ.onStrands = Equiv.swap (Strand.old j a) (Strand.born k j t))
    (hτ' : τ'.onStrands = Equiv.swap (Strand.old j b) (Strand.born k j t)) :
    σ.withPair j = τ * τ' * τ := by
  refine CablePerm.ext_onStrands fun c => ?_
  rw [CablePerm.withPair_swap hσ, CablePerm.onStrands_mul, CablePerm.onStrands_mul, hτ, hτ']
  have ha : Strand.old j a ≠ Strand.born k j t := Strand.old_ne_born a t
  have hb : Strand.old j b ≠ Strand.born k j t := Strand.old_ne_born b t
  have hab' : Strand.old j a ≠ Strand.old j b := fun e => hab (Strand.old_injective e)
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

variable (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) {i : Fin m} {s : Bool}
  (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

/-- **A map that respects the kept relators up to scalars on exchanges kills them.** -/
theorem keptRelators_le_ker_of_scalars (hsad : HasSaddleRelation A T x) {M : Type}
    [AddCommGroup M] [Module F M] (g : CableSum A T α →ₗ[F] M)
    (hborn : ∀ (k : Multiplicity α) (_ : 1 ≤ sideCount s k.1 i) j v,
      g (lev (k.raise j) (A.bornMap T k.1 j x v)) = g (lev k v))
    (hbare : ∀ (k : Multiplicity α) (_ : 1 ≤ sideCount s k.1 i) j v,
      g (lev (k.raise j) (A.bareMap T k.1 j v)) = 0)
    (hswap : ∀ (k : Multiplicity α) (h : 1 ≤ sideCount s k.1 i) (a b : Strand k.1),
      a.1 = b.1 → a.direction = b.direction → a ≠ Strand.marked s h → b ≠ Strand.marked s h →
      ∀ σ : CablePerm k.1, σ.onStrands = Equiv.swap a b →
      ∃ c : F, ∀ v, g (lev k (A.permMap (hfac k.1) σ v)) = c • g (lev k v)) :
    keptRelators hfac i s x ≤ LinearMap.ker g := by
  classical
  -- the exchange of a copy with the like new strand
  have hnew : ∀ (k : Multiplicity α) (h : 1 ≤ sideCount s k.1 i) (a : Strand k.1) (t : Bool),
      a ≠ Strand.marked s h → a.direction = (Strand.born k.1 a.1 t).direction →
      ∀ τ : CablePerm (addPair k.1 a.1),
      τ.onStrands = Equiv.swap (Strand.old a.1 a) (Strand.born k.1 a.1 t) →
      ∃ c : F, (∀ v, g (lev (k.raise a.1) (A.permMap (hfac _) τ v)) =
          c • g (lev (k.raise a.1) v)) ∧ ∀ v, c • g (lev k v) = g (lev k v) := by
    intro k h a t ha hd τ hτ
    obtain ⟨c, hc⟩ := hswap (k.raise a.1) (one_le_sideCount_addPair a.1 h) (Strand.old a.1 a)
      (Strand.born k.1 a.1 t) (by simp) (by rwa [Strand.direction_old])
      (fun e => ha (Strand.old_injective (e.trans (Strand.old_marked a.1 h).symm)))
      (fun e => Strand.old_ne_born (Strand.marked s h) t
        ((Strand.old_marked a.1 h).trans e.symm)) τ hτ
    refine ⟨c, hc, fun v => ?_⟩
    obtain ⟨b, E, hb, hE, -⟩ := A.exists_braid_strandDot (T := T) τ
    have hs := LinearMap.congr_fun (hsad k.1 a t b E hd hE (by rw [hb]; exact hτ)) v
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hs
    rw [Theory.totalMap_eq_permMap hfac hE, hb] at hs
    have hs' := congrArg (fun z => g (lev (k.raise a.1) z)) hs
    have hX : g (lev (k.raise a.1) (A.strandDot T (Strand.old a.1 a) x
        (A.bareMap T k.1 a.1 v))) = 0 := by
      rw [show A.strandDot T (Strand.old a.1 a) x (A.bareMap T k.1 a.1 v) = _ from
        (LinearMap.congr_fun (A.bareMap_comp_strandDot a.1 a Even.zero x) v).symm]
      exact hbare k h a.1 _
    have hB : g (lev (k.raise a.1) (A.strandDot T (Strand.born k.1 a.1 t) x
        (A.bareMap T k.1 a.1 v))) = g (lev k v) := by
      rw [← hborn k h a.1 v, Theory.bornMap_eq a.1 t Even.zero x]
      rfl
    simp only [map_add, hc, hB, hX, smul_zero, add_zero] at hs'
    exact hs'
  -- exchanges of two copies are not seen
  have hpair : ∀ (k : Multiplicity α) (h : 1 ≤ sideCount s k.1 i) (a b : Strand k.1),
      a.1 = b.1 → a.direction = b.direction → a ≠ b → a ≠ Strand.marked s h →
      b ≠ Strand.marked s h → ∀ σ : CablePerm k.1, σ.onStrands = Equiv.swap a b →
      ∀ v, g (lev k (A.permMap (hfac k.1) σ v)) = g (lev k v) := by
    intro k h a b hab hdir hne ha hb σ hσ v
    obtain ⟨t, ht⟩ : ∃ t, a.direction = (Strand.born k.1 a.1 t).direction := by
      rcases a.direction_eq with e | e
      exacts [⟨true, e⟩, ⟨false, e⟩]
    obtain ⟨τ, -, hτ⟩ := exists_onStrands_eq_swap (a := Strand.old a.1 a)
      (b := Strand.born k.1 a.1 t) (by simp) (Strand.isLeft_eq (by rwa [Strand.direction_old]))
    obtain ⟨c, hc, hc'⟩ := hnew k h a t ha ht τ hτ
    obtain ⟨j, y⟩ := b
    obtain rfl : a.1 = j := hab
    set b : Strand k.1 := ⟨a.1, y⟩
    obtain ⟨τ', -, hτ'⟩ := exists_onStrands_eq_swap (a := Strand.old a.1 b)
      (b := Strand.born k.1 a.1 t) (by simp [b])
      (Strand.isLeft_eq (by rw [Strand.direction_old, ← hdir]; exact ht))
    obtain ⟨c', hd, hd'⟩ := hnew k h b t hb (hdir.symm.trans ht) τ' hτ'
    rw [← hborn k h a.1 (A.permMap (hfac k.1) σ v), ← Theory.permMap_bornMap hfac σ _ Even.zero,
      CablePerm.withPair_eq_conj hσ hne hτ hτ', Theory.permMap_mul_apply hfac,
      Theory.permMap_mul_apply hfac, hc, hd, hc, hborn k h a.1 v, hc', hd', hc']
  refine keptRelators_le_ker hfac x g hborn hbare fun k h σ hσ v => ?_
  -- every permutation that keeps the marked copy is a product of such exchanges
  suffices ∀ n, ∀ σ : CablePerm k.1, (Finset.univ.filter fun a => σ.onStrands a ≠ a).card = n →
      σ.onStrands (Strand.marked s h) = Strand.marked s h →
      ∀ v, g (lev k (A.permMap (hfac k.1) σ v)) = g (lev k v) from this _ σ rfl hσ v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hn hσ v
    by_cases h1 : ∀ a, σ.onStrands a = a
    · rw [show σ = 1 from CablePerm.ext_onStrands fun a => by
        rw [h1, CablePerm.onStrands_one], Theory.permMap_one hfac, Module.End.one_apply]
    push Not at h1
    obtain ⟨a, ha⟩ := h1
    set b := σ.onStrands a
    have haP : a ≠ Strand.marked s h := fun e => ha (by rw [e]; exact (congrArg _ e).trans hσ)
    have hbP : b ≠ Strand.marked s h := fun e => haP (σ.onStrands.injective (e.trans hσ.symm))
    obtain ⟨hfst, hdir⟩ := σ.onStrands_keeps a
    obtain ⟨τ, hτ2, hτ⟩ := exists_onStrands_eq_swap (a := a) (b := b) hfst.symm
      (Strand.isLeft_eq hdir.symm)
    have hrest : ∀ c, σ.onStrands c = c → (τ * σ).onStrands c = c := fun c hc => by
      rw [CablePerm.onStrands_mul, hc, hτ]
      refine Equiv.swap_apply_of_ne_of_ne (fun e => ha ?_) fun e => ?_
      · exact (congrArg σ.onStrands e.symm).trans (hc.trans e)
      · exact ha (σ.onStrands.injective (by rw [show σ.onStrands b = b from e ▸ hc]))
    have hlt : (Finset.univ.filter fun c => (τ * σ).onStrands c ≠ c).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact fun e => hc (hrest c e)
      · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this (by rw [CablePerm.onStrands_mul, hτ]; exact Equiv.swap_apply_right a b)
    rw [show σ = τ * (τ * σ) by rw [← mul_assoc, hτ2, one_mul], Theory.permMap_mul_apply hfac,
      hpair k h a b hfst.symm hdir.symm (Ne.symm ha) haP hbP τ hτ]
    exact ih _ hlt _ rfl (hrest _ hσ) v

end Lasagna

end
