/-
Cones of maps of hypercoverings are exact in low weights.
-/
import Canon.Lemmas.DeligneWeight.Total.Cone

/-!
# Exactness in low weights

If the complexes of the levels of hypercoverings are exact in low weights, so are their total
complexes and the cones of their maps.

## Main results

* `FurtherNotions.DeligneWeight.PairFunctor.isAcyclicBelow_cone`
-/

namespace FurtherNotions.DeligneWeight

universe u v

/-- The cone of a map of complexes that are exact in low weights is exact in low weights. -/
theorem FilteredComplex.IsAcyclicBelow.cone {K : FilteredComplex.{u}} {L : FilteredComplex.{v}}
    (hK : K.IsAcyclicBelow) (hL : L.IsAcyclicBelow) (f : Hom K L) :
    (FilteredComplex.cone f).IsAcyclicBelow := by
  obtain ⟨k, hk⟩ := hK
  obtain ⟨l, hl⟩ := hL
  refine ⟨min k l, fun m hm n ⟨a, b⟩ hab h => ?_⟩
  obtain ⟨ha, hb⟩ := Hom.mem_cone_weight.1 hab
  rw [Hom.cone_d_apply] at h
  obtain ⟨a', ha', rfl⟩ := hk (m - 1) (by omega) _ a ha (neg_eq_zero.1 (congrArg Prod.fst h))
  rw [add_sub_cancel_right] at ha'
  obtain ⟨b', hb', h'⟩ := hl m (by omega) n (b + f a')
    (add_mem hb (weight_le (by omega) (f.map_mem ha'))) (by
      rw [map_add, ← f.map_d, add_comm]
      exact congrArg Prod.snd h)
  refine ⟨(-a', b'), Hom.mem_cone_weight.2 ⟨neg_mem (by rwa [sub_add_cancel]), hb'⟩, ?_⟩
  rw [Hom.cone_d_apply, h', map_neg, map_neg, neg_neg, neg_add_cancel_comm_assoc]

namespace FilteredLevels

variable {r : ℕ} {K : FilteredLevels.{u} r}

/-- The differential of the total complex on the first level where an element does not vanish. -/
theorem totalD_apply_of_eq_zero {x : ∀ p, K.obj p} {q : Fin r} (h : ∀ p < q, x p = 0) :
    K.totalD x q = (-1 : ℤ) ^ (q : ℕ) • (K.obj q).d (x q) := by
  obtain ⟨_ | q, hq⟩ := q
  · exact add_zero _
  · rw [totalD_apply, faceSum_succ, h ⟨q, _⟩ (Nat.lt_succ_self q)]
    simp

/-- The total complex of levels that are exact in low weights is exact in low weights. -/
theorem isAcyclicBelow_total (h : ∀ p, (K.obj p).IsAcyclicBelow) : K.total.IsAcyclicBelow := by
  choose k hk using h
  obtain ⟨l, hl⟩ := Finite.exists_ge fun p => k p - p
  refine ⟨l, fun m hm n x hx hdx => ?_⟩
  have step (j : ℕ) (hj : j ≤ r) :
      ∃ y ∈ K.total.weight (n - 1) m, ∀ p : Fin r, (p : ℕ) < j → (x - K.totalD y) p = 0 := by
    induction j with
    | zero => exact ⟨0, zero_mem _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨y, hy, h⟩ := ih (Nat.le_of_succ_le hj)
      let q : Fin r := ⟨j, hj⟩
      have hz : x - K.totalD y ∈ K.total.weight n m :=
        sub_mem hx (by simpa using K.total.d_mem hy)
      have hdz : K.totalD (x - K.totalD y) q = 0 := by
        rw [map_sub, K.totalD_totalD, sub_zero]
        exact congrFun hdx q
      rw [totalD_apply_of_eq_zero (q := q) fun p hp => h p hp,
        (isUnit_one.neg.pow _).smul_eq_zero] at hdz
      obtain ⟨w, hw, hdw⟩ := hk q (m + q) (by have := hl q; omega) _ _ (mem_total_weight.1 hz q) hdz
      refine ⟨y + Pi.single q ((-1 : ℤ) ^ j • w), add_mem hy (mem_total_weight.2 fun p => ?_),
        fun p hp => ?_⟩
      · rcases eq_or_ne p q with rfl | hp
        · rw [Pi.single_eq_same, sub_right_comm]
          exact zsmul_mem hw _
        · rw [Pi.single_eq_of_ne hp]
          exact zero_mem _
      · have hs : ∀ p' < p, Pi.single (M := fun p => K.obj p) q ((-1 : ℤ) ^ j • w) p' = 0 :=
          fun p' hp' => Pi.single_eq_of_ne (by grind) _
        rw [map_add, ← sub_sub, Pi.sub_apply, totalD_apply_of_eq_zero hs]
        rcases eq_or_ne p q with rfl | hpq
        · rw [Pi.single_eq_same, map_zsmul, hdw, smul_smul, ← mul_pow, neg_mul_neg, one_mul,
            one_pow, one_smul, sub_self]
        · rw [Pi.single_eq_of_ne hpq, map_zero, smul_zero, sub_zero]
          exact h p (by grind)
  obtain ⟨y, hy, h⟩ := step r le_rfl
  exact ⟨y, hy, (sub_eq_zero.1 (funext fun p => h p p.2)).symm⟩

end FilteredLevels

namespace PairFunctor

attribute [local instance] Module.Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {E H : CompactifiedHypercovering X r} {F : PairFunctor.{u}}

/-- If the complexes of all log pairs are exact in low weights, so are the cones of the maps of
hypercoverings. -/
theorem isAcyclicBelow_cone (h : ∀ P, (F.obj P).cechComplex.IsAcyclicBelow)
    (f : HypercoveringHom E H) : (F.cone f).IsAcyclicBelow :=
  (FilteredLevels.isAcyclicBelow_total fun p => h (level H p)).cone
    (FilteredLevels.isAcyclicBelow_total fun p => h (level E p)) _

end PairFunctor

end FurtherNotions.DeligneWeight
