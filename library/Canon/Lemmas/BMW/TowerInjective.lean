import Canon.Lemmas.BMW.GenericBasis

/-!
# The maps of the tower of Birman–Murakami–Wenzl algebras are injective

Over every commutative ring and for all invertible parameters the standard map
`BMWAlgebraB.incl` from the algebra on `m` strands to the algebra on `n ≥ m` strands is
injective (`BMWAlgebraB.incl_injective`): it carries the basis of the normal words of
`Canon.Lemmas.BMW.GenericBasis` to normal words of the larger algebra, namely to those whose
last factor is empty, and these are part of its basis.
-/

namespace BMWAlgebraB

section Words

variable {A : Type*} [Monoid A]

/-- An increasing product depends only on the terms that occur in it. -/
theorem ascProd_congr {G G' : ℕ → A} (k : ℕ) :
    ∀ l : ℕ, (∀ i, k ≤ i → i < k + l → G i = G' i) → ascProd G k l = ascProd G' k l
  | 0, _ => rfl
  | l + 1, h => by
    rw [ascProd_succ, ascProd_succ, ascProd_congr k l fun i hk hi => h i hk (by omega),
      h (k + l) (by omega) (by omega)]

/-- A decreasing product depends only on the terms that occur in it. -/
theorem descProd_congr {G G' : ℕ → A} (k : ℕ) :
    ∀ l : ℕ, (∀ i, k ≤ i → i < k + l → G i = G' i) → descProd G k l = descProd G' k l
  | 0, _ => rfl
  | l + 1, h => by
    rw [descProd_succ, descProd_succ, descProd_congr k l fun i hk hi => h i hk (by omega),
      h (k + l) (by omega) (by omega)]

/-- The normal words in the first `t` letters depend only on the first `t` letters. -/
theorem normalWord_congr {G H E G' H' E' : ℕ → A} :
    ∀ t : ℕ, (∀ i < t, G i = G' i) → (∀ i < t, H i = H' i) → (∀ i < t, E i = E' i) →
      ∀ i : NormalIndex t, normalWord G H E t i = normalWord G' H' E' t i
  | 0, _, _, _, _ => rfl
  | t + 1, hG, hH, hE, Sum.inl (k, u) => by
    rw [normalWord_inl, normalWord_inl,
      normalWord_congr t (fun i hi => hG i (by omega)) (fun i hi => hH i (by omega))
        (fun i hi => hE i (by omega)) u,
      descProd_congr (k : ℕ) (t + 1 - k) fun i _ hi => hG i (by have := k.2; omega)]
  | t + 1, hG, hH, hE, Sum.inr (j, v) => by
    rw [normalWord_inr, normalWord_inr,
      normalWord_congr t (fun i hi => hG i (by omega)) (fun i hi => hH i (by omega))
        (fun i hi => hE i (by omega)) v,
      ascProd_congr (j : ℕ) (t - j) fun i _ hi => hH i (by have := j.2; omega),
      hE t (by omega)]

/-- A normal word in the first `t` letters is the normal word in the first `t + 1` letters
whose last factor is empty. -/
theorem normalWord_inl_last (G H E : ℕ → A) (t : ℕ) (u : NormalIndex t) :
    normalWord G H E (t + 1) (Sum.inl (Fin.last (t + 1), u)) = normalWord G H E t u := by
  rw [normalWord_inl, Fin.val_last, Nat.sub_self, descProd_zero, mul_one]

end Words

section Tower

variable {S : Type*} [CommRing S] (a z : Sˣ)

/-- A linear map that carries a basis to a linearly independent family is injective. -/
theorem injective_of_linearIndependent_basis {ι M P : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup P] [Module S P] (b : Module.Basis ι S M) (f : M →ₗ[S] P)
    (h : LinearIndependent S fun i => f (b i)) : Function.Injective f := by
  have hf : ∀ x, f x = Finsupp.linearCombination S (fun i => f (b i)) (b.repr x) := fun x => by
    conv_lhs => rw [← b.linearCombination_repr x]
    exact Finsupp.apply_linearCombination S f b (b.repr x)
  intro x y hxy
  rw [hf, hf] at hxy
  exact b.repr.injective (h hxy)

/-- The normal words in the first `n - 1` letters of the algebra on `n + 1` strands are
linearly independent. -/
theorem linearIndependent_normalWord_succ (n : ℕ) :
    LinearIndependent S
      (normalWord (gSeq a z (n + 1)) (gInvSeq a z (n + 1)) (eSeq a z (n + 1)) (n - 1)) := by
  rcases n with _ | k
  · exact linearIndependent_normalWord a z 1
  · have h := (linearIndependent_normalWord a z (k + 1 + 1)).comp
      (fun u : NormalIndex k => (Sum.inl (Fin.last (k + 1), u) : NormalIndex (k + 1)))
      fun u v huv => (Prod.mk.inj (Sum.inl.inj huv)).2
    have e : (normalWord (gSeq a z (k + 1 + 1)) (gInvSeq a z (k + 1 + 1)) (eSeq a z (k + 1 + 1))
        (k + 1 + 1 - 1)) ∘ (fun u : NormalIndex k =>
          (Sum.inl (Fin.last (k + 1), u) : NormalIndex (k + 1))) =
        normalWord (gSeq a z (k + 1 + 1)) (gInvSeq a z (k + 1 + 1)) (eSeq a z (k + 1 + 1)) k :=
      funext fun u => normalWord_inl_last _ _ _ k u
    rw [e] at h
    exact h

/-- The one-step map of the tower carries the normal words of the algebra on `n` strands to
the normal words in the same letters of the algebra on `n + 1` strands. -/
theorem incl_normalWord (n : ℕ) (i : NormalIndex (n - 1)) :
    incl a z (Nat.le_succ n) (normalWord (gSeq a z n) (gInvSeq a z n) (eSeq a z n) (n - 1) i) =
      normalWord (gSeq a z (n + 1)) (gInvSeq a z (n + 1)) (eSeq a z (n + 1)) (n - 1) i := by
  rw [map_normalWord]
  refine normalWord_congr (n - 1) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) i
  · rw [gSeq, dif_pos hj, incl_g, gSeq, dif_pos (by omega)]
    rfl
  · rw [gInvSeq, dif_pos hj, incl_g_inv, gInvSeq, dif_pos (by omega)]
    rfl
  · rw [eSeq, dif_pos hj, incl_e, eSeq, dif_pos (by omega)]
    rfl

/-- The one-step map of the tower, from the algebra on `n` strands to the algebra on `n + 1`
strands, is injective. -/
theorem incl_succ_injective (n : ℕ) : Function.Injective (incl a z (Nat.le_succ n)) := by
  refine injective_of_linearIndependent_basis (normalBasis a z n)
    (incl a z (Nat.le_succ n)).toLinearMap ?_
  have e : (fun i => (incl a z (Nat.le_succ n)).toLinearMap (normalBasis a z n i)) =
      normalWord (gSeq a z (n + 1)) (gInvSeq a z (n + 1)) (eSeq a z (n + 1)) (n - 1) :=
    funext fun i => by
      rw [normalBasis_apply, AlgHom.toLinearMap_apply, incl_normalWord]
  rw [e]
  exact linearIndependent_normalWord_succ a z n

/-- Over every commutative ring and for all invertible parameters the standard map from the
Birman–Murakami–Wenzl algebra on `m` strands to the algebra on `n ≥ m` strands is injective:
the algebras form a tower of inclusions. -/
theorem incl_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (incl a z h) := by
  induction n, h using Nat.le_induction with
  | base =>
    have e : incl a z (le_refl m) = AlgHom.id S (BMWAlgebraB S a z m) :=
      algHom_ext a z (fun i => incl_g a z _ i) fun i => incl_e a z _ i
    rw [e]
    exact Function.injective_id
  | succ n hmn ih =>
    have e : ⇑(incl a z (hmn.trans (Nat.le_succ n))) =
        ⇑(incl a z (Nat.le_succ n)) ∘ ⇑(incl a z hmn) :=
      funext fun x => (incl_incl a z hmn (Nat.le_succ n) x).symm
    rw [e]
    exact (incl_succ_injective a z n).comp ih

end Tower

end BMWAlgebraB
