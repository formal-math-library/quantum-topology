import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRelations

/-!
# The STU property of the forests of several circles

Le, Murakami and Ohtsuki's Proposition 2.8 says how one element `T_m^n` changes when two
neighbouring points are exchanged. Here it is carried over to the disjoint union of one element
for each of several solid circles.

## Main results

* `Canon.FiniteType.LMO.circleForests_sub_swap`: the difference is the union with one point
  fewer, a vertex attached at it.
* `Canon.FiniteType.LMO.exists_insertion`: the bijection that puts the point back exists.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k : ℕ}

/-- The points of several circles are those of the circles with one point fewer on the circle
`x`, with the point `p` of that circle put back. -/
theorem exists_insertion (m m' : Fin k → ℕ) (x : Fin k) (p : ℕ) (hp : p < m x)
    (hx : m' x + 1 = m x) (hne : ∀ i, i ≠ x → m' i = m i) :
    ∃ E : (Σ i, Fin (m' i)) ⊕ Fin 1 ≃ Σ i, Fin (m i),
      (∀ l, E (.inl ⟨x, l⟩) = ⟨x, insertPoint hx p hp (.inl l)⟩) ∧
      (∀ j, E (.inr j) = ⟨x, ⟨p, hp⟩⟩) ∧
      ∀ i (h : i ≠ x) l, E (.inl ⟨i, l⟩) = ⟨i, finCongr (hne i h) l⟩ := by
  classical
  let f : (Σ i, Fin (m' i)) ⊕ Fin 1 → Σ i, Fin (m i) := Sum.elim
    (fun y => if h : y.1 = x then ⟨x, insertPoint hx p hp (.inl (h ▸ y.2))⟩
      else ⟨y.1, finCongr (hne y.1 h) y.2⟩) fun _ => ⟨x, ⟨p, hp⟩⟩
  have h1 : ∀ l, f (.inl ⟨x, l⟩) = ⟨x, insertPoint hx p hp (.inl l)⟩ := fun l => by simp [f]
  have h3 : ∀ i (h : i ≠ x) l, f (.inl ⟨i, l⟩) = ⟨i, finCongr (hne i h) l⟩ :=
    fun i h l => by simp [f, h]
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, l⟩
      by_cases h : i = x
      · subst h
        obtain ⟨(j | j), rfl⟩ := (insertPoint hx p hp).surjective l
        · exact ⟨.inl ⟨i, j⟩, h1 j⟩
        · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl ⟨i, finCongr (hne i h).symm l⟩, by rw [h3 i h]; simp⟩
    · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        Finset.sum_congr rfl fun i hi => hne i (Finset.ne_of_mem_erase hi), add_assoc, hx]
  exact ⟨Equiv.ofBijective f hf, h1, fun _ => rfl, h3⟩

/-- Exchanging two neighbouring points of one of several circles changes the forests by the
forests with one point fewer, a vertex attached at the place of the two points. -/
theorem circleForests_sub_swap (m m' : Fin k → ℕ) (x : Fin k) (p : ℕ) (hp : p + 1 < m x)
    (hx : m' x + 1 = m x) (hne : ∀ i, i ≠ x → m' i = m i)
    (E : (Σ i, Fin (m' i)) ⊕ Fin 1 ≃ Σ i, Fin (m i))
    (h1 : ∀ l, E (.inl ⟨x, l⟩) = ⟨x, insertPoint hx p (Nat.lt_of_succ_lt hp) (.inl l)⟩)
    (h2 : ∀ j, E (.inr j) = ⟨x, ⟨p, Nat.lt_of_succ_lt hp⟩⟩)
    (h3 : ∀ i (h : i ≠ x) l, E (.inl ⟨i, l⟩) = ⟨i, finCongr (hne i h) l⟩) :
    circleForests R n m -
        mapLegsCls R (Equiv.swap (⟨x, ⟨p, Nat.lt_of_succ_lt hp⟩⟩ : Σ i, Fin (m i))
          ⟨x, ⟨p + 1, hp⟩⟩) (circleForests R n m) =
      mapLegsCls R E (attachCls R (⟨x, ⟨p, by omega⟩⟩ : Σ i, Fin (m' i))
        (circleForests R n m')) := by
  classical
  set f : ∀ i, LeggedSpace R (Fin (m i)) := fun i => forest R n (m i)
  set π : ∀ i, Equiv.Perm (Fin (m i)) := Function.update (fun i => Equiv.refl (Fin (m i))) x
    (Equiv.swap ⟨p, Nat.lt_of_succ_lt hp⟩ ⟨p + 1, hp⟩) with hπdef
  set f' : ∀ i, LeggedSpace R (Fin (m i)) := fun i => mapLegsCls R (π i) (f i) with hf'
  set g := Function.update f x (f x - f' x)
  have hπ : ∀ i, i ≠ x → π i = Equiv.refl _ := fun i h => by
    rw [hπdef, Function.update_of_ne h]
  have hswap : mapLegsCls R (Equiv.swap (⟨x, ⟨p, Nat.lt_of_succ_lt hp⟩⟩ : Σ i, Fin (m i))
      ⟨x, ⟨p + 1, hp⟩⟩) (circleForests R n m) = familyCls R (fun i => Fin (m i)) f' := by
    rw [hf', circleForests, familyCls_mapLegsCls]
    refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext ?_)
    rintro ⟨i, l⟩
    by_cases h : i = x
    · subst h
      simp only [hπdef, Equiv.sigmaCongrRight_apply, Function.update_self]
      exact (sigma_mk_injective (β := fun i => Fin (m i))).swap_apply _ _ l
    · simp only [Equiv.sigmaCongrRight_apply, hπ i h, Equiv.refl_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Sigma.fst e))
        (fun e => h (congrArg Sigma.fst e))
  rw [hswap, circleForests, ← familyCls_sub _ f f' g x (by simp [g])
    (fun i h => by simp [g, h]) fun i h => by simp [g, hf', h, hπ i h, mapLegsCls_refl]]
  refine familyCls_attach (fun i => Fin (m' i)) (fun i => Fin (m i)) _ g x _
    (insertPoint hx p (Nat.lt_of_succ_lt hp)) (fun i h => finCongr (hne i h)) E ?_
    (fun i h => ?_) h1 h2 h3
  · simpa [g, hf', hπdef, f] using forest_stu_insertPoint hx p hp
  · simpa [g, f, h] using forest_cast (hne i h)

end Canon.FiniteType.LMO
