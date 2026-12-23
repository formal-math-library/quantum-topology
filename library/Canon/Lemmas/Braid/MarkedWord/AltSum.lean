/-
Alternating sums of a Markov function over marked braid words are unchanged by the moves.
-/
import Canon.Lemmas.Braid.MarkedWord.AltSumFlip
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Braid.Stabilisation

/-!
# Alternating sums and moves

Let `f` be a function of braids, on any numbers of strands, that is invariant under Markov moves,
and suppose that its alternating sums over the marked words with more than `d` marks whose
closure is a singular knot vanish. Then the alternating sum of `f` over a marked word with `d`
marks whose closure is a singular knot is unchanged by the moves of `Braid.MarkedWord.Step`
(`Braid.MarkedWord.altSum_eq_of_step`):

* the change of sign of a letter without a mark changes the alternating sum by the alternating
  sum over the word in which that letter carries one more mark
  (`Braid.MarkedWord.altSum_eq_of_flip`);
* the other local relations hold in the braid group for every choice of signs of the marked
  letters (`Braid.MarkedWord.Rel.mk_mk_resolve_eq`);
* rotations are conjugations, and stabilisations are stabilisations of every braid word of the
  marked word (`Braid.MarkedWord.mk_mk_resolve_lift`);
* renumbering the marks permutes the terms of the sum (`Braid.MarkedWord.altSum_rename`).
-/

namespace Braid

namespace MarkedWord

open BraidGroup

variable {n k : ℕ}

/-- The braid words of a concatenation of marked words. -/
theorem resolve_append (u v : MarkedWord n k) (ε : Fin k → Bool) :
    (u ++ v).resolve ε = u.resolve ε ++ v.resolve ε :=
  List.map_append

/-- The braid words of a marked word whose marks are renumbered. -/
theorem resolve_rename (σ : Fin k → Fin k) (u : MarkedWord n k) (ε : Fin k → Bool) :
    (u.rename σ).resolve ε = u.resolve (ε ∘ σ) := by
  simp only [rename, resolve, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  rcases l with ⟨i, x | j⟩ <;> rfl

/-- The braid words of the two sides of a local relation other than the change of a sign
represent the same braid, whatever the signs of the marked letters. -/
theorem Rel.mk_mk_resolve_eq {s t : MarkedWord n k} (h : Rel n k s t)
    (hflip : ∀ i b, s ≠ [(i, Sum.inl b)]) (ε : Fin k → Bool) :
    mk n (FreeGroup.mk (s.resolve ε)) = mk n (FreeGroup.mk (t.resolve ε)) := by
  cases h with
  | flip i b => exact absurd rfl (hflip i b)
  | cancel i =>
    simp [resolve, mk_mk_cons_true, mk_mk_cons_false, mk_mk_nil]
  | far i j x y hij =>
    have hc : Commute (σ i) (σ j) := σ_comm hij
    simp only [resolve, List.map_cons, List.map_nil]
    cases Sum.elim id ε x <;> cases Sum.elim id ε y <;>
      simp only [mk_mk_cons_true, mk_mk_cons_false, mk_mk_nil, mul_one]
    · exact hc.inv_left.inv_right.eq
    · exact hc.inv_left.eq
    · exact hc.inv_right.eq
    · exact hc.eq
  | braid i j x hij =>
    have hb := σ_braid hij
    simp only [resolve, List.map_cons, List.map_nil, Sum.elim_inl, id]
    cases Sum.elim id ε x <;>
      simp only [mk_mk_cons_true, mk_mk_cons_false, mk_mk_nil, mul_one]
    · rw [← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      calc (σ i)⁻¹ * σ j * σ i * σ j = (σ i)⁻¹ * (σ j * σ i * σ j) := by
            simp only [mul_assoc]
        _ = σ j * σ i := by rw [← hb]; simp [mul_assoc]
    · rw [← mul_assoc, ← mul_assoc, hb]
  | same i b j =>
    simp only [resolve, List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id]
    cases ε j <;> cases b <;>
      simp [mk_mk_cons_true, mk_mk_cons_false, mk_mk_nil]

/-- The braid words of a marked word on one more strand represent the images of its braids under
the homomorphism that adds a last strand. -/
theorem mk_mk_resolve_lift (u : MarkedWord n k) (ε : Fin k → Bool) :
    mk (n + 1) (FreeGroup.mk (u.lift.resolve ε)) =
      inclSucc n (mk n (FreeGroup.mk (u.resolve ε))) := by
  induction u with
  | nil =>
    rw [show (lift ([] : MarkedWord n k)).resolve ε = [] from rfl,
      show resolve ([] : MarkedWord n k) ε = [] from rfl, mk_mk_nil, mk_mk_nil, map_one]
  | cons l u ih =>
    have h1 : (lift (l :: u)).resolve ε =
        (⟨l.1.val, by have := l.1.isLt; omega⟩, Sum.elim id ε l.2) :: (lift u).resolve ε :=
      rfl
    have h2 : resolve (l :: u) ε = (l.1, Sum.elim id ε l.2) :: resolve u ε := rfl
    have h3 : inclSucc n (σ l.1) = σ (n := n + 1) ⟨l.1.val, by have := l.1.isLt; omega⟩ :=
      lift_σ _ _ _ l.1
    rw [h1, h2]
    cases Sum.elim id ε l.2
    · rw [mk_mk_cons_false, mk_mk_cons_false, map_mul, map_inv, ih, h3]
    · rw [mk_mk_cons_true, mk_mk_cons_true, map_mul, ih, h3]

/-- Two marked words, on any numbers of strands, have the same alternating sum when their braid
words with the same signs of the marked letters give the same value. -/
theorem altSum_eq_of_resolve_eq {A : Type*} [AddCommGroup A] {m : ℕ}
    {F : List (Fin (n - 1) × Bool) → A} {G : List (Fin (m - 1) × Bool) → A}
    {u : MarkedWord n k} {v : MarkedWord m k}
    (h : ∀ ε, F (u.resolve ε) = G (v.resolve ε)) : u.altSum F = v.altSum G :=
  Finset.sum_congr rfl fun ε _ => by rw [h ε]

/-- Renumbering the marks does not change the alternating sum. -/
theorem altSum_rename {A : Type*} [AddCommGroup A] (F : List (Fin (n - 1) × Bool) → A)
    (σ : Equiv.Perm (Fin k)) (u : MarkedWord n k) : (u.rename σ).altSum F = u.altSum F := by
  unfold altSum
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ fun ε => ?_
  have hε : Equiv.arrowCongr σ.symm (Equiv.refl Bool) ε = ε ∘ σ := by
    funext j
    simp [Equiv.arrowCongr]
  rw [hε, resolve_rename]
  congr 2
  exact (Finset.card_equiv σ fun j => by simp).symm

/-- The alternating sum of a Markov function whose alternating sums over the marked words with
more than `d` marks vanish is unchanged by the moves between marked words with `d` marks whose
closure is a singular knot. -/
theorem altSum_eq_of_step {A : Type*} [AddCommGroup A] (d : ℕ) (f : (Σ n, BraidGroup n) → A)
    (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    (hvan : ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → d < k →
        w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0)
    {x y : Σ n, MarkedWord n d} (hx : IsKnotWord x) (h : Step d x y) :
    x.2.altSum (fun u => f ⟨x.1, BraidGroup.mk x.1 (FreeGroup.mk u)⟩) =
      y.2.altSum (fun u => f ⟨y.1, BraidGroup.mk y.1 (FreeGroup.mk u)⟩) := by
  cases h with
  | @loc n a b hab =>
    obtain ⟨u, v, s, t, hst, rfl, rfl⟩ := hab
    by_cases hflip : ∃ i b, s = [(i, Sum.inl b)]
    · obtain ⟨i, b, rfl⟩ := hflip
      cases hst with
      | flip i b => exact altSum_eq_of_flip d f hvan u v i b hx
    · refine altSum_eq_of_resolve_eq fun ε => ?_
      simp only [resolve_append, mk_mk_append,
        hst.mk_mk_resolve_eq (fun i b h => hflip ⟨i, b, h⟩) ε]
  | @rot n a u =>
    refine altSum_eq_of_resolve_eq fun ε => hf _ _ (Relation.EqvGen.rel _ _ (Or.inl ?_))
    refine ⟨mk n (FreeGroup.mk (resolve [a] ε)), ?_⟩
    have h1 : resolve (a :: u) ε = resolve [a] ε ++ resolve u ε := rfl
    have h2 : resolve (u ++ [a]) ε = resolve u ε ++ resolve [a] ε := resolve_append u [a] ε
    simp only [h1, h2, mk_mk_append, inv_mul_cancel_left]
  | @stab n hn u b =>
    refine altSum_eq_of_resolve_eq fun ε => hf _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ?_)))
    refine ⟨⟨n - 1, by change n - 1 < n; omega⟩, by change n - 1 + 1 = n; omega, ?_⟩
    have h1 : resolve (u.lift ++ [((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), Sum.inl b)]) ε =
        resolve u.lift ε ++ [((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), b)] :=
      resolve_append _ _ ε
    simp only [h1, mk_mk_append, mk_mk_resolve_lift]
    cases b
    · exact Or.inr (by rw [mk_mk_singleton_false])
    · exact Or.inl rfl
  | @rename n σ u => exact (altSum_rename _ σ u).symm

end MarkedWord

end Braid
