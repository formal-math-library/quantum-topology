import Canon.HigherCat.InvertibleTheory
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# n-fold Segal spaces whose morphisms are identities

In a Segal space in which the degeneracy from objects to arrows is a weak equivalence, every
degeneracy from the objects is one: the level `a + 1` is a homotopy fibre product of levels that
are equivalent to the objects. So an n-fold Segal space in which the `j`-morphisms are, for each
`j`, equivalent to the `(j - 1)`-morphisms through the identities is essentially constant: the
Segal conditions reduce a multi-index to one with entries `0` and `1`, and globularity reduces
that to `(1, …, 1, 0, …, 0)`.

## Main results

* `HigherCat.IsSegalSpace.isWeakEquivalence_map_const`
* `CobordismLurie.isEssentiallyConstant_of_isWeakEquivalence_σ`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- In a Segal space in which the degeneracy `S₀ ⟶ S₁` is a weak equivalence, so is the
degeneracy `S₀ ⟶ S_a` for every `a`. -/
theorem IsSegalSpace.isWeakEquivalence_map_const {S : SimplicialObject SSet.{u}}
    (hS : IsSegalSpace S) (hσ : IsWeakEquivalence (S.σ (n := 0) 0)) (a : ℕ) :
    IsWeakEquivalence (S.map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op) := by
  have key : ∀ {b c : SimplexCategory} (f : b ⟶ c) (g : c ⟶ ⦋0⦌),
      S.map g.op ≫ S.map f.op = S.map (b.const ⦋0⦌ 0).op := fun f g => by
    rw [← S.map_comp, ← op_comp]
    exact congrArg (fun t => S.map (Quiver.Hom.op t))
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  induction a with
  | zero =>
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.const_eq_id, op_id,
      S.map_id]
    exact isWeakEquivalence_id _
  | succ a ih =>
    have := hS.1 0
    have := hS.1 a
    have := hS.1 1
    have h := hS.2 a 1
    have hone : ∀ g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌, S.map g.op = 𝟙 _ := fun g => by
      rw [SimplexCategory.isTerminalZero.hom_ext g (𝟙 _), op_id, S.map_id]
    have hb : S.σ (n := 0) 0 = S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op :=
      congrArg (fun t => S.map (Quiver.Hom.op t)) (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [hb] at hσ
    have hf : 𝟙 (S _⦋0⦌) ≫ 𝟙 (S _⦋0⦌) = S.map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op ≫
        S.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op := by
      rw [Category.id_comp, ← S.map_comp, ← op_comp, hone]
    have hg : 𝟙 (S _⦋0⦌) ≫ 𝟙 (S _⦋0⦌) = S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
        S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
      rw [Category.id_comp, ← S.map_comp, ← op_comp, hone]
    have w' : (𝟙 (S _⦋0⦌) ≫ S.map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op) ≫
          S.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op =
        (𝟙 (S _⦋0⦌) ≫ S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ≫
          S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
      rw [Category.assoc, Category.assoc, ← hf, ← hg]
    have h₁ := (isWeakEquivalence_hoPullback_lift_comp_iff ih hσ (isWeakEquivalence_id _) hf hg
      (a := 𝟙 _) (b := 𝟙 _) rfl w').2 (isWeakEquivalence_hoPullback_lift_id (𝟙 (S _⦋0⦌)))
    refine IsWeakEquivalence.of_comp_right h.isWeakEquivalence_lift ?_
    rw [hoPullback.comp_lift]
    convert h₁ using 1
    exact hoPullback.lift_congr _ ((key _ _).trans (Category.id_comp _).symm)
      ((key _ _).trans (Category.id_comp _).symm)

end HigherCat

namespace CobordismLurie

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- The line of `j + 1`-morphisms is the slice in the `j`-th direction with entries `1` in
front. -/
theorem cellLine_succ_eq_slice (X : NUpleSimplicialSpace.{u} n) (i : Fin n) :
    X.cellLine (i + 1) = X.slice i (zeroAfter i fun _ => ⦋1⦌) := by
  have e : Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor (i + 1) n =
      sliceFunctor i (zeroAfter i fun _ => ⦋1⦌) := by
    refine Functor.pi_ext _ _ fun j => ?_
    simp only [cellIndexFunctor, sliceFunctor, Functor.assoc, Functor.pi'_eval]
    simp only [zeroAfter, Fin.ext_iff, Fin.lt_def]
    split_ifs <;> first | rfl | omega
  change (Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor (i + 1) n).op ⋙ X = _
  rw [e]
  rfl

/-- An n-fold Segal space in which, in each dimension `j`, the identities are a weak equivalence
from the `(j - 1)`-morphisms to the `j`-morphisms is essentially constant. -/
theorem isEssentiallyConstant_of_isWeakEquivalence_σ (hX : IsNFoldSegal X)
    (hσ : ∀ j : ℕ, 1 ≤ j → j ≤ n → IsWeakEquivalence ((X.cellLine j).σ (n := 0) 0)) :
    IsEssentiallyConstant X := by
  have hcomp : ∀ {k k' : Fin n → SimplexCategory} (f : k ⟶ k'),
      IsWeakEquivalence (X.map (toZero k').op) → IsWeakEquivalence (X.map f.op) →
        IsWeakEquivalence (X.map (toZero k).op) := fun {k k'} f h h' => by
    have e : toZero k = f ≫ toZero k' :=
      funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [e, op_comp, X.map_comp]
    exact h.comp h'
  have hsymm : ∀ {k k' : Fin n → SimplexCategory} (f : k ⟶ k'),
      IsWeakEquivalence (X.map (toZero k').op) → IsWeakEquivalence (X.map (toZero k).op) →
        IsWeakEquivalence (X.map f.op) := fun {k k'} f h h' => by
    have e : toZero k = f ≫ toZero k' :=
      funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [e, op_comp, X.map_comp] at h'
    exact h.of_comp_left h'
  -- multi-indices with entries `0` and `1`, by the number of places that may hold a `1`
  have small : ∀ (j : ℕ) (k : Fin n → SimplexCategory), (∀ i, (k i).len ≤ 1) →
      (∀ i : Fin n, j ≤ i → (k i).len = 0) → IsWeakEquivalence (X.map (toZero k).op) := by
    intro j
    induction j with
    | zero =>
      intro k _ h0
      obtain rfl : k = zeroIndex n := funext fun i => SimplexCategory.ext (h0 i i.1.zero_le)
      rw [show toZero (zeroIndex n) = 𝟙 _ from
        funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _, op_id, X.map_id]
      exact isWeakEquivalence_id _
    | succ j ih =>
      intro k h1 h0
      by_cases hj : ∀ i : Fin n, (i : ℕ) = j → (k i).len = 0
      · exact ih k h1 fun i hi => hi.eq_or_lt.elim (fun e => hj i e.symm) fun hlt => h0 i hlt
      obtain ⟨i₀, hi₀⟩ := not_forall.1 hj
      obtain ⟨rfl, hk₀⟩ := Classical.not_imp.1 hi₀
      by_cases hbef : ∃ i : Fin n, i < i₀ ∧ (k i).len = 0
      · -- behind a `0` globularity removes the later entries
        obtain ⟨i, hi, hki⟩ := hbef
        have hk : (freezeFunctor i k).obj k = k := funext fun p => by
          show (if p < i then (Functor.const _).obj (k p)
            else if p = i then (Functor.const _).obj ⦋0⦌
            else Pi.eval (fun _ : Fin n => SimplexCategory) p).obj k = k p
          split_ifs with hp hp'
          · rfl
          · subst hp'
            exact (SimplexCategory.ext hki).symm
          · rfl
        have hz : ∀ p, ((freezeFunctor i k).obj (zeroIndex n) p).len =
            if p < i then (k p).len else 0 := fun p => by
          show ((if p < i then (Functor.const _).obj (k p)
            else if p = i then (Functor.const _).obj ⦋0⦌
            else Pi.eval (fun _ : Fin n => SimplexCategory) p).obj (zeroIndex n)).len = _
          split_ifs <;> rfl
        have := hcomp _ (ih ((freezeFunctor i k).obj (zeroIndex n))
          (fun p => by rw [hz]; split_ifs <;> first | exact h1 p | exact Nat.zero_le 1)
          (fun p hp => by
            rw [hz, if_neg]
            exact not_lt.2 (hi.le.trans hp))) (hX.2 i k k)
        rwa [hk] at this
      · -- the entries are `(1, …, 1, 0, …, 0)`
        have hk : (sliceFunctor i₀ (zeroAfter i₀ fun _ => ⦋1⦌)).obj ⦋1⦌ = k := funext fun p => by
          show (if p = i₀ then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj
            (zeroAfter i₀ (fun _ => ⦋1⦌) p)).obj ⦋1⦌ = k p
          split_ifs with hp
          · subst hp
            exact SimplexCategory.ext (le_antisymm (Nat.one_le_iff_ne_zero.2 hk₀) (h1 p))
          · show (if i₀ < p then ⦋0⦌ else ⦋1⦌) = k p
            split_ifs with hlt
            · exact SimplexCategory.ext (h0 p hlt).symm
            · refine SimplexCategory.ext (le_antisymm (Nat.one_le_iff_ne_zero.2 fun h => ?_) (h1 p))
              exact hbef ⟨p, lt_of_le_of_ne (not_lt.1 hlt) hp, h⟩
        have hz : ∀ p, ((sliceFunctor i₀ (zeroAfter i₀ fun _ => ⦋1⦌)).obj ⦋0⦌ p).len =
            if p < i₀ then 1 else 0 := fun p => by
          show ((if p = i₀ then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj
            (zeroAfter i₀ (fun _ => ⦋1⦌) p)).obj ⦋0⦌).len = _
          split_ifs with hp hlt hlt
          · exact absurd (hp ▸ hlt) (lt_irrefl _)
          · rfl
          · show (if i₀ < p then ⦋0⦌ else ⦋1⦌ : SimplexCategory).len = 1
            rw [if_neg hlt.asymm]
          · show (if i₀ < p then ⦋0⦌ else ⦋1⦌ : SimplexCategory).len = 0
            rw [if_pos (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hp))]
        have hw := hσ (i₀ + 1) (Nat.succ_pos _) i₀.2
        rw [cellLine_succ_eq_slice] at hw
        have := hcomp _ (ih ((sliceFunctor i₀ (zeroAfter i₀ fun _ => ⦋1⦌)).obj ⦋0⦌)
          (fun p => by rw [hz]; split_ifs <;> omega)
          (fun p hp => by rw [hz, if_neg]; exact not_lt.2 hp)) hw
        rwa [← hk]
  -- the entries from `m` on are `0` or `1`
  have big : ∀ (m : ℕ) (k : Fin n → SimplexCategory),
      (∀ i : Fin n, m ≤ i → (k i).len ≤ 1) → IsWeakEquivalence (X.map (toZero k).op) := by
    intro m
    induction m with
    | zero =>
      intro k h
      exact small n k (fun i => h i i.1.zero_le) fun i hi => absurd i.2 (not_lt.2 hi)
    | succ m ih =>
      intro k h
      by_cases hm : m < n
      · let i : Fin n := ⟨m, hm⟩
        have hk : (sliceFunctor i k).obj ⦋(k i).len⦌ = k := funext fun p => by
          show (if p = i then 𝟭 SimplexCategory
            else (Functor.const SimplexCategory).obj (k p)).obj _ = k p
          split_ifs with hp
          · subst hp
            rfl
          · rfl
        have hi : ∀ b : ℕ, b ≤ 1 → IsWeakEquivalence
            (X.map (toZero ((sliceFunctor i k).obj ⦋b⦌)).op) := fun b hb => ih _ fun p hp => by
          show ((if p = i then 𝟭 SimplexCategory
            else (Functor.const SimplexCategory).obj (k p)).obj ⦋b⦌).len ≤ 1
          split_ifs with hpi
          · exact hb
          · exact h p (lt_of_le_of_ne hp fun e => hpi (Fin.ext e.symm))
        have hσ' : IsWeakEquivalence ((X.slice i k).σ (n := 0) 0) :=
          hsymm _ (hi 0 zero_le_one) (hi 1 le_rfl)
        have := hcomp _ (hi 0 zero_le_one)
          ((hX.1 i k).isWeakEquivalence_map_const hσ' (k i).len)
        rwa [hk] at this
      · exact ih k fun p hp => absurd p.2 (by omega)
  exact fun k => big n k fun i hi => absurd i.2 (not_lt.2 hi)

end CobordismLurie
