import Canon.HigherCat.DwyerKan.Witnesses.Discrete
import Canon.Lemmas.HigherCat.BicyclicMonoid
import Canon.Lemmas.HigherCat.BimoduleChains

/-!
# The completion of the bimodules in the bicyclic monoid

In the bicyclic monoid with its order the algebras are the pairs `(i, i)`, and `(i, 0)` and
`(0, i)` are inverse bimodules between `(i, i)` and `1`.  Conjugation by them carries a chain of
bimodules to a chain of elements.  On the underlying 2-fold Segal space of the chains of chains
of bimodules this is a completion with target the double nerve of the monoid: the completion
has one object, and so identifies algebras that are not equal.

## Main definitions and results

* `HigherCat.Bicyclic.toDelooping`, `HigherCat.Bicyclic.isCompletion_toDelooping`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Conjugation to the delooping -/

namespace Bicyclic

/-- The bimodule from `1` to an algebra. -/
def fromOne (a : Bicyclic.{u}) : Bicyclic.{u} := ⟨0, a.left⟩

/-- The bimodule from an algebra to `1`. -/
def toOne (a : Bicyclic.{u}) : Bicyclic.{u} := ⟨a.left, 0⟩

variable {k : ℕ}

/-- The algebra at a vertex of a chain of bimodules is a pair with equal entries. -/
theorem diag_eq (P : BimoduleChain Bicyclic.{u} k) (i : Fin (k + 1)) :
    P.1 i i = ⟨(P.1 i i).left, (P.1 i i).left⟩ :=
  eq_mk_of_one_le_of_mul_self (P.2.2.1 i) (P.2.2.2 i i i le_rfl le_rfl)

/-- The algebra at a vertex as the product of the bimodules to and from `1`. -/
theorem toOne_mul_fromOne (P : BimoduleChain Bicyclic.{u} k) (i : Fin (k + 1)) :
    toOne (P.1 i i) * fromOne (P.1 i i) = P.1 i i :=
  (mk_zero_mul_zero_mk _).trans (diag_eq P i).symm

/-- A chain of bimodules, conjugated to a chain of elements. -/
def straighten (P : BimoduleChain Bicyclic.{u} k) : MonoidChain Bicyclic.{u} k :=
  ⟨fun i j => if i ≤ j then fromOne (P.1 i i) * P.1 i j * toOne (P.1 j j) else 1,
    fun i j h => by
      rcases h.lt_or_eq with h | h
      · exact if_neg h.not_ge
      · subst h
        beta_reduce
        rw [if_pos le_rfl]
        conv_lhs => enter [1, 2]; rw [← toOne_mul_fromOne P j]
        rw [← mul_assoc (fromOne _), mul_assoc (fromOne (P.1 j j) * _) (fromOne _)]
        show (⟨0, _⟩ : Bicyclic.{u}) * ⟨_, 0⟩ * (⟨0, _⟩ * ⟨_, 0⟩) = 1
        rw [zero_mk_mul_mk_zero, one_mul],
    fun i j l h h' => by
      beta_reduce
      simp only [if_pos h, if_pos h', if_pos (h.trans h')]
      have e : toOne (P.1 j j) * (fromOne (P.1 j j) * (P.1 j l * toOne (P.1 l l))) =
          P.1 j l * toOne (P.1 l l) := by
        rw [← mul_assoc, toOne_mul_fromOne, ← mul_assoc, P.2.2.2 j j l le_rfl h']
      rw [mul_assoc, mul_assoc (fromOne (P.1 j j)), e, mul_assoc (fromOne _),
        ← mul_assoc (P.1 i j), P.2.2.2 i j l h h', mul_assoc]⟩

/-- The entries of a conjugated chain. -/
theorem straighten_apply (P : BimoduleChain Bicyclic.{u} k) {i j : Fin (k + 1)} (h : i ≤ j) :
    (straighten P).1 i j = fromOne (P.1 i i) * P.1 i j * toOne (P.1 j j) :=
  if_pos h

/-- Conjugation commutes with restriction. -/
theorem straighten_reindex {k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1))
    (P : BimoduleChain Bicyclic.{u} k) :
    straighten (BimoduleChain.reindex θ P) = MonoidChain.reindex θ (straighten P) := by
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  rw [MonoidChain.reindex_apply]
  rcases le_or_gt i j with h | h
  · rw [straighten_apply _ h, straighten_apply _ (θ.monotone h),
      BimoduleChain.reindex_apply _ _ h, BimoduleChain.reindex_apply _ _ le_rfl,
      BimoduleChain.reindex_apply _ _ le_rfl]
  · rw [(straighten _).2.1 i j h.le, (straighten P).2.1 _ _ (θ.monotone h.le)]

/-- With degenerate corners the algebras of the vertices do not change along the chain of
chains. -/
theorem diag_eq_of_hasDegenerateCorners {K : Fin 2 → SimplexCategory}
    {c : (bimoduleChainSet Bicyclic.{u}).obj (op K)}
    (hc : HasDegenerateCorners (bimoduleChainSet Bicyclic.{u}) c)
    (t t' : Fin ((K 1).len + 1)) (i : Fin ((K 0).len + 1)) :
    ((show Fin ((K 1).len + 1) →o BimoduleChain Bicyclic.{u} (K 0).len from c) t).1 i i =
      ((show Fin ((K 1).len + 1) →o BimoduleChain Bicyclic.{u} (K 0).len from c) t').1 i i := by
  obtain ⟨w, hw⟩ := hc i
  have key := fun s : Fin ((K 1).len + 1) =>
    congrArg (fun d : Fin ((K 1).len + 1) →o BimoduleChain Bicyclic.{u} 0 => (d s).1 0 0) hw
  exact (key t).symm.trans (key t')

/-- Conjugation, on the chains of chains with degenerate corners. -/
def straightenSet :
    cornerSubfunctor (bimoduleChainSet Bicyclic.{u}) ⟶ monoidNerveSet Bicyclic.{u} where
  app K := ↾fun c => ⟨fun t => straighten
      ((show Fin ((K.unop 1).len + 1) →o BimoduleChain Bicyclic.{u} (K.unop 0).len from c.1) t),
    fun t t' htt' i j => by
      rcases le_or_gt i j with h | h
      · rw [straighten_apply _ h, straighten_apply _ h, diag_eq_of_hasDegenerateCorners c.2 t t' i,
          diag_eq_of_hasDegenerateCorners c.2 t t' j]
        exact mul_le_mul' (mul_le_mul' le_rfl ((show Fin ((K.unop 1).len + 1) →o
          BimoduleChain Bicyclic.{u} (K.unop 0).len from c.1).monotone htt' i j)) le_rfl
      · rw [(straighten _).2.1 i j h.le, (straighten _).2.1 i j h.le]⟩
  naturality K K' f := by
    ext c
    exact OrderHom.ext _ _ (funext fun t => straighten_reindex _ _)

/-- The map from the underlying 2-fold Segal space of the chains of chains of bimodules to the
delooping of the monoid. -/
noncomputable def toDelooping :
    (underlyingSegal 2).obj (bimoduleChainSet Bicyclic.{u} ⋙ discrete) ⟶
      monoidNerveSet Bicyclic.{u} ⋙ discrete :=
  toCorners (bimoduleChainSet Bicyclic.{u}) ≫ Functor.whiskerRight straightenSet discrete

/-- The chain of length one with given algebras at its ends and a bimodule between them. -/
def arrowChain (a b m : Bicyclic.{u}) (ha : 1 ≤ a) (haa : a * a = a) (hb : 1 ≤ b)
    (hbb : b * b = b) (ham : a * m = m) (hmb : m * b = m) : BimoduleChain Bicyclic.{u} 1 :=
  ⟨![![a, m], ![1, b]], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
    fun i => by fin_cases i <;> simpa,
    fun i j l h h' => by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all⟩

/-- Conjugation is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_straightenSet :
    IsDwyerKanEquivalence (n := 2) (Functor.whiskerRight straightenSet.{u} discrete) := by
  refine isDwyerKanEquivalence_whiskerRight_discrete _ (fun y => ?_) fun x x' K e' he' => ?_
  · refine ⟨⟨OrderHom.const _ (BimoduleChain.const 1 le_rfl (one_mul 1) _), fun a =>
        ⟨OrderHom.const _ (BimoduleChain.const 1 le_rfl (one_mul 1) _),
          OrderHom.ext _ _ (funext fun _ => BimoduleChain.ext_of_le fun _ _ h =>
            (BimoduleChain.reindex_apply _ _ h).trans <|
              (BimoduleChain.const_apply 1 le_rfl (one_mul 1) (OrderHom.monotone _ h)).trans <|
                ((BimoduleChain.reindex_apply _ _ h).trans (BimoduleChain.const_apply 1 le_rfl
                  (one_mul 1) (OrderHom.monotone _ h))).symm)⟩⟩,
      (monoidNerveSet_subsingleton Bicyclic.{u} (zeroIndex 2) rfl).elim _ y⟩
  · let a : Bicyclic.{u} :=
      ((show Fin 1 →o BimoduleChain Bicyclic.{u} 0 from x.1) 0).1 0 0
    let b : Bicyclic.{u} :=
      ((show Fin 1 →o BimoduleChain Bicyclic.{u} 0 from x'.1) 0).1 0 0
    have ha : a = ⟨a.left, a.left⟩ := diag_eq _ _
    have hb : b = ⟨b.left, b.left⟩ := diag_eq _ _
    let m : Fin ((K 0).len + 1) → Bicyclic.{u} := fun t =>
      ((show Fin ((K 0).len + 1) →o MonoidChain Bicyclic.{u} 1 from e') t).1 0 1
    have h1 : ∀ t, a * (toOne a * m t * fromOne b) = toOne a * m t * fromOne b := fun t => by
      rw [ha, ← mul_assoc, ← mul_assoc]
      show (⟨_, _⟩ : Bicyclic.{u}) * ⟨_, 0⟩ * _ * _ = _
      rw [mk_mul_mk_zero]
      rfl
    have h2 : ∀ t, toOne a * m t * fromOne b * b = toOne a * m t * fromOne b := fun t => by
      rw [hb, mul_assoc]
      show _ * ((⟨0, _⟩ : Bicyclic.{u}) * ⟨_, _⟩) = _
      rw [zero_mk_mul_mk]
      rfl
    let P : Fin ((K 0).len + 1) →o BimoduleChain Bicyclic.{u} 1 :=
      ⟨fun t => arrowChain a b (toOne a * m t * fromOne b)
          (ha ▸ one_le_mk _) (by rw [ha]; exact mk_mul_self _)
          (hb ▸ one_le_mk _) (by rw [hb]; exact mk_mul_self _) (h1 t) (h2 t),
        fun t t' ht => BimoduleChain.le_of_forall fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact le_rfl
          · exact mul_le_mul' (mul_le_mul' le_rfl ((show Fin ((K 0).len + 1) →o
              MonoidChain Bicyclic.{u} 1 from e').monotone ht 0 1)) le_rfl
          · exact absurd hij (by decide)
          · exact le_rfl⟩
    have hcorner : ∀ v : Fin 2, (bimoduleChainSet Bicyclic.{u}).map (firstEnd K v).op P =
        (bimoduleChainSet Bicyclic.{u}).map (toZero ((consFunctor 1).obj (⦋0⦌, K))).op
          (![x.1, x'.1] v) := fun v => by
      refine OrderHom.ext _ _ (funext fun t => BimoduleChain.ext_of_le fun i j h => ?_)
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      fin_cases v <;> rfl
    have hdeg : HasDegenerateCorners (bimoduleChainSet Bicyclic.{u})
        (k := (consFunctor 1).obj (⦋1⦌, K)) P := fun v => ⟨![x.1, x'.1] v, (hcorner v).symm⟩
    refine ⟨⟨P, hdeg⟩, ⟨⟨Subtype.ext (hcorner 0), Subtype.ext (hcorner 1)⟩, ?_⟩, ?_⟩
    · refine OrderHom.ext _ _ (funext fun t => MonoidChain.ext_one ?_)
      show (straighten (P t)).1 0 1 = m t
      rw [straighten_apply _ (by decide)]
      show fromOne a * (toOne a * m t * fromOne b) * toOne b = m t
      have e : ∀ i : ℕ, (⟨0, i⟩ : Bicyclic.{u}) * ⟨i, 0⟩ = 1 := zero_mk_mul_mk_zero
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (fromOne b)]
      show (⟨0, _⟩ : Bicyclic.{u}) * ⟨_, 0⟩ * m t * (⟨0, _⟩ * ⟨_, 0⟩) = m t
      rw [e, e, one_mul, mul_one]
    · rintro ⟨Q, hQ⟩ ⟨⟨hQ₀, hQ₁⟩, hQe⟩
      refine Subtype.ext (OrderHom.ext _ _ (funext fun t => BimoduleChain.ext_of_le ?_))
      let Q' : Fin ((K 0).len + 1) →o BimoduleChain Bicyclic.{u} 1 := Q
      have q0 : (Q' t).1 0 0 = a := congrArg
        (fun d : Fin ((K 0).len + 1) →o BimoduleChain Bicyclic.{u} 0 => (d t).1 0 0)
        (congrArg Subtype.val hQ₀)
      have q1 : (Q' t).1 1 1 = b := congrArg
        (fun d : Fin ((K 0).len + 1) →o BimoduleChain Bicyclic.{u} 0 => (d t).1 0 0)
        (congrArg Subtype.val hQ₁)
      have qe : fromOne a * (Q' t).1 0 1 * toOne b = m t := by
        rw [← q0, ← q1]
        exact (straighten_apply (Q' t) (by decide)).symm.trans (congrArg
          (fun d : Fin ((K 0).len + 1) →o MonoidChain Bicyclic.{u} 1 => (d t).1 0 1) hQe)
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact q0
      · show (Q' t).1 0 1 = toOne a * m t * fromOne b
        rw [← qe, ← mul_assoc, ← mul_assoc, mul_assoc _ (toOne b), ← q0, ← q1, toOne_mul_fromOne,
          toOne_mul_fromOne, (Q' t).2.2.2 0 0 1 le_rfl (by decide),
          (Q' t).2.2.2 0 1 1 (by decide) le_rfl]
      · exact absurd (show (1 : Fin 2) ≤ 0 from hij) (by decide)
      · exact q1

/-- The map to the delooping of the bicyclic monoid exhibits it as a completion of the
underlying 2-fold Segal space of the chains of chains of bimodules. -/
theorem isCompletion_toDelooping : IsCompletion toDelooping.{u} := by
  have hS := isNUpleSegal_bimoduleChainSet_comp_discrete Bicyclic.{u}
  exact ⟨isNFoldSegal_underlyingSegal 2 _ (fun _ => discrete_kanComplex _) hS,
    isCompleteNFoldSegal_monoidNerveSet_comp_discrete _ (fun _ _ => le_antisymm)
      fun _ => eq_one_of_isUnit,
    isDwyerKanEquivalence_straightenSet.isIso_comp (toCorners _)⟩

end Bicyclic

end HigherCat
