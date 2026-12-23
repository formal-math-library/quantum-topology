import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial

/-!
# Tensor products of semifree algebras are semifree

If `R` and `S` are free graded commutative on two families of generators, then `R ⊗ S` is free on
their disjoint union, the generators of `R` coming first.

* `DerivedGeometry.IsSemifree.tensor`: the tensor product of semifree algebras is semifree.
-/

universe u

open CategoryTheory CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k} {ι κ : Type u} {m : ι → ℕ}
  {n : κ → ℕ}

/-- An admissible exponent of the joint generators is a pair of admissible exponents. -/
noncomputable def tensorExponentEquiv (m : ι → ℕ) (n : κ → ℕ) :
    ({e : ι →₀ ℕ // ∀ i, Odd (m i) → e i ≤ 1} × {e : κ →₀ ℕ // ∀ i, Odd (n i) → e i ≤ 1}) ≃
      {e : Lex (ι ⊕ κ) →₀ ℕ // ∀ i, Odd (Sum.elim m n (ofLex i)) → e i ≤ 1} where
  toFun p := ⟨(Finsupp.sumFinsuppEquivProdFinsupp.symm (p.1.1, p.2.1)).equivMapDomain toLex,
    fun i => by
      change ι ⊕ κ at i
      rcases i with j | j
      · exact p.1.2 j
      · exact p.2.2 j⟩
  invFun e :=
    (⟨(Finsupp.sumFinsuppEquivProdFinsupp (e.1.equivMapDomain ofLex)).1,
        fun j => e.2 (toLex (Sum.inl j))⟩,
      ⟨(Finsupp.sumFinsuppEquivProdFinsupp (e.1.equivMapDomain ofLex)).2,
        fun j => e.2 (toLex (Sum.inr j))⟩)
  left_inv p := Prod.ext (Subtype.ext (Finsupp.ext fun _ => rfl))
    (Subtype.ext (Finsupp.ext fun _ => rfl))
  right_inv e := Subtype.ext (Finsupp.ext fun i => by
    change ι ⊕ κ at i
    rcases i with j | j <;> rfl)

/-- The generators of both factors, in the tensor product. -/
noncomputable def tensorGen (x : ι → R.obj.carrier) (y : κ → S.obj.carrier)
    (i : Lex (ι ⊕ κ)) : (tensor R S).obj.carrier :=
  Sum.elim (fun j => (tensorLeft R S).hom.toAlgHom (x j))
    (fun j => (tensorRight R S).hom.toAlgHom (y j)) (ofLex i)

theorem tensorLeft_mul_tensorRight (a : R.obj.carrier) (b : S.obj.carrier) :
    (tensorLeft R S).hom.toAlgHom a * (tensorRight R S).hom.toAlgHom b = tm a b := by
  show tm a (1 : S.obj.carrier) * tm (1 : R.obj.carrier) b = tm a b
  rw [tm_mul a b (SetLike.one_mem_graded S.obj.deg) (SetLike.one_mem_graded R.obj.deg)]
  simp

variable [LinearOrder ι] [LinearOrder κ] (x : ι → R.obj.carrier) (y : κ → S.obj.carrier)

/-- A joint ordered monomial is the tensor of the two ordered monomials. -/
theorem orderedMonomial_tensorGen
    (p : {e : ι →₀ ℕ // ∀ i, Odd (m i) → e i ≤ 1} × {e : κ →₀ ℕ // ∀ i, Odd (n i) → e i ≤ 1}) :
    orderedMonomial (tensorGen x y) (tensorExponentEquiv m n p).1 =
      tm (orderedMonomial x p.1.1) (orderedMonomial y p.2.1) := by
  classical
  let l₀ : List (Lex (ι ⊕ κ)) := (p.1.1.support.sort (· ≤ ·)).map fun j => toLex (Sum.inl j)
  let l₁ : List (Lex (ι ⊕ κ)) := (p.2.1.support.sort (· ≤ ·)).map fun j => toLex (Sum.inr j)
  have hl : (l₀ ++ l₁).Pairwise (· < ·) := by
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _))).imp
        fun h => Sum.Lex.inl_lt_inl_iff.2 (lt_of_le_of_ne h.1 h.2))
    · exact List.pairwise_map.2 ((((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _))).imp
        fun h => Sum.Lex.inr_lt_inr_iff.2 (lt_of_le_of_ne h.1 h.2))
    · intro a ha b hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact Sum.Lex.inl_lt_inr _ _
  have hs : ∀ j ∈ (tensorExponentEquiv m n p).1.support, j ∈ l₀ ++ l₁ := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    change ι ⊕ κ at j
    rcases j with i | i
    · exact List.mem_append_left _
        (List.mem_map.2 ⟨i, (Finset.mem_sort _).2 (Finsupp.mem_support_iff.2 hj), rfl⟩)
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨i, (Finset.mem_sort _).2 (Finsupp.mem_support_iff.2 hj), rfl⟩)
  rw [← listMonomial_eq_orderedMonomial (tensorGen x y) hl _ hs, ← tensorLeft_mul_tensorRight,
    orderedMonomial, orderedMonomial, map_list_prod, map_list_prod, listMonomial,
    List.map_append, List.prod_append, List.map_map, List.map_map, List.map_map, List.map_map]
  refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i _ => ?_))
    (congrArg List.prod (List.map_congr_left fun i _ => ?_))
  · exact (map_pow (tensorLeft R S).hom.toAlgHom (x i) (p.1.1 i)).symm
  · exact (map_pow (tensorRight R S).hom.toAlgHom (y i) (p.2.1 i)).symm

/-- The tensor product of semifree algebras is semifree. -/
theorem IsSemifree.tensor (hR : IsSemifree R) (hS : IsSemifree S) :
    IsSemifree (CommDGAlgCat.tensor R S) := by
  obtain ⟨ι, o, x, m, hx, hxx, bR, hbR⟩ := hR
  obtain ⟨κ, o', y, n, hy, hyy, bS, hbS⟩ := hS
  let B : Module.Basis _ k (TensorCarrier R S) :=
    ((bR.tensorProduct bS).map (GradedTensorProduct.of k R.obj.deg S.obj.deg)).reindex
      (tensorExponentEquiv m n)
  have key : ∀ p, B (tensorExponentEquiv m n p) = tm (bR p.1) (bS p.2) := fun p => by
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.tensorProduct_apply']
  refine ⟨Lex (ι ⊕ κ), inferInstance, tensorGen x y, fun i => Sum.elim m n (ofLex i),
    fun i => ?_, fun i hi => ?_, B, fun e => ?_⟩
  · change ι ⊕ κ at i
    rcases i with j | j
    · exact (tensorLeft R S).hom.map_mem (hx j)
    · exact (tensorRight R S).hom.map_mem (hy j)
  · change ι ⊕ κ at i
    rcases i with j | j
    · exact (map_mul (tensorLeft R S).hom.toAlgHom _ _).symm.trans
        ((congrArg _ (hxx j hi)).trans (map_zero _))
    · exact (map_mul (tensorRight R S).hom.toAlgHom _ _).symm.trans
        ((congrArg _ (hyy j hi)).trans (map_zero _))
  · obtain ⟨p, rfl⟩ := (tensorExponentEquiv m n).surjective e
    rw [orderedMonomial_tensorGen x y p, ← hbR, ← hbS]
    exact key p

end DerivedGeometry
