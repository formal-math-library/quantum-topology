import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The tensor product of semifree algebras is semifree

The generators of `R ⊗ S` are those of `R`, written first, and those of `S`: the ordered
monomial of a pair of exponents is the tensor of the two monomials.

## Main results

* `DerivedGeometry.isSemifree_tensor`.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An ordered monomial on a sum of two orders is the product of those on the summands. -/
theorem orderedMonomial_sumElim {A : CommDGAlgCat.{u} k} {ι κ : Type u} [LinearOrder ι]
    [LinearOrder κ] (f : ι → A.obj.carrier) (g : κ → A.obj.carrier) (e : ι ⊕ₗ κ →₀ ℕ)
    (a : ι →₀ ℕ) (b : κ →₀ ℕ) (ha : ∀ i, a i = e (toLex (Sum.inl i)))
    (hb : ∀ i, b i = e (toLex (Sum.inr i))) :
    orderedMonomial (fun i => Sum.elim f g (ofLex i)) e =
      orderedMonomial f a * orderedMonomial g b := by
  let l : List (ι ⊕ₗ κ) := (a.support.sort (· ≤ ·)).map (fun i => toLex (Sum.inl i)) ++
    (b.support.sort (· ≤ ·)).map (fun i => toLex (Sum.inr i))
  have hl : l.Pairwise (· < ·) := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_map.2 ?_, ?_⟩
    · exact (Finset.sortedLT_sort _).pairwise.imp fun h => Sum.Lex.inl_lt_inl_iff.2 h
    · exact (Finset.sortedLT_sort _).pairwise.imp fun h => Sum.Lex.inr_lt_inr_iff.2 h
    · intro x hx y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact Sum.Lex.inl_lt_inr _ _
  rw [← listMonomial_eq_orderedMonomial _ hl e fun j hj => by
    obtain ⟨i | i, rfl⟩ := toLex.surjective j
    · refine List.mem_append.2 (Or.inl (List.mem_map.2 ⟨i, ?_, rfl⟩))
      rw [Finset.mem_sort, Finsupp.mem_support_iff, ha]
      exact Finsupp.mem_support_iff.1 hj
    · refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨i, ?_, rfl⟩))
      rw [Finset.mem_sort, Finsupp.mem_support_iff, hb]
      exact Finsupp.mem_support_iff.1 hj]
  simp only [listMonomial, l, List.map_append, List.prod_append, List.map_map, orderedMonomial]
  congr 2
  · exact List.map_congr_left fun i _ => by simp [Function.comp_apply, ha]
  · exact List.map_congr_left fun i _ => by simp [Function.comp_apply, hb]

/-- An ordered monomial is carried to the monomial of the images. -/
theorem map_orderedMonomial {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {ι : Type u} [LinearOrder ι] (φ : A →ₐ[k] B) (x : ι → A) (e : ι →₀ ℕ) :
    φ (orderedMonomial x e) = orderedMonomial (fun i => φ (x i)) e := by
  rw [orderedMonomial, orderedMonomial, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => map_pow φ _ _

/-- **The tensor product of semifree algebras is semifree.** -/
theorem isSemifree_tensor {R S : CommDGAlgCat.{u} k} (hR : IsSemifree R) (hS : IsSemifree S) :
    IsSemifree (CommDGAlgCat.tensor R S) := by
  obtain ⟨ι, _, x, m, hx, hxx, bR, hbR⟩ := hR
  obtain ⟨κ, _, y, n, hy, hyy, bS, hbS⟩ := hS
  let L := (CommDGAlgCat.tensorLeft R S).hom.toAlgHom
  let Rt := (CommDGAlgCat.tensorRight R S).hom.toAlgHom
  let z : ι ⊕ₗ κ → (CommDGAlgCat.tensor R S).obj.carrier := fun i =>
    Sum.elim (fun a => L (x a)) (fun b => Rt (y b)) (ofLex i)
  let deg : ι ⊕ₗ κ → ℕ := fun i => Sum.elim m n (ofLex i)
  let E₀ : (ι ⊕ₗ κ →₀ ℕ) ≃ (ι →₀ ℕ) × (κ →₀ ℕ) :=
    (Finsupp.domCongr (M := ℕ) ofLex).toEquiv.trans Finsupp.sumFinsuppEquivProdFinsupp
  have hE₁ : ∀ (e : ι ⊕ₗ κ →₀ ℕ) (i : ι), (E₀ e).1 i = e (toLex (Sum.inl i)) := fun e i => by simp [E₀]
  have hE₂ : ∀ (e : ι ⊕ₗ κ →₀ ℕ) (i : κ), (E₀ e).2 i = e (toLex (Sum.inr i)) := fun e i => by simp [E₀]
  let E : {e : ι ⊕ₗ κ →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} ≃
      {e : ι →₀ ℕ // ∀ i, Odd (m i) → e i ≤ 1} × {e : κ →₀ ℕ // ∀ i, Odd (n i) → e i ≤ 1} :=
    { toFun e := (⟨(E₀ e.1).1, fun i hi => (hE₁ e.1 i).trans_le (e.2 _ hi)⟩,
        ⟨(E₀ e.1).2, fun i hi => (hE₂ e.1 i).trans_le (e.2 _ hi)⟩)
      invFun p := ⟨E₀.symm (p.1.1, p.2.1), fun i hi => by
        obtain ⟨j | j, rfl⟩ := toLex.surjective i
        · rw [← hE₁, Equiv.apply_symm_apply]
          exact p.1.2 j hi
        · rw [← hE₂, Equiv.apply_symm_apply]
          exact p.2.2 j hi⟩
      left_inv e := Subtype.ext (E₀.symm_apply_apply e.1)
      right_inv p := Prod.ext (Subtype.ext (congrArg Prod.fst (E₀.apply_symm_apply _)))
        (Subtype.ext (congrArg Prod.snd (E₀.apply_symm_apply _))) }
  refine ⟨ι ⊕ₗ κ, inferInstance, z, deg, fun i => ?_, fun i hi => ?_,
    (((bR.tensorProduct bS).map (GradedTensorProduct.of k R.obj.deg S.obj.deg)).reindex E.symm),
    fun e => ?_⟩
  · obtain ⟨a | b, rfl⟩ := toLex.surjective i
    · exact (CommDGAlgCat.tensorLeft R S).hom.map_mem (hx a)
    · exact (CommDGAlgCat.tensorRight R S).hom.map_mem (hy b)
  · obtain ⟨a | b, rfl⟩ := toLex.surjective i
    · exact (map_mul L _ _).symm.trans ((congrArg L (hxx a hi)).trans (map_zero L))
    · exact (map_mul Rt _ _).symm.trans ((congrArg Rt (hyy b hi)).trans (map_zero Rt))
  · have hb := (Module.Basis.reindex_apply ((bR.tensorProduct bS).map
      (GradedTensorProduct.of k R.obj.deg S.obj.deg)) E.symm e).trans (Module.Basis.map_apply _ _ _)
    refine hb.trans ?_
    rw [show orderedMonomial z e.1 = L (orderedMonomial x (E e).1.1) *
        Rt (orderedMonomial y (E e).2.1) from ?_]
    · rw [Module.Basis.tensorProduct_apply', hbR, hbS]
      refine Eq.symm ((CommDGAlgCat.tm_mul _ _ (SetLike.one_mem_graded _)
        (SetLike.one_mem_graded _)).trans ?_)
      simp [CommDGAlgCat.tm, GradedTensorProduct.tmul]
    · rw [map_orderedMonomial, map_orderedMonomial]
      exact orderedMonomial_sumElim (A := CommDGAlgCat.tensor R S) _ _ _ _ _
        (hE₁ e.1) (hE₂ e.1)

end DerivedGeometry
