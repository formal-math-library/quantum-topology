import Canon.Other.Proofs.Category.ScalarEnd
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Linear functors out of a split semisimple category

In a semisimple linear category with finitely many simple objects over an algebraically closed
field each identity is a finite sum of composites through a fixed family of simple objects, with
scalar endomorphisms and no morphisms between different members. Transformations of linear
functors out of such a category are given by arbitrary morphisms at the members of the family.
-/

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits

namespace BraidedDualizability.Invertible

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- A finite family of objects with scalar endomorphisms, without morphisms between different
members, through which every identity decomposes as a finite sum. -/
structure IsSplitFamily {n : ℕ} (S : Fin n → A) : Prop where
  /-- Endomorphisms of the members are scalars. -/
  hasScalarEnd : ∀ i, Canon.HasScalarEnd_o k (S i)
  /-- There are no morphisms between different members. -/
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0
  /-- Every identity decomposes through the family. -/
  decomp : ∀ x : A, ∃ (N : ℕ) (σ : Fin N → Fin n) (p : ∀ j, x ⟶ S (σ j))
    (q : ∀ j, S (σ j) ⟶ x), ∑ j, p j ≫ q j = 𝟙 x

omit [Linear k A] in
/-- In a semisimple category with finitely many simple objects up to isomorphism a finite list of
pairwise non-isomorphic simple objects meets every isomorphism class. -/
theorem exists_simple_list
    (h : ∃ (n : ℕ) (S : Fin n → A),
      (∀ i, Simple (S i)) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    ∃ (n : ℕ) (S : Fin n → A), (∀ i, Simple (S i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  classical
  obtain ⟨m, S, hS, hex⟩ := h
  let r : Setoid (Fin m) := (isIsomorphicSetoid A).comap S
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient r)
  refine ⟨n, fun i => S (e.symm i).out, fun i => hS _, fun i j ⟨a⟩ => ?_, fun X hX => ?_⟩
  · exact e.symm.injective
      (by rw [← Quotient.out_eq (e.symm i), ← Quotient.out_eq (e.symm j)]
          exact Quotient.sound ⟨a⟩)
  · obtain ⟨l, ⟨a⟩⟩ := hex X hX
    refine ⟨e (Quotient.mk r l), ⟨a ≪≫ ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    exact (Quotient.mk_out (s := r) l : Nonempty (S _ ≅ S l)).some.symm

/-- A finite semisimple linear category over an algebraically closed field has such a family. -/
theorem exists_isSplitFamily [IsAlgClosed k] [TensorCat.IsFiniteAbelian k A]
    [TensorCat.IsSemisimple A] : ∃ (n : ℕ) (S : Fin n → A), IsSplitFamily k S := by
  obtain ⟨n, S, hS, hne, hex⟩ :=
    exists_simple_list (TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := A))
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := A)
  subst ha
  refine ⟨n, S, fun i => ?_, fun i j hij f => ?_, fun x => ?_⟩
  · have := hS i
    have := TensorCat.IsLocallyFinite.finite_hom (k := k) (S i) (S i)
    exact Canon.HasScalarEnd_o.of_finrank k (finrank_endomorphism_simple_eq_one k _)
  · by_contra hf
    have := hS i
    have := hS j
    have := isIso_of_hom_simple hf
    exact hij (hne i j ⟨asIso f⟩)
  · obtain ⟨N, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject x
    choose σ hσ using fun j => hex (T j) (hT j)
    refine ⟨N, σ, fun j => e.hom ≫ b.π j ≫ (hσ j).some.hom,
      fun j => (hσ j).some.inv ≫ b.ι j ≫ e.inv, ?_⟩
    calc ∑ j, (e.hom ≫ b.π j ≫ (hσ j).some.hom) ≫ (hσ j).some.inv ≫ b.ι j ≫ e.inv
        = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 x := by
          rw [IsBilimit.total hb]
          simp

namespace IsSplitFamily

variable {k} {n : ℕ} {S : Fin n → A} (hS : IsSplitFamily k S)
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear k L]
  {F G : A ⥤ L}

include hS

/-- Morphisms given at the members commute with the images of the morphisms between members. -/
theorem map_comp_eq [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (θ : ∀ i, F.obj (S i) ⟶ G.obj (S i)) {i j : Fin n} (f : S i ⟶ S j) :
    F.map f ≫ θ j = θ i ≫ G.map f := by
  by_cases h : i = j
  · subst h
    have := hS.hasScalarEnd i
    rw [← Canon.endScalar_smul_id (k := k) f, F.map_smul, G.map_smul, F.map_id, G.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  · simp [hS.hom_eq_zero i j h f]

omit [Linear k L] in
/-- Transformations of linear functors agree if they agree at the members. -/
theorem natTrans_ext [F.Additive] {η η' : F ⟶ G} (h : ∀ i, η.app (S i) = η'.app (S i)) :
    η = η' := by
  ext x
  obtain ⟨N, σ, p, q, hpq⟩ := hS.decomp x
  rw [← Category.id_comp (η.app x), ← Category.id_comp (η'.app x), ← F.map_id, ← hpq,
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, η.naturality, η'.naturality, h]

/-- Morphisms at the members extend to a transformation of linear functors. -/
theorem exists_natTrans [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (θ : ∀ i, F.obj (S i) ⟶ G.obj (S i)) : ∃ η : F ⟶ G, ∀ i, η.app (S i) = θ i := by
  choose N σ p q hpq using hS.decomp
  let η : ∀ x, F.obj x ⟶ G.obj x :=
    fun x => ∑ j, F.map (p x j) ≫ θ (σ x j) ≫ G.map (q x j)
  refine ⟨{ app := η, naturality := fun x y f => ?_ }, fun i => ?_⟩
  · simp only [η, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      ← F.map_comp_assoc, ← G.map_comp]
    calc ∑ l, F.map (f ≫ p y l) ≫ θ (σ y l) ≫ G.map (q y l)
        = ∑ l, ∑ j, F.map (p x j) ≫ θ (σ x j) ≫
            G.map ((q x j ≫ f ≫ p y l) ≫ q y l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          conv_lhs => rw [← Category.id_comp (f ≫ p y l), ← hpq x, Preadditive.sum_comp,
            F.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Category.assoc, F.map_comp, Category.assoc, ← Category.assoc (F.map (q x j ≫ _)),
            hS.map_comp_eq θ (q x j ≫ f ≫ p y l), Category.assoc, ← G.map_comp]
      _ = ∑ j, F.map (p x j) ≫ θ (σ x j) ≫ G.map (q x j ≫ f) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [← Preadditive.comp_sum, ← G.map_sum, Category.assoc]
          rw [hpq y, Category.comp_id]
  · change η (S i) = θ i
    simp only [η, ← Category.assoc, hS.map_comp_eq θ]
    simp only [Category.assoc, ← G.map_comp, ← Preadditive.comp_sum, ← G.map_sum, hpq]
    simp

/-- Isomorphisms at the members extend to an isomorphism of linear functors. -/
theorem exists_natIso [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (θ : ∀ i, F.obj (S i) ≅ G.obj (S i)) : ∃ η : F ≅ G, ∀ i, η.hom.app (S i) = (θ i).hom := by
  obtain ⟨η, hη⟩ := hS.exists_natTrans fun i => (θ i).hom
  obtain ⟨η', hη'⟩ := hS.exists_natTrans fun i => (θ i).inv
  exact ⟨⟨η, η', hS.natTrans_ext fun i => by simp [hη, hη'],
    hS.natTrans_ext fun i => by simp [hη, hη']⟩, hη⟩

end IsSplitFamily

end BraidedDualizability.Invertible
