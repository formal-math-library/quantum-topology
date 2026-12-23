/-
The lists of pairs of two finite semisimple categories form a finite semisimple category.
-/
import Canon.Lemmas.DeligneProduct.SumExtension
import Canon.Lemmas.Semisimple.FiniteSemisimpleOfFamily
import Canon.Lemmas.Semisimple.SimpleRepresentatives
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.TensorCat.DeligneIdempotent
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The Deligne product of finite semisimple categories is finite semisimple

Over an algebraically closed field the simple objects of `DeligneSum k C D` are, up to
isomorphism, the pairs of simple objects, and every object is a direct sum of them.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple TensorProduct

universe w v u₁ u₂

namespace TensorCat.DeligneSum

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D]

/-- The morphism spaces are finite-dimensional when those of the factors are. -/
theorem finiteDimensional_hom (hC : ∀ X Y : C, FiniteDimensional k (X ⟶ Y))
    (hD : ∀ X Y : D, FiniteDimensional k (X ⟶ Y)) (M N : DeligneSum k C D) :
    FiniteDimensional k (M ⟶ N) := by
  have : ∀ p q : LinearProduct k C D, Module.Finite k (p ⟶ q) := fun p q =>
    have := hC p.1 q.1
    have := hD p.2 q.2
    inferInstanceAs (Module.Finite k ((p.1 ⟶ q.1) ⊗[k] (p.2 ⟶ q.2)))
  exact inferInstanceAs (Module.Finite k (∀ (i : Fin M.length) (j : Fin N.length),
    M.X i ⟶ N.X j))

/-- The lists of pairs of two finite semisimple categories over an algebraically closed field
form a finite semisimple category. -/
theorem isFiniteSemisimpleCategory [IsAlgClosed k] [IsFiniteSemisimpleCategory C k]
    [IsFiniteSemisimpleCategory D k] : IsFiniteSemisimpleCategory (DeligneSum k C D) k := by
  obtain ⟨I, _, X, oX, hX0, hXs, dX⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  obtain ⟨J, _, Y, oY, hY0, hYs, dY⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := D) k
  have h := isDeligneProduct_box k C D
  exact isFiniteSemisimpleCategory_of_family
    (finiteDimensional_hom k C D IsFiniteSemisimpleCategory.finiteDimensional_hom
      IsFiniteSemisimpleCategory.finiteDimensional_hom)
    (h.homOrthogonal oX oY) (fun p => h.id_ne_zero (hX0 p.1) (hY0 p.2))
    (fun p => h.exists_eq_smul_id (hXs p.1) (hYs p.2))
    (h.nonempty_decomposition oX oY hXs hYs dX dY)

/-- Over an algebraically closed field idempotents split among the lists of pairs of two finite
semisimple categories, so these lists are the idempotent complete Deligne product. -/
theorem isKaroubiDeligneProduct_box [IsAlgClosed k] [IsFiniteSemisimpleCategory C k]
    [IsFiniteSemisimpleCategory D k] : IsKaroubiDeligneProduct k (box k C D) := by
  have := isFiniteSemisimpleCategory k C D
  refine ⟨inferInstance, inferInstance, (isDeligneProduct_box k C D).exists_homEquiv, fun Z => ?_⟩
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := (isDeligneProduct_box k C D).exists_biproduct Z
  refine ⟨n, X, Y, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
  have h : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom :=
    fun i => by simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end TensorCat.DeligneSum
