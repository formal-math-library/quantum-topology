import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Commutative group objects of a category, in its nerve

The powers of a commutative group object of a category with finite products are a commutative group
object of the nerve of the category: a pair of points is given by its first member and its product.

## Main results

* `ComplementaryLemmas.NerveMonoids.isSegalCommGroup_powers`
-/

universe v u

open CategoryTheory Limits SSet
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.NerveMonoids

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C] (G : C)

/-- The map that joins all points multiplies the factors of a power. -/
theorem powers_map_fold [MonObj G] [IsCommMonObj G] (n : ℕ) :
    (powers G).map (FinBasedSet.fold n) ≫ Pi.π (fun _ : Fin 1 ↦ G) 0 =
      ∏ i : Fin n, Pi.π (fun _ : Fin n ↦ G) i :=
  (Pi.lift_π _ _).trans (Finset.prod_congr (Finset.filter_true_of_mem fun _ _ ↦ rfl) fun _ _ ↦ rfl)

variable [GrpObj G] [IsCommMonObj G]

/-- A pair of points of a commutative group object is given by its first member and its product. -/
theorem nonempty_isLimit_powers_fold : Nonempty (IsLimit (BinaryFan.mk
    ((powers G).map (FinBasedSet.rho 2 0)) ((powers G).map (FinBasedSet.fold 2)))) := by
  have key {X : C} {f g : X ⟶ (powers G).obj (show FinBasedSet.Skel from (1 : ℕ))}
      (h : f ≫ Pi.π (fun _ : Fin 1 ↦ G) 0 = g ≫ Pi.π (fun _ : Fin 1 ↦ G) 0) : f = g :=
    Pi.hom_ext _ _ fun i ↦ by rwa [Subsingleton.elim i 0]
  have h₀ {X : C} (m : X ⟶ ∏ᶜ fun _ : Fin 2 ↦ G) :
      (m ≫ (powers G).map (FinBasedSet.rho 2 0)) ≫ Pi.π (fun _ : Fin 1 ↦ G) 0 = m ≫ Pi.π _ 0 :=
    (Category.assoc _ _ _).trans (congrArg (m ≫ ·) (powers_map_rho G (0 : Fin 2)))
  have h₁ {X : C} (m : X ⟶ ∏ᶜ fun _ : Fin 2 ↦ G) :
      (m ≫ (powers G).map (FinBasedSet.fold 2)) ≫ Pi.π (fun _ : Fin 1 ↦ G) 0 =
        (m ≫ Pi.π _ 0) * (m ≫ Pi.π _ 1) :=
    (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (powers_map_fold G 2)).trans
      ((comp_prod G m _ _).trans (Fin.prod_univ_two _)))
  let p {X : C} (f : X ⟶ ∏ᶜ fun _ : Fin 1 ↦ G) : X ⟶ G := f ≫ Pi.π _ 0
  refine ⟨BinaryFan.isLimitMk
    (fun s ↦ Pi.lift ![p (X := s.pt) s.fst, (p (X := s.pt) s.fst)⁻¹ * p (X := s.pt) s.snd])
    (fun s ↦ key ?_) (fun s ↦ key ?_) fun s m e₀ e₁ ↦ Pi.hom_ext _ _ fun i ↦ ?_⟩
  · exact (h₀ _).trans (Pi.lift_π _ _)
  · exact (h₁ _).trans ((congrArg₂ (· * ·) (Pi.lift_π _ _) (Pi.lift_π _ _)).trans
      (mul_inv_cancel_left _ _))
  · rw [Pi.lift_π]
    have k₀ : m ≫ Pi.π _ 0 = p s.fst := (h₀ m).symm.trans (congrArg p e₀)
    have k₁ : (m ≫ Pi.π _ 0) * (m ≫ Pi.π _ 1) = p s.snd := (h₁ m).symm.trans (congrArg p e₁)
    fin_cases i
    · exact k₀
    · exact eq_inv_mul_of_mul_eq (k₀ ▸ k₁)

/-- **A commutative group object of a category is one of its nerve.** -/
theorem isSegalCommGroup_powers : IsSegalCommGroup (nerveOf (powers G)) := by
  refine ⟨isSegalCommMonoid_powers G, ?_⟩
  have h := nonempty_isLimit_powers_fold G
  rw [← functorOf_nerveOf (powers G)] at h
  exact h.map fun l ↦
    isLimitOfReflects (ofNerve C) ((isLimitMapConeBinaryFanEquiv (ofNerve C) _ _).symm l)

end ComplementaryLemmas.NerveMonoids
