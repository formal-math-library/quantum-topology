import Canon.Lemmas.Algebra.SimplicialModules.Cone
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Simplicial modules that are semifree at every level

A simplicial module with a differential and a sign is semifree at every level when at each level
it has a basis of eigenvectors of the sign with ranks that the differential lowers.  Cones keep
this.

## Main definitions and results

* `SimplicialDifferential.IsLevelwiseSemifree d e`, with `.exists_cone_basis`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- At every level a basis of eigenvectors of the sign `e` with ranks lowered by `d`. -/
structure IsLevelwiseSemifree (d e : K ⟶ K) : Prop where
  /-- The differential has square zero. -/
  d_d : d ≫ d = 0
  /-- The sign is an involution. -/
  e_e : e ≫ e = 𝟙 K
  /-- The sign anticommutes with the differential. -/
  e_d : e ≫ d = -(d ≫ e)
  /-- The bases. -/
  exists_basis : ∀ n, ∃ (ι : Type u) (b : Module.Basis ι (A.obj n) (K.obj n)) (rank : ι → ℕ),
    ∀ i, d.app n (b i) ∈ Submodule.span (A.obj n) (b '' {j | rank j < rank i}) ∧
      (e.app n (b i) = b i ∨ e.app n (b i) = -b i)

variable {d e : K ⟶ K} {d' e' : L ⟶ L}

/-- The bases of a cone: the generators of the source rank above those of the target. -/
theorem IsLevelwiseSemifree.exists_cone_basis (h : IsLevelwiseSemifree d e)
    (h' : IsLevelwiseSemifree d' e') (g : K ⟶ L) (n : SimplexCategoryᵒᵖ) :
    ∃ (ι : Type u) (b : Module.Basis ι (A.obj n) ((prodModule K L).obj n)) (rank : ι → ℕ ×ₗ ℕ),
      ∀ i, (coneMap g d d').app n (b i) ∈
          Submodule.span (A.obj n) (b '' {j | rank j < rank i}) ∧
        ((coneSign e e').app n (b i) = b i ∨ (coneSign e e').app n (b i) = -b i) := by
  obtain ⟨ι, b, r, hb⟩ := h.exists_basis n
  obtain ⟨ι', b', r', hb'⟩ := h'.exists_basis n
  let B : Module.Basis (ι ⊕ ι') (A.obj n) ((prodModule K L).obj n) :=
    (b.prod b' : Module.Basis (ι ⊕ ι') (A.obj n) (K.obj n × L.obj n))
  let rank : ι ⊕ ι' → ℕ ×ₗ ℕ :=
    Sum.elim (fun i => toLex (1, r i)) fun j => toLex (0, r' j)
  let inl : K.obj n →ₗ[A.obj n] (prodModule K L).obj n :=
    LinearMap.inl (A.obj n) (K.obj n) (L.obj n)
  let inr : L.obj n →ₗ[A.obj n] (prodModule K L).obj n :=
    LinearMap.inr (A.obj n) (K.obj n) (L.obj n)
  have hl : ∀ i, B (Sum.inl i) = inl (b i) := fun i =>
    Prod.ext (b.prod_apply_inl_fst b' i) (b.prod_apply_inl_snd b' i)
  have hr : ∀ j, B (Sum.inr j) = inr (b' j) := fun j =>
    Prod.ext (b.prod_apply_inr_fst b' j) (b.prod_apply_inr_snd b' j)
  refine ⟨ι ⊕ ι', B, rank, fun i => ?_⟩
  let S := Submodule.span (A.obj n) (B '' {j | rank j < rank i})
  rcases i with i | j
  · have h₁ : inl (d.app n (b i)) ∈ S := by
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span inl (hb i).1)
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨Sum.inl c, ?_, hl c⟩
      exact (Prod.Lex.toLex_lt_toLex).2 (Or.inr ⟨rfl, hc⟩)
    have h₂ : inr (g.app n (b i)) ∈ S := by
      refine Submodule.span_le.2 ?_
        (Submodule.apply_mem_span_image_of_mem_span inr (b'.mem_span _))
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact Submodule.subset_span
        ⟨Sum.inr c, (Prod.Lex.toLex_lt_toLex).2 (Or.inl Nat.zero_lt_one), hr c⟩
    rw [hl]
    refine ⟨?_, ?_⟩
    · have e₁ : (coneMap g d d').app n (inl (b i)) = -inl (d.app n (b i)) + inr (g.app n (b i)) :=
        Prod.ext (add_zero _).symm (by
          change g.app n (b i) + d'.app n 0 = -0 + g.app n (b i)
          simp)
      rw [e₁]
      exact add_mem (neg_mem h₁) h₂
    · rcases (hb i).2 with hs | hs
      · exact Or.inr (Prod.ext (congrArg Neg.neg hs) ((map_zero (e'.app n).hom).trans neg_zero.symm))
      · exact Or.inl (Prod.ext ((congrArg Neg.neg hs).trans (neg_neg _)) (map_zero (e'.app n).hom))
  · have h₁ : inr (d'.app n (b' j)) ∈ S := by
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span inr (hb' j).1)
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨Sum.inr c, ?_, hr c⟩
      exact (Prod.Lex.toLex_lt_toLex).2 (Or.inr ⟨rfl, hc⟩)
    rw [hr]
    refine ⟨?_, ?_⟩
    · have e₁ : (coneMap g d d').app n (inr (b' j)) = inr (d'.app n (b' j)) :=
        Prod.ext ((congrArg Neg.neg (map_zero (d.app n).hom)).trans neg_zero)
          ((congrArg (· + d'.app n (b' j)) (map_zero (g.app n).hom)).trans (zero_add _))
      rw [e₁]
      exact h₁
    · rcases (hb' j).2 with hs | hs
      · exact Or.inl (Prod.ext ((congrArg Neg.neg (map_zero (e.app n).hom)).trans neg_zero) hs)
      · exact Or.inr (Prod.ext ((congrArg Neg.neg (map_zero (e.app n).hom))) hs)

end SimplicialDifferential
