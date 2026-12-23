/-
Finiteness of graded spaces of 2-morphisms, transferred along an adjunction.
-/
import Canon.Lemmas.Bicategory.GradedIdEndAction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Finiteness of graded 2-morphism spaces along an adjunction

Let `l ⊣ r` be an adjunction in a graded bicategory whose counit is homogeneous of degree `d`.
The bijection `(f ≫ l ⟶ h) ≃ (f ⟶ h ≫ r)` of the adjunction is additive, its inverse raises
the degrees by `d`, and it commutes with the action of the endomorphisms of the identity
1-morphism of the source (`idEndAct`).  So two finiteness properties pass from the 2-morphisms
`f ≫ l ⟶ h` to the 2-morphisms `f ⟶ h ≫ r`:

* `Grading.exists_deg_eq_bot_of_adjunction`: the degrees are bounded below;
* `Grading.exists_finset_of_adjunction`: a homogeneous part is spanned by a finite set modulo
  the 2-morphisms divisible by an endomorphism of positive degree of the identity 1-morphism.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section Mate

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The action of an endomorphism of the identity 1-morphism commutes with whiskering on the
right. -/
theorem idEndAct_whiskerRight {f g : a ⟶ b} (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g) (h : b ⟶ c) :
    idEndAct π η ▷ h = idEndAct π (η ▷ h) := by
  simp [idEndAct]

/-- The bijection `(f ≫ l ⟶ h) ≃ (f ⟶ h ≫ r)` of an adjunction `l ⊣ r` commutes with the
action of the endomorphisms of the identity 1-morphism of the source. -/
theorem Adjunction.homEquiv₂_idEndAct {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {f : a ⟶ b}
    {h : a ⟶ c} (π : 𝟙 a ⟶ 𝟙 a) (η : f ≫ l ⟶ h) :
    adj.homEquiv₂ (idEndAct π η) = idEndAct π (adj.homEquiv₂ η) := by
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply, idEndAct_whiskerRight,
    comp_idEndAct, comp_idEndAct, comp_idEndAct]

end Mate

namespace Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : B} {l : b ⟶ c} {r : c ⟶ b}

/-- The bijection `(f ⟶ h ≫ r) ≃ (f ≫ l ⟶ h)` of an adjunction `l ⊣ r` whose counit is
homogeneous of degree `d` raises the degrees by `d`. -/
theorem homEquiv₂_symm_mem (adj : l ⊣ r) {d : ℤ} (hd : adj.counit ∈ deg (r ≫ l) (𝟙 c) d)
    {f : a ⟶ b} {h : a ⟶ c} {n : ℤ} {γ : f ⟶ h ≫ r} (hγ : γ ∈ deg f (h ≫ r) n) :
    adj.homEquiv₂.symm γ ∈ deg (f ≫ l) h (n + d) := by
  rw [Adjunction.homEquiv₂_symm_apply]
  exact mem_of_eq (by ring) (comp_mem (whiskerRight_mem l hγ)
    (comp_mem (associator_hom_mem h r l) (comp_mem (whiskerLeft_mem h hd)
      (rightUnitor_hom_mem h))))

/-- The bijection `(f ≫ l ⟶ h) ≃ (f ⟶ h ≫ r)` of an adjunction `l ⊣ r` is additive. -/
theorem homEquiv₂_add (adj : l ⊣ r) {f : a ⟶ b} {h : a ⟶ c} (x y : f ≫ l ⟶ h) :
    adj.homEquiv₂ (x + y) = adj.homEquiv₂ x + adj.homEquiv₂ y := by
  simp only [Adjunction.homEquiv₂_apply, LocallyPreadditive.add_whiskerRight,
    Preadditive.comp_add]

/-- If the degrees of the 2-morphisms `f ≫ l ⟶ h` are bounded below and `l` is left adjoint to
`r` by an adjunction with a homogeneous counit, then the degrees of the 2-morphisms
`f ⟶ h ≫ r` are bounded below. -/
theorem exists_deg_eq_bot_of_adjunction (adj : l ⊣ r) {d : ℤ}
    (hd : adj.counit ∈ deg (r ≫ l) (𝟙 c) d) (f : a ⟶ b) (h : a ⟶ c)
    (H : ∃ N : ℤ, ∀ n < N, deg (f ≫ l) h n = ⊥) :
    ∃ N : ℤ, ∀ n < N, deg f (h ≫ r) n = ⊥ := by
  obtain ⟨N, hN⟩ := H
  refine ⟨N - d, fun n hn => (eq_bot_iff).2 fun x hx => ?_⟩
  have h1 := homEquiv₂_symm_mem adj hd hx
  rw [hN (n + d) (by omega), AddSubgroup.mem_bot] at h1
  have h2 : adj.homEquiv₂ (0 : f ≫ l ⟶ h) = 0 := by
    have h3 := homEquiv₂_add adj (0 : f ≫ l ⟶ h) 0
    rwa [add_zero, left_eq_add] at h3
  rw [AddSubgroup.mem_bot, ← adj.homEquiv₂.apply_symm_apply x, h1, h2]

/-- If the 2-morphisms `f ≫ l ⟶ h` of degree `n + d` are spanned by a finite set modulo those
divisible by an endomorphism of positive degree of the identity 1-morphism of the source, and
`l` is left adjoint to `r` by an adjunction whose counit is homogeneous of degree `d`, then the
2-morphisms `f ⟶ h ≫ r` of degree `n` are spanned by a finite set modulo those divisible by
such an endomorphism.  The categories of 1-morphisms are linear over `k`, and whiskering on the
right is asked to commute with the scalars.  The divisible 2-morphisms are written out as
`(λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η`, the form of `idEndAct π η` that the statements on
concrete bicategories use. -/
theorem exists_finset_of_adjunction (k : Type*) [Semiring k] [∀ a b : B, Linear k (a ⟶ b)]
    (hsmul : ∀ {a b c : B} {f g : a ⟶ b} (t : k) (η : f ⟶ g) (h : b ⟶ c),
      (t • η) ▷ h = t • η ▷ h)
    (adj : l ⊣ r) {d : ℤ} (hd : adj.counit ∈ deg (r ≫ l) (𝟙 c) d) (f : a ⟶ b) (h : a ⟶ c)
    (n : ℤ)
    (H : ∃ S : Finset (f ≫ l ⟶ h), ∀ x ∈ deg (f ≫ l) h (n + d),
      ∃ y ∈ Submodule.span k (S : Set (f ≫ l ⟶ h)),
        x - y ∈ AddSubgroup.closure {z : f ≫ l ⟶ h | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
          (η : f ≫ l ⟶ h), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ (f ≫ l)).inv ≫ π ▷ (f ≫ l) ≫ (λ_ (f ≫ l)).hom ≫ η}) :
    ∃ S : Finset (f ⟶ h ≫ r), ∀ x ∈ deg f (h ≫ r) n,
      ∃ y ∈ Submodule.span k (S : Set (f ⟶ h ≫ r)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ h ≫ r | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
          (η : f ⟶ h ≫ r), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η} := by
  classical
  obtain ⟨S, hS⟩ := H
  let Ψ : (f ≫ l ⟶ h) →ₗ[k] (f ⟶ h ≫ r) :=
    { toFun := adj.homEquiv₂
      map_add' := homEquiv₂_add adj
      map_smul' := fun t x => by
        simp only [Adjunction.homEquiv₂_apply, hsmul, Linear.comp_smul, RingHom.id_apply] }
  refine ⟨S.image Ψ, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hS _ (homEquiv₂_symm_mem adj hd hx)
  refine ⟨Ψ y, ?_, ?_⟩
  · rw [Finset.coe_image, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hy
  · have h2 : x - Ψ y = Ψ (adj.homEquiv₂.symm x - y) := by
      rw [map_sub]
      exact congrArg (· - Ψ y) (adj.homEquiv₂.apply_symm_apply x).symm
    rw [h2]
    generalize adj.homEquiv₂.symm x - y = z at hxy
    induction hxy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨m, π, η, hm, hπ, rfl⟩ := hz
      exact AddSubgroup.subset_closure ⟨m, π, Ψ η, hm, hπ, adj.homEquiv₂_idEndAct π η⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | neg z _ hz => rw [map_neg]; exact neg_mem hz

end Grading

end CategoryTheory.Bicategory
