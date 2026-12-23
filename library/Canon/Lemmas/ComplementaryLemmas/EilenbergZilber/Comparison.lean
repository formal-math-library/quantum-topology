import Mathlib.Algebra.Homology.Homotopy

/-!
# Comparison of augmented chain complexes

Let `P` and `Q` be chain complexes in a preadditive category with augmentations to one object.  If
maps out of the objects of `P` lift along the differentials of `Q`, then there is a chain map from
`P` to `Q` over the augmentations, and it is unique up to homotopy.

## Main definitions and results

* `ComplementaryLemmas.EilenbergZilber.HasLifts`: the lifting condition.
* `ComplementaryLemmas.EilenbergZilber.exists_homotopyEquiv`: chain maps over the augmentations are
  homotopy equivalences.
-/

open CategoryTheory Limits

namespace ComplementaryLemmas.EilenbergZilber

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {P Q : ChainComplex C ℕ} {A : C}

/-- Maps out of the objects of `P` lift along the differentials and the augmentation of `Q`. -/
structure HasLifts (P Q : ChainComplex C ℕ) (η : Q.X 0 ⟶ A) : Prop where
  /-- Maps to the augmentation lift. -/
  lift_aug (f : P.X 0 ⟶ A) : ∃ g : P.X 0 ⟶ Q.X 0, g ≫ η = f
  /-- Maps in degree zero that vanish under the augmentation lift. -/
  lift_zero {n : ℕ} (f : P.X n ⟶ Q.X 0) (hf : f ≫ η = 0) : ∃ g : P.X n ⟶ Q.X 1, g ≫ Q.d 1 0 = f
  /-- Maps in positive degrees that vanish under the differential lift. -/
  lift_succ {n m : ℕ} (f : P.X n ⟶ Q.X (m + 1)) (hf : f ≫ Q.d (m + 1) m = 0) :
    ∃ g : P.X n ⟶ Q.X (m + 2), g ≫ Q.d (m + 2) (m + 1) = f

/-- There is a chain map over the augmentations. -/
theorem HasLifts.exists_hom {η : Q.X 0 ⟶ A} (h : HasLifts P Q η) (ε : P.X 0 ⟶ A)
    (hε : P.d 1 0 ≫ ε = 0) : ∃ f : P ⟶ Q, f.f 0 ≫ η = ε := by
  obtain ⟨f₀, h₀⟩ := h.lift_aug ε
  obtain ⟨f₁, h₁⟩ := h.lift_zero (P.d 1 0 ≫ f₀) (by rw [Category.assoc, h₀, hε])
  choose g hg using fun (n : ℕ) (p : Σ' (f : P.X n ⟶ Q.X n) (f' : P.X (n + 1) ⟶ Q.X (n + 1)),
    f' ≫ Q.d (n + 1) n = P.d (n + 1) n ≫ f) => h.lift_succ (P.d (n + 2) (n + 1) ≫ p.2.1)
      (by rw [Category.assoc, p.2.2, P.d_comp_d_assoc, zero_comp])
  exact ⟨ChainComplex.mkHom P Q f₀ f₁ h₁ fun n p => ⟨g n p, hg n p⟩, h₀⟩

/-- Chain maps that agree under the augmentation are homotopic. -/
theorem HasLifts.nonempty_homotopy {η : Q.X 0 ⟶ A} (h : HasLifts P Q η) (f g : P ⟶ Q)
    (hfg : f.f 0 ≫ η = g.f 0 ≫ η) : Nonempty (Homotopy f g) := by
  let e := f - g
  have he : e.f 0 ≫ η = 0 := by
    rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, hfg, sub_self]
  obtain ⟨s₀, h₀⟩ := h.lift_zero (e.f 0) he
  obtain ⟨s₁, h₁⟩ := h.lift_succ (e.f 1 - P.d 1 0 ≫ s₀) (by
    rw [Preadditive.sub_comp, Category.assoc, h₀, e.comm, sub_self])
  choose s hs using fun (n : ℕ) (p : Σ' (f : P.X n ⟶ Q.X (n + 1))
      (f' : P.X (n + 1) ⟶ Q.X (n + 2)),
      e.f (n + 1) = P.d (n + 1) n ≫ f + f' ≫ Q.d (n + 2) (n + 1)) =>
    h.lift_succ (e.f (n + 2) - P.d (n + 2) (n + 1) ≫ p.2.1) (by
      obtain ⟨a, b, hab⟩ := p
      dsimp only
      rw [Preadditive.sub_comp, Category.assoc, e.comm, hab, Preadditive.comp_add,
        P.d_comp_d_assoc, zero_comp, zero_add, sub_self])
  refine ⟨Homotopy.equivSubZero.symm (Homotopy.mkInductive e s₀ h₀.symm s₁ ?_
    fun n p => ⟨s n p, ?_⟩)⟩
  · rw [h₁, add_sub_cancel]
  · rw [hs, add_sub_cancel]

/-- A chain map over the augmentations is a homotopy equivalence. -/
theorem exists_homotopyEquiv {ε : P.X 0 ⟶ A} {η : Q.X 0 ⟶ A} (hP : HasLifts P P ε)
    (hQ : HasLifts Q Q η) (hQP : HasLifts Q P ε) (hη : Q.d 1 0 ≫ η = 0) (f : P ⟶ Q)
    (hf : f.f 0 ≫ η = ε) : ∃ e : HomotopyEquiv P Q, e.hom = f := by
  obtain ⟨g, hg⟩ := hQP.exists_hom η hη
  obtain ⟨s⟩ := hP.nonempty_homotopy (f ≫ g) (𝟙 P) (by
    rw [HomologicalComplex.comp_f, Category.assoc, hg, hf, HomologicalComplex.id_f,
      Category.id_comp])
  obtain ⟨t⟩ := hQ.nonempty_homotopy (g ≫ f) (𝟙 Q) (by
    rw [HomologicalComplex.comp_f, Category.assoc, hf, hg, HomologicalComplex.id_f,
      Category.id_comp])
  exact ⟨⟨f, g, s, t⟩, rfl⟩

end ComplementaryLemmas.EilenbergZilber
