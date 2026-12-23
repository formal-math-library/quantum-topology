import Canon.CategoryTheory.Linear.CauchyTensor
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Idempotents.Karoubi

namespace CauchyCompletionPrint

open CategoryTheory Limits Idempotents

universe w v u

section Karoubi

variable {C : Type u} [Category.{v} C]

/-- For idempotents `P.p`, `Q.p`, the single equation `f = P.p ≫ f ≫ Q.p` of Mathlib's
Karoubi envelope is equivalent to the printed pair of equations `P.p ≫ f = f` and
`f ≫ Q.p = f`.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
theorem karoubi_hom_comm_iff {P Q : Karoubi C} (f : P.X ⟶ Q.X) :
    f = P.p ≫ f ≫ Q.p ↔ P.p ≫ f = f ∧ f ≫ Q.p = f := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · calc P.p ≫ f = P.p ≫ P.p ≫ f ≫ Q.p := by rw [← h]
        _ = P.p ≫ f ≫ Q.p := by rw [← Category.assoc P.p P.p, P.idem]
        _ = f := h.symm
    · calc f ≫ Q.p = (P.p ≫ f ≫ Q.p) ≫ Q.p := by rw [← h]
        _ = P.p ≫ f ≫ Q.p := by simp only [Category.assoc, Q.idem]
        _ = f := h.symm
  · rintro ⟨h₁, h₂⟩
    rw [h₂, h₁]

/-- A morphism `f : P.X ⟶ Q.X` underlies a morphism `P ⟶ Q` of the Karoubi envelope exactly
when `P.p ≫ f = f` and `f ≫ Q.p = f`: the printed hom-sets.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
theorem karoubi_exists_hom_iff {P Q : Karoubi C} (f : P.X ⟶ Q.X) :
    (∃ g : P ⟶ Q, g.f = f) ↔ P.p ≫ f = f ∧ f ≫ Q.p = f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨Karoubi.p_comp g, Karoubi.comp_p g⟩
  · intro h
    exact ⟨⟨f, ((karoubi_hom_comm_iff f).mpr h).symm⟩, rfl⟩

end Karoubi

section Mat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every object `M` of the biproduct completion `Mat_ C` is isomorphic to the object indexed
by the finite tuple `Fin n`, `n` the cardinality of `M.ι`, whose entries are `M.X ∘ e⁻¹` for
`e = Fintype.equivFin M.ι`.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
noncomputable def matIsoFin (M : Mat_ C) :
    M ≅ ({ ι := Fin (Fintype.card M.ι), X := M.X ∘ (Fintype.equivFin M.ι).symm } : Mat_ C) :=
  Mat_.isoBiproductEmbedding M ≪≫
    biproduct.whiskerEquiv (g := fun j : Fin (Fintype.card M.ι) =>
        (Mat_.embedding C).obj (M.X ((Fintype.equivFin M.ι).symm j)))
      (Fintype.equivFin M.ι) (fun i => eqToIso (by simp)) ≪≫
    (Mat_.isoBiproductEmbedding
      ({ ι := Fin (Fintype.card M.ι), X := M.X ∘ (Fintype.equivFin M.ι).symm } : Mat_ C)).symm

/-- Every object of `Mat_ C`, indexed by any finite type, is isomorphic to an object indexed
by `Fin n` for some `n`: a finite tuple of objects of `C`.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
theorem mat_exists_iso_fin (M : Mat_ C) :
    ∃ (n : ℕ) (X : Fin n → C), Nonempty (M ≅ ({ ι := Fin n, X := X } : Mat_ C)) :=
  ⟨_, _, ⟨matIsoFin M⟩⟩

/-- An object `P` of the Karoubi envelope of `Mat_ C` is isomorphic to the pair of a finite
tuple indexed by `Fin n` and an idempotent on it: transport of `P.p` along `matIsoFin P.X`.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
theorem karoubi_mat_exists_iso_fin (P : Karoubi (Mat_ C)) :
    ∃ (n : ℕ) (X : Fin n → C)
      (q : ({ ι := Fin n, X := X } : Mat_ C) ⟶ ({ ι := Fin n, X := X } : Mat_ C))
      (hq : q ≫ q = q), Nonempty (P ≅ (⟨_, q, hq⟩ : Karoubi (Mat_ C))) := by
  let e := matIsoFin P.X
  refine ⟨_, _, e.inv ≫ P.p ≫ e.hom, by simp, ⟨?_⟩⟩
  exact
    { hom := ⟨P.p ≫ e.hom, by simp⟩
      inv := ⟨e.inv ≫ P.p, by simp⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by simp)
      inv_hom_id := Karoubi.hom_ext _ _ (by simp) }

/-- Every object of the Cauchy completion `Ĉ = Karoubi (Mat_ C)` of a `k`-linear category is
isomorphic to the printed kind of object: a pair of a finite tuple indexed by `Fin n` and an
idempotent on it.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
theorem cauchyCompletion_exists_iso_fin (k : Type w) [Field k] [Linear k C]
    (P : cauchyCompletion k C) :
    ∃ (n : ℕ) (X : Fin n → C)
      (q : ({ ι := Fin n, X := X } : Mat_ C) ⟶ ({ ι := Fin n, X := X } : Mat_ C))
      (hq : q ≫ q = q),
      Nonempty (P ≅ ((⟨_, q, hq⟩ : Karoubi (Mat_ C)) : cauchyCompletion k C)) :=
  karoubi_mat_exists_iso_fin (C := C) P

end Mat

end CauchyCompletionPrint
