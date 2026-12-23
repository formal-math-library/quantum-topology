import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Coproducts of strict ω-categories

The coproduct of a family of strict ω-categories is their disjoint union, and a strict ω-category
without cells is initial.

## Main definitions

* `ComplementaryLemmas.OmegaCat.sigma`, `ComplementaryLemmas.OmegaCat.isColimitSigmaCofan`: disjoint unions are
  coproducts.
* `ComplementaryLemmas.OmegaCat.isInitialOfIsEmpty`: the initial objects.
-/

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas.OmegaCat

section Sigma

variable {ι : Type u} (A : ι → OmegaCat.{u})

open scoped Classical in
/-- Composites in a disjoint union: those of the parts. -/
noncomputable def sigmaComp (j : ℕ) (a b : Σ i, (A i).carrier) : Σ i, (A i).carrier :=
  if h : b.1 = a.1 then ⟨a.1, (A a.1).str.comp j a.2 (h ▸ b.2)⟩ else a

/-- The composite in a disjoint union of two cells of one part. -/
theorem sigmaComp_mk (j : ℕ) (i : ι) (a b : (A i).carrier) :
    sigmaComp A j ⟨i, a⟩ ⟨i, b⟩ = ⟨i, (A i).str.comp j a b⟩ := by
  rw [sigmaComp, dif_pos rfl]

/-- Cells of a disjoint union that meet lie in one part and meet there. -/
theorem sigma_meet {j : ℕ} {i i' : ι} {a : (A i).carrier} {b : (A i').carrier}
    (h : (⟨i, (A i).str.tgt j a⟩ : Σ i, (A i).carrier) = ⟨i', (A i').str.src j b⟩) :
    ∃ c : (A i).carrier, (⟨i', b⟩ : Σ i, (A i).carrier) = ⟨i, c⟩ ∧
      (A i).str.tgt j a = (A i).str.src j c := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  exact ⟨b, rfl, eq_of_heq h⟩

/-- The disjoint union of a family of strict ω-categories. -/
noncomputable def sigma : OmegaCat.{u} :=
  ⟨Σ i, (A i).carrier, .of
      (src := fun j a => ⟨a.1, (A a.1).str.src j a.2⟩)
      (tgt := fun j a => ⟨a.1, (A a.1).str.tgt j a.2⟩)
      (comp := sigmaComp A)
      (exists_dim := fun a => by
        obtain ⟨j, hj⟩ := (A a.1).str.exists_dim a.2
        exact ⟨j, Sigma.ext rfl (heq_of_eq hj)⟩)
      (bdry_low := fun i j a h => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := (A a.1).str.bdry_low i j a.2 h
        exact ⟨Sigma.ext rfl (heq_of_eq h₁), Sigma.ext rfl (heq_of_eq h₂),
          Sigma.ext rfl (heq_of_eq h₃), Sigma.ext rfl (heq_of_eq h₄)⟩)
      (bdry_high := fun i j a h => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := (A a.1).str.bdry_high i j a.2 h
        exact ⟨Sigma.ext rfl (heq_of_eq h₁), Sigma.ext rfl (heq_of_eq h₂),
          Sigma.ext rfl (heq_of_eq h₃), Sigma.ext rfl (heq_of_eq h₄)⟩)
      (bdry_comp := by
        rintro j ⟨i, a⟩ ⟨i', b⟩ h
        obtain ⟨b, e, h⟩ := sigma_meet A h
        rw [e, sigmaComp_mk]
        obtain ⟨h₁, h₂⟩ := (A _).str.bdry_comp j a b h
        exact ⟨Sigma.ext rfl (heq_of_eq h₁), Sigma.ext rfl (heq_of_eq h₂)⟩)
      (bdry_comp_high := by
        rintro i j ⟨k, a⟩ ⟨k', b⟩ hij h
        obtain ⟨b, e, h⟩ := sigma_meet A h
        obtain ⟨h₁, h₂⟩ := (A _).str.bdry_comp_high i j a b hij h
        rw [e, sigmaComp_mk, sigmaComp_mk, sigmaComp_mk]
        exact ⟨Sigma.ext rfl (heq_of_eq h₁), Sigma.ext rfl (heq_of_eq h₂)⟩)
      (id_comp := fun j a => (sigmaComp_mk A j a.1 _ a.2).trans
        (Sigma.ext rfl (heq_of_eq ((A a.1).str.id_comp j a.2))))
      (comp_id := fun j a => (sigmaComp_mk A j a.1 a.2 _).trans
        (Sigma.ext rfl (heq_of_eq ((A a.1).str.comp_id j a.2))))
      (assoc := by
        rintro j ⟨i, a⟩ ⟨i', b⟩ ⟨i'', c⟩ h h'
        obtain ⟨b, e, h⟩ := sigma_meet A h
        rw [e] at h' ⊢
        obtain ⟨c, e', h'⟩ := sigma_meet A h'
        rw [e', sigmaComp_mk, sigmaComp_mk, sigmaComp_mk, sigmaComp_mk]
        exact Sigma.ext rfl (heq_of_eq ((A _).str.assoc j a b c h h')))
      (interchange := by
        rintro i j ⟨k, a⟩ ⟨k₁, b⟩ ⟨k₂, c⟩ ⟨k₃, d⟩ hij h h' h''
        obtain ⟨b, e, h⟩ := sigma_meet A h
        obtain ⟨c, e'', h''⟩ := sigma_meet A h''
        rw [e''] at h' ⊢
        obtain ⟨d, e', h'⟩ := sigma_meet A h'
        rw [e, e']
        simp only [sigmaComp_mk]
        exact Sigma.ext rfl (heq_of_eq ((A _).str.interchange i j a b c d hij h h' h'')))⟩

/-- The inclusion of a part of a disjoint union. -/
noncomputable def sigmaInj (i : ι) : A i ⟶ sigma A :=
  Hom.of
    (toFun := fun a => ⟨i, a⟩)
    (map_src := fun _ _ => rfl)
    (map_tgt := fun _ _ => rfl)
    (map_comp := fun j a b _ => (sigmaComp_mk A j i a b).symm)

/-- The strict ω-functor out of a disjoint union with given values on the parts. -/
noncomputable def sigmaDesc {X : OmegaCat.{u}} (f : ∀ i, A i ⟶ X) : sigma A ⟶ X :=
  Hom.of
    (toFun := fun a => (f a.1).toFun a.2)
    (map_src := fun j a => (f a.1).map_src j a.2)
    (map_tgt := fun j a => (f a.1).map_tgt j a.2)
    (map_comp := by
      rintro j ⟨i, a⟩ ⟨i', b⟩ h
      obtain ⟨b, e, h⟩ := sigma_meet A h
      rw [e]
      exact (congrArg (fun c : (sigma A).carrier => (f c.1).toFun c.2)
        (sigmaComp_mk A j _ a b)).trans ((f _).map_comp j a b h))

/-- The disjoint union with its inclusions, as a cofan. -/
noncomputable def sigmaCofan : Cofan A := Cofan.mk (sigma A) (sigmaInj A)

/-- The disjoint union is the coproduct. -/
noncomputable def isColimitSigmaCofan : IsColimit (sigmaCofan A) :=
  Cofan.IsColimit.mk _ (fun s => sigmaDesc A s.inj) (fun _ _ => hom_ext fun _ => rfl)
    fun s _ hm => hom_ext fun a => congrArg (fun F : A a.1 ⟶ s.pt => F.toFun a.2) (hm a.1)

end Sigma

/-- A strict ω-category without cells is initial. -/
def isInitialOfIsEmpty (X : OmegaCat.{u}) [IsEmpty X.carrier] : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun _ => ⟨isEmptyElim, fun _ a => isEmptyElim a, fun _ a => isEmptyElim a,
      fun _ a => isEmptyElim a⟩) fun _ _ => hom_ext fun a => isEmptyElim a

end ComplementaryLemmas.OmegaCat
