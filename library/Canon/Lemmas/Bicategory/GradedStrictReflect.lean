/-
Finiteness properties of graded bicategories along strict pseudofunctors that are bijective on
2-morphisms.
-/
import Canon.Lemmas.Bicategory.GradedIdEndAction
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Reflection of finiteness properties of graded 2-morphisms

Let `Φ` be a strict pseudofunctor between graded linear bicategories that is linear and bijective
on 2-morphisms and keeps and reflects degrees. If in the target the degrees of the 2-morphisms
between any two 1-morphisms are bounded below and each homogeneous part is finite-dimensional
modulo the 2-morphisms divisible by endomorphisms of positive degree of identity 1-morphisms,
then the same holds in the source: these are the hypotheses of
`CategoryTheory.Bicategory.SplitGrothendieck.free_laurent_hom`.

* `CategoryTheory.StrictPseudofunctor.map₂_idEndAct`: `Φ` commutes with the action of the
  endomorphisms of identity 1-morphisms.
* `CategoryTheory.StrictPseudofunctor.reflects_bdd_fin`: the reflection.
-/

namespace CategoryTheory.StrictPseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (Φ : StrictPseudofunctor B C)

/-- A strict pseudofunctor commutes with the action of the endomorphisms of identity
1-morphisms on 2-morphisms. -/
theorem map₂_idEndAct {a b : B} {f g : a ⟶ b} (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g) :
    Φ.map₂ (idEndAct π η) =
      idEndAct (eqToHom (Φ.map_id a).symm ≫ Φ.map₂ π ≫ eqToHom (Φ.map_id a)) (Φ.map₂ η) := by
  have hhom := Φ.map₂_left_unitor f
  have hinv : Φ.map₂ (λ_ f).inv =
      (λ_ (Φ.map f)).inv ≫ (Φ.mapId a).inv ▷ Φ.map f ≫ (Φ.mapComp (𝟙 a) f).inv := by
    rw [← cancel_mono (Φ.map₂ (λ_ f).hom), ← Φ.map₂_comp, Iso.inv_hom_id, Φ.map₂_id, hhom]
    simp
  simp [idEndAct, Φ.mapId_eq_eqToIso, hinv]

variable {k : Type*} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [Grading B]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [Grading C]

/-- Boundedness below of the degrees and finiteness of the homogeneous parts modulo positive
endomorphisms of identity 1-morphisms pass to the source of a strict pseudofunctor that is
linear and bijective on 2-morphisms and keeps and reflects degrees. -/
theorem reflects_bdd_fin
    (hbij : ∀ (a b : B) (f g : a ⟶ b),
      Function.Bijective (Φ.map₂ : (f ⟶ g) → (Φ.map f ⟶ Φ.map g)))
    (hlin : ∀ (a b : B) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
      Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ)
    (hdeg : ∀ (a b : B) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
      η ∈ Grading.deg f g n ↔ Φ.map₂ η ∈ Grading.deg (Φ.map f) (Φ.map g) n)
    (hbdd : ∀ {a b : C} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : C} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
          0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η}) :
    (∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥) ∧
    (∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
          0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η}) := by
  classical
  have hadd : ∀ (a b : B) (f g : a ⟶ b) (η θ : f ⟶ g),
      Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ := fun a b f g η θ => by
    simpa using hlin a b f g 1 η θ
  have hzero : ∀ (a b : B) (f g : a ⟶ b), Φ.map₂ (0 : f ⟶ g) = 0 := fun a b f g => by
    simpa using hadd a b f g 0 0
  let e : ∀ (a b : B) (f g : a ⟶ b), (f ⟶ g) ≃ₗ[k] (Φ.map f ⟶ Φ.map g) := fun a b f g =>
    LinearEquiv.ofBijective
      { toFun := Φ.map₂
        map_add' := hadd a b f g
        map_smul' := fun r η => by simpa [hzero] using hlin a b f g r η 0 }
      (hbij a b f g)
  refine ⟨fun {a b} f g => ?_, fun {a b} f g n => ?_⟩
  · obtain ⟨N, hN⟩ := hbdd (Φ.map f) (Φ.map g)
    refine ⟨N, fun n hn => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
    have h1 := (hdeg a b f g n x).1 hx
    rw [hN n hn, AddSubgroup.mem_bot, ← hzero a b f g] at h1
    exact (hbij a b f g).1 h1
  · obtain ⟨S, hS⟩ := hfin (Φ.map f) (Φ.map g) n
    refine ⟨S.image (e a b f g).symm, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hS (e a b f g x) ((hdeg a b f g n x).1 hx)
    refine ⟨(e a b f g).symm y, ?_, ?_⟩
    · rw [Finset.coe_image, ← LinearEquiv.coe_coe, Submodule.span_image]
      exact Submodule.mem_map_of_mem hy
    · have h2 : x - (e a b f g).symm y = (e a b f g).symm (e a b f g x - y) := by simp
      rw [h2]
      have h3 := AddSubgroup.mem_map_of_mem ((e a b f g).symm.toAddEquiv.toAddMonoidHom) hxy
      rw [AddMonoidHom.map_closure] at h3
      refine (AddSubgroup.closure_mono ?_) h3
      rintro _ ⟨_, ⟨m, π, η, hm, hπ, rfl⟩, rfl⟩
      obtain ⟨π', hπ'⟩ := (hbij a a (𝟙 a) (𝟙 a)).2
        (eqToHom (Φ.map_id a) ≫ π ≫ eqToHom (Φ.map_id a).symm)
      refine ⟨m, π', (e a b f g).symm η, hm, (hdeg _ _ _ _ m π').2 ?_, ?_⟩
      · have hconj : ∀ {i j : Φ.obj a ⟶ Φ.obj a} (h : i = j) (p : j ⟶ j),
            p ∈ Grading.deg j j m → eqToHom h ≫ p ≫ eqToHom h.symm ∈ Grading.deg i i m := by
          rintro i j rfl p hp
          simpa using hp
        rw [hπ']
        exact hconj (Φ.map_id a) π hπ
      · refine (e a b f g).injective (((e a b f g).apply_symm_apply _).trans ?_)
        show idEndAct π η = Φ.map₂ (idEndAct π' _)
        rw [Φ.map₂_idEndAct, hπ', show Φ.map₂ ((e a b f g).symm η) = η from
          (e a b f g).apply_symm_apply η]
        simp

end CategoryTheory.StrictPseudofunctor
