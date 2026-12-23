/-
A tensor-compatible functor that is linear over a monoidal functor is isomorphic to it.
-/
import Canon.Lemmas.CategoryTheory.MonoidalOfTensorator

/-!
# Comparing a functor linear over a monoidal functor with it

Let `I : A ⥤ B` be monoidal and `Q : A ⥤ B` have isomorphisms `Q (x ⊗ y) ≅ Q x ⊗ Q y`, coherent
for the associators, and lineators `Q (c ⊗ a) → I c ⊗ Q a`, coherent for both.  If `Q` carries
the unit to the unit, `Q` is isomorphic to `I` compatibly with the tensor products.

* `CategoryTheory.Functor.exists_iso_of_lineator`.
-/

namespace CategoryTheory

open MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B]

namespace Functor

/-- An isomorphism of the unit with the value at the unit can be corrected to one that is
idempotent for given isomorphisms of tensor products. -/
theorem exists_idempotent_unit {Q : A ⥤ B}
    (κ : ∀ x y, Q.obj (x ⊗ y) ≅ Q.obj x ⊗ Q.obj y) (j : 𝟙_ B ≅ Q.obj (𝟙_ A)) :
    ∃ e : 𝟙_ B ≅ Q.obj (𝟙_ A), (e.hom ⊗ₘ e.hom) ≫ (κ (𝟙_ A) (𝟙_ A)).inv ≫
      Q.map (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ B)).hom ≫ e.hom := by
  let s : 𝟙_ B ≅ 𝟙_ B :=
    (λ_ (𝟙_ B)).symm ≪≫ (j ⊗ᵢ j) ≪≫ (κ (𝟙_ A) (𝟙_ A)).symm ≪≫ Q.mapIso (λ_ (𝟙_ A)) ≪≫ j.symm
  refine ⟨s.symm ≪≫ j, ?_⟩
  have hj : (j.hom ⊗ₘ j.hom) ≫ (κ (𝟙_ A) (𝟙_ A)).inv ≫ Q.map (λ_ (𝟙_ A)).hom =
      (λ_ (𝟙_ B)).hom ≫ s.hom ≫ j.hom := by simp [s]
  have hu : ∀ u : 𝟙_ B ⟶ 𝟙_ B, (u ⊗ₘ u) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ u ≫ u := fun u => by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc]
  rw [Iso.trans_hom, ← tensorHom_comp_tensorHom, Category.assoc, hj, reassoc_of% hu]
  simp

variable (I : A ⥤ B) [I.Monoidal] (Q : A ⥤ B) (κ : ∀ x y, Q.obj (x ⊗ y) ≅ Q.obj x ⊗ Q.obj y)
  (natL : ∀ {x x' : A} (f : x ⟶ x') (y : A),
    Q.map (f ▷ y) ≫ (κ x' y).hom = (κ x y).hom ≫ Q.map f ▷ Q.obj y)
  (natR : ∀ (x : A) {y y' : A} (f : y ⟶ y'),
    Q.map (x ◁ f) ≫ (κ x y').hom = (κ x y).hom ≫ Q.obj x ◁ Q.map f)
  (assoc : ∀ x y z, Q.map (α_ x y z).hom ≫ (κ x (y ⊗ z)).hom ≫ Q.obj x ◁ (κ y z).hom =
    (κ (x ⊗ y) z).hom ≫ (κ x y).hom ▷ Q.obj z ≫ (α_ _ _ _).hom)
  (l : ∀ c a, Q.obj (c ⊗ a) ≅ I.obj c ⊗ Q.obj a)
  (lnatL : ∀ {c c' : A} (f : c ⟶ c') (a : A),
    Q.map (f ▷ a) ≫ (l c' a).hom = (l c a).hom ≫ I.map f ▷ Q.obj a)
  (lnatR : ∀ (c : A) {a a' : A} (f : a ⟶ a'),
    Q.map (c ◁ f) ≫ (l c a').hom = (l c a).hom ≫ I.obj c ◁ Q.map f)
  (lassoc : ∀ c c' a, (l (c ⊗ c') a).hom ≫ δ I c c' ▷ Q.obj a ≫ (α_ _ _ _).hom =
    Q.map (α_ c c' a).hom ≫ (l c (c' ⊗ a)).hom ≫ I.obj c ◁ (l c' a).hom)
  (lleft : ∀ d u v, Q.map (α_ d u v).hom ≫ (l d (u ⊗ v)).hom ≫ I.obj d ◁ (κ u v).hom =
    (κ (d ⊗ u) v).hom ≫ (l d u).hom ▷ Q.obj v ≫ (α_ _ _ _).hom)
  (j : 𝟙_ B ≅ Q.obj (𝟙_ A))

include natL natR assoc lnatL lnatR lassoc lleft j in
/-- Such a functor is isomorphic to `I`, compatibly with the tensor products and the lineators. -/
theorem exists_iso_of_lineator :
    ∃ θ : Q ≅ I, (∀ c d, (κ c d).hom ≫ (θ.hom.app c ⊗ₘ θ.hom.app d) ≫ μ I c d =
      θ.hom.app (c ⊗ d)) ∧ ∀ c a, (l c a).hom = (κ c a).hom ≫ θ.hom.app c ▷ Q.obj a := by
  obtain ⟨e, he⟩ := exists_idempotent_unit κ j
  have hu : ∀ x, (κ (𝟙_ A) x).hom ≫ e.inv ▷ Q.obj x ≫ (λ_ (Q.obj x)).hom = Q.map (λ_ x).hom := by
    intro x
    have h := left_unitality_of_tensorator Q (fun x y => (κ x y).symm)
      (fun f y => by rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
        ← natL f y, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (fun x {y y'} f => by rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
        ← natR x f, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (fun x y z => by
        simp only [Iso.symm_hom]
        rw [← cancel_mono (κ x (y ⊗ z)).hom, ← cancel_mono (Q.obj x ◁ (κ y z).hom)]
        simp [assoc])
      e he x
    simp [h]
  let θ : Q ≅ I := NatIso.ofComponents
    (fun c => Q.mapIso (ρ_ c).symm ≪≫ l c (𝟙_ A) ≪≫ whiskerLeftIso _ e.symm ≪≫ ρ_ _)
    (fun {c c'} f => by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
        Category.assoc]
      rw [← Functor.map_comp_assoc, rightUnitor_inv_naturality, Functor.map_comp_assoc,
        reassoc_of% lnatL f, ← whisker_exchange_assoc, rightUnitor_naturality])
  have hθ : ∀ c, θ.hom.app c =
      Q.map (ρ_ c).inv ≫ (l c (𝟙_ A)).hom ≫ I.obj c ◁ e.inv ≫ (ρ_ (I.obj c)).hom := fun c => by
    simp [θ]
  have hl : ∀ c a, (l c a).hom = (κ c a).hom ≫ θ.hom.app c ▷ Q.obj a := fun c a => by
    have h := congrArg (Q.map ((ρ_ c).inv ▷ a) ≫ ·)
      (congrArg (· ≫ I.obj c ◁ (e.inv ▷ Q.obj a ≫ (λ_ (Q.obj a)).hom)) (lleft c (𝟙_ A) a))
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hu] at h
    rw [← lnatR, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, reassoc_of% natL] at h
    rw [hθ]
    simp at h
    rw [h, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, ← MonoidalCategory.triangle,
      associator_naturality_middle_assoc]
  refine ⟨θ, fun c d => ?_, hl⟩
  have hcd : θ.hom.app (c ⊗ d) ≫ δ I c d = (l c d).hom ≫ I.obj c ◁ θ.hom.app d := by
    rw [hθ, hθ, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, ← reassoc_of% lnatR]
    have h := congrArg
      (fun t => Q.map (ρ_ (c ⊗ d)).inv ≫ t ≫ I.obj c ◁ (I.obj d ◁ e.inv ≫ (ρ_ (I.obj d)).hom))
      (lassoc c d (𝟙_ A))
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp_assoc,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc] at h
    rw [show (ρ_ (c ⊗ d)).inv ≫ (α_ c d (𝟙_ A)).hom = c ◁ (ρ_ d).inv by simp] at h
    rw [← h]
    simp only [Category.assoc]
    monoidal
  rw [← cancel_mono (δ I c d)]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, hcd, hl,
    MonoidalCategory.tensorHom_def]

end Functor

end CategoryTheory
