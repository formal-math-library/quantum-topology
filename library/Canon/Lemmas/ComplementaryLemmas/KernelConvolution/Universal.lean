import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct

/-!
# Universal maps over a morphism

Let `F` be a formalism of sheaves and `w : T ⟶ W` a morphism.  A map `w^* B ⟶ A` is universal if it
exhibits `B` as the direct image of `A`.  Universal maps compose, and `B` is determined by them.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] (F : SheafFormalism.{v, u, v₁, u₁} C)

section Comparison

variable {T'' T' T W : C} {φ : T' ⟶ T} {w : T ⟶ W} {w' : T' ⟶ W} (h : φ ≫ w = w')

/-- The isomorphism `w'^* A ≅ φ^* w^* A` for `w' = w ∘ φ`. -/
def pullIso (A : F.D W) : (F.pull w').obj A ≅ (F.pull φ).obj ((F.pull w).obj A) :=
  (F.pullComp h).app A

/-- The comparison of inverse images is natural. -/
@[reassoc]
lemma pullIso_naturality {A B : F.D W} (g : A ⟶ B) :
    (F.pull w').map g ≫ (pullIso F h B).hom =
      (pullIso F h A).hom ≫ (F.pull φ).map ((F.pull w).map g) :=
  (F.pullComp h).hom.naturality g

/-- The comparison of inverse images is compatible with tensor products. -/
@[reassoc]
lemma pullIso_tensor (A B : F.D W) :
    (pullIso F h (A ⊗ B)).hom ≫ (F.pull φ).map (δ (F.pull w) A B) ≫ δ (F.pull φ) _ _ =
      δ (F.pull w') A B ≫ ((pullIso F h A).hom ⊗ₘ (pullIso F h B).hom) := by
  have := F.isMonoidal_pullComp h
  have e : Functor.LaxMonoidal.μ (F.pull w') A B ≫ (pullIso F h (A ⊗ B)).hom =
      ((pullIso F h A).hom ⊗ₘ (pullIso F h B).hom) ≫ Functor.LaxMonoidal.μ (F.pull φ) _ _ ≫
        (F.pull φ).map (Functor.LaxMonoidal.μ (F.pull w) A B) :=
    NatTrans.IsMonoidal.tensor (τ := (F.pullComp h).hom) A B
  rw [← cancel_epi (Functor.LaxMonoidal.μ (F.pull w') A B), reassoc_of% e]
  simp

/-- The comparison of inverse images is compatible with structure sheaves. -/
@[reassoc]
lemma pullIso_unit :
    (pullIso F h (𝟙_ (F.D W))).hom ≫ (F.pull φ).map (η (F.pull w)) ≫ η (F.pull φ) =
      η (F.pull w') := by
  have := F.isMonoidal_pullComp h
  have e : Functor.LaxMonoidal.ε (F.pull w') ≫ (pullIso F h (𝟙_ (F.D W))).hom =
      Functor.LaxMonoidal.ε (F.pull φ) ≫ (F.pull φ).map (Functor.LaxMonoidal.ε (F.pull w)) :=
    NatTrans.IsMonoidal.unit (τ := (F.pullComp h).hom)
  rw [← cancel_epi (Functor.LaxMonoidal.ε (F.pull w')), reassoc_of% e]
  simp

/-- The comparisons of inverse images along three morphisms agree. -/
@[reassoc]
lemma pullIso_assoc {ψ : T'' ⟶ T'} {ψφ : T'' ⟶ T} {w'' : T'' ⟶ W} (h₁ : ψ ≫ φ = ψφ)
    (h₂ : ψφ ≫ w = w'') (h₃ : ψ ≫ w' = w'') (A : F.D W) :
    (pullIso F h₂ A).hom ≫ (pullIso F h₁ ((F.pull w).obj A)).hom =
      (pullIso F h₃ A).hom ≫ (F.pull ψ).map (pullIso F h A).hom :=
  F.pullComp_assoc h₁ h h₂ h₃ A

/-- The comparisons of inverse images along three morphisms agree, with one of them inverted. -/
@[reassoc]
lemma pullIso_inv_hom {ψ : T'' ⟶ T'} {ψφ : T'' ⟶ T} {w'' : T'' ⟶ W} (h₁ : ψ ≫ φ = ψφ)
    (h₂ : ψφ ≫ w = w'') (h₃ : ψ ≫ w' = w'') (A : F.D W) :
    (pullIso F h₂ A).inv ≫ (pullIso F h₃ A).hom =
      (pullIso F h₁ _).hom ≫ (F.pull ψ).map (pullIso F h A).inv := by
  have e : (F.pull ψ).map (pullIso F h A).hom ≫ (F.pull ψ).map (pullIso F h A).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [Iso.inv_comp_eq, ← Category.assoc, pullIso_assoc F h h₁ h₂ h₃ A, Category.assoc, e,
    Category.comp_id]

end Comparison

/-- The comparison for an identity. -/
lemma pullIso_comp_id {T W : C} (w : T ⟶ W) (A : F.D W) :
    (pullIso F (Category.comp_id w) A).hom = (F.pull w).map ((F.pullId W).inv.app A) := by
  have h : (pullIso F (Category.comp_id w) A).hom ≫ (F.pull w).map ((F.pullId W).hom.app A) = 𝟙 _ :=
    F.pullComp_comp_id w A
  have h' : (F.pull w).map ((F.pullId W).inv.app A) ≫ (F.pull w).map ((F.pullId W).hom.app A) =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact (F.pull w).map_id _
  exact (cancel_mono ((F.pull w).map ((F.pullId W).hom.app A))).1 (h.trans h'.symm)

/-- A map `e : w^* B ⟶ A` is *universal* if every map `w^* N ⟶ A` comes from exactly one map
`N ⟶ B`: it exhibits `B` as the direct image of `A`. -/
def IsUniversal {T W : C} (w : T ⟶ W) {B : F.D W} {A : F.D T} (e : (F.pull w).obj B ⟶ A) : Prop :=
  ∀ N : F.D W, Function.Bijective fun g : N ⟶ B => (F.pull w).map g ≫ e

/-- The counit exhibits `w_* A` as the direct image. -/
lemma isUniversal_counit {T W : C} (w : T ⟶ W) (A : F.D T) :
    IsUniversal F w ((F.adj w).counit.app A) := fun N => by
  have h := ((F.adj w).homEquiv N A).symm.bijective
  have e : ⇑((F.adj w).homEquiv N A).symm =
      fun g : N ⟶ (F.push w).obj A => (F.pull w).map g ≫ (F.adj w).counit.app A :=
    funext fun g => (F.adj w).homEquiv_counit _ _ g
  rwa [e] at h

namespace IsUniversal

variable {F} {T' T W : C} {w : T ⟶ W} {B : F.D W} {A : F.D T} {e : (F.pull w).obj B ⟶ A}

/-- Maps to a direct image are determined by their restrictions. -/
lemma hom_ext (he : IsUniversal F w e) {N : F.D W} {g g' : N ⟶ B}
    (h : (F.pull w).map g ≫ e = (F.pull w).map g' ≫ e) : g = g' :=
  (he N).1 h

/-- Universality does not depend on `A` up to isomorphism. -/
lemma comp_iso (he : IsUniversal F w e) {A' : F.D T} (i : A ⟶ A') [IsIso i] :
    IsUniversal F w (e ≫ i) := fun N => by
  have h : (fun g : N ⟶ B => (F.pull w).map g ≫ e ≫ i) =
      (fun a => a ≫ i) ∘ fun g => (F.pull w).map g ≫ e := by
    ext g
    simp
  rw [h]
  refine Function.Bijective.comp ⟨fun a b hab => (cancel_mono i).1 hab, fun a => ⟨a ≫ inv i, ?_⟩⟩
    (he N)
  simp

/-- Universality does not depend on `B` up to isomorphism. -/
lemma iso_comp (he : IsUniversal F w e) {B' : F.D W} (i : B' ⟶ B) [IsIso i] :
    IsUniversal F w ((F.pull w).map i ≫ e) := fun N => by
  have h : (fun g : N ⟶ B' => (F.pull w).map g ≫ (F.pull w).map i ≫ e) =
      (fun g => (F.pull w).map g ≫ e) ∘ fun g => g ≫ i := by
    ext g
    simp
  rw [h]
  refine (he N).comp ⟨fun a b hab => (cancel_mono i).1 hab, fun a => ⟨a ≫ inv i, ?_⟩⟩
  simp

/-- Universal maps compose. -/
lemma comp (he : IsUniversal F w e) {φ : T' ⟶ T} {A' : F.D T'} {e' : (F.pull φ).obj A ⟶ A'}
    (he' : IsUniversal F φ e') {w' : T' ⟶ W} (h : φ ≫ w = w') :
    IsUniversal F w' ((pullIso F h B).hom ≫ (F.pull φ).map e ≫ e') := fun N => by
  have h₁ : (fun g : N ⟶ B => (F.pull w').map g ≫ (pullIso F h B).hom ≫
      (F.pull φ).map e ≫ e') = (fun a => (pullIso F h N).hom ≫ a) ∘
        (fun a => (F.pull φ).map a ≫ e') ∘ fun g => (F.pull w).map g ≫ e := by
    ext g
    simp [pullIso_naturality_assoc]
  rw [h₁]
  refine Function.Bijective.comp ⟨fun a b hab => (cancel_epi _).1 hab,
    fun a => ⟨(pullIso F h N).inv ≫ a, ?_⟩⟩ ((he' _).comp (he N))
  simp

/-- Universality of a map out of a tensor product does not depend on the order of the factors. -/
lemma braid {B₁ B₂ : F.D W} {A₁ A₂ : F.D T} {e₁ : (F.pull w).obj B₁ ⟶ A₁}
    {e₂ : (F.pull w).obj B₂ ⟶ A₂} (h : IsUniversal F w (δ (F.pull w) B₁ B₂ ≫ (e₁ ⊗ₘ e₂))) :
    IsUniversal F w (δ (F.pull w) B₂ B₁ ≫ (e₂ ⊗ₘ e₁)) := by
  have h₁ := (h.iso_comp (β_ _ _).hom).comp_iso (β_ _ _).inv
  convert h₁ using 1
  rw [Functor.map_braiding]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← BraidedCategory.braiding_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- An object with a universal map is determined up to isomorphism. -/
lemma exists_iso (he : IsUniversal F w e) {B' : F.D W} {e' : (F.pull w).obj B' ⟶ A}
    (he' : IsUniversal F w e') : ∃ i : B ≅ B', (F.pull w).map i.hom ≫ e' = e := by
  obtain ⟨i, hi⟩ := (he' B).2 e
  obtain ⟨j, hj⟩ := (he B').2 e'
  dsimp at hi hj
  exact ⟨⟨i, j, he.hom_ext (by simp [hj, hi]), he'.hom_ext (by simp [hj, hi])⟩, hi⟩

end IsUniversal

/-- A universal map over an identity is an isomorphism. -/
lemma IsUniversal.isIso {W : C} {B A : F.D W} {e : (F.pull (𝟙 W)).obj B ⟶ A}
    (he : IsUniversal F (𝟙 W) e) : IsIso e := by
  have h : IsIso ((F.pullId W).inv.app B ≫ e : B ⟶ A) := by
    refine isIso_of_yoneda_map_bijective _ fun N => ?_
    have h₁ : (fun g : N ⟶ B => g ≫ (F.pullId W).inv.app B ≫ e) =
        (fun a => (F.pullId W).inv.app N ≫ a) ∘ fun g => (F.pull (𝟙 W)).map g ≫ e := by
      ext g
      exact (F.pullId W).inv.naturality_assoc g e
    rw [h₁]
    refine Function.Bijective.comp ⟨fun a b hab => (cancel_epi _).1 hab,
      fun a => ⟨(F.pullId W).hom.app N ≫ a, ?_⟩⟩ (he N)
    simp
  exact IsIso.of_isIso_comp_left ((F.pullId W).inv.app B) e

end ComplementaryLemmas.KernelConvolution
