/-
Twists and objects of generic degree in relative modular categories.
-/
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.RelativeModular

/-!
# Twists and objects of generic degree in relative modular categories

In a relative modular category the objects of a generic degree are projective, because they are
sums of simple ones, and the projective objects lie in every ideal that has one of these simple
objects.  The ribbon structure gives an object and its dual the same scalar as twist, and the twist
of `V ⊗ σ t` is the one of `V` times the value of the pairing at the degree of `V` and `t`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace RelativeModular.IsDeRenziRelativeModular

universe w₂ w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {G : Type w₁} [AddCommGroup G] {Z : Type w₂} [AddCommGroup Z]
  {θ : 𝟭 C ≅ 𝟭 C} {𝒞 : G → ObjectProperty C} {X : Set G} {σ : Z → C}

/-- Every object of a generic degree is projective. -/
theorem projective_of_notMem (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {g : G} (hg : g ∉ X) {V : C}
    (hV : 𝒞 g V) : Projective V := by
  obtain ⟨n, W, b, rfl, ⟨hb⟩, hW⟩ := (h.generic_semisimple g hg).1 V hV
  obtain ⟨t, m, S, hS, ζ, ht, -, -, h1, -, -⟩ := h.exists_trace
  have hP : ∀ i, Projective (W i) := fun i => by
    obtain ⟨j, ⟨z, ⟨e⟩⟩, -⟩ := (h1 g hg).2 (W i) (hW i).1 (hW i).2
    exact Projective.of_iso e.symm (ht.2.1.2 (S g j) (σ z) (hS g j)).2
  refine ⟨fun f e _ => ⟨∑ i, b.π i ≫ Projective.factorThru (b.ι i ≫ f) e, ?_⟩⟩
  simp only [Preadditive.sum_comp, Category.assoc, Projective.factorThru_comp]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  rw [IsBilimit.total hb, Category.id_comp]

/-- The projective objects are the smallest ideal with a given simple object of generic degree, so
a trace on any ideal with such objects restricts to one on the projective objects. -/
theorem isProjective_le_iff (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {A : ObjectProperty C}
    (hA : ModifiedTrace.IsIdeal A) {g : G} (hg : g ∉ X) {V : C} (hV : 𝒞 g V)
    (hs : ModifiedTrace.IsSimple k V) : isProjective C ≤ A ↔ A V := by
  refine ⟨fun hle => hle V (h.projective_of_notMem hg hV), fun hVA P hP => ?_⟩
  have := hA.1
  obtain ⟨t, n, S, hS, ζ, -, -, -, h1, -, -⟩ := h.exists_trace
  obtain ⟨i, ⟨z, ⟨e⟩⟩, -⟩ := (h1 g hg).2 V hV hs
  obtain ⟨M⟩ := h.monoidal
  have e₀ : σ (-z) ⊗ σ z ≅ 𝟙_ C := by
    have a := Functor.Monoidal.μIso (Discrete.functor σ) ⟨-z⟩ ⟨z⟩
    have b := Functor.Monoidal.εIso (Discrete.functor σ)
    exact a ≪≫ (Discrete.functor σ).mapIso (eqToIso (by
      change (⟨-z + z⟩ : Discrete Z) = ⟨0⟩
      rw [neg_add_cancel])) ≪≫ b.symm
  have hSA : A (S g i) := A.prop_of_retract
    (Iso.retract ((λ_ _).symm ≪≫ whiskerRightIso e₀.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ e.symm)) (hA.2 V (σ (-z)) hVA).2
  have hε : Epi (ε_ (S g i) (S g i)ᘁ) := ((h1 g hg).1 i).2.2.1
  have hP' : Projective P := hP
  have he : Epi (ε_ (S g i) (S g i)ᘁ ▷ P) := by
    have := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction P Pᘁ)
    exact (tensorRight P).map_epi (ε_ (S g i) (S g i)ᘁ)
  have he' : Epi (ε_ (S g i) (S g i)ᘁ ▷ P ≫ (λ_ P).hom) := epi_comp _ _
  exact A.prop_of_retract
    ⟨Projective.factorThru (𝟙 P) (ε_ (S g i) (S g i)ᘁ ▷ P ≫ (λ_ P).hom), _,
      Projective.factorThru_comp _ _⟩ (hA.2 _ P (hA.2 (S g i) (S g i)ᘁ hSA).2).1

/-- An object whose twist is a scalar has a dual with the same scalar as twist. -/
theorem twist_rightDual (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {V : C} {c : k}
    (hV : θ.hom.app V = c • 𝟙 V) : θ.hom.app Vᘁ = c • 𝟙 (Vᘁ : C) :=
  (h.ribbon.2 V).symm.trans
    ((congrArg rightAdjointMate hV).trans (TensorCat.rightAdjointMate_smul_id k c V))

/-- Tensoring with `σ t` multiplies the twist of an object of degree `g` by the value `ψ (g, t)` of
the pairing. -/
theorem exists_twist_tensor_sigma (h : IsDeRenziRelativeModular k θ 𝒞 X σ) :
    ∃ ψ : G → Z → kˣ, (∀ g g' t, ψ (g + g') t = ψ g t * ψ g' t) ∧
      (∀ g s t, ψ g (s + t) = ψ g s * ψ g t) ∧
      ∀ (g : G) (V : C), 𝒞 g V → ∀ t : Z,
        θ.hom.app (V ⊗ σ t) = (ψ g t : k) • (θ.hom.app V ▷ σ t) := by
  obtain ⟨ψ, h1, h2, h3⟩ := h.exists_pairing
  refine ⟨ψ, h1, h2, fun g V hV t => ?_⟩
  rw [h.ribbon.1, ← Category.assoc, h3 g V hV t, Linear.smul_comp, Category.id_comp,
    h.sigma_twist, tensorHom_id]

end RelativeModular.IsDeRenziRelativeModular
