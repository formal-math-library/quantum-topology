/-
The maps of a strict symmetric monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.StrictHomomorphism

/-!
# The maps of a strict symmetric monoidal homomorphism

A symmetric monoidal homomorphism is strict (`SymmetricMonoidalHomomorphism.IsStrict`) when it is a
strict homomorphism of bicategories and its structure cells are coherence cells.  Then its maps
carry the tensor product with its comparison 2-cells, the associator, the two unitors and the
braiding to those of the target on the nose.

## Main results

In the namespace `CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.IsStrict`:

* `map_tensorHom`, `map_tensorMap₂`, `map_tensorIdIso`, `map_tensorMapComp`: the tensor product.
* `map_associator`, `map_leftUnitor`, `map_rightUnitor`, `map_braiding`: the structure 1-cells.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Bicategory

section Transport

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {X X' Y Y' : B}

/-- The transport of a 1-cell is that 1-cell. -/
theorem heq_transportHom (e : X = X') (e' : Y = Y') (x : X ⟶ Y) :
    HEq (transportHom e e' x) x := by
  subst e e'
  rfl

/-- The two 1-cells of a transport square are equal. -/
theorem IsTransportSquare.heq {x : X ⟶ Y} {y : X' ⟶ Y'} {c : X ⟶ X'} {c' : Y ⟶ Y'} {e : X = X'}
    {e' : Y = Y'} {ec : c ≅ eqToHom e} {ec' : c' ≅ eqToHom e'} {n : x ≫ c' ≅ c ≫ y}
    (h : IsTransportSquare e e' ec ec' n) : HEq y x := by
  obtain ⟨rfl, -⟩ := h
  exact heq_transportHom e e' x

/-- The transport square of a 1-cell along identities consists of unitors. -/
theorem transportSquare_rfl {x : X ⟶ Y} (h : x = transportHom rfl rfl x) :
    (whiskerLeftIso x (eqToIso rfl) ≪≫ transportSquare rfl rfl x ≪≫
      whiskerRightIso (eqToIso rfl).symm _ ≪≫ whiskerLeftIso (𝟙 X) (eqToIso h.symm)).hom =
        (ρ_ x).hom ≫ (λ_ x).inv := by
  change x ◁ 𝟙 (𝟙 Y) ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ 𝟙 (𝟙 X) ▷ x ≫ 𝟙 X ◁ 𝟙 x = _
  simp

/-- 2-cells that commute with two transport squares are equal. -/
theorem IsTransportSquare.heq₂ {x x₁ : X ⟶ Y} {y y₁ : X' ⟶ Y'} {c : X ⟶ X'} {c' : Y ⟶ Y'}
    {e : X = X'} {e' : Y = Y'} {hc : c = eqToHom e} {hc' : c' = eqToHom e'} {n : x ≫ c' ≅ c ≫ y}
    {n₁ : x₁ ≫ c' ≅ c ≫ y₁} (h : IsTransportSquare e e' (eqToIso hc) (eqToIso hc') n)
    (h₁ : IsTransportSquare e e' (eqToIso hc) (eqToIso hc') n₁) {θ : x ⟶ x₁} {θ' : y ⟶ y₁}
    (hθ : θ ▷ c' ≫ n₁.hom = n.hom ≫ c ◁ θ') : HEq θ' θ := by
  subst e e' hc hc'
  obtain ⟨hy, hn⟩ := h
  obtain ⟨hy₁, hn₁⟩ := h₁
  have e₁ : y = x := hy
  have e₂ : y₁ = x₁ := hy₁
  subst e₁ e₂
  have e₁ : n.hom = (ρ_ y).hom ≫ (λ_ y).inv := (congrArg Iso.hom hn).trans (transportSquare_rfl hy)
  have e₂ : n₁.hom = (ρ_ y₁).hom ≫ (λ_ y₁).inv :=
    (congrArg Iso.hom hn₁).trans (transportSquare_rfl hy₁)
  rw [e₁, e₂] at hθ
  refine heq_of_eq ?_
  simpa using hθ.symm

/-- The unitors at an equality are a transport square of identities. -/
theorem isTransportSquare_id {c : X ⟶ X'} {e : X = X'} (hc : c = eqToHom e) :
    IsTransportSquare e e (eqToIso hc) (eqToIso hc) (λ_ c ≪≫ (ρ_ c).symm) := by
  subst e hc
  refine ⟨rfl, Iso.ext ?_⟩
  change (λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv =
    𝟙 X ◁ 𝟙 (𝟙 X) ≫ ((ρ_ (𝟙 X)).hom ≫ (λ_ (𝟙 X)).inv) ≫ 𝟙 (𝟙 X) ▷ 𝟙 X ≫ 𝟙 X ◁ 𝟙 (𝟙 X)
  simp [unitors_equal, unitors_inv_equal]

/-- The composite of two transport squares is a transport square. -/
theorem IsTransportSquare.comp {Z Z' : B} {x : X ⟶ Y} {y : X' ⟶ Y'} {x₁ : Y ⟶ Z} {y₁ : Y' ⟶ Z'}
    {c : X ⟶ X'} {c' : Y ⟶ Y'} {c'' : Z ⟶ Z'} {e : X = X'} {e' : Y = Y'} {e'' : Z = Z'}
    {hc : c = eqToHom e} {hc' : c' = eqToHom e'} {hc'' : c'' = eqToHom e''} {n : x ≫ c' ≅ c ≫ y}
    {n₁ : x₁ ≫ c'' ≅ c' ≫ y₁} (h : IsTransportSquare e e' (eqToIso hc) (eqToIso hc') n)
    (h₁ : IsTransportSquare e' e'' (eqToIso hc') (eqToIso hc'') n₁) :
    IsTransportSquare e e'' (eqToIso hc) (eqToIso hc'') (α_ x x₁ c'' ≪≫ whiskerLeftIso x n₁ ≪≫
      (α_ x c' y₁).symm ≪≫ whiskerRightIso n y₁ ≪≫ α_ c y y₁) := by
  subst e e' e'' hc hc' hc''
  obtain ⟨hy, hn⟩ := h
  obtain ⟨hy₁, hn₁⟩ := h₁
  have e₁ : y = x := hy
  have e₂ : y₁ = x₁ := hy₁
  subst e₁ e₂
  refine ⟨rfl, Iso.ext ?_⟩
  have e₁ : n.hom = (ρ_ y).hom ≫ (λ_ y).inv := (congrArg Iso.hom hn).trans (transportSquare_rfl hy)
  have e₂ : n₁.hom = (ρ_ y₁).hom ≫ (λ_ y₁).inv :=
    (congrArg Iso.hom hn₁).trans (transportSquare_rfl hy₁)
  refine Eq.trans ?_ (transportSquare_rfl rfl).symm
  change (α_ _ _ _).hom ≫ y ◁ n₁.hom ≫ (α_ _ _ _).inv ≫ n.hom ▷ y₁ ≫ (α_ _ _ _).hom = _
  rw [e₁, e₂]
  bicategory

/-- Equalities are taken to equalities. -/
theorem heq_map₂_eqToHom_comp (T : B × B ⥤ᵖ B) {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (hf : f = f')
    (hg : g = g') {z : T.obj (X, Y) ⟶ T.obj (X', Y')} (θ : T.map (f' ×ₘ g') ⟶ z) :
    HEq (T.map₂ (eqToHom hf ×ₘ eqToHom hg : (f ×ₘ g) ⟶ (f' ×ₘ g')) ≫ θ) θ := by
  subst hf hg
  exact heq_of_eq ((congrArg (· ≫ θ) (T.map₂_id (f ×ₘ g))).trans (Category.id_comp θ))

end Transport

namespace SymmetricMonoidalHomomorphism.IsStrict

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {H : SymmetricMonoidalHomomorphism M N} (h : H.IsStrict)

include h

/-- A strict homomorphism preserves the tensor product of 1-cells on the nose. -/
theorem map_tensorHom {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (H.map (M.monoidal.tensorHom f g)) (N.monoidal.tensorHom (H.map f) (H.map g)) :=
  (h.χ_naturality f g).heq

/-- A strict homomorphism preserves the tensor product of 2-cells on the nose. -/
theorem map_tensorMap₂ {a a' b b' : M} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') :
    HEq (H.map₂ (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))))
      (N.monoidal.tensor.map₂ (H.map₂ η ×ₘ H.map₂ θ : (H.map f ×ₘ H.map g) ⟶ _)) :=
  (h.χ_naturality f g).heq₂ (h.χ_naturality f' g')
    (H.χ.hom.naturality_naturality (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ))

/-- A strict homomorphism preserves the comparison of tensor products of identities. -/
theorem map_tensorIdIso (a b : M) : HEq (H.map₂ (M.monoidal.tensorIdIso a b).hom)
    (N.monoidal.tensorIdIso (H.obj a) (H.obj b)).hom := by
  have key : HEq (H.map₂ (M.monoidal.tensorIdIso a b).hom ≫ (H.mapId _).hom)
      (N.monoidal.tensor.map₂ ((H.mapId a).hom ×ₘ (H.mapId b).hom :
          (H.map (𝟙 a) ×ₘ H.map (𝟙 b)) ⟶ (𝟙 (H.obj a) ×ₘ 𝟙 (H.obj b))) ≫
        (N.monoidal.tensorIdIso (H.obj a) (H.obj b)).hom) :=
    (h.χ_naturality (𝟙 a) (𝟙 b)).heq₂ (isTransportSquare_id (h.χ_app a b))
      (H.χ.hom.naturality_id (a, b)).symm
  obtain ⟨h₁, e₁⟩ := h.mapId_eq a
  obtain ⟨h₂, e₂⟩ := h.mapId_eq b
  obtain ⟨h₃, e₃⟩ := h.mapId_eq (M.monoidal.tensorObj a b)
  rw [e₁, e₂, e₃] at key
  exact ((comp_eqToHom_heq _ h₃).symm.trans key).trans (heq_map₂_eqToHom_comp _ h₁ h₂ _)

/-- A strict homomorphism preserves the comparison of tensor products of composites. -/
theorem map_tensorMapComp {a a' a'' b b' b'' : M} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') :
    HEq (H.map₂ (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom)
      (N.monoidal.tensor.mapComp (H.map f ×ₘ H.map g) (H.map f' ×ₘ H.map g')).hom := by
  have key : HEq (H.map₂ (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫
        (H.mapComp _ _).hom)
      (N.monoidal.tensor.map₂ ((H.mapComp f f').hom ×ₘ (H.mapComp g g').hom :
          (H.map (f ≫ f') ×ₘ H.map (g ≫ g')) ⟶
            ((H.map f ≫ H.map f') ×ₘ (H.map g ≫ H.map g'))) ≫
        (N.monoidal.tensor.mapComp (H.map f ×ₘ H.map g) (H.map f' ×ₘ H.map g')).hom) :=
    (h.χ_naturality (f ≫ f') (g ≫ g')).heq₂
      ((h.χ_naturality f g).comp (h.χ_naturality f' g'))
      (H.χ.hom.naturality_comp (f ×ₘ g) (f' ×ₘ g')).symm
  obtain ⟨h₁, e₁⟩ := h.mapComp_eq f f'
  obtain ⟨h₂, e₂⟩ := h.mapComp_eq g g'
  obtain ⟨h₃, e₃⟩ := h.mapComp_eq (M.monoidal.tensorHom f g) (M.monoidal.tensorHom f' g')
  rw [e₁, e₂, e₃] at key
  exact ((comp_eqToHom_heq _ h₃).symm.trans key).trans (heq_map₂_eqToHom_comp _ h₁ h₂ _)

/-- A strict homomorphism preserves the associator on the nose. -/
theorem map_associator (a b c : M) : HEq (H.map (M.monoidal.assocApp a b c))
    (N.monoidal.assocApp (H.obj a) (H.obj b) (H.obj c)) :=
  (h.ω_eq a b c).heq

/-- A strict homomorphism preserves the left unitor on the nose. -/
theorem map_leftUnitor (a : M) : HEq (H.map (M.monoidal.tensorUnit.lApp a))
    (N.monoidal.tensorUnit.lApp (H.obj a)) :=
  (h.γ_eq a).heq

/-- A strict homomorphism preserves the right unitor on the nose. -/
theorem map_rightUnitor (a : M) : HEq (H.map (M.monoidal.tensorUnit.rApp a))
    (N.monoidal.tensorUnit.rApp (H.obj a)) :=
  (h.δ_eq a).heq

/-- A strict homomorphism preserves the braiding on the nose. -/
theorem map_braiding (a b : M) : HEq (H.map (M.symmetric.braiding.bApp a b))
    (N.symmetric.braiding.bApp (H.obj a) (H.obj b)) :=
  (h.u_eq a b).heq

end SymmetricMonoidalHomomorphism.IsStrict

end CategoryTheory.Bicategory
