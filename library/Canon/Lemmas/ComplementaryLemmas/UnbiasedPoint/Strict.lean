/-
The constant homomorphism at the unit is strict.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.UnitHom
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.UnitWords

/-!
# The constant homomorphism at the unit is strict

All operations of an unbiased semistrict symmetric monoidal 2-category are identities at words of
units if `X^e` is one on the empty word, so the constant homomorphism at the unit preserves them.
From a point it is the only strict homomorphism.

* `ComplementaryLemmas.UnbiasedPoint.unitHom_isStrict`: the homomorphism is strict.
* `ComplementaryLemmas.UnbiasedPoint.unitHom_braid`, `unitHom_braidNat`, `unitHom_X`, `unitHom_Xe`,
  `unitHom_blockIso`: it preserves the unbiased operations.
* `ComplementaryLemmas.UnbiasedPoint.eq_unitHom_of_isStrict`: it is unique.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedPoint

section Transport

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {X X' Y Y' : M}

instance (e : X = X') (e' : Y = Y') (x : X ⟶ Y) [hx : IsId₁ x] : IsId₁ (transportHom e e' x) := by
  subst e e'
  exact hx

instance (e : X = X') (e' : Y = Y') (x : X ⟶ Y) : IsId₂ (transportSquare e e' x).hom := by
  subst e e'
  exact inferInstanceAs (IsId₂ (idNat x).hom)

instance {a b c : M} (h : a = b) (h' : b = c) : IsId₂ (eqToHomTransIso h h').hom := by
  subst h h'
  exact inferInstanceAs (IsId₂ (λ_ _).symm.hom)

/-- A square of identities is a transport square. -/
theorem isTransportSquare_of_isId {x : X ⟶ Y} {y : X' ⟶ Y'} {c : X ⟶ X'} {c' : Y ⟶ Y'}
    (e : X = X') (e' : Y = Y') (ec : c ≅ eqToHom e) (ec' : c' ≅ eqToHom e') (n : x ≫ c' ≅ c ≫ y)
    [IsId₁ x] [IsId₁ y] [IsId₂ ec.hom] [IsId₂ ec'.hom] [IsId₂ n.hom] :
    IsTransportSquare e e' ec ec' n :=
  ⟨IsId₁.eq _ _, Iso.ext (IsId₂.eq _ _)⟩

end Transport

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w, v, u}} [Bicategory.Strict N.carrier]

instance [IsGray N] {a b : N.carrier} (h : a = b) (c : N.carrier) :
    IsId₂ (N.monoidal.tensorEqToHomLeft h c).hom := by
  subst h
  exact inferInstanceAs (IsId₂ (N.monoidal.tensorIdIso _ _).hom)

instance [IsGray N] {a b : N.carrier} (h : a = b) (c : N.carrier) :
    IsId₂ (N.monoidal.tensorEqToHomRight c h).hom := by
  subst h
  exact inferInstanceAs (IsId₂ (N.monoidal.tensorIdIso _ _).hom)

variable [HasStrictUnit N]

variable (M N) in
set_option backward.isDefEq.respectTransparency false in
/-- The constant homomorphism at the unit is strict. -/
theorem unitHom_isStrict : (unitHom M N).IsStrict where
  mapId_eq _ := ⟨rfl, rfl⟩
  mapComp_eq _ _ := ⟨IsId₁.eq _ _, Iso.ext (IsId₂.eq _ _)⟩
  tensor_obj A B := unitFunctor_tensor M N (A, B)
  χ_app _ _ := rfl
  χ_naturality _ _ := isTransportSquare_of_isId _ _ _ _ _
  unit_obj := rfl
  ι_hom := rfl
  u_eq _ _ := isTransportSquare_of_isId _ _ _ _ _
  ω_eq _ _ _ := isTransportSquare_of_isId _ _ _ _ _
  γ_eq _ := isTransportSquare_of_isId _ _ _ _ _
  δ_eq _ := isTransportSquare_of_isId _ _ _ _ _

section Operations

variable (E : UnbiasedSemistrictSymmetricMonoidal N.monoidal.toTensorAssociator
  N.monoidal.pentagonator N.monoidal.twoUnitors) {n : ℕ} {A B : M.carrier} {f g : A ⟶ B}

set_option backward.isDefEq.respectTransparency false in
/-- The value of every 1-cell is `β^σ` at the words of units. -/
theorem unitHom_braid (σ : Equiv.Perm (Fin n)) (f : A ⟶ B) :
    (unitHom M N).map f ≍ E.braid σ (unitWord N n) :=
  IsId₁.heq (tensorPow_unitWord N n).symm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The value of every 2-cell is the naturality cell of `β^σ` at identities of units. -/
theorem unitHom_braidNat (σ : Equiv.Perm (Fin n)) (θ : f ⟶ g) :
    (unitHom M N).map₂ θ ≍ (E.braidNat σ fun i => 𝟙 (unitWord N n i)).hom :=
  IsId₂.heq (tensorPow_unitWord N n).symm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The value of every 2-cell is `X^{σ,σ'}` at the words of units. -/
theorem unitHom_X [UnbiasedStrings.IsNormal E] (σ σ' : Equiv.Perm (Fin n)) (θ : f ⟶ g) :
    (unitHom M N).map₂ θ ≍ (E.X σ σ' (unitWord N n)).hom :=
  IsId₂.heq (tensorPow_unitWord N n).symm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The value of every 2-cell is `X^e` at the words of units. -/
theorem unitHom_Xe [UnbiasedStrings.IsNormal E] (θ : f ⟶ g) :
    (unitHom M N).map₂ θ ≍ (E.Xe (unitWord N n)).hom :=
  IsId₂.heq (tensorPow_unitWord N n).symm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The value of every 2-cell is `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` at words of units. -/
theorem unitHom_blockIso [UnbiasedStrings.IsNormal E] (m : Fin n → ℕ)
    (τ : ∀ i, Equiv.Perm (Fin (m i))) {c : tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        (fun i => tensorPow _ N.monoidal.tensorUnit (unitWord N (m i))) ⟶
      tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        (fun i => tensorPow _ N.monoidal.tensorUnit (unitWord N (m i) ∘ τ i))}
    (hc : c ≍ E.braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord fun i => unitWord N (m i)))
    (θ : f ⟶ g) :
    (unitHom M N).map₂ θ ≍ (E.blockIso m τ (fun i => unitWord N (m i)) hc).hom := by
  have := isId_blockIso E m τ hc
  exact IsId₂.heq (tensorPow_unitWords N m).symm _ _

end Operations

/-- A strict homomorphism from a point is the constant one at the unit. -/
theorem eq_unitHom_of_isStrict [Subsingleton M.carrier]
    [∀ A B : M.carrier, Subsingleton (A ⟶ B)]
    [∀ (A B : M.carrier) (f g : A ⟶ B), Subsingleton (f ⟶ g)]
    (H : SymmetricMonoidalHomomorphismData M.symmetric N.symmetric) (hH : H.IsStrict) :
    (∀ A, H.obj A = (unitHom M N).obj A) ∧
      (∀ {A B : M.carrier} (f : A ⟶ B), H.map f ≍ (unitHom M N).map f) ∧
      ∀ {A B : M.carrier} {f g : A ⟶ B} (θ : f ⟶ g), H.map₂ θ ≍ (unitHom M N).map₂ θ := by
  have h₀ (A : M.carrier) : H.obj A = (unitHom M N).obj A := by
    obtain rfl := Subsingleton.elim M.monoidal.tensorUnit.unit A
    exact hH.unit_obj.symm
  have h₁ {A B : M.carrier} (f : A ⟶ B) : IsId₁ (H.map f) := by
    obtain rfl := Subsingleton.elim A B
    obtain rfl := Subsingleton.elim (𝟙 A) f
    exact ⟨rfl, (hH.mapId_eq A).choose⟩
  refine ⟨h₀, fun {A B} f => IsId₁.heq (h₀ A) _ _, fun {A B f g} θ => ?_⟩
  obtain rfl := Subsingleton.elim f g
  obtain rfl := Subsingleton.elim (𝟙 f) θ
  have : IsId₂ (H.map₂ (𝟙 f)) := ⟨rfl, H.map₂_id f⟩
  exact IsId₂.heq (h₀ A) _ _

end ComplementaryLemmas.UnbiasedPoint
