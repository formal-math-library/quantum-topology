/-
Tests of the p₁-structure bordism category.
-/
import Canon.Bordism.P1.Category
import Canon.Lemmas.Manifold.P1Sphere
import Canon.Lemmas.FurtherNotions.P1Number.Caps

/-!
# Tests of the `p₁`-structure bordism category

Composition is gluing, and the identities are the bordisms equivalent to product cylinders.  The
exchange of the two parts of `M ⊔ M` is a morphism of order two that differs from the identity, and
its disjoint union with an identity moves the parts that it should.  The examples are the sphere
with the `p₁`-structure of its embedding in `ℝ³` and the product cylinder over it.
-/

noncomputable section

namespace BordismB.P1CategorySanity

open CategoryTheory MonoidalCategory Manifold P1Surface
open scoped Manifold ContDiff

variable {M N P M' N' : P1Surface}

/-- The morphism of a bordism. -/
abbrev mor (W : P1Cobordism M N) : M ⟶ N := P1CobordismClass.mk W

/-! ### Composition -/

/-- Two bordisms with `p₁`-structure have a gluing, and any two gluings are equivalent. -/
theorem exists_isGluing_and_equiv (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) :
    (∃ (X : P1Cobordism M P) (j₁ : W₁.bordism.carrier → X.bordism.carrier)
      (j₂ : W₂.bordism.carrier → X.bordism.carrier), W₁.IsGluing W₂ X j₁ j₂) ∧
    ∀ (X X' : P1Cobordism M P) (j₁ : W₁.bordism.carrier → X.bordism.carrier)
      (j₂ : W₂.bordism.carrier → X.bordism.carrier)
      (j₁' : W₁.bordism.carrier → X'.bordism.carrier)
      (j₂' : W₂.bordism.carrier → X'.bordism.carrier),
      W₁.IsGluing W₂ X j₁ j₂ → W₁.IsGluing W₂ X' j₁' j₂' → X.Equiv X' :=
  ⟨P1CobordismClass.exists_isGluing W₁ W₂,
    fun _ _ _ _ _ _ h h' => h.equiv_of_equiv h' (.refl W₁) (.refl W₂)⟩

/-- The composite of the morphisms of two bordisms is the morphism of `X` exactly when `X` is a
gluing of them. -/
theorem mor_comp_mor_eq_iff (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) (X : P1Cobordism M P) :
    mor W₁ ≫ mor W₂ = mor X ↔ ∃ (j₁ : W₁.bordism.carrier → X.bordism.carrier)
      (j₂ : W₂.bordism.carrier → X.bordism.carrier), W₁.IsGluing W₂ X j₁ j₂ :=
  P1CobordismClass.mk_comp_mk_eq_mk_iff

/-- Two bordisms give the same morphism exactly when they are equivalent. -/
theorem mor_eq_mor_iff (W W' : P1Cobordism M N) : mor W = mor W' ↔ W.Equiv W' :=
  P1CobordismClass.mk_eq_mk_iff

/-- A bordism represents the identity exactly when it is equivalent to the product cylinder. -/
theorem mor_eq_id_iff (W : P1Cobordism M M) :
    mor W = 𝟙 M ↔ W.Equiv (P1Cobordism.cylinder M) :=
  P1CobordismClass.mk_eq_mk_iff

/-! ### Disjoint unions -/

/-- The product of the morphisms of two bordisms is the morphism of their disjoint union. -/
theorem mor_tensorHom_mor (W : P1Cobordism M N) (W' : P1Cobordism M' N') :
    mor W ⊗ₘ mor W' = mor (W.sum W') :=
  rfl

/-- The product of two surfaces carries the `p₁`-structures of both. -/
theorem p1Structure_tensorObj (M N : P1Surface) :
    (∀ (x : M.manifold.carrier) (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)),
      (M ⊗ N).p1Structure.toFun (Sum.inl x) u = M.p1Structure.toFun x u) ∧
    ∀ (y : N.manifold.carrier) (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)),
      (M ⊗ N).p1Structure.toFun (Sum.inr y) u = N.p1Structure.toFun y u :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The exchange of the two parts of `M ⊔ M`. -/
def exchange (M : P1Surface) : M ⊗ M ⟶ M ⊗ M := P1CobordismClass.ofDiffeo (.sumComm M M)

/-- The exchange is the symmetry of the category. -/
theorem exchange_eq (M : P1Surface) : exchange M = (β_ M M).hom :=
  rfl

/-- The exchange of two parts with points is not the identity. -/
theorem exchange_ne_id (M : P1Surface) [Nonempty M.manifold.carrier] :
    exchange M ≠ 𝟙 (M ⊗ M) := fun h =>
  Hom.ofDiffeo_sumComm_ne_id M.manifold (congrArg P1CobordismClass.forget h)

/-- The exchange twice is the identity. -/
theorem exchange_comp_exchange (M : P1Surface) : exchange M ≫ exchange M = 𝟙 (M ⊗ M) :=
  SymmetricCategory.symmetry M M

/-- The exchange is not its own composite with itself. -/
theorem not_isComp_exchange (M : P1Surface) [Nonempty M.manifold.carrier] :
    ¬ P1CobordismClass.IsComp (.ofDiffeo (.sumComm M M)) (.ofDiffeo (.sumComm M M))
      (.ofDiffeo (.sumComm M M)) := by
  rintro ⟨W₁, W₂, X, j₁, j₂, h₁, h₂, hX, h⟩
  have h' := P1CobordismClass.mk_comp_mk h
  rw [h₁, h₂, hX] at h'
  exact exchange_ne_id M (h'.symm.trans (exchange_comp_exchange M))

/-- On the left of the exchange the identity of `M ⊔ M` fixes the first two of four copies of `M`. -/
theorem whiskerLeft_exchange (M : P1Surface) :
    (M ⊗ M) ◁ exchange M =
      P1CobordismClass.ofDiffeo (Diffeo.sum (.refl (M.sum M)) (.sumComm M M)) :=
  P1CobordismClass.ofDiffeo_tensor_ofDiffeo (.refl (M.sum M)) (.sumComm M M)

/-- Every surface is joined to the unit, the empty surface, in both directions: it bounds. -/
theorem nonempty_hom_unit (M : P1Surface) :
    Nonempty (𝟙_ P1Surface ⟶ M) ∧ Nonempty (M ⟶ 𝟙_ P1Surface) :=
  ⟨(FurtherNotions.P1.nonempty_p1Cobordism_of_isEmpty rfl).map P1CobordismClass.mk,
    (FurtherNotions.P1.nonempty_p1Cobordism_to_isEmpty rfl).map P1CobordismClass.mk⟩

/-! ### The sphere -/

/-- The sphere with the `p₁`-structure of its embedding in `ℝ³`. -/
def sphere : P1Surface where
  manifold := { carrier := P1Sphere.S2, orientation := sphereOrientation 2 }
  p1Structure := P1Sphere.sphere

instance : Nonempty sphere.manifold.carrier := ⟨P1Sphere.pole⟩

/-- The exchange of two spheres is an automorphism of order two. -/
theorem exchange_sphere : exchange sphere ≠ 𝟙 _ ∧ exchange sphere ≫ exchange sphere = 𝟙 _ :=
  ⟨exchange_ne_id sphere, exchange_comp_exchange sphere⟩

end BordismB.P1CategorySanity

end
