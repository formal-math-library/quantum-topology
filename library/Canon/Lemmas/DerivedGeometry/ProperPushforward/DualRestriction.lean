import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalDuality

/-!
# Relative duality after a monoidal functor

An isomorphism `Y ⊗ D' ≅ Q`, for `Q` with dual `D'`, that carries the transpose of `τ : Q ⟶ Y` to
a map `u : 1 ⟶ Q` is preserved by every monoidal functor `F`, and then says that the maps
`c ⊗ F Q ⟶ F Y` are, naturally in `c`, the maps `c ⟶ F Q`, with `F τ` corresponding to `F u`.
Applied to restriction to the diagonal and evaluation at an affine point this reads the
dualising object off the self-intersection of the diagonal.

## Main results

* `ProperPushforward.exists_natural_equiv_of_dual`: the bijections.
-/

noncomputable section

namespace ProperPushforward

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T] {M : Type u₂} [Category.{v₂} M]
  [MonoidalCategory M] (F : T ⥤ M) [F.Monoidal] {Q D' Y : T}

/-- The transpose of a map out of the unit tensor `Q`. -/
theorem tensorRightHomEquiv_leftUnitor {C : Type*} [Category* C] [MonoidalCategory C] {Q D' Y : C}
    [ExactPairing Q D'] (τ : Q ⟶ Y) :
    tensorRightHomEquiv (𝟙_ C) Q D' Y ((λ_ Q).hom ≫ τ) = η_ Q D' ≫ τ ▷ D' := by
  simp [tensorRightHomEquiv, unitors_equal]

/-- A monoidal functor carries transposes to transposes. -/
theorem map_tensorRightHomEquiv [ExactPairing Q D'] (τ : Q ⟶ Y) :
    let _ := Functor.Monoidal.mapExactPairing F Q D'
    ε F ≫ F.map (tensorRightHomEquiv (𝟙_ T) Q D' Y ((λ_ Q).hom ≫ τ)) ≫ δ F Y D' =
      tensorRightHomEquiv (𝟙_ M) (F.obj Q) (F.obj D') (F.obj Y) ((λ_ _).hom ≫ F.map τ) := by
  let hpair : ExactPairing (F.obj Q) (F.obj D') := Functor.Monoidal.mapExactPairing F Q D'
  have hη : η_ (F.obj Q) (F.obj D') = ε F ≫ F.map (η_ Q D') ≫ δ F Q D' := rfl
  intro _
  rw [tensorRightHomEquiv_leftUnitor, tensorRightHomEquiv_leftUnitor]
  erw [hη]
  rw [F.map_comp]
  simp

/-- **Duality after a monoidal functor.** -/
theorem exists_natural_equiv_of_dual [ExactPairing Q D'] (τ : Q ⟶ Y) (u : 𝟙_ T ⟶ Q)
    (ψ : Y ⊗ D' ≅ Q)
    (hψ : tensorRightHomEquiv (𝟙_ T) Q D' Y ((λ_ Q).hom ≫ τ) ≫ ψ.hom = u) :
    ∃ Φ : ∀ c : M, (c ⊗ F.obj Q ⟶ F.obj Y) ≃ (c ⟶ F.obj Q),
      (∀ {c c' : M} (f : c' ⟶ c) (g : c ⊗ F.obj Q ⟶ F.obj Y),
        Φ c' (f ▷ F.obj Q ≫ g) = f ≫ Φ c g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map τ) = ε F ≫ F.map u := by
  let hpair : ExactPairing (F.obj Q) (F.obj D') := Functor.Monoidal.mapExactPairing F Q D'
  refine ⟨fun c => (tensorRightHomEquiv c (F.obj Q) (F.obj D') (F.obj Y)).trans
    (((Functor.Monoidal.μIso F Y D') ≪≫ F.mapIso ψ).homToEquiv), fun {c c'} f g => ?_, ?_⟩
  · have h := tensorRightHomEquiv_symm_naturality (Y := F.obj Q) (Y' := F.obj D')
      (Z := F.obj Y) f (tensorRightHomEquiv c (F.obj Q) (F.obj D') (F.obj Y) g)
    rw [Equiv.symm_apply_apply] at h
    simp only [Equiv.trans_apply, Iso.homToEquiv_apply]
    rw [← h, Equiv.apply_symm_apply, Category.assoc]
  · simp only [Equiv.trans_apply, Iso.homToEquiv_apply, Iso.trans_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom]
    rw [← map_tensorRightHomEquiv F τ, ← hψ]
    simp

end ProperPushforward

end
