/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Kernel

/-!
# The spaces of the trivial theory

The transfer map of the identity between two copies of one marking is idempotent.  Its image, read
in the coordinates of an enumeration of the colourings to stay in the small universe, is the space
of an object, and the transfer maps between these images form a functor.

## Main results

* `DefectTQFT.exists_functor_of_transfer`: the functor with its embeddings for all markings.
-/

open CategoryTheory LinearMap

noncomputable section

universe u v

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- An idempotent map of functions on a finite set splits through a module in the universe of the
scalars. -/
theorem exists_splitting {α : Type v} [Finite α] {p : (α → k) →ₗ[k] (α → k)} (hp : p ∘ₗ p = p) :
    ∃ (V : Submodule k (Fin (Nat.card α) → k)) (j : V →ₗ[k] (α → k)) (r : (α → k) →ₗ[k] V),
      j ∘ₗ r = p ∧ r ∘ₗ j = LinearMap.id := by
  set Φ : (α → k) ≃ₗ[k] (Fin (Nat.card α) → k) :=
    LinearEquiv.funCongrLeft k k (Finite.equivFin α).symm
  set f := Φ.toLinearMap ∘ₗ p
  refine ⟨LinearMap.range f, Φ.symm.toLinearMap ∘ₗ (LinearMap.range f).subtype, f.rangeRestrict,
    LinearMap.ext fun g => Φ.symm_apply_apply (p g), LinearMap.ext ?_⟩
  rintro ⟨_, g, rfl⟩
  refine Subtype.ext (congrArg Φ ?_)
  show p (Φ.symm (Φ (p g))) = p g
  rw [Φ.symm_apply_apply]
  exact LinearMap.congr_fun hp g

/-- **The spaces are the images of the identities, and the transfer maps act on them.** -/
theorem exists_functor_of_transfer {K : TransferMaps k} (hK : IsStateSumTransfer K)
    (hmark : ∀ X : DefectObj (trivialRTData k), Nonempty (ObjectMarking X.complex)) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k)
      (ι : ∀ X : DefectObj (trivialRTData k),
        ObjectMarking X.complex → (Z.obj X →ₗ[k] (ObjectColouring X.complex → k))),
      (∀ X μ, Function.Injective (ι X μ)) ∧
      (∀ X μ, LinearMap.range (ι X μ) = LinearMap.range (K X X (𝟙 X) μ μ)) ∧
      ∀ (X Y : DefectObj (trivialRTData k)) (φ : X ⟶ Y) (μ : ObjectMarking X.complex)
        (ν : ObjectMarking Y.complex) (z : Z.obj X),
        ι Y ν ((Z.map φ).hom z) = K X Y φ μ ν (ι X μ z) := by
  let m : ∀ X : DefectObj (trivialRTData k), ObjectMarking X.complex := fun X => (hmark X).some
  have comp : ∀ {X Y W : DefectObj (trivialRTData k)} (φ : X ⟶ Y) (ψ : Y ⟶ W) μ ν π g,
      K Y W ψ ν π (K X Y φ μ ν g) = K X W (φ ≫ ψ) μ π g := fun φ ψ μ ν π g =>
    (LinearMap.congr_fun (hK.map_comp _ _ _ φ ψ μ ν π) g).symm
  have fin : ∀ M : StratifiedComplex (trivialRTLabel k) 1, Finite (ObjectColouring M) :=
    fun M => inferInstance
  have : ∀ X : DefectObj (trivialRTData k), Finite (ObjectColouring X.complex) := fun X => fin _
  choose V j r hjr hrj using fun X : DefectObj (trivialRTData k) =>
    exists_splitting (p := K X X (𝟙 X) (m X) (m X)) (LinearMap.ext fun g => by
      rw [LinearMap.comp_apply, comp, Category.id_comp])
  have hjr' : ∀ X g, j X (r X g) = K X X (𝟙 X) (m X) (m X) g := fun X g =>
    LinearMap.congr_fun (hjr X) g
  have hrj' : ∀ X z, r X (j X z) = z := fun X z => LinearMap.congr_fun (hrj X) z
  have hfix : ∀ X z, K X X (𝟙 X) (m X) (m X) (j X z) = j X z := fun X z => by
    rw [← hjr', hrj']
  let Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k :=
    { obj := fun X => ModuleCat.of k (V X)
      map := fun {X Y} φ => ModuleCat.ofHom (r Y ∘ₗ K X Y φ (m X) (m Y) ∘ₗ j X)
      map_id := fun X => ModuleCat.hom_ext <| LinearMap.ext fun z =>
        (congrArg (r X) (hfix X z)).trans (hrj' X z)
      map_comp := fun {X Y W} φ ψ => ModuleCat.hom_ext <| LinearMap.ext fun z => by
        show r W (K X W (φ ≫ ψ) (m X) (m W) (j X z)) =
          r W (K Y W ψ (m Y) (m W) (j Y (r Y (K X Y φ (m X) (m Y) (j X z)))))
        rw [hjr', comp φ (𝟙 Y), Category.comp_id, comp] }
  refine ⟨Z, fun X μ => K X X (𝟙 X) (m X) μ ∘ₗ j X, fun X μ => ?_, fun X μ => ?_,
    fun X Y φ μ ν z => ?_⟩
  · intro z z' e
    refine (hrj' X z).symm.trans ((congrArg (r X) ?_).trans (hrj' X z'))
    have e' := congrArg (K X X (𝟙 X) μ (m X)) e
    simp only [LinearMap.comp_apply, comp, Category.id_comp, hfix] at e'
    exact e'
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨K X X (𝟙 X) (m X) μ (j X z), ?_⟩
      rw [LinearMap.comp_apply, comp, Category.id_comp]
    · rintro _ ⟨g, rfl⟩
      refine ⟨r X (K X X (𝟙 X) μ (m X) g), ?_⟩
      rw [LinearMap.comp_apply, hjr', comp, comp, Category.id_comp, Category.id_comp]
  · show K Y Y (𝟙 Y) (m Y) ν (j Y (r Y (K X Y φ (m X) (m Y) (j X z)))) =
      K X Y φ μ ν (K X X (𝟙 X) (m X) μ (j X z))
    rw [hjr', comp φ (𝟙 Y), Category.comp_id, comp φ (𝟙 Y), Category.comp_id, comp,
      Category.id_comp]

end DefectTQFT

end
