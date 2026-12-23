import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection

/-!
# Morphisms out of a tensor product of modules on a scheme

A morphism out of a tensor product of modules is a family of bilinear maps on sections,
compatible with restriction.

## Main results

* `Scheme.Modules.tensorDesc_tensorProductSection`: the values of `tensorDesc`.
* `Scheme.Modules.tensor_hom_ext`: morphisms are determined by their values on pure tensors.
* `Scheme.Modules.tensorMap_tensorProductSection`: the functoriality of pure tensors.
* `Scheme.Modules.isIso_of_bijective_app_affine`: bijectivity on small affine opens gives
  an isomorphism.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The unit of sheafification of modules is natural on sections. -/
lemma map_sheafificationSection {P Q : X.PresheafOfModules} (f : P ⟶ Q) (U : X.Opens)
    (x : P.presheaf.obj (op U)) :
    Hom.app (M := sheafificationModules P) (N := sheafificationModules Q)
        ((_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) U
        (sheafificationSection P U x) = sheafificationSection Q U (f.app (op U) x) :=
  (congr(($((_root_.PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).unit.naturality f)).app (op U) x)).symm

variable {M M' N N' T : X.Modules}

/-- Pure tensors are carried to pure tensors by a tensor product of maps. -/
lemma tensorMap_tensorProductSection (φ : M ⟶ M') (ψ : N ⟶ N') (U : X.Opens) (m : Γ(M, U))
    (n : Γ(N, U)) :
    (tensorMap φ ψ).app U (tensorProductSection M N U (m ⊗ₜ n)) =
      tensorProductSection M' N' U (φ.app U m ⊗ₜ ψ.app U n) :=
  map_sheafificationSection (P := tensorPresheaf M N) (Q := tensorPresheaf M' N') _ U (m ⊗ₜ n)

/-- Morphisms out of a tensor product agree if they do on pure tensors. -/
lemma tensor_hom_ext {f g : tensorObj M N ⟶ T}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      f.app U (tensorProductSection M N U (m ⊗ₜ n)) =
        g.app U (tensorProductSection M N U (m ⊗ₜ n))) : f = g := by
  refine ((_root_.PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).homEquiv (tensorPresheaf M N) T).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine _root_.PresheafOfModules.hom_ext fun U ↦ ?_
  exact ModuleCat.MonoidalCategory.tensor_ext fun m n ↦ h U.unop m n

/-- The morphism out of a tensor product given by bilinear maps sends pure tensors to their
values. -/
lemma tensorDesc_tensorProductSection
    (b : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(T, U))
    (hb : ∀ (U V : X.Opens) (h : V ≤ U) m n,
      sectionRes T h (b U m n) = b V (sectionRes M h m) (sectionRes N h n))
    (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorDesc b hb).app U (tensorProductSection M N U (m ⊗ₜ n)) = b U m n := by
  have key : ∀ (P : X.PresheafOfModules) (φ : P ⟶ T.val) (x : P.presheaf.obj (op U)),
      (sheafifyLift φ).app U (sheafificationSection P U x) = φ.app (op U) x := by
    intro P φ x
    have h : (_root_.PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.obj)).homEquiv P T (sheafifyLift φ) = φ := by
      rw [_root_.PresheafOfModules.sheafificationAdjunction_homEquiv_apply]
      exact Equiv.apply_symm_apply _ φ
    rw [Adjunction.homEquiv_unit] at h
    exact congr(($h).app (op U) x)
  exact key (tensorPresheaf M N) _ (m ⊗ₜ n)

/-- A morphism of modules which is bijective on a family of affine opens forming a basis is an
isomorphism. -/
theorem isIso_of_bijective_app_affine (φ : M ⟶ N) (p : X.Opens → Prop)
    (hp : ∀ x : X, ∀ U : X.Opens, x ∈ U → ∃ V : X.Opens, p V ∧ x ∈ V ∧ V ≤ U)
    (h : ∀ V : X.Opens, p V → Function.Bijective (φ.app V)) : IsIso φ := by
  let B : {V : X.Opens // p V} → Opens X := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hV, hxV, hVU⟩ := hp x U hx
    exact ⟨V, ⟨⟨V, hV⟩, rfl⟩, hxV, hVU⟩
  let F : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
  let G : TopCat.Sheaf Ab X := ⟨_, N.isSheaf⟩
  let φs : F ⟶ G := ⟨φ.mapPresheaf⟩
  have : IsIso φs := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (h i.1 i.2)
  have : IsIso ((toPresheaf X).map φ) := Functor.map_isIso (TopCat.Sheaf.forget Ab X) φs
  exact isIso_of_reflects_iso φ (toPresheaf X)

end AlgebraicGeometry.Scheme.Modules
