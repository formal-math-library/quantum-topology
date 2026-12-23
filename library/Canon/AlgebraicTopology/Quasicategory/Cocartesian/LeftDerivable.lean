import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

variable {X Y S : SSet.{u}}

attribute [local instance] homCategoryQCatLeftDerivable

/-- Data witnessing left derivability of `p` for `W`: localizations `γ_a : X_a ⟶ X_a[W_a⁻¹]`,
functors `s_!` with coCartesian transports, absolute right Kan extensions `Ls_!` of
`γ_b ∘ s_!` along `γ_a`, and invertibility of the induced `Lt_! ∘ Ls_! ⟶ Lu_!` on 2-simplices.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition A.8.
Catalogue: ht-def-left-derivable-cocartesian-fibration. -/
structure LeftDerivation (p : X ⟶ S) [InnerFibration p] (W : Set (X _⦋1⦌)) where
  /-- `X_a[W_a⁻¹]`. -/
  loc (a : S _⦋0⦌) : QCat.{u}
  /-- `γ_a : X_a ⟶ X_a[W_a⁻¹]`. -/
  γ (a : S _⦋0⦌) : fiberQCat p a ⟶ loc a
  isLocalizationAt (a : S _⦋0⦌) :
    IsLocalizationAt (fun e => (pullback.fst p (const a)).app _ e ∈ W) (γ a).hom
  /-- `s_! : X_a ⟶ X_b`. -/
  push {a b : S _⦋0⦌} (s : Edge a b) : fiberQCat p a ⟶ fiberQCat p b
  /-- The coCartesian transport over `s` from the inclusion of `X_a` to `s_!`. -/
  pushHomotopy {a b : S _⦋0⦌} (s : Edge a b) : fiber p a ⊗ Δ[1] ⟶ X
  pushHomotopy_over {a b : S _⦋0⦌} (s : Edge a b) :
    pushHomotopy s ≫ p = snd _ _ ≫ yonedaEquiv.symm s.edge
  pushHomotopy_zero {a b : S _⦋0⦌} (s : Edge a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ pushHomotopy s = pullback.fst _ _
  pushHomotopy_one {a b : S _⦋0⦌} (s : Edge a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ pushHomotopy s =
      (push s).hom ≫ pullback.fst _ _
  pushHomotopy_cocartesian {a b : S _⦋0⦌} (s : Edge a b) (c : (fiber p a) _⦋0⦌) :
    IsCocartesianEdge p (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ pushHomotopy s))
  /-- `Ls_! : X_a[W_a⁻¹] ⟶ X_b[W_b⁻¹]`. -/
  derived {a b : S _⦋0⦌} (s : Edge a b) : loc a ⟶ loc b
  /-- The 2-cell `γ_a ≫ Ls_! ⟶ s_! ≫ γ_b`. -/
  counit {a b : S _⦋0⦌} (s : Edge a b) : γ a ≫ derived s ⟶ push s ≫ γ b
  isAbsoluteRightKanExtension {a b : S _⦋0⦌} (s : Edge a b) :
    Bicategory.IsAbsoluteRightKanExtension (derived s) (counit s)
  comp_isIso {a b c : S _⦋0⦌} (s : Edge a b) (t : Edge b c) (u : Edge a c)
    (_ : Edge.CompStruct s t u) (θ : push s ≫ push t ≅ push u)
    (σ : derived s ≫ derived t ⟶ derived u) :
    Bicategory.whiskerLeft (γ a) σ ≫ counit u = (Bicategory.associator _ _ _).inv ≫
      Bicategory.whiskerRight (counit s) (derived t) ≫ (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft (push s) (counit t) ≫ (Bicategory.associator _ _ _).inv ≫
      Bicategory.whiskerRight θ.hom (γ c) → IsIso σ

/-- `p` is *left derivable* for `W`: a coCartesian fibration sending `W` to identities
(degenerate edges) and admitting a `SSet.LeftDerivation`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition A.8.
Catalogue: ht-def-left-derivable-cocartesian-fibration. -/
def IsLeftDerivable (p : X ⟶ S) (W : Set (X _⦋1⦌)) : Prop :=
  ∃ h : IsCocartesianFibration p, (∀ e ∈ W, p.app _ e ∈ S.degenerate 1) ∧
    Nonempty (@LeftDerivation _ _ p ⟨h.1⟩ W)

end SSet
