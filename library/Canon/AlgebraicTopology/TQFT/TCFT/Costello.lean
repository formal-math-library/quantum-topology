import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

universe w w' v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

variable (R : Type w) [CommRing R] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] (B : Type u₂) [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- A homological TCFT: a split symmetric monoidal functor `H_*(C^d) → H_*(Comp_K)`. The source
`A = H_*(C^d)` and the Hom spaces between the state spaces carry zero differential: maps are
parameterised by homology classes of moduli space and land in graded spaces.
See more: Costello, TCFTs and Calabi–Yau categories, §2.5, unnumbered.
Catalogue: qt-def-homological-tcft. -/
structure HomologicalTCFT extends DGSymmetricMonoidalFunctor R A B where
  isSplit : ∀ X Y : A, IsIso (μ X Y)
  source_d_eq_zero : ∀ (X Y : A) (f : X ⟶ Y), d X Y f = 0
  target_d_eq_zero : ∀ (X Y : A) (f : obj X ⟶ obj Y), d (obj X) (obj Y) f = 0

namespace DGSymmetricMonoidalFunctor

variable {R A B}

/-- `Fun(A, B)`, `A − mod` for `B = Comp_K`: maps are `DGSymmetricMonoidalNatTrans`, composed
componentwise.
See more: Costello, TCFTs and Calabi–Yau categories, §1.3, unnumbered.
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
instance category : Category (DGSymmetricMonoidalFunctor R A B) where
  Hom := DGSymmetricMonoidalNatTrans
  id F :=
    { app := fun X => 𝟙 (F.obj X)
      app_mem := fun _ => (closedDegZero B).id_mem _
      naturality := fun _ => by rw [Category.comp_id, Category.id_comp]
      app_μ := fun _ _ => by rw [Category.comp_id, tensorHom_id, Category.id_comp] }
  comp {F G H} (θ : DGSymmetricMonoidalNatTrans F G) (η : DGSymmetricMonoidalNatTrans G H) :=
    { app := fun X => θ.app X ≫ η.app X
      app_mem := fun X => (closedDegZero B).comp_mem _ _ (θ.app_mem X) (η.app_mem X)
      naturality := fun f => by
        rw [← Category.assoc, θ.naturality, Category.assoc, η.naturality, Category.assoc]
      app_μ := fun X Y => by
        rw [← Category.assoc, θ.app_μ, Category.assoc, η.app_μ, ← Category.assoc,
          tensorHom_comp (η.app X) (θ.app Y) (θ.app_mem X).1 (η.app_mem Y).1, mul_zero,
          Int.negOnePow_zero, one_smul] }
  id_comp {F G} (θ : DGSymmetricMonoidalNatTrans F G) := by
    have h : ∀ η : DGSymmetricMonoidalNatTrans F G, η.app = θ.app → η = θ := by
      rintro ⟨⟩ rfl; rfl
    exact h _ (funext fun X => Category.id_comp (θ.app X))
  comp_id {F G} (θ : DGSymmetricMonoidalNatTrans F G) := by
    have h : ∀ η : DGSymmetricMonoidalNatTrans F G, η.app = θ.app → η = θ := by
      rintro ⟨⟩ rfl; rfl
    exact h _ (funext fun X => Category.comp_id (θ.app X))
  assoc {F G H K} (θ : DGSymmetricMonoidalNatTrans F G) (η : DGSymmetricMonoidalNatTrans G H)
      (κ : DGSymmetricMonoidalNatTrans H K) := by
    have h : ∀ ζ ζ' : DGSymmetricMonoidalNatTrans F K, ζ.app = ζ'.app → ζ = ζ' := by
      rintro ⟨⟩ ⟨⟩ rfl; rfl
    exact h _ _ (funext fun X => Category.assoc (θ.app X) (η.app X) (κ.app X))

variable {A' : Type u₃} [Category.{v₃} A'] [Preadditive A'] [Linear R A'] [ChainDGCategory R A']
  [DGSymmetricMonoidalCategory R A']

variable (B) in
/-- The pullback `f^* : Fun(A', B) → Fun(A, B)`, `Ψ ↦ Ψ ∘ f` (`f.comp Ψ`), `θ ↦ θ_{f(-)}`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.3, unnumbered.
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
def pullback (f : DGSymmetricMonoidalFunctor R A A') :
    DGSymmetricMonoidalFunctor R A' B ⥤ DGSymmetricMonoidalFunctor R A B where
  obj Ψ := f.comp Ψ
  map {Ψ Ψ'} (θ : DGSymmetricMonoidalNatTrans Ψ Ψ') :=
    { app := fun X => θ.app (f.obj X)
      app_mem := fun X => θ.app_mem (f.obj X)
      naturality := fun g => θ.naturality (f.map g)
      app_μ := fun X Y => by
        show (Ψ.μ _ _ ≫ Ψ.map (f.μ X Y)) ≫ θ.app _ =
          tensorHom (θ.app _) (θ.app _) ≫ Ψ'.μ _ _ ≫ Ψ'.map (f.μ X Y)
        rw [Category.assoc, θ.naturality, ← Category.assoc, θ.app_μ, Category.assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B) in
/-- The pushforward `f_* : Fun(A, B) → Fun(A', B)`, the left adjoint of `f^*`, assumed to exist
(an instance argument). For `B = Comp_K` it is `A' ⊗_A −` (Costello §4.3), realised on
non-monoidal enriched modules as `EnrichedLeftModule.extendScalars`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.3, unnumbered.
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
noncomputable def pushforward (f : DGSymmetricMonoidalFunctor R A A')
    [(f.pullback B).IsRightAdjoint] :
    DGSymmetricMonoidalFunctor R A B ⥤ DGSymmetricMonoidalFunctor R A' B :=
  (f.pullback B).leftAdjoint

variable (R A B) in
/-- The quasi-isomorphisms of `A − mod`: maps `θ` with every `θ_a` a quasi-isomorphism of `Z₀ B`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.3, unnumbered.
Catalogue: qt-con-homotopy-kan-extension. -/
def quasiIsos : MorphismProperty (DGSymmetricMonoidalFunctor R A B) :=
  fun F G (θ : DGSymmetricMonoidalNatTrans F G) => ∀ X : A, quasiIso B
    (⟨θ.app X, θ.app_mem X⟩ : (⟨F.obj X⟩ : ZeroCycleCategory B) ⟶ ⟨G.obj X⟩)

variable (B) in
/-- The derived pushforward `Lf_* M = A' ⊗^L_A M : Ho(A − mod) → Ho(A' − mod)`, the total left
derived functor of `f_*` for `quasiIsos` (`L`, `L'` localizations at `quasiIsos`); for `f = i`,
`Li_*Φ` is the homotopy universal open-closed TCFT of an open TCFT `Φ`. The bar-resolution model
of the same `Lf_*` on non-monoidal `ChainComplex`-enriched modules (Costello §4.4) is
`EnrichedLeftModule.leftDerivedExtendScalars`; it is not reused because Costello's modules are
symmetric monoidal functors.
See more: Costello, TCFTs and Calabi–Yau categories, §1.3, unnumbered.
Catalogue: qt-con-homotopy-kan-extension. -/
noncomputable def derivedPushforward (f : DGSymmetricMonoidalFunctor R A A') {H : Type u₄}
    [Category.{v₄} H] {H' : Type u₅} [Category.{v₅} H'] (L : DGSymmetricMonoidalFunctor R A B ⥤ H)
    (L' : DGSymmetricMonoidalFunctor R A' B ⥤ H') [L.IsLocalization (quasiIsos R A B)]
    [L'.IsLocalization (quasiIsos R A' B)] [(f.pullback B).IsRightAdjoint]
    [(f.pushforward B ⋙ L').HasLeftDerivedFunctor (quasiIsos R A B)] : H ⥤ H' :=
  (f.pushforward B ⋙ L').totalLeftDerived L (quasiIsos R A B)

end DGSymmetricMonoidalFunctor

namespace OpenClosedInclusions

open DGSymmetricMonoidalFunctor

variable {R B} {Λ : Type w'} {O : Type u₁} [Category.{v₁} O] [Preadditive O] [Linear R O]
  [ChainDGCategory R O] [DGSymmetricMonoidalCategory R O] {C : Type u₃} [Category.{v₃} C]
  [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
  {OC : Type u₆} [Category.{v₆} OC] [Preadditive OC] [Linear R OC] [ChainDGCategory R OC]
  [DGSymmetricMonoidalCategory R OC]

variable (B) in
/-- The functor `j^* Li_* : Ho(O^d_Λ − mod) → Ho(C^d − mod)`, open to closed TCFTs,
`Φ ↦ OC^d_Λ ⊗^L_{O^d_Λ} Φ` as a left `C^d`-module; `j^*` is exact, so it descends to `Ho`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.3, unnumbered.
Catalogue: qt-con-the-functor-from-open-to-closed-tcfts-j-li. -/
noncomputable def openToClosed (ι : OpenClosedInclusions R Λ O C OC) {HO : Type u₄}
    [Category.{v₄} HO] {HOC : Type u₅} [Category.{v₅} HOC] {HC : Type u₇} [Category.{v₇} HC]
    (LO : DGSymmetricMonoidalFunctor R O B ⥤ HO) (LOC : DGSymmetricMonoidalFunctor R OC B ⥤ HOC)
    (LC : DGSymmetricMonoidalFunctor R C B ⥤ HC) [LO.IsLocalization (quasiIsos R O B)]
    [LOC.IsLocalization (quasiIsos R OC B)] [LC.IsLocalization (quasiIsos R C B)]
    [(ι.i.pullback B).IsRightAdjoint]
    [(ι.i.pushforward B ⋙ LOC).HasLeftDerivedFunctor (quasiIsos R O B)] : HO ⥤ HC :=
  ι.i.derivedPushforward B LO LOC ⋙ Localization.lift (W := quasiIsos R OC B) (ι.j.pullback B ⋙ LC)
    (fun _ _ _ hθ => Localization.inverts LC (quasiIsos R C B) _ fun X => hθ (ι.j.obj X)) LOC

end OpenClosedInclusions

end CategoryTheory
