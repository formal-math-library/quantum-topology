import Canon.DGGPR.AdmissibleCobordism
import Canon.Lyubashenko.RenormalizedInvariant
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.DistinguishedInvertible
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.ThreeModular
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The non-semisimple TQFT of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel

For a factorizable finite ribbon category the renormalised Lyubashenko invariant extends to a
symmetric monoidal functor on admissible decorated cobordisms.  If the category is semisimple, these
are all decorated cobordisms, and the functor is that of Reshetikhin and Turaev.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory BordismB

universe v

namespace DGGPR

/-- **The non-semisimple 2+1 TQFT.** Let `C` be a unimodular factorizable finite ribbon category
over an algebraically closed field. Its coend `F` exists and has a two-sided integral `Λ ≠ 0`;
for each, with `Δ± = ε θ_F^{±1} Λ`, one has `Δ± ≠ 0`, a non-zero modified trace on the projective
objects exists and is unique up to a non-zero scalar, admissible decorated cobordisms have
identities, composites and disjoint unions, and there is a trace `t`, equal to one on `η ∘ ε` for
the cover `ε : P → 𝟙` and the `η : 𝟙 → P` through which the cointegral factors at `P`, such that
for every `D² = Δ₊ Δ₋` a symmetric monoidal functor on them, with values in
finite-dimensional vector spaces, sends each closed connected admissible `(M, T, n)` to
`δ^n L'(M, T)`, where `δ = D / Δ₋`.

If `C` is semisimple, every decorated cobordism is admissible.  The closed connected ones, also those
without a graph, then go to their Reshetikhin–Turaev invariants, for the square root
`δ ∑_i θ_i⁻¹ (dim V_i)²` of the dimension.

Catalogue: qt-thm-w-dggpr-non-semisimple-2-1-tqft-extending-the-reno
Convention: trace normalised as in the source §4 (`t(η∘ε) = 1`, the cointegral being `ω(Λ ⊗ -)` over `Δ₊Δ₋`): at a general scale no such functor exists; coend of `X ⊗ ᘁX`; factorizable: Hopf pairing non-degenerate; cobordisms by representatives; objects in `Type (v+1)`, rest `Type v`.
First proved or stated (we believe): De Renzi, Gainutdinov, Geer, Patureau-Mirand, Runkel (2019), 3-Dimensional TQFTs From Non-Semisimple Modular Categories. -/
theorem exists_admissibleTQFT {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) :
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
        (w : F ⊗ F ⟶ 𝟙_ C) (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (θF : F ≅ F),
      TensorCat.IsLeftCoendPairing F i w ∧ TensorCat.IsDualCoendMul (𝟭 C) hF m ∧
        TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
        ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
    ∀ {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {w : F ⊗ F ⟶ 𝟙_ C} (_hw : TensorCat.IsLeftCoendPairing F i w)
    (_hnd : TensorCat.IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (_hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (_hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (_hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X),
    (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
    ∀ {Λ : 𝟙_ C ⟶ F} (_hΛ : Λ ≠ 0) (_hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (_hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (_hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C)),
    (dp ≠ 0 ∧ dm ≠ 0) ∧
    (∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      t ≠ 0 ∧ ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      ∀ t', ModifiedTrace.IsRightTrace θ (isProjective C) t' → t' ≠ 0 →
        ∃ c : k, c ≠ 0 ∧ t' = c • t) ∧
    ((∀ S : DecoratedSurface C, ∃ X : DecoratedCobordism S S, X.IsAdmissibleCobordism ∧
        X.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) ∧
      (∀ {S S' S'' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism S' S''), M.IsAdmissibleCobordism → M'.IsAdmissibleCobordism →
          ∃ X : DecoratedCobordism S S'', X.IsAdmissibleCobordism ∧ M.IsGluing M' X) ∧
      ∀ {S S' T T' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism T T'), M.IsAdmissibleCobordism → M'.IsAdmissibleCobordism →
          ∃ X : DecoratedCobordism (S.sum T) (S'.sum T'),
            X.IsAdmissibleCobordism ∧ M.IsDisjointUnion M' X) ∧
    ∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      (∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p), ∃ η : 𝟙_ C ⟶ P,
        (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = (dp * dm) • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) ∧
        t ⟨P, hp.projective⟩ (p ≫ η) = 1) ∧
      ∀ D : k, D ^ 2 = dp * dm →
        ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
          (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
            M.IsAdmissibleCobordism → (obj S ⟶ obj T))
          (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
          (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
          IsAdmissibleFunctor obj map μ u ∧
          ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
              DecoratedSurface.empty) (hX : X.IsAdmissibleCobordism),
            ConnectedSpace X.toBordismB.carrier →
            ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation,
              X.HasClosedGraph T ∧
              (∀ e ∈ T.strands, Projective e.2.2.2 → ∃ z : k,
                Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
              (∀ (V : C) (z : k),
                Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
                  u.hom ≫ map X hX ≫ u.inv =
                    ((D / dm) ^ X.weight * z) • 𝟙 (𝟙_ (FGModuleCat.{v} k))) ∧
              ((∀ Y : C, Projective Y) → ∃ z : k, ReshetikhinTuraev.IsGraphInvariant k θ
                (D / dm * TensorCat.gaussSum k θ (-1)) T X.weight z ∧
                  u.hom ≫ map X hX ≫ u.inv = z • 𝟙 (𝟙_ (FGModuleCat.{v} k))) := by
  sorry

end DGGPR
