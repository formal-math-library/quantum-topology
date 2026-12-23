import Canon.DGGPR.StateSpace.BichromeFunctor
import Canon.DGGPR.StateSpace.NormalisedTrace
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.StatementNotions.LyubashenkoRepresentation
import Canon.Surface.Basic
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.DistinguishedInvertible
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.ThreeModular
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The state spaces of closed surfaces in the non-semisimple TQFT

The mapping classes of a closed surface act projectively on its state space through the mapping
cylinders; the inverse transposes on the dual of the state space are Lyubashenko's representation
on `Hom(𝟙, F^{⊗g})`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB

universe v

namespace DGGPR

/-- **The state spaces recover Lyubashenko's representations.** Let `C` be a factorizable finite
ribbon category over an algebraically closed field, with coend `F`. It is unimodular, `F` is a Hopf
algebra in `C` with a two-sided integral `Λ ≠ 0`, and each has stabilisation coefficients `Δ±`: the
category is twist non-degenerate. The modified traces are a line with exactly one normalised. For
`D² = Δ₊ Δ₋` and that trace the TQFT `V = V_C` exists: a symmetric monoidal functor on the
admissible cobordisms which extends the renormalised invariant of the closed ones. For every such
`V` and every connected surface `Σ` of genus `g + 1` without marked points the mapping cylinders,
which are admissible decorated cobordisms, give `ρV : Mod(Σ) → PGL(V(Σ))`.

Lyubashenko's projective representation `ρ : Mod(Σ) → PGL(W)` on `W = Hom(𝟙, F^{⊗(g+1)})` exists,
and each one is equivalent to the inverse transpose of `ρV`: there is a linear isomorphism
`φ : V(Σ)^* ≅ W` such that `φ ∘ (ρV(f)^t)⁻¹` and `ρ(f) ∘ φ` agree up to a non-zero scalar for every
mapping class `f`.

Catalogue: qt-thm-w-dggpr-state-spaces-of-closed-surfaces-recover-ly
First proved or stated (we believe): De Renzi, Gainutdinov, Geer, Patureau-Mirand, Runkel (2020), Mapping class group representations from non-semisimple TQFTs.
See more: rggpr-3-dimensional-tqfts p.38
See more: rggpr-3-dimensional-tqfts p.23
Convention: `t` is normalised as on p.23 (at another scale no monoidal `V` exists); coend of `X ⊗ ᘁX`; Lyubashenko's representation is determined by the curves of a figure, drawn on `Σ` in any way. -/
theorem stateSpace_equiv_lyubashenko {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) :
    let I := 𝟙_ C
    let DS := DecoratedSurface C
    let E : DS := DecoratedSurface.empty
    let Tr := ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k
    let Trace := fun t : Tr => ModifiedTrace.IsRightTrace θ (isProjective C) t
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I),
        TensorCat.IsDualCoend (𝟭 C) F i ∧ TensorCat.IsLeftCoendPairing F i w) ∧
    ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I)
      (hF : TensorCat.IsDualCoend (𝟭 C) F i),
    let Bi := BichromeCobordism i
    TensorCat.IsLeftCoendPairing F i w ∧ TensorCat.IsNondegeneratePairing w →
    ∃ (_ : HopfObj F) (hH : TensorCat.IsHopfCoend F i),
    let m : F ⊗ F ⟶ F := MonObj.mul
    let ε : F ⟶ I := ComonObj.counit
    (TensorCat.IsDistinguishedInvertible I ∧
      ∃ Λ : I ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
    ∀ Λ : I ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ →
    (∃ dp dm : k, Lyubashenko.IsStabilizationPair k θ i Λ dp dm) ∧
    ∀ dp dm : k, Lyubashenko.IsStabilizationPair k θ i Λ dp dm →
    (dp * dm ≠ 0 ∧ (∃ t, t ≠ 0 ∧ Trace t ∧ ∀ t', Trace t' → ∃ c : k, t' = c • t) ∧
      ∃! t : Tr, IsNormalisedTrace θ hH Λ t) ∧
    ∀ (D : k) (t : Tr), D ^ 2 = dp * dm ∧ IsNormalisedTrace θ hH Λ t →
    (∃ (obj : DS → FGModuleCat.{v} k)
      (map : ∀ {S T : DS} (M : Bi S T), M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DS, obj S ⊗ obj T ≅ obj (S.sum T)) (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj E),
      IsStateSpaceTQFT k θ hF Λ t D (D / dm) (fun S => obj S) (fun M h => (map M h).hom.hom) ∧
        IsBichromeTQFT obj map μ u ∧
        ∀ (M : Bi E E) (h : M.IsAdmissible) (z : k),
          IsClosedValue k θ hF Λ t D (D / dm) M z ↔ u.hom ≫ map M h = z • u.hom) ∧
    ∀ (V : DS → Type v) [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]
      (map : ∀ {S T : DS} (M : Bi S T), M.IsAdmissible → (V S →ₗ[k] V T)),
    IsStateSpaceTQFT k θ hF Λ t D (D / dm) V map →
    ∀ (g : ℕ) (S : DS),
      let X := S.surface.carrier
      S.marks = ∅ ∧ Surface.IsOfType X (g + 1) 0 0 →
      let o : Manifold.Orientation (𝓡 2) X := S.surface.orientation
      let W := I ⟶ BraidRep.tensorPow F (g + 1)
      let G := ↥(Surface.Mod o (∅ : Set X))
      let IsLyu := fun ρ : G →* LinearEquiv.ProjGenLinGroup k W =>
        StatementNotions.IsLyubashenkoRepresentation θ hF Λ o ρ
      ∃ ρV : G →* LinearEquiv.ProjGenLinGroup k (V S),
      (∀ (f : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X) (hf : f.toHomeomorph ∈ Surface.diffeoGroup o (∅ : Set X)),
        (∃ M : Bi S S, M.IsAdmissible ∧ M.IsMappingCylinder f) ∧
        ∀ (M : Bi S S) (h : M.IsAdmissible), M.IsMappingCylinder f →
          ∃ q : V S ≃ₗ[k] V S, q.toLinearMap = map M h ∧
            ρV (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk q) ∧
      (∃ ρ, IsLyu ρ) ∧
      ∀ ρ, IsLyu ρ → ∃ φ : Module.Dual k (V S) ≃ₗ[k] W,
        ∀ f (q : V S ≃ₗ[k] V S) (A : W ≃ₗ[k] W),
          ρV f = QuotientGroup.mk q → ρ f = QuotientGroup.mk A →
            ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k (V S),
              φ (x ∘ₗ q.symm.toLinearMap) = c • A (φ x) := by
  sorry

end DGGPR
