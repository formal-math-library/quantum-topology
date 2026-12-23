/-
Statement: the cobordism maps of the hat theory.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.FloerAnalysis.Naturality.System
import Mathlib.Algebra.Exact.Basic

/-!
# Cobordism maps for the hat theory

Hat Heegaard Floer homology of based three-manifolds, as the module of its transitive systems,
is functorial for connected cobordisms with an arc, and the three two-handle cobordisms of a
framed knot give an exact triangle.
-/

open scoped Manifold ContDiff Polynomial

namespace FloerAnalysis

open HeegaardFloer

open scoped Classical in
/-- **Cobordism maps for the hat theory.**  The hat Floer groups of the admissible embedded
diagrams of based three-manifolds form transitive systems whose isomorphisms are the composites
of the elementary moves.  To each cobordism with an arc between two based manifolds there is
assigned a linear map between the total modules of these systems, which depends only on the
diffeomorphism type relative to the boundary and on the homotopy class of the arc, is the
identity for products and takes composites to composites.  Every framed knot off the base point
has its three two-handle cobordisms, and their maps form an exact triangle.

Catalogue: qt-thm-w-step-cobordism-maps-for-the-hat-theory
Convention: the hat flavour is that of the single level `0`, where `U` is zero, so linear over `F₂[U]` is over `F₂`; the invariant is the module of the transitive system over all `Spin^c` structures, on vertices with generic paths; a framed knot is a positive tube, base point off it. -/
theorem exists_hat_cobordismMaps (f : Flavour) (hf : f.levels = {0}) :
    ∃ Φ : ∀ (X : BasedThreeManifold) (s : X.SpinClass)
        (n n' : FloerVertex X f s), n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      (∀ (X : BasedThreeManifold) (s : X.SpinClass),
        Nonempty (FloerVertex X f s) ∧
        (∀ (n n' : FloerVertex X f s) (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
          IsMoveComposite n n' m ↔ m = Φ X s n n') ∧
        IsTransitiveSystem (Φ X s)) ∧
      ∃ F : ∀ {X X' : BasedThreeManifold}, BasedCobordism X X' →
          (totalModule X f →ₗ[(ZMod 2)[X]] totalModule X' f),
        (∀ {X X' : BasedThreeManifold} (W W' : BasedCobordism X X'),
          W.IsEquiv W' → F W = F W') ∧
        (∀ X : BasedThreeManifold, F (BasedCobordism.product X) = LinearMap.id) ∧
        (∀ {X X' X'' : BasedThreeManifold} (W₁ : BasedCobordism X X')
            (W₂ : BasedCobordism X' X'') (W : BasedCobordism X X''),
          BasedCobordism.IsComposite W₁ W₂ W → F W = (F W₂).comp (F W₁)) ∧
        ∀ (X : BasedThreeManifold) (K : Knot.Link (𝓡 3) X.carrier 1) (T : Knot.Tube K),
          T.PreservesOrientation X.orientation →
          X.basepoint ∈ T.exterior \ T.boundaryTorus 0 →
            (∃ (X₀ X₁ : BasedThreeManifold) (W₀ : BasedCobordism X X₀)
              (W₁ : BasedCobordism X₀ X₁) (W₂ : BasedCobordism X₁ X),
                IsSurgeryTriangle T W₀ W₁ W₂) ∧
            ∀ (X₀ X₁ : BasedThreeManifold) (W₀ : BasedCobordism X X₀)
              (W₁ : BasedCobordism X₀ X₁) (W₂ : BasedCobordism X₁ X),
                IsSurgeryTriangle T W₀ W₁ W₂ →
                  Function.Exact (F W₀) (F W₁) ∧ Function.Exact (F W₁) (F W₂) ∧
                    Function.Exact (F W₂) (F W₀) :=
  sorry

end FloerAnalysis
