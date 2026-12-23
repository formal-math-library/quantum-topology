/-
Three-dimensional bordisms with a spin structure and a p₁-structure.
-/
import Canon.Bordism.Bend
import Canon.Bordism.SpinP1Bordism.Surface

/-!
# Bordisms with a spin structure and a p₁-structure

The quantum invariants of spin three-manifolds have a framing anomaly, so the theory that extends
them lives on surfaces (`BordismB.SpinP1Surface`) and bordisms that carry a p₁-structure besides the
spin structure.  Both are tangential structures, and a bordism restricts to those of its two ends.

## Main definitions

* `BordismB.SpinP1Bordism S T`: bordisms with both structures.
* `BordismB.SpinP1Bordism.Equiv`: two bordisms represent the same morphism.
* `BordismB.SpinP1Bordism.IsGluing W₁ W₂ X j₁ j₂`: gluing of bordisms.
* `BordismB.SpinP1Bordism.IsMappingCylinder W f hf`: mapping cylinders; that of the identity is the
  product cylinder.
* `BordismB.SpinP1Surface.IsEvaluation S W`: the product cylinder with both ends incoming.
* `BordismB.SpinP1Bordism.IsSum W W' X`: disjoint unions.
* `BordismB.SpinP1Bordism.IsClosedManifold X σ α`: a closed bordism is a given manifold with a spin
  structure and a p₁-structure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The p₁-structure `β` of the bordism `W` **restricts** to the p₁-structure `α` of `P` on the end
with collar `c` and sign `s`: the line of `α` stands for `s` times the unit vector of the half line,
so that it points from the incoming to the outgoing end for `s = 1` at the one and `s = -1` at the
other. -/
def IsP1Restriction {M N P : ClosedOrientedManifold 2} (W : BordismB M N)
    (c : EuclideanHalfSpace 1 × P.carrier → W.carrier) (s : ℝ)
    (β : Manifold.P1Lift W.orientation 0) (α : Manifold.P1Lift P.orientation 1) : Prop :=
  ∀ (y : P.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
    β.toFun (c (Manifold.halfLineMk 0, y)) (0, stableEndMap c s y u) = α.toFun y u

/-- A **spin bordism with p₁-structure** from `S` to `T`, a representative of a morphism: a compact
oriented 3-manifold with collars of its two ends, with a p₁-structure and a spin structure that
restrict to those of `S` and `T`.

See more: Freed and Teleman, Gapped boundary theories in three dimensions, arXiv:2006.10200, Remark 1.2;
Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after Blanchet and Masbaum, 1996)
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
See more: rowell-wang-math-tqc p.42
Convention: a representative of a morphism, not yet taken up to diffeomorphism and homotopy (`SpinP1Bordism.Equiv`); both structures restrict exactly, so they are relative to the boundary; the normal vector comes first, inward at the incoming end and outward at the outgoing one. -/
structure SpinP1Bordism (S T : SpinP1Surface) where
  /-- The bordism. -/
  bordism : BordismB S.manifold T.manifold
  /-- The p₁-structure. -/
  p1Structure : Manifold.P1Lift bordism.orientation 0
  /-- The restriction of the p₁-structure to the incoming end. -/
  p1_inCollar : bordism.IsP1Restriction bordism.inCollar 1 p1Structure S.p1Structure
  /-- The restriction of the p₁-structure to the outgoing end. -/
  p1_outCollar : bordism.IsP1Restriction bordism.outCollar (-1) p1Structure T.p1Structure
  /-- The spin structure. -/
  spin : Manifold.RigidSpinStructure bordism.orientation
  /-- The restriction of the spin structure to the incoming end. -/
  spin_inCollar : bordism.IsSpinRestriction bordism.inCollar 1 spin S.spin
  /-- The restriction of the spin structure to the outgoing end. -/
  spin_outCollar : bordism.IsSpinRestriction bordism.outCollar (-1) spin T.spin

namespace SpinP1Bordism

variable {S T : SpinP1Surface}

/-- The spin bordism, the p₁-structure forgotten. -/
abbrev toSpinBordism (W : SpinP1Bordism S T) : SpinBordism S.toSpinSurface T.toSpinSurface :=
  ⟨W.bordism, W.spin, W.spin_inCollar, W.spin_outCollar⟩

/-- Two spin bordisms with p₁-structure **represent the same morphism**: an orientation-preserving
diffeomorphism that respects the collars near the boundary pulls the spin structure back to the spin
structure, by an isomorphism that is the identity over the frames of the ends, and the p₁-structure
to one homotopic to the p₁-structure relative to the boundary.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
Convention: equivalence of bordisms relative to their boundary; a morphism is a class. -/
def Equiv (W W' : SpinP1Bordism S T) : Prop :=
  ∃ ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier,
    W.bordism.orientation.Preserves W'.bordism.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.inCollar p) = W'.bordism.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.outCollar p) = W'.bordism.outCollar p) ∧
    W.spin.IsPullback ψ W'.spin W.bordism.endFrames ∧
    ∃ β, W.p1Structure.Homotopic β ∧ β.IsPullback ψ W'.p1Structure

/-- The maps `j₁` and `j₂` make `X` a **gluing** of `W₁` and `W₂` along their common end: a gluing
of spin bordisms such that some p₁-structure homotopic to that of `X` relative to the boundary pulls
back to those of `W₁` and `W₂`.

See more: Freed and Teleman, Gapped boundary theories in three dimensions, arXiv:2006.10200, Remark 1.2;
Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after Blanchet and Masbaum, 1996)
See more: schommer-pries-invertible-tft p.61
See more: rowell-wang-math-tqc p.42
Convention: composition, as a relation between representatives: all such `X` represent one morphism (`SpinP1Bordism.Equiv`), the composite of those of `W₁` and `W₂`; the p₁-structure counts up to homotopy relative to the boundary; the spin structure restricts with the frames of the middle surface fixed too. -/
def IsGluing {S S' S'' : SpinP1Surface} (W₁ : SpinP1Bordism S S') (W₂ : SpinP1Bordism S' S'')
    (X : SpinP1Bordism S S'') (j₁ : W₁.bordism.carrier → X.bordism.carrier)
    (j₂ : W₂.bordism.carrier → X.bordism.carrier) : Prop :=
  W₁.toSpinBordism.IsGluing W₂.toSpinBordism X.toSpinBordism j₁ j₂ ∧
    ∃ β, X.p1Structure.Homotopic β ∧
      W₁.p1Structure.IsPullback j₁ β ∧ W₂.p1Structure.IsPullback j₂ β

end SpinP1Bordism

/-- The p₁-structure `β` on the cylinder over the surface `M` is the product of the p₁-structure `α`
of `M` and the segment: the line of `α` is the tangent line of the segment. -/
def IsProductP1 {M : ClosedOrientedManifold 2} (α : Manifold.P1Lift M.orientation 1)
    (β : Manifold.P1Lift (cylinder M).orientation 0) : Prop :=
  ∀ (w : (cylinder M).carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
    β.toFun w u = α.toFun (cylinderDiffeomorph M w).2
      (fun _ => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) w u.2,
        mfderiv (𝓡∂ 3) (𝓡 2) (fun w => (cylinderDiffeomorph M w).2) w u.2)

/-- The bordism `W` is the **evaluation** of the surface `S`: the cylinder over `S` with the product
structures and with both ends incoming, a bordism from the disjoint union of the dual, which is the
reversed surface, and `S` to the empty surface. The spin structure is fixed only up to the flip at
the dual end, so two bordisms qualify, which differ by `(-1)^F` there. Nothing that is stated with
this predicate depends on the choice.

See more: freed-hopkins-reflection-positivity-invertible-phases p.27
Convention: the structures are a p₁-structure and a spin structure, without a metric; the dual comes first, at the end of the cylinder that was outgoing, and its structures are the restrictions there. -/
def SpinP1Surface.IsEvaluation (S : SpinP1Surface)
    {α : Manifold.P1Lift (S.manifold.reverse.sum S.manifold).orientation 1} {σ}
    (W : SpinP1Bordism
      { manifold := S.manifold.reverse.sum S.manifold, p1Structure := α, spin := σ }
      SpinP1Surface.empty) : Prop :=
  ∃ (β : Manifold.P1Lift (cylinder S.manifold).orientation 0)
    (q : Manifold.RigidSpinStructure (cylinder S.manifold).orientation),
    ∃ h₀ h₁ h₂ h₃, IsProductP1 S.p1Structure β ∧ IsProductSpin S.spin q ∧
      W = ⟨(cylinder S.manifold).bendOut, β, h₀, h₁, q, h₂, h₃⟩

namespace SpinP1Bordism

/-- The bordism `W` is the **mapping cylinder** of a diffeomorphism `f` of surfaces that carries
both structures of `S` to those of `T`: the cylinder over the surface of `T`, with the product
structures, whose incoming end is parametrised by `f`.  For the identity of `S` it is the product
cylinder, the identity morphism of `S`.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the morphism of a diffeomorphism that carries the p₁-structure and the spin structure exactly, the lift to spin frames being the identity; the incoming end is the one twisted by `f`; for `f` the identity it is the identity morphism. -/
def IsMappingCylinder {S T : SpinP1Surface} (W : SpinP1Bordism S T)
    (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier)
    (hf : S.manifold.orientation.Preserves T.manifold.orientation f) : Prop :=
  ∃ (β : Manifold.P1Lift (cylinder T.manifold).orientation 0)
    (q : Manifold.RigidSpinStructure (cylinder T.manifold).orientation),
    ∃ h₀ h₁ h₂ h₃, IsProductP1 T.p1Structure β ∧ IsProductSpin T.spin q ∧
      W = ⟨(cylinder T.manifold).relabelIn f hf, β, h₀, h₁, q, h₂, h₃⟩

/-- The bordism `X` is the **disjoint union** of the bordisms `W` and `W'`: both structures of `X`
pull back along the two inclusions to those of `W` and `W'`, the spin structures by isomorphisms
that are the identity over the frames of the ends.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
Convention: the monoidal product of morphisms, as a relation between representatives, `W` first. -/
def IsSum {S T S' T' : SpinP1Surface} (W : SpinP1Bordism S T) (W' : SpinP1Bordism S' T')
    {α₀ : Manifold.P1Lift (S.manifold.sum S'.manifold).orientation 1} {σ₀}
    {α₁ : Manifold.P1Lift (T.manifold.sum T'.manifold).orientation 1} {σ₁}
    (X : SpinP1Bordism
      { manifold := S.manifold.sum S'.manifold, p1Structure := α₀, spin := σ₀ }
      { manifold := T.manifold.sum T'.manifold, p1Structure := α₁, spin := σ₁ }) : Prop :=
  ∃ (β : Manifold.P1Lift (W.bordism.sum W'.bordism).orientation 0)
    (q : Manifold.RigidSpinStructure (W.bordism.sum W'.bordism).orientation), ∃ h₀ h₁ h₂ h₃,
    (W.p1Structure.IsPullback (M' := (W.bordism.sum W'.bordism).carrier) Sum.inl β ∧
      W'.p1Structure.IsPullback (M' := (W.bordism.sum W'.bordism).carrier) Sum.inr β) ∧
    (W.spin.IsPullback (M' := (W.bordism.sum W'.bordism).carrier) Sum.inl q W.bordism.endFrames ∧
      W'.spin.IsPullback (M' := (W.bordism.sum W'.bordism).carrier) Sum.inr q
        W'.bordism.endFrames) ∧
    X = ⟨W.bordism.sum W'.bordism, β, h₀, h₁, q, h₂, h₃⟩

/-- The bordism `X` from the empty surface to itself **is the closed connected manifold** `M` with
the spin structure `σ` and the p₁-structure `α`: an orientation-preserving diffeomorphism of `M`
onto the manifold of `X` pulls the spin structure of `X` back to `σ` and its p₁-structure to one
homotopic to `α`.

See more: ohtsuki-problems-invariants p.123
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
Convention: a closed connected manifold `(M, σ, α)` is read as a morphism from the empty surface to itself; this says when such a morphism is one; `σ` is an isomorphism class of spin structures, and `α` counts up to homotopy. -/
def IsClosedManifold (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀)
    (α : Manifold.P1Lift o 0) : Prop :=
  ∃ (_ : ConnectedSpace X.bordism.carrier)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.bordism.carrier),
    SpinBordism.IsSpinManifoldAlong X.toSpinBordism σ Φ ∧
    ∃ β, α.Homotopic β ∧ β.IsPullback Φ X.p1Structure

end SpinP1Bordism

end BordismB
