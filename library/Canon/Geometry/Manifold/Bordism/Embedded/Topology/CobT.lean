import Canon.Geometry.Manifold.Bordism.Embedded.Topology

universe u

open CategoryTheory Set Bundle Manifold ClosedOrientedManifold AlgebraicTopology MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

/-- `Cob^t(n)` as an `(∞,1)`-category (a topological category): objects closed oriented
`n`-manifolds `Y` (embedded by `embed Y`), hom-spaces homotopy equivalent to `B(Y₀, Y₁)`,
composition homotopic to gluing of embedded bordisms (`glue`, which stacks collared
representatives in `W × [0, 2]` and rescales) and units in the component of the embedded
cylinder. Higher morphisms (diffeomorphisms, isotopies, …) are the paths, homotopies, … of the
hom-spaces.
See more: Lurie, On the classification of topological field theories, p. 22, unnumbered (prose).
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
structure TopologicalBordismCategory {n : ℕ} (C : OrientedBordismCategory.{u} n) (W : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hW : ¬ FiniteDimensional ℝ W) where
  /-- The chosen embeddings `Y ↪ W`. -/
  embed : ∀ Y : ClosedOrientedManifold.{u} n, Y → W
  /-- The `TopCat`-enrichment. -/
  [enriched : EnrichedCategory TopCat.{u + 1} (ClosedOrientedManifold.{u} n)]
  /-- `Hom(Y₀, Y₁) ≃ₕ B(Y₀, Y₁)`. -/
  homEquiv : ∀ Y₀ Y₁ : ClosedOrientedManifold.{u} n,
    ContinuousMap.HomotopyEquiv (Y₀ ⟶[TopCat.{u + 1}] Y₁)
      (BordismClassifyingSpace W (embed Y₀) (embed Y₁) hW)
  /-- Gluing of embedded bordisms `B(Y₀, Y₁) × B(Y₁, Y₂) → B(Y₀, Y₂)`. -/
  glue : ∀ Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n,
    C(BordismClassifyingSpace W (embed Y₀) (embed Y₁) hW ×
        BordismClassifyingSpace W (embed Y₁) (embed Y₂) hW,
      BordismClassifyingSpace W (embed Y₀) (embed Y₂) hW)
  /-- On collared representatives `glue` is the stacked and rescaled union. -/
  glue_mk : ∀ (Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n)
    (a : EmbeddedCobordism W (embed Y₀) (embed Y₁))
    (b : EmbeddedCobordism W (embed Y₁) (embed Y₂)), a.IsCollared → b.IsCollared →
    ∃ c, a.IsGluing b c ∧ glue Y₀ Y₁ Y₂ (Quot.mk _ a, Quot.mk _ b) = Quot.mk _ c
  /-- Composition is gluing up to homotopy: `homEquiv ∘ eComp ≃ glue ∘ (homEquiv × homEquiv)`. -/
  homotopic_comp : ∀ Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n,
    ((homEquiv Y₀ Y₂).toFun.comp (eComp TopCat.{u + 1} Y₀ Y₁ Y₂).hom).Homotopic
      ((glue Y₀ Y₁ Y₂).comp (((homEquiv Y₀ Y₁).toFun.comp (CartesianMonoidalCategory.fst
          (Y₀ ⟶[TopCat.{u + 1}] Y₁) (Y₁ ⟶[TopCat.{u + 1}] Y₂)).hom).prodMk
        ((homEquiv Y₁ Y₂).toFun.comp
          (CartesianMonoidalCategory.snd (Y₀ ⟶[TopCat.{u + 1}] Y₁) (Y₁ ⟶[TopCat.{u + 1}] Y₂)).hom)))
  /-- Units lie in the path component of the embedded cylinder `Y × [0, 1]`. -/
  unit_joined_cylinder : ∀ (Y : ClosedOrientedManifold.{u} n)
    (p : (𝟙_ TopCat.{u + 1} : TopCat.{u + 1})),
    ∃ a : EmbeddedCobordism W (embed Y) (embed Y), a.IsCylinder ∧
      Joined (homEquiv Y Y ((eId TopCat.{u + 1} Y).hom p)) (Quot.mk _ a)
  /-- On `π₀`, composition is `C.comp`. -/
  toClass_comp : ∀ (Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n)
    (q : ((Y₀ ⟶[TopCat.{u + 1}] Y₁) ⊗ (Y₁ ⟶[TopCat.{u + 1}] Y₂) : TopCat.{u + 1})),
    (homEquiv Y₀ Y₂ ((eComp TopCat.{u + 1} Y₀ Y₁ Y₂).hom q)).toClass hW =
      C.comp ((homEquiv Y₀ Y₁ (TopCat.Hom.hom (CartesianMonoidalCategory.fst
          (Y₀ ⟶[TopCat.{u + 1}] Y₁) (Y₁ ⟶[TopCat.{u + 1}] Y₂)) q)).toClass hW)
        ((homEquiv Y₁ Y₂ (TopCat.Hom.hom (CartesianMonoidalCategory.snd
          (Y₀ ⟶[TopCat.{u + 1}] Y₁) (Y₁ ⟶[TopCat.{u + 1}] Y₂)) q)).toClass hW)
  /-- On `π₀`, units are `C.id`. -/
  toClass_id : ∀ (Y : ClosedOrientedManifold.{u} n) (p : (𝟙_ TopCat.{u + 1} : TopCat.{u + 1})),
    (homEquiv Y Y ((eId TopCat.{u + 1} Y).hom p)).toClass hW = C.id Y

/-- A family `Y → S` of closed oriented `n`-manifolds with fibres `Y_s` and, for each path `γ`,
the class of the pulled-back bordism `γ⁻¹Y = {(t, y) | proj y = γ t} : Y_{s₀} → Y_{s₁}`
(homotopy invariant, functorial).
See more: Freed, Remarks on Chern–Simons theory, §3, unnumbered, prose.
Catalogue: qt-con-flat-vector-bundle-attached-to-a-family-of-closed-manifolds. -/
structure ClosedManifoldFamily {n : ℕ} (C : OrientedBordismCategory.{u} n) (S : Type u)
    [TopologicalSpace S] where
  /-- `Y`. -/ total : Type u
  [topologicalSpace : TopologicalSpace total]
  /-- `Y → S`. -/ proj : C(total, S)
  /-- `Y_s`. -/ fiber : S → ClosedOrientedManifold.{u} n
  /-- `Y_s ≅ proj⁻¹(s)`. -/ fiberHomeomorph : ∀ s, fiber s ≃ₜ proj ⁻¹' {s}
  /-- `[γ⁻¹Y]`. -/
  transport : ∀ {s₀ s₁ : S}, Path s₀ s₁ → CobordismClass (fiber s₀) (fiber s₁)
  /-- `transport γ` is the class of a bordism homeomorphic to `γ⁻¹Y` compatibly with the ends
  `Y_{s₀} ≅ {0} × proj⁻¹(s₀)` and `Y_{s₁} ≅ {1} × proj⁻¹(s₁)`. -/
  exists_pullback : ∀ {s₀ s₁ : S} (γ : Path s₀ s₁), ∃ (B : Cobordism (fiber s₀) (fiber s₁))
    (h : B.W ≃ₜ {q : unitInterval × total // proj q.2 = γ q.1}), B.toClass = transport γ ∧
    (∀ y, (h (B.inclIn y)).1 = (0, (fiberHomeomorph s₀ y : total))) ∧
    ∀ y, (h (B.inclOut y)).1 = (1, (fiberHomeomorph s₁ y : total))
  /-- Homotopic paths have the same transport. -/
  transport_homotopic : ∀ {s₀ s₁ : S} (γ γ' : Path s₀ s₁), γ.Homotopic γ' →
    transport γ = transport γ'
  /-- The constant path transports by the identity. -/
  transport_refl : ∀ s, transport (Path.refl s) = C.id (fiber s)
  /-- Transport along a concatenation is the composite. -/
  transport_trans : ∀ {s₀ s₁ s₂ : S} (γ : Path s₀ s₁) (γ' : Path s₁ s₂),
    transport (γ.trans γ') = C.comp (transport γ) (transport γ')

attribute [instance] ClosedManifoldFamily.topologicalSpace

/-- The flat bundle `F(Y/S)`: `s ↦ F(Y_s)`, parallel transport `F(γ⁻¹Y)`, as a functor on
`Π₁(S)`.
See more: Freed, Remarks on Chern–Simons theory, §3, unnumbered, prose.
Catalogue: qt-con-flat-vector-bundle-attached-to-a-family-of-closed-manifolds. -/
def ClosedManifoldFamily.flatBundle {n : ℕ} {C : OrientedBordismCategory.{u} n} {S : Type u}
    [TopologicalSpace S] {D : DisjointUnionMonoidal C} {K : Type} [Field K]
    (Y : ClosedManifoldFamily C S) (F : TQFT K D) : FundamentalGroupoid S ⥤ ModuleCat.{0} K where
  obj s := F.toFunctor.obj (Y.fiber s.as)
  map {s₀ s₁} γ := Quotient.lift (fun γ => F.toFunctor.map (Y.transport γ))
    (fun γ γ' h => congrArg _ (Y.transport_homotopic γ γ' h)) γ
  map_id s := by
    change F.toFunctor.map (Y.transport (Path.refl s.as)) = _
    rw [Y.transport_refl]; exact F.toFunctor.map_id (Y.fiber s.as)
  map_comp {s₀ s₁ s₂} f g := by
    induction f using Quotient.inductionOn; induction g using Quotient.inductionOn
    change F.toFunctor.map (Y.transport (Path.trans _ _)) = _
    rw [Y.transport_trans]; exact F.toFunctor.map_comp _ _
