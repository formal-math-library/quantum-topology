import Canon.Geometry.Manifold.Bordism.Embedded.Topology
import Canon.Geometry.Manifold.Bordism.Embedded.Topology.CobT
import Canon.AlgebraicTopology.TQFT.Extended.ChainComplex
import Canon.Algebra.Module.GradedModule.TensorHom

open CategoryTheory MonoidalCategory ClosedOrientedManifold ChainComplex Simplicial
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v

variable {n : ℕ} {C : OrientedBordismCategory.{u} n} {S : DisjointUnionMonoidal C} {W : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {hW : ¬ FiniteDimensional ℝ W}

/-- A chain-complex valued TFT in the naive topological sense (as we read it, not the definition the source itself takes to be correct): a
continuous symmetric monoidal functor `Z : Cob^t(n + 1) → Chain^t(k)`, i.e. complexes `Z(M)` and
maps `Hom(M, N) → K(Map(Z M, Z N))` of hom-spaces, continuous and strictly compatible with units
and composition, symmetric monoidal on path components: the class `[B]` of `p ∈ Hom(M, N)` has a
chain map `Z[B]` whose vertex lies in the path component of `Z(p)`; `Z(M) ⊗ Z(N) ≃ Z(M ⊔ N)` and
`k[0] ≃ Z(∅)` are chain homotopy equivalences, natural, unital, associative (on generators) and
carrying twist cobordisms to the Koszul symmetry, each up to chain homotopy.
See more: Lurie, On the classification of topological field theories, Incorrect Definition 1.4.5.
Catalogue: qt-def-chain-complex-valued-tft-as-a-continuous-symmetric-monoidal. -/
structure ContinuousChainTFT (k : Type v) [Field k] (S : DisjointUnionMonoidal C)
    (T : TopologicalBordismCategory C W hW) (Ch : TopologicalChainCategory k) where
  /-- The complex `Z(M)`. -/
  obj : S.Cob → ChainComplex (ModuleCat.{v} k) ℤ
  /-- `Z : Hom_{Cob^t(n + 1)}(M, N) → Hom_{Chain^t(k)}(Z M, Z N)`, a continuous map. -/
  mapHom : ∀ M N : ClosedOrientedManifold.{u} n,
    C(T.enriched.Hom M N, Ch.toEnriched.Hom (obj M) (obj N))
  map_id : ∀ (M : ClosedOrientedManifold.{u} n) (p : (𝟙_ TopCat.{u + 1} : TopCat.{u + 1})),
    mapHom M M (T.enriched.id M p) = Ch.toEnriched.id (obj M) PUnit.unit
  map_comp : ∀ (M N L : ClosedOrientedManifold.{u} n) (p : T.enriched.Hom M N)
    (q : T.enriched.Hom N L), mapHom M L (T.enriched.comp M N L (p, q)) =
      Ch.toEnriched.comp _ _ _ (mapHom M N p, mapHom N L q)
  /-- The chain map `Z[B] : Z(M) → Z(N)` representing `Z` on the bordism class `B`. -/
  chainMap : ∀ {M N : S.Cob}, (M ⟶ N) → (obj M ⟶ obj N)
  /-- On path components `Z` is `Z[B]`: `Z(p)` is joined to the vertex of `Z[class of p]`. -/
  joined_vertex : ∀ (M N : ClosedOrientedManifold.{u} n) (p : T.enriched.Hom M N),
    Joined ((Ch.homIso _ _).hom (mapHom M N p)) (eilenbergMacLaneSpace.vertex
      (internalHom.cycleOfHom (chainMap (M := M) (N := N) ((T.homEquiv M N p).toClass hW))))
  /-- `Z(M) ⊗ Z(N) ≃ Z(M ⊔ N)`, a chain homotopy equivalence. -/
  μ : ∀ M N : S.Cob,
    HomotopyEquiv (HomologicalComplex.tensorObj (obj M) (obj N)) (obj (M ⊗ N))
  /-- Naturality of `μ` up to homotopy: `μ ∘ (Z[f] ⊗ Z[g]) ≃ Z[f ⊗ g] ∘ μ`. -/
  μ_natural : ∀ {M M' N N' : S.Cob} (f : M ⟶ M') (g : N ⟶ N'),
    Homotopy (HomologicalComplex.tensorHom (chainMap f) (chainMap g) ≫ (μ M' N').hom)
      ((μ M N).hom ≫ chainMap (f ⊗ₘ g))
  /-- `k[0] ≃ Z(∅)`, a chain homotopy equivalence. -/
  ε : HomotopyEquiv (HomologicalComplex.tensorUnit (ModuleCat.{v} k) (ComplexShape.down ℤ))
    (obj (𝟙_ S.Cob))
  /-- Left unitality up to homotopy: `μ ∘ (ε ⊗ 1) ∘ λ⁻¹ ≃ Z[λ⁻¹]` on `Z(M)`. -/
  left_unitality : ∀ M : S.Cob, Homotopy ((HomologicalComplex.leftUnitor (obj M)).inv ≫
      HomologicalComplex.tensorHom ε.hom (𝟙 (obj M)) ≫ (μ (𝟙_ S.Cob) M).hom)
    (chainMap (λ_ M).inv)
  /-- Right unitality up to homotopy: `μ ∘ (1 ⊗ ε) ∘ ρ⁻¹ ≃ Z[ρ⁻¹]` on `Z(M)`. -/
  right_unitality : ∀ M : S.Cob, Homotopy ((HomologicalComplex.rightUnitor (obj M)).inv ≫
      HomologicalComplex.tensorHom (𝟙 (obj M)) ε.hom ≫ (μ M (𝟙_ S.Cob)).hom)
    (chainMap (ρ_ M).inv)
  /-- Associativity on generators, up to homotopy: for a chain map `a` that is the associator on
  generators, `a((x ⊗ y) ⊗ z) = x ⊗ (y ⊗ z)` for `x ∈ Z(M)_p`, `y ∈ Z(N)_q`, `z ∈ Z(L)_r`,
  `Z(α) ∘ μ ∘ (μ ⊗ 1) ≃ μ ∘ (1 ⊗ μ) ∘ a`. -/
  associativity : ∀ (M N L : S.Cob)
    (a : HomologicalComplex.tensorObj (HomologicalComplex.tensorObj (obj M) (obj N)) (obj L) ⟶
      HomologicalComplex.tensorObj (obj M) (HomologicalComplex.tensorObj (obj N) (obj L))),
    (∀ (p q r : ℤ) (x : (obj M).X p) (y : (obj N).X q) (z : (obj L).X r),
      (a.f (p + q + r)).hom ((HomologicalComplex.ιTensorObj
        (HomologicalComplex.tensorObj (obj M) (obj N)) (obj L) (p + q) r _ rfl).hom
          ((HomologicalComplex.ιTensorObj (obj M) (obj N) p q _ rfl).hom (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (HomologicalComplex.ιTensorObj (obj M) (HomologicalComplex.tensorObj (obj N) (obj L)) p
        (q + r) _ (add_assoc p q r).symm).hom
          (x ⊗ₜ[k] (HomologicalComplex.ιTensorObj (obj N) (obj L) q r _ rfl).hom (y ⊗ₜ[k] z))) →
    Homotopy (HomologicalComplex.tensorHom (μ M N).hom (𝟙 (obj L)) ≫ (μ (M ⊗ N) L).hom ≫
        chainMap (α_ M N L).hom)
      (a ≫ HomologicalComplex.tensorHom (𝟙 (obj M)) (μ N L).hom ≫ (μ M (N ⊗ L)).hom)
  /-- Twist cobordisms go to the Koszul symmetry, up to homotopy. -/
  symmetry : ∀ (M N : S.Cob) (B : Cobordism (S.monoidal.tensorObj M N) (S.monoidal.tensorObj N M)),
    S.IsTwist B → Homotopy ((μ M N).hom ≫ chainMap (B.toClass : (M ⊗ N : S.Cob) ⟶ N ⊗ M))
      ((ChainComplex.koszulBraiding (obj M) (obj N)).hom ≫ (μ N M).hom)

namespace AlgebraicTopology

variable (k : Type (u + 1)) [Field k] {X : Type (u + 1)} [TopologicalSpace X]

/-- `C_*(X; k)`, Mathlib's singular chain complex of `X` with coefficients in `k`.
See more: Lurie, On the classification of topological field theories, §1.4, p. 19, unnumbered
(condition (iii′)).
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
abbrev singularChains (X : Type (u + 1)) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u + 1} k) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u + 1} k)).obj (ModuleCat.of k k)).obj (TopCat.of X)

/-- The singular `0`-chain `1 · [x]` of a point `x`: the generator of the constant `0`-simplex.
See more: Lurie, On the classification of topological field theories, §1.4, p. 19, unnumbered
(condition (iii′)).
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
def singularChains.point (x : X) : (singularChains k X).X 0 :=
  (Limits.Sigma.ι (fun _ : TopCat.toSSet.obj (TopCat.of X) _⦋0⦌ => ModuleCat.of k k)
    (TopCat.toSSetObj₀Equiv.symm x)).hom (1 : k)

end AlgebraicTopology

open AlgebraicTopology in
/-- A chain-level lift of a TFT `Z` valued in `ℤ`-graded `k`-modules (a monoidal functor
`Z : Cob(n + 1) ⥤ GradedObject ℤ (ModuleCat k)` carrying twist cobordisms to the Koszul symmetry):
(i) chain complexes `Z̃(M)` with `H_i Z̃(M) ≅ Z(M)_i` in every degree `i`, so that the graded
`Z(M)` is the homology of `Z̃(M)`; (iii′) chain maps `γ : C_*(B(M, N); k) → Map(Z̃ M, Z̃ N)` (into
`τ_{≥0} Map`, as `C_*` is connective) sending each point `p ∈ B(M, N)`, a bordism `B`, to the cycle
of a chain map `Z̃(p) : Z̃(M) → Z̃(N)` inducing `Z([p])` on homology, which is (ii) for `B`. The
chain map is attached to the point, not to its class: `Z̃(p)` may vary within a class, and `γ` on
a path only joins the chain maps at its ends by a chain homotopy. `M` sits in `W ≃ ℝ^∞` by `ι M`.
See more: Lurie, On the classification of topological field theories, §1.4, p. 19, unnumbered
(condition (iii′)).
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
structure TQFT.ChainLevelLift {k : Type (u + 1)} [Field k]
    (Z : S.Cob ⥤ GradedObject ℤ (ModuleCat.{u + 1} k)) [Z.Monoidal]
    (_hZ : ∀ (Y Y' : S.Cob) (B : Cobordism (Y ⊗ Y' : S.Cob) (Y' ⊗ Y : S.Cob)), S.IsTwist B →
      Functor.LaxMonoidal.μ Z Y Y' ≫ Z.map B.toClass =
        (GradedObject.Monoidal.koszulBraiding (Z.obj Y) (Z.obj Y')).hom ≫
          Functor.LaxMonoidal.μ Z Y' Y)
    (ι : ∀ Y : ClosedOrientedManifold.{u} n, Y → W)
    (_hι : ∀ Y, Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, W) ∞ (ι Y))
    (hW : ¬ FiniteDimensional ℝ W) where
  /-- `Z̃(M)`. -/
  complex : S.Cob → ChainComplex (ModuleCat.{u + 1} k) ℤ
  /-- (i) `H_i Z̃(M) ≅ Z(M)_i` for every `i`. -/
  homologyIso : ∀ (M : S.Cob) (i : ℤ), (complex M).homology i ≅ Z.obj M i
  /-- (iii′) `γ : C_*(B(M, N); k) → Map(Z̃ M, Z̃ N)`. -/
  γ : ∀ M N : ClosedOrientedManifold.{u} n,
    singularChains k (BordismClassifyingSpace W (ι M) (ι N) hW) ⟶
      (internalHom (complex M) (complex N)).connectiveCover
  /-- (ii) The chain map `Z̃(p)` of the bordism `p ∈ B(M, N)`. -/
  pointMap : ∀ (M N : ClosedOrientedManifold.{u} n),
    BordismClassifyingSpace W (ι M) (ι N) hW → (complex M ⟶ complex N)
  /-- (ii) `Z̃(p)` induces `Z([p])` on homology, in every degree. -/
  homologyMap_pointMap : ∀ (M N : ClosedOrientedManifold.{u} n)
    (p : BordismClassifyingSpace W (ι M) (ι N) hW) (i : ℤ),
    HomologicalComplex.homologyMap (pointMap M N p) i ≫ (homologyIso N i).hom =
      (homologyIso M i).hom ≫ Z.map (p.toClass hW) i
  /-- (iii′) on points: `γ(1 · [p])` is the cycle of `Z̃(p)`. -/
  γ_point : ∀ (M N : ClosedOrientedManifold.{u} n) (p : BordismClassifyingSpace W (ι M) (ι N) hW),
    ((γ M N).f 0).hom (singularChains.point k p) = internalHom.cycleOfHom (pointMap M N p)
