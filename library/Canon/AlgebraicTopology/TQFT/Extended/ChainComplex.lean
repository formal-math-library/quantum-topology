import Canon.AlgebraicTopology.TQFT.Extended.Basic
import Canon.Algebra.Homology.ChainComplex.Hom
import Canon.Algebra.Homology.TensorProduct
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Basic

open CategoryTheory MonoidalCategory Set Manifold ClosedOrientedManifold
open scoped ContDiff

noncomputable section

universe u v w

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable (k : Type v) [Field k] {n : ℕ} {C : OrientedBordismCategory.{u} n}

/-- A chain-complex valued TFT in the naive sense (as we read it, not the definition the source itself takes to be correct): a symmetric
monoidal functor `Z : Cob(n + 1) → Chain(k)`, i.e. a functor with `Z(M) ⊗ Z(N) ≅ Z(M ⊔ N)` natural,
`Z(∅) ≅ k[0]`, left and right unital, associative, carrying twist cobordisms to the Koszul
symmetry. Associativity is imposed on generators `x ⊗ y ⊗ z` (Mathlib's associator of `ℤ`-graded
complexes is not available). Diffeomorphic bordisms (rel boundary) give equal chain maps, as
morphisms of `Cob(n + 1)` are diffeomorphism classes.
See more: Lurie, On the classification of topological field theories, Incorrect Definition 1.4.2.
Catalogue: qt-def-chain-complex-valued-topological-field-theory-naive-incorrec. -/
structure NaiveChainTFT (S : DisjointUnionMonoidal C) where
  /-- The underlying functor `Cob(n + 1) → Chain(k)`. -/
  toFunctor : S.Cob ⥤ ChainComplex (ModuleCat.{v} k) ℤ
  /-- `Z(M) ⊗ Z(N) ≅ Z(M ⊔ N)`. -/
  μIso : ∀ M N : S.Cob,
    HomologicalComplex.tensorObj (toFunctor.obj M) (toFunctor.obj N) ≅ toFunctor.obj (M ⊗ N)
  μIso_natural : ∀ {M M' N N' : S.Cob} (f : M ⟶ M') (g : N ⟶ N'),
    HomologicalComplex.tensorHom (toFunctor.map f) (toFunctor.map g) ≫ (μIso M' N').hom =
      (μIso M N).hom ≫ toFunctor.map (f ⊗ₘ g)
  /-- `k[0] ≅ Z(∅)`. -/
  εIso : HomologicalComplex.tensorUnit (ModuleCat.{v} k) (ComplexShape.down ℤ) ≅
    toFunctor.obj (𝟙_ S.Cob)
  left_unitality : ∀ M : S.Cob, (HomologicalComplex.leftUnitor (toFunctor.obj M)).inv ≫
      HomologicalComplex.tensorHom εIso.hom (𝟙 (toFunctor.obj M)) ≫ (μIso (𝟙_ S.Cob) M).hom =
    toFunctor.map (λ_ M).inv
  right_unitality : ∀ M : S.Cob, (HomologicalComplex.rightUnitor (toFunctor.obj M)).inv ≫
      HomologicalComplex.tensorHom (𝟙 (toFunctor.obj M)) εIso.hom ≫ (μIso M (𝟙_ S.Cob)).hom =
    toFunctor.map (ρ_ M).inv
  /-- Associativity on generators: for `x ∈ Z(M)_p`, `y ∈ Z(N)_q`, `z ∈ Z(L)_r`,
  `Z(α)(μ(μ(x ⊗ y) ⊗ z)) = μ(x ⊗ μ(y ⊗ z))`. -/
  associativity : ∀ (M N L : S.Cob) (p q r : ℤ) (x : (toFunctor.obj M).X p)
      (y : (toFunctor.obj N).X q) (z : (toFunctor.obj L).X r),
    (((μIso (M ⊗ N) L).hom ≫ toFunctor.map (α_ M N L).hom).f (p + q + r)).hom
      ((HomologicalComplex.ιTensorObj (toFunctor.obj (M ⊗ N)) (toFunctor.obj L) (p + q) r _
        rfl).hom
        (((μIso M N).hom.f (p + q)).hom
          ((HomologicalComplex.ιTensorObj (toFunctor.obj M) (toFunctor.obj N) p q _ rfl).hom
            (x ⊗ₜ[k] y)) ⊗ₜ[k] z)) =
    ((μIso M (N ⊗ L)).hom.f (p + q + r)).hom
      ((HomologicalComplex.ιTensorObj (toFunctor.obj M) (toFunctor.obj (N ⊗ L)) p (q + r) _
        (add_assoc p q r).symm).hom
        (x ⊗ₜ[k] ((μIso N L).hom.f (q + r)).hom
          ((HomologicalComplex.ιTensorObj (toFunctor.obj N) (toFunctor.obj L) q r _ rfl).hom
            (y ⊗ₜ[k] z))))
  symmetry : ∀ (M N : S.Cob)
      (W : Cobordism (S.monoidal.tensorObj M N) (S.monoidal.tensorObj N M)),
    S.IsTwist W → (μIso M N).hom ≫ toFunctor.map (W.toClass : (M ⊗ N : S.Cob) ⟶ N ⊗ M) =
      (ChainComplex.koszulBraiding (toFunctor.obj M) (toFunctor.obj N)).hom ≫ (μIso N M).hom

namespace ChainComplex

variable {k}

/-- `δ : B ⊗ X → Y` is adjoint to `γ : B → Map(X, Y)`: `δ(b ⊗ x) = γ(b)(x)` for `b ∈ B_p`, `x ∈ X_q`
(no sign: the Koszul signs of `d(b ⊗ x)` and of `d` on `Map(X, Y)` cancel). For `B = C_*(B(M,N); k)`
its homology gives the operations `H_p(B(M, N); k) ⊗ Z(M) → Z(N)`.
See more: Lurie, On the classification of topological field theories, Remark 1.4.4.
Catalogue: qt-con-equivalent-description-of-via-c-b-m-n-k-z-m-z-n. -/
def internalHom.IsAdjunct {B X Y : ChainComplex (ModuleCat.{v} k) ℤ} (γ : B ⟶ internalHom X Y)
    (δ : HomologicalComplex.tensorObj B X ⟶ Y) : Prop :=
  ∀ (p q m : ℤ) (h : p + q = m) (b : B.X p) (x : X.X q),
    (δ.f m).hom ((HomologicalComplex.ιTensorObj B X p q m h).hom (b ⊗ₜ[k] x)) =
      (internalHom.component ((γ.f p).hom b) q m (by omega)).hom x

/-- The connective cover `τ_{≥0} U` of a `ℤ`-graded chain complex, as an `ℕ`-graded one: `U_m` in
degree `m > 0` and the cycles `ker (U_0 → U_{-1})` in degree `0`.
See more: Lurie, On the classification of topological field theories, §1.4, prose (within Incorrect
Definition 1.4.5).
Catalogue: qt-con-topological-category-of-chain-complexes-chain-t-k. -/
def connectiveCover (U : ChainComplex (ModuleCat.{v} k) ℤ) : ChainComplex (ModuleCat.{v} k) ℕ :=
  ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj U).truncLE'
    ComplexShape.embeddingDownNat

/-- The generalised Eilenberg–MacLane space `K(U)`, with `π_m K(U) ≅ H_m(U)` for `m ≥ 0`: the
geometric realisation of the simplicial `k`-module that Dold–Kan assigns to `τ_{≥0} U`.
See more: Lurie, On the classification of topological field theories, §1.4, prose (within Incorrect
Definition 1.4.5).
Catalogue: qt-con-topological-category-of-chain-complexes-chain-t-k. -/
def eilenbergMacLaneSpace (U : ChainComplex (ModuleCat.{v} k) ℤ) : TopCat.{v} :=
  SSet.toTop.obj (AlgebraicTopology.DoldKan.Γ₀.obj U.connectiveCover ⋙ forget (ModuleCat.{v} k))

/-- The vertex of `K(U)` given by `z ∈ (τ_{≥0} U)_0 = Z_0(U)`: the `0`-simplex of the Dold–Kan
simplicial module in which `z` lies (its nondegenerate summand in degree `0`), realised as the
image of the point `|Δ[0]|`.
See more: Lurie, On the classification of topological field theories, §1.4, prose (within Incorrect
Definition 1.4.5).
Catalogue: qt-con-topological-category-of-chain-complexes-chain-t-k. -/
def eilenbergMacLaneSpace.vertex {U : ChainComplex (ModuleCat.{v} k) ℤ}
    (z : U.connectiveCover.X 0) : U.eilenbergMacLaneSpace :=
  SSet.toTop.map (SSet.yonedaEquiv.symm
    (((AlgebraicTopology.DoldKan.Γ₀.splitting U.connectiveCover).ι 0).hom z)) default

open CochainComplex.HomComplex in
/-- A chain map `f : V → W` as a degree-`0` cycle of `Map(V, W)`, i.e. as an element of
`(τ_{≥0} Map(V, W))_0`; its vertex in `K(Map(V, W))` is the point of `f` in `Chain^t(k)`.
See more: Lurie, On the classification of topological field theories, §1.4, prose (within Incorrect
Definition 1.4.5).
Catalogue: qt-con-topological-category-of-chain-complexes-chain-t-k. -/
def internalHom.cycleOfHom {V W : ChainComplex (ModuleCat.{v} k) ℤ} (f : V ⟶ W) :
    (internalHom V W).connectiveCover.X 0 :=
  let K := (cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj (internalHom V W)
  ((K.truncLE'XIsoCycles ComplexShape.embeddingDownNat (i := 0) (i' := 0)
    (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero])
    (ComplexShape.embeddingDownNat.boundaryLE (k' := 1)
      (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero,
        ComplexShape.up_Rel, zero_add])
      (fun i h => by simp only [ComplexShape.embeddingDownNat_f] at h; omega))).inv.hom
    ((K.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton k (K.X 0)
      (Cochain.ofHom ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map f))))
      1 (by simp only [CochainComplex.next, zero_add]) (by
        ext1
        refine LinearMap.ext_ring ?_
        change δ (-(-0)) (-(-1)) ((1 : k) • Cochain.ofHom
          ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map f)) = 0
        rw [one_smul]
        exact δ_ofHom (C := ModuleCat.{v} k) _)).hom 1))

end ChainComplex

open ChainComplex in
/-- The topological category `Chain^t(k)`: chain complexes of `k`-vector spaces, enriched in
topological spaces, the space of maps `V → W` being `K(Map(V, W))`. Composition (Eilenberg–Zilber on
`Map`) is not in Mathlib and is carried as the enrichment, pinned on vertices: the identity point of
`V` is the vertex of `𝟙 V`, and the composite of the vertices of `f` and `g` is the vertex of
`f ≫ g`.
See more: Lurie, On the classification of topological field theories, §1.4, prose (within Incorrect
Definition 1.4.5).
Catalogue: qt-con-topological-category-of-chain-complexes-chain-t-k. -/
structure TopologicalChainCategory where
  /-- The topological enrichment. -/
  toEnriched : EnrichedCategory TopCat.{v} (ChainComplex (ModuleCat.{v} k) ℤ)
  /-- `Hom(V, W) ≅ K(Map(V, W))`. -/
  homIso : ∀ V W, toEnriched.Hom V W ≅ (internalHom V W).eilenbergMacLaneSpace
  homIso_id : ∀ V, (homIso V V).hom (toEnriched.id V PUnit.unit) =
    eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (𝟙 V))
  homIso_comp : ∀ {U V W} (f : U ⟶ V) (g : V ⟶ W), (homIso U W).hom (toEnriched.comp U V W
      ((homIso U V).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom f)),
        (homIso V W).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom g)))) =
    eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (f ≫ g))

/-- The chain complex `C_•` of commutative monoids: `C_d` the isomorphism classes of compact
oriented `d`-manifolds with boundary under `⊔`, `∂ : C_{d+1} → C_d`. A `(d+1)`-manifold `W` with
boundary `Y` is a bordism from an empty manifold to `Y`; `[W] = 0` iff `W = ∅`, so `Z_d = ker ∂`
consists of the closed classes. `∂[W] = [Y]`: for `d = 0` with `Y` a closed `0`-manifold; for
`d > 0`, `[Y] ∈ C_d` is the class of any bordism `W'` between empty manifolds (on the corner model)
whose total space is orientation-preservingly diffeomorphic to `Y`.
See more: Lurie, On the classification of topological field theories, §3.3, p. 61, prose.
See more: Lurie, On the classification of topological field theories, p. 61, prose.
Catalogue: qt-con-chain-complex-of-commutative-monoids-of-oriented-manifolds-w. -/
structure OrientedManifoldChainComplex where
  /-- `C_d`. -/
  C : ℕ → Type (u + 1)
  [addCommMonoid : ∀ d, AddCommMonoid (C d)]
  /-- `∂ : C_{d+1} → C_d`. -/
  boundary : ∀ d, C (d + 1) →+ C d
  boundary_boundary : ∀ d x, boundary d (boundary (d + 1) x) = 0
  /-- The class of a closed oriented `0`-manifold. -/
  cls₀ : ClosedOrientedManifold.{u} 0 → C 0
  /-- The class of `W`, an oriented `(m+1)`-manifold with boundary `Y` (empty incoming end `E`). -/
  cls : ∀ {m} {E Y : ClosedOrientedManifold.{u} m}, IsEmpty E → Cobordism E Y → C (m + 1)
  cls₀_surjective : Function.Surjective cls₀
  cls_surjective : ∀ m (x : C (m + 1)), ∃ (E Y : ClosedOrientedManifold.{u} m) (h : IsEmpty E)
    (W : Cobordism E Y), cls h W = x
  cls₀_eq_iff : ∀ M M', cls₀ M = cls₀ M' ↔ ∃ φ : Diffeomorph (𝓡 0) (𝓡 0) M M' ∞,
    M.orientation.IsPreservedBy M'.orientation φ
  cls_eq_iff : ∀ {m} {E Y E' Y' : ClosedOrientedManifold.{u} m} (h : IsEmpty E) (h' : IsEmpty E')
    (W : Cobordism E Y) (W' : Cobordism E' Y'), cls h W = cls h' W' ↔
      ∃ φ : Diffeomorph (𝓑 m) (𝓑 m) W.W W'.W ∞, W.orientation.IsPreservedBy W'.orientation φ
  cls₀_eq_zero_iff : ∀ M, cls₀ M = 0 ↔ IsEmpty M
  cls_eq_zero_iff : ∀ {m} {E Y : ClosedOrientedManifold.{u} m} (h : IsEmpty E)
    (W : Cobordism E Y), cls h W = 0 ↔ IsEmpty W.W
  cls₀_add : ∀ (M M' M'' : ClosedOrientedManifold.{u} 0) (i : M → M'') (i' : M' → M''),
    Topology.IsOpenEmbedding i → Topology.IsOpenEmbedding i' → IsCompl (range i) (range i') →
    M.orientation.IsPreservedBy M''.orientation i →
      M'.orientation.IsPreservedBy M''.orientation i' → cls₀ M'' = cls₀ M + cls₀ M'
  cls_add : ∀ {m} {E Y E' Y' E'' Y'' : ClosedOrientedManifold.{u} m} (h : IsEmpty E)
    (h' : IsEmpty E') (h'' : IsEmpty E'') (W : Cobordism E Y) (W' : Cobordism E' Y')
    (V : Cobordism E'' Y'') a a' b b', V.IsDisjointUnion W W' a a' b b' →
      cls h'' V = cls h W + cls h' W'
  boundary_cls_zero : ∀ {E Y : ClosedOrientedManifold.{u} 0} (h : IsEmpty E) (W : Cobordism E Y),
    boundary 0 (cls h W) = cls₀ Y
  boundary_cls_eq_zero_iff : ∀ {m} {E Y : ClosedOrientedManifold.{u} (m + 1)} (h : IsEmpty E)
    (W : Cobordism E Y), boundary (m + 1) (cls h W) = 0 ↔ IsEmpty Y
  /-- `∂[W] = [W']` for `W'` a bordism between empty manifolds whose total space is
  orientation-preservingly diffeomorphic to `Y = ∂W` (orientations compared across the models
  `𝓡 (m + 1)` and `𝓡 m × [0, ∞)` through `mfderiv`). -/
  boundary_cls_succ : ∀ {m} {E Y : ClosedOrientedManifold.{u} (m + 1)} (h : IsEmpty E)
      (W : Cobordism E Y) {E' Y' : ClosedOrientedManifold.{u} m} (h' : IsEmpty E') (_ : IsEmpty Y')
      (W' : Cobordism E' Y') (φ : Diffeomorph (𝓡 (m + 1)) (𝓑 m) Y W'.W ∞),
    (∀ x (b : Module.Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡 (m + 1)) x))
      (b' : Module.Basis (Fin (m + 1)) ℝ (TangentSpace (𝓑 m) (φ x))),
      (∀ i, b' i = mfderiv (𝓡 (m + 1)) (𝓑 m) φ x (b i)) →
        (b.orientation = Y.orientation.toFun x ↔ b'.orientation = W'.orientation.toFun (φ x))) →
    boundary (m + 1) (cls h W) = cls h' W'

attribute [instance] OrientedManifoldChainComplex.addCommMonoid
