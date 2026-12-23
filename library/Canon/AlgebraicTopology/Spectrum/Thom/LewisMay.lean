import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.AlgebraicTopology.Spectrum.DiagramSpace
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Mathlib.AlgebraicTopology.Quasicategory.Basic

universe u

open CategoryTheory Limits Opposite Simplicial OnePoint Filter Topology

noncomputable section

namespace MulAction

variable (M : Type u) [Monoid M] (X : Type u) [MulAction M X]

/-- The `n`-simplices of `B_•(∗, M, X)`: functors `[n] → M ⋉ X`, arrows `m i j` (`m i j = 1` for
`j ≤ i`) with `m i j * m j k = m i k` and objects `x i` with `m i j • x j = x i`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-classifying-space-of-the-units-of-the-sphere-spectrum.
Catalogue: ht-con-universal-spherical-fibration. -/
def barSimplices (n : ℕ) : Set ((Fin (n + 1) → Fin (n + 1) → M) × (Fin (n + 1) → X)) :=
  {p | (∀ i j, j ≤ i → p.1 i j = 1) ∧ (∀ i j k, i ≤ j → j ≤ k → p.1 i j * p.1 j k = p.1 i k) ∧
    ∀ i j, i ≤ j → p.1 i j • p.2 j = p.2 i}

variable [TopologicalSpace M] [TopologicalSpace X]

/-- The simplicial space `B_•(∗, M, X)` (subspace topology), `θ^*` precomposing with `θ`; its
realization is the two-sided bar construction `B(∗, M, X)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-classifying-space-of-the-units-of-the-sphere-spectrum. -/
def barSimplicial : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (barSimplices M X n.unop.len)
  map θ := TopCat.ofHom ⟨fun p => ⟨(fun i j => p.1.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
      fun i => p.1.2 (θ.unop.toOrderHom i)),
      fun _ _ h => p.2.1 _ _ (θ.unop.toOrderHom.monotone h),
      fun _ _ _ h₁ h₂ =>
        p.2.2.1 _ _ _ (θ.unop.toOrderHom.monotone h₁) (θ.unop.toOrderHom.monotone h₂),
      fun _ _ h => p.2.2.2 _ _ (θ.unop.toOrderHom.monotone h)⟩, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M X} {N Y : Type u} [Monoid N] [MulAction N Y] [TopologicalSpace N] [TopologicalSpace Y]

/-- The map `B_•(∗, h, g)` induced by a continuous monoid map `h` and an `h`-equivariant `g`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-universal-spherical-fibration. -/
def barSimplicialMap (h : M →* N) (hh : Continuous h) (g : C(X, Y))
    (hg : ∀ (m : M) (x : X), g (m • x) = h m • g x) : barSimplicial M X ⟶ barSimplicial N Y where
  app _ := TopCat.ofHom ⟨fun p => ⟨(fun i j => h (p.1.1 i j), fun i => g (p.1.2 i)),
      fun i j hij => (congrArg h (p.2.1 i j hij)).trans (map_one h),
      fun i j k h₁ h₂ => (map_mul h _ _).symm.trans (congrArg h (p.2.2.1 i j k h₁ h₂)),
      fun i j hij => (hg _ _).symm.trans (congrArg g (p.2.2.2 i j hij))⟩, by fun_prop⟩
  naturality _ _ _ := rfl

/-- The level `B_n(∗, M, X) × K → B_n(∗, N, Y)`, `((m, x), k) ↦ (h ∘ m, g(x, k))`, of the bar map
for a continuous monoid map `h` and a map `g` with `g(m • x, k) = h m • g(x, k)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def barProdMap {K : Type u} [TopologicalSpace K] (h : M →* N) (g : C(X × K, Y))
    (hg : ∀ (m : M) (x : X) (k : K), g (m • x, k) = h m • g (x, k)) (hh : Continuous h)
    (n : SimplexCategoryᵒᵖ) : C((barSimplicial M X).obj n × K, (barSimplicial N Y).obj n) :=
  ⟨fun q => ⟨(fun i j => h (q.1.1.1 i j), fun i => g (q.1.1.2 i, q.2)),
      fun i j hij => (congrArg h (q.1.2.1 i j hij)).trans (map_one h),
      fun i j k h₁ h₂ => (map_mul h _ _).symm.trans (congrArg h (q.1.2.2.1 i j k h₁ h₂)),
      fun i j hij => (hg _ _ _).symm.trans (congrArg (fun x => g (x, q.2))
        (q.1.2.2.2 i j hij))⟩, by fun_prop⟩

/-- The adjoint `B(∗, M, X) → C(K, B(∗, N, Y))`, `[(m, x), u] ↦ (k ↦ [(h ∘ m, g(x, k)), u])`, of
the realization of the bar map `B_•(∗, h, g)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def barRealizationCurry {K : Type u} [TopologicalSpace K] (h : M →* N) (g : C(X × K, Y))
    (hg : ∀ (m : M) (x : X) (k : K), g (m • x, k) = h m • g (x, k)) (hh : Continuous h) :
    SimplicialObject.geometricRealization.obj (barSimplicial M X) ⟶
      TopCat.of C(K, SimplicialObject.geometricRealization.obj (barSimplicial N Y)) :=
  coend.desc (fun n => TopCat.ofHom (ContinuousMap.curry
    ((coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (barSimplicial N Y)) n).hom.comp ⟨fun q : (_ × _) × K =>
        (barProdMap h g hg hh (op n) (q.1.1, q.2), q.1.2),
          by have := (barProdMap h g hg hh (op n)).continuous; fun_prop⟩))) fun {i j} θ => by
    ext p k
    exact ConcreteCategory.congr_hom (coend.condition ((SimplexCategory.realizationBifunctor
      (𝟭 SimplexCategory)).obj (barSimplicial N Y)) θ) (barProdMap h g hg hh (op j) (p.1, k), p.2)

/-- The map `B(∗, M, X) × K → B(∗, N, Y)`, `([(m, x), u], k) ↦ [(h ∘ m, g(x, k)), u]`: the
realization of the bar map `B_•(∗, h, g)`, continuous for `K` locally compact (exponential law).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def barRealizationProd {K : Type u} [TopologicalSpace K] [LocallyCompactSpace K] (h : M →* N)
    (g : C(X × K, Y)) (hg : ∀ (m : M) (x : X) (k : K), g (m • x, k) = h m • g (x, k))
    (hh : Continuous h) :
    C(SimplicialObject.geometricRealization.obj (barSimplicial M X) × K,
      SimplicialObject.geometricRealization.obj (barSimplicial N Y)) :=
  ContinuousMap.uncurry (barRealizationCurry h g hg hh).hom

end MulAction

/-- The `I_c`-FCP `F` of topological monoids modelling `GL₁ S`: `T(V)` topological monoids (k-ified
product), `T(φ)` monoid maps, `T(V) ≃ₜ F(V)` carrying `1` to `id` and products to composites.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-classifying-space-of-the-units-of-the-sphere-spectrum. -/
structure SphereUnitsMonoidFCP extends SphereUnitsFCP.{u} where
  /-- The monoid structure of `T(V)`. -/
  [monoid : ∀ V, Monoid (fcp.toFunctor.obj V)]
  /-- Multiplication is continuous on the k-ified product. -/
  continuous_mul : ∀ V, @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u}
    (fcp.toFunctor.obj V × fcp.toFunctor.obj V)) _ fun p => p.1 * p.2
  /-- `T(φ)` preserves `1`. -/
  map_one : ∀ {V W : LinearIsometryCat.{u}} (φ : V ⟶ W), (fcp.toFunctor.map φ).hom 1 = 1
  /-- `T(φ)` preserves products. -/
  map_mul : ∀ {V W : LinearIsometryCat.{u}} (φ : V ⟶ W) (x y),
    (fcp.toFunctor.map φ).hom (x * y) = (fcp.toFunctor.map φ).hom x * (fcp.toFunctor.map φ).hom y
  /-- `1 ∈ T(V)` is `id_{S^V}`. -/
  levelHomeomorph_one : ∀ V hV, (levelHomeomorph V hV 1).1 = ContinuousMap.id _
  /-- Products in `T(V)` are composites in `F(V)`. -/
  levelHomeomorph_mul : ∀ V hV x y,
    (levelHomeomorph V hV (x * y)).1 = (levelHomeomorph V hV x).1.comp (levelHomeomorph V hV y).1

attribute [instance] SphereUnitsMonoidFCP.monoid

/-- The cofibre `Y/A` of `A ⊆ Y`: `Y ⊔ ∗` with every `a ∈ A` identified with `∗`, based at the
collapsed point `∗`, so `Y/∅ = Y₊` (as a based space, `X₊/A₊` of `TopPair.plusQuotient`).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def TopCat.collapse (Y : TopCat.{u}) (A : Set Y) : PointedTopCat.{u} :=
  PointedTopCat.of (Quot fun a b : Y ⊕ PUnit.{u + 1} => ∃ y ∈ A, a = .inl y ∧ b = .inr PUnit.unit)
    (Quot.mk _ (.inr PUnit.unit))

/-- The map `Y/A × K → Y'/A'`, `([y], k) ↦ [g(y, k)]`, `(∗, k) ↦ ∗`, of a map `g : Y × K → Y'`
with `g(A × K) ⊆ A'`; continuous for `K` locally compact.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def TopCat.collapseProdMap {Y Y' : TopCat.{u}} {A : Set Y} {A' : Set Y'} {K : Type u}
    [TopologicalSpace K] [LocallyCompactSpace K] (g : C(Y × K, Y'))
    (hg : ∀ y ∈ A, ∀ k, g (y, k) ∈ A') :
    C((Y.collapse A).right × K, (Y'.collapse A').right) where
  toFun p := Quot.lift (Sum.elim (fun y => Quot.mk _ (.inl (g (y, p.2))))
    fun _ => Quot.mk _ (.inr PUnit.unit)) (by
      rintro _ _ ⟨y, hy, rfl, rfl⟩
      exact Quot.sound ⟨_, hg y hy p.2, rfl, rfl⟩) p.1
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_left <|
    ((continuous_quot_mk.comp (continuous_inl.comp g.continuous)).sumElim
      continuous_const).comp (Homeomorph.sumProdDistrib).continuous |>.congr fun p => by
        rcases p with ⟨y | y, k⟩ <;> rfl

/-- The subspace `V ⊆ U` as an object of `I_c`, the source of `ofSubmoduleIncl U V`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def LinearIsometryCat.ofSubmodule (U : LinearIsometryCat.{u}) (V : Submodule ℝ U) :
    LinearIsometryCat.{u} :=
  ⟨V, (Submodule.rank_le V).trans U.rank_le_aleph0⟩

/-- The inclusion `j : V ⊆ W` of subspaces of `U` as a morphism of `I_c`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def LinearIsometryCat.ofSubmoduleInclusion (U : LinearIsometryCat.{u}) {V W : Submodule ℝ U}
    (h : V ≤ W) : ofSubmodule U V ⟶ ofSubmodule U W :=
  ⟨{ toLinearMap := Submodule.inclusion h, norm_map' := fun _ => rfl }⟩

/-- A finite-dimensional subspace is a finite-dimensional object of `I_c`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
instance LinearIsometryCat.finiteDimensional_ofSubmodule (U : LinearIsometryCat.{u})
    (V : Submodule ℝ U) [FiniteDimensional ℝ V] : FiniteDimensional ℝ (ofSubmodule U V) :=
  ‹FiniteDimensional ℝ V›

/-- `σ : S^V × S^{W-V} → S^W`, `(s, a) ↦ s + a` with `∞` absorbing, for `V ⊆ W ⊆ U`
(`S^{W-V}` the one-point compactification of `W ⊓ Vᗮ`).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def LinearIsometryCat.sphereSum {U : LinearIsometryCat.{u}} {V W : Submodule ℝ U} (h : V ≤ W)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ ↥(W ⊓ Vᗮ)] :
    C(OnePoint (ofSubmodule U V) × OnePoint ↥(W ⊓ Vᗮ), OnePoint (ofSubmodule U W)) where
  toFun p := p.2.elim ∞ fun a => p.1.elim ∞ fun v =>
    ((ofSubmoduleInclusion U h).hom v + (ofSubmoduleInclusion U inf_le_left).hom a :)
  continuous_toFun := by
    have pyth {x y : U} (hxy : inner ℝ x y = 0) : ‖x‖ ≤ ‖x + y‖ :=
      (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2
        ((norm_add_sq_eq_norm_sq_add_norm_sq_real hxy).symm ▸
          le_add_of_nonneg_right (mul_self_nonneg _))
    have hv (v : V) (a : ↥(W ⊓ Vᗮ)) : ‖v‖ ≤ ‖v.1 + a.1‖ :=
      pyth (Submodule.inner_right_of_mem_orthogonal v.2 a.2.2)
    have ha (v : V) (a : ↥(W ⊓ Vᗮ)) : ‖a‖ ≤ ‖v.1 + a.1‖ :=
      add_comm a.1 v.1 ▸ pyth (Submodule.inner_left_of_mem_orthogonal v.2 a.2.2)
    have far {R : ℝ} {s : Set (ofSubmodule U W)} (hs : s ⊆ Metric.closedBall 0 R) (v : V)
        (a : ↥(W ⊓ Vᗮ)) (hR : R < ‖v‖ ∨ R < ‖a‖) :
        (((ofSubmoduleInclusion U h).hom v + (ofSubmoduleInclusion U inf_le_left).hom a :) :
          OnePoint (ofSubmodule U W)) ∈ (↑) '' sᶜ ∪ {∞} := by
      refine .inl ⟨_, fun hm => ?_, rfl⟩
      have := mem_closedBall_zero_iff.1 (hs hm)
      rcases hR with hR | hR
      · exact (hR.trans_le (hv v a)).not_ge this
      · exact (hR.trans_le (ha v a)).not_ge this
    have ball {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (R : ℝ) : (↑) '' (Metric.closedBall (0 : E) R)ᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint E) :=
      (hasBasis_nhds_infty).mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
    have big {E : Type u} [NormedAddCommGroup E] {R : ℝ} {e : E}
        (he : (e : OnePoint E) ∈ (↑) '' (Metric.closedBall (0 : E) R)ᶜ ∪ {∞}) : R < ‖e‖ := by
      rcases he with ⟨e', he', he''⟩ | he
      · exact coe_injective he'' ▸ lt_of_not_ge fun h' => he' (mem_closedBall_zero_iff.2 h')
      · exact (coe_ne_infty e he).elim
    rw [continuous_iff_continuousAt]
    rintro ⟨p, q⟩
    induction q using OnePoint.rec with
    | infty =>
      refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun s hs => ?_
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hs.2.isBounded
      filter_upwards [prod_mem_nhds univ_mem (ball R)]
      rintro ⟨p', q'⟩ ⟨-, hq'⟩
      induction q' using OnePoint.rec with
      | infty => exact .inr rfl
      | coe a => induction p' using OnePoint.rec with
        | infty => exact .inr rfl
        | coe v => exact far hR v a (.inr (big hq'))
    | coe a =>
      induction p using OnePoint.rec with
      | infty =>
        refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun s hs => ?_
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hs.2.isBounded
        filter_upwards [prod_mem_nhds (ball R) univ_mem]
        rintro ⟨p', q'⟩ ⟨hp', -⟩
        induction q' using OnePoint.rec with
        | infty => exact .inr rfl
        | coe a => induction p' using OnePoint.rec with
          | infty => exact .inr rfl
          | coe v => exact far hR v a (.inl (big hp'))
      | coe v =>
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff
          (x := (v, a))).1 (continuous_coe.comp
            (((ofSubmoduleInclusion U h).hom.continuous.comp continuous_fst).add
              ((ofSubmoduleInclusion U inf_le_left).hom.continuous.comp
                continuous_snd))).continuousAt

/-- The members `V ∈ A` of an indexing set are finite-dimensional.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 16, unnumbered
(definition of an indexing set).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
instance CoordinateFree.IndexingSet.finiteDimensional {U : Type u} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (A : CoordinateFree.IndexingSet U) (V : A) :
    FiniteDimensional ℝ V.1 :=
  A.finiteDimensional_of_mem V.1 V.2

namespace SphereUnitsMonoidFCP

variable (T : SphereUnitsMonoidFCP.{u})

/-- `T(V)` acts on `S^V` through `T(V) ≃ₜ F(V)`: `x • s = x(s)`, `V` finite-dimensional.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-universal-spherical-fibration. -/
instance sphereAction (V : LinearIsometryCat.{u}) [FiniteDimensional ℝ V] :
    MulAction (T.fcp.toFunctor.obj V) (OnePoint V) where
  smul x s := (T.levelHomeomorph V inferInstance x).1 s
  one_smul s := DFunLike.congr_fun (T.levelHomeomorph_one V inferInstance) s
  mul_smul x y s := DFunLike.congr_fun (T.levelHomeomorph_mul V inferInstance x y) s

/-- The `I_c`-space `BF : V ↦ B(∗, F(V), ∗)`, functorial through the monoid maps `T(φ)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-classifying-space-of-the-units-of-the-sphere-spectrum. -/
def classifyingSpaceFunctor : LinearIsometryCat.{u} ⥤ TopCat.{u} where
  obj V := SimplicialObject.geometricRealization.obj
    (MulAction.barSimplicial (T.fcp.toFunctor.obj V) PUnit.{u + 1})
  map φ := SimplicialObject.geometricRealization.map (MulAction.barSimplicialMap
    ⟨⟨(T.fcp.toFunctor.map φ).hom, T.map_one φ⟩, T.map_mul φ⟩ (T.fcp.toFunctor.map φ).hom.continuous
    (.const _ PUnit.unit) fun _ _ => rfl)
  map_id V := by
    refine (congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun _ =>
      TopCat.ext fun p => ?_))).trans (SimplicialObject.geometricRealization.map_id _)
    apply Subtype.ext; apply Prod.ext
    · funext i j; exact ConcreteCategory.congr_hom (T.fcp.toFunctor.map_id V) (p.1.1 i j)
    · rfl
  map_comp φ ψ := by
    refine (congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun _ =>
      TopCat.ext fun p => ?_))).trans (SimplicialObject.geometricRealization.map_comp _ _)
    apply Subtype.ext; apply Prod.ext
    · funext i j; exact ConcreteCategory.congr_hom (T.fcp.toFunctor.map_comp φ ψ) (p.1.1 i j)
    · rfl

variable (V : LinearIsometryCat.{u}) [FiniteDimensional ℝ V]

/-- `EF(V) = B(∗, F(V), S^V)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-universal-spherical-fibration. -/
def universalSpace : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj
    (MulAction.barSimplicial (T.fcp.toFunctor.obj V) (OnePoint V))

/-- The universal quasifibration `π_V : EF(V) → BF(V)`, induced by `S^V → ∗`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-universal-spherical-fibration. -/
def universalProj : T.universalSpace V ⟶ T.classifyingSpaceFunctor.obj V :=
  SimplicialObject.geometricRealization.map
    (MulAction.barSimplicialMap (MonoidHom.id _) continuous_id (.const _ PUnit.unit) fun _ _ => rfl)

/-- The section `s_V : BF(V) → EF(V)` induced by the basepoint `∗ ↦ ∞` of `S^V`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-universal-spherical-fibration. -/
def universalSection : T.classifyingSpaceFunctor.obj V ⟶ T.universalSpace V :=
  SimplicialObject.geometricRealization.map
    (MulAction.barSimplicialMap (MonoidHom.id _) continuous_id (.const _ ∞) fun x _ => by
      obtain ⟨e, he⟩ := (T.levelHomeomorph V inferInstance x).2
      exact ((congrArg (fun f : C(OnePoint V, OnePoint V) => f ∞) he).symm.trans e.toFun.2).symm)

/-- `MF(V) = S^V/F(V)`, the based homotopy quotient `EF(V)/s_V(BF(V))`, based at the collapsed
section.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def sphereQuotient : PointedTopCat.{u} :=
  (T.universalSpace V).collapse (Set.range (T.universalSection V))

variable {V} {U : LinearIsometryCat.{u}} {X : TopCat.{u}}

/-- `X(V)`: the pullback `{(x, b) | f x = BF(i) b}` of `f : X → BF(U)` along `BF(i)`; for `i` the
inclusion `V ⊆ U = R^∞` it is `f⁻¹(BF(V))`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-induced-filtration-x-v-of-a-map-x-bf-r-infinity. -/
def filtration (f : X ⟶ T.classifyingSpaceFunctor.obj U) (i : V ⟶ U) : TopCat.{u} :=
  TopCat.of {p : X × T.classifyingSpaceFunctor.obj V // f p.1 = T.classifyingSpaceFunctor.map i p.2}

/-- `Z(V)`: the pullback `{(y, e) | pr y = π_V e}` of `X(V) → BF(V) ← EF(V)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-z-v-the-pullback-of-x-v-and-ef-v-over-bf-v. -/
def filtrationPullback (f : X ⟶ T.classifyingSpaceFunctor.obj U) (i : V ⟶ U) : TopCat.{u} :=
  TopCat.of {q : T.filtration f i × T.universalSpace V // q.1.1.2 = T.universalProj V q.2}

/-- The `V`-th space of `TF`: the Thom space `Z(V)/X(V)` of `Z(V) → X(V)`, collapsing the
section `y ↦ (y, s_V(pr y))`, based at the collapsed section.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def thomSpace (f : X ⟶ T.classifyingSpaceFunctor.obj U) (i : V ⟶ U) : PointedTopCat.{u} :=
  (T.filtrationPullback f i).collapse {z | z.1.2 = T.universalSection V z.1.1.1.2}

end SphereUnitsMonoidFCP

namespace SphereUnitsMonoidFCP

open LinearIsometryCat

variable (T : SphereUnitsMonoidFCP.{u}) {U : LinearIsometryCat.{u}} {V W : Submodule ℝ U}

/-- `B(∗, T(j), σ) : EF(V) × S^{W-V} → EF(W)`, `([(m, s), u], a) ↦ [(T(j) ∘ m, σ(s, a)), u]` for
`j : V ⊆ W`, `σ(s, a) = s + a`; `σ` is `T(j)`-equivariant by `SphereUnitsFCP.levelHomeomorph_map`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def sphereBarProd (h : V ≤ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    C(T.universalSpace (ofSubmodule U V) × OnePoint ↥(W ⊓ Vᗮ),
      T.universalSpace (ofSubmodule U W)) :=
  MulAction.barRealizationProd
    ⟨⟨(T.fcp.toFunctor.map (ofSubmoduleInclusion U h)).hom, T.map_one _⟩, T.map_mul _⟩
    (sphereSum h) (fun x s a => by
      have hinf {V : LinearIsometryCat.{u}} [FiniteDimensional ℝ V] (y : T.fcp.toFunctor.obj V) :
          y • (∞ : OnePoint V) = ∞ := by
        obtain ⟨e, he⟩ := (T.levelHomeomorph V inferInstance y).2
        exact (congrArg (fun g : C(OnePoint V, OnePoint V) => g ∞) he).symm.trans e.toFun.2
      induction a using OnePoint.rec with
      | infty => exact (hinf _).symm
      | coe a => induction s using OnePoint.rec with
        | infty =>
          rw [hinf x]
          show (∞ : OnePoint (ofSubmodule U W)) = _ • ∞
          exact (hinf _).symm
        | coe v =>
          refine (T.levelHomeomorph_map inferInstance inferInstance (ofSubmoduleInclusion U h) x v
            ((ofSubmoduleInclusion U inf_le_left).hom a)
            ((Submodule.mem_orthogonal _ _).2 fun w hw => ?_)).symm
          obtain ⟨v', rfl⟩ := hw
          exact (Submodule.inner_right_of_mem_orthogonal v'.2 a.2.2 : inner ℝ v'.1 a.1 = 0))
    (T.fcp.toFunctor.map _).hom.continuous

variable {X : TopCat.{u}} (f : X ⟶ T.classifyingSpaceFunctor.obj U)

/-- `Z(V) × S^{W-V} → Z(W)`, `((x, b), e, a) ↦ ((x, BF(j) b), B(∗, T(j), σ)(e, a))`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def filtrationPullbackProdMap (h : V ≤ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    C(T.filtrationPullback f (ofSubmoduleIncl U V) × OnePoint ↥(W ⊓ Vᗮ),
      T.filtrationPullback f (ofSubmoduleIncl U W)) where
  toFun q := ⟨(⟨(q.1.1.1.1.1, T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)
      q.1.1.1.1.2), q.1.1.1.2.trans ((congrArg (fun φ => T.classifyingSpaceFunctor.map φ
        q.1.1.1.1.2) (Hom.ext (LinearIsometry.ext fun _ => rfl) :
          ofSubmoduleInclusion U h ≫ ofSubmoduleIncl U W = ofSubmoduleIncl U V).symm).trans
        (ConcreteCategory.congr_hom (T.classifyingSpaceFunctor.map_comp _ _) _))⟩,
      T.sphereBarProd h (q.1.1.2, q.2)), by
    have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
        ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
          e := by
      obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
      rcases j with a | b
      · exact ⟨_, _, (ConcreteCategory.congr_hom
          (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
      · exact ⟨b, y, rfl⟩
    have hmap {Y Y' : SimplicialObject TopCat.{u}} (g : Y ⟶ Y') (n : SimplexCategory)
        (p : (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y).obj
          (op n)).obj n) :
        SimplicialObject.geometricRealization.map g
            (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p) =
          coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y') n
            (g.app (op n) p.1, p.2) :=
      ConcreteCategory.congr_hom
        (coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g) n) p
    have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
        [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
        [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
        (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
        (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
          (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
        MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
          (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
          coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
            (MulAction.barSimplicial R S)) n
          (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
      congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
          (MulAction.barSimplicial R S)) => ψ k)
        (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
          coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
    have hproj (e : T.universalSpace (ofSubmodule U V)) (a : OnePoint ↥(W ⊓ Vᗮ)) :
        T.universalProj (ofSubmodule U W) (T.sphereBarProd h (e, a)) =
          T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)
            (T.universalProj (ofSubmodule U V) e) := by
      obtain ⟨n, p, rfl⟩ := hι _ e
      refine (congrArg (T.universalProj _) (hprod _ _ _ _ n p a)).trans ?_
      refine (hmap _ n _).trans ?_
      refine Eq.trans ?_ (congrArg (T.classifyingSpaceFunctor.map _) (hmap _ n p)).symm
      refine Eq.trans ?_ (hmap _ n _).symm
      rfl
    exact (congrArg (T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)) q.1.2).trans
      (hproj _ _).symm⟩
  continuous_toFun := by
    have h₁ := (T.sphereBarProd h).continuous
    have h₂ := (T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)).hom.continuous
    fun_prop

/-- The Lewis–May Thom prespectrum `TF` of `f : X → BF(U)` on an indexing set `A` of `U`:
`TF(V) = Z(V)/X(V)` based at the collapsed section, with structure maps
`TF(V) ∧ S^{W-V} → TF(W)`, `([((x, b), e)], a) ↦ [((x, BF(j) b), B(∗, T(j), σ)(e, a))]`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
def thomPrespectrum (A : CoordinateFree.IndexingSet U) : CoordinateFree.Prespectrum.{u, u} A :=
  have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
      ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
        e := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
    rcases j with a | b
    · exact ⟨_, _, (ConcreteCategory.congr_hom
        (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
    · exact ⟨b, y, rfl⟩
  have hmap {Y Y' : SimplicialObject TopCat.{u}} (g : Y ⟶ Y') (n : SimplexCategory)
      (p : (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y).obj
        (op n)).obj n) :
      SimplicialObject.geometricRealization.map g
          (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y') n
          (g.app (op n) p.1, p.2) :=
    ConcreteCategory.congr_hom
      (coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g) n) p
  have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
      [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
      [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
      (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
      (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
      MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
          (MulAction.barSimplicial R S)) n
          (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
    congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial R S)) => ψ k)
      (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
        coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
  have hsec {V W : Submodule ℝ U} (h : V ≤ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
      (b : T.classifyingSpaceFunctor.obj (ofSubmodule U V)) (a : OnePoint ↥(W ⊓ Vᗮ)) :
      T.sphereBarProd h (T.universalSection (ofSubmodule U V) b, a) =
        T.universalSection (ofSubmodule U W)
          (T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h) b) := by
    obtain ⟨n, p, rfl⟩ := hι _ b
    refine (congrArg (fun e => T.sphereBarProd h (e, a)) (hmap _ n p)).trans ?_
    refine (hprod _ _ _ _ n _ a).trans ?_
    refine Eq.trans ?_ (congrArg (T.universalSection _) (hmap _ n p)).symm
    refine Eq.trans ?_ (hmap _ n _).symm
    refine congrArg (fun q => coend.ι ((SimplexCategory.realizationBifunctor.{u}
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial _ _)) n (q, p.2))
      (Subtype.ext (Prod.ext rfl (funext fun _ => ?_)))
    induction a using OnePoint.rec <;> rfl
  have hinf {V W : Submodule ℝ U} (h : V ≤ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
      (e : T.universalSpace (ofSubmodule U V)) :
      T.sphereBarProd h (e, ∞) = T.universalSection (ofSubmodule U W)
        (T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)
          (T.universalProj (ofSubmodule U V) e)) := by
    obtain ⟨n, p, rfl⟩ := hι _ e
    refine (hprod _ _ _ _ n p ∞).trans ?_
    refine Eq.trans ?_ (congrArg (T.universalSection _) (congrArg (T.classifyingSpaceFunctor.map _)
      (hmap _ n p))).symm
    refine Eq.trans ?_ (congrArg (T.universalSection _) (hmap _ n _)).symm
    refine Eq.trans ?_ (hmap _ n _).symm
    rfl
  have hself {V : Submodule ℝ U} [FiniteDimensional ℝ V]
      (e : T.universalSpace (ofSubmodule U V)) :
      T.sphereBarProd (le_refl V) (e, ((0 : ↥(V ⊓ Vᗮ)) : OnePoint ↥(V ⊓ Vᗮ))) = e := by
    obtain ⟨n, p, rfl⟩ := hι _ e
    refine (hprod _ _ _ _ n p _).trans
      (congrArg (fun q => coend.ι ((SimplexCategory.realizationBifunctor.{u}
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial _ _)) n (q, p.2))
        (Subtype.ext (Prod.ext (funext₂ fun i j => ?_) (funext fun i => ?_))))
    · exact (congrArg (fun φ => (T.fcp.toFunctor.map φ).hom (p.1.1.1 i j))
        (Hom.ext (LinearIsometry.ext fun _ => rfl) :
          ofSubmoduleInclusion U (le_refl V) = 𝟙 _)).trans
        (ConcreteCategory.congr_hom (T.fcp.toFunctor.map_id _) _)
    · change sphereSum (le_refl V) (p.1.1.2 i, _) = p.1.1.2 i
      generalize p.1.1.2 i = s
      induction s using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (add_zero v.1))
  have htrans {V₁ V₂ V₃ : Submodule ℝ U} [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
      [FiniteDimensional ℝ V₃] (h₁₂ : V₁ ≤ V₂) (h₂₃ : V₂ ≤ V₃)
      (e : T.universalSpace (ofSubmodule U V₁)) (a : ↥(V₂ ⊓ V₁ᗮ)) (b : ↥(V₃ ⊓ V₂ᗮ)) :
      T.sphereBarProd h₂₃ (T.sphereBarProd h₁₂ (e, a), b) =
        T.sphereBarProd (h₁₂.trans h₂₃) (e, (⟨a + b, add_mem (h₂₃ a.2.1) b.2.1,
          add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩ : ↥(V₃ ⊓ V₁ᗮ))) := by
    obtain ⟨n, p, rfl⟩ := hι _ e
    refine (congrArg (fun e => T.sphereBarProd h₂₃ (e, b)) (hprod _ _ _ _ n p _)).trans ?_
    refine (hprod _ _ _ _ n _ _).trans ?_
    refine Eq.trans ?_ (hprod _ _ _ _ n p _).symm
    refine congrArg (fun q => coend.ι ((SimplexCategory.realizationBifunctor.{u}
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial _ _)) n (q, p.2))
      (Subtype.ext (Prod.ext (funext₂ fun i j => ?_) (funext fun i => ?_)))
    · exact (ConcreteCategory.congr_hom (T.fcp.toFunctor.map_comp _ _) _).symm.trans
        (congrArg (fun φ => (T.fcp.toFunctor.map φ).hom (p.1.1.1 i j))
          (Hom.ext (LinearIsometry.ext fun _ => rfl)))
    · change sphereSum h₂₃ (sphereSum h₁₂ (p.1.1.2 i, _), _) = sphereSum _ (p.1.1.2 i, _)
      generalize p.1.1.2 i = s
      induction s using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc v.1 a.1 b.1))
  { space V := (T.thomSpace f (ofSubmoduleIncl U V.1)).right
    base V := (T.thomSpace f (ofSubmoduleIncl U V.1)).pt
    structureMap V W h := TopCat.collapseProdMap (T.filtrationPullbackProdMap f h) fun z hz a =>
      (congrArg (fun e => T.sphereBarProd h (e, a)) hz).trans (hsec h _ _)
    structureMap_base _ _ _ _ := rfl
    structureMap_infty V W h x := by
      obtain ⟨s, rfl⟩ := Quot.exists_rep x
      rcases s with z | z
      · exact Quot.sound ⟨_, (hinf h _).trans (congrArg (fun b =>
          T.universalSection _ (T.classifyingSpaceFunctor.map _ b)) z.2.symm), rfl, rfl⟩
      · rfl
    structureMap_self V x := by
      obtain ⟨s, rfl⟩ := Quot.exists_rep x
      rcases s with z | z
      · refine congrArg (fun z => (Quot.mk _ (Sum.inl z) :
          (T.thomSpace f (ofSubmoduleIncl U V.1)).right)) (Subtype.ext (Prod.ext (Subtype.ext
            (Prod.ext rfl ?_)) (hself _)))
        exact (congrArg (fun φ => T.classifyingSpaceFunctor.map φ z.1.1.1.2)
          (Hom.ext (LinearIsometry.ext fun _ => rfl) : ofSubmoduleInclusion U le_rfl = 𝟙 _)).trans
          (ConcreteCategory.congr_hom (T.classifyingSpaceFunctor.map_id _) _)
      · rfl
    structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
      obtain ⟨s, rfl⟩ := Quot.exists_rep x
      rcases s with z | z
      · refine congrArg (fun z => (Quot.mk _ (Sum.inl z) :
          (T.thomSpace f (ofSubmoduleIncl U V₃.1)).right)) (Subtype.ext (Prod.ext (Subtype.ext
            (Prod.ext rfl ?_)) (htrans h₁₂ h₂₃ _ a b)))
        exact (ConcreteCategory.congr_hom (T.classifyingSpaceFunctor.map_comp _ _) _).symm.trans
          (congrArg (fun φ => T.classifyingSpaceFunctor.map φ z.1.1.1.2)
            (Hom.ext (LinearIsometry.ext fun _ => rfl)))
      · rfl }

/-- The Lewis–May Thom spectrum `MF = ℓ(TF)` of `f : X → BF(U)` on an indexing set `A` of `U`:
the spectrum associated to the prespectrum `TF`, recorded by its universal property (as for `ℓ` in
`Canon.AlgebraicTopology.Spectrum.SmashProduct`): a spectrum `MF` and a map `η : TF → MF` of
prespectra through which every map from `TF` to a spectrum factors uniquely.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 22).
Catalogue: ht-con-lewis-may-thom-spectrum-functor. -/
structure ThomSpectrum (A : CoordinateFree.IndexingSet U) where
  /-- The spectrum `MF`. -/
  spectrum : CoordinateFree.Spectrum.{u, u} A
  /-- The unit `η : TF → MF`. -/
  unit : T.thomPrespectrum f A ⟶ spectrum.obj
  /-- Every map `TF → E` to a spectrum is `η ≫ g` for a unique map of spectra `g : MF → E`. -/
  universal : ∀ E : CoordinateFree.Spectrum.{u, u} A,
    Function.Bijective fun g : spectrum ⟶ E => unit ≫ g.hom

end SphereUnitsMonoidFCP

namespace CategoryTheory.SimplicialObject

/-- `BG` of a simplicial monoid `G` (a strict model of a monoidal ∞-groupoid): the diagonal of
`[p] ↦ B_•(G_p)`, `n`-simplices the functors `[n] → BGₙ`; its only vertex is `∗`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
p. 5, prose (before Theorem 1.17).
Catalogue: ht-con-classifying-space-delooping-of-a-group-like-a-space. -/
def delooping (G : SimplicialObject MonCat.{u}) : SSet.{u} where
  obj n := MulAction.barSimplices (G.obj n) PUnit.{u + 1} n.unop.len
  map θ := TypeCat.ofHom fun p => ⟨(fun i j =>
      (G.map θ).hom (p.1.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)), fun _ => PUnit.unit),
    fun _ _ h => (congrArg (G.map θ).hom (p.2.1 _ _ (θ.unop.toOrderHom.monotone h))).trans
      (map_one (G.map θ).hom),
    fun _ _ _ h₁ h₂ => (map_mul (G.map θ).hom _ _).symm.trans (congrArg (G.map θ).hom
      (p.2.2.1 _ _ _ (θ.unop.toOrderHom.monotone h₁) (θ.unop.toOrderHom.monotone h₂))),
    fun _ _ _ => rfl⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    apply Subtype.ext; apply Prod.ext
    · funext i j; exact ConcreteCategory.congr_hom (G.map_id n) _
    · rfl
  map_comp θ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    apply Subtype.ext; apply Prod.ext
    · funext i j; exact ConcreteCategory.congr_hom (G.map_comp θ ψ) _
    · rfl

/-- The vertex `∗` of `BG`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
p. 5, prose (before Theorem 1.17).
Catalogue: ht-con-classifying-space-delooping-of-a-group-like-a-space. -/
def deloopingPt (G : SimplicialObject MonCat.{u}) : (delooping G) _⦋0⦌ :=
  ⟨(fun _ _ => 1, fun _ => PUnit.unit), fun _ _ _ => rfl, fun _ _ _ _ _ => mul_one 1,
    fun _ _ _ => rfl⟩

/-- An action of `G` on an object `x` of an ∞-category `C`: a functor `BG → C` with `∗ ↦ x`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
p. 5, prose (before Theorem 1.17).
Catalogue: ht-con-classifying-space-delooping-of-a-group-like-a-space. -/
def DeloopingAction (G : SimplicialObject MonCat.{u}) (C : SSet.{u}) [C.Quasicategory]
    (x : C _⦋0⦌) : Type u :=
  {F : delooping G ⟶ C // F.app (op ⦋0⦌) (deloopingPt G) = x}

end CategoryTheory.SimplicialObject
