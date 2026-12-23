import Canon.Geometry.Manifold.MorseTheory.FramedFunction
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set CategoryTheory Simplicial Manifold Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism

variable {EM HM EX HX EB HB : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] [NormedAddCommGroup EB]
  [NormedSpace ℝ EB] [TopologicalSpace HB] (IM : ModelWithCorners ℝ EM HM) (M : Type u)
  [TopologicalSpace M] [ChartedSpace HM M] (IX : ModelWithCorners ℝ EX HX)
  (IB : ModelWithCorners ℝ EB HB)

/-- An object of `B(M)`: a compact Hausdorff manifold `X` with a diffeomorphism `∂X ≃ M`, a smooth
embedding `M → X` with image `∂X` (so `X` is closed when `M = ∅`).
See more: Lurie, On the classification of topological field theories, §3.4, unnumbered.
See more: Lurie, On the classification of topological field theories, §3.4, p. 70, prose.
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
structure BoundedManifold where
  /-- The underlying manifold `X`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace HX carrier]
  [isManifold : IsManifold IX ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The identification `M ≃ ∂X`. -/
  boundaryMap : M → carrier
  isSmoothEmbedding : IsSmoothEmbedding IM IX ∞ boundaryMap
  range_boundaryMap : range boundaryMap = IX.boundary carrier

attribute [instance] BoundedManifold.topologicalSpace BoundedManifold.chartedSpace
  BoundedManifold.isManifold BoundedManifold.compactSpace BoundedManifold.t2Space

variable {IM M IX} in
/-- A 1-morphism `X → X'` of `B(M)`: a compact Hausdorff `B` with
`∂B ≃ X ⊔_M (M × [0,1]) ⊔_M X'`, trivial along `M`: `X`, `X'` embedded disjointly, glued to the
collar `M × [0,1]` at its two ends; all three are smooth embeddings (`[0,1]` is a manifold on
`𝓡∂ 1`, `M × [0,1]` one on `IM.prod (𝓡∂ 1)`).
See more: Lurie, On the classification of topological field theories, §3.4, unnumbered.
See more: Lurie, On the classification of topological field theories, §3.4, p. 70, prose.
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
structure RelBordism (X X' : BoundedManifold.{u} IM M IX) where
  /-- The underlying manifold `B`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace HB carrier]
  [isManifold : IsManifold IB ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The incoming boundary `X ↪ ∂B`. -/
  incoming : X.carrier → carrier
  /-- The outgoing boundary `X' ↪ ∂B`. -/
  outgoing : X'.carrier → carrier
  /-- The collar `M × [0,1] ↪ ∂B`. -/
  collar : M × unitInterval → carrier
  isSmoothEmbedding_incoming : IsSmoothEmbedding IX IB ∞ incoming
  isSmoothEmbedding_outgoing : IsSmoothEmbedding IX IB ∞ outgoing
  isSmoothEmbedding_collar : IsSmoothEmbedding (IM.prod (𝓡∂ 1)) IB ∞ collar
  disjoint_range : Disjoint (range incoming) (range outgoing)
  collar_zero (m : M) : collar (m, 0) = incoming (X.boundaryMap m)
  collar_one (m : M) : collar (m, 1) = outgoing (X'.boundaryMap m)
  boundary_eq : IB.boundary carrier = range incoming ∪ range collar ∪ range outgoing

attribute [instance] RelBordism.topologicalSpace RelBordism.chartedSpace RelBordism.isManifold
  RelBordism.compactSpace RelBordism.t2Space

variable {IM M IX IB} {X X' : BoundedManifold.{u} IM M IX}

/-- `f ∈ Fun(B)`: `f : B → [0,1]` with `f⁻¹{0} = X`, `f⁻¹{1} = X'`, `f(m, t) = t` on the collar,
and no critical points on `∂B`.
See more: Lurie, On the classification of topological field theories, p. 72, prose.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def RelBordism.IsAdapted (W : RelBordism IB X X') (f : W.carrier → ℝ) : Prop :=
  range f ⊆ Icc 0 1 ∧ f ⁻¹' {0} = range W.incoming ∧ f ⁻¹' {1} = range W.outgoing ∧
    (∀ p, f (W.collar p) = p.2) ∧ ∀ b ∈ IB.boundary W.carrier, IsRegularPoint IB 𝓘(ℝ) f b

variable [FiniteDimensional ℝ EB]

/-- The framed functions on `B` (Definition 3.4.4): framed functions whose function lies in
`Fun(B)`.
See more: Lurie, On the classification of topological field theories, p. 72, prose.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
abbrev RelBordism.FramedFunctions (W : RelBordism IB X X') : Type u :=
  {F : FramedFunction IB W.carrier // W.IsAdapted F.toFun}

open Classical in
/-- Helper (the framing of `Fun^fr(B)`): the `i`-th framing vector `vᵢ ∈ T_b B` of `F` at `b`
(numbered from `0`), and `0` when `b` is a regular point or `i` is at least the index.
See more: Lurie, On the classification of topological field theories, p. 72, prose.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def _root_.Manifold.FramedFunction.framingVector {B : Type*} [TopologicalSpace B]
    [ChartedSpace HB B] (F : FramedFunction IB B) (b : B) (i : ℕ) : TangentSpace IB b :=
  if h : ¬ IsRegularPoint IB 𝓘(ℝ) F.toFun b ∧ i < morseIndex IB F.toFun b then
    F.frame b h.1 ⟨i, h.2⟩ else 0

/-- Helper (the framing condition on a simplex of `Fun^fr(B)`): a family `t ↦ F_t`, `t ∈ T`, of
framed functions on `B` is *framed* (Igusa) if
(1) for each `i`, `(t, b) ↦ vᵢ(F_t, b)` is continuous, as a map to the tangent bundle `TB`, on the
critical points `(t, b)` of index `> i` (so the frames vary continuously along the critical locus);
(2) at a birth-death point `b` of `F_t` of index `m`, in a birth-death chart `ψ` centred at `b`, the
extra vector `v_m` of the nearby critical points of index `m + 1`, rescaled positively, tends to
the positive cubic direction `w`, `dψ_b w = e_{n+1}`.
See more: Lurie, On the classification of topological field theories, p. 72, prose.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def RelBordism.IsFramedFamily (W : RelBordism IB X X') {T : Type*} [TopologicalSpace T]
    (φ : T → W.FramedFunctions) : Prop :=
  (∀ i : ℕ, ContinuousOn
    (fun p : T × W.carrier =>
      (⟨p.2, (φ p.1).1.framingVector p.2 i⟩ : TangentBundle IB W.carrier))
    {p | ¬ IsRegularPoint IB 𝓘(ℝ) (φ p.1).1.toFun p.2 ∧ i < morseIndex IB (φ p.1).1.toFun p.2}) ∧
  ∀ t b m, IsBirthDeathPoint IB (φ t).1.toFun b m →
    ∃ (n : ℕ) (e : Module.Basis (Fin (n + 1)) ℝ EB)
      (ψ : PartialDiffeomorph IB 𝓘(ℝ, EB) W.carrier EB ∞) (w : TangentSpace IB b)
      (c : T × W.carrier → ℝ),
      b ∈ ψ.source ∧ ψ b = 0 ∧ m ≤ n ∧
      (∀ y ∈ ψ.source,
        (φ t).1.toFun y = (φ t).1.toFun b + birthDeathNormalForm n m (e.repr (ψ y))) ∧
      mfderiv IB 𝓘(ℝ, EB) ψ b w = e (Fin.last n) ∧ (∀ p, 0 < c p) ∧
      Tendsto (fun p : T × W.carrier =>
          (⟨p.2, c p • (φ p.1).1.framingVector p.2 m⟩ : TangentBundle IB W.carrier))
        (𝓝[{p | ¬ IsRegularPoint IB 𝓘(ℝ) (φ p.1).1.toFun p.2 ∧
          m < morseIndex IB (φ p.1).1.toFun p.2}] (t, b)) (𝓝 ⟨b, w⟩)

/-- Igusa's simplicial set of framed functions on `B`: a `k`-simplex is a family `t ↦ F_t`,
`t ∈ Δ^k`, with `(t, b) ↦ F_t(b)` extending to a smooth function on `ℝ^{k+1} × B`, and framed
(`RelBordism.IsFramedFamily`: frames continuous along the critical locus, compatible at birth-death
points); faces and degeneracies are restriction along the affine maps `Δ^j → Δ^k`.
See more: Lurie, On the classification of topological field theories, p. 72, prose.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def RelBordism.framedFunctionSSet (W : RelBordism IB X X') : SSet.{u} where
  obj k := {φ : stdSimplex ℝ (Fin (k.unop.len + 1)) → W.FramedFunctions //
    (∃ G : (Fin (k.unop.len + 1) → ℝ) × W.carrier → ℝ,
      ContMDiff (𝓘(ℝ, Fin (k.unop.len + 1) → ℝ).prod IB) 𝓘(ℝ) ∞ G ∧
        ∀ (t : stdSimplex ℝ (Fin (k.unop.len + 1))) b, G (t, b) = (φ t).1.toFun b) ∧
      W.IsFramedFamily φ}
  map {k k'} θ := TypeCat.ofHom fun φ => ⟨φ.1 ∘ stdSimplex.map θ.unop.toOrderHom, by
    obtain ⟨⟨G, hG, hφ⟩, hc, hbd⟩ := φ.2
    let L := LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ θ.unop.toOrderHom)
    have hs : Continuous (Prod.map (stdSimplex.map (S := ℝ) θ.unop.toOrderHom)
        (id : W.carrier → W.carrier)) :=
      (stdSimplex.continuous_map _).prodMap continuous_id
    have hsm : ∃ G : (Fin (k'.unop.len + 1) → ℝ) × W.carrier → ℝ,
        ContMDiff (𝓘(ℝ, Fin (k'.unop.len + 1) → ℝ).prod IB) 𝓘(ℝ) ∞ G ∧
          ∀ (t : stdSimplex ℝ (Fin (k'.unop.len + 1))) b,
            G (t, b) = (φ.1 (stdSimplex.map θ.unop.toOrderHom t)).1.toFun b := by
      refine ⟨fun p => G (L p.1, p.2),
        hG.comp ((L.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), fun t b => ?_⟩
      exact hφ (stdSimplex.map θ.unop.toOrderHom t) b
    refine ⟨hsm, ?_⟩
    unfold RelBordism.IsFramedFamily
    refine ⟨fun i => (hc i).comp hs.continuousOn fun _ hp => hp, fun t b m hbm => ?_⟩
    obtain ⟨n, e, ψ, w, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hbd _ b m hbm
    refine ⟨n, e, ψ, w, c ∘ Prod.map (stdSimplex.map θ.unop.toOrderHom) id, h₁, h₂, h₃, h₄, h₅,
      fun _ => h₆ _, ?_⟩
    have ht : Tendsto (Prod.map (stdSimplex.map (S := ℝ) θ.unop.toOrderHom) id)
        (𝓝[{p | ¬ IsRegularPoint IB 𝓘(ℝ) (φ.1 (stdSimplex.map θ.unop.toOrderHom p.1)).1.toFun p.2 ∧
          m < morseIndex IB (φ.1 (stdSimplex.map θ.unop.toOrderHom p.1)).1.toFun p.2}] (t, b))
        (𝓝[{p | ¬ IsRegularPoint IB 𝓘(ℝ) (φ.1 p.1).1.toFun p.2 ∧
          m < morseIndex IB (φ.1 p.1).1.toFun p.2}] (stdSimplex.map θ.unop.toOrderHom t, b)) :=
      hs.continuousWithinAt.tendsto_nhdsWithin fun _ hp => hp
    exact h₇.comp ht⟩
  map_id k := by
    ext
    simp only [unop_id, SimplexCategory.id_toOrderHom, OrderHom.id_coe, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Function.comp_apply, stdSimplex.map_id_apply,
      id_apply]
  map_comp θ θ' := by
    ext
    simp only [unop_comp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Function.comp_apply, comp_apply,
      stdSimplex.map_comp_apply]

/-- `Fun^fr(B)`: the space of framed functions on the bordism `B`, defined as the geometric
realization of the simplicial set `W.framedFunctionSSet`.
See more: Lurie, On the classification of topological field theories, p. 72.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def RelBordism.framedFunctionSpace (W : RelBordism IB X X') : TopCat.{u} :=
  SSet.toTop.obj W.framedFunctionSSet

/-- The `k`-typical framed functions on `B` (Definition 3.4.9), in `Fun(B)`.
See more: Lurie, On the classification of topological field theories, p. 74, (i)-(ii).
See more: Lurie, On the classification of topological field theories, p. 73-74, (i)-(ii).
Catalogue: qt-def-the-1-category-b-k-m-of-bordisms-with-k-typical-framed-funct. -/
abbrev RelBordism.TypicalFramedFunctions (W : RelBordism IB X X') (k : ℤ) : Type u :=
  {F : FramedFunction IB W.carrier // W.IsAdapted F.toFun ∧ F.IsKTypical k}

/-- The fibre-level map of Notation 3.4.16: a `k`-typical framed function in `Fun(B)`, unchanged
(same function, same framing), regarded as a `k'`-typical one, for `k ≤ k'`.
See more: Lurie, On the classification of topological field theories, Notation 3.4.16.
Catalogue: qt-not-identifying-alpha-k-with-its-image-in-b-k-for-k-k-and-the-k. -/
def RelBordism.TypicalFramedFunctions.toTypical {W : RelBordism IB X X'} {k k' : ℤ} (hk : k ≤ k')
    (F : W.TypicalFramedFunctions k) : W.TypicalFramedFunctions k' :=
  ⟨F.1, F.2.1, fun b hb => (F.2.2 b hb).imp (fun ⟨h₁, h₂⟩ => ⟨h₁, by omega⟩)
    fun ⟨m, hm, h⟩ => ⟨m, by omega, h⟩⟩

end Bordism
