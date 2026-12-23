import Canon.Geometry.Manifold.Bordism.TwoBordism
import Mathlib.Topology.VectorBundle.Riemannian


open Set Topology Manifold Bundle
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace ChartedSpace

variable {m : ℕ} (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

def IsManifoldWithFaces : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ IsManifold (𝓠 m) ∞ X ∧
    ∀ x : X, {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x

end ChartedSpace

namespace Manifold

/-- What the step from length `k - 1` to length `k` needs to know of the data and manifolds below:
the data, the structures of manifold over a datum with a given codimension, their open embeddings,
their products and slices with an open set of a normed space, and their locally trivial families.
The stages that occur are `SingularityDatum.stage n k`.

See more: standard textbooks
Convention: the induction is written as one step from an arbitrary stage, iterated by `stage`; the notions of the page are those at `stage n k`, which starts at length -1 with one datum over which every manifold is empty. -/
structure SingularityDatum.Stage where
  Datum : Type 1
  Structure : Datum → (V : Type) → [AddCommGroup V] → [Module ℝ V] → [TopologicalSpace V] →
    (M : Type) → [TopologicalSpace M] → Type 1
  IsEmb : (d : Datum) → {V V' : Type} → [AddCommGroup V] → [Module ℝ V] → [TopologicalSpace V] →
    [AddCommGroup V'] → [Module ℝ V'] → [TopologicalSpace V'] → (V ≃L[ℝ] V') →
    {M N : Type} → [TopologicalSpace M] → [TopologicalSpace N] →
    Structure d V M → Structure d V' N → (M → N) → Prop
  IsProd : (d : Datum) → {V : Type} → [AddCommGroup V] → [Module ℝ V] → [TopologicalSpace V] →
    {W : Type} → [NormedAddCommGroup W] → [InnerProductSpace ℝ W] → (U : Set W) →
    {N : Type} → [TopologicalSpace N] → Structure d (V × W) N → Structure d V (N × U) → Prop
  IsSlice : (d : Datum) → {V : Type} → [AddCommGroup V] → [Module ℝ V] → [TopologicalSpace V] →
    {W : Type} → [NormedAddCommGroup W] → [InnerProductSpace ℝ W] → (U : Set W) → U →
    {N : Type} → [TopologicalSpace N] → Structure d (V × W) N → Structure d V (N × U) → Prop
  IsFamily : (d : Datum) → {V' : Type} → [AddCommGroup V'] → [Module ℝ V'] →
    [TopologicalSpace V'] → {B : Type} → [TopologicalSpace B] → {V : B → Type} →
    [∀ b, AddCommGroup (V b)] → [∀ b, Module ℝ (V b)] → [∀ b, TopologicalSpace (V b)] →
    (∀ b, V' →L[ℝ] V b) → {N : Type} → [TopologicalSpace N] → {M : B → Type} →
    [∀ b, TopologicalSpace (M b)] → Structure d V' N → (∀ b, Structure d (V b) (M b)) →
    (∀ b, N → M b) → Prop

/-- A datum of length `k` over a stage: a datum of the stage, a space `X` with a Euclidean bundle
`ζ` of rank `n - k`, and a bundle `p : E → X` with compact fibres, each a manifold over the
previous datum of codimension `ζ x × ℝ`.

See more: standard textbooks
Convention: this is `SingularityDatum n k` at `stage n k`, where `prev` has length `k - 1`. The page takes k ≤ n; beyond, the rank of `ζ` is zero by default. That `p` is a bundle of such manifolds is read as: near each point a trivialization carries the structures of the fibres to one model, continuously. -/
structure SingularityDatum.Step (n k : ℕ) (P : SingularityDatum.Stage) where
  prev : P.Datum
  X : Type
  [topologicalSpace : TopologicalSpace X]
  ζ : X → Type
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (ζ x)]
  [innerProductSpace : ∀ x, InnerProductSpace ℝ (ζ x)]
  [topologicalSpaceTotal : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - k))) ζ)]
  [fiberBundle : FiberBundle (EuclideanSpace ℝ (Fin (n - k))) ζ]
  [vectorBundle : VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - k))) ζ]
  [riemannian : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n - k))) ζ]
  E : Type
  [topologicalSpaceE : TopologicalSpace E]
  p : E → X
  compactSpace_fiber : ∀ x, CompactSpace ↥(p ⁻¹' {x})
  fiber : ∀ x, P.Structure prev (ζ x × ℝ) ↥(p ⁻¹' {x})
  exists_trivialization : ∀ x, ∃ (F : Type) (_ : TopologicalSpace F) (e : Trivialization F p)
    (σ : P.Structure prev (EuclideanSpace ℝ (Fin (n - k)) × ℝ) F), x ∈ e.baseSet ∧
    P.IsFamily prev
      (B := ↥(e.baseSet ∩ (trivializationAt (EuclideanSpace ℝ (Fin (n - k))) ζ x).baseSet))
      (V := fun b => ζ b.1 × ℝ)
      (fun b => ((((trivializationAt (EuclideanSpace ℝ (Fin (n - k))) ζ x).continuousLinearEquivAt
        ℝ b.1 b.2.2).symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) :
          (EuclideanSpace ℝ (Fin (n - k)) × ℝ) →L[ℝ] ζ b.1 × ℝ))
      (M := fun b => ↥(p ⁻¹' {b.1})) σ (fun b => fiber b.1)
      fun b z => ⟨e.toOpenPartialHomeomorph.symm (b.1, z), e.proj_symm_apply' b.2.1⟩

attribute [instance] SingularityDatum.Step.topologicalSpace SingularityDatum.Step.normedAddCommGroup
  SingularityDatum.Step.innerProductSpace SingularityDatum.Step.topologicalSpaceTotal
  SingularityDatum.Step.fiberBundle SingularityDatum.Step.vectorBundle
  SingularityDatum.Step.riemannian SingularityDatum.Step.topologicalSpaceE

variable {n k : ℕ} {P : SingularityDatum.Stage}

/-- The structure of a manifold over `D` with codimension `V` on the Hausdorff space `M`: the
stratum `S` with its map to `D.X` and stable tangent identification, the structure on the pullback
`q*E` that it induces, the structure on the complement, and the cone on `q*E` around the stratum.

See more: standard textbooks
Convention: M is Hausdorff, as manifolds are; the strata and the cone do not ensure it. U is the image of the cone, which contains M_k; for k = 0 the page has E empty and U = M_k. The induced structure on q*E is a field, which `link_fiber` fixes at each point. For dim V > n - k the stratum is empty. -/
structure SingularityDatum.Step.Structure (D : SingularityDatum.Step n k P) (V : Type)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (M : Type) [TopologicalSpace M] where
  [hausdorff : T2Space M]
  S : Type
  [topologicalSpace : TopologicalSpace S]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k))) S]
  [isManifold : IsManifold (𝓡 (n - Module.finrank ℝ V - k)) ∞ S]
  [t2Space : T2Space S]
  [secondCountableTopology : SecondCountableTopology S]
  ι : S → M
  isClosedEmbedding : IsClosedEmbedding ι
  q : S → D.X
  continuous_q : Continuous q
  tangentEquiv : ∀ y, (TangentSpace (𝓡 (n - Module.finrank ℝ V - k)) y × V) ≃L[ℝ] D.ζ (q y)
  continuous_tangentEquiv :
    Continuous fun v : TangentBundle (𝓡 (n - Module.finrank ℝ V - k)) S × V =>
      (⟨q v.1.1, tangentEquiv v.1.1 (v.1.2, v.2)⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ)
  link : P.Structure D.prev (V × ℝ) {z : D.E × S // D.p z.1 = q z.2}
  link_fiber : ∀ y, ∃ (U : Set (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k)))) (u₀ : U)
    (Φ : ↥(D.p ⁻¹' {q y}) × U → {z : D.E × S // D.p z.1 = q z.2})
    (σ : P.Structure D.prev ((V × ℝ) × EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k)))
      ↥(D.p ⁻¹' {q y}))
    (τ : P.Structure D.prev (V × ℝ) (↥(D.p ⁻¹' {q y}) × U))
    (ψ : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k)) → S),
    IsOpen U ∧ (∀ e, (Φ (e, u₀)).1 = (e.1, y)) ∧
    ψ u₀ = y ∧ IsOpenEmbedding (U.domRestrict ψ) ∧
    ContMDiffOn (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ V - k)) ∞ ψ U ∧
    mfderiv (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ V - k)) ψ u₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k))) ∧
    (∀ e u, (Φ (e, u)).1.2 = ψ u) ∧
    P.IsEmb D.prev ((((tangentEquiv y).symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k)))
        V ℝ).trans (ContinuousLinearEquiv.prodComm ℝ _ (V × ℝ)))) : (D.ζ (q y) × ℝ) ≃L[ℝ]
          ((V × ℝ) × EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k))))
      (D.fiber (q y)) σ id ∧
    P.IsSlice D.prev U u₀ σ τ ∧ P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ (V × ℝ)) τ link Φ
  regular : P.Structure D.prev V ↥(range ι)ᶜ
  cone : ↥(Ioc (0 : ℝ) 1) × {z : D.E × S // D.p z.1 = q z.2} → M
  cone_one : ∀ z, cone (⟨1, right_mem_Ioc.2 zero_lt_one⟩, z) = ι z.1.2
  cone_notMem : ∀ t z, t.1 < 1 → cone (t, z) ∉ range ι
  isOpenEmbedding_cone : IsOpenEmbedding fun w : ↥(Ioo (0 : ℝ) 1) ×
    {z : D.E × S // D.p z.1 = q z.2} => cone (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2)
  isOpen_range : IsOpen (range (Sum.elim cone ι))
  isQuotientMap : IsQuotientMap (rangeFactorization (Sum.elim cone ι))
  range_subset_cone : 0 < k → range ι ⊆ range cone
  isEmb_cone : ∃ τ : P.Structure D.prev V ({z : D.E × S // D.p z.1 = q z.2} × ↥(Ioo (0 : ℝ) 1)),
    P.IsProd D.prev (Ioo (0 : ℝ) 1) link τ ∧
    P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) τ regular
      fun w => ⟨cone (⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩, w.1), cone_notMem _ _ w.2.2.2⟩

attribute [instance] SingularityDatum.Step.Structure.topologicalSpace
  SingularityDatum.Step.Structure.chartedSpace SingularityDatum.Step.Structure.isManifold
  SingularityDatum.Step.Structure.t2Space SingularityDatum.Step.Structure.secondCountableTopology

/-- An open embedding `f` of manifolds over `D`. On the strata it is an open smooth embedding `g`,
under which the maps to `D.X` and the stable tangent identifications correspond. Off the strata it
is an open embedding over the previous datum, and it carries the cone to the cone, ray by ray, near
the end of each ray in the stratum: an open part of a manifold need not contain whole rays. -/
def SingularityDatum.Step.IsEmb (D : SingularityDatum.Step n k P) {V V' : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
    (L : V ≃L[ℝ] V') {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (s : D.Structure V M) (t : D.Structure V' N) (f : M → N) : Prop :=
  IsOpenEmbedding f ∧ ∃ g : s.S → t.S, IsOpenEmbedding g ∧
    ContMDiff (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ V' - k)) ∞ g ∧
    (∀ y, f (s.ι y) = t.ι (g y)) ∧
    (∀ y (v : TangentSpace (𝓡 (n - Module.finrank ℝ V - k)) y) (w : V),
      (⟨t.q (g y), t.tangentEquiv (g y) (mfderiv (𝓡 (n - Module.finrank ℝ V - k))
        (𝓡 (n - Module.finrank ℝ V' - k)) g y v, L w)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ) = ⟨s.q y, s.tangentEquiv y (v, w)⟩) ∧
    ∃ h : ∀ x, x ∉ range s.ι → f x ∉ range t.ι ∧ ∀ r z, s.cone (r, z) = x →
        ∀ᶠ w in 𝓝 (⟨1, right_mem_Ioc.2 zero_lt_one⟩, z), ∀ z', z'.1 = (w.2.1.1, g w.2.1.2) →
          f (s.cone w) = t.cone (w.1, z'),
      P.IsEmb D.prev L s.regular t.regular fun x => ⟨f x.1, (h x.1 x.2).1⟩

/-- The structure `t` on `N × U` is the product of the structure `s` on `N` with the open set `U` of
`W`: its stratum is the product, with the map to `D.X` and the stable tangent identification of `s`,
off the stratum it is the product over the previous datum, and near the ends of the rays its cone is
that of `s`, at a fixed point of `U`. -/
def SingularityDatum.Step.IsProd (D : SingularityDatum.Step n k P) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (U : Set W) {N : Type} [TopologicalSpace N] (s : D.Structure (V × W) N)
    (t : D.Structure V (N × U)) : Prop :=
  ∃ h : t.S ≃ₜ s.S × U,
    ContMDiff (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ (V × W) - k)) ∞
      (fun y => (h y).1) ∧
    ContMDiff (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) ∞ (fun y => ((h y).2 : W)) ∧
    (∀ y, t.ι y = (s.ι (h y).1, (h y).2)) ∧
    (∀ y (v : TangentSpace (𝓡 (n - Module.finrank ℝ V - k)) y) (w : V),
      (⟨s.q (h y).1, s.tangentEquiv (h y).1
        (mfderiv (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ (V × W) - k))
          (fun y => (h y).1) y v,
         (w, mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) (fun y => ((h y).2 : W)) y v))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ) = ⟨t.q y, t.tangentEquiv y (v, w)⟩) ∧
    ∃ u : P.Structure D.prev V (↥(range s.ι)ᶜ × U), P.IsProd D.prev U s.regular u ∧
      ∃ hm : ∀ x : ↥(range s.ι)ᶜ × U, (x.1.1, x.2) ∉ range t.ι ∧
          ∀ r z, t.cone (r, z) = (x.1.1, x.2) →
            ∀ᶠ w in 𝓝 (⟨1, right_mem_Ioc.2 zero_lt_one⟩, z),
              ∀ z', z'.1 = (w.2.1.1, (h w.2.1.2).1) → t.cone w = (s.cone (w.1, z'), (h w.2.1.2).2),
        P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) u t.regular
          fun x => ⟨(x.1.1, x.2), (hm x).1⟩

/-- The structure `t` on `N × U` restricts to the structure `s` on the slice `N × {u₀}`: its stratum
is a product, over `u₀` with the map to `D.X` and the stable tangent identification of `s`, off the
stratum the same holds over the previous datum, and over `u₀` its cone is that of `s` near the ends
of the rays. -/
def SingularityDatum.Step.IsSlice (D : SingularityDatum.Step n k P) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (U : Set W) (u₀ : U) {N : Type} [TopologicalSpace N] (s : D.Structure (V × W) N)
    (t : D.Structure V (N × U)) : Prop :=
  ∃ h : t.S ≃ₜ s.S × U,
    ContMDiff (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ (V × W) - k)) ∞
      (fun y => (h y).1) ∧
    ContMDiff (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) ∞ (fun y => ((h y).2 : W)) ∧
    (∀ y, t.ι y = (s.ι (h y).1, (h y).2)) ∧
    (∀ y, (h y).2 = u₀ → ∀ (v : TangentSpace (𝓡 (n - Module.finrank ℝ V - k)) y) (w : V),
      (⟨s.q (h y).1, s.tangentEquiv (h y).1
        (mfderiv (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ (V × W) - k))
          (fun y => (h y).1) y v,
         (w, mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) (fun y => ((h y).2 : W)) y v))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ) = ⟨t.q y, t.tangentEquiv y (v, w)⟩) ∧
    ∃ u : P.Structure D.prev V (↥(range s.ι)ᶜ × U), P.IsSlice D.prev U u₀ s.regular u ∧
      ∃ hm : ∀ x : ↥(range s.ι)ᶜ × U, (x.1.1, x.2) ∉ range t.ι ∧
          ∀ r z, t.cone (r, z) = (x.1.1, x.2) → (h z.1.2).2 = u₀ →
            ∀ᶠ w in 𝓝 (⟨1, right_mem_Ioc.2 zero_lt_one⟩, z), (h w.2.1.2).2 = u₀ →
              ∀ z', z'.1 = (w.2.1.1, (h w.2.1.2).1) → t.cone w = (s.cone (w.1, z'), u₀),
        P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) u t.regular
          fun x => ⟨(x.1.1, x.2), (hm x).1⟩

/-- The structures `s b` on the spaces `M b` form a locally trivial family over `B`: the maps `f b`
identify the spaces and their strata with those of one model `t` on `N`, and read in the model the
maps to `D.X`, the stable tangent identifications and the cones are continuous in `b` and the point
together. -/
def SingularityDatum.Step.IsFamily (D : SingularityDatum.Step n k P) {V' : Type}
    [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V'] {B : Type} [TopologicalSpace B]
    {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
    (L : ∀ b, V' →L[ℝ] V b) {N : Type} [TopologicalSpace N] {M : B → Type}
    [∀ b, TopologicalSpace (M b)] (t : D.Structure V' N) (s : ∀ b, D.Structure (V b) (M b))
    (f : ∀ b, N → M b) : Prop :=
  (∀ b, Function.Bijective (L b)) ∧
  (∀ b, IsOpenEmbedding (f b) ∧ Function.Surjective (f b)) ∧
  ∃ g : ∀ b, t.S → (s b).S,
    (∀ b, IsOpenEmbedding (g b) ∧ Function.Surjective (g b) ∧
      ContMDiff (𝓡 (n - Module.finrank ℝ V' - k)) (𝓡 (n - Module.finrank ℝ (V b) - k)) ∞ (g b)) ∧
    (∀ b y, Function.Bijective (mfderiv (𝓡 (n - Module.finrank ℝ V' - k))
      (𝓡 (n - Module.finrank ℝ (V b) - k)) (g b) y)) ∧
    (∀ b y, f b (t.ι y) = (s b).ι (g b y)) ∧
    Continuous (fun w : B × TangentBundle (𝓡 (n - Module.finrank ℝ V' - k)) t.S × V' =>
      (⟨(s w.1).q (g w.1 w.2.1.1), (s w.1).tangentEquiv (g w.1 w.2.1.1)
        (mfderiv (𝓡 (n - Module.finrank ℝ V' - k)) (𝓡 (n - Module.finrank ℝ (V w.1) - k))
          (g w.1) w.2.1.1 w.2.1.2, L w.1 w.2.2)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ)) ∧
    (∃ c : {w : (B × ↥(Ioc (0 : ℝ) 1)) × D.E × t.S // D.p w.2.1 = (s w.1.1).q (g w.1.1 w.2.2)} → N,
      Continuous c ∧ ∀ w, f w.1.1.1 (c w) =
        (s w.1.1.1).cone (w.1.1.2, ⟨(w.1.2.1, g w.1.1.1 w.1.2.2), w.2⟩)) ∧
    ∃ h : ∀ b x, x ∉ range t.ι → f b x ∉ range (s b).ι,
      P.IsFamily D.prev L t.regular (fun b => (s b).regular) fun b x => ⟨f b x.1, h b x.1 x.2⟩

def SingularityDatum.stage (n : ℕ) : ℕ → SingularityDatum.Stage
  | 0 =>
    { Datum := PUnit
      Structure := fun _ _ _ _ _ M _ => ULift (PLift (IsEmpty M))
      IsEmb := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => IsOpenEmbedding f
      IsProd := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True
      IsSlice := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
      IsFamily := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f =>
        ∀ b, IsOpenEmbedding (f b) ∧ Function.Surjective (f b) }
  | k + 1 =>
    { Datum := SingularityDatum.Step n k (stage n k)
      Structure := fun D V _ _ _ M _ => D.Structure V M
      IsEmb := fun D _ _ _ _ _ _ _ _ L _ _ _ _ s t f => D.IsEmb L s t f
      IsProd := fun D _ _ _ _ _ _ _ U _ _ s t => D.IsProd U s t
      IsSlice := fun D _ _ _ _ _ _ _ U u₀ _ _ s t => D.IsSlice U u₀ s t
      IsFamily := fun D _ _ _ _ _ _ _ _ _ _ L _ _ _ _ t s f => D.IsFamily L t s f }

abbrev SingularityDatum (n k : ℕ) : Type 1 :=
  SingularityDatum.Step n k (SingularityDatum.stage n k)

/-- A manifold over `D` of codimension `V`: a space with such a structure, so a Hausdorff space.

See more: standard textbooks
Convention: the conventions of `SingularityDatum.Step.Structure` apply; in particular strata of negative dimension are empty. -/
structure SingularityDatum.Step.XManifold (D : SingularityDatum.Step n k P) (V : Type)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  str : D.Structure V carrier

attribute [instance] SingularityDatum.Step.XManifold.topologicalSpace

/-- A manifold of dimension `m` over an `n`-dimensional datum: one of codimension `ℝ^(n - m)`.

See more: standard textbooks
Convention: the page takes m ≤ n; outside that domain the codimension is, by default, zero. -/
abbrev SingularityDatum.XManifoldOfDim (D : SingularityDatum n n) (m : ℕ) : Type 1 :=
  SingularityDatum.Step.XManifold D (EuclideanSpace ℝ (Fin (n - m)))

variable (D : SingularityDatum.Step n k P) (V : Type) [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V]

/-- A manifold over `D` of codimension `V` with collared boundary: a Hausdorff space with an open
embedding of `boundary × [0, 1)` for a manifold `boundary` of codimension `V × ℝ`. The image of
`boundary × {0}` is closed, its complement is a manifold over `D` of codimension `V`, and along the
collar this is the product of `boundary` with `(0, 1)`.

See more: standard textbooks
Convention: the page leaves the details to the reader; the collar is part of the data. The space need not be compact. -/
structure SingularityDatum.Step.XManifoldWithBoundary where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  boundary : D.XManifold (V × ℝ)
  collar : boundary.carrier × ↥(Ico (0 : ℝ) 1) → carrier
  isOpenEmbedding_collar : IsOpenEmbedding collar
  isClosed_boundary : IsClosed (range fun b => collar (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩))
  interior : D.Structure V ↥(range fun b => collar (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩))ᶜ
  isEmb_collar : ∃ τ : D.Structure V (boundary.carrier × ↥(Ioo (0 : ℝ) 1)),
    D.IsProd (Ioo (0 : ℝ) 1) boundary.str τ ∧
    ∃ h : ∀ w : boundary.carrier × ↥(Ioo (0 : ℝ) 1),
        collar (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩) ∉
          range fun b => collar (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩),
      D.IsEmb (ContinuousLinearEquiv.refl ℝ V) τ interior
        fun w => ⟨collar (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩), h w⟩

/-- A bordism from `M₀` to `M₁`: a compact Hausdorff space with open embeddings of `M₀ × [0, 1)` and
`M₁ × (-1, 0]` that have disjoint images. The image of `M₀ × {0}` and `M₁ × {0}` is closed, its
complement is a manifold over `D` of codimension `V`, and along the two collars this is the product
with `(0, 1)` and with `(-1, 0)`.

See more: standard textbooks
Convention: the page leaves the details to the reader; the collars are part of the data, the one of `M₀` runs into the bordism and the one of `M₁` out of it. -/
structure SingularityDatum.Step.XBordism (M₀ M₁ : D.XManifold (V × ℝ)) where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  collar₀ : M₀.carrier × ↥(Ico (0 : ℝ) 1) → carrier
  collar₁ : M₁.carrier × ↥(Ioc (-1 : ℝ) 0) → carrier
  isOpenEmbedding_collar₀ : IsOpenEmbedding collar₀
  isOpenEmbedding_collar₁ : IsOpenEmbedding collar₁
  disjoint : Disjoint (range collar₀) (range collar₁)
  isClosed_boundary : IsClosed ((range fun b => collar₀ (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩)) ∪
    range fun b => collar₁ (b, ⟨0, right_mem_Ioc.2 neg_one_lt_zero⟩))
  interior : D.Structure V ↥((range fun b => collar₀ (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩)) ∪
    range fun b => collar₁ (b, ⟨0, right_mem_Ioc.2 neg_one_lt_zero⟩))ᶜ
  isEmb_collar₀ : ∃ τ : D.Structure V (M₀.carrier × ↥(Ioo (0 : ℝ) 1)),
    D.IsProd (Ioo (0 : ℝ) 1) M₀.str τ ∧
    ∃ h : ∀ w : M₀.carrier × ↥(Ioo (0 : ℝ) 1),
        collar₀ (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩) ∉
          (range fun b => collar₀ (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩)) ∪
            range fun b => collar₁ (b, ⟨0, right_mem_Ioc.2 neg_one_lt_zero⟩),
      D.IsEmb (ContinuousLinearEquiv.refl ℝ V) τ interior
        fun w => ⟨collar₀ (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩), h w⟩
  isEmb_collar₁ : ∃ τ : D.Structure V (M₁.carrier × ↥(Ioo (-1 : ℝ) 0)),
    D.IsProd (Ioo (-1 : ℝ) 0) M₁.str τ ∧
    ∃ h : ∀ w : M₁.carrier × ↥(Ioo (-1 : ℝ) 0),
        collar₁ (w.1, ⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩) ∉
          (range fun b => collar₀ (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩)) ∪
            range fun b => collar₁ (b, ⟨0, right_mem_Ioc.2 neg_one_lt_zero⟩),
      D.IsEmb (ContinuousLinearEquiv.refl ℝ V) τ interior
        fun w => ⟨collar₁ (w.1, ⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩), h w⟩

attribute [instance] SingularityDatum.Step.XManifoldWithBoundary.topologicalSpace
  SingularityDatum.Step.XBordism.topologicalSpace SingularityDatum.Step.XBordism.compactSpace

end Manifold
