import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration

/-!
# Maps of singular bundle data

Singular bundle data live on the non-Hausdorff space in which a subset `K` is replaced by a double
cover of it.  Over a three-manifold `K` is a link and over a four-manifold it is a surface.  This
file has what both cases share: the standard form of the data at a point of `K`, and the maps of
singular bundle data over a map of the underlying spaces.

## Main definitions

* `ComplementaryLemmas.HasStandardForm D P Q x`: the standard form at `x`, in a chart `D × ℂ`.
* `ComplementaryLemmas.IsBundleDataMap P Q P' Q' U f Φ`: over `U`, the map `Φ` is a map of singular bundle
  data over `f`.
-/

open Set Topology MulOpposite InstantonFloer

namespace ComplementaryLemmas

/-- A chart of a space through a sheet of the double cover `p` of a subset `K`: the chart `φ` on
`D × ℂ`, whose points `(t, 0)` are those in `K`, with the sheet `s` in their place. -/
noncomputable def sheetChart {Y E D : Type} {K : Set Y} (p : E → K) (φ : D × ℂ → Y)
    (hφ : ∀ q, φ q ∈ K ↔ q.2 = 0) (s : D → E) (q : D × ℂ) : NonHausdorffDouble K p := by
  classical
  exact if h : q.2 = 0 then ⟨.inr (s q.1), fun _ hy => absurd hy Sum.inr_ne_inl⟩
    else ⟨.inl (φ q), fun _ hy => Sum.inl_injective hy ▸ mt (hφ q).1 h⟩

/-- The bundle `P` on the doubled space of `K`, with the frames `Q` of a reduction to `O(2)`, has
the standard form of singular bundle data at the point `x` of `K`: in a chart `D × ℂ` with
`K = D × 0` there are frames over the two lifts of the chart which are adapted to the reduction and
differ off `K` by the standard clutching. -/
def HasStandardForm (D : Type) [TopologicalSpace D] {Y E : Type} [TopologicalSpace Y]
    [TopologicalSpace E] {K : Set Y} {p : E → K} (P : SO3Bundle (NonHausdorffDouble K p))
    (Q : Set P.E) (x : Y) : Prop :=
  ∃ φ : D × ℂ → Y, IsOpenEmbedding φ ∧ (∃ t, φ (t, 0) = x) ∧
    ∃ hφ : ∀ q, φ q ∈ K ↔ q.2 = 0, ∃ s : Bool → D → E, (∀ b, Continuous (s b)) ∧
      (∀ t, s true t ≠ s false t) ∧ (∀ b t, (p (s b t) : Y) = φ (t, 0)) ∧
      ∃ τ : Bool → (D × ℂ) × SO3 → P.E, (∀ b, IsOpenEmbedding (τ b)) ∧
        (∀ b q g, P.proj (τ b (q, g)) = sheetChart p φ hφ (s b) q) ∧
        (∀ b q g k, τ b (q, g * k) = op k • τ b (q, g)) ∧
        (∀ b q g, τ b (q, g) ∈ Q ↔ g ∈ lineStabilizer) ∧
        ∀ q g, q.2 ≠ 0 → τ false (q, g) = τ true (q, clutchingMap q.2 * g)

/-- The map `Φ` is a map of singular bundle data over the map `f`, on the part of the first bundle
that lies over the set `U`: it is continuous and equivariant, it covers `f`, it is injective over
each point, so that it keeps the two sheets over a point apart, and over the sheets it matches the
frames `Q` and `Q'` of the two reductions to `O(2)`. -/
def IsBundleDataMap {X X' E E' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace E] [TopologicalSpace E'] {K : Set X} {K' : Set X'} {p : E → K} {p' : E' → K'}
    (P : SO3Bundle (NonHausdorffDouble K p)) (Q : Set P.E)
    (P' : SO3Bundle (NonHausdorffDouble K' p')) (Q' : Set P'.E) (U : Set X) (f : X → X')
    (Φ : P.E → P'.E) : Prop :=
  ContinuousOn Φ {q | (P.proj q).proj ∈ U} ∧
    (∀ (g : SO3) q, (P.proj q).proj ∈ U → Φ (op g • q) = op g • Φ q) ∧
    (∀ q, (P.proj q).proj ∈ U → (P'.proj (Φ q)).proj = f (P.proj q).proj) ∧
    (∀ q q', (P.proj q).proj ∈ U → (P.proj q').proj = (P.proj q).proj → Φ q' = Φ q → q' = q) ∧
    ∀ q, (P.proj q).proj ∈ U → (P.proj q).proj ∈ K → (Φ q ∈ Q' ↔ q ∈ Q)

end ComplementaryLemmas
