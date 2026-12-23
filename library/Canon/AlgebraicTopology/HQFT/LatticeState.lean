import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.RingTheory.GradedAlgebra.NonDegenerate

open scoped Manifold TensorProduct DirectSum
open Set Topology Topology.CWComplex

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

/-- The trace `b̂α = Σᵢ pᵢ qᵢ ∈ L₁` of the canonical element `bα = Σᵢ pᵢ ⊗ qᵢ ∈ Lα ⊗ L_{α⁻¹}`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-con-canonical-element-b-its-trace-b-and-the-homomorphism-for-a-n. -/
def IsNonDegenerateAlgebra.canonicalTrace [Finite π] (h : IsNonDegenerateAlgebra 𝒜) (α : π) : L :=
  TensorProduct.lift (LinearMap.mul K L)
    (TensorProduct.map (𝒜 α).subtype (𝒜 α⁻¹).subtype (h.canonicalElement α))

namespace IsNonDegenerateAlgebra

variable [Finite π]

/-- The amplitude `⨂^{k₀} L → ⨂^{k₁} L` of §7.3 for `η (a, b) = Tr (μ_{ab} | L)`: `v ↦ D_g
(v · B_g · B_out)`, `B` the products of the copairings `bα`, `D_g` of the face forms
`(a₁, …, aₙ) ↦ η (a₁ ⋯ aₙ, 1)`.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def amplitude (h : IsNonDegenerateAlgebra 𝒜) {k₀ m k₁ : ℕ} (d : HQFT.FlagData k₀ m k₁)
    (g : Fin m → π) (g₁ : Fin k₁ → π) : ⨂[K]^k₀ L →ₗ[K] ⨂[K]^k₁ L :=
  let e₁ := (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => L) 0).symm
  let pair : π → ⨂[K]^2 L := fun α => TensorPower.mulEquiv (n := 1) (m := 1) (TensorProduct.map
    (e₁.toLinearMap ∘ₗ (𝒜 α).subtype) (e₁.toLinearMap ∘ₗ (𝒜 α⁻¹).subtype) (h.canonicalElement α))
  let word : ⨁ n, ⨂[K]^n L :=
    (List.ofFn fun e => DirectSum.of (fun n => ⨂[K]^n L) 2 (pair (g e))).prod *
      (List.ofFn fun e => DirectSum.of (fun n => ⨂[K]^n L) 2 (pair (g₁ e))).prod
  let ρ : Fin k₁ × Fin 2 ≃ Fin k₁ ⊕ Fin k₁ := (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans (Equiv.boolProdEquivSum _))
  let slot : Fin (k₀ + (m * 2 + k₁ * 2)) ≃ (Fin k₀ ⊕ (Fin m × Fin 2) ⊕ Fin k₁) ⊕ Fin k₁ :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finProdFinEquiv.symm (finProdFinEquiv.symm.trans ρ))))).trans
    ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumAssoc _ _ _).symm)
  let face : ∀ n, MultilinearMap K (fun _ : Fin n => L) K := fun n =>
    (h.toIsGroupGradedAlgebra.regularTrace ∘ₗ (Algebra.lmul K L).toLinearMap).compMultilinearMap
      (MultilinearMap.mkPiAlgebraFin K n L)
  let D : MultilinearMap K (fun _ : Fin (k₀ + (m * 2 + k₁ * 2)) => L) (⨂[K]^k₁ L) :=
    (TensorProduct.lid K _).toLinearMap.compMultilinearMap
      (((((MultilinearMap.mkPiAlgebra K d.Cell K).compMultilinearMap fun c =>
        face (d.sides c)).domDomCongr d.flag).domCoprod (PiTensorProduct.tprod K)).domDomCongr
          slot.symm)
  PiTensorProduct.lift D ∘ₗ DirectSum.component K ℕ (fun n => ⨂[K]^n L) _ ∘ₗ
    LinearMap.mulRight K word ∘ₗ DirectSum.lof K ℕ (fun n => ⨂[K]^n L) k₀

end IsNonDegenerateAlgebra

namespace Topology.CWComplex

variable {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C] {G : Type*} [Group G]

variable (C G) in
/-- An enriched π-system `(ω, g)` on `T` with base vertices `B`: a map `ω : B → π` and a π-system.
See more: turaev-hqft-dimension-2-group-algebras, §9.2, unnumbered.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
structure EnrichedPiSystem (B : BaseVertices C) where
  /-- The values `ω(z)` at the base vertices. -/
  ω : B → G
  /-- The π-system `g`. -/
  system : PiSystem C G

namespace EnrichedPiSystem

variable {B : BaseVertices C}

open scoped Classical in
/-- The extension of `ω` to `Vert(T)` by `1` off the base vertices, a map trivial on `Bᶜ`.
See more: turaev-hqft-dimension-2-group-algebras, §9.2, unnumbered.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
def extension (s : EnrichedPiSystem C G B) : gaugeGroup C G Bᶜ :=
  ⟨fun v => if hv : v ∈ B then s.ω ⟨v, hv⟩ else 1,
    (Subgroup.mem_pi _).2 fun v hv => by simp only [dif_neg hv, Subgroup.one_mem]⟩

/-- The induced assignment `(ωg)_e = ω(i_e) g_e ω(t_e)⁻¹` (`ω = 1` off the base vertices).
See more: turaev-hqft-dimension-2-group-algebras, §9.2, unnumbered.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
def induced (s : EnrichedPiSystem C G B) : OrientedEdge C → G :=
  s.extension • ⇑s.system

end EnrichedPiSystem
end Topology.CWComplex

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The base vertices of a CW-decomposition of an X-manifold: its base points.
See more: turaev-hqft-dimension-2-group-algebras, §9.2, unnumbered.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
def XManifold.baseVertices {n : ℕ} (M : XManifold.{u} X x n) [CWComplex (univ : Set M.M)] :
    BaseVertices (univ : Set M.M) :=
  {v | (v : M.M) ∈ M.basepoints}

/-- The base vertices of a CW-decomposition of an X-cobordism: the base points of its bases.
See more: turaev-hqft-dimension-2-group-algebras, §9.2, unnumbered.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
def XCobordism.baseVertices {n : ℕ} (W : XCobordism.{u} X x n) [CWComplex (univ : Set W.W)] :
    BaseVertices (univ : Set W.W) :=
  {v | (v : W.W) ∈ W.basepoints}

/-- The characteristic enriched π-systems `(ω, g)` on `M`: those with `g` characteristic.
See more: turaev-hqft-dimension-2-group-algebras, §9.2, unnumbered.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
abbrev XManifold.CharacteristicEnrichedSystem (M : XManifold.{u} X x 1)
    [CWComplex (univ : Set M.M)] : Type _ :=
  {s : EnrichedPiSystem (univ : Set M.M) (FundamentalGroup X x)ᵐᵒᵖ M.baseVertices //
    M.IsCharacteristic s.system}

/-- A distinguished CW-decomposition of a 1-dimensional X-manifold (base points among the
vertices) with an enumeration of its edges and their canonical orientation `positive`, along
which the preferred charts, times their sign, increase.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 1, equation (9.4.a).
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
structure XManifold.OrientedCWDecomposition (M : XManifold.{u} X x 1)
    [CWComplex (univ : Set M.M)] where
  /-- The CW structure on `M` is a CW-decomposition. -/
  isCWDecomposition : M.IsCWDecomposition
  /-- The number of edges. -/
  k : ℕ
  /-- The enumeration of the edges. -/
  edge : Fin k ≃ cell (univ : Set M.M) 1
  /-- The canonical orientation of each edge. -/
  positive : cell (univ : Set M.M) 1 → Bool
  /-- Along the canonical orientation the preferred chart, times its sign, increases. -/
  isPositive : ∀ (e : cell (univ : Set M.M) 1) (t : unitInterval), (0 : ℝ) < t → (t : ℝ) < 1 →
    ∀ᶠ s in 𝓝[>] t,
      0 < (((M.orientation.sign (OrientedEdge.path (e, positive e) t) : ℤˣ) : ℤ) : ℝ) *
        (extChartAt (𝓡 1) (OrientedEdge.path (e, positive e) t)
            (OrientedEdge.path (e, positive e) s) 0 -
          extChartAt (𝓡 1) (OrientedEdge.path (e, positive e) t)
            (OrientedEdge.path (e, positive e) t) 0)

namespace XManifold.OrientedCWDecomposition

variable {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]

/-- The module `A(M, ωg) = ⨂_e L_{(ωg)_e}` over the canonically oriented edges; `K` if none.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 1, equation (9.4.a).
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
abbrev stateModule (d : M.OrientedCWDecomposition) (𝒜 : π → Submodule K L)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (s : EnrichedPiSystem (univ : Set M.M) (FundamentalGroup X x)ᵐᵒᵖ M.baseVertices) : Type _ :=
  ⨂[K] e : cell (univ : Set M.M) 1, 𝒜 (φ (s.induced (e, d.positive e)))

/-- The lattice state module `A(M) = ⊕_{(ω,g)} A(M, ωg)` (9.4.a), over the characteristic
enriched π-systems.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 1, equation (9.4.a).
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
abbrev latticeStateModule (d : M.OrientedCWDecomposition) (𝒜 : π → Submodule K L)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) : Type _ :=
  ⨁ s : M.CharacteristicEnrichedSystem, d.stateModule 𝒜 φ s.1

end XManifold.OrientedCWDecomposition

/-- The X-homeomorphism `f : M → N` carries the decomposition `d` of `M` to the decomposition
`d′` of `N`: along a bijection `e` of edges, the canonically oriented edges of `N` are the
`f`-images of those of `M` (traversed in the same direction), and along a bijection `σ` of the
characteristic enriched π-systems, `σ (ω, g)` is `(ω, g)` transported along `f`: the values of
`ω` agree at corresponding base vertices and those of `ωg` on corresponding edges. Then
`A(M) ≅ A(N)` (`IsXHomeomorphImage.latticeStateEquiv`), the identification along which the
gluing law composes the `τ(W)` (Lemma 9.4.1).
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def XManifold.OrientedCWDecomposition.IsXHomeomorphImage {M N : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] (f : M.XHomeomorph N)
    (d : M.OrientedCWDecomposition) (d' : N.OrientedCWDecomposition) : Prop :=
  ∃ (e : cell (univ : Set M.M) 1 ≃ cell (univ : Set N.M) 1)
    (σ : M.CharacteristicEnrichedSystem ≃ N.CharacteristicEnrichedSystem),
    (∀ a, IsEdgeImage f.toDiffeomorph (e a, d'.positive (e a)) (a, d.positive a)) ∧
    (∀ s (v : M.baseVertices) (w : N.baseVertices), (w.1.1 : N.M) = f.toDiffeomorph v.1.1 →
      (σ s).1.ω w = s.1.ω v) ∧
    ∀ s a, (σ s).1.induced (e a, d'.positive (e a)) = s.1.induced (a, d.positive a)

/-- The identification `A(M) ≅ A(N)` induced by an X-homeomorphism carrying `d` to `d′`: the
summands reindexed along the bijection of characteristic enriched π-systems, and in each the
tensor factors reindexed along the edge bijection.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def XManifold.OrientedCWDecomposition.IsXHomeomorphImage.latticeStateEquiv
    {M N : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)]
    {f : M.XHomeomorph N} {d : M.OrientedCWDecomposition} {d' : N.OrientedCWDecomposition}
    (hf : IsXHomeomorphImage f d d') (𝒜 : π → Submodule K L)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    d.latticeStateModule 𝒜 φ ≃ₗ[K] d'.latticeStateModule 𝒜 φ :=
  DirectSum.lequivCongrLeft K hf.choose_spec.choose ≪≫ₗ
    DFinsupp.mapRange.linearEquiv fun s' =>
      PiTensorProduct.reindex K _ hf.choose ≪≫ₗ PiTensorProduct.congr fun b =>
        LinearEquiv.ofEq _ _ (by
          have hb := hf.choose_spec.choose_spec.2.2 (hf.choose_spec.choose.symm s')
            (hf.choose.symm b)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
          rw [hb])

variable {W : XSurface.{u} X x}
  [CWComplex (univ : Set W.W)] [CWComplex (univ : Set W.xBase₀.M)]
  [CWComplex (univ : Set W.xBase₁.M)] {d₀ : W.xBase₀.OrientedCWDecomposition}
  {d₁ : W.xBase₁.OrientedCWDecomposition} {m : ℕ}

/-- The CW-decomposition `T` of `W` with the flag presentation `P` extends those of the bases: the
`i`-th incoming slot is the image of the `i`-th canonically oriented edge of `M₀`, and the `i`-th
outgoing slot is the reverse of the image of that of `M₁`.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def _root_.ComplementaryLemmas.ExtendsDecompositions (P : W.FlagPresentation d₀.k m d₁.k) : Prop :=
  (∀ i, IsEdgeImage (C := (univ : Set W.xBase₀.M)) W.incl₀ (P.edge (.inl i))
      (d₀.edge i, d₀.positive (d₀.edge i))) ∧
    ∀ i, IsEdgeImage (C := (univ : Set W.xBase₁.M)) W.incl₁ (P.edge (.inr (.inr i))).rev
      (d₁.edge i, d₁.positive (d₁.edge i))

/-- `T` extends the CW-decompositions of the bases and `(ω, g)` on `T` extends
`(ω₀, g₀) ∪ (ω₁, g₁)` (the outgoing slots are reversed edges, so `g` takes the value `g_e⁻¹` there),
and `g` is characteristic.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def XSurface.FlagPresentation.ExtendsEnriched (P : W.FlagPresentation d₀.k m d₁.k)
    (s₀ : W.xBase₀.CharacteristicEnrichedSystem) (s₁ : W.xBase₁.CharacteristicEnrichedSystem)
    (s : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices) : Prop :=
  ComplementaryLemmas.ExtendsDecompositions P ∧
  (∀ i, s.system (P.edge (.inl i)) = s₀.1.system (d₀.edge i, d₀.positive (d₀.edge i))) ∧
  (∀ i, s.system (P.edge (.inr (.inr i))) =
    (s₁.1.system (d₁.edge i, d₁.positive (d₁.edge i)))⁻¹) ∧
  (∀ v w, (w.1.1 : W.W) = W.incl₀ v.1.1 → s.ω w = s₀.1.ω v) ∧
  (∀ v w, (w.1.1 : W.W) = W.incl₁ v.1.1 → s.ω w = s₁.1.ω v) ∧
  ∃ f : C(W.W, X), s.system.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints

variable [Finite π]

/-- The homomorphism `⟨ωg⟩ : A(M₀, ω₀g₀) → A(M₁, ω₁g₁)` of §7.4, for the system `ωg` on `T` of an
enriched system `s = (ω, g)`: the amplitude of the flag presentation `P` labelled by `ωg`.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def _root_.ComplementaryLemmas.enrichedAmplitude (h : IsNonDegenerateAlgebra 𝒜)
    (P : W.FlagPresentation d₀.k m d₁.k) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (s₀ : W.xBase₀.CharacteristicEnrichedSystem) (s₁ : W.xBase₁.CharacteristicEnrichedSystem)
    (s : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices) :
    d₀.stateModule 𝒜 φ s₀.1 →ₗ[K] d₁.stateModule 𝒜 φ s₁.1 :=
  PiTensorProduct.map (fun _ => h.toIsGroupGradedAlgebra.decompose _) ∘ₗ
    (PiTensorProduct.reindex K (fun _ => L) d₁.edge).toLinearMap ∘ₗ
    h.amplitude P.toFlagData (fun e => φ (s.induced (P.edge (.inr (.inl (e, 0))))))
      (fun i => φ (s₁.1.induced (d₁.edge i, d₁.positive (d₁.edge i)))) ∘ₗ
    (PiTensorProduct.reindex K (fun _ => L) d₀.edge.symm).toLinearMap ∘ₗ
    PiTensorProduct.map fun _ => Submodule.subtype _

/-- The block `τ(W; (ω₀, g₀), (ω₁, g₁)) : A(M₀, ω₀g₀) → A(M₁, ω₁g₁)`, equal to
`(|F| / card G) Σ_{g ∈ G} ⟨ωg⟩`: `G` is the set of characteristic systems on `T` extending
`g₀ ∪ g₁` and `F` the group of maps `Vert(T) → π` equal to `1` on `∂W` (in the proof of Lemma 9.4.1,
`G` is an orbit of `F`, so the quotient, taken in `ℕ`, is exact). If every component of `W` has
boundary, `|F| = card G` and this is the sum `Σ_{g ∈ G} ⟨ωg⟩` of the source; for a closed `W` it is
the state sum (9.3.a). With the factor the block of a disjoint union is the product of the blocks,
and gluing composes the `τ(W)`, also when some components are closed and others are not. If
`π₁(X, x)` is infinite and `T` has a vertex off `∂W`, the value is `0`; in the source `X = K(π, 1)`
with `π` finite.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def XSurface.latticeBlock (h : IsNonDegenerateAlgebra 𝒜) (P : W.FlagPresentation d₀.k m d₁.k)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (s₀ : W.xBase₀.CharacteristicEnrichedSystem)
    (s₁ : W.xBase₁.CharacteristicEnrichedSystem) :
    d₀.stateModule 𝒜 φ s₀.1 →ₗ[K] d₁.stateModule 𝒜 φ s₁.1 :=
  (Nat.card (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁))) /
    Nat.card {s // P.ExtendsEnriched s₀ s₁ s}) •
    ∑ᶠ s : {s // P.ExtendsEnriched s₀ s₁ s}, ComplementaryLemmas.enrichedAmplitude h P φ s₀ s₁ s.1

open scoped Classical in
/-- The lattice cobordism homomorphism `τ(W) : A(M₀) → A(M₁)` of an X-cobordism: the block matrix of
the `τ(W; (ω₀, g₀), (ω₁, g₁))`. A closed `W`, which the source treats first (9.3.a), is included:
there `τ(W) : K → K` is the multiplication by the state sum. The sum over `(ω₁, g₁)` is finite if
`π₁(X, x)` is (as for `X = K(π, 1)` with `π` finite, the case of the source); if infinitely many
blocks are not zero, `finsum` is `0`.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 2.
Catalogue: qt-con-w-a-m0-a-m1-the-lattice-cobordism-homomorphism. -/
def XSurface.latticeCobordismMap (h : IsNonDegenerateAlgebra 𝒜)
    (P : W.FlagPresentation d₀.k m d₁.k) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    d₀.latticeStateModule 𝒜 φ →ₗ[K] d₁.latticeStateModule 𝒜 φ :=
  DirectSum.toModule K _ _ fun s₀ => ∑ᶠ s₁, DirectSum.lof K _ _ s₁ ∘ₗ
    XSurface.latticeBlock h P φ s₀ s₁

end HQFT
