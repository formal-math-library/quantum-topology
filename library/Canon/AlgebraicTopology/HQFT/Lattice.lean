import Canon.AlgebraicTopology.HQFT.Cohomological
import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.RingTheory.GradedAlgebra.Biangular
import Canon.Topology.CWComplex.Classical.SurfaceSkeleton
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.LinearAlgebra.TensorPower.Basic

open scoped Manifold TensorProduct DirectSum
open Set Topology Topology.CWComplex

universe u v w

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

namespace IsGroupGradedAlgebra

/-- The projection `L → Lα` along the decomposition `L = ⊕β Lβ` of a π-algebra.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
def proj (h : IsGroupGradedAlgebra 𝒜) (α : π) : L →ₗ[K] 𝒜 α :=
  DirectSum.component K π (fun β => 𝒜 β) α ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.independent
      h.iSup_eq_top)).symm.toLinearMap

/-- The face form `(a₁, …, aₙ) ↦ η (a₁ ⋯ aₙ, 1_L) = Tr (μ_{a₁ ⋯ aₙ} | L₁)` of a face with `n`
sides, on all of `L`: the product is projected to `L₁` first (so `0` off `L₁`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
def cyclicForm (h : IsGroupGradedAlgebra 𝒜) (n : ℕ) : MultilinearMap K (fun _ : Fin n => L) K :=
  (h.pieceTrace 1 ∘ₗ h.mulLeftOn 1 ∘ₗ h.proj 1).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin K n L)

end IsGroupGradedAlgebra

namespace HQFT

/-- Flag data of a surface with `k₀` incoming, `m` interior and `k₁` outgoing edges: cells
(faces, or skeleton vertices) with `sides c` cyclically ordered sides, and a bijection of flags
with edge slots: an incoming edge, an interior edge `e` with its side `0` (carrying `L_{g_e}`) or
`1` (carrying `L_{g_e⁻¹}`), or an outgoing edge (carrying `L_{g_e⁻¹}`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
structure FlagData (k₀ m k₁ : ℕ) where
  /-- The cells carrying the cyclic forms. -/
  Cell : Type
  [fintype : Fintype Cell]
  /-- The number of sides of a cell. -/
  sides : Cell → ℕ
  /-- The slot of the `j`-th side of a cell. -/
  flag : (Σ c, Fin (sides c)) ≃ Fin k₀ ⊕ (Fin m × Fin 2) ⊕ Fin k₁

attribute [instance] FlagData.fintype

end HQFT

namespace IsBiangularAlgebra

open HQFT

/-- The state sum amplitude `⨂^{k₀} L → ⨂^{k₁} L`: `v ↦ D_g (v · B_g · B_out)`, with `B_g` the
ordered product of the copairings `b_{g_e}` of the interior edges, `B_out` that of the outgoing
ones (their `L_{g_e}` factors left free), and `D_g` the product of the face forms.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
def amplitude (h : IsBiangularAlgebra 𝒜) {k₀ m k₁ : ℕ} (d : FlagData k₀ m k₁) (g : Fin m → π)
    (g₁ : Fin k₁ → π) : ⨂[K]^k₀ L →ₗ[K] ⨂[K]^k₁ L :=
  let pair : π → ⨂[K]^2 L := fun α => TensorPower.mulEquiv (n := 1) (m := 1) (TensorProduct.map
    ((PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => L) 0).symm.toLinearMap ∘ₗ
      (𝒜 α).subtype)
    ((PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => L) 0).symm.toLinearMap ∘ₗ
      (𝒜 α⁻¹).subtype)
    (h.canonicalElement α))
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
  let D : MultilinearMap K (fun _ : Fin (k₀ + (m * 2 + k₁ * 2)) => L) (⨂[K]^k₁ L) :=
    (TensorProduct.lid K _).toLinearMap.compMultilinearMap
      (((((MultilinearMap.mkPiAlgebra K d.Cell K).compMultilinearMap fun c =>
        h.toIsGroupGradedAlgebra.cyclicForm (d.sides c)).domDomCongr d.flag).domCoprod
        (PiTensorProduct.tprod K)).domDomCongr slot.symm)
  PiTensorProduct.lift D ∘ₗ DirectSum.component K ℕ (fun n => ⨂[K]^n L) _ ∘ₗ
    LinearMap.mulRight K word ∘ₗ DirectSum.lof K ℕ (fun n => ⨂[K]^n L) k₀

/-- The state sum `⟨g⟩ = D_g (B_g) ∈ K` of closed flag data labelled by `g_e ∈ π`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.4, unnumbered.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
def stateSum (h : IsBiangularAlgebra 𝒜) {m : ℕ} (d : FlagData 0 m 0) (g : Fin m → π) : K :=
  (TensorPower.algebraMap₀ (R := K) (M := L)).symm
    (h.amplitude d g finZeroElim (TensorPower.algebraMap₀ 1))

end IsBiangularAlgebra

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- `w` is a boundary word of the face `Δ` in Turaev's flag orientation: each flag `(Δ, e)`
orients `e` with `Δ` on its right, i.e. (inward vector, `e`) is positively oriented in `W`. So `w`
is a boundary word as in `IsBoundaryWord` whose parametrisation `σ = r (cos θ, sin θ)` of the
boundary of the square `[-1, 1]²` winds clockwise (`θ` decreasing) when the characteristic map
`Φ_Δ = map 2 Δ` preserves the orientation of `W` and counterclockwise when it reverses it. `Φ_Δ` is
tested at one interior point where it is differentiable in a chart of `W`, through the sign of its
Jacobian.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
def Cobordism.IsOrientedBoundaryWord (W : Cobordism.{u} 1) [CWComplex (univ : Set W.W)]
    (Δ : cell (univ : Set W.W) 2) (w : List (OrientedEdge (univ : Set W.W))) : Prop :=
  ∃ (σ : ℝ → Fin 2 → ℝ) (r θ : ℝ → ℝ) (p : W.W) (P : Edgepath (univ : Set W.W) p p),
    Continuous σ ∧ Function.Periodic σ 1 ∧ InjOn σ (Ico 0 1) ∧ range σ = Metric.sphere 0 1 ∧
    (∀ t : unitInterval, P.toPath t = map 2 Δ (σ t)) ∧ P.steps = w ∧
    (∀ t, 0 < r t ∧ σ t = ![r t * Real.cos (θ t), r t * Real.sin (θ t)]) ∧
    ∃ (y : Fin 2 → ℝ) (D : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1))), y ∈ Metric.ball 0 1 ∧
      HasFDerivAt (extChartAt (𝓡∂ (1 + 1)) (map 2 Δ y) ∘ map 2 Δ) D y ∧
      ((StrictAnti θ ∧ 0 < (((W.orientation.sign (map 2 Δ y) : ℤˣ) : ℤ) : ℝ) *
          (D (Pi.single 0 1) 0 * D (Pi.single 1 1) 1 -
            D (Pi.single 0 1) 1 * D (Pi.single 1 1) 0)) ∨
        (StrictMono θ ∧ (((W.orientation.sign (map 2 Δ y) : ℤˣ) : ℤ) : ℝ) *
          (D (Pi.single 0 1) 0 * D (Pi.single 1 1) 1 -
            D (Pi.single 0 1) 1 * D (Pi.single 1 1) 0) < 0))

/-- A flag presentation of a CW-decomposition `T` of an X-surface `W`: flag data whose cells are
the faces, each word (the oriented edges of its flags, in order) a boundary word of its face in
the flag orientation (face on the right of each side); each edge of `T` exactly once a slot
(interior edges twice, with both orientations); incoming and outgoing slots lie on `M₀`, resp.
`M₁`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
structure XSurface.FlagPresentation (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    (k₀ m k₁ : ℕ) extends FlagData k₀ m k₁ where
  /-- The CW structure on `W` is a CW-decomposition. -/
  isCWDecomposition : W.IsCWDecomposition
  /-- The oriented edge of a slot, oriented as seen from its face. -/
  edge : Fin k₀ ⊕ (Fin m × Fin 2) ⊕ Fin k₁ → OrientedEdge (univ : Set W.W)
  /-- The two slots of an interior edge carry its two orientations. -/
  rev_edge : ∀ e, edge (.inr (.inl (e, 1))) = (edge (.inr (.inl (e, 0)))).rev
  /-- Every edge of `T` is the edge of exactly one slot (an interior edge through its slot `0`). -/
  bijective : Function.Bijective fun s : Fin k₀ ⊕ Fin m ⊕ Fin k₁ =>
    (edge (Sum.map id (Sum.map (·, 0) id) s)).1
  /-- The cells are the faces of `T`. -/
  cellEquiv : Cell ≃ cell (univ : Set W.W) 2
  /-- The word of a cell is a boundary word of its face, with the face on the right. -/
  isOrientedBoundaryWord : ∀ c, W.toCobordism.IsOrientedBoundaryWord (cellEquiv c)
    (List.ofFn fun j => edge (flag ⟨c, j⟩))
  /-- Incoming slots lie on `M₀`. -/
  incoming : ∀ i, openCell 1 (edge (.inl i)).1 ⊆ range W.incl₀
  /-- Outgoing slots lie on `M₁`. -/
  outgoing : ∀ i, openCell 1 (edge (.inr (.inr i))).1 ⊆ range W.incl₁

/-- The state sum `τ(W) = ⟨g⟩` of a closed X-surface from a flag presentation of a
CW-decomposition and a π-system `g` (with `φ : π₁(X, x)ᵐᵒᵖ → π`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.3, prose.
Catalogue: qt-con-turaev-viro-style-state-sum-lattice-state-sum-for-a-biangula. -/
def XSurface.latticeStateSum (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] {m : ℕ} (P : W.FlagPresentation 0 m 0)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) : K :=
  h.stateSum P.toFlagData fun e => φ (g (P.edge (.inr (.inl (e, 0)))))

/-- A trivialized 1-dimensional X-manifold: a CW-decomposition of `M` (base points among the
vertices) with a characteristic π-system, an enumeration of its edges, and the canonical
orientation `positive` of each edge, along which the preferred charts increase when their sign
is `+1` (decrease when it is `-1`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-def-trivialized-1-dimensional-x-manifold. -/
structure XManifold.Trivialization (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)] where
  /-- The CW structure on `M` is a CW-decomposition. -/
  isCWDecomposition : M.IsCWDecomposition
  /-- The π-system of the trivialization. -/
  system : PiSystem (univ : Set M.M) (FundamentalGroup X x)ᵐᵒᵖ
  /-- The π-system is characteristic. -/
  isCharacteristic : M.IsCharacteristic system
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

/-- The module `A(M) = ⨂_e L_{g_e}` of a trivialized 1-manifold, `e` over its canonically
oriented edges; `K` for `M = ∅`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-con-the-module-a-m-of-a-trivialized-1-manifold. -/
abbrev XManifold.Trivialization.latticeModule {M : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] (t : M.Trivialization) (𝒜 : π → Submodule K L)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) : Type _ :=
  ⨂[K] e : cell (univ : Set M.M) 1, 𝒜 (φ (t.system (e, t.positive e)))

/-- The oriented edge `ε` is the image of `ε₀` under `j`, traversed in the same direction: its
standard traversal is `j ∘ ε₀.path` up to an increasing reparametrisation fixing the ends.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-w-as-a-homomorphism-between-trivialized-boundary-modules. -/
def IsEdgeImage {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {C : Set Y}
    [CWComplex C] {D : Set Z} [CWComplex D] (j : Y → Z) (ε : OrientedEdge D)
    (ε₀ : OrientedEdge C) : Prop :=
  ∃ σ : C(unitInterval, unitInterval), Monotone σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
    ∀ s, (ε.path s : Z) = j (ε₀.path (σ s))

/-- Trivializations `tM`, `tN`, `tL` of `M`, `N` and of their disjoint union `L` (along `D`) are
compatible: the canonically oriented edges of `L` are the `D`-images of those of `M` and of `N`,
with the same holonomies. Then `A(L) = A(M) ⊗ A(N)` along the edge bijection.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 1).
Catalogue: qt-con-the-module-a-m-of-a-trivialized-1-manifold. -/
def XManifold.Trivialization.IsDisjointUnion {M N L : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set L.M)]
    (D : M.DisjointUnion N L) (tM : M.Trivialization) (tN : N.Trivialization)
    (tL : L.Trivialization) : Prop :=
  ∃ e : cell (univ : Set L.M) 1 ≃ cell (univ : Set M.M) 1 ⊕ cell (univ : Set N.M) 1,
    (∀ a b, e a = .inl b → IsEdgeImage D.i (a, tL.positive a) (b, tM.positive b) ∧
      tL.system (a, tL.positive a) = tM.system (b, tM.positive b)) ∧
    ∀ a b, e a = .inr b → IsEdgeImage D.j (a, tL.positive a) (b, tN.positive b) ∧
      tL.system (a, tL.positive a) = tN.system (b, tN.positive b)

/-- The X-homeomorphism `f : M → N` carries the trivialization `t` of `M` to the trivialization
`t'` of `N`: along a bijection of edges, the canonically oriented edges of `N` are the `f`-images
of those of `M` (traversed in the same direction), with the same holonomies. Then
`A(M, t) ≅ A(N, t')` (`IsXHomeomorphImage.latticeEquiv`), the identification along which the
gluing law (1.2.5) composes amplitudes (Lemma 7.4.1).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-w-as-a-homomorphism-between-trivialized-boundary-modules. -/
def XManifold.Trivialization.IsXHomeomorphImage {M N : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] (f : M.XHomeomorph N)
    (t : M.Trivialization) (t' : N.Trivialization) : Prop :=
  ∃ e : cell (univ : Set M.M) 1 ≃ cell (univ : Set N.M) 1, ∀ a,
    IsEdgeImage f.toDiffeomorph (e a, t'.positive (e a)) (a, t.positive a) ∧
      t'.system (e a, t'.positive (e a)) = t.system (a, t.positive a)

/-- The identification `A(M, t) ≅ A(N, t')` induced by an X-homeomorphism carrying `t` to `t'`:
the tensor factors reindexed along the edge bijection.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-w-as-a-homomorphism-between-trivialized-boundary-modules. -/
def XManifold.Trivialization.IsXHomeomorphImage.latticeEquiv {M N : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] {f : M.XHomeomorph N}
    {t : M.Trivialization} {t' : N.Trivialization} (hf : IsXHomeomorphImage f t t')
    (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    t.latticeModule 𝒜 φ ≃ₗ[K] t'.latticeModule 𝒜 φ :=
  PiTensorProduct.reindex K _ hf.choose ≪≫ₗ PiTensorProduct.congr fun b =>
    LinearEquiv.ofEq _ _ (by
      have hb := (hf.choose_spec (hf.choose.symm b)).2
      rw [Equiv.apply_symm_apply] at hb
      rw [hb])

/-- A flag presentation `P` with π-system `g` on `W` extends trivializations `t₀, t₁` of the
bases: the `i`-th incoming slot is the image of the `i`-th canonically oriented edge of `M₀` and
the `i`-th outgoing slot the reverse of the image of that of `M₁` (faces induce the opposite
orientation there), with `g` equal to `g_e` on `M₀` and to `g_e⁻¹` on `M₁`; and `g` is
characteristic.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-w-as-a-homomorphism-between-trivialized-boundary-modules. -/
def XSurface.FlagPresentation.Extends {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    {t₀ : W.xBase₀.Trivialization} {t₁ : W.xBase₁.Trivialization} {m : ℕ}
    (P : W.FlagPresentation t₀.k m t₁.k)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) : Prop :=
  (∀ i, IsEdgeImage (C := (univ : Set W.xBase₀.M)) W.incl₀ (P.edge (.inl i))
      (t₀.edge i, t₀.positive (t₀.edge i)) ∧
    g (P.edge (.inl i)) = t₀.system (t₀.edge i, t₀.positive (t₀.edge i))) ∧
  (∀ i, IsEdgeImage (C := (univ : Set W.xBase₁.M)) W.incl₁ (P.edge (.inr (.inr i))).rev
      (t₁.edge i, t₁.positive (t₁.edge i)) ∧
    g (P.edge (.inr (.inr i))) = (t₁.system (t₁.edge i, t₁.positive (t₁.edge i)))⁻¹) ∧
  ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints

/-- `τ(W) : A(M₀) → A(M₁)` of an X-cobordism with trivialized bases: the amplitude of a flag
presentation, between the slots of `M₀` and the free factors `L_{g_e}` of `M₁`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-w-as-a-homomorphism-between-trivialized-boundary-modules. -/
def XSurface.latticeAmplitude (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] [CWComplex (univ : Set W.xBase₀.M)]
    [CWComplex (univ : Set W.xBase₁.M)] (t₀ : W.xBase₀.Trivialization)
    (t₁ : W.xBase₁.Trivialization) {m : ℕ} (P : W.FlagPresentation t₀.k m t₁.k)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) :
    t₀.latticeModule 𝒜 φ →ₗ[K] t₁.latticeModule 𝒜 φ :=
  PiTensorProduct.map (fun _ => h.toIsGroupGradedAlgebra.proj _) ∘ₗ
    (PiTensorProduct.reindex K (fun _ => L) t₁.edge).toLinearMap ∘ₗ
    h.amplitude P.toFlagData (fun e => φ (g (P.edge (.inr (.inl (e, 0))))))
      (fun i => φ (t₁.system (t₁.edge i, t₁.positive (t₁.edge i)))) ∘ₗ
    (PiTensorProduct.reindex K (fun _ => L) t₀.edge.symm).toLinearMap ∘ₗ
    PiTensorProduct.map fun _ => Submodule.subtype _

/-- A flag presentation `P` of the glued X-surface `W = W₀ ∪_f W₁` (along `G`) restricts to
presentations `P₀`, `P₁` of the pieces: the cells of `P` are those of `P₀` and of `P₁`, the word
of each the `G`-image of the corresponding word of `P₀` or `P₁` with the same labels, the
incoming (outgoing) slots those of `P₀` (of `P₁`), and the outgoing edges of `P₀`, reversed, glued
to the incoming edges of `P₁`. This is the setting of Lemma 7.4.1 (gluing).
See more: Turaev, HQFTs in dimension 2 and group algebras, §7.4, prose (Step 2).
Catalogue: qt-con-w-as-a-homomorphism-between-trivialized-boundary-modules. -/
def XSurface.FlagPresentation.IsGluing {W₀ W₁ W : XSurface.{u} X x}
    [CWComplex (univ : Set W₀.W)] [CWComplex (univ : Set W₁.W)] [CWComplex (univ : Set W.W)]
    {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (G : XCobordism.Gluing W₀ W₁ W f)
    {k₀ m₀ k m₁ k₁ m : ℕ} (P₀ : W₀.FlagPresentation k₀ m₀ k) (P₁ : W₁.FlagPresentation k m₁ k₁)
    (P : W.FlagPresentation k₀ m k₁)
    (g₀ : PiSystem (univ : Set W₀.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (g₁ : PiSystem (univ : Set W₁.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) : Prop :=
  ∃ e : P.Cell ≃ P₀.Cell ⊕ P₁.Cell,
    (∀ c, List.Forall₂ (fun ε ε₀ => IsEdgeImage G.j₀ ε ε₀ ∧ g ε = g₀ ε₀)
      (List.ofFn fun j => P.edge (P.flag ⟨e.symm (.inl c), j⟩))
      (List.ofFn fun j => P₀.edge (P₀.flag ⟨c, j⟩))) ∧
    (∀ c, List.Forall₂ (fun ε ε₁ => IsEdgeImage G.j₁ ε ε₁ ∧ g ε = g₁ ε₁)
      (List.ofFn fun j => P.edge (P.flag ⟨e.symm (.inr c), j⟩))
      (List.ofFn fun j => P₁.edge (P₁.flag ⟨c, j⟩))) ∧
    (∀ i, IsEdgeImage G.j₀ (P.edge (.inl i)) (P₀.edge (.inl i))) ∧
    (∀ i, IsEdgeImage G.j₁ (P.edge (.inr (.inr i))) (P₁.edge (.inr (.inr i)))) ∧
    ∀ i, ∃ σ : C(unitInterval, unitInterval), Monotone σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ s, G.j₀ ((P₀.edge (.inr (.inr i))).rev.path s) = G.j₁ ((P₁.edge (.inl i)).path (σ s))

namespace Cobordism.Skeleton

variable {W : Cobordism.{u} 1}

/-- `dual` is the oriented duality `e ↦ e*` between the oriented edges of a skeleton `Γ` and of
the CW structure `T` on `W` (Turaev §8.2): compatible with reversal, the closed 1-cell `e*` meets
`Γ` in one point, in the open edge `e` (at the foot for a leg), and `e*` crosses `e` from right to
left: at the crossing, the velocities `v` of `e` and `w` of `e*` in a chart of `W` have
`det (v, w)` of the sign of the chart.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.2, prose.
Catalogue: qt-con-characteristic-map-g-w-x-associated-to-a-system-on-a-skeleto. -/
def IsOrientedDual (Γ : W.Skeleton) [CWComplex (univ : Set W.W)]
    (dual : OrientedEdge Γ.carrier ≃ OrientedEdge (univ : Set W.W)) : Prop :=
  ∀ ε, dual ε.rev = (dual ε).rev ∧ ∃ p, closedCell 1 (dual ε).1 ∩ Γ.carrier = {p} ∧
    (¬ Γ.IsLeg ε.1 → p ∈ openCell 1 ε.1) ∧ (Γ.IsLeg ε.1 → p ∈ cellFrontier 1 ε.1) ∧
    ∃ (s t : unitInterval) (v w : EuclideanSpace ℝ (Fin (1 + 1))),
      ((dual ε).path s : W.W) = p ∧ (ε.path t : W.W) = p ∧
      HasDerivWithinAt (extChartAt (𝓡∂ (1 + 1)) p ∘ ε.path.extend) v (Icc 0 1) t ∧
      HasDerivWithinAt (extChartAt (𝓡∂ (1 + 1)) p ∘ (dual ε).path.extend) w (Icc 0 1) s ∧
      0 < (((W.orientation.sign p : ℤˣ) : ℤ) : ℝ) * (v 0 * w 1 - v 1 * w 0)

/-- The characteristic map `g̃ : W → X` of a π-system `g` on a skeleton `Γ` (`π = π₁(X, x)ᵐᵒᵖ`):
`T` is the dual CW-decomposition `T_Γ`, `g̃` sends its vertices to `x` and the dual 1-cell `e*` of
each oriented edge `e` (crossing `e` once, from right to left) to a loop representing `g_e`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-con-characteristic-map-g-w-x-associated-to-a-system-on-a-skeleto. -/
def IsCharacteristicMap (Γ : W.Skeleton) [CWComplex (univ : Set W.W)]
    (g : PiSystem Γ.carrier (FundamentalGroup X x)ᵐᵒᵖ) (f : C(W.W, X)) : Prop :=
  Γ.IsDualDecomposition ∧ ∃ (dual : OrientedEdge Γ.carrier ≃ OrientedEdge (univ : Set W.W))
    (hv : ∀ v : vertices (univ : Set W.W), f v = x), Γ.IsOrientedDual dual ∧ ∀ ε,
      g ε = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((dual ε).path.map f.continuous).cast (hv _).symm (hv _).symm)))

/-- A flag presentation of a skeleton `Γ` of a closed surface, dual to `T = T_Γ`: cells are the
vertices of `Γ`, the sides of a vertex `u` its incoming oriented edges (slot `(e, 0)` is `e`,
`(e, 1)` is `e⁻¹`) in the cyclic order opposite to the orientation of `W` near `u`: their dual
edges, in that order, form the oriented boundary word (face on the right, §7.3) of the face of
`T` at `u`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.4, unnumbered.
Catalogue: qt-con-state-sum-w-g-of-a-closed-x-surface-via-a-skeleton. -/
structure FlagPresentation (Γ : W.Skeleton) [CWComplex (univ : Set W.W)] (m : ℕ)
    extends FlagData 0 m 0 where
  /-- The enumeration of the edges of `Γ`. -/
  edge : Fin m ≃ cell Γ.carrier 1
  /-- The vertex of `Γ` of each cell. -/
  vertex : Cell ≃ cell Γ.carrier 0
  /-- The sides of a cell are edges of `Γ` directed into its vertex. -/
  incoming : ∀ c j, ∃ p : Fin m × Fin 2, flag ⟨c, j⟩ = .inr (.inl p) ∧
    (OrientedEdge.tgt (C := Γ.carrier) (edge p.1, decide (p.2 = 0)) : W.W) = map 0 (vertex c) ![]
  /-- The CW structure on `W` is the decomposition `T_Γ` dual to `Γ`. -/
  isDualDecomposition : Γ.IsDualDecomposition
  /-- The oriented duality `e ↦ e*`. -/
  dual : OrientedEdge Γ.carrier ≃ OrientedEdge (univ : Set W.W)
  /-- `e*` crosses `e` once, from right to left. -/
  isOrientedDual : Γ.IsOrientedDual dual
  /-- The face of `T_Γ` of each cell. -/
  face : Cell ≃ cell (univ : Set W.W) 2
  /-- The vertex of a cell lies in its face. -/
  vertex_mem_face : ∀ c, map 0 (vertex c) ![] ∈ openCell 2 (face c)
  /-- The sides run in the cyclic order opposite to the orientation of `W`. -/
  isOrientedBoundaryWord : ∀ c, W.IsOrientedBoundaryWord (face c)
    (List.ofFn fun j => dual (Sum.elim (fun i => i.elim0)
      (Sum.elim (fun p => (edge p.1, decide (p.2 = 0))) fun i => i.elim0) (flag ⟨c, j⟩)))

/-- The skeleton state sum `τ(W) = ⟨g⟩ = D_g (B_g)` of a π-system `g` on a skeleton.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.4, unnumbered.
Catalogue: qt-con-state-sum-w-g-of-a-closed-x-surface-via-a-skeleton. -/
def FlagPresentation.stateSum (h : IsBiangularAlgebra 𝒜) {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] {m : ℕ} (P : FlagPresentation Γ m) (g : PiSystem Γ.carrier π) :
    K :=
  h.stateSum P.toFlagData fun e => g (P.edge e, true)

end Cobordism.Skeleton

/-- The skeleton presentation `P` of `Γ` and the presentation `Q` of the dual CW-decomposition
`T_Γ` of a closed X-surface `W` are compatible (§8.4): along a bijection of cells, the face of
each cell of `Q` is the face of `T_Γ` at the vertex of the cell of `P`, and its word is the list of
duals `e*` of the sides of that cell, in order. For compatible `P`, `Q` and a π-system `g*` on
`T_Γ` with `g*_{e*} = g_e`, the skeleton state sum of `g` is the §7.3 state sum of `g*`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.4, unnumbered.
Catalogue: qt-con-state-sum-w-g-of-a-closed-x-surface-via-a-skeleton. -/
def Cobordism.Skeleton.FlagPresentation.IsDualPresentation {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] {Γ : W.toCobordism.Skeleton} {m : ℕ}
    (P : Cobordism.Skeleton.FlagPresentation Γ m) (Q : W.FlagPresentation 0 m 0) : Prop :=
  ∃ e : P.Cell ≃ Q.Cell, ∀ c, Q.cellEquiv (e c) = P.face c ∧
    (List.ofFn fun j => Q.edge (Q.flag ⟨e c, j⟩)) =
      List.ofFn fun j => P.dual (Sum.elim (fun i => i.elim0)
        (Sum.elim (fun p => (P.edge p.1, decide (p.2 = 0))) fun i => i.elim0) (P.flag ⟨c, j⟩))

end HQFT
