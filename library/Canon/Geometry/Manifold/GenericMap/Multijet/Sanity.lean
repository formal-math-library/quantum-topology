import Canon.Geometry.Manifold.GenericMap.Multijet.Widening.Agreement
import Canon.Lemmas.Geometry.Manifold.FoldJet
import Canon.Lemmas.Geometry.Manifold.JetBundle.Taylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open Set Topology
open scoped Manifold ContDiff

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- For `M` empty and `s ≥ 1` the multijet space `J^k(M, N)` is empty: there is no source point.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isEmpty_multijetSpace [IsEmpty M] {s : ℕ} [NeZero s] (k : Fin s → ℕ) :
    IsEmpty (MultijetSpace I I' M N k) :=
  ⟨fun p => isEmptyElim (p.1 0).ends.1⟩

/-- For `M` empty and `s ≥ 1`, every manifold structure on the (empty) multijet space is the
canonical one, in every dimension `n`: every Taylor coordinate map has empty domain.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isTaylorMultijetStructure_of_isEmpty [IsEmpty M] {s : ℕ} [NeZero s] (k : Fin s → ℕ)
    (n : ℕ) [TopologicalSpace (MultijetSpace I I' M N k)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)] :
    IsTaylorMultijetStructure I I' M N k n := by
  have := isEmpty_multijetSpace I I' (M := M) (N := N) k
  refine ⟨inferInstance, fun φ ψ _ _ => ⟨⊥, ?_, fun p => isEmptyElim p.1, fun p => isEmptyElim p.1,
    ⟨PUnit, inferInstance, inferInstance, fun p => isEmptyElim p.1⟩,
    Topology.IsEmbedding.of_subsingleton _⟩⟩
  ext p
  exact isEmptyElim p

variable {I I'} in
/-- A canonical structure has the Taylor property in the preferred charts at any points `zᵢ` of
`M` and `wᵢ` of `N`: the chart data `φᵢ = chartAt zᵢ`, `ψᵢ = chartAt wᵢ` of the definition. -/
theorem IsTaylorMultijetStructure.exists_chartAt {s : ℕ} {k : Fin s → ℕ} {n : ℕ}
    [TopologicalSpace (MultijetSpace I I' M N k)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)]
    (h : IsTaylorMultijetStructure I I' M N k n) (z : Fin s → M) (w : Fin s → N) :
    ∃ U : TopologicalSpace.Opens (MultijetSpace I I' M N k),
      (U : Set (MultijetSpace I I' M N k)) = {p | ∀ i,
        (p.1 i).ends.1 ∈ (chartAt H (z i)).source ∧
          (p.1 i).ends.2 ∈ (chartAt H' (w i)).source} ∧
      ∃ τ : U → (i : Fin s) → E ×
          ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E'),
        (∀ (p : U) (f : Fin s → C^∞⟮I, M; I', N⟯),
          (∀ i, jet I I' (k i) (f i) (p.1.1 i).ends.1 = p.1.1 i) →
            τ p = fun i => (extChartAt I (z i) (p.1.1 i).ends.1,
              fun m : Fin (k i + 1) => iteratedFDerivWithin ℝ m
                (extChartAt I' (w i) ∘ f i ∘ (extChartAt I (z i)).symm) (range I)
                (extChartAt I (z i) (p.1.1 i).ends.1))) ∧
        IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, (i : Fin s) → E ×
          ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E')) ∞ τ :=
  h.2 (fun i => chartAt H (z i)) (fun i => chartAt H' (w i)) (fun i => chart_mem_atlas H (z i))
    (fun i => chart_mem_atlas H' (w i))

/-- On the model spaces `H`, `H'` themselves, charted by their identity charts, the identity is
the only chart: a manifold structure on `J^k(H, H')` with the Taylor property for it is canonical. -/
theorem isTaylorMultijetStructure_of_chartAt_self {s : ℕ} {k : Fin s → ℕ} {n : ℕ}
    [TopologicalSpace (MultijetSpace I I' H H' k)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' H H' k)]
    (hm : IsManifold (𝓡 n) ∞ (MultijetSpace I I' H H' k)) (z : Fin s → H) (w : Fin s → H')
    (h : ∃ U : TopologicalSpace.Opens (MultijetSpace I I' H H' k),
      (U : Set (MultijetSpace I I' H H' k)) = {p | ∀ i,
        (p.1 i).ends.1 ∈ (chartAt H (z i)).source ∧
          (p.1 i).ends.2 ∈ (chartAt H' (w i)).source} ∧
      ∃ τ : U → (i : Fin s) → E ×
          ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E'),
        (∀ (p : U) (f : Fin s → C^∞⟮I, H; I', H'⟯),
          (∀ i, jet I I' (k i) (f i) (p.1.1 i).ends.1 = p.1.1 i) →
            τ p = fun i => (extChartAt I (z i) (p.1.1 i).ends.1,
              fun m : Fin (k i + 1) => iteratedFDerivWithin ℝ m
                (extChartAt I' (w i) ∘ f i ∘ (extChartAt I (z i)).symm) (range I)
                (extChartAt I (z i) (p.1.1 i).ends.1))) ∧
        IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, (i : Fin s) → E ×
          ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E')) ∞ τ) :
    IsTaylorMultijetStructure I I' H H' k n := by
  refine ⟨hm, fun φ ψ hφ hψ => ?_⟩
  obtain rfl : φ = fun i => chartAt H (z i) :=
    funext fun i => (chartedSpaceSelf_atlas.1 (hφ i)).trans (chartAt_self_eq).symm
  obtain rfl : ψ = fun i => chartAt H' (w i) :=
    funext fun i => (chartedSpaceSelf_atlas.1 (hψ i)).trans (chartAt_self_eq).symm
  exact h

/-- The multijet space `J^{(0)}(ℝ, ℝ)` of single `0`-jets of maps `ℝ → ℝ`. -/
abbrev ZeroJetLine : Type :=
  MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 0)

section Discrete

/-- The discrete topology on `J^{(0)}(ℝ, ℝ)`, a wrong topology. -/
local instance topZeroJetLine : TopologicalSpace ZeroJetLine := ⊥

/-- The discrete topology is discrete. -/
local instance discreteZeroJetLine : DiscreteTopology ZeroJetLine := ⟨rfl⟩

/-- The `0`-dimensional charts of the discrete `J^{(0)}(ℝ, ℝ)`. -/
local instance chartedZeroJetLine : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ZeroJetLine :=
  ChartedSpace.ofDiscreteTopology

/-- The discrete `0`-dimensional structure on `J^{(0)}(ℝ, ℝ) ≅ ℝ²` is not the canonical one: the
jets `j⁰(const c)(0)` form a path in the Taylor coordinates, which a smooth embedding of a discrete
space cannot meet in more than one point.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem not_isTaylorMultijetStructure_discrete :
    ¬ IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 0) 0 := by
  intro h
  obtain ⟨U, hU, τ, hτ, hemb⟩ := h.exists_chartAt (fun _ => 0) (fun _ => 0)
  let x₀ : Fin 1 ↪ ℝ := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let q : ℝ → ZeroJetLine := fun c =>
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) (ContMDiffMap.const c) x₀
  have hq : ∀ c, q c ∈ U := fun c => by
    rw [← SetLike.mem_coe, hU]
    intro i
    simp [chartAt_self_eq]
  let g : ℝ → U := fun c => ⟨q c, hq c⟩
  have hτg : ∀ c, τ (g c) = fun i => (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ),
      fun m : Fin ((fun _ : Fin 1 => 0) i + 1) => iteratedFDerivWithin ℝ m
        (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) ∘ (fun _ : ℝ => c) ∘ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm)
        (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ))) := fun c =>
    hτ (g c) (fun _ => ContMDiffMap.const c) (fun _ => rfl)
  have hcont : Continuous (τ ∘ g) := by
    refine continuous_pi fun i => ?_
    refine Continuous.prodMk ?_ (continuous_pi fun m => ?_)
    · simp only [hτg]
      exact continuous_const
    · have hm : m = 0 := Fin.ext (by
        simp only [Fin.val_zero]; have := m.isLt; omega)
      subst hm
      have e : (fun c => (τ (g c) i).2 0) =
          fun c => (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm c := by
        funext c
        rw [hτg c]
        ext
        rfl
      exact e ▸ (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.continuous
  have hg : Continuous g := hemb.isEmbedding.continuous_iff.2 hcont
  have h01 : g 0 = g 1 := PreconnectedSpace.constant inferInstance hg
  have := congrArg (fun p : U => (p.1.1 0).ends.2) h01
  exact zero_ne_one (α := ℝ) this

end Discrete

/-- On an open set `U`, the relatively open subsets `s ∩ U` are the preimages of open sets under a
topological embedding `τ : U → V`. -/
theorem isOpen_inter_iff_of_isEmbedding {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    (U : TopologicalSpace.Opens X) (τ : U → V) (hτ : IsEmbedding τ) (s : Set X) :
    IsOpen (s ∩ U) ↔ ∃ O : Set V, IsOpen O ∧ ∀ x (h : x ∈ U), x ∈ s ↔ τ ⟨x, h⟩ ∈ O := by
  constructor
  · intro hs
    obtain ⟨O, hO, hOs⟩ := hτ.isInducing.isOpen_iff.1 (hs.preimage continuous_subtype_val)
    exact ⟨O, hO, fun x h =>
      ⟨fun hx => (Set.ext_iff.1 hOs ⟨x, h⟩).2 ⟨hx, h⟩,
        fun hx => ((Set.ext_iff.1 hOs ⟨x, h⟩).1 hx).1⟩⟩
  · rintro ⟨O, hO, hsO⟩
    have e : s ∩ U = Subtype.val '' (τ ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨hs, hU⟩
        exact ⟨⟨x, hU⟩, (hsO x hU).1 hs, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyO, rfl⟩
        exact ⟨(hsO y hy).2 hyO, hy⟩
    rw [e]
    exact U.isOpen.isOpenMap_subtype_val _ (hO.preimage hτ.continuous)

/-- Two topologies are equal when they share a cover by open sets `W p ∋ p` and have the same
open subsets of each `W p`. -/
theorem topologicalSpace_eq_of_cover {X : Type*} {t₁ t₂ : TopologicalSpace X} (W : X → Set X)
    (hW : ∀ p, p ∈ W p) (h₁ : ∀ p, IsOpen[t₁] (W p)) (h₂ : ∀ p, IsOpen[t₂] (W p))
    (h : ∀ p s, IsOpen[t₁] (s ∩ W p) ↔ IsOpen[t₂] (s ∩ W p)) : t₁ = t₂ := by
  have key : ∀ t : TopologicalSpace X, (∀ p, IsOpen[t] (W p)) →
      ∀ s, IsOpen[t] s ↔ ∀ p ∈ s, IsOpen[t] (s ∩ W p) := by
    intro t ht s
    refine ⟨fun hs p _ => hs.inter (ht p), fun hs => ?_⟩
    refine (@isOpen_iff_forall_mem_open X t s).2 fun p hp => ?_
    exact ⟨s ∩ W p, inter_subset_left, hs p hp, hp, hW p⟩
  refine TopologicalSpace.ext_iff.2 fun s => ?_
  rw [key t₁ h₁, key t₂ h₂]
  exact forall₂_congr fun p _ => h p s

/-- A linear map `ℝ → ℝ²` is not onto. -/
theorem range_ne_top_fin_one_euclidean (L : (Fin 1 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range L ≠ ⊤ := by
  intro h
  have := LinearMap.finrank_range_le L
  rw [h, finrank_top, finrank_euclideanSpace_fin, Module.finrank_fin_fun] at this
  omega

/-- Every jet is the jet of some map at its source point. -/
theorem exists_jet_eq_of_ends {m : ℕ} (q : JetSpace I I' M N m) :
    ∃ f : C^∞⟮I, M; I', N⟯, jet I I' m f q.ends.1 = q := by
  induction q using Quotient.inductionOn with
  | h p => exact ⟨p.2, rfl⟩

/-- `J^{(0)}(ℝ, ℝ) ≃ ℝ × ℝ` through the source and target points. -/
def zeroJetLineEquiv : ZeroJetLine ≃ ℝ × ℝ where
  toFun p := (p.1 0).ends
  invFun y := multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) (ContMDiffMap.const y.2)
    ⟨fun _ => y.1, fun a b _ => Subsingleton.elim a b⟩
  left_inv p := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨f, hf⟩ := exists_jet_eq_of_ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (p.1 0)
    have h2 : (p.1 0).ends.2 = f (p.1 0).ends.1 :=
      (congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) hf)).symm
    exact (jet_zero_real_eq _ _ _ h2).trans hf
  right_inv _ := rfl

/-- The identification `J^{(0)}(ℝ, ℝ) ≃ ℝ × ℝ` reads the source and target points. -/
theorem zeroJetLineEquiv_apply (p : ZeroJetLine) : zeroJetLineEquiv p = (p.1 0).ends := rfl

/-- `ℝ² ≃ ℝ × ℝ`. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The space of Taylor coordinates of `J^{(0)}(ℝ, ℝ)` is `ℝ²`. -/
def taylorEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ((i : Fin 1) → ℝ ×
    ((m : Fin ((fun _ : Fin 1 => 0) i + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ)) :=
  planeEquiv.trans <| ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.piUnique ℝ
        fun m : Fin 1 => ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ).symm)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ _).symm

/-- The chart `J^{(0)}(ℝ, ℝ) ≃ ℝ²`. -/
def zeroJetLineChart : ZeroJetLine ≃ EuclideanSpace ℝ (Fin 2) :=
  zeroJetLineEquiv.trans planeEquiv.symm.toEquiv

/-- When the multijet of `f` misses `S`, multijet transversality to `S` reduces to the existence
of a canonical structure and the submanifold clause: `IsTransverseOn` is vacuous off the
intersection. -/
theorem isMultijetTransverse_iff_of_forall_notMem [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [T2Space M] [T2Space N] [I.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {s : ℕ} (k : Fin s → ℕ) (S : Set (MultijetSpace I I' M N k))
    (f : C^∞⟮I, M; I', N⟯) (hS : ∀ x : Fin s ↪ M, multijet I I' k f x ∉ S) :
    IsMultijetTransverse I I' k S f ↔
      (∃ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
        IsTaylorMultijetStructure I I' M N k n) ∧
      ∀ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
        IsTaylorMultijetStructure I I' M N k n →
        ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
          IsManifold (𝓡 d) ∞ S ∧ IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : S → _) := by
  refine ⟨fun h => ⟨h.1, fun n t c hT => (h.2 n t c hT).1⟩,
    fun h => ⟨h.1, fun n t c hT => ⟨h.2 n t c hT, ?_⟩⟩⟩
  intro d cs _ _ x y hy p hp
  rw [Set.mem_singleton_iff] at hy
  subst hy
  simp only [dif_pos x.injective] at hp
  exact (hS x (hp ▸ p.2)).elim

/-- Under a Taylor structure on `J^k(M, N)`, a subset of the Taylor chart set at `(z, w)` is open
exactly when it is the preimage of an open set under the Taylor coordinates, read on any choice of
representatives `f x` of the jets; the chart set itself is open.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isOpen_inter_iff_of_isTaylorMultijetStructure {s : ℕ} {k : Fin s → ℕ} {n : ℕ}
    [t : TopologicalSpace (MultijetSpace I I' M N k)]
    [c : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)]
    (h : IsTaylorMultijetStructure I I' M N k n) (z : Fin s → M) (w : Fin s → N)
    (f : MultijetSpace I I' M N k → Fin s → C^∞⟮I, M; I', N⟯)
    (hf : ∀ x i, jet I I' (k i) (f x i) (x.1 i).ends.1 = x.1 i)
    (A : Set (MultijetSpace I I' M N k)) :
    IsOpen {p : MultijetSpace I I' M N k | ∀ i, (p.1 i).ends.1 ∈ (chartAt H (z i)).source ∧
        (p.1 i).ends.2 ∈ (chartAt H' (w i)).source} ∧
    (IsOpen (A ∩ {p : MultijetSpace I I' M N k | ∀ i,
        (p.1 i).ends.1 ∈ (chartAt H (z i)).source ∧
        (p.1 i).ends.2 ∈ (chartAt H' (w i)).source}) ↔
      ∃ O : Set ((i : Fin s) → E ×
          ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E')),
        IsOpen O ∧ ∀ x ∈ {p : MultijetSpace I I' M N k | ∀ i,
          (p.1 i).ends.1 ∈ (chartAt H (z i)).source ∧ (p.1 i).ends.2 ∈ (chartAt H' (w i)).source},
          x ∈ A ↔ (fun i => (extChartAt I (z i) (x.1 i).ends.1,
            fun m : Fin (k i + 1) => iteratedFDerivWithin ℝ m
              (extChartAt I' (w i) ∘ f x i ∘ (extChartAt I (z i)).symm) (range I)
              (extChartAt I (z i) (x.1 i).ends.1))) ∈ O) := by
  obtain ⟨U, hU, τ, hτ, e⟩ := h.exists_chartAt z w
  rw [← hU, isOpen_inter_iff_of_isEmbedding U τ e.isEmbedding A]
  refine ⟨U.isOpen, exists_congr fun O => and_congr_right fun _ =>
    ⟨fun H x hx => ?_, fun H x hx => ?_⟩⟩
  · rw [← hτ ⟨x, hx⟩ (f x) (hf x)]
    exact H x hx
  · rw [hτ ⟨x, hx⟩ (f x) (hf x)]
    exact H x hx

/-- Two canonical structures on the same multijet space `J^k(M, N)`, of any dimensions `n₁`, `n₂`,
have the same topology: the Taylor coordinates are pinned pointwise (every jet is the jet of a
representative), both are embeddings, and their chart sets form the same open cover.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem topology_eq_of_isTaylorMultijetStructure {s : ℕ} (k : Fin s → ℕ) (n₁ n₂ : ℕ)
    (t₁ t₂ : TopologicalSpace (MultijetSpace I I' M N k))
    (c₁ : @ChartedSpace (EuclideanSpace ℝ (Fin n₁)) _ (MultijetSpace I I' M N k) t₁)
    (c₂ : @ChartedSpace (EuclideanSpace ℝ (Fin n₂)) _ (MultijetSpace I I' M N k) t₂)
    (h₁ : letI := t₁; letI := c₁; IsTaylorMultijetStructure I I' M N k n₁)
    (h₂ : letI := t₂; letI := c₂; IsTaylorMultijetStructure I I' M N k n₂) :
    t₁ = t₂ := by
  choose f hf using fun (x : MultijetSpace I I' M N k) (i : Fin s) =>
    exists_jet_eq_of_ends I I' (x.1 i)
  have H₁ := fun (z : Fin s → M) (w : Fin s → N) =>
    isOpen_inter_iff_of_isTaylorMultijetStructure I I' (t := t₁) (c := c₁) h₁ z w f hf
  have H₂ := fun (z : Fin s → M) (w : Fin s → N) =>
    isOpen_inter_iff_of_isTaylorMultijetStructure I I' (t := t₂) (c := c₂) h₂ z w f hf
  refine topologicalSpace_eq_of_cover (fun p => {q : MultijetSpace I I' M N k | ∀ i,
      (q.1 i).ends.1 ∈ (chartAt H (p.1 i).ends.1).source ∧
        (q.1 i).ends.2 ∈ (chartAt H' (p.1 i).ends.2).source})
    (fun p i => ⟨mem_chart_source H _, mem_chart_source H' _⟩)
    (fun p => (H₁ _ _ univ).1) (fun p => (H₂ _ _ univ).1) (fun p A => ?_)
  exact ((H₁ _ _ A).2).trans ((H₂ _ _ A).2).symm

/-- A map is multijet-transverse to the empty stratum exactly when the multijet space has a
canonical structure: for every canonical structure on `J^k(M, N)` the empty set is a submanifold
and nothing meets it.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_empty_iff [IsManifold I ∞ M] [IsManifold I' ∞ N] [T2Space M]
    [T2Space N] [I.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {s : ℕ} (k : Fin s → ℕ) (f : C^∞⟮I, M; I', N⟯) :
    IsMultijetTransverse I I' k (∅ : Set (MultijetSpace I I' M N k)) f ↔
      ∃ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
        IsTaylorMultijetStructure I I' M N k n := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro n _ _ _
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (∅ : Set (MultijetSpace I I' M N k)) :=
    ChartedSpace.empty _ _
  refine ⟨⟨0, cs, inferInstance,
    ⟨⟨ℝ, inferInstance, inferInstance, fun p => (notMem_empty _ p.2).elim⟩,
      IsEmbedding.subtypeVal⟩⟩, fun d _ _ _ x => ?_⟩
  intro y _ p _
  exact (notMem_empty _ p.2).elim

/-- For `M` empty and `s ≥ 1` every map is multijet-transverse to every stratum (the multijet
space is empty).
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_of_isEmpty [IsEmpty M] [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [T2Space M] [T2Space N] [I.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {s : ℕ} [NeZero s] (k : Fin s → ℕ)
    (S : Set (MultijetSpace I I' M N k)) (f : C^∞⟮I, M; I', N⟯) :
    IsMultijetTransverse I I' k S f := by
  have := isEmpty_multijetSpace I I' (M := M) (N := N) k
  rw [Set.eq_empty_of_isEmpty S]
  let _ : TopologicalSpace (MultijetSpace I I' M N k) := ⊥
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (MultijetSpace I I' M N k) :=
    ChartedSpace.empty _ _
  exact (isMultijetTransverse_empty_iff I I' k f).2
    ⟨0, inferInstance, inferInstance, isTaylorMultijetStructure_of_isEmpty I I' k 0⟩

/-- With no points (`s = 0`) the multijet space is a point, and once it has a canonical structure
every map is multijet-transverse to the whole of it, although its multijet meets it:
transversality is not disjointness. Along the way a canonical structure on the point is
`0`-dimensional (its Taylor chart is an immersion into the zero space).
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_univ_of_fin_zero [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [T2Space M] [T2Space N] [I.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (k : Fin 0 → ℕ) (f : C^∞⟮I, M; I', N⟯)
    (h : ∃ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
      IsTaylorMultijetStructure I I' M N k n) :
    IsMultijetTransverse I I' k (univ : Set (MultijetSpace I I' M N k)) f := by
  refine ⟨h, ?_⟩
  intro n _ _ hT
  have hsub : Subsingleton (MultijetSpace I I' M N k) :=
    ⟨fun p q => Subtype.ext (funext fun i => i.elim0)⟩
  let p₀ : MultijetSpace I I' M N k := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have := hT.1
  obtain ⟨U, hU, τ, -, hemb⟩ := hT.exists_chartAt (fun i => i.elim0) (fun i => i.elim0)
  have hp₀ : p₀ ∈ U := by
    rw [← SetLike.mem_coe, hU]
    exact fun i => i.elim0
  have hE : Subsingleton (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨F, _, _, hF⟩ := hemb.isImmersion
    let e := (hF ⟨p₀, hp₀⟩).equiv
    exact ⟨fun a b => congrArg Prod.fst (e.injective (Subsingleton.elim (e (a, 0)) (e (b, 0))))⟩
  refine ⟨⟨n, (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (⊤ : TopologicalSpace.Opens (MultijetSpace I I' M N k))),
    (inferInstance : IsManifold (𝓡 n) ∞ (⊤ : TopologicalSpace.Opens (MultijetSpace I I' M N k))),
    IsSmoothEmbedding.of_opens (⊤ : TopologicalSpace.Opens (MultijetSpace I I' M N k))⟩,
    fun d _ _ hι x => ?_⟩
  intro y _ p _
  refine ⟨(mdifferentiableAt_const (c := p₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _),
    (hι.contMDiff p).mdifferentiableAt (by simp), ?_⟩
  refine eq_top_iff.2 fun v _ => ?_
  rw [show v = 0 from @Subsingleton.elim _ hE v 0]
  exact zero_mem _

section Taylor

/-- The topology of `J^{(0)}(ℝ, ℝ)` transported from `ℝ²` along the source and target points. -/
local instance topTaylorZeroJetLine : TopologicalSpace ZeroJetLine :=
  TopologicalSpace.induced zeroJetLineChart inferInstance

/-- The chart `J^{(0)}(ℝ, ℝ) ≃ ℝ²` as a homeomorphism. -/
def zeroJetLineHomeomorph : ZeroJetLine ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  zeroJetLineChart.toHomeomorphOfIsInducing ⟨rfl⟩

/-- The single chart of `J^{(0)}(ℝ, ℝ)`. -/
local instance chartedTaylorZeroJetLine : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ZeroJetLine :=
  zeroJetLineHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- `J^{(0)}(ℝ, ℝ)` with its single chart is a smooth manifold. -/
local instance isManifoldTaylorZeroJetLine : IsManifold (𝓡 2) ∞ ZeroJetLine :=
  haveI := zeroJetLineHomeomorph.toOpenPartialHomeomorph.singleton_hasGroupoid _
    (contDiffGroupoid ∞ (𝓡 2))
  IsManifold.mk' _ _ _

/-- The structure on `J^{(0)}(ℝ, ℝ) ≅ ℝ²` transported from `ℝ²` along the source and target points
is canonical, in dimension `2`: the Taylor coordinates of a `0`-jet are its source point and its
value, a linear identification with `ℝ²`.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isTaylorMultijetStructure_zeroJetLine :
    IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 0) 2 := by
  refine isTaylorMultijetStructure_of_chartAt_self 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) inferInstance (fun _ => 0)
    (fun _ => 0) ⟨⊤, ?_, fun p => taylorEquiv (zeroJetLineHomeomorph p.1), ?_, ?_⟩
  · ext p
    simp [chartAt_self_eq]
  · intro p f hf
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 : (p.1.1 0).ends.2 = f 0 (p.1.1 0).ends.1 :=
      (congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (hf 0))).symm
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm]
    refine Prod.ext ?_ (funext fun m => ?_)
    · simp [taylorEquiv, zeroJetLineHomeomorph, zeroJetLineChart, zeroJetLineEquiv_apply,
        planeEquiv]
    · obtain rfl : m = 0 := Subsingleton.elim (α := Fin 1) _ _
      ext
      simp [taylorEquiv, zeroJetLineHomeomorph, zeroJetLineChart, zeroJetLineEquiv_apply,
        planeEquiv, iteratedFDerivWithin_zero_apply, h2]
      rfl
  · refine ⟨⟨PUnit, inferInstance, inferInstance, fun p => ?_⟩,
      taylorEquiv.toHomeomorph.isEmbedding.comp
        (zeroJetLineHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)⟩
    apply IsImmersionAtOfComplement.mk_of_continuousAt
      (taylorEquiv.continuous.comp
        (zeroJetLineHomeomorph.continuous.comp continuous_subtype_val)).continuousAt
      ((ContinuousLinearEquiv.prodUnique ℝ _ PUnit).trans taylorEquiv)
      (chartAt (EuclideanSpace ℝ (Fin 2)) p) (chartAt _ _) (mem_chart_source _ p)
      (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas _)
    intro x hx
    have hx' : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).target := by simpa using hx
    have h := (chartAt (EuclideanSpace ℝ (Fin 2)) p).right_inv hx'
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_apply,
      OpenPartialHomeomorph.extend, ModelWithCorners.toPartialEquiv_coe,
      PartialEquiv.trans_apply, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
      id_eq, PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply]
    exact congrArg taylorEquiv h

/-- `J^{(0)}(ℝ, ℝ)` has a canonical structure, of dimension `2`: the one transported from `ℝ²`
along the source and target points.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem exists_isTaylorMultijetStructure_zeroJetLine :
    ∃ (_ : TopologicalSpace (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 0))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 0)),
      IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 0) 2 :=
  ⟨topTaylorZeroJetLine, chartedTaylorZeroJetLine, isTaylorMultijetStructure_zeroJetLine⟩

/-- The constant map `ℝ → ℝ` at `0` is not multijet-transverse to the one-point stratum
`{j⁰(0)(0)}` of `J^{(0)}(ℝ, ℝ)`: for the canonical structure above, the point is the image of a
constant inclusion (zero differential) and the multijet has rank at most `1` in the
`2`-dimensional `J^{(0)}(ℝ, ℝ)`, so the two do not span at `x = 0`.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_const_zero :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends = (0, 0)} (ContMDiffMap.const 0) := by
  intro h
  obtain ⟨⟨d, cs, hman, hemb⟩, h2⟩ := h.2 2 topTaylorZeroJetLine chartedTaylorZeroJetLine
    isTaylorMultijetStructure_zeroJetLine
  let x₀ : Fin 1 ↪ ℝ := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let q₀ : ZeroJetLine :=
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) (ContMDiffMap.const 0) x₀
  have hq₀ : q₀ ∈ {p : ZeroJetLine | (p.1 0).ends = (0, 0)} := rfl
  have hsub : ∀ s : {p : ZeroJetLine | (p.1 0).ends = (0, 0)}, s = ⟨q₀, hq₀⟩ := fun s =>
    Subtype.ext (zeroJetLineEquiv.injective (s.2.trans hq₀.symm))
  have hval : (Subtype.val : {p : ZeroJetLine | (p.1 0).ends = (0, 0)} → ZeroJetLine) =
      fun _ => q₀ := funext fun s => congrArg Subtype.val (hsub s)
  obtain ⟨-, -, hspan⟩ := h2 d cs hman hemb x₀ x₀ rfl ⟨q₀, hq₀⟩
    (by simp only [dif_pos x₀.injective]; rfl)
  have hd : mfderiv (𝓡 d) (𝓡 2) (Subtype.val : {p : ZeroJetLine | (p.1 0).ends = (0, 0)} →
      ZeroJetLine) ⟨q₀, hq₀⟩ = 0 := by
    rw [hval]
    exact mfderiv_const
  rw [hd] at hspan
  exact range_ne_top_fin_one_euclidean _
    (top_unique (hspan.symm.le.trans (sup_le le_rfl (by rintro v ⟨w, rfl⟩; exact zero_mem _))))

/-- Dimension count in `J^{(0)}(ℝ, ℝ)`: a map `f : ℝ → ℝ` whose multijet is transverse to the
one-point stratum `{(a, b)}`, of codimension `2`, misses it, `f a ≠ b`. The multijet of a map of
the line has rank at most `1`, so where it met the point the two tangent spaces would not span
the `2`-dimensional `J^{(0)}(ℝ, ℝ)`.
Catalogue: qt-def-multijet-transversality. -/
theorem apply_ne_of_isMultijetTransverse_point (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a b : ℝ)
    (h : IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends = (a, b)} f) : f a ≠ b := by
  intro hab
  obtain ⟨⟨d, cs, hman, hemb⟩, h2⟩ := h.2 2 topTaylorZeroJetLine chartedTaylorZeroJetLine
    isTaylorMultijetStructure_zeroJetLine
  let x₀ : Fin 1 ↪ ℝ := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩
  let q₀ : ZeroJetLine := multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x₀
  have hq₀ : q₀ ∈ {p : ZeroJetLine | (p.1 0).ends = (a, b)} :=
    show (a, f a) = (a, b) from Prod.ext rfl hab
  have hsub : ∀ s : {p : ZeroJetLine | (p.1 0).ends = (a, b)}, s = ⟨q₀, hq₀⟩ := fun s =>
    Subtype.ext (zeroJetLineEquiv.injective (s.2.trans hq₀.symm))
  have hval : (Subtype.val : {p : ZeroJetLine | (p.1 0).ends = (a, b)} → ZeroJetLine) =
      fun _ => q₀ := funext fun s => congrArg Subtype.val (hsub s)
  obtain ⟨-, -, hspan⟩ := h2 d cs hman hemb x₀ x₀ rfl ⟨q₀, hq₀⟩
    (by simp only [dif_pos x₀.injective]; rfl)
  have hd : mfderiv (𝓡 d) (𝓡 2) (Subtype.val : {p : ZeroJetLine | (p.1 0).ends = (a, b)} →
      ZeroJetLine) ⟨q₀, hq₀⟩ = 0 := by
    rw [hval]
    exact mfderiv_const
  rw [hd] at hspan
  exact range_ne_top_fin_one_euclidean _
    (top_unique (hspan.symm.le.trans (sup_le le_rfl (by rintro v ⟨w, rfl⟩; exact zero_mem _))))

end Taylor

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The two tangent-line parts of the double-fold stratum are disjoint.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem disjoint_doubleFoldStratum :
    Disjoint (doubleFoldStratum I I' (M := M) (N := N) true) (doubleFoldStratum I I' false) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, -, h₁⟩ ⟨-, -, h₂⟩
  exact Bool.false_ne_true (h₂.1 (h₁.2 rfl))

/-- The part labelled `true` is the one where the two image lines `im dσ₀`, `im dσ₁` coincide.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem mem_doubleFoldStratum_true_iff (p : MultijetSpace I I' M N fun _ : Fin 2 => 2) :
    p ∈ doubleFoldStratum I I' true ↔ (∀ i, p.1 i ∈ JetSpace.boardmanStratum 1 0) ∧
      p ∈ MultijetSpace.coincidenceLocus I I' M N _ ∧
      LinearMap.range (JetSpace.differential one_le_two (p.1 0) : E →ₗ[ℝ] E') =
        LinearMap.range (JetSpace.differential one_le_two (p.1 1) : E →ₗ[ℝ] E') :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃.2 rfl⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, iff_of_true h₃ rfl⟩⟩

/-- Both parts of the double-fold stratum lie in the coincidence locus `β⁻¹(Δ_N)`.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem doubleFoldStratum_subset_coincidenceLocus (b : Bool) :
    doubleFoldStratum I I' (M := M) (N := N) b ⊆ MultijetSpace.coincidenceLocus I I' M N _ :=
  fun _ hp => hp.2.1

/-- The two parts cover the whole double-fold stratum `(S₁,₀ × S₁,₀) ∩ β⁻¹(Δ_N)`.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem doubleFoldStratum_union :
    doubleFoldStratum I I' (M := M) (N := N) true ∪ doubleFoldStratum I I' false =
      {p : MultijetSpace I I' M N (fun _ : Fin 2 => 2) |
        (∀ i, p.1 i ∈ JetSpace.boardmanStratum 1 0) ∧
          p ∈ MultijetSpace.coincidenceLocus I I' M N _} := by
  ext p
  constructor
  · rintro (⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩) <;> exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    by_cases h : p ∈ doubleFoldStratum I I' true
    · exact Or.inl h
    · exact Or.inr ⟨h₁, h₂,
        iff_of_false (fun hR => h ⟨h₁, h₂, iff_of_true hR rfl⟩) Bool.false_ne_true⟩

/-- Over an empty source `M` the double-fold stratum is empty (both parts).
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem doubleFoldStratum_eq_empty_of_isEmpty [IsEmpty M] (b : Bool) :
    doubleFoldStratum I I' (M := M) (N := N) b = ∅ := by
  have := isEmpty_multijetSpace I I' (M := M) (N := N) (fun _ : Fin 2 => 2)
  exact Set.eq_empty_of_isEmpty _

/-- `Φ` is the full intrinsic derivative of the `2`-jet `σ`, the source's map (1.6)
`T_x M → Hom(K, L)`, `Φ v u = [D²σ(v, u)]` for `K = ker dσ` and `L = coker dσ`. -/
def IsFullIntrinsic (σ : JetSpace I I' M N 2)
    (Φ : E →ₗ[ℝ] JetSpace.kernel one_le_two σ →ₗ[ℝ] JetSpace.Cokernel one_le_two σ) : Prop :=
  ∀ v u, Φ v u = Submodule.mkQ _ (JetSpace.iteratedDerivative 2 le_rfl σ ![v, (u : E)])

/-- For models of dimension `2` the stratum is the source's
`[(S₁^{(2),0} ∩ S₁,₀) × (S₁^{(2),0} ∩ S₁,₀)] ∩ β⁻¹(Δ_Y)`, split by `df(C₁) = df(C₂)`: a multijet
lies in the part `b` exactly when its two `2`-jets are in `S₁,₀` over a common target point, the
full intrinsic derivatives `Φᵢ` (the map (1.6)) exist and are onto (`σᵢ ∈ S₁^{(2),0}`), and the
lines `dσᵢ(Cᵢ)`, `Cᵢ = ker Φᵢ`, coincide iff `b = true`.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem mem_doubleFoldStratum_iff_fullIntrinsic (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) (b : Bool) (p : MultijetSpace I I' M N fun _ : Fin 2 => 2) :
    p ∈ doubleFoldStratum I I' b ↔ (∀ i, p.1 i ∈ JetSpace.boardmanStratum 1 0) ∧
      p ∈ MultijetSpace.coincidenceLocus I I' M N _ ∧
      ∃ Φ : (i : Fin 2) → E →ₗ[ℝ] JetSpace.kernel one_le_two (p.1 i) →ₗ[ℝ]
          JetSpace.Cokernel one_le_two (p.1 i),
        (∀ i, IsFullIntrinsic I I' (p.1 i) (Φ i) ∧ Function.Surjective (Φ i)) ∧
        ((LinearMap.ker (Φ 0)).map (JetSpace.differential one_le_two (p.1 0) : E →ₗ[ℝ] E') =
          (LinearMap.ker (Φ 1)).map (JetSpace.differential one_le_two (p.1 1) : E →ₗ[ℝ] E') ↔
            b = true) := by
  constructor
  · intro hp
    have hS : ∀ i, p.1 i ∈ JetSpace.boardmanStratum 1 0 := hp.1
    choose Φ hΦ using fun i =>
      (MultijetAgreement.fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hS i)).1
    exact ⟨hS, hp.2.1, Φ, fun i => ⟨hΦ i,
      ((MultijetAgreement.fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hS i)).2
        (Φ i) (hΦ i)).1⟩,
      ((MultijetAgreement.mem_doubleFoldStratum_iff_map_ker_fullIntrinsic hE hE' b p Φ hΦ).1
        hp).2.2⟩
  · rintro ⟨hS, hc, Φ, hΦ, hb⟩
    exact (MultijetAgreement.mem_doubleFoldStratum_iff_map_ker_fullIntrinsic hE hE' b p Φ
      fun i => (hΦ i).1).2 ⟨hS, hc, hb⟩

/-- For models of dimension `2` and a multijet of the double-fold stratum, the kernel `Cᵢ` of each
full intrinsic derivative is a complement of `ker dσᵢ`, and `dσᵢ(Cᵢ)` is the whole image line
`im dσᵢ`: the split of `doubleFoldStratum` by `im dσᵢ` is the printed one by `df(Cᵢ)`.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem map_ker_fullIntrinsic_eq_range_of_mem_doubleFoldStratum (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) {b : Bool} {p : MultijetSpace I I' M N fun _ : Fin 2 => 2}
    (hp : p ∈ doubleFoldStratum I I' b) (i : Fin 2)
    (Φ : E →ₗ[ℝ] JetSpace.kernel one_le_two (p.1 i) →ₗ[ℝ] JetSpace.Cokernel one_le_two (p.1 i))
    (hΦ : IsFullIntrinsic I I' (p.1 i) Φ) :
    LinearMap.ker Φ ⊓ JetSpace.kernel one_le_two (p.1 i) = ⊥ ∧
      LinearMap.ker Φ ⊔ JetSpace.kernel one_le_two (p.1 i) = ⊤ ∧
      (LinearMap.ker Φ).map (JetSpace.differential one_le_two (p.1 i) : E →ₗ[ℝ] E') =
        LinearMap.range (JetSpace.differential one_le_two (p.1 i) : E →ₗ[ℝ] E') :=
  ((MultijetAgreement.fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hp.1 i)).2 Φ hΦ).2

/-- `not_isTaylorMultijetStructure_discrete` with the discrete `0`-dimensional structure written
out: the discrete structure on `J^{(0)}(ℝ, ℝ)` is not canonical (its Taylor chart is no embedding).
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem not_isTaylorMultijetStructure_zeroJet_discrete :
    ¬ (letI : TopologicalSpace (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 0) := ⊥
      haveI : DiscreteTopology (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 0) := ⟨rfl⟩
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 0))
          (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 0) :=
        ChartedSpace.ofDiscreteTopology
      IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 0) 0) :=
  not_isTaylorMultijetStructure_discrete

/-- Two folds with a common target and the same (zero) image line lie in the part labelled `true`:
`j²(x²)(0)` and `j²((x - 1)²)(1)` in `J^{(2,2)}(ℝ, ℝ)`.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem mem_doubleFoldStratum_true_sq :
    (⟨![jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) 0,
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (⟨fun x : ℝ => (x - 1) ^ 2,
        ((contDiff_id.sub contDiff_const).pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) 1],
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends]⟩ :
        MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 2) ∈
      doubleFoldStratum 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) true := by
  refine ⟨fun i => ?_, fun i j => ?_, iff_of_true ?_ rfl⟩
  · fin_cases i
    · exact jet_two_mem_boardmanStratum_one_zero_real _ 0 (by ext; simp)
        (by rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]; simp)
    · exact jet_two_mem_boardmanStratum_one_zero_real _ 1 (by ext; simp)
        (by
          simp only [ContMDiffMap.coeFn_mk]
          rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
            iteratedDeriv_comp_sub_const (f := fun x : ℝ => x ^ 2) (s := 1)]; simp)
  · fin_cases i <;> fin_cases j <;> simp [jet, JetSpace.ends]
  · have h₀ : fderiv ℝ (fun x : ℝ => x ^ 2) 0 = 0 := by ext; simp
    have h₁ : fderiv ℝ (fun x : ℝ => (x - 1) ^ 2) 1 = 0 := by ext; simp
    simp [JetSpace.differential, jet, mfderiv_eq_fderiv]
    rw [h₀, h₁]

/-- Two folds with different targets, `j²(x²)(0)` and `j²((x - 1)² + 1)(1)` in
`J^{(2,2)}(ℝ, ℝ)`, are not in the double-fold stratum: it asks for a common target.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem notMem_doubleFoldStratum_true_sq_ne :
    (⟨![jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) 0,
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (⟨fun x : ℝ => (x - 1) ^ 2 + 1,
        (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) 1],
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends]⟩ :
        MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 2) ∉
      doubleFoldStratum 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) true := by
  rintro ⟨-, hc, -⟩
  have := hc 0 1
  change (0 : ℝ) ^ 2 = ((1 : ℝ) - 1) ^ 2 + 1 at this
  norm_num at this

/-- Two folds with a common target `0` and different image lines, `j²(x, y²)(0, 0)` (image
`ℝ × 0`) and `j²(y², x - 1)(1, 0)` (image `0 × ℝ`) in `J^{(2,2)}(ℝ², ℝ²)`, are not in the part
labelled `true`, which asks for the same image line.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem notMem_doubleFoldStratum_true_fold_cross :
    (⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
        (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) 0,
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1),
        ((contDiff_snd.pow 2).prodMk (contDiff_fst.sub contDiff_const)).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩ :
        MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2) ∉
      doubleFoldStratum 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) true := by
  rintro ⟨-, -, h⟩
  have key : ∀ σ τ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) 2, (∃ u, ∀ w,
      JetSpace.differential one_le_two σ u ≠ JetSpace.differential one_le_two τ w) →
      LinearMap.range (JetSpace.differential one_le_two σ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠
        LinearMap.range (JetSpace.differential one_le_two τ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rintro σ τ ⟨u, hu⟩ he
    obtain ⟨w, hw⟩ : JetSpace.differential one_le_two σ u ∈
        LinearMap.range (JetSpace.differential one_le_two τ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
      he ▸ LinearMap.mem_range_self _ u
    exact hu w hw.symm
  refine key _ _ ⟨(1, 0), fun w => ?_⟩ (h.2 rfl)
  have hF : fderiv ℝ (fun p : ℝ × ℝ => (p.1, p.2 ^ 2)) 0 (1, 0) = (1, 0) := by
    rw [DifferentiableAt.fderiv_prodMk (by fun_prop) (by fun_prop),
      (hasFDerivAt_snd.pow 2).fderiv]
    simp [fderiv_fst]
  have hG : (fderiv ℝ (fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1)) (1, 0) w).1 = 0 := by
    rw [DifferentiableAt.fderiv_prodMk (by fun_prop) (by fun_prop),
      (hasFDerivAt_snd.pow 2).fderiv]
    simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [JetSpace.differential, jet, mfderiv_eq_fderiv, Quotient.lift_mk,
    ContMDiffMap.coeFn_mk]
  intro he
  rw [hF] at he
  have := congrArg Prod.fst he
  simp only [hG] at this
  exact one_ne_zero this

/-- A fold jet and a regular jet with a common target, `j²(x²)(0)` and `j²(x - 1)(1)` in
`J^{(2,2)}(ℝ, ℝ)`, lie in neither part of the double-fold stratum: both jets have to be folds.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem notMem_doubleFoldStratum_sq_sub (b : Bool) :
    (⟨![jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) 0,
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (⟨fun x : ℝ => x - 1,
        (contDiff_id.sub contDiff_const).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) 1],
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends]⟩ :
        MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 2) ∉
      doubleFoldStratum 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) b := by
  rintro ⟨h, -, -⟩
  refine jet_two_notMem_boardmanStratum_one_zero_of_surjective _ 1 le_rfl ?_ (h 1)
  intro y
  exact ⟨y, by simp⟩

/-- Two folds of the plane with a common target `0` and different image lines, `j²(x, y²)(0, 0)`
(image `ℝ × 0`) and `j²(y², x - 1)(1, 0)` (image `0 × ℝ`) in `J^{(2,2)}(ℝ², ℝ²)`, lie in the part
labelled `false`, the one where the two image lines differ.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem mem_doubleFoldStratum_false_fold_cross :
    (⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
        (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) 0,
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1),
        ((contDiff_snd.pow 2).prodMk (contDiff_fst.sub contDiff_const)).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩ :
        MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2) ∈
      doubleFoldStratum 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) false := by
  refine ⟨fun i => ?_, fun i j => ?_, iff_of_false (fun h => ?_) Bool.false_ne_true⟩
  · fin_cases i
    · exact jet_two_fst_snd_sq_mem_boardmanStratum
    · exact jet_two_snd_sq_fst_sub_mem_boardmanStratum
  · fin_cases i <;> fin_cases j <;> simp [jet, JetSpace.ends]
  · exact notMem_doubleFoldStratum_true_fold_cross
      ⟨fun i => by
        fin_cases i
        · exact jet_two_fst_snd_sq_mem_boardmanStratum
        · exact jet_two_snd_sq_fst_sub_mem_boardmanStratum,
      fun i j => by fin_cases i <;> fin_cases j <;> simp [jet, JetSpace.ends],
      iff_of_true h rfl⟩

/-- Two folds of the plane with a common target `0` and the same image line `ℝ × 0`,
`j²(x, y²)(0, 0)` and `j²(x - 1, y²)(1, 0)` in `J^{(2,2)}(ℝ², ℝ²)`, lie in the part labelled
`true` of the double-fold stratum and not in the part labelled `false`: two tangent folds of a
surface.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem mem_doubleFoldStratum_fold_fold_iff (b : Bool) :
    (⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
        (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) 0,
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2),
        ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
          C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩ :
        MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2) ∈
      doubleFoldStratum 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) b ↔ b = true := by
  have hr : LinearMap.range (JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2), (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) 0) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      LinearMap.range (JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
        (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2),
          ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [differential_jet_two_fst_snd_sq, differential_jet_two_fst_sub_snd_sq]
  refine ⟨fun h => h.2.2.1 hr, fun hb => ⟨fun i => ?_, fun i j => ?_, iff_of_true hr hb⟩⟩
  · fin_cases i
    · exact jet_two_fst_snd_sq_mem_boardmanStratum
    · exact jet_two_fst_sub_snd_sq_mem_boardmanStratum
  · fin_cases i <;> fin_cases j <;> simp [jet, JetSpace.ends]

/-- Smooth maps out of `ℝ^1 = Fin 1 → ℝ` (read in its product charts) compose with smooth maps
between manifolds on `ℝ^m`, the structures on the middle and last spaces given by name. -/
theorem contMDiff_comp_of_pi_fin_one {X Y Z : Type*} [TopologicalSpace X]
    [ChartedSpace (ModelPi fun _ : Fin 1 => ℝ) X] {m₁ m₂ : ℕ} (tY : TopologicalSpace Y)
    (cY : ChartedSpace (EuclideanSpace ℝ (Fin m₁)) Y) (tZ : TopologicalSpace Z)
    (cZ : ChartedSpace (EuclideanSpace ℝ (Fin m₂)) Z) (f : X → Y) (g : Y → Z)
    (hg : ContMDiff (𝓡 m₁) (𝓡 m₂) ∞ g)
    (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 m₁) ∞ f) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 m₂) ∞ (g ∘ f) :=
  hg.comp hf

section TaylorPositive

attribute [local instance] topTaylorZeroJetLine chartedTaylorZeroJetLine
  isManifoldTaylorZeroJetLine

/-- For the structure on `J^{(0)}(ℝ, ℝ)` transported from `ℝ²`, the multijet `y ↦ j⁰(0)(y)` of the
constant map `0`, written through the chart, is smooth. -/
theorem contMDiff_zeroJetLine_const_zero_taylor :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (fun y : Fin 1 → ℝ => zeroJetLineChart.symm (planeEquiv.symm (y 0, 0))) := by
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (zeroJetLineHomeomorph.symm) := by
    have := contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (M := ZeroJetLine)
      (x := zeroJetLineHomeomorph.symm 0)
    simp only [chartAt, ChartedSpace.chartAt] at this
    simpa [contMDiffOn_univ] using this
  have hg : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (fun y : Fin 1 → ℝ => planeEquiv.symm (y 0, 0)) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(planeEquiv.symm.continuous.comp
      ((continuous_apply 0).prodMk continuous_const)).continuousAt, ?_⟩
    have hc : ContDiff ℝ ∞ (fun z : Fin 1 → ℝ => planeEquiv.symm (z 0, 0)) :=
      planeEquiv.symm.contDiff.comp ((contDiff_apply ℝ ℝ 0).prodMk contDiff_const)
    refine (hc.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · exact Filter.Eventually.of_forall fun z => by
        simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
          ChartedSpace.chartAt]
    · simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
        ChartedSpace.chartAt]
  exact hs.comp hg

/-- For the structure on `J^{(0)}(ℝ, ℝ)` transported from `ℝ²`, the multijet `y ↦ j⁰f(y)` of a
smooth map `f : ℝ → ℝ`, written through the chart, is smooth. -/
theorem contMDiff_zeroJetLine_taylor (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (fun y : Fin 1 → ℝ => zeroJetLineChart.symm (planeEquiv.symm (y 0, f (y 0)))) := by
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (zeroJetLineHomeomorph.symm) := by
    have := contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (M := ZeroJetLine)
      (x := zeroJetLineHomeomorph.symm 0)
    simp only [chartAt, ChartedSpace.chartAt] at this
    simpa [contMDiffOn_univ] using this
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hg : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (fun y : Fin 1 → ℝ => planeEquiv.symm (y 0, f (y 0))) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(planeEquiv.symm.continuous.comp ((continuous_apply 0).prodMk
      (hf.continuous.comp (continuous_apply 0)))).continuousAt, ?_⟩
    have hc : ContDiff ℝ ∞ (fun z : Fin 1 → ℝ => planeEquiv.symm (z 0, f (z 0))) :=
      planeEquiv.symm.contDiff.comp ((contDiff_apply ℝ ℝ 0).prodMk
        (hf.comp (contDiff_apply ℝ ℝ 0)))
    refine (hc.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · exact Filter.Eventually.of_forall fun z => by
        simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
          ChartedSpace.chartAt]
    · simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
        ChartedSpace.chartAt]
  exact hs.comp hg

/-- The `0`-jets with source and target point in an open subset of the plane form an open subset
of `J^{(0)}(ℝ, ℝ)` for the topology transported from `ℝ²`. -/
theorem isOpen_zeroJetLine_ends_mem {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    IsOpen {p : ZeroJetLine | (p.1 0).ends ∈ V} := by
  have h : {p : ZeroJetLine | (p.1 0).ends ∈ V} =
      zeroJetLineHomeomorph ⁻¹' (planeEquiv ⁻¹' V) := by
    ext p
    simp [zeroJetLineHomeomorph, zeroJetLineChart, zeroJetLineEquiv_apply]
  rw [h]
  exact (hV.preimage planeEquiv.continuous).preimage zeroJetLineHomeomorph.continuous

end TaylorPositive

/-- For Hausdorff `M` the injective tuples form an open subset `M^(s)` of `M^s`: the set on which
`IsMultijetTransverse` reads the multijet is open, so its value off that set is not seen by the
derivatives taken on it.
Catalogue: qt-def-multijet-transversality. -/
theorem isOpen_setOf_injective [T2Space M] {s : ℕ} :
    IsOpen {y : Fin s → M | Function.Injective y} := by
  have e : {y : Fin s → M | Function.Injective y} =
      ⋂ i : Fin s, ⋂ j : Fin s, ⋂ (_ : i ≠ j), {y | y i ≠ y j} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- `isOpen_setOf_injective` with the number of points explicit: `M^(s)` is open in `M^s`.
Catalogue: qt-def-multijet-transversality. -/
theorem isOpen_setOf_injective_fin [T2Space M] (s : ℕ) :
    IsOpen {y : Fin s → M | Function.Injective y} :=
  isOpen_setOf_injective

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Transversality at one point reads only the germ of the map at that point: maps that agree
near `x` are transverse to `ι` at `x` together. -/
theorem isTransverseOn_singleton_congr {s n d : ℕ} {J Y : Type*} [TopologicalSpace J]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) J] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] {F G : (Fin s → M) → J} (ι : Y → J)
    (x : Fin s → M) (h : F =ᶠ[𝓝 x] G) :
    IsTransverseOn (ModelWithCorners.pi fun _ : Fin s => I) (𝓡 n) (𝓡 d) F ι {x} ↔
      IsTransverseOn (ModelWithCorners.pi fun _ : Fin s => I) (𝓡 n) (𝓡 d) G ι {x} := by
  have key : ∀ {F G : (Fin s → M) → J}, F =ᶠ[𝓝 x] G →
      IsTransverseOn (ModelWithCorners.pi fun _ : Fin s => I) (𝓡 n) (𝓡 d) F ι {x} →
      IsTransverseOn (ModelWithCorners.pi fun _ : Fin s => I) (𝓡 n) (𝓡 d) G ι {x} := by
    intro F G h hF y hy p hp
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hxy : F y = G y := h.eq_of_nhds
    obtain ⟨h1, h2, h3⟩ := hF y rfl p (hxy.trans hp)
    refine ⟨h1.congr_of_eventuallyEq h.symm, h2, ?_⟩
    have e := h.symm.mfderiv_eq (I := ModelWithCorners.pi fun _ : Fin s => I) (I' := 𝓡 n)
    rw [e]
    exact h3
  exact ⟨key h, key h.symm⟩

open scoped Classical in
/-- **The continuation is harmless.** `IsMultijetTransverse` reads the multijet on the open set
`M^(s) ⊆ M^s` of injective tuples and continues it off that set by its value at the tuple `x`
where transversality is tested. Every other continuation gives the same predicate: the maps
`G x : M^s → J^k(M, N)` may be any family that agrees with the multijet on `M^(s)`. The set
`M^(s)` is open (`isOpen_setOf_injective`), and transversality at `x` reads only the germ at `x`.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_iff_of_continuation [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [T2Space M] [T2Space N] [I.Boundaryless] [I'.Boundaryless] {s : ℕ} (k : Fin s → ℕ)
    (S : Set (MultijetSpace I I' M N k)) (f : C^∞⟮I, M; I', N⟯)
    (G : (Fin s ↪ M) → (Fin s → M) → MultijetSpace I I' M N k)
    (hG : ∀ x y : Fin s ↪ M, G x y = multijet I I' k f y) :
    IsMultijetTransverse I I' k S f ↔
      (∃ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
        IsTaylorMultijetStructure I I' M N k n) ∧
      ∀ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
        IsTaylorMultijetStructure I I' M N k n →
        (∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
          IsManifold (𝓡 d) ∞ S ∧ IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : S → _)) ∧
        ∀ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
          IsManifold (𝓡 d) ∞ S → IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : S → _) →
          ∀ x : Fin s ↪ M, IsTransverseOn (ModelWithCorners.pi fun _ : Fin s => I) (𝓡 n) (𝓡 d)
            (G x) (Subtype.val : S → MultijetSpace I I' M N k) {⇑x} := by
  have hev : ∀ x : Fin s ↪ M, (fun y : Fin s → M => if h : Function.Injective y then
      multijet I I' k f ⟨y, h⟩ else multijet I I' k f x) =ᶠ[𝓝 ⇑x] G x := fun x =>
    Filter.eventuallyEq_of_mem (isOpen_setOf_injective.mem_nhds x.injective) fun y hy => by
      have hy' : Function.Injective y := hy
      simp only [dif_pos hy']
      exact (hG x ⟨y, hy'⟩).symm
  unfold IsMultijetTransverse
  refine and_congr_right fun _ => forall₄_congr fun n t c hT => and_congr_right fun _ =>
    forall₄_congr fun d cs _ _ => forall_congr' fun x => ?_
  exact isTransverseOn_singleton_congr I _ _ (hev x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Two canonical structures on the same multijet space `J^k(M, N)`, of any dimensions `n₁`, `n₂`,
have the same smooth structure one way: the identity is smooth from the first to the second. The
topologies agree (`topology_eq_of_isTaylorMultijetStructure`), the Taylor coordinates of the two
agree on their common chart set, and a map whose composite with an immersion is smooth is smooth.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem contMDiff_id_of_isTaylorMultijetStructure {s : ℕ} (k : Fin s → ℕ) (n₁ n₂ : ℕ)
    (t₁ t₂ : TopologicalSpace (MultijetSpace I I' M N k))
    (c₁ : @ChartedSpace (EuclideanSpace ℝ (Fin n₁)) _ (MultijetSpace I I' M N k) t₁)
    (c₂ : @ChartedSpace (EuclideanSpace ℝ (Fin n₂)) _ (MultijetSpace I I' M N k) t₂)
    (h₁ : letI := t₁; letI := c₁; IsTaylorMultijetStructure I I' M N k n₁)
    (h₂ : letI := t₂; letI := c₂; IsTaylorMultijetStructure I I' M N k n₂) :
    @ContMDiff ℝ _ (EuclideanSpace ℝ (Fin n₁)) _ _ (EuclideanSpace ℝ (Fin n₁)) _ (𝓡 n₁)
      (MultijetSpace I I' M N k) t₁ c₁ (EuclideanSpace ℝ (Fin n₂)) _ _
      (EuclideanSpace ℝ (Fin n₂)) _ (𝓡 n₂) (MultijetSpace I I' M N k) t₂ c₂ ∞ id := by
  have ht := topology_eq_of_isTaylorMultijetStructure I I' k n₁ n₂ t₁ t₂ c₁ c₂ h₁ h₂
  subst ht
  obtain ⟨hm₁, h₁⟩ := h₁
  obtain ⟨hm₂, h₂⟩ := h₂
  choose f hf using fun (x : MultijetSpace I I' M N k) (i : Fin s) =>
    exists_jet_eq_of_ends I I' (x.1 i)
  intro p
  obtain ⟨U₁, hU₁, τ₁, hτ₁, e₁⟩ := h₁ (fun i => chartAt H (p.1 i).ends.1)
    (fun i => chartAt H' (p.1 i).ends.2) (fun i => chart_mem_atlas H _)
    (fun i => chart_mem_atlas H' _)
  obtain ⟨U₂, hU₂, τ₂, hτ₂, e₂⟩ := h₂ (fun i => chartAt H (p.1 i).ends.1)
    (fun i => chartAt H' (p.1 i).ends.2) (fun i => chart_mem_atlas H _)
    (fun i => chart_mem_atlas H' _)
  have hU : U₁ = U₂ := SetLike.coe_injective (hU₁.trans hU₂.symm)
  subst hU
  have hp : p ∈ U₁ := by
    rw [← SetLike.mem_coe, hU₁]
    exact fun i => ⟨mem_chart_source H _, mem_chart_source H' _⟩
  have hττ : τ₂ = τ₁ := funext fun q =>
    (hτ₂ q (f q.1) (hf q.1)).trans (hτ₁ q (f q.1) (hf q.1)).symm
  have key : ContMDiffAt (𝓡 n₁) (𝓡 n₂) ∞ (fun q : U₁ => q) ⟨p, hp⟩ := by
    obtain ⟨F, _, _, hF⟩ := e₂.isImmersion
    rw [ContMDiffAt.iff_comp_isImmersionAtOfComplement (hF ⟨p, hp⟩)]
    refine ⟨continuousAt_id, ?_⟩
    rw [hττ]
    exact e₁.contMDiff.contMDiffAt
  have hval : ContMDiffAt (𝓡 n₂) (𝓡 n₂) ∞ (Subtype.val : U₁ → MultijetSpace I I' M N k)
      ⟨p, hp⟩ := contMDiff_subtype_val.contMDiffAt
  have hcomp : ContMDiffAt (𝓡 n₁) (𝓡 n₂) ∞
      (fun q : U₁ => (id (q : MultijetSpace I I' M N k))) ⟨p, hp⟩ :=
    ContMDiffAt.comp (⟨p, hp⟩ : U₁) hval key
  exact contMDiffAt_subtype_iff.1 hcomp

/-- The constant map `0 : ℝ → ℝ` is multijet-transverse to the whole of `J^{(0)}(ℝ, ℝ)`, which
its multijet meets at every point, for every canonical structure: each is smooth against the one
transported from `ℝ²` (`contMDiff_id_of_isTaylorMultijetStructure`), in which the multijet is
smooth, and every submanifold structure on the whole space has an onto differential. The stratum is
open (codimension `0`); canonical structures exist here (`isTaylorMultijetStructure_zeroJetLine`),
so the statement is not vacuous.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_univ_zeroJetLine_const_zero :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) (univ : Set ZeroJetLine)
      (ContMDiffMap.const 0) := by
  refine ⟨⟨2, exists_isTaylorMultijetStructure_zeroJetLine⟩, ?_⟩
  intro n t c hT
  have := hT.1
  have hM := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) 2 n
    topTaylorZeroJetLine t chartedTaylorZeroJetLine c isTaylorMultijetStructure_zeroJetLine hT
  have hF := contMDiff_comp_of_pi_fin_one topTaylorZeroJetLine chartedTaylorZeroJetLine t c _ id
    hM contMDiff_zeroJetLine_const_zero_taylor
  refine ⟨⟨n, (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (⊤ : TopologicalSpace.Opens ZeroJetLine)),
    (inferInstance : IsManifold (𝓡 n) ∞ (⊤ : TopologicalSpace.Opens ZeroJetLine)),
    IsSmoothEmbedding.of_opens (⊤ : TopologicalSpace.Opens ZeroJetLine)⟩,
    fun d cs hman hι x => ?_⟩
  intro y _ p _
  have hFy : (fun y : Fin 1 → ℝ => if h : Function.Injective y then
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) (ContMDiffMap.const 0) ⟨y, h⟩
      else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) (ContMDiffMap.const 0) x) =
      id ∘ fun y : Fin 1 → ℝ => zeroJetLineChart.symm (planeEquiv.symm (y 0, 0)) := by
    funext z
    rw [dif_pos (Function.injective_of_subsingleton z)]
    exact (zeroJetLineChart.symm_apply_apply _).symm
  let g : ZeroJetLine → ↥(univ : Set ZeroJetLine) := fun q => ⟨q, mem_univ q⟩
  have hgc : Continuous g := hι.isEmbedding.continuous_iff.2 continuous_id
  obtain ⟨F, _, _, hImm⟩ := hι.isImmersion
  have hg : ContMDiffAt (𝓡 n) (𝓡 d) ∞ g p.1 :=
    (ContMDiffAt.iff_comp_isImmersionAtOfComplement (hImm (g p.1))).2
      ⟨hgc.continuousAt, contMDiffAt_id⟩
  have hv : MDifferentiableAt (𝓡 d) (𝓡 n) (Subtype.val : ↥(univ : Set ZeroJetLine) → _) p :=
    (hι.contMDiff p).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 d) (I'' := 𝓡 n) p.1 hv
    (hg.mdifferentiableAt (by simp))
  have hid : mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : ↥(univ : Set ZeroJetLine) → _) ∘ g) p.1 =
      ContinuousLinearMap.id ℝ _ := mfderiv_id
  refine ⟨hFy ▸ (hF y).mdifferentiableAt (by simp), hv, eq_top_iff.2 fun v _ => ?_⟩
  refine Submodule.mem_sup_right ⟨mfderiv (𝓡 n) (𝓡 d) g p.1 v, ?_⟩
  exact congrArg (fun L => L v) (hchain.symm.trans hid)

/-- Open strata impose no condition: every smooth map `f : ℝ → ℝ` is multijet-transverse to the
stratum of the `0`-jets whose source and target point lie in an open subset `V` of the plane,
for every canonical structure. The stratum is open in `J^{(0)}(ℝ, ℝ)` (codimension `0`), so its
tangent space is everything wherever the multijet of `f` meets it.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_zeroJetLine_of_isOpen (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends ∈ V} f := by
  refine ⟨⟨2, exists_isTaylorMultijetStructure_zeroJetLine⟩, ?_⟩
  intro n t c hT
  have := hT.1
  have hM := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) 2 n
    topTaylorZeroJetLine t chartedTaylorZeroJetLine c isTaylorMultijetStructure_zeroJetLine hT
  have hF := contMDiff_comp_of_pi_fin_one topTaylorZeroJetLine chartedTaylorZeroJetLine t c _ id
    hM (contMDiff_zeroJetLine_taylor f)
  have ht := topology_eq_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) 2 n
    topTaylorZeroJetLine t chartedTaylorZeroJetLine c isTaylorMultijetStructure_zeroJetLine hT
  have hopen : IsOpen {p : ZeroJetLine | (p.1 0).ends ∈ V} := by
    rw [← ht]
    exact isOpen_zeroJetLine_ends_mem hV
  let U : TopologicalSpace.Opens ZeroJetLine := ⟨{p : ZeroJetLine | (p.1 0).ends ∈ V}, hopen⟩
  refine ⟨⟨n, (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin n)) U),
    (inferInstance : IsManifold (𝓡 n) ∞ U), IsSmoothEmbedding.of_opens U⟩,
    fun d cs hman hι x => ?_⟩
  intro y _ p _
  have hFy : (fun y : Fin 1 → ℝ => if h : Function.Injective y then
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f ⟨y, h⟩
      else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x) =
      id ∘ fun y : Fin 1 → ℝ => zeroJetLineChart.symm (planeEquiv.symm (y 0, f (y 0))) := by
    funext z
    rw [dif_pos (Function.injective_of_subsingleton z)]
    exact (zeroJetLineChart.symm_apply_apply _).symm
  classical
  let g : ZeroJetLine → ↥{p : ZeroJetLine | (p.1 0).ends ∈ V} := fun q =>
    if hq : q ∈ {p : ZeroJetLine | (p.1 0).ends ∈ V} then ⟨q, hq⟩ else p
  have hgS : ∀ q ∈ {p : ZeroJetLine | (p.1 0).ends ∈ V}, (g q : ZeroJetLine) = q :=
    fun q hq => by simp only [g, dif_pos hq]
  have hev : (Subtype.val ∘ g) =ᶠ[𝓝 p.1] id :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds p.2) hgS
  have hgp : g p.1 = p := Subtype.ext (hgS p.1 p.2)
  have hgc : ContinuousAt g p.1 :=
    hι.isEmbedding.isInducing.continuousAt_iff.2 (continuousAt_id.congr hev.symm)
  obtain ⟨F, _, _, hImm⟩ := hι.isImmersion
  have hg : ContMDiffAt (𝓡 n) (𝓡 d) ∞ g p.1 :=
    (ContMDiffAt.iff_comp_isImmersionAtOfComplement (hImm (g p.1))).2
      ⟨hgc, contMDiffAt_id.congr_of_eventuallyEq hev⟩
  have hv : MDifferentiableAt (𝓡 d) (𝓡 n)
      (Subtype.val : ↥{p : ZeroJetLine | (p.1 0).ends ∈ V} → _) p :=
    (hι.contMDiff p).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 d) (I'' := 𝓡 n) p.1 (hgp.symm ▸ hv)
    (hg.mdifferentiableAt (by simp))
  have hid : mfderiv (𝓡 n) (𝓡 n)
      ((Subtype.val : ↥{p : ZeroJetLine | (p.1 0).ends ∈ V} → _) ∘ g) p.1 =
      ContinuousLinearMap.id ℝ _ := hev.mfderiv_eq.trans mfderiv_id
  refine ⟨hFy ▸ (hF y).mdifferentiableAt (by simp), hv, eq_top_iff.2 fun v _ => ?_⟩
  refine Submodule.mem_sup_right ⟨mfderiv (𝓡 n) (𝓡 d) g p.1 v, ?_⟩
  have h1 := congrArg (fun L => L v) (hchain.symm.trans hid)
  rw [hgp] at h1
  exact h1

/-- The identity of `ℝ` is multijet-transverse to the open stratum of the `0`-jets with positive
target value, a proper subset of `J^{(0)}(ℝ, ℝ)` that its multijet enters and leaves. -/
theorem isMultijetTransverse_zeroJetLine_id_pos :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends ∈ {z : ℝ × ℝ | 0 < z.2}} ContMDiffMap.id :=
  isMultijetTransverse_zeroJetLine_of_isOpen _ (isOpen_lt continuous_const continuous_snd)

/-- The affine function `t ↦ y + c (t - x)` of one variable. -/
def affineLine (x y c : ℝ) : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun t : ℝ => y + c * (t - x),
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contMDiff⟩

/-- The derivative of `t ↦ y + c (t - x)` is `c`. -/
theorem fderiv_affineLine (x y c t : ℝ) :
    fderiv ℝ (affineLine x y c) t = c • ContinuousLinearMap.id ℝ ℝ := by
  have : HasDerivAt (fun t : ℝ => y + c * (t - x)) c t := by
    simpa using ((hasDerivAt_id t).sub_const x).const_mul c |>.const_add y
  have h := this.hasFDerivAt.fderiv
  rw [show (affineLine x y c : ℝ → ℝ) = fun t : ℝ => y + c * (t - x) from rfl, h]
  ext
  simp

/-- The multijet space `J^{(1)}(ℝ, ℝ)` of single `1`-jets of maps `ℝ → ℝ`. -/
abbrev OneJetLine : Type :=
  MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1)

/-- `J^{(1)}(ℝ, ℝ) ≃ ℝ × ℝ × ℝ` through the source point, the target point and the derivative. -/
def oneJetLineEquiv : OneJetLine ≃ ℝ × ℝ × ℝ where
  toFun p := ((p.1 0).ends.1, (p.1 0).ends.2, JetSpace.differential le_rfl (p.1 0) 1)
  invFun y := multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) (affineLine y.1 y.2.1 y.2.2)
    ⟨fun _ => y.1, fun a b _ => Subsingleton.elim a b⟩
  left_inv p := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨f, hf⟩ := exists_jet_eq_of_ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (p.1 0)
    have h2 : (p.1 0).ends.2 = f (p.1 0).ends.1 :=
      (congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) hf)).symm
    have h3 : JetSpace.differential le_rfl (p.1 0) = fderiv ℝ f (p.1 0).ends.1 :=
      (congrArg (JetSpace.differential le_rfl) hf).symm.trans (differential_jet_one_real f _)
    have key : jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (affineLine (p.1 0).ends.1 (p.1 0).ends.2
        (JetSpace.differential le_rfl (p.1 0) 1)) (p.1 0).ends.1 =
        jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f (p.1 0).ends.1 := by
      refine jet_one_real_eq _ _ _ ?_ ?_
      · change (p.1 0).ends.2 + _ * ((p.1 0).ends.1 - (p.1 0).ends.1) = _
        rw [sub_self, mul_zero, add_zero, h2]
      · rw [fderiv_affineLine, h3]
        ext
        simp
    exact key.trans hf
  right_inv y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change y.2.1 + y.2.2 * (y.1 - y.1) = y.2.1
      rw [sub_self, mul_zero, add_zero]
    · change JetSpace.differential le_rfl
        (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (affineLine y.1 y.2.1 y.2.2) y.1) 1 = y.2.2
      rw [differential_jet_one_real, fderiv_affineLine]
      simp

/-- The identification `J^{(1)}(ℝ, ℝ) ≃ ℝ × ℝ × ℝ` reads the source point, the target point and
the derivative. -/
theorem oneJetLineEquiv_apply (p : OneJetLine) : oneJetLineEquiv p =
    ((p.1 0).ends.1, (p.1 0).ends.2, JetSpace.differential le_rfl (p.1 0) 1) := rfl

/-- `ℝ³ ≃ ℝ × ℝ × ℝ`. -/
def spaceEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).trans <|
    (Fin.consEquivL ℝ fun _ : Fin 3 => ℝ).symm.trans <|
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The space of Taylor coordinates of `J^{(1)}(ℝ, ℝ)` is `ℝ³`: the source point, the value and
the derivative. -/
def taylorOneEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ((i : Fin 1) → ℝ ×
    ((m : Fin ((fun _ : Fin 1 => 1) i + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ)) :=
  spaceEquiv.trans <| ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (((continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.toContinuousLinearEquiv.prodCongr
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).trans
          (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm.toContinuousLinearEquiv)).trans
      (ContinuousLinearEquiv.piFinTwo ℝ
        fun m : Fin 2 => ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ).symm)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ _).symm

/-- The chart `J^{(1)}(ℝ, ℝ) ≃ ℝ³`. -/
def oneJetLineChart : OneJetLine ≃ EuclideanSpace ℝ (Fin 3) :=
  oneJetLineEquiv.trans spaceEquiv.symm.toEquiv

section TaylorOne

/-- The topology of `J^{(1)}(ℝ, ℝ)` transported from `ℝ³` along the source point, the target
point and the derivative. -/
local instance topTaylorOneJetLine : TopologicalSpace OneJetLine :=
  TopologicalSpace.induced oneJetLineChart inferInstance

/-- The chart `J^{(1)}(ℝ, ℝ) ≃ ℝ³` as a homeomorphism. -/
def oneJetLineHomeomorph : OneJetLine ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  oneJetLineChart.toHomeomorphOfIsInducing ⟨rfl⟩

/-- The single chart of `J^{(1)}(ℝ, ℝ)`. -/
local instance chartedTaylorOneJetLine : ChartedSpace (EuclideanSpace ℝ (Fin 3)) OneJetLine :=
  oneJetLineHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- `J^{(1)}(ℝ, ℝ)` with its single chart is a smooth manifold. -/
local instance isManifoldTaylorOneJetLine : IsManifold (𝓡 3) ∞ OneJetLine :=
  haveI := oneJetLineHomeomorph.toOpenPartialHomeomorph.singleton_hasGroupoid _
    (contDiffGroupoid ∞ (𝓡 3))
  IsManifold.mk' _ _ _

/-- The structure on `J^{(1)}(ℝ, ℝ) ≅ ℝ³` transported from `ℝ³` along the source point, the
target point and the derivative is canonical, in dimension `3`: the Taylor coordinates of the
`1`-jet of `f` at `x` are `x`, `f x` and `f' x`, a linear identification with `ℝ³`.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isTaylorMultijetStructure_oneJetLine :
    IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1) 3 := by
  refine isTaylorMultijetStructure_of_chartAt_self 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) inferInstance (fun _ => 0)
    (fun _ => 0) ⟨⊤, ?_, fun p => taylorOneEquiv (oneJetLineHomeomorph p.1), ?_, ?_⟩
  · ext p
    simp [chartAt_self_eq]
  · intro p f hf
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 : (p.1.1 0).ends.2 = f 0 (p.1.1 0).ends.1 :=
      (congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (hf 0))).symm
    have h3 : JetSpace.differential le_rfl (p.1.1 0) = fderiv ℝ (f 0) (p.1.1 0).ends.1 :=
      (congrArg (JetSpace.differential le_rfl) (hf 0)).symm.trans
        (differential_jet_one_real (f 0) _)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm]
    refine Prod.ext ?_ (funext fun m => ?_)
    · simp [taylorOneEquiv, oneJetLineHomeomorph, oneJetLineChart, oneJetLineEquiv_apply,
        spaceEquiv]
    · fin_cases m
      · ext
        simp [taylorOneEquiv, oneJetLineHomeomorph, oneJetLineChart, oneJetLineEquiv_apply,
          spaceEquiv, iteratedFDerivWithin_zero_apply, h2]
        rfl
      · ext
        simp [taylorOneEquiv, oneJetLineHomeomorph, oneJetLineChart, oneJetLineEquiv_apply,
          spaceEquiv, iteratedFDerivWithin_univ, h3]
        rfl
  · refine ⟨⟨PUnit, inferInstance, inferInstance, fun p => ?_⟩,
      taylorOneEquiv.toHomeomorph.isEmbedding.comp
        (oneJetLineHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)⟩
    apply IsImmersionAtOfComplement.mk_of_continuousAt
      (taylorOneEquiv.continuous.comp
        (oneJetLineHomeomorph.continuous.comp continuous_subtype_val)).continuousAt
      ((ContinuousLinearEquiv.prodUnique ℝ _ PUnit).trans taylorOneEquiv)
      (chartAt (EuclideanSpace ℝ (Fin 3)) p) (chartAt _ _) (mem_chart_source _ p)
      (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas _)
    intro x hx
    have hx' : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).target := by simpa using hx
    have h := (chartAt (EuclideanSpace ℝ (Fin 3)) p).right_inv hx'
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_apply,
      OpenPartialHomeomorph.extend, ModelWithCorners.toPartialEquiv_coe,
      PartialEquiv.trans_apply, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
      id_eq, PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply]
    exact congrArg taylorOneEquiv h

/-- `J^{(1)}(ℝ, ℝ)` has a canonical structure, of dimension `3`: the one transported from `ℝ³`
along the source point, the target point and the derivative.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem exists_isTaylorMultijetStructure_oneJetLine :
    ∃ (_ : TopologicalSpace (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 1))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
        (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 1)),
      IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1) 3 :=
  ⟨topTaylorOneJetLine, chartedTaylorOneJetLine, isTaylorMultijetStructure_oneJetLine⟩

end TaylorOne

/-- In every canonical structure on `J^{(1)}(ℝ, ℝ)`, of any dimension, the source point, the
target point and the derivative of a jet are together a homeomorphism onto `ℝ × ℝ × ℝ`: the
derivative is a coordinate of the topology, as are the two points.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isHomeomorph_ends_differential_of_isTaylorMultijetStructure (n : ℕ)
    [t : TopologicalSpace (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 1)]
    [c : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 1)]
    (h : IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1) n) :
    IsHomeomorph fun p : MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1) =>
      ((p.1 0).ends.1, (p.1 0).ends.2, JetSpace.differential le_rfl (p.1 0) (1 : ℝ)) := by
  obtain rfl : t = topTaylorOneJetLine :=
    topology_eq_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) n 3 t
      topTaylorOneJetLine c chartedTaylorOneJetLine h isTaylorMultijetStructure_oneJetLine
  let _ : TopologicalSpace OneJetLine := topTaylorOneJetLine
  have e : (fun p : OneJetLine =>
      ((p.1 0).ends.1, (p.1 0).ends.2, JetSpace.differential le_rfl (p.1 0) (1 : ℝ))) =
      oneJetLineHomeomorph.trans spaceEquiv.toHomeomorph := by
    funext p
    exact (spaceEquiv.apply_symm_apply _).symm
  rw [e]
  exact (oneJetLineHomeomorph.trans spaceEquiv.toHomeomorph).isHomeomorph

/-- In every canonical structure on `J^{(1)}(ℝ, ℝ)` the `1`-jet `x ↦ j¹f(x)` of a smooth function
is continuous: its value and derivative vary continuously with the point.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem continuous_multijet_of_isTaylorMultijetStructure (n : ℕ)
    [TopologicalSpace (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 1)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n))
      (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 1 => 1)]
    (h : IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1) n)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    Continuous fun x : ℝ => multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f
      ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩ := by
  have hh := isHomeomorph_ends_differential_of_isTaylorMultijetStructure n h
  rw [hh.isInducing.continuous_iff]
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  have e : ((fun p : MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 1 => 1) =>
      ((p.1 0).ends.1, (p.1 0).ends.2, JetSpace.differential le_rfl (p.1 0) (1 : ℝ))) ∘
      fun x : ℝ => multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f
        ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩) =
      fun x : ℝ => (x, f x, fderiv ℝ f x 1) := by
    funext x
    exact Prod.ext rfl (Prod.ext rfl (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (differential_jet_one_real f x)))
  rw [e]
  exact continuous_id.prodMk (hf.continuous.prodMk
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))

section TaylorCrossing

attribute [local instance] topTaylorZeroJetLine chartedTaylorZeroJetLine
  isManifoldTaylorZeroJetLine

/-- The chart `J^{(0)}(ℝ, ℝ) → ℝ²` is smooth for the structure transported from `ℝ²`. -/
theorem contMDiff_zeroJetLineHomeomorph : ContMDiff (𝓡 2) (𝓡 2) ∞ zeroJetLineHomeomorph := by
  have := contMDiffOn_chart (I := 𝓡 2) (n := ∞) (M := ZeroJetLine)
    (x := zeroJetLineHomeomorph.symm 0)
  simp only [chartAt, ChartedSpace.chartAt] at this
  simpa [contMDiffOn_univ] using this

/-- The inverse chart `ℝ² → J^{(0)}(ℝ, ℝ)` is smooth for the structure transported from `ℝ²`. -/
theorem contMDiff_zeroJetLineHomeomorph_symm :
    ContMDiff (𝓡 2) (𝓡 2) ∞ zeroJetLineHomeomorph.symm := by
  have := contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (M := ZeroJetLine)
    (x := zeroJetLineHomeomorph.symm 0)
  simp only [chartAt, ChartedSpace.chartAt] at this
  simpa [contMDiffOn_univ] using this

/-- The `0`-jet with source point `a` and target point `b`. -/
def zeroJetLineMk (a b : ℝ) : ZeroJetLine := zeroJetLineChart.symm (planeEquiv.symm (a, b))

theorem ends_zeroJetLineMk (a b : ℝ) : ((zeroJetLineMk a b).1 0).ends = (a, b) := by
  have h := zeroJetLineChart.apply_symm_apply (planeEquiv.symm (a, b))
  have h2 : zeroJetLineChart (zeroJetLineMk a b) =
      planeEquiv.symm (((zeroJetLineMk a b).1 0).ends) := rfl
  exact planeEquiv.symm.injective (h2.symm.trans h)

/-- The target point is a smooth function on `J^{(0)}(ℝ, ℝ)` with the structure transported
from `ℝ²`. -/
theorem contMDiff_zeroJetLine_target :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : ZeroJetLine => (p.1 0).ends.2) := by
  have h : (fun p : ZeroJetLine => (p.1 0).ends.2) =
      (fun v : EuclideanSpace ℝ (Fin 2) => (planeEquiv v).2) ∘ zeroJetLineHomeomorph := by
    funext p
    simp [zeroJetLineHomeomorph, zeroJetLineChart, zeroJetLineEquiv_apply]
  rw [h]
  exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)).contMDiff).comp
      contMDiff_zeroJetLineHomeomorph

/-- The source point is a smooth function on `J^{(0)}(ℝ, ℝ)` with the structure transported
from `ℝ²`. -/
theorem contMDiff_zeroJetLine_source :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : ZeroJetLine => (p.1 0).ends.1) := by
  have h : (fun p : ZeroJetLine => (p.1 0).ends.1) =
      (fun v : EuclideanSpace ℝ (Fin 2) => (planeEquiv v).1) ∘ zeroJetLineHomeomorph := by
    funext p
    simp [zeroJetLineHomeomorph, zeroJetLineChart, zeroJetLineEquiv_apply]
  rw [h]
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)).contMDiff).comp
      contMDiff_zeroJetLineHomeomorph

/-- The source point is a continuous function on `J^{(0)}(ℝ, ℝ)` with the topology transported
from `ℝ²`. -/
theorem continuous_zeroJetLine_source :
    Continuous (fun p : ZeroJetLine => (p.1 0).ends.1) :=
  contMDiff_zeroJetLine_source.continuous

/-- An affine line `r ↦ (a + r u, b + r v)` of `0`-jets is a smooth curve in `J^{(0)}(ℝ, ℝ)` with
the structure transported from `ℝ²`. -/
theorem contMDiff_zeroJetLineMk_line (a b u v : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun r : ℝ => zeroJetLineMk (a + r * u) (b + r * v)) := by
  have h : (fun r : ℝ => zeroJetLineMk (a + r * u) (b + r * v)) =
      zeroJetLineHomeomorph.symm ∘ fun r : ℝ => planeEquiv.symm (a + r * u, b + r * v) := rfl
  rw [h]
  refine contMDiff_zeroJetLineHomeomorph_symm.comp (ContDiff.contMDiff ?_)
  exact planeEquiv.symm.contDiff.comp (by fun_prop)

/-- **Regular value, the other way.** A smooth map `f : ℝ → ℝ` with a critical zero `a`
(`f a = 0` and `f' a = 0`) is not multijet-transverse to the stratum of the `0`-jets with target
point `0`, a line in the plane `J^{(0)}(ℝ, ℝ)`: at `a` the multijet `x ↦ (x, f x)` meets the line
`{(x, 0)}` with velocity `(1, 0)` inside its tangent line, so the two tangent spaces do not span.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_target_zero_of_deriv_eq_zero
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a : ℝ) (ha : f a = 0) (ha' : deriv f a = 0) :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0} f := by
  intro h
  obtain ⟨⟨d, cs, hman, hemb⟩, h2⟩ := h.2 2 topTaylorZeroJetLine chartedTaylorZeroJetLine
    isTaylorMultijetStructure_zeroJetLine
  let x₀ : Fin 1 ↪ ℝ := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩
  let q₀ : ZeroJetLine := multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x₀
  have hq₀ : q₀ ∈ {p : ZeroJetLine | (p.1 0).ends.2 = 0} := ha
  obtain ⟨hF, hι, hspan⟩ := h2 d cs hman hemb x₀ x₀ rfl ⟨q₀, hq₀⟩
    (by simp only [dif_pos x₀.injective]; rfl)
  have hb := contMDiff_zeroJetLine_target
  have hbd : ∀ q : ZeroJetLine, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : ZeroJetLine => (p.1 0).ends.2) q := fun q => (hb q).mdifferentiableAt (by simp)
  have hsd : ∀ q : ZeroJetLine, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : ZeroJetLine => (p.1 0).ends.1) q :=
    fun q => (contMDiff_zeroJetLine_source q).mdifferentiableAt (by simp)
  -- the target point is constant along the stratum
  have h1 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
    (⟨q₀, hq₀⟩ : {p : ZeroJetLine | (p.1 0).ends.2 = 0}) (hbd q₀) hι
  have h1' : (fun p : ZeroJetLine => (p.1 0).ends.2) ∘
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine) = fun _ => 0 :=
    funext fun s => s.2
  rw [h1', mfderiv_const] at h1
  -- the target point along the multijet is `f` of the source point, critical at `a`
  have h3 := mfderiv_comp (I := ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
    (I'' := 𝓘(ℝ, ℝ)) (⇑x₀) (hbd _) hF
  have hev := (hsd _).comp (⇑x₀) hF
  have hev' : (fun p : ZeroJetLine => (p.1 0).ends.1) ∘
      (fun y : Fin 1 → ℝ => if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x₀) =
      fun y : Fin 1 → ℝ => y 0 := by
    funext y
    simp only [Function.comp_apply, dif_pos (Function.injective_of_subsingleton y)]
    rfl
  rw [hev'] at hev
  have h3' : (fun p : ZeroJetLine => (p.1 0).ends.2) ∘
      (fun y : Fin 1 → ℝ => if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x₀) =
      ⇑f ∘ fun y : Fin 1 → ℝ => y 0 := by
    funext y
    simp only [Function.comp_apply, dif_pos (Function.injective_of_subsingleton y)]
    rfl
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⇑f) ((fun y : Fin 1 → ℝ => y 0) (⇑x₀)) :=
    (f.contMDiff a).mdifferentiableAt (by simp)
  have h5 := mfderiv_comp (I := ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (I'' := 𝓘(ℝ, ℝ)) (⇑x₀) hfd hev
  have hf0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⇑f) ((fun y : Fin 1 → ℝ => y 0) (⇑x₀)) = 0 := by
    have hz : fderiv ℝ (⇑f) a = 0 := by
      ext
      rw [fderiv_eq_smul_deriv, ha']
      simp
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⇑f) a = 0
    rw [mfderiv_eq_fderiv]
    exact hz
  rw [hf0, ContinuousLinearMap.zero_comp] at h5
  rw [h3', h5] at h3
  -- the target point is not constant along the vertical line through the jet
  have hκ := contMDiff_zeroJetLineMk_line a 0 0 1
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ)
    (hbd _) ((hκ 0).mdifferentiableAt (by simp))
  have h4' : (fun p : ZeroJetLine => (p.1 0).ends.2) ∘
      (fun r : ℝ => zeroJetLineMk (a + r * 0) (0 + r * 1)) = id := by
    funext r
    simp [ends_zeroJetLineMk]
  rw [h4', mfderiv_id] at h4
  have hκ0 : zeroJetLineMk (a + (0 : ℝ) * 0) (0 + (0 : ℝ) * 1) = q₀ := by
    simp only [zero_mul, add_zero]
    refine zeroJetLineChart.symm_apply_eq.2 ?_
    change planeEquiv.symm (a, 0) = planeEquiv.symm (a, f a)
    rw [ha]
  rw [hκ0] at h4
  -- conclude
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : ZeroJetLine => (p.1 0).ends.2) q₀
  let v : EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun r : ℝ => zeroJetLineMk (a + r * 0) (0 + r * 1)) 0 (1 : ℝ)
  have e1 : ∀ w, L (mfderiv (𝓡 d) (𝓡 2)
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine) ⟨q₀, hq₀⟩ w) = 0 :=
    fun w => (congrArg (fun M => M w) h1).symm
  have hFx : (if h : Function.Injective (⇑x₀) then
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f ⟨⇑x₀, h⟩
      else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x₀) = q₀ :=
    dif_pos x₀.injective
  rw [hFx] at h3
  have e3 : ∀ w, L (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2)
      (fun y : Fin 1 → ℝ => (if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x₀ : ZeroJetLine))
      (⇑x₀) w) = 0 := fun w => (congrArg (fun M => M w) h3).symm
  have e4 : L v = 1 := (congrArg (fun M => M (1 : ℝ)) h4).symm
  have hv : v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := Submodule.mem_top
  rw [← hspan] at hv
  obtain ⟨u₁, ⟨w₁, hw₁⟩, u₂, ⟨w₂, hw₂⟩, hsum⟩ := Submodule.mem_sup.1 hv
  have hu₁ : L u₁ = 0 := by rw [← hw₁]; exact e3 w₁
  have hu₂ : L u₂ = 0 := by rw [← hw₂]; exact e1 w₂
  have hsum' : L v = L u₁ + L u₂ := by rw [← hsum, L.map_add]
  rw [e4, hu₁, hu₂] at hsum'
  norm_num at hsum'

end TaylorCrossing

/-- Smooth maps compose; the structures are explicit. -/
theorem contMDiff_comp_of_structures {m₁ : ℕ}
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    (IX : ModelWithCorners ℝ EX HX) {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {HZ : Type*} [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ)
    {X Y Z : Type*} (tX : TopologicalSpace X) (cX : ChartedSpace HX X)
    (tY : TopologicalSpace Y) (cY : ChartedSpace (EuclideanSpace ℝ (Fin m₁)) Y)
    (tZ : TopologicalSpace Z) (cZ : ChartedSpace HZ Z) (f : X → Y) (g : Y → Z)
    (hg : ContMDiff (𝓡 m₁) IZ ∞ g) (hf : ContMDiff IX (𝓡 m₁) ∞ f) :
    ContMDiff IX IZ ∞ (g ∘ f) :=
  hg.comp hf

/-- Manifolds with mutually inverse smooth maps between them have the same dimension, one
inequality. -/
theorem le_of_contMDiff_leftInverse {Y Z : Type*} {m₁ m₂ : ℕ} (tY : TopologicalSpace Y)
    (cY : ChartedSpace (EuclideanSpace ℝ (Fin m₁)) Y) (tZ : TopologicalSpace Z)
    (cZ : ChartedSpace (EuclideanSpace ℝ (Fin m₂)) Z) (f : Y → Z) (g : Z → Y)
    (hf : ContMDiff (𝓡 m₁) (𝓡 m₂) ∞ f) (hg : ContMDiff (𝓡 m₂) (𝓡 m₁) ∞ g)
    (hgf : ∀ y, g (f y) = y) (y : Y) : m₁ ≤ m₂ := by
  have h1 := mfderiv_comp (I := 𝓡 m₁) (I' := 𝓡 m₂) (I'' := 𝓡 m₁) y
    ((hg (f y)).mdifferentiableAt (by simp)) ((hf y).mdifferentiableAt (by simp))
  have h2 : g ∘ f = id := funext hgf
  rw [h2, mfderiv_id] at h1
  let A : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂) :=
    mfderiv (𝓡 m₁) (𝓡 m₂) f y
  let B : EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin m₁) :=
    mfderiv (𝓡 m₂) (𝓡 m₁) g (f y)
  have hBA : ∀ v, B (A v) = v := fun v => (congrArg (fun M => M v) h1).symm
  have hinj : Function.Injective A := Function.LeftInverse.injective hBA
  have := LinearMap.finrank_le_finrank_of_injective
    (f := (A : EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₂))) hinj
  simpa using this

/-- The line `r ↦ (a + r)` is a smooth curve in `ℝ^(1)`, the space of `1`-tuples of points of
`ℝ`. -/
theorem contMDiff_pi_fin_one_const_add (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) ∞
      (fun r : ℝ => (fun _ : Fin 1 => a + r)) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_pi fun _ => continuous_const.add continuous_id).continuousAt, ?_⟩
  have hc : ContDiff ℝ ∞ (fun r : ℝ => (fun _ : Fin 1 => a + r)) :=
    contDiff_pi.2 fun _ => contDiff_const.add contDiff_id
  refine (hc.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · exact Filter.Eventually.of_forall fun z => by
      simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
        ChartedSpace.chartAt]
  · simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
      ChartedSpace.chartAt]

/-- A pair of linear forms on `ℝ²` that takes the values `(1, 0)` and `(1, m)`, `m ≠ 0`, is
injective. -/
theorem eq_zero_of_apply_eq_zero_of_slope (La Lb : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) {m : ℝ} (hm : m ≠ 0) (ha₁ : La w₁ = 1) (hb₁ : Lb w₁ = 0)
    (ha₂ : La w₂ = 1) (hb₂ : Lb w₂ = m) (u : EuclideanSpace ℝ (Fin 2)) (hau : La u = 0)
    (hbu : Lb u = 0) : u = 0 := by
  let Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ := (La : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).prod Lb
  have hsurj : Function.Surjective Φ := by
    rintro ⟨s, t⟩
    refine ⟨(s - t / m) • w₁ + (t / m) • w₂, ?_⟩
    simp [Φ, ha₁, hb₁, ha₂, hb₂, hm]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hsurj
  exact hinj (by simp [Φ, hau, hbu])

/-- The derivative at `0` of `r ↦ f (a + r)` as a map of manifolds. -/
theorem mfderiv_comp_const_add_apply_one (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => f (a + r)) 0 (1 : ℝ) = deriv f a := by
  have hf : DifferentiableAt ℝ f (a + 0) :=
    (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  have h := hf.hasDerivAt.comp_const_add a 0
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv, add_zero]
  exact one_smul ℝ _

/-- The derivative at `0` of the translation `r ↦ a + r` as a map of manifolds. -/
theorem mfderiv_const_add_apply_one (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + r) 0 (1 : ℝ) = (1 : ℝ) := by
  have h : HasDerivAt (fun r : ℝ => a + r) 1 0 := (hasDerivAt_id 0).const_add a
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  exact one_smul ℝ _

section TargetZero

attribute [local instance] topTaylorZeroJetLine

/-- `ℝ¹ ≃ ℝ`. -/
def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The stratum of the `0`-jets with target point `0` is a line: it is homeomorphic to `ℝ¹`
through the source point. -/
def targetZeroHomeomorph :
    {p : ZeroJetLine | (p.1 0).ends.2 = 0} ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toFun p := lineEquiv.symm (p.1.1 0).ends.1
  invFun s := ⟨zeroJetLineMk (lineEquiv s) 0, by
    change ((zeroJetLineMk (lineEquiv s) 0).1 0).ends.2 = 0
    rw [ends_zeroJetLineMk]⟩
  left_inv p := by
    apply Subtype.ext
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    refine zeroJetLineChart.symm_apply_eq.2 ?_
    change planeEquiv.symm ((p.1.1 0).ends.1, 0) = planeEquiv.symm ((p.1.1 0).ends)
    exact congrArg _ (Prod.ext rfl p.2.symm)
  right_inv s := by simp [ends_zeroJetLineMk]
  continuous_toFun := lineEquiv.symm.continuous.comp
    (continuous_zeroJetLine_source.comp continuous_subtype_val)
  continuous_invFun := by
    have h : Continuous fun s : EuclideanSpace ℝ (Fin 1) => zeroJetLineMk (lineEquiv s) 0 :=
      zeroJetLineHomeomorph.symm.continuous.comp
        (planeEquiv.symm.continuous.comp (lineEquiv.continuous.prodMk continuous_const))
    exact h.subtype_mk _

/-- The single chart of the stratum of the `0`-jets with target point `0`. -/
local instance chartedTargetZero :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) {p : ZeroJetLine | (p.1 0).ends.2 = 0} :=
  targetZeroHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- The stratum of the `0`-jets with target point `0`, with its single chart, is a smooth
manifold. -/
local instance isManifoldTargetZero :
    IsManifold (𝓡 1) ∞ {p : ZeroJetLine | (p.1 0).ends.2 = 0} :=
  haveI := targetZeroHomeomorph.toOpenPartialHomeomorph.singleton_hasGroupoid _
    (contDiffGroupoid ∞ (𝓡 1))
  IsManifold.mk' _ _ _

/-- The stratum of the `0`-jets with target point `0` is a submanifold of `J^{(0)}(ℝ, ℝ)` for
every smooth structure in which the chart transported from `ℝ²` is a diffeomorphism. -/
theorem isSmoothEmbedding_targetZero (c : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ZeroJetLine)
    (hm : IsManifold (𝓡 2) ∞ ZeroJetLine)
    (hχ : ContMDiff (𝓡 2) (𝓡 2) ∞ zeroJetLineHomeomorph)
    (hχs : ContMDiff (𝓡 2) (𝓡 2) ∞ zeroJetLineHomeomorph.symm) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine) := by
  refine ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun p => ?_⟩,
    IsEmbedding.subtypeVal⟩
  have hcod : zeroJetLineHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ ZeroJetLine :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hχ.contMDiffOn hχs.contMDiffOn
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    ((lineEquiv.prodCongr lineEquiv).trans planeEquiv.symm)
    (chartAt (EuclideanSpace ℝ (Fin 1)) p) zeroJetLineHomeomorph.toOpenPartialHomeomorph
    (mem_chart_source _ p) (by simp) (IsManifold.chart_mem_maximalAtlas p) hcod
  intro s hs
  simp [chartAt, ChartedSpace.chartAt, OpenPartialHomeomorph.extend]
  exact zeroJetLineChart.apply_symm_apply _

/-- The multijet `y ↦ j⁰f(y)` of a smooth map `f : ℝ → ℝ` with regular value `0` is transverse to
the line of the `0`-jets with target point `0`, for every smooth structure on `J^{(0)}(ℝ, ℝ)` in
which the source and target point are smooth functions and the lines and the multijet are
smooth, and every submanifold structure on the line: at a zero `a` of `f` the line contains the
curve `r ↦ (a + r, 0)`, the multijet is the curve `r ↦ (a + r, f (a + r))`, and their velocities
`(1, 0)` and `(1, f' a)` span the plane. -/
theorem isTransverseOn_targetZero (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : ∀ a, f a = 0 → deriv f a ≠ 0)
    (c : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ZeroJetLine)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : ZeroJetLine => (q.1 0).ends.1))
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : ZeroJetLine => (q.1 0).ends.2))
    (hline : ∀ a : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (fun r : ℝ => zeroJetLineMk (a + r * 1) (0 + r * 0)))
    (hF : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))))
    (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) {p : ZeroJetLine | (p.1 0).ends.2 = 0})
    (hι : IsSmoothEmbedding (𝓡 d) (𝓡 2) ∞
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine)) :
    IsTransverseOn (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) (𝓡 d)
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0)))
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine) univ := by
  intro y _ p hp
  have hp' : zeroJetLineMk (y 0) (f (y 0)) = p.1 := hp
  have hy0 : f (y 0) = 0 := by
    have h := p.2
    change (p.1.1 0).ends.2 = 0 at h
    rw [← hp', ends_zeroJetLineMk] at h
    exact h
  have hm := hf (y 0) hy0
  have hFd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2)
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) y := (hF y).mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt (𝓡 d) (𝓡 2)
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine) p :=
    (hι.contMDiff p).mdifferentiableAt (by simp)
  refine ⟨hFd, hιd, ?_⟩
  have hpt : zeroJetLineMk (y 0 + (0 : ℝ) * 1) (0 + (0 : ℝ) * 0) = p.1 := by
    rw [← hp', hy0]
    simp
  have hpt₂ : zeroJetLineMk (y 0 + 0) (f (y 0 + 0)) = p.1 := by rw [← hp', add_zero]
  let La : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : ZeroJetLine => (q.1 0).ends.1) p.1
  let Lb : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : ZeroJetLine => (q.1 0).ends.2) p.1
  have had : ∀ q : ZeroJetLine, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : ZeroJetLine => (q.1 0).ends.1) q := fun q => (ha q).mdifferentiableAt (by simp)
  have hbd : ∀ q : ZeroJetLine, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : ZeroJetLine => (q.1 0).ends.2) q := fun q => (hb q).mdifferentiableAt (by simp)
  -- the curve `r ↦ (a + r, 0)` in the line
  let γ : ℝ → {p : ZeroJetLine | (p.1 0).ends.2 = 0} := fun r =>
    ⟨zeroJetLineMk (y 0 + r * 1) (0 + r * 0), by
      change ((zeroJetLineMk (y 0 + r * 1) (0 + r * 0)).1 0).ends.2 = 0
      rw [ends_zeroJetLineMk]
      simp⟩
  have hγ0 : γ 0 = p := Subtype.ext hpt
  have hγc : Continuous γ := hι.isEmbedding.continuous_iff.2 (hline (y 0)).continuous
  obtain ⟨F, _, _, hImm⟩ := hι.isImmersion
  have hγs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ 0 :=
    (ContMDiffAt.iff_comp_isImmersionAtOfComplement (hImm (γ 0))).2
      ⟨hγc.continuousAt, hline (y 0) 0⟩
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) γ 0 := hγs.mdifferentiableAt (by simp)
  have hlined : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2)
      (fun r : ℝ => zeroJetLineMk (y 0 + r * 1) (0 + r * 0)) 0 :=
    (hline (y 0) 0).mdifferentiableAt (by simp)
  let w₁ : EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun r : ℝ => zeroJetLineMk (y 0 + r * 1) (0 + r * 0)) 0 (1 : ℝ)
  have c1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 d) (I'' := 𝓡 2) (0 : ℝ) (hγ0.symm ▸ hιd) hγd
  rw [hγ0] at c1
  have hw₁ : w₁ ∈ (LinearMap.range (mfderiv (𝓡 d) (𝓡 2)
      (Subtype.val : {p : ZeroJetLine | (p.1 0).ends.2 = 0} → ZeroJetLine) p :
      TangentSpace (𝓡 d) p →ₗ[ℝ] TangentSpace (𝓡 2) (Subtype.val p)) :
      Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ 0 (1 : ℝ), (congrArg (fun M => M (1 : ℝ)) c1).symm⟩
  have ca := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) (had _) hlined
  have ca' : (fun q : ZeroJetLine => (q.1 0).ends.1) ∘
      (fun r : ℝ => zeroJetLineMk (y 0 + r * 1) (0 + r * 0)) = fun r : ℝ => y 0 + r := by
    funext r
    simp [ends_zeroJetLineMk]
  rw [ca', hpt] at ca
  have hLa₁ : La w₁ = 1 := by
    have h := (congrArg (fun M => M (1 : ℝ)) ca).symm
    rw [mfderiv_const_add_apply_one] at h
    exact h
  have cb := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) (hbd _) hlined
  have cb' : (fun q : ZeroJetLine => (q.1 0).ends.2) ∘
      (fun r : ℝ => zeroJetLineMk (y 0 + r * 1) (0 + r * 0)) = fun _ => 0 := by
    funext r
    simp [ends_zeroJetLineMk]
  rw [cb', mfderiv_const, hpt] at cb
  have hLb₁ : Lb w₁ = 0 := (congrArg (fun M => M (1 : ℝ)) cb).symm
  -- the multijet along the curve `r ↦ (a + r)`
  have hδd : MDifferentiableAt 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ))
      (fun r : ℝ => (fun _ : Fin 1 => y 0 + r)) 0 :=
    (contMDiff_pi_fin_one_const_add (y 0) 0).mdifferentiableAt (by simp)
  have hδ0 : (fun _ : Fin 1 => y 0 + (0 : ℝ)) = y :=
    funext fun i => by rw [Subsingleton.elim i 0, add_zero]
  let e : Fin 1 → ℝ := mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ))
    (fun r : ℝ => (fun _ : Fin 1 => y 0 + r)) 0 (1 : ℝ)
  let w₂ : EuclideanSpace ℝ (Fin 2) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2)
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) y e
  have hw₂ : w₂ ∈ (LinearMap.range (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2)
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) y :
      TangentSpace (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) y →ₗ[ℝ]
        TangentSpace (𝓡 2) (zeroJetLineMk (y 0) (f (y 0)))) :
      Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨e, rfl⟩
  have c2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ))
    (I'' := 𝓡 2) (0 : ℝ) (hδ0.symm ▸ hFd) hδd
  have hκ₂d : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2)
      ((fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) ∘
        fun r : ℝ => (fun _ : Fin 1 => y 0 + r)) 0 :=
    (hδ0.symm ▸ hFd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2)
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0)))
      (fun _ : Fin 1 => y 0 + (0 : ℝ))).comp 0 hδd
  rw [hδ0] at c2
  have hw₂' : mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
      ((fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) ∘
        fun r : ℝ => (fun _ : Fin 1 => y 0 + r)) 0 (1 : ℝ) = w₂ :=
    congrArg (fun M => M (1 : ℝ)) c2
  have ca₂ := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) (had _) hκ₂d
  have ca₂' : (fun q : ZeroJetLine => (q.1 0).ends.1) ∘
      ((fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) ∘
        fun r : ℝ => (fun _ : Fin 1 => y 0 + r)) = fun r : ℝ => y 0 + r := by
    funext r
    simp [ends_zeroJetLineMk]
  rw [ca₂'] at ca₂
  have hLa₂ : La w₂ = 1 := by
    rw [← hw₂']
    have h := (congrArg (fun M => M (1 : ℝ)) ca₂).symm
    simp only [Function.comp_apply] at h
    rw [hpt₂, mfderiv_const_add_apply_one] at h
    exact h
  have cb₂ := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) (hbd _) hκ₂d
  have cb₂' : (fun q : ZeroJetLine => (q.1 0).ends.2) ∘
      ((fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) ∘
        fun r : ℝ => (fun _ : Fin 1 => y 0 + r)) = fun r : ℝ => f (y 0 + r) := by
    funext r
    simp [ends_zeroJetLineMk]
  rw [cb₂'] at cb₂
  have hLb₂ : Lb w₂ = deriv f (y 0) := by
    rw [← hw₂']
    have h := (congrArg (fun M => M (1 : ℝ)) cb₂).symm
    simp only [Function.comp_apply] at h
    rw [hpt₂, mfderiv_comp_const_add_apply_one] at h
    exact h
  -- the two velocities span the plane
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = (La v - Lb v / deriv f (y 0)) • w₁ + (Lb v / deriv f (y 0)) • w₂ := by
    have h := eq_zero_of_apply_eq_zero_of_slope La Lb w₁ w₂ hm hLa₁ hLb₁ hLa₂ hLb₂
      (v - ((La v - Lb v / deriv f (y 0)) • w₁ + (Lb v / deriv f (y 0)) • w₂))
      (by simp [hLa₁, hLa₂]) (by simp [hLb₁, hLb₂, hm])
    exact sub_eq_zero.1 h
  rw [hv]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.smul_mem _ _ hw₁))
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ hw₂))

/-- **Regular value, one way.** A smooth map `f : ℝ → ℝ` with regular value `0` (`f' a ≠ 0` at
every zero `a` of `f`) is multijet-transverse to the stratum of the `0`-jets with target point
`0`, a line in the plane `J^{(0)}(ℝ, ℝ)` (codimension `1`), for every canonical structure: the
multijet `x ↦ (x, f x)` meets the line `{(x, 0)}` at the zeros of `f`, with velocity `(1, f' a)`
outside the tangent line, so the two tangent spaces span the plane. The line is a submanifold of
every canonical structure, every one being diffeomorphic to `ℝ²` by the source and target point.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_target_zero_of_deriv_ne_zero
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : ∀ a, f a = 0 → deriv f a ≠ 0) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0} f := by
  refine ⟨⟨2, exists_isTaylorMultijetStructure_zeroJetLine⟩, ?_⟩
  intro n t c hT
  have hM₁ := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) 2 n
    topTaylorZeroJetLine t chartedTaylorZeroJetLine c isTaylorMultijetStructure_zeroJetLine hT
  have hM₂ := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) n 2
    t topTaylorZeroJetLine c chartedTaylorZeroJetLine hT isTaylorMultijetStructure_zeroJetLine
  obtain rfl : n = 2 := le_antisymm
    (le_of_contMDiff_leftInverse t c topTaylorZeroJetLine chartedTaylorZeroJetLine id id hM₂ hM₁
      (fun _ => rfl) (zeroJetLineMk 0 0))
    (le_of_contMDiff_leftInverse topTaylorZeroJetLine chartedTaylorZeroJetLine t c id id hM₁ hM₂
      (fun _ => rfl) (zeroJetLineMk 0 0))
  have ht := topology_eq_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) 2 2
    topTaylorZeroJetLine t chartedTaylorZeroJetLine c isTaylorMultijetStructure_zeroJetLine hT
  subst ht
  have hman := hT.1
  have ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : ZeroJetLine => (q.1 0).ends.1) :=
    contMDiff_comp_of_structures (𝓡 2) 𝓘(ℝ, ℝ) topTaylorZeroJetLine c topTaylorZeroJetLine
      chartedTaylorZeroJetLine inferInstance inferInstance id _ contMDiff_zeroJetLine_source hM₂
  have hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : ZeroJetLine => (q.1 0).ends.2) :=
    contMDiff_comp_of_structures (𝓡 2) 𝓘(ℝ, ℝ) topTaylorZeroJetLine c topTaylorZeroJetLine
      chartedTaylorZeroJetLine inferInstance inferInstance id _ contMDiff_zeroJetLine_target hM₂
  have hχ : ContMDiff (𝓡 2) (𝓡 2) ∞ zeroJetLineHomeomorph :=
    contMDiff_comp_of_structures (𝓡 2) (𝓡 2) topTaylorZeroJetLine c topTaylorZeroJetLine
      chartedTaylorZeroJetLine inferInstance inferInstance id _ contMDiff_zeroJetLineHomeomorph hM₂
  have hχs : ContMDiff (𝓡 2) (𝓡 2) ∞ zeroJetLineHomeomorph.symm :=
    contMDiff_comp_of_structures (𝓡 2) (𝓡 2) inferInstance inferInstance topTaylorZeroJetLine
      chartedTaylorZeroJetLine topTaylorZeroJetLine c _ id hM₁
      contMDiff_zeroJetLineHomeomorph_symm
  have hline : ∀ a : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (fun r : ℝ => zeroJetLineMk (a + r * 1) (0 + r * 0)) := fun a =>
    contMDiff_comp_of_structures 𝓘(ℝ, ℝ) (𝓡 2) inferInstance inferInstance topTaylorZeroJetLine
      chartedTaylorZeroJetLine topTaylorZeroJetLine c _ id hM₁
      (contMDiff_zeroJetLineMk_line a 0 1 0)
  have hF : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0))) :=
    contMDiff_comp_of_pi_fin_one topTaylorZeroJetLine chartedTaylorZeroJetLine
      topTaylorZeroJetLine c _ id hM₁ (contMDiff_zeroJetLine_taylor f)
  refine ⟨⟨1, chartedTargetZero, isManifoldTargetZero,
    isSmoothEmbedding_targetZero c hman hχ hχs⟩, fun d cs _ hι x => ?_⟩
  have hFy : (fun y : Fin 1 → ℝ => if h : Function.Injective y then
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f ⟨y, h⟩
      else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0) f x) =
      fun y : Fin 1 → ℝ => zeroJetLineMk (y 0) (f (y 0)) := by
    funext z
    rw [dif_pos (Function.injective_of_subsingleton z)]
    exact (zeroJetLineChart.symm_apply_apply _).symm
  rw [hFy]
  exact fun y _ => isTransverseOn_targetZero f hf c ha hb hline hF d cs hι y (mem_univ y)

/-- **Regular value.** A smooth map `f : ℝ → ℝ` is multijet-transverse to the stratum of the
`0`-jets with target point `0`, a line in the plane `J^{(0)}(ℝ, ℝ)`, exactly when `0` is a regular
value of `f`: the derivative of `f` does not vanish at the zeros of `f`. For one point and order
`0` multijet transversality is the transversality of the graph of `f` to the horizontal axis.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_target_zero_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0} f ↔ ∀ a, f a = 0 → deriv f a ≠ 0 :=
  ⟨fun h a ha ha' => not_isMultijetTransverse_target_zero_of_deriv_eq_zero f a ha ha' h,
    isMultijetTransverse_target_zero_of_deriv_ne_zero f⟩

/-- **A transverse crossing.** The identity of `ℝ` is multijet-transverse to the stratum of the
`0`-jets with target point `0`: the multijet `x ↦ (x, x)` meets the line `{(x, 0)}` at the
origin, with velocity `(1, 1)` outside the tangent line, so the two tangent spaces span the
plane.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_target_zero_id :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0} ContMDiffMap.id :=
  (isMultijetTransverse_target_zero_iff _).2 fun a _ => by
    change deriv (id : ℝ → ℝ) a ≠ 0
    rw [deriv_id]
    exact one_ne_zero

/-- **Two transverse crossings.** The shifted parabola `x ↦ x² - 1` is multijet-transverse to
the stratum of the `0`-jets with target point `0`: its graph crosses the horizontal axis at
`-1` and `1`, with slopes `-2` and `2`.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_target_zero_sq_sub_one :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0}
      (⟨fun x : ℝ => x ^ 2 - 1, ((contDiff_id.pow 2).sub contDiff_const).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  (isMultijetTransverse_target_zero_iff _).2 fun a ha => by
    have ha2 : a ^ 2 - 1 = 0 := ha
    have hd : deriv (fun x : ℝ => x ^ 2 - 1) a = 2 * a := by simp
    have hne : a ≠ 0 := by
      rintro rfl
      norm_num at ha2
    change deriv (fun x : ℝ => x ^ 2 - 1) a ≠ 0
    rw [hd]
    exact mul_ne_zero two_ne_zero hne

/-- **Inside the stratum.** The constant map `0 : ℝ → ℝ` is not multijet-transverse to the
stratum of the `0`-jets with target point `0`: the multijet `x ↦ (x, 0)` runs inside the line, so
the image of its differential lies in the tangent line of the stratum and the two do not span.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_target_zero_const_zero :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0} (ContMDiffMap.const 0) :=
  not_isMultijetTransverse_target_zero_of_deriv_eq_zero _ 0 rfl (deriv_const 0 0)

/-- **A tangency.** The parabola `x ↦ x²` is not multijet-transverse to the stratum of the
`0`-jets with target point `0`: its graph touches the horizontal axis at the origin, where the
multijet `x ↦ (x, x²)` has velocity `(1, 0)` in the tangent line of the stratum.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_target_zero_sq :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 0)
      {p : ZeroJetLine | (p.1 0).ends.2 = 0}
      (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  not_isMultijetTransverse_target_zero_of_deriv_eq_zero _ 0 (by simp) (by simp)

end TargetZero

/-- A smooth map of `ℝ^s` is smooth on `Fin s → ℝ` read in its product charts. -/
theorem contMDiff_pi_of_contDiff {s : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : (Fin s → ℝ) → V} (hc : ContDiff ℝ ∞ g) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin s => 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ g := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hc.continuous.continuousAt, ?_⟩
  refine (hc.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · exact Filter.Eventually.of_forall fun z => by
      simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
        ChartedSpace.chartAt]
  · simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
      ChartedSpace.chartAt]

/-- A smooth curve of `ℝ^s` is smooth into `Fin s → ℝ` read in its product charts. -/
theorem contMDiff_curve_pi_of_contDiff {s : ℕ} {g : ℝ → Fin s → ℝ} (hc : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin s => 𝓘(ℝ, ℝ)) ∞ g := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hc.continuous.continuousAt, ?_⟩
  refine (hc.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · exact Filter.Eventually.of_forall fun z => by
      simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
        ChartedSpace.chartAt]
  · simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
      ChartedSpace.chartAt]

/-- The velocity of a curve, read through a function: `dφ (κ'(0)) = (φ ∘ κ)'(0)`. -/
theorem mfderiv_apply_mfderiv_curve {n : ℕ} {J : Type*} [TopologicalSpace J]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) J] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : J → V} {κ : ℝ → J} {q : J} (hq : κ 0 = q)
    (hφ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) φ q) (hκ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) κ 0) :
    mfderiv (𝓡 n) 𝓘(ℝ, V) φ q (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) κ 0 (1 : ℝ)) = deriv (φ ∘ κ) 0 := by
  subst hq
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓘(ℝ, V)) (0 : ℝ) hφ hκ
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (φ ∘ κ) 0 (1 : ℝ) =
      mfderiv (𝓡 n) 𝓘(ℝ, V) φ (κ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) κ 0 (1 : ℝ)) :=
    congrArg (fun M => M (1 : ℝ)) h
  rw [← h2, mfderiv_eq_fderiv]
  rfl

/-- The velocity of a smooth curve that runs inside a submanifold lies in the image of the
differential of the inclusion. -/
theorem exists_mfderiv_subtype_val_eq {n d : ℕ} {J : Type*} [TopologicalSpace J]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) J] {W : Set J}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) W]
    (hι : IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : W → J)) {κ : ℝ → J}
    (hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ κ) (hW : ∀ r, κ r ∈ W) (p : W) (hp : κ 0 = p.1) :
    ∃ u, mfderiv (𝓡 d) (𝓡 n) (Subtype.val : W → J) p u =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) κ 0 (1 : ℝ) := by
  let γ : ℝ → W := fun r => ⟨κ r, hW r⟩
  have hγ0 : γ 0 = p := Subtype.ext hp
  have hγc : Continuous γ := hι.isEmbedding.continuous_iff.2 hκ.continuous
  obtain ⟨F, _, _, hImm⟩ := hι.isImmersion
  have hγs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ 0 :=
    (ContMDiffAt.iff_comp_isImmersionAtOfComplement (hImm (γ 0))).2 ⟨hγc.continuousAt, hκ 0⟩
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) γ 0 := hγs.mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt (𝓡 d) (𝓡 n) (Subtype.val : W → J) (γ 0) :=
    (hι.contMDiff (γ 0)).mdifferentiableAt (by simp)
  have c1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 d) (I'' := 𝓡 n) (0 : ℝ) hιd hγd
  rw [hγ0] at c1
  exact ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ 0 (1 : ℝ), (congrArg (fun M => M (1 : ℝ)) c1).symm⟩

/-- A subspace of `ℝⁿ` that a linear map sends onto an `n`-dimensional space is everything. -/
theorem eq_top_of_map_eq_top {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : Module.finrank ℝ V = n) (Φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (h : Submodule.map Φ S = ⊤) : S = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h1 : Module.finrank ℝ (Submodule.map Φ S) ≤ Module.finrank ℝ S :=
    Submodule.finrank_map_le Φ S
  rw [h, finrank_top, hV] at h1
  have h2 := Submodule.finrank_le S
  simp at h2 ⊢
  omega

/-- Smooth maps compose at a point; the structures are explicit. -/
theorem contMDiffAt_comp_of_structures {m₁ : ℕ}
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    (IX : ModelWithCorners ℝ EX HX) {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {HZ : Type*} [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ)
    {X Y Z : Type*} (tX : TopologicalSpace X) (cX : ChartedSpace HX X)
    (tY : TopologicalSpace Y) (cY : ChartedSpace (EuclideanSpace ℝ (Fin m₁)) Y)
    (tZ : TopologicalSpace Z) (cZ : ChartedSpace HZ Z) (f : X → Y) (g : Y → Z) (x : X)
    (hg : ContMDiff (𝓡 m₁) IZ ∞ g) (hf : ContMDiffAt IX (𝓡 m₁) ∞ f x) :
    ContMDiffAt IX IZ ∞ (g ∘ f) x :=
  (hg (f x)).comp x hf

/-- Smooth maps compose on a set; the structures are explicit. -/
theorem contMDiffOn_comp_of_structures {m₁ : ℕ}
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    (IX : ModelWithCorners ℝ EX HX) {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {HZ : Type*} [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ)
    {X Y Z : Type*} (tX : TopologicalSpace X) (cX : ChartedSpace HX X)
    (tY : TopologicalSpace Y) (cY : ChartedSpace (EuclideanSpace ℝ (Fin m₁)) Y)
    (tZ : TopologicalSpace Z) (cZ : ChartedSpace HZ Z) (f : X → Y) (g : Y → Z) (s : Set X)
    (hg : ContMDiff (𝓡 m₁) IZ ∞ g) (hf : ContMDiffOn IX (𝓡 m₁) ∞ f s) :
    ContMDiffOn IX IZ ∞ (g ∘ f) s :=
  hg.comp_contMDiffOn hf

/-- The derivative of a differentiable map of `ℝ^s`, read in the product charts of `Fin s → ℝ`,
is its Fréchet derivative. -/
theorem hasMFDerivAt_pi_of_hasFDerivAt {s : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : (Fin s → ℝ) → V} {g' : (Fin s → ℝ) →L[ℝ] V} {x : Fin s → ℝ}
    (h : HasFDerivAt g g' x) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin s => 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) g x g' := by
  refine ⟨h.continuousAt, ?_⟩
  have hx : extChartAt (ModelWithCorners.pi fun _ : Fin s => 𝓘(ℝ, ℝ)) x x = x := by
    simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
      ChartedSpace.chartAt]
  rw [hx]
  refine (h.hasFDerivWithinAt).congr_of_eventuallyEq ?_ ?_
  · exact Filter.Eventually.of_forall fun z => by
      simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
        ChartedSpace.chartAt]
  · simp [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.pi, chartAt,
      ChartedSpace.chartAt]

/-- The multijet space `J^{(0,0)}(ℝ, ℝ)` of pairs of `0`-jets of maps `ℝ → ℝ` at two distinct
points. -/
abbrev ZeroJetPair : Type :=
  MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0

/-- A `0`-jet of maps `ℝ → ℝ` is its source and target point. -/
theorem jetSpace_zero_real_ext {σ τ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 0} (h : σ.ends = τ.ends) :
    σ = τ := by
  obtain ⟨f, hf⟩ := exists_jet_eq_of_ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ
  obtain ⟨g, hg⟩ := exists_jet_eq_of_ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ
  have hf2 : f σ.ends.1 = σ.ends.2 :=
    congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) hf)
  have hg2 : g τ.ends.1 = τ.ends.2 :=
    congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) hg)
  have h1 : σ.ends.1 = τ.ends.1 := congrArg Prod.fst h
  have h2 : σ.ends.2 = τ.ends.2 := congrArg Prod.snd h
  rw [← hf, ← hg, h1]
  exact jet_zero_real_eq _ _ _ (by rw [hg2, ← h2, ← hf2, h1])

/-- The pair of `0`-jets with source points `a₁ ≠ a₂` and target points `b₁`, `b₂`. -/
def zeroJetPairMk (a₁ a₂ b₁ b₂ : ℝ) (h : a₁ ≠ a₂) : ZeroJetPair :=
  ⟨![jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 (ContMDiffMap.const b₁) a₁,
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 (ContMDiffMap.const b₂) a₂], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim⟩

/-- Coordinates on `J^{(0,0)}(ℝ, ℝ)`: the two source points, the second target point, and the
difference of the target points. -/
def zeroJetPairCoord (p : ZeroJetPair) : (ℝ × ℝ × ℝ) × ℝ :=
  (((p.1 0).ends.1, (p.1 1).ends.1, (p.1 1).ends.2), (p.1 0).ends.2 - (p.1 1).ends.2)

theorem zeroJetPairCoord_mk (a₁ a₂ b₁ b₂ : ℝ) (h : a₁ ≠ a₂) :
    zeroJetPairCoord (zeroJetPairMk a₁ a₂ b₁ b₂ h) = ((a₁, a₂, b₂), b₁ - b₂) := rfl

theorem zeroJetPairCoord_injective : Function.Injective zeroJetPairCoord := by
  intro p q h
  simp only [zeroJetPairCoord, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact jetSpace_zero_real_ext (Prod.ext h1 (by simpa [h3] using h4))
  · exact jetSpace_zero_real_ext (Prod.ext h2 h3)

theorem range_zeroJetPairCoord :
    range zeroJetPairCoord = {v : (ℝ × ℝ × ℝ) × ℝ | v.1.1 ≠ v.1.2.1} := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩ h
    have := p.2 h
    exact absurd this (by decide)
  · intro h
    exact ⟨zeroJetPairMk v.1.1 v.1.2.1 (v.1.2.2 + v.2) v.1.2.2 h, by
      simp [zeroJetPairCoord_mk]⟩

/-- The coordinate space of `J^{(0,0)}(ℝ, ℝ)` is `ℝ⁴`. -/
def pairModelEquiv : ((ℝ × ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The chart of `J^{(0,0)}(ℝ, ℝ)` into `ℝ⁴`. -/
def zeroJetPairChart (p : ZeroJetPair) : EuclideanSpace ℝ (Fin 4) :=
  pairModelEquiv (zeroJetPairCoord p)

instance : Nonempty ZeroJetPair := ⟨zeroJetPairMk 0 1 0 0 zero_ne_one⟩

/-- From the coordinates of `J^{(0,0)}(ℝ, ℝ)` to the two pairs (source point, target point). -/
def pairEndsEquiv : ((ℝ × ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 2 → ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![(v.1.1, v.1.2.2 + v.2), (v.1.2.1, v.1.2.2)]
      map_add' := fun v w => by
        funext i
        fin_cases i <;> ext <;> simp [add_add_add_comm]
      map_smul' := fun c v => by
        funext i
        fin_cases i <;> ext <;> simp [mul_add]
      invFun := fun w => (((w 0).1, (w 1).1, (w 1).2), (w 0).2 - (w 1).2)
      left_inv := fun v => by simp
      right_inv := fun w => by
        funext i
        fin_cases i <;> ext <;> simp }

/-- The Taylor coordinates of a `0`-jet `ℝ → ℝ`: its source point and its value. -/
def jetFiberEquiv : (ℝ × ℝ) ≃L[ℝ]
    ℝ × ((m : Fin (0 + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.piUnique ℝ
        fun m : Fin 1 => ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ).symm)

/-- The space of Taylor coordinates of `J^{(0,0)}(ℝ, ℝ)` is the coordinate space. -/
def pairTaylorEquiv : ((ℝ × ℝ × ℝ) × ℝ) ≃L[ℝ] ((i : Fin 2) → ℝ ×
    ((m : Fin ((fun _ : Fin 2 => 0) i + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ)) :=
  pairEndsEquiv.trans (ContinuousLinearEquiv.piCongrRight fun _ : Fin 2 => jetFiberEquiv)

section TaylorPair

/-- The topology of `J^{(0,0)}(ℝ, ℝ)` induced from `ℝ⁴` by the source and target points. -/
local instance topTaylorZeroJetPair : TopologicalSpace ZeroJetPair :=
  TopologicalSpace.induced zeroJetPairChart inferInstance

/-- The chart of `J^{(0,0)}(ℝ, ℝ)` is an open embedding into `ℝ⁴`: its image is the open set of
the points with distinct source coordinates. -/
theorem isOpenEmbedding_zeroJetPairChart : IsOpenEmbedding zeroJetPairChart := by
  refine ⟨⟨⟨rfl⟩, pairModelEquiv.injective.comp zeroJetPairCoord_injective⟩, ?_⟩
  rw [show zeroJetPairChart = pairModelEquiv ∘ zeroJetPairCoord from rfl, range_comp,
    range_zeroJetPairCoord]
  exact pairModelEquiv.toHomeomorph.isOpenMap _ (isOpen_ne_fun (by fun_prop) (by fun_prop))

/-- The single chart of `J^{(0,0)}(ℝ, ℝ)`. -/
local instance chartedTaylorZeroJetPair : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ZeroJetPair :=
  isOpenEmbedding_zeroJetPairChart.singletonChartedSpace

/-- `J^{(0,0)}(ℝ, ℝ)` with its single chart is a smooth manifold. -/
local instance isManifoldTaylorZeroJetPair : IsManifold (𝓡 4) ∞ ZeroJetPair :=
  haveI := isOpenEmbedding_zeroJetPairChart.singleton_hasGroupoid (contDiffGroupoid ∞ (𝓡 4))
  IsManifold.mk' _ _ _

/-- The coordinates of `J^{(0,0)}(ℝ, ℝ)` are an embedding. -/
theorem isEmbedding_zeroJetPairCoord : IsEmbedding zeroJetPairCoord := by
  have h : zeroJetPairCoord = pairModelEquiv.symm ∘ zeroJetPairChart := by
    funext p
    simp [zeroJetPairChart]
  rw [h]
  exact pairModelEquiv.symm.toHomeomorph.isEmbedding.comp
    isOpenEmbedding_zeroJetPairChart.isEmbedding

/-- The structure on `J^{(0,0)}(ℝ, ℝ)` induced from `ℝ⁴` by the source and target points of the
two jets is canonical, in dimension `4`: the Taylor coordinates of a pair of `0`-jets at distinct
points are the two source points and the two values, a linear identification of the coordinates.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem isTaylorMultijetStructure_zeroJetPair :
    IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 2 => 0) 4 := by
  refine isTaylorMultijetStructure_of_chartAt_self 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) inferInstance (fun _ => 0)
    (fun _ => 0) ⟨⊤, ?_, fun p => pairTaylorEquiv (zeroJetPairCoord p.1), ?_, ?_⟩
  · ext p
    simp [chartAt_self_eq]
  · intro p f hf
    funext i
    have h2 : ∀ i, (p.1.1 i).ends.2 = f i (p.1.1 i).ends.1 := fun i =>
      (congrArg Prod.snd (congrArg (JetSpace.ends 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (hf i))).symm
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm]
    refine Prod.ext ?_ (funext fun m => ?_)
    · fin_cases i <;>
        simp [pairTaylorEquiv, pairEndsEquiv, jetFiberEquiv, zeroJetPairCoord]
    · obtain rfl : m = 0 := Subsingleton.elim (α := Fin 1) _ _
      ext
      fin_cases i <;>
        (simp [pairTaylorEquiv, pairEndsEquiv, jetFiberEquiv, zeroJetPairCoord,
          iteratedFDerivWithin_zero_apply, h2]
         rfl)
  · refine ⟨⟨PUnit, inferInstance, inferInstance, fun p => ?_⟩,
      pairTaylorEquiv.toHomeomorph.isEmbedding.comp
        (isEmbedding_zeroJetPairCoord.comp IsEmbedding.subtypeVal)⟩
    apply IsImmersionAtOfComplement.mk_of_continuousAt
      (pairTaylorEquiv.continuous.comp
        (isEmbedding_zeroJetPairCoord.continuous.comp continuous_subtype_val)).continuousAt
      ((ContinuousLinearEquiv.prodUnique ℝ _ PUnit).trans
        (pairModelEquiv.symm.trans pairTaylorEquiv))
      (chartAt (EuclideanSpace ℝ (Fin 4)) p) (chartAt _ _) (mem_chart_source _ p)
      (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas _)
    intro x hx
    have hx' : x ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) p).target := by simpa using hx
    have h := (chartAt (EuclideanSpace ℝ (Fin 4)) p).right_inv hx'
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_apply,
      OpenPartialHomeomorph.extend, ModelWithCorners.toPartialEquiv_coe,
      PartialEquiv.trans_apply, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
      id_eq, PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply]
    have h' : zeroJetPairCoord ((chartAt (EuclideanSpace ℝ (Fin 4)) p).symm x).1 =
        pairModelEquiv.symm x := by
      rw [ContinuousLinearEquiv.eq_symm_apply]
      exact h
    exact congrArg pairTaylorEquiv h'

/-- `J^{(0,0)}(ℝ, ℝ)` has a canonical structure, of dimension `4`: canonical structures exist for
two points.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem exists_isTaylorMultijetStructure_zeroJetPair :
    ∃ (_ : TopologicalSpace (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4))
        (MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0)),
      IsTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 2 => 0) 4 :=
  ⟨topTaylorZeroJetPair, chartedTaylorZeroJetPair, isTaylorMultijetStructure_zeroJetPair⟩

/-- The chart of `J^{(0,0)}(ℝ, ℝ)` is smooth for the structure induced from `ℝ⁴`. -/
theorem contMDiff_zeroJetPairChart : ContMDiff (𝓡 4) (𝓡 4) ∞ zeroJetPairChart := by
  have h := contMDiffOn_chart (I := 𝓡 4) (n := ∞) (M := ZeroJetPair)
    (x := zeroJetPairMk 0 1 0 0 zero_ne_one)
  have hs : (chartAt (EuclideanSpace ℝ (Fin 4)) (zeroJetPairMk 0 1 0 0 zero_ne_one)).source =
      univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  rw [isOpenEmbedding_zeroJetPairChart.singletonChartedSpace_chartAt_eq, hs,
    contMDiffOn_univ] at h
  exact h

/-- The coordinates of `J^{(0,0)}(ℝ, ℝ)` are smooth for the structure induced from `ℝ⁴`. -/
theorem contMDiff_zeroJetPairCoord :
    ContMDiff (𝓡 4) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ zeroJetPairCoord := by
  have h : zeroJetPairCoord = pairModelEquiv.symm ∘ zeroJetPairChart := by
    funext p
    simp [zeroJetPairChart]
  rw [h]
  exact pairModelEquiv.symm.contDiff.contMDiff.comp contMDiff_zeroJetPairChart

/-- A map into `J^{(0,0)}(ℝ, ℝ)` whose coordinates are smooth at a point is smooth there, for the
structure induced from `ℝ⁴`. -/
theorem contMDiffAt_zeroJetPair_of_coord {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*}
    [TopologicalSpace X] [ChartedSpace HX X] {γ : X → ZeroJetPair} {y : X}
    (h : ContMDiffAt IX 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ (zeroJetPairCoord ∘ γ) y) :
    ContMDiffAt IX (𝓡 4) ∞ γ y := by
  have hs := contMDiffOn_chart_symm (I := 𝓡 4) (n := ∞) (M := ZeroJetPair)
    (x := zeroJetPairMk 0 1 0 0 zero_ne_one)
  have hc : ContMDiffAt IX (𝓡 4) ∞ (zeroJetPairChart ∘ γ) y :=
    (pairModelEquiv.contDiff.contMDiff.contMDiffAt).comp y h
  have hγ : γ = (chartAt (EuclideanSpace ℝ (Fin 4)) (zeroJetPairMk 0 1 0 0 zero_ne_one)).symm ∘
      (zeroJetPairChart ∘ γ) := by
    funext y
    exact (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph_left_inv).symm
  rw [hγ]
  refine ContMDiffAt.comp y (hs.contMDiffAt ?_) hc
  exact (chartAt (EuclideanSpace ℝ (Fin 4))
    (zeroJetPairMk 0 1 0 0 zero_ne_one)).open_target.mem_nhds
    ((chartAt (EuclideanSpace ℝ (Fin 4)) (zeroJetPairMk 0 1 0 0 zero_ne_one)).map_source
      (by simp :
        γ y ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) (zeroJetPairMk 0 1 0 0 zero_ne_one)).source))

/-- A map into `J^{(0,0)}(ℝ, ℝ)` with smooth coordinates is smooth for the structure induced
from `ℝ⁴`. -/
theorem contMDiff_zeroJetPair_of_coord {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*}
    [TopologicalSpace X] [ChartedSpace HX X] {γ : X → ZeroJetPair}
    (h : ContMDiff IX 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ (zeroJetPairCoord ∘ γ)) :
    ContMDiff IX (𝓡 4) ∞ γ :=
  fun y => contMDiffAt_zeroJetPair_of_coord (h y)

/-- The coincidence locus of `J^{(0,0)}(ℝ, ℝ)`, the pairs of `0`-jets at distinct points with a
common target point: the double points. -/
theorem coincidenceLocus_zeroJetPair :
    MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ (fun _ : Fin 2 => 0) =
      {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} := by
  ext p
  refine ⟨fun h => h 0 1, fun h i j => ?_⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm

/-- The multijet `(x₁, x₂) ↦ (j⁰f(x₁), j⁰f(x₂))` of a smooth map `f : ℝ → ℝ`, continued in any
way off the pairs of distinct points, is smooth at every pair of distinct points, for the
structure on `J^{(0,0)}(ℝ, ℝ)` induced from `ℝ⁴`. -/
theorem contMDiffAt_zeroJetPair_of_multijet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (F : (Fin 2 → ℝ) → ZeroJetPair)
    (hF : ∀ y : Fin 2 ↪ ℝ, F y = multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f y)
    (x : Fin 2 ↪ ℝ) :
    ContMDiffAt (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) ∞ F ⇑x := by
  apply contMDiffAt_zeroJetPair_of_coord
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hg : ContDiff ℝ ∞ (fun z : Fin 2 → ℝ => ((z 0, z 1, f (z 1)), f (z 0) - f (z 1))) := by
    fun_prop
  refine (contMDiff_pi_of_contDiff hg ⇑x).congr_of_eventuallyEq ?_
  refine Filter.eventuallyEq_of_mem (isOpen_setOf_injective.mem_nhds x.injective) fun z hz => ?_
  have hz' : Function.Injective z := hz
  have h := hF ⟨z, hz'⟩
  simp only [Function.comp_apply]
  rw [show F z = _ from h]
  rfl

/-- The inverse of the chart of `J^{(0,0)}(ℝ, ℝ)` is smooth on the image of the chart, for the
structure induced from `ℝ⁴`. -/
theorem contMDiffOn_zeroJetPairChart_symm : ContMDiffOn (𝓡 4) (𝓡 4) ∞
    (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart).symm
    (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart).target :=
  contMDiffOn_chart_symm (I := 𝓡 4) (n := ∞) (M := ZeroJetPair)
    (x := zeroJetPairMk 0 1 0 0 zero_ne_one)

/-- **Two points: double points that do not cross.** A smooth map `f : ℝ → ℝ` with two distinct
critical points of the same value (`f x₁ = f x₂`, `f' x₁ = f' x₂ = 0`) is not multijet-transverse
to the coincidence locus of `J^{(0,0)}(ℝ, ℝ)`: at `(x₁, x₂)` the multijet
`(x₁, x₂) ↦ (x₁, f x₁, x₂, f x₂)` meets the locus and does not move the difference of the target
points to first order, so the image of its differential lies in the tangent space of the locus.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_coincidenceLocus_of_deriv_eq_zero
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x₁ x₂ : ℝ) (hne : x₁ ≠ x₂) (hdbl : f x₁ = f x₂)
    (h₁ : deriv f x₁ = 0) (h₂ : deriv f x₂ = 0) :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0) f := by
  rw [coincidenceLocus_zeroJetPair]
  intro h
  obtain ⟨⟨d, cs, hman, hemb⟩, h2⟩ := h.2 4 topTaylorZeroJetPair chartedTaylorZeroJetPair
    isTaylorMultijetStructure_zeroJetPair
  let x₀ : Fin 2 ↪ ℝ := ⟨![x₁, x₂], fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hne hij).elim | exact (hne hij.symm).elim⟩
  let q₀ : ZeroJetPair := multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f x₀
  have hq₀ : q₀ ∈ {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} := hdbl
  obtain ⟨hF, hι, hspan⟩ := h2 d cs hman hemb x₀ x₀ rfl ⟨q₀, hq₀⟩
    (by simp only [dif_pos x₀.injective]; rfl)
  have hδ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : ZeroJetPair => (zeroJetPairCoord p).2) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ).contMDiff.comp contMDiff_zeroJetPairCoord
  have hδd : ∀ q : ZeroJetPair, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ)
      (fun p : ZeroJetPair => (zeroJetPairCoord p).2) q :=
    fun q => (hδ q).mdifferentiableAt (by simp)
  -- the difference of the target points vanishes on the locus
  have h1 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 4) (I'' := 𝓘(ℝ, ℝ))
    (⟨q₀, hq₀⟩ : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2}) (hδd q₀) hι
  have h1' : (fun p : ZeroJetPair => (zeroJetPairCoord p).2) ∘
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair) =
      fun _ => 0 :=
    funext fun s => sub_eq_zero.2 s.2
  rw [h1', mfderiv_const] at h1
  -- the difference of the target points is critical along the multijet
  have h3 := mfderiv_comp (I := ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (I' := 𝓡 4)
    (I'' := 𝓘(ℝ, ℝ)) (⇑x₀) (hδd _) hF
  have hev : (fun p : ZeroJetPair => (zeroJetPairCoord p).2) ∘
      (fun y : Fin 2 → ℝ => if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f x₀) =ᶠ[𝓝 ⇑x₀]
      fun y : Fin 2 → ℝ => f (y 0) - f (y 1) :=
    Filter.eventuallyEq_of_mem (isOpen_setOf_injective.mem_nhds x₀.injective) fun y hy => by
      have hy' : Function.Injective y := hy
      simp only [Function.comp_apply, dif_pos hy']
      rfl
  have hfd : ∀ a : ℝ, HasDerivAt f (deriv f a) a := fun a =>
    ((f.contMDiff.contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have hg : HasFDerivAt (fun y : Fin 2 → ℝ => f (y 0) - f (y 1))
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) ⇑x₀ := by
    have e0 : HasFDerivAt (fun y : Fin 2 → ℝ => f (y 0))
        (deriv f x₁ • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) ⇑x₀ :=
      HasDerivAt.comp_hasFDerivAt (⇑x₀) (hfd x₁) (hasFDerivAt_apply 0 ⇑x₀)
    have e1 : HasFDerivAt (fun y : Fin 2 → ℝ => f (y 1))
        (deriv f x₂ • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)) ⇑x₀ :=
      HasDerivAt.comp_hasFDerivAt (⇑x₀) (hfd x₂) (hasFDerivAt_apply 1 ⇑x₀)
    have e := e0.sub e1
    rw [h₁, h₂, zero_smul, zero_smul, sub_zero] at e
    exact e
  rw [hev.mfderiv_eq, (hasMFDerivAt_pi_of_hasFDerivAt hg).mfderiv] at h3
  -- the difference of the target points is not constant along a vertical line through the jet
  have hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞
      (fun r : ℝ => zeroJetPairMk x₁ x₂ (f x₂ + r) (f x₂) hne) := by
    refine contMDiff_zeroJetPair_of_coord (ContDiff.contMDiff ?_)
    have e : zeroJetPairCoord ∘ (fun r : ℝ => zeroJetPairMk x₁ x₂ (f x₂ + r) (f x₂) hne) =
        fun r : ℝ => ((x₁, x₂, f x₂), f x₂ + r - f x₂) := rfl
    rw [e]
    fun_prop
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 4) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ)
    (hδd _) ((hκ 0).mdifferentiableAt (by simp))
  have h4' : (fun p : ZeroJetPair => (zeroJetPairCoord p).2) ∘
      (fun r : ℝ => zeroJetPairMk x₁ x₂ (f x₂ + r) (f x₂) hne) = id := by
    funext r
    simp [zeroJetPairCoord_mk]
  rw [h4', mfderiv_id] at h4
  have hκ0 : zeroJetPairMk x₁ x₂ (f x₂ + 0) (f x₂) hne = q₀ :=
    zeroJetPairCoord_injective (by
      rw [zeroJetPairCoord_mk, add_zero, sub_self]
      change _ = ((x₁, x₂, f x₂), f x₁ - f x₂)
      rw [hdbl, sub_self])
  rw [hκ0] at h4
  -- conclude
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun p : ZeroJetPair => (zeroJetPairCoord p).2) q₀
  let v : EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun r : ℝ => zeroJetPairMk x₁ x₂ (f x₂ + r) (f x₂) hne) 0 (1 : ℝ)
  have e1 : ∀ w, L (mfderiv (𝓡 d) (𝓡 4)
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair)
      ⟨q₀, hq₀⟩ w) = 0 :=
    fun w => (congrArg (fun M => M w) h1).symm
  have hFx : (if h : Function.Injective (⇑x₀) then
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f ⟨⇑x₀, h⟩
      else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f x₀) = q₀ :=
    dif_pos x₀.injective
  rw [hFx] at h3
  have e3 : ∀ w, L (mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4)
      (fun y : Fin 2 → ℝ => (if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f x₀ : ZeroJetPair))
      (⇑x₀) w) = 0 := fun w => (congrArg (fun M => M w) h3).symm
  have e4 : L v = 1 := (congrArg (fun M => M (1 : ℝ)) h4).symm
  have hv : v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) := Submodule.mem_top
  rw [← hspan] at hv
  obtain ⟨u₁, ⟨w₁, hw₁⟩, u₂, ⟨w₂, hw₂⟩, hsum⟩ := Submodule.mem_sup.1 hv
  have hu₁ : L u₁ = 0 := by rw [← hw₁]; exact e3 w₁
  have hu₂ : L u₂ = 0 := by rw [← hw₂]; exact e1 w₂
  have hsum' : L v = L u₁ + L u₂ := by rw [← hsum, L.map_add]
  rw [e4, hu₁, hu₂] at hsum'
  norm_num at hsum'

end TaylorPair

section CoincidencePair

attribute [local instance] topTaylorZeroJetPair

/-- The chart of the coincidence locus of `J^{(0,0)}(ℝ, ℝ)`: the two source points and the common
target point. -/
def coincidencePairChart (q : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2}) :
    EuclideanSpace ℝ (Fin 3) :=
  spaceEquiv.symm (zeroJetPairCoord q.1).1

instance : Nonempty {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} :=
  ⟨⟨zeroJetPairMk 0 1 0 0 zero_ne_one, rfl⟩⟩

/-- The chart of the coincidence locus is an open embedding into `ℝ³`: its image is the open set
of the points with distinct source coordinates. -/
theorem isOpenEmbedding_coincidencePairChart : IsOpenEmbedding coincidencePairChart := by
  have h1 : IsInducing (zeroJetPairCoord ∘
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair)) :=
    isEmbedding_zeroJetPairCoord.isInducing.comp IsInducing.subtypeVal
  have h2 : zeroJetPairCoord ∘
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair) =
      (fun u : ℝ × ℝ × ℝ => (u, (0 : ℝ))) ∘ fun q => (zeroJetPairCoord q.1).1 :=
    funext fun q => Prod.ext rfl (sub_eq_zero.2 q.2)
  rw [h2] at h1
  have h4 : IsInducing fun q : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} =>
      (zeroJetPairCoord q.1).1 := (isInducing_prodMkLeft (0 : ℝ)).of_comp_iff.1 h1
  have hinj : Function.Injective fun q : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} =>
      (zeroJetPairCoord q.1).1 := fun q q' h =>
    Subtype.ext (zeroJetPairCoord_injective
      (Prod.ext h ((sub_eq_zero.2 q.2).trans (sub_eq_zero.2 q'.2).symm)))
  have hrange : range (fun q : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} =>
      (zeroJetPairCoord q.1).1) = {u : ℝ × ℝ × ℝ | u.1 ≠ u.2.1} := by
    ext u
    constructor
    · rintro ⟨q, rfl⟩ h
      exact absurd (q.1.2 h) (by decide)
    · intro h
      exact ⟨⟨zeroJetPairMk u.1 u.2.1 u.2.2 u.2.2 h, rfl⟩, rfl⟩
  refine ⟨⟨spaceEquiv.symm.toHomeomorph.isInducing.comp h4,
    spaceEquiv.symm.injective.comp hinj⟩, ?_⟩
  rw [show coincidencePairChart = spaceEquiv.symm ∘ fun q => (zeroJetPairCoord q.1).1 from rfl,
    range_comp, hrange]
  exact spaceEquiv.symm.toHomeomorph.isOpenMap _ (isOpen_ne_fun (by fun_prop) (by fun_prop))

/-- The single chart of the coincidence locus of `J^{(0,0)}(ℝ, ℝ)`. -/
local instance chartedCoincidencePair : ChartedSpace (EuclideanSpace ℝ (Fin 3))
    {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} :=
  isOpenEmbedding_coincidencePairChart.singletonChartedSpace

/-- The coincidence locus of `J^{(0,0)}(ℝ, ℝ)`, with its single chart, is a smooth manifold of
dimension `3`. -/
local instance isManifoldCoincidencePair :
    IsManifold (𝓡 3) ∞ {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} :=
  haveI := isOpenEmbedding_coincidencePairChart.singleton_hasGroupoid (contDiffGroupoid ∞ (𝓡 3))
  IsManifold.mk' _ _ _

/-- The coincidence locus is a submanifold of `J^{(0,0)}(ℝ, ℝ)`, of codimension `1`, for every
smooth structure in which the chart induced from `ℝ⁴` is a diffeomorphism onto its image. -/
theorem isSmoothEmbedding_coincidencePair
    (c : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ZeroJetPair)
    (hm : IsManifold (𝓡 4) ∞ ZeroJetPair)
    (hχ : ContMDiff (𝓡 4) (𝓡 4) ∞ zeroJetPairChart)
    (hχs : ContMDiffOn (𝓡 4) (𝓡 4) ∞
      (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart).symm
      (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart).target) :
    IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair) := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun p => ?_⟩, IsEmbedding.subtypeVal⟩
  have hcod : isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart ∈
      IsManifold.maximalAtlas (𝓡 4) ∞ ZeroJetPair :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hχ.contMDiffOn hχs
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    ((spaceEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans pairModelEquiv)
    (chartAt (EuclideanSpace ℝ (Fin 3)) p)
    (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart)
    (mem_chart_source _ p) (by simp) (IsManifold.chart_mem_maximalAtlas p) hcod
  intro s hs
  have hs' : s ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).target := by simpa using hs
  have h := (chartAt (EuclideanSpace ℝ (Fin 3)) p).right_inv hs'
  have h' : spaceEquiv.symm (zeroJetPairCoord
      ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm s).1).1 = s := h
  have h2 : (zeroJetPairCoord ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm s).1).2 = 0 :=
    sub_eq_zero.2 ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm s).2
  have h3 : zeroJetPairCoord ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm s).1 =
      (spaceEquiv s, 0) := Prod.ext ((ContinuousLinearEquiv.symm_apply_eq _).1 h') h2
  simp only [OpenPartialHomeomorph.extend, ModelWithCorners.toPartialEquiv_coe,
    PartialEquiv.trans_apply, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
    id_eq, PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm,
    modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    Function.comp_apply, ContinuousLinearEquiv.trans_apply]
  change pairModelEquiv (zeroJetPairCoord ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm s).1) = _
  rw [h3]
  rfl

/-- The curve `r ↦ (a₂ + β r + (a₁ - a₂) e^{α r}, a₂ + β r; b + γ r, b + γ r)` of pairs of
`0`-jets with a common target point, through `(a₁, a₂; b, b)`: its two source points stay
distinct. -/
def coincidenceCurve (a₁ a₂ b α β γ : ℝ) (h : a₁ ≠ a₂) (r : ℝ) : ZeroJetPair :=
  zeroJetPairMk (a₂ + β * r + (a₁ - a₂) * Real.exp (α * r)) (a₂ + β * r) (b + γ * r) (b + γ * r)
    (by
      intro e
      have h0 : (a₁ - a₂) * Real.exp (α * r) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact h (sub_eq_zero.1 h0)
      · exact (Real.exp_pos _).ne' h0)

theorem zeroJetPairCoord_coincidenceCurve (a₁ a₂ b α β γ : ℝ) (h : a₁ ≠ a₂) (r : ℝ) :
    zeroJetPairCoord (coincidenceCurve a₁ a₂ b α β γ h r) =
      ((a₂ + β * r + (a₁ - a₂) * Real.exp (α * r), a₂ + β * r, b + γ * r), 0) := by
  simp [coincidenceCurve, zeroJetPairCoord_mk]

/-- The velocity at `0` of `r ↦ a₂ + β r + (a₁ - a₂) e^{α r}`. -/
theorem hasDerivAt_exp_line (a₁ a₂ α β : ℝ) :
    HasDerivAt (fun r : ℝ => a₂ + β * r + (a₁ - a₂) * Real.exp (α * r))
      (β + (a₁ - a₂) * α) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul β).const_add a₂).add
    ((((hasDerivAt_id' (0 : ℝ)).const_mul α).exp).const_mul (a₁ - a₂))
  exact h.congr_deriv (by simp)

/-- The velocity at `0` of `r ↦ a + β r`. -/
theorem hasDerivAt_line (a β : ℝ) : HasDerivAt (fun r : ℝ => a + β * r) β 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul β).const_add a

/-- Transversality to the coincidence locus at a pair of distinct points, for every smooth
structure on `J^{(0,0)}(ℝ, ℝ)` in which the coordinates are smooth and the curves with smooth
coordinates are smooth, and every submanifold structure on the locus. At a double point
`f x₁ = f x₂` the locus contains the curves through the pair that move the two source points and
the common value, with velocities spanning the kernel of the differential of the difference of
the target points; the multijet moves that difference at rate `f' x₁ u₁ - f' x₂ u₂`, not zero
for a suitable `u` when one of the derivatives is not zero. -/
theorem isTransverseOn_coincidencePair (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : ∀ x₁ x₂ : ℝ, x₁ ≠ x₂ → f x₁ = f x₂ → deriv f x₁ ≠ 0 ∨ deriv f x₂ ≠ 0)
    (c : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ZeroJetPair)
    (hcoord : ContMDiff (𝓡 4) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ zeroJetPairCoord)
    (hcurve : ∀ γ : ℝ → ZeroJetPair, ContDiff ℝ ∞ (zeroJetPairCoord ∘ γ) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ)
    (F : (Fin 2 → ℝ) → ZeroJetPair)
    (hF : ∀ y : Fin 2 ↪ ℝ, F y = multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f y)
    (x : Fin 2 ↪ ℝ)
    (hFx : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) F ⇑x)
    (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d))
      {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2})
    (hι : IsSmoothEmbedding (𝓡 d) (𝓡 4) ∞
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair)) :
    IsTransverseOn (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) (𝓡 d) F
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair)
      {⇑x} := by
  intro y hy p hp
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hp' : multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f x = p.1 := (hF x).symm.trans hp
  have hdbl : f (x 0) = f (x 1) := by
    have h := p.2
    rw [← hp'] at h
    exact h
  have hne : x 0 ≠ x 1 := fun h => absurd (x.injective h) (by decide)
  have hcp : zeroJetPairCoord p.1 = ((x 0, x 1, f (x 1)), 0) := by
    rw [← hp']
    change ((x 0, x 1, f (x 1)), f (x 0) - f (x 1)) = _
    rw [hdbl, sub_self]
  have hιd : MDifferentiableAt (𝓡 d) (𝓡 4)
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair) p :=
    (hι.contMDiff p).mdifferentiableAt (by simp)
  refine ⟨hFx, hιd, ?_⟩
  have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) zeroJetPairCoord p.1 :=
    (hcoord p.1).mdifferentiableAt (by simp)
  let Φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
    mfderiv (𝓡 4) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) zeroJetPairCoord p.1
  -- the velocities of the curves in the locus
  have hW : ∀ α β γ : ℝ, ∃ w ∈ (LinearMap.range (mfderiv (𝓡 d) (𝓡 4)
      (Subtype.val : {p : ZeroJetPair | (p.1 0).ends.2 = (p.1 1).ends.2} → ZeroJetPair) p :
      TangentSpace (𝓡 d) p →ₗ[ℝ] TangentSpace (𝓡 4) (Subtype.val p)) :
      Submodule ℝ (EuclideanSpace ℝ (Fin 4))),
      Φ w = ((β + (x 0 - x 1) * α, β, γ), 0) := by
    intro α β γ
    have hκc : ContDiff ℝ ∞ (zeroJetPairCoord ∘ coincidenceCurve (x 0) (x 1) (f (x 1)) α β γ hne) := by
      have e : zeroJetPairCoord ∘ coincidenceCurve (x 0) (x 1) (f (x 1)) α β γ hne =
          fun r : ℝ => ((x 1 + β * r + (x 0 - x 1) * Real.exp (α * r), x 1 + β * r,
            f (x 1) + γ * r), (0 : ℝ)) :=
        funext fun r => zeroJetPairCoord_coincidenceCurve _ _ _ _ _ _ hne r
      rw [e]
      fun_prop
    have hκ := hcurve _ hκc
    have hκ0 : coincidenceCurve (x 0) (x 1) (f (x 1)) α β γ hne 0 = p.1 :=
      zeroJetPairCoord_injective (by
        rw [zeroJetPairCoord_coincidenceCurve, hcp]
        simp)
    obtain ⟨u, hu⟩ := exists_mfderiv_subtype_val_eq hι hκ (fun r => rfl) p hκ0
    refine ⟨_, ⟨u, hu⟩, ?_⟩
    have h1 := mfderiv_apply_mfderiv_curve hκ0 hcd ((hκ 0).mdifferentiableAt (by simp))
    have h2 : HasDerivAt (zeroJetPairCoord ∘ coincidenceCurve (x 0) (x 1) (f (x 1)) α β γ hne)
        ((β + (x 0 - x 1) * α, β, γ), 0) 0 := by
      have e : zeroJetPairCoord ∘ coincidenceCurve (x 0) (x 1) (f (x 1)) α β γ hne =
          fun r : ℝ => ((x 1 + β * r + (x 0 - x 1) * Real.exp (α * r), x 1 + β * r,
            f (x 1) + γ * r), (0 : ℝ)) :=
        funext fun r => zeroJetPairCoord_coincidenceCurve _ _ _ _ _ _ hne r
      rw [e]
      exact ((hasDerivAt_exp_line (x 0) (x 1) α β).prodMk
        ((hasDerivAt_line (x 1) β).prodMk (hasDerivAt_line (f (x 1)) γ))).prodMk
          (hasDerivAt_const 0 0)
    exact h1.trans h2.deriv
  -- the velocities of the multijet
  have hM : ∀ α β : ℝ, ∃ w ∈ (LinearMap.range (mfderiv
      (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) F ⇑x :
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) ⇑x →ₗ[ℝ]
        TangentSpace (𝓡 4) (F ⇑x)) : Submodule ℝ (EuclideanSpace ℝ (Fin 4))),
      (Φ w).2 = deriv f (x 0) * (β + (x 0 - x 1) * α) - deriv f (x 1) * β := by
    intro α β
    let μ : ℝ → Fin 2 → ℝ := fun r =>
      ![x 1 + β * r + (x 0 - x 1) * Real.exp (α * r), x 1 + β * r]
    have hμinj : ∀ r, Function.Injective (μ r) := fun r i j hij => by
      have h0 : x 1 + β * r + (x 0 - x 1) * Real.exp (α * r) ≠ x 1 + β * r := by
        intro e
        have h0 : (x 0 - x 1) * Real.exp (α * r) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact hne (sub_eq_zero.1 h0)
        · exact (Real.exp_pos _).ne' h0
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h0 hij).elim | exact (h0 hij.symm).elim
    have hμ0 : μ 0 = ⇑x := by
      funext i
      fin_cases i <;> simp [μ]
    have hμs : ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) ∞ μ :=
      contMDiff_curve_pi_of_contDiff (contDiff_pi.2 fun i => by
        fin_cases i <;> simp [μ] <;> fun_prop)
    have hμd : MDifferentiableAt 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) μ 0 :=
      (hμs 0).mdifferentiableAt (by simp)
    have hFμ : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) F (μ 0) :=
      hμ0.symm ▸ hFx
    have c2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ))
      (I'' := 𝓡 4) (0 : ℝ) hFμ hμd
    rw [hμ0] at c2
    refine ⟨mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) F ⇑x
      (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) μ 0 (1 : ℝ)), ⟨_, rfl⟩, ?_⟩
    have hw : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (F ∘ μ) 0 (1 : ℝ) =
        mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) F ⇑x
          (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) μ 0 (1 : ℝ)) :=
      congrArg (fun M => M (1 : ℝ)) c2
    rw [← hw]
    have hFμ0 : (F ∘ μ) 0 = p.1 := by
      change F (μ 0) = p.1
      rw [hμ0]
      exact hp
    have h1 := mfderiv_apply_mfderiv_curve hFμ0 hcd (hFμ.comp 0 hμd)
    have e : zeroJetPairCoord ∘ (F ∘ μ) = fun r : ℝ =>
        ((x 1 + β * r + (x 0 - x 1) * Real.exp (α * r), x 1 + β * r, f (x 1 + β * r)),
          f (x 1 + β * r + (x 0 - x 1) * Real.exp (α * r)) - f (x 1 + β * r)) := by
      funext r
      have h := hF ⟨μ r, hμinj r⟩
      change zeroJetPairCoord (F (μ r)) = _
      rw [show F (μ r) = _ from h]
      rfl
    have hfd : ∀ a : ℝ, HasDerivAt f (deriv f a) a := fun a =>
      ((f.contMDiff.contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
    have e0 : x 1 + β * 0 + (x 0 - x 1) * Real.exp (α * 0) = x 0 := by simp
    have e1 : x 1 + β * 0 = x 1 := by simp
    have hz₁ := hasDerivAt_exp_line (x 0) (x 1) α β
    have hz₂ := hasDerivAt_line (x 1) β
    have hf₁ : HasDerivAt (fun r : ℝ => f (x 1 + β * r + (x 0 - x 1) * Real.exp (α * r)))
        (deriv f (x 0) * (β + (x 0 - x 1) * α)) 0 :=
      HasDerivAt.comp (0 : ℝ) (by rw [e0]; exact hfd (x 0)) hz₁
    have hf₂ : HasDerivAt (fun r : ℝ => f (x 1 + β * r)) (deriv f (x 1) * β) 0 :=
      HasDerivAt.comp (0 : ℝ) (by rw [e1]; exact hfd (x 1)) hz₂
    have h2 : HasDerivAt (zeroJetPairCoord ∘ (F ∘ μ))
        ((β + (x 0 - x 1) * α, β, deriv f (x 1) * β),
          deriv f (x 0) * (β + (x 0 - x 1) * α) - deriv f (x 1) * β) 0 := by
      rw [e]
      exact (hz₁.prodMk (hz₂.prodMk hf₂)).prodMk (hf₁.sub hf₂)
    have h3 : Φ (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (F ∘ μ) 0 (1 : ℝ)) =
        deriv (zeroJetPairCoord ∘ (F ∘ μ)) 0 := h1
    rw [h3, h2.deriv]
  -- the two families span
  obtain ⟨α₀, β₀, hm⟩ : ∃ α β : ℝ,
      deriv f (x 0) * (β + (x 0 - x 1) * α) - deriv f (x 1) * β ≠ 0 := by
    by_cases h0 : deriv f (x 0) = 0
    · have h1 : deriv f (x 1) ≠ 0 := (hf (x 0) (x 1) hne hdbl).resolve_left (not_not.2 h0)
      exact ⟨0, 1, by simpa [h0] using h1⟩
    · exact ⟨1, 0, by simpa using mul_ne_zero h0 (sub_ne_zero.2 hne)⟩
  obtain ⟨w₄, hw₄, hΦ₄⟩ := hM α₀ β₀
  apply eq_top_of_map_eq_top (V := (ℝ × ℝ × ℝ) × ℝ) (by simp)
    (Φ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (ℝ × ℝ × ℝ) × ℝ)
  refine eq_top_iff.2 fun t _ => ?_
  set m : ℝ := deriv f (x 0) * (β₀ + (x 0 - x 1) * α₀) - deriv f (x 1) * β₀ with hm_def
  have hx : x 0 - x 1 ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨w, hw, hΦw⟩ := hW
    ((t.1.1 - t.2 / m * (Φ w₄).1.1 - (t.1.2.1 - t.2 / m * (Φ w₄).1.2.1)) / (x 0 - x 1))
    (t.1.2.1 - t.2 / m * (Φ w₄).1.2.1) (t.1.2.2 - t.2 / m * (Φ w₄).1.2.2)
  refine ⟨(t.2 / m) • w₄ + w, Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ hw₄)) (Submodule.mem_sup_right hw), ?_⟩
  change Φ ((t.2 / m) • w₄ + w) = t
  rw [map_add, map_smul, hΦw]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simp
    field_simp
    ring
  · simp
  · simp
  · simp [hΦ₄]
    field_simp

open scoped Classical in
/-- **Two points: double points that cross.** A smooth map `f : ℝ → ℝ` such that at every double
point `f x₁ = f x₂`, `x₁ ≠ x₂`, one of the derivatives `f' x₁`, `f' x₂` is not zero is
multijet-transverse to the coincidence locus of `J^{(0,0)}(ℝ, ℝ)`, the pairs of `0`-jets at two
distinct points with a common target point, a submanifold of codimension `1` of every canonical
structure: at a double point the multijet `(x₁, x₂) ↦ (x₁, f x₁, x₂, f x₂)` moves the difference
of the target points at rate `f' x₁ u₁ - f' x₂ u₂`, and the locus is the zero set of that
difference.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_coincidenceLocus_of_deriv_ne_zero
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : ∀ x₁ x₂ : ℝ, x₁ ≠ x₂ → f x₁ = f x₂ → deriv f x₁ ≠ 0 ∨ deriv f x₂ ≠ 0) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0) f := by
  rw [coincidenceLocus_zeroJetPair]
  refine ⟨⟨4, exists_isTaylorMultijetStructure_zeroJetPair⟩, ?_⟩
  intro n t c hT
  have hM₁ := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) 4 n
    topTaylorZeroJetPair t chartedTaylorZeroJetPair c isTaylorMultijetStructure_zeroJetPair hT
  have hM₂ := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) n 4
    t topTaylorZeroJetPair c chartedTaylorZeroJetPair hT isTaylorMultijetStructure_zeroJetPair
  obtain rfl : n = 4 := le_antisymm
    (le_of_contMDiff_leftInverse t c topTaylorZeroJetPair chartedTaylorZeroJetPair id id hM₂ hM₁
      (fun _ => rfl) (zeroJetPairMk 0 1 0 0 zero_ne_one))
    (le_of_contMDiff_leftInverse topTaylorZeroJetPair chartedTaylorZeroJetPair t c id id hM₁ hM₂
      (fun _ => rfl) (zeroJetPairMk 0 1 0 0 zero_ne_one))
  have ht := topology_eq_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) 4 4
    topTaylorZeroJetPair t chartedTaylorZeroJetPair c isTaylorMultijetStructure_zeroJetPair hT
  subst ht
  have hman := hT.1
  have hcoord : ContMDiff (𝓡 4) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ zeroJetPairCoord :=
    contMDiff_comp_of_structures (𝓡 4) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) topTaylorZeroJetPair c
      topTaylorZeroJetPair chartedTaylorZeroJetPair inferInstance inferInstance id _
      contMDiff_zeroJetPairCoord hM₂
  have hχ : ContMDiff (𝓡 4) (𝓡 4) ∞ zeroJetPairChart :=
    contMDiff_comp_of_structures (𝓡 4) (𝓡 4) topTaylorZeroJetPair c topTaylorZeroJetPair
      chartedTaylorZeroJetPair inferInstance inferInstance id _ contMDiff_zeroJetPairChart hM₂
  have hχs : ContMDiffOn (𝓡 4) (𝓡 4) ∞
      (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart).symm
      (isOpenEmbedding_zeroJetPairChart.toOpenPartialHomeomorph zeroJetPairChart).target :=
    contMDiffOn_comp_of_structures (𝓡 4) (𝓡 4) inferInstance inferInstance topTaylorZeroJetPair
      chartedTaylorZeroJetPair topTaylorZeroJetPair c _ id _ hM₁
      contMDiffOn_zeroJetPairChart_symm
  have hcurve : ∀ γ : ℝ → ZeroJetPair, ContDiff ℝ ∞ (zeroJetPairCoord ∘ γ) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ := fun γ hγ =>
    contMDiff_comp_of_structures 𝓘(ℝ, ℝ) (𝓡 4) inferInstance inferInstance topTaylorZeroJetPair
      chartedTaylorZeroJetPair topTaylorZeroJetPair c _ id hM₁
      (contMDiff_zeroJetPair_of_coord hγ.contMDiff)
  refine ⟨⟨3, chartedCoincidencePair, isManifoldCoincidencePair,
    isSmoothEmbedding_coincidencePair c hman hχ hχs⟩, fun d cs _ hι x => ?_⟩
  let Fext : (Fin 2 → ℝ) → ZeroJetPair := fun y => if h : Function.Injective y then
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f ⟨y, h⟩
    else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f x
  have hFext : ∀ y : Fin 2 ↪ ℝ, Fext y =
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0) f y := fun y => dif_pos y.injective
  have hFx : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4) Fext ⇑x :=
    (contMDiffAt_comp_of_structures (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℝ)) (𝓡 4)
      inferInstance inferInstance topTaylorZeroJetPair chartedTaylorZeroJetPair
      topTaylorZeroJetPair c Fext id ⇑x hM₁
      (contMDiffAt_zeroJetPair_of_multijet f Fext hFext x)).mdifferentiableAt (by simp)
  exact isTransverseOn_coincidencePair f hf c hcoord hcurve Fext hFext x hFx d cs hι

/-- **Two points: the double points cross.** A smooth map `f : ℝ → ℝ` is multijet-transverse
to the coincidence locus of `J^{(0,0)}(ℝ, ℝ)` exactly when no two distinct critical points of `f`
have the same value: at every double point `f x₁ = f x₂`, `x₁ ≠ x₂`, one of `f' x₁`, `f' x₂` is
not zero. For two points and order `0` multijet transversality is the condition that the critical
values are distinct; it is not the avoidance of the locus.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_coincidenceLocus_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0) f ↔
      ∀ x₁ x₂ : ℝ, x₁ ≠ x₂ → f x₁ = f x₂ → deriv f x₁ ≠ 0 ∨ deriv f x₂ ≠ 0 := by
  refine ⟨fun h x₁ x₂ hne hdbl => ?_, isMultijetTransverse_coincidenceLocus_of_deriv_ne_zero f⟩
  by_contra hc
  exact not_isMultijetTransverse_coincidenceLocus_of_deriv_eq_zero f x₁ x₂ hne hdbl
    (not_not.1 fun h1 => hc (Or.inl h1)) (not_not.1 fun h2 => hc (Or.inr h2)) h

/-- **Two points: the parabola.** The map `x ↦ x²` is multijet-transverse to the coincidence
locus of `J^{(0,0)}(ℝ, ℝ)`, which its multijet meets: the double points are the pairs `(x, -x)`,
`x ≠ 0`, and there the slopes `2x`, `-2x` are not zero. Multijet transversality for two points is
not the avoidance of the stratum.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_coincidenceLocus_sq :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0)
      (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  (isMultijetTransverse_coincidenceLocus_iff _).2 fun x₁ x₂ hne hdbl => by
    have h : x₁ ^ 2 = x₂ ^ 2 := hdbl
    have hd : deriv (fun x : ℝ => x ^ 2) x₁ = 2 * x₁ := by simp
    refine Or.inl ?_
    change deriv (fun x : ℝ => x ^ 2) x₁ ≠ 0
    rw [hd]
    intro h0
    have hx₁ : x₁ = 0 := by linarith
    rw [hx₁] at h hne
    have hx₂ : x₂ = 0 := by
      have : x₂ ^ 2 = 0 := by rw [← h]; norm_num
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact hne hx₂.symm

/-- The multijet of `x ↦ x²` does meet the coincidence locus: `(1, -1)` is a double point. -/
theorem multijet_sq_mem_coincidenceLocus :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
      ⟨![1, -1], fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij <;> first | rfl | norm_num at hij⟩ ∈
      MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0 := by
  rw [coincidenceLocus_zeroJetPair]
  change (1 : ℝ) ^ 2 = (-1 : ℝ) ^ 2
  norm_num

/-- **Two points: no double point.** The identity of `ℝ` is multijet-transverse to the
coincidence locus of `J^{(0,0)}(ℝ, ℝ)`: it is injective, so its multijet misses the locus, a
submanifold of every canonical structure.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_coincidenceLocus_id :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0)
      ContMDiffMap.id :=
  (isMultijetTransverse_coincidenceLocus_iff _).2 fun _ _ hne hdbl => (hne hdbl).elim

/-- **Two points: inside the stratum.** A constant map `ℝ → ℝ` is not multijet-transverse to the
coincidence locus of `J^{(0,0)}(ℝ, ℝ)`: every pair of distinct points is a double point of a
constant map, so its multijet `(x₁, x₂) ↦ (x₁, c, x₂, c)` runs inside the locus.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_coincidenceLocus_const (c : ℝ) :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0)
      (ContMDiffMap.const c) :=
  not_isMultijetTransverse_coincidenceLocus_of_deriv_eq_zero _ 0 1 zero_ne_one rfl
    (deriv_const 0 c) (deriv_const 1 c)

/-- **Two points: two minima of the same height.** The map `x ↦ (x² - 1)²` is not
multijet-transverse to the coincidence locus of `J^{(0,0)}(ℝ, ℝ)`: its minima `-1` and `1` have
the same value `0`, a double point at which both slopes vanish.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_coincidenceLocus_sq_sub_one_sq :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 0)
      (MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ fun _ : Fin 2 => 0)
      (⟨fun x : ℝ => (x ^ 2 - 1) ^ 2,
        (((contDiff_id.pow 2).sub contDiff_const).pow 2).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  have hd : ∀ a : ℝ, deriv (fun x : ℝ => (x ^ 2 - 1) ^ 2) a = 2 * (a ^ 2 - 1) * (2 * a) :=
    fun a => by simp
  refine not_isMultijetTransverse_coincidenceLocus_of_deriv_eq_zero _ (-1) 1 (by norm_num)
    ?_ ?_ ?_
  · change ((-1 : ℝ) ^ 2 - 1) ^ 2 = ((1 : ℝ) ^ 2 - 1) ^ 2
    norm_num
  · change deriv (fun x : ℝ => (x ^ 2 - 1) ^ 2) (-1) = 0
    rw [hd]
    norm_num
  · change deriv (fun x : ℝ => (x ^ 2 - 1) ^ 2) 1 = 0
    rw [hd]
    norm_num

end CoincidencePair

/-- A `1`-jet of maps `ℝ → ℝ` lies in the corank-one stratum `S₁` exactly when its differential
vanishes: the critical jets. -/
theorem mem_thomBoardmanStratum_one_real (σ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    σ ∈ JetSpace.thomBoardmanStratum 1 ↔ JetSpace.differential le_rfl σ 1 = 0 := by
  simp only [JetSpace.thomBoardmanStratum, LinearMap.corankLocus, mem_ofPred_eq,
    Module.finrank_self, min_self]
  constructor
  · intro h
    have h0 : Module.finrank ℝ (LinearMap.range
        (JetSpace.differential le_rfl σ : ℝ →ₗ[ℝ] ℝ)) = 0 := by omega
    have hb := Submodule.finrank_eq_zero.1 h0
    have hm : (JetSpace.differential le_rfl σ : ℝ →ₗ[ℝ] ℝ) 1 ∈ LinearMap.range
        (JetSpace.differential le_rfl σ : ℝ →ₗ[ℝ] ℝ) := ⟨1, rfl⟩
    rw [hb] at hm
    exact hm
  · intro h
    have hz : (JetSpace.differential le_rfl σ : ℝ →ₗ[ℝ] ℝ) = 0 := by
      ext
      exact h
    rw [hz, LinearMap.range_zero, finrank_bot]

/-- The source point, the value and the derivative of the `1`-jet of `f : ℝ → ℝ`. -/
theorem oneJetLineEquiv_multijet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (y : Fin 1 ↪ ℝ) :
    oneJetLineEquiv (multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f y) =
      (y 0, f (y 0), deriv f (y 0)) :=
  Prod.ext rfl (Prod.ext rfl (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
    (differential_jet_one_real f (y 0))))

section TaylorOneMorse

attribute [local instance] topTaylorOneJetLine chartedTaylorOneJetLine
  isManifoldTaylorOneJetLine

/-- The chart `J^{(1)}(ℝ, ℝ) → ℝ³` is smooth for the structure transported from `ℝ³`. -/
theorem contMDiff_oneJetLineHomeomorph : ContMDiff (𝓡 3) (𝓡 3) ∞ oneJetLineHomeomorph := by
  have := contMDiffOn_chart (I := 𝓡 3) (n := ∞) (M := OneJetLine)
    (x := oneJetLineHomeomorph.symm 0)
  simp only [chartAt, ChartedSpace.chartAt] at this
  simpa [contMDiffOn_univ] using this

/-- The inverse chart `ℝ³ → J^{(1)}(ℝ, ℝ)` is smooth for the structure transported from `ℝ³`. -/
theorem contMDiff_oneJetLineHomeomorph_symm :
    ContMDiff (𝓡 3) (𝓡 3) ∞ oneJetLineHomeomorph.symm := by
  have := contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (M := OneJetLine)
    (x := oneJetLineHomeomorph.symm 0)
  simp only [chartAt, ChartedSpace.chartAt] at this
  simpa [contMDiffOn_univ] using this

/-- The source point, the target point and the derivative are smooth functions on
`J^{(1)}(ℝ, ℝ)` with the structure transported from `ℝ³`. -/
theorem contMDiff_oneJetLineEquiv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ oneJetLineEquiv := by
  have e : ⇑oneJetLineEquiv = spaceEquiv ∘ oneJetLineHomeomorph := by
    funext p
    exact (spaceEquiv.apply_symm_apply _).symm
  rw [e]
  exact spaceEquiv.contDiff.contMDiff.comp contMDiff_oneJetLineHomeomorph

/-- A map into `J^{(1)}(ℝ, ℝ)` whose source point, target point and derivative are smooth is
smooth for the structure transported from `ℝ³`. -/
theorem contMDiff_oneJetLine_of_coord {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*}
    [TopologicalSpace X] [ChartedSpace HX X] {γ : X → OneJetLine}
    (h : ContMDiff IX 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (oneJetLineEquiv ∘ γ)) :
    ContMDiff IX (𝓡 3) ∞ γ := by
  have e : γ = oneJetLineHomeomorph.symm ∘ (spaceEquiv.symm ∘ (oneJetLineEquiv ∘ γ)) := by
    funext y
    exact (oneJetLineHomeomorph.symm_apply_apply (γ y)).symm
  rw [e]
  exact contMDiff_oneJetLineHomeomorph_symm.comp (spaceEquiv.symm.contDiff.contMDiff.comp h)

/-- The `1`-jet `y ↦ j¹f(y)` of a smooth map `f : ℝ → ℝ` is smooth for the structure on
`J^{(1)}(ℝ, ℝ)` transported from `ℝ³`: its coordinates are `(y, f y, f' y)`. -/
theorem contMDiff_oneJetLine_of_multijet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (F : (Fin 1 → ℝ) → OneJetLine)
    (hF : ∀ y : Fin 1 ↪ ℝ, F y = multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f y) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F := by
  refine contMDiff_oneJetLine_of_coord ?_
  have e : ⇑oneJetLineEquiv ∘ F = fun y : Fin 1 → ℝ => (y 0, f (y 0), deriv f (y 0)) := by
    funext y
    have h := hF ⟨y, Function.injective_of_subsingleton y⟩
    change oneJetLineEquiv (F y) = _
    rw [show F y = _ from h, oneJetLineEquiv_multijet]
    rfl
  rw [e]
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  exact contMDiff_pi_of_contDiff (by fun_prop)

end TaylorOneMorse

/-- The critical jets of `J^{(1)}(ℝ, ℝ)`, the corank-one stratum `S₁`, in coordinates: the
derivative vanishes. -/
theorem thomBoardmanStratum_one_oneJetLine :
    {p : OneJetLine | p.1 0 ∈ JetSpace.thomBoardmanStratum 1} =
      {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} := by
  ext p
  exact mem_thomBoardmanStratum_one_real (p.1 0)

section TaylorOneDegenerate

attribute [local instance] topTaylorOneJetLine chartedTaylorOneJetLine
  isManifoldTaylorOneJetLine

/-- **Order one: a degenerate critical point.** A smooth map `f : ℝ → ℝ` with a degenerate
critical point `a` (`f' a = 0` and `f'' a = 0`) is not multijet-transverse to the stratum `S₁`
of the critical `1`-jets, a surface in the `3`-dimensional `J^{(1)}(ℝ, ℝ)`: at `a` the `1`-jet
`x ↦ (x, f x, f' x)` meets the surface `{(x, y, 0)}` with velocity `(1, 0, 0)` inside it.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_thomBoardmanStratum_one_of_deriv_deriv_eq_zero
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a : ℝ) (ha : deriv f a = 0)
    (ha' : deriv (deriv f) a = 0) :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1)
      {p : OneJetLine | p.1 0 ∈ JetSpace.thomBoardmanStratum 1} f := by
  rw [thomBoardmanStratum_one_oneJetLine]
  intro h
  obtain ⟨⟨d, cs, hman, hemb⟩, h2⟩ := h.2 3 topTaylorOneJetLine chartedTaylorOneJetLine
    isTaylorMultijetStructure_oneJetLine
  let x₀ : Fin 1 ↪ ℝ := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩
  let q₀ : OneJetLine := multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f x₀
  have hq₀c : oneJetLineEquiv q₀ = (a, f a, 0) := by
    rw [oneJetLineEquiv_multijet]
    exact Prod.ext rfl (Prod.ext rfl ha)
  have hq₀ : q₀ ∈ {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} := by
    change (oneJetLineEquiv q₀).2.2 = 0
    rw [hq₀c]
  obtain ⟨hF, hι, hspan⟩ := h2 d cs hman hemb x₀ x₀ rfl ⟨q₀, hq₀⟩
    (by simp only [dif_pos x₀.injective]; rfl)
  have hπ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : OneJetLine => (oneJetLineEquiv p).2.2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contMDiff.comp contMDiff_oneJetLineEquiv
  have hπd : ∀ q : OneJetLine, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun p : OneJetLine => (oneJetLineEquiv p).2.2) q :=
    fun q => (hπ q).mdifferentiableAt (by simp)
  -- the derivative vanishes on the stratum
  have h1 := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℝ))
    (⟨q₀, hq₀⟩ : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0}) (hπd q₀) hι
  have h1' : (fun p : OneJetLine => (oneJetLineEquiv p).2.2) ∘
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine) =
      fun _ => 0 :=
    funext fun s => s.2
  rw [h1', mfderiv_const] at h1
  -- the derivative is critical along the jet
  have h3 := mfderiv_comp (I := ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (I' := 𝓡 3)
    (I'' := 𝓘(ℝ, ℝ)) (⇑x₀) (hπd _) hF
  have h3' : (fun p : OneJetLine => (oneJetLineEquiv p).2.2) ∘
      (fun y : Fin 1 → ℝ => if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f x₀) =
      fun y : Fin 1 → ℝ => deriv f (y 0) := by
    funext y
    simp only [Function.comp_apply, dif_pos (Function.injective_of_subsingleton y)]
    rw [oneJetLineEquiv_multijet]
    rfl
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) a) a :=
    ((hf'.differentiable (by simp)).differentiableAt).hasDerivAt
  have hg : HasFDerivAt (fun y : Fin 1 → ℝ => deriv f (y 0))
      (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) ⇑x₀ := by
    have hp : HasFDerivAt (fun y : Fin 1 → ℝ => y 0)
        (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) ⇑x₀ := hasFDerivAt_apply 0 ⇑x₀
    have hdd' : HasDerivAt (deriv f) (deriv (deriv f) a) ((fun y : Fin 1 → ℝ => y 0) ⇑x₀) := hdd
    have e := hdd'.comp_hasFDerivAt (⇑x₀) hp
    rw [ha', zero_smul] at e
    exact e
  rw [h3', (hasMFDerivAt_pi_of_hasFDerivAt hg).mfderiv] at h3
  -- the derivative is not constant along a vertical line through the jet
  have hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun r : ℝ => oneJetLineEquiv.symm (a, f a, r)) := by
    refine contMDiff_oneJetLine_of_coord (ContDiff.contMDiff ?_)
    have e : ⇑oneJetLineEquiv ∘ (fun r : ℝ => oneJetLineEquiv.symm (a, f a, r)) =
        fun r : ℝ => (a, f a, r) := funext fun r => oneJetLineEquiv.apply_symm_apply _
    rw [e]
    fun_prop
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ)
    (hπd _) ((hκ 0).mdifferentiableAt (by simp))
  have h4' : (fun p : OneJetLine => (oneJetLineEquiv p).2.2) ∘
      (fun r : ℝ => oneJetLineEquiv.symm (a, f a, r)) = id := by
    funext r
    simp
  rw [h4', mfderiv_id] at h4
  have hκ0 : oneJetLineEquiv.symm (a, f a, (0 : ℝ)) = q₀ :=
    oneJetLineEquiv.symm_apply_eq.2 hq₀c.symm
  rw [hκ0] at h4
  -- conclude
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p : OneJetLine => (oneJetLineEquiv p).2.2) q₀
  let v : EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => oneJetLineEquiv.symm (a, f a, r)) 0 (1 : ℝ)
  have e1 : ∀ w, L (mfderiv (𝓡 d) (𝓡 3)
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine)
      ⟨q₀, hq₀⟩ w) = 0 :=
    fun w => (congrArg (fun M => M w) h1).symm
  have hFx : (if h : Function.Injective (⇑x₀) then
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f ⟨⇑x₀, h⟩
      else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f x₀) = q₀ :=
    dif_pos x₀.injective
  rw [hFx] at h3
  have e3 : ∀ w, L (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun y : Fin 1 → ℝ => (if h : Function.Injective y then
        multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f ⟨y, h⟩
        else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f x₀ : OneJetLine))
      (⇑x₀) w) = 0 := fun w => (congrArg (fun M => M w) h3).symm
  have e4 : L v = 1 := (congrArg (fun M => M (1 : ℝ)) h4).symm
  have hv : v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := Submodule.mem_top
  rw [← hspan] at hv
  obtain ⟨u₁, ⟨w₁, hw₁⟩, u₂, ⟨w₂, hw₂⟩, hsum⟩ := Submodule.mem_sup.1 hv
  have hu₁ : L u₁ = 0 := by rw [← hw₁]; exact e3 w₁
  have hu₂ : L u₂ = 0 := by rw [← hw₂]; exact e1 w₂
  have hsum' : L v = L u₁ + L u₂ := by rw [← hsum, L.map_add]
  rw [e4, hu₁, hu₂] at hsum'
  norm_num at hsum'

end TaylorOneDegenerate

section CriticalJet

attribute [local instance] topTaylorOneJetLine

/-- The chart of the stratum of the critical `1`-jets of `J^{(1)}(ℝ, ℝ)`: the source point and
the target point. -/
def criticalJetChart (q : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0}) :
    EuclideanSpace ℝ (Fin 2) :=
  planeEquiv.symm ((oneJetLineEquiv q.1).1, (oneJetLineEquiv q.1).2.1)

instance : Nonempty {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} :=
  ⟨⟨oneJetLineEquiv.symm (0, 0, 0), by simp⟩⟩

/-- The chart of the stratum of the critical `1`-jets is an open embedding, onto `ℝ²`. -/
theorem isOpenEmbedding_criticalJetChart : IsOpenEmbedding criticalJetChart := by
  have e : ⇑oneJetLineEquiv = spaceEquiv ∘ oneJetLineHomeomorph := by
    funext p
    exact (spaceEquiv.apply_symm_apply _).symm
  have h1 : IsInducing (oneJetLineEquiv ∘
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine)) := by
    rw [e]
    exact (spaceEquiv.toHomeomorph.isInducing.comp oneJetLineHomeomorph.isInducing).comp
      IsInducing.subtypeVal
  have h2 : oneJetLineEquiv ∘
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine) =
      (fun u : ℝ × ℝ => (u.1, u.2, (0 : ℝ))) ∘
        fun q => ((oneJetLineEquiv q.1).1, (oneJetLineEquiv q.1).2.1) :=
    funext fun q => Prod.ext rfl (Prod.ext rfl q.2)
  rw [h2] at h1
  have h3 : IsInducing fun u : ℝ × ℝ => (u.1, u.2, (0 : ℝ)) :=
    (Homeomorph.prodAssoc ℝ ℝ ℝ).isInducing.comp (isInducing_prodMkLeft (0 : ℝ))
  have h4 : IsInducing fun q : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} =>
      ((oneJetLineEquiv q.1).1, (oneJetLineEquiv q.1).2.1) := h3.of_comp_iff.1 h1
  have hinj : Function.Injective fun q : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} =>
      ((oneJetLineEquiv q.1).1, (oneJetLineEquiv q.1).2.1) := fun q q' h => by
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (oneJetLineEquiv.injective
      (Prod.ext h.1 (Prod.ext h.2 (q.2.trans q'.2.symm))))
  have hsurj : Function.Surjective fun q : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} =>
      ((oneJetLineEquiv q.1).1, (oneJetLineEquiv q.1).2.1) := fun u =>
    ⟨⟨oneJetLineEquiv.symm (u.1, u.2, 0), by simp⟩, by simp⟩
  refine ⟨⟨planeEquiv.symm.toHomeomorph.isInducing.comp h4,
    planeEquiv.symm.injective.comp hinj⟩, ?_⟩
  have hr : range criticalJetChart = univ := (planeEquiv.symm.surjective.comp hsurj).range_eq
  rw [hr]
  exact isOpen_univ

/-- The single chart of the stratum of the critical `1`-jets. -/
local instance chartedCriticalJet : ChartedSpace (EuclideanSpace ℝ (Fin 2))
    {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} :=
  isOpenEmbedding_criticalJetChart.singletonChartedSpace

/-- The stratum of the critical `1`-jets, with its single chart, is a smooth manifold of
dimension `2`. -/
local instance isManifoldCriticalJet :
    IsManifold (𝓡 2) ∞ {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} :=
  haveI := isOpenEmbedding_criticalJetChart.singleton_hasGroupoid (contDiffGroupoid ∞ (𝓡 2))
  IsManifold.mk' _ _ _

/-- The stratum of the critical `1`-jets is a submanifold of `J^{(1)}(ℝ, ℝ)`, of codimension `1`,
for every smooth structure in which the chart transported from `ℝ³` is a diffeomorphism. -/
theorem isSmoothEmbedding_criticalJet (c : ChartedSpace (EuclideanSpace ℝ (Fin 3)) OneJetLine)
    (hm : IsManifold (𝓡 3) ∞ OneJetLine)
    (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ oneJetLineHomeomorph)
    (hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ oneJetLineHomeomorph.symm) :
    IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine) := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun p => ?_⟩, IsEmbedding.subtypeVal⟩
  have hcod : oneJetLineHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ OneJetLine :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hχ.contMDiffOn hχs.contMDiffOn
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (((planeEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)).trans spaceEquiv.symm)
    (chartAt (EuclideanSpace ℝ (Fin 2)) p) oneJetLineHomeomorph.toOpenPartialHomeomorph
    (mem_chart_source _ p) (by simp) (IsManifold.chart_mem_maximalAtlas p) hcod
  intro s hs
  have hs' : s ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).target := by simpa using hs
  have h := (chartAt (EuclideanSpace ℝ (Fin 2)) p).right_inv hs'
  have h' : planeEquiv.symm
      ((oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1).1,
        (oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1).2.1) = s := h
  have h2 : (oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1).2.2 = 0 :=
    ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).2
  have h3 := (ContinuousLinearEquiv.symm_apply_eq _).1 h'
  have h4 : oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1 =
      ((planeEquiv s).1, (planeEquiv s).2, 0) :=
    Prod.ext (show (oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1).1 =
        (planeEquiv s).1 from congrArg Prod.fst h3)
      (Prod.ext (show (oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1).2.1 =
        (planeEquiv s).2 from congrArg Prod.snd h3) h2)
  simp only [OpenPartialHomeomorph.extend, ModelWithCorners.toPartialEquiv_coe,
    PartialEquiv.trans_apply, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
    id_eq, PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe_symm,
    modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    Function.comp_apply, ContinuousLinearEquiv.trans_apply]
  change spaceEquiv.symm (oneJetLineEquiv ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm s).1) = _
  rw [h4]
  rfl

/-- Transversality to the stratum of the critical `1`-jets at a point, for every smooth structure
on `J^{(1)}(ℝ, ℝ)` in which the coordinates are smooth and the curves with smooth coordinates are
smooth, and every submanifold structure on the stratum. At a critical point `a` of `f` the
stratum contains the curves `r ↦ (a + α r, f a + β r, 0)`, the `1`-jet is the curve
`r ↦ (a + r, f (a + r), f' (a + r))` with velocity `(1, 0, f'' a)`, and the three velocities span
when `f'' a ≠ 0`. -/
theorem isTransverseOn_criticalJet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : ∀ a, deriv f a = 0 → deriv (deriv f) a ≠ 0)
    (c : ChartedSpace (EuclideanSpace ℝ (Fin 3)) OneJetLine)
    (hcoord : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ oneJetLineEquiv)
    (hcurve : ∀ γ : ℝ → OneJetLine, ContDiff ℝ ∞ (oneJetLineEquiv ∘ γ) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (F : (Fin 1 → ℝ) → OneJetLine)
    (hF : ∀ y : Fin 1 ↪ ℝ, F y = multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f y)
    (x : Fin 1 ↪ ℝ)
    (hFx : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) F ⇑x)
    (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d))
      {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0})
    (hι : IsSmoothEmbedding (𝓡 d) (𝓡 3) ∞
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine)) :
    IsTransverseOn (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) (𝓡 d) F
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine) {⇑x} := by
  intro y hy p hp
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hp' : multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f x = p.1 := (hF x).symm.trans hp
  have hcrit : deriv f (x 0) = 0 := by
    have h : (oneJetLineEquiv p.1).2.2 = 0 := p.2
    rw [← hp', oneJetLineEquiv_multijet] at h
    exact h
  have hcp : oneJetLineEquiv p.1 = (x 0, f (x 0), 0) := by
    rw [← hp', oneJetLineEquiv_multijet, hcrit]
  have hιd : MDifferentiableAt (𝓡 d) (𝓡 3)
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine) p :=
    (hι.contMDiff p).mdifferentiableAt (by simp)
  refine ⟨hFx, hιd, ?_⟩
  have hcd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) oneJetLineEquiv p.1 :=
    (hcoord p.1).mdifferentiableAt (by simp)
  let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) oneJetLineEquiv p.1
  -- the velocities of the curves in the stratum
  have hW : ∀ α β : ℝ, ∃ w ∈ (LinearMap.range (mfderiv (𝓡 d) (𝓡 3)
      (Subtype.val : {p : OneJetLine | (oneJetLineEquiv p).2.2 = 0} → OneJetLine) p :
      TangentSpace (𝓡 d) p →ₗ[ℝ] TangentSpace (𝓡 3) (Subtype.val p)) :
      Submodule ℝ (EuclideanSpace ℝ (Fin 3))), Φ w = (α, β, 0) := by
    intro α β
    have e : ⇑oneJetLineEquiv ∘ (fun r : ℝ =>
        oneJetLineEquiv.symm (x 0 + α * r, f (x 0) + β * r, 0)) =
        fun r : ℝ => (x 0 + α * r, f (x 0) + β * r, (0 : ℝ)) :=
      funext fun r => oneJetLineEquiv.apply_symm_apply _
    have hκ := hcurve (fun r : ℝ => oneJetLineEquiv.symm (x 0 + α * r, f (x 0) + β * r, 0))
      (by rw [e]; fun_prop)
    have hκ0 : oneJetLineEquiv.symm (x 0 + α * 0, f (x 0) + β * 0, (0 : ℝ)) = p.1 :=
      oneJetLineEquiv.symm_apply_eq.2 (by rw [hcp]; simp)
    obtain ⟨u, hu⟩ := exists_mfderiv_subtype_val_eq hι hκ
      (fun r => by
        change (oneJetLineEquiv (oneJetLineEquiv.symm (x 0 + α * r, f (x 0) + β * r, 0))).2.2 = 0
        rw [Equiv.apply_symm_apply]) p hκ0
    refine ⟨_, ⟨u, hu⟩, ?_⟩
    have h1 := mfderiv_apply_mfderiv_curve hκ0 hcd ((hκ 0).mdifferentiableAt (by simp))
    have h2 : HasDerivAt (⇑oneJetLineEquiv ∘ (fun r : ℝ =>
        oneJetLineEquiv.symm (x 0 + α * r, f (x 0) + β * r, 0))) (α, β, 0) 0 := by
      rw [e]
      exact (hasDerivAt_line (x 0) α).prodMk
        ((hasDerivAt_line (f (x 0)) β).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    exact h1.trans h2.deriv
  -- the velocity of the jet
  have hM : ∃ w ∈ (LinearMap.range (mfderiv
      (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) F ⇑x :
      TangentSpace (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) ⇑x →ₗ[ℝ]
        TangentSpace (𝓡 3) (F ⇑x)) : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      (Φ w).2.2 = deriv (deriv f) (x 0) := by
    let μ : ℝ → Fin 1 → ℝ := fun r => fun _ : Fin 1 => x 0 + r
    have hμ0 : μ 0 = ⇑x := funext fun i => by
      rw [Subsingleton.elim i 0]
      exact add_zero _
    have hμd : MDifferentiableAt 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) μ 0 :=
      (contMDiff_pi_fin_one_const_add (x 0) 0).mdifferentiableAt (by simp)
    have hFμ : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) F (μ 0) :=
      hμ0.symm ▸ hFx
    have c2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ))
      (I'' := 𝓡 3) (0 : ℝ) hFμ hμd
    rw [hμ0] at c2
    refine ⟨mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) F ⇑x
      (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) μ 0 (1 : ℝ)), ⟨_, rfl⟩, ?_⟩
    have hw : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F ∘ μ) 0 (1 : ℝ) =
        mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) F ⇑x
          (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) μ 0 (1 : ℝ)) :=
      congrArg (fun M => M (1 : ℝ)) c2
    rw [← hw]
    have hFμ0 : (F ∘ μ) 0 = p.1 := by
      change F (μ 0) = p.1
      rw [hμ0]
      exact hp
    have h1 := mfderiv_apply_mfderiv_curve hFμ0 hcd (hFμ.comp 0 hμd)
    have e : ⇑oneJetLineEquiv ∘ (F ∘ μ) = fun r : ℝ =>
        (x 0 + r, f (x 0 + r), deriv f (x 0 + r)) := by
      funext r
      have h := hF ⟨μ r, Function.injective_of_subsingleton _⟩
      change oneJetLineEquiv (F (μ r)) = _
      rw [show F (μ r) = _ from h, oneJetLineEquiv_multijet]
      rfl
    have hc : ContDiff ℝ ∞ f := f.contMDiff.contDiff
    have hc' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hc).2
    have hz : HasDerivAt (fun r : ℝ => x 0 + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
    have hf₁ : HasDerivAt (fun r : ℝ => f (x 0 + r)) (deriv f (x 0) * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) (by
        rw [add_zero]
        exact ((hc.differentiable (by simp)).differentiableAt).hasDerivAt) hz
    have hd₂ : HasDerivAt (deriv f) (deriv (deriv f) (x 0)) ((fun r : ℝ => x 0 + r) 0) := by
      change HasDerivAt (deriv f) (deriv (deriv f) (x 0)) (x 0 + 0)
      rw [add_zero]
      exact ((hc'.differentiable (by simp)).differentiableAt).hasDerivAt
    have hf₂ := hd₂.comp (0 : ℝ) hz
    have h2 : HasDerivAt (⇑oneJetLineEquiv ∘ (F ∘ μ))
        (1, deriv f (x 0) * 1, deriv (deriv f) (x 0) * 1) 0 := by
      rw [e]
      exact hz.prodMk (hf₁.prodMk hf₂)
    have h3 : Φ (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F ∘ μ) 0 (1 : ℝ)) =
        deriv (⇑oneJetLineEquiv ∘ (F ∘ μ)) 0 := h1
    rw [h3, h2.deriv]
    simp
  -- the velocities span
  have hm : deriv (deriv f) (x 0) ≠ 0 := hf (x 0) hcrit
  obtain ⟨w₄, hw₄, hΦ₄⟩ := hM
  apply eq_top_of_map_eq_top (V := ℝ × ℝ × ℝ) (by simp)
    (Φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ × ℝ)
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨w, hw, hΦw⟩ := hW (t.1 - t.2.2 / deriv (deriv f) (x 0) * (Φ w₄).1)
    (t.2.1 - t.2.2 / deriv (deriv f) (x 0) * (Φ w₄).2.1)
  refine ⟨(t.2.2 / deriv (deriv f) (x 0)) • w₄ + w, Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ hw₄)) (Submodule.mem_sup_right hw), ?_⟩
  change Φ ((t.2.2 / deriv (deriv f) (x 0)) • w₄ + w) = t
  rw [map_add, map_smul, hΦw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp [hΦ₄]
    field_simp

open scoped Classical in
/-- **Order one: nondegenerate critical points.** A smooth map `f : ℝ → ℝ` all of whose critical
points are nondegenerate (`f'' a ≠ 0` wherever `f' a = 0`) is multijet-transverse to the stratum
`S₁` of the critical `1`-jets, a surface in the `3`-dimensional `J^{(1)}(ℝ, ℝ)` and a
submanifold of codimension `1` of every canonical structure: at a critical point the `1`-jet
`x ↦ (x, f x, f' x)` crosses the surface `{(x, y, 0)}` with velocity `(1, 0, f'' a)`.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_thomBoardmanStratum_one_of_deriv_deriv_ne_zero
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : ∀ a, deriv f a = 0 → deriv (deriv f) a ≠ 0) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1)
      {p : OneJetLine | p.1 0 ∈ JetSpace.thomBoardmanStratum 1} f := by
  rw [thomBoardmanStratum_one_oneJetLine]
  refine ⟨⟨3, exists_isTaylorMultijetStructure_oneJetLine⟩, ?_⟩
  intro n t c hT
  have hM₁ := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) 3 n
    topTaylorOneJetLine t chartedTaylorOneJetLine c isTaylorMultijetStructure_oneJetLine hT
  have hM₂ := contMDiff_id_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) n 3
    t topTaylorOneJetLine c chartedTaylorOneJetLine hT isTaylorMultijetStructure_oneJetLine
  obtain rfl : n = 3 := le_antisymm
    (le_of_contMDiff_leftInverse t c topTaylorOneJetLine chartedTaylorOneJetLine id id hM₂ hM₁
      (fun _ => rfl) (oneJetLineEquiv.symm (0, 0, 0)))
    (le_of_contMDiff_leftInverse topTaylorOneJetLine chartedTaylorOneJetLine t c id id hM₁ hM₂
      (fun _ => rfl) (oneJetLineEquiv.symm (0, 0, 0)))
  have ht := topology_eq_of_isTaylorMultijetStructure 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) 3 3
    topTaylorOneJetLine t chartedTaylorOneJetLine c isTaylorMultijetStructure_oneJetLine hT
  subst ht
  have hman := hT.1
  have hcoord : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ oneJetLineEquiv :=
    contMDiff_comp_of_structures (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) topTaylorOneJetLine c
      topTaylorOneJetLine chartedTaylorOneJetLine inferInstance inferInstance id _
      contMDiff_oneJetLineEquiv hM₂
  have hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ oneJetLineHomeomorph :=
    contMDiff_comp_of_structures (𝓡 3) (𝓡 3) topTaylorOneJetLine c topTaylorOneJetLine
      chartedTaylorOneJetLine inferInstance inferInstance id _ contMDiff_oneJetLineHomeomorph hM₂
  have hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ oneJetLineHomeomorph.symm :=
    contMDiff_comp_of_structures (𝓡 3) (𝓡 3) inferInstance inferInstance topTaylorOneJetLine
      chartedTaylorOneJetLine topTaylorOneJetLine c _ id hM₁
      contMDiff_oneJetLineHomeomorph_symm
  have hcurve : ∀ γ : ℝ → OneJetLine, ContDiff ℝ ∞ (oneJetLineEquiv ∘ γ) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := fun γ hγ =>
    contMDiff_comp_of_structures 𝓘(ℝ, ℝ) (𝓡 3) inferInstance inferInstance topTaylorOneJetLine
      chartedTaylorOneJetLine topTaylorOneJetLine c _ id hM₁
      (contMDiff_oneJetLine_of_coord hγ.contMDiff)
  refine ⟨⟨2, chartedCriticalJet, isManifoldCriticalJet,
    isSmoothEmbedding_criticalJet c hman hχ hχs⟩, fun d cs _ hι x => ?_⟩
  let Fext : (Fin 1 → ℝ) → OneJetLine := fun y => if h : Function.Injective y then
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f ⟨y, h⟩
    else multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f x
  have hFext : ∀ y : Fin 1 ↪ ℝ, Fext y =
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1) f y := fun y => dif_pos y.injective
  have hFx : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℝ)) (𝓡 3) Fext ⇑x :=
    ((contMDiff_comp_of_pi_fin_one topTaylorOneJetLine chartedTaylorOneJetLine
      topTaylorOneJetLine c Fext id hM₁
      (contMDiff_oneJetLine_of_multijet f Fext hFext)) ⇑x).mdifferentiableAt (by simp)
  exact isTransverseOn_criticalJet f hf c hcoord hcurve Fext hFext x hFx d cs hι

/-- **Order one: Morse functions.** A smooth map `f : ℝ → ℝ` is multijet-transverse to the
stratum `S₁` of the critical `1`-jets of `J^{(1)}(ℝ, ℝ)` exactly when all its critical points are
nondegenerate: `f'' a ≠ 0` wherever `f' a = 0`. For one point and order `1`, `j¹f ⋔ S₁` says that
`f` is a Morse function.
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_thomBoardmanStratum_one_iff
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1)
      {p : OneJetLine | p.1 0 ∈ JetSpace.thomBoardmanStratum 1} f ↔
      ∀ a, deriv f a = 0 → deriv (deriv f) a ≠ 0 :=
  ⟨fun h a ha ha' =>
    not_isMultijetTransverse_thomBoardmanStratum_one_of_deriv_deriv_eq_zero f a ha ha' h,
    isMultijetTransverse_thomBoardmanStratum_one_of_deriv_deriv_ne_zero f⟩

/-- **Order one: a fold.** The map `x ↦ x²` is multijet-transverse to the stratum `S₁` of the
critical `1`-jets, which its `1`-jet meets at the origin: the critical point `0` is nondegenerate
(`f'' = 2`).
Catalogue: qt-def-multijet-transversality. -/
theorem isMultijetTransverse_thomBoardmanStratum_one_sq :
    IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1)
      {p : OneJetLine | p.1 0 ∈ JetSpace.thomBoardmanStratum 1}
      (⟨fun x : ℝ => x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  (isMultijetTransverse_thomBoardmanStratum_one_iff _).2 fun a _ => by
    have h1 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
      funext x
      simp
    change deriv (deriv (fun x : ℝ => x ^ 2)) a ≠ 0
    rw [h1]
    simp

/-- **Order one: a degenerate critical point.** The map `x ↦ x³` is not multijet-transverse to
the stratum `S₁` of the critical `1`-jets: its critical point `0` is degenerate, and there the
`1`-jet `x ↦ (x, x³, 3x²)` touches the surface `{(x, y, 0)}`.
Catalogue: qt-def-multijet-transversality. -/
theorem not_isMultijetTransverse_thomBoardmanStratum_one_cube :
    ¬ IsMultijetTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 1 => 1)
      {p : OneJetLine | p.1 0 ∈ JetSpace.thomBoardmanStratum 1}
      (⟨fun x : ℝ => x ^ 3, (contDiff_id.pow 3).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  have h1 : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
    funext x
    simp
  refine not_isMultijetTransverse_thomBoardmanStratum_one_of_deriv_deriv_eq_zero _ 0 ?_ ?_
  · change deriv (fun x : ℝ => x ^ 3) 0 = 0
    rw [h1]
    simp
  · change deriv (deriv (fun x : ℝ => x ^ 3)) 0 = 0
    rw [h1]
    simp

end CriticalJet

section Existence

variable [T2Space M] [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless]

/-- Between Hausdorff manifolds without boundary on finite-dimensional models every multijet space
has a canonical structure: the charts given by the Taylor coordinates form a smooth atlas. Its
dimension is that of the tuples of a point and symmetric multilinear maps.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem exists_isTaylorMultijetStructure {s : ℕ} (k : Fin s → ℕ) :
    ∃ (_ : TopologicalSpace (MultijetSpace I I' M N k))
      (_ : ChartedSpace (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ ((i : Fin s) → JetSpace.Model E E' (k i)))))
        (MultijetSpace I I' M N k)),
      IsTaylorMultijetStructure I I' M N k
        (Module.finrank ℝ ((i : Fin s) → JetSpace.Model E E' (k i))) := by
  refine ⟨MultijetSpace.instTopologicalSpace I I' k, MultijetSpace.taylorChartedSpace I I' k, ?_⟩
  let : ChartedSpace (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ ((i : Fin s) → JetSpace.Model E E' (k i)))))
      (MultijetSpace I I' M N k) := MultijetSpace.taylorChartedSpace I I' (M := M) (N := N) k
  refine ⟨MultijetSpace.isManifold_taylorChartedSpace I I' k, fun φ ψ hφ hψ => ?_⟩
  rcases isEmpty_or_nonempty (MultijetSpace I I' M N k) with he | hne
  · refine ⟨⊥, Set.ext fun p => isEmptyElim p, fun p => isEmptyElim p.1, fun p => isEmptyElim p.1,
      ⟨PUnit, inferInstance, inferInstance, fun p => isEmptyElim p.1⟩,
      Topology.IsEmbedding.of_subsingleton _⟩
  have hsrc := MultijetSpace.taylorChart_source I I' k hne
    (fun i => IsManifold.subset_maximalAtlas (hφ i)) (fun i => IsManifold.subset_maximalAtlas (hψ i))
  exact ⟨⟨_, OpenPartialHomeomorph.open_source _⟩, hsrc, _,
    fun p f hf => (MultijetSpace.taylor_eq_toFullPi I I' k hφ hψ p.1
      ((Set.ext_iff.1 hsrc p.1).1 p.2) f hf).symm,
    MultijetSpace.isSmoothEmbedding_taylor I I' k hne hφ hψ⟩

/-- The Taylor coordinate maps of every canonical structure are onto open sets of the symmetric
model: over any chart data the image is the image of an open set of the tuples of a point and
symmetric multilinear maps, the symmetry forgotten.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem exists_isOpen_range_of_isTaylorMultijetStructure {s : ℕ} (k : Fin s → ℕ) (n : ℕ)
    (t : TopologicalSpace (MultijetSpace I I' M N k))
    (c : @ChartedSpace (EuclideanSpace ℝ (Fin n)) _ (MultijetSpace I I' M N k) t)
    (h : letI := t; letI := c; IsTaylorMultijetStructure I I' M N k n)
    (φ : Fin s → OpenPartialHomeomorph M H) (ψ : Fin s → OpenPartialHomeomorph N H')
    (hφ : ∀ i, φ i ∈ atlas H M) (hψ : ∀ i, ψ i ∈ atlas H' N) :
    letI := t; letI := c
    ∃ (U : TopologicalSpace.Opens (MultijetSpace I I' M N k)) (τ : U → (i : Fin s) → E ×
        ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E'))
      (O : Set ((i : Fin s) → JetSpace.Model E E' (k i))),
      (U : Set (MultijetSpace I I' M N k)) = {p | ∀ i,
        (p.1 i).ends.1 ∈ (φ i).source ∧ (p.1 i).ends.2 ∈ (ψ i).source} ∧
      IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, (i : Fin s) → E ×
        ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E')) ∞ τ ∧
      IsOpen O ∧ range τ =
        (fun (q : (i : Fin s) → JetSpace.Model E E' (k i)) i => ((q i).1, fun m => ((q i).2 m).1)) ''
          O := by
  obtain ⟨U, hU, τ, hτ, e⟩ := h.2 φ ψ hφ hψ
  obtain ⟨O, hO, hr⟩ := MultijetSpace.exists_isOpen_range_coord I I' k hφ hψ (M := M) (N := N)
  refine ⟨U, τ, O, hU, e, hO, Eq.trans ?_ hr⟩
  choose f hf using fun (x : MultijetSpace I I' M N k) (i : Fin s) =>
    exists_jet_eq_of_ends I I' (x.1 i)
  have key : ∀ p : U, τ p = JetSpace.Model.toFullPi k
      fun i => JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1.1 i) := fun p =>
    (hτ p (f p.1) (hf p.1)).trans
      (MultijetSpace.taylor_eq_toFullPi I I' k hφ hψ p.1 ((Set.ext_iff.1 hU p.1).1 p.2) _ (hf p.1))
  ext x
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1, (Set.ext_iff.1 hU p.1).1 p.2, (key p).symm.trans hp⟩,
    fun ⟨p, hp, hx⟩ => ⟨⟨p, (Set.ext_iff.1 hU p).2 hp⟩, (key _).trans hx⟩⟩

/-- A canonical structure on a nonempty multijet space has the dimension of the symmetric model,
not that of all tuples of multilinear maps.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem eq_finrank_of_isTaylorMultijetStructure {s : ℕ} (k : Fin s → ℕ) (n : ℕ)
    (t : TopologicalSpace (MultijetSpace I I' M N k))
    (c : @ChartedSpace (EuclideanSpace ℝ (Fin n)) _ (MultijetSpace I I' M N k) t)
    (h : letI := t; letI := c; IsTaylorMultijetStructure I I' M N k n)
    (p : MultijetSpace I I' M N k) :
    n = Module.finrank ℝ ((i : Fin s) → JetSpace.Model E E' (k i)) := by
  obtain ⟨t', c', h'⟩ := exists_isTaylorMultijetStructure I I' (M := M) (N := N) k
  have a := contMDiff_id_of_isTaylorMultijetStructure I I' k _ _ t t' c c' h h'
  have b := contMDiff_id_of_isTaylorMultijetStructure I I' k _ _ t' t c' c h' h
  exact le_antisymm (le_of_contMDiff_leftInverse t c t' c' id id a b (fun _ => rfl) p)
    (le_of_contMDiff_leftInverse t' c' t c id id b a (fun _ => rfl) p)

end Existence

/-- The `2`-jets of functions of two variables have a canonical structure. Here the multilinear
maps are not all symmetric.
Catalogue: qt-def-canonical-smooth-structure-on-the-multijet-space. -/
theorem exists_isTaylorMultijetStructure_plane :
    ∃ (n : ℕ) (_ : TopologicalSpace (MultijetSpace 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) (Fin 2 → ℝ) ℝ
        fun _ : Fin 1 => 2))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (Fin 2 → ℝ) ℝ fun _ : Fin 1 => 2)),
      IsTaylorMultijetStructure 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) (Fin 2 → ℝ) ℝ (fun _ : Fin 1 => 2) n := by
  obtain ⟨t, c, h⟩ := exists_isTaylorMultijetStructure 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
    (M := Fin 2 → ℝ) (N := ℝ) (fun _ : Fin 1 => 2)
  exact ⟨_, t, c, h⟩

end Manifold
