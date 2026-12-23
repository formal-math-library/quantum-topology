/-
Topological models of a complex are models of its smooth strata.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothStrata
import Canon.Lemmas.OrientedStratified.Proofs.OpenSmoothing

/-!
# Topological and smooth models

A stratified manifold of dimension at most three that is an open part of a complex has around a
point each neighbourhood that is an open part of the complex there, also with its smooth structure.
So a manifold with smooth strata is decorated by adjacency maps as soon as the complex has around
its points the neighbourhoods that they allow.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.isModelledAt`
* `DefectTQFT.StratifiedComplex.IsOpenPart.isLabelledAt_closedModels`,
  `DefectTQFT.StratifiedComplex.IsOpenPart.isLabelledAt_bordModels`
-/

open Set Filter Topology SignedModel OrientedStratified
open OrientedStratified.Stratification (mem_interiorPoints_fullSpace)

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

namespace IsOpenPart

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
  {C : ∀ j, Set (Fin j → ℝ)} {X : Type} [TopologicalSpace X] {S : Stratification C d X}
  {l : X → Σ i, L i} {f : X → P.Space}

/-- A model that is an open part of the complex is a model of the manifold with smooth strata. -/
theorem isLabelledAt (h : P.IsOpenPart S l f) (hd : d + c = n) (h3 : d ≤ 3) (hS : ∀ x, S.NeatAt x)
    {N : Set (Stratification C d (Euc d) × (Euc d → Σ i, L i))} {T} (hT : T ∈ N)
    {g : Euc d → P.Space} (hg : P.IsOpenPart T.1 T.2 g) (hgf : range g ⊆ f '' S.interior)
    (hTi : ∀ y, y ∈ T.1.interior) (hp : ∀ y, T.1.IsProductAt y)
    (hl : ∀ j, IsLocallyConstant fun y : T.1.stratum j => T.2 y) {x : X} (hx : f x ∈ range g) :
    S.IsLabelledAt N l x := by
  choose φ hφi hφ using fun y => hgf ⟨y, rfl⟩
  have hφo : IsOpenEmbedding φ := .of_comp _ h.isOpenEmbedding (by
    simpa [Function.comp_def, hφ] using hg.isOpenEmbedding)
  have hlφ : ∀ y, l (φ y) = T.2 y := fun y => Option.some_inj.1 (by
    rw [← h.labelAt_eq, hφ, hg.labelAt_eq])
  have hi : ∀ y, y ∈ T.1.interior ↔ φ y ∈ S.interior := fun y => iff_of_true (hTi y) (hφi y)
  obtain ⟨k, hk, hkr, hki⟩ := Stratification.exists_isOrientedIsoAt_of_isTopIsoAt h3 hφo
    (hg.isIsoAt hd h hφ hi) (hg.isTopIsoAt h hφ
      (fun y j hy => iff_of_true (hp y j hy).1 (hTi y)) hS hi) hp hTi (k := l) fun j => by
        simpa only [hlφ] using hl j
  obtain ⟨y, hy⟩ := hx
  exact ⟨T, hT, k, hk, hkr ▸ ⟨y, h.isOpenEmbedding.injective ((hφ y).trans hy)⟩, fun y =>
    ⟨(hki y).1, (hki y).2.trans (hlφ y)⟩⟩

end IsOpenPart

section Models

variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem neatAt_fullSpace (S : Stratification fullSpace n X) (x : X) : S.NeatAt x := fun _ _ =>
  iff_of_true (mem_interiorPoints_fullSpace _ _) (mem_interiorPoints_fullSpace _ _)

theorem isProductAt_of_mem_models {L : Fin (n + 1) → Type u} {F : (adjacencyLevel n).Maps L}
    {T : Decorated fullSpace L (Euc n)} (hT : T ∈ (adjacencyLevel n).models F) (y : Euc n) :
    T.IsProductAt y := fun _ hy =>
  ⟨mem_interiorPoints_fullSpace _ _, isProductFiltrationAt_of_mem_models hT y _ hy⟩

/-- A manifold without boundary read as one with boundary is a product along its strata where it is
one. -/
theorem isProductAt_toHalf {S : Stratification fullSpace n X} {x : X} (h : S.IsProductAt x) :
    S.toHalf.IsProductAt x := fun j hx => by
  obtain ⟨e, he, hxe⟩ := (S.strataAtlas j).exists_mem_source ⟨x, hx⟩
  exact ⟨⟨_, MaximalAtlas.trans_mem_push _ _ (interiorChange_source j)
    (Stratification.toHalf_mem_smoothGroupoid j) he,
    ⟨hxe, interiorChange_source j ▸ mem_univ (e ⟨x, hx⟩)⟩,
    (isSmoothChangeAt_interiorChange j (e ⟨x, hx⟩)).1.1 (by simp [fullSpace])⟩, (h j hx).2⟩

namespace IsOpenPart

/-- A decorated manifold of dimension at most three that is an open part of a complex has around a
point each neighbourhood with this property that adjacency maps allow. -/
theorem isModelledAt {L : Fin (n + 1) → Type u} {P : StratifiedComplex L 0} {f : X → P.Space}
    {S : Decorated fullSpace L X} (h : P.IsOpenPart S.toStratification S.label f) (h3 : n ≤ 3)
    {F : (adjacencyLevel n).Maps L} {T} (hT : T ∈ (adjacencyLevel n).models F)
    {g : Euc n → P.Space} (hg : P.IsOpenPart T.toStratification T.label g)
    (hgf : range g ⊆ range f) {x : X} (hx : f x ∈ range g) :
    S.IsModelledAt ((adjacencyLevel n).models F) x := by
  obtain ⟨_, rfl, k, hk, hxk, hki⟩ := h.isLabelledAt rfl h3 (neatAt_fullSpace _)
    (N := {(T.toStratification, T.label)}) rfl hg (fun _ hp => (hgf hp).imp fun x hx =>
      ⟨mem_interiorPoints_fullSpace _ x, hx⟩) (mem_interiorPoints_fullSpace _)
      (isProductAt_of_mem_models hT) T.isLocallyConstant hx
  exact ⟨T, hT, k, hk, hxk, hki⟩

variable {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L} {l : X → Σ i, L i}

/-- The same for closed manifolds among bordisms. -/
theorem isLabelledAt_closedModels {P : StratifiedComplex L 1} {f : X → P.Space}
    {S : Stratification fullSpace n X} (h : P.IsOpenPart S l f) (h3 : n ≤ 3) {T}
    (hT : T ∈ (adjacencyLevel n).models F.1) {g : Euc n → P.Space}
    (hg : P.IsOpenPart T.toStratification (fun y => Decorated.raise (T.label y)) g)
    (hgf : range g ⊆ range f) {x : X} (hx : f x ∈ range g) :
    S.IsLabelledAt (closedModels F) l x :=
  h.isLabelledAt rfl h3 (neatAt_fullSpace _) (mem_image_of_mem _ hT) hg
    (fun _ hp => (hgf hp).imp fun x hx => ⟨mem_interiorPoints_fullSpace _ x, hx⟩)
    (mem_interiorPoints_fullSpace _) (isProductAt_of_mem_models hT)
    (fun j => (T.isLocallyConstant j).comp Decorated.raise) hx

/-- The same in the interior of a bordism. -/
theorem isLabelledAt_bordModels {P : StratifiedComplex L 0} {f : X → P.Space}
    {S : Stratification halfSpace (n + 1) X} (h : P.IsOpenPart S l f) (h3 : n + 1 ≤ 3)
    (hS : ∀ x, S.NeatAt x) {T} (hT : T ∈ (adjacencyLevel (n + 1)).models F)
    {g : Euc (n + 1) → P.Space} (hg : P.IsOpenPart T.toStratification T.label g)
    (hgf : range g ⊆ f '' S.interior) {x : X} (hx : f x ∈ range g) :
    S.IsLabelledAt (bordModels F) l x :=
  h.isLabelledAt rfl h3 hS (mem_image_of_mem _ hT) (isOpenPart_toHalf_iff.2 hg) hgf
    (Stratification.mem_interior_toHalf _)
    (fun y => isProductAt_toHalf (isProductAt_of_mem_models hT y)) T.isLocallyConstant hx

end IsOpenPart

end Models

end DefectTQFT.StratifiedComplex
