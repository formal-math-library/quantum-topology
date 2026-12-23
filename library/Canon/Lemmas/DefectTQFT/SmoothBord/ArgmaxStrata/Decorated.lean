/-
Decorated strata of the largest functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Fan
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Frontier
import Canon.Lemmas.DefectTQFT.SmoothBord.Decorated
import Canon.Lemmas.OrientedStratified.BordOfInterior
import Canon.Lemmas.OrientedStratified.PointSign

/-!
# Decorated strata of the largest functions

The labels `A_n, …, A_1` and `A_0^+`, `A_0^-` of an orbifold datum decorate the strata of the
largest functions on a closed manifold or a bordism: each stratum by its dimension, a point also by
its sign. The decorated manifold is allowed by the adjacency maps `F` if they allow the decorated
neighbourhoods of all points. These are the fans, so this is a condition on `A` and `F` alone.

## Main definitions

* `DefectTQFT.DualLabels`: the labels.
* `DefectTQFT.DualLabels.labelAt`: the label of a point.
* `DefectTQFT.DualLabels.HasDualModels`: the decorated fans are allowed.
* `DefectTQFT.DecoratedClosed.ofLargest`, `DefectTQFT.DecoratedBord.ofLargest`: the decorated closed
  manifolds and bordisms.
-/

open Set Filter Topology

noncomputable section

universe u v w

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The dimension of the stratum of a point. -/
def dimAt (S : Stratification C n X) (x : X) : ℕ := (S.exists_mem_stratum x).choose

variable {S : Stratification C n X} {S' : Stratification C n Y} {f : X → Y} {x : X}

theorem mem_stratum_dimAt (S : Stratification C n X) (x : X) : x ∈ S.stratum (S.dimAt x) :=
  (S.exists_mem_stratum x).choose_spec

theorem IsIsoAt.dimAt_eq (h : S.IsIsoAt S' f x) : S'.dimAt (f x) = S.dimAt x :=
  S'.stratum_unique (S'.mem_stratum_dimAt _)
    ((mem_stratum_iff h.1.self_of_nhds _).2 (S.mem_stratum_dimAt x))

/-- Neighbourhoods with labels are carried along by open embeddings. -/
theorem IsLabelledAt.of_isOpenEmbedding {d : ℕ} {Λ : Type w} {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] {N : Set (Stratification C d (Euc d) × (Euc d → Λ))}
    {S : Stratification C d X} {S' : Stratification C d X'} {k : X → Λ} {k' : X' → Λ} {x : X}
    (h : S.IsLabelledAt N k x) {g : X → X'} (hg : IsOpenEmbedding g)
    (hS : ∀ y, S.IsOrientedIsoAt S' g y) (hk : ∀ y, k' (g y) = k y) :
    S'.IsLabelledAt N k' (g x) := by
  obtain ⟨T, hT, f, hf, ⟨z, rfl⟩, hfi⟩ := h
  exact ⟨T, hT, g ∘ f, hg.comp hf, ⟨z, rfl⟩, fun y => ⟨(hfi y).1.comp (hS _),
    (hk _).trans (hfi y).2⟩⟩

end OrientedStratified.Stratification

namespace DefectTQFT

open OrientedStratified SignedModel

variable {m : ℕ} {L : Fin (m + 2) → Type u}

/-- Labels for the strata of the duals of triangulations in dimension `m + 1`: one for each positive
dimension and two for points, one for each sign. -/
structure DualLabels (L : Fin (m + 2) → Type u) where
  /-- The label of the strata of dimension `j + 1`. -/
  label : ∀ j : Fin (m + 1), L j.succ
  /-- The label of positive points. -/
  pos : L 0
  /-- The label of negative points. -/
  neg : L 0

/-- The label of a stratum of dimension `i`, for a point that of its sign `ε`. -/
def DualLabels.stratum (A : DualLabels L) (ε : ℤˣ) : ℕ → Σ i, L i
  | 0 => ⟨0, if ε = 1 then A.pos else A.neg⟩
  | i + 1 => if h : i < m + 1 then ⟨Fin.succ ⟨i, h⟩, A.label ⟨i, h⟩⟩ else ⟨0, A.pos⟩

/-- The label that `A` gives to the point `x` of a stratified manifold: that of the dimension of its
stratum, for a point stratum that of its sign. In a closed manifold of dimension `m` the dimension
is counted one higher. -/
def DualLabels.labelAt (A : DualLabels L) {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type v}
    [TopologicalSpace X] (S : Stratification C n X) (x : X) : Σ i, L i :=
  A.stratum (S.pointSign x) (S.dimAt x + (m + 1 - n))

theorem DualLabels.labelAt_eq (A : DualLabels L) {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {S : Stratification C n X}
    {S' : Stratification C n Y} {f : X → Y} {x : X} (h : S.IsIsoAt S' f x) :
    A.labelAt S' (f x) = A.labelAt S x := by
  rw [labelAt, labelAt, h.dimAt_eq, h.pointSign_eq]

/-- The neighbourhoods in duals decorated by `A` are allowed by `F`: in closed manifolds and in
bordisms, for a stratum of each codimension `k` and both orientations. -/
structure DualLabels.HasDualModels (A : DualLabels L)
    (F : (adjacencyLevel.{u} (m + 1)).Maps L) : Prop where
  closed : ∀ {k : ℕ} (hk : k ≤ m) (σ : ℤˣ),
    (fanStrata ((-1) ^ m) hk σ).IsLabelledAt (closedModels F)
      (A.labelAt (fanStrata ((-1) ^ m) hk σ)) 0
  bord : ∀ {k : ℕ} (hk : k ≤ m + 1) (σ : ℤˣ),
    (fanStrata ((-1) ^ m) hk σ).toHalf.IsLabelledAt (bordModels F)
      (A.labelAt (fanStrata ((-1) ^ m) hk σ).toHalf) 0

variable {A : DualLabels L} {F : (adjacencyLevel.{u} (m + 1)).Maps L}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {V : Type v} [Fintype V] [LinearOrder V]

/-- The closed manifold of dimension `m` with the strata of the largest functions, decorated by `A`.
Their orientations are those with which they bound the strata of `DecoratedBord.ofLargest`. -/
def DecoratedClosed.ofLargest (hA : A.HasDualModels F)
    (a : MaximalAtlas (SignedModel.smoothGroupoid (fullSpace m)) M) (l : M → V → ℝ)
    (h : ∀ x, IsTransverseAt a l x) : DecoratedClosed F where
  carrier := M
  strat := .ofLargest ((-1) ^ m) a l h
  isFrontierFinite := isFrontierFinite_ofLargest h
  label := A.labelAt (.ofLargest ((-1) ^ m) a l h)
  isLabelledAt x := by
    obtain ⟨k, hk, σ, f, hf, rfl, hfi⟩ := exists_isOrientedIsoAt_fan h x
    exact (hA.closed hk σ).of_isOpenEmbedding hf hfi fun y => A.labelAt_eq (hfi y).2

/-- Labels of strata of positive dimension do not depend on signs. -/
theorem DualLabels.labelAt_prodHalf (A : DualLabels L) {X : Type v} [TopologicalSpace X]
    {S : Stratification fullSpace m X} {p : X × (Ici 0 : Set ℝ)}
    {S' : Stratification halfSpace (m + 1) (X × (Ici 0 : Set ℝ))}
    (h : ∀ j, p ∈ S.prodHalf.stratum j → p ∈ S'.stratum j) :
    A.labelAt S' p = A.labelAt S p.1 := by
  have h1 : S'.dimAt p = S.dimAt p.1 + 1 := S'.stratum_unique (S'.mem_stratum_dimAt p)
    (h _ (Stratification.mem_stratumOf_prodSkeleton.2 (S.mem_stratum_dimAt p.1)))
  rw [labelAt, labelAt, h1, Nat.sub_self, Nat.add_sub_cancel_left]
  rfl

variable {M N : DecoratedClosed F} {X U : Type} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X] [TopologicalSpace U] [T2Space U]
  [SecondCountableTopology U]

/-- A bordism of dimension `m + 1` with the strata of the largest functions in its interior,
decorated by `A`. They are oriented as the dual of a triangulation is: first the stratum, then the
simplex of the functions that are largest on it, in their order, have the orientation of the
bordism. -/
def DecoratedBord.ofLargest (hA : A.HasDualModels F) (hM : ∀ x, M.label x = A.labelAt M.strat x)
    (hN : ∀ x, N.label x = A.labelAt N.strat x)
    {b : MaximalAtlas (SignedModel.smoothGroupoid (fullSpace (m + 1))) U} {l : U → V → ℝ}
    (hl : ∀ x, IsTransverseAt b l x) {f : U → X} {c : M.carrier × (Ici 0 : Set ℝ) → X}
    {d : N.carrier × (Ici 0 : Set ℝ) → X}
    (h : IsCollared (M := M.toClosed) (N := N.toClosed) (.ofLargest ((-1) ^ m) b l hl) f c d)
    (hf : (Stratification.ofLargest ((-1) ^ m) b l hl).IsFrontierFinite univ) :
    DecoratedBord M N where
  toBord := h.toBord hf
  label := A.labelAt h.strat
  label_in p := (A.labelAt_eq (h.isOrientedIsoAt_incl 1 p).2).trans
    ((A.labelAt_prodHalf fun _ => id).trans (hM _).symm)
  label_out p := (A.labelAt_eq (h.isOrientedIsoAt_incl 2 p).2).trans
    ((A.labelAt_prodHalf (S' := N.strat.prodHalf.rev) fun _ => id).trans (hN _).symm)
  isLabelledAt x hx := by
    obtain ⟨y, rfl⟩ := h.interior_strat.le hx
    obtain ⟨k, hk, σ, g, hg, rfl, hgi⟩ := exists_isOrientedIsoAt_fan hl y
    exact (hA.bord hk σ).of_isOpenEmbedding (h.isOpenEmbedding.comp hg)
      (fun z => (hgi z).toHalf.comp (h.isOrientedIsoAt _))
      fun z => A.labelAt_eq ((hgi z).toHalf.comp (h.isOrientedIsoAt _)).2

end DefectTQFT

end
