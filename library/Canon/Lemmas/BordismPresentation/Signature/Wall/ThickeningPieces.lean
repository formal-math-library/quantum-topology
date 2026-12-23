/-
The pieces of closed-up 3-manifolds have outward retractions.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningRetraction

/-!
# The pieces of a closed-up 3-manifold

In the closed-up 3-manifold of a representative of a 2-morphism each of the bounding 3-manifolds
and cylinders is embedded with its boundary as its frontier, and has an open neighbourhood which
retracts onto it, keeping the outside outside.  All of these are built by gluings along faces
with collars, and both properties compose along such gluings.

## Main definitions

* `BordismPresentation.Signature.IsRetractiblePiece J I e`: a closed embedding with an outward
  retraction, under which exactly the boundary goes to the frontier or to the boundary.

## Main results

* `BordismPresentation.Signature.IsRetractiblePiece.comp`, `frontier_range`.
* `BordismB.IsSeamGluing.isRetractiblePiece_left`, `isRetractiblePiece_right`.
* `BordismB.CSig.TwoHom.isRetractiblePiece_inclSource`, `isRetractiblePiece_inclTarget`,
  `isRetractiblePiece_inclIn`, `isRetractiblePiece_inclOut`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {P : Type} [TopologicalSpace P] [ChartedSpace H P]
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]

/-- The map `e` embeds `F` as a closed subset of `P` with an outward retraction, and a point of
`F` is a boundary point exactly when it goes to the frontier of the piece or to the boundary
of `P`. -/
def IsRetractiblePiece (J : ModelWithCorners ℝ E' H') (I : ModelWithCorners ℝ E H)
    (e : F → P) : Prop :=
  IsClosedEmbedding e ∧ e ⁻¹' (closure (range e)ᶜ ∪ I.boundary P) = J.boundary F ∧
    HasOutwardRetraction (range e)

variable {J : ModelWithCorners ℝ E' H'} {I : ModelWithCorners ℝ E H} {e : F → P}

/-- A piece in a boundary of a bounding manifold has its boundary as its frontier. -/
theorem IsRetractiblePiece.frontier_range [FiniteDimensional ℝ E] [IsManifold I ∞ P]
    {o : Manifold.Orientation I P} (h : IsRetractiblePiece J I e) (W : BordismB.Bounding I P o) :
    frontier (range e) = e '' J.boundary F := by
  have hP : I.boundary P = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (W.isInteriorPoint_boundary x) hx
  rw [frontier_eq_closure_inter_closure, h.1.isClosed_range.closure_eq, ← h.2.1, hP, union_empty,
    image_preimage_eq_inter_range, inter_comm]

/-- Pieces compose. -/
theorem IsRetractiblePiece.comp {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {X : Type} [TopologicalSpace X] [ChartedSpace H'' X] {i : P → X}
    (hi : IsRetractiblePiece I K i) (he : IsRetractiblePiece J I e) :
    IsRetractiblePiece J K (i ∘ e) := by
  refine ⟨hi.1.comp he.1, ?_, ?_⟩
  · rw [range_comp, closure_compl_image hi.1, union_right_comm, preimage_union, preimage_comp,
      hi.2.1, preimage_comp, preimage_image_eq _ hi.1.injective, ← preimage_union, union_comm,
      he.2.1]
  · rw [range_comp]
    exact hi.2.2.image hi.1 he.2.2

/-- One half of a gluing along a face which lies in the boundary of that half and has a collar in
the other half is a piece. -/
theorem IsRetractiblePiece.of_gluing {A : Type} [TopologicalSpace A] [ChartedSpace H A]
    [CompactSpace A] {B : Type} [TopologicalSpace B] [CompactSpace B] {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [T2Space X] {S : Type} [TopologicalSpace S]
    {c : EuclideanHalfSpace 1 × S → A} {c' : EuclideanHalfSpace 1 × S → B} {j : A → X}
    {j' : B → X} (hj : Continuous j) (hj' : Continuous j') (hi : Injective j)
    (hi' : Injective j') (hcov : range j ∪ range j' = univ)
    (hagree : ∀ a b, j a = j' b ↔ ∃ y,
      a = c (Manifold.halfLineMk 0, y) ∧ b = c' (Manifold.halfLineMk 0, y))
    (hdiff : ∀ a, a ∉ c '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j a)
    (hc' : IsOpenEmbedding c') (hc : ∀ y, c (Manifold.halfLineMk 0, y) ∈ I.boundary A) :
    IsRetractiblePiece I I j := by
  have hmem : ∀ b, j' b ∈ range j ↔ ∃ y, b = c' (Manifold.halfLineMk 0, y) := fun b =>
    ⟨fun ⟨a, ha⟩ => let ⟨y, _, h⟩ := (hagree a b).1 ha; ⟨y, h⟩,
      fun ⟨y, h⟩ => ⟨_, (hagree _ b).2 ⟨y, rfl, h⟩⟩⟩
  have hcl : IsClosedEmbedding j' := hj'.isClosedEmbedding hi'
  refine ⟨hj.isClosedEmbedding hi, ?_,
    hasOutwardRetraction_of_collar hj.isClosedMap.isClosed_range hcl hcov hc' hmem⟩
  rw [closure_compl_eq_range hcl hcov hc'.continuous hc'.injective hmem]
  ext a
  by_cases ha : a ∈ c '' {p | p.1.1 0 = 0}
  · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
    obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext (ht.trans (by simp))
    exact iff_of_true (Or.inl ⟨_, ((hagree _ _).2 ⟨y, rfl, rfl⟩).symm⟩) (hc y)
  · constructor
    · rintro (⟨b, hb⟩ | h)
      · obtain ⟨y, rfl, -⟩ := (hagree a b).1 hb.symm
        exact absurd ⟨(_, y), by simp [Manifold.halfLineMk], rfl⟩ ha
      · exact ((hdiff a ha).isBoundaryPoint_iff (by simp)).2 h
    · exact fun h => Or.inr (((hdiff a ha).isBoundaryPoint_iff (by simp)).1 h)

end BordismPresentation.Signature

namespace BordismB

open BordismPresentation.Signature

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [T2Space A]
  [CompactSpace A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B]
  [CompactSpace B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}

/-- The first half of a gluing along a face of its boundary is a piece. -/
theorem IsSeamGluing.isRetractiblePiece_left (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (hc₂ : IsOpenEmbedding c₂) (hc₁ : ∀ y, c₁ (Manifold.halfLineMk 0, y) ∈ I.boundary A) :
    IsRetractiblePiece I I j₁ :=
  .of_gluing h.1.1 h.1.2 h.2.1.1 h.2.1.2 h.2.2.1.1 h.2.2.1.2 (fun a ha => (h.2.2.2.1 a ha).1)
    hc₂ hc₁

/-- The second half of a gluing along a face of its boundary is a piece. -/
theorem IsSeamGluing.isRetractiblePiece_right (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : ∀ y, c₂ (Manifold.halfLineMk 0, y) ∈ I.boundary B) :
    IsRetractiblePiece I I j₂ :=
  .of_gluing h.1.2 h.1.1 h.2.1.2 h.2.1.1 ((union_comm _ _).trans h.2.2.1.1)
    (fun b a => eq_comm.trans ((h.2.2.1.2 a b).trans
      (exists_congr fun _ => and_comm)))
    (fun b hb => (h.2.2.2.2.1 b hb).1) hc₁ hc₂

end Seam

namespace CSig.TwoHom

variable {A B : Obj} {f g : Hom A B} (x : TwoHom f g)

/-- The bounding 3-manifold of the source is a piece of the closed-up 3-manifold. -/
theorem isRetractiblePiece_inclSource :
    IsRetractiblePiece ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.inclSource := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, -, -, hl, hn, hS,
    -⟩ := x.isClosedUp
  rw [hS]
  refine IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    (hn.isRetractiblePiece_left ?_ fun y => ?_) (hl.1.isRetractiblePiece_left ?_ fun y => ?_)
  · exact .of_continuous_injective_isOpenMap
      g.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      g.bounding.injective_targetCollar g.bounding.isLocalDiffeomorph_targetCollar.isOpenMap
  · rw [R.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  · exact .of_continuous_injective_isOpenMap
      Q.isLocalDiffeomorph_sourceCollar.contMDiff.continuous
      Q.injective_sourceCollar Q.isLocalDiffeomorph_sourceCollar.isOpenMap
  · rw [f.bounding.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)

/-- The bounding 3-manifold of the target is a piece of the closed-up 3-manifold. -/
theorem isRetractiblePiece_inclTarget :
    IsRetractiblePiece ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.inclTarget := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, -, -, -, hn, -⟩ :=
    x.isClosedUp
  refine hn.isRetractiblePiece_right ?_ fun y => ?_
  · exact .of_continuous_injective_isOpenMap
      R.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      R.injective_targetCollar R.isLocalDiffeomorph_targetCollar.isOpenMap
  · rw [g.bounding.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)

/-- The cylinder over the bounding surface of `A` is a piece of the closed-up 3-manifold. -/
theorem isRetractiblePiece_inclIn :
    IsRetractiblePiece ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.inclIn := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hl, hn,
    -, hI, -⟩ := x.isClosedUp
  rw [hI]
  refine IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    (hn.isRetractiblePiece_left ?_ fun y => ?_)
    (IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      (hl.1.isRetractiblePiece_right ?_ fun y => ?_)
      (IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        (hQ.2.2.1.isRetractiblePiece_left ?_ fun y => ?_)
        (hP.2.2.1.isRetractiblePiece_left ?_ fun y => ?_)))
  · exact .of_continuous_injective_isOpenMap
      g.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      g.bounding.injective_targetCollar g.bounding.isLocalDiffeomorph_targetCollar.isOpenMap
  · rw [R.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  · exact .of_continuous_injective_isOpenMap
      f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      f.bounding.injective_targetCollar f.bounding.isLocalDiffeomorph_targetCollar.isOpenMap
  · rw [Q.boundary_eq]
    exact Or.inl (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  · exact .of_continuous_injective_isOpenMap
      (TwoBordism.cylinder B.bounding.reverse).isLocalDiffeomorph_inCollar.contMDiff.continuous
      (TwoBordism.cylinder B.bounding.reverse).injective_inCollar
      (TwoBordism.cylinder B.bounding.reverse).isLocalDiffeomorph_inCollar.isOpenMap
  · rw [P.boundary_eq]
    exact Or.inr (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  · exact .of_continuous_injective_isOpenMap
      x.bordism.isLocalDiffeomorph_inCollar.contMDiff.continuous
      x.bordism.injective_inCollar x.bordism.isLocalDiffeomorph_inCollar.isOpenMap
  · rw [(TwoBordism.cylinder A.bounding).boundary_eq]
    exact Or.inr (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)

/-- The cylinder over the bounding surface of `B` is a piece of the closed-up 3-manifold. -/
theorem isRetractiblePiece_inclOut :
    IsRetractiblePiece ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.inclOut := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, hQ, -, hl, hn,
    -, -, -, hO⟩ := x.isClosedUp
  rw [hO]
  refine IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    (hn.isRetractiblePiece_left ?_ fun y => ?_)
    (IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      (hl.1.isRetractiblePiece_right ?_ fun y => ?_)
      (hQ.2.2.1.isRetractiblePiece_right ?_ fun y => ?_))
  · exact .of_continuous_injective_isOpenMap
      g.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      g.bounding.injective_targetCollar g.bounding.isLocalDiffeomorph_targetCollar.isOpenMap
  · rw [R.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  · exact .of_continuous_injective_isOpenMap
      f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      f.bounding.injective_targetCollar f.bounding.isLocalDiffeomorph_targetCollar.isOpenMap
  · rw [Q.boundary_eq]
    exact Or.inl (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  · exact .of_continuous_injective_isOpenMap
      P.isLocalDiffeomorph_outCollar.contMDiff.continuous
      P.injective_outCollar P.isLocalDiffeomorph_outCollar.isOpenMap
  · rw [(TwoBordism.cylinder B.bounding.reverse).boundary_eq]
    exact Or.inr (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)

end CSig.TwoHom

end BordismB
