/-
The graphs of cuts along a non-separating sphere in one model over space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigurePiece

/-!
# Graphs of self-joined models

A connected closed cobordism and its cuts along one sphere with the balls in one component have
their graphs in one pair of models over space, and there the graph is cut into the graphs of the
cuts, figure by figure.

## Main results

* `DGGPR.DecoratedCobordism.exists_hasClosedGraph`: a closed cobordism has a closed graph.
* `DGGPR.SphereSum.exists_selfFigureModel`
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TopologicalSpace
  Metric

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A closed cobordism that is not empty has a graph without ends. -/
theorem DecoratedCobordism.exists_hasClosedGraph
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    [Nonempty X.toBordismB.carrier] :
    ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T := by
  have : Nonempty (⊤ : Opens X.toBordismB.carrier) :=
    ‹Nonempty X.toBordismB.carrier›.map fun x => ⟨x, trivial⟩
  obtain ⟨T, hT⟩ := X.exists_isPartGraph ⊤ isClosed_univ
  let d : (⊤ : Opens X.toBordismB.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier :=
    IsLocalDiffeomorph.diffeomorphOfBijective
      (Manifold.isLocalDiffeomorph_subtype_val (⊤ : Opens X.toBordismB.carrier))
      ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  have hd : (X.toBordismB.orientation.restrictOpens ⊤).Preserves X.toBordismB.orientation d :=
    X.toBordismB.orientation.restrictOpens_preserves ⊤
  exact ⟨T.mapDiffeomorph d hd, hT.trans (BordismFigure.part_univ _)⟩

namespace SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A closed cobordism is a part of itself. -/
private theorem isPart_id
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) :
    X.IsPart X id where
  isLocalDiffeomorph := (Diffeomorph.refl _ X.toBordismB.carrier ∞).isLocalDiffeomorph
  injective := Function.injective_id
  preserves := X.toBordismB.orientation.preservesAt_id
  figure := by
    rw [range_id, BordismFigure.part_univ]
    refine (Prod.ext ?_ ?_).symm <;> simp [BordismFigure.map]

variable {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {K : Type*} {X' : K → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {e : ∀ a, (X' a).toBordismB.carrier → X.toBordismB.carrier}
  {φ φ' : ∀ a, ℝ × ℝ × ℝ → (X' a).toBordismB.carrier} {F F' : K → Figure C}
  {ι : ℝ × ℝ × ℝ → X.toBordismB.carrier}

/-- **The graphs of cuts with the balls in one component.**  In one pair of models the graph of a
connected cobordism is cut along the sphere into the graph of each cut. -/
theorem exists_selfFigureModel [ConnectedSpace X.toBordismB.carrier]
    (h : ∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (F a) (F' a))
    (hι : ∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z) (a₀ : K)
    (hcomp : φ' a₀ 0 ∈ connectedComponent (φ a₀ 0)) :
    ∃ (M N : ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (_ : ConnectedSpace N.carrier)
      (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
      (hf : X.toBordismB.orientation.Preserves M.orientation f)
      (g : ∀ a, (X' a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
      (hg : ∀ a, (X' a).toBordismB.orientation.Preserves N.orientation (g a))
      (TX : InManifold C X.toBordismB.orientation)
      (T : ∀ a, InManifold C (X' a).toBordismB.orientation)
      (φ₁ φ₂ : E3 → N.carrier) (e₀ : N.carrier → M.carrier),
      X.HasClosedGraph TX ∧ (∀ a, (X' a).HasClosedGraph (T a)) ∧
      ∀ a, IsSelfFigureCut M N φ₁ φ₂ e₀ (TX.mapDiffeomorph f hf)
        ((T a).mapDiffeomorph (g a) (hg a)) (F a) (F' a) := by
  obtain ⟨M, N, hM, hN, f, hf, g, hg, φ₁, φ₂, e₀, hcut, hball, hout⟩ :=
    exists_selfJoined_model h hι a₀ hcomp
  have hne : ∀ a, Nonempty (X' a).toBordismB.carrier := fun a => ⟨φ a 0⟩
  obtain ⟨TX, hTX⟩ := X.exists_hasClosedGraph
  choose T hT using fun a => (X' a).exists_hasClosedGraph
  refine ⟨M, N, hM, hN, f, hf, g, hg, TX, T, φ₁, φ₂, e₀, hTX, hT, fun a => ?_⟩
  have hgi : Function.Injective (g a) := (g a).injective
  have hP := isPart_id (X' a)
  -- the balls in the coordinates of the model
  have hb₁ : ∀ {z}, z ∈ spaceBall 4 → g a (φ a z) = φ₁ (Skein.ofCoords3 z) := fun {z} hz => by
    rw [← image_coords3_closedBall (by norm_num)] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [(hball a v hv).1, Skein.ofCoords3_coords3]
  have hb₂ : ∀ {z}, z ∈ spaceBall 4 → g a (φ' a z) = φ₂ (turnedPoint z) := fun {z} hz => by
    rw [← image_turnedCoords_closedBall (by norm_num)] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [(hball a v hv).2]
    congr 1
    ext i
    fin_cases i <;> simp [turnedPoint, turnedCoords, Skein.ofCoords3_apply]
  have him₁ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 4 →
      φ₁ '' closedBall 0 r = g a '' (φ a '' spaceBall r) := fun {r} hr hr4 => by
    rw [image_image, ← image_coords3_closedBall hr, image_image]
    exact image_congr fun v hv => ((hball a v (closedBall_subset_closedBall hr4 hv)).1).symm
  have him₂ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 4 →
      φ₂ '' closedBall 0 r = g a '' (φ' a '' spaceBall r) := fun {r} hr hr4 => by
    rw [image_image, ← image_turnedCoords_closedBall hr, image_image]
    exact image_congr fun v hv => ((hball a v (closedBall_subset_closedBall hr4 hv)).2).symm
  have hsh : ∀ {v : E3} {r : ℝ}, r = ‖v‖ ^ 2 → v ∈ closedBall (0 : E3) 4 \ ball 0 1 →
      r ∈ Icc (1 : ℝ) 16 := fun {v r} hr hv => by
    have h4 := mem_closedBall_zero_iff.1 hv.1
    have h1 := not_lt.1 fun hlt => hv.2 (mem_ball_zero_iff.2 hlt)
    rw [hr, mem_Icc]
    constructor <;> nlinarith [norm_nonneg v]
  have hB : ∀ p, g a p ∈ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ↔
      id p ∈ φ a '' spaceBall 1 ∪ φ' a '' spaceBall 1 := fun p => by
    rw [him₁ zero_le_one (by norm_num), him₂ zero_le_one (by norm_num), ← image_union,
      hgi.mem_set_image, id]
  have hclosed := (h a).exterior.isClosed
  have hTXs : TX.strands = X.graph.figure.1 := congrArg Prod.fst hTX
  have hTXc : TX.coupons = X.graph.figure.2 := congrArg Prod.snd hTX
  refine
    { cut := hcut
      strands := ?_
      coupons := ?_
      collars := ?_
      ball₁ := ?_
      ball₂ := ?_ }
  · rw [strands_piece hP (hT a) hclosed (h a).exterior.isLocalDiffeomorphAt hB (hout a), range_id,
      univ_inter]
    show _ '' TX.strands = _
    rw [hTXs, ← (h a).exterior.figure]
  · rw [coupons_piece hP (hT a) hB (hout a), range_id, univ_inter]
    show _ '' TX.coupons = _
    rw [hTXc, ← (h a).exterior.figure]
  · refine collar_piece hP (hT a) (h a).collars ?_
    rintro x (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · exact Or.inl ⟨_, hsh (sqRadius_coords3 v) hv, hgi ((hball a v hv.1).1.trans he)⟩
    · exact Or.inr ⟨_, hsh (sqRadius_turnedCoords v) hv, hgi ((hball a v hv.1).2.trans he)⟩
  · rw [him₁ (by norm_num) le_rfl]
    exact ball_piece hP (hT a) (h a).chart₁ (by simp)
      (hcut.isLocalDiffeomorph.1.mdifferentiable (by simp))
      (Skein.ofCoords3.contMDiff (n := ∞) |>.mdifferentiable (by simp))
      (fun z hz x hx => (congrArg (g a) hx).trans (hb₁ hz)) (fun x => hgi.mem_set_image) (h a).ball₁
  · rw [him₂ (by norm_num) le_rfl]
    refine ball_piece hP (hT a) (h a).chart₂ (by simp)
      (hcut.isLocalDiffeomorph.2.mdifferentiable (by simp)) ?_
      (fun z hz x hx => (congrArg (g a) hx).trans (hb₂ hz)) (fun x => hgi.mem_set_image) (h a).ball₂
    refine ContMDiff.mdifferentiable (n := ∞) (ContDiff.contMDiff ?_) (by simp)
    unfold turnedPoint
    exact Skein.ofCoords3.contDiff.comp (by fun_prop)

end SphereSum

end DGGPR

end
