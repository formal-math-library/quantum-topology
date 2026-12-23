/-
Interior pieces of a cobordism carried to another along an open embedding.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Interior pieces along open embeddings

An open part of an interior piece of a cobordism is an interior piece of any cobordism into
which an orientation-preserving open embedding carries it.  So the claspers of a piece which miss
a clasper stay claspers of the result of surgery along that one.

## Main definitions

* `FiniteTypeFoundations.Cobordism.InteriorPiece.push`: the piece in the other cobordism.
-/

open AlgebraicTopology Set Topology TopManifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

variable {W : Type} [TopologicalSpace W] [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W]
  {oW : Manifold.Orientation (𝓡 3) W} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {o : TopManifold.Orientation 3 M} {o' : TopManifold.Orientation 3 N} {j : W → M}

/-- An open part of an oriented piece, carried by an orientation-preserving open embedding, is an
oriented piece. -/
theorem IsOrientedPiece.push (hM : IsTopologicalManifold 3 M) (hN : IsTopologicalManifold 3 N)
    (h : IsOrientedPiece oW o j) {U : Opens W} {C : Set M} (hC : IsOpen C) {φ : M → N}
    (hφ : IsOpenEmbedding (C.domRestrict φ)) (ho : o.PreservesOn o' φ C)
    (hU : ∀ w ∈ U, j w ∈ C) :
    IsOrientedPiece (oW.restrictOpens U) o' fun w : U => φ (j w) := by
  have := hM.t2Space
  have := hN.t2Space
  have : IsManifold (𝓡 3) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hc : IsOpenEmbedding fun w : U => φ (j w) := hφ.comp
    (IsOpenEmbedding.of_comp (fun w : U => (⟨j w, hU w w.2⟩ : C)) hC.isOpenEmbedding_subtypeVal
      (h.1.comp U.isOpen.isOpenEmbedding_subtypeVal))
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨hg, hint, hcl⟩ := h.2 x
  have hint' : φ (j x) ∈ manifoldInterior 3 N :=
    (mem_manifoldInterior_iff_of_embedding hC hφ (hU x x.2)).2 hint
  have hcar := (preservesOn_iff hM hN hC hφ).1 ho _ (hU x x.2) hint
  let e := extChartAt (𝓡 3) (x : W)
  let e' := extChartAt (𝓡 3) x
  have hcts : ContinuousOn ((fun w : U => φ (j w)) ∘ e'.symm) e'.target :=
    hc.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  refine ⟨hcts, hint', ?_⟩
  have hopen : IsOpen e.target := isOpen_extChartAt_target (x : W)
  have hopen' : IsOpen e'.target := isOpen_extChartAt_target x
  have hi : InjOn (j ∘ e.symm) e.target := fun a ha b hb hab => by
    rw [← e.right_inv ha, ← e.right_inv hb, h.1.injective hab]
  have hi' : InjOn ((fun w : U => φ (j w)) ∘ e'.symm) e'.target := fun a ha b hb hab => by
    rw [← e'.right_inv ha, ← e'.right_inv hb, hc.injective hab]
  set q := e (x : W)
  have hq : q ∈ e.target := e.map_source (mem_extChartAt_source _)
  have hq' : q ∈ e'.target := e'.map_source (mem_extChartAt_source x)
  have hx : e.symm q = x := e.left_inv (mem_extChartAt_source _)
  have hx' : e'.symm q = x := e'.left_inv (mem_extChartAt_source x)
  have hev : (φ ∘ (j ∘ e.symm)) =ᶠ[𝓝 q] ((fun w : U => φ (j w)) ∘ e'.symm) := by
    filter_upwards [Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓡 3) U x] with a ha
    show φ (j (e.symm a)) = φ (j (e'.symm a : W))
    rw [ha]
  -- the class with either sign
  have key : ∀ (μ : ClassFamily 3 M) (ν : ClassFamily 3 N), Carries μ ν φ (j x) →
      HasSimplexClass hg (j x) spaceOrientation (μ (j x)) →
      HasSimplexClass hcts (φ (j x)) spaceOrientation (ν (φ (j x))) := by
    intro μ ν hμν hs
    rw [← congrArg j hx] at hs hμν
    rw [← congrArg (fun w : U => φ (j w)) hx']
    refine (hasSimplexClass_iff_carries hcts hi' hopen' Subset.rfl hq' ν).2 ?_
    exact (((hasSimplexClass_iff_carries hg hi hopen Subset.rfl hq μ).1 hs).comp hμν).congr hev
  rw [localClass_eq o ⟨j x, hint⟩] at hcl
  rw [localClass_eq o' ⟨φ (j x), hint'⟩]
  rw [Manifold.Orientation.restrictOpens_toFun]
  rcases Orientation.eq_or_eq_neg
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (oW.toFun (x : W)))
    spaceOrientation (by simp) with hω | hω
  · rw [hω] at hcl ⊢
    exact key _ _ hcar hcl
  · rw [hω] at hcl ⊢
    have h1 := hcl.neg finrank_euclideanSpace_fin (by norm_num) hopen hi
    rw [show -(-spaceOrientation) = spaceOrientation from
      neg_neg (spaceOrientation : Module.Ray ℝ (Space [⋀^Fin 3]→ₗ[ℝ] ℝ))] at h1
    have h2 := (key (-localClass o) (-localClass o') hcar.neg h1).neg finrank_euclideanSpace_fin
      (by norm_num) hopen' hi'
    rw [Pi.neg_apply, neg_neg (localClass o' (φ (j x)))] at h2
    exact h2

/-- An open part of an interior piece of `M`, carried to `N` by an orientation-preserving open
embedding. -/
def Cobordism.InteriorPiece.push {g f : ℕ} {M N : Cobordism g f} (P : M.InteriorPiece)
    {C : Set M.carrier} (hC : IsOpen C) {φ : M.carrier → N.carrier}
    (hφ : IsOpenEmbedding (C.domRestrict φ)) (ho : M.orientation.PreservesOn N.orientation φ C)
    (U : Opens P.space.carrier) (hU : ∀ w ∈ U, P.map w ∈ C) : N.InteriorPiece where
  space :=
    { carrier := U
      orientation :=
        haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
        P.space.orientation.restrictOpens U }
  map w := φ (P.map w)
  isOrientedPiece :=
    P.isOrientedPiece.push M.isTopologicalManifold N.isTopologicalManifold hC hφ ho hU

end FiniteTypeFoundations

end
