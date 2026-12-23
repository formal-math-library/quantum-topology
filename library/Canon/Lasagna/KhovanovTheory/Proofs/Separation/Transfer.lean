/-
A class of the cabled homology which survives is carried back along an embedding of handlebodies.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree
import Canon.Lemmas.Lasagna.Transport.Embedding

/-!
# Surviving classes along embeddings

Let the interior of `W₂` be embedded in that of a 2-handlebody `W` so that the image of some
labelled filling of `W₂` has the class of a filling of `W` by parallel cores with a class of a row
of the cable for label.  Where the summands of `W` are the cabled homologies and that class is
non-zero in the cabled homology, the part of `W₂` at the class of the filling, of the bidegree of
the row, is non-zero.

## Main results

* `Lasagna.classPiece_inf_gradedPiece_ne_bot`: the part which is not zero.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology CategoryTheory

noncomputable section

namespace Lasagna

variable {R : Type} [CommRing R] {A : Theory.{0} R 2}
  {W₂ : Type} [TopologicalSpace W₂] [T2Space W₂] [ChartedSpace (EuclideanHalfSpace 4) W₂]
  [IsManifold (𝓡∂ 4) ∞ W₂] {o₂ : Manifold.Orientation (𝓡∂ 4) W₂}
  {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W}

omit [SigmaCompactSpace W] in
/-- A non-zero element lies in the part of one bidegree only. -/
theorem SkeinModule.eq_of_mem_gradedPiece
    {y : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)} (hy : y ≠ 0) {p q : ℤ × ℤ}
    (hp : y ∈ SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p)
    (hq : y ∈ SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) q) : p = q :=
  by_contra fun h => hy (Submodule.disjoint_def.1
    (SkeinModule.iSupIndep_gradedPiece.pairwiseDisjoint h) y hp hq)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **A surviving class of a row gives a non-zero part of a handlebody embedded** so that a
labelled filling of the class `x` goes to the class of the parallel cores of the row's cable with
that label. -/
theorem classPiece_inf_gradedPiece_ne_bot
    {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)} {α : Fin m → ℤ}
    (e : CabledHomology A T α ≃ₗ[R] SkeinModule.classPiece o A (κ.symm α))
    (hgr : ∀ p : ℤ × ℤ,
      (CabledHomology.gradedPiece A T α p).map
          ((SkeinModule.classPiece o A (κ.symm α)).subtype.comp e.toLinearMap) =
        SkeinModule.classPiece o A (κ.symm α) ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p)
    (he : ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
      (v : A.space (cable T c) d)
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T c)),
      IsCoreFilling g η T F →
        (e (CabledHomology.mk c hc d v) : SkeinModule A o _) =
          SkeinModule.mk ⟨1, fun _ => cable T c, F, fun _ => d, fun _ => v⟩)
    {f : W₂ → W} (hf : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior W₂))
    (hinj : Set.InjOn f ((𝓡∂ 4).interior W₂))
    (hor : ∀ x ∈ (𝓡∂ 4).interior W₂, o₂.PreservesAt o f x)
    (hint : ∀ x ∈ (𝓡∂ 4).interior W₂, (𝓡∂ 4).IsInteriorPoint (f x))
    {c : Multiplicity α} {F₂ : LabelledFilling A o₂ (OrientedFramedLink.empty (𝓡∂ 4) W₂)}
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W₂)} (hx : F₂.filling.HasClass x)
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) F₂.link}
    (hG : IsImageUnder f F₂.filling.ball F₂.filling.surface G.ball G.surface)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T c.1)}
    (hC : IsCoreFilling g η T C) {j : ℤ} {u : A.space (cable T c.1) (0, j)}
    (hGC : (SkeinModule.mk ⟨F₂.numBalls, F₂.link, G, F₂.labelDegree, F₂.label⟩ :
        SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
      SkeinModule.mk ⟨1, fun _ => cable T c.1, C, fun _ => (0, j), fun _ => u⟩)
    (hne : CabledHomology.mk c.1 c.2 (0, j) u ≠ 0) :
    SkeinModule.classPiece o₂ A x ⊓ SkeinModule.gradedPiece A o₂
      (OrientedFramedLink.empty (𝓡∂ 4) W₂) (0, j - ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)) ≠ ⊥ := by
  obtain ⟨Φ, hΦ, hΦgr⟩ := SkeinModule.exists_linearMap_of_embedding (A := A) hf hinj hor hint
  have hΦF := (hΦ F₂ G hG).trans hGC
  have hmk := he c.1 c.2 _ u C hC
  have hC0 : (SkeinModule.mk ⟨1, fun _ => cable T c.1, C, fun _ => (0, j), fun _ => u⟩ :
      SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) ≠ 0 := fun h =>
    hne (e.injective (Subtype.ext ((hmk.trans h).trans (by simp))))
  have hdeg : F₂.degree = (0, j - ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)) := by
    refine SkeinModule.eq_of_mem_gradedPiece hC0
      (hΦF ▸ hΦgr _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨F₂, rfl, rfl⟩))) ?_
    refine ((hgr _).le ⟨_, Submodule.subset_span ⟨c.1, c.2, (0, j), u, ?_, rfl⟩, hmk⟩).2
    ext <;> simp <;> ring
  refine Submodule.ne_bot_iff _ |>.2 ⟨SkeinModule.mk F₂,
    ⟨Submodule.subset_span ⟨F₂, hx, rfl⟩, Submodule.subset_span ⟨F₂, hdeg, rfl⟩⟩,
    fun h => hC0 ?_⟩
  rw [← hΦF, h, map_zero]

end Lasagna

end
