/-
Factorisation of embeddings of surfaces through embeddings with a larger image.
-/
import Canon.Lemmas.FactorizationHomology.CollarExtend

/-!
# Factorisation of embeddings of surfaces

A morphism of surfaces whose image lies in the image of a second morphism factors through the
second one.  The underlying map of the factor is unique; for oriented surfaces it preserves the
orientations, and for framed surfaces its homotopy of framings is the quotient of the two given
homotopies.

## Main results

* `FactorizationHomology.Surface.exists_comp_eq_of_range_subset`: the factorisation.
-/

universe u

open CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- A continuous map between the sources of two embeddings that commutes with them is an
embedding. -/
theorem IsEmbedding.of_comp_eq {D N M : Surface.{u} s} {g : C(N, M)} {f : C(D, M)} {j : C(D, N)}
    (hg : IsEmbedding N M g) (hf : IsEmbedding D M f) (h : g.comp j = f) :
    IsEmbedding D N j := by
  subst h
  refine ⟨fun x y hxy => hf.1 (congrArg g hxy), fun p => ?_⟩
  have h1 := (hf.2 p).comp N.corners N ((hg.2 (j p)).localInverse_isLocalDiffeomorphAt)
  refine isLocalDiffeomorphAt_congr h1 ?_
  filter_upwards [j.continuous.continuousAt.preimage_mem_nhds
    ((hg.2 (j p)).localInverse.open_target.mem_nhds (hg.2 (j p)).localInverse_mem_target)]
    with x hx
  exact (hg.2 (j p)).localInverse_left_inv hx

/-- A map that an oriented embedding turns into an oriented embedding preserves the
orientations. -/
theorem OrientedEmbedding.preserves_of_comp_eq {D N M : Surface.{u} false}
    (g : OrientedEmbedding N M) (f : OrientedEmbedding D M) {j : C(D, N)}
    (h : g.1.comp j = f.1) : D.orientation.Preserves N.orientation j := by
  intro p
  obtain ⟨f, hf⟩ := f
  change g.1.comp j = f at h
  subst h
  have hgj := g.2.1.2 (j p)
  have h1 : N.orientation.PreservesAt N.orientation (hgj.localInverse ∘ g.1) (j p) :=
    (Manifold.Orientation.preservesAt_id N.orientation (j p)).congr_of_eventuallyEq
      hgj.localInverse_eventuallyEq_left.symm
  have h2 : M.orientation.PreservesAt N.orientation hgj.localInverse (g.1 (j p)) :=
    (g.2.2 (j p)).of_comp_right h1 (hgj.localInverse_mdifferentiableAt (by simp))
      (g.2.1.mdifferentiableAt _)
  refine (Manifold.Orientation.PreservesAt.comp (f := g.1.comp j) (x := p) h2 (hf.2 p)
    (hgj.localInverse_mdifferentiableAt (by simp))
    (hf.1.mdifferentiableAt p)).congr_of_eventuallyEq ?_
  filter_upwards [j.continuous.continuousAt.preimage_mem_nhds
    (hgj.localInverse.open_target.mem_nhds hgj.localInverse_mem_target)] with x hx
  exact hgj.localInverse_left_inv hx

/-- The quotient of the homotopies of framings of two framed embeddings, the second of which
factors through the first by a map `j`. -/
def FramedEmbedding.factorHomotopy {D N M : Surface.{u} true} (g : FramedEmbedding N M)
    (f : FramedEmbedding D M) (j : C(D, N)) :
    C(D × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
  ⟨fun q => (g.homotopy (j q.1, q.2))⁻¹ * f.homotopy q,
    ((g.homotopy.continuous.comp
      ((j.continuous.comp continuous_fst).prodMk continuous_snd)).inv).mul f.homotopy.continuous⟩

/-- At time `0` the quotient of the homotopies of framings is the framing pulled back along
the factor. -/
theorem FramedEmbedding.factorHomotopy_zero {D N M : Surface.{u} true}
    (g : FramedEmbedding N M) (f : FramedEmbedding D M) {j : C(D, N)}
    (hj : IsEmbedding D N j) (h : g.toContinuousMap.comp j = f.toContinuousMap) (p : D)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (factorHomotopy g f j (p, 0)).1 v =
      (N.framing (j p)).symm (mfderiv D.corners N.corners j p (D.framing p v)) := by
  set w := (N.framing (j p)).symm (mfderiv D.corners N.corners j p (D.framing p v)) with hw
  have key : ∀ φ : C(D, M), φ = g.toContinuousMap.comp j →
      (g.homotopy (j p, 0)).1 w =
        (M.framing (φ p)).symm (mfderiv D.corners M.corners φ p (D.framing p v)) := by
    rintro φ rfl
    rw [g.homotopy_zero, hw, LinearEquiv.apply_symm_apply]
    change _ = (M.framing _).symm
      (mfderiv D.corners M.corners (g.toContinuousMap ∘ j) p (D.framing p v))
    rw [mfderiv_comp p (g.isEmbedding.mdifferentiableAt _) (hj.mdifferentiableAt p)]
    rfl
  have h1 : (g.homotopy (j p, 0)).1 w = (f.homotopy (p, 0)).1 v :=
    (key _ h.symm).trans (f.homotopy_zero p v).symm
  change ((g.homotopy (j p, 0))⁻¹ * f.homotopy (p, 0)).1 v = w
  change (((g.homotopy (j p, 0))⁻¹).1) ((f.homotopy (p, 0)).1 v) = w
  rw [← h1]
  exact DFunLike.congr_fun (g.homotopy (j p, 0)).inv_mul w

/-- A morphism of surfaces whose image lies in the image of a second morphism factors through
the second one. -/
theorem exists_comp_eq_of_range_subset : {s : Bool} → {D N M : Surface.{u} s} →
    (g : N ⟶ M) → (f : D ⟶ M) →
    Set.range (Hom.toContinuousMap f) ⊆ Set.range (Hom.toContinuousMap g) →
    ∃ j : D ⟶ N, j ≫ g = f := by
  intro s D N M g f h
  choose j₀ hj₀ using fun x : D => h ⟨x, rfl⟩
  have hcomp : Hom.toContinuousMap g ∘ j₀ = Hom.toContinuousMap f := funext hj₀
  have hc : Continuous j₀ := (Hom.isOpenEmbedding g).isInducing.continuous_iff.2
    (hcomp ▸ (Hom.toContinuousMap f).continuous)
  have hj : (Hom.toContinuousMap g).comp ⟨j₀, hc⟩ = Hom.toContinuousMap f :=
    ContinuousMap.ext hj₀
  have he : IsEmbedding D N ⟨j₀, hc⟩ :=
    (Hom.isEmbedding g).of_comp_eq (Hom.isEmbedding f) hj
  cases s with
  | false =>
    exact ⟨(⟨⟨j₀, hc⟩, he, OrientedEmbedding.preserves_of_comp_eq g f hj⟩ :
      OrientedEmbedding D N), Subtype.ext hj⟩
  | true =>
    refine ⟨(⟨(⟨j₀, hc⟩, FramedEmbedding.factorHomotopy g f ⟨j₀, hc⟩), he,
      fun p v => FramedEmbedding.factorHomotopy_zero g f he hj p v, fun p => ?_⟩ :
      FramedEmbedding D N), FramedEmbedding.ext hj (ContinuousMap.ext fun q => ?_)⟩
    · change (FramedEmbedding.homotopy g (_, 1))⁻¹ * FramedEmbedding.homotopy f (p, 1) = 1
      rw [FramedEmbedding.homotopy_one, FramedEmbedding.homotopy_one, inv_one, one_mul]
    · change FramedEmbedding.homotopy g (j₀ q.1, q.2) *
        ((FramedEmbedding.homotopy g (j₀ q.1, q.2))⁻¹ * FramedEmbedding.homotopy f q) = _
      rw [mul_inv_cancel_left]

end FactorizationHomology.Surface
