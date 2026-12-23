/-
Diffeomorphisms of surfaces that preserve the tangential structures are isomorphisms.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Isomorphisms of surfaces from diffeomorphisms

A diffeomorphism between two framed surfaces whose differential carries the framing of the
source to the framing of the target, or a diffeomorphism between two oriented surfaces that
preserves the orientations, is an isomorphism in the category of surfaces, and it is strict.

## Main results

* `FactorizationHomology.Surface.exists_iso_of_framed`
* `FactorizationHomology.Surface.exists_iso_of_oriented`
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- A diffeomorphism of framed surfaces whose differential carries the framing of its source to
the framing of its target is a strict isomorphism of framed surfaces. -/
theorem exists_iso_of_framed (M N : Surface.{u} true)
    (Φ : M ≃ₘ^∞⟮M.corners, N.corners⟯ N)
    (hΦ : ∀ (p : M) (v : EuclideanSpace ℝ (Fin 2)),
      N.framing (Φ p) v = mfderiv M.corners N.corners Φ p (M.framing p v)) :
    ∃ e : M ≅ N, Hom.IsStrict e.hom ∧ ∀ x, Hom.toContinuousMap e.hom x = Φ x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : ∀ (p : M) (v : EuclideanSpace ℝ (Fin 2)),
      v = (N.framing (Φ p)).symm (mfderiv M.corners N.corners Φ p (M.framing p v)) := by
    intro p v
    rw [← hΦ p v, LinearEquiv.symm_apply_apply]
  have h0' : ∀ (q : N) (v : EuclideanSpace ℝ (Fin 2)),
      v = (M.framing (Φ.symm q)).symm (mfderiv N.corners M.corners Φ.symm q (N.framing q v)) := by
    intro q v
    obtain ⟨p, rfl⟩ := Φ.surjective q
    have h1 : mfderiv N.corners M.corners Φ.symm (Φ p) (N.framing (Φ p) v) = M.framing p v := by
      rw [hΦ p v]
      exact Manifold.mfderiv_symm_mfderiv Φ hinf p (Φ p) rfl (M.framing p v)
    have h2 : ∀ p' : M, p' = p → ∀ w : EuclideanSpace ℝ (Fin 2),
        (M.framing p').symm (M.framing p w) = w := by
      rintro _ rfl w
      exact LinearEquiv.symm_apply_apply _ w
    change v = (M.framing (Φ.symm (Φ p))).symm
      (mfderiv N.corners M.corners Φ.symm (Φ p) (N.framing (Φ p) v))
    rw [h1]
    exact (h2 _ (Φ.symm_apply_apply p) v).symm
  let f : FramedEmbedding M N :=
    ⟨(⟨Φ, Φ.continuous⟩, ContinuousMap.const _ 1), ⟨Φ.injective, Φ.isLocalDiffeomorph⟩, h0,
      fun _ => rfl⟩
  let g : FramedEmbedding N M :=
    ⟨(⟨Φ.symm, Φ.symm.continuous⟩, ContinuousMap.const _ 1),
      ⟨Φ.symm.injective, Φ.symm.isLocalDiffeomorph⟩, h0', fun _ => rfl⟩
  refine ⟨⟨f, g, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact FramedEmbedding.ext (ContinuousMap.ext Φ.symm_apply_apply)
      (ContinuousMap.ext fun _ => mul_one 1)
  · exact FramedEmbedding.ext (ContinuousMap.ext Φ.apply_symm_apply)
      (ContinuousMap.ext fun _ => mul_one 1)

/-- A diffeomorphism of oriented surfaces that preserves the orientations is an isomorphism of
oriented surfaces. -/
theorem exists_iso_of_oriented (M N : Surface.{u} false)
    (Φ : M ≃ₘ^∞⟮M.corners, N.corners⟯ N) (hΦ : M.orientation.Preserves N.orientation Φ) :
    ∃ e : M ≅ N, Hom.IsStrict e.hom ∧ ∀ x, Hom.toContinuousMap e.hom x = Φ x := by
  let f : OrientedEmbedding M N :=
    ⟨⟨Φ, Φ.continuous⟩, ⟨Φ.injective, Φ.isLocalDiffeomorph⟩, hΦ⟩
  let g : OrientedEmbedding N M :=
    ⟨⟨Φ.symm, Φ.symm.continuous⟩, ⟨Φ.symm.injective, Φ.symm.isLocalDiffeomorph⟩,
      Manifold.Orientation.Preserves.diffeomorph_symm hΦ⟩
  refine ⟨⟨f, g, ?_, ?_⟩, trivial, fun _ => rfl⟩
  · exact Subtype.ext (ContinuousMap.ext Φ.symm_apply_apply)
  · exact Subtype.ext (ContinuousMap.ext Φ.apply_symm_apply)

end Surface

end FactorizationHomology
