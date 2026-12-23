/-
Bands read along diffeomorphisms of surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceTransport

/-!
# Bands along diffeomorphisms

A band over a surface, read along a diffeomorphism that preserves the orientations, is a band over
the other surface with the same graph.

## Main results

* `FusionFieldTheory.IsBand.exists_comp_diffeomorph`: **the band read along a diffeomorphism.**
-/

open Bundle Module Set HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {r l : ℕ}
  {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
  {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
  {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}

/-- **A band read along a diffeomorphism.** See the module's doc. -/
theorem IsBand.exists_comp_diffeomorph (h : IsBand φ o I J g A)
    (d : S' ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (ho : o'.Preserves o d) :
    ∃ (g' : (Fin l → ℝ) × (S' × ℝ) → X)
      (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)),
      IsBand φ o' I (fun t p => J t (d p.1, p.2)) g' A' ∧
        bandGraph (fun t p => J t (d p.1, p.2)) g' A' = bandGraph J g A := by
  choose T hT hTo using (Manifold.Orientation.preserves_iff o' o d).1 ho
  let D : S' × ℝ → S × ℝ := Prod.map d id
  have hD : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ D :=
    d.contMDiff.prodMap contMDiff_id
  have hdD : ∀ (p : S' × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) D p w = (T p.1 w.1, w.2) := fun p w => by
    show mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map d id) p w = _
    rw [mfderiv_prodMap (d.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext (hT _ _).symm rfl
  have hdJ : ∀ t (p : S' × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ))
          (fun p => J t (d p.1, p.2)) p w =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) (J t) (d p.1, p.2)
          (T p.1 w.1, w.2) := fun t p w =>
    (mfderiv_comp_apply (f := D) (g := J t) p ((h.contMDiff_at t).mdifferentiableAt (by simp))
      (hD.mdifferentiableAt (by simp)) w).trans (congrArg _ (hdD p w))
  let A' : ∀ q : (Fin l → ℝ) × (S' × ℝ),
      EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g (q.1, (d q.2.1, q.2.2))) := fun q =>
    (A (q.1, (d q.2.1, q.2.2))).comp ((T q.2.1).toLinearMap.prodMap LinearMap.id)
  refine ⟨fun q => g (q.1, (d q.2.1, q.2.2)), A', ⟨?_, fun t p p' hp => ?_, fun t p v v' hv => ?_,
    h.isBounded.subset (range_subset_iff.2 fun q => ⟨(q.1, (d q.2.1, q.2.2)), rfl⟩),
    fun t p i hi => h.between t _ i hi, fun t x u => h.height t (d x) u, ?_,
    fun q b hb => ?_⟩, ?_⟩
  · exact h.contMDiff.comp (contMDiff_fst.prodMk (hD.comp contMDiff_snd))
  · have := h.injective t hp
    exact Prod.ext (d.injective (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  · have := h.mfderiv_injective t _ ((hdJ t p v).symm.trans (hv.trans (hdJ t p v')))
    exact Prod.ext ((T _).injective (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  · refine (h.continuous_frame.comp (continuous_fst.prodMk
      ((hD.continuous_tangentMap (by simp)).comp continuous_snd))).congr fun z => ?_
    exact congrArg (TotalSpace.mk' _ _) (congrArg (A _) (hdD z.2.1 z.2.2))
  · obtain ⟨y, hy⟩ := h.isBandFrame (q.1, (d q.2.1, q.2.2)) (b.map (T q.2.1))
      (by rw [Basis.orientation_map, hb, hTo])
    refine ⟨y, fun i => Eq.trans (congrArg (TotalSpace.mk' _ _) (congrArg (A _) ?_)) (hy i)⟩
    fin_cases i
    · exact Prod.ext (b.map_apply (T q.2.1) _).symm rfl
    · exact Prod.ext (b.map_apply (T q.2.1) _).symm rfl
    · exact Prod.ext (map_zero (T q.2.1)) rfl
  · ext z
    constructor
    · rintro ⟨⟨t, x, u⟩, hu, w, rfl⟩
      exact ⟨(t, (d x, u)), hu, (T x w.1, w.2),
        Prod.ext (Prod.ext rfl (congrArg (extendZeroProd r 3) (hdJ t (x, u) w).symm)) rfl⟩
    · rintro ⟨⟨t, x, u⟩, hu, ⟨v, c⟩, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ x', d x' = x := d.toEquiv.surjective x
      obtain ⟨v, rfl⟩ := (T x).surjective v
      exact ⟨(t, (x, u)), hu, (v, c),
        Prod.ext (Prod.ext rfl (congrArg (extendZeroProd r 3) (hdJ t (x, u) (v, c)))) rfl⟩

end FusionFieldTheory
