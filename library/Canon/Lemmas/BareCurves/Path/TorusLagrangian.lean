/-
The threefolds that solid tori parametrise, as Lagrangians of a manifold.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# Lagrangian solid tori in the resolved conifold

A map of the thickened annulus to a copy of the resolved conifold is given by a periodic map of its
coordinates.  If this is an isotropic solid torus, the map is a closed Lagrangian embedding.

## Main results

* `BareCurves.isClosedEmbedding_of_torusPoint`: the embedding.
* `BareCurves.isLagrangianEmbedding_of_torusPoint`: it is Lagrangian.
-/

open ConifoldTransition Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
  {i : thickening Homfly.Annulus.region → X} {g : ℝ × ℂ → Coord} (hg : IsProperSolidTorus g)
  (hi : ∀ x, e (i (torusPoint x)) = g x)

include he hg hi

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A solid torus is embedded in the manifold as a closed subset. -/
theorem isClosedEmbedding_of_torusPoint : IsClosedEmbedding i := by
  have hc : Continuous i := (contMDiff_of_torusPoint he hg.1 hi).1.continuous
  have hec := he.isEmbedding.continuous
  have hinj : Function.Injective (e ∘ i) := fun m m' h => by
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    obtain ⟨x', rfl⟩ := torusPoint_surjective m'
    obtain ⟨h1, k, hk⟩ := hg.2.2.2.1 x' x ((hi x').symm.trans (h.symm.trans (hi x)))
    exact torusPoint_eq_iff.2 ⟨k, Prod.ext (by simp [← hk]) (by simp [h1])⟩
  have hp : IsProperMap (e ∘ i) := isProperMap_iff_isCompact_preimage.2 ⟨hec.comp hc, fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    have h1 : IsCompact {x : ℝ × ℂ | x.1 ∈ Icc 0 (2 * Real.pi) ∧ g x ∈ K} :=
      Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage continuous_fst).inter
        (hK.isClosed.preimage hg.1.continuous))
        ((hg.2.2.2.2 r).subset fun x hx => ⟨hx.1, hr _ hx.2⟩)
    refine (h1.image (continuous_induced_rng.2
      contDiff_coe_torusPoint.continuous)).of_isClosed_subset (hK.isClosed.preimage (hec.comp hc))
      fun m hm => ⟨torusCoord Real.pi m, ⟨?_, ?_⟩, torusPoint_torusCoord _ m⟩
    · have h2 := Complex.neg_pi_lt_arg (Homfly.shadow m * Complex.exp (-Real.pi * Complex.I))
      have h3 := Complex.arg_le_pi (Homfly.shadow m * Complex.exp (-Real.pi * Complex.I))
      constructor <;> simp only [torusCoord] <;> linarith
    · rw [← hi, torusPoint_torusCoord]
      exact hm⟩
  have h := IsClosedEmbedding.of_continuous_injective_isClosedMap (hec.comp hc) hinj hp.isClosedMap
  refine ⟨.of_comp hc hec h.isEmbedding, ?_⟩
  have h1 := h.isClosed_range.preimage hec
  rwa [range_comp, preimage_image_eq _ he.isEmbedding.injective] at h1

/-- **An isotropic solid torus** is a Lagrangian of the manifold. -/
theorem isLagrangianEmbedding_of_torusPoint [FiniteDimensional ℝ E]
    (hr : range e = resolvedConifold) {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : IsRestriction e σ η)
    (hL : ∀ x u v, η (g x) ![fderiv ℝ g x u, fderiv ℝ g x v] = 0) :
    σ.IsLagrangianEmbedding (𝓡 3) i := by
  have his := (contMDiff_of_torusPoint he hg.1 hi).1
  -- the derivative in the coordinates
  have key (x : ℝ × ℂ) : ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, Function.Injective A ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (i (torusPoint x))
        (mfderiv (𝓡 3) 𝓘(ℝ, E) i (torusPoint x) v) = fderiv ℝ g x (A v) := by
    have h1 : e ∘ i = (fun p => g (torusCoord x.1 p)) ∘ Subtype.val :=
      funext fun m => by rw [Function.comp_apply, Function.comp_apply, ← hi, torusPoint_torusCoord]
    have h2 := contDiffAt_torusCoord x
    have h3 := mfderiv_comp (torusPoint x) (he.contMDiff.mdifferentiableAt (by simp))
      (his.mdifferentiableAt (by simp) (x := torusPoint x))
    have hg' : ContDiffAt ℝ ∞ (fun p => g (torusCoord x.1 p)) (torusPoint x) :=
      hg.1.contDiffAt.comp _ h2
    have h4 := mfderiv_comp (torusPoint x) (I' := 𝓡 3) (g := fun p => g (torusCoord x.1 p))
      (f := Subtype.val) (hg'.contMDiffAt.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h4
    rw [h1, h4] at h3
    have h6 : (fun p => (torusPoint (torusCoord x.1 p) : EuclideanSpace ℝ (Fin 3))) =ᶠ[
        𝓝 (torusPoint x : EuclideanSpace ℝ (Fin 3))] id := by
      filter_upwards [(thickening Homfly.Annulus.region).isOpen.mem_nhds (torusPoint x).2] with p hp
      exact congrArg Subtype.val (torusPoint_torusCoord x.1 ⟨p, hp⟩)
    have h7 := (fderiv_fun_comp (g := fun y => (torusPoint y : EuclideanSpace ℝ (Fin 3))) _
      (contDiff_coe_torusPoint.differentiable (by simp) _)
      (h2.differentiableAt (by simp))).symm.trans (h6.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_id] at h7
    have h8 := fderiv_comp (torusPoint x : EuclideanSpace ℝ (Fin 3))
      (hg.1.differentiable (by simp) _) (h2.differentiableAt (by simp))
    rw [torusCoord_torusPoint] at h8
    exact ⟨fderiv ℝ (torusCoord x.1) (torusPoint x), Function.LeftInverse.injective
      (g := fderiv ℝ (fun y => (torusPoint y : EuclideanSpace ℝ (Fin 3)))
        (torusCoord x.1 (torusPoint x))) fun v => DFunLike.congr_fun h7 v,
      fun v => (DFunLike.congr_fun h3 v).symm.trans (DFunLike.congr_fun h8 v)⟩
  refine ⟨⟨(isClosedEmbedding_of_torusPoint he hg hi).isEmbedding, his, fun m => ?_⟩, ?_,
    fun m v w => ?_⟩
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    obtain ⟨A, hA, hA'⟩ := key x
    exact fun v w h => hA (hg.2.2.1 x ((hA' v).symm.trans ((congrArg _ h).trans (hA' w))))
  · rw [finrank_eq_six he hr, finrank_euclideanSpace_fin]
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    obtain ⟨A, -, hA⟩ := key x
    rw [hσ, hi]
    exact (congrArg₂ (fun a b => η (g x) ![a, b]) (hA v) (hA w)).trans (hL x _ _)

end BareCurves
