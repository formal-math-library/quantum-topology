/-
The middle level of a bicollar made smooth.
-/
import Canon.Other.Proofs.Manifold.ThreeManifold.LevelSurface
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.InteriorBand
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel

/-!
# A smooth middle level

The product of a compact surface with the line embedded in a compact smooth three-manifold is
made a local diffeomorphism on the band by a collar push and isotopies, so its middle level
becomes a smooth two-sided surface.  The inclusion of the level changes by a homotopy, on the
boundary of the surface by one inside the boundary of the manifold, and a map of the manifold takes
the smooth level and both of its sides to the old ones.

## Main results

* `CyclicSurgery.Compress.exists_smooth_level`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Compress

variable {M F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace F] [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [T2Space F] [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The middle level of a product that is a local diffeomorphism on the band is a smooth two-sided
surface. -/
theorem isSmoothTwoSidedSurface_middle {e : F × ℝ → M} (he : IsOpenEmbedding e)
    (hreg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e (x, t)) :
    Canon.IsSmoothTwoSidedSurface (range fun x => e (x, 0)) := by
  refine ⟨(isCompact_range (he.continuous.comp (by fun_prop))).isClosed, ?_⟩
  rcases isEmpty_or_nonempty (F × ℝ) with hF | hF
  · refine ⟨∅, fun _ => 0, isOpen_empty, fun x hx => hx.elim, ?_, ?_⟩
    · ext x
      exact iff_of_false (fun ⟨a, _⟩ => hF.false (a, 0)) fun h => h.1
    · rintro x ⟨a, _⟩
      exact (hF.false (a, 0)).elim
  let E := he.toOpenPartialHomeomorph e
  let f : M → ℝ := fun y => (E.symm y).2
  have hfe : ∀ p, f (e p) = p.2 := fun p =>
    congrArg Prod.snd (he.toOpenPartialHomeomorph_left_inv e)
  refine ⟨e '' (univ ×ˢ Ioo (-1) 1), f, he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt
      ((hreg x t (Ioo_subset_Icc_self ht)).contMDiffAt_comp_iff_o.1 ?_)
    rw [show f ∘ e = Prod.snd from funext hfe]
    exact contMDiffAt_snd
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨(a, 0), ⟨trivial, by norm_num⟩, rfl⟩, hfe _⟩
    · rintro ⟨⟨⟨a, t⟩, -, rfl⟩, (h : f (e (a, t)) = 0)⟩
      rw [hfe] at h
      exact ⟨a, congrArg e (Prod.ext rfl h.symm)⟩
  rintro _ ⟨a, rfl⟩
  let γ : ℝ → M := fun t => e (a, t)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 :=
    ((hreg a 0 (by norm_num)).contMDiffAt.comp 0
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 (1 : ℝ), fun hb => Manifold.mfderiv_apply_zero_eq_zero hγ
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ))) hb 1, ?_⟩
  have hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ 0) := by
    refine ((hreg a 0 (by norm_num)).contMDiffAt_comp_iff_o.1 ?_).mdifferentiableAt
      (by simp)
    rw [show f ∘ e = Prod.snd from funext hfe]
    exact contMDiffAt_snd
  intro h0
  have hc := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) hf hγ)
  rw [show f ∘ γ = id from funext fun t => hfe (a, t), mfderiv_eq_fderiv] at hc
  have h1 : (fderiv ℝ (id : ℝ → ℝ) 0) (1 : ℝ) = 1 := by simp
  exact one_ne_zero (h1.symm.trans (hc.trans h0))

/-- **A smooth middle level.**  The middle level of an embedded product is homotopic to a smooth
two-sided surface, its boundary within the boundary of the manifold. -/
theorem exists_smooth_level {e : F × ℝ → M} (he : IsOpenEmbedding e) :
    ∃ (h : C(F, M)) (K : C(unitInterval × F, M)) (L : C(unitInterval × (𝓡∂ 2).boundary F, M)),
      IsEmbedding h ∧ Canon.IsSmoothTwoSidedSurface (range h) ∧
      (∀ x, h x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary F) ∧
      (∀ x, K (0, x) = e (x, 0) ∧ K (1, x) = h x) ∧
      (∀ x, L (0, x) = e (x, 0) ∧ L (1, x) = h x ∧ ∀ s, L (s, x) ∈ (𝓡∂ 3).boundary M) ∧
      ∃ Q : C(M, M), Q ⁻¹' range (fun x => e (x, 0)) = range h ∧
        ∀ x, h x ∈ closure (Q ⁻¹' (e '' (univ ×ˢ Ioi 0))) ∩
          closure (Q ⁻¹' (e '' (univ ×ˢ Iio 0))) := by
  obtain ⟨σ, hσs, -, hσ1, hσm1, -, -, -⟩ := Canon.exists_signProfile
  obtain ⟨e₂, he₂, O, hO, hbd, hreg₂, ⟨Q, hQr, hQt, -⟩, -, ⟨K₂, hK₂⟩, L₂, hL₂⟩ :=
    Manifold3.exists_regular_near_boundary (σ := σ) ⟨hσs.continuous, hσ1, hσm1⟩ he
  obtain ⟨T, hT, hTreg⟩ := Manifold3.exists_isotopicToId_regular_band he₂ hO hbd hreg₂
  obtain ⟨KT, hKT, hTfix⟩ := hT.exists_homotopy
  have he' : IsOpenEmbedding (T ∘ e₂) := T.isOpenEmbedding.comp he₂
  let h : C(F, M) := ⟨fun x => T (e₂ (x, 0)),
    T.continuous.comp (he₂.continuous.comp (by fun_prop))⟩
  let eC : C(F, M) := ⟨fun x => e (x, 0), he.continuous.comp (by fun_prop)⟩
  let mC : C(F, M) := ⟨fun x => e₂ (x, 0), he₂.continuous.comp (by fun_prop)⟩
  let H : eC.Homotopy h :=
    ({ toContinuousMap := K₂
       map_zero_left := fun x => (hK₂ x).1
       map_one_left := fun x => (hK₂ x).2 } : eC.Homotopy mC).trans
      (ContinuousMap.Homotopy.comp KT (ContinuousMap.Homotopy.refl mC))
  refine ⟨h, H.toContinuousMap, L₂, he'.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)),
    isSmoothTwoSidedSurface_middle he' hTreg,
    fun x => Manifold3.mem_boundary_iff_of_prodLine he' (x, 0),
    fun x => ⟨H.apply_zero x, H.apply_one x⟩, fun x => ?_, Q.comp ⟨T.symm, T.symm.continuous⟩,
    ?_, fun x => ?_⟩
  · obtain ⟨h0, h1, hb⟩ := hL₂ x
    refine ⟨h0, h1.trans ?_, hb⟩
    have hy : e₂ (x, 0) ∈ (𝓡∂ 3).boundary M := h1 ▸ hb 1
    exact ((hTfix 1 _ hy).symm.trans (KT.apply_one _))
  · ext y
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨x, t⟩, hx⟩ := hQr.le (show Q (T.symm y) ∈ range e from ⟨(a, 0), ha⟩)
      obtain ⟨x', hx'⟩ := hQt x t
      obtain rfl : t = 0 := by
        have h0 : e (x', t) = e (a, 0) := by rw [← hx', hx]; exact ha.symm
        exact congrArg Prod.snd (he.injective h0)
      exact ⟨x, (congrArg T hx).trans (T.apply_symm_apply y)⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x', hx'⟩ := hQt x 0
      exact ⟨x', by simp [h, hx']⟩
  · have hc : Continuous fun t : ℝ => T (e₂ (x, t)) :=
      T.continuous.comp (he₂.continuous.comp (by fun_prop))
    have key : ∀ A : Set ℝ, (0 : ℝ) ∈ closure A →
        h x ∈ closure (Q.comp ⟨T.symm, T.symm.continuous⟩ ⁻¹' (e '' (univ ×ˢ A))) :=
      fun A hA => map_mem_closure (f := fun t : ℝ => T (e₂ (x, t))) hc hA fun t ht => by
        obtain ⟨x', hx'⟩ := hQt x t
        exact ⟨(x', t), ⟨trivial, ht⟩, by simp [hx']⟩
    exact ⟨key _ (by simp), key _ (by simp)⟩

end CyclicSurgery.Compress

end
