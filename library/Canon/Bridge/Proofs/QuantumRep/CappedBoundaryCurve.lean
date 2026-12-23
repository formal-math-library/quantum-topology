/-
The relations of colour zero along the boundary of a capped surface die in the closed surface.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.QuantumRep.OpensMap
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.QuantumRep.TorusTwelfthRoot
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.Projections
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc

/-!
# Boundary curves of a capped surface

A curve parallel to a boundary circle of a bordered surface bounds a disc in the capped surface,
the collar and the glued disc, so the vertical band over it has the class `-A² - A⁻²` of a trivial
knot, the value of the colour `0`.

## Main results

* `QuantumRep.Capping.exists_isDiscMap`: the disc bounded by a parallel of a boundary circle.
* `QuantumRep.Capping.map_eq_zero_of_mem_boundaryRelators`: the relations of colour `0` go to
  zero in the skein module of the capped surface.
-/

open Set Function Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

/-! ### The disc bounded by a parallel of a boundary circle -/

namespace Capping

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X] {n : ℕ}
      (c : Capping S X n)
  [CompactSpace S]

/-- The image of a boundary component is one of the circles of the capping. -/
theorem exists_image_component_eq (b : ConnectedComponents ((𝓡∂ 2).boundary S)) :
    ∃ i, c.map '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) =
      c.disc i '' sphere 0 1 := by
  obtain ⟨⟨x, hxb⟩, rfl⟩ := ConnectedComponents.surjective_coe b
  set K : Set S := Subtype.val ''
    (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (⟨x, hxb⟩ : (𝓡∂ 2).boundary S)}) with hK
  have hKpre : IsPreconnected K := by
    rw [hK, connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hxK : x ∈ K := ⟨⟨x, hxb⟩, rfl, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, c.map x ∈ c.disc i '' sphere 0 1 := by
    have : c.map x ∈ c.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hxb
    rwa [c.image_boundary, mem_iUnion] at this
  refine ⟨i, subset_antisymm ?_ ?_⟩
  · have hA : IsClosed (c.disc i '' sphere 0 1) :=
      ((isCompact_sphere _ _).image (c.contMDiff_disc i).continuous).isClosed
    have hB : IsClosed (⋃ j ∈ {j | j ≠ i}, c.disc j '' sphere 0 1) :=
      (Set.toFinite _).isClosed_biUnion fun j _ =>
        ((isCompact_sphere _ _).image (c.contMDiff_disc j).continuous).isClosed
    have hd : Disjoint (c.disc i '' sphere 0 1) (⋃ j ∈ {j | j ≠ i}, c.disc j '' sphere 0 1) :=
      disjoint_iUnion₂_right.2 fun j hj =>
        (c.disjoint (Ne.symm hj)).mono (image_subset_range _ _) (image_subset_range _ _)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (hKpre.image _ c.contMDiff_map.continuous.continuousOn) _ _ hA hB ?_
      (by rw [hd.inter_eq, inter_empty])).resolve_right
        fun h => disjoint_left.1 hd hi (h (mem_image_of_mem _ hxK))
    rintro _ ⟨_, ⟨⟨y, hy⟩, -, rfl⟩, rfl⟩
    have : c.map y ∈ c.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hy
    rw [c.image_boundary, mem_iUnion] at this
    obtain ⟨j, hj⟩ := this
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_biUnion hji hj)
  · obtain ⟨θ₀, hθ₀, hx⟩ := hi
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    have hlift : Continuous (c.circleLift i) := by
      rw [c.isClosedEmbedding_map.isInducing.continuous_iff]
      simp only [comp_def, map_circleLift]
      exact (c.contMDiff_disc i).continuous.comp continuous_subtype_val
    let lift : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (𝓡∂ 2).boundary S := fun θ =>
      ⟨c.circleLift i θ, c.circleLift_mem i θ⟩
    have hconst : ∀ θ θ', ConnectedComponents.mk (lift θ) = ConnectedComponents.mk (lift θ') :=
      fun θ θ' => (isPreconnected_range (ConnectedComponents.continuous_coe.comp
        (hlift.subtype_mk (c.circleLift_mem i)))).subsingleton ⟨θ, rfl⟩ ⟨θ', rfl⟩
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨c.circleLift i ⟨θ, hθ⟩, ⟨⟨_, c.circleLift_mem i _⟩, ?_, rfl⟩, c.map_circleLift i _⟩
    refine (hconst ⟨θ, hθ⟩ ⟨θ₀, hθ₀⟩).trans (congrArg ConnectedComponents.mk ?_)
    exact Subtype.ext (c.injective_map ((c.map_circleLift i _).trans hx))

/-- The collar of a boundary component and its disc make a disc bounded by the other end of the
collar. -/
theorem exists_isDiscMap {e : Circle × ℝ → S}
    (he : ContinuousOn e (univ ×ˢ Icc 0 1)) (hinj : InjOn e (univ ×ˢ Icc 0 1))
    {b : ConnectedComponents ((𝓡∂ 2).boundary S)}
    (hb : e '' (univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) :
    ∃ D : ℂ → X, Canon.IsDiscMap D ∧ D '' sphere 0 1 = c.map '' (e '' (univ ×ˢ {1})) := by
  obtain ⟨i, hi⟩ := c.exists_image_component_eq b
  rw [← hb, image_image] at hi
  have hmem : ∀ θ : Circle, ∃ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, c.disc i w = c.map
      (e (θ, 0)) := fun θ => by
    obtain ⟨w, hw, hwe⟩ := hi.subset ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, hwe⟩
  choose α hα using hmem
  have hsrc : ∀ (θ : Circle) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (θ, t) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    fun θ t ht => ⟨trivial, ht⟩
  have he0 : Continuous fun θ : Circle => e (θ, (0 : ℝ)) :=
    he.comp_continuous (continuous_id.prodMk continuous_const) fun θ => hsrc θ 0 (by simp)
  have hαc : Continuous α := by
    have hemb : IsClosedEmbedding fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => c.disc i w :=
      ((c.contMDiff_disc i).continuous.comp continuous_subtype_val).isClosedEmbedding
        fun _ _ h => Subtype.ext (c.injective_disc i h)
    rw [hemb.isInducing.continuous_iff]
    simp only [comp_def, hα]
    exact c.contMDiff_map.continuous.comp he0
  have hαb : Bijective α := by
    refine ⟨fun θ θ' h => ?_, fun w => ?_⟩
    · have h1 : c.map (e (θ, 0)) = c.map (e (θ', 0)) := by rw [← hα, h, hα]
      exact congrArg Prod.fst (hinj (hsrc θ 0 (by simp)) (hsrc θ' 0 (by simp)) (c.injective_map h1))
    · obtain ⟨⟨θ, t⟩, ⟨-, rfl : t = 0⟩, hθ⟩ := hi.superset (mem_image_of_mem _ w.2)
      exact ⟨θ, Subtype.ext (c.injective_disc i ((hα θ).trans hθ))⟩
  let αe : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective α hαb) hαc
  have hαe : ∀ w, c.map (e (αe.symm w, 0)) = c.disc i w := fun w => by
    rw [← hα]
    exact congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => c.disc i v)
        (αe.apply_symm_apply w)
  let iso : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  let dir : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => if h : z = 0 then α 1 else
    ⟨‖z‖⁻¹ • iso z, by simp [norm_smul, norm_ne_zero_iff.2 h]⟩
  have hdir : ∀ z, z ≠ 0 → (dir z : EuclideanSpace ℝ (Fin 2)) = ‖z‖⁻¹ • iso z := fun z hz => by
      simp [dir, hz]
  let D : ℂ → X := fun z => if ‖z‖ ≤ 1 / 2 then c.disc i ((2 : ℝ) • iso z) else
    c.map (e (αe.symm (dir z), 2 * ‖z‖ - 1))
  have hDout : ∀ z, 1 / 2 ≤ ‖z‖ → D z = c.map (e (αe.symm (dir z), 2 * ‖z‖ - 1)) := by
    intro z hz
    rcases hz.eq_or_lt with h | h
    · have h0 : z ≠ 0 := fun h0 => by simp [h0] at h
      simp only [D, ← h, le_refl, if_true]
      rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hαe, hdir z h0, ← h]
      norm_num
    · exact if_neg (not_le.2 h)
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · have hcov : closedBall (0 : ℂ) 1 = closedBall 0 (1 / 2) ∪ {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      ext z
      simp only [mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
      exact ⟨fun h => (le_total ‖z‖ (1 / 2)).imp id fun h' => ⟨h', h⟩,
        fun h => h.elim (fun h => h.trans (by norm_num)) And.right⟩
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    · exact ((c.contMDiff_disc i).continuous.comp (iso.continuous.const_smul (2 : ℝ)))
        |>.continuousOn.congr fun z hz => if_pos (by simpa using hz)
    · have hne : ∀ z ∈ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, z ≠ 0 := fun z hz h => by
        simp [h] at hz
        linarith [hz]
      have hd : ContinuousOn dir {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (((continuous_norm.continuousOn).inv₀ fun z hz => norm_ne_zero_iff.2 (hne z hz)).smul
          iso.continuous.continuousOn).congr fun z hz => hdir z (hne z hz)
      refine (c.contMDiff_map.continuous.comp_continuousOn (he.comp
        ((αe.symm.continuous.comp_continuousOn hd).prodMk
          ((continuous_norm.continuousOn.const_smul (2 : ℝ)).sub continuousOn_const)) ?_)).congr
        fun z hz => hDout z hz.1
      exact fun z hz => ⟨trivial, by simp; linarith [hz.1], by simp; linarith [hz.2]⟩
  · intro z hz w hw h
    rw [mem_closedBall_zero_iff] at hz hw
    have key : ∀ z w : ℂ, ‖z‖ < 1 / 2 → 1 / 2 ≤ ‖w‖ → D z ≠ D w := fun z w hz hw h => by
      rw [show D z = c.disc i ((2 : ℝ) • iso z) from if_pos hz.le, hDout w hw] at h
      have := c.one_le_norm_of_eq h.symm
      rw [norm_smul, iso.norm_map, Real.norm_two] at this
      linarith
    rcases lt_or_ge ‖z‖ (1 / 2) with hz' | hz' <;> rcases lt_or_ge ‖w‖ (1 / 2) with hw' | hw'
    · simp only [D, hz'.le, hw'.le, if_true] at h
      exact iso.injective
          (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (two_ne_zero' ℝ) (c.injective_disc i h))
    · exact absurd h (key z w hz' hw')
    · exact absurd h.symm (key w z hw' hz')
    · rw [hDout z hz', hDout w hw'] at h
      have h1 := hinj (hsrc _ _ ⟨by linarith, by linarith⟩) (hsrc _ _ ⟨by linarith, by linarith⟩)
        (c.injective_map h)
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      have hn : ‖z‖ = ‖w‖ := by simpa using h3
      have hz0 : z ≠ 0 := fun h => by norm_num [h] at hz'
      have hw0 : w ≠ 0 := fun h => by norm_num [h] at hw'
      have h4 := congrArg Subtype.val (αe.symm.injective h2)
      rw [hdir z hz0, hdir w hw0, hn] at h4
      exact iso.injective
        (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (inv_ne_zero (norm_ne_zero_iff.2 hw0)) h4)
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ = 1 := by simpa using hz
      rw [hDout z (by rw [hz']; norm_num), hz']
      norm_num
    · rintro ⟨_, ⟨⟨θ, t⟩, ⟨-, rfl : t = 1⟩, rfl⟩, rfl⟩
      have hn : ‖iso.symm (αe θ : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      refine ⟨iso.symm (αe θ : EuclideanSpace ℝ (Fin 2)), by simp, ?_⟩
      have h0 : iso.symm (αe θ : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by simp [h] at hn
      rw [hDout _ (by rw [hn]; norm_num), hn]
      have hd : dir (iso.symm (αe θ : EuclideanSpace ℝ (Fin 2))) = αe θ := Subtype.ext
          (by simp [hdir _ h0, hn])
      rw [hd, αe.symm_apply_apply]
      norm_num

end Capping

/-! ### The class of the band over a curve bounding a disc -/

/-- The vertical band over a smooth curve of a closed oriented connected surface that bounds a
topological disc has the class of a trivial knot. -/
theorem mk_ofSet_prod_of_isDiscMap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (o : Manifold.Orientation (𝓡 2) X) (A : ℂˣ) {γ : ℝ → punctured (∅ : Set X)}
    (hγ : Skein.KCF.IsLoop (𝓡 2) γ) {D : ℂ → X} (hD : Canon.IsDiscMap D)
    (hDγ : D '' sphere 0 1 = range (Subtype.val ∘ γ)) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set X))))
        ℂ A (Skein.FramedLink.ofSet ((𝓡 2).prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1)) =
      -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) •
        Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set X)))) ℂ A ∅) := by
  let T : Canon.ClosedOrientedManifold 2 := { carrier := X, orientation := o.toOther }
  let δ : Canon.SimpleClosedCurve (𝓡 2) T.carrier :=
    { toFun := Subtype.val ∘ γ
      contMDiff_toFun := contMDiff_subtype_val.comp hγ.contMDiff
      periodic := fun t => congrArg Subtype.val (hγ.periodic t)
      injective_mod := fun s t h => hγ.eq_add_int s t (Subtype.ext h)
      immersion := fun t h => hγ.mfderiv_ne_zero t (by
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Subtype.val ∘ γ : ℝ → X) t =
            mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t := by
          rw [mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
            (hγ.contMDiff.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
          exact ContinuousLinearMap.id_comp _
        exact ContinuousLinearMap.ext_ring (by rw [← h1]; exact h)) }
  have : ConnectedSpace T.carrier := ‹ConnectedSpace X›
  obtain ⟨g, hg, hgs, hgd, -, hgS⟩ := δ.exists_planeChart_of_isDiscMap hD hDγ
  let iso : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  let Lc : (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ := iso.symm.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 / 3 : ℝ) (by norm_num)))
  have hLc : ∀ y, Lc y = (2 / 3 : ℝ) • iso.symm y := fun y => rfl
  have hgl : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun y => g (Lc y) : EuclideanSpace ℝ (Fin 2) → X) :=
    hgs.comp (Lc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).contDiff.contMDiff
  let ψ : EuclideanSpace ℝ (Fin 2) → punctured (∅ : Set X) := fun y =>
      ⟨g (Lc y), mem_punctured_empty _⟩
  have hψ : ContMDiff (𝓡 2) (𝓡 2) ∞ ψ := (ContMDiff.subtypeVal_comp_iff _ _).1 hgl
  have hbij : ∀ y, Bijective (mfderiv (𝓡 2) (𝓡 2) ψ y) := by
    intro y
    have h1 : mfderiv (𝓡 2) (𝓡 2) (fun y => g (Lc y) : EuclideanSpace ℝ (Fin 2) → X) y =
        mfderiv (𝓡 2) (𝓡 2) ψ y := by
      rw [show (fun y => g (Lc y) : EuclideanSpace ℝ (Fin 2) → X) = Subtype.val ∘ ψ from rfl,
        mfderiv_comp y ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
          (hψ.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
      exact ContinuousLinearMap.id_comp _
    have hLd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) Lc y :=
      (Lc.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    rw [← h1, show (fun y => g (Lc y) : EuclideanSpace ℝ (Fin 2) → X) = g ∘ Lc from rfl,
      mfderiv_comp y (hgs.mdifferentiableAt (by simp)) hLd,
      mfderiv_eq_fderiv, Lc.fderiv]
    exact (Canon.bijective_mfderiv_of_injective (S := T) (hgd _)).comp Lc.bijective
  have hinj : InjOn ψ {x | ∀ k, |x k| ≤ 3} := fun y _ y' _ h =>
    Lc.injective (hg.injective (congrArg Subtype.val h))
  have himg : ψ '' sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) = range γ := by
    refine Subtype.val_injective.image_injective ?_
    rw [image_image, ← range_comp]
    show (fun y => g (Lc y)) '' sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) = δ.range
    rw [← hgS, ← image_image g Lc]
    refine congrArg (image g) (ext fun z => ⟨?_, fun hz => ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy ⊢
      rw [hLc, norm_smul, iso.symm.norm_map, hy]
      norm_num
    · refine ⟨(3 / 2 : ℝ) • iso z, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm] at hz ⊢
        rw [norm_smul, iso.norm_map, hz]
        norm_num
      · rw [hLc, map_smul, iso.symm_apply_apply, smul_smul]
        norm_num
  have h := Skein.SkeinModule.mk_ofSet_circle_chart
    (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set X)))) ℂ A hψ hbij hinj
  rwa [himg] at h

/-! ### The relations of colour zero -/

section Relators

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
      [IsManifold (𝓡 2) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X} {n : ℕ}

/-- The bordered surface in the capped one, between the punctured surfaces without marked
points, thickened. -/
def Capping.thickMap (κ : Capping S X n) :
    punctured (∅ : Set S) × ℝ → punctured (∅ : Set X) × ℝ :=
  Prod.map (opensMap _ _ κ.map fun _ => mem_punctured_empty _) id

omit [CompactSpace S] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The thickened map is smooth, injective and preserves orientation. -/
theorem Capping.thickMap_spec (κ : Capping S X n) (hκ : o.Preserves o' κ.map) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ.thickMap ∧ Injective κ.thickMap ∧
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))).Preserves
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) κ.thickMap :=
  ⟨(contMDiff_opensMap κ.contMDiff_map _).prodMap contMDiff_id,
    (injective_opensMap κ.injective_map _).prodMap injective_id,
    Skein.preserves_prodMap_id_of_contMDiff (contMDiff_opensMap κ.contMDiff_map _)
      (preserves_opensMap κ.contMDiff_map hκ _)⟩

/-- A relation of colour `0` along the boundary goes to zero. -/
theorem Capping.map_eq_zero_of_mem_boundaryRelators (κ : Capping S X n)
    (hκ : o.Preserves o' κ.map) (A : ℂˣ)
    {x : Skein.SkeinModule
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A}
    (hx : x ∈ boundaryRelators
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A fun _ => 0) :
    Skein.SkeinModule.map _
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) ℂ A κ.thickMap
      x = 0 := by
  obtain ⟨L, L', e, b, hec, hei, heb, -, hL, hL', rfl⟩ := hx
  obtain ⟨hG, hGi, hGo⟩ := κ.thickMap_spec hκ
  have : T2Space S := T2Space.of_injective_continuous κ.injective_map κ.contMDiff_map.continuous
  -- the parallel curve
  let C : Set (punctured (∅ : Set S)) := Subtype.val ⁻¹' (e '' (univ ×ˢ {1}))
  let c₁ : Circle → punctured (∅ : Set S) := fun θ =>
    ⟨e (θ, (1 : ℝ)), mem_punctured_empty _⟩
  have he1 : Continuous c₁ :=
    (hec.comp_continuous (continuous_id.prodMk continuous_const)
      fun θ => ⟨trivial, by simp⟩).subtype_mk _
  have hCr : C = range c₁ := by
    ext ⟨y, hy⟩
    simp [C, c₁]
  have hCconn : IsConnected (C ×ˢ Icc (-1 : ℝ) 1) := by
    rw [hCr]
    exact (isConnected_range he1).prod (isConnected_Icc (by norm_num))
  have hCcl : IsClosed (C ×ˢ Icc (-1 : ℝ) 1) := by
    rw [hCr]
    exact ((isCompact_range he1).prod isCompact_Icc).isClosed
  have hLC : ∀ p ∈ (L : Set (punctured (∅ : Set S) × ℝ)), p.1 ∉ C := by
    rintro p hp ⟨q, ⟨-, hq⟩, hqp⟩
    refine disjoint_left.1 hL (mem_image_of_mem _ hp) ⟨⟨q, ⟨trivial, ?_⟩, hqp⟩, trivial⟩
    rw [mem_singleton_iff.1 hq]
    simp
  have hL'eq : (L' : Set (punctured (∅ : Set S) × ℝ)) =
      (L : Set (punctured (∅ : Set S) × ℝ)) ∪ C ×ˢ Icc (-1 : ℝ) 1 := by
    refine (Subtype.val_injective.prodMap injective_id).image_injective ?_
    rw [image_union, prodMap_image_prod, image_id,
      show Subtype.val '' C = e '' (univ ×ˢ {1}) from
        image_preimage_eq_of_subset fun y _ => ⟨⟨y, mem_punctured_empty y⟩, rfl⟩]
    exact hL'
  -- its band is a band of `L'`
  obtain ⟨m, b', hb', hb'eq₀⟩ := L'.exists_bands
  have hb'eq : (L' : Set (punctured (∅ : Set S) × ℝ)) = Skein.bandSet b' := hb'eq₀
  have hLcl : IsClosed (L : Set (punctured (∅ : Set S) × ℝ)) := by
    obtain ⟨k, bL, hbL, hLb₀⟩ := L.exists_bands
    have hLb : (L : Set (punctured (∅ : Set S) × ℝ)) = Skein.bandSet bL := hLb₀
    rw [hLb, Skein.bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hbL.isCompact_band i).isClosed
  obtain ⟨i₀, hi₀⟩ := exists_band_eq_of_isConnected hb' hCconn hCcl hLcl
    (disjoint_left.2 fun p hp hpL => hLC p hpL hp.1) (hb'eq.symm.trans hL'eq)
  have hb1 : Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b' i₀ :=
    hb'.reindex (σ := fun _ : Fin 1 => i₀) (injective_of_subsingleton _)
  have hb2 := hb1.comp_of_injOn hG hGi.injOn
    (fun p _ => Skein.injective_mfderiv_of_preservesAt (hGo p))
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  set C' : Set (punctured (∅ : Set X)) :=
    opensMap (punctured (∅ : Set S)) _ κ.map (fun _ => mem_punctured_empty _) '' C with hC'
  have hb2set : C' ×ˢ Icc (-1 : ℝ) 1 =
      Skein.bandSet fun (_ : Fin 1) p => κ.thickMap (b' i₀ p) := by
    rw [Skein.bandSet_comp, Skein.bandSet_eq_iUnion,
      show (⋃ i, Skein.band (fun _ : Fin 1 => b' i₀) i) = Skein.band b' i₀ from iUnion_const _]
    rw [hi₀, Capping.thickMap, prodMap_image_prod, image_id]
  obtain ⟨γ, hγ, -, hγU⟩ := Skein.exists_isLoop_of_prod_Icc_eq_bandSet hb2 hb2set
  have hγC : C' = range (γ default) := hγU.trans (iSup_unique _)
  -- the disc
  obtain ⟨D, hD, hDC⟩ := κ.exists_isDiscMap hec hei heb
  have hval : Subtype.val '' C' = κ.map '' (e '' (univ ×ˢ {1})) := by
    rw [hC', image_image]
    show (fun y : (punctured (∅ : Set S)) => κ.map y) '' C = _
    rw [← image_image κ.map Subtype.val,
      image_preimage_eq_of_subset fun y _ => ⟨⟨y, mem_punctured_empty y⟩, rfl⟩]
  have hclass := mk_ofSet_prod_of_isDiscMap o' A (hγ default) hD
    (by rw [hDC, ← hval, hγC, range_comp])
  rw [← hγC] at hclass
  -- the product
  set U := Skein.FramedLink.ofSet ((𝓡 2).prod 𝓘(ℝ, ℝ)) (C' ×ˢ Icc (-1 : ℝ) 1) with hU
  have hUc : (U : Set (punctured (∅ : Set X) × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1 :=
    Skein.FramedLink.coe_ofSet ⟨1, _, hb2, hb2set⟩
  have hd : Disjoint (Prod.fst '' ((L.map κ.thickMap : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set X) × ℝ)) :
      Set (punctured (∅ : Set X) × ℝ))) (Prod.fst '' (U : Set (punctured (∅ : Set X) × ℝ))) := by
    rw [Skein.FramedLink.coe_map hG hGi hGo, hUc, hC', disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨⟨_, t⟩, ⟨⟨s, hs, rfl⟩, -⟩, h⟩
    exact hLC p hp ((Subtype.ext (κ.injective_map (congrArg Subtype.val h)) : s = p.1) ▸ hs)
  have hprod := Skein.SkeinAlgebra.mk_mul_mk_of_disjoint
    (o'.restrictOpens (punctured (∅ : Set X))) ℂ A hd (U := L'.map κ.thickMap) (by
      rw [Skein.FramedLink.coe_map hG hGi hGo, Skein.FramedLink.coe_map hG hGi hGo, hUc, hL'eq,
        image_union, hC', Capping.thickMap, prodMap_image_prod, image_id])
  rw [hU, hclass, ← Skein.SkeinAlgebra.one_def, mul_neg, mul_smul_comm, mul_one] at hprod
  rw [map_sub, map_smul, Skein.SkeinModule.map_mk hG hGi hGo,
    Skein.SkeinModule.map_mk hG hGi hGo, ← hprod, sub_eq_zero]
  simp only [peripheralValue, mul_zero, zero_add, ← pow_two, Units.val_inv_eq_inv_val, neg_smul]

end Relators

end QuantumRep
