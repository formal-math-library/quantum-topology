/-
The orientation of the level set around a shadow as a closed manifold.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.FlatOrientation
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.Existence

/-!
# The oriented level set

A smoothing of the boundary moved to the level set preserves orientation on every flat
tetrahedron of the level set that makes a positive simplex behind a point of weight more than one
half, such as a vertex of the shadow.

## Main definitions

* `Canon.ShadowRow.openCoords`: the open coordinate tetrahedron.

## Main results

* `Canon.ShadowRow.exists_sectionCoords`: coordinates of a simplex cut by the level.
* `Canon.ShadowRow.preservingAt_of_flat`: the orientation on a flat tetrahedron.
* `Canon.ShadowRow.exists_levelManifold`: the level set as a closed oriented manifold.
-/

open Set Filter Topology Function Geometry Geometry.SimplicialComplex HandleCalculus
open Canon.GluingSpines
open Geometry.SimplicialComplex.Orientation (simplexPoint simplexPoint_eq_sum)
open scoped Matrix Manifold ContDiff

noncomputable section

namespace Canon.ShadowRow

/-- The open coordinate tetrahedron of space. -/
def openCoords : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (∀ i, 0 < v i) ∧ 0 < 1 - ∑ i, v i}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {W K : SimplicialComplex ℝ E} {X : Set E}

omit [DecidableEq E] in
/-- On a simplex the weight is affine. -/
theorem exists_affine_weight {σ : Finset E} (hσ : σ ∈ K.faces) (X : Set E) :
    ∃ B : E →ᴬ[ℝ] ℝ, (∀ v ∈ σ, B v = X.indicator (1 : E → ℝ) v) ∧
      ∀ x ∈ convexHull ℝ (σ : Set E), weightIn K X x = B x := by
  obtain ⟨B, hB⟩ := exists_affine_interpolation (K.indep hσ) (X.indicator (1 : E → ℝ))
  refine ⟨B, hB, fun x hx => ?_⟩
  obtain ⟨-, -, h1, hsum⟩ := bary_spec hσ hx
  conv_rhs => rw [← hsum, affine_sum_smul B h1]
  rw [weightIn, vertexMap_eq_sum hσ hx]
  exact Finset.sum_congr rfl fun z hz => by rw [hB z hz]

/-- A pentatope is coordinatised by five of its points, four of them on the level,
and the middle of these four lies in its open simplex. -/
theorem exists_sectionCoords {σ : Finset E} (hσ : σ ∈ K.faces) (hσc : σ.card = 5)
    {q : Fin 5 → E} (hqi : AffineIndependent ℝ q) (hqσ : ∀ i, q i ∈ convexHull ℝ (σ : Set E))
    (hlev : ∀ i : Fin 4, q i.succ ∈ levelSet K X) :
    ∃ A : Fin 5 → E →ᴬ[ℝ] ℝ,
      (∀ x ∈ convexHull ℝ (σ : Set E), ∑ i, A i x = 1 ∧ ∑ i, A i x • q i = x ∧
        weightIn K X x = 1 / 2 + A 0 x * (weightIn K X (q 0) - 1 / 2)) ∧
      (∀ i l, A i (q l) = if l = i then 1 else 0) ∧
      ∑ i : Fin 4, (1 / 4 : ℝ) • q i.succ ∈ openFace σ := by
  classical
  obtain ⟨k, hk, hkσ⟩ := exists_listing hσc
  have hr : range k = (σ : Set E) := by rw [← hkσ]; simp
  obtain ⟨M, hM0, hM1, hMq⟩ := exists_coords k (p := q) (by simpa [hkσ] using hqσ)
  have hdet : IsUnit M.det := (det_ne_zero hM1 hMq hqi).isUnit
  choose A hA using fun i : Fin 5 =>
    exists_affine_interpolation (K.indep hσ) fun z => M⁻¹ (invFun k z) i
  obtain ⟨B, hB, hBw⟩ := exists_affine_weight hσ X
  have hkm : ∀ j, k j ∈ σ := fun j => hkσ ▸ Finset.mem_image_of_mem k (Finset.mem_univ j)
  have hAv : ∀ (β : Fin 5 → ℝ), ∑ j, β j = 1 → ∀ i,
      A i (∑ j, β j • k j) = (β ᵥ* M⁻¹) i := fun β hβ i => by
    rw [affine_map_finsetSum (A i) Finset.univ hβ k]
    show ∑ j, β j • A i (k j) = ∑ j, β j * M⁻¹ j i
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA i _ (hkm j), leftInverse_invFun hk j, smul_eq_mul]
  have hspec : ∀ x ∈ convexHull ℝ (σ : Set E), ∑ i, A i x = 1 ∧ ∑ i, A i x • q i = x ∧
      weightIn K X x = 1 / 2 + A 0 x * (weightIn K X (q 0) - 1 / 2) := fun x hx => by
    obtain ⟨β, hβ, rfl⟩ := exists_stdSimplex_of_mem_convexHull (hr.symm ▸ hx : x ∈ _)
    have hγ : (β ᵥ* M⁻¹) ᵥ* M = β := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hdet, Matrix.vecMul_one]
    set γ := β ᵥ* M⁻¹
    have h1 : ∑ i, γ i = 1 := by
      rw [← hβ.2, ← hγ]
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hM1]
    have h2 : ∑ i, γ i • q i = ∑ j, β j • k j := by
      rw [← hγ]
      simp only [hMq, Matrix.vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]
      exact Finset.sum_comm
    refine ⟨by simp [hAv β hβ.2, h1, γ], by simpa [hAv β hβ.2] using h2, ?_⟩
    rw [hAv β hβ.2, hBw _ hx, ← h2, affine_map_finsetSum B Finset.univ h1 q, Fin.sum_univ_succ]
    simp only [smul_eq_mul, ← hBw _ (hqσ _), (hlev _).2]
    rw [← Finset.sum_mul]
    rw [Fin.sum_univ_succ] at h1
    linear_combination (1 / 2 : ℝ) * h1
  have hAq : ∀ i l, A i (q l) = if l = i then 1 else 0 := fun i l => by
    rw [hMq l, hAv _ (hM1 l)]
    exact (congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) l) i).trans (Matrix.one_apply ..)
  have hpos : ∀ j, 0 < ∑ i : Fin 4, (1 / 4 : ℝ) * M i.succ j := fun j => by
    refine (Finset.sum_nonneg fun i _ => by have := hM0 i.succ j; positivity).lt_of_ne fun h => ?_
    have hz : ∀ i : Fin 4, M i.succ j = 0 := fun i => by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        have := hM0 i.succ j; positivity).1 h.symm i (Finset.mem_univ i)
    have hne : ∀ j', M⁻¹ j' 0 ≠ 0 := fun j' h0 => by
      have := (hspec _ (subset_convexHull ℝ _ (hkm j'))).2.2
      rw [hBw _ (subset_convexHull ℝ _ (hkm j')), hB _ (hkm j'), hA 0 _ (hkm j'),
        leftInverse_invFun hk j', h0, zero_mul, add_zero] at this
      exact indicator_one_ne_half X (k j') this
    have hmul : ∀ j', M⁻¹ j' 0 * M 0 j = if j' = j then 1 else 0 := fun j' => by
      rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul M hdet, Matrix.mul_apply,
        Fin.sum_univ_succ]
      simp [hz]
    obtain ⟨j', hj'⟩ := exists_ne j
    have h0 := hmul j'
    rw [if_neg hj', mul_eq_zero, or_iff_right (hne j')] at h0
    simpa [h0] using hmul j
  refine ⟨A, hspec, hAq, fun z => ∑ i : Fin 4, (1 / 4 : ℝ) * M i.succ (invFun k z),
    fun z _ => hpos _, ?_, ?_⟩
  · rw [← hkσ, Finset.sum_image hk.injOn]
    simp only [leftInverse_invFun hk _]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hM1]
  · rw [← hkσ, Finset.sum_image hk.injOn]
    simp only [leftInverse_invFun hk _]
    simp only [hMq, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The open coordinate tetrahedron is open. -/
theorem isOpen_openCoords : IsOpen openCoords := by
  have h : openCoords = (⋂ i : Fin 3, {v : EuclideanSpace ℝ (Fin 3) | 0 < v i}) ∩
      {v | 0 < 1 - ∑ i, v i} := by
    ext v
    simp [openCoords]
  rw [h]
  exact (isOpen_iInter_of_finite fun i : Fin 3 =>
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isOpen_lt continuous_const (continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The open coordinate tetrahedron is connected. -/
theorem isPreconnected_openCoords : IsPreconnected openCoords := by
  refine Convex.isPreconnected fun v hv w hw a b ha hb hab => ⟨fun i => ?_, ?_⟩
  · have := hv.1 i
    have := hw.1 i
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp_all
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rcases eq_or_lt_of_le ha with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hw.2
    · nlinarith [mul_pos ha hv.2, mul_nonneg hb hw.2.le]

variable {oW : W.Orientation 4} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {h : (W.boundary 4).space ≃ₜ M}

/-- **The orientation on a flat tetrahedron.**  The smoothing moved to the level set preserves
orientation inside every tetrahedron of it in a simplex that makes a positive simplex behind a
point of weight more than one half. -/
theorem preservingAt_of_flat (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hs : oW.IsBoundarySmoothing h o) (hK : K.faces.Finite) (hsub : IsSubdivision K W) {G : E → E}
    (hG : IsPiecewiseAffineBijOn G W.space {y ∈ K.space | 1 / 2 ≤ weightIn K X y})
    (hsign : HasSign oW oW G W.space 1) (e : (W.boundary 4).space ≃ₜ levelSet K X)
    (he : ∀ x, (e x : E) = G x) {σ : Finset E} (hσ : σ ∈ K.faces) {q : Fin 5 → E} {c : ℝ}
    (hqσ : ∀ i, q i ∈ convexHull ℝ (σ : Set E)) (hc : oW.HasSignedVolume q c) (hc0 : 0 < c)
    (hlev : ∀ i : Fin 4, q i.succ ∈ levelSet K X) (hgt : 1 / 2 < weightIn K X (q 0))
    {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ∀ v ∈ openCoords, ∀ z : levelSet K X,
      (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = h (e.symm z))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ openCoords) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) o.toOther f v := by
  classical
  have hKm : K.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsub.space_eq ▸ bijOn_id _⟩
  have hqi : AffineIndependent ℝ q := hc.ne_zero_iff.1 hc0.ne'
  have hσc : σ.card = 5 := by
    refine le_antisymm (card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hKm hσ) ?_
    have hind : AffineIndependent ℝ ((↑) : ↥(Finset.univ.image q) → E) := by
      have h := hqi.range
      rw [show range q = ((Finset.univ.image q : Finset E) : Set E) by simp] at h
      exact h
    have := hind.card_le_card_of_subset_affineSpan (t := σ) fun z hz => by
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hz
      obtain ⟨i, rfl⟩ := hz
      exact convexHull_subset_affineSpan _ (hqσ i)
    simpa [Finset.card_image_of_injective _ hqi.injective] using this
  obtain ⟨A, hA, hAq, hmid⟩ := exists_sectionCoords hσ hσc hqi hqσ hlev
  set q' : Fin 4 → E := fun i => q i.succ
  -- the coordinates of the facet
  set cw : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun v => Fin.cons (1 - ∑ i, v i) fun i => v i
  have hcw : ∀ v, ∑ j, cw v j = 1 := fun v => by simp [cw, Fin.sum_univ_succ]
  have hcw0 : ∀ {v}, v ∈ openCoords → ∀ j, 0 < cw v j := fun hv =>
    Fin.cases (by simpa [cw] using hv.2) fun i => by simpa [cw] using hv.1 i
  have hin : ∀ {v}, v ∈ openCoords → simplexPoint q' v ∈ convexHull ℝ (σ : Set E) := fun hv => by
    rw [simplexPoint_eq_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => (hcw0 hv j).le) (hcw _) fun j _ => hqσ j.succ
  have hAv : ∀ v, A 0 (simplexPoint q' v) = 0 ∧
      ∀ j : Fin 4, A j.succ (simplexPoint q' v) = cw v j := fun v => by
    rw [simplexPoint_eq_sum]
    refine ⟨?_, fun j => ?_⟩ <;> rw [affine_map_finsetSum _ Finset.univ (hcw v) q']
    · simp [q', hAq, Fin.succ_ne_zero]
    · simp [q', hAq, cw, Fin.succ_inj]
  have hlvl : ∀ {v}, v ∈ openCoords → simplexPoint q' v ∈ levelSet K X := fun hv => by
    refine ⟨K.convexHull_subset_space hσ (hin hv), ?_⟩
    rw [(hA _ (hin hv)).2.2, (hAv _).1, zero_mul, add_zero]
  have hinjq : InjOn (simplexPoint q') openCoords := fun v _ v' _ hvv => by
    ext i
    simpa [cw] using ((hAv v).2 i.succ).symm.trans (hvv ▸ (hAv v').2 i.succ)
  have hfc : ContinuousOn f openCoords := by
    have : ContinuousOn (fun v => if hv : simplexPoint q' v ∈ levelSet K X
        then h (e.symm ⟨_, hv⟩) else f v) openCoords := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he' : Continuous fun v : openCoords =>
          (⟨simplexPoint q' v, hlvl v.2⟩ : levelSet K X) :=
        Continuous.subtype_mk ((continuous_iff_continuousAt.2 fun v =>
          (Geometry.SimplicialComplex.Orientation.hasStrictFDerivAt_simplexPoint q' v).continuousAt
          ).comp continuous_subtype_val) _
      exact ((h.continuous.comp e.symm.continuous).comp he').congr fun v => by
        simp [Set.domRestrict, hlvl v.2]
    exact this.congr fun v hv => (hf v hv ⟨_, hlvl hv⟩ rfl).trans (by simp [hlvl hv])
  have hfi : InjOn f openCoords := fun v hv v' hv' hvv => by
    rw [hf v hv ⟨_, hlvl hv⟩ rfl, hf v' hv' ⟨_, hlvl hv'⟩ rfl] at hvv
    exact hinjq hv hv' (congrArg Subtype.val (e.symm.injective (h.injective hvv)))
  -- an open part of the level set inside the facet
  obtain ⟨U, hU, hzU, hUσ⟩ := exists_star_nhds hK hσ hmid
  set O : Set E := U ∩ ⋂ j : Fin 4, {x | 0 < A j.succ x}
  have hO : IsOpen O := hU.inter (isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (A j.succ).continuous)
  have hOσ : ∀ x ∈ K.space ∩ O, x ∈ convexHull ℝ (σ : Set E) := fun x hx => by
    obtain ⟨r, hr, hσr, hxr⟩ := hUσ x ⟨hx.1, hx.2.1⟩
    rw [← Finset.eq_of_subset_of_card_le hσr
      (hσc.symm ▸ card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hKm hr)] at hxr
    exact openFace_subset_convexHull σ hxr
  have hvc : (WithLp.toLp 2 fun _ => 1 / 4 : EuclideanSpace ℝ (Fin 3)) ∈ openCoords :=
    ⟨fun i => by norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hne : (O ∩ levelSet K X).Nonempty := by
    refine ⟨_, ⟨?_, mem_iInter.2 fun j => ?_⟩, hlvl hvc⟩
    · convert hzU using 1
      rw [simplexPoint_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by
        refine Fin.cases ?_ (fun i => ?_) j
        · norm_num [q', Fin.sum_univ_three]
        · simp [q']
    · show 0 < A j.succ _
      rw [(hAv _).2]
      exact hcw0 hvc j
  obtain ⟨r, c', v₀, hr, hc'0, hrlev, hrgt, hrO, hrv, hpres⟩ :=
    exists_flatOrientation hW hs hK hsub hG hsign e he hO hne
  have hrK : ∀ i, r i ∈ K.space := fun i => by
    obtain ⟨u, N, hu, hN0, hN1, hrN, -⟩ := id hr
    rw [hsub.space_eq, hrN i]
    exact W.convexHull_subset_space hu.2 ((convex_convexHull ℝ _).sum_mem (fun j _ => hN0 i j)
      (hN1 i) fun j _ => subset_convexHull ℝ _ (Finset.mem_image_of_mem u (Finset.mem_univ j)))
  have hrσ : ∀ i, r i ∈ convexHull ℝ (σ : Set E) := fun i =>
    hOσ _ ⟨hrK i, hrO (subset_convexHull ℝ _ (mem_range_self i))⟩
  have hA0 : ∀ {x}, x ∈ convexHull ℝ (σ : Set E) → x ∈ levelSet K X → A 0 x = 0 := fun hx hxl => by
    have := (hA _ hx).2.2
    rw [hxl.2] at this
    exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_right (sub_pos.2 hgt).ne'
  have hApos : ∀ i (j : Fin 4), 0 < A j.succ (r i) := fun i j =>
    mem_iInter.1 (hrO (subset_convexHull ℝ _ (mem_range_self i))).2 j
  have hr0 : r 0 ∈ convexHull ℝ (range q) := by
    obtain ⟨h1, h2, h3⟩ := hA _ (hrσ 0)
    rw [← h2]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) h1
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)
    refine Fin.cases (not_lt.1 fun hn => ?_) (fun j => (hApos 0 j).le) i
    nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.2 hgt)]
  have hrq : ∀ i : Fin 4, r i.succ ∈ convexHull ℝ (range q') := fun i => by
    obtain ⟨h1, h2, -⟩ := hA _ (hrσ i.succ)
    rw [Fin.sum_univ_succ, hA0 (hrσ _) (hrlev i)] at h1 h2
    rw [zero_smul, zero_add] at h2
    rw [zero_add] at h1
    rw [← h2]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => (hApos _ j).le) h1
      fun j _ => subset_convexHull ℝ _ (mem_range_self j)
  obtain ⟨a₀, L, hL, -, hsp⟩ := exists_coordsChange hc hc0 hr hc'0 hr0 hrq
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => a₀ + L v
  have hTd : ∀ v, HasFDerivAt T L v := fun v => L.hasFDerivAt.const_add a₀
  have hev : ∀ᶠ v in 𝓝 v₀, T v ∈ openCoords := hrv.mono fun v hv => by
    have hin' : simplexPoint q' (T v) ∈ O := by
      rw [← hsp v]
      exact hrO (convexHull_mono (range_comp_subset_range Fin.succ r) hv.1)
    have hpos : ∀ j, 0 < cw (T v) j := fun j => (hAv (T v)).2 j ▸ mem_iInter.1 hin'.2 j
    exact ⟨fun i => by simpa [cw] using hpos i.succ, by simpa [cw] using hpos 0⟩
  have h₁ : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o.toOther (f ∘ T) v₀ :=
    hpres _ (hev.mono fun v hv z hz => hf _ hv z (hz.trans (hsp v)))
  have hTi : Injective T := fun x y hxy => by
    have hxy' : L x = L y := add_left_cancel hxy
    by_contra hne'
    exact hL.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hk => hne' (sub_eq_zero.1 (by
      rw [← Submodule.mem_bot (R := ℝ), ← hk, LinearMap.mem_ker]
      simp [hxy'])))
  have hTp : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3) T v₀ := by
    refine isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
      (mem_univ _) (continuous_const.add L.continuous).continuousOn hTi.injOn
      (hTd v₀).differentiableAt.mdifferentiableAt ?_
    rw [show differential (𝓡 3) (𝓡 3) T v₀ = L from (hTd v₀).hasMFDerivAt.mfderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hL
  exact ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
    (continuous_const.add L.continuous).continuousOn hTi.injOn isOpen_openCoords
    hev.self_of_nhds hfc hfi hTp).1 h₁).of_isPreconnected isOpen_openCoords
      isPreconnected_openCoords hfc hfi hev.self_of_nhds hv

/-- **The level set as a closed oriented manifold.**  A smoothing of the boundary, moved by the
bijection of the manifold onto the part of weight at least one half, makes the level set a closed
oriented manifold in which every flat tetrahedron that makes a positive simplex behind a point of
weight more than one half is positive. -/
theorem exists_levelManifold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {W K : SimplicialComplex ℝ E} {X : Set E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (oW : W.Orientation 4) (hX : IsFlatSimpleSubpolyhedron X W.space)
    (hcol : PolyhedronCollapses W.space X) (hK : K.faces.Finite) (hsub : IsSubdivision K W)
    (hfull : fullSet K X = X) :
    ∃ (Y : ClosedOrientedManifold 3) (Φ : levelSet K X ≃ₜ Y.carrier),
      (∃ (o' : Manifold.Orientation (𝓡 3) Y.carrier) (h' : (W.boundary 4).space ≃ₜ Y.carrier),
        oW.IsBoundarySmoothing h' o' ∧ Y.orientation = o'.toOther) ∧
      ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : EuclideanSpace ℝ (Fin 3) → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v := by
  classical
  obtain ⟨M, iM, cM, mM, o, h, hs⟩ := oW.exists_isBoundarySmoothing hW
  obtain ⟨G, e, hG, hsign, he⟩ := exists_levelHomeomorph hW oW hX hcol hK hsub hfull
  have : CompactSpace (W.boundary 4).space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (hW.1.subset fun s hs ↦ hs.1))
  have := h.compactSpace
  have := h.t2Space
  let Y : ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  exact ⟨Y, e.symm.trans h, ⟨o, h, hs, rfl⟩, fun σ hσ q c hq hc hc0 hl hgt f hf v hv =>
    preservingAt_of_flat hW hs hK hsub hG hsign e he hσ hq hc hc0 hl hgt hf hv⟩

end Canon.ShadowRow

end
