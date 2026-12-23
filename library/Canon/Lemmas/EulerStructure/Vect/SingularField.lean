/-
The singular field of a `C¹` triangulation of a three-manifold.
-/
import Canon.Lemmas.EulerStructure.Vect.Radial
import Canon.Lemmas.EulerStructure.Vect.SimplexFrame
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The singular field of a triangulation

When every simplex of a `C¹` triangulation of a three-manifold lies in a tetrahedron, the images
of the field `TriangulationB.barycentreField` fit together to a continuous field, which vanishes
at the barycentres only and has radial zeros at the vertices.

## Main definitions and results

* `EulerVect.IsPure`, `EulerVect.singularField`: the setting and the field.
* `EulerVect.continuous_singularField`, `EulerVect.singularField_eq_zero_iff`: its properties.
* `EulerVect.isCanonicalFieldOn_singularField`: it is the canonical field of the triangulation.
* `EulerVect.isRadialZero_singularField`: the zeros at the vertices.
-/

open Set Function Filter Asymptotics AbstractSimplicialComplex TriangulationB
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- Every simplex is the face of a tetrahedron. -/
def IsPure (T : TriangulationB M) : Prop :=
  ∀ s ∈ T.complex.faces, ∃ v : Fin 4 → Fin T.numVertices,
    Injective v ∧ Finset.univ.image v ∈ T.complex.faces ∧ s ⊆ Finset.univ.image v

/-- Every point lies in a tetrahedron. -/
theorem IsPure.exists_tetra (hp : IsPure T) (x : M) :
    ∃ v : Fin 4 → Fin T.numVertices, Injective v ∧ Finset.univ.image v ∈ T.complex.faces ∧
      (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) ∈ closedFace (Finset.univ.image v) := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  obtain ⟨v, hv, hvT, hsv⟩ := hp s hs
  exact ⟨v, hv, hvT, closedFace_mono hsv hx⟩

/-- The singular field kills nothing off the face and has sum zero on it. -/
theorem barycentreField_direction {n : ℕ} {t : Finset (Fin n)} {y : Fin n → ℝ}
    (hy : y ∈ closedFace t) :
    (∀ j, j ∉ t → barycentreField y j = 0) ∧ ∑ j, barycentreField y j = 0 := by
  refine ⟨fun j hj => by simp [barycentreField, hy.2 j hj], ?_⟩
  simp only [barycentreField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hy.1.2, one_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => pow_two _

/-- The closed simplices are closed. -/
theorem isClosed_simplex (s : Finset (Fin T.numVertices)) : IsClosed (T.simplex s) := by
  have e : closedFace s = stdSimplex ℝ (Fin T.numVertices) ∩
      ⋂ i, ⋂ _ : i ∉ s, {y | y i = 0} := by
    ext
    simp [closedFace]
  have h : IsClosed (closedFace s) := by
    rw [e]
    exact (isClosed_stdSimplex _ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  exact T.toHomeomorph.isClosedMap _ (h.preimage continuous_subtype_val)

variable [ChartedSpace E3 M] [Nonempty M]

/-- The singular field of the triangulation. -/
def singularField (hp : IsPure T) (x : M) : E3 :=
  simplexDeriv T (hp.exists_tetra x).choose
    (cornerCoord (hp.exists_tetra x).choose (T.toHomeomorph.symm x))
    (cornerCoord (hp.exists_tetra x).choose (barycentreField ↑(T.toHomeomorph.symm x)))

variable [IsManifold 𝓘(ℝ, E3) ∞ M] {v : Fin 4 → Fin T.numVertices}

/-- The singular field is computed in every tetrahedron through the point. -/
theorem singularField_eq (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T) (hv : Injective v)
    (hvT : Finset.univ.image v ∈ T.complex.faces) (y : T.complex.stdRealization)
    (hy : (y : Fin T.numVertices → ℝ) ∈ closedFace (Finset.univ.image v)) :
    singularField hp (T.toHomeomorph y) =
      simplexDeriv T v (cornerCoord v y) (cornerCoord v (barycentreField ↑y)) := by
  obtain ⟨hw, hwT, hwy⟩ := (hp.exists_tetra (T.toHomeomorph y)).choose_spec
  rw [singularField]
  generalize (hp.exists_tetra (T.toHomeomorph y)).choose = w at hw hwT hwy ⊢
  rw [T.toHomeomorph.symm_apply_apply] at hwy ⊢
  set t := Finset.univ.image v ∩ Finset.univ.image w
  have hyt : (y : Fin T.numVertices → ℝ) ∈ closedFace t := ⟨hy.1, fun i hi => by
    rcases Classical.em (i ∈ Finset.univ.image v) with h | h
    · exact hwy.2 i fun h' => hi (Finset.mem_inter.2 ⟨h, h'⟩)
    · exact hy.2 i h⟩
  have ht : t ∈ T.complex.faces := by
    refine T.down_closed _ hvT t Finset.inter_subset_left ?_
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : ∑ i, (y : Fin T.numVertices → ℝ) i = 1 := hyt.1.2
    simp [fun i => hyt.2 i (by simp [h])] at h1
  obtain ⟨g, hg, hgc, -⟩ := hT.2 t ht
  have hL := ((hgc y hyt).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  obtain ⟨hd, hd0⟩ := barycentreField_direction hyt
  exact (eq_simplexDeriv_apply hT hw hwT Finset.inter_subset_right hg hyt hL hd hd0).symm.trans
    (eq_simplexDeriv_apply hT hv hvT Finset.inter_subset_left hg hyt hL hd hd0)

/-- The singular field is the canonical field of the triangulation. -/
theorem isCanonicalFieldOn_singularField (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T)
    (A : Set M) : T.IsCanonicalFieldOn 𝓘(ℝ, E3) (fun x => singularField hp x) A := by
  intro s hs g hg y hy _ L hL
  obtain ⟨v, hv, hvT, hsv⟩ := hp s hs
  obtain ⟨hd, hd0⟩ := barycentreField_direction hy
  exact (singularField_eq hT hp hv hvT y (closedFace_mono hsv hy)).trans
    (eq_simplexDeriv_apply hT hv hvT hsv hg hy hL hd hd0).symm

/-- The singular field vanishes exactly at the barycentres. -/
theorem singularField_eq_zero_iff (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T) (x : M) :
    singularField hp x = 0 ↔ ∃ s ∈ T.complex.faces, T.IsBarycentre s x := by
  classical
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  obtain ⟨v, hv, hvT, htv⟩ := hp t ht
  have hyv := closedFace_mono htv hyt
  obtain ⟨hd, hd0⟩ := barycentreField_direction hyv
  rw [singularField_eq hT hp hv hvT y hyv, map_eq_zero_iff _
    (bijective_simplexDeriv hT hv hvT (mem_image_of_mem _ hyv)).injective]
  have hB : cornerCoord v (barycentreField ↑y) = 0 ↔
      barycentreField (y : Fin T.numVertices → ℝ) = 0 :=
    ⟨fun h => by rw [← cornerLin_cornerCoord hv hd hd0, h, map_zero],
      fun h => by rw [h, map_zero]⟩
  rw [hB]
  constructor
  · intro h
    set Q := ∑ j, (y : Fin T.numVertices → ℝ) j ^ 2 with hQ
    set s := Finset.univ.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0 with hs
    have hval : ∀ i ∈ s, (y : Fin T.numVertices → ℝ) i = Q := fun i hi => by
      have h1 := congrFun h i
      simp only [barycentreField, Pi.zero_apply, mul_eq_zero, sub_eq_zero] at h1
      exact (h1.resolve_left (Finset.mem_filter.1 hi).2).symm
    have hsum : (s.card : ℝ) * Q = 1 := by
      rw [← hyt.1.2, ← Finset.sum_filter_ne_zero, ← hs, Finset.sum_congr rfl hval,
        Finset.sum_const, nsmul_eq_mul]
    have hne : s.Nonempty := by
      by_contra h0
      simp [Finset.not_nonempty_iff_eq_empty.1 h0] at hsum
    refine ⟨s, T.down_closed t ht s (fun i hi =>
      mem_of_mem_closedFace_of_ne_zero hyt (Finset.mem_filter.1 hi).2) hne, y, fun i => ?_, rfl⟩
    split_ifs with hi
    · rw [hval i hi]
      exact eq_inv_of_mul_eq_one_right hsum
    · by_contra h0
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
  · rintro ⟨s, hs, z, hz, hzy⟩
    obtain rfl : z = y := T.toHomeomorph.injective hzy
    have hc : (s.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_pos.2 (T.nonempty_of_mem s hs)).ne'
    funext i
    simp only [barycentreField, hz, Pi.zero_apply]
    split_ifs with hi
    · rw [Finset.sum_congr rfl fun j _ => show (if j ∈ s then (s.card : ℝ)⁻¹ else 0) ^ 2 =
        if j ∈ s then ((s.card : ℝ)⁻¹) ^ 2 else 0 by split_ifs <;> simp,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring
    · simp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [FiniteDimensional ℝ W] in
/-- The differential of a tetrahedron read in the ambient space is continuous. -/
theorem continuousOn_ambient_simplexDeriv (hι : IsImmersion E3 ι)
    (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hv : Injective v)
    (hvT : Finset.univ.image v ∈ T.complex.faces) :
    ContinuousOn (fun z => ambient ι (simplexParam T v z) ∘L simplexDeriv T v z)
      (cornerSimplex v) := by
  have h : ContDiffOn ℝ 1 (ι ∘ simplexParam T v) (cornerSimplex v) :=
    ((hι.1.of_le (by simp)).comp_contMDiffOn (contMDiffOn_simplexParam hT hv hvT)).contDiffOn
  refine (h.continuousOn_fderivWithin (uniqueDiffOn_cornerSimplex hv) le_rfl).congr
    fun z hz => ?_
  have h1 : HasFDerivWithinAt (ι ∘ simplexParam T v)
      (ambient ι (simplexParam T v z) ∘L simplexDeriv T v z) (cornerSimplex v) z :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((hι.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
        (hasMFDerivWithinAt_simplexParam hT hv hvT hz))
  exact (h1.fderivWithin (uniqueDiffOn_cornerSimplex hv z hz)).symm

omit [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M] in
/-- The parametrisation at the coordinates of a point. -/
theorem simplexParam_cornerCoord (hv : Injective v) (y : T.complex.stdRealization)
    (hy : (y : Fin T.numVertices → ℝ) ∈ closedFace (Finset.univ.image v)) :
    simplexParam T v (cornerCoord v y) = T.toHomeomorph y := by
  rw [simplexParam, corner_cornerCoord hv hy, extendMap_apply]

omit [FiniteDimensional ℝ W] in
/-- The singular field is continuous. -/
theorem continuous_singularField (hι : IsImmersion E3 ι)
    (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T) :
    Continuous fun x => ambient ι x (singularField hp x) := by
  refine (locallyFinite_of_finite fun v : {v : Fin 4 → Fin T.numVertices //
    Injective v ∧ Finset.univ.image v ∈ T.complex.faces} =>
      T.simplex (Finset.univ.image v.1)).continuous ?_ (fun v => isClosed_simplex _) fun v => ?_
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨v, hv, hvT, hy⟩ := hp.exists_tetra x
    exact ⟨⟨v, hv, hvT⟩, _, hy, T.toHomeomorph.apply_symm_apply x⟩
  obtain ⟨v, hv, hvT⟩ := v
  have hm : MapsTo (fun x => cornerCoord v ↑(T.toHomeomorph.symm x))
      (T.simplex (Finset.univ.image v)) (cornerSimplex v) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp
  have hc : Continuous fun x => cornerCoord v ↑(T.toHomeomorph.symm x) :=
    (cornerCoord v).continuous.comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)
  have hB : Continuous (barycentreField : (Fin T.numVertices → ℝ) → _) :=
    continuous_pi fun i => by simp only [barycentreField]; fun_prop
  refine (((continuousOn_ambient_simplexDeriv hι hT hv hvT).comp hc.continuousOn hm).clm_apply
    (((cornerCoord v).continuous.comp (hB.comp (continuous_subtype_val.comp
      T.toHomeomorph.symm.continuous))).continuousOn)).congr ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [comp_apply, T.toHomeomorph.symm_apply_apply, ContinuousLinearMap.comp_apply,
    simplexParam_cornerCoord hv y hy, singularField_eq hT hp hv hvT y hy]

/-- Near a vertex the field of the standard simplex is the difference to the vertex. -/
theorem hasFDerivAt_barycentreField_single {n : ℕ} (i : Fin n) :
    HasFDerivAt barycentreField (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (Pi.single i 1) := by
  refine hasFDerivAt_pi'.2 fun j => ?_
  have hj : HasFDerivAt (fun y : Fin n → ℝ => y j) (ContinuousLinearMap.proj (R := ℝ) j)
      (Pi.single i (1 : ℝ)) := hasFDerivAt_apply j _
  have hQ : HasFDerivAt (fun y : Fin n → ℝ => ∑ k, y k ^ 2)
      (∑ k, (2 * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) • ContinuousLinearMap.proj (R := ℝ) k)
      (Pi.single i (1 : ℝ)) :=
    HasFDerivAt.fun_sum fun k _ => by
      simpa using (hasFDerivAt_apply (𝕜 := ℝ) k (Pi.single i (1 : ℝ) : Fin n → ℝ)).pow 2
  refine (hj.mul (hQ.sub hj)).congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
  simp only [Pi.single_apply]
  rcases eq_or_ne j i with rfl | h
  · simp [Pi.single_apply]
    ring
  · simp [Pi.single_apply, h]

/-- The field of the standard simplex vanishes at the vertices. -/
theorem barycentreField_single {n : ℕ} (i : Fin n) : barycentreField (Pi.single i 1) = 0 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [barycentreField, Pi.single_apply]
  · simp [barycentreField, h]

/-- At the vertices the singular field has radial zeros. -/
theorem isRadialZero_singularField
    (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T) {i : Fin T.numVertices}
    (y₀ : T.complex.stdRealization) (hy₀ : (y₀ : Fin T.numVertices → ℝ) = Pi.single i 1) :
    IsRadialZero (singularField hp) (T.toHomeomorph y₀) := by
  intro f hf
  set z := T.toHomeomorph y₀ with hz
  set c := extChartAt 𝓘(ℝ, E3) z
  have hcov : (⋃ v : {v : Fin 4 → Fin T.numVertices // Injective v ∧
      Finset.univ.image v ∈ T.complex.faces}, T.simplex (Finset.univ.image v.1)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨v, hv, hvT, hy⟩ := hp.exists_tetra x
    exact ⟨⟨v, hv, hvT⟩, _, hy, T.toHomeomorph.apply_symm_apply x⟩
  rw [← nhdsWithin_univ, ← hcov, nhdsWithin_iUnion, isLittleO_iff]
  refine fun ε hε => eventually_iSup.2 ?_
  rintro ⟨v, hv, hvT⟩
  revert ε
  rw [← isLittleO_iff]
  by_cases hzv : z ∈ T.simplex (Finset.univ.image v)
  swap
  · rw [(notMem_closure_iff_nhdsWithin_eq_bot).1 (by rwa [(isClosed_simplex _).closure_eq])]
    simp [isLittleO_iff]
  obtain ⟨y₁, hy₁, hy₁z⟩ := hzv
  obtain rfl : y₁ = y₀ := T.toHomeomorph.injective hy₁z
  set Δ := cornerSimplex v
  set ζ₀ := cornerCoord v y₁
  have hζ : ζ₀ ∈ Δ := mem_image_of_mem _ hy₁
  set p := simplexParam T v
  have hp0 : p ζ₀ = z := simplexParam_cornerCoord hv y₁ hy₁
  have hpc := contMDiffOn_simplexParam hT hv hvT
  set D := simplexDeriv T v
  set β : E3 → E3 := fun ζ => cornerCoord v (barycentreField (corner v ζ))
  have hδ : (fun ζ => β ζ - (ζ - ζ₀)) =o[𝓝[Δ] ζ₀] fun ζ => ζ - ζ₀ := by
    have h1 : (fun y => barycentreField y - (y - Pi.single i 1)) =o[𝓝 (Pi.single i (1 : ℝ))]
        fun y : Fin T.numVertices → ℝ => y - Pi.single i 1 := by
      simpa [barycentreField_single] using (hasFDerivAt_barycentreField_single i).isLittleO
    have hc0 : corner v ζ₀ = Pi.single i 1 := by rw [← hy₀]; exact corner_cornerCoord hv hy₁
    have ht : Tendsto (corner v) (𝓝[Δ] ζ₀) (𝓝 (Pi.single i (1 : ℝ))) := by
      rw [← hc0]
      exact ((contDiff_corner (k := 0) v).continuous.tendsto ζ₀).mono_left nhdsWithin_le_nhds
    have hlin : (fun ζ => corner v ζ - Pi.single i 1) =O[𝓝[Δ] ζ₀] fun ζ => ζ - ζ₀ := by
      refine ((cornerLin v).isBigO_comp (fun ζ : E3 => ζ - ζ₀) (𝓝[Δ] ζ₀)).congr_left fun ζ => ?_
      rw [← hc0, corner, corner, map_sub]
      abel
    refine (((cornerCoord v).isBigO_comp _ _).trans_isLittleO
      ((h1.comp_tendsto ht).trans_isBigO hlin)).congr_left fun ζ => ?_
    simp only [comp_apply, map_sub, β]
    rw [cornerCoord_corner hv, ← hy₀]
  have hest : ∀ φ : M → E3, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 φ z →
      (fun ζ => φ (p ζ) - φ z - along φ z (D ζ₀ (ζ - ζ₀))) =o[𝓝[Δ] ζ₀] (fun ζ => ζ - ζ₀) ∧
      (fun ζ => along φ (p ζ) (D ζ (β ζ)) - (φ (p ζ) - φ z)) =o[𝓝[Δ] ζ₀] fun ζ => ζ - ζ₀ := by
    intro φ hφ
    obtain ⟨U, hU, hφU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hφ
    obtain ⟨O, hOU, hO, hzO⟩ := mem_nhds_iff.1 hU
    obtain ⟨O', hO', hOO'⟩ := continuousOn_iff'.1 hpc.continuousOn O hO
    have hζO : ζ₀ ∈ Δ ∩ O' := by
      refine ⟨hζ, ((Set.ext_iff.1 hOO' ζ₀).1 ⟨?_, hζ⟩).1⟩
      show p ζ₀ ∈ O
      rw [hp0]
      exact hzO
    have hmaps : MapsTo p (Δ ∩ O') O := fun ζ h => ((Set.ext_iff.1 hOO' ζ).2 ⟨h.2, h.1⟩).1
    have hF : ContDiffOn ℝ 1 (φ ∘ p) (Δ ∩ O') :=
      (((hφU.mono hOU).comp (hpc.mono inter_subset_left) hmaps)).contDiffOn
    have hud : UniqueDiffOn ℝ (Δ ∩ O') := (uniqueDiffOn_cornerSimplex hv).inter hO'
    have hG : ∀ ζ ∈ Δ ∩ O', fderivWithin ℝ (φ ∘ p) (Δ ∩ O') ζ = along φ (p ζ) ∘L D ζ :=
      fun ζ h => by
        have h1 : HasFDerivWithinAt (φ ∘ p) (along φ (p ζ) ∘L D ζ) (Δ ∩ O') ζ :=
          hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
            ((((hφU.mono hOU).contMDiffAt (hO.mem_nhds (hmaps h))).mdifferentiableAt
              one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt ζ
                ((hasMFDerivWithinAt_simplexParam hT hv hvT h.1).mono inter_subset_left))
        exact h1.fderivWithin (hud ζ h)
    set G := fderivWithin ℝ (φ ∘ p) (Δ ∩ O')
    have hnhds : 𝓝[Δ] ζ₀ = 𝓝[Δ ∩ O'] ζ₀ :=
      (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hO'.mem_nhds hζO.2))).symm
    rw [hnhds] at hδ ⊢
    have hF0 : (fun ζ => (φ ∘ p) ζ - (φ ∘ p) ζ₀ - G ζ₀ (ζ - ζ₀)) =o[𝓝[Δ ∩ O'] ζ₀]
        fun ζ => ζ - ζ₀ :=
      (hF.differentiableOn one_ne_zero ζ₀ hζO).hasFDerivWithinAt.isLittleO
    have hA : (fun ζ => φ (p ζ) - φ z - along φ z (D ζ₀ (ζ - ζ₀))) =o[𝓝[Δ ∩ O'] ζ₀]
        fun ζ => ζ - ζ₀ := hF0.congr_left fun ζ => by
      simp only [comp_apply]
      rw [hG ζ₀ hζO, hp0]
      rfl
    refine ⟨hA, ?_⟩
    have hβ : β =O[𝓝[Δ ∩ O'] ζ₀] fun ζ => ζ - ζ₀ := by
      refine (hδ.isBigO.add (isBigO_refl _ _)).congr_left fun ζ => ?_
      abel
    have h1 : (fun ζ => (G ζ - G ζ₀) (β ζ)) =o[𝓝[Δ ∩ O'] ζ₀] fun ζ => ζ - ζ₀ := by
      have hlim : (fun ζ => ‖G ζ - G ζ₀‖) =o[𝓝[Δ ∩ O'] ζ₀] fun _ => (1 : ℝ) := by
        refine (isLittleO_one_iff ℝ).2 ?_
        have h0 : Tendsto (fun ζ => ‖G ζ - G ζ₀‖) (𝓝[Δ ∩ O'] ζ₀) (𝓝 ‖G ζ₀ - G ζ₀‖) :=
          (((hF.continuousOn_fderivWithin hud le_rfl) ζ₀ hζO).sub
            (continuousWithinAt_const (b := G ζ₀))).norm.tendsto
        rwa [sub_self, norm_zero] at h0
      refine (IsBigO.of_norm_le fun ζ => ?_).trans_isLittleO
        ((hlim.mul_isBigO hβ.norm_norm).congr_right (g₂ := fun ζ => ‖ζ - ζ₀‖) (by simp)
          |>.of_norm_right)
      exact (G ζ - G ζ₀).le_opNorm (β ζ)
    have h2 : (fun ζ => G ζ₀ (β ζ - (ζ - ζ₀))) =o[𝓝[Δ ∩ O'] ζ₀] fun ζ => ζ - ζ₀ :=
      ((G ζ₀).isBigO_comp _ _).trans_isLittleO hδ
    refine ((h1.add h2).sub hF0).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ζ h
    simp only [sub_apply, map_sub, comp_apply, hp0]
    rw [hG ζ h, ContinuousLinearMap.comp_apply]
    abel
  have hzc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 c z := contMDiffAt_extChartAt
  have hlow : (fun ζ => ζ - ζ₀) =O[𝓝[Δ] ζ₀] fun ζ => c (p ζ) - c z := by
    set A : E3 →L[ℝ] E3 := along c z ∘L D ζ₀
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
      (LinearMap.ker_eq_bot.2 ((bijective_chartDeriv (mem_extChartAt_source z)).injective.comp
        (bijective_simplexDeriv hT hv hvT hζ).injective))
    have h1 : (fun ζ => ζ - ζ₀) =O[𝓝[Δ] ζ₀] fun ζ => A (ζ - ζ₀) :=
      IsBigO.of_bound K (Eventually.of_forall fun ζ => by
        have := hK.le_mul_dist (ζ - ζ₀) 0
        simpa [dist_zero_right] using this)
    refine h1.trans ((((hest c hzc).1.trans_isBigO h1).right_isBigO_add).congr_right fun ζ => ?_)
    simp only [A, ContinuousLinearMap.comp_apply]
    abel
  have ht : Tendsto (fun x => cornerCoord v ↑(T.toHomeomorph.symm x))
      (𝓝[T.simplex (Finset.univ.image v)] z) (𝓝[Δ] ζ₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((cornerCoord v).continuous.comp
        (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)).tendsto z
      simp only [comp_apply, hz, T.toHomeomorph.symm_apply_apply] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [T.toHomeomorph.symm_apply_apply]
      exact mem_image_of_mem _ hy
  refine (((hest f hf).2.trans_isBigO hlow).comp_tendsto ht).congr' ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x hx <;> obtain ⟨y, hy, rfl⟩ := hx <;>
    simp only [comp_apply, T.toHomeomorph.symm_apply_apply, p, D, β,
      simplexParam_cornerCoord hv y hy, corner_cornerCoord hv hy,
      singularField_eq hT hp hv hvT y hy]

end EulerVect
