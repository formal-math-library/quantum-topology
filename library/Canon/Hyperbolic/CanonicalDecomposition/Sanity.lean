/-
Tests of the canonical decomposition of Epstein and Penner.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.EqualVolumeSystem
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HoroballLightCone
import Canon.Lemmas.Hyperbolic.HoroballVolume
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.PicardCanonicalCell
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells
import Canon.Lemmas.SpineCalculus.EpsteinPenner.EqualVolume

/-!
# Tests for `Canon.Hyperbolic.CanonicalDecomposition`

* The points of the Klein model at infinity lie on the unit sphere, `∞` at the north pole; the
  tetrahedron `0, 1, i, ∞` is positive, with two vertices exchanged it is not, and a flat one is
  not.
* The point of the light cone of a horoball is null, moves equivariantly, lies over the centre of
  the horoball, and the horoball is where the pairing with it is less than one.
* The volume of a cusp neighbourhood is half the area of its torus: `5 / (2 c²)` at the height `c`
  for the six cusps of the congruence subgroup of level `2 + i` of the Picard group.  Equal
  heights give an equal volume system, unequal heights and touching horoballs none.
* The orbit of the horoballs holds every image under the group, orientation-reversing ones
  included; for an oriented structure it is given by the products of matrices.
* A cusp system can be made of equal volume, with heights as the square roots of the areas.
* The ideal octahedron `∞, 0, 1, i, 1 + i, (1 + i)/2` is a cell of this manifold, four of its
  vertices are none, and the empty set is never one; touching horoballs and unequal heights have
  no cell.
* The cells are unchanged when all horoballs shrink by one factor, and for any other system of
  equal volume; they have finitely many vertices, two of them are separated by a plane, and all
  the cusps at once are no cell.
-/

namespace Hyperbolic.CanonicalDecompositionSanity

open Matrix Set Complex ComplexConjugate MatrixGroups MeasureTheory
open scoped OnePoint

/-- The group of the congruence subgroup consists of Möbius transformations. -/
theorem picardModel_le_range : picardModel.Γ ≤ moebius.range := by
  rintro _ ⟨γ, -, rfl⟩
  exact ⟨_, rfl⟩

/-- In a manifold with a glide reflection the mirror image of a lift of a cusp neighbourhood is a
lift as well. -/
theorem glide_horoball_mem_orbit
    (S : CompleteStructure (MulAction.orbitRel.Quotient (Subgroup.zpowers glide) UpperHalfSpace))
    (hS : S.Γ = Subgroup.zpowers glide) (g g' : SL(2, ℂ))
    (h : glide '' horoball g = horoball g') : g' ∈ S.horoballOrbit ![g] :=
  ⟨0, glide, hS.symm.le (Subgroup.mem_zpowers glide), h⟩

/-- For every element of the group the image of a lift is the lift of a neighbourhood. -/
theorem exists_mem_horoballOrbit {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {k : ℕ} (g : Fin k → SL(2, ℂ)) {g₁ : SL(2, ℂ)} (hg₁ : g₁ ∈ S.horoballOrbit g)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) :
    ∃ g₂ ∈ S.horoballOrbit g, γ '' horoball g₁ = horoball g₂ := by
  obtain ⟨i, δ, hδ, e⟩ := hg₁
  obtain ⟨g₂, e₂⟩ := exists_image_horoball γ g₁
  refine ⟨g₂, ⟨i, γ * δ, mul_mem hγ hδ, ?_⟩, e₂⟩
  rw [IsometryEquiv.coe_mul, image_comp, e, e₂]

/-- The point at infinity is the north pole of the Klein model. -/
theorem kleinPoint_infty : kleinPoint ∞ = ![0, 0, 1] := by
  ext j
  fin_cases j <;> simp [kleinPoint, idealPointMatrix]

/-- A point of the plane goes to the sphere by the inverse stereographic projection. -/
theorem kleinPoint_coe (x : ℂ) : kleinPoint (x : OnePoint ℂ) =
    ![2 * x.re / (normSq x + 1), 2 * x.im / (normSq x + 1), (normSq x - 1) / (normSq x + 1)] := by
  ext j
  fin_cases j <;> simp [kleinPoint, idealPointMatrix, div_eq_inv_mul]

/-- All points at infinity lie on the unit sphere. -/
theorem kleinPoint_mem_sphere (p : OnePoint ℂ) :
    kleinPoint p 0 ^ 2 + kleinPoint p 1 ^ 2 + kleinPoint p 2 ^ 2 = 1 := by
  induction p using OnePoint.rec with
  | infty => simp [kleinPoint_infty]
  | coe x =>
    have h : normSq x + 1 ≠ 0 := by nlinarith [normSq_nonneg x]
    simp only [kleinPoint_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    rw [normSq_apply]
    ring

/-- The tetrahedron `0, 1, i, ∞` is positive; with two vertices exchanged, and for four points of
one line, there is none. -/
theorem isPositiveTetrahedron_values :
    IsPositiveTetrahedron ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((I : ℂ) : OnePoint ℂ), ∞] ∧
      ¬ IsPositiveTetrahedron ![((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ),
        ((I : ℂ) : OnePoint ℂ), ∞] ∧
      ¬ IsPositiveTetrahedron ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((2 : ℂ) : OnePoint ℂ), ∞] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [IsPositiveTetrahedron, Matrix.det_fin_three, kleinPoint, idealPointMatrix]

/-- The light-cone point moves with the horoball. -/
theorem lightConePoint_mul (h g : SL(2, ℂ)) :
    lightConePoint (h * g) = h.1 * lightConePoint g * h.1ᴴ := by
  simp [lightConePoint, Matrix.mul_assoc]

/-- The light-cone point is a positive multiple of the null matrix of the centre of the
horoball. -/
theorem lightConePoint_eq_smul (g : SL(2, ℂ)) :
    ∃ s : ℝ, 0 < s ∧ lightConePoint g = s • idealPointMatrix (moebiusAtInfinity g ∞) := by
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := fun ha => by
      have := HalfSpaceAux.det_entries g
      simp [ha, hc] at this
    refine ⟨normSq (g 0 0), normSq_pos.2 ha, ?_⟩
    rw [moebiusAtInfinity_infty_of_eq hc, ← rankOne_eq_smul_idealPointMatrix_infty]
    ext i j
    rw [show lightConePoint g i j = _ from coe_mul_mul_conjTranspose_apply g i j]
    fin_cases i <;> fin_cases j <;> simp [hc]
  · refine ⟨normSq (g 1 0), normSq_pos.2 hc, ?_⟩
    rw [moebiusAtInfinity_infty_of_ne hc, ← rankOne_eq_smul_idealPointMatrix_coe _ hc]
    ext i j
    rw [show lightConePoint g i j = _ from coe_mul_mul_conjTranspose_apply g i j]
    fin_cases i <;> fin_cases j <;> simp

/-- The horoball consists of the points whose pairing with the light-cone point is less than
one. -/
theorem mem_horoball_iff_pairing (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    p ∈ horoball g ↔
      (HalfSpaceAux.herm p.z p.t 0 0 * lightConePoint g 1 1 +
        HalfSpaceAux.herm p.z p.t 1 1 * lightConePoint g 0 0 -
        HalfSpaceAux.herm p.z p.t 0 1 * lightConePoint g 1 0 -
        HalfSpaceAux.herm p.z p.t 1 0 * lightConePoint g 0 1).re < 1 := by
  have hmem : p ∈ horoball g ↔ 1 < (g⁻¹ • p).t :=
    ⟨by rintro ⟨q, hq, rfl⟩; simpa [smul_smul] using hq, fun h => ⟨g⁻¹ • p, h, smul_inv_smul g p⟩⟩
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) (herm_smul_point g⁻¹ p)
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply] at he
  rw [show HalfSpaceAux.herm (g⁻¹ • p).z (g⁻¹ • p).t 1 1 = ((1 / (g⁻¹ • p).t : ℝ) : ℂ) by
    simp [HalfSpaceAux.herm]] at he
  have e : ∀ i j, lightConePoint g i j = g i 0 * conj (g j 0) := coe_mul_mul_conjTranspose_apply g
  rw [hmem, e, e, e, e, ← div_lt_one (g⁻¹ • p).t_pos]
  refine iff_of_eq (congrArg (· < (1 : ℝ)) ?_)
  rw [← Complex.ofReal_re (1 / (g⁻¹ • p).t), he]
  congr 1
  simp
  ring

/-- The volume of a cusp neighbourhood of a horoball system is half the area of its torus. -/
theorem horoballVolume_eq {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
    {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} (hg : B.IsHoroballSystem g) (i : Fin k) {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift b p) :
    S.horoballVolume (g i) = ENNReal.ofReal (|(conj a * b).im| / 2) :=
  iSup_volume_horoball_eq S hab (B.meridian i).2 (B.longitude i).2 hm hl fun γ hγ hne =>
    have hsub : horoball (g i) ⊆ closedHoroball (g i) :=
      image_mono fun p (hp : 1 < p.t) => show 1 ≤ p.t from hp.le
    (hg.2.1 i i γ hγ (hne.mono (inter_subset_inter (image_mono hsub) hsub))).2

/-- At the height `c ≥ 1` each of the six cusps of the congruence subgroup has the volume
`5 / (2 c²)`. -/
theorem horoballVolume_picard (i : Fin 6) {c : ℝ} (hc : 1 ≤ c) :
    picardModel.horoballVolume (Picard.cuspCoord i * dilationMatrix c (one_pos.trans_le hc)) =
      ENNReal.ofReal (5 / (2 * c ^ 2)) := by
  have hc0 : 0 < c := one_pos.trans_le hc
  refine (iSup_volume_horoball_eq picardModel
    (linearIndependent_pair_div Picard.linearIndependent_cusp hc0.ne')
    (Picard.isomMeridian i).2 (Picard.isomLongitude i).2
    (apply_mul_dilationMatrix_smul (Picard.isomMeridian_apply i) _ _)
    (apply_mul_dilationMatrix_smul (Picard.isomLongitude_apply i) _ _)
    fun γ hγ hne => ?_).trans ?_
  · have hsub : horoball (Picard.cuspCoord i * dilationMatrix c hc0) ⊆
        horoball (Picard.cuspCoord i) := by
      rw [horoball_mul_dilationMatrix]
      exact image_mono fun p hp => hc.trans_lt hp
    exact (Picard.eq_and_mem_closure_of_image_inter hγ
      (hne.mono (inter_subset_inter (image_mono hsub) hsub))).2
  · congr 1
    have e : conj ((2 + I) / (c : ℂ)) * ((-1 + 2 * I) / c) = ((5 / c ^ 2 : ℝ) : ℂ) * I := by
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      simp [map_ofNat]
      field_simp
      linear_combination (-2 : ℂ) * I_sq
    rw [e, Complex.im_ofReal_mul, I_im, mul_one, abs_of_pos (by positivity)]
    ring

/-- Six horoballs of height `2` at the six cusps are an equal volume system. -/
theorem isEqualVolumeSystem_picard :
    picardModel.IsEqualVolumeSystem fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos :=
  ⟨⟨⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩,
    Picard.closed_cusp_data⟩, fun i j => (horoballVolume_picard i one_le_two).trans
      (horoballVolume_picard j one_le_two).symm⟩

/-- With one of the six cusps at the height `4` and the others at `2` the volumes are not
equal. -/
theorem not_isEqualVolumeSystem_picard_unequal :
    ¬ picardModel.IsEqualVolumeSystem fun i : Fin 6 => Picard.cuspCoord i *
      dilationMatrix (if i = 0 then 4 else 2) (by split_ifs <;> norm_num) := fun h => by
  have e : ENNReal.ofReal (5 / (2 * 4 ^ 2)) = ENNReal.ofReal (5 / (2 * 2 ^ 2)) := by
    rw [← horoballVolume_picard 0 (by norm_num : (1 : ℝ) ≤ 4),
      ← horoballVolume_picard 1 one_le_two]
    exact h.2 0 1
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at e
  norm_num at e

/-- The six horoballs of height `1`, whose closures touch, are no system, though their volumes
are equal. -/
theorem not_isEqualVolumeSystem_cuspCoord :
    ¬ picardModel.IsEqualVolumeSystem Picard.cuspCoord := fun ⟨⟨_, hg⟩, _⟩ =>
  absurd (hg.2.1 0 1 1 (Subgroup.one_mem _) ⟨UpperHalfSpace.mk 0 1 one_pos,
    ⟨UpperHalfSpace.mk 0 1 one_pos, Picard.mk_zero_one_mem_closedHoroball_zero, rfl⟩,
    Picard.mk_zero_one_mem_closedHoroball_one⟩).1 (by decide)

/-- Every system of cusp neighbourhoods is made one of equal volume by changing the heights, and
then the heights squared are proportional to the areas of the cusp tori. -/
theorem exists_isEqualVolumeSystem {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} (hg : B.IsHoroballSystem g) :
    ∃ (c : Fin k → ℝ) (hc : ∀ i, 1 < c i),
      S.IsEqualVolumeSystem fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i)) :=
  hg.exists_isEqualVolumeSystem

/-- Shrunk horoballs are of equal volume exactly when the squares of the heights are proportional
to the areas of the cusp tori. -/
theorem isEqualVolumeSystem_iff_areas {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} (hg : B.IsHoroballSystem g)
    {a b : Fin k → ℂ} (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p) (c : Fin k → ℝ) (hc : ∀ i, 1 < c i) :
    S.IsEqualVolumeSystem (fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i))) ↔
      ∀ i j, |(conj (a i) * b i).im| / c i ^ 2 = |(conj (a j) * b j).im| / c j ^ 2 :=
  hg.isEqualVolumeSystem_iff hab hm hl c hc

/-- The ideal octahedron `∞, 0, 1, i, 1 + i, (1 + i)/2` is a cell of the decomposition of the
manifold of the congruence subgroup, for the horoballs of height `2`. -/
theorem isCanonicalCell_octahedron :
    picardModel.IsCanonicalCell (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
      Picard.octahedronVertices := by
  refine ⟨isEqualVolumeSystem_picard, Picard.octahedronForm,
    (CompleteStructure.forall_horoballOrbit_iff picardModel_le_range _
      fun N => 1 ≤ Picard.octahedronForm N).2 fun i h hh => Picard.one_le_octahedronForm hh i,
    (Picard.setOf_octahedronForm_eq_one.symm.trans
      (CompleteStructure.setOf_horoballOrbit_eq picardModel_le_range _
        fun N => Picard.octahedronForm N = 1).symm), eq_top_iff.2 fun v _ => ?_⟩
  have hm : ∀ {p}, p ∈ Picard.octahedronVertices →
      kleinPoint p ∈ affineSpan ℝ (kleinPoint '' Picard.octahedronVertices) :=
    fun hp => subset_affineSpan ℝ _ (mem_image_of_mem _ hp)
  have hn := hm (p := ∞) (by simp [Picard.octahedronVertices])
  have hs := hm (p := ((0 : ℂ) : OnePoint ℂ)) (by simp [Picard.octahedronVertices])
  have hx := hm (p := ((1 : ℂ) : OnePoint ℂ)) (by simp [Picard.octahedronVertices])
  have hy := hm (p := ((I : ℂ) : OnePoint ℂ)) (by simp [Picard.octahedronVertices])
  have ho := AffineSubspace.smul_vsub_vadd_mem _ (1 / 2 : ℝ) hn hs hs
  have := AffineSubspace.smul_vsub_vadd_mem _ (v 2) hn ho
    (AffineSubspace.smul_vsub_vadd_mem _ (v 1) hy ho
      (AffineSubspace.smul_vsub_vadd_mem _ (v 0) hx ho ho))
  convert this using 1
  ext j
  fin_cases j <;> simp [kleinPoint_infty, kleinPoint_coe] <;> norm_num

/-- For the six touching horoballs of height `1`, which are no neighbourhoods of the cusps, the
octahedron is no cell, nor is any other set. -/
theorem not_isCanonicalCell_cuspCoord (P : Set (OnePoint ℂ)) :
    ¬ picardModel.IsCanonicalCell Picard.cuspCoord P :=
  fun h => not_isEqualVolumeSystem_cuspCoord h.1

/-- With one cusp at another height than the others there is no canonical cell. -/
theorem not_isCanonicalCell_unequal (P : Set (OnePoint ℂ)) :
    ¬ picardModel.IsCanonicalCell (fun i : Fin 6 => Picard.cuspCoord i *
      dilationMatrix (if i = 0 then 4 else 2) (by split_ifs <;> norm_num)) P :=
  fun h => not_isEqualVolumeSystem_picard_unequal h.1

/-- Four vertices of the octahedron are no cell: a hyperplane through them holds all six. -/
theorem not_isCanonicalCell_four :
    ¬ picardModel.IsCanonicalCell (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
      {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ)} := by
  rintro ⟨-, L, hL, hP, -⟩
  replace hL := (CompleteStructure.forall_horoballOrbit_iff picardModel_le_range _
    fun N => 1 ≤ L N).1 hL
  replace hP := hP.trans
    (CompleteStructure.setOf_horoballOrbit_eq picardModel_le_range _ fun N => L N = 1)
  have h : ∀ p ∈ ({∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)),
      L ((2 : ℝ) • idealPointMatrix p) = 1 := by
    intro p hp
    obtain ⟨i, h, hh, hhp, hv⟩ := hP ▸ hp
    obtain ⟨i', h', hh', hhp', hv'⟩ := (Set.ext_iff.1 Picard.setOf_octahedronForm_eq_one p).2
      (by rcases hp with rfl | rfl | rfl | rfl <;> simp [Picard.octahedronVertices])
    obtain ⟨s, hs, e⟩ := lightConePoint_eq_smul (h * (Picard.cuspCoord i * dilationMatrix 2 two_pos))
    obtain ⟨s', hs', e'⟩ :=
      lightConePoint_eq_smul (h' * (Picard.cuspCoord i' * dilationMatrix 2 two_pos))
    have h1 : (1 : ℝ) ≤ Picard.octahedronForm
        (lightConePoint (h * (Picard.cuspCoord i * dilationMatrix 2 two_pos))) :=
      Picard.one_le_octahedronForm hh i
    have h2 := hL i' h' hh'
    change Picard.octahedronForm (lightConePoint _) = 1 at hv'
    rw [hhp] at e
    rw [hhp'] at e'
    rw [e, map_smul, smul_eq_mul] at hv h1
    rw [e', map_smul, smul_eq_mul] at hv' h2
    have hO : Picard.octahedronForm (idealPointMatrix p) = 1 / 2 := by
      rcases hp with rfl | rfl | rfl | rfl <;> simp [Picard.octahedronForm, idealPointMatrix]
    rw [hO] at hv' h1
    rw [map_smul, smul_eq_mul]
    have hs2 : s' = 2 := by linarith
    subst hs2
    have hpos : 0 < L (idealPointMatrix p) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hv.symm ▸ one_pos) with h3 | h3
      · exact h3.2
      · linarith [h3.1]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ s) hpos.le]
  obtain ⟨i, g, hg, hgp, hgv⟩ := (Set.ext_iff.1 Picard.setOf_octahedronForm_eq_one
    ((1 + I : ℂ) : OnePoint ℂ)).2 (by simp [Picard.octahedronVertices])
  have hmem : ((1 + I : ℂ) : OnePoint ℂ) ∈ ({∞, ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) := by
    rw [hP]
    refine ⟨i, g, hg, hgp, ?_⟩
    have hH : Matrix.IsHermitian (lightConePoint
        (g * (Picard.cuspCoord i * dilationMatrix 2 two_pos))) := by
      refine Matrix.isHermitian_mul_mul_conjTranspose _ ?_
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    exact (Picard.eq_octahedronForm_of_four (h _ (by simp)) (h _ (by simp)) (h _ (by simp))
      (h _ (by simp)) hH).trans hgv
  simp [Complex.ext_iff] at hmem

/-- The empty set is no cell. -/
theorem not_isCanonicalCell_empty {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {k : ℕ} (g : Fin k → SL(2, ℂ)) : ¬ S.IsCanonicalCell g ∅ := by
  rintro ⟨-, L, -, -, h⟩
  simp [AffineSubspace.span_empty] at h

/-- The group of the congruence subgroup preserves orientation. -/
theorem picardModel_le_orientationPreserving : picardModel.Γ ≤ orientationPreserving :=
  picardModel_le_range

/-- Making all the horoballs smaller by one factor gives again neighbourhoods of equal volume and
keeps every cell: the cells depend on the sizes only up to a positive multiple. -/
theorem isCanonicalCell_mul_dilationMatrix {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.Γ ≤ orientationPreserving) {k : ℕ} {g : Fin k → SL(2, ℂ)}
    (hg : S.IsEqualVolumeSystem g) {c : ℝ} (hc : 1 < c) (P : Set (OnePoint ℂ)) :
    S.IsEqualVolumeSystem (fun i => g i * dilationMatrix c (one_pos.trans hc)) ∧
      (S.IsCanonicalCell (fun i => g i * dilationMatrix c (one_pos.trans hc)) P ↔
        S.IsCanonicalCell g P) := by
  obtain ⟨⟨B, hB⟩, hV⟩ := id hg
  have h : S.IsEqualVolumeSystem (fun i => g i * dilationMatrix c (one_pos.trans hc)) :=
    ⟨⟨B, hB.mul_dilationMatrix (fun _ => c) fun _ => hc⟩, fun i j => by
      rw [hB.horoballVolume_mul_dilationMatrix i hc.le,
        hB.horoballVolume_mul_dilationMatrix j hc.le, hV i j]⟩
  exact ⟨h, SpineCalculus.EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem hS hg h P⟩

/-- The cells are the same for all systems of neighbourhoods of equal volume, whatever the common
volume, the order of the cusps and the choice of the lifts. -/
theorem isCanonicalCell_independent {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.Γ ≤ orientationPreserving) {k k' : ℕ} {g : Fin k → SL(2, ℂ)} {g' : Fin k' → SL(2, ℂ)}
    (hg : S.IsEqualVolumeSystem g) (hg' : S.IsEqualVolumeSystem g') (P : Set (OnePoint ℂ)) :
    S.IsCanonicalCell g' P ↔ S.IsCanonicalCell g P :=
  SpineCalculus.EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem hS hg hg' P

/-- The octahedron is a cell for every common height above `2`. -/
theorem isCanonicalCell_octahedron_smaller {c : ℝ} (hc : 1 < c) :
    picardModel.IsCanonicalCell (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos *
      dilationMatrix c (one_pos.trans hc)) Picard.octahedronVertices :=
  (isCanonicalCell_mul_dilationMatrix picardModel_le_orientationPreserving
    isEqualVolumeSystem_picard hc _).2.2 isCanonicalCell_octahedron

/-- A cell has finitely many vertices, at least four, all of them parabolic fixed points. -/
theorem finite_vertices_of_isCanonicalCell {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.Γ ≤ orientationPreserving) {k : ℕ} {g : Fin k → SL(2, ℂ)}
    {P : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P) :
    P.Finite ∧ 4 ≤ P.ncard ∧ ∀ p ∈ P, IsParabolicFixedPoint S.Γ p :=
  ⟨(SpineCalculus.EpsteinPenner.finite_canonicalCell hS hP).1,
    (SpineCalculus.EpsteinPenner.finite_canonicalCell hS hP).2,
    fun _ hp => SpineCalculus.EpsteinPenner.isParabolicFixedPoint_of_mem_canonicalCell hS hP hp⟩

/-- Two different cells lie on the two sides of a plane of the Klein model, through exactly their
common vertices. -/
theorem separated_of_isCanonicalCell {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.Γ ≤ orientationPreserving) {k : ℕ} {g : Fin k → SL(2, ℂ)}
    {P P' : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P) (hP' : S.IsCanonicalCell g P')
    (hne : P ≠ P') :
    ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, (∀ p ∈ P, 0 ≤ f (kleinPoint p)) ∧
      (∀ p ∈ P', f (kleinPoint p) ≤ 0) ∧ {p ∈ P | f (kleinPoint p) = 0} = P ∩ P' ∧
      ∃ p ∈ P, 0 < f (kleinPoint p) :=
  SpineCalculus.EpsteinPenner.exists_separating_canonicalCell hS hP hP' hne

/-- All the cusps at once are no cell, as a hyperplane through the origin would make them. -/
theorem not_isCanonicalCell_all :
    ¬ picardModel.IsCanonicalCell (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
      {p | ∃ g' ∈ picardModel.horoballOrbit
        (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos),
        moebiusAtInfinity g' ∞ = p} := fun h => by
  have hsub : ∀ p ∈ Picard.octahedronVertices, ∃ g' ∈ picardModel.horoballOrbit
      (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos),
      moebiusAtInfinity g' ∞ = p := fun p hp => by
    obtain ⟨-, L, -, hP, -⟩ := isCanonicalCell_octahedron
    obtain ⟨g', hg', e, -⟩ := hP ▸ hp
    exact ⟨g', hg', e⟩
  by_cases he : Picard.octahedronVertices = {p | ∃ g' ∈ picardModel.horoballOrbit
      (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos), moebiusAtInfinity g' ∞ = p}
  · have hmem : ((-1 / (2 + I) : ℂ) : OnePoint ℂ) ∈ Picard.octahedronVertices := by
      refine he ▸ ⟨Picard.toSL (Picard.cuspMeridian 1) *
        (Picard.cuspCoord 0 * dilationMatrix 2 two_pos),
        ⟨0, _, (Picard.isomMeridian 1).2, moebius_image_horoball _ _⟩, ?_⟩
      have h00 : (Picard.cuspMeridian 1 * Picard.cuspRep 0) 0 0 = 1 := by decide +kernel
      have h10 : (Picard.cuspMeridian 1 * Picard.cuspRep 0) 1 0 = ⟨-2, -1⟩ := by decide +kernel
      have hne : (-2 - I : ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.im e
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
      rw [← mul_assoc, Picard.cuspCoord, ← map_mul]
      rw [moebiusAtInfinity_infty_of_ne, mul_dilationMatrix_apply_zero,
        mul_dilationMatrix_apply_zero, Picard.toSL_apply, Picard.toSL_apply, h00, h10,
        mul_div_mul_right _ _ hs]
      · congr 1
        simp [GaussianInt.toComplex_def, neg_div, ← inv_neg]
        ring
      · rw [mul_dilationMatrix_apply_zero, Picard.toSL_apply, h10]
        refine mul_ne_zero ?_ hs
        simpa [GaussianInt.toComplex_def, sub_eq_add_neg] using hne
    simp [Picard.octahedronVertices, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] at hmem
    norm_num at hmem
  · obtain ⟨f, -, -, hz, p, hp, hpos⟩ := separated_of_isCanonicalCell
      picardModel_le_orientationPreserving isCanonicalCell_octahedron h he
    have : p ∈ {p ∈ Picard.octahedronVertices | f (kleinPoint p) = 0} :=
      hz.symm ▸ ⟨hp, hsub p hp⟩
    exact hpos.ne' this.2

end Hyperbolic.CanonicalDecompositionSanity
