/-
A product structure of a sutured manifold that has the collar height as its second coordinate.
-/
import Canon.Bridge.Proofs.Sutured.Product.Bottom
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Topology.CollarRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# A product structure near the boundary

For a collar of the boundary on which the height is `collarHeight (depth, T)`, the projection
`cornerProj` to `R₊`, corner coordinates near the annuli and the bottom map elsewhere, completes
the height to a coordinate system near the boundary.  A product structure with standard boundary
values is changed by pushing along the collar so that it is given by this pair near the boundary.

## Main definitions

* `Sutured.SuturedManifold.cornerProj`

## Main results

* `Sutured.SuturedManifold.exists_homeomorph_endChart`
* `Sutured.SuturedManifold.exists_pos_isLocalDiffeomorphAt_endChart`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Manifold (halfLineCoord halfLineMk)
open Topology

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

theorem cornerPos_le_two {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 3 / 2) : cornerPos x t ≤ 2 := by
  rw [cornerPos, Real.sqrt_le_left (by norm_num)]
  refine (cornerRadius_le x _).trans ?_
  have h2 : t ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
  have : max (t ^ 2) 1 ≤ 9 / 4 := max_le (by linarith) (by norm_num)
  linarith

/-- Where the corner position exceeds two it is the position across up to the sign. -/
theorem abs_eq_cornerPos {x t : ℝ} (hx : |x| ≤ 1) (h : 2 < cornerPos x t) :
    |t| = cornerPos x t := by
  refine (cornerPos_of_ge ?_).symm
  by_contra h'
  exact absurd (cornerPos_le_two hx (not_le.1 h')) (not_le.2 h)

/-- A homeomorphism whose inverse is read off near a point where it is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_symm_apply {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] (ψ : B ≃ₜ B) {u : B}
    (h : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ u) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ.symm (ψ u) := by
  refine h.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with w hw
  rw [← ψ.symm_apply_apply (h.localInverse w)]
  exact congrArg ψ.symm hw.symm

/-- The shear `(y, x) ↦ (y, a - x k y)` is a local diffeomorphism where `k` does not vanish. -/
theorem isLocalDiffeomorphAt_shear {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] {k : B → ℝ} (hk : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ k)
    (a : ℝ) {p : B × ℝ} (hp : k p.1 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : B × ℝ => (q.1, a - q.2 * k q.1)) p := by
  let U : Set (B × ℝ) := {q | k q.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (hk.continuous.comp continuous_fst) continuous_const
  have hto : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : B × ℝ => (q.1, a - q.2 * k q.1) :=
    contMDiff_fst.prodMk (contMDiff_const.sub (contMDiff_snd.mul (hk.comp contMDiff_fst)))
  refine PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
    ({ toFun := fun q => (q.1, a - q.2 * k q.1)
       invFun := fun q => (q.1, (a - q.2) / k q.1)
       source := U
       target := U
       map_source' := fun q hq => hq
       map_target' := fun q hq => hq
       left_inv' := fun q hq => Prod.ext rfl (by
        show (a - (a - q.2 * k q.1)) / k q.1 = q.2
        rw [sub_sub_cancel, mul_div_cancel_right₀ _ (show k q.1 ≠ 0 from hq)])
       right_inv' := fun q hq => Prod.ext rfl (by
        show a - (a - q.2) / k q.1 * k q.1 = q.2
        rw [div_mul_cancel₀ _ (show k q.1 ≠ 0 from hq), sub_sub_cancel])
       open_source := hU
       open_target := hU
       contMDiffOn_toFun := hto.contMDiffOn
       contMDiffOn_invFun := contMDiffOn_fst.prodMk
        ((contMDiff_const.sub contMDiff_snd).contMDiffOn.div₀
          (hk.comp contMDiff_fst).contMDiffOn fun q hq => hq) } :
      PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (B × ℝ) (B × ℝ) ∞) hp

namespace SuturedManifold

/-- The open bands `|t| < 3` of the collars in the boundary. -/
def openBand : Set ((𝓡∂ 3).boundary M) :=
  ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Ioo (-3 : ℝ) 3)

theorem isOpen_openBand : IsOpen γ.openBand :=
  isOpen_iUnion fun i => (γ.isOpenEmbedding_collarToBoundary i).isOpenMap _
    (isOpen_univ.prod isOpen_Ioo)

theorem collarToBoundary_mem_openBand_iff (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    γ.collarToBoundary i (z, t) ∈ γ.openBand ↔ |t| < 3 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_lt.1 h⟩, rfl⟩⟩
  obtain ⟨j, ⟨z', s⟩, ⟨-, hs⟩, hp⟩ := mem_iUnion.1 h
  obtain ⟨-, hp⟩ := γ.eq_of_collarToBoundary_eq hp
  obtain rfl : s = t := (Prod.ext_iff.1 hp).2
  exact abs_lt.2 hs

/-- The part `|t| ≤ 2` of the collars. -/
def innerBand : Set ((𝓡∂ 3).boundary M) :=
  ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-2 : ℝ) 2)

theorem collarToBoundary_notMem_innerBand_iff (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    γ.collarToBoundary i (z, t) ∉ γ.innerBand ↔ 2 < |t| := by
  rw [← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_le.1 h⟩, rfl⟩⟩
  obtain ⟨j, ⟨z', s⟩, ⟨-, hs⟩, hp⟩ := mem_iUnion.1 h
  obtain ⟨-, hp⟩ := γ.eq_of_collarToBoundary_eq hp
  obtain rfl : s = t := (Prod.ext_iff.1 hp).2
  exact abs_le.2 hs

/-- A boundary point is in the inner part of a band or far out in `R₊` or in `R₋`. -/
theorem innerBand_or_far (hT : γ.tori = ∅) (y : (𝓡∂ 3).boundary M) :
    (∃ i z t, |t| ≤ 2 ∧ y = γ.collarToBoundary i (z, t)) ∨
      ((y : M) ∈ γ.rPlus ∧ y ∉ γ.innerBand) ∨ ((y : M) ∈ γ.rMinus ∧ y ∉ γ.innerBand) := by
  by_cases hy : y ∈ γ.innerBand
  · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl ⟨i, z, t, abs_le.2 ht, rfl⟩
  · refine Or.inr ?_
    have h := γ.boundary_eq.subset y.2
    rw [hT, union_empty] at h
    rcases h with (h | h) | h
    · exact Or.inl ⟨h, hy⟩
    · exact Or.inr ⟨h, hy⟩
    · obtain ⟨i, ⟨z, t⟩, ht, hp⟩ := mem_iUnion.1 h
      exact absurd (show y ∈ γ.innerBand from mem_iUnion.2
        ⟨i, (z, t), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩, Subtype.ext hp⟩) hy

/-- A boundary point is in an open band or far out in `R₊` or in `R₋`. -/
theorem openBand_or_far (hT : γ.tori = ∅) (y : (𝓡∂ 3).boundary M) :
    (∃ i z t, |t| < 3 ∧ y = γ.collarToBoundary i (z, t)) ∨
      ((y : M) ∈ γ.rPlus ∧ y ∉ γ.innerBand) ∨ ((y : M) ∈ γ.rMinus ∧ y ∉ γ.innerBand) :=
  (γ.innerBand_or_far hT y).imp_left fun ⟨i, z, t, ht, h⟩ => ⟨i, z, t, ht.trans_lt (by norm_num), h⟩

/-- A far point of `R±` is not in an annulus. -/
theorem notMem_annuli_of_notMem_innerBand {y : (𝓡∂ 3).boundary M} (hy : y ∉ γ.innerBand) :
    (y : M) ∉ γ.annuli := fun h => by
  obtain ⟨i, ⟨z, t⟩, ht, hp⟩ := mem_iUnion.1 h
  exact hy (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩,
    Subtype.ext hp⟩)

open Classical in
/-- The projection to `R₊` of the point at depth `x` over the boundary point `y`, for the bottom
map `ψ`. -/
def cornerProj (ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M) (x : ℝ)
    (y : (𝓡∂ 3).boundary M) : (𝓡∂ 3).boundary M :=
  if y ∈ γ.openBand then γ.collarLift (cornerPos x) y
  else if (y : M) ∈ γ.rPlus then y else ψ.symm y

variable {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}

theorem cornerProj_band (x : ℝ) (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : |t| < 3) :
    γ.cornerProj ψ x (γ.collarToBoundary i (z, t)) =
      γ.collarToBoundary i (z, cornerPos x t) := by
  rw [cornerProj, if_pos ((γ.collarToBoundary_mem_openBand_iff i z t).2 ht), collarLift_apply]

theorem cornerProj_plus (x : ℝ) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus)
    (hy' : y ∉ γ.innerBand) : γ.cornerProj ψ x y = y := by
  by_cases h : y ∈ γ.openBand
  · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
    have h1 : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 hy
    rw [collarToBoundary_notMem_innerBand_iff] at hy'
    rw [γ.cornerProj_band x i z (abs_lt.2 ht), cornerPos_of_ge (by linarith),
      abs_of_nonneg (by linarith)]
  · rw [cornerProj, if_neg h, if_pos hy]

theorem cornerProj_minus
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t))
    (x : ℝ) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rMinus)
    (hy' : y ∉ γ.innerBand) : γ.cornerProj ψ x y = ψ.symm y := by
  by_cases h : y ∈ γ.openBand
  · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
    have h1 : t ≤ -1 := (γ.collarToBoundary_mem_rMinus_iff i z t).1 hy
    rw [collarToBoundary_notMem_innerBand_iff] at hy'
    rw [γ.cornerProj_band x i z (abs_lt.2 ht), cornerPos_of_ge (by linarith),
      abs_of_nonpos (by linarith), eq_comm, ψ.symm_apply_eq, hψ3 i z (-t) (by linarith)
        (by linarith [ht.1]), neg_neg]
  · rw [cornerProj, if_neg h,
      if_neg fun h' => disjoint_left.1 γ.disjoint_rPlus_rMinus h' hy]

theorem cornerProj_mem_rPlus (hT : γ.tori = ∅)
    (hψR : ∀ y : (𝓡∂ 3).boundary M, (ψ y : M) ∈ γ.rMinus ↔ (y : M) ∈ γ.rPlus)
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t))
    (x : ℝ) (y : (𝓡∂ 3).boundary M) : (γ.cornerProj ψ x y : M) ∈ γ.rPlus := by
  rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
  · rw [γ.cornerProj_band x i z ht, collarToBoundary_mem_rPlus_iff]
    exact one_le_cornerPos x t
  · rwa [γ.cornerProj_plus x hy hy']
  · rwa [γ.cornerProj_minus hψ3 x hy hy', ← hψR, ψ.apply_symm_apply]

theorem cornerProj_notMem_annuli (hT : γ.tori = ∅)
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t))
    (hψR : ∀ y : (𝓡∂ 3).boundary M, (ψ y : M) ∈ γ.rMinus ↔ (y : M) ∈ γ.rPlus)
    {x : ℝ} (hx : x ≠ 0) (y : (𝓡∂ 3).boundary M) : (γ.cornerProj ψ x y : M) ∉ γ.annuli := by
  rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
  · rw [γ.cornerProj_band x i z ht]
    intro h
    obtain ⟨j, ⟨w, s⟩, hs, hp⟩ := mem_iUnion.1 h
    obtain ⟨-, hp⟩ := γ.eq_of_collarToBoundary_eq (Subtype.ext hp :
      γ.collarToBoundary j (w, s) = γ.collarToBoundary i (z, cornerPos x t))
    have : s = cornerPos x t := (Prod.ext_iff.1 hp).2
    linarith [one_lt_cornerPos hx t, hs.2]
  · rw [γ.cornerProj_plus x hy hy']
    exact γ.notMem_annuli_of_notMem_innerBand hy'
  · rw [γ.cornerProj_minus hψ3 x hy hy']
    intro h
    obtain ⟨i, ⟨z, t⟩, ht, hp⟩ := mem_iUnion.1 h
    have hp' : γ.collarToBoundary i (z, t) = ψ.symm y := Subtype.ext hp
    have h1 : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (by
      rw [hp', ← hψR, ψ.apply_symm_apply]
      exact hy)
    obtain rfl : t = 1 := le_antisymm ht.2 h1
    rw [← ψ.apply_symm_apply y, ← hp', hψ3 i z 1 le_rfl (by norm_num),
      collarToBoundary_notMem_innerBand_iff] at hy'
    norm_num at hy'

theorem isOpen_farPlus (hT : γ.tori = ∅) :
    IsOpen {y : (𝓡∂ 3).boundary M | (y : M) ∈ γ.rPlus ∧ y ∉ γ.innerBand} := by
  have h : {y : (𝓡∂ 3).boundary M | (y : M) ∈ γ.rPlus ∧ y ∉ γ.innerBand} =
      ((Subtype.val ⁻¹' γ.rMinus) ∪ γ.innerBand)ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_preimage, not_or]
    refine ⟨fun ⟨h, h'⟩ => ⟨disjoint_left.1 γ.disjoint_rPlus_rMinus h, h'⟩, fun ⟨h, h'⟩ => ?_⟩
    rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | hy | hy
    · rw [collarToBoundary_notMem_innerBand_iff] at h'
      refine ⟨?_, (γ.collarToBoundary_notMem_innerBand_iff i z t).2 h'⟩
      rw [collarToBoundary_mem_rMinus_iff] at h
      rw [collarToBoundary_mem_rPlus_iff]
      rcases lt_abs.1 h' with h'' | h''
      · linarith
      · exact absurd (show t ≤ -1 by linarith) h
    · exact hy
    · exact absurd hy.1 h
  rw [h]
  exact ((γ.isClosed_rMinus.preimage continuous_subtype_val).union
    (γ.isClosed_collarPart 2)).isOpen_compl

theorem isOpen_farMinus (hT : γ.tori = ∅) :
    IsOpen {y : (𝓡∂ 3).boundary M | (y : M) ∈ γ.rMinus ∧ y ∉ γ.innerBand} := by
  have h : {y : (𝓡∂ 3).boundary M | (y : M) ∈ γ.rMinus ∧ y ∉ γ.innerBand} =
      ((Subtype.val ⁻¹' γ.rPlus) ∪ γ.innerBand)ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_preimage, not_or]
    refine ⟨fun ⟨h, h'⟩ => ⟨disjoint_right.1 γ.disjoint_rPlus_rMinus h, h'⟩, fun ⟨h, h'⟩ => ?_⟩
    rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | hy | hy
    · rw [collarToBoundary_notMem_innerBand_iff] at h'
      refine ⟨?_, (γ.collarToBoundary_notMem_innerBand_iff i z t).2 h'⟩
      rw [collarToBoundary_mem_rPlus_iff] at h
      rw [collarToBoundary_mem_rMinus_iff]
      rcases lt_abs.1 h' with h'' | h''
      · exact absurd (show 1 ≤ t by linarith) h
      · linarith
    · exact absurd hy.1 h
    · exact hy
  rw [h]
  exact ((γ.isClosed_rPlus.preimage continuous_subtype_val).union
    (γ.isClosed_collarPart 2)).isOpen_compl

theorem continuous_cornerProj (hT : γ.tori = ∅)
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t)) :
    Continuous fun p : ℝ × (𝓡∂ 3).boundary M => γ.cornerProj ψ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ => ?_
  rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | hy | hy
  · refine ((IsOpenEmbedding.id.prodMap
      (γ.isOpenEmbedding_collarToBoundary i)).continuousAt_iff (x := (x, (z, t)))).1 ?_
    refine ((γ.contMDiff_collarToBoundary i).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_cornerPos.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).continuousAt.congr ?_
    filter_upwards [((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_snd.comp continuous_snd)).mem_nhds
      (show ((x, (z, t)) : ℝ × Circle × ℝ) ∈ (fun q : ℝ × Circle × ℝ => q.2.2) ⁻¹'
        {s : ℝ | |s| < 3} from ht)] with q hq
    exact (γ.cornerProj_band q.1 i q.2.1 hq).symm
  · refine continuousAt_snd.congr ?_
    filter_upwards [((γ.isOpen_farPlus hT).preimage continuous_snd).mem_nhds
      (show ((x, y) : ℝ × (𝓡∂ 3).boundary M) ∈ Prod.snd ⁻¹'
        {u : (𝓡∂ 3).boundary M | (u : M) ∈ γ.rPlus ∧ u ∉ γ.innerBand} from hy)] with q hq
    exact (γ.cornerProj_plus q.1 hq.1 hq.2).symm
  · refine (ψ.symm.continuous.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [((γ.isOpen_farMinus hT).preimage continuous_snd).mem_nhds
      (show ((x, y) : ℝ × (𝓡∂ 3).boundary M) ∈ Prod.snd ⁻¹'
        {u : (𝓡∂ 3).boundary M | (u : M) ∈ γ.rMinus ∧ u ∉ γ.innerBand} from hy)] with q hq
    exact (γ.cornerProj_minus hψ3 q.1 hq.1 hq.2).symm

variable {T : (𝓡∂ 3).boundary M → ℝ}

theorem collarHeight_band (hTc : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2)
    (x : ℝ) (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    collarHeight (x, T (γ.collarToBoundary i (z, t))) = bandHeight x t := by
  rw [hTc]
  rfl

theorem collarHeight_plus (hTp : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y)
    (x : ℝ) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus) (hy' : y ∉ γ.innerBand) :
    collarHeight (x, T y) = 1 - x * Profile.slope (T y) ∧ 0 < Profile.slope (T y) := by
  have h := hTp y ⟨hy, γ.notMem_annuli_of_notMem_innerBand hy'⟩
  refine ⟨?_, Profile.slope_pos (by linarith)⟩
  show Profile.rise (T y) - x * Profile.slope (T y) = _
  rw [Profile.rise_of_ge h.le]

theorem collarHeight_minus
    (hTm : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1)
    (x : ℝ) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rMinus) (hy' : y ∉ γ.innerBand) :
    collarHeight (x, T y) = -1 - x * Profile.slope (T y) ∧ Profile.slope (T y) < 0 := by
  have h := hTm y ⟨hy, γ.notMem_annuli_of_notMem_innerBand hy'⟩
  refine ⟨?_, Profile.slope_neg (by linarith)⟩
  show Profile.rise (T y) - x * Profile.slope (T y) = _
  rw [Profile.rise_of_le h.le]

/-- The projection and the height determine depth and boundary point when the depth is small. -/
theorem injOn_cornerProj_collarHeight (hT : γ.tori = ∅)
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t))
    (hTc : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2)
    (hTp : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y)
    (hTm : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1)
    {ε : ℝ} (hε : ε ≤ 1)
    (hpos : ∀ x t, 0 ≤ x → x < ε → 0 < t → 0 < bandHeight x t)
    (hinj : InjOn (fun p : ℝ × ℝ => (cornerPos p.1 p.2, bandHeight p.1 p.2)) (Ico 0 ε ×ˢ univ)) :
    InjOn (fun p : ℝ × (𝓡∂ 3).boundary M =>
      (γ.cornerProj ψ p.1 p.2, collarHeight (p.1, T p.2))) (Ico 0 ε ×ˢ univ) := by
  have habs : ∀ {x : ℝ}, x ∈ Ico 0 ε → |x| ≤ 1 := fun hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hneg : ∀ {x t : ℝ}, x ∈ Ico 0 ε → bandHeight x t < 0 → t < 0 := fun {x t} hx h => by
    rcases lt_trichotomy t 0 with h' | rfl | h'
    · exact h'
    · rw [bandHeight_zero_right] at h
      exact absurd h (lt_irrefl _)
    · linarith [hpos x t hx.1 hx.2 h']
  have hpos' : ∀ {x t : ℝ}, x ∈ Ico 0 ε → 0 < bandHeight x t → 0 < t := fun {x t} hx h => by
    have := hneg (t := -t) hx (by rw [bandHeight_neg]; linarith)
    linarith
  have hsmall : ∀ {x : ℝ} (s : ℝ), x ∈ Ico 0 ε → |x * Profile.slope s| < 1 := fun {x} s hx => by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right hx.1 (Profile.abs_slope_le s)).trans_lt (hx.2.trans_le hε)
  -- the boundary point
  have hy : ∀ x₁ y₁ x₂ y₂, x₁ ∈ Ico 0 ε → x₂ ∈ Ico 0 ε →
      γ.cornerProj ψ x₁ y₁ = γ.cornerProj ψ x₂ y₂ →
      collarHeight (x₁, T y₁) = collarHeight (x₂, T y₂) →
      ((∀ i z t, |t| < 3 → y₁ ≠ γ.collarToBoundary i (z, t)) ∨
        ∀ i z t, |t| < 3 → y₂ ≠ γ.collarToBoundary i (z, t)) → y₁ = y₂ := by
    have key : ∀ x₁ y₁ x₂ y₂, x₁ ∈ Ico 0 ε → x₂ ∈ Ico 0 ε →
        γ.cornerProj ψ x₁ y₁ = γ.cornerProj ψ x₂ y₂ →
        collarHeight (x₁, T y₁) = collarHeight (x₂, T y₂) →
        (∀ i z t, |t| < 3 → y₂ ≠ γ.collarToBoundary i (z, t)) → y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ hx₁ hx₂ hP hH h₂
      obtain ⟨hs₁, hs₂⟩ := abs_lt.1 (hsmall (T y₂) hx₂)
      rcases γ.openBand_or_far hT y₂ with ⟨i, z, t, ht, h⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · exact absurd h (h₂ i z t ht)
      · rw [γ.cornerProj_plus x₂ h2 h2'] at hP
        rw [(γ.collarHeight_plus hTp x₂ h2 h2').1] at hH
        rcases γ.openBand_or_far hT y₁ with ⟨i, z, t, ht, rfl⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
        · rw [γ.cornerProj_band x₁ i z ht] at hP
          rw [γ.collarHeight_band hTc] at hH
          rw [← hP, collarToBoundary_notMem_innerBand_iff,
            abs_of_nonneg (zero_le_one.trans (one_le_cornerPos _ _))] at h2'
          have ht0 : 0 < t := hpos' hx₁ (by rw [hH]; linarith)
          rw [← hP, ← abs_eq_cornerPos (habs hx₁) h2', abs_of_pos ht0]
        · rwa [γ.cornerProj_plus x₁ h1 h1'] at hP
        · rw [(γ.collarHeight_minus hTm x₁ h1 h1').1] at hH
          linarith [(abs_lt.1 (hsmall (T y₁) hx₁)).1]
      · rw [γ.cornerProj_minus hψ3 x₂ h2 h2'] at hP
        rw [(γ.collarHeight_minus hTm x₂ h2 h2').1] at hH
        rcases γ.openBand_or_far hT y₁ with ⟨i, z, t, ht, rfl⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
        · rw [γ.cornerProj_band x₁ i z ht, eq_comm, ψ.symm_apply_eq, hψ3 i z _
            (one_le_cornerPos _ _) (cornerPos_lt_three (habs hx₁) ht).le] at hP
          rw [γ.collarHeight_band hTc] at hH
          rw [hP, collarToBoundary_notMem_innerBand_iff, abs_neg,
            abs_of_nonneg (zero_le_one.trans (one_le_cornerPos _ _))] at h2'
          have ht0 : t < 0 := hneg hx₁ (by rw [hH]; linarith)
          rw [hP, ← abs_eq_cornerPos (habs hx₁) h2', abs_of_neg ht0, neg_neg]
        · rw [(γ.collarHeight_plus hTp x₁ h1 h1').1] at hH
          linarith [(abs_lt.1 (hsmall (T y₁) hx₁)).2]
        · rw [γ.cornerProj_minus hψ3 x₁ h1 h1'] at hP
          exact ψ.symm.injective hP
    rintro x₁ y₁ x₂ y₂ hx₁ hx₂ hP hH (h | h)
    · exact (key x₂ y₂ x₁ y₁ hx₂ hx₁ hP.symm hH.symm h).symm
    · exact key x₁ y₁ x₂ y₂ hx₁ hx₂ hP hH h
  rintro ⟨x₁, y₁⟩ ⟨hx₁, -⟩ ⟨x₂, y₂⟩ ⟨hx₂, -⟩ h
  obtain ⟨hP, hH⟩ := Prod.ext_iff.1 h
  simp only at hP hH hx₁ hx₂
  -- two points of open bands
  by_cases hb : (∃ i z t, |t| < 3 ∧ y₁ = γ.collarToBoundary i (z, t)) ∧
      ∃ i z t, |t| < 3 ∧ y₂ = γ.collarToBoundary i (z, t)
  · obtain ⟨⟨i, z, t, ht, rfl⟩, j, w, s, hs, rfl⟩ := hb
    rw [γ.cornerProj_band x₁ i z ht, γ.cornerProj_band x₂ j w hs] at hP
    rw [γ.collarHeight_band hTc, γ.collarHeight_band hTc] at hH
    obtain ⟨rfl, hp⟩ := γ.eq_of_collarToBoundary_eq hP
    obtain ⟨rfl, hp⟩ := Prod.ext_iff.1 hp
    have := hinj (show (x₁, t) ∈ Ico 0 ε ×ˢ (univ : Set ℝ) from ⟨hx₁, mem_univ _⟩)
      (show (x₂, s) ∈ Ico 0 ε ×ˢ (univ : Set ℝ) from ⟨hx₂, mem_univ _⟩) (Prod.ext hp hH)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    rfl
  · have hne : (∀ i z t, |t| < 3 → y₁ ≠ γ.collarToBoundary i (z, t)) ∨
        ∀ i z t, |t| < 3 → y₂ ≠ γ.collarToBoundary i (z, t) := by
      rcases not_and_or.1 hb with h | h
      · exact Or.inl fun i z t ht e => h ⟨i, z, t, ht, e⟩
      · exact Or.inr fun i z t ht e => h ⟨i, z, t, ht, e⟩
    obtain rfl := hy x₁ y₁ x₂ y₂ hx₁ hx₂ hP hH hne
    have hne' : ∀ i z t, |t| < 3 → y₁ ≠ γ.collarToBoundary i (z, t) := hne.elim id id
    refine Prod.ext ?_ rfl
    rcases γ.openBand_or_far hT y₁ with ⟨i, z, t, ht, e⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · exact absurd e (hne' i z t ht)
    · obtain ⟨e, hs⟩ := γ.collarHeight_plus hTp x₁ h1 h1'
      rw [e, (γ.collarHeight_plus hTp x₂ h1 h1').1, sub_right_inj] at hH
      exact mul_right_cancel₀ hs.ne' hH
    · obtain ⟨e, hs⟩ := γ.collarHeight_minus hTm x₁ h1 h1'
      rw [e, (γ.collarHeight_minus hTm x₂ h1 h1').1, sub_right_inj] at hH
      exact mul_right_cancel₀ hs.ne hH

/-- **The pair of projection and height is regular off the boundary.** -/
theorem exists_pos_isLocalDiffeomorphAt_endChart (hT : γ.tori = ∅)
    (hψR : ∀ y : (𝓡∂ 3).boundary M, (ψ y : M) ∈ γ.rMinus ↔ (y : M) ∈ γ.rPlus)
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t))
    (hψd : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus → (y : M) ∉ γ.annuli →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ y)
    (hTs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ T)
    (hTc : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2)
    (hTp : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y)
    (hTm : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1) :
    ∃ ε > 0, ∀ x y, 0 < x → x < ε →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × (𝓡∂ 3).boundary M => (γ.cornerProj ψ p.1 p.2, collarHeight (p.1, T p.2)))
        (x, y) := by
  obtain ⟨ε, hε, hε1, -, -, hder⟩ := exists_pos_cornerCoordinates
  refine ⟨ε, hε, fun x y hx hxε => ?_⟩
  have hk : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y => Profile.slope (T y) :=
    Profile.contDiff_slope.contMDiff.comp hTs
  have hswap : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.swap : ℝ × (𝓡∂ 3).boundary M → _) (x, y) :=
    (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ ((𝓡∂ 3).boundary M) ∞).isLocalDiffeomorph (x, y)
  rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | hy | hy
  · -- near an annulus: corner coordinates
    let G : ℝ × ℝ → ℝ × ℝ := fun p => (cornerPos p.1 p.2, bandHeight p.1 p.2)
    have hG : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ G (x, t) := by
      have hs : ∀ᶠ p in 𝓝 ((x, t) : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ G p := by
        filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds
          (show ((x, t) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ≠ 0} from hx.ne')] with p hp
        exact ((contDiffAt_cornerPos hp p.2).prodMk
          (contDiff_bandHeight.contDiffAt)).contMDiffAt
      have hi := hder x t hx hxε
      have h := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ))
        (J := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint hs (by
          rw [mfderiv_eq_fderiv]
          exact ⟨hi, (LinearMap.injective_iff_surjective
            (f := (fderiv ℝ G (x, t) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hi⟩)
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    let I₂ := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ)))
        ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
        (fun q : ℝ × Circle × ℝ => (q.2.1, (q.1, q.2.2))) (x, (z, t)) :=
      ({ toFun := fun q => (q.2.1, (q.1, q.2.2))
         invFun := fun q => (q.2.1, (q.1, q.2.2))
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         contMDiff_toFun := (contMDiff_fst.comp contMDiff_snd).prodMk
          (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
         contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
          (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)) } :
        Diffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
          (ℝ × Circle × ℝ) (Circle × ℝ × ℝ) ∞).isLocalDiffeomorph _
    have h2 : IsLocalDiffeomorphAt ((𝓡 1).prod I₂) ((𝓡 1).prod I₂) ∞
        (Prod.map id G) ((z, (x, t)) : Circle × ℝ × ℝ) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z).prodMap hG
    have h3 : IsLocalDiffeomorphAt ((𝓡 1).prod I₂) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : Circle × ℝ × ℝ => ((q.1, q.2.1), q.2.2)) (z, G (x, t)) :=
      (Diffeomorph.prodAssoc (𝓡 1) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Circle ℝ ℝ ∞).symm.isLocalDiffeomorph _
    have h4 : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (γ.collarToBoundary i) id) ((z, cornerPos x t), bandHeight x t) :=
      (γ.isLocalDiffeomorph_collarToBoundary i _).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)
    have hP : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id (γ.collarToBoundary i)) (x, (z, t)) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x).prodMap
        (γ.isLocalDiffeomorph_collarToBoundary i (z, t))
    refine hP.of_comp_right (IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (((h1.comp (K := (𝓡 1).prod I₂) (P := Circle × ℝ × ℝ) h2).comp
        (K := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (P := (Circle × ℝ) × ℝ) h3).comp
        (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := (𝓡∂ 3).boundary M × ℝ) h4) ?_)
    filter_upwards [((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_snd.comp continuous_snd)).mem_nhds
      (show ((x, (z, t)) : ℝ × Circle × ℝ) ∈ (fun q : ℝ × Circle × ℝ => q.2.2) ⁻¹'
        {s : ℝ | |s| < 3} from ht)] with q hq
    exact Prod.ext (γ.cornerProj_band q.1 i q.2.1 hq) (γ.collarHeight_band hTc q.1 i q.2.1 q.2.2)
  · have hne : Profile.slope (T y) ≠ 0 := (γ.collarHeight_plus hTp x hy.1 hy.2).2.ne'
    refine (hswap.comp (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := (𝓡∂ 3).boundary M × ℝ)
      (isLocalDiffeomorphAt_shear hk 1 (p := (y, x)) hne)).congr_of_eventuallyEq ?_
    filter_upwards [((γ.isOpen_farPlus hT).preimage continuous_snd).mem_nhds
      (show ((x, y) : ℝ × (𝓡∂ 3).boundary M) ∈ Prod.snd ⁻¹'
        {u : (𝓡∂ 3).boundary M | (u : M) ∈ γ.rPlus ∧ u ∉ γ.innerBand} from hy)] with q hq
    exact Prod.ext (γ.cornerProj_plus q.1 hq.1 hq.2) (γ.collarHeight_plus hTp q.1 hq.1 hq.2).1
  · have hne : Profile.slope (T y) ≠ 0 := (γ.collarHeight_minus hTm x hy.1 hy.2).2.ne
    have hu : (ψ.symm y : M) ∈ γ.rPlus := by
      rw [← hψR, ψ.apply_symm_apply]
      exact hy.1
    have hua : (ψ.symm y : M) ∉ γ.annuli := by
      have h := γ.cornerProj_notMem_annuli hT hψ3 hψR one_ne_zero y
      rwa [γ.cornerProj_minus hψ3 1 hy.1 hy.2] at h
    have hψs := isLocalDiffeomorphAt_symm_apply ψ (hψd _ hu hua)
    rw [ψ.apply_symm_apply] at hψs
    refine ((hswap.comp (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := (𝓡∂ 3).boundary M × ℝ)
      (isLocalDiffeomorphAt_shear hk (-1) (p := (y, x)) hne)).comp
        (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := (𝓡∂ 3).boundary M × ℝ)
      (hψs.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))
      ).congr_of_eventuallyEq ?_
    filter_upwards [((γ.isOpen_farMinus hT).preimage continuous_snd).mem_nhds
      (show ((x, y) : ℝ × (𝓡∂ 3).boundary M) ∈ Prod.snd ⁻¹'
        {u : (𝓡∂ 3).boundary M | (u : M) ∈ γ.rMinus ∧ u ∉ γ.innerBand} from hy)] with q hq
    exact Prod.ext (γ.cornerProj_minus hψ3 q.1 hq.1 hq.2)
      (γ.collarHeight_minus hTm q.1 hq.1 hq.2).1

/-- The collar squeezed into depth less than `ε`, as an open embedding of the whole. -/
theorem exists_isOpenEmbedding_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1, IsOpenEmbedding ρ ∧
      (∀ r, halfLineCoord (ρ r) = ε * halfLineCoord r / (1 + halfLineCoord r)) ∧
      range ρ = {r | halfLineCoord r < ε} := by
  let f : EuclideanHalfSpace 1 → {r : EuclideanHalfSpace 1 // halfLineCoord r < ε} := fun r =>
    ⟨halfLineMk (ε * halfLineCoord r / (1 + halfLineCoord r)), by
      have h0 := Manifold.halfLineCoord_nonneg r
      rw [Manifold.halfLineCoord_mk_of_nonneg (by positivity), div_lt_iff₀ (by linarith)]
      linarith⟩
  let g : {r : EuclideanHalfSpace 1 // halfLineCoord r < ε} → EuclideanHalfSpace 1 := fun r =>
    halfLineMk (halfLineCoord r.1 / (ε - halfLineCoord r.1))
  have hc : Continuous (halfLineCoord : EuclideanHalfSpace 1 → ℝ) :=
    Manifold.continuous_halfLineCoord
  let φ : EuclideanHalfSpace 1 ≃ₜ {r : EuclideanHalfSpace 1 // halfLineCoord r < ε} :=
    { toFun := f
      invFun := g
      left_inv := fun r => Manifold.halfLine_ext (by
        have h0 := Manifold.halfLineCoord_nonneg r
        have h1 : (0 : ℝ) < 1 + halfLineCoord r := by linarith
        simp only [f, g]
        rw [Manifold.halfLineCoord_mk_of_nonneg (t := ε * halfLineCoord r / (1 + halfLineCoord r))
          (by positivity)]
        have e : ε - ε * halfLineCoord r / (1 + halfLineCoord r) = ε / (1 + halfLineCoord r) := by
          field_simp
          ring
        rw [e, div_div_div_cancel_right₀ h1.ne', mul_div_cancel_left₀ _ hε.ne',
          Manifold.halfLineCoord_mk_of_nonneg h0])
      right_inv := fun r => Subtype.ext (Manifold.halfLine_ext (by
        have h0 := Manifold.halfLineCoord_nonneg r.1
        have h1 : 0 < ε - halfLineCoord r.1 := sub_pos.2 r.2
        simp only [f, g]
        rw [Manifold.halfLineCoord_mk_of_nonneg (t := halfLineCoord r.1 / (ε - halfLineCoord r.1))
          (by positivity)]
        have e : (1 : ℝ) + halfLineCoord r.1 / (ε - halfLineCoord r.1) =
            ε / (ε - halfLineCoord r.1) := by
          field_simp
          ring
        rw [e, mul_div_assoc', div_div_div_cancel_right₀ h1.ne', mul_div_cancel_left₀ _ hε.ne',
          Manifold.halfLineCoord_mk_of_nonneg h0]))
      continuous_toFun := (Manifold.continuous_halfLineMk.comp ((continuous_const.mul hc).div
        (continuous_const.add hc) fun r => ne_of_gt
          (show (0 : ℝ) < 1 + halfLineCoord r by
            linarith [Manifold.halfLineCoord_nonneg r]))).subtype_mk _
      continuous_invFun := Manifold.continuous_halfLineMk.comp
        ((hc.comp continuous_subtype_val).div (continuous_const.sub
          (hc.comp continuous_subtype_val)) fun r => (sub_pos.2 r.2).ne') }
  refine ⟨fun r => (φ r).1, (isOpen_lt hc continuous_const).isOpenEmbedding_subtypeVal.comp
    φ.isOpenEmbedding, fun r => ?_, ?_⟩
  · have h0 := Manifold.halfLineCoord_nonneg r
    exact Manifold.halfLineCoord_mk_of_nonneg (by positivity)
  · exact (φ.surjective.range_comp Subtype.val).trans Subtype.range_val

/-- **A product structure with the height as second coordinate near the boundary.**  Given a
product structure `e` with standard boundary values, another homeomorphism `E` from `M` has the
inverse values of `e` on the boundary and, in a small collar, the projection and the height as its
two coordinates. -/
theorem exists_homeomorph_endChart (hT : γ.tori = ∅)
    {e : γ.rPlus × HeightInterval ≃ₜ M}
    (htop : ∀ x, e (x, ⟨1, by norm_num⟩) = x)
    (hbot : ∀ x, e (x, ⟨-1, by norm_num⟩) = ψ (γ.rPlusToBoundary x))
    (hside : ∀ i z (x : γ.rPlus) (τ : HeightInterval), (x : M) = γ.collar i (z, 1) →
      e (x, τ) = γ.collar i (z, riseInv τ))
    (hψR : ∀ y : (𝓡∂ 3).boundary M, (ψ y : M) ∈ γ.rMinus ↔ (y : M) ∈ γ.rPlus)
    (hψ3 : ∀ i z t, 1 ≤ t → t ≤ 3 →
      ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t))
    {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} (hc : IsOpenEmbedding c)
    (hc0 : ∀ y, c (halfLineMk 0, y) = y)
    {f : M → ℝ} (hfI : ∀ q, f q ∈ Icc (-1 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hfc : ∀ r y, halfLineCoord r < δ → f (c (r, y)) = collarHeight (halfLineCoord r, T y))
    (hTs : Continuous T)
    (hTc : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2)
    (hTp : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y)
    (hTm : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1) :
    ∃ (E : M ≃ₜ γ.rPlus × HeightInterval) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, E q = e.symm q) ∧
      ∀ r y, halfLineCoord r < ε →
        γ.rPlusToBoundary (E (c (r, y))).1 = γ.cornerProj ψ (halfLineCoord r) y ∧
        ((E (c (r, y))).2 : ℝ) = f (c (r, y)) := by
  obtain ⟨ε₁, hε₁, hε₁1, hpos, hinj, -⟩ := exists_pos_cornerCoordinates
  set ε := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨ρ, hρ, hρv, hρr⟩ := exists_isOpenEmbedding_squeeze hε
  let rc : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M := c ∘ Prod.map ρ id
  have hrc : IsOpenEmbedding rc := hc.comp (hρ.prodMap IsOpenEmbedding.id)
  have hρlt : ∀ r, halfLineCoord (ρ r) ∈ Ico 0 ε := fun r =>
    ⟨Manifold.halfLineCoord_nonneg _, hρr.subset (mem_range_self r)⟩
  let cY : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → γ.rPlus × HeightInterval := fun p =>
    (⟨γ.cornerProj ψ (halfLineCoord (ρ p.1)) p.2, γ.cornerProj_mem_rPlus hT hψR hψ3 _ _⟩,
      ⟨f (rc p), hfI _⟩)
  have hval : ∀ p, f (rc p) = collarHeight (halfLineCoord (ρ p.1), T p.2) := fun p =>
    hfc _ _ ((hρlt p.1).2.trans_le (min_le_right _ _))
  have hcoord : Continuous fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M =>
      halfLineCoord (ρ p.1) :=
    Manifold.continuous_halfLineCoord.comp (hρ.continuous.comp continuous_fst)
  have hcYc : Continuous cY := by
    refine ((continuous_subtype_val.comp ((γ.continuous_cornerProj hT hψ3).comp
      (hcoord.prodMk continuous_snd))).subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
    exact (contDiff_collarHeight.continuous.comp
      (hcoord.prodMk (hTs.comp continuous_snd))).congr fun p => (hval p).symm
  have hcYi : Injective cY := by
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h2' : f (rc p) = f (rc q) := congrArg Subtype.val h2
    rw [hval, hval] at h2'
    have := γ.injOn_cornerProj_collarHeight hT hψ3 hTc hTp hTm hε₁1 hpos hinj
      (show (halfLineCoord (ρ p.1), p.2) ∈ Ico 0 ε₁ ×ˢ (univ : Set _) from
        ⟨⟨(hρlt _).1, (hρlt _).2.trans_le (min_le_left _ _)⟩, mem_univ _⟩)
      (show (halfLineCoord (ρ q.1), q.2) ∈ Ico 0 ε₁ ×ˢ (univ : Set _) from
        ⟨⟨(hρlt _).1, (hρlt _).2.trans_le (min_le_left _ _)⟩, mem_univ _⟩)
      (Prod.ext (Subtype.ext (congrArg (fun u : γ.rPlus => (u : M)) h1)) h2')
    exact Prod.ext (hρ.injective (Manifold.halfLine_ext (Prod.ext_iff.1 this).1))
      (Prod.ext_iff.1 this).2
  have hρ0 : ρ (halfLineMk 0) = halfLineMk 0 := Manifold.halfLine_ext (by
    rw [hρv, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp)
  have hrc0 : ∀ y, rc (halfLineMk 0, y) = y := fun y => by
    show c (ρ (halfLineMk 0), y) = _
    rw [hρ0, hc0]
  have hbd : ∀ y, e (cY (halfLineMk 0, y)) = y := by
    intro y
    have hx : halfLineCoord (ρ (halfLineMk 0)) = 0 := by
      rw [hρ0, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    have hH : f (rc (halfLineMk 0, y)) = collarHeight (0, T y) := by rw [hval, hx]
    set p := cY (halfLineMk 0, y)
    have hp1 : γ.rPlusToBoundary p.1 = γ.cornerProj ψ 0 y := Subtype.ext (by
      show ((γ.cornerProj ψ (halfLineCoord (ρ (halfLineMk 0))) y : (𝓡∂ 3).boundary M) : M) = _
      rw [hx])
    have hp2 : (p.2 : ℝ) = collarHeight (0, T y) := hH
    have hone : (p.2 : ℝ) = 1 → e p = p.1 := fun h => by
      rw [show p = (p.1, ⟨1, by norm_num⟩) from Prod.ext rfl (Subtype.ext h), htop]
    have hminus : (p.2 : ℝ) = -1 → e p = ψ (γ.rPlusToBoundary p.1) := fun h => by
      rw [show p = (p.1, ⟨-1, by norm_num⟩) from Prod.ext rfl (Subtype.ext h), hbot]
    rcases γ.openBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · rw [γ.cornerProj_band 0 i z ht, cornerPos_zero] at hp1
      rw [γ.collarHeight_band hTc, bandHeight_zero_left] at hp2
      rcases le_or_gt |t| 1 with h | h
      · rw [max_eq_right h] at hp1
        rw [Profile.saturate_of_abs_le (h.trans (by norm_num))] at hp2
        rw [show p = (p.1, p.2) from rfl, hside i z p.1 p.2 (congrArg Subtype.val hp1), hp2,
          riseInv_rise (abs_le.1 h)]
        rfl
      · rw [max_eq_left h.le] at hp1
        rcases lt_abs.1 h with h' | h'
        · rw [abs_of_pos (by linarith)] at hp1
          rw [Profile.rise_of_ge] at hp2
          · rw [hone hp2, ← hp1]
            rfl
          · exact (Profile.one_lt_saturate_iff.2 h').le
        · rw [abs_of_neg (by linarith)] at hp1
          rw [Profile.rise_of_le] at hp2
          · rw [hminus hp2, hp1, hψ3 i z (-t) (by linarith) (by linarith [(abs_lt.1 ht).1]),
              neg_neg]
          · exact (Profile.saturate_lt_neg_one_iff.2 (by linarith)).le
    · rw [γ.cornerProj_plus 0 hy hy'] at hp1
      rw [(γ.collarHeight_plus hTp 0 hy hy').1, zero_mul, sub_zero] at hp2
      rw [hone hp2, ← hp1]
      rfl
    · rw [γ.cornerProj_minus hψ3 0 hy hy'] at hp1
      rw [(γ.collarHeight_minus hTm 0 hy hy').1, zero_mul, sub_zero] at hp2
      rw [hminus hp2, hp1, ψ.apply_symm_apply]
  -- the chart is open: invariance of domain
  have hcYo : IsOpenEmbedding cY := by
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
    let U : TopologicalSpace.Opens M := ⟨range rc, hrc.isOpen_range⟩
    have hmfd : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanHalfSpace 3) X], Canon.IsTopologicalManifoldWithBoundary 3 X :=
      fun {X} => Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
    let φ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M ≃ₜ U := hrc.isEmbedding.toHomeomorph
    have hopen : IsOpenMap (fun u : U => e (cY (φ.symm u))) := by
      refine Canon.isOpenMap_of_injective_boundary (n := 3) hmfd hmfd
        (e.continuous.comp (hcYc.comp φ.symm.continuous))
        (e.injective.comp (hcYi.comp φ.symm.injective)) fun u hu => ?_
      have huM : (u : M) ∈ (𝓡∂ 3).boundary M := by
        rw [← Canon.manifoldBoundary_eq_boundary]
        exact (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
          U.2.isOpenEmbedding_subtypeVal u).2 hu
      have hφu : φ.symm u = (halfLineMk 0, ⟨u, huM⟩) := by
        rw [φ.symm_apply_eq]
        exact Subtype.ext (hrc0 ⟨u, huM⟩).symm
      rw [hφu, hbd, Canon.manifoldBoundary_eq_boundary]
      exact huM
    have hcYeq : cY = e.symm ∘ (fun u : U => e (cY (φ.symm u))) ∘ φ := by
      funext p
      simp
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcYc hcYi ?_
    rw [hcYeq]
    exact e.symm.isOpenMap.comp (hopen.comp φ.isOpenMap)
  obtain ⟨E, hEret, hE⟩ := Manifold.exists_homeomorph_collarPush hrc hcYo e.symm (Equiv.refl _)
    fun y => by rw [hrc0, Equiv.refl_apply, e.symm_apply_eq, hbd]
  refine ⟨E, ε / 2, half_pos hε, ?_, fun q hq => ?_, fun r y hr => ?_⟩
  · linarith [min_le_right ε₁ δ]
  · have h := hE (halfLineMk 0) ⟨q, hq⟩ (by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact zero_le_one)
    rw [hrc0] at h
    rw [h, Equiv.refl_apply, eq_comm, e.symm_apply_eq, hbd]
  · obtain ⟨s, hs⟩ : r ∈ range ρ := hρr.superset (by
      show halfLineCoord r < ε
      linarith)
    have hs1 : halfLineCoord s ≤ 1 := by
      have h0 := Manifold.halfLineCoord_nonneg s
      rw [← hs, hρv, div_lt_iff₀ (by linarith)] at hr
      nlinarith
    have h := hE s y hs1
    have hrcs : rc (s, y) = c (r, y) := by
      show c (ρ s, y) = _
      rw [hs]
    rw [hrcs, Equiv.refl_apply] at h
    rw [h]
    refine ⟨Subtype.ext ?_, ?_⟩
    · show ((γ.cornerProj ψ (halfLineCoord (ρ s)) y : (𝓡∂ 3).boundary M) : M) = _
      rw [hs]
    · show f (rc (s, y)) = _
      rw [hrcs]

end SuturedManifold

end Sutured
