/-
A coordinate ball of a thickened surface moved into a column.
-/
import Canon.Bridge.Proofs.Skein.Marked.CrossingCube
import Canon.Bridge.Proofs.Skein.Marked.Models
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Bridge.Proofs.Skein.Marked.Untwisted
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.SqrtSign
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# A coordinate ball moved into a column

By the disc theorem an oriented coordinate ball of `F × ℝ` is carried, by an isotopy of `F × ℝ`
with compact support in the interior, onto the ball of a column over a plane chart.  Such an
isotopy carries every link of `(F, B)` to an isotopic link.

## Main results

* `Skein.MarkedBridge.isVerticalChart_columnChart`: columns give vertical charts.
* `Skein.MarkedBridge.boxChart`: a vertical chart in which the closed box is exactly a column.
* `Skein.MarkedBridge.exists_isotopy_ball_column`: the ball moved into a column.
* `Skein.MarkedBridge.exists_isotopy_ball_box`: the ball moved onto the box of a column.
* `Skein.MarkedBridge.isMarkedLinkParam_image`, `Skein.MarkedBridge.exists_markedLink_image`:
  the links moved by such an isotopy.
-/

noncomputable section

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open Canon Canon.Skein

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Columns are vertical charts -/

/-- The positive direction of the line is that of increasing height. -/
private theorem isPositiveFrame_line (t : ℝ) {d : ℝ} (hd : 0 < d) :
    IsPositiveFrame (Manifold3.realLine.toOther.orient t) fun _ => d := by
  unfold Manifold3.realLine
  rw [Manifold.Orientation.toOther_ofModel]
  show IsPositiveFrame (((Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).orientation) fun _ => d
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
  simp [Basis.det_apply, Basis.toMatrix_apply, hd]

/-- The height in a column increases along the verticals. -/
private theorem exists_hasDerivAt_columnHeight {c r : ℝ} (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) (z : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt
      (fun z => Real.log ((c + r * StatedClosed.squeeze z) /
        (1 - (c + r * StatedClosed.squeeze z)))) d z := by
  obtain ⟨a, b⟩ := abs_lt.1 (StatedClosed.abs_squeeze_lt z)
  obtain ⟨d, hd, hd'⟩ := StatedClosed.exists_hasDerivAt_squeeze z
  set h := c + r * StatedClosed.squeeze z with hh
  have p0 : 0 < h := by nlinarith
  have p1 : 0 < 1 - h := by nlinarith
  have hf := (hd'.const_mul r).const_add c
  refine ⟨_, ?_, (hf.div (hf.const_sub 1) p1.ne').log (div_ne_zero p0.ne' p1.ne')⟩
  simp only [← hh]
  rw [show r * d * (1 - h) - h * -(r * d) = r * d by ring]
  exact div_pos (div_pos (mul_pos hr hd) (pow_pos p1 2)) (div_pos p0 p1)

/-- The height in a column is smooth. -/
private theorem contDiff_columnHeight {c r : ℝ} (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1) :
    ContDiff ℝ ∞ fun z => Real.log ((c + r * StatedClosed.squeeze z) /
      (1 - (c + r * StatedClosed.squeeze z))) := by
  have hsq : ContDiff ℝ ∞ StatedClosed.squeeze :=
    (Torus.contDiff_squash.comp (contDiff_const.mul contDiff_id)).div_const 4
  have hh : ContDiff ℝ ∞ fun z => c + r * StatedClosed.squeeze z :=
    contDiff_const.add (contDiff_const.mul hsq)
  have hpos : ∀ z, 0 < c + r * StatedClosed.squeeze z ∧
      0 < 1 - (c + r * StatedClosed.squeeze z) := fun z => by
    obtain ⟨a, b⟩ := abs_lt.1 (StatedClosed.abs_squeeze_lt z)
    constructor <;> nlinarith
  exact (hh.div (contDiff_const.sub hh) fun z => (hpos z).2.ne').log
    fun z => (div_pos (hpos z).1 (hpos z).2).ne'

/-- The column over a positive plane chart of an open subset is a vertical chart. -/
theorem isVerticalChart_columnChart (o : Manifold.Orientation (𝓡∂ 2) F)
    {U : TopologicalSpace.Opens F} {ψ : EuclideanSpace ℝ (Fin 2) → U}
    (hψ : IsPositivePlaneChart (o.toOther.restrict U) ψ) {c r : ℝ} (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) : IsVerticalChart o (columnChart ψ c r) := by
  let L : ℝ → ℝ := fun z => Real.log ((c + r * StatedClosed.squeeze z) /
    (1 - (c + r * StatedClosed.squeeze z)))
  have hL : ContDiff ℝ ∞ L := contDiff_columnHeight hr h0 h1
  have hLd : ∀ z, 0 < deriv L z := fun z => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_columnHeight hr h0 h1 z
    rwa [h.deriv]
  let pr : V →L[ℝ] EuclideanSpace ℝ (Fin 2) := planeProj
  have hP : ContMDiff (𝓡 3) (𝓡∂ 2) ∞ fun p : V => ψ (Canon.Skein.planePoint p) :=
    hψ.2.1.comp pr.contDiff.contMDiff
  have hP' : ContMDiff (𝓡 3) (𝓡∂ 2) ∞ fun p : V => (ψ (Canon.Skein.planePoint p) : F) :=
    contMDiff_subtype_val.comp hP
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p : V => L (p 2) :=
    (hL.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff
  have hs : ContMDiff (𝓡 3) thickeningModel ∞ (columnChart ψ c r) := hP'.prodMk hH
  have hd : ∀ p v, differential (𝓡 3) thickeningModel (columnChart ψ c r) p v =
      (differential (𝓡 2) (𝓡∂ 2) ψ (Canon.Skein.planePoint p) (Canon.Skein.planePoint v),
        deriv L (p 2) * v 2) := by
    intro p v
    show mfderiv (𝓡 3) thickeningModel (fun q : V =>
      ((fun q => (ψ (Canon.Skein.planePoint q) : F)) q,
      (fun q : V => L (q 2)) q)) p v = _
    rw [mfderiv_prodMk (hP'.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))]
    refine Prod.ext ?_ ?_
    · show mfderiv (𝓡 3) (𝓡∂ 2) (Subtype.val ∘ fun q : V => ψ (Canon.Skein.planePoint q)) p v = _
      rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hP.mdifferentiableAt (by simp)), mfderiv_subtypeVal_opens]
      show mfderiv (𝓡 3) (𝓡∂ 2) (ψ ∘ pr) p v = _
      rw [mfderiv_comp p (hψ.2.1.mdifferentiableAt (by simp))
        (pr.contDiff.contMDiff.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) p),
        mfderiv_eq_fderiv, pr.fderiv]
      rfl
    · show mfderiv (𝓡 3) 𝓘(ℝ) (fun q : V => L (q 2)) p v = _
      have hf := (hL.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
        (f := fun q : V => q 2) p (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      rw [mfderiv_eq_fderiv, show fderiv ℝ (fun q : V => L (q 2)) p = _ from hf.fderiv]
      rfl
  have hinj : Injective (columnChart ψ c r) := fun p q h => by
    have e1 : Canon.Skein.planePoint p = Canon.Skein.planePoint q :=
      hψ.1.injective (Subtype.ext (congrArg Prod.fst h))
    have e2 : p 2 = q 2 := (strictMono_of_deriv_pos hLd).injective (congrArg Prod.snd h)
    ext i
    fin_cases i
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e1
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e1
    · exact e2
  have hbψ : ∀ x, Bijective (differential (𝓡 2) (𝓡∂ 2) ψ x) := fun x =>
    StatedClosed.IsPositivePlaneChart.bijective_differential hψ x
  have hbij : ∀ p, Bijective (differential (𝓡 3) thickeningModel (columnChart ψ c r) p) := by
    intro p
    have hi : Injective (differential (𝓡 3) thickeningModel (columnChart ψ c r) p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hd] at hv
      obtain ⟨a, b⟩ := Prod.ext_iff.1 hv
      have a' : Canon.Skein.planePoint v = 0 := (hbψ _).1 (a.trans (map_zero _).symm)
      ext i
      fin_cases i
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) a'
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) a'
      · exact (mul_eq_zero.1 b).resolve_left (hLd _).ne'
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (𝓡 3) thickeningModel (columnChart ψ c r) p).toLinearMap)
      (by simp)).1 hi⟩
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  have horient : ∀ x : U, (o.toOther.restrict U).orient x = o.toOther.orient (x : F) := fun x => by
    have h := ManifoldOrientation.isOrientationPreserving_restrict o.toOther U x
    rw [show differential (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → F) x =
      ContinuousLinearMap.id ℝ _ by unfold differential; rw [mfderiv_subtypeVal_opens]] at h
    exact (preservesOrientation_id _).unique h
  refine ⟨⟨.of_continuous_injective_isOpenMap hs.continuous hinj
    (isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) hbij), hs, h3, fun p => ?_⟩,
    fun p => ⟨deriv L (p 2), hLd _, ?_⟩⟩
  · have hψp := hψ.2.2 (Canon.Skein.planePoint p)
    rw [horient] at hψp
    have h := (isPositiveFrame_prodOrientation_iff (o.toOther.orient (columnChart ψ c r p).1)
      (Manifold3.realLine.toOther.orient (columnChart ψ c r p).2) _ _).2
      (Or.inl ⟨hψp, isPositiveFrame_line _ (hLd (p 2))⟩)
    rw [show thickenedOrientation o = o.prod Manifold3.realLine from rfl,
      Manifold.Orientation.toOther_prod]
    refine Eq.mp (congrArg (IsPositiveFrame _) ?_) h
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ).surjective i
    rw [hd, prodFrame, comp_apply, Equiv.symm_apply_apply]
    rcases s with j | j
    · have hj : Fin.cast h3 (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inl j)) =
          Fin.castSucc (Fin.cast finrank_euclideanSpace_fin j) := Fin.ext rfl
      rw [hj]
      have hk : ∀ k : Fin 2,
          Canon.Skein.planePoint (EuclideanSpace.single (Fin.castSucc k) (1 : ℝ)) =
          EuclideanSpace.single k 1 := fun k => by
        ext i; fin_cases i <;> fin_cases k <;> simp [Canon.Skein.planePoint]
      simp [hk]
      exact fun h2 => absurd h2.symm (Fin.castSucc_ne_last _)
    · rw [show Fin.cast h3 (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inr j)) = 2 from
        Fin.ext (by have hj : j.val = 0 := by have := j.isLt; simp at this; omega
                    simp [prodFrameEquiv, hj])]
      have : Canon.Skein.planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
        ext i; fin_cases i <;> simp [Canon.Skein.planePoint]
      simp [this]
  · rw [show (mfderiv (𝓡 3) thickeningModel (columnChart ψ c r) p vertical : Vec3) = _
      from hd p vertical]
    have : Canon.Skein.planePoint vertical = 0 := by
      ext i; fin_cases i <;> simp [Canon.Skein.planePoint, vertical]
    rw [this, map_zero]
    simp [vertical]
    rfl

/-- Space flattened four times in the height, as a linear map. -/
def boxFlattenLin : V →ₗ[ℝ] V :=
  Matrix.toLpLin 2 2 !![1, 0, 0; 0, 1, 0; 0, 0, 1 / 4]

theorem det_boxFlattenLin : LinearMap.det boxFlattenLin = 1 / 4 := by
  rw [boxFlattenLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_three]

/-- Space flattened four times in the height. -/
def boxFlatten : V ≃L[ℝ] V :=
  (LinearMap.equivOfDetNeZero boxFlattenLin
    (by rw [det_boxFlattenLin]; norm_num)).toContinuousLinearEquiv

theorem boxFlatten_apply (p : V) : boxFlatten p = !₂[p 0, p 1, p 2 / 4] := by
  show boxFlattenLin p = _
  ext k
  fin_cases k <;>
    simp [boxFlattenLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]

/-- The chart of a column in which the heights are squeezed only outside the closed box. -/
def boxChart {U : TopologicalSpace.Opens F} (ψ : EuclideanSpace ℝ (Fin 2) → U) (c r : ℝ) (p : V) :
    F × ℝ :=
  columnChart ψ c (4 * r) (boxFlatten p)

omit [IsManifold (𝓡∂ 2) ∞ F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- On the closed box the heights of the chart are exactly those of the column. -/
theorem boxChart_eq {U : TopologicalSpace.Opens F} (ψ : EuclideanSpace ℝ (Fin 2) → U) (c r : ℝ)
    {p : V} (hp : |p 2| ≤ 1) :
    boxChart ψ c r p = ((ψ (Canon.Skein.planePoint p) : F),
      Real.log ((c + r * p 2) / (1 - (c + r * p 2)))) := by
  have e : 4 * r * StatedClosed.squeeze (p 2 / 4) = r * p 2 := by
    rw [StatedClosed.squeeze, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      Torus.squash_eq_self hp]
    ring
  simp only [boxChart, columnChart, boxFlatten_apply, Canon.Skein.planePoint]
  simp [e]

/-- The chart of a column with exact box is a vertical chart. -/
theorem isVerticalChart_boxChart (o : Manifold.Orientation (𝓡∂ 2) F)
    {U : TopologicalSpace.Opens F} {ψ : EuclideanSpace ℝ (Fin 2) → U}
    (hψ : IsPositivePlaneChart (o.toOther.restrict U) ψ) {c r : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ c - 4 * r) (h1 : c + 4 * r ≤ 1) : IsVerticalChart o (boxChart ψ c r) := by
  obtain ⟨hpos, hv⟩ := isVerticalChart_columnChart o hψ (by linarith : (0 : ℝ) < 4 * r) h0 h1
  have hlin : IsPositiveEmbedding (standardOrientation 3) boxFlatten :=
    isPositiveEmbedding_of_isOrientationPreserving boxFlatten.contDiff.contMDiff
      boxFlatten.injective fun x => by
        refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
        rw [show differential (𝓡 3) (𝓡 3) boxFlatten x = fderiv ℝ boxFlatten x from
          mfderiv_eq_fderiv, boxFlatten.fderiv]
        show 0 < LinearMap.det boxFlattenLin
        rw [det_boxFlattenLin]
        norm_num
  refine ⟨hlin.comp hpos.2.1 hpos.1.injective hpos.isOrientationPreserving, fun p => ?_⟩
  obtain ⟨d, hd, e⟩ := hv (boxFlatten p)
  refine ⟨d / 4, by positivity, ?_⟩
  have hc : mfderiv (𝓡 3) thickeningModel (boxChart ψ c r) p =
      (mfderiv (𝓡 3) thickeningModel (columnChart ψ c (4 * r)) (boxFlatten p)).comp
        (boxFlatten : V →L[ℝ] V) :=
    ((hpos.2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      boxFlatten.hasFDerivAt.hasMFDerivAt).mfderiv
  let L : V →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv (𝓡 3) thickeningModel (columnChart ψ c (4 * r)) (boxFlatten p)
  have e4 : boxFlatten vertical = (1 / 4 : ℝ) • (vertical : V) := by
    ext k; fin_cases k <;> simp [boxFlatten_apply, vertical]
  rw [hc]
  show L (boxFlatten vertical) = _
  rw [e4, map_smul, show L vertical = (0, d) from e]
  simp [div_eq_inv_mul]

/-! ### Moves with compact support -/

/-- The maps `Ψ u` are diffeomorphisms which fix everything outside a compact part `C` of the
interior, the first being the identity. -/
private def IsMove (Ψ : ℝ → F × ℝ → F × ℝ) : Prop :=
  ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ (fun q : ℝ × F × ℝ => Ψ q.1 q.2) ∧
    (∀ u, Bijective (Ψ u) ∧ ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x)) ∧
    (∀ x, Ψ 0 x = x) ∧
    ∃ C, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) ∧ ∀ u, ∀ x ∉ C, Ψ u x = x

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Moves one after the other make a move. -/
private theorem IsMove.trans {Ψ Ψ' : ℝ → F × ℝ → F × ℝ} (h : IsMove Ψ) (h' : IsMove Ψ') :
    IsMove fun u x => Ψ' u (Ψ u x) := by
  obtain ⟨hs, hb, h0, C, hC, hCi, hf⟩ := h
  obtain ⟨hs', hb', h0', C', hC', hCi', hf'⟩ := h'
  refine ⟨hs'.comp (contMDiff_fst.prodMk hs), fun u => ⟨(hb' u).1.comp (hb u).1, fun x => ?_⟩,
    fun x => show Ψ' 0 (Ψ 0 x) = x by rw [h0, h0'], C ∪ C', hC.union hC',
    fun x hx => hx.elim (hCi x) (hCi' x),
    fun u x hx => ?_⟩
  · show Bijective (mfderiv thickeningModel thickeningModel (Ψ' u ∘ Ψ u) x)
    have hsu : ContMDiff thickeningModel thickeningModel ∞ (Ψ u) :=
      hs.comp (contMDiff_const.prodMk contMDiff_id)
    have hsu' : ContMDiff thickeningModel thickeningModel ∞ (Ψ' u) :=
      hs'.comp (contMDiff_const.prodMk contMDiff_id)
    rw [mfderiv_comp x (hsu'.mdifferentiableAt (by simp)) (hsu.mdifferentiableAt (by simp))]
    exact ((hb' u).2 _).comp ((hb u).2 x)
  · simp only [mem_union, not_or] at hx
    show Ψ' u (Ψ u x) = x
    rw [hf u x hx.1, hf' u x hx.2]

variable [T2Space F]

/-- A supported diffeotopy of space, read in an embedded copy, is a move. -/
private theorem exists_isMove {χ : V → F × ℝ} {o : ManifoldOrientation thickeningModel (F × ℝ)}
    (hχ : IsPositiveEmbedding o χ) {g : ℝ → V → V}
    (hg : ContDiff ℝ ∞ fun p : ℝ × V => g p.1 p.2) {C : Set V} (hC : IsCompact C)
    (hgC : ∀ s q, q ∉ C → g s q = q) (hg0 : ∀ q, g 0 q = q) (hgi : ∀ s, Injective (g s))
    (hgd : ∀ s q, Injective (fderiv ℝ (g s) q)) :
    IsMove fun s => extendById χ (g s) := by
  have hb : ∀ q, Bijective (mfderiv (𝓡 3) thickeningModel χ q) := hχ.bijective_mfderiv
  refine ⟨contMDiff_extendById hχ.2.1 hχ.1 hb hg hC hgC,
    fun s => ⟨⟨injective_extendById hχ.1 hgC hgi s, fun y => ?_⟩, fun x => ?_⟩,
    fun x => ?_, χ '' C, hC.image hχ.1.continuous, ?_,
    fun s x hx => extendById_of_notMem hχ.1 hgC hx⟩
  · by_cases hy : y ∈ range χ
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨p, rfl⟩ := surjective_of_eq_id_outside
        (hg.comp (contDiff_const.prodMk contDiff_id)) (hgd s) hC (hgC s) q
      exact ⟨χ p, extendById_apply hχ.1.injective _ p⟩
    · exact ⟨y, extend_apply' _ _ _ hy⟩
  · have hi := injective_mfderiv_extendById hχ.2.1 hχ.1 hb hg hC hgC hgd s x
    let D : Vec3 →L[ℝ] Vec3 := mfderiv thickeningModel thickeningModel (extendById χ (g s)) x
    exact ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩
  · by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      show extendById χ (g 0) (χ q) = χ q
      rw [extendById_apply hχ.1.injective, hg0]
    · exact extend_apply' _ _ _ hx
  · rintro _ ⟨q, -, rfl⟩
    have h := (hχ.2.1.mdifferentiableAt (x := q) (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hb q).2 BoundarylessManifold.isInteriorPoint
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h ?_
    have hmem : χ q ∈ thickeningModel.boundary (F × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨hbd, mem_univ _⟩
    exact hmem

/-- The coordinatewise contraction of space onto the open cube of half side `R`. -/
private def intoCube (R : ℝ) (v : V) : V :=
  !₂[R / 3 * Torus.squashTail (v 0), R / 3 * Torus.squashTail (v 1),
    R / 3 * Torus.squashTail (v 2)]

private theorem intoCube_apply (R : ℝ) (v : V) (i : Fin 3) :
    intoCube R v i = R / 3 * Torus.squashTail (v i) := by
  fin_cases i <;> simp [intoCube]

private theorem contDiff_intoCube (R : ℝ) : ContDiff ℝ ∞ (intoCube R) := by
  refine contDiff_piLp' 2 fun i => ?_
  simp only [intoCube_apply]
  exact contDiff_const.mul (Torus.contDiff_squashTail.comp (by fun_prop))

private theorem intoCube_zero (R : ℝ) : intoCube R 0 = 0 := by
  ext i
  simp [intoCube_apply, Torus.squashTail]

private theorem abs_intoCube_lt {R : ℝ} (hR : 0 < R) (v : V) (i : Fin 3) :
    |intoCube R v i| < R := by
  rw [intoCube_apply, abs_mul, abs_of_pos (by positivity : 0 < R / 3)]
  calc R / 3 * |Torus.squashTail (v i)| < R / 3 * 3 :=
        mul_lt_mul_of_pos_left (Torus.squashTail_abs_lt _) (by positivity)
    _ = R := by ring

private theorem injective_intoCube {R : ℝ} (hR : 0 < R) : Injective (intoCube R) :=
  fun v w h => by
    ext i
    refine (strictMono_of_deriv_pos Torus.deriv_squashTail_pos).injective ?_
    have e := congrArg (fun u : V => u i) h
    simp only [intoCube_apply] at e
    exact mul_left_cancel₀ (by positivity) e

private theorem isOrientationPreserving_intoCube {R : ℝ} (hR : 0 < R) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (intoCube R) := by
  intro p
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have hd : ∀ v i, fderiv ℝ (intoCube R) p v i =
      R / 3 * deriv Torus.squashTail (p i) * v i := by
    intro v i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
      ((contDiff_intoCube R).differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun q : V => intoCube R q i)
        ((R / 3 * deriv Torus.squashTail (p i)) • EuclideanSpace.proj (𝕜 := ℝ) i) p := by
      simp only [intoCube_apply]
      exact ((Torus.contDiff_squashTail.differentiable (by simp) (p i)).hasDerivAt.const_mul
        (R / 3)).comp_hasFDerivAt (f := fun q : V => q i) p
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique h2) v
  rw [Closure.differential_eq_fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hd]
  have := Torus.deriv_squashTail_pos (p 0)
  have := Torus.deriv_squashTail_pos (p 1)
  have := Torus.deriv_squashTail_pos (p 2)
  positivity

/-- The standard ball is inside the contracted image of a bounded set. -/
private theorem exists_bound_intoCube {R : ℝ} (hR : 3 < R) :
    ∃ ρ, 0 < ρ ∧ ∀ p ∈ standardBall, ∃ v ∈ closedBall (0 : V) ρ, intoCube R v = p := by
  set T : ℝ := 9 / Real.sqrt (R ^ 2 - 9)
  have hs : 0 < Real.sqrt (R ^ 2 - 9) := Real.sqrt_pos.2 (by nlinarith)
  have hT : 0 < T := by positivity
  have key : R / 3 * Torus.squashTail (3 / Real.sqrt (R ^ 2 - 9)) = 3 := by
    have h1 : 1 + (3 / Real.sqrt (R ^ 2 - 9)) ^ 2 = R ^ 2 / (R ^ 2 - 9) := by
      rw [div_pow, Real.sq_sqrt (by nlinarith)]
      have : R ^ 2 - 9 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [Torus.squashTail, h1, Real.sqrt_div' _ (by nlinarith), Real.sqrt_sq (by linarith)]
    field_simp
  refine ⟨2 * T, by positivity, fun p hp => ?_⟩
  have hsol : ∀ x : ℝ, |x| ≤ 3 → ∃ t, |t| ≤ 3 / Real.sqrt (R ^ 2 - 9) ∧
      R / 3 * Torus.squashTail t = x := by
    intro x hx
    set t₀ := 3 / Real.sqrt (R ^ 2 - 9)
    have hneg : R / 3 * Torus.squashTail (-t₀) = -3 := by
      rw [show Torus.squashTail (-t₀) = -Torus.squashTail t₀ by simp [Torus.squashTail, neg_div]]
      linarith
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show -t₀ ≤ t₀ by
        linarith [show 0 ≤ t₀ by positivity])
      (continuous_const.mul Torus.contDiff_squashTail.continuous).continuousOn
      (show x ∈ Icc (R / 3 * Torus.squashTail (-t₀)) (R / 3 * Torus.squashTail t₀) by
        rw [hneg, key]; exact abs_le.1 hx)
    exact ⟨t, abs_le.2 ht, e⟩
  choose t ht he using fun i => hsol (p i) (hp i)
  refine ⟨!₂[t 0, t 1, t 2], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
      Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    have hb : ∀ i, ‖t i‖ ^ 2 ≤ (T / 3) ^ 2 := fun i => by
      refine pow_le_pow_left₀ (norm_nonneg _) ((ht i).trans (le_of_eq ?_)) 2
      simp [T]; ring
    simp only [Real.norm_eq_abs, sq_abs] at hb
    simp
    nlinarith [hb 0, hb 1, hb 2, sq_nonneg T]
  · ext i
    rw [intoCube_apply]
    fin_cases i <;> simpa using he _

/-- A coordinate ball is the restriction of a positive embedding of space. -/
private theorem exists_isPositiveEmbedding_intoCube
    {o : Manifold.Orientation thickeningModel (F × ℝ)} {φ : V → F × ℝ}
    (hφ : IsOrientedBall o φ) :
    ∃ R, 3 < R ∧ IsPositiveEmbedding o.toOther (φ ∘ intoCube R) := by
  obtain ⟨hs, ho, hinj⟩ := hφ
  have ho' : IsOrientationPreserving (standardOrientation 3) o.toOther φ := by
    rw [← Manifold.Orientation.toOther_euclidean]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 ho
  have hb : ∀ q, Bijective (mfderiv (𝓡 3) thickeningModel φ q) := fun q => (ho' q).bijective
  have hint : ∀ q, thickeningModel.IsInteriorPoint (φ q) := fun q =>
    (hs.mdifferentiableAt (x := q) (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hb q).2 BoundarylessManifold.isInteriorPoint
  have hK : IsCompact standardBall := isCompact_standardBall
  obtain ⟨W, hW, hWinj⟩ := hinj.exists_mem_nhdsSet hK (fun q _ => hs.continuous.continuousAt)
    fun q _ => by
      -- read in the chart at the image, the inverse function theorem gives a window
      set e := extChartAt thickeningModel (φ q)
      have hf : ContDiffAt ℝ ∞ (e ∘ φ) q :=
        contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := φ q)).comp q (hs q))
      have hd : mfderiv (𝓡 3) thickeningModel φ q = fderiv ℝ (e ∘ φ) q := by
        rw [((hs q).mdifferentiableAt (by simp)).mfderiv]
        simp [writtenInExtChartAt, e]
        rfl
      let L : V ≃L[ℝ] Vec3 := (LinearEquiv.ofBijective (fderiv ℝ (e ∘ φ) q).toLinearMap
        (by rw [← hd]; exact hb q)).toContinuousLinearEquiv
      have hst : HasStrictFDerivAt (e ∘ φ) (L : V →L[ℝ] Vec3) q :=
        (hf.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      refine ⟨_, (hst.toOpenPartialHomeomorph (e ∘ φ)).open_source.mem_nhds
        hst.mem_toOpenPartialHomeomorph_source, fun a ha b hb' hab => ?_⟩
      exact (hst.toOpenPartialHomeomorph (e ∘ φ)).injOn ha hb' (by simp [hab])
  obtain ⟨Wo, hWo, hKW, hsub⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hWo hKW
  have hR : (3 : ℝ) < 3 + δ / 3 := by linarith
  have hmem : ∀ v, intoCube (3 + δ / 3) v ∈ W := fun v => by
    refine hsub (hδW ?_)
    set w := intoCube (3 + δ / 3) v
    let z : V := !₂[max (-3) (min 3 (w 0)), max (-3) (min 3 (w 1)), max (-3) (min 3 (w 2))]
    have hz : ∀ i, z i = max (-3) (min 3 (w i)) := fun i => by fin_cases i <;> simp [z]
    have hzK : z ∈ standardBall := fun i => by
      rw [hz, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine mem_cthickening_of_dist_le _ z δ _ hzK ?_
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hδ.le, Fin.sum_univ_three]
    have hc : ∀ i, dist (w i) (z i) ^ 2 ≤ (δ / 3) ^ 2 := fun i => by
      refine pow_le_pow_left₀ dist_nonneg ?_ 2
      obtain ⟨a, b⟩ := abs_lt.1 (abs_intoCube_lt (by linarith : (0 : ℝ) < 3 + δ / 3) v i)
      rw [hz, Real.dist_eq, abs_le]
      rcases min_cases 3 (w i) with ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e] <;>
        rcases max_cases (-3 : ℝ) 3 with ⟨e', h2⟩ | ⟨e', h2⟩ <;>
        rcases max_cases (-3 : ℝ) (w i) with ⟨e'', h3⟩ | ⟨e'', h3⟩ <;>
        constructor <;> linarith
    nlinarith [hc 0, hc 1, hc 2]
  refine ⟨_, hR, isPositiveEmbedding_of_isOrientationPreserving
    (hs.comp (contDiff_intoCube _).contMDiff)
    (fun a b h => injective_intoCube (by linarith) (hWinj (hmem a) (hmem b) h))
    (ho'.comp (isOrientationPreserving_intoCube (by linarith))
      (hs.mdifferentiable (by simp))
      ((contDiff_intoCube _).contMDiff.mdifferentiable (by simp)))⟩

/-- Two positive embeddings with one centre are carried onto each other on a bounded set. -/
private theorem exists_isMove_eqOn {o : ManifoldOrientation thickeningModel (F × ℝ)}
    {Φ χ : V → F × ℝ} (hΦ : IsPositiveEmbedding o Φ) (hχ : IsPositiveEmbedding o χ)
    (h0 : Φ 0 = χ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Ψ, IsMove Ψ ∧ ∀ v ∈ closedBall (0 : V) ρ, Ψ 1 (Φ v) = χ v := by
  have hU : IsOpen (Φ ⁻¹' range χ) := hχ.1.isOpen_range.preimage hΦ.1.continuous
  have h0U : (0 : V) ∈ Φ ⁻¹' range χ := ⟨0, h0.symm⟩
  set f : V → V := invFun χ ∘ Φ
  have hχf : ∀ v ∈ Φ ⁻¹' range χ, χ (f v) = Φ v := fun v hv => invFun_eq hv
  have hfs : ContDiffOn ℝ ∞ f (Φ ⁻¹' range χ) := fun v hv => by
    obtain ⟨q, hq⟩ := (hv : Φ v ∈ range χ)
    have hi : ContMDiffAt thickeningModel (𝓡 3) ∞ (invFun χ) (Φ v) :=
      hq ▸ contMDiffAt_invFun hχ.2.1 hχ.1 (hχ.bijective_mfderiv q)
    exact (contMDiffAt_iff_contDiffAt.1 (hi.comp v (hΦ.2.1 v))).contDiffWithinAt
  have hf0 : f 0 = 0 := hχ.1.injective ((hχf 0 h0U).trans h0)
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f 0 :=
    ((hfs.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).mdifferentiableAt
  have hev : Φ =ᶠ[𝓝 0] χ ∘ f := by
    filter_upwards [hU.mem_nhds h0U] with v hv using (hχf v hv).symm
  have hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    rw [← Closure.differential_eq_fderiv, ← preservesOrientation_self_iff_det_pos]
    exact PreservesOrientationAt.of_comp_left (hχ.isOrientationPreserving _)
      (PreservesOrientationAt.congr (hΦ.isOrientationPreserving 0) hev.symm)
      (hχ.2.1.mdifferentiableAt (by simp)) hfd
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  obtain ⟨d, ⟨⟨G, hG, hGe⟩, hd⟩⟩ :=
    ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU h0U hfs hf0 hdet hρ).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < r / ρ by positivity))).exists
  obtain ⟨S, hS, hSe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := d • ContinuousLinearMap.id ℝ V) (by
      rw [show (d • ContinuousLinearMap.id ℝ V).toLinearMap = d • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hd.1 _) ρ
  obtain ⟨s, Cs, hCs, hs, hsC, hs0, rfl, hsi, hsd⟩ := hS
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩ := hG
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨k, hk, hkg, hgk⟩ := exists_inverse_family hg
    (fun t => ⟨hgi t, surjective_of_eq_id_outside (hgt t) (hgd t) hC (hgC t)⟩) hgd
  have hkd : ∀ t q, Injective (fderiv ℝ (k t) q) := fun t q => by
    have hkt : Differentiable ℝ (k t) :=
      (hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e : fderiv ℝ (g t) (k t q) ∘L fderiv ℝ (k t) q = ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp q ((hgt t).differentiable (by simp) _) (hkt q),
        show g t ∘ k t = id from funext (hgk t), fderiv_id]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  refine ⟨_, (exists_isMove hΦ hs hCs hsC hs0 hsi hsd).trans
    (exists_isMove hχ hk hC (fun t q hq => ?_) (fun q => ?_)
      (fun t => LeftInverse.injective (hgk t)) hkd), fun v hv => ?_⟩
  · conv_lhs => rw [← hgC t q hq]
    exact hkg t q
  · conv_lhs => rw [← hg0 q]
    exact hkg 0 q
  · have hdU : d • v ∈ Φ ⁻¹' range χ := hrU (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hd.1.le]
      calc d * ‖v‖ ≤ d * ρ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) hd.1.le
        _ < r := (lt_div_iff₀ hρ).1 hd.2)
    have es : s 1 v = d • v := hSe v hv
    show extendById χ (k 1) (extendById Φ (s 1) (Φ v)) = χ v
    rw [extendById_apply hΦ.1.injective, es, ← hχf _ hdU, extendById_apply hχ.1.injective,
      ← hGe v hv, hkg]

/-- An oriented coordinate ball is carried onto the cube of a vertical chart through its centre by
an isotopy of the thickened surface with compact support in the interior. -/
theorem exists_isotopy_ball_chart (o : Manifold.Orientation (𝓡∂ 2) F) {φ χ : V → F × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hχ : IsVerticalChart o χ)
    (hcol : χ (cubeMap (1 / 3) 0) = φ 0) :
    ∃ Ψ : ℝ → F × ℝ → F × ℝ,
      ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
        (fun q : ℝ × F × ℝ => Ψ q.1 q.2) ∧
      (∀ u, Bijective (Ψ u) ∧
        ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x)) ∧
      (∀ x, Ψ 0 x = x) ∧ (∃ C, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) ∧
        ∀ u, ∀ x ∉ C, Ψ u x = x) ∧
      ∀ p ∈ standardBall, Ψ 1 (φ p) = χ (cubeMap (1 / 3) p) := by
  obtain ⟨R, hR, hΦ⟩ := exists_isPositiveEmbedding_intoCube hφ
  obtain ⟨ρ, hρ, hcover⟩ := exists_bound_intoCube hR
  have hk : (1 : ℝ) / 8 ≤ 1 / 3 := by norm_num
  have hcomp : IsPositiveEmbedding (standardOrientation 3) (cubeMap (1 / 3) ∘ intoCube R) :=
    isPositiveEmbedding_of_isOrientationPreserving
      ((contDiff_cubeMap _).comp (contDiff_intoCube R)).contMDiff
      ((bijective_cubeMap hk).1.comp (injective_intoCube (by linarith)))
      ((isPositiveEmbedding_cubeMap hk).isOrientationPreserving.comp
        (isOrientationPreserving_intoCube (by linarith))
        ((contDiff_cubeMap _).contMDiff.mdifferentiable (by simp))
        ((contDiff_intoCube R).contMDiff.mdifferentiable (by simp)))
  have htgt := hcomp.comp hχ.1.2.1 hχ.1.1.injective hχ.1.isOrientationPreserving
  obtain ⟨Ψ, ⟨hs, hb, hz, hC⟩, hΨ⟩ := exists_isMove_eqOn hΦ htgt
    (by simp only [comp_apply, intoCube_zero, hcol]) hρ
  refine ⟨Ψ, hs, hb, hz, hC, fun p hp => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hcover p hp
  exact hΨ v hv

/-- A plane chart around the centre of an oriented coordinate ball. -/
theorem exists_planeChart_ball (o : Manifold.Orientation (𝓡∂ 2) F)
    (U : TopologicalSpace.Opens F) (hU : (𝓡∂ 2).interior F ⊆ U) {φ : V → F × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → U,
      Canon.Skein.IsPositivePlaneChart (o.toOther.restrict U) ψ ∧ (ψ 0 : F) = (φ 0).1 := by
  obtain ⟨R, hR, hΦ⟩ := exists_isPositiveEmbedding_intoCube hφ
  have hint : (𝓡∂ 2).IsInteriorPoint (φ 0).1 := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    have h := (hΦ.2.1.mdifferentiableAt (x := 0) (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hΦ.bijective_mfderiv 0).2 BoundarylessManifold.isInteriorPoint
    rw [comp_apply, intoCube_zero] at h
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h ?_
    have hmem : φ 0 ∈ thickeningModel.boundary (F × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨hbd, mem_univ _⟩
    exact hmem
  obtain ⟨ψ, hψ, hψ0⟩ := StatedClosed.exists_isPositivePlaneChart (o := o.toOther.restrict U)
    (x := ⟨(φ 0).1, hU hint⟩) ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 hint)
  exact ⟨ψ, hψ, by rw [hψ0]⟩

/-- The middle of the cube of the crossing. -/
theorem cubeMap_third_zero :
    cubeMap (1 / 3) (0 : V) 2 = 1 / 32 ∧ Canon.Skein.planePoint (cubeMap (1 / 3) (0 : V)) = 0 := by
  have hb0 : bend 0 = 1 / 16 := by simp [bend, Real.smoothTransition.one_of_one_le]
  refine ⟨?_, by ext i; fin_cases i <;> simp [Canon.Skein.planePoint]⟩
  simp [cubeHeight_of_le, cubeShift, hill_zero, hb0]
  norm_num

/-- An oriented coordinate ball is carried onto the ball of a column by an isotopy of the
thickened surface with compact support in the interior. -/
theorem exists_isotopy_ball_column (o : Manifold.Orientation (𝓡∂ 2) F)
    (U : TopologicalSpace.Opens F) (hU : (𝓡∂ 2).interior F ⊆ U) {φ : V → F × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → U) (c r : ℝ) (Ψ : ℝ → F × ℝ → F × ℝ),
      Canon.Skein.IsPositivePlaneChart (o.toOther.restrict U) ψ ∧ 0 < r ∧ 0 ≤ c - r ∧
      c + r ≤ 1 ∧ IsVerticalChart o (columnChart ψ c r) ∧
      ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
        (fun q : ℝ × F × ℝ => Ψ q.1 q.2) ∧
      (∀ u, Bijective (Ψ u) ∧
        ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x)) ∧
      (∀ x, Ψ 0 x = x) ∧ (∃ C, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) ∧
        ∀ u, ∀ x ∉ C, Ψ u x = x) ∧
      ∀ p ∈ standardBall, Ψ 1 (φ p) = columnChart ψ c r (cubeMap (1 / 3) p) := by
  obtain ⟨ψ, hψ, hψ0⟩ := exists_planeChart_ball o U hU hφ
  set h := Real.sigmoid (φ 0).2
  have hh : 0 < h ∧ h < 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  set r := min h (1 - h) / 2 with hr_def
  have hr : 0 < r := by have := lt_min hh.1 (sub_pos.2 hh.2); positivity
  have hr1 : 2 * r ≤ h := by linarith [min_le_left h (1 - h)]
  have hr2 : 2 * r ≤ 1 - h := by linarith [min_le_right h (1 - h)]
  set c := h - r / 32 with hc_def
  have h0 : 0 ≤ c - r := by linarith
  have h1 : c + r ≤ 1 := by linarith
  obtain ⟨e2, e01⟩ := cubeMap_third_zero
  obtain ⟨Ψ, hs, hb, hz, hC, hΨ⟩ :=
    exists_isotopy_ball_chart o hφ (isVerticalChart_columnChart o hψ hr h0 h1) (by
      refine Prod.ext ?_ ?_
      · show ((ψ (Canon.Skein.planePoint (cubeMap (1 / 3) 0)) : U) : F) = _
        rw [e01, hψ0]
      · show Real.log _ = _
        rw [e2, StatedClosed.squeeze_eq_self (by norm_num [abs_of_pos]),
          show c + r * (1 / 32) = h by rw [hc_def]; ring]
        refine Real.sigmoid_injective ?_
        rw [sigmoid_log_div ⟨hh.1, hh.2⟩])
  exact ⟨ψ, c, r, Ψ, hψ, hr, h0, h1, isVerticalChart_columnChart o hψ hr h0 h1, hs, hb, hz, hC, hΨ⟩

/-- An oriented coordinate ball is carried onto the closed box of a column by an isotopy of the
thickened surface with compact support in the interior. -/
theorem exists_isotopy_ball_box (o : Manifold.Orientation (𝓡∂ 2) F)
    (U : TopologicalSpace.Opens F) (hU : (𝓡∂ 2).interior F ⊆ U) {φ : V → F × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → U) (c r : ℝ) (Ψ : ℝ → F × ℝ → F × ℝ),
      Canon.Skein.IsPositivePlaneChart (o.toOther.restrict U) ψ ∧ 0 < r ∧ 0 ≤ c - 4 * r ∧
      c + 4 * r ≤ 1 ∧ IsVerticalChart o (boxChart ψ c r) ∧
      ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
        (fun q : ℝ × F × ℝ => Ψ q.1 q.2) ∧
      (∀ u, Bijective (Ψ u) ∧
        ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x)) ∧
      (∀ x, Ψ 0 x = x) ∧ (∃ C, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) ∧
        ∀ u, ∀ x ∉ C, Ψ u x = x) ∧
      ∀ p ∈ standardBall, Ψ 1 (φ p) = boxChart ψ c r (cubeMap (1 / 3) p) := by
  obtain ⟨ψ, hψ, hψ0⟩ := exists_planeChart_ball o U hU hφ
  set h := Real.sigmoid (φ 0).2
  have hh : 0 < h ∧ h < 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  set r := min h (1 - h) / 8 with hr_def
  have hr : 0 < r := by have := lt_min hh.1 (sub_pos.2 hh.2); positivity
  have hr1 : 8 * r ≤ h := by linarith [min_le_left h (1 - h)]
  have hr2 : 8 * r ≤ 1 - h := by linarith [min_le_right h (1 - h)]
  set c := h - r / 32 with hc_def
  have h0 : 0 ≤ c - 4 * r := by linarith
  have h1 : c + 4 * r ≤ 1 := by linarith
  obtain ⟨e2, e01⟩ := cubeMap_third_zero
  obtain ⟨Ψ, hs, hb, hz, hC, hΨ⟩ :=
    exists_isotopy_ball_chart o hφ (isVerticalChart_boxChart o hψ hr h0 h1) (by
      rw [boxChart_eq ψ c r (by rw [e2]; norm_num)]
      refine Prod.ext ?_ ?_
      · show ((ψ (Canon.Skein.planePoint (cubeMap (1 / 3) 0)) : U) : F) = _
        rw [e01, hψ0]
      · show Real.log _ = _
        rw [e2, show c + r * (1 / 32) = h by rw [hc_def]; ring]
        refine Real.sigmoid_injective ?_
        rw [sigmoid_log_div ⟨hh.1, hh.2⟩])
  exact ⟨ψ, c, r, Ψ, hψ, hr, h0, h1, isVerticalChart_boxChart o hψ hr h0 h1, hs, hb, hz, hC, hΨ⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- An isotopy of the thickened surface with compact support in the interior carries a
parametrised link to parametrised links. -/
theorem isMarkedLinkParam_image {B : Set F} {Ψ : ℝ → F × ℝ → F × ℝ}
    (hs : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ fun q : ℝ × F × ℝ => Ψ q.1 q.2)
    (hb : ∀ u, Bijective (Ψ u) ∧
      ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x))
    (h0 : ∀ x, Ψ 0 x = x) {C : Set (F × ℝ)}
    (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (hP : IsMarkedLinkParam (𝓡∂ 2) B c a) (u : ℝ) :
    IsMarkedLinkParam (𝓡∂ 2) B (fun i q => Ψ u (c i q)) fun j q => Ψ u (a j q) := by
  have hsu : ∀ u, ContMDiff thickeningModel thickeningModel ∞ (Ψ u) := fun u =>
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hbd : ∀ u x, x ∈ thickeningModel.boundary (F × ℝ) → Ψ u x = x := fun u x hx =>
    hfix u x fun hxC => by
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hx
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi x hxC) hx.1
  have hmem : ∀ u x, Ψ u x ∈ thickeningModel.boundary (F × ℝ) →
      x ∈ thickeningModel.boundary (F × ℝ) := fun u x hx => by
    rwa [← (hb u).1.1 (hbd u _ hx)]
  have hband : ∀ u {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ},
      IsBandSystem thickeningModel c a →
      IsBandSystem thickeningModel (fun i q => Ψ u (c i q)) fun j q => Ψ u (a j q) := by
    intro u n m c a h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨h1.comp_of_injOn (hsu u) (hb u).1.1.injOn (fun x _ => ((hb u).2 x).1) fun x hx => ?_,
      fun j => (hsu u).comp_contMDiffOn (h2 j), fun j p hp => ?_,
      fun j j' p hp p' hp' e => h4 j j' p hp p' hp' ((hb u).1.1 e),
      fun j p hp => ⟨fun e => (h5 j p hp).1 (hmem u _ e), fun e => ?_⟩, ?_⟩
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact fun e => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h1.2.2.2.2 i s t ht) (hmem u _ e)
    · show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (Ψ u ∘ a j) bandRect p)
      rw [mfderiv_comp_mfderivWithin p ((hsu u).mdifferentiableAt (by simp))
          ((h2 j).mdifferentiableOn (by simp) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
      exact ((hb u).2 _).1.comp (h3 j p hp)
    · show Ψ u (a j p) ∈ _
      rw [hbd u _ ((h5 j p hp).2 e)]
      exact (h5 j p hp).2 e
    · have h8 := TangleStack.bandSet_comp (Ψ u) c
      have h9 := TangleStack.arcBandSet_comp (Ψ u) a
      simp only [comp_def] at h8 h9
      rw [h8, h9]
      exact (disjoint_image_iff (hb u).1.1).2 h6
  have hend : ∀ u j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → Ψ u (a j p) = a j p :=
    fun u j p hp e => hbd u _ ((hP.1.2.2.2.2.1 j p hp).2 e)
  refine ⟨hband u hP.1, fun j p hp q hq e e' => ?_, fun j t ht => ?_, fun j => ?_⟩
  · show (Ψ u (a j p)).2 = (Ψ u (a j q)).2
    rw [hend u j p hp e', hend u j q hq (e ▸ e')]
    exact hP.2.1 j p hp q hq e e'
  · obtain ⟨p, ⟨hp, hpt, hpB⟩, huniq⟩ := hP.2.2.1 j t ht
    have he : p.1 = 0 ∨ p.1 = 1 := by rcases ht with h | h <;> simp_all
    refine ⟨p, ⟨hp, hpt, show (Ψ u (a j p)).1 ∈ B by rw [hend u j p hp he]; exact hpB⟩,
      fun q ⟨hq, hqt, hqB⟩ => ?_⟩
    replace hqB : (Ψ u (a j q)).1 ∈ B := hqB
    rw [hend u j q hq (by rw [hqt, ← hpt]; exact he)] at hqB
    exact huniq q ⟨hq, hqt, hqB⟩
  · refine isUntwistedBand_of_deformation (G := fun v p => Ψ (u * (1 - v)) (a j p)) ?_
      (fun v _ => ?_)
      (fun v _ p hp e => show Ψ _ (a j p) = Ψ u (a j p) by rw [hend _ j p hp e, hend u j p hp e])
      (fun p _ => by simp) ?_
    · exact hs.comp_contMDiffOn
        (((contDiff_const.mul (contDiff_const.sub contDiff_fst)).contMDiff.contMDiffOn).prodMk
          ((hP.1.2.1 j).comp (f := fun p : ℝ × ℝ × ℝ => p.2)
            contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
    · have hs1 := hP.1
      have h1 : IsBandSystem thickeningModel (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ![a j] :=
        isBandSystem_single_iff.2
          ⟨hs1.2.1 j, hs1.2.2.1 j, fun p hp q hq e => (hs1.2.2.2.1 j j p hp q hq e).2,
            hs1.2.2.2.2.1 j⟩
      exact isBandSystem_single_iff.1 (hband (u * (1 - v)) h1)
    · have e : (fun p => Ψ (u * (1 - 1)) (a j p)) = a j := by simp [h0]
      rw [e]
      exact hP.2.2.2 j

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- An isotopy of the thickened surface with compact support in the interior carries a link of
`(F, B)` to an isotopic link. -/
theorem exists_markedLink_image {B : Set F} {Ψ : ℝ → F × ℝ → F × ℝ}
    (hs : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ fun q : ℝ × F × ℝ => Ψ q.1 q.2)
    (hb : ∀ u, Bijective (Ψ u) ∧
      ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x))
    (h0 : ∀ x, Ψ 0 x = x) {C : Set (F × ℝ)}
    (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x)
    (L : MarkedLink (𝓡∂ 2) B) :
    ∃ L' : MarkedLink (𝓡∂ 2) B, L'.1 = Ψ 1 '' L.1 ∧
      MarkedLinkClass.mk L' = MarkedLinkClass.mk L := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  have hparam := isMarkedLinkParam_image hs hb h0 hCi hfix hP
  have hset : ∀ u, bandSystemSet (fun i q => Ψ u (c i q)) (fun j q => Ψ u (a j q)) =
      Ψ u '' L.1 := fun u => by
    rw [hL]; exact TangleStack.bandSystemSet_comp (Ψ u) c a
  let L' : MarkedLink (𝓡∂ 2) B := ⟨_, n, m, _, _, hparam 1, (hset 1).symm⟩
  refine ⟨L', rfl, (Quot.sound ?_).symm⟩
  refine ⟨n, m, fun u i q => Ψ u (c i q), fun u j q => Ψ u (a j q), ⟨fun i => ?_, fun j => ?_⟩,
    fun u _ => hparam u, ?_, (hset 1).symm⟩
  · exact hs.comp ((contDiff_fst.contMDiff).prodMk ((hP.1.1.1 i).comp contDiff_snd.contMDiff))
  · exact hs.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hP.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · rw [hset 0, show Ψ 0 = id from funext h0, image_id]

end Skein.MarkedBridge
