import Canon.Lemmas.CobordismLow.Companions.ExplicitStructure
import Canon.Lemmas.CobordismLow.ElbowEnds
import Canon.Lemmas.CobordismLow.Reflect
import Canon.Lemmas.CobordismLow.Zigzag.CuspCurves
import Canon.Lemmas.CobordismLow.Zigzag.Traced

/-!
# The cusp composites of the elbow are isomorphic to identities

The elbow and its reflection, joined through the rebracketing and the removal of the empty
summands, give bent strands at the positive and at the negative point. Relabelled, these are the
two curves that can be straightened.

## Main results

* `CobordismLow.exists_cusp_isos`: an elbow and a reflected elbow with both cusp isomorphisms.
-/

open Set Topology Filter CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedPoints FramedSurface Models
open FramedBordism (Relabelling)
open FramedTwoCell (arcsHom squareCell unitCell)

/-- A composite with arcs around its two factors is moved to a bordism of the same ends along
relabellings of the first factor and of the rest. -/
theorem FramedTwoCell.nonempty_iso_path {A X U U' V : FramedPoints} (φ : A.Bijection X)
    (ψ : U.Bijection U') (χ : V.Bijection X) {f₁ : A ⟶ U} {g₁ : X ⟶ U'} {f₂ : U' ⟶ V}
    {g : X ⟶ X} (r₁ : Relabelling φ ψ f₁ g₁)
    (r₂ : Relabelling (Bijection.refl X) χ (g₁ ≫ f₂) g) :
    Nonempty (arcsHom φ.symm ≫ f₁ ≫ arcsHom ψ ≫ f₂ ≫ arcsHom χ ≅ g) :=
  ⟨whiskerLeftIso _ ((α_ f₁ (arcsHom ψ) (f₂ ≫ arcsHom χ)).symm ≪≫
      whiskerRightIso (squareCell r₁) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (arcsCancel φ.symm φ (Bijection.symm_trans φ)) _ ≪≫
    λ_ _ ≪≫ (α_ g₁ f₂ (arcsHom χ)).symm ≪≫ squareCell r₂ ≪≫
    whiskerRightIso (unitCell X).symm g ≪≫ λ_ g⟩

/-- The elbow as a 1-morphism out of points equal to its source. -/
theorem exists_elbow_hom {A : FramedPoints} (h : A = elbowSource) :
    ∃ e : A ⟶ FramedPoints.empty, FramedBordism.toSurface e = elbowSurface ∧
      FramedBordism.length e = 3 := by
  subst h
  exact ⟨elbow, rfl, rfl⟩

/-- The reflected elbow as a 1-morphism between points equal to its ends. -/
theorem exists_reflected_hom {A B : FramedPoints} (hA : A = reflectPoints FramedPoints.empty)
    (hB : B = reflectPoints elbowSource) :
    ∃ c : A ⟶ B, FramedBordism.toSurface c =
      elbowSurface.map (timeFlip 3) (subset_source _ _) ∧ FramedBordism.length c = 3 := by
  subst hA hB
  exact ⟨reflect elbow, rfl, rfl⟩

namespace Zigzag

/-- The height and the velocity are independent. -/
theorem linearIndependent_frame {σ : ℝ} (hσ : σ ≠ 0) :
    LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, σ)] :=
  LinearIndependent.pair_iff.2 fun s t h ↦ by simpa [Prod.ext_iff, hσ] using h

/-- The arc of the elbow is at times at least zero for the parameters in `[-2, 2]`. -/
theorem elbowTime_nonneg_iff (r : ℝ) : 0 ≤ elbowTime r ↔ -2 ≤ r ∧ r ≤ 2 := by
  rcases le_total r (-(1 / 2)) with h | h
  · rw [elbowTime_of_le h]
    constructor <;> intros <;> (try constructor) <;> linarith
  rcases le_total (1 / 2) r with h' | h'
  · rw [elbowTime_of_ge h']
    constructor <;> intros <;> (try constructor) <;> linarith
  · exact iff_of_true (by linarith [le_elbowTime h h']) ⟨by linarith, by linarith⟩

/-- The arc of the elbow is at positive times for the parameters in `(-2, 2)`. -/
theorem elbowTime_pos_iff (r : ℝ) : 0 < elbowTime r ↔ -2 < r ∧ r < 2 := by
  rcases le_total r (-(1 / 2)) with h | h
  · rw [elbowTime_of_le h]
    constructor <;> intros <;> (try constructor) <;> linarith
  rcases le_total (1 / 2) r with h' | h'
  · rw [elbowTime_of_ge h']
    constructor <;> intros <;> (try constructor) <;> linarith
  · exact iff_of_true (by linarith [le_elbowTime h h']) ⟨by linarith, by linarith⟩

/-- The elbow, with its parameter reversed or not and moved. -/
theorem isTraced_elbow {ε : ℝ} (d : ℝ) (hε : ε * ε = 1) :
    IsTraced elbowSurface (fun r ↦ arc.param (ε * r + d)) ε univ univ :=
  (IsTraced.curveSurface arc 1 (linearIndependent_frame one_ne_zero)).reparam
    (fun h ↦ by simp [h] at hε) hε

/-- The reflected elbow, with its parameter reversed or not and moved. -/
theorem isTraced_reflected {ε : ℝ} (d : ℝ) (hε : ε * ε = 1) :
    IsTraced (elbowSurface.map (timeFlip 3) (subset_source _ _))
      (fun r ↦ (3 - (arc.param (ε * r + d)).1, (arc.param (ε * r + d)).2)) ε univ univ :=
  (isTraced_elbow d hε).map (timeFlip 3) (f := fun p ↦ (3 - p.1, p.2)) (by fun_prop)
    (fun _ ↦ rfl) fun _ ↦ Iff.rfl

/-- A surface moved by a fibre map is traced by the moved curve. -/
theorem isTraced_mapSurface (G : FibreMap) {S : FramedSurface} {γ : ℝ → ℝ × Ambient} {σ : ℝ}
    {T I : Set ℝ} (h : IsTraced S γ σ T I) :
    IsTraced (G.mapSurface S) (fun r ↦ ((γ r).1, G.toFun (γ r))) σ T I :=
  h.map G.retractable (f := fun p ↦ (p.1, G.toFun p))
    (differentiable_fst.prodMk (G.contDiff_toFun.differentiable (by simp))) (fun _ ↦ rfl)
    fun _ ↦ Iff.rfl

/-- The constant rebracketing as a fibre map. -/
def bracketMap : FibreMap where
  toFun p := bracketAxes p.2
  invFun p := bracketAxesInv p.2
  contDiff_toFun := bracketAxes.contDiff.comp contDiff_snd
  contDiff_invFun := bracketAxesInv.contDiff.comp contDiff_snd
  left_inv _ x := bracketAxesInv_bracketAxes x
  right_inv _ x := bracketAxes_bracketAxesInv x

/-- The motion that moves nothing. -/
def idMap : FibreMap where
  toFun p := p.2
  invFun p := p.2
  contDiff_toFun := contDiff_snd
  contDiff_invFun := contDiff_snd
  left_inv _ _ := rfl
  right_inv _ _ := rfl

/-- Two traced pieces of one curve, at times up to three and after three, trace the composite of
a bordism of length three with another. -/
theorem isTraced_comp {A B C : FramedPoints} (g₁ : A ⟶ B) (f₂ : B ⟶ C)
    {γ : ℝ → ℝ × Ambient} {σ : ℝ} {I J : Set ℝ} (hl : FramedBordism.length g₁ = 3)
    (h₁ : IsTraced (FramedBordism.toSurface g₁) γ σ (Iic 3) I)
    (h₂ : IsTraced (FramedBordism.toSurface f₂) (fun r ↦ γ r + (-3, (0 : Ambient))) σ (Ioi 0) J)
    (hIJ : I ∪ J = univ) :
    IsTraced (FramedBordism.toSurface (g₁ ≫ f₂)) γ σ univ univ := by
  have h₁' : IsTraced (FramedBordism.toSurface (g₁ ≫ f₂)) γ σ (Iic 3) I :=
    h₁.agree (FramedBordism.agreeOn_comp_of_le g₁ f₂) fun q hq ↦
      show q.2.1 ≤ FramedBordism.length g₁ from hl ▸ hq
  have h₂' : IsTraced (FramedBordism.toSurface (g₁ ≫ f₂)) γ σ (Ioi 3) J := by
    refine (((h₂.translate 3).congr fun r _ ↦ Eventually.of_forall fun x ↦ ?_).mono ?_ subset_rfl
      fun r hr ↦ ?_).agree (FramedBordism.agreeOn_comp_of_gt g₁ f₂ |>.trans ?_) fun q hq ↦
        show FramedBordism.length g₁ < q.2.1 from hl ▸ hq
    · simp [add_assoc]
    · exact fun t (ht : 3 < t) ↦ ⟨t - 3, show 0 < t - 3 by linarith, by ring⟩
    · refine iff_of_true ?_ hr
      have := h₂.time_mem r hr
      simp at this
      show 3 < (γ r).1
      linarith
    · rw [hl]
      exact fun q _ ↦ ⟨Iff.rfl, rfl⟩
  have := h₁'.union h₂'
  rwa [Iic_union_Ioi, hIJ] at this

/-- The positive point beside the reflected elbow traces the first half of the left zigzag, before
the rebracketing. -/
theorem isTraced_leftFirst (c : FramedPoints.empty ⟶ negative.disjUnion positive)
    (hc : FramedBordism.toSurface c = elbowSurface.map (timeFlip 3) (subset_source _ _)) :
    IsTraced (FramedBordism.toSurface (show positive.disjUnion FramedPoints.empty ⟶
        positive.disjUnion (negative.disjUnion positive) from
      FramedBordism.disjUnion (FramedBordism.id positive) c))
      (fun r ↦ ((zigzagParam r).1, bracketAxesInv (zigzagParam r).2)) 1 (Iic 3)
      (Iic 3 ∪ Icc 7 11) := by
  have hX : positive.carrier = {0} := rfl
  have hfr : positive.frame 0 = ![(1, 0), (0, 1)] := by simp [positive, FramedPoints.singleton]
  show IsTraced (positive.sheet.disjUnion (FramedBordism.toSurface c)) _ _ _ _
  rw [hc]
  refine (isTraced_sheet hX hfr (Iic 3)).disjUnion
    ((isTraced_reflected (ε := 1) (-9) (one_mul 1)).mono (subset_univ _) (subset_univ _)
      fun r _ ↦ ?_) (fun r hr ↦ ?_) fun r hr ↦ ?_
  · show 3 - elbowTime (1 * r + -9) ≤ 3 ↔ r ∈ Icc (7 : ℝ) 11
    rw [sub_le_self_iff, elbowTime_nonneg_iff, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · filter_upwards [Iio_mem_nhds (show r < 7 / 2 by linarith [mem_Iic.1 hr])] with x hx
    simp [zigzagParam_of_le hx.le, pointTag_zero_zero]
  · filter_upwards [Ioi_mem_nhds (show 13 / 2 < r by linarith [hr.1])] with x hx
    simp [zigzagParam_of_gt hx, sub_eq_add_neg]

/-- The elbow beside the positive point traces the second half of the left zigzag. -/
theorem isTraced_leftSecond (e : positive.disjUnion negative ⟶ FramedPoints.empty)
    (he : FramedBordism.toSurface e = elbowSurface) :
    IsTraced (FramedBordism.toSurface (show (positive.disjUnion negative).disjUnion positive ⟶
        FramedPoints.empty.disjUnion positive from
      FramedBordism.disjUnion e (FramedBordism.id positive)))
      (fun r ↦ zigzagParam r + (-3, (0 : Ambient))) 1 (Ioi 0) (Ioo 3 7 ∪ Ioi 11) := by
  have hX : positive.carrier = {0} := rfl
  have hfr : positive.frame 0 = ![(1, 0), (0, 1)] := by simp [positive, FramedPoints.singleton]
  show IsTraced ((FramedBordism.toSurface e).disjUnion positive.sheet) _ _ _ _
  rw [he]
  refine ((isTraced_elbow (ε := 1) (-5) (one_mul 1)).mono (subset_univ _) (subset_univ _)
      fun r _ ↦ ?_).disjUnion
    (((isTraced_sheet hX hfr (Ioi 0)).reparam (ε := 1) (d := -11) one_ne_zero (one_mul 1)).mono
      subset_rfl (fun r (hr : 11 < r) ↦ show 0 < 1 * r + -11 by linarith) fun r _ ↦ ?_)
    (fun r hr ↦ ?_) fun r hr ↦ ?_
  · show 0 < elbowTime (1 * r + -5) ↔ r ∈ Ioo (3 : ℝ) 7
    rw [elbowTime_pos_iff, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · show 0 < 1 * r + -11 ↔ 11 < r
    constructor <;> intro h <;> linarith
  · filter_upwards [Iio_mem_nhds (show r < 15 / 2 by linarith [hr.2])] with x hx
    simp [zigzagParam_of_lt hx, sub_eq_add_neg]
  · filter_upwards [Ioi_mem_nhds (show 21 / 2 < r by linarith [mem_Ioi.1 hr])] with x hx
    simp [zigzagParam_of_ge hx.le, pointTag_one_zero]
    ring

/-- The reflected elbow beside the negative point traces the first half of the right bend, before
the shift. -/
theorem isTraced_rightFirst (c : FramedPoints.empty ⟶ negative.disjUnion positive)
    (hc : FramedBordism.toSurface c = elbowSurface.map (timeFlip 3) (subset_source _ _)) :
    IsTraced (FramedBordism.toSurface (show FramedPoints.empty.disjUnion negative ⟶
        (negative.disjUnion positive).disjUnion negative from
      FramedBordism.disjUnion c (FramedBordism.id negative)))
      (fun r ↦ (6 - (zigzagParam (14 - r)).1, (zigzagParam (14 - r)).2)) (-1) (Iic 3)
      (Icc 7 11 ∪ Iic 3) := by
  have hX : negative.carrier = {0} := rfl
  have hfr : negative.frame 0 = ![(1, 0), (0, -1)] := by simp [negative, FramedPoints.singleton]
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  show IsTraced ((FramedBordism.toSurface c).disjUnion negative.sheet) _ _ _ _
  rw [hc]
  refine ((isTraced_reflected (ε := -1) 9 hε).mono (subset_univ _) (subset_univ _)
      fun r _ ↦ ?_).disjUnion (isTraced_sheet hX hfr (Iic 3)) (fun r hr ↦ ?_) fun r hr ↦ ?_
  · show 3 - elbowTime (-1 * r + 9) ≤ 3 ↔ r ∈ Icc (7 : ℝ) 11
    rw [sub_le_self_iff, elbowTime_nonneg_iff, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · filter_upwards [Ioi_mem_nhds (show 13 / 2 < r by linarith [hr.1])] with x hx
    rw [zigzagParam_of_lt (by linarith [mem_Ioi.1 hx]), show 14 - x - 5 = -1 * x + 9 by ring]
    exact Prod.ext (by ring) rfl
  · filter_upwards [Iio_mem_nhds (show r < 7 / 2 by linarith [mem_Iic.1 hr])] with x hx
    rw [zigzagParam_of_ge (by linarith [mem_Iio.1 hx]), pointTag_one_zero]
    exact Prod.ext (by ring) rfl

/-- The negative point beside the elbow traces the second half of the right bend. -/
theorem isTraced_rightSecond (e : positive.disjUnion negative ⟶ FramedPoints.empty)
    (he : FramedBordism.toSurface e = elbowSurface) :
    IsTraced (FramedBordism.toSurface (show negative.disjUnion (positive.disjUnion negative) ⟶
        negative.disjUnion FramedPoints.empty from
      FramedBordism.disjUnion (FramedBordism.id negative) e))
      (fun r ↦ rightBend.param r + (-3, (0 : Ambient))) (-1) (Ioi 0) (Ioi 11 ∪ Ioo 3 7) := by
  have hX : negative.carrier = {0} := rfl
  have hfr : negative.frame 0 = ![(1, 0), (0, -1)] := by simp [negative, FramedPoints.singleton]
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  show IsTraced (negative.sheet.disjUnion (FramedBordism.toSurface e)) _ _ _ _
  rw [he]
  refine (((isTraced_sheet hX hfr (Ioi 0)).reparam (ε := 1) (d := -11) one_ne_zero
        (mul_one (-1))).mono subset_rfl (fun r (hr : 11 < r) ↦ show 0 < 1 * r + -11 by linarith)
        fun r _ ↦ ?_).disjUnion
    ((isTraced_elbow (ε := -1) 5 hε).mono (subset_univ _) (subset_univ _) fun r _ ↦ ?_)
    (fun r hr ↦ ?_) fun r hr ↦ ?_
  · show 0 < 1 * r + -11 ↔ 11 < r
    constructor <;> intro h <;> linarith
  · show 0 < elbowTime (-1 * r + 5) ↔ r ∈ Ioo (3 : ℝ) 7
    rw [elbowTime_pos_iff, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · filter_upwards [Ioi_mem_nhds (show 21 / 2 < r by linarith [mem_Ioi.1 hr])] with x hx
    have hx' := mem_Ioi.1 hx
    simp [rightBend, zigzagParam_of_le (show 14 - x ≤ 7 / 2 by linarith), rightShift,
      endShift_of_le (show 14 - x ≤ 57 / 10 by linarith), pointTag_zero_zero]
    ring
  · filter_upwards [Iio_mem_nhds (show r < 15 / 2 by linarith [hr.2]),
      Ioi_mem_nhds (show 5 / 2 < r by linarith [hr.1])] with x hx hx₀
    have h' : 13 / 2 < 14 - x := by linarith [mem_Iio.1 hx]
    have ht : (zigzagParam (14 - x)).1 ≤ 57 / 10 := by
      linarith [(zigzagParam_fst_mem (14 - x)).2, max_le (show (11 : ℝ) / 2 ≤ 57 / 10 by norm_num)
        (show 14 - x - 8 ≤ 57 / 10 by linarith [mem_Ioi.1 hx₀])]
    show (6 - (zigzagParam (14 - x)).1, rightShift.toFun _) + ((-3 : ℝ), (0 : Ambient)) = _
    simp only [rightShift, sub_sub_cancel, endShift_of_le ht, zero_smul, sub_zero]
    rw [zigzagParam_of_gt h', bracketAxesInv_bracketAxes,
      show 14 - x - 9 = -1 * x + 5 by ring]
    exact Prod.ext (by simp; ring) (add_zero _)

/-- The left cusp composite of the elbow and the reflected elbow is isomorphic to the identity. -/
theorem nonempty_leftCusp (e : positive.disjUnion negative ⟶ FramedPoints.empty)
    (he : FramedBordism.toSurface e = elbowSurface) (hel : FramedBordism.length e = 3)
    (c : FramedPoints.empty ⟶ negative.disjUnion positive)
    (hc : FramedBordism.toSurface c = elbowSurface.map (timeFlip 3) (subset_source _ _))
    (hcl : FramedBordism.length c = 3) :
    Nonempty (arcsHom (Bijection.rightUnit positive).symm ≫
      (show positive.disjUnion FramedPoints.empty ⟶
          positive.disjUnion (negative.disjUnion positive) from
        FramedBordism.disjUnion (FramedBordism.id positive) c) ≫
      arcsHom (Bijection.assoc positive negative positive).symm ≫
      (show (positive.disjUnion negative).disjUnion positive ⟶
          FramedPoints.empty.disjUnion positive from
        FramedBordism.disjUnion e (FramedBordism.id positive)) ≫
      arcsHom (Bijection.leftUnit positive) ≅ 𝟙 positive) := by
  set f₁ : positive.disjUnion FramedPoints.empty ⟶
      positive.disjUnion (negative.disjUnion positive) :=
    FramedBordism.disjUnion (FramedBordism.id positive) c
  set f₂ : (positive.disjUnion negative).disjUnion positive ⟶
      FramedPoints.empty.disjUnion positive :=
    FramedBordism.disjUnion e (FramedBordism.id positive)
  have hf₁ : FramedBordism.length f₁ = 3 := by
    show max (FramedBordism.id positive).length (FramedBordism.length c) = 3
    simp [hcl]
  have hf₂ : FramedBordism.length f₂ = 3 := by
    show max (FramedBordism.length e) (FramedBordism.id positive).length = 3
    simp [hel]
  have hpos : ∀ {u : Ambient}, u ∈ positive.carrier → u = 0 := fun h ↦ Finset.mem_singleton.1 h
  have hneg : ∀ {u : Ambient}, u ∈ negative.carrier → u = 0 := fun h ↦ Finset.mem_singleton.1 h
  obtain ⟨g₁, ⟨r₁⟩, hg₁l, hg₁⟩ := bracketMap.exists_relabelling f₁
    (Bijection.rightUnit positive) (Bijection.assoc positive negative positive).symm one_pos
    (fun t _ u hu ↦ by
      rw [Bijection.toFun_rightUnit hu]
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · obtain rfl := hpos hv
        simp [bracketMap, pointTag_zero_zero]
      · exact absurd hv (notMem_empty v))
    (fun t _ u hu ↦ by
      rw [Bijection.toFun_assoc_symm hu]
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · obtain rfl := hpos hv
        simp only [assocInvPoint, splitPoint_left, Function.comp_apply]
        simp [bracketMap, pointTag_zero_zero]
      · rcases mem_carrier_disjUnion.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · obtain rfl := hneg hw
          simp only [assocInvPoint, splitPoint_left, splitPoint_right, Function.comp_apply]
          simp [bracketMap, pointTag_zero_zero, pointTag_one_zero, pointTag_zero_axis,
            bracketAxes_apply]
        · obtain rfl := hpos hw
          simp only [assocInvPoint, splitPoint_right]
          simp [bracketMap, pointTag_one_zero, pointTag_one_axis, bracketAxes_apply]
          module)
  obtain ⟨g, ⟨r₂⟩, -, hg⟩ := leftShift.exists_relabelling (g₁ ≫ f₂) (Bijection.refl positive)
    (Bijection.leftUnit positive) (show (0 : ℝ) < 1 / 10 by norm_num)
    (fun t ht u hu ↦ by
      obtain rfl := hpos hu
      rw [Bijection.toFun_refl]
      simp [leftShift, endShift_of_le (show t ≤ 57 / 10 by linarith)])
    (fun t ht u hu ↦ by
      have hl : FramedBordism.length (g₁ ≫ f₂) = 6 := by
        show FramedBordism.length g₁ + FramedBordism.length f₂ = 6
        rw [hg₁l, hf₁, hf₂]; norm_num
      rw [hl] at ht
      rw [Bijection.toFun_leftUnit hu]
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact absurd hv (notMem_empty v)
      · obtain rfl := hpos hv
        simp [leftShift, endShift_of_ge (show 29 / 5 ≤ t by linarith),
          ← pointTag_one_zero, unshiftCoords_pointTag])
  obtain ⟨i⟩ := FramedTwoCell.nonempty_iso_path (Bijection.rightUnit positive)
    (Bijection.assoc positive negative positive).symm (Bijection.leftUnit positive) r₁ r₂
  have hX : positive.carrier = {0} := rfl
  have hfr : positive.frame 0 = ![(1, 0), (0, 1)] := by simp [positive, FramedPoints.singleton]
  -- the first factor, over the times up to three
  have hB : IsTraced (FramedBordism.toSurface g₁) zigzagParam 1 (Iic 3) (Iic 3 ∪ Icc 7 11) := by
    rw [hg₁]
    exact (isTraced_mapSurface bracketMap (isTraced_leftFirst c hc)).congr fun r _ ↦
      Eventually.of_forall fun x ↦ by simp [bracketMap]
  have hD : IsTraced (FramedBordism.toSurface (g₁ ≫ f₂)) zigzag.param 1 univ univ :=
    isTraced_comp g₁ f₂ (hg₁l.trans hf₁) hB (isTraced_leftSecond e he) <|
      eq_univ_of_forall fun r ↦ by
        simp only [mem_union, mem_Iic, mem_Icc, mem_Ioo, mem_Ioi]
        by_contra h
        simp only [not_or, not_and_or, not_le, not_lt] at h
        rcases h with ⟨⟨h₁, h₂ | h₂⟩, h₃ | h₃, h₄⟩ <;> linarith
  have hE : IsTraced (FramedBordism.toSurface g) leftBend.param 1 univ univ := by
    rw [hg]
    exact isTraced_mapSurface leftShift hD
  obtain ⟨j⟩ := isStraightenable_leftBend.nonempty_iso_id hX hfr
    (linearIndependent_frame one_ne_zero)
    (hE.eq_curveSurface (linearIndependent_frame one_ne_zero))
  exact ⟨i ≪≫ j⟩

/-- The right cusp composite of the elbow and the reflected elbow is isomorphic to the identity. -/
theorem nonempty_rightCusp (e : positive.disjUnion negative ⟶ FramedPoints.empty)
    (he : FramedBordism.toSurface e = elbowSurface) (hel : FramedBordism.length e = 3)
    (c : FramedPoints.empty ⟶ negative.disjUnion positive)
    (hc : FramedBordism.toSurface c = elbowSurface.map (timeFlip 3) (subset_source _ _))
    (hcl : FramedBordism.length c = 3) :
    Nonempty (arcsHom (Bijection.leftUnit negative).symm ≫
      (show FramedPoints.empty.disjUnion negative ⟶
          (negative.disjUnion positive).disjUnion negative from
        FramedBordism.disjUnion c (FramedBordism.id negative)) ≫
      arcsHom (Bijection.assoc negative positive negative) ≫
      (show negative.disjUnion (positive.disjUnion negative) ⟶
          negative.disjUnion FramedPoints.empty from
        FramedBordism.disjUnion (FramedBordism.id negative) e) ≫
      arcsHom (Bijection.rightUnit negative) ≅ 𝟙 negative) := by
  set f₁ : FramedPoints.empty.disjUnion negative ⟶
      (negative.disjUnion positive).disjUnion negative :=
    FramedBordism.disjUnion c (FramedBordism.id negative)
  set f₂ : negative.disjUnion (positive.disjUnion negative) ⟶
      negative.disjUnion FramedPoints.empty :=
    FramedBordism.disjUnion (FramedBordism.id negative) e
  have hf₁ : FramedBordism.length f₁ = 3 := by
    show max (FramedBordism.length c) (FramedBordism.id negative).length = 3
    simp [hcl]
  have hf₂ : FramedBordism.length f₂ = 3 := by
    show max (FramedBordism.id negative).length (FramedBordism.length e) = 3
    simp [hel]
  have hpos : ∀ {u : Ambient}, u ∈ positive.carrier → u = 0 := fun h ↦ Finset.mem_singleton.1 h
  have hneg : ∀ {u : Ambient}, u ∈ negative.carrier → u = 0 := fun h ↦ Finset.mem_singleton.1 h
  obtain ⟨g₁, ⟨r₁⟩, hg₁l, hg₁⟩ := rightShift.exists_relabelling f₁
    (Bijection.leftUnit negative) (Bijection.assoc negative positive negative)
    (show (0 : ℝ) < 1 / 10 by norm_num)
    (fun t ht u hu ↦ by
      rw [Bijection.toFun_leftUnit hu]
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact absurd hv (notMem_empty v)
      · obtain rfl := hneg hv
        rw [unshiftCoords_pointTag]
        simp [rightShift, endShift_of_ge (show 29 / 5 ≤ 6 - t by linarith), pointTag_one_zero,
          bracketAxesInv_apply])
    (fun t ht u hu ↦ by
      rw [hf₁] at ht
      rw [Bijection.toFun_assoc hu]
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · rcases mem_carrier_disjUnion.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · obtain rfl := hneg hw
          simp only [assocPoint, splitPoint_left]
          simp [rightShift, endShift_of_le (show 6 - t ≤ 57 / 10 by linarith),
            pointTag_zero_zero]
        · obtain rfl := hpos hw
          simp only [assocPoint, splitPoint_left, splitPoint_right, Function.comp_apply]
          simp [rightShift, endShift_of_le (show 6 - t ≤ 57 / 10 by linarith),
            pointTag_zero_zero, pointTag_one_zero, pointTag_zero_axis, bracketAxesInv_apply]
      · obtain rfl := hneg hv
        simp only [assocPoint, splitPoint_right, Function.comp_apply]
        simp [rightShift, endShift_of_le (show 6 - t ≤ 57 / 10 by linarith),
          pointTag_one_zero, pointTag_one_axis, bracketAxesInv_apply])
  obtain ⟨g, ⟨r₂⟩, -, hg⟩ := idMap.exists_relabelling (g₁ ≫ f₂) (Bijection.refl negative)
    (Bijection.rightUnit negative) one_pos
    (fun t _ u _ ↦ by simp [idMap, Bijection.toFun_refl])
    (fun t _ u hu ↦ by
      rw [Bijection.toFun_rightUnit hu]
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · obtain rfl := hneg hv
        rw [unshiftCoords_pointTag]
        simp [idMap, pointTag_zero_zero]
      · exact absurd hv (notMem_empty v))
  obtain ⟨i⟩ := FramedTwoCell.nonempty_iso_path (Bijection.leftUnit negative)
    (Bijection.assoc negative positive negative) (Bijection.rightUnit negative) r₁ r₂
  have hX : negative.carrier = {0} := rfl
  have hfr : negative.frame 0 = ![(1, 0), (0, -1)] := by simp [negative, FramedPoints.singleton]
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  -- the first factor, over the times up to three, before the rebracketing
  have hB : IsTraced (FramedBordism.toSurface g₁) rightBend.param (-1) (Iic 3)
      (Icc 7 11 ∪ Iic 3) := by
    rw [hg₁]
    exact isTraced_mapSurface rightShift (isTraced_rightFirst c hc)
  have hD : IsTraced (FramedBordism.toSurface (g₁ ≫ f₂)) rightBend.param (-1) univ univ :=
    isTraced_comp g₁ f₂ (hg₁l.trans hf₁) hB (isTraced_rightSecond e he) <|
      eq_univ_of_forall fun r ↦ by
        simp only [mem_union, mem_Iic, mem_Icc, mem_Ioo, mem_Ioi]
        by_contra h
        simp only [not_or, not_and_or, not_le, not_lt] at h
        rcases h with ⟨⟨h₂ | h₂, h₁⟩, h₄, h₃ | h₃⟩ <;> linarith
  have hE : IsTraced (FramedBordism.toSurface g) rightBend.param (-1) univ univ := by
    rw [hg]
    exact isTraced_mapSurface idMap hD
  obtain ⟨j⟩ := isStraightenable_rightBend.nonempty_iso_id hX hfr
    (linearIndependent_frame (by norm_num))
    (hE.eq_curveSurface (linearIndependent_frame (by norm_num)))
  exact ⟨i ≪≫ j⟩

end Zigzag

/-- An evaluation and a coevaluation of the positive and the negative point with both cusp
composites isomorphic to identities. -/
theorem exists_cusp_isos :
    ∃ (e : positive.disjUnion negative ⟶ FramedPoints.empty)
      (c : FramedPoints.empty ⟶ negative.disjUnion positive),
      Nonempty (arcsHom (Bijection.rightUnit positive).symm ≫
        (show positive.disjUnion FramedPoints.empty ⟶
            positive.disjUnion (negative.disjUnion positive) from
          FramedBordism.disjUnion (FramedBordism.id positive) c) ≫
        arcsHom (Bijection.assoc positive negative positive).symm ≫
        (show (positive.disjUnion negative).disjUnion positive ⟶
            FramedPoints.empty.disjUnion positive from
          FramedBordism.disjUnion e (FramedBordism.id positive)) ≫
        arcsHom (Bijection.leftUnit positive) ≅ 𝟙 positive) ∧
      Nonempty (arcsHom (Bijection.leftUnit negative).symm ≫
        (show FramedPoints.empty.disjUnion negative ⟶
            (negative.disjUnion positive).disjUnion negative from
          FramedBordism.disjUnion c (FramedBordism.id negative)) ≫
        arcsHom (Bijection.assoc negative positive negative) ≫
        (show negative.disjUnion (positive.disjUnion negative) ⟶
            negative.disjUnion FramedPoints.empty from
          FramedBordism.disjUnion (FramedBordism.id negative) e) ≫
        arcsHom (Bijection.rightUnit negative) ≅ 𝟙 negative) := by
  obtain ⟨e, he, hel⟩ := exists_elbow_hom positive_disjUnion_negative_eq
  obtain ⟨c, hc, hcl⟩ := exists_reflected_hom reflectPoints_empty.symm
    negative_disjUnion_positive_eq
  exact ⟨e, c, Zigzag.nonempty_leftCusp e he hel c hc hcl,
    Zigzag.nonempty_rightCusp e he hel c hc hcl⟩

end CobordismLow
