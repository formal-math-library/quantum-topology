import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.IntervalSqueeze

/-!
# Maps of the halations of the point, the interval and the square

The halations of the point, the interval and the square are the plane. The maps of halations that
put the point at an end of an interval, an interval at an edge of the square and half a square into
the square are diffeomorphisms of the plane.
-/

open Set Manifold TopologicalSpace SmoothManifoldCat HaloedBordism.PointInterval
open HaloedBordism.IdSquare AdditionalLemmas.IntervalSqueeze
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.HaloedSquare

/-- The diffeomorphisms of `ℝ × ℝ`. -/
abbrev PlaneDiffeo : Type := Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞

/-- The translation by `c`. -/
def shift (c : ℝ × ℝ) : PlaneDiffeo where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun x : ℝ × ℝ => x + c); fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun x : ℝ × ℝ => x - c); fun_prop)

/-- The end `c` of the interval is reached by the translation by `(c, 0)`. -/
theorem endHom_top_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (y : ℝ × ℝ)
    (h : y ∈ (endHom c hc).top.nbhd.1) :
    (endHom c hc).top.toEmb.toFun ⟨y, h⟩ = shift (c, 0) y := rfl

/-- The germ along a horizontal edge is a translation. -/
theorem edgeGerm_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (y : ℝ × ℝ)
    (h : y ∈ (edgeGerm c hc).nbhd.1) :
    (edgeGerm c hc).toEmb.toFun ⟨y, h⟩ = shift (0, c) y := rfl

/-- The quarter turn of the plane that takes the first axis to the second. -/
def quarterTurn : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

/-- The value of the quarter turn. -/
theorem quarterTurn_apply (y : ℝ × ℝ) : quarterTurn y = (-y.2, y.1) := rfl

/-- The germ of the halation `ℝ²` of the interval along the side `{c} × I` of the square: the
interval is turned upright. -/
def sideTurnGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    intervalHalo.top.Germ squareHalo.Y (squareHalo.emb.toFun ∘
      (fun p : EuclideanSpace ℝ (Fin 0) × unitInterval => ((⟨c, hc⟩ : Icc (0 : ℝ) 1), p.2)) ∘
        HaloTwist.intervalProduct.symm) :=
  ⟨topNbhd intervalTopEmb, affineGerm ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))).trans quarterTurn) (c, 0),
    fun x => by
      change quarterTurn ((x : ℝ), (0 : ℝ)) + (c, 0) = (c, (x : ℝ))
      rw [quarterTurn_apply, neg_zero, Prod.mk_add_mk, zero_add, add_zero]⟩

/-- The germ along a side is a quarter turn followed by a translation. -/
theorem sideTurnGerm_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (y : ℝ × ℝ)
    (h : y ∈ (sideTurnGerm c hc).nbhd.1) : (sideTurnGerm c hc).toEmb.toFun ⟨y, h⟩ =
      (quarterTurn.toDiffeomorph.trans (shift (c, 0)) : PlaneDiffeo) y := rfl

/-- The point lies at the origin of its halation. -/
theorem pointTopEmb_apply (x : EuclideanSpace ℝ (Fin 0)) : pointTopEmb.toFun x = 0 := by
  change ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0)) (x, 0) + 0 = 0
  rw [ContinuousLinearEquiv.uniqueProd_apply, add_zero]

/-- The strip `|x| < 1 / 8` around the point. -/
def strip : Opens (ℝ × ℝ) :=
  ⟨{y | |y.1| < 8⁻¹}, isOpen_lt ((continuous_abs (G := ℝ)).comp continuous_fst) continuous_const⟩

/-- The point lies in the strip. -/
theorem range_subset_strip : range pointTopEmb.toFun ⊆ strip := by
  rintro _ ⟨x, rfl⟩
  change |(pointTopEmb.toFun x).1| < 8⁻¹
  rw [pointTopEmb_apply]
  norm_num

/-- The squeezed interval acts on its halation by the squeeze of the plane. -/
theorem halfHom_top_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) (y : ℝ × ℝ)
    (h : y ∈ (halfHom c hc).top.nbhd.1) :
    (halfHom c hc).top.toEmb.toFun ⟨y, h⟩ = (planeMap c : PlaneDiffeo) y := rfl

/-- The inverse of the quarter turn. -/
theorem quarterTurn_symm_apply (y : ℝ × ℝ) : quarterTurn.symm y = (y.2, -y.1) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, quarterTurn_apply, neg_neg]

/-- The quarter turn of the halation of the point that takes the second axis to the first. -/
def pointTurn : pointHalo.top.Germ pointHalo.top.Y (pointHalo.top.emb.toFun ∘ id) :=
  ⟨topNbhd pointTopEmb, affineGerm ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))).trans quarterTurn.symm) 0,
    fun x => by
      change quarterTurn.symm (pointTopEmb.toFun x) + 0 = pointTopEmb.toFun x
      rw [pointTopEmb_apply, map_zero, zero_add]⟩

/-- The value of the turn of the point. -/
theorem pointTurn_apply (y : ℝ × ℝ) (h : y ∈ pointTurn.nbhd.1) : pointTurn.toEmb.toFun ⟨y, h⟩ =
    (quarterTurn.symm.toDiffeomorph.trans (shift 0) : PlaneDiffeo) y := rfl

/-- The halation of the point at the end `c` of the interval that is a side: it is turned before it
is moved there. -/
def sideEnd (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.top.Germ intervalHalo.top.Y (intervalHalo.top.emb.toFun ∘
      ((fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) ∘ id)) :=
  ⟨topNbhd pointTopEmb, affineGerm ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))).trans quarterTurn.symm) (c, 0),
    fun x => by
      change quarterTurn.symm (pointTopEmb.toFun x) + (c, 0) = (c, 0)
      rw [pointTopEmb_apply, map_zero, zero_add]⟩

/-- The value of the turned end. -/
theorem sideEnd_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (y : ℝ × ℝ)
    (h : y ∈ (sideEnd c hc).nbhd.1) : (sideEnd c hc).toEmb.toFun ⟨y, h⟩ =
      (quarterTurn.symm.toDiffeomorph.trans (shift (c, 0)) : PlaneDiffeo) y := rfl

/-- The squeeze of the second coordinate of the plane followed by the translation by `(0, c)`. -/
def upMap (c : ℝ) : PlaneDiffeo where
  toFun x := (x.1, lineMap c x.2)
  invFun x := (x.1, (lineMap c).symm x.2)
  left_inv x := Prod.ext rfl ((lineMap c).symm_apply_apply _)
  right_inv x := Prod.ext rfl ((lineMap c).apply_symm_apply _)
  contMDiff_toFun := by
    have h := contMDiff_iff_contDiff.1 (lineMap c).contMDiff
    exact contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (h.comp contDiff_snd))
  contMDiff_invFun := by
    have h := contMDiff_iff_contDiff.1 (lineMap c).symm.contMDiff
    exact contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (h.comp contDiff_snd))

/-- The square squeezed to half its height, as a germ of the plane. -/
def upGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    squareHalo.Germ squareHalo.Y (squareHalo.emb.toFun ∘ Prod.map id (halfMap c)) :=
  ⟨topNbhd squareEmb, diffeoGerm (upMap c), fun _ => Prod.ext rfl (coe_halfMap hc _).symm⟩

/-- The value of the germ of the squeezed square. -/
theorem upGerm_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) (y : ℝ × ℝ)
    (h : y ∈ (upGerm c hc).nbhd.1) : (upGerm c hc).toEmb.toFun ⟨y, h⟩ = upMap c y := rfl

/-- The strip `|y| < 1 / 8` around the interval. -/
def flatStrip : Opens (ℝ × ℝ) :=
  ⟨{y | |y.2| < 8⁻¹}, isOpen_lt ((continuous_abs (G := ℝ)).comp continuous_snd) continuous_const⟩

/-- The interval lies in the strip. -/
theorem range_subset_flatStrip : range intervalTopEmb.toFun ⊆ flatStrip := by
  rintro _ ⟨x, rfl⟩
  change |(0 : ℝ)| < 8⁻¹
  norm_num

/-- The lower half of the square ends where the upper half begins. -/
theorem halfMap_one : halfMap 0 1 = halfMap 2⁻¹ 0 := Subtype.ext (by
  rw [coe_halfMap zero_mem, coe_halfMap half_mem]
  change squeeze 1 + 0 = squeeze 0 + 2⁻¹
  rw [squeeze_of_le (t := 0) (by norm_num), squeeze_of_ge (t := 1) (by norm_num)]
  norm_num)

/-- The two halves cover the interval. -/
theorem range_halfMap_union : range (halfMap 0) ∪ range (halfMap 2⁻¹) = univ :=
  isHaloGluing_interval.2.2.1

/-- The two halves meet in one point. -/
theorem halfMap_eq {t u : Icc (0 : ℝ) 1} (h : halfMap 0 t = halfMap 2⁻¹ u) : t = 1 := by
  have h' := congrArg Subtype.val h
  rw [coe_halfMap zero_mem, coe_halfMap half_mem] at h'
  refine Subtype.ext (squeeze_strictMono.injective ?_)
  change squeeze t = squeeze 1
  rw [squeeze_of_ge (t := 1) (by norm_num)]
  linarith [(squeeze_mem t.2).2, (squeeze_mem u.2).1]

/-- The square squeezed to half its width, as a germ of the plane. -/
def asideGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    squareHalo.Germ squareHalo.Y (squareHalo.emb.toFun ∘ Prod.map (halfMap c) id) :=
  ⟨topNbhd squareEmb, diffeoGerm (planeMap c), fun _ => Prod.ext (coe_halfMap hc _).symm rfl⟩

/-- The value of the germ of the squeezed square. -/
theorem asideGerm_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) (y : ℝ × ℝ)
    (h : y ∈ (asideGerm c hc).nbhd.1) : (asideGerm c hc).toEmb.toFun ⟨y, h⟩ =
      (planeMap c : PlaneDiffeo) y := rfl

/-- The squeeze to half the width commutes with the translation to a horizontal edge. -/
theorem aside_edge (c e : ℝ) (y : ℝ × ℝ) : (planeMap c : PlaneDiffeo) (shift (0, e) y) =
    shift (0, e) ((planeMap c : PlaneDiffeo) y) := by
  change (squeeze (y.1 + 0) + c, y.2 + e) = (squeeze y.1 + c + 0, y.2 + e)
  rw [add_zero, add_zero]

end AdditionalLemmas.HaloedSquare
