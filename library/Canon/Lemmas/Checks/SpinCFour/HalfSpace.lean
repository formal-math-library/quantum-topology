/-
The Spin^c structures of the half-space without its axis.
-/
import Canon.Lemmas.Checks.SpinCFour.Arc
import Canon.Lemmas.Checks.SpinCFour.ContractibleComplement
import Canon.Lemmas.FloerAnalysis.SpinCFour.FlatHalfSpace

/-!
# The `Spin^c` structures of the half-space without its axis

The half-space of `ℝ⁴` without its axis is homotopic to the unit sphere of its boundary, and remains
so without an arc that ends on the boundary.  So two pairs are homologous as soon as their
directions on that sphere are homotopic.

## Main results

* `Checks.SpinCFour.homologous_of_homotopic_equator`: two pairs with homotopic directions.
-/

open Set Metric Module Function
open FloerAnalysis FloerAnalysis.LoopSurgery FloerAnalysis.FlatHalfSpace
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.SpinCFour

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vectors of a tube as vectors of four-space: `(v, t)` is `(-t, v)`. -/
def flatFrame : TubeVector →L[ℝ] E4 :=
  embed.comp (ContinuousLinearMap.fst ℝ E3 ℝ) -
    (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (EuclideanSpace.single 0 1)

/-- Its coordinates. -/
theorem flatFrame_apply (w : TubeVector) : flatFrame w = !₂[-w.2, w.1 0, w.1 1, w.1 2] := by
  ext i
  fin_cases i <;> simp [flatFrame, embed_apply]

/-- The last three coordinates. -/
theorem imagPart_flatFrame (w : TubeVector) : imagPart (flatFrame w) = w.1 := by
  ext i
  fin_cases i <;> simp [flatFrame_apply, imagPart_apply]

/-- The standard frame of an open subset of the half-space is positive. -/
theorem isTubeReading_flatFrame (U : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :
    IsTubeReading (orientation U) (fun x : U => x) fun _ => flatFrame := by
  have hbij : Bijective flatFrame := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun w hw => Prod.ext ?_ ?_
      · exact (imagPart_flatFrame w).symm.trans ((congrArg imagPart hw).trans (map_zero _))
      · have := congrArg (fun v : E4 => v 0) hw
        simpa [flatFrame_apply] using this
    · intro v
      refine ⟨(imagPart v, -v 0), ?_⟩
      ext i
      fin_cases i <;> simp [flatFrame_apply, imagPart_apply]
  refine ⟨continuous_vector.comp (continuous_fst.prodMk (flatFrame.continuous.comp continuous_snd)),
    fun _ => hbij, fun x B hB => ?_⟩
  let b : Basis (Fin 4) ℝ E4 := B
  have hb : ∀ i, b i = flatFrame (tubeBasis i) := hB
  rw [Basis.orientation_reindex]
  change _ = _root_.Orientation.reindex ℝ E4 _
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  refine congrArg _ (?_ : b.orientation = _)
  refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
  have ht : ⇑tubeBasis = ![(EuclideanSpace.single 0 1, 0), (EuclideanSpace.single 1 1, 0),
      (EuclideanSpace.single 2 1, 0), (0, 1)] := funext fun i =>
    tubeBasis.repr.injective <| Finsupp.ext fun j => by
      rw [Basis.repr_self, tubeBasis_repr]
      fin_cases i <;> fin_cases j <;> simp
  rw [Basis.det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Basis.toMatrix_apply, hb, ht,
    flatFrame_apply]
  norm_num

/-- The direction of a structure in the standard frame is that of the imaginary part of its value
at the first vector. -/
theorem direction_tubeRead_flatFrame {U : TopologicalSpace.Opens (EuclideanHalfSpace 4)} (x : U)
    (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) :
    LoopSurgery.direction (tubeRead (x := x) flatFrame J) =
      ‖imagPart (J (EuclideanSpace.single 0 1 : E4))‖⁻¹ •
        imagPart (J (EuclideanSpace.single 0 1 : E4)) := by
  let J' : E4 →L[ℝ] E4 := J
  have h : flatFrame (tubeRead (x := x) flatFrame J (0, 1)) = J' (flatFrame (0, 1)) :=
    (isTubeReading_flatFrame U).apply_tubeRead x J (0, 1)
  have h1 : flatFrame (0, 1) = -(EuclideanSpace.single 0 1 : E4) := by
    ext i
    fin_cases i <;> simp [flatFrame_apply]
  rw [LoopSurgery.direction, upright, ← imagPart_flatFrame, h, h1, map_neg, map_neg, neg_neg]
  rfl

/-- The heights and the distances from the axis. -/
private abbrev Quarter : Type := Ici (0 : ℝ) × Ioi (0 : ℝ)

/-- The vector of given height, distance from the axis and direction. -/
def placeVector (p : Quarter × sphere (0 : E3) 1) : E4 :=
  (p.1.1 : ℝ) • EuclideanSpace.single 0 1 + embed ((p.1.2 : ℝ) • p.2.1)

/-- Its coordinates. -/
theorem placeVector_apply (p : Quarter × sphere (0 : E3) 1) :
    placeVector p 0 = p.1.1 ∧ imagPart (placeVector p) = (p.1.2 : ℝ) • p.2.1 := by
  refine ⟨by simp [placeVector, embed_apply], ?_⟩
  rw [placeVector, map_add, imagPart_embed, add_eq_right, map_smul]
  refine (congrArg _ ?_).trans (smul_zero _)
  ext i
  fin_cases i <;> simp [imagPart_apply]

/-- The point of the half-space without its axis of given height, distance from the axis and
direction. -/
def place (p : Quarter × sphere (0 : E3) 1) : punctured :=
  ⟨⟨placeVector p, le_of_le_of_eq p.1.1.2 (placeVector_apply p).1.symm⟩, fun h =>
    smul_ne_zero (ne_of_gt p.1.2.2) (ne_zero_of_mem_unit_sphere p.2)
      ((placeVector_apply p).2.symm.trans h)⟩

/-- A vector is determined by its first coordinate and its imaginary part. -/
theorem ext_imagPart {v w : E4} (h0 : v 0 = w 0) (h : imagPart v = imagPart w) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · simpa [imagPart_apply] using congrArg (fun u : E3 => u 0) h
  · simpa [imagPart_apply] using congrArg (fun u : E3 => u 1) h
  · simpa [imagPart_apply] using congrArg (fun u : E3 => u 2) h

/-- The half-space without its axis is the product of the quarter plane and the sphere. -/
def placeHomeomorph : Quarter × sphere (0 : E3) 1 ≃ₜ punctured where
  toFun := place
  invFun x := ((⟨x.1.val 0, x.1.2⟩, ⟨‖imagPart x.1.val‖, norm_pos_iff.2 x.2⟩),
    ⟨‖imagPart x.1.val‖⁻¹ • imagPart x.1.val, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm x.2)⟩)
  left_inv p := by
    have h : ‖imagPart (placeVector p)‖ = p.1.2 := by
      rw [(placeVector_apply p).2, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (le_of_lt p.1.2.2)]
    refine Prod.ext (Prod.ext (Subtype.ext (placeVector_apply p).1) (Subtype.ext h))
      (Subtype.ext ?_)
    show ‖imagPart (placeVector p)‖⁻¹ • imagPart (placeVector p) = p.2.1
    rw [h, (placeVector_apply p).2, inv_smul_smul₀ (ne_of_gt p.1.2.2)]
  right_inv x := Subtype.ext <| Subtype.ext <| ext_imagPart (placeVector_apply _).1 <|
    (placeVector_apply _).2.trans (smul_inv_smul₀ (norm_ne_zero_iff.2 x.2) _)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold placeVector
    fun_prop
  continuous_invFun := by
    have hv : Continuous fun x : punctured => x.1.val :=
      continuous_subtype_val.comp continuous_subtype_val
    have hi := imagPart.continuous.comp hv
    exact (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hv)).subtype_mk _ |>.prodMk
      (hi.norm.subtype_mk _)).prodMk
        (((hi.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul hi).subtype_mk _)

/-- The segment between two points of the quarter plane. -/
private def segmentPoint (t : I) (p q : Quarter) : Quarter :=
  (⟨(1 - (t : ℝ)) * p.1 + t * q.1, convex_Ici (0 : ℝ) p.1.2 q.1.2 (by linarith [t.2.2]) t.2.1
    (by ring)⟩, ⟨(1 - (t : ℝ)) * p.2 + t * q.2, convex_Ioi (0 : ℝ) p.2.2 q.2.2
      (by linarith [t.2.2]) t.2.1 (by ring)⟩)

/-- It begins in the first point. -/
private theorem segmentPoint_zero (p q : Quarter) : segmentPoint 0 p q = p :=
  Prod.ext (Subtype.ext (by simp [segmentPoint])) (Subtype.ext (by simp [segmentPoint]))

/-- It ends in the second point. -/
private theorem segmentPoint_one (p q : Quarter) : segmentPoint 1 p q = q :=
  Prod.ext (Subtype.ext (by simp [segmentPoint])) (Subtype.ext (by simp [segmentPoint]))

/-- It depends continuously on the time and the first point. -/
private theorem continuous_segmentPoint (q : Quarter) :
    Continuous fun x : I × Quarter => segmentPoint x.1 x.2 q := by
  unfold segmentPoint
  fun_prop

/-- The point `(2, 2)` of the quarter plane. -/
private def apex : Quarter := (⟨2, mem_Ici.2 two_pos.le⟩, ⟨2, mem_Ioi.2 two_pos⟩)

/-- The arc of the height at most one at the distance two from the axis. -/
def barrier (s : Icc (0 : ℝ) 1) : punctured :=
  place ((⟨s, s.2.1⟩, ⟨2, mem_Ioi.2 two_pos⟩), ⟨EuclideanSpace.single 0 1, by simp⟩)

/-- It is a segment. -/
theorem barrier_val (s : Icc (0 : ℝ) 1) : (barrier s).1.val =
    (s : ℝ) • EuclideanSpace.single 0 1 + embed ((2 : ℝ) • EuclideanSpace.single 0 1) := rfl

/-- The inclusion in `ℝ⁴` is smooth. -/
theorem contMDiff_val_punctured :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ fun x : punctured => x.1.val := by
  refine contMDiff_iff.2 ⟨continuous_subtype_val.comp continuous_subtype_val, fun x y => ?_⟩
  refine contDiffOn_id.congr fun z hz => ?_
  simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  simpa [extChartAt, atlas_eq punctured _ (chart_mem_atlas (EuclideanHalfSpace 4) x)]
    using (extChartAt (𝓡∂ 4) x).right_inv hz.1

/-- The arc is smooth. -/
theorem contMDiff_barrier : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ barrier := by
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E4) ∞ fun s : Icc (0 : ℝ) 1 => (barrier s).1.val := by
    simp only [barrier_val]
    exact (contMDiff_subtypeVal_Icc.smul contMDiff_const).add contMDiff_const
  refine contMDiff_iff_target.2 ⟨(h.continuous.subtype_mk _).subtype_mk _, fun y => ?_⟩
  refine h.contMDiffOn.congr fun s _ => ?_
  simp [extChartAt, atlas_eq punctured _ (chart_mem_atlas (EuclideanHalfSpace 4) y)]

/-- The complement of the arc is star-shaped, in the quarter plane, about the point `(2, 2)`. -/
theorem place_segmentPoint_notMem {p : Quarter} {n : sphere (0 : E3) 1}
    (h : place (p, n) ∉ range barrier) (t : I) :
    place (segmentPoint t p apex, n) ∉ range barrier := by
  rintro ⟨s, hs⟩
  have h1 := placeHomeomorph.injective hs
  have h2 : (s : ℝ) = (1 - (t : ℝ)) * p.1 + t * 2 := congrArg (fun q => (q.1.1 : ℝ)) h1
  have h3 : (2 : ℝ) = (1 - (t : ℝ)) * p.2 + t * 2 := congrArg (fun q => (q.1.2 : ℝ)) h1
  have h4 : (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : E3) 1) = n := congrArg Prod.snd h1
  have ht : 0 < 1 - (t : ℝ) := (sub_nonneg.2 t.2.2).lt_of_ne' fun h0 => by
    rw [h0, ← sub_eq_zero.1 h0] at h2
    linarith [s.2.2]
  have h5 : (p.2 : ℝ) = 2 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (1 - (t : ℝ)) * (p.2 - 2) = 0)).resolve_left ht.ne')
    linarith
  have h6 : (p.1 : ℝ) ≤ 1 := by nlinarith [s.2.2, t.2.1]
  exact h ⟨⟨p.1, p.1.2, h6⟩, congrArg place (Prod.ext (Prod.ext rfl (Subtype.ext h5.symm)) h4)⟩

/-- The point `(0, 1)` of the quarter plane. -/
private def base : Quarter := (⟨0, mem_Ici.2 le_rfl⟩, ⟨1, mem_Ioi.2 one_pos⟩)

/-- The unit sphere of the boundary has height zero and distance one. -/
theorem place_base (n : sphere (0 : E3) 1) : place (base, n) = equator n :=
  Subtype.ext (Subtype.ext (by simp [place, placeVector, base, equator]))

/-- The sphere moves off the arc from the place `(2, 2)` to the boundary. -/
theorem place_apex_notMem (n : sphere (0 : E3) 1) (t : I) :
    place (segmentPoint t base apex, n) ∉ range barrier := by
  rintro ⟨s, hs⟩
  have h1 := placeHomeomorph.injective hs
  have h2 : (s : ℝ) = (1 - (t : ℝ)) * 0 + t * 2 := congrArg (fun q => (q.1.1 : ℝ)) h1
  have h3 : (2 : ℝ) = (1 - (t : ℝ)) * 1 + t * 2 := congrArg (fun q => (q.1.2 : ℝ)) h1
  linarith [s.2.2]

/-- The directions at the points off the arc. -/
def arcDirection : C(((range barrier)ᶜ : Set punctured), sphere (0 : E3) 1) :=
  ⟨fun x => (placeHomeomorph.symm x).2, by fun_prop⟩

/-- The unit sphere of the boundary misses the arc. -/
theorem equator_notMem_range_barrier (n : sphere (0 : E3) 1) : equator n ∉ range barrier := by
  simpa only [segmentPoint_zero, place_base] using place_apex_notMem n 0

/-- The unit sphere of the boundary off the arc. -/
def arcEquator : C(sphere (0 : E3) 1, ((range barrier)ᶜ : Set punctured)) :=
  ⟨fun n => ⟨equator n, equator_notMem_range_barrier n⟩, continuous_equator.subtype_mk _⟩

/-- The complement of the arc contracts to the unit sphere of the boundary. -/
theorem homotopic_arcEquator_comp_arcDirection :
    (arcEquator.comp arcDirection).Homotopic (ContinuousMap.id _) := by
  let F : C(I × ((range barrier)ᶜ : Set punctured), ((range barrier)ᶜ : Set punctured)) :=
    ⟨fun x => ⟨place (segmentPoint x.1 base apex, arcDirection x.2), place_apex_notMem _ _⟩,
      (placeHomeomorph.continuous.comp (((continuous_segmentPoint apex).comp
        (continuous_fst.prodMk continuous_const)).prodMk
          (arcDirection.continuous.comp continuous_snd))).subtype_mk _⟩
  have hx : ∀ x : ((range barrier)ᶜ : Set punctured),
      place ((placeHomeomorph.symm x).1, arcDirection x) = x := fun x =>
    placeHomeomorph.apply_symm_apply x
  let G : C(I × ((range barrier)ᶜ : Set punctured), ((range barrier)ᶜ : Set punctured)) :=
    ⟨fun x => ⟨place (segmentPoint x.1 (placeHomeomorph.symm x.2).1 apex, arcDirection x.2),
      place_segmentPoint_notMem ((hx x.2).symm ▸ x.2.2) _⟩,
      (placeHomeomorph.continuous.comp (((continuous_segmentPoint apex).comp
        (continuous_fst.prodMk (by fun_prop))).prodMk
          (arcDirection.continuous.comp continuous_snd))).subtype_mk _⟩
  refine ContinuousMap.Homotopic.trans (g := F.curry 1) ⟨⟨F, fun x => ?_, fun x => rfl⟩⟩
    (ContinuousMap.Homotopic.symm ⟨⟨G, fun x => ?_, fun x => ?_⟩⟩)
  · refine Subtype.ext ?_
    show place (segmentPoint 0 base apex, arcDirection x) = _
    rw [segmentPoint_zero, place_base]
    rfl
  · refine Subtype.ext ?_
    show place (segmentPoint 0 (placeHomeomorph.symm x).1 apex, arcDirection x) = _
    rw [segmentPoint_zero]
    exact hx x
  · refine Subtype.ext ?_
    show place (segmentPoint 1 (placeHomeomorph.symm x).1 apex, arcDirection x) =
      place (segmentPoint 1 base apex, arcDirection x)
    rw [segmentPoint_one, segmentPoint_one]

/-- The interior points are those of positive height. -/
theorem isInteriorPoint_punctured_iff (x : punctured) :
    (𝓡∂ 4).IsInteriorPoint x ↔ 0 < x.1.val 0 := by
  change extChartAt (𝓡∂ 4) x x ∈ interior (range (𝓡∂ 4)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt,
    OpenPartialHomeomorph.extend_coe, comp_apply,
    atlas_eq punctured _ (chart_mem_atlas (EuclideanHalfSpace 4) x)]
  rfl

/-- The interior is connected. -/
theorem isPreconnected_interior_punctured : IsPreconnected {x : punctured | 0 < x.1.val 0} := by
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  have : PreconnectedSpace (sphere (0 : E3) 1) := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [← finrank_eq_rank]) 0 1)
  have hf : Continuous fun p : (Ioi (0 : ℝ) × Ioi (0 : ℝ)) × sphere (0 : E3) 1 =>
      place ((⟨p.1.1, mem_Ici.2 (le_of_lt p.1.1.2)⟩, p.1.2), p.2) :=
    placeHomeomorph.continuous.comp (by fun_prop)
  convert isPreconnected_range hf using 1
  ext x
  refine ⟨fun hx => ⟨((⟨x.1.val 0, hx⟩, (placeHomeomorph.symm x).1.2), (placeHomeomorph.symm x).2),
    placeHomeomorph.apply_symm_apply x⟩, ?_⟩
  rintro ⟨p, rfl⟩
  exact lt_of_lt_of_eq p.1.1.2 (placeVector_apply _).1.symm

/-- **Two pairs of the half-space without its axis are homologous** if the directions of their
values at the first vector are homotopic on the unit sphere of the boundary. -/
theorem homologous_of_homotopic_equator (S S' : AlmostComplexPair (orientation punctured))
    {e e' : C(sphere (0 : E3) 1, sphere (0 : E3) 1)}
    (he : ∀ n, (e n : E3) = ‖imagPart (S.J (equator n) (EuclideanSpace.single 0 1 : E4))‖⁻¹ •
      imagPart (S.J (equator n) (EuclideanSpace.single 0 1 : E4)))
    (he' : ∀ n, (e' n : E3) = ‖imagPart (S'.J (equator n) (EuclideanSpace.single 0 1 : E4))‖⁻¹ •
      imagPart (S'.J (equator n) (EuclideanSpace.single 0 1 : E4)))
    (h : e.Homotopic e') : S.Homologous S' := by
  classical
  have : T2Space (EuclideanHalfSpace 4) := inferInstanceAs (T2Space {x : E4 // 0 ≤ x 0})
  obtain ⟨hinj, hvel⟩ := injective_and_mfderiv_ne_zero_of_segment contMDiff_val_punctured
    contMDiff_barrier (by simp) barrier_val
  obtain ⟨φ, hC, hPC, hφ⟩ := exists_isEmbeddedOneManifold_preimage contMDiff_barrier hinj hvel
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
      contMDiff_val_punctured.continuous)) isPreconnected_interior_punctured
    (fun x => (isInteriorPoint_punctured_iff x).2)
    (fun s hs => by simpa [barrier_val, embed_apply] using hs.1) (S.punctures ∪ S'.punctures)
    fun p hp => (isInteriorPoint_punctured_iff p).1
      ((Finset.mem_union.1 hp).elim (S.isInterior p) (S'.isInterior p))
  have hE : ∀ n, φ.symm (equator n) = equator n := fun n =>
    φ.injective ((φ.apply_symm_apply _).trans (hφ _ fun h0 : 0 < embed n.1 0 => by
      simp [embed_apply] at h0).symm)
  let ψ : C(((range barrier)ᶜ : Set punctured), ((φ ⁻¹' range barrier)ᶜ : Set punctured)) :=
    ⟨fun x => ⟨φ.symm x, fun h => x.2 (φ.apply_symm_apply x ▸ h)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ψ' : C(((φ ⁻¹' range barrier)ᶜ : Set punctured), ((range barrier)ᶜ : Set punctured)) :=
    ⟨fun x => ⟨φ x, x.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have key : ∀ (T : AlmostComplexPair (orientation punctured)) (g : C(_, sphere (0 : E3) 1))
      (c : C(sphere (0 : E3) 1, sphere (0 : E3) 1)),
      (∀ z : ((φ ⁻¹' range barrier)ᶜ : Set punctured),
        (g z : E3) = LoopSurgery.direction (tubeRead (x := z.1) flatFrame (T.J z))) →
      (∀ n, (c n : E3) = ‖imagPart (T.J (equator n) (EuclideanSpace.single 0 1 : E4))‖⁻¹ •
        imagPart (T.J (equator n) (EuclideanSpace.single 0 1 : E4))) →
      g.Homotopic (c.comp (arcDirection.comp ψ')) := by
    intro T g c hg hc
    have h1 : (g.comp ψ).comp arcEquator = c := ContinuousMap.ext fun n => Subtype.ext <| by
      have h2 : ψ (arcEquator n) = ⟨equator n, fun h3 => equator_notMem_range_barrier n
          ((congrArg φ (hE n)).symm.trans (φ.apply_symm_apply _) ▸ h3)⟩ := Subtype.ext (hE n)
      exact (congrArg (fun z => (g z : E3)) h2).trans ((hg _).trans
        ((direction_tubeRead_flatFrame (equator n) (T.J (equator n))).trans (hc n).symm))
    have h4 : (g.comp ψ).comp ψ' = g := ContinuousMap.ext fun x =>
      congrArg g (Subtype.ext (φ.symm_apply_apply x.1))
    have h5 := ((ContinuousMap.Homotopic.refl (g.comp ψ)).comp
      homotopic_arcEquator_comp_arcDirection).comp (.refl ψ')
    rw [ContinuousMap.comp_id, h4, ← ContinuousMap.comp_assoc, h1] at h5
    exact h5.symm
  exact homologous_of_homotopic (isTubeReading_flatFrame punctured) S S' hC (by simpa using hPC)
    fun f f' hf hf' => (key S f e hf he).trans
      ((h.comp (.refl _)).trans (key S' f' e' hf' he').symm)

end Checks.SpinCFour
