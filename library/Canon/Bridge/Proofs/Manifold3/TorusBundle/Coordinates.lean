import Canon.Bridge.Proofs.Manifold3.TorusBundle.NecklaceHandle
import Canon.Lemmas.TorusBundle.LevelTwist
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.HandleEnd
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.SurgeredPieces

/-!
# The complement of a necklace round an unknot as the complement of circles in a torus bundle

Off the first coordinate circle the sphere is the plane times the circle, the plane coordinate
being the conjugate of the first coordinate stretched.  So the sphere less this circle and less
`2 * m` lifted ellipses is the mapping torus less the images of `2 * m` rings and less the circle
over the puncture.

## Main definitions

* `Canon.TorusNecklace.spherePoint`, `Canon.TorusNecklace.planePoint`: the coordinates;
* `Canon.TorusNecklace.axisTube`: the tube about the circle over the puncture;
* `Canon.TorusNecklace.toBundle`: the identification.

## Main results

* `Canon.TorusNecklace.isOpenEmbedding_toBundle`, `Canon.TorusNecklace.image_toBundle`;
* `Canon.TorusNecklace.toBundle_far`.
-/

noncomputable section

open Set Metric Topology Complex
open scoped ComplexConjugate

namespace Canon.TorusNecklace

/-- The plane drawn into the open unit disc, a quarter of itself near the centre. -/
def shrinkPlane (u : ℂ) : ℂ := (min (1 / 4) (1 / (1 + ‖u‖)) : ℝ) * u

/-- The open unit disc stretched over the plane. -/
def stretchPlane (x : ℂ) : ℂ := (max 4 (1 / (1 - ‖x‖)) : ℝ) * x

theorem norm_shrinkPlane (u : ℂ) : ‖shrinkPlane u‖ = min (1 / 4) (1 / (1 + ‖u‖)) * ‖u‖ := by
  rw [shrinkPlane, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_shrinkPlane_lt (u : ℂ) : ‖shrinkPlane u‖ < 1 := by
  rw [norm_shrinkPlane]
  calc min (1 / 4) (1 / (1 + ‖u‖)) * ‖u‖ ≤ 1 / (1 + ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg u)
    _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith

theorem continuous_shrinkPlane : Continuous shrinkPlane := by
  unfold shrinkPlane
  refine Continuous.mul ?_ continuous_id
  exact continuous_ofReal.comp (continuous_const.min
    (continuous_const.div (by fun_prop) fun u => by positivity))

theorem stretchPlane_shrinkPlane (u : ℂ) : stretchPlane (shrinkPlane u) = u := by
  have hn := norm_shrinkPlane u
  have hpos : 0 < 1 + ‖u‖ := by positivity
  rw [stretchPlane, hn, shrinkPlane, ← mul_assoc, ← Complex.ofReal_mul]
  convert one_mul u
  norm_cast
  rcases le_total ‖u‖ 3 with h | h
  · have h1 : (1 : ℝ) / 4 ≤ 1 / (1 + ‖u‖) := one_div_le_one_div_of_le hpos (by linarith)
    rw [min_eq_left h1, max_eq_left]
    · norm_num
    · rw [div_le_iff₀ (by linarith)]; linarith
  · have h1 : 1 / (1 + ‖u‖) ≤ (1 : ℝ) / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have e : 1 - 1 / (1 + ‖u‖) * ‖u‖ = 1 / (1 + ‖u‖) := by field_simp; ring
    rw [min_eq_right h1, e, one_div_one_div, max_eq_right (by linarith)]
    field_simp

theorem shrinkPlane_stretchPlane {x : ℂ} (hx : ‖x‖ < 1) : shrinkPlane (stretchPlane x) = x := by
  have h1 : 0 < 1 - ‖x‖ := by linarith
  rw [shrinkPlane, stretchPlane, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_max_of_le_left (by norm_num)), ← mul_assoc, ← Complex.ofReal_mul]
  convert one_mul x
  norm_cast
  rcases le_total ‖x‖ (3 / 4) with h | h
  · rw [max_eq_left ((div_le_iff₀ h1).2 (by linarith)), min_eq_left]
    · norm_num
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [max_eq_right ((le_div_iff₀ h1).2 (by linarith))]
    have e : 1 + 1 / (1 - ‖x‖) * ‖x‖ = 1 / (1 - ‖x‖) := by field_simp; ring
    rw [e, one_div_one_div, min_eq_right (by linarith)]
    field_simp

theorem continuousOn_stretchPlane : ContinuousOn stretchPlane (ball (0 : ℂ) 1) := by
  unfold stretchPlane
  refine ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) continuousOn_id
  refine continuous_max.comp_continuousOn (continuousOn_const.prodMk
    (continuousOn_const.div (by fun_prop) fun x hx => ?_))
  have := mem_ball_zero_iff.1 hx
  linarith

/-- The point of the sphere with given plane coordinate and level. -/
def spherePoint (p : ℂ × Circle) : SphereThree := exteriorPoint p.2 (conj (shrinkPlane p.1))

/-- The plane coordinate and the level of a point of the sphere. -/
def planePoint (q : SphereThree) : ℂ × Circle :=
  (stretchPlane (conj (SphereThree.firstCoord q)),
    Circle.exp (SphereThree.secondCoord q / I).arg)

/-- The sphere less the first coordinate circle. -/
def offCircle : Set SphereThree := {q | SphereThree.secondCoord q ≠ 0}

theorem isOpen_offCircle : IsOpen offCircle :=
  isOpen_ne.preimage SphereThree.continuous_secondCoord

theorem secondCoord_spherePoint (p : ℂ × Circle) :
    SphereThree.secondCoord (spherePoint p) =
      (fibreHeight (shrinkPlane p.1) : ℂ) * (I * p.2) := by
  rw [spherePoint, secondCoord_exteriorPoint (by simpa using (norm_shrinkPlane_lt p.1).le)]
  simp [fibreHeight]

theorem spherePoint_mem (p : ℂ × Circle) : spherePoint p ∈ offCircle := by
  rw [offCircle, mem_ofPred_eq, secondCoord_spherePoint]
  exact mul_ne_zero (ofReal_ne_zero.2 (fibreHeight_pos (norm_shrinkPlane_lt _)).ne')
    (mul_ne_zero I_ne_zero (Circle.coe_ne_zero _))

theorem planePoint_spherePoint (p : ℂ × Circle) : planePoint (spherePoint p) = p := by
  refine Prod.ext ?_ ?_
  · show stretchPlane (conj (SphereThree.firstCoord (spherePoint p))) = p.1
    rw [spherePoint, firstCoord_exteriorPoint (by simpa using (norm_shrinkPlane_lt p.1).le),
      Complex.conj_conj, stretchPlane_shrinkPlane]
  · show Circle.exp (SphereThree.secondCoord (spherePoint p) / I).arg = p.2
    rw [secondCoord_spherePoint, mul_div_assoc, mul_div_cancel_left₀ _ I_ne_zero,
      Complex.arg_real_mul _ (fibreHeight_pos (norm_shrinkPlane_lt _)), Circle.exp_arg]

theorem norm_firstCoord_lt {q : SphereThree} (hq : q ∈ offCircle) :
    ‖SphereThree.firstCoord q‖ < 1 := by
  have h := SphereThree.normSq_firstCoord_add q
  have h' := normSq_pos.2 (show SphereThree.secondCoord q ≠ 0 from hq)
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm]
  linarith

theorem spherePoint_planePoint {q : SphereThree} (hq : q ∈ offCircle) :
    spherePoint (planePoint q) = q := by
  obtain ⟨z, hz⟩ := exists_exteriorPoint_eq (show SphereThree.secondCoord q ≠ 0 from hq)
  have hn := norm_firstCoord_lt hq
  have h2 : planePoint q = (stretchPlane (conj (SphereThree.firstCoord q)), z) := by
    refine Prod.ext rfl ?_
    show Circle.exp (SphereThree.secondCoord q / I).arg = z
    conv_lhs => rw [← hz]
    rw [secondCoord_exteriorPoint hn.le, mul_div_assoc, mul_div_cancel_left₀ _ I_ne_zero,
      Complex.arg_real_mul _ (fibreHeight_pos hn), Circle.exp_arg]
  rw [h2, spherePoint, shrinkPlane_stretchPlane (by simpa using hn), Complex.conj_conj, hz]

/-- The sphere less the circle is the plane times the circle. -/
def planeHomeomorph : ↥offCircle ≃ₜ ℂ × Circle where
  toFun q := planePoint q
  invFun p := ⟨spherePoint p, spherePoint_mem p⟩
  left_inv q := Subtype.ext (spherePoint_planePoint q.2)
  right_inv p := planePoint_spherePoint p
  continuous_toFun := by
    have h1 : Continuous fun q : ↥offCircle => SphereThree.firstCoord q :=
      SphereThree.continuous_firstCoord.comp continuous_subtype_val
    refine (continuousOn_stretchPlane.comp_continuous (continuous_conj.comp h1) fun q => ?_).prodMk
      ?_
    · simpa using norm_firstCoord_lt q.2
    · have h2 : Continuous fun q : ↥offCircle => SphereThree.secondCoord q / I :=
        (SphereThree.continuous_secondCoord.comp continuous_subtype_val).div_const I
      refine IsInducing.subtypeVal.continuous_iff.2 ?_
      refine ((h2.div (continuous_ofReal.comp h2.norm) fun q => ?_)).congr fun q => ?_
      · exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 (div_ne_zero q.2 I_ne_zero))
      · show SphereThree.secondCoord q / I / (‖SphereThree.secondCoord q / I‖ : ℂ) =
          ((Circle.exp _ : Circle) : ℂ)
        rw [Circle.coe_exp, div_eq_iff
          (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (div_ne_zero q.2 I_ne_zero))), mul_comm]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
  continuous_invFun :=
    (continuous_exteriorPoint.comp (continuous_snd.prodMk
      (continuous_conj.comp (continuous_shrinkPlane.comp continuous_fst)))).subtype_mk _

variable (m : ℕ) (e : ℤ → ℤ)

/-- The necklace and the circle, in the sphere. -/
def necklaceSet : Set SphereThree := offCircleᶜ ∪ spherePoint '' SeifertHandle.liftCurves m

theorem mem_compl_necklaceSet_iff (q : SphereThree) :
    q ∈ (necklaceSet m)ᶜ ↔ q ∈ offCircle ∧ planePoint q ∈ (SeifertHandle.liftCurves m)ᶜ := by
  constructor
  · intro h
    have hq : q ∈ offCircle := not_not.1 fun hh => h (Or.inl hh)
    exact ⟨hq, fun hc => h (Or.inr ⟨_, hc, spherePoint_planePoint hq⟩)⟩
  · rintro ⟨hq, hc⟩ (h | ⟨p, hp, rfl⟩)
    · exact h hq
    · exact hc (by rwa [planePoint_spherePoint])

/-- A point of the punctured torus times the circle in the torus times the circle. -/
def productEmbedding (p : SeifertHandle.Product) : Pt × Circle := (p.1.1, p.2)

theorem isOpenEmbedding_productEmbedding : IsOpenEmbedding productEmbedding :=
  isOpen_ne.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

theorem cross_core_fst (k : ℤ) (z : Circle) :
    cross k (SeifertHandle.core (SeifertHandle.ringIndex k) z).1.1 = Circle.exp Real.pi := by
  unfold cross
  split_ifs with h
  · rw [SeifertHandle.ringIndex_of_even h]; rfl
  · rw [SeifertHandle.ringIndex_of_odd (Int.not_even_iff_odd.1 h)]; rfl

theorem mem_liftCores_iff_ringCircles [NeZero m] (p : SeifertHandle.Product) :
    p ∈ SeifertHandle.liftCores m ↔ productEmbedding p ∈ ringCircles m := by
  rw [SeifertHandle.mem_liftCores_iff]
  constructor
  · rintro ⟨k, z, rfl⟩
    exact ⟨k, cross_core_fst k z, rfl⟩
  · rintro ⟨k, hc, hl⟩
    refine ⟨k, along k p.1.1, Prod.ext (Subtype.ext ?_) hl.symm⟩
    have hp := point_cross_along k p.1.1
    rw [show cross k p.1.1 = Circle.exp Real.pi from hc] at hp
    refine Eq.trans ?_ hp
    show (SeifertHandle.core (SeifertHandle.ringIndex k) (along k p.1.1)).1.1 = _
    unfold point
    split_ifs with h
    · rw [SeifertHandle.ringIndex_of_even h]; rfl
    · rw [SeifertHandle.ringIndex_of_odd (Int.not_even_iff_odd.1 h)]; rfl

theorem isClosed_ringImages [NeZero m] : IsClosed (ringImages m e) := by
  rw [← (MappingTorusB.isQuotientMap_mk _).isClosed_preimage]
  have h : MappingTorusB.mk (monodromyHomeomorph m e) ⁻¹' ringImages m e =
      (fun y : Pt × ℝ => (y.1, 2 * (m : ℝ) * y.2)) ⁻¹' (offImages m e)ᶜ := by
    ext y
    exact not_iff_not.1 ((mk_mem_compl_iff m y).trans not_not.symm)
  rw [h]
  refine IsClosed.preimage (by fun_prop) ?_
  have e' : (offImages m e)ᶜ = ⋃ k : ℤ, {x : Pt × ℝ | x.2 = k ∧
      cross k (Manifold3.torusAutomorphism (sweep m e k)⁻¹ x.1) = Circle.exp Real.pi} := by
    ext x
    simp [offImages]
  rw [e']
  refine LocallyFinite.isClosed_iUnion ?_ fun k => ?_
  · refine (locallyFinite_bands.preimage_continuous continuous_snd).subset fun k x hx => ?_
    show x.2 ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)
    rw [hx.1]
    constructor <;> linarith
  · exact (isClosed_eq continuous_snd continuous_const).inter (isClosed_eq
      ((continuous_cross k).comp ((continuous_torusAutomorphism _).comp continuous_fst))
      continuous_const)

open Classical in
/-- The sphere less the necklace and the circle, carried into the mapping torus. -/
def toBundle [NeZero m] (q : SphereThree) : MappingTorusB (monodromyHomeomorph m e) :=
  if h : planePoint q ∈ (SeifertHandle.liftCurves m)ᶜ then
    sweepFun m e (productEmbedding (SeifertHandle.liftExterior m ⟨planePoint q, h⟩))
  else sweepFun m e 1

/-- The small square about the puncture. -/
def smallPoint (w : ℂ) : Pt :=
  (Circle.exp (2 * Real.pi * squeeze w.re), Circle.exp (2 * Real.pi * squeeze w.im))

/-- The tube about the circle over the puncture. -/
def axisTube [NeZero m] (p : Circle × ℂ) : MappingTorusB (monodromyHomeomorph m e) :=
  sweepFun m e (smallPoint p.2, p.1)

/-- The circles in the mapping torus. -/
def bundleCores [NeZero m] : Set (MappingTorusB (monodromyHomeomorph m e)) :=
  ringImages m e ∪ range fun t : Circle => axisTube m e (t, 0)

theorem smallPoint_zero : smallPoint 0 = 1 := by simp [smallPoint, squeeze]

theorem exp_squeeze_ne (x : ℝ) :
    Circle.exp (2 * Real.pi * squeeze x) ≠ Circle.exp Real.pi := fun h => by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨a, b⟩ := abs_lt.1 (abs_squeeze_lt x)
  have hd : squeeze x = 1 / 2 + n :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linear_combination hn)
  have h1 : (-1 : ℝ) < n := by linarith
  have h2 : (n : ℝ) < 0 := by linarith
  have : (-1 : ℤ) < n := by exact_mod_cast h1
  have : n < (0 : ℤ) := by exact_mod_cast h2
  omega

theorem smallPoint_notMem_ringCircles (w : ℂ) (t : Circle) :
    (smallPoint w, t) ∈ (ringCircles m)ᶜ := by
  rintro ⟨k, hc, -⟩
  unfold cross at hc
  split_ifs at hc
  exacts [exp_squeeze_ne _ hc, exp_squeeze_ne _ hc]

theorem isOpenEmbedding_smallPoint : IsOpenEmbedding smallPoint := by
  have hexp : IsOpenEmbedding fun x : ℝ => Circle.exp (2 * Real.pi * squeeze x) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (by
      have := isOpenEmbedding_squeeze.continuous; fun_prop) ?_
      (Circle.isCoveringMap_exp.isOpenMap.comp
        ((Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap.comp
          isOpenEmbedding_squeeze.isOpenMap))
    intro x y h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    obtain ⟨a, b⟩ := abs_lt.1 (abs_squeeze_lt x)
    obtain ⟨c, d⟩ := abs_lt.1 (abs_squeeze_lt y)
    have hd : squeeze x - squeeze y = n :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linear_combination hn)
    obtain rfl : n = 0 := by
      have h1 : (-1 : ℝ) < n := by linarith
      have h2 : (n : ℝ) < 1 := by linarith
      have : (-1 : ℤ) < n := by exact_mod_cast h1
      have : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [Int.cast_zero, sub_eq_zero] at hd
    exact isOpenEmbedding_squeeze.injective hd
  have key : smallPoint = Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * squeeze x))
      (fun x : ℝ => Circle.exp (2 * Real.pi * squeeze x)) ∘
      Complex.equivRealProdCLM.toHomeomorph := by
    funext w
    simp [smallPoint]
  rw [key]
  exact (hexp.prodMap hexp).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

variable [NeZero m] {e}

/-- The shears as an open embedding of the torus times the circle less the rings. -/
theorem isOpenEmbedding_sweepFun (he : Function.Periodic e (2 * m)) :
    IsOpenEmbedding ((ringCircles m)ᶜ.domRestrict (sweepFun m e)) :=
  have key : (ringCircles m)ᶜ.domRestrict (sweepFun m e) =
      Subtype.val ∘ sweepHomeomorph m he := funext fun x => by
    simp only [sweepHomeomorph, Function.comp_apply, Set.domRestrict_apply]
    rfl
  key ▸ (isClosed_ringImages m e).isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (sweepHomeomorph m he).isOpenEmbedding

theorem isOpenEmbedding_axisTube (he : Function.Periodic e (2 * m)) :
    IsOpenEmbedding (axisTube m e) := by
  let j : Circle × ℂ → ↥(ringCircles m)ᶜ :=
    fun p => ⟨(smallPoint p.2, p.1), smallPoint_notMem_ringCircles m _ _⟩
  have hj : IsOpenEmbedding fun p : Circle × ℂ => (smallPoint p.2, p.1) := by
    have key : (fun p : Circle × ℂ => (smallPoint p.2, p.1)) =
        Prod.map smallPoint id ∘ Homeomorph.prodComm Circle ℂ := funext fun p => by
      simp [Prod.map]
    rw [key]
    exact (isOpenEmbedding_smallPoint.prodMap IsOpenEmbedding.id).comp
      (Homeomorph.prodComm Circle ℂ).isOpenEmbedding
  have hclosed : IsOpen (ringCircles m)ᶜ := by
    have : (ringCircles m)ᶜ = heightPoint '' (heightPoint ⁻¹' (ringCircles m)ᶜ) :=
      (image_preimage_eq _ heightPoint_surjective).symm
    rw [this]
    refine isOpenMap_heightPoint _ ?_
    have hoff : IsOpen (offRings : Set (Pt × ℝ)) := by
      rw [← isClosed_compl_iff]
      have e' : (offRings : Set (Pt × ℝ))ᶜ = ⋃ k : ℤ, {x : Pt × ℝ | x.2 = k ∧
          cross k x.1 = Circle.exp Real.pi} := by
        ext x
        simp [offRings]
      rw [e']
      refine LocallyFinite.isClosed_iUnion ?_ fun k =>
        (isClosed_eq continuous_snd continuous_const).inter
          (isClosed_eq ((continuous_cross k).comp continuous_fst) continuous_const)
      refine (locallyFinite_bands.preimage_continuous continuous_snd).subset fun k x hx => ?_
      show x.2 ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)
      rw [hx.1]
      constructor <;> linarith
    have h : heightPoint ⁻¹' (ringCircles m)ᶜ =
        (fun x : Pt × ℝ => (x.1, 2 * (m : ℝ) * x.2)) ⁻¹' offRings :=
      Set.ext fun x => heightPoint_mem_compl_iff m x
    rw [h]
    exact hoff.preimage (by fun_prop)
  have hj' : IsOpenEmbedding j :=
    (IsOpenEmbedding.of_comp_iff _ hclosed.isOpenEmbedding_subtypeVal).1 hj
  have key : axisTube m e = (ringCircles m)ᶜ.domRestrict (sweepFun m e) ∘ j := funext fun p => by
    simp only [axisTube, Function.comp_apply, Set.domRestrict_apply, j]
  rw [key]
  exact (isOpenEmbedding_sweepFun m he).comp hj'

theorem toBundle_eq {q : SphereThree} (hq : planePoint q ∈ (SeifertHandle.liftCurves m)ᶜ) :
    toBundle m e q =
      sweepFun m e (productEmbedding (SeifertHandle.liftExterior m ⟨planePoint q, hq⟩)) :=
  dif_pos hq

/-- The identification is an open embedding of the complement. -/
theorem isOpenEmbedding_toBundle (he : Function.Periodic e (2 * m)) :
    IsOpenEmbedding ((necklaceSet m)ᶜ.domRestrict (toBundle m e)) := by
  have hcurves : IsOpen (SeifertHandle.liftCurves m)ᶜ := by
    refine ((?_ : IsClosed SeifertHandle.curves).preimage
      (SeifertHandle.continuous_coverMap m)).isOpen_compl
    rw [SeifertHandle.curves]
    exact isClosed_iUnion_of_finite fun i => (isCompact_range
      ((SeifertHandle.continuous_tube i).comp (by fun_prop))).isClosed
  let a : ↥(necklaceSet m)ᶜ → ↥(SeifertHandle.liftCurves m)ᶜ := fun q =>
    ⟨planeHomeomorph ⟨q, ((mem_compl_necklaceSet_iff m q).1 q.2).1⟩,
      ((mem_compl_necklaceSet_iff m q).1 q.2).2⟩
  have hopen : IsOpen (necklaceSet m)ᶜ := by
    have : (necklaceSet m)ᶜ = Subtype.val '' (planeHomeomorph ⁻¹' (SeifertHandle.liftCurves m)ᶜ) :=
      Set.ext fun q => (mem_compl_necklaceSet_iff m q).trans
        ⟨fun h => ⟨⟨q, h.1⟩, h.2, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩⟩
    rw [this]
    exact isOpen_offCircle.isOpenEmbedding_subtypeVal.isOpenMap _
      (hcurves.preimage planeHomeomorph.continuous)
  have ha : IsOpenEmbedding a := by
    refine (IsOpenEmbedding.of_comp_iff _ hcurves.isOpenEmbedding_subtypeVal).1 ?_
    refine planeHomeomorph.isOpenEmbedding.comp (f := fun q : ↥(necklaceSet m)ᶜ =>
      (⟨q, ((mem_compl_necklaceSet_iff m q).1 q.2).1⟩ : ↥offCircle)) ?_
    exact (IsOpenEmbedding.of_comp_iff _ isOpen_offCircle.isOpenEmbedding_subtypeVal).1
      hopen.isOpenEmbedding_subtypeVal
  let b : ↥(SeifertHandle.liftCores m)ᶜ → ↥(ringCircles m)ᶜ := fun p =>
    ⟨productEmbedding p, fun h => p.2 ((mem_liftCores_iff_ringCircles m _).2 h)⟩
  have hb : IsOpenEmbedding b := by
    have hcores : IsOpen (SeifertHandle.liftCores m)ᶜ := by
      refine ((?_ : IsClosed SeifertHandle.cores).preimage
        (SeifertHandle.continuous_coverMap m)).isOpen_compl
      rw [SeifertHandle.cores]
      refine isClosed_iUnion_of_finite fun i => (isCompact_range ?_).isClosed
      have h0 : Continuous SeifertHandle.firstCore :=
        ((continuous_const.prodMk continuous_id).subtype_mk _).prodMk continuous_const
      fin_cases i
      · exact h0
      · refine Continuous.comp (g := SeifertHandle.exchangeProduct) ?_ h0
        exact ((continuous_swap.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          _).prodMk (continuous_const.mul continuous_snd.inv)
    have h := isOpenEmbedding_productEmbedding.comp hcores.isOpenEmbedding_subtypeVal
    refine ⟨h.isEmbedding.codRestrict (ringCircles m)ᶜ fun p => (b p).2, ?_⟩
    exact (by
        rw [show range b = Subtype.val ⁻¹' range (productEmbedding ∘ Subtype.val) from
          Set.ext fun x => ⟨fun ⟨p, e⟩ => ⟨p, congrArg Subtype.val e⟩,
            fun ⟨p, e⟩ => ⟨p, Subtype.ext e⟩⟩]
        exact h.isOpen_range.preimage continuous_subtype_val)
  have key : (necklaceSet m)ᶜ.domRestrict (toBundle m e) =
      (ringCircles m)ᶜ.domRestrict (sweepFun m e) ∘ b ∘ SeifertHandle.liftExterior m ∘ a :=
    funext fun q => toBundle_eq m ((mem_compl_necklaceSet_iff m q).1 q.2).2
  rw [key]
  exact (isOpenEmbedding_sweepFun m he).comp
    (hb.comp ((SeifertHandle.liftExterior m).isOpenEmbedding.comp ha))

/-- The identification reaches all points off the circles. -/
theorem image_toBundle (he : Function.Periodic e (2 * m)) :
    toBundle m e '' (necklaceSet m)ᶜ = (bundleCores m e)ᶜ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hoff, hc⟩ := (mem_compl_necklaceSet_iff m q).1 hq
    rw [toBundle_eq m hc]
    set p := SeifertHandle.liftExterior m ⟨planePoint q, hc⟩
    have hp : productEmbedding p ∈ (ringCircles m)ᶜ :=
      fun h => p.2 ((mem_liftCores_iff_ringCircles m _).2 h)
    rintro (h | ⟨t, ht⟩)
    · exact sweepFun_mem m he hp h
    · have ht' := injective_sweepFun m he ht
      exact (p : SeifertHandle.Product).1.2
        ((congrArg Prod.fst ht').symm.trans smallPoint_zero)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := exists_sweepFun_eq m he (fun h => hy (Or.inl h))
    have hne : x.1 ≠ 1 := fun h1 => hy (Or.inr ⟨x.2, by
      show sweepFun m e (smallPoint 0, x.2) = _
      rw [smallPoint_zero, ← h1]⟩)
    set p : ↥(SeifertHandle.liftCores m)ᶜ :=
      ⟨(⟨x.1, hne⟩, x.2), fun h => hx ((mem_liftCores_iff_ringCircles m _).1 h)⟩
    obtain ⟨c, hcp⟩ := (SeifertHandle.liftExterior m).surjective p
    have hmem : spherePoint c ∈ (necklaceSet m)ᶜ :=
      (mem_compl_necklaceSet_iff m _).2 ⟨spherePoint_mem _, by
        rw [planePoint_spherePoint]; exact c.2⟩
    refine ⟨_, hmem, ?_⟩
    have hc' : planePoint (spherePoint c) ∈ (SeifertHandle.liftCurves m)ᶜ :=
      ((mem_compl_necklaceSet_iff m _).1 hmem).2
    rw [toBundle_eq m hc',
      show (⟨planePoint (spherePoint c), hc'⟩ : ↥(SeifertHandle.liftCurves m)ᶜ) = c from
        Subtype.ext (planePoint_spherePoint c), hcp]
    rfl

/-- Near the puncture the identification is the identity of the coordinates. -/
theorem toBundle_far {u : ℂ} (hu : 1000 ≤ ‖u‖) (t : Circle) :
    spherePoint (u, t) ∈ (necklaceSet m)ᶜ ∧
      toBundle m e (spherePoint (u, t)) = sweepFun m e
        ((Circle.exp (Real.pi * (SeifertHandle.endInverse u).re),
          Circle.exp (Real.pi * (SeifertHandle.endInverse u).im)), t) := by
  have h4 : 4 ≤ ‖u‖ := by linarith
  set p := SeifertHandle.endInverse u
  have hp : p ≠ 0 := fun h => by
    have := SeifertHandle.endCoord_endInverse h4
    rw [show SeifertHandle.endInverse u = p from rfl, h] at this
    have h0 : SeifertHandle.endCoord 0 = 0 := by
      apply Complex.ext <;> simp [SeifertHandle.endCoord]
    rw [← this, h0, norm_zero] at hu
    linarith
  have hps : ‖p‖ < 1 / 100 := (SeifertHandle.norm_endInverse_le h4).trans_lt (by
    rw [div_lt_iff₀ (by linarith)]; linarith)
  obtain ⟨h, h', heq⟩ := SeifertHandle.liftExterior_endCoord m hp hps t
  have hu' : (SeifertHandle.endCoord p, t) = (u, t) := by
    rw [SeifertHandle.endCoord_endInverse h4]
  have hc : planePoint (spherePoint (u, t)) ∈ (SeifertHandle.liftCurves m)ᶜ := by
    rw [planePoint_spherePoint, ← hu']
    exact h
  refine ⟨(mem_compl_necklaceSet_iff m _).2 ⟨spherePoint_mem _, hc⟩, ?_⟩
  rw [toBundle_eq m hc, show (⟨planePoint (spherePoint (u, t)), hc⟩ :
    ↥(SeifertHandle.liftCurves m)ᶜ) = ⟨_, h⟩ from Subtype.ext (by
      exact (planePoint_spherePoint _).trans hu'.symm)]
  exact congrArg (sweepFun m e) (by rw [productEmbedding, heq])

end Canon.TorusNecklace

end
