/-
The weights of the doubles of fillings of the standard surface.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Assembly
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.Double
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.MirrorBlock
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# The weights of doubles over the standard surface

The complement of a doubled link maps into the standard double by the gluing map, the longitudes
about the circles bounding the meridian discs of the belt tubes.  So fillings with half
presentations, glued one to the reverse of another, have as weight a difference of numbers of the
fillings plus the signature of the linking matrix of the doubled link.

## Main results

* `Canon.DoubleModel.HalfPresentation.weight_comp_reverse`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.DoubleModel

open Link (tubeCover)

variable {g : ℕ}

/-- The longitude of a squeezed tube about a cut circle goes to the edge of the meridian disc. -/
theorem meridianPoint_unitPoint {δ : ℝ} (hδ : 0 < δ) (i : Fin g) (t : ℝ) :
    HalfPresentation.meridianPoint δ i (unitPoint t) =
      cutPoint g (toSphereThree (cutTube g i (t, squeeze δ 1))) := by
  have hk : (0 : ℝ) < δ * (√2)⁻¹ := mul_pos hδ (inv_pos.2 (by positivity))
  rw [cutPoint, toSphereThree_cutTube, cutTurn.apply_symm_apply,
    squeeze_of_norm_eq_one hδ norm_one, mul_one, HalfPresentation.meridianPoint,
    squeeze_of_norm_eq_one hδ (show ‖unitPoint t‖ = 1 from Circle.norm_coe _)]
  show beltTube g i (Circle.exp (2 * Real.pi * -0), conj (((δ * (√2)⁻¹ : ℝ) : ℂ) * unitPoint t)) =
    doublePoint g (sphereTube g i (Circle.exp (2 * Real.pi * -t),
      conj (((δ * (√2)⁻¹ : ℝ) : ℂ))))
  rw [Complex.conj_ofReal, (isFramedSurgeryGluing_standardDouble g).gluing i _ _
    (Complex.ofReal_ne_zero.2 hk.ne')]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [exchangeCircles, Complex.arg_ofReal_of_nonneg hk.le]
    simp
  · simp only [exchangeCircles, map_mul, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hk]
    rw [unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]

/-- The meridian discs about the belt circles are continuous. -/
theorem continuous_meridianPoint (δ : ℝ) (i : Fin g) :
    Continuous (HalfPresentation.meridianPoint δ i) := by
  have h : Continuous fun w : ℂ => ((Circle.exp (2 * Real.pi * -0), conj (squeeze δ w)) :
      Circle × ℂ) :=
    continuous_const.prodMk (Complex.continuous_conj.comp
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous)
  exact (isOpenEmbedding_beltTube g i).continuous.comp h

/-- Off a link through the cut circles there are no circles of the sphere. -/
theorem cutTurn_mem_offCircles {T : Link} (hT : (cutCircles (cutAxis g)).toLink.image ⊆ T.image)
    {q : SphereThree} (hq : q ∉ T.sphereImage) : cutTurn q ∈ offCircles g := by
  have hc : tubeCores (fun i p => toSphereThree (cutTube g i p)) =
      (cutCircles (cutAxis g)).toLink.sphereImage :=
    (isOpenTubeFamily_cutTube g).tubeCores_toSphereThree
  rw [← compl_iUnion_coreCircle_sphereTube]
  intro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
  refine hq (image_mono hT (hc.subset (mem_iUnion.2 ⟨i, -((z : ℂ).arg / (2 * Real.pi)), ?_⟩)))
  show toSphereThree (cutTube g i (_, 0)) = q
  rw [toSphereThree_cutTube, ← cutTurn.symm_apply_apply q, ← hz]
  simp [tubeCover, turnTube, mul_div_cancel₀ _ (show (2 : ℝ) * Real.pi ≠ 0 by positivity),
    Circle.exp_arg]

/-- The gluing map is injective off the circles of the sphere. -/
theorem eq_of_cutPoint_eq {q : SphereThree} {v : EuclideanSpace ℝ (Fin 3)}
    (hq : cutTurn q ∈ offCircles g) (hv : cutTurn (toSphereThree v) ∈ offCircles g)
    (h : cutPoint g q = cutPoint g (toSphereThree v)) : q = toSphereThree v := by
  refine cutTurn.injective ?_
  show cutTurn q = cutTurn (toSphereThree v)
  rw [← toSphere_ofSphere hq, ← toSphere_ofSphere hv, ← bendMap_doublePoint g hq,
    ← bendMap_doublePoint g hv]
  exact congrArg (fun p => toSphere g (bendMap g p)) h

namespace HalfPresentation

variable {x y : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)}
  (P : HalfPresentation x) (Q : HalfPresentation y)

/-- A doubled link runs through the cut circles. -/
theorem image_cutCircles_subset :
    (cutCircles (cutAxis g)).toLink.image ⊆
      (doubledLink P.isHalfLink Q.isHalfLink).toLink.image := fun v hv => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
  exact mem_iUnion.2 ⟨P.circleIndex Q i, t, congrFun (P.doubledLink_circleIndex Q i).1 t⟩

/-- The gluing map on the complement of a doubled link. -/
def doubleMap : C(↥((doubledLink P.isHalfLink Q.isHalfLink).toLink.sphereImage)ᶜ,
    (standardDouble g).carrier) :=
  ⟨fun q => cutPoint g q.1, continuous_iff_continuousAt.2 fun q =>
    ((contMDiffAt_doublePoint g
      (cutTurn_mem_offCircles (image_cutCircles_subset P Q) q.2)).continuousAt.comp
        cutTurn.continuous.continuousAt).comp continuous_subtype_val.continuousAt⟩

/-- The map misses the inner cores in the first copy. -/
theorem doubleMap_ne_upperCopy (q) (j : Fin P.link.numComponents) (z : Circle) :
    P.doubleMap Q q ≠ upperCopy g (P.innerTube j (z, 0)) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
    ⟨_, congrArg Prod.fst (Link.tubeCover_arg z 0)⟩
  intro e
  replace e : cutPoint g q.1 = cutPoint g (toSphereThree (P.tube j (t, 0))) :=
    e.trans (P.cutPoint_tube j (t, 0)).symm
  refine q.2 ⟨P.tube j (t, 0), mem_iUnion.2 ⟨P.upperIndex Q j, t, ?_⟩,
    (eq_of_cutPoint_eq (cutTurn_mem_offCircles (image_cutCircles_subset P Q) q.2)
      (P.mem_offCircles _ _) e).symm⟩
  rw [(P.doubledLink_upperIndex Q j).1]
  exact (P.tubes.core j t).symm

/-- The map misses the inner cores in the second copy. -/
theorem doubleMap_ne_lowerCopy (q) (j : Fin Q.link.numComponents) (z : Circle) :
    P.doubleMap Q q ≠ lowerCopy g (Q.innerTube j (z, 0)) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
    ⟨_, congrArg Prod.fst (Link.tubeCover_arg z 0)⟩
  intro e
  obtain ⟨hoff, hcut⟩ := Q.cutPoint_mirrorTube j (-t, 0)
  rw [neg_neg] at hcut
  replace e : cutPoint g q.1 = cutPoint g (toSphereThree (Q.mirrorTube j (-t, 0))) :=
    e.trans hcut.symm
  refine q.2 ⟨Q.mirrorTube j (-t, 0), mem_iUnion.2 ⟨P.lowerIndex Q j, -t, ?_⟩,
    (eq_of_cutPoint_eq (cutTurn_mem_offCircles (image_cutCircles_subset P Q) q.2) hoff e).symm⟩
  rw [(P.doubledLink_lowerIndex Q j).1]
  exact (Q.isOpenTubeFamily_mirrorTube.core j (-t)).symm

/-- About a component of the first half the map is the inner tube in the first copy. -/
theorem doubleMap_upperIndex (δ₂ δ : ℝ) (j : Fin P.link.numComponents) (p : ℝ × ℂ) {q}
    (hq : (q : ↥((doubledLink P.isHalfLink Q.isHalfLink).toLink.sphereImage)ᶜ).1 =
      toSphereThree (P.doubledTube Q δ₂ δ (P.upperIndex Q j) p)) :
    P.doubleMap Q q = upperCopy g (P.innerTube j (tubeCover (p.1, squeeze δ p.2))) := by
  show cutPoint g q.1 = _
  rw [hq, P.doubledTube_upperIndex]
  exact P.cutPoint_tube j _

/-- About a component of the second half the map is the inner tube in the second copy, run
backwards. -/
theorem doubleMap_lowerIndex (δ₂ δ : ℝ) (j : Fin Q.link.numComponents) (t : ℝ) {q}
    (hq : (q : ↥((doubledLink P.isHalfLink Q.isHalfLink).toLink.sphereImage)ᶜ).1 =
      toSphereThree (P.doubledTube Q δ₂ δ (P.lowerIndex Q j) (t, 1))) :
    ∃ z : Circle, conj (unitPoint t) = z ∧
      P.doubleMap Q q = lowerCopy g (Q.innerTube j (z, squeeze δ 1)) := by
  refine ⟨Circle.exp (2 * Real.pi * -t), ?_, ?_⟩
  · rw [unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]
  · show cutPoint g q.1 = _
    rw [hq, P.doubledTube_lowerIndex]
    exact (Q.cutPoint_mirrorTube j _).2

/-- About a cut circle the map is the edge of a meridian disc. -/
theorem doubleMap_circleIndex {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (δ : ℝ) (c : Fin g) (t : ℝ) {q}
    (hq : (q : ↥((doubledLink P.isHalfLink Q.isHalfLink).toLink.sphereImage)ᶜ).1 =
      toSphereThree (P.doubledTube Q δ₂ δ (P.circleIndex Q c) (t, 1))) :
    meridianPoint δ₂ c (unitPoint t) = P.doubleMap Q q := by
  show meridianPoint δ₂ c (unitPoint t) = cutPoint g q.1
  rw [hq, P.doubledTube_circleIndex, meridianPoint_unitPoint hδ₂]

/-- The standard filling is surgery on itself along no tubes. -/
theorem isSurgeryAlong_elim0 :
    (standardFilling g).IsSurgeryAlong (standardFilling g)
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) id where
  gluing :=
    { link := ⟨fun i => i.elim0, fun i => i.elim0, inferInstance⟩
      newTube_isOpenEmbedding := fun i => i.elim0
      newTube_isLocalDiffeomorph := fun i => i.elim0
      newTube_disjoint := fun i => i.elim0
      contMDiffOn := contMDiff_id.contMDiffOn
      injOn := injective_id.injOn
      image_compl := by simp
      orientation := fun p _ => preservesOrientationAt_id p
      gluing := fun i => i.elim0
      nhds_le_map := fun p _ _ => le_of_eq Filter.map_id.symm }
  range_subset i := i.elim0
  range_newTube_subset i := i.elim0
  comp_inCollar _ := Filter.EventuallyEq.rfl
  comp_outCollar _ := Filter.EventuallyEq.rfl

/-- The standard filling presented by no tubes. -/
def standard (g : ℕ) : HalfPresentation (standardFilling g) where
  link := SurgeryExamples.emptyLink
  tube i := i.elim0
  innerTube i := i.elim0
  newTube i := i.elim0
  map := id
  surgery := isSurgeryAlong_elim0
  tubes :=
    { smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_bijective := fun i => i.elim0
      eq_imp := fun i => i.elim0
      core := fun i => i.elim0 }
  framing_eq i := i.elim0
  positive i := i.elim0
  pos i := i.elim0
  mem_offCircles i := i.elim0
  cutPoint_tube i := i.elim0

/-- The weight of a filling glued to the reverse of another is a difference of numbers of the
fillings plus the signature of the linking matrix of the doubled link. -/
theorem weight_comp_reverse
    {L : Submodule ℝ (RealFirstCohomology (boundarySurface g).carrier)}
    (hL : IsLagrangian (boundarySurface g).cupForm L)
    (X Y : WeightedBordism ExtendedSurface.empty ⟨boundarySurface g, L, hL⟩)
    (P : HalfPresentation X.bordism) (Q : HalfPresentation Y.bordism) :
    (X.comp Y.reverse).weight = X.reducedWeight P.surgery - Y.reducedWeight Q.surgery +
      IntegralForm.signature (doubledLink P.isHalfLink Q.isHalfLink).linkingMatrix := by
  obtain ⟨N, κ, hκ⟩ :=
    (X.bordism.comp Y.bordism.reverse).exists_closedOrientedManifold_diffeomorph
  obtain ⟨δ₂, δ, hδ₂, hδ, hT, hm, hm', -⟩ := P.exists_doubledGluing Q N κ hκ
  obtain ⟨N', κ', hκ'⟩ :=
    (Y.bordism.comp (standardFilling g).reverse).exists_closedOrientedManifold_diffeomorph
  obtain ⟨ε₂, ε, hε₂, hε, hT', hn, -, -⟩ := Q.exists_doubledGluing (standard g) N' κ' hκ'
  have : IsEmpty (Fin (standard g).link.numComponents) := ⟨fun i : Fin 0 => i.elim0⟩
  let e' : Fin g ⊕ Fin Q.link.numComponents ≃
      Fin (doubledLink Q.isHalfLink (standard g).isHalfLink).numComponents :=
    ((Equiv.sumEmpty (Fin g) (Fin (standard g).link.numComponents)).symm.sumCongr
      (Equiv.refl _)).trans (doubledEquiv Q.isHalfLink (standard g).isHalfLink)
  have hblock : ∀ a b, ((cutCircles (cutAxis g)).join Q.link Q.isHalfLink.apart).linkingMatrix
      (SpatialFramedLink.joinEquiv Q.isHalfLink.apart a)
      (SpatialFramedLink.joinEquiv Q.isHalfLink.apart b) =
      (doubledLink Q.isHalfLink (standard g).isHalfLink).linkingMatrix (e' a) (e' b) := by
    have hc : ∀ a, ((cutCircles (cutAxis g)).join Q.link Q.isHalfLink.apart).curve
          (SpatialFramedLink.joinEquiv Q.isHalfLink.apart a) =
            (doubledLink Q.isHalfLink (standard g).isHalfLink).curve (e' a) ∧
        ((cutCircles (cutAxis g)).join Q.link Q.isHalfLink.apart).framing
          (SpatialFramedLink.joinEquiv Q.isHalfLink.apart a) =
            (doubledLink Q.isHalfLink (standard g).isHalfLink).framing (e' a) := by
      rintro (i | j)
      · obtain ⟨h₁, h₂⟩ := Q.doubledLink_circleIndex (standard g) i
        exact ⟨(SpatialFramedLink.join_curve_left _ i).trans h₁.symm,
          (SpatialFramedLink.join_framing_left _ i).trans h₂.symm⟩
      · obtain ⟨h₁, h₂⟩ := Q.doubledLink_upperIndex (standard g) j
        exact ⟨(SpatialFramedLink.join_curve_right _ j).trans h₁.symm,
          (SpatialFramedLink.join_framing_right _ j).trans h₂.symm⟩
    exact fun a b => SpatialFramedLink.linkingMatrix_eq_of_curves
      ⟨fun h => congrArg _ (e'.injective h), fun h =>
        congrArg e' ((SpatialFramedLink.joinEquiv Q.isHalfLink.apart).injective h)⟩ (hc a).1 (hc b).1 (hc a).2
  refine X.weight_comp_reverse_eq_signature (doubledEquiv P.isHalfLink Q.isHalfLink) Y P.surgery
    Q.surgery hT (P.preservesOrientationAt_doubledTube Q hδ₂ hδ) (P.doubleMap Q)
    (P.doubleMap_ne_upperCopy Q) (P.doubleMap_ne_lowerCopy Q) hδ (fun j p q hq => ?_)
    (fun j => ⟨squeeze δ 1, fun e => one_ne_zero
        (squeeze_injective (e.trans (squeeze_zero δ).symm)),
      ⟨conj, Complex.continuous_conj⟩, fun t q hq => ?_⟩)
    (fun c => ⟨⟨meridianPoint δ₂ c, continuous_meridianPoint δ₂ c⟩,
      fun w j z => hm c w j z, fun w j z => hm' c w j z, fun t q hq => ?_⟩)
    e' hT' (Q.preservesOrientationAt_doubledTube (standard g) hε₂ hε)
    ⟨fun q => ⟨Q.doubleMap (standard g) q, fun hc => by
        obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
        exact Q.doubleMap_ne_upperCopy (standard g) q j z hz.symm⟩,
      (Q.doubleMap (standard g)).continuous.subtype_mk _⟩
    hε (fun j p q hq => ?_)
    (fun c => ⟨⟨fun w => ⟨meridianPoint ε₂ c w, fun hc => by
        obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
        exact hn c w j z hz.symm⟩,
      (continuous_meridianPoint ε₂ c).subtype_mk _⟩,
      fun t q hq => Subtype.ext ?_⟩)
    (fun c d => (hblock (.inl c) (.inl d)).symm.trans
      (linkingMatrix_cutCircles_join_inl Q.isHalfLink c d))
    (fun _ => 1) fun a b => ?_
  · exact P.doubleMap_upperIndex Q δ₂ δ j p hq
  · exact P.doubleMap_lowerIndex Q δ₂ δ j t hq
  · exact P.doubleMap_circleIndex Q hδ₂ δ c t hq
  · exact Q.doubleMap_upperIndex (standard g) ε₂ ε j p hq
  · exact Q.doubleMap_circleIndex (standard g) hε₂ ε c t hq
  · rw [Units.val_one, mul_one, neg_one_mul]
    exact (linkingMatrix_doubledEquiv_inl P.isHalfLink Q.isHalfLink a b).trans
      (congrArg Neg.neg (hblock a b))

end HalfPresentation

end Canon.DoubleModel

end
