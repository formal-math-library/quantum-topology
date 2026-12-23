import Canon.CyclicExpansion.Proofs.Existence.SectorValue
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.Threading.VerticalStack
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductFormula
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# The relation between fibres on the two sides of a strand

An annulus of a surface times the circle is a thickened torus, the height running across the
annulus from its left to its right. Beside anything outside it, a linear form on the skeins of
`X × S¹` is there a linear form on the skein algebra of the torus, so the product-to-sum formula
relates the windings of a strand in the middle to the colours of the fibres on its two sides.

## Main definitions

* `Canon.AnnulusBand`: an embedded open annulus with an oriented parameter.
* `Canon.AnnulusBand.box`: the thickened torus over an annulus.

## Main results

* `Canon.AnnulusBand.exists_boxForm`
* `Canon.strand_eq_phase`, `Canon.strand_eq_zero`: the winding relation.
-/

noncomputable section

open Set Filter Function Topology Polynomial Module
open scoped Manifold ContDiff Real

namespace Canon

open Skein.Torus (planeManifoldOrientation angleMap angleCover)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- An embedded open annulus of the surface with an oriented parameter from the plane, of period
one in the first variable. -/
structure AnnulusBand (o : ManifoldOrientation (𝓡 2) X) where
  /-- The parameter. -/
  toFun : ℝ × ℝ → X
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ toFun
  periodic : ∀ s, Periodic (fun t => toFun (t, s)) 1
  injective : ∀ p q : ℝ × ℝ, toFun p = toFun q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k
  positive : IsOrientationPreserving planeManifoldOrientation o toFun

namespace AnnulusBand

variable {o : ManifoldOrientation (𝓡 2) X} (B : AnnulusBand o)

/-- The points of the annulus at distance at most one half from its middle. -/
def core : Set X := B.toFun '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))

theorem isCompact_core : IsCompact B.core :=
  (isCompact_Icc.prod isCompact_Icc).image B.smooth.continuous

theorem apply_mem_core (t : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    B.toFun (t, s) ∈ B.core := by
  refine ⟨(Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hs⟩, ?_⟩
  rw [show Int.fract t = t - (⌊t⌋ : ℤ) * (1 : ℝ) by rw [mul_one]; rfl]
  exact (B.periodic s).sub_int_mul_eq ⌊t⌋

/-- The thickened torus over the annulus: the longitude runs along the annulus, the meridian round
the circle and the height across the annulus, downwards. -/
def box (p : Torus × openUnitInterval) : X × Circle :=
  (B.toFun (Complex.arg p.1.1 / (2 * π), 1 / 2 - p.2), p.1.2)

theorem box_angleCover (q : (ℝ × ℝ) × openUnitInterval) :
    B.box (angleCover q) = (B.toFun (q.1.1 / (2 * π), 1 / 2 - q.2), Circle.exp q.1.2) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp q.1.1))
  change (B.toFun (Complex.arg (((1 : Circle) * Circle.exp q.1.1 : Circle) : ℂ) / (2 * π),
    1 / 2 - q.2), (1 : Circle) * Circle.exp q.1.2) = _
  rw [one_mul, one_mul, hk, add_div, mul_div_assoc, div_self (by positivity), mul_one]
  exact congrArg (fun x => (x, Circle.exp q.1.2))
    (((B.periodic _).int_mul k (q.1.1 / (2 * π))).symm.trans (by rw [mul_one])).symm

theorem surjective_angleCover : Surjective angleCover := fun p =>
  ⟨((Complex.arg p.1.1, Complex.arg p.1.2), p.2),
    Prod.ext (Prod.ext (by simp [angleCover, angleMap, Circle.exp_arg])
      (by simp [angleCover, angleMap, Circle.exp_arg])) rfl⟩

theorem box_injective : Injective B.box := by
  intro p q hpq
  obtain ⟨hs, k, hk⟩ := B.injective _ _ (congrArg Prod.fst hpq)
  refine Prod.ext (Prod.ext ?_ (congrArg Prod.snd hpq :)) (Subtype.ext (sub_right_injective hs))
  rw [← Circle.exp_arg p.1.1, ← Circle.exp_arg q.1.1]
  refine Circle.exp_eq_exp.2 ⟨-k, ?_⟩
  field_simp at hk
  push_cast
  linarith

theorem contMDiff_box :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ B.box := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_angleCover x
  have hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ angleCover (y.1, y.2) :=
    (isLocalDiffeomorph_of_bijective_mfderiv (Skein.Torus.contMDiff_angleMap 1)
      (fun v => (Skein.Torus.isOrientationPreserving_angleMap v).bijective) y.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) openUnitInterval ∞).isLocalDiffeomorph y.2)
  refine hl.contMDiffAt_comp_iff_o.1 ?_
  rw [show B.box ∘ angleCover = fun q : (ℝ × ℝ) × openUnitInterval =>
      (B.toFun (q.1.1 / (2 * π), 1 / 2 - q.2), Circle.exp q.1.2) from funext B.box_angleCover]
  refine ((B.smooth.comp ?_).prodMk (contMDiff_circleExp.comp
    (contDiff_snd.contMDiff.comp contMDiff_fst))).contMDiffAt
  exact ((contDiff_id.div_const _).contMDiff.comp (contDiff_fst.contMDiff.comp
    contMDiff_fst)).prodMk_space
      ((contDiff_const.sub contDiff_id).contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))

/-- The thickened torus over an annulus keeps the orientations. -/
theorem isOrientationPreserving_box :
    IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      (o.prod TQFT.circleOrientation) B.box := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_angleCover x
  let A : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.1.1 / (2 * π), 1 / 2 - q.2), q.1.2)
  have hA : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ A :=
    (((contDiff_id.div_const _).contMDiff.comp (contDiff_fst.contMDiff.comp
      contMDiff_fst)).prodMk_space ((contDiff_const.sub contDiff_id).contMDiff.comp
        contMDiff_snd)).prodMk (contDiff_snd.contMDiff.comp contMDiff_fst)
  have hG : B.box ∘ angleCover = Prod.map B.toFun Circle.exp ∘ A ∘
      Prod.map id (Subtype.val : openUnitInterval → ℝ) :=
    funext fun q => B.box_angleCover q
  refine PreservesOrientationAt.of_comp_right (f := angleCover) (x := y)
    (Skein.Torus.isOrientationPreserving_angleCover y) ?_
    (B.contMDiff_box.mdifferentiableAt (by simp))
    (Skein.Torus.contMDiff_angleCover.mdifferentiableAt (by simp))
  rw [hG]
  have hp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
      (Prod.map B.toFun Circle.exp) := B.smooth.prodMap contMDiff_circleExp
  have hv : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
      (Prod.map id (Subtype.val : openUnitInterval → ℝ) :
        (ℝ × ℝ) × openUnitInterval → (ℝ × ℝ) × ℝ) := contMDiff_id.prodMap contMDiff_subtype_val
  refine PreservesOrientationAt.comp
    ((B.positive.prodMap TQFT.isOrientationPreserving_circleExp
      (B.smooth.mdifferentiable (by simp)) (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp)))
        _) (PreservesOrientationAt.comp (o' := planeManifoldOrientation.prod
          ManifoldOrientation.real) ?_
      (((isOrientationPreserving_id planeManifoldOrientation).prodMap
        (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
          openUnitInterval) mdifferentiable_id
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))) y)
      (hA.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp)))
    (hp.mdifferentiableAt (by simp)) ((hA.comp hv).mdifferentiableAt (by simp))
  let D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    (((2 * π)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (-ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
  have hD : ∀ q, differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) A q = D := by
    intro q
    have hf : HasFDerivAt A D q := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := q)
      have h2 := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := q)
      have h3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := q)
      exact ((h1.mul_const (2 * π)⁻¹).prodMk (h2.const_sub (1 / 2))).prodMk h3
    have h := hf.hasMFDerivAt.mfderiv
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  change PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) A
      _).toLinearMap (prodOrientation Skein.Torus.planeOrientation realOrientation)
    (prodOrientation Skein.Torus.planeOrientation realOrientation)
  rw [hD, preservesOrientation_self_iff_det_pos]
  let b : Basis (Fin 3) ℝ ((ℝ × ℝ) × ℝ) :=
    ((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
  have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
  simp [LinearMap.toMatrix_apply, b, D, e0, e1, e2]
  exact Real.pi_pos

/-- The box at a fixed point of the torus is a segment across the annulus. -/
theorem box_angleMap (v : ℝ × ℝ) (h : openUnitInterval) :
    B.box (angleMap 1 v, h) = (B.toFun (v.1 / (2 * π), 1 / 2 - h), Circle.exp v.2) :=
  B.box_angleCover (v, h)

/-- A vertical vector is carried to a vector across the annulus. -/
theorem tangentMap_box_vertical (v : ℝ × ℝ) (h : openUnitInterval) (w : ℝ) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) B.box
      ((equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
        (⟨angleMap 1 v, 0⟩, ⟨h, w⟩)) =
      (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
        (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun ⟨(v.1 / (2 * π), 1 / 2 - h), ((0 : ℝ), -w)⟩,
          ⟨Circle.exp v.2, (0 : EuclideanSpace ℝ (Fin 1))⟩) := by
  refine Bundle.TotalSpace.ext (B.box_angleMap v h) (heq_of_eq ?_)
  change mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) B.box (angleMap 1 v, h)
    (0, w) = ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun (v.1 / (2 * π), 1 / 2 - h) ((0 : ℝ), -w),
      (0 : EuclideanSpace ℝ (Fin 1))) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  have hp : HasMFDerivAt 𝓘(ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (fun u : openUnitInterval => ((angleMap 1 v : Torus), u)) h
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const _ h).prodMk (hasMFDerivAt_id h)
  have hc := ((B.contMDiff_box.mdifferentiableAt (by simp)).hasMFDerivAt (x := (angleMap 1 v, h))
    ).comp h hp
  have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h
      (ContinuousLinearMap.id ℝ ℝ) :=
    Skein.Torus.differential_height h ▸ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hl : HasFDerivAt (fun x : ℝ => (v.1 / (2 * π), 1 / 2 - x))
      ((0 : ℝ →L[ℝ] ℝ).prod (-ContinuousLinearMap.id ℝ ℝ)) (h : ℝ) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).const_sub _)
  have hd := (((B.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
    (x := (v.1 / (2 * π), 1 / 2 - (h : ℝ)))).comp h (hl.hasMFDerivAt.comp h hv)).prodMk
      (hasMFDerivAt_const (I' := 𝓡 1) (Circle.exp v.2) h)
  exact DFunLike.congr_fun (hasMFDerivAt_unique (hc.congr_of_eventuallyEq
    (.of_forall fun u => (B.box_angleMap v u).symm)) hd) w

variable [T2Space X] {A : ℂˣ}

omit [T2Space X] in
theorem range_box_subset : range B.box ⊆ B.core ×ˢ univ := by
  rintro _ ⟨p, rfl⟩
  exact ⟨B.apply_mem_core _ ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩, trivial⟩

/-- A skein of the thickened torus over the annulus beside a coloured link off it, evaluated. -/
def boxValue (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (K : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle))
    (hK : Disjoint K.image (B.core ×ˢ univ)) (R : Fin K.numComponents → ℂ[X])
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval))
    (P : Fin L.numComponents → ℂ[X]) : ℂ :=
  Ψ (SkeinModule.threadEach (o.prod TQFT.circleOrientation) A
    ((L.map B.contMDiff_box B.box_injective
      B.isOrientationPreserving_box.injective_mfderiv).union K
      (L.disjoint_image_map _ _ _ (hK.mono_right B.range_box_subset)))
    (Fin.append P R))

/-- Beside a coloured link off the annulus, a linear form gives one on the skein algebra of the
torus. -/
theorem exists_boxForm (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (K : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle))
    (hK : Disjoint K.image (B.core ×ˢ univ)) (R : Fin K.numComponents → ℂ[X]) :
    ∃ F : SkeinAlgebra Skein.Torus.orientation ℂ A →ₗ[ℂ] ℂ,
      ∀ (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval))
        (P : Fin L.numComponents → ℂ[X]),
        F (SkeinModule.threadEach (Skein.thickeningOrientation Skein.Torus.orientation) A L P) =
          B.boxValue Ψ K hK R L P := by
  let V : TopologicalSpace.Opens (X × Circle) :=
    ⟨(B.core ×ˢ univ)ᶜ, (B.isCompact_core.isClosed.prod isClosed_univ).isOpen_compl⟩
  have hVo := (o.prod TQFT.circleOrientation).isOrientationPreserving_restrict V
  obtain ⟨K₀, rfl⟩ := FramedLink.exists_map_eq (f := (Subtype.val : V → X × Circle))
    contMDiff_subtype_val Subtype.val_injective (ManifoldOrientation.bijective_differential_val V) K
    (by rw [Subtype.range_coe]; exact fun q hq => hK.notMem_of_mem_left hq)
  have hd : Disjoint (range B.box) (range (Subtype.val : V → X × Circle)) := by
    rw [Subtype.range_coe]
    exact (disjoint_compl_right (a := B.core ×ˢ (univ : Set Circle))).mono_left B.range_box_subset
  refine ⟨Ψ ∘ₗ (SkeinModule.union₂ ℂ A B.contMDiff_box B.box_injective
    B.isOrientationPreserving_box contMDiff_subtype_val Subtype.val_injective hVo hd).flip
      (SkeinModule.threadEach ((o.prod TQFT.circleOrientation).restrict V) A K₀ R),
    fun L P => ?_⟩
  exact congrArg Ψ (SkeinModule.threadEach_union_map L K₀ P R B.contMDiff_box B.box_injective
    B.isOrientationPreserving_box contMDiff_subtype_val Subtype.val_injective hVo hd _).symm

end AnnulusBand

/-- Meridians at descending heights over one point of the thickened torus. -/
abbrev meridianStack {n : ℕ} {h : Fin n → openUnitInterval} (hh : StrictAnti h) :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  ⟨n, fun j => (Skein.Torus.curve 1 0 1 isCoprime_one_right).verticalBand (h j) 1,
    isFramedLinkBand_verticalBand _ _ _ (fun _ => one_pos) fun _ _ hij => Or.inr (hh hij)⟩

/-- The heights of the fibres beside a strand, the first being on the right. -/
def strandHeights : Fin 3 → openUnitInterval :=
  ![⟨3 / 4, by norm_num, by norm_num⟩, middleHeight, ⟨1 / 4, by norm_num, by norm_num⟩]

theorem strictAnti_strandHeights : StrictAnti strandHeights :=
  Fin.strictAnti_iff_succ_lt.2 fun i => by
    change ((strandHeights i.succ : ℝ) < strandHeights i.castSucc)
    fin_cases i <;> simp [strandHeights, middleHeight] <;> norm_num

/-- The curve winding `b` times along the longitude between two meridians. -/
def strandCurves (b : ℤ) : Fin 3 → SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus :=
  ![Skein.Torus.curve 1 0 1 isCoprime_one_right, Skein.Torus.curve 1 1 b isCoprime_one_left,
    Skein.Torus.curve 1 0 1 isCoprime_one_right]

/-- A strand winding `b` times between fibres on its two sides, in the thickened torus. -/
abbrev strandStack (b : ℤ) :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  ⟨3, fun j => (strandCurves b j).verticalBand (strandHeights j) 1,
    isFramedLinkBand_verticalBand _ _ _ (fun _ => one_pos) fun _ _ hij =>
      Or.inr (strictAnti_strandHeights hij)⟩

variable [T2Space X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ} {r : ℕ}
  {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ} (B : AnnulusBand o)
  {K : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hK : Disjoint K.image (B.core ×ˢ univ))
  (R : Fin K.numComponents → ℂ[X])

open Skein.Torus (threaded)

omit [T2Space X] in
theorem threadEach_meridianStack {n : ℕ} {h : Fin n → openUnitInterval} (hh : StrictAnti h)
    (P : Fin n → ℂ[X]) :
    (show SkeinAlgebra Skein.Torus.orientation ℂ A from SkeinModule.threadEach
      (Skein.thickeningOrientation Skein.Torus.orientation) A (meridianStack hh) P) =
        aeval (threaded A 0 1) (∏ j, P j) := by
  refine (SkeinAlgebra.threadEach_verticalBand _ (L := meridianStack hh) (Equiv.refl _) hh
    (w := fun _ => 1) (fun _ => one_pos) (fun _ => rfl) P).trans ?_
  rw [Skein.Torus.threaded_of_isCoprime A 0 1 isCoprime_one_right, ← Fin.prod_ofFn, map_list_prod,
    List.map_ofFn]
  rfl

/-- Fibres across an annulus without a strand only see the product of their polynomials. -/
theorem boxValue_meridianStack_congr {n n' : ℕ} {h : Fin n → openUnitInterval}
    {h' : Fin n' → openUnitInterval} (hh : StrictAnti h) (hh' : StrictAnti h')
    {P : Fin n → ℂ[X]} {P' : Fin n' → ℂ[X]} (hP : ∏ j, P j = ∏ j, P' j) :
    B.boxValue Ψ K hK R (meridianStack hh) P = B.boxValue Ψ K hK R (meridianStack hh') P' := by
  obtain ⟨F, hF⟩ := B.exists_boxForm Ψ K hK R
  rw [← hF, ← hF]
  exact congrArg F ((threadEach_meridianStack hh P).trans
    ((congrArg _ hP).trans (threadEach_meridianStack hh' P').symm))

omit [T2Space X] in
theorem threadEach_strandStack (b : ℤ) (P Q : ℂ[X]) :
    (show SkeinAlgebra Skein.Torus.orientation ℂ A from SkeinModule.threadEach
      (Skein.thickeningOrientation Skein.Torus.orientation) A (strandStack b)
        (![P, Polynomial.X, Q] : Fin 3 → ℂ[X])) =
      aeval (threaded A 0 1) P * threaded A 1 b * aeval (threaded A 0 1) Q := by
  refine (SkeinAlgebra.threadEach_verticalBand (strandCurves b) (L := strandStack b)
    (Equiv.refl _) strictAnti_strandHeights (w := fun _ => 1) (fun _ => one_pos) (fun _ => rfl)
    ![P, Polynomial.X, Q]).trans ?_
  simp [strandCurves, List.ofFn_succ, mul_assoc,
    ← Skein.Torus.threaded_of_isCoprime A 0 1 isCoprime_one_right,
    ← Skein.Torus.threaded_of_isCoprime A 1 b isCoprime_one_left]

section Relation

variable (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
include hA hr hΨ

/-- The winding relation between the colours `l` on the left and `s` on the right. -/
theorem strand_step (b : ℤ) {l s : ℤ} :
    ((A : ℂ) * colourEigen A l - (↑A⁻¹ : ℂ) * colourEigen A s) *
        B.boxValue Ψ K hK R (strandStack b)
          (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) =
      ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) * B.boxValue Ψ K hK R (strandStack (b + 1))
          (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) ∧
    ((A : ℂ) * colourEigen A s - (↑A⁻¹ : ℂ) * colourEigen A l) *
        B.boxValue Ψ K hK R (strandStack b)
          (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) =
      ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) * B.boxValue Ψ K hK R (strandStack (b - 1))
          (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) := by
  obtain ⟨F, hF⟩ := B.exists_boxForm Ψ K hK R
  set z := threaded A 0 1
  set k := threaded A 1 b
  set p := colourIdempotent A r s
  set q := colourIdempotent A r l
  have hW : ∀ c P Q, B.boxValue Ψ K hK R (strandStack c)
      (![P, Polynomial.X, Q] : Fin 3 → ℂ[X]) = F (aeval z P * threaded A 1 c * aeval z Q) :=
    fun c P Q => (hF _ _).symm.trans (congrArg F (threadEach_strandStack c P Q))
  have hdvd : ∀ t, Chebyshev.S ℂ ((r : ℤ) - 1) ∣
      Polynomial.X * colourIdempotent A r t - C (colourEigen A t) * colourIdempotent A r t :=
    fun t => chebyshevS_dvd_of_eval_colourEigen hA hr fun u hu => by
      rw [eval_sub, eval_mul, eval_mul, eval_X, eval_C, eval_colourIdempotent hA t hu]
      split_ifs with h <;> simp [h]
  have hWc : ∀ {P P' Q Q' : ℂ[X]}, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P - P' →
      Chebyshev.S ℂ ((r : ℤ) - 1) ∣ Q - Q' →
      F (aeval z P * k * aeval z Q) = F (aeval z P' * k * aeval z Q') := fun hP hQ => by
    rw [← hW, ← hW]
    refine hΨ.congr _ fun c => ?_
    induction c using Fin.addCases with
    | left c =>
      erw [Fin.append_left, Fin.append_left]
      change Fin 3 at c
      fin_cases c
      exacts [hP, by simp, hQ]
    | right c => erw [Fin.append_right, Fin.append_right]; simp
  have h1 : F (aeval z p * (k * z) * aeval z q) =
      colourEigen A l * F (aeval z p * k * aeval z q) := by
    rw [show aeval z p * (k * z) * aeval z q = aeval z p * k * aeval z (Polynomial.X * q) by
      rw [map_mul, aeval_X]; simp only [mul_assoc],
      hWc (by simp : _ ∣ p - p) (hdvd l), ← smul_eq_C_mul, map_smul, mul_smul_comm,
      map_smul, smul_eq_mul]
  have h2 : F (aeval z p * (z * k) * aeval z q) =
      colourEigen A s * F (aeval z p * k * aeval z q) := by
    rw [show aeval z p * (z * k) * aeval z q = aeval z (Polynomial.X * p) * k * aeval z q by
      rw [mul_comm Polynomial.X p, map_mul, aeval_X]; simp only [mul_assoc],
      hWc (hdvd s) (by simp : _ ∣ q - q), ← smul_eq_C_mul, map_smul, smul_mul_assoc,
      smul_mul_assoc, map_smul, smul_eq_mul]
  have hkz : k * z = (A : ℂ) • threaded A 1 (b + 1) + (↑A⁻¹ : ℂ) • threaded A 1 (b - 1) := by
    rw [Skein.Torus.threaded_mul_threaded]
    simp
  have hzk : z * k = (↑A⁻¹ : ℂ) • threaded A 1 (b + 1) + (A : ℂ) • threaded A 1 (b - 1) := by
    rw [Skein.Torus.threaded_mul_threaded, ← Skein.Torus.threaded_neg A (0 - 1) (1 - b)]
    simp [add_comm b 1]
  simp only [hkz, hzk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_smul,
    smul_eq_mul] at h1 h2
  rw [hW, hW, hW]
  exact ⟨by linear_combination -(A : ℂ) * h1 + (↑A⁻¹ : ℂ) * h2,
    by linear_combination -(A : ℂ) * h2 + (↑A⁻¹ : ℂ) * h1⟩

omit [T2Space X] hr hΨ in
theorem colourEigen_step (hr : 2 ≤ r) (l s : ℤ) :
    (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0 ∧
    ((l - s = 1 ∨ l - s = -1) →
      (A : ℂ) * colourEigen A l - (↑A⁻¹ : ℂ) * colourEigen A s =
        -((A ^ (l * l - s * s) : ℂˣ) : ℂ) * ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2)) ∧
    ((A : ℂ) * colourEigen A l - (↑A⁻¹ : ℂ) * colourEigen A s) *
        ((A : ℂ) * colourEigen A s - (↑A⁻¹ : ℂ) * colourEigen A l) -
      ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) ^ 2 =
        -((colourEigen A l - colourEigen A (s + 1)) *
          (colourEigen A l - colourEigen A (s - 1))) := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have hx : ((A : ℂ) ^ (2 * s)) ≠ 0 := zpow_ne_zero _ ha
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have h4 : (A : ℂ) ^ 4 = 1 := by
      rw [sub_eq_zero, Units.val_inv_eq_inv_val, inv_pow, ← mul_eq_one_iff_eq_inv₀ (by simp)] at h
      rw [← h]; ring
    have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 4).1 h4)
    omega
  · have e : ∀ {k m : ℤ}, l - s = k → l * l - s * s = m →
        (A : ℂ) ^ (2 * l) = (A : ℂ) ^ (2 * k) * (A : ℂ) ^ (2 * s) := fun hk _ => by
      rw [← zpow_add₀ ha, ← hk]; ring_nf
    rcases h with h | h <;>
    · simp only [colourEigen, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg,
        e h rfl]
      rw [show l * l - s * s = (l - s) * (2 * s + (l - s)) by ring, h]
      simp only [one_mul, mul_one, neg_one_mul, mul_neg, neg_add, neg_neg, zpow_add₀ ha, zpow_neg,
        zpow_ofNat]
      field_simp
      ring
  · have e1 : (A : ℂ) ^ (2 * (s + 1)) = (A : ℂ) ^ 2 * (A : ℂ) ^ (2 * s) := by
      rw [← zpow_natCast, ← zpow_add₀ ha]; ring_nf
    have e2 : (A : ℂ) ^ (2 * (s - 1)) = ((A : ℂ) ^ 2)⁻¹ * (A : ℂ) ^ (2 * s) := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ ha]; ring_nf
    have hy : ((A : ℂ) ^ (2 * l)) ≠ 0 := zpow_ne_zero _ ha
    simp only [colourEigen, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg, e1, e2]
    field_simp
    ring

/-- Between colours differing by one a winding is a phase. -/
theorem strand_eq_phase {l s : ℤ} (hr2 : 2 ≤ r) (h : l - s = 1 ∨ l - s = -1) (b : ℤ) :
    B.boxValue Ψ K hK R (strandStack b)
        (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) =
      windingPhase A b l s * B.boxValue Ψ K hK R (strandStack 0)
        (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) := by
  obtain ⟨hD, hP, -⟩ := colourEigen_step hA hr2 l s
  set W : ℤ → ℂ := fun b => B.boxValue Ψ K hK R (strandStack b)
        (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X])
  set u : ℂˣ := -1 * A ^ (l * l - s * s) with hu
  have hstep : ∀ b, W (b + 1) = (u : ℂ) * W b := fun b => by
    have h1 := (strand_step B hK R hA hr hΨ b (l := l) (s := s)).1
    rw [hP h] at h1
    exact mul_left_cancel₀ hD (by
      rw [hu, Units.val_mul, Units.val_neg, Units.val_one]; linear_combination -h1)
  clear_value u
  have hpow : ∀ b : ℤ, W b = ((u ^ b : ℂˣ) : ℂ) * W 0 := fun b => by
    induction b using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hstep, ih, zpow_add_one, Units.val_mul]; ring
    | pred n ih =>
      have := hstep (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih, ← sub_add_cancel (-(n : ℤ)) 1, zpow_add_one, Units.val_mul,
        sub_add_cancel] at this
      exact mul_left_cancel₀ u.ne_zero (by linear_combination -this)
  change W b = _ * W 0
  rw [hpow b, windingPhase, hu, mul_zpow, ← zpow_mul, mul_comm (l * l - s * s) b]

/-- Between colours not differing by one a strand vanishes. -/
theorem strand_eq_zero {l s : ℤ} (hl : l ∈ Ioo 0 (r : ℤ)) (hs : s ∈ Ioo 0 (r : ℤ))
    (h : l - s ≠ 1) (h' : l - s ≠ -1) (b : ℤ) :
    B.boxValue Ψ K hK R (strandStack b)
        (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X]) = 0 := by
  simp only [mem_Ioo] at hl hs
  obtain ⟨-, -, hPQ⟩ := colourEigen_step hA (by omega) l s
  obtain ⟨h1, -⟩ := strand_step B hK R hA hr hΨ b (l := l) (s := s)
  obtain ⟨-, h2⟩ := strand_step B hK R hA hr hΨ (b + 1) (l := l) (s := s)
  rw [add_sub_cancel_right] at h2
  set W := B.boxValue Ψ K hK R (strandStack b)
        (![colourIdempotent A r s, Polynomial.X, colourIdempotent A r l] : Fin 3 → ℂ[X])
  have hne : ∀ u : ℤ, 0 ≤ u → u ≤ r → l ≠ u → colourEigen A l - colourEigen A u ≠ 0 :=
    fun u h0 h1 h2 h3 => h2 (injOn_colourEigen hA ⟨by omega, by omega⟩ ⟨h0, h1⟩
      (sub_eq_zero.1 h3))
  refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero
    (hne (s + 1) (by omega) (by omega) (by omega)) (hne (s - 1) (by omega) (by omega) (by omega)))
  linear_combination -((A : ℂ) * colourEigen A s - (↑A⁻¹ : ℂ) * colourEigen A l) * h1 -
    ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) * h2 - W * hPQ.symm

end Relation

end Canon

end
