/-
The piece of a bordism below a depth of its incoming collar.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.LineEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureEnds
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.IccCurve

/-!
# The piece below a depth of the incoming collar

An identity cylinder placed in the incoming collar of a bordism up to a depth is an embedded
region with the collar shifted by the depth as bicollar.  Its vertical ribbons become the lines
over the marks of the incoming end below that depth.

## Main results

* `FieldTheoryResults.RTDefect.exists_collarPiece`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open RibbonGraphB (outward)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}

/-- An increasing map of `[0, 1]` onto `[0, η]` which undoes the collar coordinate of cylinders at
both ends. -/
theorem exists_collarProfile {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ 0 = 0 ∧ φ 1 = η ∧
      ∃ a > (0 : ℝ), ∀ u ∈ Icc 0 a, φ (u / (1 + 2 * u)) = u ∧
        φ (1 - u / (1 + 2 * u)) = η - u := by
  set f : ℝ → ℝ := fun t => t / (1 - 2 * t)
  set g : ℝ → ℝ := fun t => η - f (1 - t)
  have hd : ∀ t, t < 1 / 2 → HasDerivAt f (1 / (1 - 2 * t) ^ 2) t := fun t ht => by
    refine ((hasDerivAt_id t).div (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 1)
      (by simp; linarith)).congr_deriv ?_
    simp
    ring
  have hf : ContDiffOn ℝ ∞ f (Ioo (-1) (1 / 2)) :=
    contDiffOn_id.div (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
      fun t ht => by simp; linarith [ht.2]
  have hd' : ∀ t, 1 / 2 < t → HasDerivAt g (1 / (1 - 2 * (1 - t)) ^ 2) t := fun t ht => by
    refine (((hd (1 - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub 1)).const_sub η
      ).congr_deriv ?_
    simp
  set a : ℝ := min (1 / 4) (η / 6)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha4 : a ≤ 1 / 4 := min_le_left _ _
  have hfa : f a < η / 2 := by
    show a / (1 - 2 * a) < η / 2
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [min_le_right (1 / 4 : ℝ) (η / 6)]
  obtain ⟨φ, hφ, hφd, hφ₀, hφ₁⟩ := Real.exists_increasing_join (f := f) (g := g) (p := -1)
    (q := 1 / 2) (p' := 1 / 2) (q' := 2) (a₀ := 0) (a := a) (b := 1 - a) (b₀ := 1) hf
    (fun t ht => by rw [(hd t ht.2).deriv]; have : 0 < 1 - 2 * t := by linarith [ht.2]
                    positivity)
    (contDiffOn_const.sub (hf.comp (contDiffOn_const.sub contDiffOn_id)
      fun t ht => ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩))
    (fun t ht => by rw [(hd' t ht.1).deriv]; have : 0 < 1 - 2 * (1 - t) := by linarith [ht.1]
                    positivity)
    (by norm_num) ha.le (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by show f a < η - f (1 - (1 - a)); rw [sub_sub_cancel]; linarith)
  refine ⟨φ, hφ, hφd, by simp [hφ₀ 0 ⟨le_rfl, ha.le⟩, f],
    by simp [hφ₁ 1 ⟨by linarith, le_rfl⟩, g, f], a, ha, fun u hu => ?_⟩
  have h1 : 0 < 1 + 2 * u := by linarith [hu.1]
  have h2 : u / (1 + 2 * u) ∈ Icc 0 a :=
    ⟨div_nonneg hu.1 h1.le, ((div_le_iff₀ h1).2 (by nlinarith [hu.1])).trans hu.2⟩
  have h3 : f (u / (1 + 2 * u)) = u := by
    show u / (1 + 2 * u) / (1 - 2 * (u / (1 + 2 * u))) = u
    have : 1 - 2 * (u / (1 + 2 * u)) = 1 / (1 + 2 * u) := by field_simp; ring
    rw [this, div_div_div_cancel_right₀ h1.ne', div_one]
  refine ⟨(hφ₀ _ h2).trans h3, (hφ₁ _ ⟨by linarith [h2.2], by linarith [h2.1]⟩).trans ?_⟩
  show η - f (1 - (1 - u / (1 + 2 * u))) = η - u
  rw [sub_sub_cancel, h3]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The marks of the incoming end continue their lines at every depth of the collar. -/
theorem isLineEnd_inCollar {η δ : ℝ} (i : Fin P.count) :
    IsLineEnd P P' V (fun p : ℝ × S.surface.carrier => V.inCollar (halfLineMk (η + p.1), p.2)) δ
      (P.mark true i) (.inl i) η 1 where
  line u _ := by rw [one_mul]; rfl
  frame := ⟨1, one_pos, 0, ⟨le_rfl, zero_le_one⟩, fun u _ => by
    rw [zero_mul, add_zero, mul_one, one_smul, one_mul]
    exact (mfderiv_comp_apply (g := fun y => V.inCollar (halfLineMk (η + u), y)) (f := P.annulus i)
      ((1 : Circle), (0 : ℝ))
      ((V.isLocalDiffeomorph_inCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((P.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp))
      ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))).symm⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The piece below a depth** of the incoming collar, with the lines over its marks. -/
theorem exists_collarPiece (P : CircleModel θ S) (P' : CircleModel θ S')
    (V : BordismB S.surface S'.surface) {η : ℝ} (hη : 0 < η) :
    ∃ (E : BordismB S.surface S.surface) (j : E.carrier → V.carrier) (δ : ℝ)
      (T : CobordismGraph (S := P.marked true) (S' := P.marked true) E),
      IsEmbeddedRegion V E j (fun p => V.inCollar (halfLineMk (η + p.1), p.2)) δ ∧
      (∃ e : ℝ, 0 < e ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < e →
        j (E.inCollar p) = V.inCollar p) ∧
      range j = V.inCollar '' {p | halfLineCoord p.1 ≤ η} ∧
      (T.figure.map j).2 = ∅ ∧ (T.figure.map j).1 =
        ⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P P' V (.inl i)) (endFrame P P' V (.inl i))
          (P.algebra i).obj (Ioo 0 η) := by
  obtain ⟨⟨E, T, w⟩, -, ψ, ⟨-, ε, hε, hin, hout⟩, hfig, -⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl (P.marked true)
  obtain ⟨φ, hφ, hφd, hφ0, hφ1, a, ha, hφend⟩ := exists_collarProfile hη
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφd
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc 0 η := fun t ht =>
    ⟨hφ0 ▸ hmono.monotone ht.1, hφ1 ▸ hmono.monotone ht.2⟩
  let g₁ : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1 := fun t => halfLineMk (φ t)
  have hg₁c : ∀ t, halfLineCoord (g₁ t) = φ t := fun t =>
    halfLineCoord_mk_of_nonneg (hnn t t.2).1
  have hg₁ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ g₁ := by
    rw [contMDiff_iff_halfLineCoord_comp]
    exact (contMDiff_comp_subtypeVal_Icc hφ).congr hg₁c
  have hg₁b : ∀ t, Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) g₁ t) := fun t => by
    have h : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (halfLineCoord ∘ g₁) t) := by
      rw [show halfLineCoord ∘ g₁ = fun t : Icc (0 : ℝ) 1 => φ t from funext hg₁c]
      exact injective_mfderiv_comp_subtypeVal_Icc t (hφ.differentiable (by simp) _) (hφd _).ne'
    rw [mfderiv_comp t (contMDiff_halfLineCoord.mdifferentiableAt one_ne_zero)
      (hg₁.mdifferentiableAt (by simp))] at h
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡∂ 1) (𝓡∂ 1) g₁ t
    have hi : Function.Injective A := Function.Injective.of_comp h
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hi⟩
  let j : E.carrier → V.carrier := fun w => V.inCollar (g₁ (ψ w).1, (ψ w).2)
  have hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j :=
    V.isLocalDiffeomorph_inCollar.contMDiff.comp
      ((hg₁.prodMap contMDiff_id).comp ψ.contMDiff)
  have hgψ : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      ((Prod.map g₁ id : Icc (0 : ℝ) 1 × S.surface.carrier → _) ∘ ψ) :=
    (hg₁.prodMap contMDiff_id).comp ψ.contMDiff
  have hjb : ∀ w, Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w) := fun w => by
    rw [show j = V.inCollar ∘ (Prod.map g₁ id ∘ ψ) from rfl,
      mfderiv_comp w (V.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiableAt (by simp))
        (hgψ.mdifferentiableAt (by simp))]
    erw [mfderiv_comp w ((hg₁.prodMap contMDiff_id).mdifferentiableAt (by simp))
        (ψ.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_prodMap (hg₁.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact ((V.isLocalDiffeomorph_inCollar _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (((hg₁b _).prodMap bijective_id).comp
        (ψ.mfderivToContinuousLinearEquiv (by simp) w).bijective)
  have hji : Injective j := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (V.injective_inCollar h)
    exact ψ.injective (Prod.ext (Subtype.ext (hmono.injective
      ((hg₁c _).symm.trans ((congrArg halfLineCoord h1).trans (hg₁c _))))) h2)
  have hgerm : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < min ε a →
      j (E.inCollar p) = V.inCollar p ∧
      j (E.outCollar p) = V.inCollar (halfLineMk (η + -(p.1.1 0)), p.2) := fun p hp => by
    have hu : halfLineCoord p.1 ∈ Icc 0 a :=
      ⟨halfLineCoord_nonneg _, (LT.lt.trans_le hp (min_le_right _ _)).le⟩
    obtain ⟨h1, h2⟩ := hin p (hp.trans_le (min_le_left _ _))
    obtain ⟨h3, h4⟩ := hout p (hp.trans_le (min_le_left _ _))
    refine ⟨congrArg V.inCollar (Prod.ext ?_ (h2.trans rfl)),
      congrArg V.inCollar (Prod.ext ?_ h4)⟩
    · show halfLineMk (φ ((ψ (E.inCollar p)).1 : ℝ)) = p.1
      rw [show ((ψ (E.inCollar p)).1 : ℝ) = halfLineCoord p.1 / (1 + 2 * halfLineCoord p.1) from h1,
        (hφend _ hu).1, halfLineMk_coord]
    · show halfLineMk (φ ((ψ (E.outCollar p)).1 : ℝ)) = _
      rw [show ((ψ (E.outCollar p)).1 : ℝ) =
        1 - halfLineCoord p.1 / (1 + 2 * halfLineCoord p.1) from h3, (hφend _ hu).2, sub_eq_add_neg]
      rfl
  have hno : ∀ y, V.outEnd y ∉ range j := fun y ⟨w, hw⟩ => V.inCollar_ne_outCollar _ _ hw
  have hloc : ∀ w, w ∉ E.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j w := fun w hw => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hj (hjb w) ?_
    have hcl : IsClosed (E.outCollar '' {p | p.1.1 0 = 0}) := by
      rw [show E.outCollar '' {p | p.1.1 0 = 0} = range E.outEnd from Set.ext fun x =>
        (mem_image_halfLine_zero_iff _ x).trans (exists_congr fun y => eq_comm)]
      exact (_root_.isCompact_range E.outEnd.continuous).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds hw] with x hx hxb
    rw [E.boundary_eq] at hxb
    obtain ⟨q, hq, rfl⟩ := hxb.resolve_right hx
    rw [(hgerm q (by rw [show q.1.1 0 = 0 from hq]; exact lt_min hε ha)).1, V.boundary_eq]
    exact Or.inl ⟨q, hq, rfl⟩
  have hori : ∀ w, E.orientation.PreservesAt V.orientation j w := fun w => by
    set Γ : ℝ → E.carrier := fun t => ψ.symm (projIcc 0 1 zero_le_one t, (ψ w).2)
    have hΓ : Continuous Γ := ψ.symm.continuous.comp (continuous_projIcc.prodMk continuous_const)
    let O : Set E.carrier := {x | E.orientation.PreservesAt V.orientation j x}
    have hO : IsClopen O := by
      refine ⟨⟨?_⟩, isOpen_iff_mem_nhds.2 fun x hx =>
        Orientation.PreservesAt.eventually hx (hj.contMDiffAt.of_le (by simp))⟩
      rw [show Oᶜ = {x | E.orientation.PreservesAt (-V.orientation) j x} from Set.ext fun x =>
        ⟨fun h => (Orientation.preservesAt_or_neg _ _ (hjb x)).resolve_left h,
          fun h h' => h'.not_neg h⟩]
      exact isOpen_iff_mem_nhds.2 fun x hx =>
        Orientation.PreservesAt.eventually hx (hj.contMDiffAt.of_le (by simp))
    have h0 : Γ 0 ∈ O := by
      have hp : Γ 0 = E.inCollar (halfLineMk 0, (ψ w).2) := by
        obtain ⟨h1, h2⟩ := hin (halfLineMk 0, (ψ w).2) (by
          rw [show (halfLineMk 0).1 0 = 0 from halfLineCoord_mk_of_nonneg le_rfl]; exact hε)
        refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) h2.symm))
        show _ = ((ψ (E.inCollar (halfLineMk 0, (ψ w).2))).1 : ℝ)
        rw [h1, show (halfLineMk 0).1 0 = 0 from halfLineCoord_mk_of_nonneg le_rfl]
        simp
      rw [hp]
      by_contra hn
      have h2 := (Orientation.preservesAt_or_neg _ _ (hjb _)).resolve_left hn
      have h3 : (halfLine.prod S.surface.orientation).PreservesAt (-V.orientation)
          (j ∘ E.inCollar) (halfLineMk 0, (ψ w).2) :=
        Orientation.PreservesAt.comp h2 (E.preserves_inCollar _)
          (hj.mdifferentiableAt (by simp))
          ((E.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
      refine (V.preserves_inCollar (halfLineMk 0, (ψ w).2)).not_neg (h3.congr_of_eventuallyEq ?_)
      filter_upwards [(continuous_halfLineCoord.comp continuous_fst).continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (show halfLineCoord (((halfLineMk 0), (ψ w).2) :
          EuclideanHalfSpace 1 × S.surface.carrier).1 < min ε a by
            rw [halfLineCoord_mk_of_nonneg le_rfl]; exact lt_min hε ha))] with q hq
      exact (hgerm q hq).1
    have := (isPreconnected_range hΓ).subset_isClopen hO ⟨Γ 0, mem_range_self _, h0⟩
    have hw : Γ ((ψ w).1 : ℝ) = w := by
      show ψ.symm (projIcc 0 1 zero_le_one _, _) = w
      rw [projIcc_val]
      exact ψ.symm_apply_apply w
    exact hw ▸ this (mem_range_self _)
  obtain ⟨δ, hreg⟩ := exists_isEmbeddedRegion_of_germ
    (β := fun p : ℝ × S.surface.carrier => V.inCollar (halfLineMk (η + p.1), p.2)) hj hji
    (fun w hw => ⟨hloc w hw, hori w⟩)
    (fun y => (isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 2) (a := η) (p := ((0 : ℝ), y))
        (neg_lt_zero.2 hη)).comp _ _ (V.isLocalDiffeomorph_inCollar _))
    ⟨min ε a, lt_min hε ha, fun p hp => (hgerm p hp).2⟩ hno
  refine ⟨E, j, δ, T, hreg, ⟨min ε a, lt_min hε ha, fun p hp => (hgerm p hp).1⟩, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨_, (hg₁c _).le.trans (hnn _ (ψ w).1.2).2, rfl⟩
    · rintro _ ⟨⟨u, y⟩, hu, rfl⟩
      obtain ⟨t, ht, e⟩ : halfLineCoord u ∈ φ '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one hφ.continuous.continuousOn
          (by rw [hφ0, hφ1]; exact ⟨halfLineCoord_nonneg _, hu⟩)
      refine ⟨ψ.symm (⟨t, ht⟩, y), ?_⟩
      show V.inCollar (g₁ (ψ (ψ.symm _)).1, (ψ (ψ.symm _)).2) = _
      rw [ψ.apply_symm_apply]
      exact congrArg V.inCollar (Prod.ext (halfLine_ext (hg₁c _ |>.trans e)) rfl)
  · rw [hfig]
    exact image_empty _
  rw [hfig]
  let Ψ : ℝ × S.surface.carrier → E.carrier :=
    fun q => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2)
  have hΨ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (t, y) := fun t ht y =>
    (ψ.symm.contMDiff.mdifferentiableAt (by simp)).comp _
      (((((contMDiffOn_projIcc (n := ∞)) t (Ioo_subset_Icc_self ht)).contMDiffAt
        (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)
  have hcol : ∀ v, 0 < v → ∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
      (collarLine V.inCollar false) (v, y) := fun v hv y =>
    mdifferentiableAt_collarLine V.isLocalDiffeomorph_inCollar
      (by simpa [outward] using hv) y
  have himg : φ '' Ioo (0 : ℝ) 1 = {v | -outward false * v ∈ Ioo 0 η} := by
    simp only [outward, Bool.false_eq_true, if_false, neg_neg, one_mul, ofPred_mem_eq]
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hφ0 ▸ hmono ht.1, hφ1 ▸ hmono ht.2⟩
    · exact intermediate_value_Ioo zero_le_one hφ.continuous.continuousOn (by rwa [hφ0, hφ1])
  show _ '' (verticalFigure (P.marked true) _).1 = _
  rw [verticalFigure_fst]
  refine (image_ribbonsOver (Ψ := Ψ) (f := φ) (Ψ' := collarLine V.inCollar false)
    (fun p _ v _ => hj.mdifferentiableAt (by simp)) hΨ
    (fun v hv y => hcol (φ v) (hφ0 ▸ hmono hv.1) y)
    (fun v _ => ⟨deriv φ v, hφd v, (hφ.differentiable (by simp) v).hasDerivAt⟩) isOpen_Ioo
    fun v hv y => ?_).trans ?_
  rotate_left
  · rw [himg]
    refine Eq.trans (Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩)
      ((sep_ribbonsOver_marks P V.isLocalDiffeomorph_inCollar
        V.injective_inCollar false (c := η) (e := η) le_rfl).trans (iUnion_congr fun i => rfl))
    · refine ⟨h, ?_⟩
      obtain ⟨p, hp, v, hv, hz⟩ := (mem_ribbonsOver_iff ..).1 h
      obtain ⟨_, _, _, _, _, rfl⟩ := hz
      refine ⟨_, ?_, rfl⟩
      show halfLineCoord (halfLineMk _) < η
      rw [halfLineCoord_mk_of_nonneg hv.1.le]
      exact hv.2
    · exact h.1
  · show V.inCollar (g₁ (ψ (ψ.symm _)).1, (ψ (ψ.symm _)).2) = collarLine V.inCollar false (φ v, y)
    rw [ψ.apply_symm_apply]
    simp [collarLine, g₁, outward, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)]

end FieldTheoryResults.RTDefect

end
