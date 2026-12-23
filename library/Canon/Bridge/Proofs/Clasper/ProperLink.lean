/-
Links with arcs in the two parts of the library: `Clasper.Link` as `Canon.ProperLink`.
-/
import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SameImage
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Lemmas.Clasper.Interval

/-!
# Links with arcs in the two parts of the library

A link of `Clasper.Link` has circles of period `2π`, arcs on the interval as a manifold, and
transversality at the ends given by a function vanishing on the boundary.  A link of
`Canon.ProperLink` has circles of period one, arcs as maps of the real line and transversality
given by tangent cones.

## Main definitions and results

* `Clasper.Link.toProperLink`: the link in the terms of `Canon.ProperLink`.
* `Clasper.Link.image_toProperLink`: it covers the same points.
* `Clasper.Link.Equivalent.isIsotopic_toProperLink`: equivalent links are isotopic.
* `Clasper.Link.Equivalent.of_range_eq`: a motion carrying every arc onto one with the same ends
  makes links without circles equivalent.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A smooth function that vanishes on the boundary has derivative zero on the vectors tangent
to the boundary. -/
theorem mfderiv_apply_eq_zero_of_isTangentToBoundary {x : M} (hx : J.IsBoundaryPoint x)
    {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf0 : ∀ y ∈ J.boundary M, f y = 0) {v : E}
    (hv : Canon.IsTangentToBoundary J x v) :
    (mfderiv J 𝓘(ℝ) f x v : ℝ) = 0 := by
  set κ := extChartAt J x with hκ
  set z := κ x with hz
  have hd : MDifferentiableAt J 𝓘(ℝ) f x := hf.mdifferentiableAt (by simp)
  have hg : HasFDerivWithinAt (f ∘ κ.symm) (mfderiv J 𝓘(ℝ) f x) (range J) z := by
    have h := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_def, id] at h
    exact h
  have hsub : frontier (range J) ⊆ range J := J.isClosed_range.frontier_subset
  have hzero : ∀ y ∈ frontier (range J) ∩ κ.target, (f ∘ κ.symm) y = 0 := fun y hy => by
    refine hf0 _ ?_
    have hs : κ.symm y ∈ (chartAt H x).source := by
      have := κ.map_target hy.2
      rwa [extChartAt_source] at this
    rw [← J.compl_interior, mem_compl_iff]
    intro hi
    have h := (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hs).1 hi
    have he : ((chartAt H x).extend J) (κ.symm y) = y := κ.right_inv hy.2
    rw [he] at h
    exact hy.1.2 (interior_mono (extChartAt_target_subset_range x) h)
  have hnhds : 𝓝[frontier (range J) ∩ κ.target] z = 𝓝[frontier (range J)] z := by
    rw [inter_comm]
    exact nhdsWithin_inter_of_mem (nhdsWithin_mono _ hsub (extChartAt_target_mem_nhdsWithin x))
  have hv' : v ∈ tangentConeAt ℝ (frontier (range J) ∩ κ.target) z := by
    rw [tangentConeAt_congr hnhds]
    exact hv
  have himg := (hg.mono (inter_subset_left.trans hsub)).mapsTo_tangent_cone hv'
  have hz0 : (f ∘ κ.symm) z = 0 := hzero z ⟨hx, κ.map_source (mem_extChartAt_source x)⟩
  rw [hz0] at himg
  have h0 : (f ∘ κ.symm) '' (frontier (range J) ∩ κ.target) ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact hzero y hy
  have hacc : ¬AccPt (0 : ℝ) (𝓟 ({0} : Set ℝ)) := fun ha => by
    obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 ha univ univ_mem
    exact hne hy.2
  exact tangentConeAt_subset_zero hacc (tangentConeAt_mono h0 himg)

namespace Link

/-- The conditions of `Canon.IsProperLinkFamily` for a link: its circles are run in time one and
its arcs are extended to the line by their end values. -/
theorem isProperLinkFamily (γ : Link J M P c) :
    Canon.IsProperLinkFamily J (fun j t => γ.toFun j (2 * Real.pi * t))
      fun i t => γ.arc i (projIcc 0 1 zero_le_one t) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hproj : ∀ t ∈ Icc (0 : ℝ) 1,
      ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = t := fun t ht => by
    rw [projIcc_of_mem _ ht]
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ) J (fun t => γ.arc i (projIcc 0 1 zero_le_one t)) (Icc 0 1) t (1 : ℝ) =
        mfderiv (𝓡∂ 1) J (γ.arc i) (projIcc 0 1 zero_le_one t) 1 := fun i t ht => by
    have h := mfderivWithin_comp_projIcc_one (I := J) (f := γ.arc i) (w := ⟨t, ht⟩)
    rw [projIcc_of_mem _ ht]
    exact h
  refine ⟨⟨fun j => (γ.toLink.contMDiff j).comp (contDiff_const.mul contDiff_id).contMDiff,
    fun j t => ?_, fun j t => ?_, fun j t => γ.circle_mem_interior j _,
    fun i => (γ.arc_contMDiff i).comp_contMDiffOn contMDiffOn_projIcc,
    fun i t ht => ?_, fun i t ht => ?_, fun i t ht hT => ?_⟩,
    fun i j s t h => ?_, fun i j s hs t ht h => ?_, fun i j s t _ h => γ.arc_ne_circle j _ i _
        h.symm⟩
  · show γ.toFun j (2 * Real.pi * (t + 1)) = _
    rw [mul_add, mul_one]
    exact γ.toLink.periodic j _
  · show Canon.curveVelocity J (γ.toFun j ∘ fun t => 2 * Real.pi * t) t ≠ 0
    rw [Canon.curveVelocity_comp (h := fun t => 2 * Real.pi * t)
      ((γ.toLink.contMDiff j).mdifferentiableAt (by simp)) (by fun_prop)]
    refine smul_ne_zero ?_ fun h => γ.toLink.mfderiv_ne_zero j (2 * Real.pi * t) ?_
    · simp [mul_comm]
    · exact ContinuousLinearMap.ext_ring h
  · rw [hvel i t ht]
    exact fun h => γ.arc_mfderiv_ne_zero i _ (eq_zero_of_apply_one_Icc_eq_zero _ _ h)
  · show γ.arc i (projIcc 0 1 zero_le_one t) ∈ J.boundary M ↔ _
    rw [γ.arc_mem_boundary_iff, hproj t ht]
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rw [hvel i t hI] at hT
    obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i (projIcc 0 1 zero_le_one t)
      (by rw [hproj t hI]; exact ht)
    refine hne (eq_zero_of_apply_one_Icc_eq_zero _ _ ?_)
    have hb : J.IsBoundaryPoint (γ.arc i (projIcc 0 1 zero_le_one t)) :=
      (γ.arc_mem_boundary_iff i _).2 (by rw [hproj t hI]; exact ht)
    rw [show (fun s => f (γ.arc i s)) = f ∘ γ.arc i from rfl,
      mfderiv_comp _ (hf.mdifferentiableAt (by simp))
        ((γ.arc_contMDiff i).mdifferentiableAt (by simp))]
    exact mfderiv_apply_eq_zero_of_isTangentToBoundary hb hf hf0 hT
  · obtain ⟨rfl, k, hk⟩ := γ.toLink.injective h
    refine ⟨rfl, -k, mul_left_cancel₀ hπ ?_⟩
    push_cast
    linarith
  · obtain ⟨rfl, hst⟩ := γ.arc_injective h
    refine ⟨rfl, ?_⟩
    rw [← hproj s hs, hst, hproj t ht]

/-- A link in the terms of `Canon.ProperLink`. -/
def toProperLink (γ : Link J M P c) : Canon.ProperLink J M c a where
  circle j t := γ.toFun j (2 * Real.pi * t)
  arc i t := γ.arc i (projIcc 0 1 zero_le_one t)
  isProperLinkFamily := γ.isProperLinkFamily

/-- The arcs of the converted link. -/
@[simp] theorem toProperLink_arc (γ : Link J M P c) (i : Fin a) (t : ℝ) :
    γ.toProperLink.arc i t = γ.arc i (projIcc 0 1 zero_le_one t) := rfl

/-- The circles of the converted link. -/
@[simp] theorem toProperLink_circle (γ : Link J M P c) (j : Fin c) (t : ℝ) :
    γ.toProperLink.circle j t = γ.toFun j (2 * Real.pi * t) := rfl

/-- An arc of the converted link covers the points of the arc. -/
theorem image_toProperLink_arc (γ : Link J M P c) (i : Fin a) :
    γ.toProperLink.arc i '' Icc 0 1 = range (γ.arc i) := by
  ext y
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, by simp⟩

/-- A circle of the converted link covers the points of the circle. -/
theorem range_toProperLink_circle (γ : Link J M P c) (j : Fin c) :
    range (γ.toProperLink.circle j) = range (γ.toFun j) := by
  have hs : Function.Surjective fun t : ℝ => 2 * Real.pi * t :=
    mul_left_surjective₀ (by positivity)
  exact hs.range_comp (γ.toFun j)

/-- The converted link covers the same points. -/
theorem image_toProperLink (γ : Link J M P c) : γ.toProperLink.image = γ.carrier := by
  simp only [Canon.ProperLink.image, image_toProperLink_arc, range_toProperLink_circle,
    carrier, Knot.Link.carrier]
  exact union_comm _ _

/-- Equivalent links are isotopic links in the sense of `Canon.ProperLink`. -/
theorem Equivalent.isIsotopic_toProperLink {γ γ' : Link J M P c} (h : γ.Equivalent γ') :
    γ.toProperLink.IsIsotopic γ'.toProperLink := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  set δ := γ.mapDiffeomorph (ψ 1) (hfix 1) with hδ
  have hstep : γ.toProperLink.IsotopyStep δ.toProperLink := by
    refine ⟨fun j q => ψ q.1 (γ.toProperLink.circle j q.2),
      fun i q => ψ q.1 (γ.toProperLink.arc i q.2), fun j => ?_, fun i => ?_,
      fun u => (γ.mapDiffeomorph (ψ u) (hfix u)).isProperLinkFamily, fun i u => ⟨?_, ?_⟩,
      fun j t => ⟨?_, rfl⟩, fun i t _ => ⟨?_, rfl⟩⟩
    · exact hsm.comp (contDiff_fst.contMDiff.prodMk
        ((γ.toProperLink.isProperLinkFamily.circle_smooth j).comp contDiff_snd.contMDiff))
    · exact hsm.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((γ.toProperLink.isProperLinkFamily.arc_smooth i).comp
          contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
    · simp [γ.arc_zero, projIcc_left, hfix]
    · simp [γ.arc_one, projIcc_right, hfix]
    · simp [h0]
    · simp [h0]
  refine Relation.EqvGen.trans _ _ _ (.rel _ _ hstep)
    (Canon.ProperLink.isIsotopic_of_range_eq (fun j => ?_) fun i => ?_)
  · obtain ⟨φ, hper, hφ⟩ := hcirc j
    refine ⟨?_, φ 0 / (2 * Real.pi), 0, ?_, ?_⟩
    · rw [range_toProperLink_circle, range_toProperLink_circle]
      exact ((φ.surjective.range_comp fun s => ψ 1 (γ.toFun j s)).symm.trans
        (congrArg range (funext fun s => (hφ s).symm)))
    · simp only [toProperLink_circle, mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
        hδ, mapDiffeomorph_toFun, mul_zero, hφ]
    · have hφd : Differentiable ℝ φ :=
        (contMDiff_iff_contDiff.1 φ.contMDiff).differentiable (by simp)
      set g : ℝ → ℝ := fun t => φ (2 * Real.pi * t) / (2 * Real.pi)
      have hg : HasDerivAt g (deriv φ 0) 0 := by
        have h := ((hφd (2 * Real.pi * 0)).hasDerivAt.comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))).div_const (2 * Real.pi)
        refine h.congr_deriv ?_
        simp only [mul_zero, mul_one]
        field_simp
      have he : γ'.toProperLink.circle j = δ.toProperLink.circle j ∘ g := funext fun t => by
        simp [g, hδ, hφ, mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      have hv := Canon.curveVelocity_comp (I := J) (γ := δ.toProperLink.circle j) (h := g) (t := 0)
        ((δ.toProperLink.isProperLinkFamily.circle_smooth j).mdifferentiableAt (by simp))
        hg.differentiableAt
      rw [← he, hg.deriv, show g 0 = φ 0 / (2 * Real.pi) by simp [g]] at hv
      rw [hv]
      exact SameRay.sameRay_pos_smul_right _ (deriv_pos_of_diffeomorph_of_add_two_pi φ hper 0)
  · obtain ⟨φ, hφ0, hφ⟩ := harc i
    refine ⟨?_, ?_, ?_⟩
    · rw [image_toProperLink_arc, image_toProperLink_arc]
      exact ((φ.surjective.range_comp fun t => ψ 1 (γ.arc i t)).symm.trans
        (congrArg range (funext fun t => (hφ t).symm)))
    · simp [hδ, projIcc_left, γ.arc_zero, γ'.arc_zero, hfix]
    · simp [hδ, projIcc_right, γ.arc_one, γ'.arc_one, hfix]

/-- An arc that covers the points of another is a change of parameter of it by a diffeomorphism
of the interval fixing the first end. -/
theorem exists_diffeomorph_arc_eq (γ γ' : Link J M P c) (i : Fin a)
    (h : range (γ.arc i) = range (γ'.arc i)) :
    ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, γ'.arc i t = γ.arc i (φ t) := by
  have himg : γ.toProperLink.arc i '' Icc 0 1 = γ'.toProperLink.arc i '' Icc 0 1 := by
    rw [image_toProperLink_arc, image_toProperLink_arc, h]
  have h0 : γ.toProperLink.arc i 0 = γ'.toProperLink.arc i 0 := by
    simp [γ.arc_zero, γ'.arc_zero]
  have h1 : γ.toProperLink.arc i 1 = γ'.toProperLink.arc i 1 := by simp [γ.arc_one, γ'.arc_one]
  obtain ⟨F, hF, hFs, hFpos, hF0, hF1⟩ :=
    γ'.toProperLink.exists_arc_reparam γ.toProperLink i himg.symm h0.symm h1.symm
  obtain ⟨G, hG, hGs, hGpos, hG0, hG1⟩ :=
    γ.toProperLink.exists_arc_reparam γ'.toProperLink i himg h0 h1
  have hFm := (Canon.ProperLink.strictMonoOn_and_mapsTo_of_derivWithin_pos hFs hFpos hF0 hF1).2
  have hGm := (Canon.ProperLink.strictMonoOn_and_mapsTo_of_derivWithin_pos hGs hGpos hG0 hG1).2
  have hsm : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc 0 1) → MapsTo f (Icc 0 1) (Icc 0 1) →
      ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun t : Set.Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (f t) :=
    fun hf hm => (contMDiffOn_projIcc.comp hf.contMDiffOn hm).comp_contMDiff
      contMDiff_subtypeVal_Icc fun t => t.2
  have key : ∀ t : Set.Icc (0 : ℝ) 1,
      γ'.arc i t = γ.arc i (projIcc 0 1 zero_le_one (F t)) ∧
        γ.arc i t = γ'.arc i (projIcc 0 1 zero_le_one (G t)) := fun t => by
    have e := hF t t.2
    have e' := hG t t.2
    simp only [toProperLink_arc, projIcc_val] at e e'
    exact ⟨e.symm, e'.symm⟩
  refine ⟨⟨⟨fun t => projIcc 0 1 zero_le_one (F t), fun t => projIcc 0 1 zero_le_one (G t),
    fun t => ?_, fun t => ?_⟩, hsm hFs hFm, hsm hGs hGm⟩, ?_, fun t => (key t).1⟩
  · exact ((γ'.arc_injective ((key t).1.trans (key _).2)).2).symm
  · exact ((γ.arc_injective ((key t).2.trans (key _).1)).2).symm
  · show projIcc 0 1 zero_le_one (F (0 : ℝ)) = _
    rw [hF0, projIcc_left]
    rfl

/-- An ambient motion that fixes the pattern and carries every arc onto the corresponding one
makes two links without circles equivalent. -/
theorem Equivalent.of_range_eq {γ γ' : Link J M P 0} (ψ : ℝ → M ≃ₘ⟮J, J⟯ M)
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl J M ∞) (hfix : ∀ t e, ψ t (P e) = P e)
    (h : ∀ i, ψ 1 '' range (γ.arc i) = range (γ'.arc i)) : γ.Equivalent γ' := by
  refine ⟨ψ, hsm, h0, hfix, fun i => ?_, fun j => j.elim0⟩
  obtain ⟨φ, hφ0, hφ⟩ := exists_diffeomorph_arc_eq (γ.mapDiffeomorph (ψ 1) (hfix 1)) γ' i
    (by rw [← h i, ← range_comp]; rfl)
  exact ⟨φ, hφ0, fun t => (hφ t).trans (mapDiffeomorph_arc ..)⟩

/-- A motion of `Canon.LinkMotion` that carries every arc onto the corresponding one makes two
links without circles equivalent, the pattern lying on the boundary where the motion rests. -/
theorem Equivalent.of_linkMotion {γ γ' : Link J M P 0} (T : Canon.LinkMotion J M)
    (hP : ∀ e, J.IsBoundaryPoint (P e))
    (h : ∀ i, T.toFun 1 '' range (γ.arc i) = range (γ'.arc i)) : γ.Equivalent γ' :=
  Equivalent.of_range_eq
    (fun s => ⟨⟨T.toFun s, T.invFun s, T.left_inv s, T.right_inv s⟩,
      T.contMDiff_toFun_apply s, T.contMDiff_invFun_apply s⟩)
    T.contMDiff_toFun (Diffeomorph.ext T.zero) (fun s e => (T.boundary s _ (hP e)).eq_of_nhds) h

end Link

end Clasper
