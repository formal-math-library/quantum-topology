/-
Isotopic links with arcs in the sense of `Canon.ProperLink` are equivalent links of `Clasper.Link`.
-/
import Canon.Bridge.Proofs.Clasper.ProperLink
import Canon.Bridge.Proofs.IsotopyExtension.ConvexBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyStep

/-!
# Isotopy extension for links with arcs

An isotopy of `Canon.ProperLink` keeps the ends of the arcs, but the arcs may turn about them.
Near a time it is therefore a push at each end, fixing the boundary, followed by a motion that
rests near the boundary.  So it is the effect of an ambient isotopy fixing the boundary.  The
pattern of a link of `Clasper.Link` supplies the functions that vanish on the boundary and change
along the arcs at their ends.

## Main definitions and results

* `Clasper.Link.ofProperLink`: a link of `Canon.ProperLink` with the ends of a pattern.
* `Clasper.Link.Equivalent.of_isIsotopic`: isotopy gives equivalence.
* `Clasper.Link.equivalent_iff_isIsotopic`: isotopy and equivalence agree.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The parameter of an arc counted from its first end for `false` and from its last for `true`. -/
def fromEnd (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

/-- Counting from an end is its own inverse. -/
@[simp] theorem fromEnd_fromEnd (b : Bool) (t : ℝ) : fromEnd b (fromEnd b t) = t := by
  cases b <;> simp [fromEnd]

/-- Counting from an end carries the interval to itself. -/
theorem fromEnd_mem_Icc {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fromEnd b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [fromEnd, ht.1, ht.2]

/-- Counting from an end is smooth. -/
theorem contDiff_fromEnd (b : Bool) : ContDiff ℝ ∞ (fromEnd b) := by
  cases b <;> unfold fromEnd <;> simp <;> fun_prop

/-- The end from which one counts is one of `0` and `1`. -/
theorem fromEnd_zero_mem (b : Bool) : fromEnd b 0 ∈ ({0, 1} : Set ℝ) := by
  cases b <;> simp [fromEnd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- An arc counted from one of its ends sets out, in the chart there, in an inward direction. -/
theorem hasDerivWithinAt_extChartAt_fromEnd (L : Canon.ProperLink J M c a) (i : Fin a)
    (b : Bool) : ∃ v ∈ Canon.inwardDirections (range J)
        (extChartAt J (L.arc i (fromEnd b 0)) (L.arc i (fromEnd b 0))),
      HasDerivWithinAt (fun t => extChartAt J (L.arc i (fromEnd b 0)) (L.arc i (fromEnd b t))) v
        (Icc 0 1) 0 := by
  set x := L.arc i (fromEnd b 0) with hx
  set κ := extChartAt J x
  have hb : fromEnd b 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc (by simp)
  set D : E := mfderivWithin 𝓘(ℝ) J (L.arc i) (Icc 0 1) (fromEnd b 0) (1 : ℝ)
  have hD : HasDerivWithinAt (fun t => κ (L.arc i t)) D (Icc 0 1) (fromEnd b 0) := by
    have h := ((L.isProperLinkFamily.arc_smooth i _ hb).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id,
      Function.comp_def, id] at h
    have h' : HasFDerivWithinAt (fun t => κ (L.arc i t))
        (show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ) J (L.arc i) (Icc 0 1) (fromEnd b 0))
        (Icc 0 1) (fromEnd b 0) := h
    exact HasFDerivWithinAt.hasDerivWithinAt h'
  have hfe : HasDerivWithinAt (fromEnd b) (if b then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
    cases b
    · exact hasDerivWithinAt_id _ _
    · exact (hasDerivWithinAt_id _ _).const_sub 1
  have hv := hD.scomp (0 : ℝ) hfe fun t ht => fromEnd_mem_Icc ht
  refine ⟨_, ?_, hv⟩
  have hR : Convex ℝ (range J) := J.convex_range
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ L.arc i (fromEnd b t) ∈ κ.source := by
    have hc : ContinuousWithinAt (fun t => L.arc i (fromEnd b t)) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp (L.isProperLinkFamily.arc_smooth i _ hb).continuousWithinAt
        (contDiff_fromEnd b).continuous.continuousWithinAt fun t ht => fromEnd_mem_Icc ht
    have h := hc.preimage_mem_nhdsWithin ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source (I := J) x))
    rw [nhdsWithin_Icc_eq_nhdsGE one_pos] at h
    exact Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_mono _ Ioi_subset_Ici_self h)
  refine Canon.mem_inwardDirections_of_entering hR J.nonempty_interior (mem_range_self _) rfl
    (hv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos)) (hev.mono fun t ht => ?_) ?_
  · refine (Canon.Skein.isInteriorPoint_iff_extChartAt ht.2).1 ?_
    rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    rcases (L.isProperLinkFamily.arc_boundary i _
        (fromEnd_mem_Icc (Ioo_subset_Icc_self ht.1))).1 hbd with h | h <;>
      cases b <;> simp [fromEnd] at h <;> linarith [ht.1.1, ht.1.2]
  · exact Canon.not_isTangentToBoundary_smul (x := x) (by cases b <;> simp)
      (L.isProperLinkFamily.arc_transverse i _ (fromEnd_zero_mem b))

namespace Link

/-- Read along the line, an arc composed with a function is differentiated as along the
interval. -/
theorem derivWithin_comp_projIcc {f : Icc (0 : ℝ) 1 → ℝ} (t : Icc (0 : ℝ) 1) :
    derivWithin (fun s => f (projIcc 0 1 zero_le_one s)) (Icc 0 1) t =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f t 1 := by
  have h := mfderivWithin_comp_projIcc_one (I := 𝓘(ℝ, ℝ)) (f := f) (w := t)
  rw [mfderivWithin_eq_fderivWithin] at h
  rw [derivWithin]
  exact h

/-- For each end of a pattern some smooth function vanishes on the boundary and changes at the
first order along every arc that ends there. -/
theorem exists_boundaryFunction (γ : Link J M P c) (e : Fin a × Bool) :
    ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f ∧ (∀ x ∈ J.boundary M, f x = 0) ∧
      ∀ (L : Canon.ProperLink J M c a) (i : Fin a) (b : Bool), L.arc i (fromEnd b 0) = P e →
        derivWithin (fun t => f (L.arc i (fromEnd b t))) (Icc 0 1) 0 ≠ 0 := by
  obtain ⟨i₀, b₀⟩ := e
  have hb₀ : fromEnd b₀ 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc (by simp)
  obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i₀ ⟨_, hb₀⟩ (fromEnd_zero_mem b₀)
  refine ⟨f, hf, hf0, fun L i b hL => ?_⟩
  set x := P (i₀, b₀) with hx
  set κ := extChartAt J x
  set g : E → ℝ := fun z => f (κ.symm z)
  set y := κ x with hy
  have hγx : γ.toProperLink.arc i₀ (fromEnd b₀ 0) = x := by
    cases b₀ <;> simp [fromEnd, hx, γ.arc_zero, γ.arc_one]
  have hbd : J.IsBoundaryPoint x := by
    rw [← hγx]
    exact (γ.toProperLink.isProperLinkFamily.arc_boundary i₀ _ hb₀).2 (fromEnd_zero_mem b₀)
  have hyR : y ∈ range J := mem_range_self _
  have hg : ContDiffOn ℝ ∞ g κ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hgd : HasFDerivWithinAt g (fderivWithin ℝ g (range J) y) (range J) y :=
    (((hg y (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  -- the derivative along any arc at the point
  have key : ∀ (L : Canon.ProperLink J M c a) i b, L.arc i (fromEnd b 0) = x →
      ∃ v ∈ Canon.inwardDirections (range J) y,
        derivWithin (fun t => f (L.arc i (fromEnd b t))) (Icc 0 1) 0 =
          fderivWithin ℝ g (range J) y v := fun L i b h0 => by
    obtain ⟨v, hv, hd⟩ := hasDerivWithinAt_extChartAt_fromEnd L i b
    rw [h0] at hv hd
    refine ⟨v, hv, HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc one_pos 0 (by simp))⟩
    have hc : HasDerivWithinAt (fun t => g (κ (L.arc i (fromEnd b t))))
        (fderivWithin ℝ g (range J) y v) (Icc 0 1) 0 :=
      hgd.comp_hasDerivWithinAt_of_eq (0 : ℝ) hd (fun t _ => mem_range_self _) (by simp [hy, h0])
    refine hc.congr_of_eventuallyEq ?_ (by simp [g, h0, κ.left_inv (mem_extChartAt_source x)])
    have hcont : ContinuousWithinAt (fun t => L.arc i (fromEnd b t)) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp
        (L.isProperLinkFamily.arc_smooth i _ (fromEnd_mem_Icc (by simp))).continuousWithinAt
        (contDiff_fromEnd b).continuous.continuousWithinAt fun t ht => fromEnd_mem_Icc ht
    filter_upwards [hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := J) x).mem_nhds
      (show L.arc i (fromEnd b 0) ∈ κ.source by rw [h0]; exact mem_extChartAt_source x))] with t ht
    simp [g, κ.left_inv ht]
  -- the arc of the pattern itself
  have hne' : derivWithin (fun t => f (γ.toProperLink.arc i₀ (fromEnd b₀ t))) (Icc 0 1) 0 ≠ 0 := by
    have h1 : derivWithin (fun t => f (γ.toProperLink.arc i₀ t)) (Icc 0 1) (fromEnd b₀ 0) ≠ 0 := by
      have h := derivWithin_comp_projIcc (f := fun s => f (γ.arc i₀ s)) ⟨_, hb₀⟩
      simp only [toProperLink_arc]
      rw [h]
      exact fun h0 => hne (eq_zero_of_apply_one_Icc_eq_zero _ _ h0)
    have hd : DifferentiableWithinAt ℝ (fun t => f (γ.toProperLink.arc i₀ t)) (Icc 0 1)
        (fromEnd b₀ 0) :=
      ((hf.comp_contMDiffOn (γ.toProperLink.isProperLinkFamily.arc_smooth i₀)).contDiffOn _
        hb₀).differentiableWithinAt (by simp)
    have hfe : HasDerivWithinAt (fromEnd b₀) (if b₀ then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
      cases b₀
      · exact hasDerivWithinAt_id _ _
      · exact (hasDerivWithinAt_id _ _).const_sub 1
    rw [HasDerivWithinAt.derivWithin (f := fun t => f (γ.toProperLink.arc i₀ (fromEnd b₀ t)))
      (hd.hasDerivWithinAt.scomp (0 : ℝ) hfe fun t ht => fromEnd_mem_Icc ht)
      (uniqueDiffOn_Icc one_pos 0 (by simp))]
    exact smul_ne_zero (by cases b₀ <;> simp) h1
  obtain ⟨v₀, -, hv₀⟩ := key _ i₀ b₀ hγx
  obtain ⟨v, hv, hv'⟩ := key L i b hL
  rw [hv₀] at hne'
  rw [hv']
  refine IsotopyExtension.apply_ne_zero_of_mem_inwardDirections J.convex_range J.isClosed_range
    hyR ((J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hbd) hgd ?_ hne' hv
  have htgt : κ.target ∈ 𝓝[frontier (range J)] y :=
    nhdsWithin_mono _ J.isClosed_range.frontier_subset (extChartAt_target_mem_nhdsWithin x)
  filter_upwards [htgt, self_mem_nhdsWithin] with z hz hzf
  refine hf0 _ ((J.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => hzf.2 ?_)
  rw [← κ.right_inv hz]
  exact (Canon.Skein.isInteriorPoint_iff_extChartAt (κ.map_target hz)).1 hi

/-- A link of `Canon.ProperLink` whose arcs have the ends of a pattern, as a link of that
pattern. -/
def ofProperLink (γ : Link J M P c) (L : Canon.ProperLink J M c a)
    (h : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) : Link J M P c where
  toFun j s := L.circle j ((2 * Real.pi)⁻¹ * s)
  contMDiff' j := (L.isProperLinkFamily.circle_smooth j).comp
    (contDiff_const.mul contDiff_id).contMDiff
  periodic' j s := by
    show L.circle j _ = L.circle j _
    rw [mul_add, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      L.isProperLinkFamily.circle_periodic j]
  mfderiv_ne_zero' j s h0 := by
    have hv := Canon.curveVelocity_comp (I := J) (γ := L.circle j)
      (h := fun s => (2 * Real.pi)⁻¹ * s) (t := s)
      ((L.isProperLinkFamily.circle_smooth j).mdifferentiableAt (by simp)) (by fun_prop)
    have hz : Canon.curveVelocity J (L.circle j ∘ fun s => (2 * Real.pi)⁻¹ * s) s = 0 := by
      rw [Canon.curveVelocity]
      exact congrArg (fun A => A (1 : ℝ)) h0
    rw [hz, deriv_const_mul_field, deriv_id'', mul_one] at hv
    exact smul_ne_zero (by positivity) (L.isProperLinkFamily.circle_velocity j _) hv.symm
  injective' i j s t h0 := by
    obtain ⟨rfl, k, hk⟩ := L.isProperLinkFamily.circle_injective i j _ _ h0
    refine ⟨rfl, -k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  arc i t := L.arc i t
  arc_zero' i := by simpa [fromEnd] using h i false
  arc_one' i := by simpa [fromEnd] using h i true
  arc_contMDiff' i :=
    (L.isProperLinkFamily.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
  arc_mfderiv_ne_zero' i t h0 := by
    refine L.isProperLinkFamily.arc_velocity i t t.2 ?_
    have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun s : Icc (0 : ℝ) 1 => L.arc i s)
      (w := t)
    rw [mfderivWithin_congr (f := L.arc i) (fun s hs => by simp [projIcc_of_mem _ hs])
      (by simp)] at h
    refine h.trans ?_
    rw [h0]
    rfl
  arc_injective' i i' t t' h0 := by
    obtain ⟨hi, ht⟩ := L.isProperLinkFamily.arc_injective i i' t t.2 t' t'.2 h0
    exact ⟨hi, Subtype.ext ht⟩
  arc_ne_circle' i t j s h0 := L.isProperLinkFamily.disjoint j i _ t t.2 h0.symm
  arc_mem_boundary_iff' i t := L.isProperLinkFamily.arc_boundary i t t.2
  arc_transverse' i t ht := by
    obtain ⟨b, hb⟩ : ∃ b, fromEnd b 0 = (t : ℝ) := by
      rcases ht with h' | h'
      exacts [⟨false, by simp [fromEnd, h']⟩, ⟨true, by simp [fromEnd, h']⟩]
    obtain ⟨f, hf, hf0, hne⟩ := exists_boundaryFunction γ (i, b)
    refine ⟨f, hf, hf0, fun h0 => hne L i b (h i b) ?_⟩
    have h1 : derivWithin (fun s => f (L.arc i s)) (Icc 0 1) (fromEnd b 0) = 0 := by
      rw [hb, derivWithin_congr (f := fun s => f (L.arc i (projIcc (0 : ℝ) 1 zero_le_one s)))
        (fun s hs => by simp [projIcc_of_mem _ hs]) (by simp),
        derivWithin_comp_projIcc (f := fun s => f (L.arc i s)), h0]
      rfl
    have hfe : HasDerivWithinAt (fromEnd b) (if b then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
      cases b
      · exact hasDerivWithinAt_id _ _
      · exact (hasDerivWithinAt_id _ _).const_sub 1
    have hd : DifferentiableWithinAt ℝ (fun s => f (L.arc i s)) (Icc 0 1) (fromEnd b 0) :=
      ((hf.comp_contMDiffOn (L.isProperLinkFamily.arc_smooth i)).contDiffOn _
        (fromEnd_mem_Icc (by simp))).differentiableWithinAt (by simp)
    rw [HasDerivWithinAt.derivWithin (f := fun s => f (L.arc i (fromEnd b s)))
      (hd.hasDerivWithinAt.scomp (0 : ℝ) hfe fun s hs => fromEnd_mem_Icc hs)
      (uniqueDiffOn_Icc one_pos 0 (by simp)), h1, smul_zero]
  circle_mem_interior' j s := L.isProperLinkFamily.circle_interior j _

/-- The arcs of the converted link. -/
@[simp] theorem ofProperLink_arc (γ : Link J M P c) (L : Canon.ProperLink J M c a)
    (h : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (i : Fin a) (t : Icc (0 : ℝ) 1) :
    (γ.ofProperLink L h).arc i t = L.arc i t := rfl

/-- The circles of the converted link. -/
@[simp] theorem ofProperLink_toFun (γ : Link J M P c) (L : Canon.ProperLink J M c a)
    (h : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (j : Fin c) (s : ℝ) :
    (γ.ofProperLink L h).toFun j s = L.circle j ((2 * Real.pi)⁻¹ * s) := rfl

/-- The push at one end of a family of arcs, as diffeomorphisms of the manifold that fix its
boundary and move only points of a given neighbourhood of the end. -/
theorem exists_diffeomorph_push (γ : Link J M P c) {Φ : Fin c → ℝ × ℝ → M}
    {Ψ : Fin a → ℝ × ℝ → M}
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hfam : ∀ u, Canon.IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t))
    (hend : ∀ i b u, Ψ i (u, fromEnd b 0) = P (i, b)) (e : Fin a × Bool) (s₀ : ℝ) {U : Set M}
    (hU : U ∈ 𝓝 (P e)) :
    ∃ δ > 0, ∃ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ v, |τ v - s₀| < δ) →
      ∃ θ : ℝ → M ≃ₘ⟮J, J⟯ M,
        ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M => θ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M => (θ p.1).symm p.2) ∧
        (∀ v x, J.IsBoundaryPoint x ∨ x ∉ U ∨ τ v = s₀ → θ v x = x) ∧
        ∀ v, ∀ t ∈ Icc 0 ε, Ψ e.1 (s₀, fromEnd e.2 t) ∈ U ∧
          Ψ e.1 (τ v, fromEnd e.2 t) ∈ U ∧
          θ v (Ψ e.1 (s₀, fromEnd e.2 t)) = Ψ e.1 (τ v, fromEnd e.2 t) := by
  classical
  obtain ⟨i, b⟩ := e
  set p := P (i, b) with hp
  obtain ⟨f, hf, hf0, hne⟩ := exists_boundaryFunction γ (i, b)
  set κ := extChartAt J p
  set R := range J
  set y := κ p
  have hκR : ∀ x, κ x ∈ R := fun x => mem_range_self _
  have hRc : IsClosed R := J.isClosed_range
  have hint : ∀ z ∈ κ.target, (J.IsInteriorPoint (κ.symm z) ↔ z ∈ interior R) := fun z hz => by
    conv_rhs => rw [← κ.right_inv hz]
    exact Canon.Skein.isInteriorPoint_iff_extChartAt (κ.map_target hz)
  have hpb : J.IsBoundaryPoint p := by
    rw [hp, ← hend i b 0]
    exact ((hfam 0).arc_boundary i _ (fromEnd_mem_Icc (by simp))).2 (fromEnd_zero_mem b)
  have hyi : y ∉ interior R := fun h => (J.isBoundaryPoint_iff_not_isInteriorPoint p).1 hpb
    ((Canon.Skein.isInteriorPoint_iff_extChartAt (mem_extChartAt_source p)).2 h)
  -- a neighbourhood in the chart
  have hVt : κ.target ∩ κ.symm ⁻¹' U ∈ 𝓝[R] y :=
    inter_mem (extChartAt_target_mem_nhdsWithin p) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm'' (mem_extChartAt_target p)).preimage_mem_nhds
        (by rwa [extChartAt_to_inv])))
  obtain ⟨rW, hrW, hWsub⟩ := Metric.mem_nhdsWithin_iff.1 hVt
  set W := Metric.ball y rW
  have hWt : ∀ z ∈ R ∩ W, z ∈ κ.target ∧ κ.symm z ∈ U := fun z hz => hWsub ⟨hz.2, hz.1⟩
  set g : E → ℝ := fun z => f (κ.symm z)
  have hg : ContDiffOn ℝ ∞ g (R ∩ W) :=
    ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn).mono fun z hz => (hWt z hz).1
  have hg0 : ∀ z ∈ frontier R ∩ W, g z = 0 := fun z hz => hf0 _
    ((J.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi =>
      hz.1.2 ((hint z (hWt z ⟨hRc.frontier_subset hz.1, hz.2⟩).1).1 hi))
  -- the family in the chart, at times near `s₀` only
  let bump : ContDiffBump s₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set clip : ℝ → ℝ := fun s => s₀ + bump s * (s - s₀) with hclip
  have hclipS : ContDiff ℝ ∞ clip :=
    contDiff_const.add (bump.contDiff.mul (contDiff_id.sub contDiff_const))
  have hclip0 : ∀ s, |s - s₀| ≤ 1 / 2 → clip s = s := fun s hs => by
    simp [hclip, bump.one_of_mem_closedBall (Metric.mem_closedBall.2 (by simpa [Real.dist_eq]))]
  have hclipI : ∀ s, clip s ∈ Icc (s₀ - 1) (s₀ + 1) := fun s => by
    rcases le_or_gt 1 |s - s₀| with h | h
    · simp [hclip, bump.zero_of_le_dist (by simpa [Real.dist_eq] using h)]
    · have : |bump s * (s - s₀)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg bump.nonneg]
        exact mul_le_one₀ bump.le_one (abs_nonneg _) h.le
      simp only [hclip, mem_Icc]
      constructor <;> linarith [abs_le.1 this]
  obtain ⟨η, hη, hη1, hsub⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 2 ∧ ∀ s ∈ Icc (s₀ - 1) (s₀ + 1),
      ∀ t ∈ Icc 0 η, Ψ i (s, fromEnd b t) ∈ κ.source ∧ κ (Ψ i (s, fromEnd b t)) ∈ W := by
    have hnhds : κ.source ∩ κ ⁻¹' W ∈ 𝓝 p :=
      inter_mem ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
        ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds y hrW))
    have hev : ∀ s ∈ Icc (s₀ - 1) (s₀ + 1),
        {q : ℝ × ℝ | Ψ i (q.1, fromEnd b q.2) ∈ κ.source ∩ κ ⁻¹' W} ∈
          𝓝 s ×ˢ 𝓝[Icc 0 1] (0 : ℝ) := fun s _ => by
      rw [show 𝓝 s ×ˢ 𝓝[Icc 0 1] (0 : ℝ) = 𝓝[univ ×ˢ Icc 0 1] ((s, 0) : ℝ × ℝ) by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]]
      have hcw : ContinuousWithinAt (fun q : ℝ × ℝ => Ψ i (q.1, fromEnd b q.2))
          (univ ×ˢ Icc 0 1) (s, 0) :=
        ((hΨ i).continuousOn (s, fromEnd b 0) ⟨mem_univ _, fromEnd_mem_Icc (by simp)⟩).comp
          (f := fun q : ℝ × ℝ => (q.1, fromEnd b q.2)) (continuous_fst.prodMk
            ((contDiff_fromEnd b).continuous.comp continuous_snd)).continuousWithinAt
          (show MapsTo (fun q : ℝ × ℝ => (q.1, fromEnd b q.2)) (univ ×ˢ Icc 0 1)
            (univ ×ˢ Icc 0 1) from fun q hq => ⟨mem_univ _, fromEnd_mem_Icc hq.2⟩)
      exact hcw.preimage_mem_nhdsWithin (by rw [hend]; exact hnhds)
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      mem_prod_iff.1 (isCompact_Icc.mem_nhdsSet_prod_of_forall hev)
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at hB
    obtain ⟨η, hη, hηB⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hB
    exact ⟨min η (1 / 2), lt_min hη (by norm_num), min_le_right _ _, fun s hs t ht =>
      hAB (show (s, t) ∈ A ×ˢ B from
        ⟨subset_of_mem_nhdsSet hA hs, hηB ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩)⟩
  have hI : ∀ t ∈ Icc 0 η, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  set cc : ℝ × ℝ → E := fun q => κ (Ψ i (clip q.1, fromEnd b q.2))
  have hcc : ContDiffOn ℝ ∞ cc (univ ×ˢ Icc 0 η) := fun q hq => by
    refine contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt' (by
      simpa [κ] using (hsub _ (hclipI q.1) _ hq.2).1)).comp_contMDiffWithinAt q ?_)
    exact (hΨ i).comp (f := fun q : ℝ × ℝ => (clip q.1, fromEnd b q.2))
      ((hclipS.comp contDiff_fst).prodMk ((contDiff_fromEnd b).comp
        contDiff_snd)).contMDiff.contMDiffOn
      (fun r hr => ⟨mem_univ _, fromEnd_mem_Icc (hI _ hr.2)⟩) q hq
  have hd : derivWithin (fun t => g (cc (s₀, t))) (Icc 0 η) 0 ≠ 0 := by
    have hc0 : clip s₀ = s₀ := hclip0 s₀ (by norm_num)
    have hsrc : ∀ t ∈ Icc 0 η, g (cc (s₀, t)) = f (Ψ i (s₀, fromEnd b t)) := fun t ht => by
      simp [g, cc, hc0, κ.left_inv (hsub s₀ (by simp) t ht).1]
    rw [derivWithin_congr hsrc (hsrc 0 ⟨le_rfl, hη.le⟩)]
    have h1 := hne ⟨_, _, hfam s₀⟩ i b (hend i b s₀)
    rwa [← derivWithin_inter (s := Icc 0 1) (t := Iio η) (Iio_mem_nhds hη),
      ← derivWithin_inter (s := Icc 0 η) (t := Iio η) (Iio_mem_nhds hη),
      show Icc (0 : ℝ) 1 ∩ Iio η = Icc 0 η ∩ Iio η by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_Iio]; constructor <;>
          rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by linarith⟩, h3⟩] at *
  obtain ⟨r, hr, hrball, δ, hδ, ε, hε, hpush⟩ := IsotopyExtension.exists_push J.convex_range hRc
    J.nonempty_interior (hκR _) hyi Metric.isOpen_ball (Metric.mem_ball_self hrW) hg hg0
    hη hcc (fun s => by simp [cc, hend, ← hp]) (fun s t ht => ⟨hκR _,
      (hsub _ (hclipI s) t ht).2⟩) s₀ hd
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min ε η, ⟨lt_min hε hη,
    (min_le_right _ _).trans hη1⟩, fun τ hτ hτδ => ?_⟩
  obtain ⟨F, G, hF, hG, hFG, hfix, hmap⟩ :=
    hpush τ hτ fun v => (hτδ v).trans_le (min_le_left _ _)
  -- a self-map of the chart supported in the ball, on the manifold
  set C : Set M := κ.symm '' (Metric.closedBall y r ∩ R) with hC
  have hCc : IsClosed C :=
    (((isCompact_closedBall y r).inter_right hRc).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono fun z hz => (hWt z ⟨hz.2, hrball hz.1⟩).1)).isClosed
  have hCU : C ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hWt z ⟨hz.2, hrball hz.1⟩).2
  let lift : (ℝ × E → E) → ℝ → M → M := fun F v x =>
    if x ∈ κ.source then κ.symm (F (v, κ x)) else x
  have hlift : ∀ F : ℝ × E → E, ContDiffOn ℝ ∞ F (univ ×ˢ R) →
      (∀ v, ∀ z ∈ R, z ∉ Metric.closedBall y r → F (v, z) = z) →
      (∀ v, ∀ z ∈ κ.target, F (v, z) ∈ κ.target) →
      ContMDiff (𝓘(ℝ).prod J) J ∞ (fun q : ℝ × M => lift F q.1 q.2) ∧
        ∀ v x, x ∉ C → lift F v x = x := by
    intro F hF hout htgt
    have hid : ∀ v x, x ∉ C → lift F v x = x := fun v x hx => by
      simp only [lift]
      split_ifs with hs
      · rw [hout v _ (hκR _) fun h => hx
          ⟨κ x, ⟨h, hκR _⟩, κ.left_inv hs⟩, κ.left_inv hs]
      · rfl
    refine ⟨fun q => ?_, hid⟩
    by_cases hq : q.2 ∈ κ.source
    · have ho : IsOpen {r : ℝ × M | r.2 ∈ κ.source} :=
        (isOpen_extChartAt_source p).preimage continuous_snd
      refine ContMDiffWithinAt.contMDiffAt (s := {r : ℝ × M | r.2 ∈ κ.source}) ?_
        (ho.mem_nhds hq)
      refine ContMDiffWithinAt.congr ?_ (fun r hr => if_pos hr) (if_pos hq)
      have h1 : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ, E) ∞ (fun r : ℝ × M => F (r.1, κ r.2))
          {r | r.2 ∈ κ.source} := fun r hr => by
        refine (hF.contMDiffOn (r.1, κ r.2) ⟨mem_univ _, hκR _⟩).comp
          (f := fun r : ℝ × M => (r.1, κ r.2)) r ?_
          (show MapsTo (fun r : ℝ × M => (r.1, κ r.2)) {r | r.2 ∈ κ.source} (univ ×ˢ R) from
            fun r _ => ⟨mem_univ _, hκR _⟩)
        exact contMDiffWithinAt_fst.prodMk_space
          (((contMDiffAt_extChartAt' (by simpa [κ] using hr)).comp r
            contMDiffAt_snd).contMDiffWithinAt)
      exact ((contMDiffOn_extChartAt_symm p).comp h1 fun r hr => htgt _ _ (κ.map_source hr)) q hq
    · have hqC : q.2 ∉ C := fun h => hq <| by
        obtain ⟨z, hz, hzq⟩ := h
        rw [← hzq]
        exact κ.map_target (hWt z ⟨hz.2, hrball hz.1⟩).1
      exact contMDiffAt_snd.congr_of_eventuallyEq <| eventually_of_mem
        ((hCc.isOpen_compl.preimage continuous_snd).mem_nhds hqC) fun r hr => hid r.1 r.2 hr
  have htgt : ∀ (F G : ℝ × E → E), (∀ v, ∀ z ∈ R, F (v, z) ∈ R ∧ G (v, F (v, z)) = z) →
      (∀ v, ∀ z ∈ R, z ∉ Metric.closedBall y r → F (v, z) = z ∧ G (v, z) = z) →
      ∀ v, ∀ z ∈ κ.target, F (v, z) ∈ κ.target := fun F G h h' v z hz => by
    have hzR : z ∈ R := extChartAt_target_subset_range p hz
    by_cases hzb : z ∈ Metric.closedBall y r
    · obtain ⟨hFR, hGF⟩ := h v z hzR
      by_cases hFb : F (v, z) ∈ Metric.closedBall y r
      · exact (hWt _ ⟨hFR, hrball hFb⟩).1
      · rw [(h' v _ hFR hFb).2] at hGF
        rwa [hGF]
    · rwa [(h' v z hzR hzb).1]
  have hFt := htgt F G (fun v z hz => ⟨(hFG v z hz).1, (hFG v z hz).2.2.1⟩)
    fun v z hz h => hfix v z hz (Or.inr (Or.inl h))
  have hGt := htgt G F (fun v z hz => ⟨(hFG v z hz).2.1, (hFG v z hz).2.2.2⟩)
    fun v z hz h => (hfix v z hz (Or.inr (Or.inl h))).symm
  obtain ⟨hFl, hFid⟩ :=
    hlift F hF (fun v z hz h => (hfix v z hz (Or.inr (Or.inl h))).1) hFt
  obtain ⟨hGl, -⟩ := hlift G hG (fun v z hz h => (hfix v z hz (Or.inr (Or.inl h))).2) hGt
  have hinv : ∀ (F G : ℝ × E → E), (∀ v, ∀ z ∈ κ.target, F (v, z) ∈ κ.target) →
      (∀ v, ∀ z ∈ R, G (v, F (v, z)) = z) → ∀ v x, lift G v (lift F v x) = x :=
      fun F G h h' v x => by
    by_cases hs : x ∈ κ.source
    · have hz := h v _ (κ.map_source hs)
      simp only [lift, if_pos hs, if_pos (κ.map_target hz), κ.right_inv hz,
        h' v _ (hκR _)]
      exact κ.left_inv hs
    · simp [lift, hs]
  refine ⟨fun v => ⟨⟨lift F v, lift G v, hinv F G hFt (fun v z hz => (hFG v z hz).2.2.1) v,
    hinv G F hGt (fun v z hz => (hFG v z hz).2.2.2) v⟩,
    hFl.comp (contMDiff_const.prodMk contMDiff_id),
    hGl.comp (contMDiff_const.prodMk contMDiff_id)⟩, hFl, hGl, fun v x hx => ?_, fun v t ht => ?_⟩
  · show lift F v x = x
    by_cases hs : x ∈ κ.source
    · rcases hx with hx | hx | hx
      · simp only [lift, if_pos hs]
        rw [(hfix v _ (hκR _) (Or.inl ⟨subset_closure (hκR _), fun h =>
          (J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
            ((Canon.Skein.isInteriorPoint_iff_extChartAt hs).2 h)⟩)).1, κ.left_inv hs]
      · exact hFid v x fun h => hx (hCU h)
      · simp only [lift, if_pos hs]
        rw [(hfix v _ (hκR _) (Or.inr (Or.inr hx))).1, κ.left_inv hs]
    · simp [lift, hs]
  · have htε : t ∈ Icc 0 ε := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have htη : t ∈ Icc 0 η := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hτ' : clip (τ v) = τ v :=
      hclip0 _ ((hτδ v).le.trans (min_le_right _ _))
    have hmem : ∀ s, |s - s₀| ≤ 1 / 2 → Ψ i (s, fromEnd b t) ∈ κ.source ∧
        Ψ i (s, fromEnd b t) ∈ U := fun s hs => by
      obtain ⟨h1, h2⟩ := hsub s (hclip0 s hs ▸ hclipI s) t htη
      have h3 := (hWt _ ⟨hκR _, h2⟩).2
      rw [κ.left_inv h1] at h3
      exact ⟨h1, h3⟩
    obtain ⟨hs0, hU0⟩ := hmem s₀ (by norm_num)
    obtain ⟨hsv, hUv⟩ := hmem (τ v) ((hτδ v).le.trans (min_le_right _ _))
    refine ⟨hU0, hUv, ?_⟩
    show lift F v _ = _
    have h := hmap v t htε
    simp only [cc, hτ', hclip0 s₀ (by norm_num)] at h
    simp only [lift, if_pos hs0, h]
    exact κ.left_inv hsv

/-- Isotopic links with arcs are equivalent: an ambient isotopy that fixes the boundary carries
the one to the other. -/
theorem Equivalent.of_isIsotopic {γ γ' : Link J M P c}
    (h : γ.toProperLink.IsIsotopic γ'.toProperLink) : γ.Equivalent γ' := by
  classical
  obtain ⟨Φ, Ψ, hΦ, hΨ, hfam, hend0, h01, k01⟩ :=
    Canon.ProperLink.isIsotopic_iff_isotopyStep.1 h
  have hend : ∀ i b u, Ψ i (u, fromEnd b 0) = P (i, b) := fun i b u => by
    cases b
    · simpa [fromEnd, γ.arc_zero] using (hend0 i u).1
    · simpa [fromEnd, γ.arc_one] using (hend0 i u).2
  have hPb : ∀ e, J.IsBoundaryPoint (P e) := fun e => by
    rw [← hend e.1 e.2 0]
    exact ((hfam 0).arc_boundary e.1 _ (fromEnd_mem_Icc (by simp))).2 (fromEnd_zero_mem e.2)
  let Carried : ℝ → ℝ → Prop := fun u w => ∃ ψ : ℝ → M ≃ₘ⟮J, J⟯ M,
    ContMDiff (𝓘(ℝ).prod J) J ∞ (fun q : ℝ × M => ψ q.1 q.2) ∧ (∀ x, ψ 0 x = x) ∧
    (∀ v x, J.IsBoundaryPoint x → ψ v x = x) ∧ (∀ j t, ψ 1 (Φ j (u, t)) = Φ j (w, t)) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ψ 1 (Ψ i (u, t)) = Ψ i (w, t)
  suffices hc : Carried 0 1 by
    obtain ⟨ψ, hψ, hψ0, hψb, hψc, hψa⟩ := hc
    refine ⟨ψ, hψ, Diffeomorph.ext hψ0, fun v e => hψb v _ (hPb e),
      fun i => ⟨Diffeomorph.refl _ _ _, rfl, fun t => ?_⟩,
      fun j => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s => ?_⟩⟩
    · have h := hψa i t t.2
      rw [(k01 i t t.2).1, (k01 i t t.2).2] at h
      simpa using h.symm
    · have h := hψc j ((2 * Real.pi)⁻¹ * s)
      rw [(h01 j _).1, (h01 j _).2, toProperLink_circle, toProperLink_circle,
        mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h
      simpa using h.symm
  refine isPreconnected_univ.induction₂ Carried (fun u₀ _ => ?_) ?_ ?_ (mem_univ _) (mem_univ _)
  rotate_left
  · rintro x y z - - - ⟨ψ, hψ, hψ0, hψb, hψc, hψa⟩ ⟨χ, hχ, hχ0, hχb, hχc, hχa⟩
    exact ⟨fun v => (ψ v).trans (χ v), hχ.comp (contMDiff_fst.prodMk hψ),
      fun x => by simp [hψ0, hχ0], fun v x hx => by simp [hψb v x hx, hχb v x hx],
      fun j t => by simp [hψc, hχc], fun i t ht => by simp [hψa i t ht, hχa i t ht]⟩
  · rintro x y - - ⟨ψ, hψ, hψ0, hψb, hψc, hψa⟩
    refine ⟨fun v => (ψ 1).symm.trans (ψ (1 - v)), ?_, fun x => by simp, fun v x hx => ?_,
      fun j t => ?_, fun i t ht => ?_⟩
    · exact hψ.comp ((contMDiff_const.sub contMDiff_fst).prodMk
        ((ψ 1).symm.contMDiff.comp contMDiff_snd))
    · have : (ψ 1).symm x = x := by
        conv_lhs => rw [← hψb 1 x hx]
        exact (ψ 1).symm_apply_apply x
      simp [this, hψb _ x hx]
    · simp [← hψc, hψ0]
    · simp [← hψa i t ht, hψ0]
  rw [nhdsWithin_univ]
  -- separate the ends
  have hPinj : Injective P := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ hh
    rw [← hend i b 0, ← hend i' b' 0] at hh
    obtain ⟨rfl, hbb⟩ := (hfam 0).arc_injective i i' _ (fromEnd_mem_Icc (by simp)) _
      (fromEnd_mem_Icc (by simp)) hh
    cases b <;> cases b' <;> simp [fromEnd] at hbb <;> rfl
  obtain ⟨U, hU, hUd⟩ := (finite_range P).t2_separation
  choose δ hδ ε hε hpush using fun e => exists_diffeomorph_push γ hΨ hfam hend e u₀
    ((hU (P e)).2.mem_nhds (hU (P e)).1)
  obtain ⟨d, ε₀, hd, hdle, hε₀, hε₀le, hε₀2⟩ :
      ∃ d ε₀ : ℝ, 0 < d ∧ (∀ e, d ≤ δ e) ∧ 0 < ε₀ ∧ (∀ e, ε₀ ≤ ε e) ∧ ε₀ ≤ 1 / 2 := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ e, d ≤ δ e ∧ d ≤ ε e := eventually_all.2 fun e =>
      nhdsWithin_le_nhds ((eventually_le_nhds (hδ e)).and (eventually_le_nhds (hε e).1))
    obtain ⟨d, ⟨hd, hd2⟩, hd0⟩ := ((h1.and (nhdsWithin_le_nhds
      (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).and self_mem_nhdsWithin).exists
    exact ⟨d, d, hd0, fun e => (hd e).1, hd0, fun e => (hd e).2, hd2⟩
  filter_upwards [Metric.ball_mem_nhds u₀ hd] with w hw
  set τ : ℝ → ℝ := fun v => u₀ + Real.smoothTransition v * (w - u₀) with hτdef
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτd : ∀ v, |τ v - u₀| < d := fun v => by
    rw [hτdef]
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg v)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one v)).trans_lt
      (by simpa [Real.dist_eq] using hw)
  choose θ hθ hθs hθfix hθmap using fun e => hpush e τ hτ fun v => (hτd v).trans_le (hdle e)
  have hUne : ∀ e e', e ≠ e' → ∀ x ∈ U (P e), x ∉ U (P e') := fun e e' hne x hx hx' =>
    (hUd (mem_range_self e) (mem_range_self e') (hPinj.ne hne)).le_bot ⟨hx, hx'⟩
  have hall : ∀ l : List (Fin a × Bool), l.Nodup → ∃ Θ : ℝ → M ≃ₘ⟮J, J⟯ M,
      ContMDiff (𝓘(ℝ).prod J) J ∞ (fun q : ℝ × M => Θ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod J) J ∞ (fun q : ℝ × M => (Θ q.1).symm q.2) ∧
      (∀ v x, J.IsBoundaryPoint x ∨ τ v = u₀ ∨ (∃ e ∉ l, x ∈ U (P e)) → Θ v x = x) ∧
      ∀ e ∈ l, ∀ v, ∀ t ∈ Icc 0 ε₀,
        Θ v (Ψ e.1 (u₀, fromEnd e.2 t)) = Ψ e.1 (τ v, fromEnd e.2 t) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, contMDiff_snd,
        fun _ _ _ => rfl, by simp⟩
    | cons e l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨Θ, h1, h2, h3, h4⟩ := ih hnd.2
      refine ⟨fun v => (Θ v).trans (θ e v), (hθ e).comp (contMDiff_fst.prodMk h1),
        h2.comp (contMDiff_fst.prodMk (hθs e)), fun v x hx => ?_, fun e' he' v t ht => ?_⟩
      · have hx1 : Θ v x = x := h3 v x <| by
          rcases hx with hx | hx | ⟨e', he', hx⟩
          exacts [Or.inl hx, Or.inr (Or.inl hx),
            Or.inr (Or.inr ⟨e', fun h => he' (List.mem_cons_of_mem _ h), hx⟩)]
        show θ e v (Θ v x) = x
        rw [hx1]
        refine hθfix e v x ?_
        rcases hx with hx | hx | ⟨e', he', hx⟩
        exacts [Or.inl hx, Or.inr (Or.inr hx), Or.inr (Or.inl fun hx' =>
          hUne e' e (fun h => he' (h ▸ List.mem_cons_self)) x hx hx')]
      · show θ e v (Θ v _) = _
        have htE : ∀ e, t ∈ Icc 0 (ε e) := fun e => ⟨ht.1, ht.2.trans (hε₀le e)⟩
        rcases List.mem_cons.1 he' with rfl | hel
        · obtain ⟨hm0, -, hm⟩ := hθmap e' v t (htE e')
          rw [h3 v _ (Or.inr (Or.inr ⟨e', hnd.1, hm0⟩)), hm]
        · rw [h4 e' hel v t ht]
          exact hθfix e v _ (Or.inr (Or.inl fun hx' =>
            hUne e' e (fun h => hnd.1 (h ▸ hel)) _ (hθmap e' v t (htE e')).2.1 hx'))
  obtain ⟨Θ, hΘ, hΘs, hΘfix, hΘmap⟩ := hall Finset.univ.toList (Finset.nodup_toList _)
  have hΘfix' : ∀ v x, J.IsBoundaryPoint x → (Θ v).symm x = x := fun v x hx => by
    conv_lhs => rw [← hΘfix v x (Or.inl hx)]
    exact (Θ v).symm_apply_apply x
  -- the family that rests near the ends
  set Φ' : Fin c → ℝ × ℝ → M := fun j q => (Θ q.1).symm (Φ j (τ q.1, q.2))
  set Ψ' : Fin a → ℝ × ℝ → M := fun i q =>
    (Θ q.1).symm (Ψ i (τ q.1, (projIcc 0 1 zero_le_one q.2 : Icc (0 : ℝ) 1)))
  have hΦ' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ' j) := fun j =>
    hΘs.comp (contDiff_fst.contMDiff.prodMk
      ((hΦ j).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd).contMDiff))
  have hΨ' : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ' i) (univ ×ˢ Icc 0 1) := fun i => by
    refine (hΘs.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk ((hΨ i).comp
      ((hτ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩))).congr fun q hq => ?_
    simp [Ψ', projIcc_of_mem _ hq.2]
  have hfam' : ∀ v, Canon.IsProperLinkFamily J (fun j t => Φ' j (v, t))
      fun i t => Ψ' i (v, t) := fun v => by
    have h := ((γ.ofProperLink ⟨_, _, hfam (τ v)⟩ fun i b => hend i b _).mapDiffeomorph
      (Θ v).symm fun e => hΘfix' v _ (hPb e)).isProperLinkFamily
    simp only [mapDiffeomorph_arc, mapDiffeomorph_toFun, ofProperLink_arc, ofProperLink_toFun,
      inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h
    exact h
  obtain ⟨T, hTc, hTa⟩ := Canon.ProperLink.exists_motion_of_family hΦ' hΨ' hfam' hε₀
    (fun i v v' t ht hout => by
      suffices hv : ∀ v, Ψ' i (v, t) = Ψ i (u₀, t) by rw [hv, hv]
      intro v
      obtain ⟨b, hb⟩ : ∃ b, fromEnd b t ∈ Icc 0 ε₀ := by
        rcases le_or_gt t ε₀ with h | h
        · exact ⟨false, by simp [fromEnd, ht.1, h]⟩
        · refine ⟨true, ?_⟩
          simp only [fromEnd, if_true, mem_Icc]
          refine ⟨by linarith [ht.2], ?_⟩
          by_contra h'
          exact hout ⟨h, by linarith⟩
      have h := hΘmap (i, b) (Finset.mem_toList.2 (Finset.mem_univ _)) v _ hb
      rw [fromEnd_fromEnd] at h
      simp only [Ψ', projIcc_of_mem _ ht, ← h, Diffeomorph.symm_apply_apply]) 0 1
  have hτ0 : τ 0 = u₀ := by simp [hτdef]
  have hτ1 : τ 1 = w := by simp [hτdef, Real.smoothTransition.one]
  have hΘ0 : ∀ x, (Θ 0).symm x = x := fun x => by
    conv_lhs => rw [← hΘfix 0 x (Or.inr (Or.inl hτ0))]
    exact (Θ 0).symm_apply_apply x
  let T' : ℝ → M ≃ₘ⟮J, J⟯ M := fun v => ⟨⟨T.toFun v, T.invFun v, T.left_inv v, T.right_inv v⟩,
    T.contMDiff_toFun_apply v, T.contMDiff_invFun_apply v⟩
  refine ⟨fun v => (T' v).trans (Θ v), hΘ.comp (contMDiff_fst.prodMk T.contMDiff_toFun),
    fun x => ?_, fun v x hx => ?_, fun j t => ?_, fun i t ht => ?_⟩
  · show Θ 0 (T.toFun 0 x) = x
    rw [T.zero, hΘfix 0 x (Or.inr (Or.inl hτ0))]
  · show Θ v (T.toFun v x) = x
    rw [show T.toFun v x = x from (T.boundary v x hx).eq_of_nhds, hΘfix v x (Or.inl hx)]
  · show Θ 1 (T.toFun 1 (Φ j (u₀, t))) = _
    have := hTc j t
    simp only [Φ', hΘ0, hτ0, hτ1] at this
    rw [this, Diffeomorph.apply_symm_apply]
  · show Θ 1 (T.toFun 1 (Ψ i (u₀, t))) = _
    have := hTa i t ht
    simp only [Ψ', projIcc_of_mem _ ht, hΘ0, hτ0, hτ1] at this
    rw [this, Diffeomorph.apply_symm_apply]

/-- Two links are equivalent exactly when the corresponding links of `Canon.ProperLink` are
isotopic. -/
theorem equivalent_iff_isIsotopic {γ γ' : Link J M P c} :
    γ.Equivalent γ' ↔ γ.toProperLink.IsIsotopic γ'.toProperLink :=
  ⟨Equivalent.isIsotopic_toProperLink, Equivalent.of_isIsotopic⟩

/-- Converting a link of `Canon.ProperLink` there and back gives an isotopic link. -/
theorem isIsotopic_toProperLink_ofProperLink (γ : Link J M P c) (L : Canon.ProperLink J M c a)
    (h : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) :
    (γ.ofProperLink L h).toProperLink.IsIsotopic L :=
  Canon.ProperLink.isIsotopic_of_eqOn
    (fun j t => by
      rw [toProperLink_circle, ofProperLink_toFun,
        inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)])
    fun i t ht => by simp [projIcc_of_mem _ ht]

/-- The converted link covers the same points. -/
theorem carrier_ofProperLink (γ : Link J M P c) (L : Canon.ProperLink J M c a)
    (h : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) : (γ.ofProperLink L h).carrier = L.image := by
  rw [← image_toProperLink]
  simp only [Canon.ProperLink.image, image_toProperLink_arc, range_toProperLink_circle]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun j => ?_) (iUnion_congr fun i => ?_)
  · exact (mul_left_surjective₀ (a := (2 * Real.pi)⁻¹) (by positivity)).range_comp (L.circle j)
  · exact (image_eq_range _ _).symm

end Link

end Clasper
