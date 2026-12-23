/-
Readings of diffeomorphic decorated cobordisms are diffeomorphic.
-/
import Canon.Bridge.Proofs.CGP.Graph.Transition
import Canon.Bridge.Proofs.CGP.State.UnionTranslation
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Readings of diffeomorphic decorated cobordisms

A diffeomorphism of decorated cobordisms takes the squares of the one figure onto those of the
other after homeomorphisms of the unit square that keep the two bases.  Squares are smooth
embeddings, so these homeomorphisms are the restrictions of changes of parameter that keep the
bases, and decorated cobordisms of the other part of the library that read diffeomorphic decorated cobordisms
are diffeomorphic.

## Main results

* `CGP.CobordismGraph.exists_isBaseChange_of_isSameCoupon`: the changes of parameter.
* `CGP.DecoratedCobordism.IsReading.isDiffeomorphic_of_isDiffeomorphic`: readings of diffeomorphic
  decorated cobordisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter QuantumGroup UnrolledSl2
open RibbonGraphB (unitSquare openCube)
open AlgebraicTopology

noncomputable section

namespace CGP

/-- Changes of parameter that keep the bases compose. -/
theorem IsBaseChange.comp {ρ σ : ℝ × ℝ → ℝ × ℝ} (h : IsBaseChange ρ) (h' : IsBaseChange σ) :
    IsBaseChange (ρ ∘ σ) := by
  refine ⟨h.contDiff.comp h'.contDiff, h.bijOn.comp h'.bijOn, fun q hq hb => ?_,
    fun q h1 h2 => ?_, fun q hq hb => ?_⟩
  · have e := h'.level q hq hb
    show (ρ (σ q)).2 = q.2
    rw [h.level _ (h'.bijOn.mapsTo hq) (by rwa [e]), e]
  · show ρ (σ q) = q
    rw [h'.corner q h1 h2, h.corner q h1 h2]
  · have e := h'.level q hq hb
    rw [fderiv_comp q (h.contDiff.differentiable (by simp) _)
        (h'.contDiff.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, h'.fderiv_horizontal hq hb,
      show ((fderiv ℝ σ q (1, 0)).1, (0 : ℝ)) =
        (fderiv ℝ σ q (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, Prod.smul_fst]
    exact mul_pos (h'.pos q hq hb) (h.pos _ (h'.bijOn.mapsTo hq) (by rwa [e]))

/-- The identity is a change of parameter along horizontal lines. -/
theorem isLevelChange_id : IsLevelChange id :=
  ⟨contDiff_id, bijOn_id _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩

/-- A smooth embedding of the square kept in a set, composed with a smooth map of the set, is the
restriction of a smooth map of the plane. -/
theorem exists_contDiff_eqOn_comp {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hθ : ContDiffOn ℝ ∞ θ V)
    (hsq : MapsTo f unitSquare V) :
    ∃ F : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ F ∧ EqOn F (θ ∘ f) unitSquare := by
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open
    (hV.preimage hf.continuous) hsq
  obtain ⟨ρ, hρ, hρid, hρmem⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  have hκ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ρ q.1, ρ q.2) :=
    (hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd)
  refine ⟨θ ∘ fun q => f (ρ q.1, ρ q.2), hθ.comp_contDiff (hf.comp hκ) fun q => hδV ?_,
    fun q hq => by simp [hρid _ hq.1, hρid _ hq.2]⟩
  refine Metric.mem_cthickening_of_dist_le _
    ((projIcc (0 : ℝ) 1 zero_le_one (ρ q.1) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (ρ q.2) : ℝ))
    δ _ ⟨Subtype.prop _, Subtype.prop _⟩ ?_
  have key : ∀ x : ℝ, x ∈ Icc (-δ) (1 + δ) →
      dist x (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ δ := fun x hx => by
    rw [coe_projIcc, Real.dist_eq, abs_le]
    rcases le_total x 0 with h | h <;> rcases le_total x 1 with h' | h' <;>
      simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one] <;>
      constructor <;> linarith [hx.1, hx.2]
  exact max_le (key _ (hρmem _)) (key _ (hρmem _))

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W W' : BordismB S.surface S'.surface} {T : CobordismGraph (S := S) (S' := S') W}
  {T' : CobordismGraph (S := S) (S' := S') W'}

/-- Between two embeddings a diffeomorphism is a smooth map of open sets of space. -/
theorem exists_transition (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (h : T.nhd.Nonempty) (h' : T'.nhd.Nonempty) :
    ∃ (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ)), IsOpen V ∧
      (∀ p, p ∈ V ↔ p ∈ T.nhd ∧ ψ (T.chart h p) ∈ T'.chart h' '' T'.nhd) ∧
      ContDiffOn ℝ ∞ θ V ∧ (∀ p ∈ V, θ p ∈ T'.nhd ∧ T'.chart h' (θ p) = ψ (T.chart h p)) ∧
      ∀ p ∈ V, Injective (fderiv ℝ θ p) := by
  have : IsManifold (𝓡∂ (2 + 1)) 1 W'.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hld : ∀ p ∈ T'.nhd,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T'.chart h') p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (T'.isOpen_nhd.mem_nhds hp) fun q hq =>
        (T'.contMDiffOn_chart h').contMDiffAt (T'.isOpen_nhd.mem_nhds hq))
      (T'.bijective_mfderiv_chart h' hp)
  have hopen : IsOpen (T'.chart h' '' T'.nhd) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, he⟩ := hld p hp
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_source_inter
      T'.isOpen_nhd).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (he hpΦ).symm⟩) ?_
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨q, hq', he hq⟩
  set V := T.nhd ∩ (ψ ∘ T.chart h) ⁻¹' (T'.chart h' '' T'.nhd) with hV
  set θ := invFunOn (T'.chart h') T'.nhd ∘ ψ ∘ T.chart h with hθdef
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ψ ∘ T.chart h) T.nhd :=
    ψ.contMDiff.comp_contMDiffOn (T.contMDiffOn_chart h)
  have hVo : IsOpen V := hsm.continuousOn.isOpen_inter_preimage T.isOpen_nhd hopen
  have hθV : ∀ p ∈ V, θ p ∈ T'.nhd ∧ T'.chart h' (θ p) = ψ (T.chart h p) := fun p hp =>
    ⟨invFunOn_mem hp.2, invFunOn_eq hp.2⟩
  have hθ : ∀ p ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ θ p := by
    rintro p ⟨hp, q, hq, hqp⟩
    have hi := (Manifold.isLocalDiffeomorphAt_invFunOn T'.isOpen_nhd (T'.injOn_chart h') hq
      (hld q hq)).contMDiffAt
    rw [hqp] at hi
    exact hi.comp p (hsm.contMDiffAt (T.isOpen_nhd.mem_nhds hp))
  refine ⟨θ, V, hVo, fun p => Iff.rfl,
    fun p hp => (contMDiffAt_iff_contDiffAt.1 (hθ p hp)).contDiffWithinAt, hθV, fun p hp => ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ψ ∘ T.chart h) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T'.chart h' ∘ θ) p :=
    (eventuallyEq_of_mem (hVo.mem_nhds hp) fun q hq => ((hθV q hq).2).symm :
      ψ ∘ T.chart h =ᶠ[𝓝 p] T'.chart h' ∘ θ).mfderiv_eq
  rw [mfderiv_comp p (ψ.mdifferentiable (by simp) _)
      (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hp.1)).mdifferentiableAt
        (by simp)),
    mfderiv_comp p (((T'.contMDiffOn_chart h').contMDiffAt
      (T'.isOpen_nhd.mem_nhds (hθV p hp).1)).mdifferentiableAt (by simp))
      ((hθ p hp).mdifferentiableAt (by simp))] at hd
  intro u v huv
  refine (T.bijective_mfderiv_chart h hp.1).injective
    ((ψ.mfderivToContinuousLinearEquiv (by simp) _).injective ?_)
  refine (DFunLike.congr_fun hd u).trans (Eq.trans ?_ (DFunLike.congr_fun hd v).symm)
  exact congrArg (⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T'.chart h') (θ p)))
    (by rw [mfderiv_eq_fderiv]; exact huv)

/-- **Squares that are one coupon differ by a change of parameter that keeps the bases.** -/
theorem exists_isBaseChange_of_isSameCoupon
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (h : T.nhd.Nonempty) (h' : T'.nhd.Nonempty) (c : Fin T.diagram.graph.coupons)
    (c' : Fin T'.diagram.graph.coupons)
    (hs : RibbonGraphB.IsSameCoupon (ψ ∘ T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c))
      (T'.chart h' ∘ unitSquare.domRestrict (T'.diagram.plaque c'))) :
    ∃ σ, IsBaseChange σ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      ψ (T.chart h (T.diagram.plaque c q)) = T'.chart h' (T'.diagram.plaque c' (σ q)) := by
  obtain ⟨ρ, hρ, hb, hm⟩ := hs.symm
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have hmem : ∀ q ∈ unitSquare, T.diagram.plaque c q ∈ T.nhd := fun q hq =>
    T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩),
      T.diagram.plaque_mem_openCube c q hq⟩
  have hmem' : ∀ q ∈ unitSquare, T'.diagram.plaque c' q ∈ T'.nhd := fun q hq =>
    T'.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c', mem_image_of_mem _ hq⟩),
      T'.diagram.plaque_mem_openCube c' q hq⟩
  obtain ⟨θ, V, hV, hVmem, hθ, hθV, hθd⟩ := exists_transition ψ h h'
  have hplaque : ∀ q (hq : q ∈ unitSquare), T.diagram.plaque c q ∈ V ∧
      θ (T.diagram.plaque c q) = T'.diagram.plaque c' (ρ ⟨q, hq⟩) := fun q hq => by
    have e : ψ (T.chart h (T.diagram.plaque c q)) =
        T'.chart h' (T'.diagram.plaque c' (ρ ⟨q, hq⟩)) := hρ ⟨q, hq⟩
    have hqV := (hVmem _).2 ⟨hmem q hq, _, hmem' _ (ρ ⟨q, hq⟩).2, e.symm⟩
    exact ⟨hqV, T'.injOn_chart h' (hθV _ hqV).1 (hmem' _ (ρ ⟨q, hq⟩).2)
      ((hθV _ hqV).2.trans e)⟩
  obtain ⟨F, hF, hFe⟩ := exists_contDiff_eqOn_comp (T.diagram.plaque_contDiff c) hV hθ
    fun q hq => (hplaque q hq).1
  obtain ⟨L, hL, hLK⟩ := RibbonGraphB.exists_leftInverse_square (T'.diagram.plaque_contDiff c')
    (fun p hp q hq hpq => (T'.diagram.plaque_injective c' c' p q hp hq hpq).2)
    fun p hp => T'.diagram.plaque_immersion c' p hp
  set σ := L ∘ F with hσdef
  have key : ∀ q (hq : q ∈ unitSquare), σ q = ρ ⟨q, hq⟩ := fun q hq => by
    show L (F q) = _
    rw [hFe hq]
    exact (congrArg L (hplaque q hq).2).trans (hLK _ (ρ ⟨q, hq⟩).2)
  have hmaps : MapsTo σ unitSquare unitSquare := fun q hq => by
    rw [key q hq]
    exact (ρ ⟨q, hq⟩).2
  have hbij : BijOn σ unitSquare unitSquare := by
    refine ⟨hmaps, fun a ha b hb e => ?_, fun p hp => ⟨(ρ.symm ⟨p, hp⟩).1,
      (ρ.symm ⟨p, hp⟩).2, ?_⟩⟩
    · rw [key a ha, key b hb] at e
      exact congrArg Subtype.val (ρ.injective (Subtype.ext e))
    · rw [key _ (ρ.symm ⟨p, hp⟩).2, Subtype.coe_eta, ρ.apply_symm_apply]
  have hlevel : ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → (σ q).2 = q.2 := fun q hq hb' => by
    rw [key q hq]
    rcases hb' with e | e
    · rw [e]
      exact (hb ⟨q, hq⟩).1.2 e
    · rw [e]
      exact (hb ⟨q, hq⟩).2.2 e
  refine ⟨σ, ⟨hL.comp hF, hsq ▸ hbij, fun q hq => hlevel q (hsq ▸ hq), fun q h1 h2 => ?_,
    fun q hq hb' => ?_⟩, fun q hq => ?_⟩
  · have hq : q ∈ unitSquare := by
      obtain ⟨x, y⟩ := q
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [unitSquare]
    rw [key q hq, RibbonGraphB.coupon_reparam_corner hb hm ⟨q, hq⟩ h1 h2]
  · have hq' : q ∈ unitSquare := hsq.superset hq
    have hd : ∀ x, HasDerivAt (fun x => σ (x, q.2)) (fderiv ℝ σ (x, q.2) (1, 0)) x := fun x =>
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, q.2)) x
        ((hL.comp hF).differentiable (by simp) (x, q.2)).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x q.2))
    have hmono : MonotoneOn (fun x => (σ (x, q.2)).1) (Icc 0 1) := fun a ha b hb₂ hab => by
      show (σ (a, q.2)).1 ≤ (σ (b, q.2)).1
      rw [key (a, q.2) ⟨ha, hq'.2⟩, key (b, q.2) ⟨hb₂, hq'.2⟩]
      exact hm _ _ rfl hb' hab
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) q.1 := uniqueDiffOn_Icc zero_lt_one _ hq'.1
    have hfst : HasDerivAt (fun x => (σ (x, q.2)).1) (fderiv ℝ σ q (1, 0)).1 q.1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.1 (hd q.1)
    have hsnd : HasDerivAt (fun x => (σ (x, q.2)).2) (fderiv ℝ σ q (1, 0)).2 q.1 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.1 (hd q.1)
    have hw := hfst.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have h0 : 0 ≤ (fderiv ℝ σ q (1, 0)).1 := by
      have := hw.derivWithin hu
      rw [← this]
      exact hmono.derivWithin_nonneg
    refine lt_of_le_of_ne h0 fun e => ?_
    have h2 : (fderiv ℝ σ q (1, 0)).2 = 0 :=
      hu.eq_deriv _ hsnd.hasDerivWithinAt
        ((hasDerivWithinAt_const q.1 (Icc (0 : ℝ) 1) q.2).congr
          (fun x hx => hlevel (x, q.2) ⟨hx, hq'.2⟩ hb') (hlevel q hq' hb'))
    have hz : fderiv ℝ σ q (1, 0) = 0 := Prod.ext e.symm h2
    -- the square after the change of parameter is immersed
    have hK : fderiv ℝ F q = fderiv ℝ (T'.diagram.plaque c' ∘ σ) q :=
      RibbonGraphB.Diagram.fderiv_eq_of_eqOn_unitSquare (hF.differentiable (by simp))
        (((T'.diagram.plaque_contDiff c').comp (hL.comp hF)).differentiable (by simp))
        (fun p hp => (hFe hp).trans ((hplaque p hp).2.trans
          (congrArg (T'.diagram.plaque c') (key p hp).symm))) hq'
    have hFK : fderiv ℝ F q (1, 0) =
        fderiv ℝ θ (T.diagram.plaque c q) (fderiv ℝ (T.diagram.plaque c) q (1, 0)) := by
      have e₁ : fderivWithin ℝ F unitSquare q =
          fderivWithin ℝ (θ ∘ T.diagram.plaque c) unitSquare q :=
        fderivWithin_congr hFe (hFe hq')
      have hθa : DifferentiableAt ℝ θ (T.diagram.plaque c q) :=
        (hθ.contDiffAt (hV.mem_nhds (hplaque q hq').1)).differentiableAt (by simp)
      have hu' : UniqueDiffWithinAt ℝ unitSquare q := (UniqueDiffOn.prod
        uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq'
      have hg := (T.diagram.plaque_contDiff c).differentiable (by simp) q
      rw [(hF.differentiable (by simp) q).fderivWithin hu',
        (hθa.comp q hg).fderivWithin hu', fderiv_comp q hθa hg] at e₁
      exact DFunLike.congr_fun e₁ _
    rw [hK, fderiv_comp q ((T'.diagram.plaque_contDiff c').differentiable (by simp) _)
      ((hL.comp hF).differentiable (by simp) _), ContinuousLinearMap.comp_apply, hz,
      map_zero] at hFK
    have h3 := T.diagram.plaque_immersion c q hq'
      ((hθd _ (hplaque q hq').1 (hFK.symm.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h3)
  · rw [key q (hsq.superset hq)]
    exact hρ ⟨q, hsq.superset hq⟩

end CobordismGraph

attribute [local instance] Bridge.weightRibbon

namespace DecoratedCobordism

variable [r.AtLeastTwo] {M M' : DecoratedCobordism S S'}
  {W W' : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}
  {J' : M'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W'.Carrier}

/-- **Readings of diffeomorphic decorated cobordisms are diffeomorphic.** -/
theorem IsReading.isDiffeomorphic_of_isDiffeomorphic (h : M.IsReading W J)
    (h' : M'.IsReading W' J') (e : M.IsDiffeomorphic M') : W.IsDiffeomorphic W' := by
  obtain ⟨ψ, hψ, ⟨hfig, hsame, hsame'⟩, hc, hw⟩ := e
  let φ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ W'.Carrier :=
    (J.symm.trans ψ).trans J'
  have hφ : ∀ x, φ (J x) = J' (ψ x) := fun x => by simp [φ]
  have hin : ∀ x, φ (W.bordism.inFace x) = W'.bordism.inFace x := fun x => by
    rw [← h.inFace x, ← h'.inFace x, hφ]
    refine congrArg J' ?_
    rw [toOtherDiffeomorph_symm_inFace, toOtherDiffeomorph_symm_inFace]
    exact hψ.apply_inEnd x
  have hout : ∀ y, φ (W.bordism.outFace y) = W'.bordism.outFace y := fun y => by
    rw [← h.outFace y, ← h'.outFace y, hφ]
    refine congrArg J' ?_
    rw [toOtherDiffeomorph_symm_outFace, toOtherDiffeomorph_symm_outFace]
    exact hψ.apply_outEnd y
  have himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ p) := fun p =>
    (φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  obtain ⟨hf, hf'⟩ := freeEndsLie_map W W' φ hin hout himm
  have hstr := h.toIsFollowedBy.toIsStrandFollowedBy.map (T := M'.graph) (J := J') hψ.1 hfig φ hφ
    himm
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  -- corresponding squares
  have himage : ∀ {c c' d d'}, ∀ (hn : M.graph.nhd.Nonempty) (hn' : M'.graph.nhd.Nonempty)
      {ρ ρ' : ℝ × ℝ → ℝ × ℝ}, IsLevelChange ρ → IsLevelChange ρ' →
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, W.graph.coupon c q =
        J (M.graph.chart hn (M.graph.diagram.plaque d (ρ q)))) →
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, W'.graph.coupon c' q =
        J' (M'.graph.chart hn' (M'.graph.diagram.plaque d' (ρ' q)))) →
      RibbonGraphB.IsSameCoupon (ψ ∘ M.graph.chart hn ∘
          unitSquare.domRestrict (M.graph.diagram.plaque d))
        (M'.graph.chart hn' ∘ unitSquare.domRestrict (M'.graph.diagram.plaque d')) →
      ∃ σ, IsBaseChange σ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        φ (W.graph.coupon c q) = W'.graph.coupon c' (σ q) := by
    intro c c' d d' hn hn' ρ ρ' hρ hρ' hq hq' hs
    obtain ⟨σ₁, hσ₁, hσe⟩ :=
      CobordismGraph.exists_isBaseChange_of_isSameCoupon ψ hn hn' d d' hs
    obtain ⟨τ, hτ, hτe⟩ := isLevelChange_id.exists_comp_inverse hρ'
    refine ⟨τ ∘ σ₁ ∘ ρ, hτ.isBaseChange.comp (hσ₁.comp hρ.isBaseChange), fun q hqI => ?_⟩
    have h1 : σ₁ (ρ q) ∈ Icc (0 : ℝ × ℝ) 1 := hσ₁.bijOn.mapsTo (hρ.bijOn.mapsTo hqI)
    rw [hq q hqI, hφ, hσe _ (hρ.bijOn.mapsTo hqI), Function.comp_apply, Function.comp_apply,
      hq' _ (hτ.bijOn.mapsTo h1), hτe _ h1]
    rfl
  have hdata : ∀ (c : Fin W.graph.numCoupons), ∃ c' : Fin W'.graph.numCoupons,
      (∃ σ, IsBaseChange σ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        φ (W.graph.coupon c q) = W'.graph.coupon c' (σ q)) ∧
      ((W'.graph.label c').bottom = (W.graph.label c).bottom →
        (W'.graph.label c').top = (W.graph.label c).top →
          W'.graph.label c' = W.graph.label c) := by
    intro c
    obtain ⟨w, hwT, ⟨ρ, hρ, hq⟩, s, t, hX, hY, hl⟩ := h.coupon c
    obtain ⟨w', hw', harr, hcp⟩ := hsame (ψ ∘ w.1, w.2) ⟨w, hwT, rfl⟩
    obtain ⟨c', hc'⟩ := h'.coupon_surj w' hw'
    obtain ⟨w'', hw'', ⟨ρ', hρ', hq'⟩, s', t', hX', hY', hl'⟩ := h'.coupon c'
    obtain rfl : w'' = w' := by
      obtain ⟨q, hqI, e⟩ := hc'.superset
        (mem_image_of_mem J' (mem_range_self (⟨0, hsq.superset (left_mem_Icc.2 zero_le_one)⟩ :
          unitSquare)))
      rw [hq' q hqI (hsq.superset (hρ'.bijOn.mapsTo hqI))] at e
      exact M'.graph.figure_snd_eq hw'' hw' (J'.injective e)
    refine ⟨c', ?_, fun hb ht => ?_⟩
    · obtain ⟨hn, d, rfl⟩ := M.graph.exists_of_mem_figure_snd hwT
      obtain ⟨hn', d', rfl⟩ := M'.graph.exists_of_mem_figure_snd hw'
      exact himage hn hn' hρ hρ'
        (fun q hqI => hq q hqI (hsq.superset (hρ.bijOn.mapsTo hqI)))
        (fun q hqI => hq' q hqI (hsq.superset (hρ'.bijOn.mapsTo hqI))) hcp
    · rw [hl', hl] at hb ht ⊢
      have hobj : Injective (Prod.map (Bridge.toOtherModule r).obj (id : Bool → Bool)) :=
        Injective.prodMap (Bridge.moduleEquiv r).injective injective_id
      exact (Bridge.transfer r).boxLabel_eq (List.map_injective_iff.2 hobj hb)
        (List.map_injective_iff.2 hobj ht) harr
  choose f hσ hlab using hdata
  choose σ hσ hσe using hσ
  have hinj : ∀ {c c₂ : Fin W.graph.numCoupons}, W.graph.coupon c '' Icc (0 : ℝ × ℝ) 1 =
      W.graph.coupon c₂ '' Icc (0 : ℝ × ℝ) 1 → c = c₂ := by
    intro c c₂ e
    obtain ⟨q, hq, e'⟩ : W.graph.coupon c 0 ∈ W.graph.coupon c₂ '' Icc (0 : ℝ × ℝ) 1 :=
      e ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
    exact (congrArg Prod.fst (W.graph.injOn_coupon (x₁ := (c₂, q)) (x₂ := (c, 0)) hq
      (left_mem_Icc.2 zero_le_one) e')).symm
  have himg : ∀ c, φ '' (W.graph.coupon c '' Icc (0 : ℝ × ℝ) 1) =
      W'.graph.coupon (f c) '' Icc (0 : ℝ × ℝ) 1 := fun c => by
    rw [image_image, image_congr (hσe c), ← image_image (W'.graph.coupon (f c)),
      (hσ c).bijOn.image_eq]
  have hbij : Bijective f := by
    refine ⟨fun c c₂ e => hinj (φ.injective.image_injective ?_), fun c' => ?_⟩
    · exact (himg c).trans ((congrArg (fun k => W'.graph.coupon k '' Icc (0 : ℝ × ℝ) 1) e).trans
        (himg c₂).symm)
    obtain ⟨w', hw', ⟨ρ', hρ', hq'⟩, -⟩ := h'.coupon c'
    obtain ⟨_, ⟨w, hw₀, rfl⟩, -, ⟨ρ, hρe, -⟩⟩ := hsame' w' hw'
    obtain ⟨c, hc₀⟩ := h.coupon_surj w hw₀
    refine ⟨c, ?_⟩
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hm : W'.graph.coupon c' 0 ∈ φ '' (W.graph.coupon c '' Icc (0 : ℝ × ℝ) 1) := by
      rw [hc₀, hq' 0 h0 (hsq.superset (hρ'.bijOn.mapsTo h0)), hρe]
      exact ⟨_, mem_image_of_mem J (mem_range_self _), hφ _⟩
    rw [himg] at hm
    obtain ⟨q, hqI, e⟩ := hm
    exact congrArg Prod.fst (W'.graph.injOn_coupon (x₁ := (f c, q)) (x₂ := (c', 0)) hqI h0 e)
  have hcarried : Canon.EmbeddedRibbonGraph.IsCarriedBy φ W.graph W'.graph :=
    Canon.EmbeddedRibbonGraph.IsCarriedBy.trans (g := id) φ.contMDiff contMDiff_id
      (fun y => by rw [Canon.differential, mfderiv_id]; exact injective_id)
      (.of_tangentMap_eq (T' := W.graph.map φ.contMDiff φ.injective himm)
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl)
      (hstr.isCarriedBy_of_coupons h'.toIsFollowedBy.toIsStrandFollowedBy hf hf'
        (Equiv.ofBijective f hbij) σ hσ hσe hlab)
  let g : C(W.Complement, W'.Complement) :=
    ⟨fun p => ⟨φ p.1, fun hp => p.2 (φ.injective.mem_set_image.1
      (hcarried.image_eq.superset hp))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' W'.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, (hin x).symm.trans (congrArg φ e)⟩
    · exact Or.inr ⟨y, hy, (hout y).symm.trans (congrArg φ e)⟩
  obtain ⟨j, hj, hjv, hω⟩ := h.toIsPlainReading.exists_complementMap
  obtain ⟨j', hj', hjv', hω'⟩ := h'.toIsPlainReading.exists_complementMap
  refine ⟨h.weight.trans (hw.trans h'.weight.symm), φ,
    h.toIsPlainReading.isOrientationPreserving_of_comp_eq h'.toIsPlainReading
      (ψ.mdifferentiable (by simp)) hψ.1 hφ, hin, hout, hcarried, g, hg, fun _ => rfl, ?_⟩
  rw [hω, hω']
  refine relativeCohomology.map_neg_equivOther_of_isPullbackOn hc j hj j' hj' g hg fun p =>
    J'.injective ((hjv' _).trans ?_)
  exact (congrArg φ (hjv p)).symm.trans (hφ _)

end DecoratedCobordism

end CGP

end
