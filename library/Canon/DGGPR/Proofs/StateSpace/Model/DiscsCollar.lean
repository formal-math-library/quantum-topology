/-
The open interior of a collared domain of space with the collar of its boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Skein.Thickening
import Canon.Other.Proofs.TQFT.BHMV.Collar

/-!
# The collar of the interior of a collared domain

The interior of a compact collared domain of space is an open set, and the collar of the domain,
read on the unit interval through `t ↦ -log t`, is a boundary collar of it whose upper end runs
out to the boundary.  So meridian discs, their round coordinates and the twists along them are
available in every such domain, in particular in a handlebody of space and in its complement.

## Main definitions

* `DGGPR.StateSpace.Discs.interiorOpen`: the interior.
* `DGGPR.StateSpace.Discs.interiorCollar`: the collar.

## Main results

* `DGGPR.StateSpace.Discs.isBoundaryCollar_interiorCollar`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace DGGPR.StateSpace.Discs

open Canon Canon.Manifold

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
  (D : CollaredDomain 2 T)

/-- The interior of a collared domain of space. -/
def interiorOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨D.inside, D.isOpen_diff⟩

/-- The depth of a height: it runs down to zero as the height goes up to one. -/
theorem depth_pos (t : openUnitInterval) : 0 < -Real.log (t : ℝ) :=
  neg_pos.2 (Real.log_neg t.2.1 t.2.2)

/-- The collar of the interior. -/
def interiorCollar (p : T × openUnitInterval) : interiorOpen D :=
  ⟨D.collarMap (p.1, -Real.log (p.2 : ℝ)), (D.collarMap_mem_inside_iff _).2 (depth_pos p.2)⟩

theorem coe_interiorCollar (p : T × openUnitInterval) :
    (interiorCollar D p : EuclideanSpace ℝ (Fin 3)) = D.collarMap (p.1, -Real.log (p.2 : ℝ)) :=
  rfl

/-- The passage from heights to depths is a local diffeomorphism. -/
theorem isLocalDiffeomorph_depth :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : openUnitInterval => -Real.log (t : ℝ) := fun t => by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => -Real.log y) (-x⁻¹) x := fun x hx =>
    (Real.hasDerivAt_log hx.ne').neg
  have h : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : ℝ => -Real.log y) (t : ℝ) :=
    isLocalDiffeomorphAt_of_injOn isOpen_Ioi
      (fun x (hx : 0 < x) => (Real.contDiffAt_log.2 hx.ne').neg.contMDiffAt.contMDiffWithinAt)
      (fun x (hx : 0 < x) y (hy : 0 < y) e => Real.log_injOn_pos hx hy (neg_injective e))
      (fun x (hx : 0 < x) => by
        rw [mfderiv_eq_fderiv, (hd x hx).hasFDerivAt.fderiv]
        have hne : -x⁻¹ ≠ (0 : ℝ) := neg_ne_zero.2 (inv_ne_zero hx.ne')
        show Bijective (fun y : ℝ => y • -x⁻¹)
        exact ⟨fun a b e => mul_right_cancel₀ hne e,
          fun b => ⟨b / -x⁻¹, div_mul_cancel₀ b hne⟩⟩)
      t.2.1
  exact (openUnitInterval.isLocalDiffeomorph_val t).comp _ _ h

/-- The collar of the interior followed by the inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coe_interiorCollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun p : T × openUnitInterval => (interiorCollar D p : EuclideanSpace ℝ (Fin 3)) :=
  fun p => (((Diffeomorph.refl (𝓡 2) T ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorph_depth p.2)).comp _ _ (D.isLocalDiffeomorph_collarMap _)

theorem contMDiff_interiorCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (interiorCollar D) :=
  (ContMDiff.subtypeVal_comp_iff (interiorOpen D) (interiorCollar D)).1 (isLocalDiffeomorph_coe_interiorCollar D).contMDiff

theorem injective_interiorCollar : Injective (interiorCollar D) := fun p q e => by
  have h := D.injective_collarMap (congrArg Subtype.val e)
  refine Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_)
  exact Real.log_injOn_pos p.2.2.1 q.2.2.1 (neg_injective (congrArg Prod.snd h :))

theorem bijective_mfderiv_interiorCollar (p : T × openUnitInterval) :
    Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (interiorCollar D) p) := by
  have h := mfderiv_comp p
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (x := interiorCollar D p) (by simp))
    ((contMDiff_interiorCollar D).mdifferentiableAt (x := p) (by simp))
  rw [mfderiv_opens_val] at h
  have hb := bijective_differential (isLocalDiffeomorph_coe_interiorCollar D p) (by simp)
  exact (h.trans (ContinuousLinearMap.id_comp _)) ▸ hb

/-- The points at small depth are the upper parts of the collar. -/
theorem coe_image_interiorCollar_Ioi (t : openUnitInterval) :
    (Subtype.val '' (interiorCollar D '' (univ ×ˢ Ioi t)) : Set (EuclideanSpace ℝ (Fin 3))) =
      D.collarMap '' (univ ×ˢ Ioo 0 (-Real.log (t : ℝ))) := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(p.1, _), ⟨trivial, depth_pos p.2,
      neg_lt_neg (Real.log_lt_log t.2.1 (show (t : ℝ) < p.2 from hp.2))⟩, rfl⟩
  · rintro ⟨⟨y, s⟩, ⟨-, hs0, hs⟩, rfl⟩
    have hs' : Real.exp (-s) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs0)⟩
    refine ⟨_, ⟨(y, ⟨Real.exp (-s), hs'⟩), ⟨trivial, ?_⟩, rfl⟩, by simp [coe_interiorCollar]⟩
    show (t : ℝ) < Real.exp (-s)
    rw [← Real.exp_log t.2.1]
    exact Real.exp_lt_exp.2 (lt_neg.1 hs)

theorem isOpenEmbedding_collarMap : IsOpenEmbedding D.collarMap :=
  D.isLocalDiffeomorph_collarMap.isOpenEmbedding D.injective_collarMap

/-- Outside each upper part of the collar the interior is compact. -/
theorem isCompact_compl_interiorCollar (t : openUnitInterval) :
    IsCompact (interiorCollar D '' (univ ×ˢ Ioi t))ᶜ := by
  rw [Subtype.isCompact_iff]
  have e : (Subtype.val '' (interiorCollar D '' (univ ×ˢ Ioi t))ᶜ :
      Set (EuclideanSpace ℝ (Fin 3))) =
      D.carrier \ D.collarMap '' (univ ×ˢ Iio (-Real.log (t : ℝ))) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.2.1, ?_⟩
      rintro ⟨⟨y, s⟩, ⟨-, hs⟩, hx⟩
      have hs0 : 0 < s :=
        (D.collarMap_mem_inside_iff (y, s)).1 (show D.collarMap (y, s) ∈ D.inside from hx ▸ q.2)
      have hm : (q : EuclideanSpace ℝ (Fin 3)) ∈
          Subtype.val '' (interiorCollar D '' (univ ×ˢ Ioi t)) := by
        rw [coe_image_interiorCollar_Ioi]
        exact ⟨(y, s), ⟨trivial, hs0, hs⟩, hx⟩
      obtain ⟨r, hr, hrq⟩ := hm
      exact hq (Subtype.ext hrq ▸ hr)
    · rintro ⟨hx, hn⟩
      have hxi : x ∈ D.inside := ⟨hx, by
        rintro ⟨⟨y, s⟩, (hs : s = 0), rfl⟩
        exact hn ⟨(y, s), ⟨trivial, hs ▸ depth_pos t⟩, rfl⟩⟩
      refine ⟨⟨x, hxi⟩, fun hm => ?_, rfl⟩
      have h := coe_image_interiorCollar_Ioi D t ▸ mem_image_of_mem Subtype.val hm
      exact hn (image_mono (prod_mono subset_rfl Ioo_subset_Iio_self) h)
  rw [e]
  exact D.isCompact_carrier.diff
    ((isOpenEmbedding_collarMap D).isOpenMap _ (isOpen_univ.prod isOpen_Iio))

/-- The upper parts of the collar leave every compact set. -/
theorem exists_disjoint_interiorCollar [CompactSpace T] (K : Set (interiorOpen D)) (hK : IsCompact K) :
    ∃ t : openUnitInterval, Disjoint K (interiorCollar D '' (univ ×ˢ Ioi t)) := by
  have hK' : IsClosed (Subtype.val '' K : Set (EuclideanSpace ℝ (Fin 3))) :=
    (hK.image continuous_subtype_val).isClosed
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := T)) (isCompact_singleton (x := (0 : ℝ)))
    (hK'.isOpen_compl.preimage (isOpenEmbedding_collarMap D).continuous)
    (fun p hp => by
      rintro ⟨q, -, hq⟩
      exact q.2.2 ⟨p, hp.2, hq.symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨⟨Real.exp (-ε), Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)⟩,
    Set.disjoint_left.2 fun q hq hq' => ?_⟩
  have h := coe_image_interiorCollar_Ioi D _ ▸ mem_image_of_mem Subtype.val hq'
  obtain ⟨⟨y, s⟩, ⟨-, hs0, hs⟩, hx⟩ := h
  rw [Real.log_exp, neg_neg] at hs
  exact huv (mk_mem_prod (hu (mem_univ y))
    (hball (by simpa [abs_of_pos hs0] using hs))) ⟨q, hq, hx.symm⟩

/-- Where the collar of the domain reverses orientation, the collar of the interior is a boundary
collar for the orientation of space. -/
theorem isBoundaryCollar_interiorCollar [IsManifold (𝓡 2) ∞ T] [CompactSpace T]
    (o : ManifoldOrientation (𝓡 2) T)
    (hD : IsOrientationReversing (o.prod ManifoldOrientation.real) (standardOrientation 3)
      D.collarMap) :
    IsBoundaryCollar (Skein.thickeningOrientation o)
      ((standardOrientation 3).restrict (interiorOpen D)) (interiorCollar D) := by
  refine ⟨contMDiff_interiorCollar D, bijective_mfderiv_interiorCollar D, ?_, fun p => ?_,
    isCompact_compl_interiorCollar D, exists_disjoint_interiorCollar D⟩
  · exact .of_comp _ (interiorOpen D).isOpen.isOpenEmbedding_subtypeVal
      ((isLocalDiffeomorph_coe_interiorCollar D).isOpenEmbedding
        (Subtype.val_injective.comp (injective_interiorCollar D)))
  · refine PreservesOrientationAt.of_comp_left
      (g := (Subtype.val : interiorOpen D → EuclideanSpace ℝ (Fin 3)))
      ((standardOrientation 3).isOrientationPreserving_restrict _ _) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_interiorCollar D).mdifferentiableAt (by simp))
    have hdepth : IsOrientationPreserving Skein.heightOrientation (-ManifoldOrientation.real)
        (fun t : openUnitInterval => -Real.log (t : ℝ)) := fun t => by
      have hd : HasDerivAt (fun y : ℝ => -Real.log y) (-(t : ℝ)⁻¹) t :=
        (Real.hasDerivAt_log t.2.1.ne').neg
      exact PreservesOrientationAt.comp (g := fun y : ℝ => -Real.log y)
        (f := (Subtype.val : openUnitInterval → ℝ))
        (preservesOrientationAt_line_of_deriv_neg
          (by rw [hd.deriv]; exact neg_lt_zero.2 (inv_pos.2 t.2.1)))
        (ManifoldOrientation.real.isOrientationPreserving_restrict openUnitInterval t)
        hd.differentiableAt.mdifferentiableAt
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    have hmap := (isOrientationPreserving_id o).prodMap hdepth mdifferentiable_id
      (isLocalDiffeomorph_depth.contMDiff.mdifferentiable (by simp)) p
    rw [← ManifoldOrientation.neg_prod_right] at hmap
    have hc := preservesOrientationAt_neg_neg_iff.2
      (hD (p.1, -Real.log (p.2 : ℝ)))
    rw [neg_neg] at hc
    exact PreservesOrientationAt.comp (g := D.collarMap) hc hmap
      ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
      ((((Diffeomorph.refl (𝓡 2) T ∞).isLocalDiffeomorph p.1).prodMap
        (isLocalDiffeomorph_depth p.2)).mdifferentiableAt (by simp))

end DGGPR.StateSpace.Discs

end
