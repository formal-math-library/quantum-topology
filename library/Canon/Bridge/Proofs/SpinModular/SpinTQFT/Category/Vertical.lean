/-
The vertical frames of a cylinder over a surface.
-/
import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordism
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Seam
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds

/-!
# Vertical frames of a cylinder

A time and a frame of a surface make a frame of the cylinder over it: the unit vector of the
segment first.  At the two times `0` and `1` these are the frames made from the two ends.

## Main definitions

* `BordismB.verticalFrame P`: the map of frames.
* `Canon.LinkedBordism.unitCylinder S`: the cylinder of the identity.
* `Canon.LinkedBordism.verticalFreeFrame S`: the vertical frames on the complement of its link.

## Main results

* `Canon.LinkedBordism.inFreeFrame_unitCylinder`, `outFreeFrame_unitCylinder`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E H'}
  {R : Type} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {R' : Type} [TopologicalSpace R'] [ChartedSpace H' R'] [IsManifold I' 1 R']
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W : Type} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  {oR : Orientation I R} {oR' : Orientation I' R'} {oP : Orientation J P} {o : Orientation L W}

/-- A slice frame carried by `c' ∘ (g × id)` is the product frame carried by `c'`, when `g` carries
the fixed frame to the frame `u`. -/
theorem pushMap_slice_eq_pushMap_prodMap {c : R × P → W} {c' : R' × P → W}
    (hc : (oR.prod oP).Preserves o c) (hcd : ContMDiff (I.prod J) L 1 c)
    (hc' : (oR'.prod oP).Preserves o c') (hcd' : ContMDiff (I'.prod J) L 1 c')
    (h : finrank ℝ (E × F) = finrank ℝ D) {g : R → R'} (e : ∀ z, c z = c' (g z.1, z.2))
    (r : R) (hg : MDifferentiableAt I I' g r)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I r)) (hb : b.orientation = oR.toFun r)
    (u : OrientedFrameBundle oR') (hu₀ : g r = u.1.1)
    (hu : ∀ i, tangentMap I I' g ⟨r, b i⟩ = u.1.2 i) (p : OrientedFrameBundle oP) :
    pushMap hc hcd h (slice oP r b hb p) = pushMap hc' hcd' h (prodMap oR' oP (u, p)) := by
  obtain rfl : c = c' ∘ Prod.map g id := funext e
  refine Subtype.ext (Prod.ext (congrArg (fun a => c' (a, p.1.1)) hu₀) (funext fun k => ?_))
  show tangentMap (I.prod J) L (c' ∘ Prod.map g id)
      ((slice oP r b hb p).1.2 (Fin.cast h.symm k)) =
    tangentMap (I'.prod J) L c' ((prodMap oR' oP (u, p)).1.2 (Fin.cast h.symm k))
  obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective (Fin.cast h.symm k)
  have hd : ∀ a w, tangentMap (I.prod J) (I'.prod J) (Prod.map g id)
      ⟨(r, p.1.1), ((a : E), (w : F))⟩ =
        ⟨(g r, p.1.1), (mfderiv I I' g r a, w)⟩ := fun a w => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (I.prod J) (I'.prod J) (Prod.map g id) (r, p.1.1) (a, w) = _
    refine (DFunLike.congr_fun (mfderiv_prodMap (p := (r, p.1.1)) hg (mdifferentiableAt_id : MDifferentiableAt J J id p.1.1))
      (a, w)).trans ?_
    simp only [mfderiv_id]
    rfl
  rw [← hl]
  have hP : MDifferentiableAt (I.prod J) (I'.prod J) (Prod.map g id) (r, p.1.1) :=
    hg.prodMap mdifferentiableAt_id
  cases l with
  | inl i =>
    rw [slice_inl, tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _) hP]
    refine congrArg (tangentMap (I'.prod J) L c') ((hd _ _).trans ?_)
    show _ = (equivTangentBundleProd I' R' J P).symm _
    rw [Equiv.symm_apply_apply]
    simp only [Sum.elim_inl]
    rw [← hu i]
    rfl
  | inr i =>
    rw [slice_inr, tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _) hP]
    refine congrArg (tangentMap (I'.prod J) L c') ((hd _ _).trans ?_)
    show _ = (equivTangentBundleProd I' R' J P).symm _
    rw [Equiv.symm_apply_apply]
    obtain ⟨c₀, -, hv⟩ := p.2
    simp only [Sum.elim_inr, vec]
    rw [hv i, ← hu₀]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext (map_zero _) rfl))

end Manifold.OrientedFrameBundle

namespace BordismB

variable (P : ClosedOrientedManifold 2)

/-- The orientation of the other part of the library's cylinder is the product, the surface first. -/
theorem ofOther_cylinderOrientation :
    Manifold.Orientation.ofOther P.toOther.cylinderOrientation =
      P.orientation.prod (Manifold.Orientation.icc (0 : ℝ) 1) := by
  have h : (P.orientation.prod (Manifold.Orientation.icc (0 : ℝ) 1)).toOther =
      P.toOther.cylinderOrientation := by
    rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_icc]
    rfl
  rw [← h, Manifold.Orientation.ofOther_toOther]

/-- The exchange of the factors preserves the orientation of the cylinder. -/
theorem preserves_swap_cylinder :
    ((Manifold.Orientation.icc (0 : ℝ) 1).prod P.orientation).Preserves
      (Manifold.Orientation.ofOther P.toOther.cylinderOrientation) Prod.swap := by
  rw [ofOther_cylinderOrientation]
  exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp)

/-- The vertical frames of the cylinder: the unit vector of the segment first. -/
def verticalFrame :
    C(Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle P.orientation,
      Manifold.OrientedFrameBundle
        (Manifold.Orientation.ofOther P.toOther.cylinderOrientation)) :=
  (Manifold.OrientedFrameBundle.pushMap (preserves_swap_cylinder P)
      ((contMDiff_snd.prodMk contMDiff_fst).of_le le_rfl) Canon.Bordism.finrank_collar_eq).comp
    ((Manifold.OrientedFrameBundle.prodMap _ P.orientation).comp
      (Manifold.unitFrame.prodMap (ContinuousMap.id _)))

@[simp]
theorem proj_verticalFrame (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle P.orientation) :
    proj (verticalFrame P z) = (z.2.1.1, z.1) :=
  rfl

/-- The basis pointing out of the half line is minus the unit vector. -/
theorem coe_negHalfLineBasis (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    (negHalfLineBasis i : EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • EuclideanSpace.single 0 1 :=
  (Canon.Bordism.negHalfLineBasis_apply i).trans
    ((congrArg Neg.neg (halfLineBasis_apply i)).trans (neg_one_smul ℝ _).symm)

/-- A function into the segment with derivative `d` in the coordinate of the half line carries
`s` times the unit vector to `s * d` times the unit field. -/
theorem tangentMap_segment_unit {g : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1} {f : ℝ → ℝ} {d s : ℝ}
    (hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g 0)
    (hc : ∀ t, (g t : ℝ) = f (Manifold.halfLineCoord t)) (hf : HasDerivAt f d 0) (hsd : s * d = 1) :
    tangentMap (𝓡∂ 1) (𝓡∂ 1) g ⟨0, (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))⟩ =
      ⟨g 0, 1⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  set v : EuclideanSpace ℝ (Fin 1) := s • EuclideanSpace.single 0 1
  have h : Models.Interval.dval (g 0) (mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v) = 1 := by
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (g 0) :=
      (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
    refine ((DFunLike.congr_fun (mfderiv_comp 0 hval hg) v).symm).trans ?_
    have h₀ := mfderiv_comp_halfLine_unit (c := Subtype.val ∘ g) hc hf s
    rw [halfLineMk_zero_eq] at h₀
    exact h₀.trans hsd
  have h' := (Models.Interval.dval_eq (g 0) (mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v)).symm.trans h
  refine (Models.Interval.eq_smul_one (g 0) (mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v)).trans ?_
  exact (congrArg (· • (1 : TangentSpace (𝓡∂ 1) (g 0))) h').trans (one_smul ℝ _)

end BordismB

namespace Canon.LinkedBordism

variable (S : BordismB.ExtendedSurface)

/-- The cylinder of the identity of a surface. -/
abbrev unitCylinder : LinkedBordism S.toOther S.toOther :=
  cylinder (Diffeomorph.refl (𝓡 2) S.toOther.surface.carrier ∞)
    (isOrientationPreserving_id S.toOther.surface.orientation)

/-- The incoming frames of the cylinder are the vertical frames at the time `0`. -/
theorem inFrame_unitCylinder (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    (unitCylinder S).bordism.inFrame p = BordismB.verticalFrame S.surface (0, p) := by
  have h0 : Manifold.intervalCollar 0 = (0 : Icc (0 : ℝ) 1) :=
    Subtype.ext (by simp [Manifold.collarProfile_zero])
  refine pushMap_slice_eq_pushMap_prodMap (unitCylinder S).bordism.preserves_inCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap
      (unitCylinder S).bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le (by simp))
    (BordismB.preserves_swap_cylinder S.surface) (contMDiff_snd.prodMk contMDiff_fst)
    Bordism.finrank_collar_eq (g := Manifold.intervalCollar)
    (fun _ => rfl) 0 (Manifold.contMDiff_intervalCollar.mdifferentiableAt (by simp)) _
    BordismB.orientation_halfLineBasis (_root_.Manifold.unitFrame 0) h0 (fun i => ?_) p
  have h := BordismB.tangentMap_segment_unit (g := Manifold.intervalCollar)
    (f := Manifold.collarProfile) (s := 1)
    (Manifold.contMDiff_intervalCollar.mdifferentiableAt (by simp)) (fun _ => rfl)
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
        fun s hs => Manifold.collarProfile_of_le (le_of_lt hs))) (one_mul 1)
  rw [h0, one_smul] at h
  rw [BordismB.halfLineBasis_apply]
  exact h

/-- The outgoing frames of the cylinder are the vertical frames at the time `1`. -/
theorem outFrame_unitCylinder (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    (unitCylinder S).bordism.outFrame p = BordismB.verticalFrame S.surface (1, p) := by
  have hc : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (Manifold.intervalFlip ∘ Manifold.intervalCollar) :=
    Manifold.intervalFlip.contMDiff.comp Manifold.contMDiff_intervalCollar
  have h0 : Manifold.intervalFlip (Manifold.intervalCollar 0) = (1 : Icc (0 : ℝ) 1) :=
    Subtype.ext (by simp [Manifold.collarProfile_zero])
  refine pushMap_slice_eq_pushMap_prodMap (unitCylinder S).bordism.preserves_outCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap
      (unitCylinder S).bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le (by simp))
    (BordismB.preserves_swap_cylinder S.surface) (contMDiff_snd.prodMk contMDiff_fst)
    Bordism.finrank_collar_eq
    (g := Manifold.intervalFlip ∘ Manifold.intervalCollar)
    (fun _ => rfl) 0 (hc.mdifferentiableAt (by simp)) _
    BordismB.orientation_negHalfLineBasis (_root_.Manifold.unitFrame 1) h0 (fun i => ?_) p
  have h := BordismB.tangentMap_segment_unit
    (g := Manifold.intervalFlip ∘ Manifold.intervalCollar)
    (f := fun r => 1 - Manifold.collarProfile r) (s := -1) (hc.mdifferentiableAt (by simp))
    (fun _ => rfl)
    ((((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
        fun s hs => Manifold.collarProfile_of_le (le_of_lt hs))).const_sub 1))
    (by norm_num)
  rw [comp_apply, h0] at h
  rw [BordismB.coe_negHalfLineBasis]
  exact h

/-- The cylinder has no link. -/
theorem mem_linkFree_unitCylinder (x : (unitCylinder S).bordism.carrier) :
    x ∈ (unitCylinder S).linkFree := by
  rintro ⟨v, hv, -⟩
  rw [show (unitCylinder S).link.support = ∅ from support_cylinder _ _] at hv
  exact hv

/-- The vertical frames on the complement of the link of the cylinder. -/
def verticalFreeFrame :
    C(Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation,
      _root_.Manifold.OrientedFrameBundle (unitCylinder S).freeOrientation) :=
  toPart (o := (unitCylinder S).bordism.orientationB) (U := (unitCylinder S).linkFree)
    (BordismB.verticalFrame S.surface) fun _ => mem_linkFree_unitCylinder S _

theorem inFreeFrame_unitCylinder (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    (unitCylinder S).inFreeFrame p = verticalFreeFrame S (0, p) :=
  (isEmbedding_push_val _ (unitCylinder S).linkFree).injective <|
    (push_toPart (unitCylinder S).bordism.inFrame _ p).trans <|
      (inFrame_unitCylinder S p).trans (push_toPart (BordismB.verticalFrame S.surface) _ _).symm

theorem outFreeFrame_unitCylinder (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    (unitCylinder S).outFreeFrame p = verticalFreeFrame S (1, p) :=
  (isEmbedding_push_val _ (unitCylinder S).linkFree).injective <|
    (push_toPart (unitCylinder S).bordism.outFrame _ p).trans <|
      (outFrame_unitCylinder S p).trans (push_toPart (BordismB.verticalFrame S.surface) _ _).symm

end Canon.LinkedBordism

end
