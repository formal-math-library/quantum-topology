/-
Fields that point out of the middle plane along the bands of lower tangles.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LowerBands
import Canon.Bridge.Proofs.GilmerMasbaum.SeamStrips
import Canon.Bridge.Proofs.Skein.InverseField

/-!
# Fields out of the middle plane

The inner piece lies in space by a map that preserves the orientations.  So a field on it whose
image has a third component which does not vanish is a field along every piece of bands in the
middle plane, and one whose image points up is on one side of all the strips at the cut, the side
`-1`.

## Main results

* `GilmerMasbaum.preservesOrientationAt_innerMap`
* `Canon.BHMVPlanar.isFieldAlong_of_middle_plane`
* `Canon.BHMVPlanar.IsLowerBands.isFieldAlong`
* `Canon.BHMVPlanar.isPositiveFrame_productEnd`
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)
open BordismB (ExtendedSurface)

variable {g : ℕ} {S : ExtendedSurface}
  {c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.surface.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} (w : ℝ)

/-- **The inner piece lies positively in space.** -/
theorem preservesOrientationAt_innerMap
    (z : (innerPiece hc p₀ w).toBordismB.carrier) :
    Canon.PreservesOrientationAt (innerPiece hc p₀ w).toBordismB.orientation.toOther
      (Canon.standardOrientation 3) (innerMap hc w) z := by
  have h₁ : Canon.IsOrientationPreserving
      (Canon.StandardPair.handlebodies (p₀ := p₀) (isBoundaryCollar_depthCollar hc w)).orientation
      (innerPiece hc p₀ w).toBordismB.orientation.toOther
      (BordismB.ofOtherDiffeomorph (S := S.surface) (T := ExtendedSurface.empty.surface)
        (Canon.StandardPair.handlebodies (p₀ := p₀) (isBoundaryCollar_depthCollar hc w))) := by
    rw [← Manifold.Orientation.toOther_ofOther (Canon.StandardPair.handlebodies (p₀ := p₀)
      (isBoundaryCollar_depthCollar hc w)).orientation]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x =>
      (Manifold.ModelChange.preserves_equiv
        (Manifold.contMDiffOn_euclideanProdHalfSpace BordismB.collarCoords
          BordismB.collarCoords_inr_zero 1 _)
        (Manifold.contMDiffOn_euclideanProdHalfSpace_symm BordismB.collarCoords
          BordismB.collarCoords_inr_zero 1 _)
        (Manifold.Orientation.ofOther (Canon.StandardPair.handlebodies (p₀ := p₀)
          (isBoundaryCollar_depthCollar hc w)).orientation)) x
  exact Canon.PreservesOrientationAt.comp
    (g := Subtype.val ∘ Canon.StandardPair.nearMap (S := S.toOther) (p₀ := p₀)
      (isBoundaryCollar_depthCollar hc w))
    (Canon.StandardPair.isOrientationPreserving_val_nearMap (S := S.toOther) (p₀ := p₀)
      (isBoundaryCollar_depthCollar hc w) _)
    (h₁.symm_diffeomorph z)
    ((contMDiff_subtype_val.comp (Canon.StandardPair.contMDiff_nearMap (S := S.toOther)
      (isBoundaryCollar_depthCollar hc w))).mdifferentiableAt (n := ∞) (by simp))
    ((BordismB.ofOtherDiffeomorph (S := S.surface) (T := ExtendedSurface.empty.surface)
        (Canon.StandardPair.handlebodies (p₀ := p₀)
          (isBoundaryCollar_depthCollar hc w))).symm.contMDiff.mdifferentiableAt
      (n := ∞) (by simp))

/-- The inner piece is immersed in space. -/
theorem injective_mfderiv_innerMap (z : (innerPiece hc p₀ w).toBordismB.carrier) :
    Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hc w) z) :=
  (preservesOrientationAt_innerMap hc w z).bijective.injective

end GilmerMasbaum

namespace Canon.BHMVPlanar

open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.LineKink (Space)
open Canon.Skein.BoxAlgebra (IsFieldAlong pieceVel pieceWidth)
open GilmerMasbaum (rimCollar innerPiece innerMap sectorPoint sectorHeight rimRadius)
open _root_.Skein (productEnd)

variable {g : ℕ} {S : BordismB.ExtendedSurface}
  {e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g}
  {he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
    (Canon.StandardCollar.orientation g) e}
  {p₀ : standardHandlebodyUnion [g]} {w : ℝ}

/-- **A field out of the plane is a field along pieces in the plane.** -/
theorem isFieldAlong_of_middle_plane
    {f : ℝ × ℝ → (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
      w).toBordismB.carrier} {σ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (σ, 0))
    (hli : LinearIndependent ℝ ![pieceVel (𝓡∂ (2 + 1)) f σ, pieceWidth (𝓡∂ (2 + 1)) f σ])
    (hflat : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ),
      innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w (f q) 2 = 1 / 2)
    {Z : (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
      w).toBordismB.carrier → Space}
    (hZ : ContMDiffAt 𝓘(ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨f (s, 0), Z (f (s, 0))⟩ : TangentBundle (𝓡∂ (2 + 1)) _)) σ)
    (hZ0 : (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3)
      (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) (f (σ, 0))
        (Z (f (σ, 0)))) 2 ≠ 0) :
    IsFieldAlong (𝓡∂ (2 + 1)) f σ Z := by
  set G : ℝ × ℝ → Space := fun q => innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w (f q) with hG
  obtain ⟨L, hL⟩ : ∃ L : Space →L[ℝ] Space,
      L = mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) (f (σ, 0)) := ⟨_, rfl⟩
  have hGd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G (σ, 0) :=
    ((GilmerMasbaum.contMDiff_innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) _).comp _ hf
  have key : ∀ v : ℝ × ℝ, L (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) f (σ, 0) v) =
      fderiv ℝ G (σ, 0) v := fun v => by
    rw [hL, ← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (mfderiv_comp _
      ((GilmerMasbaum.contMDiff_innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w _).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))) v).symm
  have h2 : ∀ v : ℝ × ℝ, fderiv ℝ G (σ, 0) v 2 = 0 := fun v => by
    have h0 : fderiv ℝ (fun q => G q 2) (σ, 0) = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 / 2 : ℝ)) hflat]
      simp
    have h1 := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp _
      (hGd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [show (⇑(EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) ∘ G) = fun q => G q 2 from rfl,
      h0] at h1
    exact (DFunLike.congr_fun h1 v).symm
  refine ⟨hf, hZ, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Space, A = pieceVel (𝓡∂ (2 + 1)) f σ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Space, B = pieceWidth (𝓡∂ (2 + 1)) f σ := ⟨_, rfl⟩
  rw [← hA, ← hB] at hli ⊢
  have hA2 : L A 2 = 0 := by rw [hA]; exact (congrArg (fun v : Space => v 2) (key _)).trans (h2 _)
  have hB2 : L B 2 = 0 := by rw [hB]; exact (congrArg (fun v : Space => v 2) (key _)).trans (h2 _)
  have hC2 : L (Z (f (σ, 0))) 2 ≠ 0 := hL ▸ hZ0
  rw [Fintype.linearIndependent_iff]
  intro k hk
  rw [Fin.sum_univ_three] at hk
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  have hk2 : k 2 = 0 := by
    have h := congrArg (fun v : Space => L v 2) hk
    simp [hA2, hB2] at h
    exact h.resolve_right hC2
  rw [hk2, zero_smul, add_zero] at hk
  obtain ⟨e0, e1⟩ := LinearIndependent.pair_iff.1 hli _ _ hk
  intro i
  fin_cases i <;> assumption

variable {P : WRT.BandedPoints S} {a : Fin g → ℕ}
  {D : PlanarMatching 0 (petalSize a + bundleSize P.colour)} {ε : ℝ}

/-- The lower part lies in the middle plane. -/
theorem coord_two_of_mem_lowerPart {v : Space} (hv : v ∈ lowerPart D ε) : v 2 = 1 / 2 := by
  rcases hv with hv | ⟨q, t, -, y, -, rfl⟩
  · obtain ⟨i, -, u, -, t, -, rfl⟩ := mem_iUnion₂.1 hv
    simp [ribbonPoint_framedPiece]
  · rfl

/-- **A field out of the plane is a field along all the bands of a lower tangle.** -/
theorem IsLowerBands.isFieldAlong {nb nm : ℕ}
    {b : Fin nb → ℝ × ℝ →
      (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier}
    {r : Fin nm → ℝ × ℝ →
      (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier}
    (h : IsLowerBands he p₀ w D ε b r) (y : Fin nb ⊕ Fin nm) {σ : ℝ}
    (hσ : σ ∈ interior (_root_.Skein.KRel.coreDom y))
    {Z : (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
      w).toBordismB.carrier → Space}
    (hZ : ContMDiffAt 𝓘(ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨Sum.elim b r y (s, 0), Z (Sum.elim b r y (s, 0))⟩ :
        TangentBundle (𝓡∂ (2 + 1)) _)) σ)
    (hZ0 : (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3)
      (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) (Sum.elim b r y (σ, 0))
        (Z (Sum.elim b r y (σ, 0)))) 2 ≠ 0) :
    IsFieldAlong (𝓡∂ (2 + 1)) (Sum.elim b r y) σ Z := by
  obtain ⟨hsm, hli, -⟩ := h.param.piece_smooth y hσ
  refine isFieldAlong_of_middle_plane (he := he) hsm hli ?_ hZ hZ0
  have hev₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ _root_.Skein.KRel.coreDom y :=
    (continuous_fst.tendsto ((σ, 0) : ℝ × ℝ)).eventually (mem_interior_iff_mem_nhds.1 hσ)
  have hev₂ : ∀ᶠ q : ℝ × ℝ in 𝓝 ((σ, 0) : ℝ × ℝ), |q.2| ≤ 1 :=
    ((continuous_abs.comp continuous_snd).tendsto ((σ, 0) : ℝ × ℝ)).eventually
      (Iic_mem_nhds (show |((σ, (0 : ℝ)).2)| < 1 by simp))
  have hev := hev₁.and hev₂
  filter_upwards [hev] with q ⟨hq1, hq2⟩
  refine coord_two_of_mem_lowerPart (D := D) (ε := ε) (h.set_eq.ge ?_).1
  rcases y with i | j
  · exact .inl ⟨i, q.1, q.2, hq2, rfl⟩
  · exact .inr ⟨j, q.1, q.2, hq1.1, hq1.2, hq2, rfl⟩

/-- **A field pointing up is on the side `-1` of all the strips at the cut.** -/
theorem isPositiveFrame_productEnd
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t))
    (hε : 0 < ε) {κ : ℝ} (hκ : 0 < κ) (l : Fin P.strandCount) {σ : ℝ} (hσ : 0 < σ)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (productEnd (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
        w).toBordismB.inCollar (P.cable l) κ) (σ, 0))
    {Z : Space}
    (hZ : 0 < (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3)
      (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w)
        (productEnd (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
          w).toBordismB.inCollar (P.cable l) κ (σ, 0)) Z) 2) :
    Canon.IsPositiveFrame
      ((innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
          w).toBordismB.orientation.toOther.orient
        (productEnd (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
          w).toBordismB.inCollar (P.cable l) κ (σ, 0)))
      (Canon.frameTriple finrank_euclideanSpace_fin
        (pieceVel (𝓡∂ (2 + 1)) (productEnd (innerPiece
          (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
            (P.cable l) κ) σ)
        (pieceWidth (𝓡∂ (2 + 1)) (productEnd (innerPiece
          (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
            (P.cable l) κ) σ)
        ((-1 : ℝ) • Z)) := by
  set f := productEnd (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar (P.cable l) κ with hfdef
  set S₀ := strandSlope g P.colour (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2
  obtain ⟨L, hL⟩ : ∃ L : Space →L[ℝ] Space,
      L = mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) (f (σ, 0)) := ⟨_, rfl⟩
  set G : ℝ × ℝ → Space := fun q => innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w (f q) with hG
  have hGd : DifferentiableAt ℝ G (σ, 0) :=
    (((GilmerMasbaum.contMDiff_innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) _).comp _ hf).contDiffAt.differentiableAt (by simp)
  have key : ∀ v : ℝ × ℝ, L (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) f (σ, 0) v) =
      fderiv ℝ G (σ, 0) v := fun v => by
    rw [hL, ← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (mfderiv_comp _
      ((GilmerMasbaum.contMDiff_innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w _).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))) v).symm
  -- the strip in space
  set H : ℝ × ℝ → ℝ := fun q => sectorHeight g (w + κ * q.1) (S₀ - ε * q.2) with hH
  have hGev : G =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)] fun q => sectorPoint (S₀ - ε * q.2) (H q) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioo).mem_nhds
      (show ((σ, 0) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 from ⟨hσ, by norm_num⟩)] with q hq
    simp only [hG, hfdef, productEnd, GilmerMasbaum.innerMap_inCollar,
      _root_.Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg hκ.le (le_of_lt hq.1))]
    exact GilmerMasbaum.lineCollar_cable hint _ l (Ioo_subset_Icc_self hq.2)
  have hHd : DifferentiableAt ℝ H (σ, 0) := by
    have hr := (GilmerMasbaum.contDiff_rimRadius g).differentiable (n := ∞) (by simp)
    have hnum : DifferentiableAt ℝ (fun q : ℝ × ℝ => rimRadius g (w + κ * q.1)) (σ, 0) :=
      (hr _).comp (σ, 0) (f := fun q : ℝ × ℝ => w + κ * q.1) (by fun_prop)
    have hden : DifferentiableAt ℝ (fun q : ℝ × ℝ => √(1 + (S₀ - ε * q.2) ^ 2)) (σ, 0) :=
      DifferentiableAt.sqrt (by fun_prop) (by positivity)
    show DifferentiableAt ℝ
      (fun q : ℝ × ℝ => rimRadius g (w + κ * q.1) / √(1 + (S₀ - ε * q.2) ^ 2)) (σ, 0)
    exact hnum.mul (hden.inv (GilmerMasbaum.sqrt_one_add_sq_pos _).ne')
  obtain ⟨DH, hDH⟩ : ∃ DH : ℝ × ℝ →L[ℝ] ℝ, DH = fderiv ℝ H (σ, 0) := ⟨_, rfl⟩
  have hH0 : DH (1, 0) < 0 := by
    have h1 := hHd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) σ
      ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ 0))
    have h2 : HasDerivAt (fun s => sectorHeight g (w + κ * s) (S₀ - ε * 0))
        (deriv (fun u => sectorHeight g u (S₀ - ε * 0)) (w + κ * σ) * κ) σ := by
      have hd : DifferentiableAt ℝ (fun u => sectorHeight g u (S₀ - ε * 0)) (w + κ * σ) :=
        (((GilmerMasbaum.contDiff_rimRadius g).differentiable (n := ∞) (by simp)) _).div_const _
      have hin : HasDerivAt (fun s : ℝ => w + κ * s) κ σ := by
        simpa using ((hasDerivAt_id σ).const_mul κ).const_add w
      exact hd.hasDerivAt.comp σ hin
    rw [hDH, h1.unique h2]
    exact mul_neg_of_neg_of_pos (GilmerMasbaum.deriv_sectorHeight_neg g _ _) hκ
  have hG' : ∀ v : ℝ × ℝ, fderiv ℝ G (σ, 0) v =
      !₂[-(ε * v.2) * H (σ, 0) + S₀ * DH v, DH v, 0] := by
    intro v
    have hc0 : HasFDerivAt (fun q : ℝ × ℝ => (S₀ - ε * q.2) * H q)
        ((S₀ - ε * 0) • DH + H (σ, 0) • -(ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ, 0) :=
      ((hasFDerivAt_snd.const_mul ε).const_sub S₀).mul (hDH ▸ hHd.hasFDerivAt)
    refine PiLp.ext fun i => ?_
    rw [hGev.fderiv_eq]
    have hd : DifferentiableAt ℝ (fun q => sectorPoint (S₀ - ε * q.2) (H q)) (σ, 0) :=
      hGd.congr_of_eventuallyEq hGev.symm
    fin_cases i
    · refine (_root_.Skein.OtherBridge.fderiv_coord hd (k := 0) (by exact hc0) v).trans ?_
      simp
      ring
    · refine (_root_.Skein.OtherBridge.fderiv_coord hd (k := 1)
        (show HasFDerivAt H DH (σ, 0) from hDH ▸ hHd.hasFDerivAt) v).trans ?_
      simp
    · refine (_root_.Skein.OtherBridge.fderiv_coord hd (k := 2)
        (show HasFDerivAt (fun _ : ℝ × ℝ => (1 / 2 : ℝ)) 0 (σ, 0) from hasFDerivAt_const _ _)
        v).trans ?_
      simp
  have hpos : 0 < H (σ, 0) := sectorHeight_pos g _ _
  -- the frame in space
  refine ((GilmerMasbaum.preservesOrientationAt_innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w
    (f (σ, 0))).isPositiveFrame_frameTriple (h := finrank_euclideanSpace_fin)
      (h' := finrank_euclideanSpace_fin) _ _ _).1 ?_
  show Canon.IsPositiveFrame (Canon.euclideanOrientation 3) _
  rw [Canon.euclideanOrientation, Canon.Basis.isPositiveFrame_orientation,
    Module.Basis.det_reindex]
  have eA : L (pieceVel (𝓡∂ (2 + 1)) f σ) = _ := (key (1, 0)).trans (hG' (1, 0))
  have eB : L (pieceWidth (𝓡∂ (2 + 1)) f σ) = _ := (key (0, 1)).trans (hG' (0, 1))
  have hZ' : 0 < L Z 2 := hL ▸ hZ
  have hmul := mul_pos (mul_pos (mul_pos hε hpos) (neg_pos.2 hH0)) hZ'
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det _
  simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  have conv : ∀ v : Space, (Canon.differential (𝓡∂ (2 + 1)) (𝓡 3) (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w) (f (σ, 0)) v :
      Space) = L v := fun v => by rw [hL]; rfl
  simp [Canon.frameTriple, conv, eA, eB]
  linarith

end Canon.BHMVPlanar

end
