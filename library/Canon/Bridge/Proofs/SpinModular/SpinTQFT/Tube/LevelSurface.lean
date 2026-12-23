/-
A regular level of a function on a bordism of surfaces as an oriented surface.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Other.Proofs.Lemmas.Manifold.SwapOrientation

/-!
# The level surface of a function on a bordism

A function on a bordism of surfaces that vanishes nowhere on the boundary and has zero as a
regular value has its zero set as a closed surface, oriented so that the surface followed by a
direction of ascent is positive.

## Main results

* `Canon.Bordism.exists_levelSurface`
-/

open Set Filter Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- A plane before a line, sheared along the line and stretched by a positive factor, keeps
product orientations when the line is moved to the front. -/
theorem preservesOrientation_stretch_plane_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) {c : ℝ} (hc : 0 < c) (a : E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation
      ((c • LinearMap.snd ℝ E ℝ).prod
        (LinearMap.fst ℝ E ℝ + (LinearMap.snd ℝ E ℝ).smulRight a))
      (prodOrientation o realOrientation) (prodOrientation realOrientation o) := by
  let S : E → ℝ → E × ℝ →ₗ[ℝ] E × ℝ := fun a c =>
    (LinearMap.fst ℝ E ℝ + (LinearMap.snd ℝ E ℝ).smulRight a).prod (c • LinearMap.snd ℝ E ℝ)
  have hmul : ∀ a a' c c', S a c ∘ₗ S a' c' = S (a' + c' • a) (c * c') := fun a a' c c' =>
    LinearMap.ext fun p => Prod.ext
      (by simp [S, smul_add, smul_smul, mul_comm, add_assoc])
      (by simp [S, mul_assoc])
  have hone : S 0 1 = LinearMap.id := LinearMap.ext fun p => by simp [S]
  have hdet : 0 < LinearMap.det (S a c) := by
    have hs : 0 < √c + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg c) one_pos
    have h1 : LinearMap.det (S a c) = LinearMap.det (S ((√c + 1)⁻¹ • a) √c) ^ 2 := by
      rw [sq, ← LinearMap.det_comp, hmul, Real.mul_self_sqrt hc.le, smul_smul, ← add_smul]
      congr 2
      rw [show (√c + 1)⁻¹ + √c * (√c + 1)⁻¹ = 1 by field_simp; ring, one_smul]
    have h2 : LinearMap.det (S (-(c⁻¹ • a)) c⁻¹) * LinearMap.det (S a c) = 1 := by
      rw [← LinearMap.det_comp, hmul, smul_neg, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        add_neg_cancel, inv_mul_cancel₀ hc.ne', hone, LinearMap.det_id]
    exact lt_of_le_of_ne (h1 ▸ sq_nonneg _) fun h => by simp [← h] at h2
  -- exchanging a plane and a line keeps the orientations
  have hswap := PreservesOrientation.symm
    (preservesOrientation_prodComm_line_plane (Module.finrank_self ℝ) hE realOrientation o)
    (B := (LinearEquiv.prodComm ℝ E ℝ).toLinearMap) fun _ => rfl
  exact ((preservesOrientation_self_iff_det_pos (S a c) _).2 hdet).comp hswap

namespace Bordism

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y)

/-- **The level surface.**  The regular zero set of a function negative on the incoming and
positive on the outgoing boundary is an oriented surface in the bordism. -/
theorem exists_levelSurface {f : W.carrier → ℝ} (hf : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f)
    (hin : ∀ x, f (W.inCollar (x, 0)) < 0) (hout : ∀ y, 0 < f (W.outCollar (y, 0)))
    (hreg : ∀ x, f x = 0 → differential (collarModel 2) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (S : BordismB.ClosedOrientedManifold 2) (e : S.carrier → W.carrier),
      ContMDiff (𝓡 2) (collarModel 2) ∞ e ∧ IsEmbedding e ∧
      (∀ y, Injective (differential (𝓡 2) (collarModel 2) e y)) ∧ range e = f ⁻¹' {0} ∧
      ∀ y v, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) f (e y) v →
        PreservesOrientation
          ((differential (𝓡 2) (collarModel 2) e y).coprod
            (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
          (prodOrientation (S.toOther.orientation.orient y) realOrientation)
          (W.orientation.orient (e y)) := by
  let F : Fin 1 → W.carrier → ℝ := fun _ => f
  -- the boundary is off a band about zero
  have hbd : IsCompact ((collarModel 2).boundary W.carrier) := by
    have h0 : ∀ (A : ClosedOrientedManifold 2) (c : A.Collar → W.carrier), Continuous c →
        IsCompact (c '' {p | p.2 = 0}) := fun A c hc => by
      refine ((isCompact_univ.prod isCompact_singleton).of_isClosed_subset ?_
        fun p hp => ⟨mem_univ _, hp⟩).image hc
      exact (congrArg IsClosed (Set.ext fun p => Manifold.halfLineCoord_eq_zero.symm :
        {p : A.Collar | p.2 = 0} = {p | Manifold.halfLineCoord p.2 = 0})).mpr
        (isClosed_eq (Manifold.continuous_halfLineCoord.comp continuous_snd) continuous_const)
    exact W.boundary_eq ▸ (h0 X _ W.isOpenEmbedding_inCollar.continuous).union
      (h0 Y _ W.isOpenEmbedding_outCollar.continuous)
  have hne : ∀ x ∈ (collarModel 2).boundary W.carrier, 0 < |f x| := fun x hx => by
    rcases W.boundary_eq.le hx with ⟨⟨a, t⟩, (rfl : t = 0), rfl⟩ | ⟨⟨b, t⟩, (rfl : t = 0), rfl⟩
    exacts [abs_pos.2 (hin a).ne, abs_pos.2 (hout b).ne']
  obtain ⟨δ₀, hδ₀, hδ⟩ := hbd.exists_forall_le' hf.continuous.abs.continuousOn hne
  have hint : ∀ x, (∀ l, |F l x| ≤ δ₀ / 2) → (collarModel 2).IsInteriorPoint x := fun x hx => by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
    have h1 : δ₀ ≤ |f x| := hδ x hb
    have h2 : |f x| ≤ δ₀ / 2 := hx 0
    linarith
  have h : _root_.Manifold.IsRegularZeroSet (collarModel 2) 2 F :=
    { contMDiff := fun _ => hf
      isInteriorPoint := fun x hx => hint x fun l => by
        show |f x| ≤ _
        rw [show f x = 0 from hx 0, abs_zero]
        positivity
      finrank_eq := by simp
      surjective := fun x hx w => by
        have hD : (differential (collarModel 2) 𝓘(ℝ, ℝ) f x).toLinearMap ≠ 0 := fun h0 =>
          hreg x (hx 0) (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)
        obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero hD (w 0)
        exact ⟨v, fun l => hv.trans (congrArg w (Subsingleton.elim 0 l))⟩ }
  let _ := h.chartedSpace
  have := h.isManifold
  have hK : IsCompact {x | ∀ l, |F l x| ≤ δ₀ / 2} := by
    refine IsClosed.isCompact ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le hf.continuous.abs continuous_const
  obtain ⟨δ, T, hδ', -, hT, hT0, hTl, -, -, hfT⟩ := h.exists_tube (half_pos hδ₀) hK hint
  have : CompactSpace (_root_.Manifold.zeroSet F) :=
    isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have : LocallyConnectedSpace (_root_.Manifold.zeroSet F) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let ε : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let w₁ : _root_.Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ) :=
    _root_.Manifold.Orientation.ofOther
      (ManifoldOrientation.ofVectorSpace (pushOrientation ε realOrientation))
  obtain ⟨R, hR⟩ := _root_.Manifold.Orientation.exists_preservesAt_cube_prod
    (_root_.Manifold.Orientation.ofOther W.orientation) w₁ hδ' hTl
  let S : BordismB.ClosedOrientedManifold 2 :=
    { carrier := _root_.Manifold.zeroSet F, orientation := R }
  refine ⟨S, fun z => z.1, h.contMDiff_val, IsEmbedding.subtypeVal, ?_⟩
  -- the differential of the tube at the level
  have hq : ∀ y : S.carrier, ∀ l, |((0 : Fin 1 → ℝ), y).1 l| < δ := fun y l => by simpa using hδ'
  have hTd : ∀ q, MDifferentiableAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T q := fun q =>
    (hT q).mdifferentiableAt (by simp)
  have hD : ∀ y : S.carrier, Bijective
      (differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T (0, y)) := fun y =>
    bijective_differential (hTl _ (hq y)) (by simp)
  have he : ∀ y : S.carrier, differential (𝓡 2) (collarModel 2) (fun z : S.carrier => z.1) y =
      (differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T (0, y)).comp
        (ContinuousLinearMap.inr ℝ (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin 2))) := fun y => by
    rw [show (fun z : S.carrier => z.1) = T ∘ fun z => ((0 : Fin 1 → ℝ), z) from
      funext fun z => (hT0 z).symm]
    refine (differential_comp (f := fun z : S.carrier => ((0 : Fin 1 → ℝ), z))
      (hTd ((0 : Fin 1 → ℝ), y)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).trans ?_
    exact congrArg _ mfderiv_prod_right
  have hdf : ∀ (y : S.carrier) (p : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)),
      differential (collarModel 2) 𝓘(ℝ, ℝ) f y.1
        (differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T (0, y) p) = p.1 0 := by
    intro y p
    have h1 := differential_comp (I := 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2))
      (g := f) (hf.mdifferentiableAt (by simp)) (hTd ((0 : Fin 1 → ℝ), y))
    have hev : ∀ᶠ q in 𝓝 ((0 : Fin 1 → ℝ), y), (f ∘ T) q = q.1 0 := by
      filter_upwards [eventually_all.2 fun l => ((continuous_apply l).comp
        continuous_fst).abs.continuousAt.eventually_lt continuousAt_const (hq y l)] with q hq'
      exact hfT q hq' 0
    have h2 : HasMFDerivAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
        (fun q : (Fin 1 → ℝ) × S.carrier => q.1 0) ((0 : Fin 1 → ℝ), y)
        ((ContinuousLinearMap.proj 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin 2)))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasMFDerivAt.comp _
        (hasMFDerivAt_fst _)
    have h3 : differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (f ∘ T) ((0 : Fin 1 → ℝ), y) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin 2))) :=
      (h2.congr_of_eventuallyEq hev).mfderiv
    have h4 := DFunLike.congr_fun (h1.symm.trans h3) p
    rw [hT0 y] at h4
    exact h4
  refine ⟨fun y => ?_, ?_, fun y v hv => ?_⟩
  · rw [he]
    exact (hD y).1.comp fun a b hab => congrArg Prod.snd hab
  · exact Subtype.range_coe.trans (Set.ext fun x => ⟨fun hx => hx 0, fun hx _ => hx⟩)
  · obtain ⟨⟨w, a⟩, rfl⟩ := (hD y).2 v
    have hw : 0 < w 0 := lt_of_lt_of_eq hv (hdf y (w, a))
    let o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := R.toFun y
    have hε : PreservesOrientation (ε.toLinearMap.prodMap LinearMap.id)
        (prodOrientation realOrientation o)
        (prodOrientation (pushOrientation ε realOrientation) o) :=
      (preservesOrientation_push ε realOrientation).prodMap (preservesOrientation_id _)
    have hD' := ((_root_.Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
      (hR ((0 : Fin 1 → ℝ), y) (hq y)))
    rw [show (w₁.prod R).toFun ((0 : Fin 1 → ℝ), y) =
      prodOrientation (pushOrientation ε realOrientation) o from
        congrFun (congrArg ManifoldOrientation.orient
          (_root_.Manifold.Orientation.toOther_prod w₁ R)) ((0 : Fin 1 → ℝ), y), hT0 y] at hD'
    have key := ((preservesOrientation_stretch_plane_line finrank_euclideanSpace_fin hw a
      o).comp hε).comp hD'
    refine Eq.subst (motive := fun A => PreservesOrientation A (prodOrientation o realOrientation)
      (W.orientation.orient y.1)) (LinearMap.ext fun ⟨p, r⟩ => ?_) key
    rw [he]
    have hsplit : ((ε (w 0 * r), p + r • a) : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) =
        ((0 : Fin 1 → ℝ), p) + r • (w, a) :=
      Prod.ext (funext fun l => by simp [ε, Subsingleton.elim l 0, mul_comm]) rfl
    show differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T (0, y)
        (ε (w 0 * r), p + r • a) =
      differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T (0, y) ((0 : Fin 1 → ℝ), p) +
        r • differential (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (collarModel 2) T (0, y) (w, a)
    rw [hsplit, map_add, map_smul]

end Bordism

end Canon

end
