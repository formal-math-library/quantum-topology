/-
The two sides of a regular level of a bordism, meeting along a smooth seam.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Cut
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceGlue

/-!
# Cutting along a regular level with a smooth seam

A function on a bordism that is negative where it enters and positive where it leaves, with a
parametrised regular level zero, cuts the bordism into the sublevel and the superlevel with the
germs of the collars of the bordism at the ends and the halves of one two-sided collar at the
level.  So the bordism is equivalent to their composite.

## Main results

* `Canon.Bordism.exists_seamedPieces`, `Canon.Bordism.exists_levelDecomposition`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {X Y S : ClosedOrientedManifold d}

/-- A side of a two-sided collar keeps the orientation of the collar with the line oriented by
the reparametrisation. -/
theorem isOrientationPreserving_side {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel d) ∞ W] {oW : ManifoldOrientation (collarModel d) W}
    {o : ManifoldOrientation 𝓘(ℝ) ℝ} {g : ℝ → ℝ} {φ : S.carrier × ℝ → W}
    (hφ : MDifferentiable ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) φ)
    (hφo : IsOrientationPreserving (S.orientation.prod o) oW φ) (hg : Differentiable ℝ g)
    (hgo : IsOrientationPreserving (ManifoldOrientation.halfSpace 1) o
      fun z => g (halfLineCoord z)) :
    IsOrientationPreserving S.collarOrientation oW fun p => φ (p.1, g (halfLineCoord p.2)) :=
  by
  have hs : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) fun z => g (halfLineCoord z) :=
    hg.mdifferentiable.comp (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))
  have h : IsOrientationPreserving S.collarOrientation (S.orientation.prod o)
      (Prod.map id fun z => g (halfLineCoord z)) :=
    (isOrientationPreserving_id S.orientation).prodMap hgo mdifferentiable_id hs
  have hd : MDifferentiable (collarModel d) ((𝓡 d).prod 𝓘(ℝ))
      (Prod.map (id : S.carrier → S.carrier) fun z => g (halfLineCoord z)) :=
    mdifferentiable_id.prodMap hs
  exact IsOrientationPreserving.comp (g := φ) (f := Prod.map id fun z => g (halfLineCoord z))
    hφo h hφ hd

/-- An open embedding stays one into a set that contains its range. -/
theorem isOpenEmbedding_codRestrict {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    {c : A → M} {s : Set M} (hc : IsOpenEmbedding c) (hs : ∀ p, c p ∈ s) :
    IsOpenEmbedding (s.codRestrict c hs) :=
  ⟨hc.isEmbedding.codRestrict _ hs, by
    rw [range_codRestrict]
    exact hc.isOpen_range.preimage continuous_subtype_val⟩

/-- A shrunk collar lies in a closed band off which the level stays. -/
theorem exists_band {A : ClosedOrientedManifold d} {W : Bordism X Y} {c : A.Collar → W.carrier}
    (hc : Continuous c) {U : Set W.carrier} (hU : IsOpen U) (h0 : ∀ a, c (a, 0) ∈ U) :
    ∃ r, 0 < r ∧ ∃ K ⊆ U, IsClosed K ∧
      (∀ p : A.Collar, c (p.1, shrinkCoord r p.2) ∈ K) ∧
      ∀ a, ∀ᶠ p : A.Collar in 𝓝 (a, 0), c (p.1, shrinkCoord r p.2) = c p := by
  obtain ⟨ε, hε, hεU⟩ := Manifold.exists_collar_subset hc hU h0
  refine ⟨ε / 2, half_pos hε, c '' {p | halfLineCoord p.2 ≤ ε / 2}, ?_,
    (IsCompact.image ((isCompact_univ.prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := ε / 2)).image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp => ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩)
      hc).isClosed,
    fun p => ⟨_, (halfLineCoord_shrinkCoord_lt (half_pos hε) p.2).le, rfl⟩, fun a => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hεU p.1 p.2 (lt_of_le_of_lt hp (half_lt_self hε))
  · filter_upwards [eventually_halfLineCoord_lt a (show (0 : ℝ) < ε / 2 / 8 by linarith)] with p hp
    rw [shrinkCoord_of_le (half_pos hε) hp.le]

/-- **The pieces with a smooth seam.**  A regular level, with the incoming boundary below and the
outgoing boundary above it, cuts a bordism into two pieces that keep the germs of its collars and
meet along a smooth seam. -/
theorem exists_seamedPieces (W : Bordism X Y) {f : W.carrier → ℝ} {e : S.carrier → W.carrier}
    (hf : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f)
    (hneg : ∀ x, f (W.inCollar (x, 0)) < 0) (hpos : ∀ z, 0 < f (W.outCollar (z, 0)))
    (he : ContMDiff (𝓡 d) (collarModel d) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (differential (𝓡 d) (collarModel d) e y)) (hrange : range e = f ⁻¹' {0})
    (hreg : ∀ y, differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) ≠ 0)
    (hout : ∀ y v, 0 < differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) v →
      PreservesOrientation
        ((differential (𝓡 d) (collarModel d) e y).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (S.orientation.orient y) realOrientation) (W.orientation.orient (e y))) :
    ∃ (P : W.Piece X S) (Q : W.Piece S Y),
      P.carrier ∪ Q.carrier = univ ∧ P.carrier ∩ Q.carrier ⊆ P.outMap '' {p | p.2 = 0} ∧
      (∀ y, P.outMap (y, 0) = Q.inMap (y, 0)) ∧
      (∀ y, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞
        (SmoothPiece.seamMap P.toSmoothPiece Q.toSmoothPiece) (y, 0)) ∧
      (∀ x, P.inMap =ᶠ[𝓝 (x, 0)] W.inCollar) ∧ ∀ z, Q.outMap =ᶠ[𝓝 (z, 0)] W.outCollar := by
  obtain ⟨P, Q, hP, hQ, hPin, hPout, hQin, hQout⟩ :=
    W.exists_levelPieces hf hneg hpos he hinj hd hrange hreg hout
  obtain ⟨r, hr, K₁, hK₁, hK₁c, hinK, hingerm⟩ := exists_band (W := W)
    W.isOpenEmbedding_inCollar.continuous (isOpen_Iio.preimage hf.continuous : IsOpen (f ⁻¹' Iio 0))
    hneg
  obtain ⟨t, ht, K₂, hK₂, hK₂c, houtK, houtgerm⟩ := exists_band (W := W)
    W.isOpenEmbedding_outCollar.continuous
    (isOpen_Ioi.preimage hf.continuous : IsOpen (f ⁻¹' Ioi 0)) hpos
  have hlK : f ⁻¹' {0} ⊆ (K₁ ∪ K₂)ᶜ := by
    rintro w hw (h | h)
    · exact (show f w < 0 from hK₁ h).ne hw
    · exact (show 0 < f w from hK₂ h).ne' hw
  have hint : f ⁻¹' {0} ⊆ (collarModel d).interior W.carrier := fun w hw => by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb => ?_
    rcases W.boundary_eq.le hb with ⟨⟨x, s⟩, (rfl : s = 0), rfl⟩ | ⟨⟨z, s⟩, (rfl : s = 0), rfl⟩
    exacts [(hneg x).ne hw, (hpos z).ne' hw]
  obtain ⟨δ, hδ, φ, hφ, hφi, hφ0, hφK, -, hφh, hφo⟩ :=
    W.exists_twoSidedCollar hf hint he hinj hd hrange hreg hout
      (hK₁c.union hK₂c).isOpen_compl hlK
  obtain ⟨hdm, hde, hds, hdl⟩ := halfCollar_properties (T := {w | f w ≤ 0}) hφ hφi
    (ContinuousLinearEquiv.neg ℝ) fun q => by
      rw [mem_ofPred_eq, hφh, collarHeight_nonpos_iff hδ]; exact neg_nonneg.symm
  obtain ⟨hum, hue, hus, hul⟩ := halfCollar_properties (T := {w | 0 ≤ f w}) hφ hφi
    (ContinuousLinearEquiv.refl ℝ ℝ) fun q => by
      rw [mem_ofPred_eq, hφh, collarHeight_nonneg_iff hδ]; rfl
  let cin : X.Collar → W.carrier := fun p => W.inCollar (p.1, shrinkCoord r p.2)
  let cout : Y.Collar → W.carrier := fun p => W.outCollar (p.1, shrinkCoord t p.2)
  let down : S.Collar → W.carrier := fun p => φ (p.1, -halfLineCoord p.2)
  let up : S.Collar → W.carrier := fun p => φ (p.1, halfLineCoord p.2)
  -- the zero sections are those of the pieces cut out by the level
  have hzero : ∀ {A : ClosedOrientedManifold d} {c c' : A.Collar → W.carrier},
      (∀ a, c (a, 0) = c' (a, 0)) → c '' {p | p.2 = 0} = c' '' {p | p.2 = 0} :=
    fun h => image_congr fun p (hp : p.2 = 0) => by
      rw [show p = (p.1, 0) from Prod.ext rfl hp]
      exact h p.1
  have hPzero : cin '' {p | p.2 = 0} ∪ down '' {p | p.2 = 0} =
      P.inMap '' {p | p.2 = 0} ∪ P.outMap '' {p | p.2 = 0} :=
    congrArg₂ _ (hzero fun x => by simp [cin, shrinkCoord_zero hr, hPin])
      (hzero fun y => by simp [down, hφ0, hPout])
  have hQzero : up '' {p | p.2 = 0} ∪ cout '' {p | p.2 = 0} =
      Q.inMap '' {p | p.2 = 0} ∪ Q.outMap '' {p | p.2 = 0} :=
    congrArg₂ _ (hzero fun y => by simp [up, hφ0, hQin])
      (hzero fun z => by simp [cout, shrinkCoord_zero ht, hQout])
  refine ⟨{
    carrier := {w | f w ≤ 0}
    inMap := cin
    outMap := down
    isCompact_carrier := (isClosed_le hf.continuous continuous_const).isCompact
    inMap_mem := fun p => le_of_lt (show f (cin p) < 0 from hK₁ (hinK p))
    outMap_mem := hdm
    isOpenEmbedding_inMap := isOpenEmbedding_codRestrict
      (W.shrinkIn hr).isOpenEmbedding_inCollar (s := {w | f w ≤ 0})
      fun p => le_of_lt (show f (cin p) < 0 from hK₁ (hinK p))
    isOpenEmbedding_outMap := hde
    contMDiff_inMap := (W.shrinkIn hr).isLocalDiffeomorph_inCollar.contMDiff
    contMDiff_outMap := hds
    isLocalDiffeomorphAt_inMap := fun p _ => (W.shrinkIn hr).isLocalDiffeomorph_inCollar p
    isLocalDiffeomorphAt_outMap := hdl
    disjoint_maps := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      hφK (q.1, -halfLineCoord q.2) <| Or.inl <|
        (show φ (q.1, -halfLineCoord q.2) = cin p from hq.trans hp.symm) ▸ hinK p
    isOpen_inner := ?_
    isInteriorPoint := ?_
    isOrientationPreserving_inMap := (W.shrinkIn hr).isOrientationPreserving_inCollar
    isOrientationReversing_outMap := ?_ }, {
    carrier := {w | 0 ≤ f w}
    inMap := up
    outMap := cout
    isCompact_carrier := (isClosed_le continuous_const hf.continuous).isCompact
    inMap_mem := hum
    outMap_mem := fun p => le_of_lt (show 0 < f (cout p) from hK₂ (houtK p))
    isOpenEmbedding_inMap := hue
    isOpenEmbedding_outMap := isOpenEmbedding_codRestrict
      (W.shrinkOut ht).isOpenEmbedding_outCollar (s := {w | 0 ≤ f w})
      fun p => le_of_lt (show 0 < f (cout p) from hK₂ (houtK p))
    contMDiff_inMap := hus
    contMDiff_outMap := (W.shrinkOut ht).isLocalDiffeomorph_outCollar.contMDiff
    isLocalDiffeomorphAt_inMap := hul
    isLocalDiffeomorphAt_outMap := fun p _ => (W.shrinkOut ht).isLocalDiffeomorph_outCollar p
    disjoint_maps := disjoint_right.2 fun _ ⟨q, hq⟩ ⟨p, hp⟩ =>
      hφK (p.1, halfLineCoord p.2) <| Or.inr <|
        (show φ (p.1, halfLineCoord p.2) = cout q from hp.trans hq.symm) ▸ houtK q
    isOpen_inner := ?_
    isInteriorPoint := ?_
    isOrientationPreserving_inMap := isOrientationPreserving_side (g := id)
      (hφ.mdifferentiable (by simp)) hφo differentiable_id isOrientationPreserving_halfLineCoord
    isOrientationReversing_outMap := (W.shrinkOut ht).isOrientationReversing_outCollar },
    eq_univ_of_forall fun w => (le_total (f w) 0).imp id id, ?_,
    fun y => by simp [down, up], fun y => ?_, hingerm, houtgerm⟩
  · exact (congrArg (fun Z => IsOpen ({w | f w ≤ 0} \ Z)) hPzero).mpr (hP ▸ P.isOpen_inner)
  · exact hPzero.symm ▸ hP ▸ P.isInteriorPoint
  · have hneg' : S.orientation.prod (-ManifoldOrientation.real) =
        -(S.orientation.prod ManifoldOrientation.real) := by
      ext1
      funext p
      exact prodOrientation_neg_right _ _
    exact isOrientationPreserving_side (g := fun s => -s) (hφ.mdifferentiable (by simp))
      (hneg'.symm ▸ isOrientationPreserving_neg_neg_iff.2 hφo) differentiable_id.neg fun z =>
        (preservesOrientationAt_line_of_deriv_neg (g := fun s : ℝ => -s) (by simp)).comp
          (isOrientationPreserving_halfLineCoord z) differentiableAt_id.neg.mdifferentiableAt
          ((contMDiff_halfLineCoord (n := ∞) z).mdifferentiableAt (by simp))
  · exact (congrArg (fun Z => IsOpen ({w | 0 ≤ f w} \ Z)) hQzero).mpr (hQ ▸ Q.isOpen_inner)
  · exact hQzero.symm ▸ hQ ▸ Q.isInteriorPoint
  · rintro w ⟨h₁, h₂⟩
    obtain ⟨y, rfl⟩ := hrange.ge (show w ∈ f ⁻¹' {0} from le_antisymm h₁ h₂)
    exact ⟨(y, 0), rfl, by simp [down, hφ0]⟩
  · refine (hφ (y, 0)).congr_of_eventuallyEq (Eventually.of_forall fun ⟨a, s⟩ => ?_)
    unfold SmoothPiece.seamMap
    split_ifs with hs
    · show φ (a, -halfLineCoord (halfLineMk (-s))) = φ (a, s)
      rw [halfLineCoord_mk, max_eq_left (neg_nonneg.2 hs), neg_neg]
    · show φ (a, halfLineCoord (halfLineMk s)) = φ (a, s)
      rw [halfLineCoord_mk, max_eq_left (le_of_lt (not_le.1 hs))]

/-- A bordism is a piece of itself, with its own collars. -/
theorem exists_wholePiece (W : Bordism X Y) :
    ∃ R : W.Piece X Y, R.carrier = univ ∧ R.inMap = W.inCollar ∧ R.outMap = W.outCollar :=
  ⟨{ carrier := univ
     inMap := W.inCollar
     outMap := W.outCollar
     isCompact_carrier := isCompact_univ
     inMap_mem := fun _ => mem_univ _
     outMap_mem := fun _ => mem_univ _
     isOpenEmbedding_inMap := isOpenEmbedding_codRestrict W.isOpenEmbedding_inCollar (s := univ)
       fun _ => mem_univ _
     isOpenEmbedding_outMap := isOpenEmbedding_codRestrict W.isOpenEmbedding_outCollar (s := univ)
       fun _ => mem_univ _
     contMDiff_inMap := W.isLocalDiffeomorph_inCollar.contMDiff
     contMDiff_outMap := W.isLocalDiffeomorph_outCollar.contMDiff
     isLocalDiffeomorphAt_inMap := fun p _ => W.isLocalDiffeomorph_inCollar p
     isLocalDiffeomorphAt_outMap := fun p _ => W.isLocalDiffeomorph_outCollar p
     disjoint_maps := W.disjoint_collars
     isOpen_inner := by
       rw [← W.boundary_eq, ← compl_eq_univ_sdiff, ModelWithCorners.compl_boundary]
       exact (collarModel d).isOpen_interior (n := ∞) (by simp)
     isInteriorPoint := by
       rw [← W.boundary_eq, ← compl_eq_univ_sdiff, ModelWithCorners.compl_boundary]
       exact fun _ hw => hw
     isOrientationPreserving_inMap := W.isOrientationPreserving_inCollar
     isOrientationReversing_outMap := W.isOrientationReversing_outCollar }, rfl, rfl, rfl⟩

/-- **Decomposition along a level.**  A regular level, with the incoming boundary below and the
outgoing boundary above it, makes the bordism a composite through the level. -/
theorem exists_levelDecomposition (W : Bordism X Y) {f : W.carrier → ℝ} {e : S.carrier → W.carrier}
    (hf : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f)
    (hneg : ∀ x, f (W.inCollar (x, 0)) < 0) (hpos : ∀ z, 0 < f (W.outCollar (z, 0)))
    (he : ContMDiff (𝓡 d) (collarModel d) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (differential (𝓡 d) (collarModel d) e y)) (hrange : range e = f ⁻¹' {0})
    (hreg : ∀ y, differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) ≠ 0)
    (hout : ∀ y v, 0 < differential (collarModel d) 𝓘(ℝ, ℝ) f (e y) v →
      PreservesOrientation
        ((differential (𝓡 d) (collarModel d) e y).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (S.orientation.orient y) realOrientation) (W.orientation.orient (e y))) :
    ∃ (A : Bordism X S) (B : Bordism S Y), IsEquivalent (A.comp B) W := by
  obtain ⟨P, Q, hu, hi, h0, hs, hin, hout'⟩ :=
    W.exists_seamedPieces hf hneg hpos he hinj hd hrange hreg hout
  obtain ⟨R, hR, hRin, hRout⟩ := W.exists_wholePiece
  exact ⟨P.toBordism, Q.toBordism, (CollaredPiece.isEquivalent_comp (R := R) (hR.trans hu.symm) hi
    h0 hs (hRin ▸ hin) (hRout ▸ hout')).trans (R.isEquivalent_of_univ hR
      (fun _ => hRin ▸ .rfl) fun _ => hRout ▸ .rfl)⟩

end Canon.Bordism

end
