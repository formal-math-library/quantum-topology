/-
The two pieces of space cut at a depth of a collar, as extended bordisms with tangles.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.GilmerMasbaum.LineCollar
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Relative.Retraction
import Canon.Lemmas.WRT.PointStateSpace.Cables
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ConnectedFiniteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.SphereCut

/-!
# The two pieces cut at a depth

Let `c` be a collar of the standard handlebody of genus `g` with an oriented surface as reversed
boundary.  The core at depth `w` and the closure of its complement in the sphere are extended
bordisms from the surface and to it.  A relative framed link of either side that is a product
near the cut and ends at the cables of banded points is a tangle of that piece.

## Main definitions

* `GilmerMasbaum.innerPiece`, `GilmerMasbaum.outerPiece`: the two pieces.
* `GilmerMasbaum.innerMap`, `GilmerMasbaum.outerMap`: their points in space.

## Main results

* `GilmerMasbaum.innerMap_inCollar`, `GilmerMasbaum.outerMap_outCollar`: the collars in space.
* `GilmerMasbaum.isTangle_innerPiece`, `GilmerMasbaum.isTangle_outerPiece`: tangles from
  relative links.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)
open Canon.StandardPair (height height_le_iff height_lt_iff reverseDomain)
open BordismB (ExtendedSurface ExtendedBordismB)

variable {g : ℕ}

section DepthCollar

variable {T : Canon.ClosedOrientedManifold 2}
  {c : T.carrier × openUnitInterval → standardHandlebodyUnion [g]}

/-- The collar read from depth `w` on. -/
def depthCollar (c : T.carrier × openUnitInterval → standardHandlebodyUnion [g]) (w : ℝ) :
    T.carrier × openUnitInterval → standardHandlebodyUnion [g] :=
  c ∘ Canon.Skein.reparam (fun y => Real.sigmoid (y + -w))
    fun _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- The collar read from depth `w` on, at the height of a depth. -/
theorem depthCollar_height (w : ℝ) (x : T.carrier) (s : ℝ) :
    depthCollar c w (x, height s) = c (x, height (s + w)) := by
  show c (x, Canon.Skein.lineHeight.symm
    (Canon.Skein.lineHeight (Canon.Skein.lineHeight.symm (-s)) + -w)) = _
  rw [Canon.Skein.lineHeight.apply_symm_apply, ← neg_add]
  rfl

/-- The collar read from depth `w` on has no new values. -/
theorem range_depthCollar_subset (w : ℝ) : range (depthCollar c w) ⊆ range c :=
  range_comp_subset_range _ _

/-- The parts above a height of the collar read from depth `w` on. -/
theorem image_depthCollar_Ioi (w s : ℝ) :
    depthCollar c w '' (univ ×ˢ Ioi (height s)) = c '' (univ ×ˢ Ioi (height (s + w))) := by
  ext v
  constructor
  · rintro ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩
    obtain ⟨r, rfl⟩ := exists_height_eq u
    exact ⟨(x, height (r + w)),
      ⟨trivial, height_lt_iff.2 (by linarith [height_lt_iff.1 hu])⟩,
      (depthCollar_height w x r).symm⟩
  · rintro ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩
    obtain ⟨r, rfl⟩ := exists_height_eq u
    refine ⟨(x, height (r - w)), ⟨trivial, height_lt_iff.2 ?_⟩, ?_⟩
    · linarith [height_lt_iff.1 hu]
    · rw [depthCollar_height, sub_add_cancel]

/-- The collar read from depth `w` on is a collar. -/
theorem isBoundaryCollar_depthCollar
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation T.orientation)
      (standardHandlebodyOrientation [g]) c) (w : ℝ) :
    IsBoundaryCollar (Canon.Skein.thickeningOrientation T.orientation)
      (standardHandlebodyOrientation [g]) (depthCollar c w) := by
  let φ : openUnitInterval ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ openUnitInterval :=
    Canon.Skein.lineHeight.trans (({ toEquiv := Equiv.addRight (-w)
                                     contMDiff_toFun :=
                                       (contDiff_id.add contDiff_const).contMDiff
                                     contMDiff_invFun :=
                                       (contDiff_id.add contDiff_const).contMDiff } :
      ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).trans Canon.Skein.lineHeight.symm)
  let r : (T.carrier × openUnitInterval) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (T.carrier × openUnitInterval) := (Diffeomorph.refl (𝓡 2) T.carrier ∞).prodCongr φ
  have hr : depthCollar c w = c ∘ r := funext fun ⟨x, t⟩ => rfl
  have hd : ∀ y, HasDerivAt (fun y : ℝ => Real.sigmoid (y + -w))
      (Real.sigmoid (y + -w) * (1 - Real.sigmoid (y + -w))) y := fun y =>
    (Real.hasDerivAt_sigmoid (y + -w)).comp_add_const y (-w)
  have ho : Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation T.orientation)
      (standardHandlebodyOrientation [g]) (depthCollar c w) :=
    hc.isOrientationPreserving.comp (Canon.Skein.isOrientationPreserving_reparam T.orientation
      ((contDiff_sigmoid.of_le le_top).comp (contDiff_id.add contDiff_const))
      (fun _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
      fun y => by
        rw [show (Real.sigmoid ∘ fun x => id x + -w) = fun y => Real.sigmoid (y + -w) from rfl,
          (hd y).deriv]
        exact mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
      (hc.contMDiff.mdifferentiable (by simp)) (r.mdifferentiable (by simp))
  exact
    { contMDiff := hr ▸ hc.contMDiff.comp r.contMDiff
      bijective_mfderiv := fun q => (ho q).bijective
      isOpenEmbedding := hr ▸ hc.isOpenEmbedding.comp r.toHomeomorph.isOpenEmbedding
      isOrientationPreserving := ho
      isCompact_compl := fun t => by
        obtain ⟨s, rfl⟩ := exists_height_eq t
        rw [image_depthCollar_Ioi]
        exact hc.isCompact_compl _
      exists_disjoint := fun K hK => by
        obtain ⟨t, ht⟩ := hc.exists_disjoint K hK
        obtain ⟨s, rfl⟩ := exists_height_eq t
        exact ⟨height (s - w), by rwa [image_depthCollar_Ioi, sub_add_cancel]⟩ }

end DepthCollar

section Frontier

variable {T : BordismB.ClosedOrientedManifold 2}
  {c : T.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation T.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)

include hc in
/-- The core without the open core is the slice. -/
theorem collarCore_sdiff_openCore (w : ℝ) :
    collarCore c w \ openCore c w = lineCollar c '' ({w} ×ˢ univ) := by
  ext v
  constructor
  · rintro ⟨hv, hv'⟩
    obtain ⟨q, rfl⟩ := exists_lineCollar_eq hv hv'
    rw [lineCollar_mem_collarCore_iff hc] at hv
    rw [lineCollar_mem_openCore_iff hc, not_lt] at hv'
    exact ⟨q, ⟨le_antisymm hv' hv, trivial⟩, rfl⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    obtain rfl : q.1 = w := hq
    exact ⟨(lineCollar_mem_collarCore_iff hc).2 le_rfl,
      fun h => lt_irrefl _ ((lineCollar_mem_openCore_iff hc).1 h)⟩

include hc in
/-- The open core is the interior of the core. -/
theorem interior_collarCore (w : ℝ) : interior (collarCore c w) = openCore c w := by
  refine Subset.antisymm (fun v hv => by_contra fun h => ?_)
    (interior_maximal (openCore_subset_collarCore w) (isOpen_openCore hc w))
  obtain ⟨q, ⟨hq, -⟩, rfl⟩ := (collarCore_sdiff_openCore hc w).le ⟨interior_subset hv, h⟩
  obtain rfl : q.1 = w := hq
  have hcont : Continuous fun s : ℝ => lineCollar c (s, q.2) :=
    (contMDiff_lineCollar hc).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont) q.1 hv
  have h2 : lineCollar c (q.1 - ε / 2, q.2) ∈ collarCore c q.1 := interior_subset (hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
    linarith))
  linarith [(lineCollar_mem_collarCore_iff hc).1 h2]

include hc in
/-- The frontier of a core is its slice. -/
theorem frontier_collarCore (w : ℝ) :
    frontier (collarCore c w) = lineCollar c '' ({w} ×ˢ univ) := by
  rw [(isCompact_collarCore hc w).isClosed.frontier_eq, interior_collarCore hc,
    collarCore_sdiff_openCore hc]

include hc in
/-- The frontier of the closed part outside is the slice. -/
theorem frontier_compl_openCore (w : ℝ) :
    frontier (openCore c w)ᶜ = lineCollar c '' ({w} ×ˢ univ) := by
  rw [frontier_compl, (isOpen_openCore hc w).frontier_eq]
  refine Subset.antisymm ((sdiff_subset_sdiff_left
    (closure_minimal (openCore_subset_collarCore w) (isCompact_collarCore hc w).isClosed)).trans
      (collarCore_sdiff_openCore hc w).le) ?_
  rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
  obtain rfl : q.1 = w := hq
  refine ⟨?_, fun h => lt_irrefl _ ((lineCollar_mem_openCore_iff hc).1 h)⟩
  have hcont : Continuous fun s : ℝ => lineCollar c (s, q.2) :=
    (contMDiff_lineCollar hc).continuous.comp (continuous_id.prodMk continuous_const)
  have h := map_mem_closure hcont (s := Ioi q.1) (t := openCore c q.1)
    (by rw [closure_Ioi]; exact le_refl q.1) fun s hs => (lineCollar_mem_openCore_iff hc).2 hs
  exact h

end Frontier

variable {S : ExtendedSurface}
  {c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.surface.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} (hp₀ : p₀ ∉ range c) (w : ℝ)

include hp₀ in
/-- A point off the collar is off the collar read from any depth. -/
theorem notMem_range_depthCollar : p₀ ∉ range (depthCollar c w) :=
  fun h => hp₀ (range_depthCollar_subset w h)

include hp₀ in
/-- A point off the collar is in every open core. -/
theorem mem_openCore_of_notMem_range : (p₀ : EuclideanSpace ℝ (Fin 3)) ∈ openCore c w :=
  ⟨p₀, fun h => hp₀ (image_subset_range _ _ h), rfl⟩

variable (p₀) in
/-- The core at depth `w` as an extended bordism out of the surface, of weight zero. -/
def innerPiece : ExtendedBordismB S ExtendedSurface.empty :=
  ⟨BordismB.ofOther (S := S.surface) (T := ExtendedSurface.empty.surface)
    (Canon.StandardPair.handlebodies (p₀ := p₀) (isBoundaryCollar_depthCollar hc w)), 0⟩

/-- The outside of the core at depth `w` in the sphere as an extended bordism to the surface, of
weight zero. -/
def outerPiece : ExtendedBordismB ExtendedSurface.empty S :=
  ⟨BordismB.ofOther (S := ExtendedSurface.empty.surface) (T := S.surface)
    (Canon.StandardPair.complement (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w)), 0⟩

/-- A point of the inner piece in space. -/
def innerMap (z : (innerPiece hc p₀ w).toBordismB.carrier) : EuclideanSpace ℝ (Fin 3) :=
  Canon.StandardPair.nearMap (S := S.toOther) (isBoundaryCollar_depthCollar hc w)
    (z : (reverseDomain (p₀ := p₀) (isBoundaryCollar_depthCollar hc w)).Space)

/-- A point of the outer piece in space; the point at infinity goes to `p₀`. -/
def outerMap (z : (outerPiece hc hp₀ w).toBordismB.carrier) : EuclideanSpace ℝ (Fin 3) :=
  Canon.StandardPair.farMap (S := S.toOther) (isBoundaryCollar_depthCollar hc w)
    (notMem_range_depthCollar hp₀ w)
    (z : ((reverseDomain (isBoundaryCollar_depthCollar hc w)).outside
      (Canon.StandardPair.zero_mem_carrier (isBoundaryCollar_depthCollar hc w)
        (notMem_range_depthCollar hp₀ w))
      (Canon.StandardPair.zero_notMem_range (isBoundaryCollar_depthCollar hc w)
        (notMem_range_depthCollar hp₀ w))).Space)

/-- The collar of the inner piece in space. -/
theorem innerMap_inCollar (q : EuclideanHalfSpace 1 × S.surface.carrier) :
    innerMap hc w ((innerPiece hc p₀ w).toBordismB.inCollar q) =
      lineCollar c (w + Manifold.halfLineCoord q.1, q.2) := by
  show ((depthCollar c w (q.2, height (Manifold.halfLineCoord q.1)) :
    standardHandlebodyUnion [g]) : EuclideanSpace ℝ (Fin 3)) - p₀ + p₀ = _
  rw [sub_add_cancel, depthCollar_height, add_comm]
  rfl

/-- The collar of the outer piece in space. -/
theorem outerMap_outCollar (q : EuclideanHalfSpace 1 × S.surface.carrier) :
    outerMap hc hp₀ w ((outerPiece hc hp₀ w).toBordismB.outCollar q) =
      lineCollar c (w - Manifold.halfLineCoord q.1, q.2) := by
  show Canon.Tie.inversion (Canon.Tie.inversion
    (((depthCollar c w (q.2, height (-Manifold.halfLineCoord q.1)) :
      standardHandlebodyUnion [g]) : EuclideanSpace ℝ (Fin 3)) - p₀)) + p₀ = _
  rw [Canon.Tie.inversion_inversion, sub_add_cancel, depthCollar_height, neg_add_eq_sub]
  rfl

/-- The inner piece lies injectively in space. -/
theorem injective_innerMap : Injective (innerMap (p₀ := p₀) hc w) :=
  Subtype.val_injective.comp
    (Canon.StandardPair.injective_nearMap (S := S.toOther) (isBoundaryCollar_depthCollar hc w))

/-- The outer piece lies injectively in space. -/
theorem injective_outerMap : Injective (outerMap hc hp₀ w) :=
  Canon.StandardPair.injective_farMap (S := S.toOther) (isBoundaryCollar_depthCollar hc w)
    (notMem_range_depthCollar hp₀ w)

/-- The inner piece lies smoothly in space. -/
theorem contMDiff_innerMap :
    ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (innerMap (p₀ := p₀) hc w) :=
  contMDiff_subtype_val.comp ((Canon.StandardPair.contMDiff_nearMap (S := S.toOther)
    (isBoundaryCollar_depthCollar hc w)).comp
      (BordismB.ofOtherDiffeomorph (S := S.surface) (T := ExtendedSurface.empty.surface)
        (Canon.StandardPair.handlebodies (p₀ := p₀)
          (isBoundaryCollar_depthCollar hc w))).symm.contMDiff)

/-- The inner piece is the core. -/
theorem range_innerMap : range (innerMap (p₀ := p₀) hc w) = collarCore c w := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨q, hq, hqz⟩ :=
      (reverseDomain (p₀ := p₀) (isBoundaryCollar_depthCollar hc w)).val_mem z
    rw [image_depthCollar_Ioi, zero_add] at hq
    exact ⟨q, hq, sub_eq_iff_eq_add.1 hqz⟩
  · rintro ⟨q, hq, rfl⟩
    rw [← zero_add w, ← image_depthCollar_Ioi] at hq
    exact ⟨(⟨(q : EuclideanSpace ℝ (Fin 3)) - p₀, q, hq, rfl⟩ :
      (reverseDomain (p₀ := p₀) (isBoundaryCollar_depthCollar hc w)).carrier),
      sub_add_cancel _ _⟩

/-- A point of the inner piece is on its boundary exactly when it is on the slice. -/
theorem mem_boundary_innerPiece_iff (z : (innerPiece hc p₀ w).toBordismB.carrier) :
    z ∈ (𝓡∂ (2 + 1)).boundary (innerPiece hc p₀ w).toBordismB.carrier ↔
      innerMap hc w z ∈ lineCollar c '' ({w} ×ˢ univ) := by
  rw [(innerPiece hc p₀ w).toBordismB.boundary_eq]
  constructor
  · rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨-, x⟩, -, -⟩)
    · refine ⟨(w, x), ⟨rfl, trivial⟩, ?_⟩
      rw [innerMap_inCollar, show Manifold.halfLineCoord t = 0 from ht, add_zero]
    · exact isEmptyElim x
  · rintro ⟨⟨s, x⟩, ⟨hs, -⟩, hx⟩
    obtain rfl : s = w := hs
    refine Or.inl ⟨(Manifold.halfLineMk 0, x), ?_, injective_innerMap hc s ?_⟩
    · simp [Manifold.halfLineMk]
    · rw [innerMap_inCollar, ← hx]
      simp [Manifold.halfLineCoord, Manifold.halfLineMk]

/-- A point of the outer piece is on its boundary exactly when it is on the slice. -/
theorem mem_boundary_outerPiece_iff (z : (outerPiece hc hp₀ w).toBordismB.carrier) :
    z ∈ (𝓡∂ (2 + 1)).boundary (outerPiece hc hp₀ w).toBordismB.carrier ↔
      outerMap hc hp₀ w z ∈ lineCollar c '' ({w} ×ˢ univ) := by
  rw [(outerPiece hc hp₀ w).toBordismB.boundary_eq]
  constructor
  · rintro (⟨⟨-, x⟩, -, -⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
    · exact isEmptyElim x
    · refine ⟨(w, x), ⟨rfl, trivial⟩, ?_⟩
      rw [outerMap_outCollar, show Manifold.halfLineCoord t = 0 from ht, sub_zero]
  · rintro ⟨⟨s, x⟩, ⟨hs, -⟩, hx⟩
    obtain rfl : s = w := hs
    refine Or.inr ⟨(Manifold.halfLineMk 0, x), ?_, injective_outerMap hc hp₀ s ?_⟩
    · simp [Manifold.halfLineMk]
    · rw [outerMap_outCollar, ← hx]
      simp [Manifold.halfLineCoord, Manifold.halfLineMk]

/-- The inner piece of a connected surface is connected. -/
theorem connectedSpace_innerPiece [ConnectedSpace S.surface.carrier] (hp₀ : p₀ ∉ range c) :
    ConnectedSpace (innerPiece hc p₀ w).toBordismB.carrier :=
  have := Canon.StandardPair.connectedSpace_handlebodies (S := S.surface.toOther)
    (isBoundaryCollar_depthCollar hc w) (notMem_range_depthCollar hp₀ w)
  this

/-- The outer piece of a connected surface is connected. -/
theorem connectedSpace_outerPiece [ConnectedSpace S.surface.carrier] :
    ConnectedSpace (outerPiece hc hp₀ w).toBordismB.carrier :=
  have := Canon.StandardPair.connectedSpace_complement (S := S.surface.toOther)
    (isBoundaryCollar_depthCollar hc w) (notMem_range_depthCollar hp₀ w)
  this

variable [Nonempty S.surface.carrier] (P : WRT.BandedPoints S)

/-- The inner piece is a retract of the core: space is read back in it smoothly. -/
theorem exists_innerRetraction :
    ∃ r : EuclideanSpace ℝ (Fin 3) → (innerPiece hc p₀ w).toBordismB.carrier,
      ContMDiffOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ r (collarCore c w) ∧
        ∀ v ∈ collarCore c w, innerMap hc w (r v) = v := by
  have : Nonempty S.surface.toOther.carrier := ‹Nonempty S.surface.carrier›
  set D := reverseDomain (p₀ := p₀) (isBoundaryCollar_depthCollar hc w) with hD
  have hmem : ∀ v ∈ collarCore c w, v - (p₀ : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := hv
    rw [← zero_add w, ← image_depthCollar_Ioi] at hq
    exact ⟨q, hq, rfl⟩
  refine ⟨BordismB.ofOtherDiffeomorph (S := S.surface) (T := ExtendedSurface.empty.surface)
      (Canon.StandardPair.handlebodies (p₀ := p₀) (isBoundaryCollar_depthCollar hc w)) ∘
      fun v => D.retract (v - p₀), ?_, fun v hv => ?_⟩
  · exact (BordismB.ofOtherDiffeomorph (S := S.surface) (T := ExtendedSurface.empty.surface)
      (Canon.StandardPair.handlebodies (p₀ := p₀)
        (isBoundaryCollar_depthCollar hc w))).contMDiff.comp_contMDiffOn
      (D.contMDiffOn_retract.comp
        ((contDiff_id.sub contDiff_const).contMDiff.contMDiffOn) hmem)
  · show D.val (D.retract (v - p₀)) + p₀ = v
    rw [D.val_retract (hmem v hv), sub_add_cancel]

omit [Nonempty S.surface.carrier] in
/-- The outer piece is differentiable in space off the point at infinity. -/
theorem mdifferentiableAt_outerMap {z : (outerPiece hc hp₀ w).toBordismB.carrier}
    (hz : outerMap hc hp₀ w z ≠ p₀) :
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) (outerMap hc hp₀ w) z := by
  set Y := (reverseDomain (isBoundaryCollar_depthCollar hc w)).outside
    (Canon.StandardPair.zero_mem_carrier (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w))
    (Canon.StandardPair.zero_notMem_range (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w)) with hY
  let e := BordismB.ofOtherDiffeomorph (S := ExtendedSurface.empty.surface) (T := S.surface)
    (Canon.StandardPair.complement (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w))
  let u₀ : Y.Space := e.symm z
  have hval : Y.val u₀ ≠ 0 := fun h0 => hz (by
    show Canon.Tie.inversion (Y.val u₀) + p₀ = _
    rw [h0]
    simp [Canon.Tie.inversion])
  have h1 : MDifferentiableAt (Canon.collarModel 2) (𝓡 3)
      (fun u => Canon.Tie.inversion (Y.val u) + (p₀ : EuclideanSpace ℝ (Fin 3))) u₀ :=
    (((Canon.Tie.contDiffAt_inversion (n := 1) hval).contMDiffAt.comp _
      ((Y.contMDiff_val _).of_le (by simp))).add contMDiffAt_const).mdifferentiableAt one_ne_zero
  exact MDifferentiableAt.comp (f := e.symm) z h1 (e.symm.mdifferentiable (by simp) z)

/-- The outer piece is a retract of the closed part of space outside the open core. -/
theorem exists_outerRetraction :
    ∃ r : EuclideanSpace ℝ (Fin 3) → (outerPiece hc hp₀ w).toBordismB.carrier,
      ContMDiffOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ r (openCore c w)ᶜ ∧
        ∀ v ∈ (openCore c w)ᶜ, outerMap hc hp₀ w (r v) = v := by
  have : Nonempty S.surface.toOther.carrier := ‹Nonempty S.surface.carrier›
  set D := reverseDomain (p₀ := p₀) (isBoundaryCollar_depthCollar hc w) with hD
  set Y := D.outside (Canon.StandardPair.zero_mem_carrier (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w))
    (Canon.StandardPair.zero_notMem_range (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w)) with hY
  have hne : ∀ v ∈ (openCore c w)ᶜ, v - (p₀ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun v hv h =>
    hv (sub_eq_zero.1 h ▸ mem_openCore_of_notMem_range hp₀ w)
  have hinside : ∀ v ∈ (openCore c w)ᶜ, v - (p₀ : EuclideanSpace ℝ (Fin 3)) ∉ D.inside := by
    rintro v hv ⟨⟨q, hq, hqv⟩, hslice⟩
    rw [image_depthCollar_Ioi, zero_add] at hq
    obtain rfl := sub_left_injective hqv
    obtain ⟨⟨s, x⟩, ⟨hs, -⟩, hx⟩ := (collarCore_sdiff_openCore hc w).le ⟨⟨q, hq, rfl⟩, hv⟩
    obtain rfl : s = w := hs
    refine hslice ⟨(x, 0), rfl, ?_⟩
    show ((depthCollar c s (x, height 0) : standardHandlebodyUnion [g]) :
      EuclideanSpace ℝ (Fin 3)) - p₀ = _
    rw [depthCollar_height, zero_add]
    exact congrArg (· - (p₀ : EuclideanSpace ℝ (Fin 3))) hx
  have hmem : ∀ v ∈ (openCore c w)ᶜ, Canon.Tie.inversion (v - p₀) ∈ Y.carrier := fun v hv =>
    .inr (by rw [Canon.Tie.inversion_inversion]; exact hinside v hv)
  refine ⟨BordismB.ofOtherDiffeomorph (S := ExtendedSurface.empty.surface) (T := S.surface)
    (Canon.StandardPair.complement (isBoundaryCollar_depthCollar hc w)
      (notMem_range_depthCollar hp₀ w)) ∘ fun v => Y.retract (Canon.Tie.inversion (v - p₀)),
    ?_, fun v hv => ?_⟩
  · exact (BordismB.ofOtherDiffeomorph (S := ExtendedSurface.empty.surface) (T := S.surface)
      (Canon.StandardPair.complement (isBoundaryCollar_depthCollar hc w)
        (notMem_range_depthCollar hp₀ w))).contMDiff.comp_contMDiffOn
      (Y.contMDiffOn_retract.comp (fun v hv =>
        ((Canon.Tie.contDiffAt_inversion (hne v hv)).comp v
          (contDiff_id.sub contDiff_const).contDiffAt).contMDiffAt.contMDiffWithinAt) hmem)
  · show Canon.Tie.inversion (Y.val (Y.retract (Canon.Tie.inversion (v - p₀)))) + p₀ = v
    rw [Y.val_retract (hmem v hv), Canon.Tie.inversion_inversion, sub_add_cancel]

/-- **A tangle of the inner piece.**  A relative framed link of the core ending at the cables
that is their product near the slice is a tangle of the inner piece. -/
theorem isTangle_innerPiece {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : Skein.Directed.IsRelLink (𝓡 3) (collarCore c w)
      (fun j t => lineCollar c (w, P.cable j t)) K)
    (hprod : ∃ δ > 0, ∀ s x, 0 ≤ s → s < δ →
      (lineCollar c (w + s, x) ∈ K ↔ x ∈ P.cableSet)) :
    P.IsTangle (innerPiece hc p₀ w).toBordismB.inCollar (innerMap hc w ⁻¹' K) := by
  obtain ⟨r, hsm, hr⟩ := exists_innerRetraction (p₀ := p₀) hc w
  have h := Skein.Directed.IsRelLink.image_retraction hsm hr
    (fun v _ => (contMDiff_innerMap hc w).mdifferentiableAt (by simp))
    (fun v hv => by rw [mem_boundary_innerPiece_iff, hr v hv, frontier_collarCore hc]) hK
  have himg : r '' K = innerMap hc w ⁻¹' K := by
    ext z
    refine ⟨?_, fun hz => ⟨_, hz, injective_innerMap hc w
      (hr _ ((range_innerMap hc w).le (mem_range_self z)))⟩⟩
    rintro ⟨v, hv, rfl⟩
    rwa [mem_preimage, hr v (hK.link_subset hv)]
  obtain ⟨δ, hδ, hd⟩ := hprod
  refine .of_inCollar ?_ hδ fun q hq => ?_
  · rw [← himg]
    change Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ _ _
    convert h using 1
    funext j t
    refine injective_innerMap hc w ?_
    have hv : lineCollar c (w, P.cable j t) ∈ collarCore c w :=
      (lineCollar_mem_collarCore_iff hc).2 le_rfl
    rw [innerMap_inCollar, hr _ hv]
    simp [Manifold.halfLineCoord, Manifold.halfLineMk]
  · rw [mem_preimage, innerMap_inCollar]
    exact hd _ _ q.1.2 hq

/-- **A tangle of the outer piece.**  A relative framed link of the closed part of space outside
the open core ending at the cables that is their product near the slice is a tangle of the outer
piece. -/
theorem isTangle_outerPiece {L : Set (EuclideanSpace ℝ (Fin 3))}
    (hL : Skein.Directed.IsRelLink (𝓡 3) (openCore c w)ᶜ
      (fun j t => lineCollar c (w, P.cable j t)) L)
    (hprod : ∃ δ > 0, ∀ s x, 0 ≤ s → s < δ →
      (lineCollar c (w - s, x) ∈ L ↔ x ∈ P.cableSet)) :
    P.IsTangle (outerPiece hc hp₀ w).toBordismB.outCollar (outerMap hc hp₀ w ⁻¹' L) := by
  obtain ⟨r, hsm, hr⟩ := exists_outerRetraction hc hp₀ w
  have h := Skein.Directed.IsRelLink.image_retraction hsm hr
    (fun v hv => mdifferentiableAt_outerMap hc hp₀ w
      (by rw [hr v hv]; exact fun e => hv (e ▸ mem_openCore_of_notMem_range hp₀ w)))
    (fun v hv => by rw [mem_boundary_outerPiece_iff, hr v hv, frontier_compl_openCore hc]) hL
  have himg : r '' L = outerMap hc hp₀ w ⁻¹' L := by
    ext z
    refine ⟨?_, fun hz => ⟨_, hz, injective_outerMap hc hp₀ w (hr _ (hL.link_subset hz))⟩⟩
    rintro ⟨v, hv, rfl⟩
    rwa [mem_preimage, hr v (hL.link_subset hv)]
  obtain ⟨δ, hδ, hd⟩ := hprod
  refine .of_outCollar ?_ hδ fun q hq => ?_
  · rw [← himg]
    change Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ _ _
    convert h using 1
    funext j t
    refine injective_outerMap hc hp₀ w ?_
    have hv : lineCollar c (w, P.cable j t) ∈ (openCore c w)ᶜ := by
      rw [mem_compl_iff, lineCollar_mem_openCore_iff hc]
      exact lt_irrefl w
    rw [outerMap_outCollar, hr _ hv]
    simp [Manifold.halfLineCoord, Manifold.halfLineMk]
  · rw [mem_preimage, outerMap_outCollar]
    exact hd _ _ q.1.2 hq

end GilmerMasbaum

end
