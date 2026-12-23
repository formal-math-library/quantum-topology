/-
Tests of based cobordisms, their composites and the two-handle cobordisms.
-/
import Canon.Bordism.Category
import Canon.Bordism.Monoidal
import Canon.Bordism.Relabel
import Canon.FloerAnalysis.BasedCobordism
import Canon.FloerAnalysis.Naturality.Based.Sanity
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.CylinderUnitArc
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeExterior
import Canon.Lemmas.FloerAnalysis.CobordismMaps.SurgeryTriangle
import Canon.Lemmas.FloerAnalysis.HalfTurnScrew
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Example
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.SurgeryTrace.Sanity
import Canon.Lemmas.Supplements.SurgerySphere
import Canon.Lemmas.Supplements.TwoHandle.SphereFraming

/-!
# Tests of based cobordisms

* The boundary is the incoming end with the opposite orientation and the outgoing end; every
  connected bordism carries a based cobordism, and a bordism whose ends are joined but which has a
  further closed component carries none.
* Equivalence is an equivalence relation and is, on the four-manifolds, the equivalence of the
  bordism category; if the four-manifold is simply connected, it is this equivalence alone.
* The product is the cylinder with the vertical arc; it is not equivalent to the twisted cylinder
  of the quarter turn of the half-turn manifold, though the four-manifolds are diffeomorphic, nor
  to the same cylinder with an arc around the screw loop, which is no composite of two products.
* Composites exist, are unique up to equivalence, have the product as two-sided unit, and give the
  composite of the bordism category.
* A two-handle cobordism leads to a surgery along the framed circle, carries the base point
  straight up, and has no base point on the knot; the dual tube has the parallel as meridian and
  minus the sum of parallel and meridian as parallel, and the third dual tube is the first one.
* A surgery triangle can be rotated, starting then at the dual knot in the second manifold.
* Example: every oriented tube off the base point starts a surgery triangle, in particular that
  of the zero-framed unknot; the second surgery of a triangle is along the sum of framing and
  meridian, reversed.
* Example: the trace of the zero-framed unknot is a two-handle cobordism from the 3-sphere to
  `S² × S¹`, and the tube of its dual knot exists.
* From the 3-sphere a two-handle cobordism leads to the surgery with the framing of the tube, and a
  surgery triangle of the framing `n` has the surgeries `n` and `n + 1`, with the first homology
  `ℤ/n` and `ℤ/(n + 1)`; every knot and every integer occur.
* The composite of two successive cobordisms of a surgery triangle contains a sphere of square `-1`.
-/

noncomputable section

namespace FloerAnalysis.BasedCobordism

open scoped Manifold ContDiff unitInterval
open Set

variable {X X' X'' : BasedThreeManifold}

/-! ### The data -/

/-- The oriented boundary is `Y` with the opposite orientation together with `Y'`. -/
theorem isBoundary_ends (W : BasedCobordism X X') :
    ((-X.orientation).sum X'.orientation).IsBoundary (Sum.elim W.bordism.inEnd W.bordism.outEnd)
      W.bordism.orientation :=
  BordismB.isBoundary_sumElim_ends W.bordism

/-- The cobordisms of the source are the four-manifolds of these pairs: a connected cobordism
between the two three-manifolds contains a path from the one base point to the other. -/
theorem exists_bordism_eq
    (B : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold)
    [ConnectedSpace B.carrier] : ∃ W : BasedCobordism X X', W.bordism = B := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) B.carrier
  exact ⟨⟨B, PathConnectedSpace.somePath _ _⟩, rfl⟩

/-- Non-example: the cylinder together with a 4-sphere joins the two base points, but is not the
four-manifold of a based cobordism. -/
theorem exists_bordism_not_based :
    ∃ B : BordismB BasedThreeManifold.halfTurn.toClosedOrientedManifold
        BasedThreeManifold.halfTurn.toClosedOrientedManifold,
      Joined (B.inEnd BasedThreeManifold.halfTurn.basepoint)
          (B.outEnd BasedThreeManifold.halfTurn.basepoint) ∧
        ∀ W : BasedCobordism BasedThreeManifold.halfTurn BasedThreeManifold.halfTurn,
          W.bordism ≠ B := by
  let X := BasedThreeManifold.halfTurn
  let M := X.toClosedOrientedManifold
  let S := (BordismB.cylinder M).sum (BordismB.sphere 3)
  let e := BordismB.ClosedOrientedManifold.sumEmpty M
  have he := BordismB.ClosedOrientedManifold.preserves_sumEmpty M
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let B := (S.relabelOut e he).relabelIn e.symm
    (Manifold.Orientation.Preserves.of_inverse he e.apply_symm_apply
      (e.contMDiff.mdifferentiable h1) (e.symm.contMDiff.mdifferentiable h1))
  refine ⟨B, ⟨(((product X).arc).map
    (continuous_inl (X := (BordismB.cylinder M).carrier)
      (Y := (BordismB.sphere 3).carrier))).cast ?_ ?_⟩, fun W hW => ?_⟩
  · rfl
  · rfl
  have hconn : ConnectedSpace B.carrier := hW ▸ W.connectedSpace
  have hc : ConnectedSpace ((BordismB.cylinder M).carrier ⊕ (BordismB.sphere 3).carrier) := hconn
  have h := isClopen_iff.1 (isClopen_range_inl (X := (BordismB.cylinder M).carrier)
    (Y := (BordismB.sphere 3).carrier))
  obtain ⟨z⟩ := (BordismB.nonempty_sphere_carrier 3)
  rcases h with h | h
  · exact (Set.range_eq_empty_iff.1 h).false ((product X).arc 0)
  · obtain ⟨a, ha⟩ := h.ge (mem_univ (Sum.inr z))
    exact Sum.inl_ne_inr ha

/-! ### Equivalence -/

/-- Every based cobordism is equivalent to itself. -/
theorem isEquiv_refl (W : BasedCobordism X X') : W.IsEquiv W :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, fun _ => rfl, fun _ => rfl,
    ContinuousMap.HomotopicRel.refl _⟩

/-- Equivalence of based cobordisms is symmetric. -/
theorem isEquiv_symm {W W' : BasedCobordism X X'} (h : W.IsEquiv W') : W'.IsEquiv W := by
  obtain ⟨ψ, hψ, hin, hout, ⟨H⟩⟩ := h
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨ψ.symm, Manifold.Orientation.Preserves.of_inverse hψ ψ.apply_symm_apply
    (ψ.contMDiff.mdifferentiable h1) (ψ.symm.contMDiff.mdifferentiable h1),
    fun x => by rw [← hin x, ψ.symm_apply_apply], fun y => by rw [← hout y, ψ.symm_apply_apply],
    ⟨((H.compContinuousMap ⟨ψ.symm, ψ.symm.continuous⟩).cast rfl rfl).symm.cast rfl ?_⟩⟩
  ext t
  exact ψ.symm_apply_apply _

/-- Equivalence of based cobordisms is transitive. -/
theorem isEquiv_trans {W W' W'' : BasedCobordism X X'} (h : W.IsEquiv W') (h' : W'.IsEquiv W'') :
    W.IsEquiv W'' := by
  obtain ⟨ψ, hψ, hin, hout, ⟨H⟩⟩ := h
  obtain ⟨χ, hχ, hin', hout', hH'⟩ := h'
  exact ⟨ψ.trans χ, hψ.diffeomorph_trans hχ, fun x => (congrArg χ (hin x)).trans (hin' x),
    fun y => (congrArg χ (hout y)).trans (hout' y),
    ContinuousMap.HomotopicRel.trans ⟨H.compContinuousMap ⟨χ, χ.continuous⟩⟩ hH'⟩

/-- On the four-manifolds equivalence is that of the bordism category, whose diffeomorphisms
respect collars: the one implies the other. -/
theorem bordism_equiv {W W' : BasedCobordism X X'} (h : W.IsEquiv W') :
    W.bordism.Equiv W'.bordism := by
  obtain ⟨ψ, hψ, hin, hout, -⟩ := h
  exact BordismB.equiv_of_boundary ψ hψ hin hout

/-- Conversely every equivalence of bordisms lifts, with the arc carried along. -/
theorem exists_isEquiv_of_bordism_equiv (W : BasedCobordism X X')
    {B : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold}
    (h : W.bordism.Equiv B) : ∃ W' : BasedCobordism X X', W'.bordism = B ∧ W.IsEquiv W' := by
  obtain ⟨ψ, hψ, hin, hout⟩ := BordismB.equiv_iff_exists_boundary.1 h
  have : ConnectedSpace B.carrier := ψ.surjective.connectedSpace ψ.continuous
  exact ⟨⟨B, (W.arc.map ψ.continuous).cast (hin _).symm (hout _).symm⟩, rfl,
    ψ, hψ, hin, hout, ContinuousMap.HomotopicRel.refl _⟩

/-- On a simply connected four-manifold the path is no further datum: there two pairs are
equivalent exactly when the four-manifolds are. -/
theorem isEquiv_iff_bordism_equiv {W W' : BasedCobordism X X'}
    [SimplyConnectedSpace W'.bordism.carrier] : W.IsEquiv W' ↔ W.bordism.Equiv W'.bordism := by
  refine ⟨bordism_equiv, fun h => ?_⟩
  obtain ⟨ψ, hψ, hin, hout⟩ := BordismB.equiv_iff_exists_boundary.1 h
  exact ⟨ψ, hψ, hin, hout, SimplyConnectedSpace.paths_homotopic
    ((W.arc.map ψ.continuous).cast (hin _).symm (hout _).symm) W'.arc⟩

/-- Changing the arc by a homotopy with fixed ends gives an equivalent cobordism. -/
theorem isEquiv_of_homotopic (W : BasedCobordism X X')
    {γ : Path (W.bordism.inEnd X.basepoint) (W.bordism.outEnd X'.basepoint)}
    (h : W.arc.Homotopic γ) : W.IsEquiv ⟨W.bordism, γ⟩ :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, fun _ => rfl, fun _ => rfl, h⟩

/-! ### The product -/

/-- The product is the cylinder, and its arc is vertical over the base point. -/
theorem product_values (X : BasedThreeManifold) (t : I) :
    (product X).bordism = BordismB.cylinder X.toClosedOrientedManifold ∧
      BordismB.cylinderProj X.toClosedOrientedManifold ((product X).arc t) = X.basepoint ∧
      ((product X).arc t : Icc (0 : ℝ) 1 × X.carrier).1 = t :=
  ⟨rfl, rfl, rfl⟩

open BasedThreeManifold in
/-- The twisted cylinder of the quarter turn, with the vertical arc. -/
def twisted : BasedCobordism halfTurn halfTurn where
  bordism := (product halfTurn).bordism.relabelOut
    BasedDiffeomorphism.quarterTurn.toDiffeomorph BasedDiffeomorphism.quarterTurn.preserves
  connectedSpace := (product halfTurn).connectedSpace
  arc := (product halfTurn).arc.cast rfl (congrArg (product halfTurn).bordism.outEnd
    ((congrArg BasedDiffeomorphism.quarterTurn.toDiffeomorph.symm
      BasedDiffeomorphism.quarterTurn.map_basepoint).symm.trans
        (BasedDiffeomorphism.quarterTurn.toDiffeomorph.symm_apply_apply _)))

/-- Non-example: the twisted cylinder is not equivalent to the product. -/
theorem not_isEquiv_twisted : ¬ (product BasedThreeManifold.halfTurn).IsEquiv twisted := by
  rintro ⟨ψ, -, hin, hout, ⟨G⟩⟩
  let f := HalfTurnModel.quarterTurn
  let p : C(twisted.bordism.carrier, Manifold.HalfTurn) :=
    BordismB.cylinderProj BasedThreeManifold.halfTurn.toClosedOrientedManifold
  let g : C(Manifold.HalfTurn, Manifold.HalfTurn) := ⟨f.symm, f.symm.continuous⟩
  have hψ0 : ∀ z, p (ψ ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), z)) = z := fun z => by
    rw [← BordismB.inEnd_cylinder_apply BasedThreeManifold.halfTurn.toClosedOrientedManifold z]
    exact (congrArg p (hin z)).trans
      (DFunLike.congr_fun (BordismB.cylinderProj_comp_inEnd
        BasedThreeManifold.halfTurn.toClosedOrientedManifold) z)
  have hψ1 : ∀ z, p (ψ ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), z)) = g z := fun z => by
    rw [← BordismB.outEnd_cylinder_apply BasedThreeManifold.halfTurn.toClosedOrientedManifold z]
    exact (congrArg p (hout z)).trans
      (DFunLike.congr_fun (BordismB.cylinderProj_comp_outEnd
        BasedThreeManifold.halfTurn.toClosedOrientedManifold) (f.symm z))
  let F : (ContinuousMap.id Manifold.HalfTurn).Homotopy g :=
    { toFun := fun q => p (ψ q)
      continuous_toFun := p.continuous.comp ψ.continuous
      map_zero_left := hψ0
      map_one_left := hψ1 }
  have hfix : g HalfTurnModel.origin = HalfTurnModel.origin :=
    (congrArg f.symm HalfTurnModel.quarterTurn_origin).symm.trans (f.symm_apply_apply _)
  let τ : Path HalfTurnModel.origin HalfTurnModel.origin :=
    (F.evalAt HalfTurnModel.origin).cast rfl hfix.symm
  have hτ : τ.Homotopic (Path.refl _) := ⟨(G.compContinuousMap p).cast rfl rfl⟩
  let seg := HalfTurnModel.axisLoop
  let img : Path HalfTurnModel.origin HalfTurnModel.origin :=
    (seg.map g.continuous).cast hfix.symm hfix.symm
  have e : (seg.trans τ).Homotopic (τ.trans img) :=
    (Path.Homotopic.map_trans_evalAt F seg).pathCast rfl hfix.symm
  have himg : seg.Homotopic img :=
    (((Path.Homotopic.refl seg).hcomp hτ).trans ⟨Path.Homotopy.transRefl seg⟩).symm.trans
      (e.trans ((hτ.hcomp (Path.Homotopic.refl img)).trans ⟨Path.Homotopy.reflTrans img⟩))
  obtain ⟨H⟩ := himg
  refine HalfTurnModel.not_homotopicRel_segment
    (γ₀ := (⟨f, f.continuous⟩ : C(Manifold.HalfTurn, Manifold.HalfTurn)).comp img.toContinuousMap)
    (fun t => ?_) (fun t => ?_) ⟨H.symm.compContinuousMap ⟨f, f.continuous⟩⟩
  · show f (f.symm (seg t)) = _
    rw [f.apply_symm_apply, HalfTurnModel.axisLoop_apply]
  · show f (seg t) = _
    rw [HalfTurnModel.axisLoop_apply]
    exact HalfTurnModel.turn_proj _

open BasedThreeManifold in
/-- The cylinder over the half-turn manifold with the arc that goes around the screw loop as it
climbs. -/
def screwed : BasedCobordism halfTurn halfTurn where
  bordism := (product halfTurn).bordism
  connectedSpace := (product halfTurn).connectedSpace
  arc :=
    { toFun := fun t => ((t, HalfTurnModel.screwLoop t) : Icc (0 : ℝ) 1 × Manifold.HalfTurn)
      continuous_toFun :=
        show Continuous fun t : Icc (0 : ℝ) 1 => (t, HalfTurnModel.screwLoop t) from
          continuous_id.prodMk HalfTurnModel.screwLoop.continuous
      source' := (congrArg (Prod.mk (0 : Icc (0 : ℝ) 1)) HalfTurnModel.screwLoop.source).trans
        (product halfTurn).arc.source
      target' := (congrArg (Prod.mk (1 : Icc (0 : ℝ) 1)) HalfTurnModel.screwLoop.target).trans
        (product halfTurn).arc.target }

/-- Non-example: the same cylinder with another class of arc is not equivalent to the product. -/
theorem not_isEquiv_screwed : ¬ (product BasedThreeManifold.halfTurn).IsEquiv screwed := by
  rintro ⟨ψ, -, hin, hout, ⟨G⟩⟩
  let M := BasedThreeManifold.halfTurn.toClosedOrientedManifold
  let p : C(screwed.bordism.carrier, Manifold.HalfTurn) := BordismB.cylinderProj M
  let F : (ContinuousMap.id Manifold.HalfTurn).Homotopy (ContinuousMap.id Manifold.HalfTurn) :=
    { toFun := fun q => p (ψ q)
      continuous_toFun := p.continuous.comp ψ.continuous
      map_zero_left := fun z =>
        ((congrArg (fun w => p (ψ w)) (BordismB.inEnd_cylinder_apply M z).symm).trans
          (congrArg p (hin z))).trans (DFunLike.congr_fun (BordismB.cylinderProj_comp_inEnd M) z)
      map_one_left := fun z =>
        ((congrArg (fun w => p (ψ w)) (BordismB.outEnd_cylinder_apply M z).symm).trans
          (congrArg p (hout z))).trans
            (DFunLike.congr_fun (BordismB.cylinderProj_comp_outEnd M) z) }
  exact HalfTurnModel.not_homotopic_evalAt_screwLoop F
    ⟨(G.compContinuousMap p).cast rfl rfl⟩

/-! ### Composites -/

/-- Every two cobordisms with a common end have a composite. -/
theorem exists_isComposite (W₁ : BasedCobordism X X') (W₂ : BasedCobordism X' X'') :
    ∃ W, IsComposite W₁ W₂ W := by
  let B := BordismB.glue W₁.bordism W₂.bordism
  let j₁ := BordismB.glueInl W₁.bordism W₂.bordism
  let j₂ := BordismB.glueInr W₁.bordism W₂.bordism
  have hB : BordismB.IsGluing W₁.bordism W₂.bordism B j₁ j₂ := BordismB.isGluing_glue _ _
  obtain ⟨⟨hc₁, hc₂⟩, -, ⟨hcov, heq⟩, -, -, -, ⟨ε, hε, hin⟩, δ, hδ, hout⟩ := id hB
  have hmid : j₁ (W₁.bordism.outEnd X'.basepoint) = j₂ (W₂.bordism.inEnd X'.basepoint) :=
    (heq _ _).2 ⟨X'.basepoint, rfl, rfl⟩
  have : ConnectedSpace B.carrier := by
    rw [connectedSpace_iff_univ, ← hcov]
    exact (isConnected_range hc₁).union ⟨_, mem_range_self (W₁.bordism.outEnd X'.basepoint),
      hmid ▸ mem_range_self (W₂.bordism.inEnd X'.basepoint)⟩
      (isConnected_range hc₂)
  have h0 : ((Manifold.halfLineMk 0).1 0 : ℝ) < min ε δ := by
    rw [show (Manifold.halfLineMk 0).1 0 = Manifold.halfLineCoord (Manifold.halfLineMk 0) from rfl,
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact lt_min hε hδ
  have hs : B.inEnd X.basepoint = j₁ (W₁.bordism.inEnd X.basepoint) :=
    (hin (_, X.basepoint) (h0.trans_le (min_le_left _ _))).symm
  have ht : B.outEnd X''.basepoint = j₂ (W₂.bordism.outEnd X''.basepoint) :=
    (hout (_, X''.basepoint) (h0.trans_le (min_le_right _ _))).symm
  refine ⟨⟨B, ((W₁.arc.map hc₁).cast hs rfl).trans ((W₂.arc.map hc₂).cast hmid ht)⟩, j₁, j₂,
    (W₁.arc.map hc₁).cast hs rfl, (W₂.arc.map hc₂).cast hmid ht, hB, fun _ => rfl, fun _ => rfl,
    Path.Homotopic.refl _⟩

/-- Composites are unique up to equivalence. -/
theorem isComposite_unique {W₁ : BasedCobordism X X'} {W₂ : BasedCobordism X' X''}
    {W W' : BasedCobordism X X''} (h : IsComposite W₁ W₂ W) (h' : IsComposite W₁ W₂ W') :
    W.IsEquiv W' := by
  obtain ⟨j₁, j₂, a, b, hg, hl, hr, hγ⟩ := h
  obtain ⟨k₁, k₂, a', b', hg', hl', hr', hδ⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  have hloc := hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂
  have hbij := hg.bijective_comparison hg' hψ₁ hψ₂
  have h0 : ((Manifold.halfLineMk 0).1 0 : ℝ) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨hloc.diffeomorphOfBijective hbij, hg.preserves_comparison hg' hψ₁ hψ₂,
    fun x => ?_, fun y => ?_, ?_⟩
  · obtain ⟨ε, hε, hc⟩ := hg.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := hg'.exists_inCollar
    show ψ (W.bordism.inCollar (_, x)) = W'.bordism.inCollar (_, x)
    rw [← hc _ (by show ((Manifold.halfLineMk 0).1 0 : ℝ) < ε; rwa [h0]), hψ₁,
      hc' _ (by show ((Manifold.halfLineMk 0).1 0 : ℝ) < ε'; rwa [h0])]
  · obtain ⟨ε, hε, hc⟩ := hg.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := hg'.exists_outCollar
    show ψ (W.bordism.outCollar (_, y)) = W'.bordism.outCollar (_, y)
    rw [← hc _ (by show ((Manifold.halfLineMk 0).1 0 : ℝ) < ε; rwa [h0]), hψ₂,
      hc' _ (by show ((Manifold.halfLineMk 0).1 0 : ℝ) < ε'; rwa [h0])]
  · obtain ⟨G⟩ := hγ
    refine ContinuousMap.HomotopicRel.trans
      ⟨(G.symm.compContinuousMap ⟨ψ, hloc.contMDiff.continuous⟩).cast rfl ?_⟩ hδ
    ext t
    show ψ (a.trans b t) = a'.trans b' t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [hl, hl', hψ₁]
    · rw [hr, hr', hψ₂]

/-- Non-example: two products compose to no cylinder with another class of arc. -/
theorem not_isComposite_screwed :
    ¬ IsComposite (product BasedThreeManifold.halfTurn) (product BasedThreeManifold.halfTurn)
      screwed := by
  rintro ⟨j₁, j₂, a, b, hg, hl, hr, ⟨G⟩⟩
  obtain ⟨⟨hc₁, hc₂⟩, -, ⟨-, heq⟩, -, -, -, ⟨ε, hε, hi⟩, δ, hδ, ho⟩ := id hg
  let M := BasedThreeManifold.halfTurn.toClosedOrientedManifold
  let C := BordismB.cylinder M
  let p : C(screwed.bordism.carrier, Manifold.HalfTurn) := BordismB.cylinderProj M
  have h0 : ((Manifold.halfLineMk 0).1 0 : ℝ) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let k : C(Manifold.HalfTurn, Manifold.HalfTurn) :=
    p.comp ((⟨j₁, hc₁⟩ : C(_, _)).comp C.outEnd)
  let F₁ : (ContinuousMap.id Manifold.HalfTurn).Homotopy k :=
    { toFun := fun q => p (j₁ q)
      continuous_toFun := p.continuous.comp hc₁
      map_zero_left := fun z =>
        (congrArg (fun w => p (j₁ w)) (BordismB.inEnd_cylinder_apply M z).symm).trans
          ((congrArg p (hi (_, z) (h0.trans_lt hε))).trans
            (DFunLike.congr_fun (BordismB.cylinderProj_comp_inEnd M) z))
      map_one_left := fun z =>
        congrArg (fun w => p (j₁ w)) (BordismB.outEnd_cylinder_apply M z).symm }
  let F₂ : k.Homotopy (ContinuousMap.id Manifold.HalfTurn) :=
    { toFun := fun q => p (j₂ q)
      continuous_toFun := p.continuous.comp hc₂
      map_zero_left := fun z =>
        (congrArg (fun w => p (j₂ w)) (BordismB.inEnd_cylinder_apply M z).symm).trans
          (congrArg p ((heq _ _).2 ⟨z, rfl, rfl⟩).symm)
      map_one_left := fun z =>
        (congrArg (fun w => p (j₂ w)) (BordismB.outEnd_cylinder_apply M z).symm).trans
          ((congrArg p (ho (_, z) (h0.trans_lt hδ))).trans
            (DFunLike.congr_fun (BordismB.cylinderProj_comp_outEnd M) z)) }
  refine HalfTurnModel.not_homotopic_evalAt_screwLoop (F₁.trans F₂)
    ⟨(G.compContinuousMap p).cast (ContinuousMap.ext fun t => ?_) rfl⟩
  show p ((a.trans b) t) = F₁.trans F₂ (t, HalfTurnModel.origin)
  rw [Path.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact congrArg p (hl _)
  · exact congrArg p (hr _)

/-- The product is a unit for composites: followed by it, a cobordism is unchanged. -/
theorem isComposite_product_right (W : BasedCobordism X X') :
    IsComposite W (product X') W :=
  let ⟨j₁, j₂, a, b, hg, ha, hb, h⟩ := BordismB.exists_isGluing_cylinder_arc W.bordism W.arc
  ⟨j₁, j₂, a, b, hg, ha, hb, h⟩

/-- The product is a unit on the left: the vertical segment followed by the arc is homotopic to
the arc. -/
theorem isComposite_product_left (W : BasedCobordism X X') :
    IsComposite (product X) W W :=
  let ⟨j₁, j₂, a, b, hg, ha, hb, h⟩ := BordismB.exists_isGluing_cylinder_arc_left W.bordism W.arc
  ⟨j₁, j₂, a, b, hg, ha, hb, h⟩

/-- A composite gives the composite morphism of the bordism category. -/
theorem bordism_comp {W₁ : BasedCobordism X X'} {W₂ : BasedCobordism X' X''}
    {W : BasedCobordism X X''} (h : IsComposite W₁ W₂ W) :
    BordismB.Hom.comp (.mk W₁.bordism) (.mk W₂.bordism) = BordismB.Hom.mk W.bordism := by
  obtain ⟨j₁, j₂, -, -, hg, -⟩ := h
  exact BordismB.Hom.comp_eq_of_isComp ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, hg⟩

/-! ### Two-handles -/

variable {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K} {W : BasedCobordism X X'}
  {c : X.carrier × unitInterval → W.bordism.carrier}

/-- The outgoing manifold is a surgery on a framed circle in the tube, with its core on the
knot and its framing curve on the parallel. -/
theorem isTwoHandle_surgery (h : W.IsTwoHandle T c) :
    ∃ S : Manifold.FramedSphere.Embedding X.orientation 1 2,
      Manifold.FramedSphere.IsSurgery
        (Manifold.FramedSphere.sphere 1 2 (by simp) S) X'.orientation ∧
      ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          (v.1 = 0 → S.toFun (u, v) = K 0 t) ∧
          (v.1 0 = 1 → v.1 1 = 0 → S.toFun (u, v) = T.parallel 0 0 t) := by
  obtain ⟨-, -, S, g, γ, hS, htr, -⟩ := h
  obtain ⟨_, hs⟩ := Manifold.FramedSphere.Embedding.IsTrace.isSurgery
    (⟨c, g, htr⟩ : S.IsTrace X'.orientation W.bordism.orientation
      (Sum.elim W.bordism.inEnd W.bordism.outEnd))
  refine ⟨S, hs,
    fun u v t h0 h1 => ⟨fun hv => ?_, fun hv0 hv1 => ?_⟩⟩
  · rw [hS u v t h0 h1, hv, ← T.core 0 t]
    congr 2
    apply Complex.ext <;> simp
  · rw [hS u v t h0 h1, hv0, hv1]
    show _ = T 0 (t, 1)
    congr 2
    apply Complex.ext <;> simp

/-- The bottom of the cylinder is the incoming end and the base point goes straight up. -/
theorem isTwoHandle_ends (h : W.IsTwoHandle T c) :
    (∀ x, c (x, 0) = W.bordism.inEnd x) ∧
      c (X.basepoint, 1) = W.bordism.outEnd X'.basepoint := by
  obtain ⟨-, -, S, g, γ, -, htr, hγ, ⟨H⟩⟩ := h
  refine ⟨fun x => (htr.2.2.2.2.2.2.2.2.1 x).symm, ?_⟩
  rw [← hγ 1]
  simpa using H.fst_eq_snd (show (1 : I) ∈ ({0, 1} : Set I) by simp)

/-- The arc is determined up to homotopy with fixed ends: of two arcs of one cobordism with the same
handle and the same cylinder, either goes with the vertical segment. -/
theorem isTwoHandle_arc (h : W.IsTwoHandle T c)
    {γ : Path (W.bordism.inEnd X.basepoint) (W.bordism.outEnd X'.basepoint)}
    (h' : IsTwoHandle (⟨W.bordism, γ⟩ : BasedCobordism X X') T c) : W.arc.Homotopic γ := by
  obtain ⟨-, -, _, _, a, -, -, ha, h⟩ := h
  obtain ⟨-, -, _, _, b, -, -, hb, h'⟩ := h'
  obtain rfl : a = b := ContinuousMap.ext fun t => (ha t).trans (hb t).symm
  exact h.symm.trans h'

/-- Non-example: no two-handle cobordism has the base point in the closed tube, not even on its
boundary torus, which lies on both ends. -/
theorem not_isTwoHandle_of_mem_closedTube (h : X.basepoint ∈ T.closedTube) :
    ¬ W.IsTwoHandle T c := fun hW => hW.2.1 h

/-- Non-example: no two-handle cobordism has the base point on the knot. -/
theorem not_isTwoHandle_of_mem (t : ℝ) (ht : K 0 t = X.basepoint) : ¬ W.IsTwoHandle T c := by
  refine not_isTwoHandle_of_mem_closedTube (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, ?_⟩, ?_⟩)
  · simp
  · rw [T.core, ht]

/-- Non-example: the reversed orientation of a two-handle cobordism makes none. -/
theorem not_isTwoHandle_neg (h : W.IsTwoHandle T c) :
    ∃ S : Manifold.FramedSphere.Embedding X.orientation 1 2,
      S.IsTrace X'.orientation W.bordism.orientation
          (Sum.elim W.bordism.inEnd W.bordism.outEnd) ∧
        ¬ S.IsTrace X'.orientation (-W.bordism.orientation)
          (Sum.elim W.bordism.inEnd W.bordism.outEnd) := by
  obtain ⟨-, -, S, g, γ, -, htr, -⟩ := h
  exact ⟨S, ⟨c, g, htr⟩, Manifold.FramedSphere.Embedding.IsTrace.not_neg ⟨c, g, htr⟩⟩

variable {K' : Knot.Link (𝓡 3) X'.carrier 1} {T' : Knot.Tube K'}

/-- Outside the solid tori the meridian of the dual tube runs along the parallel of the tube and
its parallel runs backwards along the parallel and backwards about the meridian. -/
theorem isDualTube_curves (h : W.IsDualTube T c T') {r : ℝ} (hr : 1 < r) (s : ℝ) :
    W.bordism.outEnd (T' 0 (0, (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
        c (T 0 (s, (r : ℂ)), 1) ∧
      W.bordism.outEnd (T' 0 (s, (r : ℂ))) =
        c (T 0 (-s, (r : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)), 1) := by
  set u : ℝ := Real.log (Real.log r) with hu
  have he : Complex.exp (Complex.exp (u : ℂ)) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj, hu,
      Real.exp_log (Real.log_pos hr), Real.exp_log (one_pos.trans hr)]
  constructor
  · simpa [Complex.exp_add, he] using h 0 u s
  · simpa [Complex.exp_add, he] using h s u 0

/-- In a surgery triangle the third dual tube is the first tube: the third cobordism carries the
point of `T` with angles `(t, θ)` back to itself. -/
theorem surgeryTriangle_closes {X₀ X₁ : BasedThreeManifold} {K₀ : Knot.Link (𝓡 3) X₀.carrier 1}
    {K₁ : Knot.Link (𝓡 3) X₁.carrier 1} {T₀ : Knot.Tube K₀} {T₁ : Knot.Tube K₁}
    {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X}
    {c₀ : X.carrier × unitInterval → W₀.bordism.carrier}
    {c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier}
    {c₂ : X₁.carrier × unitInterval → W₂.bordism.carrier}
    (h₀ : W₀.IsDualTube T c₀ T₀) (h₁ : W₁.IsDualTube T₀ c₁ T₁)
    (hclose : ∀ x ∉ T.closedTube, ∀ (x₀ : X₀.carrier) (x₁ : X₁.carrier),
      W₀.bordism.outEnd x₀ = c₀ (x, 1) → W₁.bordism.outEnd x₁ = c₁ (x₀, 1) →
        W₂.bordism.outEnd x = c₂ (x₁, 1)) :
    W₂.IsDualTube T₁ c₂ T := by
  intro t u θ
  refine hclose _ ?_
    (T₀ 0 (-θ, Complex.exp (Complex.exp u + ((t - θ : ℝ) : ℂ) * Complex.I))) _ ?_ ?_
  · simp only [Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
      Metric.mem_closedBall, dist_zero_right, not_exists, not_and]
    rintro i ⟨s, z⟩ hz he
    obtain ⟨-, rfl, -⟩ := T.injective he
    have : ‖Complex.exp (Complex.exp (u : ℂ) + (θ : ℂ) * Complex.I)‖ =
        Real.exp (Real.exp u) := by
      simp [Complex.norm_exp, Complex.exp_ofReal_re]
    rw [this] at hz
    exact absurd (Real.one_lt_exp_iff.2 (Real.exp_pos u)) (not_lt.2 hz)
  · rw [h₀ (-θ) u (t - θ)]
    congr 4 <;> push_cast <;> ring_nf
  · rw [h₁ (θ - t) u (-t)]
    congr 4 <;> push_cast <;> ring_nf

/-- A surgery triangle is symmetric: each of its three cobordisms is a two-handle cobordism
along a tube, and the next tube is the dual of it, cyclically. -/
theorem isSurgeryTriangle_dualTubes {X₀ X₁ : BasedThreeManifold} {W₀ : BasedCobordism X X₀}
    {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X}
    (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    ∃ (K₀ : Knot.Link (𝓡 3) X₀.carrier 1) (T₀ : Knot.Tube K₀)
      (K₁ : Knot.Link (𝓡 3) X₁.carrier 1) (T₁ : Knot.Tube K₁)
      (c₀ : X.carrier × unitInterval → W₀.bordism.carrier)
      (c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier)
      (c₂ : X₁.carrier × unitInterval → W₂.bordism.carrier),
      (W₀.IsTwoHandle T c₀ ∧ W₁.IsTwoHandle T₀ c₁ ∧ W₂.IsTwoHandle T₁ c₂) ∧
        W₀.IsDualTube T c₀ T₀ ∧ W₁.IsDualTube T₀ c₁ T₁ ∧ W₂.IsDualTube T₁ c₂ T := by
  obtain ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, h₀, d₀, h₁, d₁, h₂, hc⟩ := h
  exact ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, ⟨h₀, h₁, h₂⟩, d₀, d₁,
    surgeryTriangle_closes d₀ d₁ hc⟩

/-- A surgery triangle can be rotated: the last two cobordisms and the first are those of the
triangle of the dual knot in the second manifold. -/
theorem isSurgeryTriangle_rotate {X₀ X₁ : BasedThreeManifold} {W₀ : BasedCobordism X X₀}
    {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X}
    (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    ∃ (K₀ : Knot.Link (𝓡 3) X₀.carrier 1) (T₀ : Knot.Tube K₀)
      (c₀ : X.carrier × unitInterval → W₀.bordism.carrier),
      W₀.IsTwoHandle T c₀ ∧ W₀.IsDualTube T c₀ T₀ ∧ IsSurgeryTriangle T₀ W₁ W₂ W₀ := by
  obtain ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, h₀, d₀, h₁, d₁, h₂, hc⟩ := h
  refine ⟨K₀, T₀, c₀, h₀, d₀, K₁, T₁, K, T, c₁, c₂, c₀, h₁, d₁, h₂,
    surgeryTriangle_closes d₀ d₁ hc, h₀, fun x hx x₁ y e₁ e₂ => ?_⟩
  obtain ⟨z, hz, e⟩ := exists_top_of_notMem_closedTube h₀ d₀ hx
  have h' : y = z := congrArg Prod.snd
    (W₂.bordism.injective_outCollar (e₂.trans (hc z hz x x₁ e e₁).symm))
  rw [h']
  exact e

/-- The slope of the second surgery of a triangle: seen in `Y`, the meridian of its solid torus
runs backwards along the parallel and backwards about the meridian. -/
theorem isSurgeryTriangle_slope {X₀ X₁ : BasedThreeManifold} {W₀ : BasedCobordism X X₀}
    {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X} (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    ∃ (K₁ : Knot.Link (𝓡 3) X₁.carrier 1) (T₁ : Knot.Tube K₁)
      (c₀ : X.carrier × unitInterval → W₀.bordism.carrier)
      (c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier),
      W₀.IsTwoHandle T c₀ ∧ (∀ y, c₁ (y, 0) = W₁.bordism.inEnd y) ∧
        ∀ r : ℝ, 1 < r → ∀ s : ℝ, ∃ x₀ : X₀.carrier,
          W₁.bordism.outEnd (T₁ 0 (0, (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
              c₁ (x₀, 1) ∧
            W₀.bordism.outEnd x₀ =
              c₀ (T 0 (-s, (r : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)), 1) := by
  obtain ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, h₀, d₀, h₁, d₁, -, -⟩ := h
  exact ⟨K₁, T₁, c₀, c₁, h₀, (isTwoHandle_ends h₁).1, fun r hr s =>
    ⟨T₀ 0 (s, (r : ℂ)), (isDualTube_curves d₁ hr s).1, (isDualTube_curves d₀ hr s).2⟩⟩

/-- Non-example: no surgery triangle has the base point on its knot. -/
theorem not_isSurgeryTriangle_of_mem {X₀ X₁ : BasedThreeManifold} (t : ℝ)
    (ht : K 0 t = X.basepoint) (W₀ : BasedCobordism X X₀) (W₁ : BasedCobordism X₀ X₁)
    (W₂ : BasedCobordism X₁ X) : ¬ IsSurgeryTriangle T W₀ W₁ W₂ := fun h => by
  obtain ⟨-, -, -, -, c₀, -, -, h₀, -⟩ := h
  exact not_isTwoHandle_of_mem t ht h₀

/-! ### The zero-framed unknot -/

/-- Example: there is a two-handle cobordism of the great circle of the 3-sphere, framed by its
standard tube, to a based `S² × S¹`, with a tube of the dual knot in the latter. -/
theorem exists_isTwoHandle_unknot :
    ∃ (X' : BasedThreeManifold)
      (_ : X'.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BasedCobordism UnknotTrace.sphereBased X')
      (c : UnknotTrace.sphereBased.carrier × unitInterval → W.bordism.carrier)
      (K' : Knot.Link (𝓡 3) X'.carrier 1) (T' : Knot.Tube K'),
      W.IsTwoHandle (Knot.SphereTube.tube 0) c ∧
        W.IsDualTube (Knot.SphereTube.tube 0) c T' :=
  ⟨UnknotTrace.sideBased, UnknotTrace.factors, UnknotTrace.cobordism, UnknotTrace.cyl,
    UnknotTrace.dualKnot, UnknotTrace.dualTube, UnknotTrace.isTwoHandle_cobordism,
    UnknotTrace.isDualTube⟩

/-- Example: the zero-framed unknot has the three cobordisms of a surgery triangle. -/
theorem exists_isSurgeryTriangle_unknot :
    ∃ (X₀ X₁ : BasedThreeManifold) (W₀ : BasedCobordism UnknotTrace.sphereBased X₀)
      (W₁ : BasedCobordism X₀ X₁) (W₂ : BasedCobordism X₁ UnknotTrace.sphereBased),
      IsSurgeryTriangle (Knot.SphereTube.tube 0) W₀ W₁ W₂ := by
  have hb := UnknotTrace.isTwoHandle_cobordism.2.1
  refine exists_isSurgeryTriangle _ UnknotTrace.isTwoHandle_cobordism.1 ⟨?_, ?_⟩
  · exact fun h => hb ((Knot.SphereTube.tube 0).closedTube_eq ▸ Or.inl h)
  · exact fun h => hb ((Knot.SphereTube.tube 0).closedTube_eq ▸ Or.inr (mem_iUnion.2 ⟨0, h⟩))

end FloerAnalysis.BasedCobordism

namespace Supplements.BasedCobordismSanity

open scoped Manifold ContDiff
open FloerAnalysis FloerAnalysis.BasedCobordism Knot Metric Set

variable {X X' X₀ X₁ : BasedThreeManifold}

/-! ### Framings of knots in the 3-sphere -/

variable {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}

/-- A two-handle cobordism from the 3-sphere leads to the surgery on the knot whose framing is the
linking number of the knot with the parallel of the tube. -/
theorem isTwoHandle_isSurgery {W : BasedCobordism (basedSphere p) X}
    {c : (basedSphere p).carrier × unitInterval → W.bordism.carrier}
    (h : W.IsTwoHandle (K := K) T c) :
    Kirby.IsSurgery ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩ X.carrier
      X.orientation :=
  isSurgery_of_isTwoHandle h

/-- A surgery triangle that starts at the 3-sphere with the framing `n` has the surgeries with the
framings `n` and `n + 1`. -/
theorem isSurgeryTriangle_isSurgery {W₀ : BasedCobordism (basedSphere p) X₀}
    {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ (basedSphere p)}
    (h : IsSurgeryTriangle (K := K) T W₀ W₁ W₂) {n : ℤ}
    (hn : (T.corePair 0).sphereLinkingNumber 0 1 = n) :
    Kirby.IsSurgery ⟨K, fun _ => n⟩ X₀.carrier X₀.orientation ∧
      Kirby.IsSurgery ⟨K, fun _ => n + 1⟩ X₁.carrier X₁.orientation :=
  hn ▸ isSurgery_of_isSurgeryTriangle h

/-- A two-handle cobordism from the 3-sphere with the framing `n` leads to a manifold with the first
homology `ℤ/n`. -/
theorem isTwoHandle_homologyOne {W : BasedCobordism (basedSphere p) X}
    {c : (basedSphere p).carrier × unitInterval → W.bordism.carrier}
    (h : W.IsTwoHandle (K := K) T c) {n : ℤ} (hn : (T.corePair 0).sphereLinkingNumber 0 1 = n) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of X.carrier)) ≃+ ZMod n.natAbs) :=
  nonempty_homologyOne_of_isSurgery (hn ▸ isSurgery_of_isTwoHandle h)

/-- In a surgery triangle that starts at the 3-sphere with the framing `n` the first homology of the
other two manifolds is `ℤ/n` and `ℤ/(n + 1)`. -/
theorem isSurgeryTriangle_homologyOne {W₀ : BasedCobordism (basedSphere p) X₀}
    {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ (basedSphere p)}
    (h : IsSurgeryTriangle (K := K) T W₀ W₁ W₂) {n : ℤ}
    (hn : (T.corePair 0).sphereLinkingNumber 0 1 = n) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of X₀.carrier)) ≃+ ZMod n.natAbs) ∧
      Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of X₁.carrier)) ≃+ ZMod (n + 1).natAbs) :=
  (isSurgeryTriangle_isSurgery h hn).imp nonempty_homologyOne_of_isSurgery
    nonempty_homologyOne_of_isSurgery

/-- Example: for every knot in the 3-sphere, every base point off it and every integer `n` there is
a surgery triangle with the framing `n`. -/
theorem exists_isSurgeryTriangle_framing
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hp : p ∉ range (K 0)) (n : ℤ) :
    ∃ (T : Tube K) (X₀ X₁ : BasedThreeManifold) (W₀ : BasedCobordism (basedSphere p) X₀)
      (W₁ : BasedCobordism X₀ X₁) (W₂ : BasedCobordism X₁ (basedSphere p)),
      (T.corePair 0).sphereLinkingNumber 0 1 = n ∧ IsSurgeryTriangle (K := K) T W₀ W₁ W₂ :=
  exists_isSurgeryTriangle_sphereLinkingNumber K hp n

/-! ### The sphere of square minus one -/

/-- The four-manifold contains a sphere of self-intersection `-1`: an embedded sphere meets
another one, which is homotopic to it, in one point with sign `-1`. -/
def HasMinusOneSphere (W : BasedCobordism X X') : Prop :=
  ∃ σ σ' : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.bordism.carrier),
    σ.Homotopic σ' ∧ Function.Injective σ ∧ Function.Injective σ' ∧
      (∃ x, ∀ a b, σ a = σ' b ↔ a = x ∧ b = x) ∧
        ∀ o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          Manifold.intersectionNumber o o W.bordism.orientation σ σ' = -1

/-- In a surgery triangle the composite of any two successive cobordisms, cyclically, contains a
sphere of self-intersection `-1`. -/
theorem isSurgeryTriangle_hasMinusOneSphere {K : Link (𝓡 3) X.carrier 1} {T : Tube K}
    {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X}
    (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    (∀ W, IsComposite W₀ W₁ W → HasMinusOneSphere W) ∧
      (∀ W, IsComposite W₁ W₂ W → HasMinusOneSphere W) ∧
        ∀ W, IsComposite W₂ W₀ W → HasMinusOneSphere W := by
  obtain ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, ⟨h₀, h₁, h₂⟩, d₀, d₁, d₂⟩ := isSurgeryTriangle_dualTubes h
  exact ⟨fun _ => SurgerySphere.exists_intersectionNumber_eq_neg_one h₀ d₀ h₁,
    fun _ => SurgerySphere.exists_intersectionNumber_eq_neg_one h₁ d₁ h₂,
    fun _ => SurgerySphere.exists_intersectionNumber_eq_neg_one h₂ d₂ h₀⟩

end Supplements.BasedCobordismSanity

end
