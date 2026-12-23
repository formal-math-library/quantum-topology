/-
The group of the surface of a stage less some centres.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Punctured
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Group
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy

/-!
# The surface of a stage less some centres

The surface of a stage is what is left of it outside the open meridian discs with these discs
glued in.  So, less the centres of some of them, its group is that outside with the circles at the
other discs killed.

## Main results

* `CyclicSurgery.Split.exists_punctured_group_of_clopen`: this for a part that is open and closed
  in the surface.
-/

open Set Function Metric Topology Real
open scoped NNReal unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

namespace TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  {P : TubedPosition W} (E : P.SolidParam) {U C : Set Circle} (hU : IsArcs P.num U)
  (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))

include hU hW hflat in
/-- The closed discs at some of the caps are sectors with open interior in each part of the surface
that contains them. -/
theorem exists_capSectors (hCU : C ⊆ U) {X : Set W} (hX : X ⊆ E.stageSurface U)
    (hmem : E.hat '' (closedBall 0 1 ×ˢ caps P C) ⊆ X) :
    ∃ h : ↥(closedBall (0 : ℂ) 1 ×ˢ caps P C) → X, (∀ p, (h p : W) = E.hat p) ∧
      IsClosedEmbedding h ∧ IsOpen (h '' {p | ‖p.1.1‖ < 1}) := by
  have := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : ℂ) 1).prod (finite_caps (P := P) C).isCompact)
  let h : ↥(closedBall (0 : ℂ) 1 ×ˢ caps P C) → X := fun p => ⟨E.hat p, hmem ⟨_, p.2, rfl⟩⟩
  refine ⟨h, fun _ => rfl, ((E.isOpenEmbedding_hat.continuous.comp
    continuous_subtype_val).subtype_mk _).isClosedEmbedding fun p q hpq =>
      Subtype.ext (E.isOpenEmbedding_hat.injective (congrArg Subtype.val hpq)), ?_⟩
  have hsub : ∀ θ : caps P C, (θ : Circle) ∈ caps P U := fun θ => ⟨hCU θ.2.1, θ.2.2⟩
  have hO : IsOpen (⋃ θ : caps P C, E.capDisc (hsub θ) '' ball 0 1) := isOpen_iUnion fun θ =>
    (E.isOpenEmbedding_capDisc hU hW hflat (hsub θ)).isOpenMap _ isOpen_ball
  convert hO.preimage (continuous_inclusion hX) using 1
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨⟨z, θ⟩, hz, hθ⟩, hp, rfl⟩
    exact ⟨⟨θ, hθ⟩, z, mem_ball_zero_iff.2 hp, Subtype.ext rfl⟩
  · rintro ⟨θ, z, hz, e⟩
    exact ⟨⟨(z, θ), ball_subset_closedBall hz, θ.2⟩, mem_ball_zero_iff.1 hz,
      Subtype.ext (congrArg Subtype.val e :)⟩

omit [T2Space W] [SecondCountableTopology W] in
/-- A disc of a stage surface is in or out of each part that is open and closed in it. -/
theorem hat_mem_of_clopen {X : Set W} (hXc : IsClosed X) (hrest : IsClosed (E.stageSurface U \ X))
    {θ : Circle} (hθ : θ ∈ caps P U) {z : ℂ} (hz : E.hat (z, θ) ∈ X) (w : ℂ) :
    E.hat (w, θ) ∈ X := by
  by_contra hw
  obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ.image _
    ((E.isOpenEmbedding_hat.continuous.comp (by fun_prop)).continuousOn
      : ContinuousOn (fun v : ℂ => E.hat (v, θ)) univ)) X (E.stageSurface U \ X) hXc hrest
    (by
      rintro _ ⟨v, -, rfl⟩
      exact (Classical.em _).imp id fun h => ⟨E.hat_cap_mem_stageSurface hθ v, h⟩)
    ⟨_, mem_image_of_mem _ (mem_univ z), hz⟩
    ⟨_, mem_image_of_mem _ (mem_univ w), E.hat_cap_mem_stageSurface hθ w, hw⟩
  exact hv'.2 hv

end TubedPosition.SolidParam

open TubedPosition.SolidParam

namespace Split

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [T2Space W]
  [SecondCountableTopology W] {S : Split M} {P : TubedPosition W} (E : P.SolidParam)
  {A B : Set Circle} (hA : IsArcs P.num A) (hB : IsArcs P.num B) (hAB : Disjoint A B)
  (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  {j : M → W} (hj : IsEmbedding j)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))

omit [T2Space W] [SecondCountableTopology W] in
include hpos in
/-- The rim of a disc is the circle of the torus at its angle. -/
theorem hat_rim (u θ : Circle) : E.hat ((u : ℂ), θ) = j (S.torus (u, θ)) := by
  refine Eq.trans ?_ (hpos (u, θ) 0)
  rw [show ((u : ℂ), θ) = radial ((u, θ), 0) by simp [radial, radius], E.hat_radial]
  rfl

include hA hB hAB hW hflat hj hpos in
/-- **A part of the punctured surface of a stage.** -/
theorem exists_punctured_group_of_clopen {X : Set W} (hX : X ⊆ E.stageSurface (A ∪ B))
    (hXc : IsClosed X) (hrest : IsClosed (E.stageSurface (A ∪ B) \ X))
    {Y : Set M} [PathConnectedSpace Y]
    (hY : j '' Y = X \ E.hat '' (ball 0 1 ×ˢ caps P (A ∪ B))) (x : Y)
    {L : Set ℕ} (hL : ∀ θ ∈ caps P A, ∃ k ∈ L, θ = Circle.exp (π * k / S.num))
    (f : C(Y, ↥(X \ E.centres B))) (hf : ∀ y, (f y : W) = j y) :
    Surjective (FundamentalGroup.map f x) ∧
      (FundamentalGroup.map f x).ker ≤ S.circleKernel x L := by
  have hU := hA.union hB
  have hinj := E.isOpenEmbedding_hat.injective
  -- the angles of the discs in the part
  set Θ : Set Circle := {θ | E.hat (0, θ) ∈ X}
  have hin : ∀ {θ}, θ ∈ caps P (A ∪ B) → ∀ z : ℂ, E.hat (z, θ) ∈ X → θ ∈ Θ :=
    fun hθ z hz => E.hat_mem_of_clopen hXc hrest hθ hz 0
  have hdisc : ∀ {θ}, θ ∈ caps P (A ∪ B) → θ ∈ Θ → ∀ z : ℂ, E.hat (z, θ) ∈ X :=
    fun hθ h z => E.hat_mem_of_clopen hXc hrest hθ h z
  -- outside the open discs of the arcs to be emptied
  set Z := X \ E.hat '' (ball 0 1 ×ˢ caps P B) with hZ
  have hYZ : j '' Y ⊆ Z := hY ▸ sdiff_subset_sdiff_right
    (image_mono (prod_mono subset_rfl fun θ hθ => ⟨.inr hθ.1, hθ.2⟩))
  obtain ⟨h, hh, hhe, hho⟩ := E.exists_capSectors (C := A ∩ Θ) hU hW hflat
    (inter_subset_left.trans subset_union_left) (show Z ⊆ _ from sdiff_subset.trans hX) (by
      rintro _ ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩
      refine ⟨hdisc ⟨.inl hθ.1.1, hθ.2⟩ hθ.1.2 z, fun ⟨q, hq, e⟩ => ?_⟩
      obtain rfl := hinj e
      exact disjoint_left.1 hAB hθ.1.1 hq.2.1)
  have hout : ∀ z : Z, z ∈ FundamentalGroup.Sector.outside h ↔ (z : W) ∈ j '' Y := fun z => by
    rw [hY, FundamentalGroup.Sector.outside]
    refine ⟨fun hz => ⟨z.2.1, fun ⟨⟨w, θ⟩, ⟨hw, hθ⟩, e⟩ => ?_⟩, ?_⟩
    · rcases hθ.1 with h1 | h1
      · exact hz ⟨⟨(w, θ), ball_subset_closedBall hw, ⟨h1, hin hθ w (e ▸ z.2.1)⟩, hθ.2⟩,
          mem_ball_zero_iff.1 hw, Subtype.ext ((hh _).trans e)⟩
      · exact z.2.2 ⟨(w, θ), ⟨hw, h1, hθ.2⟩, e⟩
    · rintro hz ⟨p, hp, e⟩
      exact hz.2 ⟨p, ⟨mem_ball_zero_iff.2 hp, .inl p.2.2.1.1, p.2.2.2⟩,
        (hh p).symm.trans (congrArg Subtype.val e)⟩
  let k : C(Y, FundamentalGroup.Sector.outside h) :=
    ⟨fun y => ⟨⟨j y, hYZ ⟨y, y.2, rfl⟩⟩, (hout _).2 ⟨y, y.2, rfl⟩⟩,
      ((hj.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hk : IsHomeomorph k := by
    refine (isHomeomorph_iff_isEmbedding_surjective).2 ⟨?_, fun z => ?_⟩
    · exact .of_comp k.continuous
        (continuous_subtype_val.comp continuous_subtype_val) (hj.comp .subtypeVal)
    · obtain ⟨y, hy, e⟩ := (hout z.1).1 z.2
      exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext e)⟩
  let e := hk.homeomorph
  have : PathConnectedSpace (FundamentalGroup.Sector.outside h) :=
    e.surjective.pathConnectedSpace e.continuous
  let ι₁ : C(Y, Z) := ⟨fun y => (k y).1, continuous_subtype_val.comp k.continuous⟩
  -- gluing in the discs
  have h1 : Surjective (FundamentalGroup.map ι₁ x) := fun c => by
    obtain ⟨d, hd⟩ := FundamentalGroup.Sector.surjective_map hhe hho (k x) c
    induction d using Path.Homotopic.Quotient.ind with | _ l =>
    refine ⟨FundamentalGroup.fromPath (qmk ((l.map e.symm.continuous).cast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm)), Eq.trans ?_ hd⟩
    exact congrArg qmk (Path.ext (funext fun t =>
      congrArg Subtype.val (e.apply_symm_apply (l t))))
  have h2 : (FundamentalGroup.map ι₁ x).ker ≤ S.circleKernel x L := by
    let e' : C(FundamentalGroup.Sector.outside h, Y) := ⟨e.symm, e.symm.continuous⟩
    have he : e' (k x) = x := e.symm_apply_apply x
    obtain ⟨φ, hφ⟩ := FundamentalGroup.Sector.exists_monoidHom (x₀ := k x) hhe hho
      (A := caps P (A ∩ Θ)) (fun h => negAngles_ne_univ P.num_pos
        (univ_subset_iff.1 (h ▸ fun θ hθ => hA.subset hθ.1.1)))
      ((QuotientGroup.mk' (S.circleKernel x L)).comp (FundamentalGroup.mapOfEq e' he))
      fun θ hθ u c l => by
        obtain ⟨i, hi, rfl⟩ := hL θ ⟨hθ.1.1, hθ.2⟩
        rw [MonoidHom.comp_apply, Canon.mapOfEq_conj]
        refine (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, hi,
          e'.comp (FundamentalGroup.Sector.rim hhe hθ), fun v => hj.injective ?_, u, _, l, rfl⟩)
        have := congrArg (fun z : FundamentalGroup.Sector.outside h => ((z : Z) : W))
          (e.apply_symm_apply (FundamentalGroup.Sector.rim hhe hθ v))
        exact this.trans ((hh _).trans (hat_rim E hpos v _))
    intro c hc
    rw [← QuotientGroup.ker_mk' (S.circleKernel x L), MonoidHom.mem_ker]
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    have h := DFunLike.congr_fun hφ
      (FundamentalGroup.fromPath (qmk (p.map k.continuous)))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply] at h
    refine Eq.trans ?_ (h.symm.trans (Eq.trans (congrArg φ (MonoidHom.mem_ker.1 hc)) (map_one φ)))
    exact congrArg (fun q => QuotientGroup.mk' (S.circleKernel x L) (FundamentalGroup.fromPath q))
      (congrArg qmk (Path.ext (funext fun t => (e.symm_apply_apply (p t)).symm)))
  -- taking out the centres
  obtain ⟨h', hh', hhe', hho'⟩ := E.exists_capSectors (C := B ∩ Θ) hU hW hflat
    (inter_subset_left.trans subset_union_right) hX (by
      rintro _ ⟨⟨z, θ⟩, ⟨-, hθ⟩, rfl⟩
      exact hdisc ⟨.inr hθ.1.1, hθ.2⟩ hθ.1.2 z)
  have hcore : ∀ y : X,
      y ∈ FundamentalGroup.Sector.coreless h' ↔ (y : W) ∉ E.centres B := fun y => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp, p.2.2.1.1, p.2.2.2⟩, (hh' p).symm⟩
    · rintro ⟨⟨w, θ⟩, ⟨rfl : w = 0, hθ⟩, e⟩
      exact ⟨⟨(0, θ), mem_closedBall_self zero_le_one, ⟨hθ.1, show E.hat (0, θ) ∈ X from e ▸ y.2⟩,
        hθ.2⟩, rfl, Subtype.ext ((hh' _).trans e)⟩
  have hout' : ∀ y : X,
      y ∈ FundamentalGroup.Sector.outside h' ↔ (y : W) ∈ Z := fun y => by
    refine ⟨fun hy => ⟨y.2, fun ⟨p, hp, e⟩ => hy ?_⟩, fun hy ⟨p, hp, e⟩ => hy.2 ?_⟩
    · exact ⟨⟨p, ball_subset_closedBall hp.1,
        ⟨hp.2.1, hin ⟨.inr hp.2.1, hp.2.2⟩ p.1 (show E.hat (p.1, p.2) ∈ X from e ▸ y.2)⟩, hp.2.2⟩,
        mem_ball_zero_iff.1 hp.1, Subtype.ext ((hh' _).trans e)⟩
    · exact ⟨p, ⟨mem_ball_zero_iff.2 hp, p.2.2.1.1, p.2.2.2⟩,
        (hh' p).symm.trans (congrArg Subtype.val e)⟩
  obtain ⟨r, hr, H, -, hH⟩ := FundamentalGroup.Sector.exists_retraction hhe' hho'
  have hZsub : Z ⊆ X \ E.centres B := fun y hy => ⟨hy.1, by
    rintro ⟨q, ⟨hq, hθ⟩, e⟩
    exact hy.2 ⟨q, ⟨by rw [show q.1 = 0 from hq]; exact mem_ball_self one_pos, hθ⟩, e⟩⟩
  let ι₂ : C(Z, ↥(X \ E.centres B)) :=
    ⟨inclusion hZsub, continuous_inclusion _⟩
  let a : C(↥(X \ E.centres B), FundamentalGroup.Sector.coreless h') :=
    ⟨fun y => ⟨⟨y, y.2.1⟩, (hcore _).2 y.2.2⟩, by fun_prop⟩
  let k₂ : C(↥(X \ E.centres B), Z) :=
    ⟨fun y => ⟨((r (a y)).1 : W), (hout' _).1 (r (a y)).2⟩, by fun_prop⟩
  have hk₂ : ∀ z : Z, k₂ (ι₂ z) = z := fun z => by
    have h := hr ⟨⟨z, z.2.1⟩, (hout' _).2 z.2⟩
    exact Subtype.ext (congrArg (fun q : FundamentalGroup.Sector.outside h' => (q.1 : W)) h :)
  have hbij : Bijective (FundamentalGroup.mapOfEq ι₂ (rfl : ι₂ (ι₁ x) = ι₂ (ι₁ x))) := by
    refine FundamentalGroup.bijective_mapOfEq_of_homotopicRel ι₂ k₂ rfl (hk₂ _) ?_ ?_
    · rw [show k₂.comp ι₂ = ContinuousMap.id Z from ContinuousMap.ext hk₂]
      exact ContinuousMap.HomotopicRel.refl _
    · exact ⟨{
        toFun := fun q => ⟨((H (q.1, a q.2)).1 : W), (H (q.1, a q.2)).1.2,
          (hcore _).1 (H (q.1, a q.2)).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => Subtype.ext (by
          show ((H (0, a y)).1 : W) = _
          rw [H.apply_zero]
          rfl)
        map_one_left := fun y => Subtype.ext (by
          show ((H (1, a y)).1 : W) = _
          rw [H.apply_one]
          rfl)
        prop' := fun t y hy => by
          obtain rfl := hy
          refine Subtype.ext ?_
          show ((H (t, a (ι₂ (ι₁ x)))).1 : W) = _
          rw [hH t _ ((hout' _).2 (ι₁ x).2)]
          exact (congrArg Subtype.val (hk₂ (ι₁ x))).symm }⟩
  have hfι : f = ι₂.comp ι₁ := ContinuousMap.ext fun y => Subtype.ext (hf y)
  subst hfι
  replace hbij : Bijective (FundamentalGroup.map ι₂ (ι₁ x)) := by
    convert hbij using 1
    exact funext fun c => (FundamentalGroup.mapOfEq_rfl_apply ι₂ c).symm
  refine ⟨fun c => ?_, fun c hc => h2 ?_⟩
  · obtain ⟨d, rfl⟩ := hbij.2 c
    obtain ⟨b, rfl⟩ := h1 d
    exact ⟨b, FundamentalGroup.map_comp_apply ι₂ ι₁ x b⟩
  · refine MonoidHom.mem_ker.2 (hbij.1 ?_)
    rw [map_one, ← FundamentalGroup.map_comp_apply ι₂ ι₁ x c]
    exact MonoidHom.mem_ker.1 hc

end Split

end CyclicSurgery

end
