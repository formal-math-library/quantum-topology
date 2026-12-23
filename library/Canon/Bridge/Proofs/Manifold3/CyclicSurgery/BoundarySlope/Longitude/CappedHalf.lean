/-
A half of the surface with its circle capped.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.SurfaceCharts
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CappedGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CirclePiece
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandArcs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandFrame
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CircleHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Step
import Canon.Lemmas.GroupTheory.TreeAction.SurfaceIndecomposable
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted

/-!
# A half of the surface, capped

With the sector of the first piece filled, each half of a surface of two halves is capped by a
meridian disc and is a part of the surface of the stage, closed, open and path connected.  The
capped half takes the group of the half onto its own, the half is indecomposable with
respect to its circle, and only the disc caps to a surface with cyclic group.

## Main definitions

* `CyclicSurgery.Split.CircleHalves.capped`: the capped half.

## Main results

* `CyclicSurgery.Split.CircleHalves.capped_union`, `disjoint_capped`
* `CyclicSurgery.Split.CircleHalves.surjective_map_capped`
* `CyclicSurgery.Split.CircleHalves.exists_forall_smul_eq`
* `CyclicSurgery.Split.CircleHalves.subsingleton_of_isCyclic`
-/

open Set Function Metric Topology Real MulAction FundamentalGroup
open scoped NNReal unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split.CircleHalves

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
  {S : Split M} {Fa Fb : Set M} {a b : ℕ} (h : S.CircleHalves Fa Fb a b)
  {P : TubedPosition W} (E : P.SolidParam) (hnum : P.num = S.num) {j : M → W} (hj : IsEmbedding j)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
  (hsurf : P.surface = j '' S.surface)

/-- The angle of the disc of the first half. -/
def angle : Circle := Circle.exp (π * a / P.num)

/-- The first half with its meridian disc. -/
def capped : Set W := j '' Fa ∪ E.hat '' (closedBall 0 1 ×ˢ {angle (a := a) (P := P)})

include h hnum in
theorem angle_mem_caps : angle (a := a) (P := P) ∈ caps P (negAngles P.num) := by
  rw [← strandArcs_range P.num_pos]
  refine mem_caps_strandArcs.2 ⟨a, ⟨0, ?_, ?_⟩, rfl⟩
  · rw [Finset.mem_range, hnum, h.num_eq]
    exact one_pos
  · rcases h.ends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

include h hnum in
theorem caps_negAngles :
    caps P (negAngles P.num) = {angle (a := a) (P := P), angle (a := b) (P := P)} := by
  refine Subset.antisymm ?_ (insert_subset (h.angle_mem_caps hnum)
    (singleton_subset_iff.2 (h.symm.angle_mem_caps hnum)))
  intro θ hθ
  rw [← strandArcs_range P.num_pos] at hθ
  obtain ⟨k, ⟨i, hi, hk⟩, rfl⟩ := mem_caps_strandArcs.1 hθ
  rw [Finset.mem_range, hnum, h.num_eq] at hi
  obtain rfl : i = 0 := by omega
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk with rfl | rfl
  exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]

include h hnum in
theorem angle_ne : angle (a := a) (P := P) ≠ angle (a := b) (P := P) := fun e => by
  rw [angle, angle, hnum, h.num_eq, Nat.cast_one, div_one, div_one] at e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
  have hm' : (a : ℝ) = b + 2 * m := mul_left_cancel₀ pi_pos.ne' (by linarith)
  have hm'' : (a : ℤ) = b + 2 * m := by exact_mod_cast hm'
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

include hnum hpos in
/-- The rim of the disc is the circle. -/
theorem hat_angle (u : Circle) :
    E.hat ((u : ℂ), angle (a := a) (P := P)) = j (S.circle a u) := by
  rw [Split.hat_rim E hpos]
  rw [angle, hnum]
  rfl

include h hnum hsurf in
/-- The surface of the stage is made of the two capped halves. -/
theorem capped_union :
    capped (Fa := Fa) (a := a) E (j := j) ∪ capped (Fa := Fb) (a := b) E (j := j) =
      E.stageSurface (negAngles P.num) := by
  have hs : E.stageSurface (negAngles P.num) = P.surface ∪
      E.hat '' (closedBall 0 1 ×ˢ caps P (negAngles P.num)) := by
    rw [stageSurface, Set.sdiff_self, prod_empty, empty_union]
    rfl
  rw [hs, hsurf, ← h.union_eq, h.caps_negAngles hnum, capped, capped, image_union,
    union_union_union_comm, ← image_union (f := E.hat), ← prod_union, singleton_union]

include h hnum hj hpos hsurf in
/-- The two capped halves are apart. -/
theorem disjoint_capped :
    Disjoint (capped (Fa := Fa) (a := a) E (j := j)) (capped (Fa := Fb) (a := b) E (j := j)) := by
  have key : ∀ {Fa Fb : Set M} {a b : ℕ} (h : S.CircleHalves Fa Fb a b) (y : M) (_ : y ∈ Fb)
      (z : ℂ) (_ : ‖z‖ ≤ 1), E.hat (z, angle (a := a) (P := P)) ≠ j y := by
    intro Fa Fb a b h y hy z hz e
    have h1 : E.hat (z, angle (a := a) (P := P)) ∈ P.surface := by
      rw [e, hsurf]
      exact mem_image_of_mem j (h.symm.subset_left hy)
    have hu : ‖z‖ = 1 := le_antisymm hz ((E.hat_mem_surface _).1 h1).1
    have he := e.symm.trans (hat_angle (a := a) E hnum hpos ⟨z, mem_sphere_zero_iff_norm.2 hu⟩)
    exact disjoint_left.1 h.disjoint (h.circle_left _) (hj.injective he ▸ hy)
  refine disjoint_left.2 ?_
  rintro _ (⟨y, hy, rfl⟩ | ⟨⟨z, θ⟩, ⟨hz, rfl : θ = _⟩, rfl⟩)
    (⟨y', hy', e⟩ | ⟨⟨z', θ'⟩, ⟨hz', rfl : θ' = _⟩, e⟩)
  · exact disjoint_left.1 h.disjoint hy (hj.injective e ▸ hy')
  · exact key h.symm y hy z' (mem_closedBall_zero_iff.1 hz') e
  · exact key h y' hy' z (mem_closedBall_zero_iff.1 hz) e.symm
  · exact h.angle_ne hnum (congrArg Prod.snd (E.isOpenEmbedding_hat.injective e)).symm

include h hnum hpos in
theorem isPathConnected_capped (hjc : Continuous j) :
    IsPathConnected (capped (Fa := Fa) (a := a) E (j := j)) := by
  refine (h.isPathConnected_left.image hjc).union ((((convex_closedBall (0 : ℂ) 1).isPathConnected
    ⟨0, mem_closedBall_self zero_le_one⟩).prod (isPathConnected_singleton _)).image
      E.isOpenEmbedding_hat.continuous) ⟨j (S.circle a 1), mem_image_of_mem j (h.circle_left 1),
    (((1 : Circle) : ℂ), _), ⟨mem_closedBall_zero_iff.2 (by simp), rfl⟩, hat_angle E hnum hpos 1⟩

include h in
theorem isClosed_capped [CompactSpace M] [T2Space W] (hjc : Continuous j) :
    IsClosed (capped (Fa := Fa) (a := a) E (j := j)) :=
  (h.isClosed_left.isCompact.image hjc).isClosed.union
    (((isCompact_closedBall 0 1).prod isCompact_singleton).image
      E.isOpenEmbedding_hat.continuous).isClosed

include h hnum hj hpos hsurf in
/-- A capped half is open in the surface of the stage. -/
theorem isOpenEmbedding_capped [CompactSpace M] [T2Space W]
    (hsub : capped (Fa := Fa) (a := a) E (j := j) ⊆ E.stageSurface (negAngles P.num)) :
    IsOpenEmbedding (inclusion hsub) := by
  refine ⟨IsEmbedding.inclusion hsub, ?_⟩
  rw [show range (inclusion hsub) =
    Subtype.val ⁻¹' (capped (Fa := Fb) (a := b) E (j := j))ᶜ from ?_]
  · exact (h.symm.isClosed_capped E hj.continuous).isOpen_compl.preimage continuous_subtype_val
  ext y
  rw [Set.range_inclusion, mem_ofPred_eq, mem_preimage, mem_compl_iff]
  exact ⟨fun hy => disjoint_left.1 (h.disjoint_capped E hnum hj hpos hsurf) hy,
    ((h.capped_union E hnum hsurf).ge y.2).resolve_right⟩

variable [CompactSpace M] [T2Space W] [SecondCountableTopology W]
  (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))

/-- The first half in its capped one. -/
def toCapped : C(Fa, capped (Fa := Fa) (a := a) E (j := j)) :=
  ⟨fun y => ⟨j y, .inl (mem_image_of_mem j y.2)⟩,
    (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩

include E h hnum hj hpos hsurf hW hflat

omit [SecondCountableTopology W] hW hflat in
/-- The whole plane of the disc of a half is in the capped half. -/
theorem hat_mem_capped (w : ℂ) :
    E.hat (w, angle (a := a) (P := P)) ∈ capped (Fa := Fa) (a := a) E (j := j) := by
  by_contra hw
  have hA := h.isClosed_capped E hj.continuous (W := W)
  have hB := h.symm.isClosed_capped E hj.continuous (W := W)
  obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ.image _
      (E.isOpenEmbedding_hat.continuous.comp (by fun_prop :
        Continuous fun v : ℂ => (v, angle (a := a) (P := P)))).continuousOn) _ _ hA hB
    (by
      rintro _ ⟨v, -, rfl⟩
      rw [h.capped_union E hnum hsurf]
      exact E.hat_cap_mem_stageSurface (h.angle_mem_caps hnum) v)
    ⟨_, mem_image_of_mem _ (mem_univ (0 : ℂ)),
      .inr (mem_image_of_mem E.hat (x := ((0 : ℂ), _)) ⟨mem_closedBall_self zero_le_one, rfl⟩)⟩
    ⟨_, mem_image_of_mem _ (mem_univ w), by
      have := (h.capped_union E hnum hsurf).ge
        (E.hat_cap_mem_stageSurface (h.angle_mem_caps hnum) w)
      exact this.resolve_left hw⟩
  exact disjoint_left.1 (h.disjoint_capped E hnum hj hpos hsurf) hv hv'

/-- **The capped half and the sector of its disc.** The disc is a sector with open interior, and
what is outside it is the half. -/
theorem exists_capSector :
    ∃ d : ↥(closedBall (0 : ℂ) 1 ×ˢ caps P {angle (a := a) (P := P)}) →
        capped (Fa := Fa) (a := a) E (j := j),
      IsClosedEmbedding d ∧ IsOpen (d '' {p | ‖p.1.1‖ < 1}) ∧ (∀ p, (d p : W) = E.hat p) ∧
      caps P {angle (a := a) (P := P)} ≠ univ ∧
      ∃ k : Fa ≃ₜ FundamentalGroup.Sector.outside d,
        ∀ y, ((k y : capped (Fa := Fa) (a := a) E (j := j)) : W) = j y := by
  have hθ := h.angle_mem_caps hnum
  have hA : IsArcs P.num (negAngles P.num) :=
    strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _
  have hsub : capped (Fa := Fa) (a := a) E (j := j) ⊆ E.stageSurface (negAngles P.num) :=
    h.capped_union E hnum hsurf ▸ subset_union_left
  obtain ⟨d, hd, hde, hdo⟩ := E.exists_capSectors hA hW hflat
    (singleton_subset_iff.2 hθ.1) hsub (by
      rintro _ ⟨⟨z, θ⟩, ⟨-, hθ' : θ ∈ _, -⟩, rfl⟩
      rw [mem_singleton_iff.1 hθ']
      exact h.hat_mem_capped E hnum hj hpos hsurf z)
  refine ⟨d, hde, hdo, hd, fun e => negAngles_ne_univ P.num_pos
    (univ_subset_iff.1 fun θ _ => ?_), ?_⟩
  · have hm : θ ∈ caps P {angle (a := a) (P := P)} := e ▸ mem_univ θ
    rw [mem_singleton_iff.1 hm.1]
    exact hθ.1
  have hout : ∀ y : capped (Fa := Fa) (a := a) E (j := j),
      y ∈ FundamentalGroup.Sector.outside d ↔ (y : W) ∈ j '' Fa := fun y => by
    constructor
    · intro hy
      rcases y.2 with hy' | ⟨⟨z, θ⟩, ⟨hz, rfl : θ = _⟩, e⟩
      · exact hy'
      · have hp : (z, angle (a := a) (P := P)) ∈
            closedBall (0 : ℂ) 1 ×ˢ caps P {angle (a := a) (P := P)} := ⟨hz, rfl, hθ.2⟩
        have hdy : d ⟨_, hp⟩ = y := Subtype.ext ((hd _).trans e)
        have hz1 : ‖z‖ = 1 :=
          (FundamentalGroup.Sector.apply_mem_outside_iff hde ⟨_, hp⟩).1 (hdy.symm ▸ hy)
        exact ⟨_, h.circle_left ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩,
          (hat_angle E hnum hpos ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩).symm.trans e⟩
    · rintro ⟨m, hm, e⟩ ⟨⟨⟨z, θ⟩, hz, hθ'⟩, hp, hdy⟩
      have h1 : E.hat (z, θ) ∈ P.surface := by
        rw [show E.hat (z, θ) = j m from ((hd _).symm.trans (congrArg Subtype.val hdy)).trans e.symm,
          hsurf]
        exact mem_image_of_mem j (h.subset_left hm)
      exact absurd ((E.hat_mem_surface _).1 h1).1 (not_le.2 hp)
  let k : C(Fa, FundamentalGroup.Sector.outside d) :=
    ⟨fun y => ⟨⟨j y, .inl (mem_image_of_mem j y.2)⟩, (hout _).2 (mem_image_of_mem j y.2)⟩,
      ((hj.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hk : IsHomeomorph k := by
    refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨.of_comp k.continuous
      (continuous_subtype_val.comp continuous_subtype_val) (hj.comp .subtypeVal), fun z => ?_⟩
    obtain ⟨y, hy, e⟩ := (hout z.1).1 z.2
    exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext e)⟩
  exact ⟨hk.homeomorph, fun y => rfl⟩

/-- The half gives all of the group of the capped half. -/
theorem surjective_map_capped :
    Surjective (FundamentalGroup.map (toCapped (a := a) E hj (Fa := Fa)) h.base) := by
  obtain ⟨d, hde, hdo, -, -, k, hk⟩ := h.exists_capSector E hnum hj hpos hsurf hW hflat
  have : PathConnectedSpace Fa := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_left
  have : PathConnectedSpace (FundamentalGroup.Sector.outside d) :=
    k.surjective.pathConnectedSpace k.continuous
  have hfac : toCapped (a := a) E hj (Fa := Fa) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(FundamentalGroup.Sector.outside d, _)).comp
        ⟨k, k.continuous⟩ :=
    ContinuousMap.ext fun y => Subtype.ext (hk y).symm
  rw [hfac]
  intro c
  obtain ⟨c', rfl⟩ := FundamentalGroup.Sector.surjective_map hde hdo (k h.base) c
  obtain ⟨c'', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective k h.base).2 c'
  exact ⟨c'', FundamentalGroup.map_comp_apply _ _ _ _⟩

/-- The plane of the disc in the capped half. -/
theorem exists_capPlane :
    ∃ d : ℂ → capped (Fa := Fa) (a := a) E (j := j), IsOpenEmbedding d ∧
      (∀ z, (d z : W) = E.hat (z, angle (a := a) (P := P))) ∧
      ∃ k : C(Fa, ({d 0}ᶜ : Set (capped (Fa := Fa) (a := a) E (j := j)))),
        (∀ y, ((k y).1 : W) = j y) ∧ Bijective (FundamentalGroup.map k h.base) := by
  have hθ := h.angle_mem_caps hnum
  have hA : IsArcs P.num (negAngles P.num) :=
    strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _
  have hsub : capped (Fa := Fa) (a := a) E (j := j) ⊆ E.stageSurface (negAngles P.num) :=
    h.capped_union E hnum hsurf ▸ subset_union_left
  have hopen := h.isOpenEmbedding_capped E hnum hj hpos hsurf hsub
  let d : ℂ → capped (Fa := Fa) (a := a) E (j := j) := fun z =>
    ⟨_, h.hat_mem_capped E hnum hj hpos hsurf z⟩
  have hdo : IsOpenEmbedding d :=
    IsOpenEmbedding.of_comp d hopen (E.isOpenEmbedding_capDisc hA hW hflat hθ)
  obtain ⟨s, hse, hso, hs, -, k, hk⟩ := h.exists_capSector E hnum hj hpos hsurf hW hflat
  obtain ⟨r, hr, H, -, hH⟩ := FundamentalGroup.Sector.exists_retraction hse hso
  have hcore : FundamentalGroup.Sector.coreless s = {d 0}ᶜ := by
    ext y
    refine not_congr ⟨?_, fun hy => ⟨⟨(0, _), mem_closedBall_self zero_le_one, rfl, hθ.2⟩, rfl,
      Subtype.ext ((hs _).trans (congrArg Subtype.val (mem_singleton_iff.1 hy)).symm)⟩⟩
    rintro ⟨⟨⟨z, θ⟩, hz, hθ'⟩, rfl : z = 0, rfl⟩
    obtain rfl : θ = angle (a := a) (P := P) := hθ'.1
    exact Subtype.ext (hs _)
  let ι : C(FundamentalGroup.Sector.outside s, FundamentalGroup.Sector.coreless s) :=
    ⟨Set.inclusion FundamentalGroup.Sector.outside_subset_coreless, continuous_inclusion _⟩
  have hι : Bijective (FundamentalGroup.mapOfEq ι (rfl : ι (k h.base) = ι (k h.base))) := by
    refine FundamentalGroup.bijective_mapOfEq_of_homotopicRel ι r rfl (hr _) ?_ ⟨{
      toHomotopy := H
      prop' := fun t y hy => ?_ }⟩
    · rw [show r.comp ι = ContinuousMap.id _ from ContinuousMap.ext hr]
      exact ContinuousMap.HomotopicRel.refl _
    · obtain rfl := mem_singleton_iff.1 hy
      exact Subtype.ext ((hH t _ (k h.base).2).trans (congrArg Subtype.val (congrArg ι (hr _))).symm)
  let c₁ : C(FundamentalGroup.Sector.coreless s,
      ({d 0}ᶜ : Set (capped (Fa := Fa) (a := a) E (j := j)))) :=
    ⟨Homeomorph.setCongr hcore, (Homeomorph.setCongr hcore).continuous⟩
  let k₁ : C(Fa, FundamentalGroup.Sector.outside s) := ⟨k, k.continuous⟩
  refine ⟨d, hdo, fun z => rfl, c₁.comp (ι.comp k₁), fun y => hk y, ?_⟩
  have e1 := FundamentalGroup.map_homeomorph_bijective (Homeomorph.setCongr hcore) (ι (k h.base))
  have e2 := FundamentalGroup.map_homeomorph_bijective k h.base
  have hι' : Bijective (FundamentalGroup.map ι (k h.base)) := by
    convert hι using 1
    exact funext fun c => (FundamentalGroup.mapOfEq_rfl_apply ι c).symm
  have heq : ∀ c, FundamentalGroup.map (c₁.comp (ι.comp k₁)) h.base c =
      FundamentalGroup.map c₁ (ι (k₁ h.base)) (FundamentalGroup.map ι (k₁ h.base)
        (FundamentalGroup.map k₁ h.base c)) := fun c => by
    rw [← FundamentalGroup.map_comp_apply ι k₁]
    exact FundamentalGroup.map_comp_apply c₁ (ι.comp k₁) _ c
  exact ⟨fun c c' hc => e2.1 (hι'.1 (e1.1 ((heq c).symm.trans (hc.trans (heq c'))))), fun z => by
    obtain ⟨y, rfl⟩ := e1.2 z
    obtain ⟨y, rfl⟩ := hι'.2 y
    obtain ⟨y, rfl⟩ := e2.2 y
    exact ⟨y, heq y⟩⟩

/-- **A half is indecomposable with respect to its circle.** -/
theorem exists_forall_smul_eq {Y : Type} [MulAction (FundamentalGroup Fa h.base) Y]
    {T : SimpleGraph Y} (hT : TreeAction.IsFreeOnEdges (FundamentalGroup Fa h.base) T)
    (hell : ∃ y : Y, h.boundary • y = y) :
    ∃ y : Y, ∀ g : FundamentalGroup Fa h.base, g • y = y := by
  set X := capped (Fa := Fa) (a := a) E (j := j)
  obtain ⟨d, hd, hdv, k, hk, hkb⟩ : ∃ d : ℂ → X, IsOpenEmbedding d ∧
      (∀ z, (d z : W) = E.hat (z, angle (a := a) (P := P))) ∧
      ∃ k : C(Fa, ({d 0}ᶜ : Set X)), (∀ y, ((k y).1 : W) = j y) ∧
        Bijective (FundamentalGroup.map k h.base) :=
    h.exists_capPlane E hnum hj hpos hsurf hW hflat
  set e := MulEquiv.ofBijective _ hkb
  let act : MulAction (FundamentalGroup ({d 0}ᶜ : Set X) (k h.base)) Y :=
    MulAction.compHom Y e.symm.toMonoidHom
  have hT' : TreeAction.IsFreeOnEdges (FundamentalGroup ({d 0}ᶜ : Set X) (k h.base)) T :=
    ⟨hT.isTree, fun g x y hxy => hT.adj (e.symm g) hxy,
      fun g x y hxy hg => (map_eq_one_iff _ e.symm.injective).1 (hT.eq_one hxy hg)⟩
  have hA : IsArcs P.num (negAngles P.num) :=
    strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _
  have hsub : X ⊆ E.stageSurface (negAngles P.num) :=
    h.capped_union E hnum hsurf ▸ subset_union_left
  have : CompactSpace X := isCompact_iff_compactSpace.1
    ((h.isClosed_left.isCompact.image hj.continuous).union
      (((isCompact_closedBall 0 1).prod isCompact_singleton).image
        E.isOpenEmbedding_hat.continuous))
  have hplane : Canon.HasPlaneCharts X :=
    (E.hasPlaneCharts_stageSurface hA hW hflat).of_isOpenEmbedding
      (h.isOpenEmbedding_capped E hnum hj hpos hsurf hsub)
  have hP : ({d 0} : Set X).Finite := finite_singleton _
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1
    (h.isPathConnected_capped E hnum hpos hj.continuous)
  have hint := Export.manifoldInterior_eq_univ_of_hasPlaneCharts hplane
  have : PathConnectedSpace ({d 0}ᶜ : Set X) := isPathConnected_iff_pathConnectedSpace.1
    (Canon.isPathConnected_compl_finite_and_surjective
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint) hP
      (hint.symm ▸ subset_univ _)).1
  have hd0 : d 0 ∈ ({d 0} : Set X) := rfl
  have hdP : range d ∩ {d 0} ⊆ ({d 0} : Set X) := fun _ hy => hy.2
  let f : C(Circle, ({d 0}ᶜ : Set X)) := k.comp h.leftCircle
  obtain ⟨v₀, hv₀, hgen⟩ := exists_piece_of_representsLoop hd hd0 hdP (f := f)
    (g := FundamentalGroup.map k h.base h.boundary) (x₀ := k h.base)
    (fun u => Subtype.ext ((hk _).trans ((hat_angle E hnum hpos u).symm.trans (hdv _).symm)))
    ((representsLoop_circleClass h.leftCircle).map k)
  obtain ⟨y₀, hy₀⟩ := hell
  have hconn : IsPathConnected (Subtype.val ⁻¹' range d : Set ({d 0}ᶜ : Set X)) := by
    have h0 := isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (0 : ℂ)
    have : PathConnectedSpace {z : ℂ // z ≠ 0} := isPathConnected_iff_pathConnectedSpace.1 h0
    convert isPathConnected_range (planeMap hd hdP).continuous
    refine Subset.antisymm (fun y ⟨z, hz⟩ => ?_) ?_
    · exact ⟨⟨z, fun e => y.2 (by rw [← hz, e]; rfl)⟩, Subtype.ext hz⟩
    · rintro _ ⟨z, rfl⟩
      exact mem_range_self _
  obtain ⟨y, hy⟩ := exists_forall_smul_eq_of_punctures hplane hP ⟨_, hd0⟩ (fun _ => d)
    (fun _ _ => hd) (fun p hp => (mem_singleton_iff.1 hp).symm)
    (fun p hp => (mem_singleton_iff.1 hp).symm ▸ hdP)
    (fun p hp p' hp' hne =>
      absurd ((mem_singleton_iff.1 hp).trans (mem_singleton_iff.1 hp').symm) hne)
    (k h.base) hT' fun p _ v => by
      obtain ⟨g₀, rfl⟩ := exists_smul_piece_eq hconn v₀ v
      refine ⟨g₀ • y₀, fun g hg => ?_⟩
      obtain ⟨n, hn⟩ := hgen (g₀⁻¹ * g * g₀) (by
        rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hg, inv_smul_smul])
      have hy1 : (FundamentalGroup.map k h.base h.boundary) • y₀ = y₀ := by
        show e.symm (e h.boundary) • y₀ = y₀
        rw [e.symm_apply_apply]
        exact hy₀
      rw [show g = g₀ * (FundamentalGroup.map k h.base h.boundary) ^ n * g₀⁻¹ by
        rw [show _ ^ n = g₀⁻¹ * g * g₀ from hn]; group, mul_smul, mul_smul, inv_smul_smul]
      exact congrArg (g₀ • ·) (mem_stabilizer_iff.1 (Subgroup.zpow_mem _
        (mem_stabilizer_iff.2 hy1) n))
  refine ⟨y, fun g => ?_⟩
  have := hy (e g)
  rwa [show e g • y = e.symm (e g) • y from rfl, e.symm_apply_apply] at this

/-- **Only the disc caps to a surface with cyclic group.** -/
theorem subsingleton_of_isCyclic [CompactSpace W] (hor : Canon.IsOrientableManifold 3 W)
    (hcyc : IsCyclic (FundamentalGroup (capped (Fa := Fa) (a := a) E (j := j))
      ⟨j h.base, .inl (mem_image_of_mem j h.base.2)⟩)) :
    Subsingleton (FundamentalGroup Fa h.base) := by
  set X := capped (Fa := Fa) (a := a) E (j := j)
  obtain ⟨d, hd, -, k, hk, hkb⟩ : ∃ d : ℂ → X, IsOpenEmbedding d ∧
      (∀ z, (d z : W) = E.hat (z, angle (a := a) (P := P))) ∧
      ∃ k : C(Fa, ({d 0}ᶜ : Set X)), (∀ y, ((k y).1 : W) = j y) ∧
        Bijective (FundamentalGroup.map k h.base) :=
    h.exists_capPlane E hnum hj hpos hsurf hW hflat
  have hA : IsArcs P.num (negAngles P.num) :=
    strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _
  have hsub : X ⊆ E.stageSurface (negAngles P.num) :=
    h.capped_union E hnum hsurf ▸ subset_union_left
  have hopen := h.isOpenEmbedding_capped E hnum hj hpos hsurf hsub
  have : Nonempty X := ⟨⟨j h.base, .inl (mem_image_of_mem j h.base.2)⟩⟩
  have hXor : Canon.IsOrientableManifold 2 X :=
    (E.isOrientableManifold_stageSurface hA hW hflat hor).of_isOpenEmbedding hopen
  have hint := Export.manifoldInterior_eq_univ_of_hasPlaneCharts
    ((E.hasPlaneCharts_stageSurface hA hW hflat).of_isOpenEmbedding hopen)
  have : CompactSpace X := isCompact_iff_compactSpace.1
    ((h.isClosed_left.isCompact.image hj.continuous).union
      (((isCompact_closedBall 0 1).prod isCompact_singleton).image
        E.isOpenEmbedding_hat.continuous))
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1
    (h.isPathConnected_capped E hnum hpos hj.continuous)
  obtain ⟨g, -, hg⟩ := hXor.exists_surfaceGroup hint
  obtain ⟨e⟩ := hg ⟨j h.base, .inl (mem_image_of_mem j h.base.2)⟩
  rcases g with _ | g
  · obtain ⟨es⟩ := Canon.nonempty_homeomorph_sphere_of_homTwoCard_eq_one hXor.1
      (Canon.manifoldBoundary_eq_empty_iff.2 hint) (by
        rw [Canon.homTwoCard_eq (⟨j h.base, .inl (mem_image_of_mem j h.base.2)⟩ : X),
          Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
          Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun φ ψ => PresentedGroup.ext fun i => i.1.elim0⟩, inferInstance⟩)
    have := Metric.contractibleSpace_sphere_compl_singleton (es (d 0))
    have : ContractibleSpace ({d 0}ᶜ : Set X) := (es.subtype (p := fun y => y ∈ ({d 0}ᶜ : Set X))
      (q := fun y => y ∈ ({es (d 0)}ᶜ : Set _)) fun y => by simp).contractibleSpace
    have : Subsingleton (FundamentalGroup ({d 0}ᶜ : Set X) (k h.base)) :=
      ⟨fun x y => Subsingleton.elim (α := Path.Homotopic.Quotient _ _) x y⟩
    exact hkb.1.subsingleton
  · refine absurd ?_ (SurfaceDegree.not_isCyclic (g := g + 1) (C := PresentedGroup
      {Canon.SurfaceWord.orientableWord (g + 1)}) (PresentedGroup.mk _) g.succ_ne_zero
      (PresentedGroup.mk_surjective _) (QuotientGroup.ker_mk' _))
    exact isCyclic_of_surjective e e.surjective

end CyclicSurgery.Split.CircleHalves

end
