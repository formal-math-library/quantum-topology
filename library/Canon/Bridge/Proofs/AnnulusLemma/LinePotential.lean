/-
The potential between two lines on the parts of the boundary.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandPush
import Canon.Bridge.Proofs.AnnulusLemma.LineValue

/-!
# The potential on the parts

Every part of the boundary outside the region and the core has points outside the middle of the
band, and they are free, so the part has one value. This value is invariant under the translation,
separates two parts at finitely many cosets only, is the same on the two sides of every other lift
of the band and round every other lift of the region.

Route: the chain between two lifted lines is the jump of a potential, as in the homology proof of
the torus theorem.

## Main definitions

* `AnnulusLemma.MeetsStrip`: a lifted face that meets the strip.
* `AnnulusLemma.linePotential`: the potential on the parts.

## Main results

* `AnnulusLemma.IsLineJump.linePotential_smul`, `exists_finset_linePotential`: the invariance and
  the finitely many cosets.
* `AnnulusLemma.IsLineJump.linePotential_band`, `linePotential_region`: the other lifts.
-/

open Set Topology Geometry Filter
open Canon (manifoldBoundary Piece)
open scoped Manifold Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsLiftedPiece LiftedCell Incidence carrier cellCofaces cellFace deckLoopEquiv)
open Canon.SphereTheorem (liftedFaces outside)

attribute [local instance] TorusTheorem.pointOrder

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}

/-- A lifted face with a point of the strip in its closed simplex. -/
def MeetsStrip (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (L : C(ℝ × ℝ, T))
    (a : Finset T) : Prop :=
  ∃ x, carrier p K ρ x ⊆ a ∧ x ∈ range L

variable [FiniteDimensional ℝ E] [T2Space M] (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)
  {n : LiftedCell p K ρ 3 → ℚ} {z : hS.system.Orb hS.lineGroup 2 →₀ ℚ}
  {cP cR : hS.system.Orb hS.lineGroup 1 →₀ ℚ}

namespace IsLineSetting

include hS

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The band is open in the region. -/
theorem isOpen_band_region : IsOpen (Subtype.val ⁻¹' range η : Set D) :=
  hS.isOpen_band.preimage (f := fun x : D =>
    (⟨x.1, ((Set.ext_iff.1 hS.eq_diff x.1).1 x.2).1⟩ : manifoldBoundary 3 M)) (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- Every part has a point outside the middle of the band. -/
theorem exists_part_point (w : Piece (p (L 0)) D) :
    ∃ x, p x ∈ D \ middle η ∧ ∃ hx : p x ∈ D, hS.piece.universal.pieceAt (L 0) D x hx = w := by
  obtain ⟨x, hx, rfl⟩ := hS.piece.universal.exists_pieceAt_eq (L 0) w
  obtain ⟨x', hx', hj⟩ := (exists_band_push hS.piece.universal.isCoveringMap hS.isEmbedding
    hS.mem_region_iff hS.isOpen_band_region).1 x hx
  exact ⟨x', hx', hx'.1, ((hS.piece.universal.pieceAt_eq_iff (L 0) hx hx'.1).2 hj).symm⟩

omit [T2Space M] in
/-- Outside the middle of the band the region is free. -/
theorem isLineFree_of_part {x : T} (hx : p x ∈ D \ middle η) :
    IsLineFree p K ρ L δ k γ x := by
  have h := hS.eq_diff ▸ hx.1
  exact hS.isLineFree_of_notMem h.1 hx.2 fun e => h.2 (Or.inl e)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The points of the strip at a height from one half are outside the middle of the band. -/
theorem bandLift_mem_part {c : ℝ × ℝ} (hc : 1 / 2 ≤ |c.2|) : p (L c) ∈ D \ middle η := by
  rw [hS.lift]
  refine ⟨(hS.mem_region_iff _).2 fun e => ?_, ?_⟩
  · rw [show c.2 = 0 from e, abs_zero] at hc
    norm_num at hc
  · rintro ⟨c', hc', e⟩
    obtain rfl := hS.isEmbedding.injective e
    exact absurd hc' (not_lt.2 hc)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The points of the strip on one side are in one part. -/
theorem pieceAt_bandLift {c c' : ℝ × ℝ} (hc : 0 < c.2 * c'.2) (h : p (L c) ∈ D)
    (h' : p (L c') ∈ D) : hS.piece.universal.pieceAt (L 0) D (L c) h =
      hS.piece.universal.pieceAt (L 0) D (L c') h' := by
  refine (hS.piece.universal.pieceAt_eq_iff (L 0) h h').2 ?_
  refine ⟨⟨⟨fun u => L ((1 - (u : ℝ)) • c + (u : ℝ) • c'), by fun_prop⟩, by simp, by simp⟩,
    fun u => ?_⟩
  show p (L _) ∈ D
  rw [hS.lift]
  refine (hS.mem_region_iff _).2 ?_
  show (1 - (u : ℝ)) * c.2 + (u : ℝ) * c'.2 ≠ 0
  rcases mul_pos_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases u.2.1.eq_or_lt with hu | hu
    · simp [← hu, h1.ne']
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [u.2.2]) h1.le) (mul_pos hu h2)).ne'
  · rcases u.2.1.eq_or_lt with hu | hu
    · simp [← hu, h1.ne]
    · exact (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [u.2.2]) h1.le)
        (mul_neg_of_pos_of_neg hu h2)).ne

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The two sides of a lift of the band are joined over it. -/
theorem joinedIn_bandLift (c c' : ℝ × ℝ) : JoinedIn (p ⁻¹' range η) (L c) (L c') :=
  ⟨(PathConnectedSpace.somePath c c').map L.continuous,
    fun _ => show p (L _) ∈ range η from hS.lift _ ▸ mem_range_self _⟩

omit [FiniteDimensional ℝ E] in
/-- A path over the boundary from the strip out of its middle passes the strip at a height from one
half. -/
theorem exists_bandLift_height {A : Set T} (hA : A ⊆ p ⁻¹' manifoldBoundary 3 M) {x y : T}
    (hj : JoinedIn A x y) (hx : x ∈ range L) (hy : y ∉ L '' {c | |c.2| < 1 / 2}) :
    ∃ c : ℝ × ℝ, 1 / 2 ≤ |c.2| ∧ L c ∈ A := by
  obtain ⟨Γ, hΓ⟩ := hj
  by_contra! hnone
  let V : Set unitInterval := {u | Γ u ∈ L '' {c | |c.2| < 1 / 2}}
  have hV : ∀ {u}, Γ u ∈ range L → u ∈ V := fun {u} ⟨c, hc⟩ =>
    ⟨c, lt_of_not_ge fun hge => hnone c hge (hc ▸ hΓ u), hc⟩
  -- near a point over the band the path stays on one lift
  have hnear : ∀ u₀, p (Γ u₀) ∈ range η →
      ∀ᶠ u' in 𝓝 u₀, JoinedIn (p ⁻¹' range η) (Γ u₀) (Γ u') := fun u hu => by
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hS.isOpen_band
    have : LocallyPathConnectedSpace unitInterval :=
      Convex.locallyPathConnectedSpace ℝ (convex_Icc 0 1)
    have hmem : ∀ w, p (Γ w) ∈ U ↔ p (Γ w) ∈ range η := fun w =>
      Set.ext_iff.1 hUeq ⟨p (Γ w), hA (hΓ w)⟩
    have ho : IsOpen (Γ ⁻¹' (p ⁻¹' U)) :=
      (hU.preimage hS.piece.universal.isCoveringMap.continuous).preimage Γ.continuous
    filter_upwards [(ho.pathComponentIn u).mem_nhds
      (mem_pathComponentIn_self ((hmem u).2 hu))] with u' hu'
    exact ⟨hu'.somePath.map Γ.continuous, fun w => (hmem _).1 (hu'.somePath_mem w)⟩
  have hopen : IsOpen V := isOpen_iff_eventually.2 fun u ⟨c, _, hc⟩ => by
    filter_upwards [hnear u (hc ▸ hS.lift c ▸ mem_range_self _)] with u' hu'
    exact hV (mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (hc.symm ▸ hu'))
  have hclosed : IsClosed V := closure_subset_iff_isClosed.1 fun u hu => by
    have hcl : IsClosed (η '' {c | |c.2| ≤ 1 / 2}) := by
      have e : {c : Circle × ℝ | |c.2| ≤ 1 / 2} = univ ×ˢ Icc (-(1 / 2)) (1 / 2) := by
        ext c; simp [abs_le]
      rw [e]
      exact ((isCompact_univ.prod isCompact_Icc).image hS.isEmbedding.continuous).isClosed
    have hband : p (Γ u) ∈ range η := image_subset_range _ _ (closure_minimal
      (fun u' (⟨c, hc, he⟩ : u' ∈ V) => show p (Γ u') ∈ η '' {c | |c.2| ≤ 1 / 2} from
        ⟨bandCover c, show |c.2| ≤ 1 / 2 from le_of_lt hc, by rw [← hS.lift, he]⟩)
      (hcl.preimage (hS.piece.universal.isCoveringMap.continuous.comp Γ.continuous)) hu)
    obtain ⟨u', hu', ⟨c, -, hc⟩⟩ := mem_closure_iff_nhds.1 hu _ (hnear u hband)
    exact hV (mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (hc.symm ▸ hu'.symm))
  have h0 : (0 : unitInterval) ∈ V := hV (Γ.source.symm ▸ hx)
  have h1 : (1 : unitInterval) ∈ V := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).ge trivial
  exact hy (Γ.target ▸ h1)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The middle of the strip lifts the middle of the band. -/
theorem bandLift_mem_middle_iff (c : ℝ × ℝ) : p (L c) ∈ middle η ↔ |c.2| < 1 / 2 := by
  rw [hS.lift]
  exact ⟨fun ⟨c', hc', e⟩ => by rwa [hS.isEmbedding.injective e] at hc', fun h => ⟨_, h, rfl⟩⟩

end IsLineSetting

/-- The potential on the parts: the value at a point outside the middle of the band. -/
def linePotential (n : LiftedCell p K ρ 3 → ℚ) (z : hS.system.Orb hS.lineGroup 2 →₀ ℚ)
    (w : Piece (p (L 0)) D) : ℚ :=
  pointValue hS n z (hS.exists_part_point w).choose

namespace IsLineJump

variable {hS} (hJ : IsLineJump hS n z cP cR)
include hJ

/-- A part has the value of each of its points outside the middle of the band. -/
theorem linePotential_eq {x : T} (hx : p x ∈ D \ middle η) :
    linePotential hS n z (hS.piece.universal.pieceAt (L 0) D x hx.1) = pointValue hS n z x := by
  have hex := hS.exists_part_point (hS.piece.universal.pieceAt (L 0) D x hx.1)
  obtain ⟨h', hD', he⟩ := hex.choose_spec
  refine hJ.pointValue_eq_of_joinedIn (((exists_band_push hS.piece.universal.isCoveringMap
    hS.isEmbedding hS.mem_region_iff hS.isOpen_band_region).2 _ _ h' hx
      ((hS.piece.universal.pieceAt_eq_iff (L 0) hD' hx.1).1 he)).mono fun w hw => ?_)
  exact hS.isLineFree_of_part hw

/-- A boundary triangle with a point of the strip and a point out of its middle has the value of
one of the two sides. -/
theorem exists_side_of_meets {t : LiftedCell p K ρ 2} (ht : hS.system.rim t ≠ 0)
    (hm : MeetsStrip p K ρ L t.1) {y : T} (hyt : carrier p K ρ y ⊆ t.1)
    (hy : y ∉ L '' {c | |c.2| < 1 / 2}) :
    ∃ c : ℝ × ℝ, ∃ hc : 1 / 2 ≤ |c.2|, carrier p K ρ (L c) ⊆ t.1 ∧ triangleValue hS n z t =
      linePotential hS n z
        (hS.piece.universal.pieceAt (L 0) D (L c) (hS.bandLift_mem_part hc).1) := by
  obtain ⟨x, hxt, hx⟩ := hm
  obtain ⟨c, hc, hct⟩ := hS.exists_bandLift_height
    (A := {w | carrier p K ρ w ⊆ t.1})
    (fun w hw => hS.piece.outside_eq ▸ TorusTheorem.mem_outside_of_carrier_subset hS.piece.covered
      hS.piece.image_space ((hS.piece.rim_ne_zero_iff (L 0) t).1 ht) hw)
    ((TorusTheorem.isPathConnected_setOf_carrier_subset hS.piece.covered hS.piece.image_space
      t.2.1).joinedIn x hxt y hyt) hx hy
  refine ⟨c, hc, hct, ?_⟩
  rw [hJ.linePotential_eq (hS.bandLift_mem_part hc),
    hJ.pointValue_eq (hS.isLineFree_of_part (hS.bandLift_mem_part hc)) ht hct]

/-- The values of the boundary triangles are invariant under the translation. -/
theorem triangleValue_smul {t : LiftedCell p K ρ 2} (ht : hS.system.rim t ≠ 0) :
    triangleValue hS n z ((hS.system.action 2).smul (hS.coreElement ^ k) t) =
      triangleValue hS n z t := by
  obtain ⟨χ, -, hχ⟩ := hJ.exists_shift
  suffices h0 : χ = 0 by rw [hχ t ht, h0, add_zero]
  -- a part at the side of the strip is fixed
  have h1 : (1 : ℝ) / 2 ≤ |((0 : ℝ), (1 : ℝ)).2| := by norm_num
  have hx := hS.bandLift_mem_part h1
  have hx' : p ((δ ^ k) • L (0, 1)) ∈ D \ middle η := by
    rw [show p ((δ ^ k) • L (0, 1)) = p (L (0, 1)) from (δ ^ k).2 _]; exact hx
  obtain ⟨s, hs, hxs⟩ := hS.exists_rim_superset (hS.isLineFree_of_part hx).1
  have e := hJ.pointValue_eq (hS.isLineFree_of_part hx')
    (t := (hS.system.action 2).smul (hS.coreElement ^ k) s)
    ((Incidence.rim_smul (C := hS.system) (hS.coreElement ^ k) s).trans_ne hs) (by
      rw [hS.zpow_smul_val k s, TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
      exact Finset.image_subset_image hxs)
  rw [hχ s hs, ← hJ.linePotential_eq hx', ← hJ.pointValue_eq (hS.isLineFree_of_part hx) hs hxs,
    ← hJ.linePotential_eq hx] at e
  have hp : hS.piece.universal.pieceAt (L 0) D ((δ ^ k) • L (0, 1)) hx'.1 =
      hS.piece.universal.pieceAt (L 0) D (L (0, 1)) hx.1 := by
    simp only [hS.zpow_deck]
    exact hS.pieceAt_bandLift (by norm_num) _ _
  rw [hp, left_eq_add] at e
  exact e

/-- The potential is invariant under the translation. -/
theorem linePotential_smul (w : Piece (p (L 0)) D) :
    linePotential hS n z (hS.coreElement ^ k • w) = linePotential hS n z w := by
  obtain ⟨x, hx, _, rfl⟩ := hS.exists_part_point w
  have hx' : p ((δ ^ k) • x) ∈ D \ middle η := by
    rw [show p ((δ ^ k) • x) = p x from (δ ^ k).2 x]; exact hx
  rw [← hS.deckLoop_zpow, ← TorusTheorem.pieceAt_smul hS.piece.universal (L 0) (δ ^ k) hx.1,
    hJ.linePotential_eq hx, hJ.linePotential_eq hx']
  obtain ⟨t, ht, hxt⟩ := hS.exists_rim_superset (hS.isLineFree_of_part hx).1
  rw [hJ.pointValue_eq (hS.isLineFree_of_part hx) ht hxt, ← hJ.triangleValue_smul ht]
  refine hJ.pointValue_eq (hS.isLineFree_of_part hx')
    ((Incidence.rim_smul (C := hS.system) (hS.coreElement ^ k) t).trans_ne ht) ?_
  rw [hS.zpow_smul_val k t, TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
  exact Finset.image_subset_image hxt

/-- The potential separates two parts at finitely many cosets only. -/
theorem exists_finset_linePotential (w w' : Piece (p (L 0)) D) :
    ∃ F : Finset (FundamentalGroup M (p (L 0))), ∀ g,
      linePotential hS n z (g • w) ≠ linePotential hS n z (g • w') →
        ∃ f ∈ F, g * f⁻¹ ∈ hS.lineGroup := by
  classical
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  -- near a part the potential is that of a tetrahedron
  have hcell : ∀ w : Piece (p (L 0)) D, ∃ (q : LiftedCell p K ρ 3)
      (F : Finset (FundamentalGroup M (p (L 0)))), ∀ g,
        linePotential hS n z (g • w) = n ((hS.system.action 3).smul g q) ∨
          ∃ f ∈ F, g * f⁻¹ ∈ hS.lineGroup := fun w => by
    obtain ⟨x, hx, _, rfl⟩ := hS.exists_part_point w
    obtain ⟨t, ht, hxt⟩ := hS.exists_rim_superset (hS.isLineFree_of_part hx).1
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((hS.piece.rim_ne_zero_iff (L 0) t).1 ht)
    obtain ⟨F, hF⟩ := Incidence.exists_finset_of_lift_ne z (t : hS.system.Cell 2)
    refine ⟨q, F, fun g => ?_⟩
    by_cases h0 : hS.system.lift hS.lineGroup z ((hS.system.action 2).smul g t) = 0
    swap
    · exact Or.inr (hF g h0)
    refine Or.inl ?_
    let ε := (deckLoopEquiv hS.piece.universal (L 0)).symm g
    have hg : hS.piece.universal.deckLoop (L 0) ε = g :=
      (deckLoopEquiv hS.piece.universal (L 0)).apply_symm_apply g
    have hx' : p (ε • x) ∈ D \ middle η := by
      rw [show p (ε • x) = p x from ε.2 x]; exact hx
    rw [← hg, ← TorusTheorem.pieceAt_smul hS.piece.universal (L 0) ε hx.1,
      hJ.linePotential_eq hx', hg]
    set t' : LiftedCell p K ρ 2 := (hS.system.action 2).smul g t with ht'
    set q' : LiftedCell p K ρ 3 := (hS.system.action 3).smul g q with hq'
    have htr : hS.system.rim t' ≠ 0 := (Incidence.rim_smul (C := hS.system) g t).trans_ne ht
    have hxt' : carrier p K ρ (ε • x) ⊆ t'.1 := by
      rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
      exact Finset.image_subset_image hxt
    rw [hJ.pointValue_eq (hS.isLineFree_of_part hx') htr hxt']
    show (hS.system.dhat 2 (fun q => hS.system.weight q * n q) t' -
      hS.system.lift hS.lineGroup z t') / hS.system.rim t' = n q'
    rw [show hS.system.lift hS.lineGroup z t' = 0 from h0, sub_zero]
    have hset : cellCofaces hS.piece.covered 2 t' = {q'} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hS.piece.rim_ne_zero_iff (L 0) t').1 htr)
      have hq0 : q' ∈ cellCofaces hS.piece.covered 2 t' :=
        (TorusTheorem.mem_cellCofaces hS.piece.covered).2 (Finset.image_subset_image
          ((TorusTheorem.mem_cellCofaces hS.piece.covered).1 (hq ▸ Finset.mem_singleton_self q)))
      rw [ha, Finset.mem_singleton] at hq0
      rw [ha, hq0]
    have hr : hS.system.rim t' = TorusTheorem.cellWeight hS.piece.orientation coord q' *
        cellFace p K ρ coord 2 q' t' := by
      show ∑ y ∈ cellCofaces hS.piece.covered 2 t', _ = _
      rw [hset, Finset.sum_singleton]
      rfl
    rw [hS.piece.dhat_two_apply (L 0), hset, Finset.sum_singleton, div_eq_iff htr, hr]
    ring
  obtain ⟨q, F, hF⟩ := hcell w
  obtain ⟨q', F', hF'⟩ := hcell w'
  obtain ⟨F'', hF''⟩ := hJ.exists_finset_of_ne q q'
  refine ⟨F ∪ F' ∪ F'', fun g hg => ?_⟩
  rcases hF g with e | ⟨f, hf, hgf⟩
  swap; · exact ⟨f, by simp [hf], hgf⟩
  rcases hF' g with e' | ⟨f, hf, hgf⟩
  swap; · exact ⟨f, by simp [hf], hgf⟩
  obtain ⟨f, hf, hgf⟩ := hF'' g (e ▸ e' ▸ hg)
  exact ⟨f, by simp [hf], hgf⟩

/-- The potential is the same on the two sides of every other lift of the band. -/
theorem linePotential_band {x x' : T} (hx : p x ∈ D \ middle η) (hx' : p x' ∈ D \ middle η)
    (hj : JoinedIn (p ⁻¹' range η) x x') (hL : x ∉ range L) :
    linePotential hS n z (hS.piece.universal.pieceAt (L 0) D x hx.1) =
      linePotential hS n z (hS.piece.universal.pieceAt (L 0) D x' hx'.1) := by
  rw [hJ.linePotential_eq hx, hJ.linePotential_eq hx']
  obtain ⟨Γ, hΓ⟩ := hj
  refine hJ.pointValue_eq_of_joinedIn ⟨Γ, fun u => hS.isLineFree_of_band (hΓ u) fun ⟨c, hc⟩ => hL ?_⟩
  exact mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (z := c) (hc.symm ▸
    (JoinedIn.symm ⟨(Γ.subpath 0 u).cast Γ.source.symm rfl, fun w => hΓ _⟩))

/-- The potential is the same round every other lift of the neighbourhood of the region. -/
theorem linePotential_region {x x' : T} (hx : p x ∈ D \ middle η) (hx' : p x' ∈ D \ middle η)
    (hj : JoinedIn (p ⁻¹' Rp) x x') (hy : ¬ JoinedIn (p ⁻¹' Rp) y₀ x) :
    linePotential hS n z (hS.piece.universal.pieceAt (L 0) D x hx.1) =
      linePotential hS n z (hS.piece.universal.pieceAt (L 0) D x' hx'.1) := by
  rw [hJ.linePotential_eq hx, hJ.linePotential_eq hx']
  obtain ⟨Γ, hΓ⟩ := hj
  exact hJ.pointValue_eq_of_joinedIn ⟨Γ, fun u => hS.isLineFree_of_region (hΓ u) fun h =>
    hy (h.trans (JoinedIn.symm ⟨(Γ.subpath 0 u).cast Γ.source.symm rfl, fun w => hΓ _⟩))⟩

end IsLineJump

end AnnulusLemma
