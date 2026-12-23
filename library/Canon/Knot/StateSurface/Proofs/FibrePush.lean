/-
The push-off of a state surface with tree reduced graph is surjective on loops.
-/
import Canon.Knot.StateSurface.Proofs.FibreColour
import Canon.Knot.StateSurface.Proofs.FibreFaces
import Canon.Knot.StateSurface.Proofs.FibreSlotTracks
import Canon.Knot.StateSurface.Proofs.FibreSplit
import Canon.Knot.StateSurface.Proofs.Injective.DiscCircles
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Lemmas.SkeinStructure.StateSurface.ComplementConnected

/-!
# The push-off of a state surface with tree reduced graph

Every slot of the colour of a side of the surface has a track from its disc into that side, in the
region of the slot.  Tracks of slots on one side of a circle are joined below the plane, and tracks
of the two ends of a band through the faces beside it.  So in the split of the sphere by the
projection plane the ends of the tracks carry every loop off the surface.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_surjective_map_top`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval
open Metric (sphere)

namespace SkeinStructure.StateSurface

open Path.Homotopic.Quotient renaming mk → pathClass

section Map

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {F K U : Set M}

/-- An injective map carries tracks to tracks. -/
def Track.map (f : C(M, N)) (hf : Function.Injective f) :
    C(Track F K U, Track (f '' F) (f '' K) (f '' U)) :=
  ⟨fun β => ⟨f.comp β.1,
    ⟨mem_image_of_mem f β.2.1.1, fun ⟨_, hy, e⟩ => β.2.1.2 (hf e ▸ hy)⟩,
    fun t ht ⟨_, hy, e⟩ => β.2.2.1 t ht (hf e ▸ hy),
    β.2.2.2.mono fun _ h => mem_image_of_mem f h⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

end Map

/-- Every slot is the one at an end of a band on a side. -/
theorem exists_pairSlot (s : Fin 4) : ∃ h τ, pairSlot h τ = s := by
  revert s
  decide

section Code

variable {E : Canon.UnorientedDiagram}

/-- The band partner of a slot at an end is the slot at the other end on the same side. -/
theorem arcPartner_true_pairSlot (c : Fin E.numCrossings) (h τ : Bool) :
    E.arcPartner true (c, pairSlot h τ) = (c, pairSlot h (!τ)) := by
  rw [Canon.UnorientedDiagram.arcPartner_true_apply]
  cases h <;> cases τ <;> rfl

/-- The arc partner of a slot at an end is the slot at that end on the other side. -/
theorem arcPartner_false_pairSlot (c : Fin E.numCrossings) (h τ : Bool) :
    E.arcPartner false (c, pairSlot h τ) = (c, pairSlot (!h) τ) := by
  rw [Canon.UnorientedDiagram.arcPartner_false_apply]
  cases h <;> cases τ <;> rfl

/-- The slots at one end are on one circle. -/
theorem circleAt_pairSlot (c : Fin E.numCrossings) (h τ : Bool) :
    E.circleAt (c, pairSlot h τ) = E.circleAt (c, if τ then 1 else 3) := by
  have h01 : E.circleAt (c, 0) = E.circleAt (c, 1) :=
    (E.circleAt_arcPartner (x := (c, 0))).symm
  have h23 : E.circleAt (c, 3) = E.circleAt (c, 2) := E.circleAt_arcPartner (x := (c, 2))
  cases h <;> cases τ <;> simp [pairSlot, h01, h23]

/-- The two slots of an arc have different regions of the all-`A` state on their left. -/
theorem leftFace_empty_arcPartner_ne (hE : E.IsPlanar) (x : Fin E.numCrossings × Fin 4) :
    E.leftFace ∅ (E.arcPartner false x) ≠ E.leftFace ∅ x := by
  suffices h : ∀ x, E.FacesBand x → E.leftFace ∅ (E.arcPartner false x) ≠ E.leftFace ∅ x by
    by_cases hx : E.FacesBand x
    · exact h x hx
    · have := h _ ((Canon.UnorientedDiagram.facesBand_arcPartner x).2 hx)
      rw [E.arcPartner_arcPartner] at this
      exact this.symm
  intro x hx
  obtain ⟨ψ, hψ⟩ := hE.exists_sidePotential (E.side x)
  have hmk : E.leftFace ∅ (E.arcPartner false x) = Quotient.mk _ x := by
    obtain ⟨c, s⟩ := x
    rcases hx with rfl | rfl <;> rw [Canon.UnorientedDiagram.arcPartner_false_apply] <;> rfl
  intro he
  have := hψ x
  rw [← he, hmk, sub_self, if_pos rfl,
    if_neg (Canon.UnorientedDiagram.side_edge_ne x)] at this
  norm_num at this

/-- The two slots of a side of a band have different regions of the all-`A` state on their left. -/
theorem leftFace_empty_pairSlot_ne (hE : E.IsPlanar) (c : Fin E.numCrossings) (h τ : Bool) :
    E.leftFace ∅ (c, pairSlot h τ) ≠ E.leftFace ∅ (c, pairSlot h (!τ)) := by
  have e : E.leftFace ∅ (c, 1) = E.leftFace ∅ (c, 3) :=
    Canon.UnorientedDiagram.leftFace_eq_of_notMem (Finset.notMem_empty c)
  have h32 := leftFace_empty_arcPartner_ne hE (c, 3)
  have h01 := leftFace_empty_arcPartner_ne hE (c, 0)
  rw [Canon.UnorientedDiagram.arcPartner_false_apply] at h32 h01
  cases h <;> cases τ <;> simp only [pairSlot, Bool.not_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false]
  · exact fun he => h01 (e.trans he)
  · exact fun he => h01 (e.trans he.symm)
  · exact fun he => h32 (he.trans e)
  · exact fun he => h32 (he.symm.trans e)

end Code

namespace Drawing

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {V : (P.toLinkDiagram o).Visits L.toPeriodOne}

/-- **The push-off is surjective on loops.** For the two sides of a state surface with tree reduced
graph, the ends of the tracks into either side carry every loop off the surface in the sphere. -/
theorem exists_surjective_map_top (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    (hA : P.IsAAdequate)
    (hT : (StateGraph.circleGraph P fun _ : Fin P.numCrossings => false).IsTree)
    (hF : D.IsAllAStateSurface L F) (d : Drawing L F V)
    {k : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → Bool}
    {U : Bool → Set (EuclideanSpace ℝ (Fin 3))}
    (hk : ∀ x, k ((P.toLinkDiagram o).edge x) = !k x)
    (hb : ∀ x, k ((P.toLinkDiagram o).arcPartner true x) = k x)
    (hs : ∀ x, k ((P.toLinkDiagram o).nextSlot x) = k x)
    (hU : ∀ κ, IsOpen (U κ)) (hUU : Disjoint (U true) (U false))
    (hN : ∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U true ∪ U false)
    (hband : ∀ c, ∀ p ∈ d.bandDomain c, p ∈ d.band c →
      ∀ᶠ q in 𝓝 p, q ∉ F → (q ∈ U (k (c, 1)) ↔ d.bandForm c q < 0))
    (κ : Bool) :
    ∃ z₀ : Track (Knot.stereoInv '' F) L.toSphere.carrier (Knot.stereoInv '' U κ),
      Function.Surjective (FundamentalGroup.map (Track.top _ _ _) z₀) := by
  classical
  let E := (P.toLinkDiagram o).toUnorientedDiagram
  have hC : E.IsConnected := hc.toLinkDiagram o
  have hplanar : E.IsPlanar := P.toLinkDiagram_isPlanar o
  have hD : IsTreeCode E := ⟨hplanar, (P.isAAdequate_toLinkDiagram_iff o).2 hA,
    exists_bandCut_of_isTree o hA hT⟩
  have hUκ : Disjoint (U κ) (U !κ) := by cases κ; exacts [hUU.symm, hUU]
  have hNκ : ∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U κ ∪ U !κ := fun x hx => by
    cases κ
    · simpa [union_comm] using hN x hx
    · exact hN x hx
  -- the side of each band in the colour
  let h : Fin E.numCrossings → Bool := fun c => decide (k (c, 1) = κ)
  have hk0 : ∀ x, k (E.arcPartner false x) = !k x := fun x => by
    rw [← Canon.UnorientedDiagram.nextSlot_edge x, hs, hk]
  have hkpair : ∀ c b τ, k (c, pairSlot b τ) = if b then k (c, 1) else !k (c, 1) := by
    have h1 : ∀ c b, k (c, pairSlot b true) = if b then k (c, 1) else !k (c, 1) := fun c b => by
      cases b
      · rw [← hk0, show E.arcPartner false (c, 1) = (c, pairSlot false true) from
          arcPartner_false_pairSlot (E := E) c true true]
        rfl
      · rfl
    intro c b τ
    cases τ
    · rw [← hb, show E.arcPartner true (c, pairSlot b false) = (c, pairSlot b true) from
        arcPartner_true_pairSlot (E := E) c b false]
      exact h1 c b
    · exact h1 c b
  have hcolour : ∀ c b τ, k (c, pairSlot b τ) = κ ↔ b = h c := fun c b τ => by
    rw [hkpair]
    simp only [h]
    cases b <;> cases k (c, 1) <;> cases κ <;> simp
  have hgerm : ∀ c, ∀ p ∈ d.bandDomain c, p ∈ d.band c → ∀ᶠ q in 𝓝 p, q ∉ F →
      (if h c then 1 else -1) * d.bandForm c q < 0 → q ∈ U κ := fun c p hp hpb => by
    obtain ⟨N, hN', hsub⟩ := hN p ⟨d.surface_eq.symm.subset (.inr (mem_iUnion.2 ⟨c, hpb⟩)),
      d.notMem_carrier_of_mem_bandDomain hp⟩
    filter_upwards [hband c p hp hpb, hN'] with q hq hqN hqF hlt
    by_cases hh : k (c, 1) = κ
    · simp only [h, hh, decide_true, if_true, one_mul] at hlt
      exact hh ▸ (hq hqF).2 hlt
    · simp only [h, hh, decide_false, Bool.false_eq_true, if_false, neg_one_mul, neg_neg_iff_pos]
        at hlt
      have hnot : q ∉ U (k (c, 1)) := fun hm => hlt.not_gt ((hq hqF).1 hm)
      have hqU := hsub ⟨hqN, hqF⟩
      revert hh hnot
      cases k (c, 1) <;> cases κ <;> intro hh hnot <;> simp_all
  -- the tracks
  obtain ⟨e, he⟩ := d.exists_isEndDisc
  choose M T hM hT0 hTz hTu hTcl hTj using fun c => d.exists_crossingTracks hF he (hU κ)
    (hU !κ) hUκ hNκ c (h c) (hgerm c)
  let T' : Fin E.numCrossings × Fin 4 → Track F L.carrier (U κ) := fun x =>
    T x.1 (decide (x.2 = 0 ∨ x.2 = 1))
  have hT' : ∀ c b τ, T' (c, pairSlot b τ) = T c τ := fun c b τ => by
    cases b <;> cases τ <;> rfl
  have hlink : ∀ x y, k x = κ → E.side x = E.side y →
      JoinedIn {b : Track F L.carrier (U κ) | b.1 1 2 < 0} (T' x) (T' y) := by
    intro x y hx hxy
    have hy : k y = κ :=
      (Canon.UnorientedDiagram.apply_eq_of_side_eq hxy fun z _ => hs z).symm.trans hx
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := y
    obtain ⟨b, τ, rfl⟩ := exists_pairSlot s
    obtain ⟨b', τ', rfl⟩ := exists_pairSlot s'
    obtain rfl := (hcolour c b τ).1 hx
    obtain rfl := (hcolour c' b' τ').1 hy
    have hlf := leftFace_empty_eq_of_side_eq hxy
    have hdisc : e c τ = e c' τ' := by
      refine d.endDisc_eq_of_circleAt_eq he ?_
      show E.circleAt (c, if τ then 1 else 3) = E.circleAt (c', if τ' then 1 else 3)
      rw [← circleAt_pairSlot c (h c), ← circleAt_pairSlot c' (h c')]
      exact Canon.UnorientedDiagram.circleAt_eq_of_side_eq hxy
    rw [hT', hT']
    refine d.joinedIn_track_of_disc (hU κ) (hU !κ) hUκ hNκ
      (A := {q | d.IsUnder (c, pairSlot (h c) τ) q})
      (B := {q | d.IsUnder (c, pairSlot (!h c) τ) q}) (fun q hq => ⟨hq.1, fun q' hq' =>
        ⟨connectedComponentIn_subset _ _ hq', connectedComponentIn_eq hq' ▸ hq.2⟩⟩)
      (fun q hq => hq.1.2) (disjoint_left.2 fun q hq hq' => ?_) (T c τ) (T c' τ')
      (hT0 c τ) (hTz c τ) (hdisc ▸ hT0 c' τ') (hTz c' τ') (hTu c τ) (fun t ht => ?_) (hTcl c τ)
    · refine leftFace_empty_arcPartner_ne hplanar (c, pairSlot (h c) τ) ?_
      rw [arcPartner_false_pairSlot (E := E)]
      exact leftFace_empty_eq_of_isUnder hC d hq' hq
    · exact (isUnder_iff_of_leftFace_empty_eq d
        (fun a b hab => whiteFace_eq_of_leftFace_eq hc d hab) hlf _).2 (hTu c' τ' t ht)
  -- into the split of the sphere
  obtain ⟨pt, hpt, hface, hmeet, hregion, hregion', htransfer⟩ := exists_splitCorners hc hn hF d
  rw [Knot.Link.carrier_toSphere]
  let S : C(Track F L.carrier (U κ), Track (Knot.stereoInv '' F) (Knot.stereoInv '' L.carrier)
      (Knot.stereoInv '' U κ)) :=
    Track.map ⟨Knot.stereoInv, Knot.continuous_stereoInv⟩ Knot.stereoInv_injective
  let j := Track.top (Knot.stereoInv '' F) (Knot.stereoInv '' L.carrier) (Knot.stereoInv '' U κ)
  have hj : ∀ b : Track F L.carrier (U κ),
      (j (S b) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (b.1 1) := fun _ => rfl
  have hFc : IsCompact F := d.surface_lowerSystem ▸ d.lowerSystem.isCompact_surface
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥(Knot.stereoInv '' F)ᶜ :=
    (hFc.image Knot.continuous_stereoInv).isClosed.isOpen_compl.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(Knot.stereoInv '' F)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_stereoInv_surface hF)
  let c₀ : Fin E.numCrossings := ⟨0, Nat.pos_of_ne_zero hn⟩
  let x₀ : Fin E.numCrossings × Fin 4 := (c₀, pairSlot (h c₀) true)
  have hx₀ : k x₀ = κ := (hcolour _ _ _).2 rfl
  let rep : E.Side → Fin E.numCrossings × Fin 4 := fun s =>
    if hs' : ∃ x, k x = κ ∧ E.side x = s then hs'.choose else x₀
  have hrep : ∀ x, k x = κ → k (rep (E.side x)) = κ ∧ E.side (rep (E.side x)) = E.side x :=
    fun x hx => by
      have hex : ∃ y, k y = κ ∧ E.side y = E.side x := ⟨x, hx, rfl⟩
      simp only [rep, dif_pos hex]
      exact hex.choose_spec
  have hunderTop : ∀ x, k x = κ → j (S (T' x)) ∈ PlanarSplit.below (hpt x) := by
    rintro ⟨c, s⟩ hx
    obtain ⟨b, τ, rfl⟩ := exists_pairSlot s
    obtain rfl := (hcolour c b τ).1 hx
    rw [hT']
    exact (htransfer _ _ _ (hj _)).2.1 (hTu c τ 1 one_ne_zero)
  have hv : ∀ x, k x = κ → j (S (T' (rep (E.side x)))) ∈ PlanarSplit.below (hpt x) := fun x hx => by
    rw [← hregion' _ _ (leftFace_empty_eq_of_side_eq (hrep x hx).2)]
    exact hunderTop _ (hrep x hx).1
  -- where the ends of the tracks are
  have hplace : ∀ (a a' : Fin E.numCrossings × Fin 4) (b : Track F L.carrier (U κ)),
      (b.1 1 2 = 0 → b.1 1 ∈ d.whiteFace a ∪ d.whiteFace a') →
      j (S b) ∈ (planarSplit hF).upper ∪ (planarSplit hF).lower ∪
        connectedComponentIn (planarSplit hF).white (pt a) ∪
        connectedComponentIn (planarSplit hF).white (pt a') := fun a a' b hb => by
    obtain ⟨hw, -, hup, hlow⟩ := htransfer a _ _ (hj b)
    rcases lt_trichotomy (b.1 1 2) 0 with hz | hz | hz
    · exact .inl (.inl (.inr (hlow hz)))
    · rcases hb hz with hm | hm
      exacts [.inl (.inr (hw hm)), .inr ((htransfer a' _ _ (hj b)).1 hm)]
    · exact .inl (.inl (.inl (hup hz)))
  refine ⟨S (T' (rep (E.side x₀))), PlanarSplit.surjective_map (T := planarSplit hF)
    (u := j (S (M c₀))) hD hC (k := fun x => decide (k x = κ))
    (fun x => ?_) (fun x => ?_) (fun x => ?_) hpt hface hmeet hregion j
    (fun s => S (T' (rep s))) (v := fun s => j (S (T' (rep s)))) (fun s => Path.refl _)
    (fun x hx => hv x (of_decide_eq_true hx)) ((htransfer x₀ _ _ (hj _)).2.2.1 (hM c₀))
    (fun x hx => ?_) (decide_eq_true hx₀)⟩
  · rw [hk]
    cases k x <;> cases κ <;> rfl
  · exact congrArg (fun b => decide (b = κ)) (hb x)
  · exact congrArg (fun b => decide (b = κ)) (hs x)
  -- the two ends of a band
  obtain ⟨c, s⟩ := x
  obtain ⟨b, τ, rfl⟩ := exists_pairSlot s
  have hx' : k (c, pairSlot b τ) = κ := of_decide_eq_true hx
  obtain rfl := (hcolour c b τ).1 hx'
  rw [arcPartner_true_pairSlot (E := E)]
  have hy' : k (c, pairSlot (h c) !τ) = κ := (hcolour _ _ _).2 rfl
  set r := rep (E.side (c, pairSlot (h c) τ))
  set r' := rep (E.side (c, pairSlot (h c) !τ))
  obtain ⟨a₁, ha₁⟩ := hlink r (c, pairSlot (h c) τ) (hrep _ hx').1 (hrep _ hx').2
  obtain ⟨a₃, ha₃⟩ := hlink (c, pairSlot (h c) !τ) r' hy' (hrep _ hy').2.symm
  obtain ⟨b₁, hb₁⟩ := hTj c τ
  obtain ⟨b₃, hb₃⟩ := hTj c !τ
  let p₁ : Path (S (T' r)) (S (T c τ)) :=
    (a₁.map S.continuous).cast rfl (congrArg S (hT' _ _ _).symm)
  let p₃ : Path (S (T c !τ)) (S (T' r')) :=
    (a₃.map S.continuous).cast (congrArg S (hT' _ _ _).symm) rfl
  let q₁ : Path (S (M c)) (S (T c τ)) := b₁.map S.continuous
  let q₃ : Path (S (M c)) (S (T c !τ)) := b₃.map S.continuous
  refine ⟨((p₁.trans q₁.symm).trans q₃).trans p₃, fun w w' hw hw' => ?_⟩
  have hne : ∀ τ', PlanarSplit.below (hpt (c, pairSlot (h c) τ')) ≠
      PlanarSplit.below (hpt (c, pairSlot (h c) !τ')) := fun τ' he' =>
    leftFace_empty_pairSlot_ne hplanar c (h c) τ' (hregion _ _ he')
  have hsub : ∀ τ' : Bool, ∀ {b : Track F L.carrier (U κ)},
      (b.1 1 2 = 0 → b.1 1 ∈ d.whiteFace (c, pairSlot (h c) true) ∪
        d.whiteFace (c, pairSlot (h c) false)) →
      b.1 1 2 = 0 → b.1 1 ∈ d.whiteFace (c, pairSlot (h c) τ') ∪
        d.whiteFace (c, pairSlot (h c) !τ') := fun τ' b hb hz => by
    cases τ'
    exacts [(hb hz).symm, hb hz]
  refine PlanarSplit.trans_eq_of_upper ((htransfer x₀ _ _ (hj _)).2.2.1 (hM c₀))
    (hpt _) (hpt (c, pairSlot (h c) !τ)) (hne τ) (hpt _) (hpt (c, pairSlot (h c) τ))
    (hne τ).symm (m := j (S (M c)))
    ((htransfer x₀ _ _ (hj _)).2.2.1 (hM c))
    ((q₁.trans p₁.symm).map j.continuous) ?_ (hv _ hx')
    ((q₃.trans p₃).map j.continuous) ?_ (hv _ hy') ?_ hw hw'
  · intro t
    rw [Path.map_coe, Function.comp_apply]
    have : range (q₁.trans p₁.symm) ⊆ {z | j z ∈ (planarSplit hF).upper ∪ (planarSplit hF).lower ∪
        connectedComponentIn (planarSplit hF).white (pt (c, pairSlot (h c) τ)) ∪
        connectedComponentIn (planarSplit hF).white (pt (c, pairSlot (h c) !τ))} := by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset (range_subset_iff.2 fun t => hplace _ _ _ (hsub τ (hb₁ t)))
        (range_subset_iff.2 fun t => hplace _ _ _ fun hz => absurd hz (ha₁ t).ne)
    exact this (mem_range_self t)
  · intro t
    rw [Path.map_coe, Function.comp_apply]
    have : range (q₃.trans p₃) ⊆ {z | j z ∈ (planarSplit hF).upper ∪ (planarSplit hF).lower ∪
        connectedComponentIn (planarSplit hF).white (pt (c, pairSlot (h c) !τ)) ∪
        connectedComponentIn (planarSplit hF).white (pt (c, pairSlot (h c) τ))} := by
      rw [Path.trans_range]
      refine union_subset (range_subset_iff.2 fun t => hplace _ _ _ fun hz => ?_)
        (range_subset_iff.2 fun t => hplace _ _ _ fun hz => absurd hz (ha₃ t).ne)
      simpa using hsub (!τ) (hb₃ t) hz
    exact this (mem_range_self t)
  · simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans_trans]
    rw [← Path.Homotopic.Quotient.trans_assoc (pathClass (q₁.map _)) (pathClass (q₁.map _)).symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end Drawing

end SkeinStructure.StateSurface
