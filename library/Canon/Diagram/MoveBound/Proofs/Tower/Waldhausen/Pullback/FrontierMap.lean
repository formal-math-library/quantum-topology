/-
The map of the frontier of a pulled piece after one cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutTargetEdge
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.RimFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TwinSigns
import Canon.Lemmas.Jordan.Arc

/-!
# The lift of the straightened map

The frontier of the cut of a piece lies over the old frontier and the preimage of the surface of
the target.  There the straightened map followed by the map back lifts to the list of the cut of
the target: on the old frontier on the side of the labels of the vertices, on a band end on the
side of its sign.  The lift is continuous and one to one onto the boundary of the list.

## Main definitions

* `LowDimensionalTopology.Tower.IsFrontierLift`: a lift of the straightened image of a frontier point.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_frontierMap`: **the lifted map.**
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A map from a compact set into a compact set with closed graph is continuous. -/
theorem continuousOn_of_isClosed_graph {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] {S : Set α} {K : Set β} {φ : α → β} (hS : IsCompact S) (hK : IsCompact K)
    (hmaps : MapsTo φ S K) (hgraph : IsClosed {p : α × β | p.1 ∈ S ∧ p.2 = φ p.1}) :
    ContinuousOn φ S := by
  rw [continuousOn_iff_isClosed]
  intro A hA
  refine ⟨Prod.fst '' ({p | p.1 ∈ S ∧ p.2 = φ p.1} ∩ Prod.snd ⁻¹' A), ?_, ?_⟩
  · refine (((hS.prod hK).of_isClosed_subset (hgraph.inter (hA.preimage continuous_snd)) ?_).image
      continuous_fst).isClosed
    rintro ⟨u, v⟩ ⟨⟨hu, hv : v = φ u⟩, -⟩
    exact ⟨hu, hv ▸ hmaps hu⟩
  · ext u
    constructor
    · exact fun ⟨hA', hu⟩ => ⟨⟨(u, φ u), ⟨⟨hu, rfl⟩, hA'⟩, rfl⟩, hu⟩
    · rintro ⟨⟨⟨u', v⟩, ⟨⟨-, hv : v = φ u'⟩, hA'⟩, rfl⟩, hu⟩
      exact ⟨show φ u' ∈ A from hv ▸ hA', hu⟩

variable {s j w : ℕ} {dY d d₁ dZ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {LZ Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}
  {G : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ} {wG : ℕ}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
  (hp : IsMatchedPiece s dY X g d P f π)
  (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
  (hG : IsStraightenedCut wG dY V y X g d P (placedBand Vd x {0}) d₁ q f₁ π₁ G)
  (hc : IsBandCollapse dY V y dZ LZ Q)
  (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
  (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
  {u : Fin (d₁.1 + 1) → ℝ}

variable (X P V y Vd x q f₁ LZ Q G pos) in
/-- `v` lifts the straightened image of a point `u` of the frontier of the cut piece: on the old
frontier on the side of the labels of `u`, on a band end on the side of its sign. -/
def IsFrontierLift (u : Fin (d₁.1 + 1) → ℝ) (v : Fin (dZ.1 + 1) → ℝ) : Prop :=
  v ∈ tetrahedraSpace dZ ∧ Q v = G (P (q u)) ∧
    (P (q u) ∈ frontier X →
      ∀ b, u b = 0 ∨ LZ v (f₁ b) = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) (f₁ b)) ∧
    (u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos → ∀ i i', IsCrossed V y i i' → pos i i' →
      G (P (q u)) i' = 0 ∨ LZ v i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) i) ∧
    (u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) → ∀ i i', IsCrossed V y i i' →
      pos i' i → G (P (q u)) i' = 0 ∨ LZ v i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) i)

include hY hy hp hU hG

omit hy in
/-- The straightened map of a point of the frontier or the surface is in the target. -/
theorem IsPulledCut.straightened_mem (hy : IsTargetCut s j dY V y)
    (hu : u ∈ tetrahedraSpace d₁)
    (hfr : q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X) :
    P (q u) ∈ frontier X ∪ P '' placedBand Vd x {0} ∧ G (P (q u)) ∈ tetrahedraSpace dY ∧
      (q u ∈ placedBand Vd x {0} ↔ G (P (q u)) ∈ placedBand V y {0}) ∧
      (P (q u) ∈ frontier X → G (P (q u)) = g (P (q u))) := by
  have hband : placedBand V y {0} ⊆ tetrahedraSpace dY := fun z hz => by
    obtain ⟨t, v, -, rfl⟩ := mem_iUnion.1 hz
    exact iUnion_placeMap_eq_space hY hy.label ▸ mem_iUnion.2 ⟨t, _, v.2, rfl⟩
  have hmem : P (q u) ∈ frontier X ∪ P '' placedBand Vd x {0} :=
    hfr.symm.imp_right fun h => mem_image_of_mem P h
  refine ⟨hmem, union_subset (edgeSet_subset _) hband (hG.bijOn.mapsTo hmem), ?_,
    fun h => hG.eqOn h⟩
  by_cases h : P (q u) ∈ frontier X
  · rw [hG.eqOn h]
    exact hU.frontier_band_iff hY hy hp (hU.mapsTo_collapse hu) h
  · exact iff_of_true (hfr.resolve_right h)
      ((hG.bijOn.mapsTo hmem).resolve_left fun he => h ((hG.mem_edgeSet_iff _ hmem).1 he))

include hc

omit hy hp hU hG in
/-- The lifts that have one of the labels on their side, at the points where others are present,
form a closed set. -/
theorem IsBandCollapse.isClosed_forall_sideLabel (hy : IsTargetCut s j dY V y) {α ι : Type*}
    [TopologicalSpace α] {R : Set (α × (Fin (dZ.1 + 1) → ℝ))} (hR : IsClosed R)
    (hRZ : ∀ a ∈ R, a.2 ∈ tetrahedraSpace dZ) {z : ι → α → ℝ}
    (hz : ∀ k, IsClosed {a | a ∈ R ∧ z k a.1 = 0}) (lab : ι → Fin (dY.1 + 1)) :
    IsClosed (R ∩ {a | ∀ k, z k a.1 = 0 ∨ LZ a.2 (lab k) = 0 ∨
      IsSideLabel (placedBand V y {0}) (LZ a.2) (lab k)}) := by
  have he : R ∩ {a | ∀ k, z k a.1 = 0 ∨ LZ a.2 (lab k) = 0 ∨
      IsSideLabel (placedBand V y {0}) (LZ a.2) (lab k)} =
      R ∩ ⋂ k, ({a | a ∈ R ∧ z k a.1 = 0} ∪ Prod.snd ⁻¹' {v | v ∈ tetrahedraSpace dZ ∧
        (LZ v (lab k) = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) (lab k))}) := by
    ext a
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨ha, h⟩ => ⟨ha, fun k => (h k).imp (fun h0 => ⟨ha, h0⟩) fun h => ⟨hRZ a ha, h⟩⟩,
      fun ⟨ha, h⟩ => ⟨ha, fun k => (h k).imp And.right And.right⟩⟩
  rw [he]
  exact hR.inter (isClosed_iInter fun k =>
    (hz k).union ((hc.isClosed_sideLabel hY hy (lab k)).preimage continuous_snd))

/-- A band end has a label of its sign, and two such labels have the same lift. -/
theorem IsPulledCut.exists_endLift
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    (hu : u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos) :
    ∃! v, v ∈ tetrahedraSpace dZ ∧ Q v = G (P (q u)) ∧
      ∀ i i', IsCrossed V y i i' → pos i i' → G (P (q u)) i' = 0 ∨
        LZ v i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) i := by
  obtain ⟨-, hzS, hzB, -⟩ := hU.straightened_mem hY hp hG hy hu.1 (Or.inl hu.2.1)
  set z := G (P (q u))
  have hB := hzB.1 hu.2.1
  obtain ⟨-, -, h1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hzS
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.2.trans_ne one_ne_zero)
  obtain ⟨b, hab, hb⟩ := hy.exists_crossed hY hzS hB ha
  obtain ⟨i, i', hi, hi', hii, hpos⟩ : ∃ i i', z i ≠ 0 ∧ z i' ≠ 0 ∧ IsCrossed V y i i' ∧
      pos i i' := by
    by_cases h : pos a b
    · exact ⟨a, b, ha, hb, hab, h⟩
    · exact ⟨b, a, hb, ha, (hy.isMarking hY).symm hab, (hswap a b hab).2 h⟩
  obtain ⟨v, ⟨hv, hvz, hvi⟩, huniq⟩ :=
    hc.existsUnique_lift hY hy hzS (hy.isSideLabel_of_mem_surface hY hzS hB hi)
  refine ⟨v, ⟨hv, hvz, fun k k' hkk hk => ?_⟩, fun v' ⟨hv', hv'z, hv'i⟩ => huniq v' ⟨hv', hv'z,
    ((hv'i i i' hii hpos).resolve_left hi').resolve_left fun h =>
      hi (hv'z ▸ (hc.supp v' hv' i).2 h)⟩⟩
  by_cases hk0 : z k' = 0
  · exact Or.inl hk0
  by_cases hk1 : LZ v k = 0
  · exact Or.inr (Or.inl hk1)
  refine Or.inr (Or.inr (hc.isSideLabel_of_not_crossed hY hy hv hvi
    (fun h => hk1 ((hc.supp v hv k).1 h)) fun hik => ?_))
  have hk : z k ≠ 0 := fun h => hk1 ((hc.supp v hv k).1 (hvz ▸ h))
  exact (hy.isPositiveLabel_crossed hY hzS hside hswap hi hk hik).1 ⟨k', hkk, hk0, ‹pos k k'›⟩
    ⟨i', hii, hi', hpos⟩

omit hp hU hG in
/-- A lift on the first side has only labels of the first side on its side. -/
theorem IsBandCollapse.pos_of_sideLabel
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    {v : Fin (dZ.1 + 1) → ℝ} {z : Fin (dY.1 + 1) → ℝ}
    (hv : v ∈ tetrahedraSpace dZ) (hvz : Q v = z)
    (hvi : ∀ i i', IsCrossed V y i i' → pos i i' → z i' = 0 ∨
      LZ v i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) i)
    {i i' : Fin (dY.1 + 1)} (hi : IsSideLabel (placedBand V y {0}) (LZ v) i)
    (hii : IsCrossed V y i i') (hi' : z i' ≠ 0) : pos i i' := by
  by_contra h
  have hzi : z i ≠ 0 := fun h0 => hi.1 ((hc.supp v hv i).1 (hvz ▸ h0))
  exact hc.not_crossed_of_isSideLabel hY hy hv hi
    (((hvi i' i ((hy.isMarking hY).symm hii) ((hswap i i' hii).2 h)).resolve_left hzi).resolve_left
      fun h0 => hi' (hvz ▸ (hc.supp v hv i').2 h0)) hii

include hswap hside

omit hswap hside in
/-- On the old frontier the labels of the vertices give the lift, also at the rim. -/
theorem IsPulledCut.exists_oldLift (hu : u ∈ tetrahedraSpace d₁)
    (hfr : P (q u) ∈ frontier X) :
    ∃! v, v ∈ tetrahedraSpace dZ ∧ Q v = G (P (q u)) ∧
      ∀ b, u b = 0 ∨ LZ v (f₁ b) = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) (f₁ b) := by
  obtain ⟨-, hzS, -, hGg⟩ := hU.straightened_mem hY hp hG hy hu (Or.inr hfr)
  have hlab : ∀ b, u b ≠ 0 → IsSideLabel (placedBand V y {0}) (G (P (q u))) (f₁ b) :=
    fun b hb => hGg hfr ▸ hU.frontier_sideLabel hY hy hp hu hfr hb
  obtain ⟨m, hm, hu1, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.2.trans_ne one_ne_zero)
  obtain ⟨v, ⟨hv, hvz, hvi⟩, huniq⟩ := hc.existsUnique_lift hY hy hzS (hlab b₀ hb₀)
  refine ⟨v, ⟨hv, hvz, fun b => ?_⟩, fun v' ⟨hv', hv'z, hv'i⟩ => huniq v' ⟨hv', hv'z,
    ((hv'i b₀).resolve_left hb₀).resolve_left fun h =>
      (hlab b₀ hb₀).1 (hv'z ▸ (hc.supp v' hv' _).2 h)⟩⟩
  by_cases hb : u b = 0
  · exact Or.inl hb
  refine Or.inr (Or.inr (hc.isSideLabel_of_not_crossed hY hy hv hvi
    (hvz.symm ▸ (hlab b hb).1) fun hcross => ?_))
  rcases eq_or_ne b₀ b with rfl | hne
  · exact (hy.isMarking hY).irrefl _ hcross
  have hwalk := hU.isWalkMap.walk b₀ b
    ⟨m, hm, not_not.1 fun h => hb₀ (hum _ h), not_not.1 fun h => hb₀ (hum _ h),
      not_not.1 fun h => hb (hum _ h)⟩
  have hLfr : P (L u) ∈ frontier X := by
    refine hp.frontier_faces _ (hU.mapsTo_collapse hu) _ ?_
      (fun i hi => (hU.supp_collapse u hu i).1 hi) hfr
    exact cutComplement_subset_space hp.isList hU.label x (hU.image_place ▸ mem_image_of_mem L hu)
  rw [hU.walk_frontier u hu hLfr b₀ b hb₀ hb hne] at hwalk
  exact (List.isChain_cons_cons.1 hwalk.1).1.2.2 hcross

omit hc hswap hside in
/-- At the rim the sign of a band end and the labels of its vertices give one lift. -/
theorem IsPulledCut.oldLift_eq_endLift (hu : u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos)
    (hfr : P (q u) ∈ frontier X) {v : Fin (dZ.1 + 1) → ℝ}
    (hvi : ∀ i i', IsCrossed V y i i' → pos i i' → G (P (q u)) i' = 0 ∨
      LZ v i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) i) (b : Fin (d₁.1 + 1)) :
    u b = 0 ∨ LZ v (f₁ b) = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) (f₁ b) := by
  by_cases hb : u b = 0
  · exact Or.inl hb
  obtain ⟨u', hu', hq', htwin⟩ := hU.exists_twinPoint hu
  obtain ⟨m, hm, -, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu.1
  obtain ⟨m', hm', hface⟩ := hU.twin_face m hm
  obtain ⟨b', hb', hne, htw⟩ :=
    hface b (not_not.1 fun h => hb (hum b h)) (hU.band_vertex hu.1 hu.2.1 hb)
  have hflat : (b' : ℕ) ∈ d₁.2.flatten := List.mem_flatten.2 ⟨m', hm', hb'⟩
  have hz' : G (P (q u)) (f₁ b') ≠ 0 := by
    have h := hU.frontier_sideLabel hY hy hp hu'.1 (hq'.symm ▸ hfr)
      (htwin b b' hb hne.symm hflat htw)
    rw [← hG.eqOn (hq'.symm ▸ hfr : P (q u') ∈ frontier X), hq'] at h
    exact h.1
  exact Or.inr ((hvi _ _
    (hU.twin b b' (List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => hb (hum b h)⟩) hflat hne.symm
      htw).1 (hu.2.2 b b' hb hne.symm hflat htw)).resolve_left hz')

/-- Every point of the frontier has a lift. -/
theorem IsPulledCut.exists_lift (hu : u ∈ tetrahedraSpace d₁)
    (hfr : q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X) :
    ∃ v, IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u v := by
  obtain ⟨hswap', hside'⟩ := swap_sides hswap hside
  by_cases hband : q u ∈ placedBand Vd x {0}
  · rcases hU.mem_endSheet_or hside hswap hu hband with h | h
    · obtain ⟨v, ⟨hv, hvz, hvi⟩, -⟩ := hU.exists_endLift hY hy hp hG hc hswap hside h
      exact ⟨v, hv, hvz, fun hold =>
        hU.oldLift_eq_endLift hY hy hp hG h hold hvi,
        fun _ => hvi, fun h' => absurd h' (hU.notMem_endSheet_swap hswap h)⟩
    · obtain ⟨v, ⟨hv, hvz, hvi⟩, -⟩ := hU.exists_endLift hY hy hp hG hc hswap' hside' h
      exact ⟨v, hv, hvz, fun hold =>
        hU.oldLift_eq_endLift hY hy hp hG h hold hvi,
        fun h' => absurd h (hU.notMem_endSheet_swap hswap h'), fun _ => hvi⟩
  · obtain ⟨v, ⟨hv, hvz, hvi⟩, -⟩ :=
      hU.exists_oldLift hY hy hp hG hc hu (hfr.resolve_left hband)
    exact ⟨v, hv, hvz, fun _ => hvi, fun h => absurd h.2.1 hband, fun h => absurd h.2.1 hband⟩

/-- The lifts form a continuous map of the frontier, which is compact. -/
theorem IsPulledCut.continuousOn_lift {φ : (Fin (d₁.1 + 1) → ℝ) → Fin (dZ.1 + 1) → ℝ}
    (hφ : ∀ u ∈ {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)},
      IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u (φ u)) :
    IsCompact {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)} ∧
      ContinuousOn φ
        {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)} := by
  obtain ⟨hswap', hside'⟩ := swap_sides hswap hside
  set Fr := {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)}
  set C : (Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop) → (Fin (d₁.1 + 1) → ℝ) →
      (Fin (dZ.1 + 1) → ℝ) → Prop := fun p u v =>
    ∀ i i', IsCrossed V y i i' → p i i' → G (P (q u)) i' = 0 ∨
      LZ v i = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) i
  set O : (Fin (d₁.1 + 1) → ℝ) → (Fin (dZ.1 + 1) → ℝ) → Prop := fun u v =>
    ∀ b, u b = 0 ∨ LZ v (f₁ b) = 0 ∨ IsSideLabel (placedBand V y {0}) (LZ v) (f₁ b)
  set old := tetrahedraSpace d₁ ∩ (P ∘ q) ⁻¹' frontier X
  have hold : IsClosed old :=
    (isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace).isClosed.inter
      (isClosed_frontier.preimage (P.comp q).continuous_of_finiteDimensional)
  have hFr : Fr = old ∪ (endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∪
      endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos)) := by
    ext u
    constructor
    · rintro ⟨hu, h | h⟩
      · exact Or.inr (hU.mem_endSheet_or hside hswap hu h)
      · exact Or.inl ⟨hu, h⟩
    · rintro (h | h | h)
      exacts [⟨h.1, Or.inr h.2⟩, ⟨h.1, Or.inl h.2.1⟩, ⟨h.1, Or.inl h.2.1⟩]
  have hFrc : IsCompact Fr :=
    (isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace).of_isClosed_subset
    (hFr ▸ hold.union (hU.isClosed_endSheet.union hU.isClosed_endSheet)) fun _ h => h.1
  have hzc : ContinuousOn (fun u => G (P (q u))) Fr :=
    hG.continuousOn.comp (P.comp q).continuous_of_finiteDimensional.continuousOn fun u hu =>
      (hU.straightened_mem hY hp hG hy hu.1 hu.2).1
  refine ⟨hFrc, ?_⟩
  have hgraph : IsClosed {p : (Fin (d₁.1 + 1) → ℝ) × (Fin (dZ.1 + 1) → ℝ) |
      p.1 ∈ Fr ∧ p.2 = φ p.1} := by
    set R := {p : (Fin (d₁.1 + 1) → ℝ) × (Fin (dZ.1 + 1) → ℝ) |
      p.1 ∈ Fr ∧ p.2 ∈ tetrahedraSpace dZ ∧ Q p.2 = G (P (q p.1))}
    have hR : IsClosed R := by
      have hdom : IsClosed (Fr ×ˢ tetrahedraSpace dZ) :=
        hFrc.isClosed.prod (isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace).isClosed
      have := (((Q.continuous_of_finiteDimensional.comp continuous_snd).continuousOn.prodMk
        (hzc.comp continuous_fst.continuousOn fun p hp => hp.1)).preimage_isClosed_of_isClosed
          hdom isClosed_diagonal)
      convert this using 1
      ext p
      exact and_assoc.symm
    have hz : ∀ i', IsClosed {a | a ∈ R ∧ G (P (q a.1)) i' = 0} := fun i' =>
      ((continuous_apply i').comp_continuousOn (hzc.comp continuous_fst.continuousOn
        fun a (ha : a ∈ R) => ha.1)).preimage_isClosed_of_isClosed hR isClosed_singleton
    have hside_closed : ∀ p : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop,
        IsClosed (R ∩ {a | a.1 ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ p ∧ C p a.1 a.2}) := by
      intro p
      convert hc.isClosed_forall_sideLabel hY hy
        (hR.inter (hU.isClosed_endSheet.preimage continuous_fst)) (fun a ha => ha.1.2.1)
        (z := fun k : {k : Fin (dY.1 + 1) × Fin (dY.1 + 1) // IsCrossed V y k.1 k.2 ∧ p k.1 k.2} =>
          fun u => G (P (q u)) k.1.2)
        (fun k => ?_) fun k => k.1.1 using 1
      · ext a
        exact ⟨fun ⟨ha, he, h⟩ => ⟨⟨ha, he⟩, fun k => h _ _ k.2.1 k.2.2⟩,
          fun ⟨⟨ha, he⟩, h⟩ => ⟨ha, he, fun i i' h₁ h₂ => h ⟨(i, i'), h₁, h₂⟩⟩⟩
      · convert (hz k.1.2).inter (hU.isClosed_endSheet.preimage continuous_fst) using 1
        ext a
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁.1, h₂⟩, h₁.2⟩, fun ⟨h₁, h₂⟩ => ⟨⟨h₁.1, h₂⟩, h₁.2⟩⟩
    have hold_closed : IsClosed (R ∩ {a | a.1 ∈ old ∧ O a.1 a.2}) := by
      convert hc.isClosed_forall_sideLabel hY hy (hR.inter (hold.preimage continuous_fst))
        (fun a ha => ha.1.2.1) (z := fun b u => u b)
        (fun b => (hR.inter (hold.preimage continuous_fst)).inter
          (isClosed_eq ((continuous_apply b).comp continuous_fst) continuous_const)) f₁ using 1
      ext a
      exact ⟨fun ⟨ha, he, h⟩ => ⟨⟨ha, he⟩, h⟩, fun ⟨⟨ha, he⟩, h⟩ => ⟨ha, he, h⟩⟩
    convert hold_closed.union ((hside_closed pos).union (hside_closed (swap pos))) using 1
    ext ⟨u, v⟩
    simp only [R, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv0⟩
      obtain rfl : v = φ u := hv0
      obtain ⟨hv, hvz, h₁, h₂, h₃⟩ := hφ u hu
      rcases hFr ▸ hu with h | h | h
      · exact Or.inl ⟨⟨hu, hv, hvz⟩, h, h₁ h.2⟩
      · exact Or.inr (Or.inl ⟨⟨hu, hv, hvz⟩, h, h₂ h⟩)
      · exact Or.inr (Or.inr ⟨⟨hu, hv, hvz⟩, h, h₃ h⟩)
    · rintro (⟨⟨hu, hv, hvz⟩, h, hO⟩ | ⟨⟨hu, hv, hvz⟩, h, hC⟩ | ⟨⟨hu, hv, hvz⟩, h, hC⟩) <;>
        refine ⟨hu, ?_⟩ <;> obtain ⟨hw, hwz, h₁, h₂, h₃⟩ := hφ u hu
      · exact (hU.exists_oldLift hY hy hp hG hc h.1 h.2).unique ⟨hv, hvz, hO⟩
          ⟨hw, hwz, h₁ h.2⟩
      · exact (hU.exists_endLift hY hy hp hG hc hswap hside h).unique ⟨hv, hvz, hC⟩
          ⟨hw, hwz, h₂ h⟩
      · exact (hU.exists_endLift hY hy hp hG hc hswap' hside' h).unique ⟨hv, hvz, hC⟩
          ⟨hw, hwz, h₃ h⟩
  exact continuousOn_of_isClosed_graph hFrc
    (isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace) (fun u hu => (hφ u hu).1) hgraph

/-- Points with one lift are equal. -/
theorem IsPulledCut.eq_of_lift {u' : Fin (d₁.1 + 1) → ℝ} {v : Fin (dZ.1 + 1) → ℝ}
    (hu : u ∈ {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)})
    (hu' : u' ∈ {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)})
    (hl : IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u v)
    (hl' : IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u' v) :
    u = u' := by
  obtain ⟨hswap', hside'⟩ := swap_sides hswap hside
  obtain ⟨hv, hvz, -⟩ := id hl
  obtain ⟨hm, hzS, hzB, -⟩ := hU.straightened_mem hY hp hG hy hu.1 hu.2
  obtain ⟨hm', -, -, -⟩ := hU.straightened_mem hY hp hG hy hu'.1 hu'.2
  have hq : q u = q u' := hp.injOn (hU.mapsTo_collapse hu.1) (hU.mapsTo_collapse hu'.1)
    (hG.bijOn.injOn hm hm' (hvz.symm.trans hl'.2.1))
  by_cases hband : q u ∈ placedBand Vd x {0}
  · have hband' : q u' ∈ placedBand Vd x {0} := hq ▸ hband
    have hB := hzB.1 hband
    obtain ⟨i, hi⟩ := hc.exists_isSideLabel hY hy hv
    have hzi : G (P (q u)) i ≠ 0 := fun h0 => hi.1 ((hc.supp _ hv i).1 (hvz ▸ h0))
    obtain ⟨i', hii, hi'⟩ := hy.exists_crossed hY hzS hB hzi
    have key : ∀ {u u'}, q u = q u' → IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u v →
        IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u' v → G (P (q u)) i' ≠ 0 →
        u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos →
        u' ∉ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) := by
      intro u u' hq hl hl' hi' h h'
      exact (hswap i i' hii).1 (hc.pos_of_sideLabel hY hy hswap' hl'.1 hl'.2.1 (hl'.2.2.2.2 h')
        hi hii (hq ▸ hi')) (hc.pos_of_sideLabel hY hy hswap hv hl.2.1 (hl.2.2.2.1 h) hi hii hi')
    rcases hU.mem_endSheet_or hside hswap hu.1 hband with h | h <;>
      rcases hU.mem_endSheet_or hside hswap hu'.1 hband' with h' | h'
    · exact (hU.existsUnique_endSheet hside hswap hband).unique ⟨h, rfl⟩ ⟨h', hq.symm⟩
    · exact absurd h' (key hq hl hl' hi' h)
    · exact absurd h (key hq.symm hl' hl (hq ▸ hi') h')
    · exact (hU.existsUnique_endSheet hside' hswap' hband).unique ⟨h, rfl⟩ ⟨h', hq.symm⟩
  · exact hU.injOn_collapse ⟨hu.1, hband⟩ ⟨hu'.1, show q u' ∉ _ from hq ▸ hband⟩ hq

/-- Every point over the straightened image is the only lift of some point of the frontier. -/
theorem IsPulledCut.exists_lift_eq {v : Fin (dZ.1 + 1) → ℝ} (hv : v ∈ tetrahedraSpace dZ)
    (hz : Q v ∈ edgeSet (tetrahedraSpace dY) ∪ placedBand V y {0}) :
    ∃ u ∈ {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)},
      ∀ w, IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u w → w = v := by
  obtain ⟨hswap', hside'⟩ := swap_sides hswap hside
  obtain ⟨a, ha, hGa⟩ := hG.bijOn.surjOn hz
  obtain ⟨e, he, rfl⟩ : ∃ e ∈ tetrahedraSpace d, P e = a := by
    rcases ha with h | ⟨e, he, rfl⟩
    · have : a ∈ P '' tetrahedraSpace d := by
        rw [hp.image_eq]
        exact (hp.image_eq ▸ ((isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace).image
          P.continuous_of_finiteDimensional).isClosed).frontier_subset h
      exact this
    · obtain ⟨t, p, -, rfl⟩ := mem_iUnion.1 he
      exact ⟨_, iUnion_placeMap_eq_space hp.isList hU.label ▸ mem_iUnion.2 ⟨t, _, p.2, rfl⟩, rfl⟩
  have hfr : ∀ u, q u = e → u ∈ tetrahedraSpace d₁ →
      u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X) :=
    fun u hue hu => by
    refine ⟨hu, ?_⟩
    subst hue
    rcases ha with h | ⟨e', he', hee⟩
    · exact Or.inr h
    · refine Or.inl ((hp.injOn ?_ he hee) ▸ he')
      obtain ⟨t, p, -, rfl⟩ := mem_iUnion.1 he'
      exact iUnion_placeMap_eq_space hp.isList hU.label ▸ mem_iUnion.2 ⟨t, _, p.2, rfl⟩
  by_cases hband : e ∈ placedBand Vd x {0}
  · obtain ⟨i, hi⟩ := hc.exists_isSideLabel hY hy hv
    obtain ⟨u₀, hu₀, hu₀e⟩ := hU.surjOn_collapse he
    obtain ⟨-, hzS, hzB, -⟩ :=
      hU.straightened_mem hY hp hG hy hu₀ (Or.inl (hu₀e.symm ▸ hband))
    rw [hu₀e, hGa] at hzS hzB
    have hzi : Q v i ≠ 0 := fun h0 => hi.1 ((hc.supp v hv i).1 h0)
    obtain ⟨i', hii, hi'⟩ := hy.exists_crossed hY hzS (hzB.1 hband) hzi
    by_cases hpi : pos i i'
    · obtain ⟨u, ⟨hu, hue⟩, -⟩ := hU.existsUnique_endSheet hside hswap hband
      refine ⟨u, hfr u hue hu.1, fun w hl => ?_⟩
      obtain ⟨hw, hwz, -, h₂, -⟩ := hl
      rw [hue, hGa] at hwz
      obtain ⟨v', -, huniq⟩ := hc.existsUnique_lift hY hy hzS
        (hy.isSideLabel_of_mem_surface hY hzS (hzB.1 hband) hzi)
      refine (huniq _ ⟨hw, hwz, ((h₂ hu i i' hii hpi).resolve_left ?_).resolve_left
        fun h0 => hzi (hwz ▸ (hc.supp _ hw i).2 h0)⟩).trans (huniq v ⟨hv, rfl, hi⟩).symm
      rw [hue, hGa]
      exact hi'
    · obtain ⟨u, ⟨hu, hue⟩, -⟩ := hU.existsUnique_endSheet hside' hswap' hband
      refine ⟨u, hfr u hue hu.1, fun w hl => ?_⟩
      obtain ⟨hw, hwz, -, -, h₃⟩ := hl
      rw [hue, hGa] at hwz
      obtain ⟨v', -, huniq⟩ := hc.existsUnique_lift hY hy hzS
        (hy.isSideLabel_of_mem_surface hY hzS (hzB.1 hband) hzi)
      refine (huniq _ ⟨hw, hwz,
        ((h₃ hu i i' hii ((hswap i i' hii).2 hpi)).resolve_left ?_).resolve_left
          fun h0 => hzi (hwz ▸ (hc.supp _ hw i).2 h0)⟩).trans (huniq v ⟨hv, rfl, hi⟩).symm
      rw [hue, hGa]
      exact hi'
  · obtain ⟨u, hu, rfl⟩ := hU.surjOn_collapse he
    have huF := hfr u rfl hu
    refine ⟨u, huF, fun w hl => ?_⟩
    obtain ⟨hw, hwz, -⟩ := hl
    have hnz : G (P (q u)) ∉ placedBand V y {0} := fun h =>
      hband ((hU.straightened_mem hY hp hG hy hu huF.2).2.2.1.2 h)
    rw [hGa] at hwz hnz
    exact hc.injOn ⟨hw, show Q w ∉ _ from hwz ▸ hnz⟩ ⟨hv, hnz⟩ hwz

/-- **The map of the frontier of the cut.**  It lifts the straightened map after the map back, on
the side of the sign on band ends and of the vertices on the old frontier, and is continuous and
one to one onto the boundary of the list of the cut of the target. -/
theorem IsPulledCut.exists_frontierMap
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) :
    ∃ g₁ : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ,
      ContinuousOn g₁ ((P ∘ L) ''
        {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)}) ∧
      BijOn g₁ ((P ∘ L) ''
        {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)})
        (edgeSet (tetrahedraSpace dZ)) ∧
      (∀ u ∈ tetrahedraSpace d₁, q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X →
        g₁ (P (L u)) ∈ tetrahedraSpace dZ ∧ Q (g₁ (P (L u))) = G (P (q u))) ∧
      (∀ u ∈ tetrahedraSpace d₁, P (q u) ∈ frontier X → ∀ b, u b = 0 ∨
        LZ (g₁ (P (L u))) (f₁ b) = 0 ∨
          IsSideLabel (placedBand V y {0}) (LZ (g₁ (P (L u)))) (f₁ b)) ∧
      (∀ u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos, ∀ i i', IsCrossed V y i i' → pos i i' →
        G (P (q u)) i' = 0 ∨ LZ (g₁ (P (L u))) i = 0 ∨
          IsSideLabel (placedBand V y {0}) (LZ (g₁ (P (L u)))) i) ∧
      ∀ u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos), ∀ i i', IsCrossed V y i i' →
        pos i' i → G (P (q u)) i' = 0 ∨ LZ (g₁ (P (L u))) i = 0 ∨
          IsSideLabel (placedBand V y {0}) (LZ (g₁ (P (L u)))) i := by
  classical
  set Fr := {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)}
  have hex : ∀ u ∈ Fr, ∃ v, IsFrontierLift X P V y Vd x q f₁ LZ Q G pos u v := fun u hu =>
    hU.exists_lift hY hy hp hG hc hswap hside hu.1 hu.2
  have hinj : InjOn (P ∘ L) (tetrahedraSpace d₁) := hp.injOn.comp hU.injOn_place fun u hu =>
    cutComplement_subset_space hp.isList hU.label x (hU.image_place ▸ mem_image_of_mem L hu)
  choose! φ hφ using hex
  set g₁ : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ := fun a => φ (invFunOn (P ∘ L) Fr a)
  have hg₁ : ∀ u ∈ Fr, g₁ (P (L u)) = φ u := fun u hu =>
    congrArg φ ((hinj.mono fun _ h => h.1).leftInvOn_invFunOn hu)
  obtain ⟨hFrc, hphic⟩ := hU.continuousOn_lift hY hy hp hG hc hswap hside hφ
  refine ⟨g₁, ?_, ⟨?_, ?_, ?_⟩, fun u hu h => ?_, fun u hu h => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · exact hphic.comp (Jordan.continuousOn_invFunOn hFrc
      (P.comp L).continuous_of_finiteDimensional.continuousOn (hinj.mono fun _ h => h.1))
      fun a ha => invFunOn_mem ha
  · rintro _ ⟨u, hu, rfl⟩
    rw [comp_apply, hg₁ u hu, hc.edgeSet_eq hY hy hman hemb]
    obtain ⟨hv, hvz, -⟩ := hφ u hu
    exact ⟨hv, show Q (φ u) ∈ _ from
      hvz ▸ hG.bijOn.mapsTo (hU.straightened_mem hY hp hG hy hu.1 hu.2).1⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ he
    rw [comp_apply, comp_apply, hg₁ u hu, hg₁ u' hu'] at he
    refine congrArg (P ∘ L) (hU.eq_of_lift hY hy hp hG hc hswap hside hu hu' (hφ u hu) ?_)
    exact he ▸ hφ u' hu'
  · intro v hv
    rw [hc.edgeSet_eq hY hy hman hemb] at hv
    obtain ⟨u, hu, huv⟩ := hU.exists_lift_eq hY hy hp hG hc hswap hside hv.1 hv.2
    exact ⟨P (L u), ⟨u, hu, rfl⟩, (hg₁ u hu).trans (huv _ (hφ u hu))⟩
  · rw [hg₁ u ⟨hu, h⟩]
    exact ⟨(hφ u ⟨hu, h⟩).1, (hφ u ⟨hu, h⟩).2.1⟩
  · rw [hg₁ u ⟨hu, Or.inr h⟩]
    exact (hφ u ⟨hu, Or.inr h⟩).2.2.1 h
  · rw [hg₁ u ⟨hu.1, Or.inl hu.2.1⟩]
    exact (hφ u ⟨hu.1, Or.inl hu.2.1⟩).2.2.2.1 hu
  · rw [hg₁ u ⟨hu.1, Or.inl hu.2.1⟩]
    exact (hφ u ⟨hu.1, Or.inl hu.2.1⟩).2.2.2.2 hu

end LowDimensionalTopology.Tower
