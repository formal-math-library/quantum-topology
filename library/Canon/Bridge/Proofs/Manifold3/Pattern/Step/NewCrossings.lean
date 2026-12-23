/-
The zones of a pushed pattern over crossing arcs.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildCrossed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewZoneCells
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCrossing

/-!
# Zones over crossing arcs

A crossing arc is the bottom of the zone at one change between two parent faces that are not
adjacent.  With the open bottom this zone is a band over the arc: connected, open on the lifted
surface, off all places and links seen there, with closure in itself, the two rungs and the two
ends of the arc.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.IsCrossChange`: the change at a crossing arc.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_crossChange`: **each arc has one**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.crossBand`: the zone with the open arc.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.crossBand_spec`: **it is a band**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- The line of squares at a change of the fine rim. -/
abbrev changeFoot (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : P.Corner :=
  P.foot (coarse (τ.fineNext S hb x))

/-- The change at the crossing arc of a point: two parent faces that are not adjacent follow each
other, and the bottom between them is the arc. -/
def IsCrossChange (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) (z : W) : Prop :=
  ∃ u u', τ.fineLabel S hb hrim hrv hp hbd hX x = .inl u ∧
    τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb x) = .inl u' ∧ u ≠ u' ∧ ¬ D.Adj u u' ∧
      connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z =
        P.bottom (P.changeFoot x) '' Icc (-(P.back (P.changeFoot x) : ℝ)) 1

variable [ConnectedSpace X]

/-- **Each crossing arc has its change.** -/
theorem exists_crossChange {z : W} (hz : c.IsCrossingPoint p z) :
    ∃ x, P.IsCrossChange hrim hrv hbd hX x z := by
  obtain ⟨hS, -, hd⟩ := hz
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
  have hzC : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := by
    by_contra h
    exact hd (by rw [show Z = ∅ from connectedComponentIn_eq_empty h]; exact empty_disjoint _)
  have hZ : Z ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := connectedComponentIn_subset _ _
  rcases c.span W p hp z hzC with h | ⟨ta, tb, hab, hne⟩
  · exact absurd (h.mono_right (preimage_mono subset_union_left)) hd
  have hta := hab.symm.subset (mem_insert ta _)
  have htb := hab.symm.subset (mem_insert_of_mem ta rfl)
  obtain ⟨u, hu⟩ := st.exists_side ta hta.2
  obtain ⟨u', hu'⟩ := st.exists_side tb htb.2
  have hau : ta ∈ st.place u := hu ▸ mem_connectedComponentIn hta.2
  have hbu : tb ∈ st.place u' := hu' ▸ mem_connectedComponentIn htb.2
  have huu : u ≠ u' := fun e => hne (hu.symm.trans ((congrArg st.place e).trans hu'))
  have hZP : Z ⊆ connectedComponentIn (p ⁻¹' m.cusp) z :=
    connectedComponentIn_mono z (preimage_mono inter_subset_right)
  have hside : ∀ {t v}, t ∈ Z → t ∈ st.place v →
      st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) z := fun ht hv => by
    rw [connectedComponentIn_eq (hZP ht)]
    exact st.place_subset_sides c hv (c.rim_frontier ⟨hZ ht, st.place_subset _ hv⟩)
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  have hZe : ∀ {t}, t ∈ Z → t ∈ connectedComponentIn (p ⁻¹' c.C.surface) z := fun ht =>
    connectedComponentIn_mono z (preimage_mono inter_subset_left) ht
  -- the piece of the lifted surface
  obtain ⟨a, ha⟩ := Q.place_mem u ⟨hau, (hZ hta.1).1⟩
  have hpc : ∀ y, connectedComponentIn (p ⁻¹' c.C.surface) (Q.pt y) =
      hp.pieceSet z (Q.piece hp z y) := fun y => by
    rw [c.C.connectedComponentIn_preimage_surface hp z (Q.pt_rim y).1,
      (Q.pt_mem_pieceSet hp z y).2]
  have hze : connectedComponentIn (p ⁻¹' c.C.surface) z = hp.pieceSet z (Q.piece hp z a) := by
    rw [← hpc, connectedComponentIn_eq (hZe hta.1), ha]
  have he : ∀ {t}, t ∈ Z → t ∈ hp.pieceSet z (Q.piece hp z a) := fun ht => hze ▸ hZe ht
  have hnadj : ¬ D.Adj u u' := (st.crossed_cusp c hp hX z huu (hside hta.1 hau) (hside htb.1 hbu)
    ⟨ta, hau, he hta.1⟩).1
  obtain ⟨y, hy, hyu⟩ := Q.exists_label_next_of_cusp hp hX hbd z huu
    (union_subset (hside hta.1 hau) (hside htb.1 hbu)) ⟨ta, hau, he hta.1⟩ ⟨tb, hbu, he htb.1⟩
  let x : (liftedRegion τ S hb).fineRegion.Pos × Bool := (((y, false), true), true)
  have hlab : τ.fineLabel S hb hrim hrv hp hbd hX x = Q.label hp hX hbd y ∧
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb x) =
        Q.label hp hX hbd (Q.next y) := ⟨rfl, rfl⟩
  obtain ⟨w, w', hw, hw', hww, hn⟩ : ∃ w w', τ.fineLabel S hb hrim hrv hp hbd hX x = .inl w ∧
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb x) = .inl w' ∧
        (w = u ∧ w' = u' ∨ w = u' ∧ w' = u) ∧ ¬ D.Adj w w' := by
    rcases hyu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨u, u', hlab.1.trans h₁, hlab.2.trans h₂, .inl ⟨rfl, rfl⟩, hnadj⟩
    · exact ⟨u', u, hlab.1.trans h₁, hlab.2.trans h₂, .inr ⟨rfl, rfl⟩, fun h => hnadj h.symm⟩
  have hne' : w ≠ w' := by
    rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [huu, huu.symm]
  refine ⟨x, w, w', hw, hw', hne', hn, ?_⟩
  obtain ⟨v, v', hv, hv', -, hlo, -, -, hcase⟩ := P.change_bottom hrim hrv hbd hX
    (z := x) (by rw [hw, hw']; exact fun e => hne' (Sum.inl_injective e))
  obtain rfl : w = v := Sum.inl_injective (hw.symm.trans hv)
  obtain rfl : w' = v' := Sum.inl_injective (hw'.symm.trans hv')
  rcases hcase with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hn
  set C := P.changeFoot x
  set J := P.bottom C '' Icc (-(P.back C : ℝ)) 1
  have hlt : -(P.back C : ℝ) < 1 := by linarith [(Nat.cast_nonneg (P.back C) : (0 : ℝ) ≤ _)]
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 hlt
  obtain ⟨-, -, hJ, -⟩ := h r hr
  have hloJ : P.bottom C (-(P.back C : ℝ)) ∈ J := mem_image_of_mem _ (left_mem_Icc.2 hlt.le)
  have hloC : P.bottom C (-(P.back C : ℝ)) ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    connectedComponentIn_subset _ _ (hJ.symm.subset hloJ)
  -- the bottom is on the piece and ends in the cusp of the arc
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (P.succ ^ n) C = P.foot y := ⟨0, rfl⟩
  have hline : P.bottom C (-(P.back C : ℝ)) ∈ hp.pieceSet z (Q.piece hp z a) := by
    rw [← hy, ← hpc]
    refine (isPreconnected_univ.image _ (P.continuous_bottom C).continuousOn)
      |>.subset_connectedComponentIn ?_ ?_ (mem_image_of_mem _ (mem_univ _))
    · exact ⟨P.time y + n, trivial, (P.rimPoint_eq_bottom hn).symm⟩
    · exact fun t ht => (P.bottom_image_subset hrim hrv hbd C univ ht).1
  have hcusp : P.bottom C (-(P.back C : ℝ)) ∈ connectedComponentIn (p ⁻¹' m.cusp) z := by
    rcases hww with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [(hside hta.1 hau hlo).2, (hside htb.1 hbu hlo).2]
  have hloZ : P.bottom C (-(P.back C : ℝ)) ∈ Z :=
    c.mem_arc_of_mem hp hS hzC.2 (hze ▸ hline) hcusp
  rw [connectedComponentIn_eq hloZ, ← connectedComponentIn_eq (hJ.symm.subset hloJ)]
  exact hJ

variable {hrim hrv hbd hX}

omit [ConnectedSpace X] in
/-- It is a change. -/
theorem IsCrossChange.ne {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {z : W}
    (h : P.IsCrossChange hrim hrv hbd hX x z) :
    τ.fineLabel S hb hrim hrv hp hbd hX x ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb x) := by
  obtain ⟨u, u', h₁, h₂, h₃, -⟩ := h
  rw [h₁, h₂]
  exact fun e => h₃ (Sum.inl_injective e)

variable (hrim hrv hbd hX)

/-- The zone of a change with its open bottom. -/
def crossBand (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : Set W :=
  P.chart (P.changeFoot x) '' quad
      (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.fineLabel S hb hrim hrv hp hbd hX x)
        (τ.fineNext S hb x) 0)
      (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX)
        (τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb x)) (τ.fineNext S hb x) 0) ∪
    P.bottom (P.changeFoot x) '' Ioo (-(P.back (P.changeFoot x) : ℝ)) 1

include hrim hrv hbd in
/-- **The band over a crossing arc.** -/
theorem crossBand_spec {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {z : W}
    (h : P.IsCrossChange hrim hrv hbd hX x z) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let q := τ.fineNext S hb x
    let t := τ.fineLabel S hb hrim hrv hp hbd hX x
    let t' := τ.fineLabel S hb hrim hrv hp hbd hX q
    let T := P.crossBand hrim hrv hbd hX x
    let Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
    (IsPreconnected T ∧ T ⊆ connectedComponentIn (p ⁻¹' c.C.surface) z ∧
      IsCompact (closure T) ∧ closure T \ T ⊆ P.rung lab t q ∪ P.rung lab t' q) ∧
    (P.rung lab t q ∪ P.rung lab t' q ⊆ closure T ∧
      P.drawing.point ((liftedRegion τ S hb).faceBoundary q) ∈ closure T) ∧
    (Z \ p ⁻¹' m.sides ⊆ T ∧ (∀ w ∈ T, p w ∈ boundary 3 X → w ∈ Z)) ∧
    (∀ w ∈ T, (∀ a, w ∉ P.basePlace a) ∧
      (∀ a a', SurfaceAdj (hp := hp) hrim hrv hbd hX a a' → w ∉ P.linkAt lab a a') ∧
      ∀ u u', D.Adj u u' → w ∉ st.link u u') ∧
    ∀ w ∈ T, ∀ᶠ w' in 𝓝 w, p w' ∈ c.C.surface → w' ∈ closure T := by
  intro lab q t t' T Z
  have hne := h.ne P
  set C := P.changeFoot x
  set lo : ℝ := -(P.back C : ℝ)
  obtain ⟨-, hLU, hpU, ha, hd⟩ := P.changeZone_spec hrim hrv hbd hX hne
  obtain ⟨hUL, -⟩ := P.changeZone_spec hrim hrv hbd hX hne
  obtain ⟨u, u', hu, hu', -, hlo, hhi, hgap, hcase⟩ := P.change_bottom hrim hrv hbd hX hne
  obtain ⟨w, w', hw, hw', -, hnD, hJ⟩ := h
  obtain rfl : w = u := Sum.inl_injective (hw.symm.trans hu)
  obtain rfl : w' = u' := Sum.inl_injective (hw'.symm.trans hu')
  rcases hcase with ⟨h', -⟩ | ⟨-, hbot⟩
  · exact absurd h' hnD
  set A := P.rungEnds lab t q 0
  set B := P.rungEnds lab t' q 0
  have hlt : A.1 < B.1 := P.changeZone hrim hrv hbd hX hne
  have hab : A.1 ≤ B.1 ∧ A.2 ≤ B.2 := ⟨hlt.le, le_rfl⟩
  have hsum : A.1 + A.2 < B.1 + B.2 := add_lt_add_of_lt_of_le hlt le_rfl
  obtain ⟨hUp, -, hcl, hUc, hUS, hUb, hUo⟩ := P.zone_spec hrim hrv hbd (C := C) hab hsum
  set U := P.chart C '' quad A B
  have hlt' : lo < 1 := (ha ▸ hd ▸ hlt :)
  have hTU : T ⊆ closure U := union_subset subset_closure
    ((image_mono Ioo_subset_Icc_self).trans fun _ hr => hLU (.inr hr))
  have hclT : closure T = closure U := (closure_minimal hTU isClosed_closure).antisymm
    (closure_mono subset_union_left)
  have hTS : closure U ⊆ connectedComponentIn (p ⁻¹' c.C.surface) z := by
    obtain ⟨r, hr⟩ := nonempty_Icc.2 hlt'.le
    have hrZ : P.bottom C r ∈ Z := hJ.symm.subset (mem_image_of_mem _ hr)
    rw [connectedComponentIn_eq (connectedComponentIn_mono z (preimage_mono inter_subset_left) hrZ)]
    exact hUp.closure.subset_connectedComponentIn (hLU (.inr (mem_image_of_mem _ hr))) hUS
  refine ⟨⟨hUp.subset_closure subset_union_left hTU, hTU.trans hTS, hclT ▸ hUc, ?_⟩,
    ⟨?_, hclT ▸ hpU⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hclT]
    rintro s ⟨hs, hsT⟩
    by_cases hsU : s ∈ U
    · exact absurd (.inl hsU) hsT
    rcases hUL ⟨hs, hsU⟩ with (h₁ | h₁) | ⟨r, hr, rfl⟩
    · exact .inl h₁
    · exact .inr h₁
    rcases hr.1.eq_or_lt with rfl | hr₁
    · refine .inl ?_
      rw [P.rung_eq_image lab t q (C := C) (n := 0) rfl]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩,
        congrArg (P.chart C) (Prod.ext (by rw [line_zero, ha]) rfl)⟩
    rcases hr.2.eq_or_lt with rfl | hr₂
    · refine .inr ?_
      rw [P.rung_eq_image lab t' q (C := C) (n := 0) rfl]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩,
        congrArg (P.chart C) (Prod.ext (by rw [line_zero, hd]) rfl)⟩
    exact absurd (.inr (mem_image_of_mem _ ⟨hr₁, hr₂⟩)) hsT
  · rw [hclT]
    exact subset_union_left.trans hLU
  · rintro s ⟨hs, hns⟩
    obtain ⟨r, hr, rfl⟩ := hJ.subset hs
    refine .inr (mem_image_of_mem _ ⟨hr.1.lt_of_ne fun e => hns ?_,
      hr.2.lt_of_ne fun e => hns ?_⟩)
    · subst e
      exact c.rim_frontier ⟨connectedComponentIn_subset (p ⁻¹' _) _ hs, st.place_subset _ hlo⟩
    · subst e
      exact c.rim_frontier ⟨connectedComponentIn_subset (p ⁻¹' _) _ hs, st.place_subset _ hhi⟩
  · rintro s (hs | ⟨r, hr, rfl⟩) hsb
    · exact absurd hsb (hUb s hs)
    · exact hJ.symm.subset (mem_image_of_mem _ (Ioo_subset_Icc_self hr))
  · rintro s (hs | ⟨r, hr, rfl⟩)
    · obtain ⟨-, h₁, h₂⟩ := P.zone_notMem hrim hrv hbd hX (fun t' x' n h' hn =>
        P.changeZone_side hrim hrv hbd hX h' hn) hs
      exact ⟨h₁, h₂, fun v v' hv hl => hUb s hs
        (closure_minimal sdiff_subset hbd (st.link_subset v v' hv hl))⟩
    have hrim' : p (P.bottom C r) ∈ boundary 3 X := (P.bottom_mem_rim hrim hrv hbd C r).2
    have hbase : ∀ a, P.bottom C r ∉ P.basePlace a := by
      rintro (t₀ | q₀) hm
      · exact hgap r hr (c.labelPlace_subset st t₀ hm)
      · refine P.shrink_notMem_boundary hrim hrv hbd ?_ hrim'
        rw [show P.bottom C r = P.drawing.point q₀ from hm]
        exact P.cell_subset_shrink (.inr (Finset.card_singleton q₀))
          (P.point_mem_cell q₀ (Finset.mem_singleton_self q₀))
    refine ⟨hbase, fun a a' had hl => ?_, fun v v' hv hl =>
      (hbot r hr).1 (st.link_subset v v' hv hl)⟩
    exact (P.inside_cases had ⟨hl, fun hn => hn.elim (hbase a) (hbase a')⟩).1 hrim'
  · intro s hs
    let O := {w : ℝ × ℝ | line A w.2 < w.1 ∧ w.1 < line B w.2}
    have hO : IsOpen O := (isOpen_lt (by unfold line; fun_prop) continuous_fst).inter
      (isOpen_lt continuous_fst (by unfold line; fun_prop))
    have hsO : s ∈ P.chart C '' (O ∩ univ ×ˢ Ico (0 : ℝ) 1) := by
      rcases hs with ⟨w, hw, rfl⟩ | ⟨r, hr, rfl⟩
      · exact mem_image_of_mem _ ⟨⟨hw.2.1, hw.2.2⟩, trivial, Ioo_subset_Ico_self hw.1⟩
      · refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, trivial, le_rfl, zero_lt_one⟩
        · simpa [ha] using hr.1
        · simpa [hd] using hr.2
    filter_upwards [P.base.eventually_mem_bandChart P.collar P.locallyFinite C hO hsO]
      with w hw hwS
    obtain ⟨v, ⟨⟨h₁, h₂⟩, -, hv⟩, e⟩ := hw (P.support_base.symm ▸ hwS)
    rw [hclT, hcl, ← e]
    exact mem_image_of_mem _ ⟨hv, h₁.le, h₂.le⟩

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
