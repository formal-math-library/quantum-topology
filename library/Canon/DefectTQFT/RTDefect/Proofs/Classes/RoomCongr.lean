/-
Homeomorphisms of defect cobordisms that carry the walls with external collars.
-/
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RoomPattern
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.FrontPropagation
import Canon.Lemmas.Bordism.FundamentalCycleCollar

/-!
# Carrying the walls with external collars

A homeomorphism of bordisms which carries rooms to rooms and is, read through the collapses, a
map that carries walls in the interior and on the ends, carries the walls read through the
collapses; in particular the walls with external collars of defect cobordisms.

## Main results

* `FieldTheoryResults.RTDefect.isCarried_of_endCollapse`, `FieldTheoryResults.RTDefect.isCarried_roomPattern`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Room

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  {W : WallPattern θ X} {W' : WallPattern θ X'} {g : X → X'}
  {c : EuclideanHalfSpace 1 × Y → X} {c' : EuclideanHalfSpace 1 × Y → X'}

/-- In the open room along a collar the front sides correspond over points near which they are
the same. -/
theorem eventually_mem_front_room (hc : IsOpenEmbedding c)
    (hg : ∀ q : EuclideanHalfSpace 1 × Y, q.1.1 0 ≤ 1 → g (c q) = c' q)
    {q : EuclideanHalfSpace 1 × Y}
    (hfr : ∀ᶠ p in 𝓝 q.2, ∀ t : EuclideanHalfSpace 1, t.1 0 ≤ 1 →
      (c' (t, p) ∈ W'.front ↔ c (t, p) ∈ W.front))
    (hq : q.1.1 0 < 1) : ∀ᶠ y in 𝓝 (c q), g y ∈ W'.front ↔ y ∈ W.front := by
  obtain ⟨N, hN, hNo, hqN⟩ := eventually_nhds_iff.1 hfr
  have ho : IsOpen {p : EuclideanHalfSpace 1 × Y | p.1.1 0 < 1} :=
    isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_fst)) continuous_const
  filter_upwards [(hc.isOpenMap _ (ho.inter (hNo.preimage continuous_snd))).mem_nhds
    (mem_image_of_mem c (show q ∈ _ ∩ _ from ⟨hq, hqN⟩))]
  rintro y ⟨p, ⟨hp, hpN⟩, rfl⟩
  rw [hg p (le_of_lt hp)]
  exact hN p.2 hpN p.1 (le_of_lt hp)

/-- At the seam of a room the front sides correspond, as they do in the room. -/
theorem eventually_mem_front_seam {n : ℕ} [NeZero n] {U : Set X} {U' : Set X'}
    (hW : W.IsTameOn n U) (hW' : W'.IsTameOn n U') (hgc : Continuous g)
    (hsupp : ∀ y, g y ∈ W'.support ↔ y ∈ W.support) (hoff : ∀ y ∈ W.support, y ∉ W.front)
    (hoff' : ∀ y ∈ W'.support, y ∉ W'.front) (hc : IsOpenEmbedding c)
    (hg : ∀ q : EuclideanHalfSpace 1 × Y, q.1.1 0 ≤ 1 → g (c q) = c' q)
    {B : Set Y} (hsu : ∀ q : EuclideanHalfSpace 1 × Y, q.1.1 0 ≤ 1 → (c q ∈ W.support ↔ q.2 ∈ B))
    {q : EuclideanHalfSpace 1 × Y}
    (hfr : ∀ᶠ p in 𝓝 q.2, ∀ t : EuclideanHalfSpace 1, t.1 0 ≤ 1 →
      (c' (t, p) ∈ W'.front ↔ c (t, p) ∈ W.front))
    (hq : q.1.1 0 = 1) (hx : c q ∈ W.support) (hU : c q ∈ U)
    (hU' : c' q ∈ U') :
    ∀ᶠ y in 𝓝 (c q), g y ∈ W'.front ↔ y ∈ W.front := by
  refine eventually_mem_front_of_frequently hW hW' hgc hsupp hoff hoff' ⟨hx, hU⟩
    (by rw [hg q hq.le]; exact hU') ?_
  have hlim : Tendsto (fun s : ℝ => c (Manifold.halfLineMk s, q.2)) (𝓝[<] 1) (𝓝 (c q)) := by
    have hq1 : (Manifold.halfLineMk 1, q.2) = q := Prod.ext (by
      rw [← hq]; exact Manifold.halfLineMk_coord q.1) rfl
    have := ((hc.continuous.comp ((Manifold.continuous_halfLineMk).prodMk
      (continuous_const (y := q.2)))).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa only [Function.comp_def, hq1] using this
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with s hs
  have hco : (Manifold.halfLineMk s).1 0 = s := Manifold.halfLineCoord_mk_of_nonneg hs.1.le
  refine ⟨(hsu _ (hco.trans_le hs.2.le)).2 ((hsu q hq.le).1 hx), ?_⟩
  exact eventually_mem_front_room hc hg (q := (Manifold.halfLineMk s, q.2)) hfr (hco.trans_lt hs.2)

end Room

section Collapse

variable {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}
  {W C₀ : WallPattern θ V.carrier} {W' C₀' : WallPattern θ V'.carrier}

/-- A point of positive height in the collar of an end is interior. -/
theorem isInteriorPoint_outCollar_pos {P Q : ClosedOrientedManifold 2} (V : BordismB P Q)
    {p : EuclideanHalfSpace 1 × Q.carrier} (hp : 0 < p.1.1 0) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (V.outCollar p) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : V.outCollar p ∈ (𝓡∂ (2 + 1)).boundary V.carrier := hb
  rw [V.boundary_eq] at hb'
  rcases hb' with hb' | ⟨q, hq, hqp⟩
  · exact V.outCollar_notMem_image_inCollar p _ hb'
  · rw [V.injective_outCollar hqp] at hq
    exact hp.ne' hq

/-- **Walls read through the collapses.**  The map `g` carries rooms to rooms and is, read
through the collapses, `h`; two tame patterns of walls which are patterns read through the
collapses correspond under `g` when those patterns correspond under `h` in the interior and on
the ends. -/
theorem isCarried_of_endCollapse (hW : W.IsTameOn 3 ((𝓡∂ (2 + 1)).interior V.carrier))
    (hW' : W'.IsTameOn 3 ((𝓡∂ (2 + 1)).interior V'.carrier))
    (hoff : ∀ y ∈ W.support, y ∉ W.front) (hoff' : ∀ y ∈ W'.support, y ∉ W'.front)
    (hWs : ∀ x, x ∈ W.support ↔ endCollapse V x ∈ C₀.support)
    (hWf : ∀ x, x ∈ W.front ↔ endCollapse V x ∈ C₀.front)
    (hWf' : ∀ x, x ∈ W'.front ↔ endCollapse V' x ∈ C₀'.front)
    (hWs' : ∀ x, x ∈ W'.support ↔ endCollapse V' x ∈ C₀'.support)
    (hin : ∀ y, V.inEnd y ∈ C₀.support →
      ∀ᶠ p in 𝓝 y, V'.inEnd p ∈ C₀'.front ↔ V.inEnd p ∈ C₀.front)
    (hout : ∀ y, V.outEnd y ∈ C₀.support →
      ∀ᶠ p in 𝓝 y, V'.outEnd p ∈ C₀'.front ↔ V.outEnd p ∈ C₀.front)
    (g : V.carrier ≃ₜ V'.carrier) (h : V.carrier → V'.carrier)
    (hgi : ∀ q, q.1.1 0 ≤ 1 → g (V.inCollar q) = V'.inCollar q)
    (hgo : ∀ q, q.1.1 0 ≤ 1 → g (V.outCollar q) = V'.outCollar q)
    (hgc : ∀ x, endCollapse V' (g x) = h (endCollapse V x))
    (hsupp : ∀ x, h x ∈ C₀'.support ↔ x ∈ C₀.support)
    (hfront : ∀ x ∈ C₀.support, x ∈ (𝓡∂ (2 + 1)).interior V.carrier →
      ∀ᶠ y in 𝓝 x, h y ∈ C₀'.front ↔ y ∈ C₀.front)
    (hcol : ∀ (x : W.support) (hx : g x.1 ∈ W'.support), W'.colour ⟨g x.1, hx⟩ = W.colour x) :
    W.IsCarried g W' := by
  have hs : ∀ y, g y ∈ W'.support ↔ y ∈ W.support := fun y => by
    rw [hWs, hWs', hgc]
    exact hsupp _
  refine ⟨hs, fun x hx => ?_, fun x => hcol x _⟩
  have hfi : ∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 ≤ 1 → V.inCollar q ∈ W.support →
      ∀ᶠ p in 𝓝 q.2, ∀ t : EuclideanHalfSpace 1, t.1 0 ≤ 1 →
        (V'.inCollar (t, p) ∈ W'.front ↔ V.inCollar (t, p) ∈ W.front) := fun q hq hqW => by
    rw [hWs, endCollapse_inCollar _ hq] at hqW
    filter_upwards [hin q.2 hqW] with p hp t ht
    rw [hWf, hWf', endCollapse_inCollar _ (q := (t, p)) ht,
      endCollapse_inCollar _ (q := (t, p)) ht]
    exact hp
  have hfo : ∀ q : EuclideanHalfSpace 1 × Q.carrier, q.1.1 0 ≤ 1 → V.outCollar q ∈ W.support →
      ∀ᶠ p in 𝓝 q.2, ∀ t : EuclideanHalfSpace 1, t.1 0 ≤ 1 →
        (V'.outCollar (t, p) ∈ W'.front ↔ V.outCollar (t, p) ∈ W.front) := fun q hq hqW => by
    rw [hWs, endCollapse_outCollar _ hq] at hqW
    filter_upwards [hout q.2 hqW] with p hp t ht
    rw [hWf, hWf', endCollapse_outCollar _ (q := (t, p)) ht,
      endCollapse_outCollar _ (q := (t, p)) ht]
    exact hp
  have hi : ∀ q, q.1.1 0 ≤ 1 → V.inCollar q = x →
      ∀ᶠ y in 𝓝 x, g y ∈ W'.front ↔ y ∈ W.front := by
    rintro q hq rfl
    rcases hq.lt_or_eq with hlt | heq
    · exact eventually_mem_front_room V.isOpenEmbedding_inCollar hgi
        (hfi q hq hx) hlt
    · refine eventually_mem_front_seam hW hW' g.continuous hs hoff hoff'
        V.isOpenEmbedding_inCollar hgi
        (B := V.inEnd ⁻¹' C₀.support)
        (fun p hp => by rw [hWs, endCollapse_inCollar _ hp]; exact Iff.rfl) (hfi q hq hx) heq hx
        (V.isInteriorPoint_inCollar (heq ▸ one_pos)) (V'.isInteriorPoint_inCollar (heq ▸ one_pos))
  have ho : ∀ q, q.1.1 0 ≤ 1 → V.outCollar q = x →
      ∀ᶠ y in 𝓝 x, g y ∈ W'.front ↔ y ∈ W.front := by
    rintro q hq rfl
    rcases hq.lt_or_eq with hlt | heq
    · exact eventually_mem_front_room V.isOpenEmbedding_outCollar hgo
        (hfo q hq hx) hlt
    · refine eventually_mem_front_seam hW hW' g.continuous hs hoff hoff'
        V.isOpenEmbedding_outCollar hgo
        (B := V.outEnd ⁻¹' C₀.support)
        (fun p hp => by rw [hWs, endCollapse_outCollar _ hp]; exact Iff.rfl) (hfo q hq hx) heq hx
        (isInteriorPoint_outCollar_pos V (heq ▸ one_pos))
        (isInteriorPoint_outCollar_pos V' (heq ▸ one_pos))
  rcases mem_rooms_or_mem_range_endSqueeze V x with ⟨q, hq, e⟩ | ⟨q, hq, e⟩ | ⟨x', rfl⟩
  · exact hi q hq e
  · exact ho q hq e
  have hx' : x' ∈ C₀.support := by
    have h' := (hWs _).1 hx
    rwa [endCollapse_endSqueeze] at h'
  by_cases hb : x' ∈ (𝓡∂ (2 + 1)).boundary V.carrier
  · have hmk : (Manifold.halfLineMk (1 : ℝ)).1 0 = 1 :=
      Manifold.halfLineCoord_mk_of_nonneg zero_le_one
    rw [V.boundary_eq] at hb
    rcases hb with ⟨⟨t, p⟩, ht, rfl⟩ | ⟨⟨t, p⟩, ht, rfl⟩
    · refine hi (Manifold.halfLineMk 1, p) hmk.le ?_
      rw [endSqueeze, Manifold.collarTwist_apply V.injective_inCollar,
        collarTwist_outCollar_inCollar]
      refine congrArg V.inCollar (Prod.ext ?_ rfl)
      show _ = Manifold.halfLineMk _
      rw [show Manifold.halfLineCoord t = 0 from ht,
        BordismPresentation.insetProfile_zero zero_le_one]
    · refine ho (Manifold.halfLineMk 1, p) hmk.le ?_
      rw [endSqueeze, collarTwist_inCollar_outCollar,
        Manifold.collarTwist_apply V.injective_outCollar]
      refine congrArg V.outCollar (Prod.ext ?_ rfl)
      show _ = Manifold.halfLineMk _
      rw [show Manifold.halfLineCoord t = 0 from ht,
        BordismPresentation.insetProfile_zero zero_le_one]
  have hint : x' ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
    by_contra h'
    exact hb ((ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1)) (M := V.carrier)).subset h')
  have ht : Tendsto (endCollapse V) (𝓝 (endSqueeze V x')) (𝓝 x') := by
    simpa only [endCollapse_endSqueeze] using
      (continuous_endCollapse V).tendsto (endSqueeze V x')
  refine (ht.eventually (hfront x' hx' hint)).mono fun y hy => ?_
  rw [hWf, hWf', hgc]
  exact hy

end Collapse

variable {D : DefectData.{w} 3} {S S' : DefectSurface D} {M M' : DefectCobordism S S'}
  {col : D.Label 2 → Option (WallAlgebra θ)}

/-- **Homeomorphisms that carry the walls with external collars.**  The map `g` carries rooms to
rooms and is, read through the collapses, `h`, which carries the walls in the interior. -/
theorem isCarried_roomPattern (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (g : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    (h : M.toBordismB.carrier → M'.toBordismB.carrier)
    (hgi : ∀ q, q.1.1 0 ≤ 1 → g (M.toBordismB.inCollar q) =
      M'.toBordismB.inCollar q)
    (hgo : ∀ q, q.1.1 0 ≤ 1 → g (M.toBordismB.outCollar q) =
      M'.toBordismB.outCollar q)
    (hgc : ∀ x, endCollapse M'.toBordismB (g x) =
      h (endCollapse M.toBordismB x))
    (hsupp : ∀ x, h x ∈ (cobordismPattern M' col).support ↔
      x ∈ (cobordismPattern M col).support)
    (hfront : ∀ x ∈ (cobordismPattern M col).support,
      x ∈ (𝓡∂ (2 + 1)).interior M.toBordismB.carrier →
        ∀ᶠ y in 𝓝 x, h y ∈ (cobordismPattern M' col).front ↔
          y ∈ (cobordismPattern M col).front)
    (hcol : ∀ (x : (cobordismPattern M col).support)
      (hx : h x.1 ∈ (cobordismPattern M' col).support),
      (cobordismPattern M' col).colour ⟨h x.1, hx⟩ = (cobordismPattern M col).colour x) :
    (roomPattern M col).IsCarried g (roomPattern M' col) :=
  isCarried_of_endCollapse (isTameOn_roomPattern hD hM) (isTameOn_roomPattern hD hM')
    (fun _ => notMem_front_roomPattern) (fun _ => notMem_front_roomPattern) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ _ => Eventually.of_forall fun p =>
      (mem_front_inEnd M' p).trans (mem_front_inEnd M p).symm)
    (fun _ _ => Eventually.of_forall fun p =>
      (mem_front_outEnd M' p).trans (mem_front_outEnd M p).symm) g h hgi hgo hgc hsupp hfront
    fun x hx => by
      refine Eq.trans (congrArg (cobordismPattern M' col).colour (Subtype.ext (hgc x.1)) :
        _ = (cobordismPattern M' col).colour ⟨h (endCollapse M.toBordismB x.1),
          (hsupp _).2 x.2⟩) ?_
      exact hcol ⟨_, x.2⟩ _

end FieldTheoryResults.RTDefect

end
