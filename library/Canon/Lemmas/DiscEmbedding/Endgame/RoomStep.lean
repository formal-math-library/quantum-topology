/-
An extension step in the coordinates of a tower from a node step in the manifold.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.TowerEmbeddings
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Frame
import Canon.Lemmas.DiscEmbedding.Tower.NullCaps
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# An extension step from a node step in the manifold

A node state of thickness `t` in an open set `Y` of the interior of a 4-manifold consists of an
attaching map, which on the edge of thickness `t` is the linear reading of a framed circle outside
`Y` in one of the fibre coordinates of stage models, with the collar just inside it in `Y`, and of a storey with null caps on the circle over the
complement of `Y`. A node step says that every state has, for any number of chambers and as fine
as any open cover, a piece in `Y` whose children are states again and which keeps, below its
levels, a state on the same circle at each thickness below them.

If the model of a tower is embedded in the manifold, the pieces of a node step pull back through
the embedding. So a node step is an extension step in the coordinates of the tower, good meaning
that the image of an attaching map and its room is a state.

## Main definitions

* `DiscEmbedding.IsNodeState`, `DiscEmbedding.IsNodeStep`: states and steps in the manifold.
* `DiscEmbedding.roomGood`: good attaching maps and rooms of an embedded model.

## Main results

* `DiscEmbedding.isExtensionStep_roomGood`: a node step gives an extension step.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- An injective continuous image of an open subset of `ℂ × ℂ` in a 4-manifold is open. -/
theorem isOpen_image_of_injOn_halfSpace {U : Set (ℂ × ℂ)} (hU : IsOpen U) {f : ℂ × ℂ → M}
    (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set c := chartAt (EuclideanHalfSpace 4) (f x)
  set W := U ∩ f ⁻¹' c.source
  have hW : IsOpen W := hf.isOpen_inter_preimage hU c.open_source
  have hopen : IsOpen ((fun v => (c (f (L v))).val) '' (L ⁻¹' W)) :=
    Port.isOpen_image_of_continuousOn_injOn (hW.preimage L.continuous)
      (continuous_subtype_val.comp_continuousOn
        ((c.continuousOn.comp (hf.mono inter_subset_left) fun v hv => hv.2).comp
          L.continuous.continuousOn fun v hv => hv))
      fun a ha b hb hab => L.injective (hi ha.1 hb.1 (c.injOn ha.2 hb.2 (Subtype.ext hab)))
  refine Filter.mem_of_superset ((c.isOpen_inter_preimage
    (hopen.preimage continuous_subtype_val)).mem_nhds
      ⟨mem_chart_source _ _, L.symm x, ?_, by simp⟩) ?_
  · show L (L.symm x) ∈ W
    rw [L.apply_symm_apply]
    exact ⟨hx, mem_chart_source _ _⟩
  · rintro y ⟨hy, v, hv, hvy⟩
    exact ⟨L v, hv.1, c.injOn hv.2 hy (Subtype.ext hvy)⟩

/-- The point of the edge at turn `s` and fibre coordinate `w`. -/
def edgePoint (s : ℝ) (w : ℂ) : ℂ × ℂ :=
  (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), w)

theorem edgePoint_mem {t s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ t) : edgePoint s w ∈ edge t :=
  ⟨Complex.norm_exp_ofReal_mul_I _, hw⟩

/-- The point at depth `ρ` of the collar of a framed circle read with the scale `η`. -/
def stateCollar (C : ℂ × ℂ → M) (η s ρ : ℝ) (w : ℂ) : M :=
  C (⟨s, η * w.re⟩, ⟨ρ, η * w.im⟩)

/-- **A node state** of thickness `t`: on the edge the attaching map is the reading of a framed
circle outside `Y` with the collar inside it in `Y`, and the circle has null caps over the
complement of `Y`. -/
def IsNodeState (t : ℝ) (β : ℂ × ℂ → M) (Y : Set M) : Prop :=
  ∃ (C : Unit → ℂ × ℂ → M) (η ν : ℝ), 0 < η ∧ |ν| = 1 ∧ IsTube (𝓡∂ 4) circlePeriods (C ()) ∧
    (∀ (s : ℝ) (w : ℂ), ‖w‖ ≤ t →
      β (edgePoint s w) = stateCollar (C ()) η s 0 (StageEmbedding.stageFibre ν w) ∧
        stateCollar (C ()) η s 0 (StageEmbedding.stageFibre ν w) ∉ Y) ∧
    (∃ ρ₀ > (0 : ℝ), ∀ (s ρ : ℝ) (w : ℂ), ρ ∈ Ioc 0 ρ₀ → ‖w‖ ≤ t →
      stateCollar (C ()) η s ρ (StageEmbedding.stageFibre ν w) ∈ Y) ∧
    HasNullCaps (𝓡∂ 4) Yᶜ C

/-- Only the values on the edge count, and thinner edges keep the state. -/
theorem IsNodeState.mono {t t' : ℝ} {β β' : ℂ × ℂ → M} {Y : Set M} (h : IsNodeState t β Y)
    (ht : t' ≤ t) (he : EqOn β' β (edge t')) : IsNodeState t' β' Y := by
  obtain ⟨C, η, ν, hη, hν, hC, hedge, ⟨ρ₀, hρ, hin⟩, hcaps⟩ := h
  exact ⟨C, η, ν, hη, hν, hC, fun s w hw =>
      ⟨(he (edgePoint_mem hw)).trans (hedge s w (hw.trans ht)).1, (hedge s w (hw.trans ht)).2⟩,
    ⟨ρ₀, hρ, fun s ρ w h1 h2 => hin s ρ w h1 (h2.trans ht)⟩, hcaps⟩

variable (M) in
/-- **A node step**: in every state there are pieces, for any number of chambers and as fine as
any open cover, with states at the children and below their levels. -/
def IsNodeStep : Prop :=
  ∀ (v : List Bool) (β : ℂ × ℂ → M) (Y : Set M), IsOpen Y → Y ⊆ (𝓡∂ 4).interior M →
    IsNodeState (topRadius v) β Y → ∀ (k : ℕ) (𝒰 : Set (Set M)), IsOpenCover Y 𝒰 →
      ∃ P : BlockPiece M k, P.IsExtension v β Y 𝒰 ∧
        (∀ c, IsNodeState (topRadius v) (P.attach v c) (P.room c)) ∧
        ∀ t < bottomRadius v, IsNodeState t β (P.lowRoom v)

/-- The thickness of the edge at which a word is extended. -/
def edgeTop : List Bool → ℝ
  | [] => topRadius [false]
  | x :: u => topRadius (x :: u)

theorem edgeTop_eq {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (h : u = [] ∨ x = true) : edgeTop u = topRadius (x :: u) := by
  cases u with
  | nil =>
    obtain rfl : x = false := Bool.eq_false_of_not_eq_true fun e => hv (by rw [e]; rfl)
    rfl
  | cons y u =>
    obtain rfl : x = true := h.resolve_left (List.cons_ne_nil _ _)
    exact (topRadius_cons_true _).symm

/-- Good attaching maps and rooms of a model embedded by `e` on `Q`: their images are states. -/
def roomGood (e : ℂ × ℂ → M) (Q : Set (ℂ × ℂ)) (u : List Bool) (α : ℂ × ℂ → ℂ × ℂ)
    (V : Set (ℂ × ℂ)) : Prop :=
  V ⊆ Q ∧ MapsTo α (edge (edgeTop u)) Q ∧ IsNodeState (edgeTop u) (e ∘ α) (e '' V)

variable {e : ℂ × ℂ → M} {Q : Set (ℂ × ℂ)}

namespace BlockPiece

variable {k : ℕ} (P : BlockPiece M k)

/-- A piece pulled back through an embedding of a model. -/
def pullback (e : ℂ × ℂ → M) (Q : Set (ℂ × ℂ)) : BlockPiece (ℂ × ℂ) k where
  block := P.block
  handles := P.handles
  map := invFunOn e Q ∘ P.map
  region c := Q ∩ e ⁻¹' P.region c
  room c := interior Q ∩ e ⁻¹' P.room c

variable {P}

/-- A piece in the image of a model pulls back to a piece of the model, with good children. -/
theorem IsExtension.pullback [T2Space M] (hQ : IsCompact Q) (hc : ContinuousOn e Q)
    (hi : InjOn e Q) {v : List Bool} (hv : v ≠ []) {α : ℂ × ℂ → ℂ × ℂ} {V : Set (ℂ × ℂ)}
    (hV : IsOpen V) (hVQ : V ⊆ Q) (hα : MapsTo α (edge (topRadius v)) Q) {𝒰 : Set (Set (ℂ × ℂ))}
    (h : P.IsExtension v (e ∘ α) (e '' V) ((fun U => e '' (U ∩ interior Q)) '' 𝒰)) :
    (P.pullback e Q).IsExtension v α V 𝒰 ∧
      ((∀ c, IsNodeState (topRadius v) (P.attach v c) (P.room c)) →
        ∀ c, roomGood e Q v ((P.pullback e Q).attach v c) ((P.pullback e Q).room c)) ∧
      e '' (P.pullback e Q).lowRoom v = P.lowRoom v := by
  set D := blockDom (cellRadius v) (topRadius v) P.handles.map with hD
  have hVi : V ⊆ interior Q := interior_maximal hVQ hV
  have hlift : ∀ {x}, x ∈ Q → e x ∈ e '' V → x ∈ V := fun {x} hx ⟨y, hy, hyx⟩ =>
    hi (hVQ hy) hx hyx ▸ hy
  have hmem : MapsTo P.map D (e '' Q) := fun z hz => by
    rcases hz.1.1.lt_or_eq with h1 | h1
    · exact image_mono hVQ (h.mapsTo_room ⟨hz, h1⟩)
    · exact h.eqOn_edge ⟨h1, hz.1.2⟩ ▸ mem_image_of_mem e (hα ⟨h1, hz.1.2⟩)
  have hright : ∀ z ∈ D, e (invFunOn e Q (P.map z)) = P.map z := fun z hz =>
    invFunOn_eq (hmem hz)
  have hinQ : ∀ z ∈ D, invFunOn e Q (P.map z) ∈ Q := fun z hz => invFunOn_mem (hmem hz)
  have hchild : ∀ c, ∀ z ∈ edge (topRadius v),
      longMap (cellRadius v) (P.handles.map c) z ∈ D := fun c z hz =>
    P.handles.longMap_mem_blockDom (cellRadius_pos v) (cellRadius_lt_topRadius v).le c hz
  have hroom : ∀ c, e '' (P.pullback e Q).room c = P.room c := fun c => by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := h.region_subset c (h.room_subset c hy)
    exact ⟨x, ⟨hVi hx, hy⟩, rfl⟩
  refine ⟨?_, fun hs c => ⟨?_, fun z hz => ?_, ?_⟩, ?_⟩
  · exact
      { continuousOn := (continuousOn_comp_invFunOn (g := id) hQ Subset.rfl hc hi
          continuousOn_id).comp h.continuousOn hmem
        injOn := fun z hz z' hz' he => h.injOn hz hz' (by
          rw [← hright z hz, ← hright z' hz']
          exact congrArg e he)
        eqOn_edge := fun z hz => by
          show invFunOn e Q (P.map z) = α z
          rw [h.eqOn_edge hz]
          exact hi.leftInvOn_invFunOn (hα hz)
        mapsTo_room := fun z hz => hlift (hinQ z hz.1) ((hright z hz.1).symm ▸ h.mapsTo_room hz)
        isCompact_region := fun c => hQ.of_isClosed_subset
          (hc.preimage_isClosed_of_isClosed hQ.isClosed (h.isCompact_region c).isClosed)
          inter_subset_left
        region_subset := fun c x hx => hlift hx.1 (h.region_subset c hx.2)
        exists_region_subset := fun c => by
          obtain ⟨_, ⟨U, hU, rfl⟩, hsub⟩ := h.exists_region_subset c
          refine ⟨U, hU, fun x hx => ?_⟩
          obtain ⟨y, hy, hyx⟩ := hsub hx.2
          exact hi (interior_subset hy.2) hx.1 hyx ▸ hy.1
        mapsTo_region := fun c z hz =>
          ⟨hinQ _ (hchild c z hz),
            show e (invFunOn e Q (P.attach v c z)) ∈ P.region c from
              (hright _ (hchild c z hz)).symm ▸ h.mapsTo_region c hz⟩
        disjoint_region := fun c d hcd => disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 (h.disjoint_region hcd) hx.2 hx'.2
        isOpen_room := fun c =>
          (hc.mono interior_subset).isOpen_inter_preimage isOpen_interior (h.isOpen_room c)
        room_subset := fun c x hx => ⟨interior_subset hx.1, h.room_subset c hx.2⟩
        disjoint_room := fun c => disjoint_left.2 fun x hx ⟨z, hz, hzx⟩ =>
          disjoint_left.1 (h.disjoint_room c) hx.2 ⟨z, hz, by
            rw [← hzx]
            exact (hright z hz).symm⟩ }
  · exact inter_subset_left.trans interior_subset
  · have ht : edgeTop v = topRadius v := by
      cases v with
      | nil => exact absurd rfl hv
      | cons x u => rfl
    exact hinQ _ (hchild c z (ht ▸ hz))
  · have ht : edgeTop v = topRadius v := by
      cases v with
      | nil => exact absurd rfl hv
      | cons x u => rfl
    rw [ht, hroom c]
    exact (hs c).mono le_rfl fun z hz => hright _ (hchild c z hz)
  · have hlow := blockLow_subset_blockDom (r := cellRadius v) (bottomRadius_lt_topRadius v).le
      P.handles.map
    ext y
    constructor
    · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hn⟩, rfl⟩
      refine ⟨⟨z, hz, (hright z (hlow hz)).symm⟩, fun hy => hn ?_⟩
      obtain ⟨c, hc'⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨c, hinQ z (hlow hz), hc'⟩
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      refine ⟨_, ⟨⟨z, hz, rfl⟩, fun hy => hn ?_⟩, hright z (hlow hz)⟩
      obtain ⟨c, -, hc'⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨c, hright z (hlow hz) ▸ hc'⟩

end BlockPiece

/-- **A node step gives an extension step** in the coordinates of a model embedded in the
interior. -/
theorem isExtensionStep_roomGood [T2Space M] (h : IsNodeStep M) (hQ : IsCompact Q)
    (hc : ContinuousOn e Q) (hi : InjOn e Q) (hint : MapsTo e Q ((𝓡∂ 4).interior M)) :
    IsExtensionStep (roomGood e Q) := by
  have hopen : ∀ {U}, IsOpen U → U ⊆ Q → IsOpen (e '' U) := fun {U} hU hUQ =>
    isOpen_image_of_injOn_halfSpace hU (hc.mono hUQ) (hi.mono hUQ)
  have hpush : ∀ {V : Set (ℂ × ℂ)} {𝒰}, IsOpen V → V ⊆ Q → IsOpenCover V 𝒰 →
      IsOpenCover (e '' V) ((fun U => e '' (U ∩ interior Q)) '' 𝒰) := by
    refine fun {V 𝒰} hV hVQ hcov => ⟨?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact hopen ((hcov.1 U hU).inter isOpen_interior) (inter_subset_right.trans interior_subset)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨U, hU, hxU⟩ := hcov.2 hx
      exact ⟨_, ⟨U, hU, rfl⟩, x, ⟨hxU, interior_maximal hVQ hV hx⟩, rfl⟩
  rintro u α V ⟨hVQ, hα, hs⟩ hV x hv hux k 𝒰 hcov
  have ht := edgeTop_eq hv hux
  obtain ⟨P, hP, hchild, hlow⟩ := h (x :: u) (e ∘ α) (e '' V) (hopen hV hVQ)
    (image_subset_iff.2 fun y hy => hint (hVQ hy)) (ht ▸ hs) k _ (hpush hV hVQ hcov)
  obtain ⟨hP', hgood, hlow'⟩ :=
    hP.pullback hQ hc hi (List.cons_ne_nil x u) hV hVQ (ht ▸ hα)
  refine ⟨P.pullback e Q, hP', hgood hchild, fun hx k' 𝒱 hcov' => ?_⟩
  subst hx
  set L := (P.pullback e Q).lowRoom (true :: u)
  have hL : IsOpen L := hP'.isOpen_lowRoom
  have hLQ : L ⊆ Q := hP'.lowRoom_subset.trans hVQ
  have hle : topRadius (false :: u) ≤ edgeTop u :=
    ht ▸ (topRadius_false_lt_bottomRadius_true u).le.trans (bottomRadius_lt_topRadius _).le
  obtain ⟨P₀, hP₀, hchild₀, -⟩ := h (false :: u) (e ∘ α) (e '' L) (hopen hL hLQ)
    (image_subset_iff.2 fun y hy => hint (hLQ hy))
    (hlow' ▸ hlow _ (topRadius_false_lt_bottomRadius_true u)) k' _ (hpush hL hLQ hcov')
  obtain ⟨hP₀', hgood₀, -⟩ := hP₀.pullback hQ hc hi (List.cons_ne_nil false u) hL hLQ
    (hα.mono_left (edge_mono hle))
  exact ⟨P₀.pullback e Q, hP₀', hgood₀ hchild₀⟩

end DiscEmbedding
