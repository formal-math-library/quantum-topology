/-
Lines and sheets around a point, compared by a germ of homeomorphisms.
-/
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron
import Canon.Models.TetrahedralCone
import Mathlib.Logic.Relation

/-!
# Lines and sheets around a point

Near a point `y` a set is cut into finitely many lines and sheets, each connected in every small
ball, the sheets relatively open, a line having near each of its points only itself and the sheets
incident to it, whose closures contain it.  Some of the lines are marked.  A germ of
homeomorphisms that keeps marked points onto a target in which every line is marked carries the
marked lines one to one onto the lines, and the sheets onto the sheets, two sheets having the same
image exactly when unmarked lines chain them, with incidences kept.

## Main definitions and results

* `Canon.GluingSpines.IsStrata`, `Canon.GluingSpines.IsGerm`: the cut and the germ.
* `Canon.GluingSpines.IsStrata.exists_correspondence`: the comparison.
* `Canon.GluingSpines.exists_isGerm_of_kind`: the germ at a point of a kind.
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon.GluingSpines

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A label that is constant near each point of a preconnected set is constant on it. -/
theorem exists_forall_label {L : Type*} {S : Set E} {Lab : E → L → Prop} (hS : IsPreconnected S)
    (hne : S.Nonempty) (hex : ∀ z ∈ S, ∃ c, Lab z c)
    (huniq : ∀ z ∈ S, ∀ c d, Lab z c → Lab z d → c = d)
    (hloc : ∀ z ∈ S, ∀ c, Lab z c → ∀ᶠ w in 𝓝[S] z, Lab w c) :
    ∃ c, ∀ z ∈ S, Lab z c := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc⟩ := hex x hx
  refine ⟨c, fun z hz ↦ ?_⟩
  refine hS.induction₂ (fun u v ↦ ∀ d, Lab u d ↔ Lab v d) (fun u hu ↦ ?_)
    (fun u v w _ _ _ h h' d ↦ (h d).trans (h' d)) (fun u v _ _ h d ↦ (h d).symm) hx hz c |>.1 hc
  obtain ⟨d, hd⟩ := hex u hu
  filter_upwards [hloc u hu d hd, self_mem_nhdsWithin] with v hv hvS d'
  exact ⟨fun h ↦ huniq u hu d d' hd h ▸ hv, fun h ↦ huniq v hvS d d' hv h ▸ hd⟩

/-- Near the point `y` the set `Q` is cut, inside the open set `U`, into the lines `P` and the
sheets `T` with incidences `I`; the points satisfying `marked` are exactly those of the lines in
`special`. -/
structure IsStrata {β σ : Type*} (Q : Set E) (y : E) (U : Set E) (P : β → Set E) (T : σ → Set E)
    (I : β → σ → Prop) (special : β → Prop) (marked : E → Prop) : Prop where
  /-- The neighbourhood is open. -/
  isOpen : IsOpen U
  /-- The point is in it. -/
  mem : y ∈ Q ∩ U
  /-- The lines and sheets cover. -/
  cover : ∀ x ∈ Q ∩ U, x ≠ y → (∃ b, x ∈ P b) ∨ ∃ t, x ∈ T t
  /-- The lines lie in the set, off the point. -/
  line_subset : ∀ b, P b ⊆ Q \ {y}
  /-- The sheets lie in the set, off the point. -/
  sheet_subset : ∀ t, T t ⊆ Q \ {y}
  /-- A point is on at most one line. -/
  line_inj : ∀ b b' x, x ∈ P b → x ∈ P b' → b = b'
  /-- A point is in at most one sheet. -/
  sheet_inj : ∀ t t' x, x ∈ T t → x ∈ T t' → t = t'
  /-- Lines miss sheets. -/
  line_notMem_sheet : ∀ b t x, x ∈ P b → x ∉ T t
  /-- The lines are connected in the small balls at `y`, and come close to it. -/
  isConnected_line : ∀ b, ∀ r > 0, IsConnected (P b ∩ ball y r)
  /-- The sheets are connected in the small balls at `y`, and come close to it. -/
  isConnected_sheet : ∀ t, ∀ r > 0, IsConnected (T t ∩ ball y r)
  /-- The sheets are relatively open. -/
  sheet_nhds : ∀ t, ∀ x ∈ T t, ∀ᶠ z in 𝓝[Q] x, z ∈ T t
  /-- Near a point of a line there are only the line and the incident sheets. -/
  line_nhds : ∀ b, ∀ x ∈ P b, ∀ᶠ z in 𝓝[Q] x, z ∈ P b ∨ ∃ t, I b t ∧ z ∈ T t
  /-- An incident sheet comes close to every point of the line. -/
  line_closure : ∀ b t, I b t → P b ⊆ closure (T t)
  /-- The marked lines consist of marked points, the others of points without mark. -/
  marked_line : ∀ b, ∀ x ∈ P b, marked x ↔ special b
  /-- The sheets consist of points without mark. -/
  not_marked_sheet : ∀ t, ∀ x ∈ T t, ¬ marked x

/-- A homeomorphism of neighbourhoods of `y` in `Q` and `y'` in `Q'`, with its inverse, that
keeps marked points. -/
structure IsGerm (Q : Set E) (y : E) (U : Set E) (Q' : Set F) (y' : F) (U' : Set F)
    (marked : E → Prop) (marked' : F → Prop) (φ : E → F) (ψ : F → E) : Prop where
  /-- The neighbourhood in the source is open. -/
  isOpen : IsOpen U
  /-- The neighbourhood in the target is open. -/
  isOpen' : IsOpen U'
  /-- The point. -/
  mem : y ∈ Q ∩ U
  /-- The map. -/
  mapsTo : MapsTo φ (Q ∩ U) (Q' ∩ U')
  /-- The inverse map. -/
  mapsTo' : MapsTo ψ (Q' ∩ U') (Q ∩ U)
  /-- The inverse undoes the map. -/
  left_inv : ∀ x ∈ Q ∩ U, ψ (φ x) = x
  /-- The map undoes the inverse. -/
  right_inv : ∀ z ∈ Q' ∩ U', φ (ψ z) = z
  /-- The map is continuous. -/
  continuousOn : ContinuousOn φ (Q ∩ U)
  /-- The inverse is continuous. -/
  continuousOn' : ContinuousOn ψ (Q' ∩ U')
  /-- The point goes to the point. -/
  map_self : φ y = y'
  /-- Marks are kept. -/
  marked_iff : ∀ x ∈ Q ∩ U, marked x ↔ marked' (φ x)

namespace IsGerm

variable {Q : Set E} {y : E} {U : Set E} {Q' : Set F} {y' : F} {U' : Set F} {marked : E → Prop}
  {marked' : F → Prop} {φ : E → F} {ψ : F → E}

/-- The germ backwards. -/
theorem symm (h : IsGerm Q y U Q' y' U' marked marked' φ ψ) :
    IsGerm Q' y' U' Q y U marked' marked ψ φ where
  isOpen := h.isOpen'
  isOpen' := h.isOpen
  mem := h.map_self ▸ h.mapsTo h.mem
  mapsTo := h.mapsTo'
  mapsTo' := h.mapsTo
  left_inv := h.right_inv
  right_inv := h.left_inv
  continuousOn := h.continuousOn'
  continuousOn' := h.continuousOn
  map_self := h.map_self ▸ h.left_inv y h.mem
  marked_iff z hz := by
    have := h.marked_iff _ (h.mapsTo' hz)
    rw [h.right_inv z hz] at this
    exact this.symm

/-- Small balls at the point land in given neighbourhoods of its image. -/
theorem exists_ball (h : IsGerm Q y U Q' y' U' marked marked' φ ψ) {W : Set F} (hW : W ∈ 𝓝 y') :
    ∃ r > 0, ∀ x ∈ Q ∩ ball y r, x ∈ Q ∩ U ∧ φ x ∈ Q' ∩ U' ∧ φ x ∈ W := by
  have h1 : ∀ᶠ x in 𝓝 y, x ∈ U := h.isOpen.mem_nhds h.mem.2
  have h2 : ∀ᶠ x in 𝓝[Q] y, φ x ∈ W := by
    have := h.continuousOn y h.mem (h.map_self ▸ hW)
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds h.mem.2))] at this
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h2.and (mem_nhdsWithin_of_mem_nhds h1))
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨hxW, hxU⟩ := hball ⟨hx.2, hx.1⟩
  exact ⟨⟨hx.1, hxU⟩, h.mapsTo ⟨hx.1, hxU⟩, hxW⟩

/-- What holds near the image of a point holds near the point at the images. -/
theorem eventually_map (h : IsGerm Q y U Q' y' U' marked marked' φ ψ) {x : E} (hx : x ∈ Q ∩ U)
    {p : F → Prop} (hp : ∀ᶠ z in 𝓝[Q'] φ x, p z) :
    ∀ᶠ w in 𝓝[Q] x, w ∈ Q ∩ U ∧ p (φ w) := by
  have e : 𝓝[Q ∩ U] x = 𝓝[Q] x :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hx.2))
  have ht : Tendsto φ (𝓝[Q ∩ U] x) (𝓝[Q'] φ x) :=
    tendsto_nhdsWithin_iff.2 ⟨h.continuousOn x hx,
      eventually_nhdsWithin_of_forall fun w hw ↦ (h.mapsTo hw).1⟩
  rw [← e]
  have hself : ∀ᶠ w in 𝓝[Q ∩ U] x, w ∈ Q ∩ U := self_mem_nhdsWithin
  exact hself.and (ht.eventually hp)

end IsGerm

namespace IsStrata

variable {Q : Set E} {y : E} {U : Set E} {Q' : Set F} {y' : F} {U' : Set F} {β σ β' σ' : Type*}
  {P : β → Set E} {T : σ → Set E} {I : β → σ → Prop} {special : β → Prop} {marked : E → Prop}
  {P' : β' → Set F} {T' : σ' → Set F} {I' : β' → σ' → Prop} {marked' : F → Prop} {V : Set E}
  {V' : Set F} {φ : E → F} {ψ : F → E}

/-- Two sheets along one unmarked line. -/
def PlainAdj (I : β → σ → Prop) (special : β → Prop) (t t' : σ) : Prop :=
  ∃ b, ¬ special b ∧ I b t ∧ I b t'

/-- The marked points near the point of a germ go to lines. -/
theorem exists_line_map (hg : IsGerm Q y V Q' y' V' marked marked' φ ψ)
    (h' : IsStrata Q' y' U' P' T' I' (fun _ ↦ True) marked') {x : E} (hx : x ∈ Q ∩ V)
    (hne : x ≠ y) (hU : φ x ∈ U') (hm : marked x) : ∃ b', φ x ∈ P' b' := by
  have hne' : φ x ≠ y' := fun e ↦ hne (by
    rw [← hg.left_inv x hx, e, ← hg.map_self, hg.left_inv y hg.mem])
  exact (h'.cover _ ⟨(hg.mapsTo hx).1, hU⟩ hne').resolve_right fun ⟨k, hk⟩ ↦
    h'.not_marked_sheet k _ hk ((hg.marked_iff x hx).1 hm)

/-- The points without mark near the point of a germ go to sheets. -/
theorem exists_sheet_map (hg : IsGerm Q y V Q' y' V' marked marked' φ ψ)
    (h' : IsStrata Q' y' U' P' T' I' (fun _ ↦ True) marked') {x : E} (hx : x ∈ Q ∩ V)
    (hne : x ≠ y) (hU : φ x ∈ U') (hm : ¬ marked x) : ∃ k, φ x ∈ T' k := by
  have hne' : φ x ≠ y' := fun e ↦ hne (by
    rw [← hg.left_inv x hx, e, ← hg.map_self, hg.left_inv y hg.mem])
  exact (h'.cover _ ⟨(hg.mapsTo hx).1, hU⟩ hne').resolve_left fun ⟨b, hb⟩ ↦
    hm ((hg.marked_iff x hx).2 ((h'.marked_line b _ hb).2 trivial))

/-- Each marked line goes, near the point, into one line. -/
theorem exists_line_of_line (h : IsStrata Q y U P T I special marked)
    (h' : IsStrata Q' y' U' P' T' I' (fun _ ↦ True) marked')
    (hg : IsGerm Q y V Q' y' V' marked marked' φ ψ) {b : β} (hb : special b) {r : ℝ} (hr : 0 < r)
    (hin : ∀ x ∈ Q ∩ ball y r, x ∈ Q ∩ V ∧ φ x ∈ Q' ∩ V' ∧ φ x ∈ U') :
    ∃ b', ∀ x ∈ P b ∩ ball y r, φ x ∈ P' b' := by
  refine exists_forall_label (Lab := fun x b' ↦ φ x ∈ P' b')
    (h.isConnected_line b r hr).isPreconnected (h.isConnected_line b r hr).nonempty
    (fun x hx ↦ ?_) (fun x _ c d hc hd ↦ h'.line_inj c d _ hc hd) fun x hx c hc ↦ ?_
  · obtain ⟨hxV, -, hxU⟩ := hin x ⟨(h.line_subset b hx.1).1, hx.2⟩
    exact exists_line_map hg h' hxV (h.line_subset b hx.1).2 hxU ((h.marked_line b x hx.1).2 hb)
  · have hxV := (hin x ⟨(h.line_subset b hx.1).1, hx.2⟩).1
    have key := hg.eventually_map hxV (h'.line_nhds c _ hc)
    filter_upwards [key.filter_mono (nhdsWithin_mono x fun w hw ↦ (h.line_subset b hw.1).1),
      self_mem_nhdsWithin] with w hw hwS
    exact hw.2.resolve_right fun ⟨k, _, hk⟩ ↦
      h'.not_marked_sheet k _ hk ((hg.marked_iff w hw.1).1 ((h.marked_line b w hwS.1).2 hb))

/-- Each sheet goes, near the point, into one sheet. -/
theorem exists_sheet_of_sheet (h : IsStrata Q y U P T I special marked)
    (h' : IsStrata Q' y' U' P' T' I' (fun _ ↦ True) marked')
    (hg : IsGerm Q y V Q' y' V' marked marked' φ ψ) (t : σ) {r : ℝ} (hr : 0 < r)
    (hin : ∀ x ∈ Q ∩ ball y r, x ∈ Q ∩ V ∧ φ x ∈ Q' ∩ V' ∧ φ x ∈ U') :
    ∃ k, ∀ x ∈ T t ∩ ball y r, φ x ∈ T' k := by
  refine exists_forall_label (Lab := fun x k ↦ φ x ∈ T' k)
    (h.isConnected_sheet t r hr).isPreconnected (h.isConnected_sheet t r hr).nonempty
    (fun x hx ↦ ?_) (fun x _ c d hc hd ↦ h'.sheet_inj c d _ hc hd) fun x hx c hc ↦ ?_
  · obtain ⟨hxV, -, hxU⟩ := hin x ⟨(h.sheet_subset t hx.1).1, hx.2⟩
    exact exists_sheet_map hg h' hxV (h.sheet_subset t hx.1).2 hxU (h.not_marked_sheet t x hx.1)
  · have hxV := (hin x ⟨(h.sheet_subset t hx.1).1, hx.2⟩).1
    filter_upwards [(hg.eventually_map hxV (h'.sheet_nhds c _ hc)).filter_mono
      (nhdsWithin_mono x fun w hw ↦ (h.sheet_subset t hw.1).1)] with w hw using hw.2

/-- A germ onto strata without unmarked lines matches the marked lines with the lines and the
classes of sheets chained by unmarked lines with the sheets, keeping incidence. -/
theorem exists_correspondence (h : IsStrata Q y U P T I special marked)
    (hplain : ∀ b, ¬ special b → ∃ t, I b t)
    (h' : IsStrata Q' y' U' P' T' I' (fun _ ↦ True) marked')
    (hg : IsGerm Q y V Q' y' V' marked marked' φ ψ) :
    ∃ (g : {b // special b} ≃ β') (f : σ → σ'), Function.Surjective f ∧
      (∀ t t', f t = f t' ↔ Relation.ReflTransGen (PlainAdj I special) t t') ∧
      ∀ b k, I' (g b) k ↔ ∃ t, I b.1 t ∧ f t = k := by
  obtain ⟨r, hr, hin⟩ := hg.exists_ball (h'.isOpen.mem_nhds h'.mem.2)
  obtain ⟨s, hs, hin'⟩ := hg.symm.exists_ball
    (inter_mem (ball_mem_nhds y hr) (h.isOpen.mem_nhds h.mem.2))
  obtain ⟨r', hr', hsmall⟩ := hg.exists_ball (ball_mem_nhds y' hs)
  set r₀ := min r r'
  have hr₀ : 0 < r₀ := lt_min hr hr'
  have hin₀ : ∀ x ∈ Q ∩ ball y r₀, x ∈ Q ∩ V ∧ φ x ∈ Q' ∩ V' ∧ φ x ∈ U' := fun x hx ↦
    hin x ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩
  -- the lines
  choose g hgmem using fun b : {b // special b} ↦ exists_line_of_line h h' hg b.2 hr hin
  have hline' : ∀ b', ∃ b : {b // special b}, ∀ z ∈ P' b' ∩ ball y' s, ψ z ∈ P b.1 := by
    intro b'
    refine exists_forall_label (Lab := fun z (b : {b // special b}) ↦ ψ z ∈ P b.1)
      (h'.isConnected_line b' s hs).isPreconnected (h'.isConnected_line b' s hs).nonempty
      (fun z hz ↦ ?_) (fun z _ c d hc hd ↦ Subtype.ext (h.line_inj _ _ _ hc hd))
      fun z hz c hc ↦ ?_
    · obtain ⟨hzV, hψV, -, hψU⟩ := hin' z ⟨(h'.line_subset b' hz.1).1, hz.2⟩
      have hne : ψ z ≠ y := fun e ↦ (h'.line_subset b' hz.1).2
        (show z = y' by rw [← hg.right_inv z hzV, e, hg.map_self])
      have hm : marked (ψ z) :=
        (hg.symm.marked_iff z hzV).1 ((h'.marked_line b' z hz.1).2 trivial)
      rcases h.cover _ ⟨hψV.1, hψU⟩ hne with ⟨b, hb⟩ | ⟨t, ht⟩
      · exact ⟨⟨b, (h.marked_line b _ hb).1 hm⟩, hb⟩
      · exact absurd hm (h.not_marked_sheet t _ ht)
    · have hzV := (hin' z ⟨(h'.line_subset b' hz.1).1, hz.2⟩).1
      filter_upwards [(hg.symm.eventually_map hzV (h.line_nhds c.1 _ hc)).filter_mono
        (nhdsWithin_mono z fun w hw ↦ (h'.line_subset b' hw.1).1), self_mem_nhdsWithin] with
        w hw hwS
      exact hw.2.resolve_right fun ⟨t, _, ht⟩ ↦ h.not_marked_sheet t _ ht
        ((hg.symm.marked_iff w hw.1).1 ((h'.marked_line b' w hwS.1).2 trivial))
  choose gi hgimem using hline'
  let e : {b // special b} ≃ β' :=
    { toFun := g
      invFun := gi
      left_inv := fun b ↦ by
        obtain ⟨x, hx⟩ := (h.isConnected_line b.1 r₀ hr₀).nonempty
        have hxQ := (h.line_subset b.1 hx.1).1
        have h1 : φ x ∈ P' (g b) :=
          hgmem b x ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩
        have h2 := hgimem (g b) (φ x)
          ⟨h1, (hsmall x ⟨hxQ, ball_subset_ball (min_le_right _ _) hx.2⟩).2.2⟩
        rw [hg.left_inv x (hin₀ x ⟨hxQ, hx.2⟩).1] at h2
        exact Subtype.ext (h.line_inj _ _ _ h2 hx.1)
      right_inv := fun b' ↦ by
        obtain ⟨z, hz⟩ := (h'.isConnected_line b' s hs).nonempty
        obtain ⟨hzV, hψV, hψr, -⟩ := hin' z ⟨(h'.line_subset b' hz.1).1, hz.2⟩
        have := hgmem (gi b') (ψ z) ⟨hgimem b' z hz, hψr⟩
        rw [hg.right_inv z hzV] at this
        exact h'.line_inj _ _ _ this hz.1 }
  -- the sheets
  choose f hfmem using fun t ↦ exists_sheet_of_sheet h h' hg t hr hin
  have hinc : ∀ b x, x ∈ P b → x ∈ ball y r → ∀ t, I b t →
      (∀ b', φ x ∈ P' b' → I' b' (f t)) ∧ ∀ k, φ x ∈ T' k → f t = k := by
    intro b x hxb hxr t ht
    have hxV := (hin x ⟨(h.line_subset b hxb).1, hxr⟩).1
    have hfreq : ∃ᶠ z in 𝓝[Q] x, z ∈ T t ∩ ball y r := by
      rw [frequently_nhdsWithin_iff]
      refine (mem_closure_iff_frequently.1 (h.line_closure b t ht hxb)).and_eventually
        (isOpen_ball.mem_nhds hxr) |>.mono fun z hz ↦ ⟨⟨hz.1, hz.2⟩, (h.sheet_subset t hz.1).1⟩
    refine ⟨fun b' hb' ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨z, hzT, -, hz⟩ :=
        (hfreq.and_eventually (hg.eventually_map hxV (h'.line_nhds b' _ hb'))).exists
      rcases hz with hz | ⟨k, hk, hz⟩
      · exact absurd (hfmem t z hzT) (h'.line_notMem_sheet b' _ _ hz)
      · exact h'.sheet_inj _ _ _ (hfmem t z hzT) hz ▸ hk
    · obtain ⟨z, hzT, -, hz⟩ :=
        (hfreq.and_eventually (hg.eventually_map hxV (h'.sheet_nhds k _ hk))).exists
      exact h'.sheet_inj _ _ _ (hfmem t z hzT) hz
  have hadj : ∀ t t', PlainAdj I special t t' → f t = f t' := by
    rintro t t' ⟨b, hb, ht, ht'⟩
    obtain ⟨x, hx⟩ := (h.isConnected_line b r hr).nonempty
    obtain ⟨hxV, -, hxU⟩ := hin x ⟨(h.line_subset b hx.1).1, hx.2⟩
    obtain ⟨k, hk⟩ := exists_sheet_map hg h' hxV (h.line_subset b hx.1).2 hxU
      fun hm ↦ hb ((h.marked_line b x hx.1).1 hm)
    rw [(hinc b x hx.1 hx.2 t ht).2 k hk, (hinc b x hx.1 hx.2 t' ht').2 k hk]
  let R : σ → σ → Prop := Relation.ReflTransGen (PlainAdj I special)
  have hRsymm : ∀ t t', R t t' → R t' t := fun t t' ht ↦ by
    induction ht with
    | refl => exact .refl
    | tail _ hab ih =>
      obtain ⟨b, hb, h1, h2⟩ := hab
      exact (Relation.ReflTransGen.single ⟨b, hb, h2, h1⟩).trans ih
  have hR : ∀ t t', R t t' → f t = f t' := fun t t' ht ↦ by
    induction ht with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hadj _ _ hab)
  let S : Setoid σ := ⟨R, ⟨fun _ ↦ .refl, fun ha ↦ hRsymm _ _ ha, fun ha hb ↦ ha.trans hb⟩⟩
  -- the classes of the sheets that a sheet of the target comes from
  let Lab : F → Quotient S → Prop := fun z c ↦ ∃ t, ⟦t⟧ = c ∧
    (ψ z ∈ T t ∨ ∃ b, ¬ special b ∧ ψ z ∈ P b ∧ I b t)
  have hclass : ∀ k, ∃ c, ∀ z ∈ T' k ∩ ball y' s, Lab z c := by
    intro k
    refine exists_forall_label (Lab := Lab) (h'.isConnected_sheet k s hs).isPreconnected
      (h'.isConnected_sheet k s hs).nonempty (fun z hz ↦ ?_) (fun z _ c d hc hd ↦ ?_)
      fun z hz c hc ↦ ?_
    · obtain ⟨hzV, hψV, -, hψU⟩ := hin' z ⟨(h'.sheet_subset k hz.1).1, hz.2⟩
      have hne : ψ z ≠ y := fun e ↦ (h'.sheet_subset k hz.1).2
        (show z = y' by rw [← hg.right_inv z hzV, e, hg.map_self])
      rcases h.cover _ ⟨hψV.1, hψU⟩ hne with ⟨b, hb⟩ | ⟨t, ht⟩
      · have hsp : ¬ special b := fun hsp ↦ h'.not_marked_sheet k z hz.1
          ((hg.symm.marked_iff z hzV).2 ((h.marked_line b _ hb).2 hsp))
        obtain ⟨t, ht⟩ := hplain b hsp
        exact ⟨_, t, rfl, Or.inr ⟨b, hsp, hb, ht⟩⟩
      · exact ⟨_, t, rfl, Or.inl ht⟩
    · obtain ⟨t, rfl, ht⟩ := hc
      obtain ⟨t', rfl, ht'⟩ := hd
      rcases ht with ht | ⟨b, hb, hzb, ht⟩ <;> rcases ht' with ht' | ⟨b', hb', hzb', ht'⟩
      · rw [h.sheet_inj _ _ _ ht ht']
      · exact absurd ht (h.line_notMem_sheet _ _ _ hzb')
      · exact absurd ht' (h.line_notMem_sheet _ _ _ hzb)
      · cases h.line_inj _ _ _ hzb hzb'
        exact Quotient.sound (Relation.ReflTransGen.single ⟨b, hb, ht, ht'⟩)
    · have hzV := (hin' z ⟨(h'.sheet_subset k hz.1).1, hz.2⟩).1
      have hsub : T' k ∩ ball y' s ⊆ Q' := fun w hw ↦ (h'.sheet_subset k hw.1).1
      obtain ⟨t, rfl, ht⟩ := hc
      rcases ht with ht | ⟨b, hb, hzb, hbt⟩
      · filter_upwards [(hg.symm.eventually_map hzV (h.sheet_nhds t _ ht)).filter_mono
          (nhdsWithin_mono z hsub)] with w hw using ⟨t, rfl, Or.inl hw.2⟩
      · filter_upwards [(hg.symm.eventually_map hzV (h.line_nhds b _ hzb)).filter_mono
          (nhdsWithin_mono z hsub)] with w hw
        rcases hw.2 with hw | ⟨t', ht', hw⟩
        · exact ⟨t, rfl, Or.inr ⟨b, hb, hw, hbt⟩⟩
        · exact ⟨t', Quotient.sound (Relation.ReflTransGen.single ⟨b, hb, ht', hbt⟩), Or.inl hw⟩
  choose τ hτ using hclass
  have hτf : ∀ t, τ (f t) = ⟦t⟧ := fun t ↦ by
    obtain ⟨x, hx⟩ := (h.isConnected_sheet t r₀ hr₀).nonempty
    have hxQ := (h.sheet_subset t hx.1).1
    obtain ⟨t', ht', hc⟩ := hτ (f t) (φ x)
      ⟨hfmem t x ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩,
        (hsmall x ⟨hxQ, ball_subset_ball (min_le_right _ _) hx.2⟩).2.2⟩
    rw [hg.left_inv x (hin₀ x ⟨hxQ, hx.2⟩).1] at hc
    rcases hc with hc | ⟨b, -, hb, -⟩
    · rw [← ht', h.sheet_inj _ _ _ hc hx.1]
    · exact absurd hx.1 (h.line_notMem_sheet _ _ _ hb)
  refine ⟨e, f, fun k ↦ ?_, fun t t' ↦ ⟨fun he ↦ Quotient.exact (s := S)
    (by rw [← hτf, ← hτf, he]), hR t t'⟩, fun b k ↦ ⟨fun hk ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (h'.isConnected_sheet k s hs).nonempty
    obtain ⟨hzV, hψV, hψr, -⟩ := hin' z ⟨(h'.sheet_subset k hz.1).1, hz.2⟩
    obtain ⟨t, -, hc⟩ := hτ k z hz
    refine ⟨t, ?_⟩
    rcases hc with hc | ⟨b, -, hb, hbt⟩
    · have := hfmem t (ψ z) ⟨hc, hψr⟩
      rw [hg.right_inv z hzV] at this
      exact h'.sheet_inj _ _ _ this hz.1
    · exact (hinc b (ψ z) hb hψr t hbt).2 k (by rw [hg.right_inv z hzV]; exact hz.1)
  · obtain ⟨x, hx⟩ := (h.isConnected_line b.1 r₀ hr₀).nonempty
    have hxQ := (h.line_subset b.1 hx.1).1
    obtain ⟨hxV, hφV, -⟩ := hin₀ x ⟨hxQ, hx.2⟩
    have hφs := (hsmall x ⟨hxQ, ball_subset_ball (min_le_right _ _) hx.2⟩).2.2
    have hfreq : ∃ᶠ z in 𝓝[Q'] φ x, z ∈ T' k ∩ ball y' s := by
      rw [frequently_nhdsWithin_iff]
      refine (mem_closure_iff_frequently.1 (h'.line_closure _ k hk
        (hgmem b x ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩))).and_eventually
        (isOpen_ball.mem_nhds hφs) |>.mono fun z hz ↦ ⟨⟨hz.1, hz.2⟩, (h'.sheet_subset k hz.1).1⟩
    have hnear : ∀ᶠ z in 𝓝[Q'] φ x, z ∈ Q' ∩ V' ∧
        (ψ z ∈ P b.1 ∨ ∃ t, I b.1 t ∧ ψ z ∈ T t) :=
      hg.symm.eventually_map hφV (p := fun w ↦ w ∈ P b.1 ∨ ∃ t, I b.1 t ∧ w ∈ T t)
        (by rw [hg.left_inv x hxV]; exact h.line_nhds b.1 x hx.1)
    obtain ⟨z, hzT, hzV, hz⟩ := (hfreq.and_eventually hnear).exists
    obtain ⟨-, -, hψr, -⟩ := hin' z ⟨hzV.1, hzT.2⟩
    rcases hz with hz | ⟨t, ht, hz⟩
    · exact absurd ((hg.symm.marked_iff z hzV).2 ((h.marked_line b.1 _ hz).2 b.2))
        (h'.not_marked_sheet k z hzT.1)
    · refine ⟨t, ht, ?_⟩
      have := hfmem t (ψ z) ⟨hz, hψr⟩
      rw [hg.right_inv z hzV] at this
      exact h'.sheet_inj _ _ _ this hzT.1
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨x, hx⟩ := (h.isConnected_line b.1 r hr).nonempty
    exact (hinc b.1 x hx.1 hx.2 t ht).1 _ (hgmem b x hx)

end IsStrata

open SpinePointKinds

/-- The points of a set which are not of the disc kind in it. -/
def notDiscIn (Q : Set E) (x : E) : Prop :=
  ∃ hx : x ∈ Q, ¬ IsSpinePointOfKind Q SpineModel.disc ⟨x, hx⟩

/-- A point of a kind has a germ onto the cone behind the model which keeps the kinds. -/
theorem exists_isGerm_of_kind {Q : Set E} {m C : Set (Fin 3 → ℝ)} (hm : IsConeModel m)
    (h : m = C ∩ closedBall 0 1) {y : Q} (hy : IsSpinePointOfKind Q m y) :
    ∃ U U' φ ψ, IsGerm Q (y : E) U C 0 U' (notDiscIn Q) (notDiscIn C) φ ψ := by
  obtain ⟨O, e, c, hO, he, hc, rfl⟩ := exists_local hm h hy
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 he.isOpen_range
  obtain ⟨U', hU', hUO⟩ := isOpen_induced_iff.1 hO
  have hmemU : ∀ x (hx : x ∈ Q), x ∈ U ↔ ∃ o, e o = ⟨x, hx⟩ := fun x hx ↦ by
    have : (⟨x, hx⟩ : Q) ∈ Subtype.val ⁻¹' U ↔ (⟨x, hx⟩ : Q) ∈ range e := by rw [hUe]
    exact this
  have hmemU' : ∀ z (hz : z ∈ C), z ∈ U' ↔ (⟨z, hz⟩ : C) ∈ O := fun z hz ↦ by
    have : (⟨z, hz⟩ : C) ∈ Subtype.val ⁻¹' U' ↔ (⟨z, hz⟩ : C) ∈ O := by rw [hUO]
    exact this
  let φ : E → Fin 3 → ℝ := Function.extend (fun o ↦ ((e o : Q) : E)) (fun o ↦ o.1.1) fun _ ↦ 0
  let ψ : (Fin 3 → ℝ) → E :=
    Function.extend (fun o : O ↦ o.1.1) (fun o ↦ ((e o : Q) : E)) fun _ ↦ (e c : E)
  have hinj : Function.Injective fun o ↦ ((e o : Q) : E) :=
    Subtype.val_injective.comp he.injective
  have hinj' : Function.Injective fun o : O ↦ o.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  have hφ : ∀ o, φ (e o) = o.1.1 := fun o ↦ hinj.extend_apply _ _ o
  have hψ : ∀ o : O, ψ o.1.1 = (e o : E) := fun o ↦ hinj'.extend_apply _ _ o
  have hdom : ∀ x ∈ Q ∩ U, ∃ o, ((e o : Q) : E) = x := fun x hx ↦
    ((hmemU x hx.1).1 hx.2).imp fun o ho ↦ congrArg Subtype.val ho
  have hcod : ∀ z ∈ C ∩ U', ∃ o : O, o.1.1 = z := fun z hz ↦
    ⟨⟨⟨z, hz.1⟩, (hmemU' z hz.1).1 hz.2⟩, rfl⟩
  have hin : ∀ o, ((e o : Q) : E) ∈ Q ∩ U := fun o ↦
    ⟨(e o).2, (hmemU _ (e o).2).2 ⟨o, rfl⟩⟩
  have hin' : ∀ o : O, o.1.1 ∈ C ∩ U' := fun o ↦ ⟨o.1.2, (hmemU' _ o.1.2).2 o.2⟩
  refine ⟨U, U', φ, ψ, hU, hU', hin c, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hφ]; exact hc, ?_⟩
  · intro x hx
    obtain ⟨o, rfl⟩ := hdom x hx
    rw [hφ]
    exact hin' o
  · intro z hz
    obtain ⟨o, rfl⟩ := hcod z hz
    rw [hψ]
    exact hin o
  · intro x hx
    obtain ⟨o, rfl⟩ := hdom x hx
    rw [hφ, hψ]
  · intro z hz
    obtain ⟨o, rfl⟩ := hcod z hz
    rw [hψ, hφ]
  · let q : ↥(Q ∩ U) → range e := fun x ↦
      ⟨⟨x.1, x.2.1⟩, ((hmemU x.1 x.2.1).1 x.2.2 : _)⟩
    rw [continuousOn_iff_continuous_domRestrict,
      show (Q ∩ U).domRestrict φ = fun x ↦ (he.isEmbedding.toHomeomorph.symm (q x)).1.1 from
      funext fun x ↦ by
        obtain ⟨o, ho⟩ := hdom x.1 x.2
        have : he.isEmbedding.toHomeomorph.symm (q x) = o :=
          he.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext (Subtype.ext ho.symm))
        rw [this]
        exact (congrArg φ ho.symm).trans (hφ o)]
    exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (he.isEmbedding.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _)))
  · let q : ↥(C ∩ U') → O := fun z ↦ ⟨⟨z.1, z.2.1⟩, (hmemU' z.1 z.2.1).1 z.2.2⟩
    rw [continuousOn_iff_continuous_domRestrict,
      show (C ∩ U').domRestrict ψ = fun z ↦ ((e (q z) : Q) : E) from
      funext fun z ↦ hψ (q z)]
    exact continuous_subtype_val.comp (he.continuous.comp
      (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _))
  · intro x hx
    obtain ⟨o, rfl⟩ := hdom x hx
    have : IsSpinePointOfKind Q SpineModel.disc (e o) ↔ IsSpinePointOfKind C SpineModel.disc o.1 :=
      (kind_openEmbedding_iff he isConeModel_disc o).trans
        (kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal isConeModel_disc o).symm
    rw [hφ]
    exact ⟨fun ⟨_, hd⟩ ↦ ⟨o.1.2, fun h' ↦ hd (this.2 h')⟩,
      fun ⟨_, hd⟩ ↦ ⟨(e o).2, fun h' ↦ hd (this.1 h')⟩⟩

end Canon.GluingSpines
