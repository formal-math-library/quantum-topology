import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabRow
import Canon.Lemmas.Tangle.MarkSum

/-!
# The place of a point of a tangle on its level

The place of the point of a component at a parameter is the number of points of the tangle on its
left on the same level. For a tangle with arcs and closed curves, it is constant along the regular
levels; at the left and at the right of a node it follows the vertical strands, and at a node it
follows the piece of the node.

## Main definitions

* `FiniteTypeFoundations.DrawnTangle.place`: the place of a point.

## Main results

* `FiniteTypeFoundations.DrawnTangle.eventually_place`: places along a regular level.
* `FiniteTypeFoundations.DrawnTangle.eventually_place_right`: places at the right of a node.
* `FiniteTypeFoundations.DrawnTangle.eventually_place_node`: places over a node.
-/

noncomputable section

namespace FiniteTypeFoundations.DrawnTangle

open Set Filter TangleB
open Autonomous.WordCat (Slab Gen)
open scoped Topology ContDiff

variable {a c : ℕ} {T : TangleB a c} {κ : Fin a ⊕ Fin c} {t : ℝ}

/-- The number of points of the tangle on the left of the point of the component `κ` at the
parameter `t`, on its level. -/
def place (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) : ℕ :=
  (T.levelJets 0 (T.comp κ t).1 (T.comp κ t).2.2).ncard

theorem place_eq_ncard_carrier (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    place T κ t =
      {q ∈ T.carrier | q.2.2 = (T.comp κ t).2.2 ∧ q.1 < (T.comp κ t).1}.ncard := by
  have he : {q ∈ T.carrier | q.2.2 = (T.comp κ t).2.2 ∧ q.1 < (T.comp κ t).1} =
      Prod.fst '' T.levelJets 0 (T.comp κ t).1 (T.comp κ t).2.2 := by
    ext q
    rw [carrier_eq_image_jets]
    exact ⟨fun ⟨⟨j, hj, e⟩, hz, hx⟩ => ⟨j, ⟨hj, (congrArg (fun p => p.2.2) e).trans hz,
      (T.fst_mem_Ioo_of_mem_jets hj).1, (congrArg Prod.fst e).trans_lt hx⟩, e⟩,
      fun ⟨j, ⟨hj, hz, _, hx⟩, e⟩ => e ▸ ⟨⟨j, hj, rfl⟩, hz, hx⟩⟩
  rw [place, he, InjOn.ncard_image fun j hj j' hj' e => T.jets_ext hj.1 hj'.1 e]

/-- The points at the interior parameters lie in the open box. -/
theorem height_mem_Ioo (ht : t ∈ interior (familyDomain (a := a) (c := c) κ)) :
    0 < (T.comp κ t).2.2 ∧ (T.comp κ t).2.2 < T.height := by
  rcases κ with i | j
  · have h : interior (familyDomain (a := a) (c := c) (Sum.inl i)) = Ioo 0 1 := interior_Icc
    exact (T.arc_mem_openBox i t (h ▸ ht)).2.2.2.2
  · exact (T.circle_mem_openBox j t).2.2.2.2

/-- The jet at a parameter lies on its level between the walls. -/
theorem jet_mem_levelJets (ht : t ∈ familyDomain (a := a) (c := c) κ) :
    (T.comp κ t, deriv (T.comp κ) t) ∈ T.levelJets 0 T.width (T.comp κ t).2.2 :=
  ⟨T.comp_mem_jets κ ht, rfl, T.fst_mem_Ioo_of_mem_jets (T.comp_mem_jets κ ht)⟩

/-- Near a parameter of a component the jets lie inside the box, between two abscissas around the
point. -/
theorem eventually_jet_within {u v : ℝ}
    (hu : u < (T.comp κ t).1) (hv : (T.comp κ t).1 < v) :
    ∀ᶠ τ in 𝓝[familyDomain (a := a) (c := c) κ] t,
      (T.comp κ τ, deriv (T.comp κ) τ) ∈ T.levelJets u v (T.comp κ τ).2.2 ∧
      (T.comp κ τ).2.2 ∈ Icc 0 T.height := by
  filter_upwards [self_mem_nhdsWithin,
    (T.eventually_comp_fst_mem_Ioo κ hu hv).filter_mono nhdsWithin_le_nhds] with τ hτ hx
  exact ⟨⟨T.comp_mem_jets κ hτ, rfl, hx⟩, 
    T.snd_snd_mem_Icc_of_mem_carrier (T.carrier_eq_image_jets ▸ mem_image_of_mem Prod.fst
      (T.comp_mem_jets κ hτ))⟩

/-- Near an interior parameter the jets lie inside the box, between two abscissas around the
point. -/
theorem eventually_jet (ht : t ∈ interior (familyDomain (a := a) (c := c) κ)) {u v : ℝ}
    (hu : u < (T.comp κ t).1) (hv : (T.comp κ t).1 < v) :
    ∀ᶠ τ in 𝓝 t, (T.comp κ τ, deriv (T.comp κ) τ) ∈ T.levelJets u v (T.comp κ τ).2.2 ∧
      (T.comp κ τ).2.2 ∈ Icc 0 T.height := by
  have h := eventually_jet_within (T := T) (κ := κ) hu hv
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 ht)] at h

/-- The points on the left in two windows side by side add up. -/
theorem place_eq_add {u w : ℝ} {l l' : List Bool} (h : T.IsLevelWord 0 u (T.comp κ t).2.2 l)
    (h' : T.IsStrandWord u w (T.comp κ t).2.2 l') (hu : 0 ≤ u) (hx : u < (T.comp κ t).1)
    (hw : (T.comp κ t).1 ≤ w) :
    place T κ t = l.length + (T.levelJets u (T.comp κ t).1 (T.comp κ t).2.2).ncard := by
  have hc : ∀ j ∈ T.jets, j.1.2.2 = (T.comp κ t).2.2 → j.1.1 ≠ u := fun j hj hjz =>
    (h.1 j hj hjz).2
  rw [place, ncard_levelJets_split hu hx.le hc, h.2.ncard_levelJets]
  rw [levelJets_eq_union hu hx.le hc]
  exact h.2.finite_levelJets.union
    (h'.finite_levelJets.subset fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans_le hw⟩)

/-- **The number of points on the left along a regular level.** Near a parameter whose point
lies on a regular level of a window, the number of points of the window on the left is constant:
it is the place of the direction of the point in the word of the level. -/
theorem eventually_ncard_left_within {x₀ x₁ : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ (T.comp κ t).2.2 l)
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (hx₀ : x₀ < (T.comp κ t).1)
    (hx₁ : (T.comp κ t).1 < x₁) :
    ∃ L R, l = L ++ decide ((deriv (T.comp κ) t).2.2 < 0) :: R ∧
      ∀ᶠ τ in 𝓝[familyDomain (a := a) (c := c) κ] t,
        (T.levelJets x₀ (T.comp κ τ).1 (T.comp κ τ).2.2).ncard = L.length := by
  set p := T.comp κ t
  have hj : (p, deriv (T.comp κ) t) ∈ T.levelJets x₀ x₁ p.2.2 :=
    ⟨T.comp_mem_jets κ ht, rfl, hx₀, hx₁⟩
  obtain ⟨L, R, hlw, hL, -⟩ := h.2.split_of_mem hj
  refine ⟨L, R, hlw, ?_⟩
  have hfin := h.2.finite_levelJets
  obtain ⟨u, hu₀, hu, hfree⟩ := exists_free_left hfin hx₀ hx₁.le
  obtain ⟨v, hv, hv₁, hfree'⟩ := exists_free_right hfin hx₀.le hx₁
  have hcu : ∀ j ∈ T.jets, j.1.2.2 = p.2.2 → j.1.1 ≠ u := fun j hj hjz e =>
    hfree j hj hjz e.ge (e.trans_lt hu)
  obtain ⟨l₁, hl₁⟩ := h.exists_restrict (u := x₀) (v := u) le_rfl (hu.trans hx₁).le
    fun j hj hjz => ⟨(h.1 j hj hjz).1, hcu j hj hjz⟩
  obtain ⟨l₂, hl₂⟩ := h.exists_restrict (u := u) (v := v) hu₀.le hv₁.le fun j hj hjz =>
    ⟨hcu j hj hjz, fun e => hfree' j hj hjz (hv.trans_eq e.symm) e.le⟩
  have hlen₂ : l₂.length = 1 := by
    rw [← hl₂.2.ncard_levelJets, ncard_eq_one]
    refine ⟨_, eq_singleton_iff_unique_mem.2 ⟨⟨hj.1, rfl, hu, hv⟩, fun q hq => ?_⟩⟩
    have hq' : q ∈ T.levelJets x₀ x₁ p.2.2 :=
      ⟨hq.1, hq.2.1, hu₀.trans hq.2.2.1, hq.2.2.2.trans hv₁⟩
    obtain ⟨js, hm, hpw, -⟩ := h.2
    by_contra hne
    rcases lt_or_gt_of_ne (fst_ne_of_pairwise_fst_lt hpw ((hm q).2 hq') ((hm _).2 hj) hne)
      with hlt | hgt
    · exact hfree q hq.1 hq.2.1 hq.2.2.1.le hlt
    · exact hfree' q hq.1 hq.2.1 hgt hq.2.2.2.le
  have hlen₁ : l₁.length = L.length := by
    rw [← hl₁.2.ncard_levelJets, ← hL.ncard_levelJets]
    congr 1
    ext q
    exact ⟨fun hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hu⟩, fun hq => ⟨hq.1, hq.2.1,
      hq.2.2.1, not_le.1 fun hge => hfree q hq.1 hq.2.1 hge hq.2.2.2⟩⟩
  have hc : Tendsto (fun τ => (T.comp κ τ).2.2) (𝓝[familyDomain (a := a) (c := c) κ] t)
      (𝓝 p.2.2) :=
    ((T.contDiff_comp_height κ).continuous.tendsto t).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually hl₁.eventually_nhds, hc.eventually hl₂.eventually_nhds,
    eventually_jet_within hu hv] with τ h₁ h₂ ⟨hjτ, hbox⟩
  obtain ⟨q₀, hq₀⟩ := ncard_eq_one.1 ((h₂ hbox).2.ncard_levelJets.trans hlen₂)
  have hnone : T.levelJets u (T.comp κ τ).1 (T.comp κ τ).2.2 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    have h3 : q ∈ T.levelJets u v (T.comp κ τ).2.2 :=
      ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hjτ.2.2.2⟩
    rw [hq₀, mem_singleton_iff] at h3 hjτ
    exact hq.2.2.2.ne (by rw [h3, ← hjτ])
  rw [levelJets_eq_union hu₀.le hjτ.2.2.1.le fun q hq hqz => ((h₁ hbox).1 q hq hqz).2, hnone,
    union_empty, (h₁ hbox).2.ncard_levelJets, hlen₁]

/-- **The number of points on the left along a regular level**, at an interior parameter. -/
theorem eventually_ncard_left {x₀ x₁ : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ (T.comp κ t).2.2 l)
    (ht : t ∈ interior (familyDomain (a := a) (c := c) κ)) (hx₀ : x₀ < (T.comp κ t).1)
    (hx₁ : (T.comp κ t).1 < x₁) :
    ∃ L R, l = L ++ decide ((deriv (T.comp κ) t).2.2 < 0) :: R ∧
      ∀ᶠ τ in 𝓝 t,
        (T.levelJets x₀ (T.comp κ τ).1 (T.comp κ τ).2.2).ncard = L.length := by
  have := eventually_ncard_left_within h (interior_subset ht) hx₀ hx₁
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 ht)] at this

/-- The place is constant near a parameter of a component on a regular level, up to the ends of
an arc. -/
theorem eventually_place_within {l : List Bool}
    (h : T.IsLevelWord 0 T.width (T.comp κ t).2.2 l)
    (ht : t ∈ familyDomain (a := a) (c := c) κ) :
    ∀ᶠ τ in 𝓝[familyDomain (a := a) (c := c) κ] t, place T κ τ = place T κ t := by
  have hj := jet_mem_levelJets (T := T) ht
  obtain ⟨L, R, -, hev⟩ := eventually_ncard_left_within h ht hj.2.2.1 hj.2.2.2
  exact hev.mono fun τ hτ => hτ.trans (hev.self_of_nhdsWithin ht).symm

/-- The place is constant near a parameter on a regular level, and it is where the word of the
level has the direction of the point. -/
theorem eventually_place {l : List Bool} (h : T.IsLevelWord 0 T.width (T.comp κ t).2.2 l)
    (ht : t ∈ interior (familyDomain (a := a) (c := c) κ)) :
    (∀ᶠ τ in 𝓝 t, place T κ τ = place T κ t) ∧ place T κ t < l.length ∧
      l.getD (place T κ t) false = decide ((deriv (T.comp κ) t).2.2 < 0) ∧
      (deriv (T.comp κ) t).2.2 ≠ 0 := by
  have hj := jet_mem_levelJets (T := T) (interior_subset ht)
  obtain ⟨L, R, rfl, hev⟩ := eventually_ncard_left h ht hj.2.2.1 hj.2.2.2
  have hp : place T κ t = L.length := hev.self_of_nhds
  refine ⟨hev.mono fun τ hτ => hτ.trans hp.symm, by simp [hp],
    by simp [hp, List.getD_eq_getElem?_getD], ?_⟩
  obtain ⟨js, hm, -, hr, -⟩ := h.2
  exact hr _ ((hm _).2 hj)

variable {ζ u v : ℝ} {g : Gen RibbonCat.sig} {L : List Bool}

/-- Near a point on the right of a node the place changes by the points of the node. -/
theorem eventually_place_right {R : List Bool}
    (ht : t ∈ interior (familyDomain (a := a) (c := c) κ)) (hz : (T.comp κ t).2.2 = ζ)
    (hlay : T.IsLayerAt 0 v ζ ⟨L, g, []⟩) (hR : T.IsLevelWord v T.width ζ R) (hv : 0 ≤ v)
    (hx : v < (T.comp κ t).1) :
    ∃ r < R.length, ∀ᶠ τ in 𝓝 t,
      ((T.comp κ τ).2.2 < ζ → place T κ τ = L.length + g.dom.length + r) ∧
      (ζ < (T.comp κ τ).2.2 → place T κ τ = L.length + g.cod.length + r) := by
  subst hz
  have hx' := (jet_mem_levelJets (T := T) (interior_subset ht)).2.2.2
  obtain ⟨L₁, R₁, he, hev⟩ := eventually_ncard_left hR ht hx hx'
  refine ⟨L₁.length, by rw [he]; simp, ?_⟩
  have hc := (T.contDiff_comp_height κ).continuous.tendsto t
  filter_upwards [hev, hc.eventually (hlay.eventually_nhds (height_mem_Ioo ht)),
    hc.eventually hR.eventually_nhds, eventually_jet ht hx hx'] with τ h₁ h₂ h₃ ⟨h₄, hbox⟩
  constructor <;> intro hlt
  · rw [place_eq_add (h₂.1 hlt) (h₃ hbox).2 hv h₄.2.2.1 h₄.2.2.2.le, h₁]
    simp [Slab.src]
  · rw [place_eq_add (h₂.2 hlt) (h₃ hbox).2 hv h₄.2.2.1 h₄.2.2.2.le, h₁]
    simp [Slab.tgt]

/-- Near a point over a node only the sides with strands of the node occur, and the place is one
of those of the node. -/
theorem eventually_place_node (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (hz : (T.comp κ t).2.2 = ζ) (hLu : T.IsLevelWord 0 u ζ L)
    (hmid : T.IsLayerAt u v ζ ⟨[], g, []⟩) (hu : 0 ≤ u) (hx : u < (T.comp κ t).1)
    (hx' : (T.comp κ t).1 < v) :
    ∀ᶠ τ in 𝓝 t,
      ((T.comp κ τ).2.2 < ζ →
        (∃ i < g.dom.length, place T κ τ = L.length + i) ∧
          T.IsLevelWord 0 u (T.comp κ τ).2.2 L ∧
          T.IsLevelWord u v (T.comp κ τ).2.2 g.dom) ∧
      (ζ < (T.comp κ τ).2.2 →
        (∃ i < g.cod.length, place T κ τ = L.length + i) ∧
          T.IsLevelWord 0 u (T.comp κ τ).2.2 L ∧
          T.IsLevelWord u v (T.comp κ τ).2.2 g.cod) := by
  subst hz
  have hc := (T.contDiff_comp_height κ).continuous.tendsto t
  filter_upwards [hc.eventually hLu.eventually_nhds,
    hc.eventually (hmid.eventually_nhds (height_mem_Ioo ht)), eventually_jet ht hx hx']
    with τ h₁ h₂ ⟨hj, hbox⟩
  have key : ∀ {w : List Bool}, T.IsLevelWord u v (T.comp κ τ).2.2 w →
      ∃ i < w.length, place T κ τ = L.length + i := by
    intro w hw
    refine ⟨_, ?_, place_eq_add (h₁ hbox) hw.2 hu hj.2.2.1 hj.2.2.2.le⟩
    rw [← hw.2.ncard_levelJets]
    refine ncard_lt_ncard ?_ hw.2.finite_levelJets
    have hsub : T.levelJets u (T.comp κ τ).1 (T.comp κ τ).2.2 ⊆
        T.levelJets u v (T.comp κ τ).2.2 :=
      fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hj.2.2.2⟩
    exact (ssubset_iff_of_subset hsub).2 ⟨_, hj, fun h => lt_irrefl _ h.2.2.2⟩
  constructor <;> intro hlt
  · have hw := h₂.1 hlt
    simp only [Slab.src, List.nil_append, List.append_nil] at hw
    exact ⟨key hw, h₁ hbox, hw⟩
  · have hw := h₂.2 hlt
    simp only [Slab.tgt, List.nil_append, List.append_nil] at hw
    exact ⟨key hw, h₁ hbox, hw⟩

end FiniteTypeFoundations.DrawnTangle
