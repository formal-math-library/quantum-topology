/-
Two figures joined at a node each.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Pair
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Two figures joined at nodes

Two surfaces glued along the circles of a node each, the open nodes left out, carry the other
nodes of both figures and their bands, those at the two nodes joined end to end.  A joined band
has the number of its part on the first surface, and the joined part takes the half of the
parameter next to it.

## Main definitions

* `Canon.ShadowRow.bandTurn`, `Canon.ShadowRow.bandConcat`: a band run backwards, two bands in
  one;
* `Canon.ShadowRow.Joint`: which nodes and which bands are joined;
* `Canon.ShadowRow.Joint.IsMatched`: the charts of joined bands meet on the two circles;
* `Canon.ShadowRow.IsCircleGluing`: two surfaces with discs out, glued along the circles;
* `Canon.ShadowRow.Joint.figure`: the joined figure.

## Main results

* `Canon.ShadowRow.Joint.free_figure`: its free part is that of both.
-/

open Set Metric Function

noncomputable section

namespace Canon.ShadowRow

/-- A band run backwards, or not. -/
def bandTurn (r : Bool) (x : ℝ × ℝ) : ℝ × ℝ := (cond r (1 - x.1) x.1, x.2)

@[simp]
theorem bandTurn_bandTurn (r : Bool) (x : ℝ × ℝ) : bandTurn r (bandTurn r x) = x := by
  cases r <;> simp [bandTurn]

theorem bandTurn_mem {r : Bool} {x : ℝ × ℝ} (hx : x ∈ bandDomain) : bandTurn r x ∈ bandDomain := by
  obtain ⟨⟨h₁, h₂⟩, h⟩ := hx
  cases r
  · exact ⟨⟨h₁, h₂⟩, h⟩
  · exact ⟨⟨show 0 ≤ 1 - x.1 by linarith, show 1 - x.1 ≤ 1 by linarith⟩, h⟩

theorem continuous_bandTurn (r : Bool) : Continuous (bandTurn r) := by
  cases r
  · exact continuous_id
  · exact (continuous_const.sub continuous_fst).prodMk continuous_snd

theorem bandTurn_endTime (r b : Bool) (a : ℝ) :
    bandTurn r (endTime b, a) = (endTime (xor r b), a) := by
  cases r <;> cases b <;> simp [bandTurn, endTime]

/-- Two bands, one after the other. -/
def bandConcat {X : Type*} (L R : ℝ × ℝ → X) (x : ℝ × ℝ) : X :=
  if x.1 ≤ 1 / 2 then L (2 * x.1, x.2) else R (2 * x.1 - 1, x.2)

section Concat

variable {X : Type*} [TopologicalSpace X] {L R : ℝ × ℝ → X}

omit [TopologicalSpace X] in
theorem bandConcat_of_le (L R : ℝ × ℝ → X) {x : ℝ × ℝ} (h : x.1 ≤ 1 / 2) :
    bandConcat L R x = L (2 * x.1, x.2) :=
  if_pos h

omit [TopologicalSpace X] in
theorem bandConcat_of_ge (hj : ∀ a ∈ Icc (-1 : ℝ) 1, L (1, a) = R (0, a)) {x : ℝ × ℝ}
    (hx : x ∈ bandDomain) (h : 1 / 2 ≤ x.1) : bandConcat L R x = R (2 * x.1 - 1, x.2) := by
  rcases h.eq_or_lt with h | h
  · rw [bandConcat, if_pos h.ge, ← h]
    norm_num
    exact hj _ hx.2
  · rw [bandConcat, if_neg h.not_ge]

theorem mem_bandDomain_double {x : ℝ × ℝ} (hx : x ∈ bandDomain) :
    (x.1 ≤ 1 / 2 → (2 * x.1, x.2) ∈ bandDomain) ∧
      (1 / 2 ≤ x.1 → (2 * x.1 - 1, x.2) ∈ bandDomain) := by
  obtain ⟨⟨h₁, h₂⟩, h⟩ := hx
  exact ⟨fun h' => ⟨⟨show 0 ≤ 2 * x.1 by linarith, show 2 * x.1 ≤ 1 by linarith⟩, h⟩,
    fun h' => ⟨⟨show 0 ≤ 2 * x.1 - 1 by linarith, show 2 * x.1 - 1 ≤ 1 by linarith⟩, h⟩⟩

theorem continuousOn_bandConcat (hL : ContinuousOn L bandDomain) (hR : ContinuousOn R bandDomain)
    (hj : ∀ a ∈ Icc (-1 : ℝ) 1, L (1, a) = R (0, a)) :
    ContinuousOn (bandConcat L R) bandDomain := by
  have h : bandDomain = bandDomain ∩ {x | x.1 ≤ 1 / 2} ∪ bandDomain ∩ {x | 1 / 2 ≤ x.1} := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_self_of_subset_left fun x _ => le_total x.1 (1 / 2)).symm
  rw [h]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isCompact_bandDomain.isClosed.inter (isClosed_le continuous_fst continuous_const))
    (isCompact_bandDomain.isClosed.inter (isClosed_le continuous_const continuous_fst))
  · exact ((hL.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn)
      fun x hx => (mem_bandDomain_double hx.1).1 hx.2).congr fun x hx => bandConcat_of_le L R hx.2
  · exact ((hR.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
      continuous_snd).continuousOn) fun x hx => (mem_bandDomain_double hx.1).2 hx.2).congr
        fun x hx => bandConcat_of_ge hj hx.1 hx.2

omit [TopologicalSpace X] in
theorem injOn_bandConcat (hL : InjOn L bandDomain) (hR : InjOn R bandDomain)
    (hj : ∀ a ∈ Icc (-1 : ℝ) 1, L (1, a) = R (0, a))
    (hc : ∀ x ∈ bandDomain, ∀ y ∈ bandDomain, L x = R y → x.1 = 1) :
    InjOn (bandConcat L R) bandDomain := by
  have key : ∀ x ∈ bandDomain, ∀ y ∈ bandDomain, x.1 ≤ 1 / 2 → 1 / 2 < y.1 →
      bandConcat L R x ≠ bandConcat L R y := by
    intro x hx y hy h h' e
    rw [bandConcat_of_le L R h, bandConcat_of_ge hj hy h'.le] at e
    have hx' := (mem_bandDomain_double hx).1 h
    have hy' := (mem_bandDomain_double hy).2 h'.le
    have h1 : (2 * x.1, x.2) = (1, x.2) := Prod.ext (hc _ hx' _ hy' e) rfl
    rw [h1, hj x.2 hx.2] at e
    have h0 : ((0 : ℝ), x.2) ∈ bandDomain := ⟨⟨le_rfl, zero_le_one⟩, hx.2⟩
    have h2 := congrArg Prod.fst (hR h0 hy' e)
    simp only at h2
    linarith
  intro x hx y hy e
  rcases le_or_gt x.1 (1 / 2) with h | h <;> rcases le_or_gt y.1 (1 / 2) with h' | h'
  · rw [bandConcat_of_le L R h, bandConcat_of_le L R h'] at e
    have := hL ((mem_bandDomain_double hx).1 h) ((mem_bandDomain_double hy).1 h') e
    simp only [Prod.ext_iff] at this
    exact Prod.ext (by linarith [this.1]) this.2
  · exact absurd e (key x hx y hy h h')
  · exact absurd e.symm (key y hy x hx h' h)
  · rw [bandConcat_of_ge hj hx h.le, bandConcat_of_ge hj hy h'.le] at e
    have := hR ((mem_bandDomain_double hx).2 h.le) ((mem_bandDomain_double hy).2 h'.le) e
    simp only [Prod.ext_iff] at this
    exact Prod.ext (by linarith [this.1]) this.2

omit [TopologicalSpace X] in
theorem image_bandConcat (hj : ∀ a ∈ Icc (-1 : ℝ) 1, L (1, a) = R (0, a)) :
    bandConcat L R '' bandDomain = L '' bandDomain ∪ R '' bandDomain := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases le_total x.1 (1 / 2) with h | h
    · rw [bandConcat_of_le L R h]
      exact .inl (mem_image_of_mem _ ((mem_bandDomain_double hx).1 h))
    · rw [bandConcat_of_ge hj hx h]
      exact .inr (mem_image_of_mem _ ((mem_bandDomain_double hx).2 h))
  · rintro (⟨⟨t, a⟩, ⟨⟨h₁, h₂⟩, ha⟩, rfl⟩ | ⟨⟨t, a⟩, ⟨⟨h₁, h₂⟩, ha⟩, rfl⟩)
    · refine ⟨(t / 2, a), ⟨⟨by linarith, by linarith⟩, ha⟩, ?_⟩
      rw [bandConcat_of_le L R (show t / 2 ≤ 1 / 2 by linarith)]
      exact congrArg L (Prod.ext (show 2 * (t / 2) = t by ring) rfl)
    · have hx : ((t + 1) / 2, a) ∈ bandDomain := ⟨⟨by linarith, by linarith⟩, ha⟩
      refine ⟨_, hx, ?_⟩
      rw [bandConcat_of_ge hj hx (show 1 / 2 ≤ (t + 1) / 2 by linarith)]
      exact congrArg R (Prod.ext (show 2 * ((t + 1) / 2) - 1 = t by ring) rfl)

end Concat

variable {N₁ B₁ N₂ B₂ : Type*}

/-- Which nodes are joined, and which band of the second figure goes on from a band at the first
node, turned over or not across its length.  No band has both ends at either node. -/
structure Joint (ends₁ : B₁ → Bool → N₁) (ends₂ : B₂ → Bool → N₂) where
  /-- The node of the first figure. -/
  node₁ : N₁
  /-- The node of the second figure. -/
  node₂ : N₂
  /-- The band that goes on from a band at the first node. -/
  partner : B₁ → B₂
  /-- Whether it is turned over across its length. -/
  turned : B₁ → Bool
  one_end₁ : ∀ e b, ends₁ e b = node₁ → ends₁ e (!b) ≠ node₁
  one_end₂ : ∀ e b, ends₂ e b = node₂ → ends₂ e (!b) ≠ node₂
  bijOn_partner : BijOn partner {e | ∃ b, ends₁ e b = node₁} {e | ∃ b, ends₂ e b = node₂}

variable {X₁ X₂ X : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X]

/-- Two surfaces, each less an open disc, glued along the circles, point to point in the charts
of the discs. -/
structure IsCircleGluing (d₁ : ℂ → X₁) (d₂ : ℂ → X₂) (g₁ : X₁ → X) (g₂ : X₂ → X) : Prop where
  continuousOn₁ : ContinuousOn g₁ (d₁ '' ball 0 1)ᶜ
  continuousOn₂ : ContinuousOn g₂ (d₂ '' ball 0 1)ᶜ
  injOn₁ : InjOn g₁ (d₁ '' ball 0 1)ᶜ
  injOn₂ : InjOn g₂ (d₂ '' ball 0 1)ᶜ
  eq_iff : ∀ x ∉ d₁ '' ball 0 1, ∀ y ∉ d₂ '' ball 0 1,
    g₁ x = g₂ y ↔ ∃ w ∈ sphere (0 : ℂ) 1, x = d₁ w ∧ y = d₂ w
  cover : g₁ '' (d₁ '' ball 0 1)ᶜ ∪ g₂ '' (d₂ '' ball 0 1)ᶜ = univ

namespace RibbonFigure

variable {N B : Type*} (F : RibbonFigure X N B)

/-- A node other than the given one misses its open disc. -/
theorem node_notMem_ball {m n : N} (h : m ≠ n) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    F.node m z ∉ F.node n '' ball 0 1 := fun h' =>
  disjoint_left.1 (F.disjoint_node h) (mem_image_of_mem _ hz)
    (image_mono ball_subset_closedBall h')

/-- A band misses every open node. -/
theorem band_notMem_ball {e : B} (n : N) {p : ℝ × ℝ} (hp : p ∈ bandDomain) :
    F.band e p ∉ F.node n '' ball 0 1 := fun ⟨_, hz, h⟩ => F.band_ne_node hp hz h

end RibbonFigure

namespace Joint

variable {F₁ : RibbonFigure X₁ N₁ B₁} {F₂ : RibbonFigure X₂ N₂ B₂} (J : Joint F₁.ends F₂.ends)

open Classical in
/-- The end of a band of the first figure at the joined node. -/
def endAt₁ (e : B₁) : Bool := decide (F₁.ends e true = J.node₁)

open Classical in
/-- The end of a band of the second figure at the joined node. -/
def endAt₂ (e : B₂) : Bool := decide (F₂.ends e true = J.node₂)

theorem endAt₁_eq {e : B₁} {b : Bool} (h : F₁.ends e b = J.node₁) : J.endAt₁ e = b := by
  classical
  cases b
  · exact decide_eq_false (J.one_end₁ e false h)
  · exact decide_eq_true h

theorem endAt₂_eq {e : B₂} {b : Bool} (h : F₂.ends e b = J.node₂) : J.endAt₂ e = b := by
  classical
  cases b
  · exact decide_eq_false (J.one_end₂ e false h)
  · exact decide_eq_true h

theorem ends_endAt₁ {e : B₁} (h : ∃ b, F₁.ends e b = J.node₁) :
    F₁.ends e (J.endAt₁ e) = J.node₁ := by
  obtain ⟨b, h⟩ := h
  rwa [J.endAt₁_eq h]

theorem ends_endAt₂ {e : B₁} (h : ∃ b, F₁.ends e b = J.node₁) :
    F₂.ends (J.partner e) (J.endAt₂ (J.partner e)) = J.node₂ := by
  obtain ⟨b, hb⟩ := J.bijOn_partner.mapsTo h
  rwa [J.endAt₂_eq hb]

/-- Joined bands meet on the circles, at the same point of both charts. -/
def IsMatched : Prop :=
  ∀ e, (∃ b, F₁.ends e b = J.node₁) → ∀ a ∈ Icc (-1 : ℝ) 1, ∃ w ∈ sphere (0 : ℂ) 1,
    F₁.band e (endTime (J.endAt₁ e), a) = F₁.node J.node₁ w ∧
      F₂.band (J.partner e) (bandFlip (J.turned e) (endTime (J.endAt₂ (J.partner e)), a)) =
        F₂.node J.node₂ w

variable (g₁ : X₁ → X) (g₂ : X₂ → X)

/-- The part of a joined band on the first surface, running to the circle. -/
def leftPart (e : B₁) (x : ℝ × ℝ) : X := g₁ (F₁.band e (bandTurn (!J.endAt₁ e) x))

/-- The part of a joined band on the second surface, running from the circle. -/
def rightPart (e : B₁) (x : ℝ × ℝ) : X :=
  g₂ (F₂.band (J.partner e)
    (bandTurn (J.endAt₂ (J.partner e)) (bandFlip (J.turned e) x)))

open Classical in
/-- The band of the joined figure numbered by a band of the first one. -/
def joinedBand (e : B₁) : ℝ × ℝ → X :=
  if ∃ b, F₁.ends e b = J.node₁ then
    bandConcat (J.leftPart g₁ e) (J.rightPart g₂ e) ∘ bandTurn (!J.endAt₁ e)
  else g₁ ∘ F₁.band e

/-- The nodes of a joined figure. -/
abbrev Nodes : Type _ := {n : N₁ // n ≠ J.node₁} ⊕ {n : N₂ // n ≠ J.node₂}

/-- The bands of a joined figure. -/
abbrev Bands : Type _ := B₁ ⊕ {e : B₂ // ∀ b, F₂.ends e b ≠ J.node₂}

open Classical in
/-- The node at an end of a band of the joined figure. -/
def ends : J.Bands → Bool → J.Nodes
  | .inl e, b =>
    if h : F₁.ends e b = J.node₁ then
      .inr ⟨F₂.ends (J.partner e) (!J.endAt₂ (J.partner e)),
        J.one_end₂ _ _ (J.ends_endAt₂ ⟨b, h⟩)⟩
    else .inl ⟨F₁.ends e b, h⟩
  | .inr e, b => .inr ⟨F₂.ends e b, e.2 b⟩

/-- The charts of the nodes of the joined figure. -/
def nodeChart : J.Nodes → ℂ → X
  | .inl n => g₁ ∘ F₁.node n
  | .inr n => g₂ ∘ F₂.node n

/-- The charts of the bands of the joined figure. -/
def bandChart : J.Bands → ℝ × ℝ → X
  | .inl e => J.joinedBand g₁ g₂ e
  | .inr e => g₂ ∘ F₂.band e

variable {J g₁ g₂}

omit [TopologicalSpace X] in
theorem joinedBand_of_not {e : B₁} (h : ¬∃ b, F₁.ends e b = J.node₁) :
    J.joinedBand g₁ g₂ e = g₁ ∘ F₁.band e :=
  if_neg h

omit [TopologicalSpace X] in
theorem joinedBand_of_mem {e : B₁} (h : ∃ b, F₁.ends e b = J.node₁) :
    J.joinedBand g₁ g₂ e =
      bandConcat (J.leftPart g₁ e) (J.rightPart g₂ e) ∘ bandTurn (!J.endAt₁ e) :=
  if_pos h

variable (hg : IsCircleGluing (F₁.node J.node₁) (F₂.node J.node₂) g₁ g₂) (hJ : J.IsMatched)

include hg hJ

theorem parts_agree {e : B₁} (h : ∃ b, F₁.ends e b = J.node₁) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) : J.leftPart g₁ e (1, a) = J.rightPart g₂ e (0, a) := by
  obtain ⟨w, hw, h₁, h₂⟩ := hJ e h a ha
  have e1 : bandTurn (!J.endAt₁ e) (1, a) = (endTime (J.endAt₁ e), a) := by
    cases J.endAt₁ e <;> simp [bandTurn, endTime]
  have e2 : bandTurn (J.endAt₂ (J.partner e)) (bandFlip (J.turned e) (0, a)) =
      bandFlip (J.turned e) (endTime (J.endAt₂ (J.partner e)), a) := by
    cases J.endAt₂ (J.partner e) <;> simp [bandTurn, bandFlip, endTime]
  rw [leftPart, rightPart, e1, e2,
    hg.eq_iff _ (F₁.band_notMem_ball _ ⟨endTime_mem _, ha⟩) _
      (F₂.band_notMem_ball _ (bandFlip_mem ⟨endTime_mem _, ha⟩))]
  exact ⟨w, hw, h₁, h₂⟩

theorem image_joinedBand {e : B₁} (h : ∃ b, F₁.ends e b = J.node₁) :
    J.joinedBand g₁ g₂ e '' bandDomain =
      g₁ '' (F₁.band e '' bandDomain) ∪ g₂ '' (F₂.band (J.partner e) '' bandDomain) := by
  have himg : ∀ r : Bool, bandTurn r '' bandDomain = bandDomain := fun r =>
    (image_subset_iff.2 fun _ => bandTurn_mem).antisymm fun x hx =>
      ⟨bandTurn r x, bandTurn_mem hx, bandTurn_bandTurn r x⟩
  have himg' : ∀ r : Bool, bandFlip r '' bandDomain = bandDomain := fun r =>
    (image_subset_iff.2 fun _ => bandFlip_mem).antisymm fun x hx =>
      ⟨bandFlip r x, bandFlip_mem hx, bandFlip_bandFlip r x⟩
  rw [joinedBand_of_mem h, image_comp, himg, image_bandConcat fun a => parts_agree hg hJ h,
    show J.leftPart g₁ e = g₁ ∘ F₁.band e ∘ bandTurn (!J.endAt₁ e) from rfl,
    show J.rightPart g₂ e = g₂ ∘ F₂.band (J.partner e) ∘ bandTurn (J.endAt₂ (J.partner e)) ∘
      bandFlip (J.turned e) from rfl]
  simp only [image_comp, himg, himg']

theorem continuousOn_joinedBand (e : B₁) : ContinuousOn (J.joinedBand g₁ g₂ e) bandDomain := by
  by_cases h : ∃ b, F₁.ends e b = J.node₁
  · rw [joinedBand_of_mem h]
    refine (continuousOn_bandConcat ?_ ?_ fun a => parts_agree hg hJ h).comp
      (continuous_bandTurn _).continuousOn fun _ => bandTurn_mem
    · exact hg.continuousOn₁.comp ((F₁.continuousOn_band e).comp
        (continuous_bandTurn _).continuousOn fun _ => bandTurn_mem)
        fun x hx => F₁.band_notMem_ball _ (bandTurn_mem hx)
    · exact hg.continuousOn₂.comp ((F₂.continuousOn_band _).comp
        ((continuous_bandTurn _).comp (continuous_bandFlip _)).continuousOn
          fun _ hx => bandTurn_mem (bandFlip_mem hx))
        fun x hx => F₂.band_notMem_ball _ (bandTurn_mem (bandFlip_mem hx))
  · rw [joinedBand_of_not h]
    exact hg.continuousOn₁.comp (F₁.continuousOn_band e) fun x hx => F₁.band_notMem_ball _ hx

/-- A point of a band and of the second surface is at the joined end. -/
theorem band_eq_right {e : B₁} {p : ℝ × ℝ} (hp : p ∈ bandDomain) {y : X₂}
    (hy : y ∉ F₂.node J.node₂ '' ball 0 1) (h : g₁ (F₁.band e p) = g₂ y) :
    (∃ b, F₁.ends e b = J.node₁) ∧ p.1 = endTime (J.endAt₁ e) ∧
      y ∈ F₂.band (J.partner e) '' bandDomain ∧ y ∈ F₂.node J.node₂ '' sphere 0 1 := by
  obtain ⟨w, hw, e₁, rfl⟩ := (hg.eq_iff _ (F₁.band_notMem_ball _ hp) _ hy).1 h
  obtain ⟨b, hb, hn⟩ := F₁.band_node e J.node₁ p hp ⟨w, sphere_subset_closedBall hw, e₁.symm⟩
  obtain ⟨v, hv, h₁, h₂⟩ := hJ e ⟨b, hn⟩ p.2 hp.2
  rw [J.endAt₁_eq hn, ← hb, e₁] at h₁
  obtain rfl : w = v :=
    F₁.injOn_node _ (sphere_subset_closedBall hw) (sphere_subset_closedBall hv) h₁
  exact ⟨⟨b, hn⟩, by rw [hb, J.endAt₁_eq hn],
    ⟨_, bandFlip_mem (x := (endTime _, p.2)) ⟨endTime_mem _, hp.2⟩, h₂⟩, mem_image_of_mem _ hw⟩

theorem injOn_joinedBand (e : B₁) : InjOn (J.joinedBand g₁ g₂ e) bandDomain := by
  by_cases h : ∃ b, F₁.ends e b = J.node₁
  · rw [joinedBand_of_mem h]
    refine (injOn_bandConcat ?_ ?_ (fun a => parts_agree hg hJ h) fun x hx y hy e' => ?_).comp
      (fun x _ y _ e' => by simpa using congrArg (bandTurn (!J.endAt₁ e)) e') fun _ => bandTurn_mem
    · intro x hx y hy e'
      simpa using congrArg (bandTurn (!J.endAt₁ e)) (F₁.injOn_band e (bandTurn_mem hx)
        (bandTurn_mem hy) (hg.injOn₁ (F₁.band_notMem_ball _ (bandTurn_mem hx))
          (F₁.band_notMem_ball _ (bandTurn_mem hy)) e'))
    · intro x hx y hy e'
      simpa using congrArg (bandFlip (J.turned e) ∘ bandTurn (J.endAt₂ (J.partner e)))
        (F₂.injOn_band _ (bandTurn_mem (bandFlip_mem hx)) (bandTurn_mem (bandFlip_mem hy))
          (hg.injOn₂ (F₂.band_notMem_ball _ (bandTurn_mem (bandFlip_mem hx)))
            (F₂.band_notMem_ball _ (bandTurn_mem (bandFlip_mem hy))) e'))
    · obtain ⟨-, h1, -⟩ := band_eq_right hg hJ (bandTurn_mem hx)
        (F₂.band_notMem_ball _ (bandTurn_mem (bandFlip_mem hy))) e'
      revert h1
      cases J.endAt₁ e <;> simp [bandTurn, endTime] <;> intros <;> linarith
  · rw [joinedBand_of_not h]
    exact hg.injOn₁.comp (F₁.injOn_band e) fun x hx => F₁.band_notMem_ball _ hx

/-- The band of the second figure at the joined node that meets a band of the first is the one
that goes on from it. -/
theorem bands_meet {e : B₁} {f : B₂} {p q : ℝ × ℝ} (hp : p ∈ bandDomain) (hq : q ∈ bandDomain)
    (h : g₁ (F₁.band e p) = g₂ (F₂.band f q)) :
    (∃ b, F₁.ends e b = J.node₁) ∧ f = J.partner e := by
  obtain ⟨he, -, hy, -⟩ := band_eq_right hg hJ hp (F₂.band_notMem_ball _ hq) h
  exact ⟨he, by_contra fun hne =>
    disjoint_left.1 (F₂.disjoint_band hne) (mem_image_of_mem _ hq) hy⟩

omit hJ in
/-- A node other than the joined one is apart from all of the other surface. -/
theorem node_ne_right {n : N₁} (hn : n ≠ J.node₁) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {y : X₂}
    (hy : y ∉ F₂.node J.node₂ '' ball 0 1) : g₁ (F₁.node n z) ≠ g₂ y := fun h => by
  obtain ⟨w, hw, e, -⟩ := (hg.eq_iff _ (F₁.node_notMem_ball hn hz) _ hy).1 h
  exact disjoint_left.1 (F₁.disjoint_node hn) (mem_image_of_mem _ hz)
    ⟨w, sphere_subset_closedBall hw, e.symm⟩

omit hJ in
/-- The same from the second surface. -/
theorem node_ne_left {n : N₂} (hn : n ≠ J.node₂) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {x : X₁}
    (hx : x ∉ F₁.node J.node₁ '' ball 0 1) : g₁ x ≠ g₂ (F₂.node n z) := fun h => by
  obtain ⟨w, hw, -, e⟩ := (hg.eq_iff _ hx _ (F₂.node_notMem_ball hn hz)).1 h
  exact disjoint_left.1 (F₂.disjoint_node hn) (mem_image_of_mem _ hz)
    ⟨w, sphere_subset_closedBall hw, e.symm⟩

/-- Where a point of a joined band lies. -/
theorem joinedBand_cases {e : B₁} {x : ℝ × ℝ} (hx : x ∈ bandDomain) :
    (∃ p ∈ bandDomain, J.joinedBand g₁ g₂ e x = g₁ (F₁.band e p) ∧
        ∀ b, F₁.ends e b ≠ J.node₁ → p.1 = endTime b → x.1 = endTime b) ∨
      (∃ b, F₁.ends e b = J.node₁) ∧ ∃ p ∈ bandDomain,
        J.joinedBand g₁ g₂ e x = g₂ (F₂.band (J.partner e) p) ∧
          (p.1 = endTime (!J.endAt₂ (J.partner e)) → x.1 = endTime (J.endAt₁ e)) := by
  by_cases h : ∃ b, F₁.ends e b = J.node₁
  swap
  · exact .inl ⟨x, hx, by rw [joinedBand_of_not h]; rfl, fun _ _ => id⟩
  set y := bandTurn (!J.endAt₁ e) x with hy
  have hxy : x = bandTurn (!J.endAt₁ e) y := (bandTurn_bandTurn _ _).symm
  have hym : y ∈ bandDomain := bandTurn_mem hx
  rcases le_total y.1 (1 / 2) with hle | hle
  · refine .inl ⟨_, bandTurn_mem ((mem_bandDomain_double hym).1 hle), by
      rw [joinedBand_of_mem h, comp_apply, ← hy, bandConcat_of_le _ _ hle]; rfl, fun b hb hp => ?_⟩
    have hbe : b = !J.endAt₁ e := by
      rcases Bool.eq_or_eq_not b (J.endAt₁ e) with h' | h'
      · exact absurd (h' ▸ J.ends_endAt₁ h) hb
      · exact h'
    subst hbe
    rw [hxy]
    revert hp
    cases J.endAt₁ e <;> simp [bandTurn, endTime]
  · refine .inr ⟨h, _, bandTurn_mem (bandFlip_mem ((mem_bandDomain_double hym).2 hle)), by
      rw [joinedBand_of_mem h, comp_apply, ← hy,
        bandConcat_of_ge (fun a => parts_agree hg hJ h) hym hle]; rfl, fun hp => ?_⟩
    rw [hxy]
    revert hp
    cases J.endAt₁ e <;> cases J.endAt₂ (J.partner e) <;>
      simp [bandTurn, endTime] <;> intros <;> linarith

/-- **The joined figure.** -/
@[simps]
def figure : RibbonFigure X J.Nodes J.Bands where
  node := J.nodeChart g₁ g₂
  band := J.bandChart g₁ g₂
  ends := J.ends
  continuousOn_node := by
    rintro (n | n)
    · exact hg.continuousOn₁.comp (F₁.continuousOn_node n) fun _ => F₁.node_notMem_ball n.2
    · exact hg.continuousOn₂.comp (F₂.continuousOn_node n) fun _ => F₂.node_notMem_ball n.2
  injOn_node := by
    rintro (n | n)
    · exact hg.injOn₁.comp (F₁.injOn_node n) fun _ => F₁.node_notMem_ball n.2
    · exact hg.injOn₂.comp (F₂.injOn_node n) fun _ => F₂.node_notMem_ball n.2
  continuousOn_band := by
    rintro (e | e)
    · exact continuousOn_joinedBand hg hJ e
    · exact hg.continuousOn₂.comp (F₂.continuousOn_band e) fun _ => F₂.band_notMem_ball _
  injOn_band := by
    rintro (e | e)
    · exact injOn_joinedBand hg hJ e
    · exact hg.injOn₂.comp (F₂.injOn_band e) fun _ => F₂.band_notMem_ball _
  disjoint_node := by
    intro m n hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rcases m with m | m <;> rcases n with n | n
    · exact disjoint_left.1 (F₁.disjoint_node fun h => hne (congrArg Sum.inl (Subtype.ext h)))
        (mem_image_of_mem _ hz) ⟨w, hw, hg.injOn₁ (F₁.node_notMem_ball n.2 hw)
          (F₁.node_notMem_ball m.2 hz) e⟩
    · exact node_ne_right hg m.2 hz (F₂.node_notMem_ball n.2 hw) e.symm
    · exact node_ne_right hg n.2 hw (F₂.node_notMem_ball m.2 hz) e
    · exact disjoint_left.1 (F₂.disjoint_node fun h => hne (congrArg Sum.inr (Subtype.ext h)))
        (mem_image_of_mem _ hz) ⟨w, hw, hg.injOn₂ (F₂.node_notMem_ball n.2 hw)
          (F₂.node_notMem_ball m.2 hz) e⟩
  disjoint_band := by
    intro a c hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rcases a with a | a <;> rcases c with c | c <;> simp only [bandChart, comp_apply] at e
    · rcases joinedBand_cases hg hJ (e := a) hx with ⟨p, hp, e₁, -⟩ | ⟨ha, p, hp, e₁, -⟩ <;>
        rcases joinedBand_cases hg hJ (e := c) hy with ⟨q, hq, e₂, -⟩ | ⟨hc, q, hq, e₂, -⟩ <;>
        rw [e₁, e₂] at e
      · exact disjoint_left.1 (F₁.disjoint_band fun h => hne (congrArg Sum.inl h))
          (mem_image_of_mem _ hp) ⟨q, hq, hg.injOn₁ (F₁.band_notMem_ball _ hq)
            (F₁.band_notMem_ball _ hp) e⟩
      · obtain ⟨ha, h⟩ := bands_meet hg hJ hp hq e.symm
        exact hne (congrArg Sum.inl (J.bijOn_partner.injOn ha hc h.symm))
      · obtain ⟨hc, h⟩ := bands_meet hg hJ hq hp e
        exact hne (congrArg Sum.inl (J.bijOn_partner.injOn ha hc h))
      · exact disjoint_left.1
          (F₂.disjoint_band fun h => hne (congrArg Sum.inl (J.bijOn_partner.injOn ha hc h)))
          (mem_image_of_mem _ hp) ⟨q, hq, hg.injOn₂ (F₂.band_notMem_ball _ hq)
            (F₂.band_notMem_ball _ hp) e⟩
    · rcases joinedBand_cases hg hJ (e := a) hx with ⟨p, hp, e₁, -⟩ | ⟨ha, p, hp, e₁, -⟩ <;>
        rw [e₁] at e
      · obtain ⟨ha, h⟩ := bands_meet hg hJ hp hy e.symm
        obtain ⟨b, hb⟩ := J.bijOn_partner.mapsTo ha
        exact c.2 b (h ▸ hb)
      · obtain ⟨b, hb⟩ := J.bijOn_partner.mapsTo ha
        have hca : (c : B₂) ≠ J.partner a := fun h => c.2 b (h ▸ hb)
        exact disjoint_left.1 (F₂.disjoint_band hca) (mem_image_of_mem _ hy)
          ⟨p, hp, hg.injOn₂ (F₂.band_notMem_ball _ hp) (F₂.band_notMem_ball _ hy) e.symm⟩
    · rcases joinedBand_cases hg hJ (e := c) hy with ⟨q, hq, e₂, -⟩ | ⟨hc, q, hq, e₂, -⟩ <;>
        rw [e₂] at e
      · obtain ⟨hc, h⟩ := bands_meet hg hJ hq hx e
        obtain ⟨b, hb⟩ := J.bijOn_partner.mapsTo hc
        exact a.2 b (h ▸ hb)
      · obtain ⟨b, hb⟩ := J.bijOn_partner.mapsTo hc
        have hac : (a : B₂) ≠ J.partner c := fun h => a.2 b (h ▸ hb)
        exact disjoint_left.1 (F₂.disjoint_band hac) (mem_image_of_mem _ hx)
          ⟨q, hq, hg.injOn₂ (F₂.band_notMem_ball _ hq) (F₂.band_notMem_ball _ hx) e⟩
    · exact disjoint_left.1 (F₂.disjoint_band fun h => hne (congrArg Sum.inr (Subtype.ext h)))
        (mem_image_of_mem _ hx) ⟨y, hy, hg.injOn₂ (F₂.band_notMem_ball _ hy)
          (F₂.band_notMem_ball _ hx) e⟩
  band_end := by
    rintro (e | e) b a ha
    · by_cases h : F₁.ends e b = J.node₁
      · obtain ⟨w, hw, hw'⟩ := F₂.band_end (J.partner e) (!J.endAt₂ (J.partner e))
          (bandFlip (J.turned e) (0, a)).2
          (bandFlip_mem (x := ((0 : ℝ), a)) ⟨⟨le_rfl, zero_le_one⟩, ha⟩).2
        have hz : (1, a) ∈ bandDomain := ⟨⟨zero_le_one, le_rfl⟩, ha⟩
        have e1 : bandTurn (!J.endAt₁ e) (endTime b, a) = (1, a) := by
          rw [J.endAt₁_eq h, bandTurn_endTime]
          cases b <;> simp [endTime]
        have e2 : bandTurn (J.endAt₂ (J.partner e)) (bandFlip (J.turned e) (1, a)) =
            (endTime (!J.endAt₂ (J.partner e)), (bandFlip (J.turned e) (0, a)).2) := by
          cases J.endAt₂ (J.partner e) <;> simp [bandTurn, bandFlip, endTime]
        refine ⟨w, hw, ?_⟩
        simp only [ends, dif_pos h, nodeChart, bandChart, joinedBand_of_mem ⟨b, h⟩, comp_apply,
          e1]
        rw [bandConcat_of_ge (fun a => parts_agree hg hJ ⟨b, h⟩) hz (by norm_num), hw']
        norm_num
        rw [rightPart, e2]
      · obtain ⟨w, hw, hw'⟩ := F₁.band_end e b a ha
        refine ⟨w, hw, ?_⟩
        simp only [ends, dif_neg h, nodeChart, bandChart, comp_apply, hw']
        by_cases hj : ∃ c, F₁.ends e c = J.node₁
        · have hb : b = !J.endAt₁ e := by
            rcases Bool.eq_or_eq_not b (J.endAt₁ e) with h' | h'
            · exact absurd (h' ▸ J.ends_endAt₁ hj) h
            · exact h'
          have e1 : bandTurn (!J.endAt₁ e) (endTime b, a) = (0, a) := by
            rw [bandTurn_endTime, hb]
            simp [endTime]
          have e2 : bandTurn (!J.endAt₁ e) (0, a) = (endTime b, a) := by
            rw [← e1, bandTurn_bandTurn]
          rw [joinedBand_of_mem hj, comp_apply, e1, bandConcat_of_le _ _ (by norm_num), leftPart]
          norm_num
          rw [e2]
        · rw [joinedBand_of_not hj, comp_apply]
    · obtain ⟨w, hw, hw'⟩ := F₂.band_end e b a ha
      exact ⟨w, hw, congrArg g₂ hw'⟩
  band_node := by
    rintro (e | e) (n | n) x hx ⟨z, hz, h⟩ <;> simp only [bandChart, nodeChart, comp_apply] at h
    · rcases joinedBand_cases hg hJ (e := e) hx with ⟨p, hp, e₁, ht⟩ | ⟨he, p, hp, e₁, -⟩ <;>
        rw [e₁] at h
      · obtain ⟨b, hb, hn⟩ := F₁.band_node e n p hp
          ⟨z, hz, hg.injOn₁ (F₁.node_notMem_ball n.2 hz) (F₁.band_notMem_ball _ hp) h⟩
        refine ⟨b, ht b (hn ▸ n.2) hb, ?_⟩
        simp only [ends, dif_neg (hn ▸ n.2 : F₁.ends e b ≠ J.node₁)]
        exact congrArg Sum.inl (Subtype.ext hn)
      · exact absurd h (node_ne_right hg n.2 hz (F₂.band_notMem_ball _ hp))
    · rcases joinedBand_cases hg hJ (e := e) hx with ⟨p, hp, e₁, -⟩ | ⟨he, p, hp, e₁, ht⟩ <;>
        rw [e₁] at h
      · exact absurd h.symm (node_ne_left hg n.2 hz (F₁.band_notMem_ball _ hp))
      · obtain ⟨b, hb, hn⟩ := F₂.band_node (J.partner e) n p hp
          ⟨z, hz, hg.injOn₂ (F₂.node_notMem_ball n.2 hz) (F₂.band_notMem_ball _ hp) h⟩
        have hb' : b = !J.endAt₂ (J.partner e) := by
          rcases Bool.eq_or_eq_not b (J.endAt₂ (J.partner e)) with h' | h'
          · subst h'
            exact absurd (hn.symm.trans (J.ends_endAt₂ he)) n.2
          · exact h'
        subst hb'
        refine ⟨J.endAt₁ e, ht hb, ?_⟩
        simp only [ends, dif_pos (J.ends_endAt₁ he)]
        exact congrArg Sum.inr (Subtype.ext hn)
    · exact absurd h (node_ne_right hg n.2 hz (F₂.band_notMem_ball _ hx))
    · obtain ⟨b, hb, hn⟩ := F₂.band_node e n x hx
        ⟨z, hz, hg.injOn₂ (F₂.node_notMem_ball n.2 hz) (F₂.band_notMem_ball _ hx) h⟩
      exact ⟨b, hb, congrArg Sum.inr (Subtype.ext hn)⟩

theorem openBand_image {e : B₁} (h : ∃ b, F₁.ends e b = J.node₁) :
    J.joinedBand g₁ g₂ e '' RibbonFigure.openBand =
      g₁ '' (F₁.band e '' RibbonFigure.openBand) ∪
        g₂ '' (F₂.band (J.partner e) '' RibbonFigure.openBand) := by
  have hmem : ∀ {x : ℝ × ℝ}, x ∈ RibbonFigure.openBand ↔ x ∈ bandDomain ∧ x.2 ∈ Ioo (-1 : ℝ) 1 :=
    fun {x} => ⟨fun h => ⟨RibbonFigure.openBand_subset h, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hsnd : ∀ (r : Bool) (x : ℝ × ℝ),
      (bandFlip r x).2 ∈ Ioo (-1 : ℝ) 1 ↔ x.2 ∈ Ioo (-1 : ℝ) 1 := fun r x => by
    cases r <;> simp [bandFlip, neg_lt, and_comm]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, ha⟩ := hmem.1 hx
    set z := bandTurn (!J.endAt₁ e) x with hz
    have hzm : z ∈ bandDomain := bandTurn_mem hx
    rw [joinedBand_of_mem h, comp_apply, ← hz]
    rcases le_total z.1 (1 / 2) with hle | hle
    · rw [bandConcat_of_le _ _ hle]
      exact .inl (mem_image_of_mem _ (mem_image_of_mem _
        (hmem.2 ⟨bandTurn_mem ((mem_bandDomain_double hzm).1 hle), ha⟩)))
    · rw [bandConcat_of_ge (fun a => parts_agree hg hJ h) hzm hle]
      exact .inr (mem_image_of_mem _ (mem_image_of_mem _
        (hmem.2 ⟨bandTurn_mem (bandFlip_mem ((mem_bandDomain_double hzm).2 hle)),
          (hsnd _ (2 * z.1 - 1, z.2)).2 ha⟩)))
  · have hjoin : J.joinedBand g₁ g₂ e '' bandDomain = _ := image_joinedBand hg hJ h
    rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · set u := bandTurn (!J.endAt₁ e) p
      have hu : u ∈ bandDomain := bandTurn_mem (hmem.1 hp).1
      refine ⟨bandTurn (!J.endAt₁ e) (u.1 / 2, u.2), hmem.2 ⟨bandTurn_mem ?_, (hmem.1 hp).2⟩, ?_⟩
      · exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2, hu.1.1]⟩, hu.2⟩
      · rw [joinedBand_of_mem h, comp_apply, bandTurn_bandTurn,
          bandConcat_of_le _ _ (show u.1 / 2 ≤ 1 / 2 by linarith [hu.1.2]), leftPart,
          show (2 * (u.1 / 2), u.2) = u from Prod.ext (show 2 * (u.1 / 2) = u.1 by ring) rfl,
          bandTurn_bandTurn]
    · set u := bandFlip (J.turned e) (bandTurn (J.endAt₂ (J.partner e)) p)
      have hu : u ∈ bandDomain := bandFlip_mem (bandTurn_mem (hmem.1 hp).1)
      have hv : ((u.1 + 1) / 2, u.2) ∈ bandDomain :=
        ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩
      refine ⟨bandTurn (!J.endAt₁ e) ((u.1 + 1) / 2, u.2),
        hmem.2 ⟨bandTurn_mem hv, (hsnd _ (bandTurn _ p)).2 (hmem.1 hp).2⟩, ?_⟩
      rw [joinedBand_of_mem h, comp_apply, bandTurn_bandTurn,
        bandConcat_of_ge (fun a => parts_agree hg hJ h) hv
          (show 1 / 2 ≤ (u.1 + 1) / 2 by linarith [hu.1.1]), rightPart,
        show (2 * ((u.1 + 1) / 2) - 1, u.2) = u from
          Prod.ext (show 2 * ((u.1 + 1) / 2) - 1 = u.1 by ring) rfl,
        bandFlip_bandFlip, bandTurn_bandTurn]

/-- **The free part of the joined figure** is that of both, and joined circles are free alike. -/
theorem free_figure :
    (figure hg hJ).free = g₁ '' F₁.free ∪ g₂ '' F₂.free ∧
      ∀ w ∈ sphere (0 : ℂ) 1, F₁.node J.node₁ w ∈ F₁.free ↔ F₂.node J.node₂ w ∈ F₂.free := by
  have hmid : ∀ w ∈ sphere (0 : ℂ) 1,
      (F₁.node J.node₁ w ∈ F₁.free ↔ F₂.node J.node₂ w ∈ F₂.free) := by
    intro w hw
    rw [← not_iff_not]
    constructor
    · intro h
      obtain ⟨e, b, a, ha, hn, he⟩ := (F₁.circle_cases hw).resolve_left h
      obtain ⟨v, hv, h₁, h₂⟩ := hJ e ⟨b, hn⟩ a (Ioo_subset_Icc_self ha)
      rw [J.endAt₁_eq hn, he] at h₁
      obtain rfl := F₁.injOn_node _ (sphere_subset_closedBall hw) (sphere_subset_closedBall hv) h₁
      rw [← h₂, F₂.band_mem_free_iff (bandFlip_mem ⟨endTime_mem _, Ioo_subset_Icc_self ha⟩)]
      cases J.turned e <;> simp [bandFlip, ha.1.ne', ha.2.ne, neg_eq_iff_eq_neg]
    · intro h
      obtain ⟨f, c, a, ha, hn, hf⟩ := (F₂.circle_cases hw).resolve_left h
      obtain ⟨e, he, rfl⟩ := J.bijOn_partner.surjOn ⟨c, hn⟩
      have hm : (bandFlip (J.turned e) (0, a)).2 ∈ Icc (-1 : ℝ) 1 :=
        (bandFlip_mem ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self ha⟩).2
      obtain ⟨v, hv, h₁, h₂⟩ := hJ e he _ hm
      rw [J.endAt₂_eq hn, show bandFlip (J.turned e) (endTime c, (bandFlip (J.turned e) (0, a)).2) =
        (endTime c, a) by cases J.turned e <;> simp [bandFlip], hf] at h₂
      obtain rfl := F₂.injOn_node _ (sphere_subset_closedBall hw) (sphere_subset_closedBall hv) h₂
      rw [← h₁, F₁.band_mem_free_iff (p := (endTime _, _)) ⟨endTime_mem _, hm⟩]
      cases J.turned e <;> simp [bandFlip, ha.1.ne', ha.2.ne, neg_eq_iff_eq_neg]
  refine ⟨?_, hmid⟩
  have hoff₁ : ∀ x ∈ F₁.free, x ∉ F₁.node J.node₁ '' ball 0 1 :=
    fun x hx ⟨z, hz, e⟩ => (F₁.mem_free_iff.1 hx).1 _ z hz e
  have hoff₂ : ∀ x ∈ F₂.free, x ∉ F₂.node J.node₂ '' ball 0 1 :=
    fun x hx ⟨z, hz, e⟩ => (F₂.mem_free_iff.1 hx).1 _ z hz e
  -- where an open band of the joined figure lies
  have hband : ∀ (i : J.Bands) {p : ℝ × ℝ}, p ∈ RibbonFigure.openBand →
      (∃ e, ∃ q ∈ RibbonFigure.openBand, J.bandChart g₁ g₂ i p = g₁ (F₁.band e q)) ∨
        ∃ e, ∃ q ∈ RibbonFigure.openBand, J.bandChart g₁ g₂ i p = g₂ (F₂.band e q) := by
    rintro (e | e) p hp
    · by_cases h : ∃ b, F₁.ends e b = J.node₁
      · rcases (openBand_image hg hJ h).subset (mem_image_of_mem _ hp) with
          ⟨_, ⟨q, hq, rfl⟩, e'⟩ | ⟨_, ⟨q, hq, rfl⟩, e'⟩
        exacts [.inl ⟨e, q, hq, e'.symm⟩, .inr ⟨_, q, hq, e'.symm⟩]
      · exact .inl ⟨e, p, hp, by simp only [bandChart, joinedBand_of_not h, comp_apply]⟩
    · exact .inr ⟨e, p, hp, rfl⟩
  ext y
  rw [RibbonFigure.mem_free_iff]
  constructor
  · rintro ⟨hnode, hb⟩
    have hy := hg.cover.superset (mem_univ y)
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · refine .inl (mem_image_of_mem _ (F₁.mem_free_iff.2 ⟨fun n z hz e => ?_, fun e p hp e' => ?_⟩))
      · rcases eq_or_ne n J.node₁ with rfl | hn
        · exact hx ⟨z, hz, e⟩
        · exact hnode (.inl ⟨n, hn⟩) z hz (congrArg g₁ e)
      · by_cases h : ∃ b, F₁.ends e b = J.node₁
        · obtain ⟨q, hq, hq'⟩ := (openBand_image hg hJ h).superset
            (.inl (mem_image_of_mem g₁ (mem_image_of_mem (F₁.band e) hp)))
          exact hb (.inl e) q hq (hq'.trans (congrArg g₁ e'))
        · refine hb (.inl e) p hp ?_
          show J.joinedBand g₁ g₂ e p = g₁ x
          rw [joinedBand_of_not h, comp_apply, e']
    · refine .inr (mem_image_of_mem _ (F₂.mem_free_iff.2 ⟨fun n z hz e => ?_, fun f p hp e' => ?_⟩))
      · rcases eq_or_ne n J.node₂ with rfl | hn
        · exact hx ⟨z, hz, e⟩
        · exact hnode (.inr ⟨n, hn⟩) z hz (congrArg g₂ e)
      · by_cases h : ∃ b, F₂.ends f b = J.node₂
        · obtain ⟨e, he, rfl⟩ := J.bijOn_partner.surjOn h
          obtain ⟨q, hq, hq'⟩ := (openBand_image hg hJ he).superset
            (.inr (mem_image_of_mem g₂ (mem_image_of_mem (F₂.band _) hp)))
          exact hb (.inl e) q hq (hq'.trans (congrArg g₂ e'))
        · exact hb (.inr ⟨f, fun b hb' => h ⟨b, hb'⟩⟩) p hp (congrArg g₂ e')
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨?_, fun i p hp e => ?_⟩
      · rintro (n | n) z hz e
        · exact (F₁.mem_free_iff.1 hx).1 n z hz (hg.injOn₁
            (F₁.node_notMem_ball n.2 (ball_subset_closedBall hz)) (hoff₁ x hx) e)
        · exact node_ne_left hg n.2 (ball_subset_closedBall hz) (hoff₁ x hx) e.symm
      · simp only [figure_band] at e
        rcases hband i hp with ⟨f, q, hq, e'⟩ | ⟨f, q, hq, e'⟩ <;> rw [e'] at e
        · exact (F₁.mem_free_iff.1 hx).2 f q hq (hg.injOn₁
            (F₁.band_notMem_ball _ (RibbonFigure.openBand_subset hq)) (hoff₁ x hx) e)
        · obtain ⟨w, hw, rfl, h₂⟩ := (hg.eq_iff _ (hoff₁ _ hx) _
            (F₂.band_notMem_ball _ (RibbonFigure.openBand_subset hq))).1 e.symm
          exact (F₂.mem_free_iff.1 ((hmid w hw).1 hx)).2 f q hq h₂
    · refine ⟨?_, fun i p hp e => ?_⟩
      · rintro (n | n) z hz e
        · exact node_ne_right hg n.2 (ball_subset_closedBall hz) (hoff₂ x hx) e
        · exact (F₂.mem_free_iff.1 hx).1 n z hz (hg.injOn₂
            (F₂.node_notMem_ball n.2 (ball_subset_closedBall hz)) (hoff₂ x hx) e)
      · simp only [figure_band] at e
        rcases hband i hp with ⟨f, q, hq, e'⟩ | ⟨f, q, hq, e'⟩ <;> rw [e'] at e
        · obtain ⟨w, hw, h₁, rfl⟩ := (hg.eq_iff _
            (F₁.band_notMem_ball _ (RibbonFigure.openBand_subset hq)) _ (hoff₂ _ hx)).1 e
          exact (F₁.mem_free_iff.1 ((hmid w hw).2 hx)).2 f q hq h₁
        · exact (F₂.mem_free_iff.1 hx).2 f q hq (hg.injOn₂
            (F₂.band_notMem_ball _ (RibbonFigure.openBand_subset hq)) (hoff₂ x hx) e)

end Joint

end Canon.ShadowRow

end
