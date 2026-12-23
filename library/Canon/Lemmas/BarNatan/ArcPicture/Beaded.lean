/-
Pictures with a bead on every closed arc.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Strings
import Canon.Lemmas.Jordan.Bead

/-!
# Pictures with a bead on every closed arc

When a small disc on every closed arc of a picture is taken for another hole, every arc of the
picture is a string between two points of the circles.

## Main definitions

* `BarNatan.ArcPicture.room`: the surroundings of an arc.
* `BarNatan.ArcPicture.beadedCircle`: the circles of the picture and of the beads.
* `BarNatan.ArcPicture.IsBeaded`: a picture with beads on its closed arcs.

## Main results

* `BarNatan.ArcPicture.IsBeaded.isStrings`: the arcs are strings.
* `BarNatan.ArcPicture.IsBeaded.mem_connectedComponentIn`: the beads do not change the regions.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

/-- The surroundings of an arc of a picture: the points that are nearer to it than to the other arcs
and to the complement of the picture. -/
def room (A : Set ℂ) : Set ℂ :=
  {z | infDist z A < infDist z (P.innerᶜ ∪ ⋃₀ (P.arcs \ {A}))}

variable {P}

theorem isOpen_room (A : Set ℂ) : IsOpen (P.room A) :=
  isOpen_lt (continuous_infDist_pt A) (continuous_infDist_pt _)

theorem room_subset_inner (A : Set ℂ) : P.room A ⊆ P.inner := fun z hz => by
  by_contra hn
  have : infDist z (P.innerᶜ ∪ ⋃₀ (P.arcs \ {A})) = 0 := infDist_zero_of_mem (Or.inl hn)
  rw [room, mem_ofPred_eq, this] at hz
  exact infDist_nonneg.not_gt hz

theorem disjoint_room_arc {A B : Set ℂ} (hB : B ∈ P.arcs) (h : A ≠ B) : Disjoint (P.room A) B := by
  refine disjoint_left.2 fun z hz hzB => ?_
  have : infDist z (P.innerᶜ ∪ ⋃₀ (P.arcs \ {A})) = 0 :=
    infDist_zero_of_mem (Or.inr ⟨B, ⟨hB, h.symm⟩, hzB⟩)
  rw [room, mem_ofPred_eq, this] at hz
  exact infDist_nonneg.not_gt hz

theorem nonempty_of_mem_arcs {A : Set ℂ} (hA : A ∈ P.arcs) : A.Nonempty := by
  rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
  exacts [h.1.nonempty, ⟨_, h.left_mem⟩]

theorem disjoint_room {A B : Set ℂ} (hA : A ∈ P.arcs) (hB : B ∈ P.arcs) (h : A ≠ B) :
    Disjoint (P.room A) (P.room B) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have key : ∀ {A B : Set ℂ}, B ∈ P.arcs → A ≠ B → z ∈ P.room A → infDist z A < infDist z B :=
    fun {A B} hB h hz => lt_of_lt_of_le hz (infDist_le_infDist_of_subset
      (fun w hw => Or.inr ⟨B, ⟨hB, h.symm⟩, hw⟩) (nonempty_of_mem_arcs hB))
  exact lt_asymm (key hB h hz) (key hA h.symm hz')

theorem subset_room [Finite ι] {A : Set ℂ} (hA : A ∈ P.arcs) (hAi : A ⊆ P.inner) :
    A ⊆ P.room A := by
  intro z hz
  have hcl : IsClosed (P.innerᶜ ∪ ⋃₀ (P.arcs \ {A})) := by
    refine P.isOpen_inner.isClosed_compl.union ?_
    rw [sUnion_eq_biUnion]
    exact (P.finite_arcs.subset sdiff_subset).isClosed_biUnion fun B hB =>
      (isCompact_of_mem_arcs hB.1).isClosed
  rw [room, mem_ofPred_eq, infDist_zero_of_mem hz]
  refine (hcl.notMem_iff_infDist_pos ⟨2, Or.inl fun h => ?_⟩).1 ?_
  · have := mem_ball_zero_iff.1 h.1
    norm_num at this
  · rintro (h | ⟨B, hB, hzB⟩)
    · exact h (hAi hz)
    · exact hB.2 (P.disjoint_arcs.elim_set hB.1 hA z hzB hz)

/-- Both halves of a bead lie in regions of the picture. -/
theorem image_diff_subset_of_isBead {A : Set ℂ} {f : ℂ ≃ₜ ℂ} (he : Jordan.IsBead A (P.room A) f) :
    f '' closedBall 0 1 \ A ⊆ P.surface \ ⋃₀ P.arcs := by
  rintro z ⟨⟨w, hw, rfl⟩, hzL⟩
  have hzr := he.mem w (mem_closedBall_zero_iff.1 hw)
  have hzi := room_subset_inner _ hzr
  refine ⟨⟨ball_subset_closedBall hzi.1, fun hi => hzi.2 ?_⟩, ?_⟩
  · exact iUnion_mono (fun i => ball_subset_closedBall) hi
  · rintro ⟨B, hB, hzB⟩
    by_cases hAB : A = B
    · exact hzL (hAB ▸ hzB)
    · exact disjoint_left.1 (disjoint_room_arc hB hAB) hzr hzB

variable {Λ : Type*} {e : Λ → ℂ ≃ₜ ℂ} {ψ : Option ι → Circle ≃ₜ Circle}

variable (P e ψ) in
/-- The circles of a picture, with parametrizations changed by `ψ`, and the boundaries of the
beads. -/
def beadedCircle : Option (ι ⊕ Λ) → Circle → ℂ
  | none, t => P.circleMap none (ψ none t)
  | some (Sum.inl i), t => P.circleMap (some i) (ψ (some i) t)
  | some (Sum.inr l), t => e l t

@[simp]
theorem beadedCircle_map (c : Option ι) (t : Circle) :
    P.beadedCircle e ψ (c.map Sum.inl) t = P.circleMap c (ψ c t) := by
  cases c <;> rfl

theorem range_beadedCircle_map (c : Option ι) :
    range (P.beadedCircle e ψ (c.map Sum.inl)) = range (P.circleMap c) := by
  rw [show P.beadedCircle e ψ (c.map Sum.inl) = P.circleMap c ∘ ψ c from
    funext (beadedCircle_map c), (ψ c).surjective.range_comp]

theorem range_beadedCircle_bead (l : Λ) :
    range (P.beadedCircle e ψ (some (Sum.inr l))) = e l '' sphere 0 1 := by
  rw [← Jordan.range_coe_circle, ← range_comp]
  rfl

/-- The inside of a round circle is the open disc. -/
theorem inside_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) : Jordan.inside (sphere c r) = ball c r := by
  have h : Homeomorph.addLeft c '' sphere 0 r = sphere c r := by
    ext w
    simp [sub_eq_neg_add]
  rw [← h, Jordan.inside_image, Jordan.inside_sphere hr]
  ext w
  simp [sub_eq_neg_add]

theorem inside_beadedCircle_none :
    Jordan.inside (range (P.beadedCircle e ψ none)) = ball 0 1 := by
  rw [show (none : Option (ι ⊕ Λ)) = (none : Option ι).map Sum.inl from rfl, range_beadedCircle_map,
    HoledDisc.range_circleMap_none, inside_sphere 0 one_pos]

theorem inside_beadedCircle_hole (i : ι) :
    Jordan.inside (range (P.beadedCircle e ψ (some (Sum.inl i)))) =
      ball (P.centre i) (P.radius i) := by
  rw [show (some (Sum.inl i) : Option (ι ⊕ Λ)) = (some i).map Sum.inl from rfl,
    range_beadedCircle_map, HoledDisc.range_circleMap_some, inside_sphere _ (P.radius_pos i)]

theorem inside_beadedCircle_bead (l : Λ) :
    Jordan.inside (range (P.beadedCircle e ψ (some (Sum.inr l)))) = e l '' ball 0 1 := by
  rw [range_beadedCircle_bead, Jordan.inside_image, inside_sphere 0 one_pos]

theorem cell_beadedCircle_none :
    Jordan.cell (range (P.beadedCircle e ψ none)) = closedBall 0 1 := by
  rw [Jordan.cell, inside_beadedCircle_none, show (none : Option (ι ⊕ Λ)) =
    (none : Option ι).map Sum.inl from rfl, range_beadedCircle_map, HoledDisc.range_circleMap_none,
    ball_union_sphere]

theorem cell_beadedCircle_hole (i : ι) :
    Jordan.cell (range (P.beadedCircle e ψ (some (Sum.inl i)))) =
      closedBall (P.centre i) (P.radius i) := by
  rw [Jordan.cell, inside_beadedCircle_hole, show (some (Sum.inl i) : Option (ι ⊕ Λ)) =
    (some i).map Sum.inl from rfl, range_beadedCircle_map, HoledDisc.range_circleMap_some,
    ball_union_sphere]

theorem cell_beadedCircle_bead (l : Λ) :
    Jordan.cell (range (P.beadedCircle e ψ (some (Sum.inr l)))) = e l '' closedBall 0 1 := by
  rw [Jordan.cell, inside_beadedCircle_bead, range_beadedCircle_bead, ← image_union,
    ball_union_sphere]

/-- An arc of a picture that joins two marked points otherwise runs off the circles. -/
theorem diff_subset_inner {A : Set ℂ} (hA : A ∈ P.arcs) {x y : ArcEnd ι ks k}
    (h : Jordan.IsArc A (P.mark x) (P.mark y)) : A \ {P.mark x, P.mark y} ⊆ P.inner := by
  rcases P.closed_or_ends A hA with h' | ⟨x', y', h', hin⟩
  · exact absurd h (h'.1.not_isArc _ _)
  · rintro z ⟨hz, hzxy⟩
    refine hin ⟨hz, fun hz' => hzxy ?_⟩
    rcases hz' with rfl | rfl
    exacts [h'.left_eq_or h, h'.right_eq_or h]

/-- The picture `P` with beads `e` on its closed arcs `L`, with circles parametrized anew by `ψ`,
where the marked points have the parameters `s`, and with arcs `S x` from the marked point `x` to
its partner `σ x`. -/
structure IsBeaded (P : ArcPicture ι ks k) (σ : ArcEnd ι ks k → ArcEnd ι ks k) (L : Λ → Set ℂ)
    (S : ArcEnd ι ks k → Set ℂ) (e : Λ → ℂ ≃ₜ ℂ) (ψ : Option ι → Circle ≃ₜ Circle)
    (s : ArcEnd ι ks k → Circle) : Prop where
  closed_arcs : BijOn L univ {A ∈ P.arcs | Jordan.IsJordanCurve A}
  isBead : ∀ l, Jordan.IsBead (L l) (P.room (L l)) (e l)
  arc_mem : ∀ x, S x ∈ P.arcs
  isArc : ∀ x, Jordan.IsArc (S x) (P.mark x) (P.mark (σ x))
  mark : ∀ x, P.circleMap (ArcDiagram.circle x) (ψ (ArcDiagram.circle x) (s x)) = P.mark x

/-- The place of a marked point on the circles of a picture with beads. -/
def beadedPlace (s : ArcEnd ι ks k → Circle) (x : ArcEnd ι ks k) : Option (ι ⊕ Λ) × Circle :=
  ((ArcDiagram.circle x).map Sum.inl, s x)

/-- The strings of a picture with beads: one for every marked point in `X`, and the rest of every
closed arc. -/
def beadedString (L : Λ → Set ℂ) (S : ArcEnd ι ks k → Set ℂ) (e : Λ → ℂ ≃ₜ ℂ)
    (X : Set (ArcEnd ι ks k)) : X ⊕ Λ → Set ℂ :=
  Sum.elim (fun x => S x) fun l => L l \ e l '' ball 0 1

namespace IsBeaded

variable {σ : ArcEnd ι ks k → ArcEnd ι ks k} {L : Λ → Set ℂ} {S : ArcEnd ι ks k → Set ℂ}
  {s : ArcEnd ι ks k → Circle} (h : P.IsBeaded σ L S e ψ s)
include h

theorem mem_arcs (l : Λ) : L l ∈ P.arcs ∧ Jordan.IsJordanCurve (L l) :=
  h.closed_arcs.mapsTo (mem_univ l)

theorem image_subset_room (l : Λ) : e l '' closedBall 0 1 ⊆ P.room (L l) := by
  rintro _ ⟨w, hw, rfl⟩
  exact (h.isBead l).mem w (mem_closedBall_zero_iff.1 hw)

theorem beadedCircle_place (x : ArcEnd ι ks k) :
    P.beadedCircle e ψ (beadedPlace (Λ := Λ) s x).1 (beadedPlace (Λ := Λ) s x).2 = P.mark x :=
  (beadedCircle_map _ _).trans (h.mark x)

theorem ne_of_ne {l l' : Λ} (hl : l ≠ l') : L l ≠ L l' := fun hL =>
  hl (h.closed_arcs.injOn (mem_univ l) (mem_univ l') hL)

theorem arc_ne (x : ArcEnd ι ks k) (l : Λ) : S x ≠ L l := fun hx =>
  (h.mem_arcs l).2.not_isArc _ _ (hx ▸ h.isArc x)

/-- The arcs of a picture with beads are strings between the circles. -/
theorem isStrings {X : Set (ArcEnd ι ks k)} (hX : ∀ x ∈ X, σ x ∉ X) :
    Jordan.IsStrings (P.beadedCircle e ψ) (beadedString L S e X)
      (Sum.elim (fun x => beadedPlace s x) fun l => (some (Sum.inr l), 1))
      (Sum.elim (fun x => beadedPlace s (σ x)) fun l => (some (Sum.inr l), -1)) where
  continuous c := by
    rcases c with - | i | l
    · exact (P.continuous_circleMap none).comp (ψ none).continuous
    · exact (P.continuous_circleMap (some i)).comp (ψ (some i)).continuous
    · exact (e l).continuous.comp continuous_subtype_val
  injective c := by
    rcases c with - | i | l
    · exact (P.injective_circleMap none).comp (ψ none).injective
    · exact (P.injective_circleMap (some i)).comp (ψ (some i)).injective
    · exact (e l).injective.comp Circle.coe_injective
  cell_subset i := by
    rw [inside_beadedCircle_none]
    rcases i with i | l
    · rw [cell_beadedCircle_hole]
      exact P.closedBall_subset i
    · rw [cell_beadedCircle_bead]
      exact (h.image_subset_room l).trans ((room_subset_inner _).trans fun z hz => hz.1)
  disjoint_cell i j hij := by
    have key : ∀ i l, Disjoint (closedBall (P.centre i) (P.radius i)) (e l '' closedBall 0 1) :=
      fun i l => disjoint_left.2 fun z hz hz' =>
        (room_subset_inner _ (h.image_subset_room l hz')).2 (mem_iUnion.2 ⟨i, hz⟩)
    beta_reduce
    rcases i with i | l <;> rcases j with j | l'
    · rw [cell_beadedCircle_hole, cell_beadedCircle_hole]
      exact P.pairwise_disjoint fun h => hij (congrArg _ h)
    · rw [cell_beadedCircle_hole, cell_beadedCircle_bead]
      exact key i l'
    · rw [cell_beadedCircle_hole, cell_beadedCircle_bead]
      exact (key j l).symm
    · rw [cell_beadedCircle_bead, cell_beadedCircle_bead]
      exact (disjoint_room (h.mem_arcs l).1 (h.mem_arcs l').1
        (h.ne_of_ne fun h => hij (congrArg _ h))).mono (h.image_subset_room l)
        (h.image_subset_room l')
  isArc a := by
    rcases a with x | l
    · show Jordan.IsArc (S x) _ _
      simp only [Sum.elim_inl, h.beadedCircle_place]
      exact h.isArc x
    · have := (h.isBead l).isArc_diff (h.mem_arcs l).2
      rwa [← Circle.coe_one, ← Circle.coe_neg] at this
  inner a := by
    rw [inside_beadedCircle_none]
    rcases a with x | l
    · simp only [Sum.elim_inl, h.beadedCircle_place]
      intro z hz
      have hzi := diff_subset_inner (h.arc_mem x) (h.isArc x) hz
      refine ⟨hzi.1, fun hc => ?_⟩
      obtain ⟨i | l, hi⟩ := mem_iUnion.1 hc
      · rw [cell_beadedCircle_hole] at hi
        exact hzi.2 (mem_iUnion.2 ⟨i, hi⟩)
      · rw [cell_beadedCircle_bead] at hi
        exact disjoint_left.1 (disjoint_room_arc (h.arc_mem x) (h.arc_ne x l).symm)
          (h.image_subset_room l hi) hz.1
    · rintro z ⟨⟨hzL, hzb⟩, hze⟩
      have hzi := subset_inner_of_isJordanCurve (h.mem_arcs l).1 (h.mem_arcs l).2 hzL
      refine ⟨hzi.1, fun hc => ?_⟩
      obtain ⟨i | l', hi⟩ := mem_iUnion.1 hc
      · rw [cell_beadedCircle_hole] at hi
        exact hzi.2 (mem_iUnion.2 ⟨i, hi⟩)
      · rw [cell_beadedCircle_bead] at hi
        rcases eq_or_ne l' l with rfl | hl
        · obtain ⟨w, hw, rfl⟩ := hi
          have hw1 := mem_closedBall_zero_iff.1 hw
          have h0 := ((h.isBead l').mem_iff w hw1).1 hzL
          have h1 : ‖w‖ = 1 := hw1.eq_of_not_lt fun h =>
            hzb (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
          have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
          rw [hwr, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h1
          refine hze ?_
          rcases h1 with h1 | h1 <;> rw [hwr, h1]
          · exact Or.inl (by simp [beadedCircle])
          · exact Or.inr (by simp [beadedCircle])
        · exact disjoint_left.1 (disjoint_room_arc (h.mem_arcs l).1 (h.ne_of_ne hl))
            (h.image_subset_room l' hi) hzL
  disjoint a b hab := by
    have key : ∀ {A B : Set ℂ}, A ∈ P.arcs → B ∈ P.arcs → A ≠ B → Disjoint A B :=
      fun hA hB hne => P.disjoint_arcs hA hB hne
    rcases a with x | l <;> rcases b with y | l'
    · refine key (h.arc_mem x) (h.arc_mem y) fun hxy => hab (congrArg _ (Subtype.ext ?_))
      have hx := h.isArc x
      rw [show S x = S y from hxy] at hx
      refine P.mark_injective ((hx.left_eq_or (h.isArc y)).resolve_right fun hxy' => ?_)
      exact hX y y.2 (P.mark_injective hxy' ▸ x.2)
    · exact (key (h.arc_mem x) (h.mem_arcs l').1 (h.arc_ne x l')).mono_right sdiff_subset
    · exact (key (h.mem_arcs l).1 (h.arc_mem y) (h.arc_ne y l).symm).mono_left sdiff_subset
    · exact (key (h.mem_arcs l).1 (h.mem_arcs l').1 (h.ne_of_ne fun h => hab (congrArg _ h))).mono
        sdiff_subset sdiff_subset

/-- Every arc of the picture is closed or one of the strings. -/
theorem exists_eq {X : Set (ArcEnd ι ks k)} (hσ : Function.Involutive σ)
    (hX : ∀ x, x ∈ X ∨ σ x ∈ X) {A : Set ℂ} (hA : A ∈ P.arcs) :
    (∃ l, L l = A) ∨ ∃ x ∈ X, S x = A := by
  have hS : ∀ {x z}, z ∈ A → z ∈ S x → S x = A := fun hz hzS =>
    P.disjoint_arcs.elim_set (h.arc_mem _) hA _ hzS hz
  rcases P.closed_or_ends A hA with hc | ⟨x, y, hxy, -⟩
  · obtain ⟨l, -, hl⟩ := h.closed_arcs.surjOn ⟨hA, hc.1⟩
    exact Or.inl ⟨l, hl⟩
  · rcases hX x with hx | hx
    · exact Or.inr ⟨x, hx, hS hxy.left_mem (h.isArc x).left_mem⟩
    · refine Or.inr ⟨σ x, hx, hS hxy.left_mem ?_⟩
      have := (h.isArc (σ x)).right_mem
      rwa [hσ x] at this

/-- The circles run off the open beads. -/
theorem beadedCircle_notMem (b : Option (ι ⊕ Λ)) (t : Circle) :
    P.beadedCircle e ψ b t ∉ ⋃ l, e l '' ball 0 1 := fun hz => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hz
  have hin := room_subset_inner _ (h.image_subset_room l (image_mono ball_subset_closedBall hl))
  rcases b with - | i | l'
  · exact disjoint_left.1 (P.disjoint_inner_range none) hin ⟨_, rfl⟩
  · exact disjoint_left.1 (P.disjoint_inner_range (some i)) hin ⟨_, rfl⟩
  · rcases eq_or_ne l l' with rfl | hll
    · obtain ⟨w, hw, hwt⟩ := hl
      rw [(e l).injective hwt, mem_ball_zero_iff, Circle.norm_coe] at hw
      exact lt_irrefl _ hw
    · exact disjoint_left.1 (disjoint_room (h.mem_arcs l).1 (h.mem_arcs l').1 (h.ne_of_ne hll))
        (h.image_subset_room l (image_mono ball_subset_closedBall hl))
        ((h.isBead l').mem t t.norm_coe.le)

/-- The strings of a picture with beads cut out the regions of the picture without the beads. -/
theorem stringSurface_eq {X : Set (ArcEnd ι ks k)} (hσ : Function.Involutive σ)
    (hX : ∀ x, x ∈ X ∨ σ x ∈ X) :
    Jordan.stringSurface (P.beadedCircle e ψ) (beadedString L S e X) =
      (P.surface \ ⋃₀ P.arcs) \ ⋃ l, e l '' ball 0 1 := by
  ext z
  rw [Jordan.stringSurface, cell_beadedCircle_none]
  constructor
  · rintro ⟨hz, hz'⟩
    have hzl : ∀ l, z ∉ e l '' ball 0 1 := fun l hl =>
      hz' (Or.inl (mem_iUnion.2 ⟨Sum.inr l, by rwa [inside_beadedCircle_bead]⟩))
    refine ⟨⟨⟨hz, fun hi => hz' (Or.inl ?_)⟩, ?_⟩, fun hl => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨Sum.inl i, by rwa [inside_beadedCircle_hole]⟩
    · rintro ⟨A, hA, hzA⟩
      rcases h.exists_eq hσ hX hA with ⟨l, rfl⟩ | ⟨x, hx, rfl⟩
      · exact hz' (Or.inr (mem_iUnion.2 ⟨Sum.inr l, hzA, hzl l⟩))
      · exact hz' (Or.inr (mem_iUnion.2 ⟨Sum.inl ⟨x, hx⟩, hzA⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hl
      exact hzl l hl
  · rintro ⟨⟨⟨hz, hzi⟩, hzA⟩, hzl⟩
    refine ⟨hz, ?_⟩
    rintro (hi | hi)
    · obtain ⟨i | l, hi⟩ := mem_iUnion.1 hi
      · rw [inside_beadedCircle_hole] at hi
        exact hzi (mem_iUnion.2 ⟨i, hi⟩)
      · rw [inside_beadedCircle_bead] at hi
        exact hzl (mem_iUnion.2 ⟨l, hi⟩)
    · obtain ⟨x | l, hi⟩ := mem_iUnion.1 hi
      · exact hzA ⟨S x, h.arc_mem x, hi⟩
      · exact hzA ⟨L l, (h.mem_arcs l).1, hi.1⟩

/-- Taking the beads away does not disconnect two points of a region off the beads. -/
theorem mem_connectedComponentIn [Finite Λ] {z w : ℂ} (hz : z ∉ ⋃ l, e l '' ball 0 1)
    (hw : w ∉ ⋃ l, e l '' ball 0 1) (hzw : w ∈ connectedComponentIn (P.surface \ ⋃₀ P.arcs) z) :
    w ∈ connectedComponentIn ((P.surface \ ⋃₀ P.arcs) \ ⋃ l, e l '' ball 0 1) z := by
  classical
  have := Fintype.ofFinite Λ
  have hzS : z ∈ P.surface \ ⋃₀ P.arcs := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at hzw
    exact hzw
  suffices H : ∀ T : Finset Λ,
      w ∈ connectedComponentIn ((P.surface \ ⋃₀ P.arcs) \ ⋃ l ∈ T, e l '' ball 0 1) z by
    simpa using H Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using hzw
  | insert l T hl ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    have hnot : ∀ {x}, x ∉ ⋃ l, e l '' ball 0 1 → ∀ l, x ∉ e l '' ball 0 1 := fun hx l hl =>
      hx (mem_iUnion.2 ⟨l, hl⟩)
    refine (h.isBead l).mem_connectedComponentIn_diff ?_ ?_ ⟨⟨hzS, fun hT => ?_⟩, hnot hz l⟩
      (hnot hw l) ih
    · exact disjoint_left.2 fun x hx hxL => hx.1.2 ⟨L l, (h.mem_arcs l).1, hxL⟩
    · refine fun x hx => ⟨image_diff_subset_of_isBead (h.isBead l) hx, fun hT => ?_⟩
      obtain ⟨l', hl', hx'⟩ := mem_iUnion₂.1 hT
      exact disjoint_left.1 (disjoint_room (h.mem_arcs l).1 (h.mem_arcs l').1
        (h.ne_of_ne fun hll => hl (hll ▸ hl'))) (h.image_subset_room l hx.1)
        (h.image_subset_room l' (image_mono ball_subset_closedBall hx'))
    · obtain ⟨l', -, hx'⟩ := mem_iUnion₂.1 hT
      exact hnot hz l' hx'

end IsBeaded

end BarNatan.ArcPicture
