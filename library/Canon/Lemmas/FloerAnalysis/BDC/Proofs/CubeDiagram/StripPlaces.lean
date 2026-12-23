/-
The arcs and discs of a layout in strips.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Diagram
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModelEnds
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripCircles
import Canon.Lemmas.Jordan.ArcEnds

/-!
# The laminar families of a layout

The points of bridge data in strips lie at the ends of the lower arcs of the strips, and the long
upper arcs meet a strip in stems only.  So the discs of the gaps, and those of the short upper
arcs, form laminar families.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_isLaminar_lower`,
  `FloerAnalysis.BDC.StripLayout.exists_isLaminar_upper`: the laminar families.
* `FloerAnalysis.BDC.StripLayout.exists_lowerEnd_of_mem_points`: the points in a strip.
-/

open Set Metric BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X)

/-- A strip of the layout and a place in it determine each other. -/
theorem place_inj {x y : X} {z z' : ℂ} (hz : z ∈ strip (L.turn x) (L.num x))
    (hz' : z' ∈ strip (L.turn y) (L.num y)) (h : L.place x z = L.place y z') :
    x = y ∧ z = z' := by
  obtain rfl : x = y := by
    by_contra hne
    exact disjoint_left.1 (L.disjoint_strip hne) ⟨z, hz, rfl⟩ ⟨z', hz', h.symm⟩
  exact ⟨rfl, (L.place x).injective h⟩

theorem isArc_lower_place (x : X) (r : LowerRole (L.num x)) :
    Jordan.IsArc (L.data.lower (L.lowerIdx ⟨x, r⟩)) (L.place x (lowerEnd (L.turn x) r false))
      (L.place x (lowerEnd (L.turn x) r true)) := by
  set p := lowerEnd (L.turn x) r false
  set q := lowerEnd (L.turn x) r true
  have hd : q - p ≠ 0 := sub_ne_zero.2 (lowerEnd_ne r).symm
  rw [L.lower_eq, lowerArc, segment_eq_image', ← image_comp]
  refine ⟨_, ((L.place x).continuous.comp (by fun_prop)).continuousOn, ?_, rfl, ?_, ?_⟩
  · intro s _ t _ h
    exact smul_left_injective ℝ hd (add_left_cancel ((L.place x).injective h))
  · simp [p]
  · simp [q]

/-- The ends of the lower arcs are the placed ends of the strips. -/
theorem exists_lowerEnd_eq (i : Fin (g + 1)) (b : Bool) :
    ∃ x r b', L.lowerIdx ⟨x, r⟩ = i ∧
      L.data.lowerEnd i b = L.place x (lowerEnd (L.turn x) (n := L.num x) r b') := by
  obtain ⟨⟨x, r⟩, rfl⟩ := L.lowerIdx.surjective i
  have h := L.data.isArc_lower (L.lowerIdx ⟨x, r⟩)
  have h' := L.isArc_lower_place x r
  cases b
  · rcases h.left_eq_or h' with e | e
    exacts [⟨x, r, false, rfl, e⟩, ⟨x, r, true, rfl, e⟩]
  · rcases h.right_eq_or h' with e | e
    exacts [⟨x, r, false, rfl, e⟩, ⟨x, r, true, rfl, e⟩]

/-- The placed ends of the lower arcs are points. -/
theorem dir_place_lowerEnd_mem_points (x : X) (r : LowerRole (L.num x)) (b : Bool) :
    dir (L.place x (lowerEnd (L.turn x) r b)) ∈ L.data.points := by
  have h := L.data.isArc_lower (L.lowerIdx ⟨x, r⟩)
  have h' := L.isArc_lower_place x r
  rw [L.data.points_eq_lower]
  cases b
  · rcases h'.left_eq_or h with e | e
    exacts [⟨(_, false), by rw [e]⟩, ⟨(_, true), by rw [e]⟩]
  · rcases h'.right_eq_or h with e | e
    exacts [⟨(_, false), by rw [e]⟩, ⟨(_, true), by rw [e]⟩]

/-- The points in a strip are the ends of its lower arcs. -/
theorem exists_lowerEnd_of_mem_points {x : X} {z : ℂ} (hz : z ∈ strip (L.turn x) (L.num x))
    (h : dir (L.place x z) ∈ L.data.points) :
    ∃ (r : LowerRole (L.num x)) (b : Bool), z = lowerEnd (L.turn x) r b := by
  rw [L.data.points_eq_lower] at h
  obtain ⟨⟨i, b⟩, e⟩ := h
  obtain ⟨y, r, b', -, e'⟩ := L.exists_lowerEnd_eq i b
  have e'' : L.place y (lowerEnd (L.turn y) r b') = L.place x z := e' ▸ dir_injective e
  have hmem : lowerEnd (L.turn y) r b' ∈ strip (L.turn y) (L.num y) := lowerArc_subset_strip r <| by
    cases b'
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨rfl, rfl⟩ := L.place_inj hmem hz e''
  exact ⟨r, b', rfl⟩

theorem mem_upperSet_of_mem_upper {x : X} {z : ℂ} (hz : z ∈ strip (L.turn x) (L.num x))
    {i : Fin (g + 1)} (h : L.place x z ∈ L.data.upper i) : z ∈ upperSet (L.turn x) (L.num x) :=
  (L.upper_inter x).le ⟨mem_iUnion.2 ⟨i, h⟩, hz⟩

theorem mem_upper_iff_upperSet {x : X} {z : ℂ} (hz : z ∈ strip (L.turn x) (L.num x)) :
    L.place x z ∈ (⋃ i, L.data.upper i) ↔ z ∈ upperSet (L.turn x) (L.num x) :=
  ⟨fun h => (L.upper_inter x).le ⟨h, hz⟩, fun h => ((L.upper_inter x).ge h).1⟩

theorem stripPoint_mem_upperOff_iff {x : X} {z : ℂ} (hz : z ∈ strip (L.turn x) (L.num x)) :
    L.stripPoint x z ∈ L.data.upperOff ↔ z ∉ upperSet (L.turn x) (L.num x) := by
  rw [← L.mem_upper_iff_upperSet hz]
  exact ⟨fun h h' => h.2 (mem_image_of_mem _ h'), fun h => ⟨equatorPoint_mem_equator _,
    fun h' => h (equatorPoint_injective.mem_set_image.1 h')⟩⟩

/-- An upper arc at a point of a strip is the short arc or the long arc of the stem there. -/
theorem upper_cases {x : X} {z : ℂ} (hz : z ∈ strip (L.turn x) (L.num x)) {i : Fin (g + 1)}
    (h : L.place x z ∈ L.data.upper i) :
    (∃ r, i = L.upperIdx ⟨x, r⟩ ∧ z ∈ upperArc (L.turn x) (n := L.num x) r) ∨
      ∃ r, i = L.outerIdx ⟨x, r⟩ ∧ z ∈ stem (L.turn x) (n := L.num x) r := by
  have hu : ∀ {j}, L.place x z ∈ L.data.upper j → i = j := fun {j} h' => by
    by_contra hne
    exact disjoint_left.1 (L.data.disjoint_upper hne) h h'
  rcases mem_upperSet.1 (L.mem_upperSet_of_mem_upper hz h) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, hu (L.upper_eq x r ▸ mem_image_of_mem _ hr), hr⟩
  · exact Or.inr ⟨r, hu (L.stem_subset x r (mem_image_of_mem _ hr)), hr⟩

theorem lower_cases {x : X} {z : ℂ} (hz : z ∈ strip (L.turn x) (L.num x)) {i : Fin (g + 1)}
    (h : L.place x z ∈ L.data.lower i) :
    ∃ r, i = L.lowerIdx ⟨x, r⟩ ∧ z ∈ lowerArc (L.turn x) (n := L.num x) r := by
  obtain ⟨⟨y, r⟩, rfl⟩ := L.lowerIdx.surjective i
  rw [L.lower_eq] at h
  obtain ⟨z', hz', e⟩ := h
  obtain ⟨rfl, rfl⟩ := L.place_inj (lowerArc_subset_strip r hz') hz e
  exact ⟨r, rfl, hz'⟩

/-- A disc in the coordinates of a strip as a disc of the plane. -/
def placedDisc (x : X) (f : ℂ ≃ₜ ℂ) : closedBall (0 : ℂ) 1 → ℂ :=
  fun v => L.place x (f v)

theorem isEmbedding_placedDisc (x : X) (f : ℂ ≃ₜ ℂ) :
    Topology.IsEmbedding (L.placedDisc x f) :=
  (L.place x).isEmbedding.comp (f.isEmbedding.comp Topology.IsEmbedding.subtypeVal)

theorem range_placedDisc {x : X} {f : ℂ ≃ₜ ℂ} {S : Set ℂ} (h : f '' closedBall 0 1 = S) :
    range (L.placedDisc x f) = L.place x '' S := by
  rw [← h, ← image_comp]
  exact (range_comp (L.place x ∘ f) Subtype.val).trans (by rw [Subtype.range_coe])

theorem image_placedDisc_ball {x : X} {f : ℂ ≃ₜ ℂ} {S : Set ℂ} (h : f '' ball 0 1 = S) :
    L.placedDisc x f '' {v | ‖(v : ℂ)‖ < 1} = L.place x '' S := by
  rw [← h, ← image_comp]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, mem_ball_zero_iff.2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩

theorem image_placedDisc_sphere {x : X} {f : ℂ ≃ₜ ℂ} {S : Set ℂ} (h : f '' sphere 0 1 = S) :
    L.placedDisc x f '' {v | ‖(v : ℂ)‖ = 1} = L.place x '' S := by
  rw [← h, ← image_comp]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩

variable (root : X)

/-- The lower arcs which carry a disc. -/
def lowerDiscs : Set (Fin (g + 1)) :=
  range fun x => L.lowerIdx ⟨x, .gap⟩

/-- The upper arcs which carry a disc. -/
def upperDiscs : Set (Fin (g + 1)) :=
  range fun a : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south} => L.upperIdx a.1

theorem rootUpper_notMem : L.rootUpper root ∉ range L.upperIdx :=
  L.outerIdx_notMem _

/-- Arcs in the strips, each outside or inside the disc of its gap, the arcs of the gaps inside
and the root outside, are laminar with the discs of the gaps. -/
theorem exists_isLaminar_gapDiscs {A : Fin (g + 1) → Set ℂ} (S : ∀ x, LowerRole (L.num x) → Set ℂ)
    (hA : ∀ x r, A (L.lowerIdx ⟨x, r⟩) = L.place x '' S x r)
    (hS : ∀ x r, S x r ⊆ strip (L.turn x) (L.num x))
    (hside : ∀ x r, Disjoint (S x r) gapDisc ∨ S x r ⊆ openRectangle gapSides)
    (hgap : ∀ x, (S x .gap).Nonempty ∧ S x .gap ⊆ openRectangle gapSides)
    (hroot : Disjoint (S root (.leg 3)) gapDisc) :
    ∃ (Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ) (f : X → (ℂ ≃ₜ ℂ)),
      IsLaminar A (L.rootLower root) L.lowerDiscs Δ ∧
      ∀ x, f x '' sphere 0 1 = gapRim ∧ Δ (L.lowerIdx ⟨x, .gap⟩) = L.placedDisc x (f x) := by
  obtain ⟨f, hc, hb, hs⟩ := exists_closedBall_homeomorph (Homeomorph.refl ℂ)
    (q := gapSides) (by norm_num [gapSides]) (by norm_num [gapSides])
  simp only [Homeomorph.refl_apply, id_eq, preimage_id_eq] at hc hb hs
  have hcd : f '' closedBall 0 1 = gapDisc := hc
  have hbd : f '' ball 0 1 = openRectangle gapSides := hb
  have hidx : Function.Injective fun x => L.lowerIdx ⟨x, .gap⟩ := fun x y h =>
    congrArg Sigma.fst (L.lowerIdx.injective h)
  let Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ :=
    Function.extend (fun x => L.lowerIdx ⟨x, .gap⟩) (fun x => L.placedDisc x f) fun _ v => v
  have hΔ : ∀ x, Δ (L.lowerIdx ⟨x, .gap⟩) = L.placedDisc x f := fun x => hidx.extend_apply _ _ x
  refine ⟨Δ, fun _ => f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨?_, hΔ x⟩⟩
  · rintro ⟨x, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    simp at h'
  · rintro _ ⟨x, rfl⟩
    rw [hΔ]
    exact L.isEmbedding_placedDisc x f
  · rintro _ ⟨x, rfl⟩
    simp only [hΔ, L.image_placedDisc_ball hbd, hA]
    exact image_mono (hgap x).2
  · rintro _ ⟨x, rfl⟩ i
    obtain ⟨⟨y, r⟩, rfl⟩ := L.lowerIdx.surjective i
    rw [show Δ ((fun x => L.lowerIdx ⟨x, .gap⟩) x) '' _ = _ from
      (congrArg (· '' _) (hΔ x)).trans (L.image_placedDisc_ball hbd), hΔ,
      L.range_placedDisc hcd, hA]
    by_cases hyx : y = x
    · subst hyx
      exact (hside y r).imp (disjoint_image_of_injective (L.place y).injective)
        (image_mono (f := L.place y))
    · exact Or.inl ((L.disjoint_strip hyx).mono (image_mono (hS y r))
        (image_mono gapDisc_subset_strip))
  · rintro _ ⟨x, rfl⟩
    show Disjoint _ (range (Δ (L.lowerIdx ⟨x, .gap⟩)))
    rw [hΔ, L.range_placedDisc hcd, rootLower, hA]
    by_cases hx : root = x
    · subst hx
      exact disjoint_image_of_injective (L.place root).injective hroot
    · exact (L.disjoint_strip hx).mono (image_mono (hS _ _)) (image_mono gapDisc_subset_strip)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine Or.inl ?_
    simp only [hΔ, L.range_placedDisc hcd]
    exact (L.disjoint_strip fun h : x = y => hne (by rw [h])).mono (image_mono gapDisc_subset_strip)
      (image_mono gapDisc_subset_strip)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hsub
    exfalso
    simp only [hΔ, L.image_placedDisc_ball hbd, hA] at hsub
    obtain ⟨z₀, hz₀⟩ := (hgap x).1
    obtain ⟨z, hz, e⟩ := hsub (mem_image_of_mem _ hz₀)
    have := L.place_inj (gapDisc_subset_strip (openRectangle_subset_rectangle hz)) (hS x .gap hz₀) e
    exact hne (by rw [this.1])
  · exact hs

/-- **The discs of the gaps are laminar.** -/
theorem exists_isLaminar_lower :
    ∃ (Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ) (f : X → (ℂ ≃ₜ ℂ)),
      IsLaminar L.data.lower (L.rootLower root) L.lowerDiscs Δ ∧
      ∀ x, f x '' sphere 0 1 = gapRim ∧ Δ (L.lowerIdx ⟨x, .gap⟩) = L.placedDisc x (f x) :=
  L.exists_isLaminar_gapDiscs root (fun x r => lowerArc (L.turn x) r) L.lower_eq
    (fun _ r => lowerArc_subset_strip r) (fun _ r => lowerArc_gapDisc r)
    (fun _ => ⟨⟨_, left_mem_segment ℝ _ _⟩, fun z hz => by
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_gap.1 hz
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [gapSides] <;> linarith⟩)
    disjoint_leg_three_gapDisc

/-- **The discs of the short upper arcs are laminar.** -/
theorem exists_isLaminar_upper :
    ∃ (Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ)
      (f : (Σ x, UpperRole (L.num x)) → (ℂ ≃ₜ ℂ)),
      IsLaminar L.data.upper (L.rootUpper root) L.upperDiscs Δ ∧
      ∀ x, ∀ r : UpperRole (L.num x), r ≠ .south →
        f ⟨x, r⟩ '' sphere 0 1 = upperRim (L.turn x) r ∧
        Δ (L.upperIdx ⟨x, r⟩) = L.placedDisc x (f ⟨x, r⟩) := by
  classical
  choose f hc hb hs using fun a : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south} =>
    exists_closedBall_homeomorph (discMap (L.turn a.1.1) a.1.2) (discSides_lt a.2).1
      (discSides_lt a.2).2
  have hcd : ∀ a, f a '' closedBall 0 1 = upperDisc (L.turn a.1.1) a.1.2 := hc
  have hbd : ∀ a, f a '' ball 0 1 = upperInside (L.turn a.1.1) a.1.2 := hb
  let idx : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south} → Fin (g + 1) := fun a => L.upperIdx a.1
  have hidx : Function.Injective idx := fun a b h => Subtype.ext (L.upperIdx.injective h)
  let Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ :=
    Function.extend idx (fun a => L.placedDisc a.1.1 (f a)) fun _ v => v
  have hΔ : ∀ (a : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south}),
      Δ (L.upperIdx a.1) = L.placedDisc a.1.1 (f a) := fun a => hidx.extend_apply _ _ a
  have hrange : ∀ (a : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south}),
      range (Δ (L.upperIdx a.1)) =
      L.place a.1.1 '' upperDisc (L.turn a.1.1) a.1.2 := fun a => by
    rw [hΔ, L.range_placedDisc (hcd a)]
  have hball : ∀ (a : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south}),
      Δ (L.upperIdx a.1) '' {v | ‖(v : ℂ)‖ < 1} =
      L.place a.1.1 '' upperInside (L.turn a.1.1) a.1.2 := fun a => by
    rw [hΔ, L.image_placedDisc_ball (hbd a)]
  have hlong : ∀ (a : {a : Σ x, UpperRole (L.num x) // a.2 ≠ .south}) (i : Fin (g + 1)),
      i ∉ range L.upperIdx →
      Disjoint (L.data.upper i) (range (Δ (L.upperIdx a.1))) := by
    intro a i hi
    rw [hrange]
    refine disjoint_left.2 ?_
    rintro _ hw ⟨z, hz, rfl⟩
    rcases L.upper_cases (upperDisc_subset_strip _ hz) hw with ⟨r, rfl, -⟩ | ⟨r, -, hr⟩
    · exact hi ⟨_, rfl⟩
    · exact disjoint_left.1 (disjoint_stem_upperDisc r _) hr hz
  refine ⟨Δ, fun a : Σ x, UpperRole (L.num x) =>
      if h : a.2 ≠ .south then f ⟨a, h⟩ else Homeomorph.refl ℂ,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x r hr => ?_⟩
  · rintro ⟨a, h⟩
    exact L.rootUpper_notMem root ⟨_, h⟩
  · rintro _ ⟨a, rfl⟩
    simp only [hΔ]
    exact L.isEmbedding_placedDisc _ _
  · rintro _ ⟨a, rfl⟩
    simp only [hball]
    rw [L.upper_eq]
    exact image_mono (upperArc_subset_inside a.2)
  · rintro _ ⟨a, rfl⟩ i
    simp only [hball]
    by_cases hi : i ∈ range L.upperIdx
    · obtain ⟨⟨y, r⟩, rfl⟩ := hi
      rw [L.upper_eq, hrange]
      by_cases hy : y = a.1.1
      · subst hy
        rcases upperArc_upperDisc r a.1.2 with h | h
        · exact Or.inl (disjoint_image_of_injective (L.place _).injective h)
        · exact Or.inr (image_mono h)
      · refine Or.inl ((L.disjoint_strip hy).mono (image_mono ?_) (image_mono
          (upperDisc_subset_strip _)))
        obtain ⟨r', hr'⟩ := exists_upperDisc_of_upperArc (e := L.turn y) r
        exact hr'.trans (upperDisc_subset_strip _)
    · exact Or.inl (hlong a i hi)
  · rintro _ ⟨a, rfl⟩
    exact hlong a _ (L.rootUpper_notMem root)
  · rintro _ ⟨⟨⟨x, r⟩, hr⟩, rfl⟩ _ ⟨⟨⟨y, r'⟩, hr'⟩, rfl⟩ hne
    dsimp only
    rw [show range (Δ (L.upperIdx ⟨x, r⟩)) = _ from hrange ⟨⟨x, r⟩, hr⟩,
      show range (Δ (L.upperIdx ⟨y, r'⟩)) = _ from hrange ⟨⟨y, r'⟩, hr'⟩,
      show Δ (L.upperIdx ⟨x, r⟩) '' _ = _ from hball ⟨⟨x, r⟩, hr⟩,
      show Δ (L.upperIdx ⟨y, r'⟩) '' _ = _ from hball ⟨⟨y, r'⟩, hr'⟩]
    by_cases hxy : x = y
    · subst hxy
      rcases lt_trichotomy (rank r) (rank r') with h | h | h
      · exact Or.inr (Or.inl (image_mono (upperDisc_subset_inside hr hr' h)))
      · obtain rfl := rank_injective (r := r) (r' := r') hr hr' h
        exact absurd rfl hne
      · exact Or.inr (Or.inr (image_mono (upperDisc_subset_inside hr' hr h)))
    · exact Or.inl ((L.disjoint_strip hxy).mono (image_mono (upperDisc_subset_strip _))
        (image_mono (upperDisc_subset_strip _)))
  · rintro _ ⟨⟨⟨x, r⟩, hr⟩, rfl⟩ _ ⟨⟨⟨y, r'⟩, hr'⟩, rfl⟩ hne hsub
    dsimp only at hsub ⊢
    rw [show range (Δ (L.upperIdx ⟨x, r⟩)) = _ from hrange ⟨⟨x, r⟩, hr⟩,
      show Δ (L.upperIdx ⟨y, r'⟩) '' _ = _ from hball ⟨⟨y, r'⟩, hr'⟩]
    rw [show Δ (L.upperIdx ⟨y, r'⟩) '' _ = _ from hball ⟨⟨y, r'⟩, hr'⟩, L.upper_eq] at hsub
    obtain rfl : x = y := by
      by_contra hxy
      have hin : upperInside (L.turn y) r' ⊆ strip (L.turn y) (L.num y) :=
        (preimage_mono openRectangle_subset_rectangle).trans (upperDisc_subset_strip r')
      obtain ⟨t, ht⟩ := exists_upperDisc_of_upperArc (e := L.turn x) r
      exact disjoint_left.1 (L.disjoint_strip hxy)
        (mem_image_of_mem _ (upperDisc_subset_strip t (ht (left_mem_segment ℝ _ _))))
        (image_mono hin (hsub (mem_image_of_mem _ (left_mem_segment ℝ _ _))))
    have hsub' := (image_subset_image_iff (L.place x).injective).1 hsub
    exact image_mono (upperDisc_subset_inside hr hr'
      (rank_lt_of_subset hr hr' (fun h => hne (by subst h; rfl)) hsub'))
  · dsimp only
    rw [dif_pos hr]
    exact ⟨hs ⟨⟨x, r⟩, hr⟩, hΔ ⟨⟨x, r⟩, hr⟩⟩

end FloerAnalysis.BDC.StripLayout
