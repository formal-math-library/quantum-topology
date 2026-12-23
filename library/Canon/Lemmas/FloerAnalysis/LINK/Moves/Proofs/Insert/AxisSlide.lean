/-
Slides along the axis of a disc in the frontier of a side.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerEnd
import Canon.Lemmas.FloerAnalysis.BP.SegmentTube
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareShear
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow

/-!
# Slides along the axis of a disc

The surface is pushed along a segment of the real axis of a disc: the push is the identity on a
given closed set off the segment, carries the axis to itself in its order and moves given points
of the segment to given ones.  It is the end of an isotopy of the manifold which keeps the side.

## Main definitions

* `FloerAnalysis.Link.axisImage γ a b`: the image of a segment of the axis.
* `FloerAnalysis.Link.IsSidePush U e g`: a push of the surface which extends to the manifold.

## Main results

* `FloerAnalysis.Link.exists_axisSlide`: the slide.
* `FloerAnalysis.Link.exists_segmentDisc`: a disc about a segment off a closed set.
* `FloerAnalysis.Link.apply_of_segmentwise`: what passes along segments off one of two sets.
* `FloerAnalysis.Link.rel_of_moves`: so segments are moved to each other by such moves.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open MOV

/-- An open set which holds a segment holds a longer one. -/
theorem exists_Icc_subset_of_isOpen {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (h : Icc a b ⊆ U) : ∃ l < a, ∃ r, b < r ∧ Icc l r ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hU h
  refine ⟨a - δ, by linarith, b + δ, by linarith, fun x hx => hsub ?_⟩
  refine mem_cthickening_of_dist_le x (max a (min x b)) δ _
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_
  obtain ⟨h1, h2⟩ := hx
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [max_le (show a ≤ x + δ by linarith)
      ((min_le_left x b).trans (show x ≤ x + δ by linarith))]
  · linarith [le_max_right a (min x b), le_min (show x - δ ≤ x by linarith)
      (show x - δ ≤ b by linarith)]

/-- Two closed sets `X`, `Y` are disjoint in a segment.  What passes between points off `X`
whenever the segment between them misses `X` or misses `Y` passes from one end of the segment to
the other. -/
private theorem apply_of_segmentwise_le {X Y : Set ℝ} (hX : IsClosed X) (hY : IsClosed Y) {m M : ℝ}
    (hmM : m ≤ M) (hXY : ∀ x ∈ Icc m M, x ∈ X → x ∉ Y) {G : ℝ → Prop}
    (hstep : ∀ x ∈ Icc m M, ∀ y ∈ Icc m M, x ≤ y → x ∉ X → y ∉ X →
      (Disjoint (Icc x y) X ∨ Disjoint (Icc x y) Y) → G x → G y)
    (hm : m ∉ X) (hM : M ∉ X) (h : G m) : G M := by
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ x ∈ Icc m M, ∀ y ∈ Icc m M,
      x ∈ X → y ∈ Y → δ < |x - y| := by
    obtain ⟨δ, hδ, hd⟩ := (isCompact_Icc (a := m) (b := M)).inter_right hX
      |>.exists_cthickening_subset_open hY.isOpen_compl fun x hx => hXY x hx.1 hx.2
    refine ⟨δ, hδ, fun x hx y _ hxX hyY => not_le.1 fun hle => hd ?_ hyY⟩
    exact mem_cthickening_of_dist_le y x δ _ ⟨hx, hxX⟩ (by rwa [Real.dist_eq, abs_sub_comm])
  let P : ℝ → Prop := fun x =>
    (x ∉ X ∧ G x) ∨ ∃ q ∈ Icc m x, q ∉ X ∧ G q ∧ Disjoint (Icc q x) Y
  have hgo : ∀ x ∈ Icc m M, ∀ y ∈ Icc m M, x ≤ y → y ≤ x + δ → P x → P y := by
    intro x hx y hy hxy hyd hP
    by_cases hfree : Disjoint (Icc x y) X
    · have hxX : x ∉ X := disjoint_left.1 hfree (left_mem_Icc.2 hxy)
      have hyX : y ∉ X := disjoint_left.1 hfree (right_mem_Icc.2 hxy)
      have hGx : G x := hP.elim And.right fun ⟨q, hq, hqX, hGq, hd⟩ =>
        hstep q ⟨hq.1, hq.2.trans hx.2⟩ x hx hq.2 hqX hxX (Or.inr hd) hGq
      exact Or.inl ⟨hyX, hstep x hx y hy hxy hxX hyX (Or.inl hfree) hGx⟩
    · obtain ⟨p, hp, hpX⟩ := not_disjoint_iff.1 hfree
      have hY' : Disjoint (Icc x y) Y := disjoint_left.2 fun q hq hqY => by
        have h1 := hsep p ⟨hx.1.trans hp.1, hp.2.trans hy.2⟩ q
          ⟨hx.1.trans hq.1, hq.2.trans hy.2⟩ hpX hqY
        have h2 : |p - q| ≤ δ := abs_le.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
        linarith
      rcases hP with ⟨hxX, hGx⟩ | ⟨q, hq, hqX, hGq, hd⟩
      · exact Or.inr ⟨x, ⟨hx.1, hxy⟩, hxX, hGx, hY'⟩
      · refine Or.inr ⟨q, ⟨hq.1, hq.2.trans hxy⟩, hqX, hGq, ?_⟩
        rw [← Icc_union_Icc_eq_Icc hq.2 hxy]
        exact hd.union_left hY'
  have key : ∀ n : ℕ, ∀ x ∈ Icc m M, x ≤ m + n * δ → P x := by
    intro n
    induction n with
    | zero =>
      intro x hx hle
      obtain rfl : x = m := le_antisymm (by simpa using hle) hx.1
      exact Or.inl ⟨hm, h⟩
    | succ n ih =>
      intro x hx hle
      push_cast at hle
      have h0 : max m (x - δ) ∈ Icc m M :=
        ⟨le_max_left _ _, max_le hmM (by linarith [hx.2])⟩
      refine hgo _ h0 x hx (max_le hx.1 (by linarith)) ?_ (ih _ h0 (max_le ?_ ?_))
      · linarith [le_max_right m (x - δ)]
      · exact le_add_of_nonneg_right (by positivity)
      · linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((M - m) / δ)
  rcases key n M (right_mem_Icc.2 hmM) (by rw [div_le_iff₀ hδ] at hn; linarith) with h | h
  · exact h.2
  · obtain ⟨q, hq, hqX, hGq, hd⟩ := h
    exact hstep q hq M (right_mem_Icc.2 hmM) hq.2 hqX hM (Or.inr hd) hGq

/-- What passes between points off `X` of a segment, in either direction, whenever the segment
between them misses `X` or misses `Y`, passes between any two points off `X`. -/
theorem apply_of_segmentwise {X Y : Set ℝ} (hX : IsClosed X) (hY : IsClosed Y) {m M : ℝ}
    (hXY : ∀ x ∈ Icc m M, x ∈ X → x ∉ Y) {G : ℝ → Prop}
    (hstep : ∀ x ∈ Icc m M, ∀ y ∈ Icc m M, x ∉ X → y ∉ X →
      (Disjoint (uIcc x y) X ∨ Disjoint (uIcc x y) Y) → G x → G y)
    {a b : ℝ} (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) (haX : a ∉ X) (hbX : b ∉ X) (h : G a) :
    G b := by
  rcases le_total a b with hab | hab
  · refine apply_of_segmentwise_le hX hY hab (fun x hx => hXY x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
      (fun x hx y hy hxy hxX hyX hd => hstep x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ y
        ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩ hxX hyX ?_) haX hbX h
    rwa [uIcc_of_le hxy]
  · refine apply_of_segmentwise_le (G := fun x => G x → G b) hX hY hab
      (fun x hx => hXY x ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩)
      (fun x hx y hy hxy hxX hyX hd hx' hy' => hx' (hstep y ⟨hb.1.trans hy.1, hy.2.trans ha.2⟩ x
        ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩ hyX hxX ?_ hy')) hbX haX id h
    rwa [uIcc_of_ge hxy]

/-- Two closed sets `X`, `Y` are disjoint.  What passes between segments of the open interval off
`X`, whenever the segment they span misses `X` or misses `Y`, passes between any two segments of
the interval off `X`. -/
theorem rel_of_moves {X Y : Set ℝ} (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    {R : ℝ → ℝ → Prop}
    (hmove : ∀ {u v u' v' : ℝ}, -1 < u → u < v → v < 1 → -1 < u' → u' < v' → v' < 1 →
      Disjoint (Icc u v) X → Disjoint (Icc u' v') X →
      (Disjoint (Icc (min u u') (max v v')) X ∨ Disjoint (Icc (min u u') (max v v')) Y) →
      R u v → R u' v')
    {u v s t : ℝ} (hu : -1 < u) (huv : u < v) (hv : v < 1) (huX : Disjoint (Icc u v) X)
    (hs : -1 < s) (hst : s < t) (ht : t < 1) (hsX : Disjoint (Icc s t) X) (h : R u v) :
    R s t := by
  have hI : ∀ {x}, x ∈ Icc (min s u) (max s u) → -1 < x ∧ x < 1 := fun {x} hx =>
    ⟨(lt_min hs hu).trans_le hx.1, hx.2.trans_lt (max_lt (hst.trans ht) (huv.trans hv))⟩
  let G : ℝ → Prop := fun x => ∃ b, x < b ∧ b < 1 ∧ Disjoint (Icc x b) X ∧ R x b
  have hG : G s := by
    refine apply_of_segmentwise hX hY (fun _ _ hx => disjoint_left.1 hXY hx) ?_ (a := u)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      (disjoint_left.1 huX (left_mem_Icc.2 huv.le))
      (disjoint_left.1 hsX (left_mem_Icc.2 hst.le)) ⟨v, huv, hv, huX, h⟩
    intro x hx y hy hxX hyX hfree ⟨b, hxb, hb1, hbX, hR⟩
    have hgo : ∀ A, IsClosed A → Disjoint (uIcc x y) A →
        (∀ a c, Disjoint (Icc a c) A → Disjoint (Icc a c) X ∨ Disjoint (Icc a c) Y) → G y := by
      intro A hA hd hside
      have hopen : IsOpen (Xᶜ ∩ Aᶜ ∩ Iio 1) :=
        (hX.isOpen_compl.inter hA.isOpen_compl).inter isOpen_Iio
      obtain ⟨l₁, hl₁, c₁, hc₁, hsub₁⟩ := exists_Icc_subset_of_isOpen hopen (le_refl x)
        fun z hz => by
          rw [le_antisymm hz.2 hz.1]
          exact ⟨⟨hxX, disjoint_left.1 hd left_mem_uIcc⟩, (hI hx).2⟩
      obtain ⟨l₂, hl₂, c₂, hc₂, hsub₂⟩ := exists_Icc_subset_of_isOpen hopen (le_refl y)
        fun z hz => by
          rw [le_antisymm hz.2 hz.1]
          exact ⟨⟨hyX, disjoint_left.1 hd right_mem_uIcc⟩, (hI hy).2⟩
      have hs₁ : ∀ z ∈ Icc x (min b c₁), z ∈ Xᶜ ∩ Aᶜ ∩ Iio 1 := fun z hz =>
        hsub₁ ⟨hl₁.le.trans hz.1, hz.2.trans (min_le_right _ _)⟩
      have hs₂ : ∀ z ∈ Icc y c₂, z ∈ Xᶜ ∩ Aᶜ ∩ Iio 1 := fun z hz =>
        hsub₂ ⟨hl₂.le.trans hz.1, hz.2⟩
      have hb₁ : min b c₁ < 1 := (min_le_left _ _).trans_lt hb1
      have hX₁ : Disjoint (Icc x (min b c₁)) X := disjoint_left.2 fun z hz => (hs₁ z hz).1.1
      have hX₂ : Disjoint (Icc y c₂) X := disjoint_left.2 fun z hz => (hs₂ z hz).1.1
      have hR₁ : R x (min b c₁) := hmove (hI hx).1 hxb hb1 (hI hx).1 (lt_min hxb hc₁) hb₁ hbX hX₁
        (Or.inl (by rwa [min_self, max_eq_left (min_le_left _ _)])) hR
      have hc₂1 : c₂ < 1 := (hs₂ c₂ (right_mem_Icc.2 hc₂.le)).2
      refine ⟨c₂, hc₂, hc₂1, hX₂, hmove (hI hx).1 (lt_min hxb hc₁) hb₁ (hI hy).1 hc₂ hc₂1 hX₁ hX₂
        (hside _ _ (disjoint_left.2 fun z hz => ?_)) hR₁⟩
      rcases le_total z (max x y) with hzm | hzm
      · exact disjoint_left.1 hd ⟨hz.1, hzm⟩
      · rcases le_max_iff.1 hz.2 with hzb | hzb
        · exact (hs₁ z ⟨(le_max_left _ _).trans hzm, hzb⟩).1.2
        · exact (hs₂ z ⟨(le_max_right _ _).trans hzm, hzb⟩).1.2
    rcases hfree with hd | hd
    · exact hgo X hX hd fun _ _ => Or.inl
    · exact hgo Y hY hd fun _ _ => Or.inr
  obtain ⟨b, hsb, hb1, hbX, hR⟩ := hG
  refine hmove hs hsb hb1 hs hst ht hbX hsX (Or.inl ?_) hR
  rw [min_self]
  refine disjoint_left.2 fun z hz => ?_
  rcases le_max_iff.1 hz.2 with hzb | hzb
  · exact disjoint_left.1 hbX ⟨hz.1, hzb⟩
  · exact disjoint_left.1 hsX ⟨hz.1, hzb⟩

section

variable {S : Type*}

/-- The image under `γ` of the segment of the real axis from `a` to `b`. -/
def axisImage (γ : ℂ → S) (a b : ℝ) : Set S := γ '' (((↑) : ℝ → ℂ) '' Icc a b)

/-- A point of a segment of the axis. -/
theorem mem_axisImage {γ : ℂ → S} {a b x : ℝ} (hx : x ∈ Icc a b) : γ x ∈ axisImage γ a b :=
  mem_image_of_mem γ (mem_image_of_mem _ hx)

/-- What holds at every point of the segment holds on its image. -/
theorem forall_mem_axisImage {γ : ℂ → S} {a b : ℝ} {p : S → Prop} :
    (∀ y ∈ axisImage γ a b, p y) ↔ ∀ x ∈ Icc a b, p (γ x) := by
  exact ⟨fun h x hx => h _ (mem_axisImage hx), fun h y ⟨_, ⟨x, hx, rfl⟩, hy⟩ => hy ▸ h x hx⟩

/-- The image of a smaller segment is smaller. -/
theorem axisImage_mono (γ : ℂ → S) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    axisImage γ a b ⊆ axisImage γ a' b' :=
  image_mono (image_mono (Icc_subset_Icc ha hb))

/-- Segments apart have disjoint images under a map injective on the axis. -/
theorem disjoint_axisImage {γ : ℂ → S} {O : Set ℂ} (hinj : InjOn γ O) {a b a' b' : ℝ}
    (hO : ∀ x ∈ Icc a b, (x : ℂ) ∈ O) (hO' : ∀ x ∈ Icc a' b', (x : ℂ) ∈ O) (hlt : b < a') :
    Disjoint (axisImage γ a b) (axisImage γ a' b') := by
  refine disjoint_left.2 ?_
  rw [forall_mem_axisImage]
  rintro x hx ⟨_, ⟨y, hy, rfl⟩, he⟩
  have := Complex.ofReal_injective (hinj (hO' y hy) (hO x hx) he)
  linarith [hx.2, hy.1]

end

variable {M : Canon.ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {U : Set M.carrier} {e : S → M.carrier}

/-- The push `g` of the surface preserves orientation and is the end of an isotopy of the manifold
which keeps the side. -/
def IsSidePush (U : Set M.carrier) (e : S → M.carrier)
    (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : Prop :=
  (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det) ∧
    ∃ Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => Φ p.1 p.2) ∧
        (∀ q, Φ 0 q = q) ∧ (∀ t, Φ t '' U = U) ∧ ∀ y, Φ 1 (e y) = e (g y)

variable (hU : IsSide U) (hemb : IsEmbedding e) (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
  (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr : range e = frontier U)
  {γ : ℂ → S} {O : Set ℂ} (hγ : BP.IsDisc γ O)

include hU hemb he himm hr hγ

/-- **The slide along the axis.**  A closed set off a segment of the axis is fixed, points of the
segment are moved in their order to given ones, and the axis goes to itself in its order. -/
theorem exists_axisSlide {n : ℕ} {l r : ℝ} (hlr : l ≤ r) (hO : ∀ x ∈ Icc l r, (x : ℂ) ∈ O)
    {C : Set S} (hC : IsClosed C) (hlC : ∀ x ∈ Icc l r, γ x ∉ C) {p q : Fin n → ℝ}
    (hp : StrictMono p) (hq : StrictMono q) (hpI : ∀ i, p i ∈ Ioo l r)
    (hqI : ∀ i, q i ∈ Ioo l r) :
    ∃ (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (θ : ℝ → ℝ), IsSidePush U e g ∧ (∀ y ∈ C, g y = y) ∧
      StrictMono θ ∧ (∀ i, θ (p i) = q i) ∧ (∀ x ∉ Ioo l r, θ x = x) ∧
      (∀ x : ℝ, (x : ℂ) ∈ O → g (γ x) = γ (θ x)) ∧
      ∀ a b : ℝ, a ≤ b → (∀ x ∈ Icc a b, (x : ℂ) ∈ O) →
        g '' axisImage γ a b = axisImage γ (θ a) (θ b) := by
  obtain ⟨θ, hθ, hθp⟩ := exists_supportedFamily_monotone hp hq hpI hqI
  obtain ⟨δ, hδ, hsub⟩ := hγ.exists_tube hlr hO (C := C) (p := fun _ => False) fun x hx => by
    filter_upwards [(hγ.contMDiffOn.continuousOn.continuousAt (hγ.isOpen.mem_nhds (hO x hx)))
      |>.preimage_mem_nhds (hC.isOpen_compl.mem_nhds (hlC x hx))] with z hz using hz
  set O' : Set ℂ := O ∩ γ ⁻¹' Cᶜ
  have hO' : IsOpen O' :=
    hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen hC.isOpen_compl
  have hγ' : BP.IsDisc γ O' := ⟨hO', hγ.contMDiffOn.mono inter_subset_left,
    hγ.injOn.mono inter_subset_left, fun z hz => hγ.det_pos z hz.1⟩
  obtain ⟨Θ, hΘ, -, -, hΘeq⟩ := exists_supportedFamily_fst (c := -δ) (c' := 0) (d' := 0) (d := δ)
    hθ (by linarith) (by linarith)
  have hΘ' : Manifold.IsSupportedFamily O' Θ := hΘ.mono fun z hz =>
    ⟨(hsub z ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
        (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩)).1, fun hzC =>
      (hsub z ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
        (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩)).2 hzC⟩
  obtain ⟨g, Φ, hg, hgψ, hgfix, hΦ, hΦ0, hΦU, hΦe⟩ :=
    exists_ambientIsotopy hU hemb he himm hr hγ' hΘ'
  have hfixθ : ∀ x ∉ Ioo l r, θ 1 x = x := fun x hx => hθ.eq_of_notMem 1 hx
  have hgγ : ∀ x : ℝ, (x : ℂ) ∈ O → g (γ x) = γ (θ 1 x) := fun x hx => by
    by_cases hx' : (x : ℂ) ∈ O'
    · rw [hgψ _ hx', show ((θ 1 x : ℝ) : ℂ) = ⟨θ 1 x, 0⟩ from rfl,
        show ((x : ℝ) : ℂ) = ⟨x, 0⟩ from rfl, hΘeq 1 x 0 ⟨le_rfl, le_rfl⟩]
    · rw [hfixθ x fun hI => hx' ⟨hx, hlC x (Ioo_subset_Icc_self hI)⟩, hgfix]
      rintro ⟨z, hz, hzx⟩
      exact hx' (hγ.injOn hz.1 hx hzx ▸ hz)
  have hθc : Continuous (θ 1) := (hθ.contDiff 1).continuous
  have hθm : StrictMono (θ 1) := strictMono_supportedFamily hθ 1
  refine ⟨g, θ 1, ⟨fun x => hg x (mem_univ x), Φ, hΦ, hΦ0, hΦU, hΦe⟩,
    fun y hy => hgfix y ?_, hθm, hθp, hfixθ, hgγ, fun a b hab hab' => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz.2 hy
  · rw [axisImage, axisImage, ← hθc.continuousOn.image_Icc_of_monotoneOn hab
      (hθm.monotone.monotoneOn _), image_image, image_image, image_image, image_image]
    exact image_congr fun x hx => hgγ x (hab' x hx)

/-- **A segment moved to another.**  When the axis from `-1` to `1` misses a closed set along the
segment spanned by two segments inside, a slide fixing the set carries one segment to the other,
and the rest of the axis on either side to the rest. -/
theorem exists_segmentSlide {C : Set S} (hC : IsClosed C) {u v u' v' : ℝ}
    (hI : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ O) (hu : -1 < u) (huv : u < v) (hv : v < 1)
    (hu' : -1 < u') (huv' : u' < v') (hv' : v' < 1)
    (hfree : ∀ x ∈ Icc (min u u') (max v v'), γ x ∉ C) :
    ∃ g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsSidePush U e g ∧ (∀ y ∈ C, g y = y) ∧
      g (γ u) = γ u' ∧ g (γ v) = γ v' ∧ g '' axisImage γ u v = axisImage γ u' v' ∧
      g '' axisImage γ (-1) u = axisImage γ (-1) u' ∧
      g '' axisImage γ v 1 = axisImage γ v' 1 := by
  have hopen : IsOpen (((↑) : ℝ → ℂ) ⁻¹' (O ∩ γ ⁻¹' Cᶜ) ∩ Ioo (-1) 1) :=
    ((hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen hC.isOpen_compl).preimage
      Complex.continuous_ofReal).inter isOpen_Ioo
  have h1 := min_le_left u u'; have h2 := min_le_right u u'
  have h3 := le_max_left v v'; have h4 := le_max_right v v'
  obtain ⟨l, hl, r', hr', hlr⟩ := exists_Icc_subset_of_isOpen hopen
    (show min u u' ≤ max v v' by linarith) fun x hx => by
      have hx' : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(lt_min hu hu').trans_le hx.1, hx.2.trans_lt (max_lt hv hv')⟩
      exact ⟨⟨hI x (Ioo_subset_Icc_self hx'), hfree x hx⟩, hx'⟩
  obtain ⟨g, θ, hg, hgC, -, hθp, hθfix, hgγ, hgI⟩ := exists_axisSlide hU hemb he himm hr hγ
    (n := 2) (l := l) (r := r') (by linarith) (fun x hx => (hlr hx).1.1) hC
    (fun x hx => (hlr hx).1.2) (p := ![u, v]) (q := ![u', v'])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using huv)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using huv')
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
    fun i => by fin_cases i <;> simp <;> constructor <;> linarith
  have hθu : θ u = u' := hθp 0
  have hθv : θ v = v' := hθp 1
  have hl1 : -1 < l := (hlr (left_mem_Icc.2 (by linarith))).2.1
  have hr1 : r' < 1 := (hlr (right_mem_Icc.2 (by linarith))).2.2
  have hθm : θ (-1) = -1 := hθfix _ fun hh => by linarith [hh.1]
  have hθ1 : θ 1 = 1 := hθfix _ fun hh => by linarith [hh.2]
  have hsub : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → ∀ x ∈ Icc a b, (x : ℂ) ∈ O := fun ha hb x hx =>
    hI x ⟨ha.trans hx.1, hx.2.trans hb⟩
  refine ⟨g, hg, hgC, by rw [hgγ u (hI u ⟨hu.le, by linarith⟩), hθu],
    by rw [hgγ v (hI v ⟨by linarith, hv.le⟩), hθv], ?_, ?_, ?_⟩
  · rw [hgI u v huv.le (hsub hu.le hv.le), hθu, hθv]
  · rw [hgI _ _ hu.le (hsub le_rfl (by linarith)), hθm, hθu]
  · rw [hgI _ _ hv.le (hsub (by linarith) le_rfl), hθv, hθ1]

/-- **A disc about a segment.**  About a segment of the axis off a closed set there is a disc off
it which shows the two ends at given points of the line. -/
theorem exists_segmentDisc {u v : ℝ} (huv : u < v) (hO : ∀ x ∈ Icc u v, (x : ℂ) ∈ O) {C : Set S}
    (hC : IsClosed C) (huC : Disjoint (axisImage γ u v) C) {a b : ℝ} (hab : a < b) :
    ∃ ψ O', BP.IsDisc ψ O' ∧ closedBall (0 : ℂ) 2 ⊆ O' ∧
      Disjoint (ψ '' closedBall (0 : ℂ) 2) C ∧ ψ a = γ u ∧ ψ b = γ v ∧
        axisImage ψ a b = axisImage γ u v := by
  have hopen : IsOpen (((↑) : ℝ → ℂ) ⁻¹' (O ∩ γ ⁻¹' Cᶜ)) :=
    (hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen hC.isOpen_compl).preimage
      Complex.continuous_ofReal
  obtain ⟨l, hl, r, hr', hlr⟩ := exists_Icc_subset_of_isOpen hopen huv.le fun x hx =>
    ⟨hO x hx, disjoint_left.1 huC (mem_axisImage hx)⟩
  set W : Set ℂ := O ∩ γ ⁻¹' Cᶜ
  have hW : IsOpen W :=
    hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen hC.isOpen_compl
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW (u : ℂ) (hlr ⟨hl.le, by linarith⟩)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε < ρ ∧ u + a * ε ∈ Ioo l r ∧
      u + b * ε ∈ Ioo l r := by
    have h0 : ∀ c : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), u + c * ε ∈ Ioo l r := fun c =>
      nhdsWithin_le_nhds <| (show Continuous fun ε : ℝ => u + c * ε by fun_prop).continuousAt
        |>.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < ρ / 2 by positivity)),
      h0 a, h0 b] with ε h1 h2 h3 h4
    exact ⟨h1, by linarith, h3, h4⟩
  obtain ⟨ε, hε, hερ, ha, hb⟩ := hev.exists
  obtain ⟨g, θ, hg, hgC, -, hθp, -, hgγ, hgI⟩ := exists_axisSlide hU hemb he himm hr hγ
    (n := 2) (l := l) (r := r) (by linarith) (fun x hx => (hlr hx).1) hC
    (fun x hx => (hlr hx).2) (p := ![u + a * ε, u + b * ε]) (q := ![u, v])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using by nlinarith)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using huv)
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> constructor <;> simp <;> linarith)
  set A : ℂ → ℂ := fun z => (u : ℂ) + (ε : ℂ) * z
  have hA : ∀ z ∈ closedBall (0 : ℂ) 2, A z ∈ W := fun z hz => hρW <| by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, show A z - u = (ε : ℂ) * z by simp [A], norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hε.le]
    nlinarith [norm_nonneg z]
  have hval : ∀ c : ℝ, u + c * ε ∈ Ioo l r → g (γ (A c)) = γ (θ (u + c * ε)) := fun c hc => by
    rw [show A c = ((u + c * ε : ℝ) : ℂ) by simp [A, mul_comm]]
    exact hgγ _ (hlr (Ioo_subset_Icc_self hc)).1
  refine ⟨g ∘ fun z => γ (A z), A ⁻¹' O,
    (HS.isDisc_comp_affine hγ (u : ℂ) hε).comp_diffeomorph g hg.1, fun z hz => (hA z hz).1,
    disjoint_left.2 ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hzC
    exact (hA z hz).2 (show γ (A z) ∈ C by
      have hg' : g (g (γ (A z))) = g (γ (A z)) := hgC _ hzC
      rw [← g.injective hg']
      exact hzC)
  · exact (hval a ha).trans (by rw [show θ (u + a * ε) = u from hθp 0])
  · exact (hval b hb).trans (by rw [show θ (u + b * ε) = v from hθp 1])
  · have himage : axisImage (g ∘ fun z => γ (A z)) a b =
        g '' axisImage γ (u + a * ε) (u + b * ε) := by
      have h1 : (fun x : ℝ => ε * x + u) '' Icc a b = Icc (u + a * ε) (u + b * ε) := by
        rw [image_affine_Icc' hε]
        congr 1 <;> ring
      rw [axisImage, axisImage, ← h1, image_image, image_image, image_image, image_image]
      refine image_congr fun x _ => ?_
      simp [A, add_comm]
    rw [himage, hgI _ _ (by nlinarith) fun x hx =>
      (hlr ⟨ha.1.le.trans hx.1, hx.2.trans hb.2.le⟩).1,
      show θ (u + a * ε) = u from hθp 0, show θ (u + b * ε) = v from hθp 1]

end FloerAnalysis.Link

end
