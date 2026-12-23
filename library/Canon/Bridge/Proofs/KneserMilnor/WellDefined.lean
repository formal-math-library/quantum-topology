/-
The connected sum of compact connected oriented three-manifolds is well defined.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSums
import Canon.Bridge.Proofs.KneserMilnor.DoubleCap
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Orientation

/-!
# The connected sum is well defined

Two connected sums of the same compact connected oriented three-manifolds are homeomorphic by an
orientation-preserving homeomorphism.  By the disc theorem moves carry the balls of the first sum
to those of the second, up to the antipodal map; the signs of the coordinates make this the same
map on both sides, so that the moves agree on the spheres.

* `KneserMilnor.IsSumBy.exists_compl_ball`, `KneserMilnor.IsSumBy.eq_iff_on_sphere`: a sum is the
  union of the complements of the two unit balls, glued along the spheres.
* `KneserMilnor.homeomorphic_of_isConnectedSum`
-/

open Set Metric Filter Topology Function TopManifold

noncomputable section

universe u

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {A B P : OrientedManifold.{u} 3} {i₁ : E3 → A.carrier} {i₂ : E3 → B.carrier}
  {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}

/-- The inversion fixes the unit sphere. -/
private theorem inversion_of_norm_one {x : E3} (hx : ‖x‖ = 1) :
    EuclideanGeometry.inversion 0 1 x = x := by
  rw [inversion_eq_smul, hx]
  simp

/-- A point off the open unit ball of coordinates is not the centre. -/
private theorem ne_center {X : Type*} {i : E3 → X} {a : X} (ha : a ∉ i '' ball 0 1) : a ≠ i 0 :=
  fun h => ha ⟨0, mem_ball_self one_pos, h.symm⟩

/-- A sum is covered by the complements of the two open balls. -/
theorem IsSumBy.exists_compl_ball (h : IsSumBy i₁ i₂ j₁ j₂) (p : P.carrier) :
    (∃ a, a ∉ i₁ '' ball 0 1 ∧ j₁ a = p) ∨ ∃ b, b ∉ i₂ '' ball 0 1 ∧ j₂ b = p := by
  -- an inverted point of the open ball is outside the other ball
  have key : ∀ x : E3, x ≠ 0 → ‖x‖ < 1 →
      i₂ (EuclideanGeometry.inversion 0 1 x) ∉ i₂ '' ball 0 1 := by
    intro x hx hx1
    rw [h.chart₂.injective.mem_set_image, mem_ball_zero_iff, norm_inversion, not_lt,
      le_div_iff₀ (norm_pos_iff.2 hx)]
    linarith
  rcases h.cover.symm.subset (mem_univ p) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · by_cases haB : a ∈ i₁ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := haB
      have hx0 : x ≠ 0 := fun e => ha (by rw [e]; rfl)
      exact .inr ⟨_, key x hx0 (mem_ball_zero_iff.1 hx), (h.glue x hx0).symm⟩
    · exact .inl ⟨a, haB, rfl⟩
  · by_cases hbB : b ∈ i₂ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hbB
      have hx0 : x ≠ 0 := fun e => hb (by rw [e]; rfl)
      refine .inl ⟨i₁ (EuclideanGeometry.inversion 0 1 x), ?_, ?_⟩
      · rw [h.chart₁.injective.mem_set_image, mem_ball_zero_iff, norm_inversion, not_lt,
          le_div_iff₀ (norm_pos_iff.2 hx0)]
        linarith [mem_ball_zero_iff.1 hx]
      · rw [h.glue _ (inversion_ne_zero hx0),
          EuclideanGeometry.inversion_inversion _ one_ne_zero]
    · exact .inr ⟨b, hbB, rfl⟩

/-- The complements of the two open balls meet in the spheres. -/
theorem IsSumBy.eq_iff_on_sphere (h : IsSumBy i₁ i₂ j₁ j₂) {a : A.carrier} {b : B.carrier}
    (ha : a ∉ i₁ '' ball 0 1) (hb : b ∉ i₂ '' ball 0 1) :
    j₁ a = j₂ b ↔ ∃ x : E3, ‖x‖ = 1 ∧ i₁ x = a ∧ i₂ x = b := by
  constructor
  · intro hab
    obtain ⟨x, hx, rfl, rfl⟩ := h.exists_of_eq (ne_center ha) (ne_center hb) hab
    rw [h.chart₁.injective.mem_set_image, mem_ball_zero_iff, not_lt] at ha
    rw [h.chart₂.injective.mem_set_image, mem_ball_zero_iff, norm_inversion, not_lt,
      le_div_iff₀ (norm_pos_iff.2 hx), one_mul] at hb
    exact ⟨x, le_antisymm hb ha, rfl, by rw [inversion_of_norm_one (le_antisymm hb ha)]⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    rw [h.glue x (norm_pos_iff.1 (by rw [hx]; exact one_pos)), inversion_of_norm_one hx]

/-- An orientation-preserving homeomorphism keeps the sign of coordinates. -/
private theorem isPositive_iff_of_move {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) {o : TopManifold.Orientation 3 M} {g : M ≃ₜ M}
    (hg : o.PreservesOn o g univ) {i k : E3 → M} (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (hgi : ∀ z ∈ closedBall (0 : E3) 1, g (i z) = k z) : IsPositive o i ↔ IsPositive o k := by
  have := hM.t2Space
  set x : Space3.{u} := ⟨0⟩
  have hc : Carries (localClass o) (localClass o) g ((i ∘ ULift.down) x) :=
    (preservesOn_iff hM hM isOpen_univ
      (g.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 hg _ (mem_univ _)
      (mem_manifoldInterior_of_chart hi _)
  have hev : g ∘ i ∘ ULift.down =ᶠ[𝓝 x] k ∘ ULift.down := by
    filter_upwards [(isOpen_ball.preimage continuous_uliftDown).mem_nhds
      (show x ∈ ULift.down ⁻¹' ball (0 : E3) 1 from mem_ball_self one_pos)] with z hz
    exact hgi z.down (ball_subset_closedBall hz)
  refine ⟨fun h => isPositive_of_carries hM hk (((h x).comp hc).congr hev), fun h => ?_⟩
  refine (isPositive_or_isNegative hM hi).resolve_right fun hn => ?_
  exact not_isNegative_of_isPositive hM hk h
    (isNegative_of_carries hM hk (((hn x).comp hc).congr hev))

/-- Moves which carry the balls of one sum to those of another, keeping the coordinates up to
signs, have the same sign. -/
private theorem sign_eq {P' : OrientedManifold.{u} 3} {i₁' : E3 → A.carrier}
    {i₂' : E3 → B.carrier} {j₁' : A.carrier → P'.carrier} {j₂' : B.carrier → P'.carrier}
    (h : IsSumBy i₁ i₂ j₁ j₂) (h' : IsSumBy i₁' i₂' j₁' j₂')
    {G₁ : A.carrier ≃ₜ A.carrier} (hG₁ : A.orientation.PreservesOn A.orientation G₁ univ)
    {G₂ : B.carrier ≃ₜ B.carrier} (hG₂ : B.orientation.PreservesOn B.orientation G₂ univ)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : ∀ z ∈ closedBall (0 : E3) 1, G₁ (i₁ z) = i₁' (σ₁ • z))
    (h₂ : ∀ z ∈ closedBall (0 : E3) 1, G₂ (i₂ z) = i₂' (σ₂ • z)) : σ₁ = σ₂ := by
  have main : ∀ {C : OrientedManifold.{u} 3} {i k : E3 → C.carrier} {G : C.carrier ≃ₜ C.carrier}
      {σ : ℝ}, C.orientation.PreservesOn C.orientation G univ → IsOpenEmbedding i →
      IsOpenEmbedding k → (σ = 1 ∨ σ = -1) →
      (∀ z ∈ closedBall (0 : E3) 1, G (i z) = k (σ • z)) →
      (IsPositive C.orientation i ↔ (σ = 1 ↔ IsPositive C.orientation k)) := by
    intro C i k G σ hG hi hk hσ hGi
    have hC := C.isTopologicalManifold
    have hne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hks : IsOpenEmbedding fun v => k (σ • v) :=
      hk.comp (Homeomorph.smulOfNeZero (α := E3) σ hne).isOpenEmbedding
    rw [isPositive_iff_of_move hC hG hi hks hGi]
    rcases hσ with rfl | rfl
    · simp
    · simp only [show ((-1 : ℝ) = 1) ↔ False by norm_num, false_iff]
      refine ⟨fun h hp => not_isNegative_of_isPositive hC hks h
        (hp.comp_neg (carries_smul_of_neg (by norm_num))), fun h => ?_⟩
      exact ((isPositive_or_isNegative hC hk).resolve_left h).comp_neg
        (carries_smul_of_neg (by norm_num))
  have e₁ := main hG₁ h.chart₁ h'.chart₁ hσ₁ h₁
  have e₂ := main hG₂ h.chart₂ h'.chart₂ hσ₂ h₂
  have hAB : ∀ {Q : OrientedManifold.{u} 3} {a : E3 → A.carrier} {b : E3 → B.carrier}
      {u : A.carrier → Q.carrier} {v : B.carrier → Q.carrier}, IsSumBy a b u v →
      (IsPositive A.orientation a ↔ ¬ IsPositive B.orientation b) := by
    intro Q a b u v hd
    rcases opposite_of_glued hd.chart₁ hd.chart₂ hd.piece₁ hd.piece₂ hd.preserves₁ hd.preserves₂
      hd.glue with ⟨p, n⟩ | ⟨n, p⟩
    · exact iff_of_true p fun p' =>
        not_isNegative_of_isPositive B.isTopologicalManifold hd.chart₂ p' n
    · exact iff_of_false (fun p' =>
        not_isNegative_of_isPositive A.isTopologicalManifold hd.chart₁ p' n) (not_not_intro p)
  have hP := hAB h
  have hP' := hAB h'
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;>
    first | rfl | (simp only [hne, true_iff, false_iff] at e₁ e₂; exfalso; tauto)

/-- Compact presentations of two Hausdorff spaces with the same fibres give a homeomorphism. -/
private theorem exists_homeomorph_of_fibres {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace X] [T2Space Y] [T2Space Z]
    {p : X → Y} {q : X → Z} (hp : Continuous p) (hq : Continuous q) (hps : Surjective p)
    (hqs : Surjective q) (hpq : ∀ a b, p a = p b ↔ q a = q b) :
    ∃ Φ : Y ≃ₜ Z, ∀ a, Φ (p a) = q a := by
  have : CompactSpace Y := hps.compactSpace hp
  choose r hr using hps
  choose s hs using hqs
  let e : Y ≃ Z :=
    { toFun := q ∘ r
      invFun := p ∘ s
      left_inv := fun y => ((hpq _ _).2 (hs _)).trans (hr y)
      right_inv := fun z => ((hpq _ _).1 (hr _)).trans (hs z) }
  have he : e ∘ p = q := funext fun a => (hpq _ _).1 (hr (p a))
  have hc : Continuous e :=
    (hp.isClosedMap.isQuotientMap hp fun y => ⟨r y, hr y⟩).continuous_iff.2 (by rw [he]; exact hq)
  exact ⟨hc.homeoOfEquivCompactToT2, fun a => congrFun he a⟩

/-- Two connected sums of the same compact connected manifolds, in coordinates, are
homeomorphic. -/
private theorem homeomorphic_of_isSumBy {P' : OrientedManifold.{u} 3} {i₁' : E3 → A.carrier}
    {i₂' : E3 → B.carrier} {j₁' : A.carrier → P'.carrier} {j₂' : B.carrier → P'.carrier}
    [CompactSpace A.carrier] [ConnectedSpace A.carrier] [CompactSpace B.carrier]
    [ConnectedSpace B.carrier] (h : IsSumBy i₁ i₂ j₁ j₂) (h' : IsSumBy i₁' i₂' j₁' j₂') :
    P.Homeomorphic P' := by
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have hP' := P'.isTopologicalManifold
  have := hA.t2Space
  have := hB.t2Space
  have := hP.t2Space
  have := hP'.t2Space
  have hint : ∀ {C : OrientedManifold.{u} 3} {i : E3 → C.carrier}, IsOpenEmbedding i →
      range i ⊆ manifoldInterior 3 C.carrier :=
    fun hi => range_subset_iff.2 (mem_manifoldInterior_of_chart hi)
  obtain ⟨G₁, hG₁, σ₁, hσ₁, hGi₁⟩ := exists_isMove_ball (isOpen_manifoldInterior hA)
    (isPreconnected_manifoldInterior hA)
    (fun x hx => exists_isOpenEmbedding_of_mem_manifoldInterior hA hx) h.chart₁
    ((image_subset_range _ _).trans (hint h.chart₁)) h'.chart₁ (hint h'.chart₁)
  obtain ⟨G₂, hG₂, σ₂, hσ₂, hGi₂⟩ := exists_isMove_ball (isOpen_manifoldInterior hB)
    (isPreconnected_manifoldInterior hB)
    (fun x hx => exists_isOpenEmbedding_of_mem_manifoldInterior hB hx) h.chart₂
    ((image_subset_range _ _).trans (hint h.chart₂)) h'.chart₂ (hint h'.chart₂)
  obtain rfl : σ₁ = σ₂ := sign_eq h h' (hG₁.preservesOn hA _) (hG₂.preservesOn hB _) hσ₁ hσ₂
    hGi₁ hGi₂
  have hσ : ∀ x : E3, ‖σ₁ • x‖ = ‖x‖ ∧ σ₁ • σ₁ • x = x := fun x => by
    rcases hσ₁ with rfl | rfl <;> simp
  -- the moves carry the open balls to the open balls
  have hmem₁ : ∀ a, G₁ a ∈ i₁' '' ball 0 1 ↔ a ∈ i₁ '' ball 0 1 := by
    refine fun a => ⟨fun ⟨x, hx, hxa⟩ => ?_, fun ⟨x, hx, hxa⟩ => ?_⟩
    · refine ⟨σ₁ • x, by simpa [(hσ x).1] using hx, G₁.injective ?_⟩
      rw [hGi₁ _ (ball_subset_closedBall (by simpa [(hσ x).1] using hx)), (hσ x).2, hxa]
    · exact ⟨σ₁ • x, by simpa [(hσ x).1] using hx,
        (hGi₁ x (ball_subset_closedBall hx)).symm.trans (congrArg G₁ hxa)⟩
  have hmem₂ : ∀ b, G₂ b ∈ i₂' '' ball 0 1 ↔ b ∈ i₂ '' ball 0 1 := by
    refine fun a => ⟨fun ⟨x, hx, hxa⟩ => ?_, fun ⟨x, hx, hxa⟩ => ?_⟩
    · refine ⟨σ₁ • x, by simpa [(hσ x).1] using hx, G₂.injective ?_⟩
      rw [hGi₂ _ (ball_subset_closedBall (by simpa [(hσ x).1] using hx)), (hσ x).2, hxa]
    · exact ⟨σ₁ • x, by simpa [(hσ x).1] using hx,
        (hGi₂ x (ball_subset_closedBall hx)).symm.trans (congrArg G₂ hxa)⟩
  -- the two complements of balls present both sums
  let K₁ : Set A.carrier := (i₁ '' ball 0 1)ᶜ
  let K₂ : Set B.carrier := (i₂ '' ball 0 1)ᶜ
  have : CompactSpace K₁ :=
    isCompact_iff_compactSpace.1 (h.chart₁.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have : CompactSpace K₂ :=
    isCompact_iff_compactSpace.1 (h.chart₂.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  let p : K₁ ⊕ K₂ → P.carrier := Sum.elim (fun a => j₁ a) fun b => j₂ b
  let q : K₁ ⊕ K₂ → P'.carrier := Sum.elim (fun a => j₁' (G₁ a)) fun b => j₂' (G₂ b)
  have hK₁ : ∀ a : K₁, G₁ a.1 ∉ i₁' '' ball 0 1 := fun a h => a.2 ((hmem₁ _).1 h)
  have hK₂ : ∀ b : K₂, G₂ b.1 ∉ i₂' '' ball 0 1 := fun b h => b.2 ((hmem₂ _).1 h)
  have hp : Continuous p := (h.piece₁.continuous.comp (f := fun a : K₁ =>
      (⟨a.1, ne_center a.2⟩ : ({i₁ 0}ᶜ : Set A.carrier)))
        (continuous_subtype_val.subtype_mk _)).sumElim
    (h.piece₂.continuous.comp (f := fun b : K₂ =>
      (⟨b.1, ne_center b.2⟩ : ({i₂ 0}ᶜ : Set B.carrier))) (continuous_subtype_val.subtype_mk _))
  have hq : Continuous q := (h'.piece₁.continuous.comp (f := fun a : K₁ =>
      (⟨G₁ a.1, ne_center (hK₁ a)⟩ : ({i₁' 0}ᶜ : Set A.carrier)))
        ((G₁.continuous.comp continuous_subtype_val).subtype_mk _)).sumElim
    (h'.piece₂.continuous.comp (f := fun b : K₂ =>
      (⟨G₂ b.1, ne_center (hK₂ b)⟩ : ({i₂' 0}ᶜ : Set B.carrier)))
        ((G₂.continuous.comp continuous_subtype_val).subtype_mk _))
  have hps : Surjective p := fun z => by
    rcases h.exists_compl_ball z with ⟨a, ha, hz⟩ | ⟨b, hb, hz⟩
    exacts [⟨.inl ⟨a, ha⟩, hz⟩, ⟨.inr ⟨b, hb⟩, hz⟩]
  have hqs : Surjective q := fun z => by
    rcases h'.exists_compl_ball z with ⟨a, ha, hz⟩ | ⟨b, hb, hz⟩
    · exact ⟨.inl ⟨G₁.symm a, fun hm => ha (by simpa using (hmem₁ _).2 hm)⟩, by simpa [q] using hz⟩
    · exact ⟨.inr ⟨G₂.symm b, fun hm => hb (by simpa using (hmem₂ _).2 hm)⟩, by simpa [q] using hz⟩
  have hfib : ∀ a : K₁, ∀ b : K₂, j₁ a.1 = j₂ b.1 ↔ j₁' (G₁ a.1) = j₂' (G₂ b.1) := by
    intro a b
    rw [h.eq_iff_on_sphere a.2 b.2, h'.eq_iff_on_sphere (hK₁ a) (hK₂ b)]
    constructor
    · rintro ⟨x, hx, hxa, hxb⟩
      have hxc : x ∈ closedBall (0 : E3) 1 := mem_closedBall_zero_iff.2 hx.le
      exact ⟨σ₁ • x, (hσ x).1.trans hx, by rw [← hxa, hGi₁ x hxc], by rw [← hxb, hGi₂ x hxc]⟩
    · rintro ⟨x, hx, hxa, hxb⟩
      have hxc : σ₁ • x ∈ closedBall (0 : E3) 1 :=
        mem_closedBall_zero_iff.2 ((hσ x).1.trans hx).le
      exact ⟨σ₁ • x, (hσ x).1.trans hx, G₁.injective (by rw [hGi₁ _ hxc, (hσ x).2, hxa]),
        G₂.injective (by rw [hGi₂ _ hxc, (hσ x).2, hxb])⟩
  have hpq : ∀ a b, p a = p b ↔ q a = q b := by
    rintro (a | a) (b | b)
    · exact ⟨fun e => congrArg (j₁' ∘ G₁) (h.injOn₁ (ne_center a.2) (ne_center b.2) e),
        fun e => congrArg j₁ (G₁.injective
          (h'.injOn₁ (ne_center (hK₁ a)) (ne_center (hK₁ b)) e))⟩
    · exact hfib a b
    · exact ⟨fun e => ((hfib b a).1 e.symm).symm, fun e => ((hfib b a).2 e.symm).symm⟩
    · exact ⟨fun e => congrArg (j₂' ∘ G₂) (h.injOn₂ (ne_center a.2) (ne_center b.2) e),
        fun e => congrArg j₂ (G₂.injective
          (h'.injOn₂ (ne_center (hK₂ a)) (ne_center (hK₂ b)) e))⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_fibres hp hq hps hqs hpq
  -- the homeomorphism preserves orientation on an open part
  set W : Set A.carrier := (i₁ '' closedBall 0 1)ᶜ with hWdef
  have hW : IsOpen W :=
    ((isCompact_closedBall _ _).image h.chart₁.continuous).isClosed.isOpen_compl
  have hWK : W ⊆ K₁ := compl_subset_compl.2 (image_mono ball_subset_closedBall)
  have hWc : W ⊆ ({i₁ 0}ᶜ : Set A.carrier) := fun a ha => ne_center (hWK ha)
  have hjW : IsOpenEmbedding (W.domRestrict j₁) :=
    isOpenEmbedding_domRestrict_mono isOpen_compl_singleton h.piece₁ hW hWc
  have : Nonempty A.carrier := ⟨i₁ 0⟩
  obtain ⟨k, hk, -, -⟩ := exists_leftInverse hW hjW
  have hkp : P.orientation.PreservesOn A.orientation k (j₁ '' W) :=
    preservesOn_leftInverse hW hjW
      (preservesOn_mono hA h.preserves₁ isOpen_compl_singleton hW hWc) hk
  have hg : A.orientation.PreservesOn P'.orientation (j₁' ∘ G₁) W :=
    preservesOn_comp hA isOpen_compl_singleton
      (preservesOn_mono hA (hG₁.preservesOn hA _) isOpen_univ hW (subset_univ W)) h'.preserves₁
      fun a ha _ => ne_center (hK₁ ⟨a, hWK ha⟩)
  have hkg : P.orientation.PreservesOn P'.orientation ((j₁' ∘ G₁) ∘ k) (j₁ '' W) :=
    preservesOn_comp hA hW hkp hg fun z ⟨a, ha, hz⟩ _ => by rw [← hz, hk a ha]; exact ha
  have hΦp : P.orientation.PreservesOn P'.orientation Φ (j₁ '' W) := by
    refine preservesOn_congr hkg ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [comp_apply, hk a ha]
    exact (hΦ (.inl ⟨a, hWK ha⟩)).symm
  have hWn : W.Nonempty := by
    refine ⟨i₁ (EuclideanSpace.single 0 2), ?_⟩
    rw [hWdef, mem_compl_iff, h.chart₁.injective.mem_set_image, mem_closedBall_zero_iff]
    simp
  have := connectedSpace_of_isSumBy h
  exact ⟨Φ, preservesOn_of_isPreconnected hP hP' isOpen_univ isPreconnected_univ
    (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)
    (range_domRestrict j₁ W ▸ hjW.isOpen_range) (hWn.image _) (subset_univ _) hΦp⟩

/-- **The oriented connected sum does not depend on the choices.**  Two connected sums of the same
compact connected oriented three-manifolds are homeomorphic by an orientation-preserving
homeomorphism. -/
theorem homeomorphic_of_isConnectedSum {A B P P' : OrientedManifold.{u} 3}
    [CompactSpace A.carrier] [ConnectedSpace A.carrier] [CompactSpace B.carrier]
    [ConnectedSpace B.carrier] (h : TopManifold.IsConnectedSum A B P)
    (h' : TopManifold.IsConnectedSum A B P') : P.Homeomorphic P' := by
  obtain ⟨_, _, _, _, hd⟩ := exists_isSumBy h
  obtain ⟨_, _, _, _, hd'⟩ := exists_isSumBy h'
  exact homeomorphic_of_isSumBy hd hd'

end KneserMilnor
