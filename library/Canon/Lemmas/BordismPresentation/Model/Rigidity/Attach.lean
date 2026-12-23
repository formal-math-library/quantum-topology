/-
Attaching one halved piece to another along a circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Halved

/-!
# Attaching halved pieces

Two halved pieces which meet in a circle, cut by the halves into two arcs at two points, make a
halved piece: the halves are joined along the arcs of the circle and the arcs of the pieces
through each of the two points become one arc.

## Main results

* `isBallPair_union_point`: two arcs meeting in a common end form an arc.
* `IsHalvedIn.image`, `IsHalvedIn.reindex`, `IsHalvedIn.congr`: images, renamed arcs, other rims.
* `IsHalvedIn.attach`: attaching along a circle.
-/

open scoped Manifold ContDiff
open Set Function Metric BordismB BallCut

noncomputable section

namespace BordismPresentation.Rigidity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An arc has two ends. -/
theorem exists_isArc_of_isBallPair {A T : Set X} (h : IsBallPair ℝ A T) :
    ∃ x y, Jordan.IsArc A x y ∧ A ∩ T = {x, y} := by
  obtain ⟨a, ha⟩ := h
  let γ : ℝ → X := fun t => a.symm ⟨max (-1) (min 1 t),
    mem_closedBall_zero_iff.2 (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩
  have hball : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → t ∈ closedBall (0 : ℝ) 1 := fun ht =>
    mem_closedBall_zero_iff.2 (abs_le.2 ht)
  have hγ : ∀ {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1), γ t = a.symm ⟨t, hball ht⟩ := fun {t} ht => by
    have e : max (-1) (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
    show (a.symm _ : X) = _
    congr 3
  have hc : Continuous γ := continuous_subtype_val.comp (a.symm.continuous.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
  have hi : InjOn γ (Icc (-1) 1) := fun s hs t ht e => by
    rw [hγ hs, hγ ht] at e
    exact congrArg Subtype.val (a.symm.injective (Subtype.ext e))
  have himg : γ '' Icc (-1) 1 = A := by
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact (a.symm _).2) fun x hx => ?_
    have ht : ((a ⟨x, hx⟩ : ℝ)) ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (mem_closedBall_zero_iff.1 (a ⟨x, hx⟩).2)
    exact ⟨_, ht, (hγ ht).trans (congrArg Subtype.val (a.symm_apply_apply _))⟩
  refine ⟨γ (-1), γ 1, himg ▸ Jordan.IsArc.of_Icc (by norm_num) hc.continuousOn hi, ?_⟩
  have hrim : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → (γ t ∈ T ↔ t = -1 ∨ t = 1) := fun {t} ht => by
    rw [hγ ht, ha, a.apply_symm_apply, Real.norm_eq_abs, abs_eq zero_le_one, or_comm]
  have h₁ : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h₂ : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  ext x
  constructor
  · rintro ⟨hx, hxT⟩
    rw [← himg] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rcases (hrim ht).1 hxT with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨himg ▸ mem_image_of_mem γ h₁, (hrim h₁).2 (.inl rfl)⟩,
      ⟨himg ▸ mem_image_of_mem γ h₂, (hrim h₂).2 (.inr rfl)⟩]

/-- A set with the ends of an arc on it. -/
theorem isBallPair_of_isArc [T2Space X] {A T : Set X} {x y : X} (h : Jordan.IsArc A x y)
    (hT : A ∩ T = {x, y}) : IsBallPair ℝ A T := by
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := h
  let f : ℝ → X := fun t => γ ((t + 1) / 2)
  have hmaps : ∀ {t : ℝ}, t ∈ closedBall (0 : ℝ) 1 → (t + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun ht => by
    have := abs_le.1 (mem_closedBall_zero_iff.1 ht)
    constructor <;> linarith
  have hf : ContinuousOn f (closedBall 0 1) := hγ.comp (by fun_prop) fun t ht => hmaps ht
  have hfi : InjOn f (closedBall 0 1) := fun s hs t ht e => by
    have := hi (hmaps hs) (hmaps ht) e
    linarith
  have himg : f '' closedBall 0 1 = γ '' Icc 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact mem_image_of_mem γ (hmaps ht)) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨2 * u - 1, mem_closedBall_zero_iff.2 (abs_le.2 ⟨?_, ?_⟩), ?_⟩
    · linarith [hu.1]
    · linarith [hu.2]
    · show γ _ = γ u
      congr 1
      ring
  have hseg : IsBallPair ℝ (closedBall (0 : ℝ) 1) {t : ℝ | ‖t‖ = 1} :=
    ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩
  refine himg ▸ isBallPair_congr (Model.Fill.isBallPair_image_of_injOn hseg hf hfi) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hmem : f t ∈ γ '' Icc 0 1 := mem_image_of_mem γ (hmaps ht)
  have hends : f t ∈ T ↔ (t + 1) / 2 = 0 ∨ (t + 1) / 2 = 1 := by
    constructor
    · intro h'
      rcases hT.subset ⟨hmem, h'⟩ with e | e
      exacts [.inl (hi (hmaps ht) (left_mem_Icc.2 zero_le_one) e),
        .inr (hi (hmaps ht) (right_mem_Icc.2 zero_le_one) e)]
    · intro h'
      refine (hT.symm.subset ?_).2
      rcases h' with e | e
      exacts [.inl (congrArg γ e), .inr (congrArg γ e)]
  rw [hfi.mem_image_iff inter_subset_left ht, hends, mem_inter_iff, and_iff_right ht,
    mem_ofPred_eq, Real.norm_eq_abs, abs_eq zero_le_one, or_comm]
  constructor <;> rintro (e | e)
  exacts [.inl (by rw [e]; norm_num), .inr (by rw [e]; norm_num), .inl (by linarith),
    .inr (by linarith)]

/-- **Two arcs which meet in a common end** form an arc; the common end leaves the rim. -/
theorem isBallPair_union_point [T2Space X] {A B T : Set X} {p : X} (hA : IsBallPair ℝ A T)
    (hB : IsBallPair ℝ B T) (hAB : A ∩ B = {p}) (hp : p ∈ T) :
    IsBallPair ℝ (A ∪ B) (T \ {p}) := by
  have horient : ∀ {C : Set X}, IsBallPair ℝ C T → p ∈ C →
      ∃ q, Jordan.IsArc C q p ∧ C ∩ T = {q, p} := fun hC hpC => by
    obtain ⟨x, y, h, h'⟩ := exists_isArc_of_isBallPair hC
    rcases h'.subset ⟨hpC, hp⟩ with rfl | rfl
    exacts [⟨y, h.symm, h'.trans (pair_comm _ _)⟩, ⟨x, h, h'⟩]
  have hpm : p ∈ A ∩ B := hAB.symm.subset rfl
  obtain ⟨q, hq, hqT⟩ := horient hA hpm.1
  obtain ⟨r, hr, hrT⟩ := horient hB hpm.2
  refine isBallPair_of_isArc (hq.union hr.symm hAB) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨hx | hx, hxT, hxp⟩
    exacts [.inl ((hqT.subset ⟨hx, hxT⟩).resolve_right hxp),
      .inr ((hrT.subset ⟨hx, hxT⟩).resolve_right hxp)]
  · rintro (rfl | rfl)
    exacts [⟨.inl hq.left_mem, (hqT.symm.subset (.inl rfl)).2, hq.ne⟩,
      ⟨.inr hr.left_mem, (hrT.symm.subset (.inl rfl)).2, hr.ne⟩]

namespace IsHalvedIn

variable {E : Set X} {H : Bool → Set X} {κ : Type*} {e : κ → Set X}

/-- The rim only matters on the halves. -/
theorem congr (h : IsHalvedIn E H e) {E' : Set X} (hE : ∀ b, ∀ x ∈ H b, x ∈ E ↔ x ∈ E') :
    IsHalvedIn E' H e where
  meet := h.meet
  disjoint := h.disjoint
  disc b := isBallPair_congr (h.disc b) fun x hx => or_congr (hE b x hx) Iff.rfl
  arc k := isBallPair_congr (h.arc k) fun x hx =>
    hE true x (h.meet.symm.subset (mem_iUnion.2 ⟨k, hx⟩)).1

/-- The arcs may be renamed. -/
theorem reindex (h : IsHalvedIn E H e) {κ' : Type*} {σ : κ' → κ} (hσ : Bijective σ) :
    IsHalvedIn E H (e ∘ σ) where
  meet := h.meet.trans (hσ.2.iUnion_comp e).symm
  disjoint _ _ hjk := h.disjoint fun e' => hjk (hσ.1 e')
  disc := h.disc
  arc k := h.arc (σ k)

/-- An embedding carries a halved piece to one. -/
theorem image [T2Space Y] (h : IsHalvedIn E H e) {f : X → Y} (hf : Continuous f)
    (hi : Injective f) {E' : Set Y} (hE : ∀ x, f x ∈ E' ↔ x ∈ E) :
    IsHalvedIn E' (fun b => f '' H b) fun k => f '' e k where
  meet := by rw [← image_inter hi, h.meet, image_iUnion]
  disjoint _ _ hjk := disjoint_image_of_injective hi (h.disjoint hjk)
  disc b := isBallPair_congr (Model.Fill.isBallPair_image_of_injOn (h.disc b) hf.continuousOn
    hi.injOn) <| by
      rintro _ ⟨x, hx, rfl⟩
      rw [hi.mem_set_image, mem_union (f x), hE, hi.mem_set_image, mem_inter_iff, mem_union,
        and_iff_right hx]
  arc k := isBallPair_congr (Model.Fill.isBallPair_image_of_injOn (h.arc k) hf.continuousOn
    hi.injOn) <| by
      rintro _ ⟨x, hx, rfl⟩
      rw [hi.mem_set_image, hE, mem_inter_iff, and_iff_right hx]

/-- **Attaching along a circle.**  Two pieces halved with the same rim meet in the set `C` of the
rim, cut by their halves into two arcs at the points `pt i`, which lie on the arc `a i` of the
first piece and on the arc `i` of the second. -/
theorem attach [T2Space X] {κ₀ : Type*} {H' : Bool → Set X} {e' : Fin 2 ⊕ κ₀ → Set X}
    (hU : IsHalvedIn E H e) (hV : IsHalvedIn E H' e') {C : Set X} (hCE : C ⊆ E)
    (hC : ∀ b b', H b ∩ H' b' ⊆ C) (hH : ∀ b, ∀ x ∈ C, x ∈ H b ↔ x ∈ H' b)
    (hD : ∀ b, IsBallPair ℝ (C ∩ H b) (H (!b))) {a : Fin 2 → κ} (ha : Injective a)
    {pt : Fin 2 → X} (hpt : ∀ i, pt i ∈ e (a i) ∧ pt i ∈ e' (.inl i) ∧ pt i ∈ C)
    (hreal : ∀ x ∈ C, x ∈ H true → x ∈ H false → ∃ i, x = pt i) :
    IsHalvedIn (E \ C) (fun b => H b ∪ H' b)
      (Sum.elim (fun k => e k ∪ ⋃ (i) (_ : a i = k), e' (.inl i)) fun l => e' (.inr l)) := by
  have hR : ∀ {k x}, x ∈ e k → x ∈ H true ∧ x ∈ H false := fun hx =>
    hU.meet.symm.subset (mem_iUnion.2 ⟨_, hx⟩)
  have hR' : ∀ {l x}, x ∈ e' l → x ∈ H' true ∧ x ∈ H' false := fun hx =>
    hV.meet.symm.subset (mem_iUnion.2 ⟨_, hx⟩)
  have hcross : ∀ {k l x}, x ∈ e k → x ∈ e' l →
      ∃ i, x = pt i ∧ a i = k ∧ l = .inl i := fun {k l x} hx hx' => by
    obtain ⟨i, rfl⟩ := hreal x (hC true true ⟨(hR hx).1, (hR' hx').1⟩) (hR hx).1 (hR hx).2
    exact ⟨i, rfl, by_contra fun hne => disjoint_left.1 (hU.disjoint hne) (hpt i).1 hx,
      by_contra fun hne => disjoint_left.1 (hV.disjoint hne) hx' (hpt i).2.1⟩
  have hCk : ∀ {k x}, x ∈ e k → x ∈ C → ∃ i, x = pt i ∧ a i = k := fun {k x} hx hxC => by
    obtain ⟨i, rfl⟩ := hreal x hxC (hR hx).1 (hR hx).2
    exact ⟨i, rfl, by_contra fun hne => disjoint_left.1 (hU.disjoint hne) (hpt i).1 hx⟩
  have hCl : ∀ {l x}, x ∈ e' l → x ∈ C → ∃ i, x = pt i ∧ l = .inl i := fun {l x} hx hxC => by
    obtain ⟨i, rfl⟩ := hreal x hxC ((hH true x hxC).2 (hR' hx).1) ((hH false x hxC).2 (hR' hx).2)
    exact ⟨i, rfl, by_contra fun hne => disjoint_left.1 (hV.disjoint hne) hx (hpt i).2.1⟩
  have hext : ∀ i, (⋃ (j) (_ : a j = a i), e' (.inl j)) = e' (.inl i) := fun i => by
    refine Subset.antisymm ?_ fun x hx => mem_iUnion₂.2 ⟨i, rfl, hx⟩
    refine iUnion₂_subset fun j hj => ?_
    rw [ha hj]
  refine ⟨?_, ?_, fun b => ?_, ?_⟩
  · -- the halves meet in the arcs
    refine Subset.antisymm ?_ (iUnion_subset ?_)
    · have hUr : ∀ x, x ∈ H true → x ∈ H false →
          x ∈ ⋃ k, Sum.elim (fun k => e k ∪ ⋃ (i) (_ : a i = k), e' (.inl i))
            (fun l => e' (.inr l)) k := fun x h₁ h₂ => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.meet.subset ⟨h₁, h₂⟩)
        exact mem_iUnion.2 ⟨.inl k, .inl hk⟩
      rintro x ⟨h₁ | h₁, h₂ | h₂⟩
      · exact hUr x h₁ h₂
      · exact hUr x h₁ ((hH false x (hC true false ⟨h₁, h₂⟩)).2 h₂)
      · exact hUr x ((hH true x (hC false true ⟨h₂, h₁⟩)).2 h₁) h₂
      · obtain ⟨i | l, hl⟩ := mem_iUnion.1 (hV.meet.subset ⟨h₁, h₂⟩)
        exacts [mem_iUnion.2 ⟨.inl (a i), .inr ((hext i).symm.subset hl)⟩,
          mem_iUnion.2 ⟨.inr l, hl⟩]
    · rintro (k | l) x hx
      · rcases hx with hx | hx
        · exact ⟨.inl (hR hx).1, .inl (hR hx).2⟩
        · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hx
          exact ⟨.inr (hR' hi).1, .inr (hR' hi).2⟩
      · exact ⟨.inr (hR' hx).1, .inr (hR' hx).2⟩
  · -- the arcs are disjoint
    have hmix : ∀ k l x, x ∈ e k ∪ ⋃ (i) (_ : a i = k), e' (.inl i) → x ∉ e' (.inr l) := by
      rintro k l x (hx | hx) hl
      · obtain ⟨i, -, -, h⟩ := hcross hx hl
        simp at h
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hx
        exact disjoint_left.1 (hV.disjoint Sum.inl_ne_inr) hi hl
    rintro (j | j) (k | k) hjk <;> refine disjoint_left.2 fun x hx hx' => ?_
    · have hne : j ≠ k := fun h => hjk (congrArg Sum.inl h)
      rcases hx with hx | hx <;> rcases hx' with hx' | hx'
      · exact disjoint_left.1 (hU.disjoint hne) hx hx'
      · obtain ⟨i, hi₀, hi⟩ := mem_iUnion₂.1 hx'
        obtain ⟨i', -, hi', h⟩ := hcross hx hi
        rw [Sum.inl.injEq] at h
        exact hne (hi'.symm.trans (h ▸ hi₀))
      · obtain ⟨i, hi₀, hi⟩ := mem_iUnion₂.1 hx
        obtain ⟨i', -, hi', h⟩ := hcross hx' hi
        rw [Sum.inl.injEq] at h
        exact hne ((h ▸ hi₀).symm.trans hi')
      · obtain ⟨i, hi₀, hi⟩ := mem_iUnion₂.1 hx
        obtain ⟨i', hi₀', hi'⟩ := mem_iUnion₂.1 hx'
        refine disjoint_left.1 (hV.disjoint fun h => hne ?_) hi hi'
        rw [← hi₀, ← hi₀', Sum.inl.inj h]
    · exact hmix j k x hx hx'
    · exact hmix k j x hx' hx
    · exact disjoint_left.1 (hV.disjoint fun h => hjk (congrArg Sum.inr (Sum.inr.inj h))) hx hx'
  · -- the halves are discs
    have hnot : ∀ b' x, x ∈ C → (x ∈ H b' ∪ H' b' ↔ x ∈ H b') := fun b' x hx =>
      ⟨fun h => h.elim id (hH b' x hx).2, .inl⟩
    refine isBallPair_union_seam (D := C ∩ H b) ?_ ?_ ?_ ?_
    · refine isBallPair_congr (hU.disc b) fun x hx => ⟨?_, ?_⟩
      · rintro (h | h)
        · by_cases hxC : x ∈ C
          exacts [.inr ⟨hxC, hx⟩, .inl (.inl ⟨h, hxC⟩)]
        · exact .inl (.inr (.inl h))
      · rintro ((h | h | h) | h)
        exacts [.inl h.1, .inr h, .inl (hCE (hC b _ ⟨hx, h⟩)), .inl (hCE h.1)]
    · refine isBallPair_congr (hV.disc b) fun x hx => ⟨?_, ?_⟩
      · rintro (h | h)
        · by_cases hxC : x ∈ C
          exacts [.inr ⟨hxC, (hH b x hxC).2 hx⟩, .inl (.inl ⟨h, hxC⟩)]
        · exact .inl (.inr (.inr h))
      · rintro ((h | h | h) | h)
        exacts [.inl h.1, .inl (hCE (hC _ b ⟨h, hx⟩)), .inr h, .inl (hCE h.1)]
    · exact isBallPair_congr (hD b) fun x hx =>
        ⟨fun h => .inr (.inl h), fun h => (hnot _ x hx.1).1 (h.resolve_left fun h' => h'.2 hx.1)⟩
    · exact Subset.antisymm (fun x hx => ⟨hC b b hx, hx.1⟩)
        fun x hx => ⟨hx.2, (hH b x hx.1).1 hx.2⟩
  · -- the arcs are arcs
    rintro (k | l)
    · by_cases hk : ∃ i, a i = k
      · obtain ⟨i, rfl⟩ := hk
        show IsBallPair ℝ (e (a i) ∪ _) _
        rw [hext]
        refine isBallPair_congr (isBallPair_union_point (p := pt i) (hU.arc (a i))
          (hV.arc (.inl i)) ?_ (hCE (hpt i).2.2)) fun x hx => ?_
        · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(hpt i).1, (hpt i).2.1⟩)
          rintro x ⟨hx, hx'⟩
          obtain ⟨i', rfl, hi', -⟩ := hcross hx hx'
          rw [ha hi']
          rfl
        · refine and_congr_right fun _ => ⟨fun h hxC => h ?_, fun h hxp => h ?_⟩
          · rcases hx with hx | hx
            · obtain ⟨i', rfl, hi'⟩ := hCk hx hxC
              rw [ha hi']
              rfl
            · obtain ⟨i', rfl, hi'⟩ := hCl hx hxC
              rw [Sum.inl.inj hi']
              rfl
          · rw [show x = pt i from hxp]
            exact (hpt i).2.2
      · have he : (⋃ (i) (_ : a i = k), e' (.inl i)) = ∅ :=
          eq_empty_of_forall_notMem fun x hx => hk ⟨_, (mem_iUnion₂.1 hx).choose_spec.choose⟩
        show IsBallPair ℝ (e k ∪ _) _
        rw [he, union_empty]
        refine isBallPair_congr (hU.arc k) fun x hx => ⟨fun h => ⟨h, fun hxC => ?_⟩, And.left⟩
        obtain ⟨i, -, hi⟩ := hCk hx hxC
        exact hk ⟨i, hi⟩
    · refine isBallPair_congr (hV.arc (.inr l)) fun x hx => ⟨fun h => ⟨h, fun hxC => ?_⟩, And.left⟩
      obtain ⟨i, -, hi⟩ := hCl hx hxC
      simp at hi

end IsHalvedIn

end BordismPresentation.Rigidity
