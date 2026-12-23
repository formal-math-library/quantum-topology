/-
The faces along a path of the boundary part of a prime disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The faces met by a path in `P`

In a prime disc system the face at the end of a path in `P` is determined by the face at its
start and by the word of the path: one follows the reduced word from face to face, and no step
has a choice.  So a lift of a component of `P` to the tree of balls meets each ball in one face
at most.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsPrime.face_eq_of_word_eq_one`: a path in `P` with the
  trivial word has its two ends in one face.
-/

open Set Topology Metric Filter FreeGroup

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A point of a slab is left by the cut exactly off the open middle. -/
theorem slab_mem_cut_iff (i : Fin m) (p : closedBall (0 : ℂ) 1 × ℝ) :
    D.slab i p ∈ D.cut ↔ p.2 ∉ Ioo (-1 : ℝ) 1 := by
  refine ⟨fun h hp => h i ⟨p, hp, rfl⟩, fun hp j ⟨q, hq, e⟩ => ?_⟩
  obtain rfl : j = i := by
    by_contra h
    exact disjoint_left.1 (D.disjoint_range h) ⟨q, rfl⟩ ⟨p, e.symm⟩
  exact hp ((D.isOpenEmbedding_slab j).injective e ▸ hq)

/-- A point beside an edge lies in the piece less the discs. -/
theorem side_mem {i : Fin m} (b : Bool) {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i) :
    D.side i b z ∈ P ∩ D.cut := by
  refine ⟨(D.slab_mem_iff i (z, height b)).2 hz, (slab_mem_cut_iff i _).2 ?_⟩
  cases b <;> simp [height]

/-- A side lies in the cut. -/
theorem side_mem_cut (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) :
    D.side i b z ∈ D.cut :=
  (slab_mem_cut_iff i _).2 (by cases b <;> simp [height])

/-- The cut is closed. -/
theorem isClosed_cut : IsClosed D.cut := by
  rw [show D.cut = ⋂ i, (D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ by ext; simp [cut]]
  exact isClosed_iInter fun l =>
    ((D.isOpenEmbedding_slab l).isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl

/-- The point beside a disc depends continuously on the point of the disc. -/
theorem continuous_side (i : Fin m) (b : Bool) : Continuous (D.side i b) :=
  (D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const)

/-- The face is locally constant off the discs. -/
theorem eventually_face_eq {x : X} (hx : x ∈ P ∩ D.cut) :
    ∀ᶠ y in 𝓝[P ∩ D.cut] x, D.face y = D.face x := by
  filter_upwards [D.face_mem_nhdsWithin x hx.1 hx.2] with y hy
  exact (connectedComponentIn_eq hy).symm

/-- Near a point of an edge the faces beside the disc are the same. -/
theorem eventually_face_side_eq {i : Fin m} (b : Bool) {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.edges i) :
    ∀ᶠ w in 𝓝 z, w ∈ D.edges i → D.face (D.side i b w) = D.face (D.side i b z) := by
  filter_upwards [(continuous_side i b).continuousAt.eventually
    (eventually_nhdsWithin_iff.1 (eventually_face_eq (side_mem b hz)))] with w hw hwe
  exact hw (side_mem b hwe)

/-- Along an edge the face beside the disc is the same. -/
theorem face_side_eq {i : Fin m} (b : Bool) {z w : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i)
    (hw : w ∈ connectedComponentIn (D.edges i) z) :
    D.face (D.side i b w) = D.face (D.side i b z) := by
  refine (connectedComponentIn_eq ?_).symm
  refine ((isPreconnected_connectedComponentIn.image _
    (continuous_side i b).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_) (mem_image_of_mem _ hw)
  rintro _ ⟨v, hv, rfl⟩
  exact side_mem b (connectedComponentIn_subset _ _ hv)

open scoped Classical in
variable (D) in
/-- The face reached from `F` across the disc of a letter, if `F` has an edge there. -/
def step (F : Set X) (l : Fin m × Bool) : Option (Set X) :=
  if h : ∃ z ∈ D.edges l.1, D.face (D.side l.1 (!l.2) z) = F then
    some (D.face (D.side l.1 l.2 h.choose))
  else none

/-- In a prime system a letter leads from the face on one side of an edge to the other. -/
theorem IsPrime.step_eq (hD : D.IsPrime) {i : Fin m} (b : Bool) {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.edges i) :
    D.step (D.face (D.side i (!b) z)) (i, b) = some (D.face (D.side i b z)) := by
  have h : ∃ w ∈ D.edges i, D.face (D.side i (!b) w) = D.face (D.side i (!b) z) := ⟨z, hz, rfl⟩
  rw [step, dif_pos h]
  exact congrArg some
    (face_side_eq b hz (hD.edge_eq i (!b) z hz _ h.choose_spec.1 h.choose_spec.2.symm))

/-- In a prime system the steps are reversible. -/
theorem IsPrime.step_symm (hD : D.IsPrime) {F G : Set X} {i : Fin m} {b : Bool}
    (h : D.step F (i, b) = some G) : D.step G (i, !b) = some F := by
  rw [step] at h
  split_ifs at h with he
  cases h
  obtain ⟨hz, hF⟩ := he.choose_spec
  simpa [hF] using hD.step_eq (!b) hz

variable (D) in
/-- The face reached from `F` along the reduced word of `g`. -/
def reach (F : Set X) (g : FreeGroup (Fin m)) : Option (Set X) :=
  g.toWord.foldlM D.step F

/-- The empty word reaches the face itself. -/
theorem reach_one (F : Set X) : D.reach F 1 = some F := by
  simp [reach]

/-- In a prime system one more letter takes one more step. -/
theorem IsPrime.reach_mul (hD : D.IsPrime) {F G H : Set X} {g : FreeGroup (Fin m)} {i : Fin m}
    {b : Bool} (hg : D.reach F g = some G) (hl : D.step G (i, b) = some H) :
    D.reach F (g * FreeGroup.mk [(i, b)]) = some H := by
  rw [reach, toWord_mul, toWord_mk, reduce_singleton]
  rw [reach] at hg
  have hred : IsReduced g.toWord := isReduced_toWord
  rcases List.eq_nil_or_concat g.toWord with h | ⟨u, l, h⟩
  · rw [h] at hg ⊢
    simp only [List.foldlM_nil] at hg
    cases hg
    simp [hl]
  rw [List.concat_eq_append] at h
  rw [h] at hg hred ⊢
  by_cases hlast : l = (i, !b)
  · subst hlast
    have hu : reduce (u ++ [(i, !b)] ++ [(i, b)]) = u := by
      have hstep : Red.Step (u ++ (i, !b) :: (i, !!b) :: []) (u ++ []) := Red.Step.not
      simpa [(hred.infix (List.prefix_append u _).isInfix).reduce_eq] using
        reduce.Step.eq hstep
    rw [hu]
    obtain ⟨G', hu', hG'⟩ : ∃ G', u.foldlM D.step F = some G' ∧ D.step G' (i, !b) = some G := by
      simpa [List.foldlM_append, Option.bind_eq_some_iff] using hg
    have hback := hD.step_symm hG'
    rw [Bool.not_not, hl] at hback
    rw [hu', hback]
  · have hr : IsReduced (u ++ [l] ++ [(i, b)]) := by
      refine List.isChain_append.2 ⟨hred, List.isChain_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      intro h1
      have h2 : l.2 ≠ !b := fun e => hlast (Prod.ext h1 e)
      revert h2
      cases b <;> cases l.2 <;> simp
    rw [hr.reduce_eq, List.foldlM_append, hg]
    simp [hl]

/-- Crossing an edge relates the reached faces on its two sides. -/
theorem IsPrime.reach_mul_of_iff (hD : D.IsPrime) {F : Set X} {g : FreeGroup (Fin m)} {i : Fin m}
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i) :
    D.reach F (g * of i) = some (D.face (D.side i true z)) ↔
      D.reach F g = some (D.face (D.side i false z)) := by
  refine ⟨fun h => ?_, fun h => hD.reach_mul h (hD.step_eq true hz)⟩
  have := hD.reach_mul h (hD.step_eq false hz)
  rwa [show g * of i * FreeGroup.mk [(i, false)] = g by
    rw [show FreeGroup.mk [(i, false)] = (of i)⁻¹ from rfl, mul_inv_cancel_right]] at this

variable (D) in
/-- The point `y` of `P` lies on the face `F`, or in a slab on the side of `F`. -/
def Meets (y : X) (F : Set X) : Prop :=
  (y ∈ D.cut ∧ D.face y = F) ∨ ∃ i z t, t ∈ Ioo (-1 : ℝ) 1 ∧ D.slab i (z, t) = y ∧
    D.face (D.side i (decide (0 ≤ t)) z) = F

/-- A point inside a slab meets the face on its side. -/
theorem meets_slab_iff {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) {F : Set X} :
    D.Meets (D.slab i (z, t)) F ↔ D.face (D.side i (decide (0 ≤ t)) z) = F := by
  refine ⟨?_, fun h => Or.inr ⟨i, z, t, ht, rfl, h⟩⟩
  rintro (⟨hc, -⟩ | ⟨j, w, s, hs, e, h⟩)
  · exact absurd ht ((slab_mem_cut_iff i _).1 hc)
  · obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨(w, s), rfl⟩ ⟨(z, t), e.symm⟩
    cases (D.isOpenEmbedding_slab j).injective e
    exact h

/-- A point off the discs meets only its own face. -/
theorem meets_iff_of_mem_cut {y : X} (hy : y ∈ D.cut) {F : Set X} :
    D.Meets y F ↔ D.face y = F := by
  refine ⟨?_, fun h => Or.inl ⟨hy, h⟩⟩
  rintro (⟨-, h⟩ | ⟨j, w, s, hs, rfl, -⟩)
  · exact h
  · exact absurd hs ((slab_mem_cut_iff j _).1 hy)

/-- Near a point of a ball the points of `P` are on its face or on the side of its face. -/
theorem eventually_meets_iff [T2Space X] {x : X} (hx : x ∈ P ∩ D.cut) :
    ∀ᶠ y in 𝓝 x, y ∈ P → ∀ F, D.Meets y F ↔ D.face x = F := by
  have hslab : ∀ j, ∀ᶠ y in 𝓝 x, ∀ z t, t ∈ Ioo (-1 : ℝ) 1 → D.slab j (z, t) = y → y ∈ P →
      D.face (D.side j (decide (0 ≤ t)) z) = D.face x := by
    intro j
    by_cases hj : x ∈ D.slab j '' (univ ×ˢ Icc (-1) 1)
    · obtain ⟨⟨z₀, t₀⟩, ⟨-, ht₀⟩, rfl⟩ := hj
      have ht1 : t₀ = 1 ∨ t₀ = -1 := by
        have := (slab_mem_cut_iff j _).1 hx.2
        simp only [mem_Ioo, not_and, not_lt] at this
        rcases eq_or_ne t₀ (-1) with h | h
        · exact Or.inr h
        · exact Or.inl (le_antisymm ht₀.2 (this (lt_of_le_of_ne ht₀.1 (Ne.symm h))))
      have hside : D.side j (decide (0 ≤ t₀)) z₀ = D.slab j (z₀, t₀) := by
        rcases ht1 with rfl | rfl <;> norm_num [side, height]
      have hz₀ : z₀ ∈ D.edges j := (D.slab_mem_iff j _).1 hx.1
      have hsign : ∀ᶠ p : closedBall (0 : ℂ) 1 × ℝ in 𝓝 (z₀, t₀),
          decide (0 ≤ p.2) = decide (0 ≤ t₀) := by
        rcases ht1 with rfl | rfl
        · filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt
            (show (0 : ℝ) < 1 by norm_num)] with p hp
          simp [hp.le]
        · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const
            (show (-1 : ℝ) < 0 by norm_num)] with p hp
          simp [hp.not_ge]
      rw [← (D.isOpenEmbedding_slab j).map_nhds_eq, eventually_map]
      filter_upwards [hsign, continuous_fst.continuousAt.eventually
        (eventually_face_side_eq (decide (0 ≤ t₀)) hz₀)] with p hp hface z t _ e hP
      cases (D.isOpenEmbedding_slab j).injective e
      rw [hp, hface ((D.slab_mem_iff j (z, t)).1 hP), hside]
    · filter_upwards [((isCompact_univ.prod isCompact_Icc).image
        (D.isOpenEmbedding_slab j).continuous).isClosed.isOpen_compl.mem_nhds hj]
        with y hy z t ht e
      exact absurd ⟨(z, t), ⟨mem_univ z, Ioo_subset_Icc_self ht⟩, e⟩ hy
  filter_upwards [eventually_all.2 hslab,
    eventually_nhdsWithin_iff.1 (eventually_face_eq hx)] with y hy hface hyP F
  by_cases hc : y ∈ D.cut
  · rw [meets_iff_of_mem_cut hc, hface ⟨hyP, hc⟩]
  · simp only [cut, mem_ofPred_eq, not_forall, not_not] at hc
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := hc
    rw [meets_slab_iff ht, hy i z t ht rfl hyP]

variable [T2Space X]

/-- Along a lift of a path of `P`, being on the face reached by the sheet is locally constant. -/
theorem IsPrime.isLocallyConstant_meets (hD : D.IsPrime) (F : Set X) {x y : X} (γ : Path x y)
    (hγ : ∀ s, γ s ∈ P) :
    IsLocallyConstant fun s =>
      ∃ G, D.reach F (D.crossings.lift γ s).val = some G ∧ D.Meets (γ s) G := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
  have hval : ∀ a, γ s ∈ D.crossings.U a → ∀ᶠ t in 𝓝 s, (D.crossings.lift γ t).val =
      (D.crossings.lift γ s).val * (D.crossings.g a (γ s))⁻¹ * D.crossings.g a (γ t) := by
    intro a ha
    filter_upwards [(D.crossings.lift γ).continuous.continuousAt.preimage_mem_nhds
      ((D.crossings.isOpen_sheet a
        ((D.crossings.lift γ s).val * (D.crossings.g a (γ s))⁻¹)).mem_nhds
          ⟨by rwa [D.crossings.pt_lift], by rw [D.crossings.pt_lift, inv_mul_cancel_right]⟩)]
      with t ht
    have := ht.2
    rwa [D.crossings.pt_lift] at this
  by_cases hc : γ s ∈ D.cut
  · have hmid : γ s ∉ D.middle := by
      simp only [middle, mem_iUnion, not_exists]
      rintro i ⟨p, hp, e⟩
      exact hc i ⟨p, by simp [show p.2 = 0 from hp], e⟩
    filter_upwards [hval none hmid,
      γ.continuous.continuousAt.eventually (eventually_meets_iff ⟨hγ s, hc⟩)] with t ht hm
    simp only [crossings, Option.elim_none, inv_one, mul_one] at ht
    refine propext ⟨fun ⟨G, hG, hG'⟩ => ⟨G, ht ▸ hG, ?_⟩, fun ⟨G, hG, hG'⟩ => ⟨G, ht ▸ hG, ?_⟩⟩
    · exact (meets_iff_of_mem_cut hc).2 ((hm (hγ t) G).1 hG')
    · exact (hm (hγ t) G).2 ((meets_iff_of_mem_cut hc).1 hG')
  · simp only [cut, mem_ofPred_eq, not_forall, not_not] at hc
    obtain ⟨i, ⟨z₀, t₀⟩, ht₀, hs⟩ := hc
    have hz₀ : z₀ ∈ D.edges i := (D.slab_mem_iff i (z₀, t₀)).1 (hs ▸ hγ s)
    have hnear : ∀ᶠ q in 𝓝 (γ s), q ∈ P → ∃ z t, t ∈ Ioo (-1 : ℝ) 1 ∧ D.slab i (z, t) = q ∧
        ∀ b, D.face (D.side i b z) = D.face (D.side i b z₀) := by
      rw [← hs, ← (D.isOpenEmbedding_slab i).map_nhds_eq, eventually_map]
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
          (show (z₀, t₀).2 ∈ Ioo (-1 : ℝ) 1 from ht₀),
        continuous_fst.continuousAt.eventually (eventually_face_side_eq true hz₀),
        continuous_fst.continuousAt.eventually (eventually_face_side_eq false hz₀)]
        with p hp h1 h0 hP
      refine ⟨p.1, p.2, hp, rfl, fun b => ?_⟩
      have he : p.1 ∈ D.edges i := (D.slab_mem_iff i p).1 hP
      cases b
      exacts [h0 he, h1 he]
    have key : ∀ (g : FreeGroup (Fin m)) (z : closedBall (0 : ℂ) 1) (t : ℝ), t ∈ Ioo (-1 : ℝ) 1 →
        (∀ b, D.face (D.side i b z) = D.face (D.side i b z₀)) →
        ((∃ G, D.reach F (g * D.crossings.g (some i) (D.slab i (z, t))) = some G ∧
            D.Meets (D.slab i (z, t)) G) ↔
          D.reach F g = some (D.face (D.side i false z₀))) := by
      intro g z t ht hz
      simp only [crossings, Option.elim_some, meets_slab_iff ht,
        (D.isOpenEmbedding_slab i).injective.mem_set_image, mem_ofPred_eq, exists_eq_right']
      by_cases h : 0 ≤ t
      · rw [if_pos h, decide_eq_true h, hz true, hD.reach_mul_of_iff hz₀]
      · rw [if_neg h, decide_eq_false h, hz false, mul_one]
    filter_upwards [hval (some i) ⟨(z₀, t₀), hs⟩,
      γ.continuous.continuousAt.eventually hnear] with t ht hq
    obtain ⟨z, u, hu, e, hz⟩ := hq (hγ t)
    have e₁ := key ((D.crossings.lift γ s).val * (D.crossings.g (some i) (γ s))⁻¹) z₀ t₀ ht₀
      fun b => rfl
    rw [hs, inv_mul_cancel_right] at e₁
    have e₂ := key ((D.crossings.lift γ s).val * (D.crossings.g (some i) (γ s))⁻¹) z u hu hz
    rw [e, ← ht] at e₂
    exact propext (e₂.trans e₁.symm)

/-- Following the word of a path of `P` from the face of its start gives the face of its end. -/
theorem IsPrime.reach_word (hD : D.IsPrime) {x y : X} (hx : x ∈ D.cut) (hy : y ∈ D.cut)
    (γ : Path x y) (hγ : ∀ s, γ s ∈ P) :
    D.reach (D.face x) (D.word γ) = some (D.face y) := by
  have h := (hD.isLocallyConstant_meets (D.face x) γ hγ).apply_eq_of_preconnectedSpace 0 1
  rw [D.crossings.lift_zero γ, D.crossings.lift_one γ, γ.source, γ.target] at h
  obtain ⟨G, hG, hyG⟩ := h.mp ⟨D.face x, reach_one _, (meets_iff_of_mem_cut hx).2 rfl⟩
  exact hG.trans (congrArg some ((meets_iff_of_mem_cut hy).1 hyG).symm)

/-- A path of `P` with the trivial word has its two ends in one face. -/
theorem IsPrime.face_eq_of_word_eq_one (hD : D.IsPrime) {x y : X} (hx : x ∈ D.cut)
    (hy : y ∈ D.cut) (γ : Path x y) (hγ : ∀ s, γ s ∈ P) (h : D.word γ = 1) :
    D.face x = D.face y := by
  have := hD.reach_word hx hy γ hγ
  rw [h, reach_one] at this
  exact Option.some.inj this

end SkeinStructure.Guts.DiscSystem

end
