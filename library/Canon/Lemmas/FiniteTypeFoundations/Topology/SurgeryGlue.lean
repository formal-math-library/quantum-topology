/-
Surgeries on the two pieces of a glued space are one surgery on the glued space.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnique
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique

/-!
# Surgery on the pieces of a glued space

A space is covered by closed copies of two spaces that meet only in marked parts, and solid tori
in the two spaces avoid those parts.  If surgery along them gives two spaces, any space covered in
the same way by closed copies of these is the result of surgery on the first glued space along
all the solid tori.  In particular surgeries on the factors are surgeries on a composite and on a
sum along the side.

## Main results

* `FiniteTypeFoundations.IsSurgeryRelBoundary.glue`
* `FiniteTypeFoundations.Cobordism.isSurgeryRelBoundary_composite`
* `FiniteTypeFoundations.Cobordism.isSurgeryRelBoundary_tensor`
-/

open Set Metric Topology Clasper

noncomputable section

namespace FiniteTypeFoundations

variable {ι ι' A A' B B' P P' X Y Z : Type} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace P] [TopologicalSpace P']
  {κA : ι → ℝ × ℂ → A} {κB : ι' → ℝ × ℂ → B} {a : X → A} {a' : X → A'} {b : Y → B} {b' : Y → B'}
  {i : A → P} {j : B → P} {i' : A' → P'} {j' : B' → P'}

omit [TopologicalSpace B] in
/-- An open set of one of two closed pieces that avoids the other is open in the union. -/
theorem isOpen_image_of_disjoint_range (hi : IsEmbedding i) (hj : IsClosed (range j))
    (hcov : range i ∪ range j = univ) {W : Set A} (hW : IsOpen W)
    (hd : Disjoint (i '' W) (range j)) : IsOpen (i '' W) := by
  obtain ⟨O, hO, rfl⟩ := hi.isInducing.isOpen_iff.1 hW
  have e : i '' (i ⁻¹' O) = O ∩ (range j)ᶜ := by
    refine subset_antisymm ?_ ?_
    · rintro p ⟨x, hx, rfl⟩
      exact ⟨hx, disjoint_left.1 hd ⟨x, hx, rfl⟩⟩
    · rintro p ⟨hO', hn⟩
      rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | hp'
      · exact ⟨x, hO', rfl⟩
      · exact absurd hp' hn
  rw [e]
  exact hO.inter hj.isOpen_compl

omit [TopologicalSpace B] in
/-- Solid tori of one piece that avoid the other piece are solid tori of the union. -/
theorem IsOpenSolidTori.comp_piece (hκ : IsOpenSolidTori κA) (hi : IsEmbedding i)
    (hj : IsClosed (range j)) (hcov : range i ∪ range j = univ)
    (hoff : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, i (κA x q) ∉ range j) :
    IsOpenSolidTori fun x => i ∘ κA x := by
  refine ⟨fun x => ⟨hi.continuous.comp_continuousOn (hκ.1 x).1, fun V hV => ?_⟩,
    fun x x' q hq q' hq' => hi.injective.eq_iff.trans (hκ.2 x x' q hq q' hq')⟩
  have e : ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (i ∘ κA x) '' V =
      i '' (((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κA x) '' V) := by
    rw [← image_comp]
    rfl
  rw [e]
  refine isOpen_image_of_disjoint_range hi hj hcov ((hκ.1 x).2 V hV) (disjoint_left.2 ?_)
  rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
  exact hoff x q.1 q.2

/-- The new solid tori of a surgery avoid the marked part. -/
theorem IsTopologicalRegluing.notMem_range {φ : A → A'} {ν : ι → ℝ × ℂ → A'}
    (hκ : IsOpenSolidTori κA) (h : IsTopologicalRegluing κA φ ν) (ha : ∀ u, φ (a u) = a' u)
    (hoff : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κA x q ∉ range a) (x : ι)
    {q : ℝ × ℂ} (hq : q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) : ν x q ∉ range a' := by
  obtain ⟨hemb, -, hcore, -, hglue⟩ := h
  rintro ⟨u, hu⟩
  have hu' : a u ∈ (GraphClasper.tubeCores κA)ᶜ := fun hm => by
    obtain ⟨y, s, hs⟩ : ∃ y s, κA y (s, 0) = a u := by simpa [GraphClasper.tubeCores] using hm
    exact hoff y _ ⟨trivial, mem_ball_self one_pos⟩ ⟨u, hs.symm⟩
  obtain ⟨s, w⟩ := q
  rcases eq_or_ne w 0 with rfl | hw
  · exact hcore x s ⟨a u, hu', (ha u).trans hu⟩
  · have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hq.2
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hg := hglue x w.arg (-s) ‖w‖ ⟨hw0, hw1⟩
    rw [neg_neg, Complex.norm_mul_exp_arg_mul_I, ← hu, ← ha u] at hg
    set w' : ℂ := (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)
    have hn : ‖w'‖ = ‖w‖ := by
      simp only [w', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        norm_norm]
    have hb : (w.arg, w') ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
      ⟨trivial, mem_ball_zero_iff.2 (hn.trans_lt hw1)⟩
    have hm : κA x (w.arg, w') ∈ (GraphClasper.tubeCores κA)ᶜ := fun hm => by
      obtain ⟨y, t, ht⟩ : ∃ y t, κA y (t, 0) = κA x (w.arg, w') := by
        simpa [GraphClasper.tubeCores] using hm
      have e0 : (0 : ℂ) = w' := ((hκ.2 y x _ ⟨trivial, mem_ball_self one_pos⟩ _ hb).1 ht).2.1
      rw [← e0, norm_zero] at hn
      linarith
    exact hoff x _ hb ⟨u, (injOn_iff_injective.2 hemb.injective hm hu' hg).symm⟩

/-- **Surgeries on the two pieces are one surgery on the union.** -/
theorem IsSurgeryRelBoundary.glue {n : Z → P} {n' : Z → P'}
    (hA : IsSurgeryRelBoundary κA a a') (hB : IsSurgeryRelBoundary κB b b')
    (offA : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κA x q ∉ range a)
    (offB : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κB y q ∉ range b)
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hi' : IsClosedEmbedding i') (hj' : IsClosedEmbedding j')
    (hcov : range i ∪ range j = univ) (hcov' : range i' ∪ range j' = univ)
    (hseam : ∀ x y, i x = j y → ∃ u v, x = a u ∧ y = b v ∧ i' (a' u) = j' (b' v))
    (hseam' : ∀ x y, i' x = j' y → ∃ u v, x = a' u ∧ y = b' v ∧ i (a u) = j (b v))
    (hn : ∀ z, (∃ u, n z = i (a u) ∧ n' z = i' (a' u)) ∨
      ∃ v, n z = j (b v) ∧ n' z = j' (b' v)) :
    IsSurgeryRelBoundary (Sum.elim (fun x => i ∘ κA x) fun y => j ∘ κB y) n n' := by
  classical
  obtain ⟨hκA, hoffa, φA, νA, hrA, ha⟩ := hA
  obtain ⟨hκB, hoffb, φB, νB, hrB, hb⟩ := hB
  have hoffA : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, i (κA x q) ∉ range j :=
    fun x q hq ⟨y, e⟩ => by
      obtain ⟨u, v, hu, -⟩ := hseam _ y e.symm
      exact offA x q hq ⟨u, hu.symm⟩
  have hoffB : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, j (κB y q) ∉ range i :=
    fun y q hq ⟨x, e⟩ => by
      obtain ⟨u, v, -, hv, -⟩ := hseam x _ e
      exact offB y q hq ⟨v, hv.symm⟩
  have hoffA' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, i' (νA x q) ∉ range j' :=
    fun x q hq ⟨y, e⟩ => by
      obtain ⟨u, v, hu, -⟩ := hseam' _ y e.symm
      exact hrA.notMem_range hκA ha offA x hq ⟨u, hu.symm⟩
  have hoffB' : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, j' (νB y q) ∉ range i' :=
    fun y q hq ⟨x, e⟩ => by
      obtain ⟨u, v, -, hv, -⟩ := hseam' x _ e
      exact hrB.notMem_range hκB hb offB y hq ⟨v, hv.symm⟩
  have hTA := hκA.comp_piece hi.isEmbedding hj.isClosed_range hcov hoffA
  have hTB := hκB.comp_piece hj.isEmbedding hi.isClosed_range (by rwa [union_comm]) hoffB
  have hTA' := hrA.2.1.comp_piece hi'.isEmbedding hj'.isClosed_range hcov' hoffA'
  have hTB' := hrB.2.1.comp_piece hj'.isEmbedding hi'.isClosed_range (by rwa [union_comm]) hoffB'
  set C := (GraphClasper.tubeCores (Sum.elim (fun x => i ∘ κA x) fun y => j ∘ κB y))ᶜ with hC
  have h0 : ∀ s : ℝ, ((s, 0) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun s =>
    ⟨trivial, mem_ball_self one_pos⟩
  have hmemA : ∀ x, i x ∈ C ↔ x ∈ (GraphClasper.tubeCores κA)ᶜ := fun x => by
    simp only [hC, GraphClasper.tubeCores, mem_compl_iff, iUnion_sum, Sum.elim_inl, Sum.elim_inr,
      mem_union, mem_iUnion, mem_range, Function.comp_apply, hi.injective.eq_iff, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨y, s, e⟩ => hoffB y _ (h0 s) ⟨x, e.symm⟩⟩⟩
  have hmemB : ∀ y, j y ∈ C ↔ y ∈ (GraphClasper.tubeCores κB)ᶜ := fun y => by
    simp only [hC, GraphClasper.tubeCores, mem_compl_iff, iUnion_sum, Sum.elim_inl, Sum.elim_inr,
      mem_union, mem_iUnion, mem_range, Function.comp_apply, hj.injective.eq_iff, not_or]
    exact ⟨fun h => h.2, fun h => ⟨fun ⟨x, s, e⟩ => hoffA x _ (h0 s) ⟨y, e.symm⟩, h⟩⟩
  let φ : P → P' := fun p => if hp : ∃ x, i x = p then i' (φA hp.choose)
    else j' (φB ((hcov.symm.subset (mem_univ p)).resolve_left hp).choose)
  have hφA : ∀ x, φ (i x) = i' (φA x) := fun x => by
    have hp : ∃ x', i x' = i x := ⟨x, rfl⟩
    simp only [φ, dif_pos hp, hi.injective hp.choose_spec]
  have hφB : ∀ y, φ (j y) = j' (φB y) := fun y => by
    by_cases hp : ∃ x, i x = j y
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨u, v, rfl, rfl, e⟩ := hseam x y hx
      rw [← hx, hφA, ha, hb, e]
    · simp only [φ, dif_neg hp]
      rw [hj.injective ((hcov.symm.subset (mem_univ (j y))).resolve_left hp).choose_spec]
  have hinjA := injOn_iff_injective.2 hrA.1.injective
  have hinjB := injOn_iff_injective.2 hrB.1.injective
  have hback : ∀ x y, x ∈ (GraphClasper.tubeCores κA)ᶜ → y ∈ (GraphClasper.tubeCores κB)ᶜ →
      i' (φA x) = j' (φB y) → i x = j y := by
    intro x y hx hy e
    obtain ⟨u, v, eu, ev, e'⟩ := hseam' _ _ e
    have hu : a u ∈ (GraphClasper.tubeCores κA)ᶜ := fun hm => by
      obtain ⟨x', s, hs⟩ : ∃ x' s, κA x' (s, 0) = a u := by simpa [GraphClasper.tubeCores] using hm
      exact offA x' _ (h0 s) ⟨u, hs.symm⟩
    have hv : b v ∈ (GraphClasper.tubeCores κB)ᶜ := fun hm => by
      obtain ⟨y', s, hs⟩ : ∃ y' s, κB y' (s, 0) = b v := by simpa [GraphClasper.tubeCores] using hm
      exact offB y' _ (h0 s) ⟨v, hs.symm⟩
    rw [hinjA hx hu (eu.trans (ha u).symm), hinjB hy hv (ev.trans (hb v).symm), e']
  have hn' : ∀ z, n z ∈ C := fun z => by
    rcases hn z with ⟨u, e, -⟩ | ⟨v, e, -⟩ <;> rw [e]
    · exact (hmemA _).2 (hoffa u)
    · exact (hmemB _).2 (hoffb v)
  refine ⟨⟨?_, ?_⟩, hn', φ, Sum.elim (fun x => i' ∘ νA x) fun y => j' ∘ νB y,
    ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rintro (x | y)
    exacts [hTA.1 x, hTB.1 y]
  · rintro (x | y) (x' | y') q hq q' hq'
    · simpa using hTA.2 x x' q hq q' hq'
    · exact iff_of_false (fun e => hoffA x q hq ⟨_, e.symm⟩) (by simp)
    · exact iff_of_false (fun e => hoffA x' q' hq' ⟨_, e⟩) (by simp)
    · simpa using hTB.2 y y' q hq q' hq'
  · have hcA : ContinuousOn φ (i '' (GraphClasper.tubeCores κA)ᶜ) := by
      rw [hi.isInducing.continuousOn_image_iff]
      exact (hi'.continuous.comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 hrA.1.continuous)).congr fun x _ => hφA x
    have hcB : ContinuousOn φ (j '' (GraphClasper.tubeCores κB)ᶜ) := by
      rw [hj.isInducing.continuousOn_image_iff]
      exact (hj'.continuous.comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 hrB.1.continuous)).congr fun y _ => hφB y
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 fun p hp => ?_) ?_ ?_
    · have e : C = (C ∩ range i) ∪ (C ∩ range j) := by
        rw [← inter_union_distrib_left, hcov, inter_univ]
      show ContinuousWithinAt φ C p
      rw [e, continuousWithinAt_union]
      refine ⟨?_, ?_⟩
      · by_cases hpi : p ∈ range i
        · obtain ⟨x, rfl⟩ := hpi
          refine (hcA _ ⟨x, (hmemA x).1 hp, rfl⟩).mono ?_
          rintro _ ⟨hq, x', rfl⟩
          exact ⟨x', (hmemA x').1 hq, rfl⟩
        · exact continuousWithinAt_of_notMem_closure fun h =>
            hpi (closure_minimal inter_subset_right hi.isClosed_range h)
      · by_cases hpj : p ∈ range j
        · obtain ⟨y, rfl⟩ := hpj
          refine (hcB _ ⟨y, (hmemB y).1 hp, rfl⟩).mono ?_
          rintro _ ⟨hq, y', rfl⟩
          exact ⟨y', (hmemB y').1 hq, rfl⟩
        · exact continuousWithinAt_of_notMem_closure fun h =>
            hpj (closure_minimal inter_subset_right hj.isClosed_range h)
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ (e : φ p = φ q)
      refine Subtype.ext ?_
      show p = q
      rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
        rcases hcov.symm.subset (mem_univ q) with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · rw [hφA, hφA] at e
        rw [hinjA ((hmemA x).1 hp) ((hmemA x').1 hq) (hi'.injective e)]
      · rw [hφA, hφB] at e
        exact hback x y' ((hmemA x).1 hp) ((hmemB y').1 hq) e
      · rw [hφA, hφB] at e
        exact (hback x' y ((hmemA x').1 hq) ((hmemB y).1 hp) e.symm).symm
      · rw [hφB, hφB] at e
        rw [hinjB ((hmemB y).1 hp) ((hmemB y').1 hq) (hj'.injective e)]
    · intro O hO
      obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hO
      set QA := (GraphClasper.tubeCores κA)ᶜ.domRestrict φA '' ((fun x => i x.1) ⁻¹' U)
      set QB := (GraphClasper.tubeCores κB)ᶜ.domRestrict φB '' ((fun y => j y.1) ⁻¹' U)
      have hQA : IsOpen QA :=
        hrA.1.isOpenMap _ (hU.preimage (hi.continuous.comp continuous_subtype_val))
      have hQB : IsOpen QB :=
        hrB.1.isOpenMap _ (hU.preimage (hj.continuous.comp continuous_subtype_val))
      have e : C.domRestrict φ '' (Subtype.val ⁻¹' U) = (i' '' QAᶜ ∪ j' '' QBᶜ)ᶜ := by
        refine subset_antisymm ?_ fun p hp => ?_
        · rintro _ ⟨⟨p, hp⟩, hpU, rfl⟩
          show φ p ∉ _
          rintro (⟨x', hx', e⟩ | ⟨y', hy', e⟩)
          · refine hx' ?_
            rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | ⟨y, rfl⟩
            · rw [hφA] at e
              exact ⟨⟨x, (hmemA x).1 hp⟩, hpU, (hi'.injective e).symm⟩
            · rw [hφB] at e
              obtain ⟨u, v, rfl, ev, e'⟩ := hseam' _ _ e
              have hv : b v ∈ (GraphClasper.tubeCores κB)ᶜ := fun hm => by
                obtain ⟨z, s, hs⟩ : ∃ z s, κB z (s, 0) = b v := by
                  simpa [GraphClasper.tubeCores] using hm
                exact offB z _ (h0 s) ⟨v, hs.symm⟩
              have hy := hinjB ((hmemB y).1 hp) hv (ev.trans (hb v).symm)
              subst hy
              refine ⟨⟨a u, ?_⟩, ?_, ha u⟩
              · exact (hmemA _).1 (by rw [e']; exact hp)
              · show i (a u) ∈ U
                rw [e']
                exact hpU
          · refine hy' ?_
            rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | ⟨y, rfl⟩
            · rw [hφA] at e
              obtain ⟨u, v, eu, rfl, e'⟩ := hseam' _ _ e.symm
              have hu : a u ∈ (GraphClasper.tubeCores κA)ᶜ := fun hm => by
                obtain ⟨z, s, hs⟩ : ∃ z s, κA z (s, 0) = a u := by
                  simpa [GraphClasper.tubeCores] using hm
                exact offA z _ (h0 s) ⟨u, hs.symm⟩
              have hx := hinjA ((hmemA x).1 hp) hu (eu.trans (ha u).symm)
              subst hx
              refine ⟨⟨b v, ?_⟩, ?_, hb v⟩
              · exact (hmemB _).1 (by rw [← e']; exact hp)
              · show j (b v) ∈ U
                rw [← e']
                exact hpU
            · rw [hφB] at e
              exact ⟨⟨y, (hmemB y).1 hp⟩, hpU, (hj'.injective e).symm⟩
        · rcases hcov'.symm.subset (mem_univ p) with ⟨x', rfl⟩ | ⟨y', rfl⟩
          · obtain ⟨⟨x, hx⟩, hxU, rfl⟩ : x' ∈ QA :=
              of_not_not fun h => hp (Or.inl ⟨x', h, rfl⟩)
            exact ⟨⟨i x, (hmemA x).2 hx⟩, hxU, hφA x⟩
          · obtain ⟨⟨y, hy⟩, hyU, rfl⟩ : y' ∈ QB :=
              of_not_not fun h => hp (Or.inr ⟨y', h, rfl⟩)
            exact ⟨⟨j y, (hmemB y).2 hy⟩, hyU, hφB y⟩
      rw [e]
      exact ((hi'.isClosedMap _ hQA.isClosed_compl).union
        (hj'.isClosedMap _ hQB.isClosed_compl)).isOpen_compl
  · rintro (x | y)
    exacts [hTA'.1 x, hTB'.1 y]
  · rintro (x | y) (x' | y') q hq q' hq'
    · simpa using hTA'.2 x x' q hq q' hq'
    · exact iff_of_false (fun e => hoffA' x q hq ⟨_, e.symm⟩) (by simp)
    · exact iff_of_false (fun e => hoffA' x' q' hq' ⟨_, e⟩) (by simp)
    · simpa using hTB'.2 y y' q hq q' hq'
  · rintro (x | y) s ⟨p, hp, e⟩
    · rcases hcov.symm.subset (mem_univ p) with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [hφA] at e
        exact hrA.2.2.1 x s ⟨z, (hmemA z).1 hp, hi'.injective e⟩
      · rw [hφB] at e
        exact hoffA' x _ (h0 s) ⟨_, e⟩
    · rcases hcov.symm.subset (mem_univ p) with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [hφA] at e
        exact hoffB' y _ (h0 s) ⟨_, e⟩
      · rw [hφB] at e
        exact hrB.2.2.1 y s ⟨z, (hmemB z).1 hp, hj'.injective e⟩
  · refine eq_univ_of_forall fun p => ?_
    rcases hcov'.symm.subset (mem_univ p) with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rcases hrA.2.2.2.1.symm.subset (mem_univ x') with ⟨x, hx, rfl⟩ | h
      · exact Or.inl ⟨i x, (hmemA x).2 hx, hφA x⟩
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl k, q, hq, rfl⟩)
    · rcases hrB.2.2.2.1.symm.subset (mem_univ y') with ⟨y, hy, rfl⟩ | h
      · exact Or.inl ⟨j y, (hmemB y).2 hy, hφB y⟩
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨Sum.inr k, q, hq, rfl⟩)
  · rintro (x | y) t θ r hr
    · exact (hφA _).trans (congrArg i' (hrA.2.2.2.2 x t θ r hr))
    · exact (hφB _).trans (congrArg j' (hrB.2.2.2.2 y t θ r hr))
  · intro z
    rcases hn z with ⟨u, e, e'⟩ | ⟨v, e, e'⟩
    · rw [e, e', hφA, ha]
    · rw [e, e', hφB, hb]

namespace Cobordism

/-- A continuous embedding of one cobordism into another is closed. -/
theorem isClosedEmbedding_of_isEmbedding {g f h k : ℕ} {M : Cobordism g f} {N : Cobordism h k}
    {i : C(M.carrier, N.carrier)} (hi : IsEmbedding i) : IsClosedEmbedding i :=
  haveI := M.compactSpace
  haveI := N.isTopologicalManifold.2.1
  ⟨hi, (isCompact_range i.continuous).isClosed⟩

/-- **Surgeries on the factors are a surgery on the composite.** -/
theorem isSurgeryRelBoundary_composite {g h f : ℕ} {M M' : Cobordism g h} {N N' : Cobordism h f}
    {P P' : Cobordism g f} {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)}
    {ι ι' : Type} {κA : ι → ℝ × ℂ → M.carrier} {κB : ι' → ℝ × ℂ → N.carrier}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x)
    (ht : ∀ x, P.top x = i (M.top x)) (hbo : ∀ x, P.bottom x = j (N.bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → P.side p = i (M.side q))
    (hd : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P.side p = j (N.side q))
    (hP' : IsComposite M' N' P')
    (hA : IsSurgeryRelBoundary κA M.param M'.param) (hB : IsSurgeryRelBoundary κB N.param N'.param)
    (offA : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κA x q ∉ range M.param)
    (offB : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κB y q ∉ range N.param) :
    IsSurgeryRelBoundary (Sum.elim (fun x => i ∘ κA x) fun y => j ∘ κB y) P.param P'.param := by
  obtain ⟨i', j', hi', hj', hcov', hm', ht', hbo', hu', hd'⟩ := hP'
  refine hA.glue hB offA offB (isClosedEmbedding_of_isEmbedding hi)
    (isClosedEmbedding_of_isEmbedding hj) (isClosedEmbedding_of_isEmbedding hi')
    (isClosedEmbedding_of_isEmbedding hj') hcov hcov' (fun x y e => ?_) (fun x y e => ?_)
    fun p => ?_
  · obtain ⟨w, rfl, rfl⟩ := (hm x y).1 e
    exact ⟨_, _, rfl, rfl, (hm' _ _).2 ⟨w, rfl, rfl⟩⟩
  · obtain ⟨w, rfl, rfl⟩ := (hm' x y).1 e
    exact ⟨_, _, rfl, rfl, (hm _ _).2 ⟨w, rfl, rfl⟩⟩
  · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨_, ht x, ht' x⟩
    · rcases le_total 0 ((x : Space) 2) with hy | hy
      · exact Or.inl ⟨_, (IsComposite.side_eq hu hd x).1 hy, (IsComposite.side_eq hu' hd' x).1 hy⟩
      · exact Or.inr ⟨_, (IsComposite.side_eq hu hd x).2 hy, (IsComposite.side_eq hu' hd' x).2 hy⟩
    · exact Or.inr ⟨_, hbo x, hbo' x⟩

/-- **Surgeries on the summands are a surgery on the sum along the side.** -/
theorem isSurgeryRelBoundary_tensor {g f h k : ℕ} {M M' : Cobordism g f} {N N' : Cobordism h k}
    {P P' : Cobordism (g + h) (f + k)} {i : C(M.carrier, P.carrier)}
    {j : C(N.carrier, P.carrier)} {ι ι' : Type} {κA : ι → ℝ × ℂ → M.carrier}
    {κB : ι' → ℝ × ℂ → N.carrier}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z))
    (ht₁ : ∀ x, P.top (sumLeft g h x) = i (M.top x))
    (ht₂ : ∀ x, P.top (sumRight g h x) = j (N.top x))
    (hb₁ : ∀ x, P.bottom (sumLeft f k x) = i (M.bottom x))
    (hb₂ : ∀ x, P.bottom (sumRight f k x) = j (N.bottom x))
    (hs₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → P.side p = i (M.side q))
    (hs₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → P.side p = j (N.side q))
    (hP' : IsTensor M' N' P')
    (hA : IsSurgeryRelBoundary κA M.param M'.param) (hB : IsSurgeryRelBoundary κB N.param N'.param)
    (offA : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κA x q ∉ range M.param)
    (offB : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κB y q ∉ range N.param) :
    IsSurgeryRelBoundary (Sum.elim (fun x => i ∘ κA x) fun y => j ∘ κB y) P.param P'.param := by
  obtain ⟨i', j', hi', hj', hcov', hm', u₁, u₂, c₁, c₂, r₁, r₂⟩ := hP'
  refine hA.glue hB offA offB (isClosedEmbedding_of_isEmbedding hi)
    (isClosedEmbedding_of_isEmbedding hj) (isClosedEmbedding_of_isEmbedding hi')
    (isClosedEmbedding_of_isEmbedding hj') hcov hcov' (fun x y e => ?_) (fun x y e => ?_)
    fun p => ?_
  · obtain ⟨y', z, rfl, rfl⟩ := (hm x y).1 e
    exact ⟨_, _, rfl, rfl, (hm' _ _).2 ⟨y', z, rfl, rfl⟩⟩
  · obtain ⟨y', z, rfl, rfl⟩ := (hm' x y).1 e
    exact ⟨_, _, rfl, rfl, (hm _ _).2 ⟨y', z, rfl, rfl⟩⟩
  · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ x) with
        ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨_, ht₁ y, u₁ y⟩
      · exact Or.inr ⟨_, ht₂ y, u₂ y⟩
    · rcases exists_sideLeftCoord_or_sideRightCoord g f h k x with
        ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
      · exact Or.inl ⟨_, hs₁ x q h0 h1 h2, r₁ x q h0 h1 h2⟩
      · exact Or.inr ⟨_, hs₂ x q h0 h1 h2, r₂ x q h0 h1 h2⟩
    · rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ x) with
        ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨_, hb₁ y, c₁ y⟩
      · exact Or.inr ⟨_, hb₂ y, c₂ y⟩

end Cobordism

end FiniteTypeFoundations

end
