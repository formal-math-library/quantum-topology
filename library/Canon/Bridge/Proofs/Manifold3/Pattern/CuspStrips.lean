/-
Strips of a lifted cusp component beside a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CuspArcs
import Canon.Lemmas.Manifold3.Pattern.PeriodicLines

/-!
# Strips of a lifted cusp component

Let a nontrivial element keep a lifted cusp component and a lifted piece beside the surface that
reaches it.  The lifted surfaces meet the component in periodic curves of one direction, so in
coordinates in which this is horizontal they are level lines with two sides each.  The piece is on
one side of each, so the component is all in its closure, a plane without lines, or it is seen
there between two borders, lines or edges, which are kept by what keeps both.

## Main results

* `Manifold3.Pattern.MeetsCusp.exists_horizontal`: horizontal coordinates.
* `Manifold3.Pattern.MeetsCusp.strips`: the condition on strips.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Function Topology TopManifold Canon
open scoped Pointwise

namespace Manifold3.Pattern

namespace CuspPlane

variable {X W : Type} [TopologicalSpace W] {p : W → X} {Q : Set W} {D O : Set X}
  (χ : CuspPlane p Q D O)

/-- A pushed closed set is closed, in a closed component. -/
theorem isClosed_push (hQ : IsClosed Q) {U : Set (ℝ × ℝ)} (hU : IsClosed U) :
    IsClosed (χ.push U) := by
  rw [χ.push_eq_image, show (fun x => (χ.chart x : W)) = Subtype.val ∘ χ.chart from rfl,
    image_comp]
  exact hQ.isClosedEmbedding_subtypeVal.isClosedMap _
    (χ.chart.isClosedMap _ (hU.preimage continuous_subtype_val))

/-- An element moves a pushed set by its translation. -/
theorem smul_push {U : Set (ℝ × ℝ)} (hU : U ⊆ χ.domain) (c) :
    c.1 • χ.push U = χ.push ((fun x => x + χ.shift c) '' U) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, hd, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, χ.add_shift_mem hd c, χ.smul_chart c ⟨x, hd⟩ _ rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, hd, rfl⟩
    exact ⟨_, χ.mem_push hx (hU hx), (χ.smul_chart c ⟨x, hU hx⟩ ⟨_, hd⟩ rfl).symm⟩

/-- A set of the component is what is pushed from its coordinates. -/
theorem push_pull (Z : Set W) : χ.push (χ.pull Z) = Q ∩ Z := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, ⟨hd, hZ⟩, _, rfl⟩
    exact ⟨(χ.chart _).2, hZ⟩
  · obtain ⟨x, rfl⟩ := χ.exists_eq hy.1
    exact χ.mem_push (show x.1 ∈ χ.pull Z from ⟨x.2, hy.2⟩) x.2

/-- Pushing commutes with unions. -/
theorem push_union (U V : Set (ℝ × ℝ)) : χ.push (U ∪ V) = χ.push U ∪ χ.push V := by
  simp only [χ.push_eq_image, preimage_union, image_union]

/-- Disjoint sets are pushed to disjoint sets. -/
theorem disjoint_push_push {U V : Set (ℝ × ℝ)} (h : Disjoint U V) :
    Disjoint (χ.push U) (χ.push V) := by
  simp only [χ.push_eq_image]
  exact (disjoint_image_iff (Subtype.val_injective.comp χ.chart.injective)).2 (h.preimage _)

end CuspPlane

namespace MeetsCusp

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {C : TwoSidedCut X}
  {K D : Set X} (h : MeetsCusp C p K D) (hp : IsUniversalCover p) (w₀ : W)
  [LocallyPathConnectedSpace W] [T2Space X]
  {w : W} (χ : CuspPlane p (connectedComponentIn (p ⁻¹' K) w) D (closure (boundary 3 X \ K)))

include h χ in
/-- **Horizontal coordinates**: in some the lifted surfaces meet the component in simple
horizontally periodic curves, if none meets a side. -/
theorem exists_horizontal
    (hmiss : ∀ (e : Piece (p w₀) C.surface),
      ∀ y ∈ connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e, p y ∉ D) :
    ∃ χ' : CuspPlane p (connectedComponentIn (p ⁻¹' K) w) D (closure (boundary 3 X \ K)),
      ∀ e : Piece (p w₀) C.surface,
        (connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e).Nonempty →
        ∃ (θ : ℝ → ℝ × ℝ) (τ : ℝ), Continuous θ ∧ range θ = χ'.pull (hp.pieceSet w₀ e) ∧
          (∀ s, θ (s + 1) = θ s + (τ, 0)) ∧ τ ≠ 0 ∧ (∀ s, (θ s).2 ∈ interior χ'.levels) ∧
          ∀ s s', ∀ m : ℤ, θ s = θ s' + ((m : ℝ) * τ, 0) → ∃ n : ℤ, s - s' = n := by
  suffices hkey : ∃ χ' : CuspPlane p (connectedComponentIn (p ⁻¹' K) w) D
      (closure (boundary 3 X \ K)), ∀ e : Piece (p w₀) C.surface, ∀ (θ : ℝ → ℝ × ℝ) c,
        Continuous θ → range θ = χ'.pull (hp.pieceSet w₀ e) →
        (∀ s, θ (s + 1) = θ s + χ'.shift c) → (χ'.shift c).2 = 0 by
    obtain ⟨χ', hχ'⟩ := hkey
    refine ⟨χ', fun e ⟨z, hzQ, hze⟩ => ?_⟩
    obtain ⟨θ, c, hθ, hr, hper, hne, hint, hsimp⟩ := h.exists_period hp w₀ χ' hzQ hze (hmiss e)
    have h2 := hχ' e θ c hθ hr hper
    have hτ : χ'.shift c = ((χ'.shift c).1, 0) := Prod.ext rfl h2
    refine ⟨θ, (χ'.shift c).1, hθ, hr, fun s => hτ ▸ hper s,
      fun h1 => hne (Prod.ext h1 h2), hint, fun s s' m hm => hsimp s s' (c ^ m) ?_⟩
    rw [hm, χ'.shift_zpow, hτ]
    simp
  by_cases hstrip : χ.levels = univ
  swap
  · exact ⟨χ, fun e θ c _ _ _ => χ.shift_snd hstrip c⟩
  by_cases hex : ∃ e : Piece (p w₀) C.surface, (connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e).Nonempty
  swap
  · exact ⟨χ, fun e θ c _ hr _ => absurd ⟨e, by
      obtain ⟨hd, he⟩ := hr.le (mem_range_self (0 : ℝ))
      exact ⟨_, (χ.chart _).2, he⟩⟩ hex⟩
  obtain ⟨e₀, z₀, hz₀, hz₀e⟩ := hex
  obtain ⟨θ₀, c₀, hθ₀, hr₀, hper₀, hne₀, -, -⟩ := h.exists_period hp w₀ χ hz₀ hz₀e (hmiss e₀)
  set a := (χ.shift c₀).1
  set b := (χ.shift c₀).2
  have hab : a * a + b * b ≠ 0 := fun h0 => hne₀ (Prod.ext
    (show a = 0 by nlinarith [mul_self_nonneg a, mul_self_nonneg b])
    (show b = 0 by nlinarith [mul_self_nonneg a, mul_self_nonneg b]))
  let M : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1 * a - x.2 * b, x.1 * b + x.2 * a)
      invFun := fun x => ((x.1 * a + x.2 * b) * (a * a + b * b)⁻¹,
        (x.2 * a - x.1 * b) * (a * a + b * b)⁻¹)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring
      left_inv := fun x => by
        refine Prod.ext ?_ ?_ <;> dsimp only
        · linear_combination x.1 * mul_inv_cancel₀ hab
        · linear_combination x.2 * mul_inv_cancel₀ hab
      right_inv := fun x => by
        refine Prod.ext ?_ ?_ <;> dsimp only
        · linear_combination x.1 * mul_inv_cancel₀ hab
        · linear_combination x.2 * mul_inv_cancel₀ hab }
  refine ⟨χ.linear hstrip M, fun e θ c hθ hr hper => ?_⟩
  set χ' := χ.linear hstrip M
  have hM : M.symm (χ.shift c₀) = (1, 0) := by
    rw [M.symm_apply_eq]
    ext <;> simp [M, a, b]
  have hr₀' : range (M.symm ∘ θ₀) = χ'.pull (hp.pieceSet w₀ e₀) := by
    rw [range_comp, hr₀, χ.pull_linear]
  have hl : IsLevelLine χ'.levels (χ'.pull (hp.pieceSet w₀ e₀)) := by
    refine hr₀' ▸ isLevelLine_range (τ := 1) (M.symm.continuous.comp hθ₀) (fun s => ?_) one_ne_zero
      (fun s => by rw [show χ'.levels = univ from rfl, interior_univ]; trivial)
      (hr₀'.symm ▸ χ'.isClosed_pull (C.isClosed_pieceSet hp w₀ e₀))
    rw [comp_apply, hper₀, map_add, hM]
    rfl
  obtain ⟨lo, hi, -, -, -, hlev⟩ := hl.exists_bounds
  by_contra hc
  set τ := χ'.shift c
  have hint : ∀ n : ℤ, θ n = θ 0 + (n : ℝ) • τ := fun n => by
    have hg : Periodic (fun s : ℝ => θ s - s • τ) 1 := fun s => by
      simp only [hper s, add_smul, one_smul]
      abel
    have h1 := hg.int_mul n 0
    rw [mul_one, zero_add, zero_smul, sub_zero] at h1
    exact sub_eq_iff_eq_add.1 h1
  obtain ⟨⟨n₁, hn₁⟩, n₂, hn₂⟩ :=
    exists_int_mul_lt_and_lt hc (|(θ 0).2| + |lo| + |hi| + 1)
  have hlo : (θ n₁).2 < lo := by
    rw [hint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith [le_abs_self (θ 0).2, neg_abs_le lo, abs_nonneg hi]
  have hhi : hi < (θ n₂).2 := by
    rw [hint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith [neg_abs_le (θ 0).2, le_abs_self hi, abs_nonneg lo]
  by_cases he : e = e₀
  · subst he
    linarith [(hlev _ (hr.le (mem_range_self (n₁ : ℝ)))).1]
  refine not_isPreconnected_crossing hl.isClosed hl.isPreconnected hl.exists_lt hl.exists_gt hlev
    (disjoint_left.2 fun z hz hz' => he ?_) (mem_range_self _) (mem_range_self _) hlo hhi
    (isPreconnected_range hθ)
  obtain ⟨_, h1⟩ := hr.le hz
  obtain ⟨_, h2⟩ := hz'
  exact h1.2.symm.trans h2.2

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

include h χ in
/-- **The condition on strips.**  A lifted component that a nontrivial element keeps with a piece
beside it lies in the closure of the piece without sides, or is seen there between two of them that
are kept by what keeps both, a cyclic group. -/
theorem strips (hp : IsUniversalCover p) {g : deckTransformations p} (hg : g ≠ 1) {v : W}
    (hv : p v ∉ C.surface) (hw : p w ∈ K)
    (hcl : w ∈ closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v))
    (hgR : g • connectedComponentIn (p ⁻¹' C.surfaceᶜ) v =
      connectedComponentIn (p ⁻¹' C.surfaceᶜ) v)
    (hgQ : g • connectedComponentIn (p ⁻¹' K) w = connectedComponentIn (p ⁻¹' K) w) :
    let Q := connectedComponentIn (p ⁻¹' K) w
    let R := connectedComponentIn (p ⁻¹' C.surfaceᶜ) v
    let s := Q ∩ closure R ∩
      p ⁻¹' (D ∪ {x ∈ C.surface ∩ K | Disjoint (connectedComponentIn (C.surface ∩ K) x) D})
    (s = ∅ ∧ Q ⊆ closure R) ∨
      ∃ a ∈ s, ∃ b ∈ s, connectedComponentIn s a ≠ connectedComponentIn s b ∧
        s = connectedComponentIn s a ∪ connectedComponentIn s b ∧
        MulAction.stabilizer (deckTransformations p) R ⊓
            MulAction.stabilizer (deckTransformations p) Q ≤
          MulAction.stabilizer (deckTransformations p) (connectedComponentIn s a) ⊓
            MulAction.stabilizer (deckTransformations p) (connectedComponentIn s b) ∧
        IsCyclic ↥(MulAction.stabilizer (deckTransformations p) R ⊓
            MulAction.stabilizer (deckTransformations p) Q) := by
  intro Q R s
  have hloc := IsSplitting.exists_nhds_loops_null h.isManifold
  set v₀ := hp.pieceAt v C.surfaceᶜ v hv
  have hR : R = hp.pieceSet v v₀ := by
    refine Subset.antisymm (fun y hy => ?_)
      ((hp.isPathConnected_pieceSet v v₀).isConnected.isPreconnected.subset_connectedComponentIn
        ⟨hv, rfl⟩ fun z hz => hz.1)
    obtain ⟨r, hr⟩ := C.exists_subset_pieceSet_compl hp v isPreconnected_connectedComponentIn
      (disjoint_left.2 fun x hx hxS => connectedComponentIn_subset (p ⁻¹' C.surfaceᶜ) v hx hxS)
      (mem_connectedComponentIn (F := p ⁻¹' C.surfaceᶜ) hv)
    obtain ⟨_, h'⟩ := hr (mem_connectedComponentIn (F := p ⁻¹' C.surfaceᶜ) hv)
    obtain rfl : r = v₀ := h'.symm
    exact hr hy
  have hclR : closure R = C.region hp v v₀ := hR ▸ C.closure_pieceSet_compl hp v v₀
  have hkeep : ∀ c : deckTransformations p, c ∈ MulAction.stabilizer (deckTransformations p) R →
      c ∈ MulAction.stabilizer (deckTransformations p) (C.region hp v v₀) := fun c hc => by
    rw [MulAction.mem_stabilizer_iff, ← hclR]
    conv_rhs => rw [← MulAction.mem_stabilizer_iff.1 hc]
    exact c.1.image_closure R
  have hwQ : w ∈ Q := mem_connectedComponentIn (F := p ⁻¹' K) hw
  have hQc : IsClosed Q := by
    rw [show Q = connectedComponentIn (p ⁻¹' K) w from rfl,
      connectedComponentIn_eq_image (show w ∈ p ⁻¹' K from hw)]
    exact (h.isClosed_cusp.preimage hp.isCoveringMap.continuous
      ).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hmiss : ∀ (e : Piece (p v) C.surface), ∀ y ∈ Q ∩ hp.pieceSet v e, p y ∉ D := fun e y hy =>
    h.forall_not_mem_side hp v χ (g := ⟨g, hgQ⟩) (fun e1 => hg (congrArg Subtype.val e1))
      (hkeep g hgR) ⟨w, hwQ, hclR ▸ hcl⟩ hy
  obtain ⟨χ', hline'⟩ := h.exists_horizontal hp v χ hmiss
  have hIo := χ'.ordConnected_levels
  set A := χ'.pull (C.region hp v v₀) with hA
  set 𝓛 : Set (Set (ℝ × ℝ)) :=
    {L | L.Nonempty ∧ ∃ e : Piece (p v) C.surface, L = χ'.pull (hp.pieceSet v e)}
  have hQne : ∀ {e : Piece (p v) C.surface}, (χ'.pull (hp.pieceSet v e)).Nonempty →
      (Q ∩ hp.pieceSet v e).Nonempty := fun ⟨x, hd, hxe⟩ => ⟨_, (χ'.chart ⟨x, hd⟩).2, hxe⟩
  have hline : ∀ L ∈ 𝓛, IsLevelLine χ'.levels L := by
    rintro _ ⟨hLne, e, rfl⟩
    obtain ⟨θ, τ, hθ, hr, hper, hτ, hint, -⟩ := hline' e (hQne hLne)
    exact hr ▸ isLevelLine_range hθ hper hτ hint (hr ▸ χ'.isClosed_pull (C.isClosed_pieceSet hp v e))
  have hdisj : 𝓛.PairwiseDisjoint id := by
    rintro _ ⟨-, e, rfl⟩ _ ⟨-, e', rfl⟩ hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨_, h1⟩ := hx
    obtain ⟨_, h2⟩ := hx'
    rw [show e = e' from h1.2.symm.trans h2.2]
  have hin : ∀ L ∈ 𝓛, (A ∩ L).Nonempty → L ⊆ A := by
    rintro _ ⟨-, e, rfl⟩ ⟨x, ⟨_, hxA⟩, _, hxe⟩
    exact χ'.pull_mono (C.pieceSet_subset_region hp v (C.eq_end_of_mem_region hp v hxe hxA))
  have hunion : ⋃₀ 𝓛 = χ'.pull (p ⁻¹' C.surface) := by
    refine Subset.antisymm (sUnion_subset ?_) fun x hx => ?_
    · rintro _ ⟨-, e, rfl⟩
      exact χ'.pull_mono fun y hy => hy.1
    · obtain ⟨hd, hxS⟩ := hx
      have hm : x ∈ χ'.pull (hp.pieceSet v (hp.pieceAt v C.surface _ hxS)) := ⟨hd, hxS, rfl⟩
      exact ⟨_, ⟨⟨x, hm⟩, _, rfl⟩, hm⟩
  have hoff : A \ ⋃₀ 𝓛 = χ'.pull (hp.pieceSet v v₀) := by
    rw [hunion]
    ext x
    constructor
    · rintro ⟨⟨hd, hr | ⟨hS, -⟩⟩, hnS⟩
      · exact ⟨hd, hr⟩
      · exact absurd ⟨hd, hS⟩ hnS
    · rintro ⟨hd, hx⟩
      exact ⟨⟨hd, .inl hx⟩, fun ⟨_, hS⟩ => hx.1 hS⟩
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 ((C.isOpen_pieceSet_compl hp v v₀).preimage
    (continuous_subtype_val.comp χ'.chart.continuous))
  have hopen : A \ ⋃₀ 𝓛 = (univ ×ˢ χ'.levels) ∩ O := by
    rw [hoff]
    ext x
    exact ⟨fun ⟨hd, hx⟩ => ⟨hd, (Set.ext_iff.1 hOeq ⟨x, hd⟩).2 hx⟩,
      fun ⟨hd, hx⟩ => ⟨hd, (Set.ext_iff.1 hOeq ⟨x, hd⟩).1 hx⟩⟩
  -- both sides of a line
  have hbeside : ∀ (e : Piece (p v) C.surface) (x : ℝ × ℝ), x ∈ χ'.pull (hp.pieceSet v e) →
      ∀ a, C.minus e = a ∨ C.plus e = a → x ∈ closure (χ'.pull (hp.pieceSet v a)) := by
    rintro e x ⟨hd, hxe⟩ a ha
    refine h.mem_closure_pull_side hp v χ' (x := ⟨x, hd⟩) ?_ hxe ha
    by_contra hint
    exact hmiss e _ ⟨(χ'.chart _).2, hxe⟩ ((χ'.mem_side ⟨x, hd⟩).2 ⟨subset_closure hd.2, hint⟩)
  have hne : (A \ ⋃₀ 𝓛).Nonempty := by
    obtain ⟨x, hx⟩ := χ'.exists_eq hwQ
    have hxA : x.1 ∈ A := ⟨x.2, show (χ'.chart x : W) ∈ _ from hx.symm ▸ hclR ▸ hcl⟩
    by_cases hS : p w ∈ C.surface
    · have hxe : x.1 ∈ χ'.pull (hp.pieceSet v (hp.pieceAt v C.surface w hS)) :=
        ⟨x.2, show (χ'.chart x : W) ∈ _ from hx.symm ▸ ⟨hS, rfl⟩⟩
      obtain ⟨y, -, hy⟩ := mem_closure_iff.1 (hbeside _ _ hxe v₀
        (C.eq_end_of_mem_region hp v ⟨hS, rfl⟩ (hclR ▸ hcl))) univ isOpen_univ trivial
      exact ⟨y, hoff.ge hy⟩
    · refine ⟨x.1, hxA, fun hU => ?_⟩
      obtain ⟨_, hS'⟩ := hunion.le hU
      exact hS (hx ▸ hS')
  have hside : ∀ L ∈ 𝓛, L ⊆ A →
      A \ L ⊆ aboveLine χ'.levels L ∨ A \ L ⊆ belowLine χ'.levels L := by
    rintro _ ⟨⟨x, hx⟩, e, rfl⟩ hLA
    set L := χ'.pull (hp.pieceSet v e)
    obtain ⟨θ, τ, hθ, hr, hper, hτ, hint, hsimp⟩ := hline' e (hQne ⟨x, hx⟩)
    have hcov : ∀ y ∈ χ'.domain, y ∉ L →
        y ∈ aboveLine χ'.levels L ∨ y ∈ belowLine χ'.levels L := fun y hy hyL => by
      have h1 := mem_aboveLine_or_mem_belowLine hθ hper hτ hIo hint
        (hr ▸ χ'.isClosed_pull (C.isClosed_pieceSet hp v e)) hsimp hy.2 (hr ▸ hyL)
      rwa [hr] at h1
    obtain ⟨_, hxe⟩ := hx
    have hend : C.minus e = v₀ ∨ C.plus e = v₀ := by
      obtain ⟨_, hxA⟩ := hLA ⟨_, hxe⟩
      exact C.eq_end_of_mem_region hp v hxe hxA
    obtain ⟨b, hb, hbv⟩ : ∃ b, (C.minus e = b ∨ C.plus e = b) ∧
        ∀ {U : Set W}, IsPreconnected U → Disjoint U (hp.pieceSet v e) →
          (U ∩ C.region hp v b).Nonempty → Disjoint U (C.region hp v v₀) := by
      rcases hend with he | he
      · exact ⟨_, .inr rfl, fun hU hd hne => he ▸ ((C.disjoint_region_of_disjoint_pieceSet hp v hloc
          hU hd).resolve_right fun h' => hne.ne_empty h'.inter_eq)⟩
      · exact ⟨_, .inl rfl, fun hU hd hne => he ▸ ((C.disjoint_region_of_disjoint_pieceSet hp v hloc
          hU hd).resolve_left fun h' => hne.ne_empty h'.inter_eq)⟩
    obtain ⟨y, -, hd, hyb⟩ := mem_closure_iff.1 (hbeside e x ⟨_, hxe⟩ b hb) univ isOpen_univ trivial
    have hyL : y ∉ L := fun ⟨_, hye⟩ => hyb.1 hye.1
    have hkill : ∀ S : Set (ℝ × ℝ), S ⊆ χ'.domain \ L → IsPreconnected S → y ∈ S →
        Disjoint S A := fun S hSD hS hyS => by
      have h1 := hbv (χ'.isPreconnected_push hS fun z hz => (hSD hz).1)
        (χ'.disjoint_push (disjoint_left.2 fun z hz => (hSD hz).2))
        ⟨_, χ'.mem_push hyS hd, .inl hyb⟩
      exact disjoint_left.2 fun z hz hzA => disjoint_left.1 h1 (χ'.mem_push hz hzA.1) hzA.2
    rcases hcov y hd hyL with hy | hy
    · refine .inr fun z hz => (hcov z (χ'.pull_subset _ hz.1) hz.2).resolve_left fun hz' => ?_
      exact disjoint_left.1 (hkill _ aboveLine_subset (isPreconnected_aboveLine hIo) hy) hz' hz.1
    · refine .inl fun z hz => (hcov z (χ'.pull_subset _ hz.1) hz.2).resolve_right fun hz' => ?_
      exact disjoint_left.1 (hkill _ belowLine_subset (isPreconnected_belowLine hIo) hy) hz' hz.1
  -- what keeps the component moves the lines
  have hmove : ∀ L ∈ 𝓛, ∀ c, (fun x => x + χ'.shift c) '' L ∈ 𝓛 := by
    rintro _ ⟨hLne, e, rfl⟩ c
    obtain ⟨z, -, hze⟩ := hQne hLne
    refine ⟨hLne.image _, hp.pieceAt v C.surface (c.1 • z)
      (show p (c.1 • z) ∈ C.surface from (c.1.2 z).symm ▸ hze.1), ?_⟩
    rw [χ'.image_add_shift, ← hze.2, ← C.connectedComponentIn_preimage_surface hp v hze.1,
      deckTransformations.smul_connectedComponentIn (A := C.surface) c.1 hze.1,
      C.connectedComponentIn_preimage_surface hp v]
  have hAc : IsClosed A := χ'.isClosed_pull (C.isClosed_region hp v v₀)
  have hends : χ'.levels = univ → 𝓛.Nonempty → ∀ N : ℝ,
      (∃ L ∈ 𝓛, ∀ z ∈ L, N < z.2) ∧ ∃ L ∈ 𝓛, ∀ z ∈ L, z.2 < N := by
    rintro hI ⟨L, hL⟩ N
    obtain ⟨lo, hi, -, -, -, hlev⟩ := (hline L hL).exists_bounds
    obtain ⟨c, hc⟩ := χ'.exists_moved hI (LinearMap.snd ℝ ℝ ℝ) fun e => by
      simpa using LinearMap.congr_fun e ((0 : ℝ), (1 : ℝ))
    obtain ⟨⟨n₁, hn₁⟩, n₂, hn₂⟩ := exists_int_mul_lt_and_lt (show (χ'.shift c).2 ≠ 0 from hc)
      (|N| + |lo| + |hi| + 1)
    refine ⟨⟨_, hmove L hL (c ^ n₂), ?_⟩, _, hmove L hL (c ^ n₁), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [Prod.snd_add, χ'.shift_zpow, Prod.smul_snd, zsmul_eq_mul]
      linarith [(hlev z hz).1, neg_abs_le lo, le_abs_self N, abs_nonneg hi]
    · rintro _ ⟨z, hz, rfl⟩
      rw [Prod.snd_add, χ'.shift_zpow, Prod.smul_snd, zsmul_eq_mul]
      linarith [(hlev z hz).2, le_abs_self hi, neg_abs_le N, abs_nonneg lo]
  -- what lies over the sides of the child
  have := h.locallyPathConnected
  have hborders : χ'.pull (p ⁻¹' (D ∪
      {x ∈ C.surface ∩ K | Disjoint (connectedComponentIn (C.surface ∩ K) x) D})) =
      ⋃₀ stripBorders χ'.levels 𝓛 := by
    refine Subset.antisymm ?_ (sUnion_subset ?_)
    · rintro x ⟨hd, hx | ⟨⟨hxS, -⟩, -⟩⟩
      · exact ⟨_, .inr ⟨x.2, (χ'.mem_side ⟨x, hd⟩).1 hx, rfl⟩, trivial, rfl⟩
      · obtain ⟨L, hL, hxL⟩ := hunion.ge ⟨hd, hxS⟩
        exact ⟨L, .inl hL, hxL⟩
    · rintro _ (⟨-, e, rfl⟩ | ⟨t, ht, rfl⟩)
      · rintro x ⟨hd, hxe⟩
        have hxQ := (χ'.chart ⟨x, hd⟩).2
        have hxK : p (χ'.chart ⟨x, hd⟩ : W) ∈ K := connectedComponentIn_subset (p ⁻¹' K) w hxQ
        refine ⟨hd, .inr ⟨⟨hxe.1, hxK⟩, disjoint_left.2 fun z hz hzD => ?_⟩⟩
        rw [← hp.isCoveringMap.image_connectedComponentIn_preimage
          (show p (χ'.chart ⟨x, hd⟩ : W) ∈ C.surface ∩ K from ⟨hxe.1, hxK⟩),
          ← TwoSidedCut.inter_pieceSet_eq hp v h.once hxQ hxe] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        exact hmiss e z' hz' hzD
      · rintro x ⟨-, hx⟩
        have hxd : x ∈ (univ : Set ℝ) ×ˢ χ'.levels :=
          ⟨trivial, χ'.isClosed_levels.frontier_subset ((show x.2 = t from hx).symm ▸ ht)⟩
        exact ⟨hxd, .inl ((χ'.mem_side ⟨x, hxd⟩).2 ((show x.2 = t from hx).symm ▸ ht))⟩
  have hs : s = χ'.push (A ∩ ⋃₀ stripBorders χ'.levels 𝓛) := by
    rw [← hborders, hA, ← χ'.pull_inter, χ'.push_pull, ← hclR, ← inter_assoc]
  rcases eq_strip_or_two_borders χ'.levels_cases hAc (χ'.pull_subset _) hline hdisj hin hO hopen
    hne hside hends with ⟨hAall, hAd⟩ | ⟨B, hB, B', hB', hBB, hsum⟩
  · refine .inl ⟨?_, fun y hy => ?_⟩
    · rw [hs, hAd.inter_eq, χ'.push_eq_image, preimage_empty, image_empty]
    · obtain ⟨x, rfl⟩ := χ'.exists_eq hy
      obtain ⟨_, hx⟩ := hAall.ge x.2
      rw [hclR]
      exact hx
  -- the borders
  have hclosed : ∀ B ∈ stripBorders χ'.levels 𝓛, IsClosed B := by
    rintro _ (hL | ⟨t, -, rfl⟩)
    exacts [(hline _ hL).isClosed, isClosed_univ.prod isClosed_singleton]
  have hconn : ∀ B ∈ stripBorders χ'.levels 𝓛, IsPreconnected B ∧ B.Nonempty := by
    rintro _ (hL | ⟨t, -, rfl⟩)
    exacts [⟨(hline _ hL).isPreconnected, (hline _ hL).nonempty⟩,
      ⟨isPreconnected_univ.prod isPreconnected_singleton, univ_nonempty.prod (singleton_nonempty t)⟩]
  have hdom : ∀ B ∈ stripBorders χ'.levels 𝓛, B ⊆ χ'.domain := by
    rintro _ (hL | ⟨t, ht, rfl⟩)
    exacts [(hline _ hL).subset hIo, prod_mono subset_rfl
      (singleton_subset_iff.2 (χ'.isClosed_levels.frontier_subset ht))]
  have hlineEdge : ∀ L ∈ 𝓛, ∀ t ∈ frontier χ'.levels, Disjoint L (univ ×ˢ {t}) := fun L hL t ht => by
    obtain ⟨lo, hi, hlo, hhi, -, hlev⟩ := (hline L hL).exists_bounds
    refine disjoint_left.2 fun z hz ⟨_, hzt⟩ => ht.2 ?_
    rw [← show z.2 = t from hzt]
    exact hIo.interior.out hlo hhi (hlev z hz)
  have hsep : Disjoint B B' := by
    rcases hB with hB | ⟨t, ht, rfl⟩ <;> rcases hB' with hB' | ⟨t', ht', rfl⟩
    · exact hdisj hB hB' hBB
    · exact hlineEdge B hB t' ht'
    · exact (hlineEdge B' hB' t ht).symm
    · exact disjoint_left.2 fun z hz hz' => hBB (by
        rw [show t = t' from (show z.2 = t from hz.2).symm.trans hz'.2])
  have hA' : ∀ c : MulAction.stabilizer (deckTransformations p) Q,
      c.1 ∈ MulAction.stabilizer (deckTransformations p) R → ∀ x ∈ A, ∀ n : ℤ,
        x + n • χ'.shift c ∈ A := fun c hc x hx n =>
    add_zsmul_mem_pull_region hp v χ' (hkeep _ hc) hx n
  have hflat : ∀ c : MulAction.stabilizer (deckTransformations p) Q,
      c.1 ∈ MulAction.stabilizer (deckTransformations p) R → (χ'.shift c).2 = 0 := by
    intro c hc
    by_cases hI : χ'.levels = univ
    swap
    · exact χ'.shift_snd hI c
    by_contra hc2
    have hB𝓛 : B ∈ 𝓛 := by
      rcases hB with hB | ⟨t, ht, -⟩
      · exact hB
      · rw [hI, frontier_univ] at ht
        exact ht.elim
    have hBA : B ⊆ A := fun z hz => (hsum.ge (.inl hz)).1
    obtain ⟨l, hl⟩ := (hline B hB𝓛).nonempty
    obtain ⟨lo, hi, -, -, -, hlev⟩ := (hline B hB𝓛).exists_bounds
    obtain ⟨⟨n₁, hn₁⟩, n₂, hn₂⟩ := exists_int_mul_lt_and_lt hc2 (|l.2| + |lo| + |hi| + 1)
    refine (hline B hB𝓛).not_high_and_low (χ'.pull_subset _) (hside B hB𝓛 hBA)
      (hA' c hc l (hBA hl) n₁) (hA' c hc l (hBA hl) n₂) hlev ?_ ?_
    · rw [Prod.snd_add, Prod.smul_snd, zsmul_eq_mul]
      linarith [neg_abs_le lo, le_abs_self l.2, abs_nonneg hi]
    · rw [Prod.snd_add, Prod.smul_snd, zsmul_eq_mul]
      linarith [le_abs_self hi, neg_abs_le l.2, abs_nonneg lo]
  have hfix : ∀ c : MulAction.stabilizer (deckTransformations p) Q,
      c.1 ∈ MulAction.stabilizer (deckTransformations p) R → ∀ B ∈ stripBorders χ'.levels 𝓛,
        B ⊆ A → c.1 • χ'.push B = χ'.push B := by
    intro c hc B hB hBA
    have hsh : χ'.shift c = ((χ'.shift c).1, 0) := Prod.ext rfl (hflat c hc)
    rw [χ'.smul_push (hdom B hB)]
    congr 1
    rcases hB with hB | ⟨t, -, rfl⟩
    · rw [hsh]
      refine translate_line_eq hIo hline hdisj hside ?_ (fun L hL => hsh ▸ hmove L hL c) hB hBA
      rw [← hsh]
      refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_
      · simpa using hA' c hc x hx 1
      · exact ⟨x + (-1 : ℤ) • χ'.shift c, hA' c hc x hx _, by simp⟩
    · rw [hsh]
      refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨trivial, by simpa using hx.2⟩)
        fun x hx => ⟨(x.1 - (χ'.shift c).1, x.2), ⟨trivial, hx.2⟩, by simp⟩
  have hBA : B ⊆ A := fun z hz => (hsum.ge (.inl hz)).1
  have hB'A : B' ⊆ A := fun z hz => (hsum.ge (.inr hz)).1
  have hs2 : s = χ'.push B ∪ χ'.push B' := by rw [hs, hsum, χ'.push_union]
  obtain ⟨b₁, hb₁⟩ := (hconn B hB).2
  obtain ⟨b₂, hb₂⟩ := (hconn B' hB').2
  set a := (χ'.chart ⟨b₁, hdom B hB hb₁⟩ : W)
  set b := (χ'.chart ⟨b₂, hdom B' hB' hb₂⟩ : W)
  have haP : a ∈ χ'.push B := χ'.mem_push hb₁ _
  have hbP : b ∈ χ'.push B' := χ'.mem_push hb₂ _
  have hd' := χ'.disjoint_push_push hsep
  have hcB : IsClosed (χ'.push B) := χ'.isClosed_push hQc (hclosed B hB)
  have hcB' : IsClosed (χ'.push B') := χ'.isClosed_push hQc (hclosed B' hB')
  have hca : connectedComponentIn s a = χ'.push B := by
    rw [hs2, connectedComponentIn_union_of_disjoint hcB hcB' hd' haP]
    exact Subset.antisymm (connectedComponentIn_subset _ _) ((χ'.isPreconnected_push (hconn B hB).1
      (hdom B hB)).subset_connectedComponentIn haP subset_rfl)
  have hcb : connectedComponentIn s b = χ'.push B' := by
    rw [hs2, union_comm, connectedComponentIn_union_of_disjoint hcB' hcB hd'.symm hbP]
    exact Subset.antisymm (connectedComponentIn_subset _ _) ((χ'.isPreconnected_push (hconn B' hB').1
      (hdom B' hB')).subset_connectedComponentIn hbP subset_rfl)
  refine .inr ⟨a, hs2 ▸ .inl haP, b, hs2 ▸ .inr hbP, ?_, hca.symm ▸ hcb.symm ▸ hs2, ?_, ?_⟩
  · rw [hca, hcb]
    exact fun e => disjoint_left.1 hd' haP (e ▸ haP)
  · intro c hc
    rw [Subgroup.mem_inf] at hc ⊢
    rw [hca, hcb, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    exact ⟨hfix ⟨c, hc.2⟩ hc.1 B hB hBA, hfix ⟨c, hc.2⟩ hc.1 B' hB' hB'A⟩
  · set H := MulAction.stabilizer (deckTransformations p) R ⊓
      MulAction.stabilizer (deckTransformations p) Q
    have : IsCyclic ↥(H.subgroupOf (MulAction.stabilizer (deckTransformations p) Q)) :=
      χ'.isCyclic_kept (LinearMap.snd ℝ ℝ ℝ) (fun e => by
        simpa using LinearMap.congr_fun e ((0 : ℝ), (1 : ℝ))) _ fun c hc =>
          hflat c (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 hc)).1
    exact (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ≤ _)).isCyclic.1 this

end MeetsCusp

end Manifold3.Pattern

end
