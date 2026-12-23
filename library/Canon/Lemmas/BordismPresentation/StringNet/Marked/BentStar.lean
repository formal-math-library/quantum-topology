import Canon.Lemmas.BordismPresentation.StringNet.Marked.BoxLegs

/-!
# The crossing of a strand pulled across a marked point

In the bent coordinates of a disc round a marked point a strand that passes above it is level, and
its crossing with the edge from the marked point is a vertex with straight legs.

## Main result

* `BordismPresentation.StringNets.hasValue_bentStar`: the half-braiding is the value there.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {g : ℂ → S}

/-- **The crossing above a marked point** is a vertex with straight legs in bent coordinates. -/
theorem hasValue_bentStar {G : GraphData C S} (hd : IsEmbeddedDisc σ univ g)
    {w : Fin G.numVertices}
    (hs : G.IsStar g (unitSquare \ {⟨1 / 2, 1 / 2⟩}) w ⟨1 / 2, 3 / 4⟩
      [⟨1 / 2, 1 / 2⟩, ⟨1, 1 / 4⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 4⟩]) {y a : C × Bool}
    (he : G.ends w = [y, a, opposite y, opposite a]) :
    HasValue G (bentDisc g) (Icc 0 1 ×ℂ Icc (5 / 8) (7 / 8))
      [⟨⟨1 / 2, 5 / 8⟩, y⟩, ⟨⟨1, 3 / 4⟩, a⟩, ⟨⟨1 / 2, 7 / 8⟩, opposite y⟩,
        ⟨⟨0, 3 / 4⟩, opposite a⟩] (G.vertexColour w ≫ castLine he) := by
  obtain ⟨-, -, hl, hv, hlegs, huniq, hedge⟩ := hs
  have hsub : bentDisc g '' (Icc 0 1 ×ℂ Icc (5 / 8) (7 / 8)) ⊆
      g '' (unitSquare \ {⟨1 / 2, 1 / 2⟩}) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, ⟨bend_mem_unitSquare le_rfl le_rfl (by norm_num) (by norm_num) hz, fun h => ?_⟩,
      rfl⟩
    have h1 : z.re = 1 / 2 := congrArg Complex.re h
    have h2 : z.im - |z.re - 1 / 2| = 1 / 2 := congrArg Complex.im h
    have h3 : 5 / 8 ≤ z.im := hz.2.1
    rw [h1, sub_self, abs_zero] at h2
    linarith
  have hcomb : ∀ (t : ℝ) (p q p' q' : ℝ), ((1 - t : ℝ) : ℂ) * ⟨p, q⟩ + (t : ℂ) * ⟨p', q'⟩ =
      ⟨(1 - t) * p + t * p', (1 - t) * q + t * q'⟩ := fun t p q p' q' => by
    apply Complex.ext <;> simp
  refine HasValue.vertex (L := [⟨⟨1 / 2, 5 / 8⟩, y⟩, ⟨⟨1, 3 / 4⟩, a⟩, ⟨⟨1 / 2, 7 / 8⟩, opposite y⟩,
    ⟨⟨0, 3 / 4⟩, opposite a⟩]) w ⟨1 / 2, 3 / 4⟩ he ⟨?_, ?_, hl, ?_, fun i b z hb hz => ?_,
    fun w' hw' => huniq w' (hsub hw'), fun e t ht het => ?_⟩
  · rw [interior_box]
    constructor <;> constructor <;> norm_num
  · simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      imp_true_iff, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact mem_frontier_box (by norm_num) (by norm_num) (by norm_num)
  · simp [hv, bentDisc]
  · have key : ∀ {x z' : ℂ} {l : ℝ}, 0 < l → l ≤ 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, bentDisc g (((1 - t : ℝ) : ℂ) * ⟨1 / 2, 3 / 4⟩ + (t : ℂ) * z') =
          g (((1 - t * l : ℝ) : ℂ) * ⟨1 / 2, 3 / 4⟩ + ((t * l : ℝ) : ℂ) * x)) →
        (∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
          MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            G.germ b (ψ t) = g (((1 - t : ℝ) : ℂ) * ⟨1 / 2, 3 / 4⟩ + (t : ℂ) * x)) →
        ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
          MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            G.germ b (ψ t) = bentDisc g (((1 - t : ℝ) : ℂ) * ⟨1 / 2, 3 / 4⟩ + (t : ℂ) * z') := by
      rintro x z' l hl hl1 hx ⟨ψ, h0, hm, hc, hI, hψ⟩
      have hmaps : MapsTo (fun t => t * l) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht =>
        ⟨mul_nonneg ht.1 hl.le, mul_le_one₀ ht.2 hl.le hl1⟩
      exact ⟨fun t => ψ (t * l), by simpa using h0, fun t ht t' ht' htt =>
        hm (hmaps ht) (hmaps ht') (mul_lt_mul_of_pos_right htt hl), hc.comp (by fun_prop) hmaps,
        hI.comp hmaps, fun t ht => (hψ _ (hmaps ht)).trans (hx t ht).symm⟩
    rcases i with _ | _ | _ | _ | i <;>
      simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hz
    · subst hz
      refine key (l := 1 / 2) (by norm_num) (by norm_num) (fun t ht => ?_) (hlegs 0 b _ hb rfl)
      rw [hcomb, hcomb, bentDisc]
      simp only
      rw [show (1 - t) * (1 / 2) + t * (1 / 2) - 1 / 2 = 0 by ring, abs_zero]
      ring_nf
    · subst hz
      refine key (l := 1) (by norm_num) le_rfl (fun t ht => ?_) (hlegs 1 b _ hb rfl)
      rw [hcomb, hcomb, bentDisc]
      simp only
      rw [abs_of_nonneg (by linarith [ht.1])]
      ring_nf
    · subst hz
      refine key (l := 1 / 2) (by norm_num) (by norm_num) (fun t ht => ?_) (hlegs 2 b _ hb rfl)
      rw [hcomb, hcomb, bentDisc]
      simp only
      rw [show (1 - t) * (1 / 2) + t * (1 / 2) - 1 / 2 = 0 by ring, abs_zero]
      ring_nf
    · subst hz
      refine key (l := 1) (by norm_num) le_rfl (fun t ht => ?_) (hlegs 3 b _ hb rfl)
      rw [hcomb, hcomb, bentDisc]
      simp only
      rw [abs_of_nonpos (by linarith [ht.1])]
      ring_nf
    · simp at hz
  · obtain ⟨x, hx, hxe⟩ := het
    obtain ⟨z, hz, w', hw', hwe⟩ := hedge e t ht (hsub ⟨x, hx, hxe⟩)
    have hzq : z ∈ unitSquare := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
    have hxw := hd.injOn (bend_mem_unitSquare le_rfl le_rfl (by norm_num) (by norm_num) hx)
      (isPiece_unitSquare.convex.segment_subset (by constructor <;> norm_num) hzq hw')
      (hxe.trans hwe.symm)
    obtain ⟨l, hl, rfl⟩ := mem_segment_iff_exists.1 hw'
    have h1 := congrArg Complex.re hxw
    have h2 := congrArg Complex.im hxw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    have hx1 : 5 / 8 ≤ x.im := hx.2.1
    have hx2 : x.im ≤ 7 / 8 := hx.2.2
    have key : ∀ {z' : ℂ} {l' : ℝ}, l' ∈ Icc (0 : ℝ) 1 →
        ((1 - l' : ℝ) : ℂ) * ⟨1 / 2, 3 / 4⟩ + (l' : ℂ) * z' = x →
          G.edge e t ∈ bentDisc g '' segment ℝ ⟨1 / 2, 3 / 4⟩ z' := fun hl' h =>
      ⟨x, mem_segment_iff_exists.2 ⟨_, hl', h⟩, hxe⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> rw [hcomb] at h1 h2 <;> simp only at h1 h2
    · have h3 : x.re = 1 / 2 := by linarith
      rw [h3, sub_self, abs_zero, sub_zero] at h2
      refine .inl (key (l' := 2 * l) ⟨by linarith [hl.1], by linarith⟩ ?_)
      rw [hcomb]
      apply Complex.ext <;> simp only <;> linarith
    · have h3 : |x.re - 1 / 2| = l / 2 := by
        rw [h1, abs_of_nonneg (by linarith [hl.1])]
        ring
      refine .inr (.inl (key hl ?_))
      rw [hcomb]
      apply Complex.ext <;> simp only <;> linarith
    · have h3 : x.re = 1 / 2 := by linarith
      rw [h3, sub_self, abs_zero, sub_zero] at h2
      refine .inr (.inr (.inl (key (l' := 2 * l) ⟨by linarith [hl.1], by linarith⟩ ?_)))
      rw [hcomb]
      apply Complex.ext <;> simp only <;> linarith
    · have h3 : |x.re - 1 / 2| = l / 2 := by
        rw [h1, abs_of_nonpos (by linarith [hl.1])]
        ring
      refine .inr (.inr (.inr (key hl ?_)))
      rw [hcomb]
      apply Complex.ext <;> simp only <;> linarith

end BordismPresentation.StringNets
