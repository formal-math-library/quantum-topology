import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopValue
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand

/-!
# The value of a small clockwise loop

In a disc the square with its corners at the middles of the lines from the centre to the middles
of the sides, drawn as a loop that runs clockwise, has as value the dimension of its colour when
the category is spherical: a straight cut leaves a vertex and a strand, each with its two legs in
the order opposite to that of the counterclockwise loop.

## Main results

* `BordismPresentation.StringNets.glueLines_cup_cup`: two half circles of the other direction.
* `BordismPresentation.StringNets.hasValue_reversedLoop`: the value of the clockwise loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C]

/-- **Two half circles of the other direction glue to the dimension of their colour.** -/
theorem glueLines_cup_cup (hC : IsFusion k C) (X : C)
    (h₁ : revFlip opposite [(X, true)] ++ [(X, true)] = [] ++ [(X, false), (X, true)])
    (h₂ : revFlip opposite [(X, true)] ++ [(X, true)] =
      oppositeLine [(X, false), (X, true)] ++ []) :
    glueLines [] [(X, false), (X, true)] [] (linePairing.cup [(X, true)] ≫ castLine h₁)
        (linePairing.cup [(X, true)] ≫ castLine h₂) =
      PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) := by
  have hun : linePairing.unbend (𝟙 (lineObj [(X, true)])) = linePairing.cup [(X, true)] := by
    rw [LetterPairing.unbend, inWord_id_self]
    exact Category.comp_id _
  have hval : glueLines [] [(X, false), (X, true)] [] (linePairing.cup [(X, true)] ≫ castLine h₁)
      (linePairing.cup [(X, true)] ≫ castLine h₂) =
      linePairing.wordTrace [(X, true)] (𝟙 (lineObj [(X, true)]) ≫ 𝟙 _) := by
    rw [← linePairing.closed_unbend _ _ (revFlip_revFlip_append _ _), hun,
      glueLines_eq _ _ _ _ _ rfl rfl rfl, inWord_whole]
    simp only [castLine, Category.comp_id, castIso_refl, Iso.refl_hom,
      Category.id_comp]
    erw [Category.comp_id]
    rfl
  obtain ⟨c, hc⟩ := hC.unit_end.2 (linePairing.wordTrace [(X, true)] (𝟙 _))
  rw [Algebra.algebraMap_eq_smul_one] at hc
  rw [hval, Category.comp_id, ← endScalar_smul_self k ⟨c, hc⟩, endScalar_wordTrace_singleton]
  exact congrArg (· • 𝟙 (𝟙_ C)) (scalarDim_lineObj_singleton k hC X true)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W : Set S} {g : ℂ → S}

/-- **The value of the small clockwise loop.** -/
theorem hasValue_reversedLoop (hC : IsFusion k C) (hg : IsEmbeddedDisc σ W g) (X : C)
    (G : ColouredGraph C σ U) {γ : ℝ → S}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = g (diamond (rim (1 - t))))
    (hG : G.toGraphData = loopData (ColouredGraph.empty (C := C) σ U).toGraphData γ X) :
    HasValue G.toGraphData g unitSquare [] (PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C)) := by
  rw [hG]
  set L := loopData (ColouredGraph.empty (C := C) σ U).toGraphData γ X with hLdef
  have hrimQ : ∀ t ∈ Icc (0 : ℝ) 1, diamond (rim t) ∈ unitSquare := fun t ht => by
    have hz := RimLoop.rim_mem ht
    rw [diamond_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hin : ∀ x ∈ L.support, ∃ t ∈ Icc (0 : ℝ) 1, x = g (diamond (rim t)) := fun x hx => by
    rw [hLdef, support_loopData] at hx
    rcases hx with hx | ⟨t, ht, rfl⟩
    · simp [GraphData.support, ColouredGraph.empty] at hx
    · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hγ t ht⟩
  set Q₁ : Set ℂ := unitSquare ∩ lowerSide Complex.I (1 / 2)
  set Q₂ : Set ℂ := unitSquare ∩ upperSide Complex.I (1 / 2)
  have hconj : ∀ z : ℂ, (conj Complex.I * z).re = z.im ∧ (conj Complex.I * z).im = -z.re := by
    intro z
    simp
  have hpt : ∀ a b c d t : ℝ, ((1 - t : ℝ) : ℂ) * ⟨a, b⟩ + (t : ℂ) * ⟨c, d⟩ =
      ⟨(1 - t) * a + t * c, (1 - t) * b + t * d⟩ := fun a b c d t => by
    apply Complex.ext <;> simp
  have hi₁ : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) (1 / 2) →
      (⟨x, y⟩ : ℂ) ∈ interior Q₁ := fun hx hy => by
    rw [interior_inter, interior_unitSquare, interior_lowerSide Complex.I_ne_zero]
    exact ⟨⟨hx, hy.1, by linarith [hy.2]⟩, by simpa [(hconj _).1] using hy.2⟩
  have hi₂ : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (1 / 2 : ℝ) 1 →
      (⟨x, y⟩ : ℂ) ∈ interior Q₂ := fun hx hy => by
    rw [interior_inter, interior_unitSquare, interior_upperSide Complex.I_ne_zero]
    exact ⟨⟨hx, by linarith [hy.1], hy.2⟩, by simpa [(hconj _).1] using hy.1⟩
  have hf₁ : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → (⟨x, 1 / 2⟩ : ℂ) ∈ frontier Q₁ := fun hx =>
    mem_frontier_inter_lowerSide Complex.I_ne_zero
      ⟨⟨hx.1.le, hx.2.le⟩, by norm_num, by norm_num⟩ (by simp)
  have hf₂ : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → (⟨x, 1 / 2⟩ : ℂ) ∈ frontier Q₂ := fun hx =>
    mem_frontier_inter_upperSide Complex.I_ne_zero
      ⟨⟨hx.1.le, hx.2.le⟩, by norm_num, by norm_num⟩ (by simp)
  have hvert : L.vertex (Fin.last _) = g ⟨1 / 2, 1 / 4⟩ := by
    simp only [L, Fin.snoc_last, hγ 0 (left_mem_Icc.2 zero_le_one), sub_zero, RimLoop.rim_one,
      diamond_apply]
    norm_num
  have hvmem : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ unitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have honly : ∀ w : Fin L.numVertices, w = Fin.last _ :=
    Fin.lastCases rfl fun w => w.elim0
  have hedge : ∀ t ∈ Icc (0 : ℝ) 1, L.edge (Fin.last _) t = g (diamond (rim (1 - t))) :=
    fun t ht => by simp [L, hγ t ht]
  have hhalf : L.halfEdges (Fin.last _) = [(Fin.last _, true), (Fin.last _, false)] := by simp [L]
  have hcol : L.colour (Fin.last _) = X := by simp [L]
  let v : Fin L.numVertices := Fin.last _
  let L₀ : List (Leg C) := [⟨⟨1 / 4, 1 / 2⟩, (X, true)⟩, ⟨⟨3 / 4, 1 / 2⟩, (X, false)⟩]
  have hends : L.ends v = L₀.map Leg.colour := by simp [v, GraphData.ends, hhalf, hcol, L₀]
  -- the lower half: the vertex with straight legs
  have hstar : L.IsStar g Q₁ v ⟨1 / 2, 1 / 4⟩ (L₀.map Leg.point) := by
    refine ⟨hi₁ (by norm_num) (by norm_num), ?_, by simp [v, hhalf, L₀], hvert,
      fun i a z hi hz => ?_, fun w _ => honly w, fun e t ht hmem => ?_⟩
    · simp only [L₀, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨hf₁ (by norm_num), hf₁ (by norm_num)⟩
    · simp only [v, hhalf] at hi
      simp only [L₀, List.map_cons, List.map_nil] at hz
      match i with
      | 0 =>
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hz
        refine ⟨fun t => t / 4, by simp, fun x _ y _ h => by simp only; linarith, by fun_prop,
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, cond_true, hpt]
        rw [hedge _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        rw [(diamond_rim _).2.2.2 (by linarith [ht.2])]
        exact congrArg g (by apply Complex.ext <;> simp <;> ring)
      | 1 =>
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hz
        refine ⟨fun t => t / 4, by simp, fun x _ y _ h => by simp only; linarith, by fun_prop,
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, cond_false, hpt]
        rw [hedge _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
        rw [(diamond_rim _).1 (by linarith [ht.2])]
        exact congrArg g (by apply Complex.ext <;> simp <;> ring)
      | n + 2 => simp at hi
    · obtain ⟨s, hs, hse⟩ := hin _ (.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
      obtain ⟨z, ⟨hzQ, hzl⟩, hz⟩ := hmem
      obtain rfl := hg.injOn hzQ (hrimQ s hs) (hz.trans hse)
      simp only [mem_ofPred_eq, (hconj _).1] at hzl
      obtain ⟨r1, r2, r3, r4⟩ := diamond_rim s
      rcases le_or_gt s (1 / 4) with h1 | h1
      · refine ⟨⟨3 / 4, 1 / 2⟩, by simp [L₀], _, ?_, hz⟩
        rw [mem_segment_iff_exists]
        exact ⟨4 * s, ⟨by linarith [hs.1], by linarith⟩,
          by rw [r1 h1, hpt]; apply Complex.ext <;> simp <;> ring⟩
      refine ⟨⟨1 / 4, 1 / 2⟩, by simp [L₀], _, ?_, hz⟩
      have h3 : 3 / 4 ≤ s := by
        by_contra h
        rcases le_total s (1 / 2) with h2 | h2
        · rw [r2 h1.le h2] at hzl
          simp only at hzl
          linarith
        · rw [r3 h2 (by linarith)] at hzl
          simp only at hzl
          linarith
      rw [mem_segment_iff_exists]
      exact ⟨4 * (1 - s), ⟨by linarith [hs.2], by linarith⟩,
        by rw [r4 h3, hpt]; apply Complex.ext <;> simp <;> ring⟩
  have hv₀ := HasValue.vertex (Q := Q₁) v _ hends hstar
  rw [show L.vertexColour v ≫ castLine hends = linePairing.cup [(X, false)] by
    rw [← turnOn_eq_cup]
    simp [v, L, castLine]] at hv₀
  have hv₁ := hasValue_cup_swap hv₀
  -- the upper half: a strand with one bend
  have hstr := HasValue.strand (G := L) (h := g) (Q := Q₂) (Fin.last _)
    ⟨1 / 4, 1 / 2⟩ ⟨1 / 2, 3 / 4⟩ ⟨3 / 4, 1 / 2⟩ (fun t => (1 + t) / 4) (fun t => (2 + t) / 4)
    (hi₂ (by norm_num) (by norm_num)) (hf₂ (by norm_num)) (hf₂ (by norm_num)) (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => by
      simp only [hpt]
      rw [hedge _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        hedge _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      rw [(diamond_rim (1 - (1 + t) / 4)).2.2.1
          (by linarith [ht.2]) (by linarith [ht.1]),
        (diamond_rim (1 - (2 + t) / 4)).2.1
          (by linarith [ht.2]) (by linarith [ht.1])]
      constructor <;> exact congrArg g (by apply Complex.ext <;> simp <;> ring))
    (fun x ⟨hx, hxQ⟩ => by
      obtain ⟨s, hs, rfl⟩ := hin x hx
      obtain ⟨z, ⟨hzQ, hzu⟩, hz⟩ := hxQ
      obtain rfl := hg.injOn hzQ (hrimQ s hs) hz
      simp only [mem_ofPred_eq, (hconj _).1] at hzu
      obtain ⟨r1, r2, r3, r4⟩ := diamond_rim s
      refine mem_image_of_mem g ?_
      have h1 : 1 / 4 ≤ s := by
        by_contra h
        rw [r1 (le_of_not_ge h)] at hzu
        simp only at hzu
        linarith
      have h3 : s ≤ 3 / 4 := by
        by_contra h
        rw [r4 (le_of_not_ge h)] at hzu
        simp only at hzu
        linarith
      rcases le_total s (1 / 2) with h2 | h2
      · right
        rw [mem_segment_iff_exists]
        exact ⟨2 - 4 * s, ⟨by linarith, by linarith⟩,
          by rw [r2 h1 h2, hpt]; apply Complex.ext <;> simp <;> ring⟩
      · left
        rw [mem_segment_iff_exists]
        exact ⟨3 - 4 * s, ⟨by linarith, by linarith⟩,
          by rw [r3 h2 h3, hpt]; apply Complex.ext <;> simp <;> ring⟩)
    (disjoint_left.2 fun x ⟨w, hw⟩ ⟨z, ⟨hzQ, hzu⟩, hz⟩ => by
      obtain rfl := honly w
      obtain rfl := hg.injOn hzQ hvmem (hz.trans (hw.symm.trans hvert))
      simp only [mem_ofPred_eq, (hconj _).1] at hzu
      norm_num at hzu)
  rw [hcol, turnOn_eq_cup] at hstr
  have hv₂ := hasValue_cup_swap hstr
  have hv := HasValue.cut (G := L) (h := g) (Q := unitSquare) Complex.I (1 / 2)
    (U := []) (X := [⟨⟨3 / 4, 1 / 2⟩, (X, false)⟩, ⟨⟨1 / 4, 1 / 2⟩, (X, true)⟩]) (W := [])
    rfl (by simp [opposite]) Complex.I_ne_zero
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [interior_unitSquare]
      rcases hx with rfl | rfl <;>
        exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by simp⟩)
    (by simp) (by simp; norm_num)
    ⟨squareCentre, squareCentre_mem_interior, ⟨0, 1 / 2⟩,
      ⟨subset_closure ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, fun h => by
        rw [interior_unitSquare] at h
        exact lt_irrefl _ h.1.1⟩,
      ⟨1, 1 / 2⟩,
      ⟨subset_closure ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩, fun h => by
        rw [interior_unitSquare] at h
        exact lt_irrefl _ h.1.2⟩,
      by simp, by simp, by simp, List.pairwise_singleton _ _⟩ hv₁ hv₂
  refine Eq.subst (motive := fun c => HasValue L g unitSquare [] c) ?_ hv
  have e := glueLines_cup_cup (k := k) hC X (by simp [revFlip, opposite])
    (by simp [oppositeLine, revFlip, opposite])
  simp only [castLine, eqToHom_refl, Category.comp_id] at e ⊢
  exact e

end BordismPresentation.StringNets
