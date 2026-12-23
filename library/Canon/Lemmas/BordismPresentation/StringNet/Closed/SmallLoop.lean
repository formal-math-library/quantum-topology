import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopGraph
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Resolution
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight
import Canon.Lemmas.TensorCat.EndScalar
import Mathlib.RingTheory.Complex

/-!
# The value of a small loop

In a disc that misses a graph the square with its corners at the middles of the lines to the
middles of the sides, drawn as a loop, has as value the dimension of its colour: a straight cut
through two opposite corners leaves a vertex with straight legs and a strand with one bend.

## Main results

* `BordismPresentation.StringNets.glueLines_turnOn_turnOn`: two half circles.
* `BordismPresentation.StringNets.hasValue_loop`: the loop and its value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w s v u

section Algebra

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C]

/-- **Two half circles glue to the dimension of their colour.** -/
theorem glueLines_turnOn_turnOn (hC : IsFusion k C) (X : C)
    (h₁ : [(X, true), opposite (X, true)] = [] ++ [(X, true), (X, false)])
    (h₂ : [(X, true), opposite (X, true)] = oppositeLine [(X, true), (X, false)] ++ []) :
    glueLines [] [(X, true), (X, false)] [] (turnOn (X, true) ≫ castLine h₁)
        (turnOn (X, true) ≫ castLine h₂) =
      PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) := by
  have hcup : linePairing.cup [(X, false)] = turnOn (X, true) := by
    rw [cup_singleton, ← turnOn_opposite (X, false) rfl]
    exact Category.comp_id _
  have hun : linePairing.unbend (𝟙 (lineObj [(X, false)])) = turnOn (X, true) := by
    rw [LetterPairing.unbend, inWord_id_self, hcup]
    exact Category.comp_id _
  have hval : glueLines [] [(X, true), (X, false)] [] (turnOn (X, true) ≫ castLine h₁)
      (turnOn (X, true) ≫ castLine h₂) =
      linePairing.wordTrace [(X, false)] (𝟙 (lineObj [(X, false)]) ≫ 𝟙 _) := by
    rw [← linePairing.closed_unbend _ _ (revFlip_revFlip_append _ _), hun,
      glueLines_eq _ _ _ _ _ rfl rfl rfl, inWord_whole]
    simp only [castLine, eqToHom_refl, Category.comp_id, castIso_refl, Iso.refl_hom,
      Category.id_comp]
    erw [Category.comp_id]
    rfl
  obtain ⟨a, ha⟩ := hC.unit_end.2 (linePairing.wordTrace [(X, false)] (𝟙 _))
  rw [Algebra.algebraMap_eq_smul_one] at ha
  rw [hval, Category.comp_id,
    ← endScalar_smul_self k ⟨a, ha⟩, endScalar_wordTrace_singleton]
  exact congrArg (· • 𝟙 (𝟙_ C)) (scalarDim_lineObj_singleton k hC X false)

end Algebra

/-- The affine map of the square onto the square with corners at the middles of the lines from
the centre to the middles of the sides, the first corner below. -/
noncomputable def diamond : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (⟨1 / 4, 1 / 4⟩ : ℂ)).toAffineMap +
    AffineMap.const ℝ ℂ ⟨1 / 2, 1 / 4⟩

theorem diamond_apply (z : ℂ) :
    diamond z = ⟨1 / 2 + (z.re - z.im) / 4, 1 / 4 + (z.re + z.im) / 4⟩ := by
  apply Complex.ext <;> simp [diamond] <;> ring

theorem det_diamond_pos : 0 < LinearMap.det diamond.linear := by
  have : diamond.linear = Algebra.lmul ℝ ℂ ⟨1 / 4, 1 / 4⟩ := by
    ext
    simp [diamond]
  rw [this, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  norm_num [Complex.normSq]

theorem mapsTo_diamond : MapsTo diamond unitSquare unitSquare := fun z hz => by
  rw [diamond_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]

theorem diamond_squareCentre : diamond squareCentre = squareCentre := by
  rw [diamond_apply]
  apply Complex.ext <;> simp; norm_num

/-- The sides of the small square, below and above the line through two of its corners. -/
theorem diamond_rim (t : ℝ) :
    (t ≤ 1 / 4 → diamond (rim t) = ⟨1 / 2 + t, 1 / 4 + t⟩) ∧
    (1 / 4 ≤ t → t ≤ 1 / 2 → diamond (rim t) = ⟨1 - t, 1 / 4 + t⟩) ∧
    (1 / 2 ≤ t → t ≤ 3 / 4 → diamond (rim t) = ⟨1 - t, 5 / 4 - t⟩) ∧
    (3 / 4 ≤ t → diamond (rim t) = ⟨t - 1 / 2, 5 / 4 - t⟩) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩ <;>
  · rw [diamond_apply]
    simp only [rim]
    split_ifs <;> apply Complex.ext <;> simp <;> linarith

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **The loop in a disc and its value**: in a disc off the graph the loop is in general position
to the two halves, with value the dimension. -/
theorem hasValue_loop (hC : IsFusion k C) {U : Set S} {g : ℂ → S} (hg : IsEmbeddedDisc σ univ g)
    (X : C) {G L : ColouredGraph C σ U} (hdis : Disjoint G.support (g '' unitSquare))
    (hL : L.toGraphData = loopData G.toGraphData ((g ∘ diamond) ∘ rim) X) :
    G.AgreeOutside L.toGraphData (g '' unitSquare) ∧
      (∃ v, L.vertex v ∈ g '' unitSquare) ∧
      HasValue L.toGraphData g unitSquare [] (PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C)) ∧
      IsTransverse L.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
      IsTransverse L.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
      g ⟨0, 1 / 2⟩ ∉ L.support ∧ g ⟨1, 1 / 2⟩ ∉ L.support := by
  have hA := mapsTo_diamond
  have hsub : (g ∘ diamond) '' unitSquare ⊆ g '' unitSquare := by
    rw [image_comp]
    exact image_mono hA.image_subset
  -- the points of the graph with the loop in the disc
  have hin : ∀ x ∈ L.support, x ∈ g '' unitSquare →
      ∃ t ∈ Icc (0 : ℝ) 1, x = g (diamond (rim t)) := fun x hx hxQ => by
    have hx : x ∈ (loopData G.toGraphData ((g ∘ diamond) ∘ rim) X).support := hL ▸ hx
    rw [support_loopData] at hx
    rcases hx with hx | ⟨t, ht, rfl⟩
    exacts [absurd hxQ (disjoint_left.1 hdis hx), ⟨t, ht, rfl⟩]
  obtain ⟨D, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  let L : ColouredGraph C σ U := ⟨_, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  have hagree : G.AgreeOutside L.toGraphData (g '' unitSquare) :=
    agreeOutside_loopData _ _ X fun t ht => hsub (mem_image_of_mem _ (RimLoop.rim_mem ht))
  have hrimQ : ∀ t ∈ Icc (0 : ℝ) 1, diamond (rim t) ∈ unitSquare :=
    fun t ht => hA (RimLoop.rim_mem ht)
  -- the two halves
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
    simp only [L, Fin.snoc_last, Function.comp_apply, RimLoop.rim_zero, diamond_apply]
    norm_num
  have hvmem : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ unitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have honly : ∀ w : Fin L.numVertices, L.vertex w ∈ g '' unitSquare → w = Fin.last _ := by
    refine Fin.lastCases (fun _ => rfl) fun w hw => ?_
    exact absurd (by simpa [L] using hw) (disjoint_left.1 hdis (.inl (mem_range_self w)))
  have hedge : ∀ t, L.edge (Fin.last _) t = g (diamond (rim t)) := fun t => by simp [L]
  have hhalf : L.halfEdges (Fin.last _) = [(Fin.last _, true), (Fin.last _, false)] := by simp [L]
  have hcol : L.colour (Fin.last _) = X := by simp [L]
  let v : Fin L.numVertices := Fin.last _
  let L₁ : List (Leg C) := [⟨⟨3 / 4, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 4, 1 / 2⟩, (X, false)⟩]
  have hends : L.ends v = L₁.map Leg.colour := by simp [v, GraphData.ends, hhalf, hcol, L₁]
  -- the lower half: the vertex with straight legs
  have hstar : L.IsStar g Q₁ v ⟨1 / 2, 1 / 4⟩ (L₁.map Leg.point) := by
    refine ⟨hi₁ (by norm_num) (by norm_num), ?_, by simp [v, hhalf, L₁], hvert,
      fun i a z hi hz => ?_, fun w hw => honly w (image_mono inter_subset_left hw),
      fun e t ht hmem => ?_⟩
    · simp only [L₁, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨hf₁ (by norm_num), hf₁ (by norm_num)⟩
    · simp only [v, hhalf] at hi
      simp only [L₁, List.map_cons, List.map_nil] at hz
      match i with
      | 0 =>
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hz
        refine ⟨fun t => t / 4, by simp, fun x _ y _ h => by simp only; linarith, by fun_prop,
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, cond_true, hedge, hpt]
        rw [(diamond_rim _).1 (by linarith [ht.2])]
        exact congrArg g (by apply Complex.ext <;> simp <;> ring)
      | 1 =>
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hz
        refine ⟨fun t => t / 4, by simp, fun x _ y _ h => by simp only; linarith, by fun_prop,
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, cond_false, hedge, hpt]
        rw [(diamond_rim _).2.2.2 (by linarith [ht.2])]
        exact congrArg g (by apply Complex.ext <;> simp <;> ring)
      | n + 2 => simp at hi
    · obtain ⟨s, hs, hse⟩ := hin _ (.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
        (image_mono inter_subset_left hmem)
      obtain ⟨z, ⟨hzQ, hzl⟩, hz⟩ := hmem
      obtain rfl := hg.injOn hzQ (hrimQ s hs) (hz.trans hse)
      simp only [mem_ofPred_eq, (hconj _).1] at hzl
      obtain ⟨r1, r2, r3, r4⟩ := diamond_rim s
      rcases le_or_gt s (1 / 4) with h1 | h1
      · refine ⟨⟨3 / 4, 1 / 2⟩, by simp [L₁], _, ?_, hz⟩
        rw [mem_segment_iff_exists]
        exact ⟨4 * s, ⟨by linarith [hs.1], by linarith⟩,
          by rw [r1 h1, hpt]; apply Complex.ext <;> simp <;> ring⟩
      refine ⟨⟨1 / 4, 1 / 2⟩, by simp [L₁], _, ?_, hz⟩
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
  have hv₁ := HasValue.vertex (Q := Q₁) v _ hends hstar
  rw [show L.vertexColour v ≫ castLine hends = turnOn (X, true) ≫ castLine (by simp [L₁]) by
    simp [v, L, castLine]] at hv₁
  -- the upper half: a strand with one bend
  have hv₂ := HasValue.strand (G := L.toGraphData) (h := g) (Q := Q₂) (Fin.last _)
    ⟨3 / 4, 1 / 2⟩ ⟨1 / 2, 3 / 4⟩ ⟨1 / 4, 1 / 2⟩ (fun t => (1 + t) / 4) (fun t => (2 + t) / 4)
    (hi₂ (by norm_num) (by norm_num)) (hf₂ (by norm_num)) (hf₂ (by norm_num)) (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => by
      simp only [hedge, hpt]
      rw [(diamond_rim ((1 + t) / 4)).2.1
          (by linarith [ht.1]) (by linarith [ht.2]),
        (diamond_rim ((2 + t) / 4)).2.2.1
          (by linarith [ht.1]) (by linarith [ht.2])]
      constructor <;> exact congrArg g (by apply Complex.ext <;> simp <;> ring))
    (fun x ⟨hx, hxQ⟩ => by
      obtain ⟨s, hs, rfl⟩ := hin x hx (image_mono inter_subset_left hxQ)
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
      · left
        rw [mem_segment_iff_exists]
        exact ⟨4 * s - 1, ⟨by linarith, by linarith⟩,
          by rw [r2 h1 h2, hpt]; apply Complex.ext <;> simp <;> ring⟩
      · right
        rw [mem_segment_iff_exists]
        exact ⟨4 * s - 2, ⟨by linarith, by linarith⟩,
          by rw [r3 h2 h3, hpt]; apply Complex.ext <;> simp <;> ring⟩)
    (disjoint_left.2 fun x ⟨w, hw⟩ ⟨z, ⟨hzQ, hzu⟩, hz⟩ => by
      obtain rfl := honly w ⟨z, hzQ, hz.trans hw.symm⟩
      obtain rfl := hg.injOn hzQ hvmem (hz.trans (hw.symm.trans hvert))
      simp only [mem_ofPred_eq, (hconj _).1] at hzu
      norm_num at hzu)
  rw [hcol] at hv₂
  have hv := HasValue.cut (G := L.toGraphData) (h := g) (Q := unitSquare) Complex.I (1 / 2)
    (U := []) (X := L₁) (W := [])
    rfl (by simp [L₁, opposite]) Complex.I_ne_zero
    (fun x hx => by
      simp only [L₁, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [interior_unitSquare]
      rcases hx with rfl | rfl <;>
        exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by simp⟩)
    (by simp) (by simp [L₁]; norm_num)
    ⟨squareCentre, squareCentre_mem_interior, ⟨0, 1 / 2⟩,
      ⟨subset_closure ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, fun h => by
        rw [interior_unitSquare] at h
        exact lt_irrefl _ h.1.1⟩,
      ⟨1, 1 / 2⟩,
      ⟨subset_closure ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩, fun h => by
        rw [interior_unitSquare] at h
        exact lt_irrefl _ h.1.2⟩,
      by simp, by simp, by simp, List.pairwise_singleton _ _⟩ hv₁ hv₂
  refine ⟨hagree, ⟨v, hvert ▸ mem_image_of_mem g hvmem⟩, ?_,
    isTransverse_of_hasLegs L hg (isPiece_unitSquare.inter_lowerSide _ _)
      ⟨_, hi₁ (x := 1 / 2) (y := 1 / 4) (by norm_num) (by norm_num)⟩
      (hasLegs_of_hasValue L hg hv₁ (isPiece_unitSquare.inter_lowerSide _ _)),
    isTransverse_of_hasLegs L hg (isPiece_unitSquare.inter_upperSide _ _)
      ⟨_, hi₂ (x := 1 / 2) (y := 3 / 4) (by norm_num) (by norm_num)⟩
      (hasLegs_of_hasValue L hg hv₂ (isPiece_unitSquare.inter_upperSide _ _)), ?_, ?_⟩
  · refine Eq.subst (motive := fun c => HasValue L.toGraphData g unitSquare [] c) ?_ hv
    simp only [L₁, castLine, eqToHom_refl, Category.comp_id]
    have e := glueLines_turnOn_turnOn k hC X (by simp) (by simp [oppositeLine])
    simp only [castLine, eqToHom_refl, Category.comp_id] at e
    exact e
  all_goals
    intro hx
    obtain ⟨s, hs, hse⟩ := hin _ hx (mem_image_of_mem g
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)
    have := congrArg Complex.re (hg.injOn ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      (hrimQ s hs) hse)
    rw [diamond_apply] at this
    simp only at this
    linarith [(RimLoop.rim_mem hs).1.1, (RimLoop.rim_mem hs).1.2, (RimLoop.rim_mem hs).2.1,
      (RimLoop.rim_mem hs).2.2]

end BordismPresentation.StringNets
