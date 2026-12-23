/-
The word of an annular tangle can be read from an inscribed polygon.
-/
import Canon.Lemmas.AnnularIsotopy.PieceHeights
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Parabola
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Submersive
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.VertexGraph
import Canon.FurtherNotions.AnnularIsotopy.Realization

/-!
# Reading the word of a tangle from an inscribed polygon

A tangle realizes a word.  When the points at which it turns, and all of its points on their
heights, are vertices of an inscribed polygon, this polygon is read as the same word.

## Main results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.Realizes.exists_finite_forall_isVertexPicture`:
  finitely many vertices suffice.
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

variable {a b : ShadedObj}

/-- A turning point is the vertex of a parabola in a suitable horizontal coordinate. -/
theorem TurnsAs.exists_isParabolaAt {T : Set ℂ} {q : ℂ} {g : ℕ × Bool} (h : TurnsAs T q g) :
    ∃ c, IsParabolaAt T q (if g.2 then -1 else 1) c := by
  obtain ⟨hq, -, f, hf, hT, hc, h2⟩ := h
  exact ComparisonTheorems.AnnularIsotopy.exists_isParabolaAt hq hf hT hc h2

/-- Near the vertex of a parabola a curve is not a graph over the vertical axis. -/
theorem IsParabolaAt.not_graph {T : Set ℂ} {q : ℂ} {s : ℝ} {c : ℝ → ℝ} (h : IsParabolaAt T q s c)
    {g : ℝ → ℝ} : ¬ ∀ᶠ z in 𝓝 q, z ∈ T → z.re = g z.im := by
  intro hg
  have h1 : ContinuousAt (fun ε : ℝ => (⟨Function.invFun c ε, q.im + s * ε ^ 2⟩ : ℂ)) 0 := by
    have h2 := h.1.invFun.contDiff.continuous
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun ε : ℝ => (Function.invFun c ε, q.im + s * ε ^ 2))).continuousAt
  have h2 : (⟨Function.invFun c 0, q.im + s * 0 ^ 2⟩ : ℂ) = q := by
    rw [← h.2.1, h.1.invFun_apply, h.2.1]
    apply Complex.ext <;> simp
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), Function.invFun c ε = g (q.im + s * ε ^ 2) := by
    rw [ContinuousAt, h2] at h1
    filter_upwards [h1.eventually (hg.and h.2.2)] with ε hε
    exact hε.1 (hε.2.2 (by rw [h.1.apply_invFun]))
  have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), Function.invFun c (-ε) = g (q.im + s * (-ε) ^ 2) :=
    (continuous_neg.tendsto' 0 0 neg_zero).eventually h3
  obtain ⟨ε, ⟨h5, h6⟩, hε⟩ := (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  rw [neg_sq, ← h5] at h6
  have h7 : -ε = ε := h.1.invFun.strictMono.injective h6
  exact absurd hε (not_lt.2 (by linarith))

/-- Near a marked point, and near a point at which the height is a submersion, a tangle is a graph
over the vertical axis. -/
theorem GeometricTangle.eventually_re_eq (T : GeometricTangle a b) {q : ℂ}
    (hq : q ∉ annulusMarks a.weight b.weight → IsSubmersiveOnAt 1 T.curve Complex.imLm ⊤ q) :
    ∃ g : ℝ → ℝ, ∀ᶠ z in 𝓝 q, z ∈ T.curve → z.re = g z.im := by
  obtain ⟨M, -, hM, -, hm⟩ := T.smooth
  by_cases hqm : q ∈ annulusMarks a.weight b.weight
  · obtain ⟨g, -, -, hg⟩ := exists_contDiff_graph (hm q hqm)
    exact ⟨g, hg.mono fun z hz hzT => hz.1 (hM.symm.subset hzT).1⟩
  · obtain ⟨g, -, -, hg⟩ := exists_contDiff_graph (hq hqm)
    exact ⟨g, hg.mono fun z hz => hz.1⟩

/-- On a tangle that realizes a word there are finitely many points such that every inscribed
polygon with these vertices is read as the same word. -/
theorem GeometricTangle.Realizes.exists_finite_forall_isVertexPicture {T : GeometricTangle a b}
    {w : AnnularTLTangle a b} (hw : T.Realizes w) {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {h : K → ℂ} (hh : Continuous h) (hi : Function.Injective h)
    (hT : range h = T.curve) :
    ∃ S : Set K, S.Finite ∧ ∀ V : Set K, S ⊆ V →
      (∀ v ∈ V, h v ∉ annulusMarks a.weight b.weight →
        ∃ x y, x ≠ y ∧ ∀ z, Adjacent V v z ↔ z = x ∨ z = y) →
      (∀ x y, Adjacent V x y → IsPiece (fun _ => univ) V x y) →
      IsVertexPicture (fun x y : V => Adjacent V (x : K) y)
        {x | h x ∈ annulusMarks a.weight b.weight} (fun x => h x) w := by
  obtain ⟨u, v, hp, hu1, hu, hv1, hv, hsub, hcount⟩ := hw
  have hf : Continuous fun p => (h p).im := Complex.continuous_im.comp hh
  -- the turning points
  have hturn : ∀ q ∈ u ++ v, ∃ g : ℕ × Bool, TurnsAs T.curve q g := by
    have key : ∀ {l : List ℂ} {m : List (ℕ × Bool)}, List.Forall₂ (TurnsAs T.curve) l m →
        ∀ q ∈ l, ∃ g, TurnsAs T.curve q g := by
      intro l m hl
      induction hl with
      | nil => simp
      | cons h _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h⟩, ih⟩
    exact fun q hq => (List.mem_append.1 hq).elim (key hu q) (key hv q)
  -- the other points
  have hreg : ∀ p, h p ∉ u ++ v → ∃ U ∈ 𝓝 p, InjOn (fun p => (h p).im) U := by
    intro p hp
    obtain ⟨g, hg⟩ := T.eventually_re_eq (q := h p) fun hm => hsub _ ⟨hT.subset ⟨p, rfl⟩, hm⟩ hp
    refine ⟨_, hh.continuousAt.eventually hg, fun x hx y hy e => hi (Complex.ext ?_ e)⟩
    have hx' := hx (hT.subset ⟨x, rfl⟩)
    have hy' := hy (hT.subset ⟨y, rfl⟩)
    rw [hx', hy']
    exact congrArg g e
  have hfin : ∀ y, {p | (h p).im = y}.Finite := by
    refine fun y => finite_setOf_eq hf fun p hpy => ?_
    by_cases hpt : h p ∈ u ++ v
    · obtain ⟨g, hg⟩ := hturn _ hpt
      obtain ⟨c, hc⟩ := hg.exists_isParabolaAt
      filter_upwards [hh.continuousAt.eventually hc.2.2] with q hq e
      have h1 := hq.1 (hT.subset ⟨q, rfl⟩)
      have h2 : c (h q).re = 0 := by
        have h3 : (if g.2 then -1 else 1) * c (h q).re ^ 2 = 0 := by linarith
        split_ifs at h3 <;> nlinarith
      exact hi (Complex.ext (hc.eq_zero_iff.1 h2) (e.trans hpy.symm))
    · obtain ⟨U, hU, hfU⟩ := hreg p hpt
      filter_upwards [hU] with q hq e
      exact hfU hq (mem_of_mem_nhds hU) (e.trans hpy.symm)
  let Y : Set ℝ := insert (1 / 2) (Complex.im '' {q | q ∈ u ++ v})
  have hY : Y.Finite := ((List.finite_toSet _).image _).insert _
  refine ⟨{p | (h p).im ∈ Y}, ?_, fun V hSV h2 hP => ?_⟩
  · have : {p | (h p).im ∈ Y} = ⋃ y ∈ Y, {p | (h p).im = y} := by
      ext p
      simp
    rw [this]
    exact hY.biUnion fun y _ => hfin y
  · let H : V → ℂ := fun x => h x
    have hVY : ∀ p, (h p).im ∈ Y → p ∈ V := fun p hp => hSV hp
    have hmem : ∀ q ∈ u ++ v, q ∈ range H := by
      intro q hq
      obtain ⟨g, hg⟩ := hturn q hq
      obtain ⟨p, rfl⟩ := hT.symm.subset hg.1
      exact ⟨⟨p, hVY p (Or.inr ⟨_, hq, rfl⟩)⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (Set.range_list_map H).symm.subset fun q hq =>
      hmem q (List.mem_append_left _ hq)
    obtain ⟨v, rfl⟩ := (Set.range_list_map H).symm.subset fun q hq =>
      hmem q (List.mem_append_right _ hq)
    have hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn (fun p => (h p).im) U := fun p hp =>
      hreg p fun hpt => hp (hVY p (Or.inr ⟨_, hpt, rfl⟩))
    have hHi : Function.Injective H := hi.comp Subtype.val_injective
    have hHY : ∀ x ∈ u ++ v, (H x).im ∈ Y := fun x hx =>
      Or.inr ⟨_, List.map_append ▸ List.mem_map_of_mem hx, rfl⟩
    -- all points of the curve at the heights in `Y` are vertices
    have hcard : ∀ y ∈ Y, ∀ x : ℝ, ∀ n : ℕ, {z ∈ T.curve | z.im = y ∧ z.re < x}.encard = n →
        {z : V | (H z).im = y ∧ (H z).re < x}.ncard = n := by
      intro y hy x n hn
      have himg : H '' {z | (H z).im = y ∧ (H z).re < x} = {z ∈ T.curve | z.im = y ∧ z.re < x} := by
        ext z
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨hT.subset ⟨z, rfl⟩, hz⟩
        · rintro ⟨hzT, hz⟩
          obtain ⟨p, rfl⟩ := hT.symm.subset hzT
          exact ⟨⟨p, hVY p (hz.1 ▸ hy)⟩, hz, rfl⟩
      rw [Set.ncard_def, ← hHi.encard_image, himg, hn]
      rfl
    have hturnV : ∀ x ∈ u ++ v, ∀ g, TurnsAs T.curve (H x) g →
        VertexTurns (fun x y : V => Adjacent V (x : K) y) H x g := by
      intro x hx g hg
      refine ⟨hcard _ (hHY x hx) _ _ hg.2.1, fun y hxy => ?_⟩
      obtain ⟨c, hc⟩ := hg.exists_isParabolaAt
      have h1 := hh.continuousAt.eventually hc.2.2
      split_ifs at h1 ⊢
      · refine (hP _ _ hxy).lt_of_eventually_le hf hV (h1.mono fun q hq => ?_)
        linarith [hq.1 (hT.subset ⟨q, rfl⟩), sq_nonneg (c (h q).re)]
      · refine (hP _ _ hxy).lt_of_eventually_ge hf hV (h1.mono fun q hq => ?_)
        linarith [hq.1 (hT.subset ⟨q, rfl⟩), sq_nonneg (c (h q).re)]
    have hmark : ∀ x ∈ u ++ v, H x ∉ annulusMarks a.weight b.weight := by
      intro x hx hxm
      obtain ⟨g, hg⟩ := hturn (H x) (List.map_append ▸ List.mem_map_of_mem hx)
      obtain ⟨c, hc⟩ := hg.exists_isParabolaAt
      obtain ⟨f, hf⟩ := T.eventually_re_eq fun hm => absurd hxm hm
      exact hc.not_graph hf
    have hforall : ∀ {l m}, l ⊆ u ++ v → List.Forall₂ (TurnsAs T.curve) (l.map H) m →
        List.Forall₂ (VertexTurns (fun x y : V => Adjacent V (x : K) y) H) l m := fun hl h =>
      ((List.forall₂_and_left _ _).2 ⟨hl, List.forall₂_map_left_iff.1 h⟩).imp fun x g h =>
        hturnV x h.1 g h.2
    have hmemV : ∀ {x y}, Adjacent V x y → y ∈ V := fun hxy => by
      obtain ⟨-, α, -, hα⟩ := hxy
      exact (hα.symm.subset (Or.inr rfl)).2
    rw [← List.map_append] at hreg
    refine ⟨u, v, ?_,
      fun x hx => ⟨hmark x (List.mem_append_left _ hx), hu1 _ (List.mem_map_of_mem hx)⟩,
      hforall (List.subset_append_left _ _) hu,
      fun x hx => ⟨hmark x (List.mem_append_right _ hx), hv1 _ (List.mem_map_of_mem hx)⟩,
      hforall (List.subset_append_right _ _) hv, fun x hx hxt => ?_,
      fun x y hxy => (hP _ _ hxy).ne hf hV, fun x y hxy z hz => hxy.not_lt_and_lt hf fun p hp =>
        hVY p (hp ▸ hHY z hz), fun x y hxy => hxy.not_lt_and_lt hf fun p hp => hVY p (Or.inl hp),
      hcard _ (Or.inl rfl) _ _ (hcount _ ⟨by norm_num, by norm_num⟩).1⟩
    · rwa [← List.map_append, List.pairwise_map] at hp
    · obtain ⟨y, z, hyz, hadj⟩ := h2 x x.2 hx
      have hy := (hadj y).2 (Or.inl rfl)
      have hz := (hadj z).2 (Or.inr rfl)
      rcases (hP _ _ hy).lt_and_lt_or (hP _ _ hz) hyz hf hV (hreg x fun h => hxt
        ((List.mem_map_of_injective hHi).1 h)) with h | h
      · exact ⟨⟨y, hmemV hy⟩, ⟨z, hmemV hz⟩, hy, hz, h⟩
      · exact ⟨⟨z, hmemV hz⟩, ⟨y, hmemV hy⟩, hz, hy, h⟩

end ComparisonTheorems.AnnularIsotopy
