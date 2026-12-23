/-
Pieces of walls on the realisation of a decorated sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallComponents
import Canon.Lemmas.FurtherNotions.RTDefect.PieceUnique

/-!
# Pieces of walls between punctures

A piece of a wall between punctures is a connected part of the wall without punctures.  A map of the
decorated sphere that carries a puncture to a like one carries the walls there to each other.

## Main results

* `ComplementaryLemmas.RTDefect.mem_connectedComponentIn_of_isPiece`: pieces are connected.
* `ComplementaryLemmas.RTDefect.exists_support_eq_pair`: the walls at a puncture under a map.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect Homeomorph
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace ComplementaryLemmas.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}

theorem isWallEdge_symm {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {a b : ℕ}
    (h : IsWallEdge S a b) : IsWallEdge S b a :=
  ⟨h.1.symm, Finset.pair_comm a b ▸ h.2⟩

/-- The end of a piece of wall and its first edge are in one part of the wall between punctures. -/
theorem mem_connectedComponentIn_of_isPiece {l : List ℕ} {p u q t : ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [p, u] <+: l)
    (hq : [q, t] <+: l.reverse) {F : Set d.sphere.Space}
    (hF : ∀ z ∈ F, ∃ v, (∃ b, v ∈ d.marks b) ∧ d.sphere.support z.1 = {v})
    {x y : d.sphere.Space} (hx : d.sphere.support x.1 = {p, u}) (hy : d.sphere.support y.1 = {q})
    (hyF : y ∈ wallPoints d.sphere \ F) :
    y ∈ connectedComponentIn (wallPoints d.sphere \ F) x := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨hc, -, hm⟩ := hl
  have hlast : (u :: r).getLast (by simp) = q := by
    obtain ⟨s, hs⟩ := hq
    have e : ([p, u] ++ r).getLast? = some q := by
      rw [← List.reverse_reverse ([p, u] ++ r), ← hs]
      simp
    rw [show [p, u] ++ r = p :: u :: r from rfl, List.getLast?_cons_cons,
      List.getLast?_eq_getLast_of_ne_nil (by simp)] at e
    exact Option.some.inj e
  have hin : ∀ v ∈ u :: r, (∃ b, v ∈ d.marks b) → v = q := fun v hv hvm => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have h := (hm (i + 1) (by simpa using hi)).1 hvm
    have hi' : i = (u :: r).length - 1 := by
      simp only [List.cons_append, List.nil_append, List.length_cons] at h ⊢
      omega
    subst hi'
    rw [← hlast, List.getLast_eq_getElem]
  have hv : ∀ v ∈ u :: r, ∀ z : d.sphere.Space, d.sphere.support z.1 = {v} →
      z ∈ wallPoints d.sphere \ F := fun v hv z hz => by
    by_cases hvq : v = q
    · rwa [eq_of_support_eq_singleton hz (hvq ▸ hy)]
    have hvm : ¬ ∃ b, v ∈ d.marks b := fun h => hvq (hin v hv h)
    refine ⟨?_, fun h => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      have h := List.isChain_iff_getElem.1 hc i (by simpa using hi)
      rcases label_of_isWallEdge (isModelledAt_sphere d) (isWallEdge_symm h) with ⟨w, hw⟩ | ⟨x, hx⟩
      · exact ⟨w, by rw [labelAt, hz]; exact hw⟩
      · exact (hvm ⟨_, d.mem_marks _ x hx⟩).elim
    · obtain ⟨v', hv', h⟩ := hF z h
      rw [hz] at h
      exact hvm (Finset.singleton_injective h ▸ hv')
  obtain ⟨⟨hpu, w, hw⟩, hc'⟩ := List.isChain_cons_cons.1 hc
  have hf : {p, u} ∈ d.sphere.faces := mem_faces.2 (by rw [hw]; rfl)
  have hF' : ∀ z ∈ F, ∃ v, d.sphere.support z.1 = {v} := fun z hz => (hF z hz).imp fun _ h => h.2
  have h := mem_connectedComponentIn_of_isChain hF' hc' hv (support_edgePoint_one hf) (hlast ▸ hy)
  rwa [← connectedComponentIn_eq ((isPreconnected_edgePoint hf (Ioc 0 1)
    ordConnected_Ioc).subset_connectedComponentIn ?_ ?_ ⟨1, by norm_num, rfl⟩)] at h
  · obtain ⟨r, hr, rfl⟩ := exists_eq_edgePoint hf hpu hx
    exact ⟨r, Ioo_subset_Ioc_self hr, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with rfl | h₁
    · exact hv u (by simp) _ (support_edgePoint_one hf)
    have hs := support_edgePoint hf hpu ⟨hr.1, h₁⟩
    refine ⟨⟨w, by rw [labelAt, hs, hw]⟩, fun h => ?_⟩
    obtain ⟨v, hv⟩ := hF' _ h
    exact absurd (congrArg Finset.card (hs.symm.trans hv)) (by simp [Finset.card_pair hpu])

/-- The walls at a puncture, with their directions. -/
theorem isInward_of_getElem? (q : Puncture d.marks) {n u : ℕ}
    (hu : (d.around q.1 q.2)[n]? = some u) : IsWallEdge d.sphere (d.marks q.1)[q.2] u ∧
      ∃ w, (d.strand q.1 q.2).walls[n]? = some w ∧
        (IsInward d.sphere (d.marks q.1)[q.2] u ↔ w.2 = if q.1 then 1 else -1) := by
  have h := d.isPuncture q.1 q.2
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have hn' : n < (d.strand q.1 q.2).walls.length := h.label_ends.length_eq ▸ hn
  exact ⟨(mem_ends_iff h _).1 (List.getElem_mem hn), _, List.getElem?_eq_getElem hn',
    (h.label_ends.get hn hn').2⟩

/-- A map that carries a puncture to a like one carries the walls there to each other. -/
theorem exists_support_eq_pair {g : d.sphere.Space ≃ₜ d.sphere.Space}
    (hg : g ∈ decoratedGroup d.sphere) {q q' : Puncture d.marks} (h₁ : q'.1 = q.1)
    (h₂ : d.strand q'.1 q'.2 = d.strand q.1 q.2) {w : WallLabel P}
    (hw : d.sphere.label {(d.marks q'.1)[q'.2]} = some ⟨2, w⟩) {z : d.sphere.Space}
    (hz : d.sphere.support z.1 = {(d.marks q.1)[q.2]})
    (hgz : d.sphere.support (g z).1 = {(d.marks q'.1)[q'.2]}) {n u u' : ℕ}
    (hu : (d.around q.1 q.2)[n]? = some u) (hu' : (d.around q'.1 q'.2)[n]? = some u') :
    ∃ x, d.sphere.support x.1 = {(d.marks q.1)[q.2], u} ∧
      d.sphere.support (g x).1 = {(d.marks q'.1)[q'.2], u'} := by
  obtain ⟨hpu, v, hv, hi⟩ := isInward_of_getElem? q hu
  obtain ⟨hpu', v', hv', hi'⟩ := isInward_of_getElem? q' hu'
  rw [h₂, hv, Option.some.injEq] at hv'
  replace hi' : IsInward d.sphere (d.marks q'.1)[q'.2] u' ↔
      IsInward d.sphere (d.marks q.1)[q.2] u := hi'.trans (by rw [← hv', hi, h₁])
  obtain ⟨a, b, hab, hn, hna⟩ := exists_wallEdges (isModelledAt_sphere d) hw
  clear hi hv hv' hu hu' h₁ h₂
  generalize (d.marks q.1)[q.2] = p at *
  generalize (d.marks q'.1)[q'.2] = p' at *
  -- the wall at `p'` in a direction
  have huniq {v : ℕ} (hv : IsWallEdge d.sphere p' v)
      (h : IsInward d.sphere p' v ↔ IsInward d.sphere p' u') : v = u' := by
    rw [(hna v hv).2, (hna u' hpu').2] at h
    rcases (hn v).1 hv with rfl | rfl
    · exact (h.1 rfl).symm
    · rcases (hn u').1 hpu' with rfl | rfl
      · exact h.2 rfl
      · rfl
  -- a point near the puncture
  have hf : {p, u} ∈ d.sphere.faces := mem_faces.2 (by rw [hpu.2.choose_spec]; rfl)
  obtain rfl := eq_of_support_eq_singleton (support_edgePoint_zero hf) hz
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧
      p' ∈ d.sphere.support (g (edgePoint hf r)).1 ∧
      (IsAhead d.sphere (g (edgePoint hf 0)) (g (edgePoint hf r)) ↔
        IsAhead d.sphere (edgePoint hf 0) (edgePoint hf r)) ∧
      (IsAhead d.sphere (g (edgePoint hf r)) (g (edgePoint hf 0)) ↔
        IsAhead d.sphere (edgePoint hf r) (edgePoint hf 0)) := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) ?_
    have hy : ∀ᶠ y in 𝓝 (edgePoint hf 0), p' ∈ d.sphere.support (g y).1 ∧
        (IsAhead d.sphere (g (edgePoint hf 0)) (g y) ↔ IsAhead d.sphere (edgePoint hf 0) y) ∧
        (IsAhead d.sphere (g y) (g (edgePoint hf 0)) ↔ IsAhead d.sphere y (edgePoint hf 0)) := by
      filter_upwards [hg.2.1 (edgePoint hf 0), g.continuous.continuousAt.eventually
        ((isOpen_star {p'}).mem_nhds hgz.ge)] with y h₁ h₂
      exact ⟨Finset.singleton_subset_iff.1 h₂, h₁⟩
    exact nhdsWithin_le_nhds ((continuous_edgePoint hf).continuousAt.eventually hy)
  obtain ⟨r, hr, hp', h₁, h₂⟩ := hnear.exists
  refine ⟨_, support_edgePoint hf hpu.1 hr, ?_⟩
  have hr' := Ioo_subset_Icc_self hr
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu : d.sphere.support (edgePoint hf 0).1 ∪ d.sphere.support (edgePoint hf r).1 = {p, u} := by
    rw [support_edgePoint_zero, support_edgePoint hf hpu.1 hr]
    simp
  have hz₀ {v : ℕ} (hv : v ≠ p') : (g (edgePoint hf 0)).1 v = 0 :=
    eq_zero_of_support_subset _ hgz.le (by simpa using hv)
  have hz₁ : (g (edgePoint hf 0)).1 p' = 1 := by
    simpa using sum_eq_one d.sphere _
      (subset_vertexFinset (hgz ▸ (g (edgePoint hf 0)).2.2.2.1)) hgz.le
  have hne : g (edgePoint hf r) ≠ g (edgePoint hf 0) := fun h =>
    hr.1.ne' (injOn_edgePoint hf hpu.1 hr' h0 (g.injective h))
  have hfin (h : d.sphere.support (g (edgePoint hf r)).1 ⊆ {p', u'}) :
      d.sphere.support (g (edgePoint hf r)).1 = {p', u'} := by
    refine h.antisymm (Finset.insert_subset hp' (Finset.singleton_subset_iff.2 ?_))
    by_contra hu'
    refine hne (eq_of_support_eq_singleton
      (Finset.eq_singleton_iff_unique_mem.2 ⟨hp', fun v hv => ?_⟩) hgz)
    exact (Finset.mem_insert.1 (h hv)).resolve_right fun e => hu' (Finset.mem_singleton.1 e ▸ hv)
  by_cases hi : IsInward d.sphere p u
  · obtain ⟨a', b', hw', hi'', hx', -, hlt⟩ := h₂.2 ((isAhead_iff (isWallEdge_symm hpu) hi (by
      rw [Finset.union_comm, hu, Finset.pair_comm])).2 (by
        rw [edgePoint_apply hf hr', edgePoint_apply hf h0]
        simp [hpu.1, hr.1]))
    obtain rfl : b' = p' := by
      by_contra h
      rw [hz₀ h] at hlt
      exact hlt.not_ge ((g (edgePoint hf r)).2.1 b')
    obtain rfl := huniq (isWallEdge_symm hw') (iff_of_true hi'' (hi'.2 hi))
    exact hfin (hx'.trans_eq (Finset.pair_comm _ _))
  · obtain ⟨a', b', hw', hi'', hz', hx', hlt⟩ := h₁.2 ((isAhead_iff hpu
      ((isInward_iff_not hpu.1.symm).2 hi) hu).2 (by
        rw [edgePoint_right hf hpu.1 hr', edgePoint_right hf hpu.1 h0]
        exact hr.1))
    have hb' : b' ≠ p' := by
      rintro rfl
      rw [hz₁] at hlt
      exact hlt.not_ge (eq_edgePoint (mem_faces.2 (by rw [hw'.2.choose_spec]; rfl)) hw'.1 hx').1.2
    obtain rfl : p' = a' := by
      rw [hgz, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hz'
      exact hz'.resolve_right hb'.symm
    obtain rfl := huniq hw' (iff_of_false ((isInward_iff_not hw'.1.symm).1 hi'')
      fun h => hi (hi'.1 h))
    exact hfin hx'

end ComplementaryLemmas.RTDefect
