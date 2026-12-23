/-
Surfaces in a planar arc diagram without ends, placed atop a cobordism from the empty smoothing.
-/
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.PlanarMapComp
import Canon.Lemmas.BarNatan.PlanarCrossingless

/-!
# Surfaces capped from below

Let cobordisms `C i` be placed into the holes of a planar arc diagram `D` without marked points on
its outer circle, and let the resulting surface be placed atop a cobordism `H` whose bottom has no
loops.  Two places of the surface are related by `BarNatan.ArcDiagram.capGlue` when they lie on
one component of the composite.  The weight of a component of the composite is the sum of the
weights of the components of `H` and of the `C i` that it contains
(`BarNatan.ArcDiagram.weight_comp_map`).
-/

namespace BarNatan

namespace ArcDiagram

open Cobordism

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks 0)
  {O O' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (O i) (O' i)) {E : Smoothing 0}
  (H : Cobordism E (D.smoothing O))

/-- Two places of the surface obtained by placing the cobordisms `C i` into the holes of `D` lie
on one component when this surface is placed atop `H`. -/
def capGlue : Setoid (D.MapVertex O O') where
  r u v := ∃ x y, (D.mapGlue C).r u (D.outPort O O' x) ∧ (D.mapGlue C).r v (D.outPort O O' y) ∧
    (H.glue (D.map C)).r (upPort E x) (upPort E y)
  iseqv := by
    refine ⟨fun u => ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C u
      exact ⟨x, x, hx, hx, (H.glue (D.map C)).refl _⟩
    · rintro u v ⟨x, y, hx, hy, h⟩
      exact ⟨y, x, hy, hx, (H.glue (D.map C)).symm h⟩
    · rintro u v w ⟨x, y, hx, hy, h⟩ ⟨y', z, hy', hz, h'⟩
      refine ⟨x, z, hx, hz, (H.glue (D.map C)).trans h ((H.glue (D.map C)).trans ?_ h')⟩
      exact H.glue_upPort (D.map C) ((D.mapGlue C).trans ((D.mapGlue C).symm hy) hy')

/-- Places on one component of the surface lie on one component of the composite. -/
theorem capGlue_of_mapGlue {u v : D.MapVertex O O'} (h : (D.mapGlue C).r u v) :
    (D.capGlue C H).r u v := by
  obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C v
  exact ⟨x, x, (D.mapGlue C).trans h hx, hx, (H.glue (D.map C)).refl _⟩

/-- Loops of the bottom of the surface on one component of `H` lie on one component of the
composite. -/
theorem capGlue_of_rel {l l' : (D.smoothing O).Loop}
    (h : H.rel.r (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr l'))) :
    (D.capGlue C H).r (D.botLoop O O' l) (D.botLoop O O' l') :=
  ⟨Sum.inr (Sum.inl l), Sum.inr (Sum.inl l'), (D.mapGlue C).refl _, (D.mapGlue C).refl _,
    H.glue_lowPort (D.map C) h⟩

/-- Two ports of the surface are glued in the composite when they lie on one component there. -/
theorem glue_iff_capGlue (x y : Port (D.smoothing O) (D.smoothing O')) :
    (H.glue (D.map C)).r (upPort E x) (upPort E y) ↔
      (D.capGlue C H).r (D.outPort O O' x) (D.outPort O O' y) := by
  refine ⟨fun h => ⟨x, y, (D.mapGlue C).refl _, (D.mapGlue C).refl _, h⟩, ?_⟩
  rintro ⟨x', y', hx, hy, h⟩
  exact (H.glue (D.map C)).trans (H.glue_upPort (D.map C) hx)
    ((H.glue (D.map C)).trans h ((H.glue (D.map C)).symm (H.glue_upPort (D.map C) hy)))

/-- Two loops of the top lie on one component of the composite when they are related there. -/
theorem comp_map_rel_iff (l l' : (D.smoothing O').Loop) :
    (H.comp (D.map C)).rel.r (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr l')) ↔
      (D.capGlue C H).r (D.topLoop O O' l) (D.topLoop O O' l') :=
  D.glue_iff_capGlue C H (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr l'))

/-- The place of the surface at a place of the stack. -/
def capPlace [IsEmpty E.Loop] : Mid E (D.smoothing O) (D.smoothing O') → D.MapVertex O O'
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => isEmptyElim l
  | Sum.inr (Sum.inr (Sum.inl l)) => D.botLoop O O' l
  | Sum.inr (Sum.inr (Sum.inr l)) => D.topLoop O O' l

/-- The place of the surface at a port of the surface. -/
theorem capPlace_upPort [IsEmpty E.Loop] (x : Port (D.smoothing O) (D.smoothing O')) :
    D.capPlace (E := E) (upPort E x) = D.outPort O O' x := by
  rcases x with i | l | l
  · exact i.elim0
  · rfl
  · rfl

variable {C H} in
/-- **The components of the composite**: an equivalence relation that contains the adjacency of
the surface and relates the loops on one component of `H` contains the relation of lying on one
component of the composite. -/
theorem rel_of_capGlue [IsEmpty E.Loop] (s : Setoid (D.MapVertex O O'))
    (h₁ : ∀ u v, D.mapAdj C u v → s.r u v)
    (h₂ : ∀ l l', H.rel.r (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr l')) →
      s.r (D.botLoop O O' l) (D.botLoop O O' l'))
    {u v : D.MapVertex O O'} (h : (D.capGlue C H).r u v) : s.r u v := by
  have hmap : ∀ u v, (D.mapGlue C).r u v → s.r u v := fun u v h => Setoid.eqvGen_le h₁ h
  have hglue : H.glue (D.map C) ≤ Setoid.comap D.capPlace s := by
    refine Setoid.eqvGen_le fun a b hab => ?_
    rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
      rcases p with i | l | l
      · exact i.elim0
      · exact isEmptyElim l
      rcases q with i | l' | l'
      · exact i.elim0
      · exact isEmptyElim l'
      exact h₂ l l' hpq
    · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
      change s.r (D.capPlace (upPort E p)) (D.capPlace (upPort E q))
      rw [capPlace_upPort, capPlace_upPort]
      exact hmap _ _ hpq
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have h3 := hglue hxy
  change s.r (D.capPlace (upPort E x)) (D.capPlace (upPort E y)) at h3
  rw [capPlace_upPort, capPlace_upPort] at h3
  exact s.trans (hmap _ _ hx) (s.trans h3 (s.symm (hmap _ _ hy)))

/-- **The weights of the components of the composite**: the weight of a component is the sum of
the weights of the components of `H` and of the `C i` that it contains. -/
theorem weight_comp_map (hD : D.IsDrawable) [IsEmpty E.Loop] (l : (D.smoothing O').Loop)
    (A : Finset (Port E (D.smoothing O)))
    (hA : ∀ l', Sum.inr (Sum.inr l') ∈ A ↔
      (D.capGlue C H).r (D.topLoop O O' l) (D.botLoop O O' l'))
    (B : ∀ i, Finset (Port (O i) (O' i)))
    (hB : ∀ i p, p ∈ B i ↔ (D.capGlue C H).r (D.topLoop O O' l) (D.holePort O O' i p)) :
    (H.comp (D.map C)).weight (Sum.inr (Sum.inr l)) = H.weightIn A + ∑ i, (C i).weightIn (B i) := by
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  rw [weight_comp]
  change H.weightIn _ + (D.map C).weightIn _ = _
  have h1 : ∀ x : Port (D.smoothing O) (D.smoothing O'),
      upPort E x ∈ H.glueCls (D.map C) (keepPort (D.smoothing O) (Sum.inr (Sum.inr l))) ↔
        (D.capGlue C H).r (D.topLoop O O' l) (D.outPort O O' x) := fun x => by
    rw [mem_glueCls]
    exact D.glue_iff_capGlue C H (Sum.inr (Sum.inr l)) x
  congr 1
  · refine H.weightIn_congr fun x => ?_
    rcases x with i | l' | l'
    · exact i.elim0
    · exact isEmptyElim l'
    · rw [hA, Finset.mem_filter]
      exact (and_iff_right (Finset.mem_univ _)).trans (h1 (Sum.inr (Sum.inl l')))
  · refine D.weightIn_map C
      (D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair O') C) _ B fun i p => ?_
    rw [hB]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C (D.holePort O O' i p)
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h1 x).2 ?_⟩, (D.mapGlue C).symm hx⟩
      exact (D.capGlue C H).trans h (D.capGlue_of_mapGlue C H hx)
    · rintro ⟨x, hx, h⟩
      exact (D.capGlue C H).trans ((h1 x).1 (Finset.mem_filter.1 hx).2)
        (D.capGlue_of_mapGlue C H h)

/-- When every place of the bottom lies on the component of a loop of the top, the composite has
no new closed components. -/
theorem comp_map_closed [IsEmpty E.Loop]
    (h : ∀ l, ∃ l', (D.capGlue C H).r (D.botLoop O O' l) (D.topLoop O O' l')) :
    (H.comp (D.map C)).closed = H.closed + ∑ i, (C i).closed := by
  change H.closed + ∑ i, (C i).closed + Multiset.map _ (Finset.val _) = _
  have h0 : ((Finset.univ.image (H.glueCls (D.map C))).filter
      fun K => ∀ x, keepPort (D.smoothing O) x ∉ K) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
    rcases z with i | l | l | l
    · exact i.elim0
    · exact isEmptyElim l
    · obtain ⟨l', hl'⟩ := h l
      exact hx (Sum.inr (Sum.inr l')) ((mem_glueCls _ _).2
        ((D.glue_iff_capGlue C H (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr l'))).2 hl'))
    · exact hx (Sum.inr (Sum.inr l)) ((mem_glueCls _ _).2 ((H.glue (D.map C)).refl _))
  rw [h0, Finset.empty_val, Multiset.map_zero, add_zero]

end ArcDiagram

end BarNatan
