import Canon.Lemmas.CobordismGeneral.Rotation.ArcFamily

/-!
# Operations on families of thickened arcs

Families of arcs are pulled back along maps of vertices and cut down to selected intervals, and
their graphs change accordingly.  Two families have the same graph when, over the box, their arcs
correspond by a translation of the parameter with the same positions, heights and rotations; the
graph of a family is the union of those of its pieces over a covering of its window.

## Main results

* `CobordismGeneral.Rotation.ArcFamily.spatial_tuple`, `reindex_tuple`, `gamma_tuple`: the
  structure maps on tuples of arcs.
* `CobordismGeneral.Rotation.ArcFamily.graph_eq_of_translation`: translation of the parameter.
* `CobordismGeneral.Rotation.ArcFamily.graph_eq_iUnion`: pieces of an arc and their union.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l l' m m' : ℕ} {k k' : Fin (n + 2) → ℕ}

namespace ArcFamily

variable {I : ∀ i, IntSimplex (k i) l}

/-- The pullback of a family of arcs along a map of vertices. -/
def spatial (A : ArcFamily I r) (f : Fin (l' + 1) → Fin (l + 1)) :
    ArcFamily (fun i => (I i).spatial f) r where
  window := A.window
  pos p := A.pos (p.1, ExtSimplex.pushforward f p.2)
  height p := A.height (p.1, ExtSimplex.pushforward f p.2)
  angle := A.angle.comp ⟨fun p => (p.1, ExtSimplex.map f p.2),
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)⟩
  isOpen_window := A.isOpen_window
  contDiff_pos := A.contDiff_pos.comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
  contDiff_height := A.contDiff_height.comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
  bounded_pos := A.bounded_pos.imp fun _ hC a ha s hs => hC a ha (ExtSimplex.map f s) hs
  bounded_parameter R := (A.bounded_parameter (‖ExtSimplex.pushforward f‖ * R)).imp
    fun _ hC a ha s hR hs => hC a ha (ExtSimplex.map f s)
      (((ExtSimplex.pushforward f).le_opNorm s.1).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _))) hs
  mem_window a ha s hs := A.mem_window a ha (ExtSimplex.map f s) hs
  injOn a ha b hb s := A.injOn a ha b hb (ExtSimplex.map f s)
  immersion a ha s := A.immersion a ha (ExtSimplex.map f s)
  cut j a ha s := A.cut j a ha (ExtSimplex.map f s)

/-- The graph of the pullback is the preimage of the graph. -/
theorem graph_spatial (A : ArcFamily I r) (f : Fin (l' + 1) → Fin (l + 1)) :
    (A.spatial f).graph = GraphInf.map f ⁻¹' A.graph := by
  ext z
  constructor
  · rintro ⟨a, ha, t, w, s, τ, hbox, ht, hw, rfl⟩
    exact ⟨a, ha, t, w, ExtSimplex.map f s, τ, hbox, ht, hw, rfl⟩
  · rintro ⟨a, ha, t, w, s, τ, hbox, ht, hw, hz⟩
    obtain ⟨⟨⟨v, t', s'⟩, u⟩, e⟩ := z
    simp only [GraphInf.map, TotalInf.map, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hv, htt, hs⟩, hu⟩, he⟩ := hz
    subst hs hv htt hu he
    exact ⟨a, ha, t', w, s', τ, hbox, ht, hw, rfl⟩

/-- A family of arcs over selected intervals: the arcs are the same and the box is smaller. -/
def reindex (A : ArcFamily I r) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    ArcFamily (fun i => (I i).reindex (g i)) r where
  window := A.window
  pos := A.pos
  height := A.height
  angle := A.angle
  isOpen_window := A.isOpen_window
  contDiff_pos := A.contDiff_pos
  contDiff_height := A.contDiff_height
  bounded_pos := A.bounded_pos.imp fun _ hC a ha s hs =>
    hC a ha s (hs.imp fun _ ht => ⟨ht.1, boxFamily_reindex_subset I g ht.2⟩)
  bounded_parameter R := (A.bounded_parameter R).imp fun _ hC a ha s hR hs =>
    hC a ha s hR (hs.imp fun _ ht => ⟨ht.1, boxFamily_reindex_subset I g ht.2⟩)
  mem_window a ha s hs :=
    A.mem_window a ha s (hs.imp fun _ ht => ⟨ht.1, boxFamily_reindex_subset I g ht.2⟩)
  injOn := A.injOn
  immersion := A.immersion
  cut j := A.cut (g 0 j)

/-- The graph over selected intervals is the part of the graph over their box. -/
theorem graph_reindex (A : ArcFamily I r) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (A.reindex g).graph =
      A.graph ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)} := by
  ext z
  constructor
  · rintro ⟨a, ha, t, w, s, τ, hbox, ht, hw, rfl⟩
    exact ⟨⟨a, ha, t, w, s, τ, boxFamily_reindex_subset I g hbox, ht, hw, rfl⟩, hbox⟩
  · rintro ⟨⟨a, ha, t, w, s, τ, -, ht, hw, rfl⟩, hbox⟩
    exact ⟨a, ha, t, w, s, τ, hbox, ht, hw, rfl⟩

/-- The graph of `A` lies in that of `B` when over the box every parameter of `A` translated by
`c` is a parameter of `B` with the same nearby positions and heights and the same rotation. -/
theorem graph_subset_of_translation {A B : ArcFamily I r} (c : ℝ)
    (h : ∀ a ∈ A.window, ∀ s : ExtSimplex l,
      (∃ t, t 0 = A.height (a, s.1) ∧ (t, s) ∈ boxFamily I) →
        a + c ∈ B.window ∧
        (fun b => A.pos (b, s.1)) =ᶠ[𝓝 a] (fun b => B.pos (b + c, s.1)) ∧
        (fun b => A.height (b, s.1)) =ᶠ[𝓝 a] (fun b => B.height (b + c, s.1)) ∧
        planeRotation n (A.angle (a, s)) = planeRotation n (B.angle (a + c, s))) :
    A.graph ⊆ B.graph := by
  rintro z ⟨a, ha, t, w, s, τ, hbox, ht, hw, rfl⟩
  obtain ⟨hc, hp, hh, hθ⟩ := h a ha s ⟨t, ht, hbox⟩
  have hp' : deriv (fun b => A.pos (b, s.1)) a = deriv (fun b => B.pos (b, s.1)) (a + c) :=
    hp.deriv_eq.trans (deriv_comp_add_const (fun b => B.pos (b, s.1)) c a)
  have hh' : deriv (fun b => A.height (b, s.1)) a = deriv (fun b => B.height (b, s.1)) (a + c) :=
    hh.deriv_eq.trans (deriv_comp_add_const (fun b => B.height (b, s.1)) c a)
  refine ⟨a + c, hc, t, w, s, τ, hbox, ht.trans hh.eq_of_nhds, hh' ▸ hw, ?_⟩
  rw [← hp', hp.eq_of_nhds, hθ]

/-- Families whose arcs over the box correspond by a translation of the parameter, with the same
rotations, have the same graph. -/
theorem graph_eq_of_translation {A B : ArcFamily I r} (c : ℝ)
    (hw : ∀ a, ∀ s : ExtSimplex l, (∃ t, t 0 = A.height (a, s.1) ∧ (t, s) ∈ boxFamily I) ∨
        (∃ t, t 0 = B.height (a + c, s.1) ∧ (t, s) ∈ boxFamily I) →
      (a ∈ A.window ↔ a + c ∈ B.window))
    (h : ∀ a ∈ A.window, a + c ∈ B.window → ∀ s : ExtSimplex l,
      (fun b => A.pos (b, s.1)) =ᶠ[𝓝 a] (fun b => B.pos (b + c, s.1)) ∧
        (fun b => A.height (b, s.1)) =ᶠ[𝓝 a] (fun b => B.height (b + c, s.1)) ∧
        planeRotation n (A.angle (a, s)) = planeRotation n (B.angle (a + c, s))) :
    A.graph = B.graph := by
  refine Set.Subset.antisymm (graph_subset_of_translation c fun a ha s hs => ?_)
    (graph_subset_of_translation (-c) fun a ha s hs => ?_)
  · have hc := (hw a s (Or.inl hs)).1 ha
    exact ⟨hc, h a ha hc s⟩
  · obtain ⟨b, rfl⟩ : ∃ b, b + c = a := ⟨a - c, sub_add_cancel a c⟩
    have hb := (hw b s (Or.inr hs)).2 ha
    obtain ⟨hp, hh, hθ⟩ := h b hb ha s
    rw [add_neg_cancel_right]
    refine ⟨hb, ?_, ?_, hθ.symm⟩
    · have hT : Filter.Tendsto (fun x => x + -c) (𝓝 (b + c)) (𝓝 b) := by
        simpa using (continuous_add_const (-c)).tendsto (b + c)
      filter_upwards [hT.eventually hp] with x hx
      simpa using hx.symm
    · have hT : Filter.Tendsto (fun x => x + -c) (𝓝 (b + c)) (𝓝 b) := by
        simpa using (continuous_add_const (-c)).tendsto (b + c)
      filter_upwards [hT.eventually hh] with x hx
      simpa using hx.symm

/-- The graph of a family is the union of the graphs of pieces with the same positions, heights
and angles whose windows make up its window over the box. -/
theorem graph_eq_iUnion {ι : Sort*} {B : ArcFamily I r} {A : ι → ArcFamily I r}
    (hp : ∀ i, (A i).pos = B.pos) (hh : ∀ i, (A i).height = B.height)
    (hθ : ∀ i, (A i).angle = B.angle)
    (hw : ∀ a, ∀ s : ExtSimplex l, (∃ t, t 0 = B.height (a, s.1) ∧ (t, s) ∈ boxFamily I) →
      (a ∈ B.window ↔ ∃ i, a ∈ (A i).window)) :
    B.graph = ⋃ i, (A i).graph := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => ?_)
  · rintro z ⟨a, ha, t, w, s, τ, hbox, ht, hwt, rfl⟩
    obtain ⟨i, hi⟩ := (hw a s ⟨t, ht, hbox⟩).1 ha
    refine Set.mem_iUnion.2 ⟨i, a, hi, t, w, s, τ, hbox, ?_⟩
    rw [hp i, hh i, hθ i]
    exact ⟨ht, hwt, rfl⟩
  · refine graph_subset_of_translation 0 fun a ha s hs => ?_
    simp only [add_zero, hp i, hh i, hθ i, Filter.EventuallyEq.refl, and_self, and_true]
    exact (hw a s (hh i ▸ hs)).2 ⟨i, ha⟩

/-- A single family of arcs is disjoint. -/
theorem areDisjoint_of_subsingleton [Subsingleton (Fin m)] (A : Fin m → ArcFamily I r) :
    AreDisjoint A :=
  Subsingleton.pairwise

/-- Disjoint families stay disjoint after a pullback along a map of vertices. -/
theorem AreDisjoint.spatial {A : Fin m → ArcFamily I r} (h : AreDisjoint A)
    (f : Fin (l' + 1) → Fin (l + 1)) : AreDisjoint fun i => (A i).spatial f :=
  fun _ _ hij a ha b hb s hs => h hij a ha b hb (ExtSimplex.map f s) hs

/-- Disjoint families stay disjoint over selected intervals. -/
theorem AreDisjoint.reindex {A : Fin m → ArcFamily I r} (h : AreDisjoint A)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : AreDisjoint fun i => (A i).reindex g :=
  fun _ _ hij a ha b hb s hs =>
    h hij a ha b hb s (hs.imp fun _ ht => ⟨ht.1, boxFamily_reindex_subset I g ht.2⟩)

/-- The pullback of a tuple of arcs is the tuple of the pullbacks. -/
theorem spatial_tuple {A : Fin m → ArcFamily I r} (h : AreDisjoint A)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    (tuple A h).spatial f = tuple (fun i => (A i).spatial f) (h.spatial f) :=
  Subtype.ext (Prod.ext rfl (funext fun i => ((A i).graph_spatial f).symm))

/-- A tuple of arcs cut down to selected intervals is the tuple of the families over them. -/
theorem reindex_tuple {A : Fin m → ArcFamily I r} (h : AreDisjoint A)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (tuple A h).reindex g = tuple (fun i => (A i).reindex g) (h.reindex g) :=
  Subtype.ext (Prod.ext rfl (funext fun i => ((A i).graph_reindex g).symm))

/-- Tuples of arcs with the same graphs are equal, even for different numbers of coordinates. -/
theorem tuple_congr {r' : ℕ} {A : Fin m → ArcFamily I r} {B : Fin m → ArcFamily I r'}
    (hA : AreDisjoint A) (hB : AreDisjoint B) (h : ∀ i, (A i).graph = (B i).graph) :
    tuple A hA = tuple B hB :=
  Subtype.ext (Prod.ext rfl (funext h))

/-- A pointed map sends a tuple of arcs to the tuple of families whose graphs are the unions over
its fibres. -/
theorem gamma_tuple {A : Fin m → ArcFamily I r} {B : Fin m' → ArcFamily I r}
    (hA : AreDisjoint A) (hB : AreDisjoint B) (f : Fin (m + 1) → Fin (m' + 1))
    (h : ∀ j, (B j).graph = ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), (A β).graph) :
    (tuple A hA).gamma f = tuple B hB :=
  Subtype.ext (Prod.ext rfl (funext fun j => (h j).symm))

end ArcFamily

end CobordismGeneral.Rotation

end
