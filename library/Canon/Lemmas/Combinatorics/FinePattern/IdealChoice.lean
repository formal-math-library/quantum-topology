/-
An invariant choice of ideal vertices in every triangle of a region.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Canon.Lemmas.Combinatorics.FinePattern.RegionSymmetry
import Canon.Lemmas.Combinatorics.FinePattern.Trace
import Mathlib.Data.Fintype.EquivFin

/-!
# One ideal vertex in each triangle

The colours of a region are invariant and injective on triangles, so an order of the sets of
colours singles out one of the edges of a triangle, among those outside a given invariant class,
say of boundary and trace edges.  The inner edges along them form an invariant sparse set: the
four faces of such an ideal vertex are inside the triangle and inside one of its free edges.

## Main results

* `FinePattern.Region.exists_sparse`: the choice.
* `FinePattern.Region.exists_free_edge`: a finest triangle has an edge off boundary and traces.
* `FinePattern.Region.exists_sparse_free`: an ideal vertex along such an edge in each triangle.
-/

universe u w z

namespace FinePattern

namespace Region

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {π : Type z} [Group π] {ι : Type} (R : Region.{u, w, z} π ι)

/-- **A sparse invariant set of inner edges, one in each triangle along an edge outside a given
invariant class.** -/
theorem exists_sparse (Bad : Finset R.fineRegion.Vert → Prop)
    (hBad : ∀ g s, Bad (s.image (R.fineRegion.act g)) → Bad s) :
    ∃ E : Set (Sym2 R.Face), IsSparse E ∧ (∀ g : π, ∀ e ∈ E, e.map (R.faceHom g) ∈ E) ∧
      ∀ t ∈ R.fineRegion.faces, t.card = 3 → (∃ a ∈ t, ∃ c ∈ t, a ≠ c ∧ ¬ Bad {a, c}) →
        ∃ (p q : R.Face) (a c : R.fineRegion.Vert), s(p, q) ∈ E ∧ p.1 = .inner t a ∧
          q.1 = .inner t c ∧ a ≠ c ∧ ¬ Bad {a, c} := by
  classical
  have := Fintype.ofFinite R.fineRegion.Colour
  let key : Finset R.fineRegion.Vert → ℕ := fun e =>
    (Fintype.equivFin (Finset R.fineRegion.Colour) (e.image R.fineRegion.colour)).val
  have hinj : ∀ t ∈ R.fineRegion.faces, ∀ e ⊆ t, ∀ e' ⊆ t, key e = key e' → e = e' :=
    fun t ht e he e' he' h => by
      have h' : e.image R.fineRegion.colour = e'.image R.fineRegion.colour :=
        (Fintype.equivFin _).injective (Fin.ext h)
      have sub : ∀ {e e' : Finset R.fineRegion.Vert}, e ⊆ t → e' ⊆ t →
          e.image R.fineRegion.colour = e'.image R.fineRegion.colour → e ⊆ e' :=
        fun he he' h x hx => by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem _ hx)
          exact R.fineRegion.colour_injOn t ht (he' hy) (he hx) hyx ▸ hy
      exact (sub he he' h').antisymm (sub he' he h'.symm)
  have hact : ∀ g (e : Finset R.fineRegion.Vert), key (e.image (R.fineRegion.act g)) = key e :=
    fun g e => by
      simp only [key, Finset.image_image]
      rw [Finset.image_congr fun x _ => show (R.fineRegion.colour ∘ R.fineRegion.act g) x =
        R.fineRegion.colour x from R.fineRegion.colour_act g x]
  let Good : Finset R.fineRegion.Vert → R.fineRegion.Vert → R.fineRegion.Vert → Prop :=
    fun t a c => ¬ Bad {a, c} ∧
      ∀ a' ∈ t, ∀ c' ∈ t, a' ≠ c' → ¬ Bad {a', c'} → key {a, c} ≤ key {a', c'}
  refine ⟨{e | ∃ (p q : R.Face) (t : Finset R.fineRegion.Vert) (a c : R.fineRegion.Vert),
    e = s(p, q) ∧ p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c ∧ Good t a c}, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro e ⟨p, q, t, a, c, he, hp, hq, hac, -⟩
    exact ⟨p, q, t, a, c, he, hp, hq, hac⟩
  · intro p q r hq hr
    -- each end of a chosen edge determines the other
    have ends : ∀ {p q : R.Face}, (∃ (p' q' : R.Face) (t : Finset R.fineRegion.Vert)
        (a c : R.fineRegion.Vert), s(p, q) = s(p', q') ∧ p'.1 = .inner t a ∧ q'.1 = .inner t c ∧
          a ≠ c ∧ Good t a c) →
        ∃ t a c, p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c ∧ Good t a c := by
      rintro p q ⟨p', q', t, a, c, he, hp, hq, hac, hgood⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t, a, c, hp, hq, hac, hgood⟩
      · refine ⟨t, c, a, hq, hp, hac.symm, ?_⟩
        rwa [show Good t c a = Good t a c by simp only [Good, Finset.pair_comm c a]]
    obtain ⟨t, a, c, hp, hqc, hac, h₁⟩ := ends hq
    obtain ⟨t', a', d, hp', hrd, had, h₂⟩ := ends hr
    obtain ⟨rfl, rfl⟩ : t = t' ∧ a = a' := by simpa using hp.symm.trans hp'
    obtain ⟨ht, -, hat⟩ : Node.IsValid R.fineRegion.faces (.inner t a) := hp ▸ p.2
    obtain ⟨-, -, hct⟩ : Node.IsValid R.fineRegion.faces (.inner t c) := hqc ▸ q.2
    obtain ⟨-, -, hdt⟩ : Node.IsValid R.fineRegion.faces (.inner t d) := hrd ▸ r.2
    have he := hinj t ht _ (by simp [Finset.insert_subset_iff, hat, hct]) _
      (by simp [Finset.insert_subset_iff, hat, hdt])
      (le_antisymm (h₁.2 a hat d hdt had h₂.1) (h₂.2 a hat c hct hac h₁.1))
    have hcd : c = d := by
      have : c ∈ ({a, d} : Finset R.fineRegion.Vert) := he ▸ by simp
      simpa [hac.symm] using this
    exact Subtype.ext (by rw [hqc, hrd, hcd])
  · rintro g _ ⟨p, q, t, a, c, rfl, hp, hq, hac, hgood⟩
    refine ⟨_, _, t.image (R.fineRegion.act g), R.fineRegion.act g a, R.fineRegion.act g c,
      Sym2.map_mk .., by rw [faceHom, coe_fineHom_apply, hp]; rfl,
      by rw [faceHom, coe_fineHom_apply, hq]; rfl, fun h => hac ((Equiv.injective _) h), ?_, ?_⟩
    · rw [← Finset.image_singleton, ← Finset.image_insert]
      exact fun h => hgood.1 (hBad g _ h)
    · intro a' ha' c' hc' hne hb
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.1 hc'
      have hpair : ∀ x y, ({R.fineRegion.act g x, R.fineRegion.act g y} : Finset _) =
          ({x, y} : Finset R.fineRegion.Vert).image (R.fineRegion.act g) := fun x y => by simp
      rw [hpair, hpair, hact, hact]
      refine hgood.2 a₁ ha₁ c₁ hc₁ (fun h => hne (h ▸ rfl)) fun h => hb ?_
      rw [hpair]
      by_contra hb'
      refine hb' (hBad g⁻¹ _ ?_)
      rwa [Finset.image_image, map_inv, show (⇑(R.fineRegion.act g)⁻¹ ∘ ⇑(R.fineRegion.act g)) = id
        from funext fun x => Equiv.symm_apply_apply _ _, Finset.image_id]
  · intro t ht h3 hfree
    obtain ⟨⟨a, c⟩, hmem, hmin⟩ := ((t ×ˢ t).filter fun x : _ × _ =>
      x.1 ≠ x.2 ∧ ¬ Bad {x.1, x.2}).exists_min_image (fun x => key {x.1, x.2}) (by
        obtain ⟨a, ha, c, hc, h⟩ := hfree
        exact ⟨(a, c), by simp [ha, hc, h]⟩)
    simp only [Finset.mem_filter, Finset.mem_product] at hmem hmin
    obtain ⟨⟨hat, hct⟩, hac, hb⟩ := hmem
    let p : R.Face := ⟨.inner t a, ht, h3, hat⟩
    let q : R.Face := ⟨.inner t c, ht, h3, hct⟩
    exact ⟨p, q, a, c, ⟨p, q, t, a, c, rfl, rfl, rfl, hac, hb, fun a' ha' c' hc' hne hb' =>
      hmin (a', c') ⟨⟨ha', hc'⟩, hne, hb'⟩⟩, rfl, rfl, hac, hb⟩

/-- An edge of the finest complex on its boundary or on a trace. -/
def IsMarkedEdge (e : Finset R.fineRegion.Vert) : Prop :=
  (∃ x, e = {R.fineRegion.bd x, R.fineRegion.bd (R.fineRegion.next x)}) ∨
    ∃ i, e ∈ R.fineRegion.traceEdges i

/-- Invariant traces stay invariant in the subdivision. -/
theorem traceEdges_subdivide_image
    (hinv : ∀ g i, ∀ e ∈ R.traceEdges i, e.image (R.act g) ∈ R.traceEdges i) :
    ∀ g i, ∀ e ∈ R.subdivide.traceEdges i,
      e.image (R.subdivide.act g) ∈ R.subdivide.traceEdges i := by
  have hset : ∀ g i, ∀ x ∈ R.traceSet i, R.fineAct g x ∈ R.traceSet i := fun g i x hx =>
    hx.imp (fun ⟨a, ha, e, he, hae⟩ => ⟨R.act g a, (congrArg (Node.map (R.act g)) ha :), _,
      hinv g i e he, Finset.mem_image_of_mem _ hae⟩)
      fun ⟨e, he, hxe⟩ => ⟨_, hinv g i e he, (congrArg (Node.map (R.act g)) hxe :)⟩
  intro g i e he
  obtain ⟨a, ha, c, hc, hac, rfl⟩ := he
  exact ⟨R.fineAct g a, hset g i a ha, R.fineAct g c, hset g i c hc,
    (fineHom R.act R.act_mem g).map_adj_iff.2 hac,
    (Finset.image_insert _ _ _).trans (congrArg _ (Finset.image_singleton _ _))⟩

/-- **A finest triangle has an edge off boundary and traces**, for one family of traces. -/
theorem exists_free_edge [Subsingleton ι] {t : Finset R.fineRegion.Vert}
    (ht : t ∈ R.fineRegion.faces) (h3 : t.card = 3) :
    ∃ a ∈ t, ∃ c ∈ t, a ≠ c ∧ ¬ R.IsMarkedEdge {a, c} := by
  classical
  obtain ⟨a, c, d, hac, had, hcd, rfl⟩ := Finset.card_eq_three.1 h3
  have hadj : ∀ x ∈ ({a, c, d} : Finset R.fineRegion.Vert),
      ∀ y ∈ ({a, c, d} : Finset R.fineRegion.Vert), x ≠ y → R.subdivide.graph.Adj x y :=
    fun x hx y hy hne => ht.2 hx hy hne
  have h₁ := hadj a (by simp) c (by simp) hac
  have h₂ := hadj c (by simp) d (by simp) hcd
  have h₃ := hadj a (by simp) d (by simp) had
  by_contra hall
  push Not at hall
  have m₁ := hall a (by simp) c (by simp) hac
  have m₂ := hall c (by simp) d (by simp) hcd
  have m₃ := hall a (by simp) d (by simp) had
  -- the ends of a marked edge
  have bd : ∀ {x y}, (∃ z, ({x, y} : Finset R.fineRegion.Vert) =
      {R.fineRegion.bd z, R.fineRegion.bd (R.fineRegion.next z)}) →
      x ∈ Set.range R.fineRegion.bd ∧ y ∈ Set.range R.fineRegion.bd := fun {x y} ⟨z, hz⟩ => by
    have hx : x ∈ ({R.fineRegion.bd z, R.fineRegion.bd (R.fineRegion.next z)} : Finset _) :=
      hz ▸ by simp
    have hy : y ∈ ({R.fineRegion.bd z, R.fineRegion.bd (R.fineRegion.next z)} : Finset _) :=
      hz ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    exact ⟨hx.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩,
      hy.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩⟩
  have tr : ∀ {x y}, (∃ i, ({x, y} : Finset R.fineRegion.Vert) ∈ R.fineRegion.traceEdges i) →
      ∀ i, x ∈ R.subdivide.traceSet i ∧ y ∈ R.subdivide.traceSet i :=
    fun {x y} ⟨j, u, hu, v, hv, _, huv⟩ i => by
      obtain rfl := Subsingleton.elim i j
      exact ⟨(Finset.mem_insert.1 (huv ▸ Finset.mem_insert_self x _ : x ∈ _)).elim (· ▸ hu)
          fun h => Finset.mem_singleton.1 h ▸ hv,
        (Finset.mem_insert.1
          (huv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y) : y ∈ _)).elim (· ▸ hu)
          fun h => Finset.mem_singleton.1 h ▸ hv⟩
  have hB : ∀ {x y z}, R.subdivide.graph.Adj x y → R.subdivide.graph.Adj y z →
      R.subdivide.graph.Adj x z → x ∈ Set.range R.fineRegion.bd →
      y ∈ Set.range R.fineRegion.bd → z ∈ Set.range R.fineRegion.bd → False := by
    rintro _ _ _ hxy hyz hxz ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
    have hI := isInducedBoundary_fine R.subdivide.isBoundary
    have hne : x ≠ z := fun e => hxz.ne (e ▸ rfl)
    rcases (hI.adj_iff x y).1 hxy with rfl | rfl <;> rcases (hI.adj_iff _ z).1 hyz with h | h
    · subst h
      rcases (hI.adj_iff x _).1 hxz with h | h
      · exact hI.apply_ne _ ((doublePerm R.subdivide.next).injective h)
      · exact hI.apply_apply_apply_ne x h.symm
    · exact hne ((doublePerm R.subdivide.next).injective h)
    · exact hne h.symm
    · subst h
      rcases (hI.adj_iff _ z).1 hxz with h | h
      · exact hI.apply_apply_apply_ne z h.symm
      · exact hI.apply_ne _ ((doublePerm R.subdivide.next).injective h)
  -- two marks of one kind put all three vertices in its set
  rcases m₁ with b₁ | s₁ <;> rcases m₂ with b₂ | s₂ <;> rcases m₃ with b₃ | s₃
  all_goals first
    | exact hB h₁ h₂ h₃ (bd b₁).1 (bd b₁).2 (bd b₂).2
    | exact hB h₁ h₂ h₃ (bd b₁).1 (bd b₁).2 (bd b₃).2
    | exact hB h₁ h₂ h₃ (bd b₃).1 (bd b₂).1 (bd b₂).2
    | exact traceVertices_triangleFree (tr s₁ s₁.choose).1 (tr s₁ s₁.choose).2
        (tr s₂ s₁.choose).2 h₁ h₂ h₃
    | exact traceVertices_triangleFree (tr s₁ s₁.choose).1 (tr s₁ s₁.choose).2
        (tr s₃ s₁.choose).2 h₁ h₂ h₃
    | exact traceVertices_triangleFree (tr s₃ s₂.choose).1 (tr s₂ s₂.choose).1
        (tr s₂ s₂.choose).2 h₁ h₂ h₃

/-- **An invariant sparse set with one edge off boundary and traces in each triangle.** -/
theorem exists_sparse_free [Subsingleton ι]
    (hinv : ∀ g i, ∀ e ∈ R.traceEdges i, e.image (R.act g) ∈ R.traceEdges i) :
    ∃ E : Set (Sym2 R.Face), IsSparse E ∧ (∀ g : π, ∀ e ∈ E, e.map (R.faceHom g) ∈ E) ∧
      ∀ t ∈ R.fineRegion.faces, t.card = 3 →
        ∃ (p q : R.Face) (a c : R.fineRegion.Vert), s(p, q) ∈ E ∧ p.1 = .inner t a ∧
          q.1 = .inner t c ∧ a ≠ c ∧ ¬ R.IsMarkedEdge {a, c} := by
  have fwd : ∀ g e, R.IsMarkedEdge e → R.IsMarkedEdge (e.image (R.fineRegion.act g)) := by
    rintro g e (⟨x, rfl⟩ | ⟨i, hi⟩)
    · refine .inl ⟨R.fineRegion.actPos g x, ?_⟩
      rw [← R.fineRegion.actPos_next, R.fineRegion.bd_actPos, R.fineRegion.bd_actPos,
        Finset.image_insert, Finset.image_singleton]
    · exact .inr ⟨i, R.subdivide.traceEdges_subdivide_image (R.traceEdges_subdivide_image hinv)
        g i e hi⟩
  obtain ⟨E, h₁, h₂, h₃⟩ := R.exists_sparse R.IsMarkedEdge fun g e h => by
    have h' := fwd g⁻¹ _ h
    rwa [Finset.image_image, map_inv,
      show (⇑(R.fineRegion.act g)⁻¹ ∘ ⇑(R.fineRegion.act g)) = id from
        funext fun x => Equiv.symm_apply_apply _ _, Finset.image_id] at h'
  exact ⟨E, h₁, h₂, fun t ht h3 => h₃ t ht h3 (R.exists_free_edge ht h3)⟩

end Region

end FinePattern
