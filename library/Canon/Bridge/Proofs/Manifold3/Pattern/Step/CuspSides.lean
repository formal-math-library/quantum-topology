/-
The two sides of a lifted cusp component that the rim of a cut crosses.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCrossing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Strips
import Canon.Lemmas.Manifold3.Pattern.Step.Cuspidal

/-!
# A crossed cusp component

What a crossed lifted cusp component leaves in each region is compact, has no new side and at most
two lifted sides.  So going from region to region the same two sides cross: they are the only
sides of the component, cross the same surfaces, and an element that fixes one fixes the other.
The component is compact when the sides are free, and otherwise, as nothing fixes three faces,
the two sides have no common neighbour.

## Main results

* `Manifold3.Pattern.Stage.crossed_cusp`: the two sides.
* `Manifold3.Pattern.Stage.smul_partner`: they are fixed together.
* `Manifold3.Pattern.Stage.not_adj_of_not_isCompact`: no common neighbour.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

namespace Manifold3.Pattern

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {p : W → X} {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} {m : Marking X}
  {m' : Marking X'}

namespace Stage

variable (st : Stage m p G D)

/-- A place through a point of the lifted sides is the side there. -/
theorem place_eq_of_mem {q : F} {z : W} (hz : z ∈ st.place q) (hzs : p z ∈ m.sides) :
    st.place q = connectedComponentIn (p ⁻¹' m.sides) z := by
  obtain ⟨q', hq'⟩ := st.exists_side z hzs
  obtain rfl : q = q' := by_contra fun h => (st.disjoint_place _ _ h).notMem_of_mem_left hz
    (hq' ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) hzs)
  exact hq'

variable (c : Cut m m') (hp : IsUniversalCover p) [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X) (w₀ : W)
  {w : W}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [LocallyCompactSpace W] in
/-- The two ends of an arc of the rim in the cusps that meets the sides are sides of its cusp
component on its lifted surface, and are not adjacent. -/
theorem exists_ends {t : W}
    (ht : t ∈ p ⁻¹' (c.C.surface ∩ m.cusp)) {e : Piece (p w₀) c.C.surface}
    (hte : t ∈ hp.pieceSet w₀ e) (htP : t ∈ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hmeet : ¬ Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t)
      (p ⁻¹' m.sides)) :
    ∃ q q' : F, q ≠ q' ∧ ¬ D.Adj q q' ∧
      (st.place q ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) ∧
      (st.place q' ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) ∧
      (st.place q ∩ hp.pieceSet w₀ e).Nonempty ∧ (st.place q' ∩ hp.pieceSet w₀ e).Nonempty := by
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t with hZ
  have hZe : Z ⊆ hp.pieceSet w₀ e := c.C.subset_pieceSet_of_isPreconnected hp w₀
    isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (preimage_mono inter_subset_left))
    ⟨t, mem_connectedComponentIn ht, hte⟩
  have hZP : Z ⊆ connectedComponentIn (p ⁻¹' m.cusp) w := by
    rw [connectedComponentIn_eq htP]
    exact connectedComponentIn_mono t (preimage_mono inter_subset_right)
  have end' : ∀ a ∈ Z, p a ∈ m.sides → ∃ q, st.place q = connectedComponentIn (p ⁻¹' m.sides) a ∧
      (st.place q ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) ∧
      (st.place q ∩ hp.pieceSet w₀ e).Nonempty ∧ ¬ Disjoint (st.place q) (p ⁻¹' m.vertices) := by
    intro a ha has
    obtain ⟨q, hq⟩ := st.exists_side a has
    have haq : a ∈ st.place q := hq ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) has
    refine ⟨q, hq, ?_, ⟨a, haq, hZe ha⟩, not_disjoint_iff.2 ⟨a, haq, st.sides_traces
      ⟨has, c.rim_subset ⟨(hZe ha).1, c.cusp_subset (c.sides_subset has)⟩⟩⟩⟩
    rw [connectedComponentIn_eq (hZP ha)]
    exact st.place_subset_sides c haq has
  rcases c.span W p hp t ht with hd | ⟨a, b, hab, hne⟩
  · exact absurd (hd.mono_right (preimage_mono subset_union_left)) hmeet
  obtain ⟨q, hq, h₁, h₂, h₃⟩ := end' a (hab.ge (mem_insert a {b})).1 (hab.ge (mem_insert a {b})).2
  obtain ⟨q', hq', h₁', h₂', h₃'⟩ := end' b (hab.ge (mem_insert_of_mem a (mem_singleton b))).1
    (hab.ge (mem_insert_of_mem a (mem_singleton b))).2
  exact ⟨q, q', fun h => hne (by rw [← hq, h, hq']),
    fun h => (st.adj_vertices q q' h).elim h₃ h₃', h₁, h₁', h₂, h₂'⟩

include hX

omit [CompactSpace X] [LocallyCompactSpace W] in
/-- **The two sides of a crossed cusp component.**  They are not adjacent, cross the same lifted
surfaces, are the only sides of the component and meet the lifted surface in every region that
the component meets. -/
theorem crossed_cusp {u v : F} (hne : u ≠ v)
    (hu : st.place u ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hv : st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Piece (p w₀) c.C.surface} (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty) :
    ¬ D.Adj u v ∧ (st.place v ∩ hp.pieceSet w₀ e).Nonempty ∧
      (∀ q, st.place q ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w →
        q = u ∨ q = v) ∧
      ∀ x ∈ c.C.vertexSet hp w₀ (connectedComponentIn (p ⁻¹' m.cusp) w), ∀ q, q = u ∨ q = v →
        (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ x ∩ p ⁻¹' c.C.surface ∩
          st.place q).Nonempty := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hloc := IsSplitting.exists_nhds_loops_null hX
  set P := connectedComponentIn (p ⁻¹' m.cusp) w with hPdef
  obtain ⟨z, hzu, hze⟩ := hue
  have hzs : p z ∈ m.sides := (hu hzu).1
  have hzC : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := ⟨hze.1, c.sides_subset hzs⟩
  obtain ⟨a, b, hab, hnab, haP, hbP, hae, hbe⟩ := st.exists_ends c hp w₀ hzC hze (hu hzu).2
    (not_disjoint_iff.2 ⟨z, mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) hzC, hzs⟩)
  let A : Piece (p w₀) c.C.surfaceᶜ → Prop := fun x =>
    ∀ q, q = a ∨ q = b → (P ∩ c.C.region hp w₀ x ∩ p ⁻¹' c.C.surface ∩ st.place q).Nonempty
  have hregion : ∀ x, A x → ((∀ y ∈ P ∩ c.C.region hp w₀ x ∩ p ⁻¹' m.sides,
      y ∈ st.place a ∨ y ∈ st.place b) ∧
      ∀ y ∈ P ∩ c.C.region hp w₀ x ∩ p ⁻¹' c.C.surface,
        ¬ Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) y) (p ⁻¹' m.sides)) := by
    intro x hA
    obtain ⟨za, ⟨⟨hzaP, hzax⟩, hzaS⟩, hza⟩ := hA a (.inl rfl)
    obtain ⟨zb, ⟨⟨hzbP, hzbx⟩, -⟩, hzb⟩ := hA b (.inr rfl)
    obtain ⟨v₀, hv₀, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ x
    have hwc : p w ∈ m.cusp := by_contra fun h => by
      rw [hPdef, connectedComponentIn_eq_empty (F := p ⁻¹' m.cusp) h] at hzaP
      exact hzaP
    have h := (c.crossing W p hp v₀ w hv₀ hwc).2
    rw [hR, c.C.closure_pieceSet_compl hp w₀ x] at h
    obtain ⟨-, h₁, -, -, h₂⟩ := h ⟨za, ⟨⟨hzaP, hzax⟩, (haP hza).1⟩, hzaS⟩
    refine ⟨fun y hy => ?_, h₁⟩
    rw [st.place_eq_of_mem hza (haP hza).1, st.place_eq_of_mem hzb (hbP hzb).1]
    exact (h₂ za ⟨⟨hzaP, hzax⟩, (haP hza).1⟩ zb ⟨⟨hzbP, hzbx⟩, (hbP hzb).1⟩ y hy).resolve_left
      fun hmem => (st.disjoint_place a b hab).notMem_of_mem_left
        (st.place_eq_of_mem hza (haP hza).1 ▸ hmem) hzb
  have hbase : A (c.C.minus e) := fun q hq => by
    obtain ⟨y, hy, hye⟩ : (st.place q ∩ hp.pieceSet w₀ e).Nonempty := by
      rcases hq with rfl | rfl
      exacts [hae, hbe]
    have hyP : y ∈ P := by
      rcases hq with rfl | rfl
      exacts [(haP hy).2, (hbP hy).2]
    exact ⟨y, ⟨⟨hyP, c.C.pieceSet_subset_region hp w₀ (.inl rfl) hye⟩, hye.1⟩, hy⟩
  have step : ∀ x y, (c.C.graph (p w₀)).Adj x y → x ∈ c.C.vertexSet hp w₀ P →
      y ∈ c.C.vertexSet hp w₀ P → A x → A y := by
    intro x y hxy hxV hyV hA
    obtain ⟨d, hd⟩ : ∃ d, (c.C.minus d = x ∧ c.C.plus d = y) ∨
        (c.C.minus d = y ∧ c.C.plus d = x) :=
      ((c.C.graph_adj_iff hloc).1 hxy).elim (fun ⟨d, h⟩ => ⟨d, .inl h⟩) fun ⟨d, h⟩ => ⟨d, .inr h⟩
    obtain ⟨t, htP, htd⟩ := (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc
      isPreconnected_connectedComponentIn d).2
        (hd.elim (fun h => ⟨h.1 ▸ hxV, h.2 ▸ hyV⟩) fun h => ⟨h.1 ▸ hyV, h.2 ▸ hxV⟩)
    have hdx : c.C.minus d = x ∨ c.C.plus d = x := hd.elim (fun h => .inl h.1) fun h => .inr h.2
    have hdy : c.C.minus d = y ∨ c.C.plus d = y := hd.elim (fun h => .inr h.2) fun h => .inl h.1
    obtain ⟨htwo, hmeet⟩ := hregion x hA
    obtain ⟨q, q', hqq, -, hqP, hq'P, ⟨yq, hyq, hyqd⟩, ⟨yq', hyq', hyq'd⟩⟩ :=
      st.exists_ends c hp w₀ (t := t) ⟨htd.1, connectedComponentIn_subset (p ⁻¹' m.cusp) w htP⟩ htd htP
        (hmeet t ⟨⟨htP, c.C.pieceSet_subset_region hp w₀ hdx htd⟩, htd.1⟩)
    have ident : ∀ {r : F} {yr : W}, yr ∈ st.place r → yr ∈ hp.pieceSet w₀ d →
        st.place r ⊆ p ⁻¹' m.sides ∩ P → r = a ∨ r = b := fun {r yr} h₁ h₂ h₃ =>
      (htwo yr ⟨⟨(h₃ h₁).2, c.C.pieceSet_subset_region hp w₀ hdx h₂⟩, (h₃ h₁).1⟩).imp
        (fun h => by_contra fun hn => (st.disjoint_place _ _ hn).notMem_of_mem_left h₁ h)
        fun h => by_contra fun hn => (st.disjoint_place _ _ hn).notMem_of_mem_left h₁ h
    have hall : ∀ r, r = a ∨ r = b → (st.place r ∩ hp.pieceSet w₀ d).Nonempty := by
      rcases ident hyq hyqd hqP with rfl | rfl <;> rcases ident hyq' hyq'd hq'P with rfl | rfl
      · exact absurd rfl hqq
      · rintro r (rfl | rfl)
        exacts [⟨yq, hyq, hyqd⟩, ⟨yq', hyq', hyq'd⟩]
      · rintro r (rfl | rfl)
        exacts [⟨yq', hyq', hyq'd⟩, ⟨yq, hyq, hyqd⟩]
      · exact absurd rfl hqq
    intro r hr
    obtain ⟨yr, hyr, hyrd⟩ := hall r hr
    have hyrP : yr ∈ P := hr.elim (fun e => (haP (e ▸ hyr)).2) fun e => (hbP (e ▸ hyr)).2
    exact ⟨yr, ⟨⟨hyrP, c.C.pieceSet_subset_region hp w₀ hdy hyrd⟩, hyrd.1⟩, hyr⟩
  have hV : ∀ x ∈ c.C.vertexSet hp w₀ P, A x := by
    intro x hx
    have h₀ : c.C.minus e ∈ c.C.vertexSet hp w₀ P := by
      obtain ⟨y, ⟨⟨hyP, hye⟩, -⟩, -⟩ := hbase a (.inl rfl)
      exact ⟨y, hyP, hye⟩
    obtain ⟨W'⟩ := c.C.preconnected_induce_vertexSet hp w₀ hloc
      isPreconnected_connectedComponentIn ⟨c.C.minus e, h₀⟩ ⟨x, hx⟩
    suffices ∀ {s t : c.C.vertexSet hp w₀ P},
        ((c.C.graph (p w₀)).induce (c.C.vertexSet hp w₀ P)).Walk s t → A s.1 → A t.1 from
      this W' hbase
    intro s t q
    induction q with
    | nil => exact id
    | @cons s r _ h _ ih => exact fun hs => ih (step _ _ h s.2 r.2 hs)
  have honly : ∀ q, st.place q ⊆ p ⁻¹' m.sides ∩ P → q = a ∨ q = b := fun q hq => by
    obtain ⟨y, hy⟩ := st.place_nonempty q
    obtain ⟨x, hx⟩ := c.C.exists_mem_region hp w₀ y
    exact ((hregion x (hV x ⟨y, (hq hy).2, hx⟩)).1 y ⟨⟨(hq hy).2, hx⟩, (hq hy).1⟩).imp
      (fun h => by_contra fun hn => (st.disjoint_place _ _ hn).notMem_of_mem_left hy h)
      fun h => by_contra fun hn => (st.disjoint_place _ _ hn).notMem_of_mem_left hy h
  rcases honly u hu with rfl | rfl <;> rcases honly v hv with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨hnab, hbe, honly, fun x hx q hq => hV x hx q hq⟩
  · exact ⟨fun h => hnab h.symm, hae, fun q hq => (honly q hq).symm,
      fun x hx q hq => hV x hx q hq.symm⟩
  · exact absurd rfl hne

variable {u v : F} (hne : u ≠ v)
  (hu : st.place u ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
  (hv : st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
  {e : Piece (p w₀) c.C.surface} (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
include hne hu hv hue

omit [CompactSpace X] [LocallyCompactSpace W] in
/-- **An element that fixes one side of a crossed component fixes the other.** -/
theorem smul_partner {g : G} (hg : g • u = u) : g • v = v := by
  obtain ⟨-, -, honly, -⟩ := st.crossed_cusp c hp hX w₀ hne hu hv hue
  obtain ⟨z, hz⟩ := st.place_nonempty u
  have hgz : st.deck g • z ∈ st.place u := by
    have := smul_mem_smul_set (a := st.deck g) hz
    rwa [← st.place_smul, hg] at this
  have hwc : p w ∈ m.cusp := by_contra fun h => by
    have := (hu hz).2
    rw [connectedComponentIn_eq_empty (F := p ⁻¹' m.cusp) h] at this
    exact this
  have hP : st.deck g • connectedComponentIn (p ⁻¹' m.cusp) w =
      connectedComponentIn (p ⁻¹' m.cusp) w := by
    have := smul_mem_smul_set (a := st.deck g) (hu hz).2
    rw [deckTransformations.smul_connectedComponentIn (A := m.cusp) _ hwc] at this ⊢
    rw [connectedComponentIn_eq this, ← connectedComponentIn_eq (hu hgz).2]
  refine (honly (g • v) fun y hy => ?_).resolve_left fun h =>
    hne (smul_left_cancel g (hg.trans h.symm))
  rw [st.place_smul] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨show p (st.deck g • y') ∈ m.sides by
    rw [show p (st.deck g • y') = p y' from (st.deck g).2 y']; exact (hv hy').1,
    hP ▸ smul_mem_smul_set (hv hy').2⟩

/-- **A crossed component with a free side is compact.** -/
theorem isCompact_of_free (hfree : ∀ g : G, g • u = u → g = 1) :
    IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w) := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  obtain ⟨-, -, -, hmeet⟩ := st.crossed_cusp c hp hX w₀ hne hu hv hue
  set P := connectedComponentIn (p ⁻¹' m.cusp) w with hPdef
  have hcu : IsCompact (st.place u) := by
    obtain ⟨K, hK, hmem⟩ := st.exists_isCompact_place hp c.isClosed_sides u
    refine hK.of_isClosed_subset (st.isClosed_place hp c.isClosed_sides u) fun y hy => ?_
    obtain ⟨g, hg, hgy⟩ := hmem y hy
    rwa [hfree g hg, map_one, one_smul] at hgy
  have hfin : (c.C.vertexSet hp w₀ P).Finite :=
    (c.C.finite_vertexSet_of_isCompact hp w₀ hcu).subset fun x hx =>
      let ⟨y, ⟨⟨_, hyx⟩, _⟩, hyu⟩ := hmeet x hx u (.inl rfl)
      ⟨y, hyu, hyx⟩
  have heq : P = ⋃ x ∈ c.C.vertexSet hp w₀ P, P ∩ c.C.region hp w₀ x := by
    refine subset_antisymm (fun y hy => ?_) (iUnion₂_subset fun x _ => inter_subset_left)
    obtain ⟨x, hx⟩ := c.C.exists_mem_region hp w₀ y
    exact mem_iUnion₂.2 ⟨x, ⟨y, hy, hx⟩, hy, hx⟩
  rw [heq]
  refine hfin.isCompact_biUnion fun x hx => ?_
  obtain ⟨y, ⟨⟨hyP, hyx⟩, hyS⟩, hyu⟩ := hmeet x hx u (.inl rfl)
  obtain ⟨v₀, hv₀, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ x
  have hwc : p w ∈ m.cusp := by_contra fun h => by
    rw [hPdef, connectedComponentIn_eq_empty (F := p ⁻¹' m.cusp) h] at hyP
    exact hyP
  have h := (c.crossing W p hp v₀ w hv₀ hwc).2
  rw [hR, c.C.closure_pieceSet_compl hp w₀ x] at h
  exact (h ⟨y, ⟨⟨hyP, hyx⟩, (hu hyu).1⟩, hyS⟩).1

/-- **A crossed component that is not compact has no common neighbour of its sides**: an element
would fix three faces. -/
theorem not_adj_of_not_isCompact (hP : ¬ IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w)) {q : F}
    (huq : D.Adj u q) : ¬ D.Adj v q := by
  intro hvq
  obtain ⟨hnadj, -, -, -⟩ := st.crossed_cusp c hp hX w₀ hne hu hv hue
  obtain ⟨g, hgu, hg⟩ : ∃ g : G, g • u = u ∧ g ≠ 1 := by
    by_contra h
    push Not at h
    exact hP (st.isCompact_of_free c hp hX w₀ hne hu hv hue h)
  have hgv := st.smul_partner c hp hX w₀ hne hu hv hue hgu
  set M := D.neighborSet u ∩ D.neighborSet v
  have hM : M.Finite :=
    TreeOfPieces.finite_common_neighbours st.isSurfacePattern hne hnadj
  have hpow : ∀ k : ℕ, g ^ k • u = u ∧ g ^ k • v = v := fun k =>
    ⟨show g ^ k ∈ MulAction.stabilizer G u from pow_mem hgu k,
      show g ^ k ∈ MulAction.stabilizer G v from pow_mem hgv k⟩
  obtain ⟨i, -, j, -, hij, heq⟩ := (Set.infinite_univ (α := ℕ)).exists_ne_map_eq_of_mapsTo
    (f := fun k : ℕ => g ^ k • q) (fun k _ => show g ^ k • q ∈ M from
      ⟨(hpow k).1 ▸ st.isSurfacePattern.invariant (g ^ k) huq,
        (hpow k).2 ▸ st.isSurfacePattern.invariant (g ^ k) hvq⟩) hM
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hfix : g ^ (j - i) • q = q := smul_left_cancel (g ^ i) (by
    rw [← mul_smul, pow_mul_pow_sub g hlt.le]
    exact heq.symm)
  rcases st.fixed_le_two (g ^ (j - i))
    (fun h => hg (st.torsionFree g _ (Nat.sub_ne_zero_of_lt hlt) h)) u v q
    (hpow _).1 (hpow _).2 hfix with h | h | h
  exacts [hne h, huq.ne h, hvq.ne h]

end Stage

end Manifold3.Pattern

end
