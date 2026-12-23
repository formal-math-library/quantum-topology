/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.VertexLast
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MoveHomeomorph
import Canon.Lemmas.DefectTQFT.Pachner.ExchangeModel

/-!
# Patterns of moves and chains of moves

The pattern of a move is the set of places of the new face among its five vertices in their
order.  A chain of moves inside the star of one face, on that face, its partners and one new last
vertex, is followed through what it keeps: the faces, points, orders, degrees and signs off the
star and the value.

## Main definitions

* `DefectTQFT.NamedTriangulation.SortedOn`: names given in their order.
* `DefectTQFT.KeepsPattern`: moves of one pattern keep a quantity.
* `DefectTQFT.IsRenumberingInvariant`: congruence and homeomorphisms keep a quantity.
* `DefectTQFT.Reached`: what a chain of moves in one star keeps.

## Main results

* `DefectTQFT.NamedTriangulation.IsExchangeOf.symm_of_last`: exchanges read backwards.
* `DefectTQFT.KeepsPattern.compl`: the pattern of the move read backwards.
* `DefectTQFT.Reached.exchange`: one more move of a chain.
-/

open Finset Function
open DefectTQFT.Away (Agree InFaces transfer)
open Canon.Stellar (push)
open StateSum (IsFlatOn)

noncomputable section

namespace DefectTQFT

namespace NamedTriangulation

variable {W : Type} [TopologicalSpace W] {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ}

/-- The names `e 0`, `e 1`, ... are numbered in this order. -/
def SortedOn {n : ℕ} (p : NamedTriangulation W ℕ) (e : Fin n ↪ ℕ) : Prop :=
  ∀ i j a b, p.name i = e a → p.name j = e b → a < b → i < j

/-- Some of sorted names are sorted. -/
theorem SortedOn.comp {m n : ℕ} {e : Fin n ↪ ℕ} (h : p.SortedOn e) {f : Fin m ↪ Fin n}
    (hf : StrictMono f) : p.SortedOn (f.trans e) :=
  fun i j a b hi hj hab => h i j (f a) (f b) hi hj (hf hab)

/-- An exchange whose new vertex, if any, is the last of the names keeps them sorted. -/
theorem IsExchangeOf.sortedOn {n : ℕ} (h : p.IsExchangeOf q A Q) {e : Fin (n + 1) ↪ ℕ}
    (hs : p.SortedOn e) (hQ : Q = {e (Fin.last n)} ∨ 2 ≤ Q.card) : q.SortedOn e := by
  intro i' j' a b hi hj hab
  have hnew : ∀ (l : Fin q.T.numVertices) c, q.name l = e c → (¬∃ k, p.name k = e c) →
      c = Fin.last n := fun l c hl hc => by
    have hQ' := h.eq_singleton_of_new ⟨l, hl⟩ hc
    rcases hQ with hQ | hQ
    · exact e.injective (singleton_injective (hQ'.symm.trans hQ))
    · rw [hQ', card_singleton] at hQ
      omega
  by_cases ha : ∃ k, p.name k = e a
  · obtain ⟨k, hk⟩ := ha
    by_cases hb : ∃ l, p.name l = e b
    · obtain ⟨l, hl⟩ := hb
      exact h.lt_of_lt k l i' j' (hk.trans hi.symm) (hl.trans hj.symm) (hs k l a b hk hl hab)
    · exact h.lt_of_new k i' j' (hk.trans hi.symm) fun l hl => hb ⟨l, hl.trans hj⟩
  · exact absurd (hnew i' a hi ha ▸ hab) (Fin.le_last b).not_gt

/-- An exchange keeps a vertex last when it is the new one or there is none. -/
theorem IsExchangeOf.forall_not_before (h : p.IsExchangeOf q A Q) {x : ℕ}
    (hx : ∀ y, ¬p.Before x y) (hQ : Q = {x} ∨ 2 ≤ Q.card) (y : ℕ) : ¬q.Before x y := by
  intro hlt
  obtain ⟨i, j, hi, hj, hij⟩ := id hlt
  rcases (h.before_iff ⟨i, hi⟩ ⟨j, hj⟩).1 hlt with hp | ⟨hxp, hyp⟩
  · exact hx y hp
  · have hQ' := h.eq_singleton_of_new ⟨j, hj⟩ hyp
    rcases hQ with hQ | hQ
    · exact hyp (singleton_injective (hQ'.symm.trans hQ) ▸ hxp)
    · rw [hQ', card_singleton] at hQ
      omega

/-- Triangulations with the same faces are homeomorphic through the coordinates at the names. -/
theorem exists_homeomorph_coord_eq [T2Space W] (hf : q.faces = p.faces) :
    ∃ Φ : p.T.complex.stdRealization ≃ₜ q.T.complex.stdRealization,
      ∀ z, q.coord (Φ z) = p.coord z := by
  choose f hf' using fun z => q.exists_coord_eq (hf.symm ▸ p.inFaces_coord z)
  choose g hg using fun z => p.exists_coord_eq (hf ▸ q.inFaces_coord z)
  have hemb : Topology.IsEmbedding q.coord :=
    (q.continuous_coord.isClosedEmbedding q.coord_injective).isEmbedding
  have hfc : Continuous f := hemb.continuous_iff.2 <| by
    show Continuous fun z => q.coord (f z)
    simp only [hf']
    exact p.continuous_coord
  have hfb : Bijective f :=
    ⟨fun z z' e => p.coord_injective (by rw [← hf', e, hf']),
      fun z => ⟨g z, q.coord_injective (by rw [hf', hg])⟩⟩
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb), hf'⟩

/-- **An exchange read backwards**, when a vertex that left was the last one. -/
theorem IsExchangeOf.symm_of_last (h : p.IsExchangeOf q A Q)
    (hlast : A.card = 1 → ∀ x ∈ A, ∀ y, ¬p.Before x y) : q.IsExchangeOf p Q A := by
  classical
  have hK := p.isFiniteComplex_faces
  have hexq : Pachner.IsExchange q.faces Q A := h.faces_eq ▸ h.exchange.symm hK
  refine ⟨hexq, ?_, fun z => ?_, fun i' j' i j hi hj => h.lt_of_lt_left i' j' i j hi hj,
    fun i' i j hi hj => ?_⟩
  · rw [h.faces_eq]
    exact (h.exchange.exchange_exchange hK).symm
  · obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (q.T.toHomeomorph z)
    obtain ⟨z', hz', hT⟩ := h.apply_transfer w
    obtain rfl := q.T.toHomeomorph.injective (hT.trans hw)
    exact ⟨w, by rw [hz', Away.transfer_transfer h.exchange hK (p.inFaces_coord w)], hw⟩
  · have hp : {p.name j} ∈ p.faces := singleton_mem_faces_iff.2 ⟨j, rfl⟩
    have hq : {p.name j} ∉ q.faces := fun hm =>
      (singleton_mem_faces_iff.1 hm).elim fun j' hj' => hj j' hj'
    rw [h.faces_eq] at hq
    have hA : A = {p.name j} := by
      refine (Finset.subset_singleton_iff.1 (by_contra fun hA => hq ⟨hA, Or.inl hp⟩)).resolve_left ?_
      exact h.exchange.nonempty_left.ne_empty
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact hlt
    · exact absurd hi (hj i')
    · exact absurd ((p.before_iff j i).2 hlt)
        (hlast (by rw [hA, Finset.card_singleton]) _ (hA ▸ Finset.mem_singleton_self _) _)

/-- The open star before a move is carried to the open star after it. -/
theorem IsExchangeOf.notMem_of_star {B : Set W} (h : p.IsExchangeOf q A Q)
    (hB : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ B) (z : q.T.complex.stdRealization)
    (hz : ∀ b ∈ Q, q.coord z b ≠ 0) : q.T.toHomeomorph z ∉ B := by
  classical
  obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (q.T.toHomeomorph z)
  obtain ⟨z', hz', hT⟩ := h.apply_transfer w
  obtain rfl := q.T.toHomeomorph.injective (hT.trans hw)
  rw [← hw]
  refine hB w fun a ha h0 => ?_
  obtain ⟨s, -, hnn, -, -⟩ := p.inFaces_coord w
  have hA0 : A.inf' h.exchange.nonempty_left (p.coord w) = 0 :=
    le_antisymm (h0 ▸ Finset.inf'_le _ ha) (Finset.le_inf' _ _ fun b _ => hnn b)
  have hzc : q.coord z' = p.coord w := hz'.trans (funext fun b => by simp [transfer, hA0])
  obtain ⟨b, hb, hb0⟩ :=
    Away.exists_eq_zero_right h.exchange p.isFiniteComplex_faces (p.inFaces_coord w)
  exact hz b hb (hzc ▸ hb0)

/-- Admissible exchanges read backwards are admissible. -/
theorem IsExchangeOf.isAdmissible_symm {n : ℕ} (h : p.IsExchangeOf q A Q)
    (hadm : Pachner.IsAdmissible (some n) p.faces A Q) :
    Pachner.IsAdmissible (some n) q.faces Q A := fun d hd =>
  ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
    ((h.exchange.union_mem_exchange_iff_of_disjoint p.isFiniteComplex_faces h2 h1).1
      (h.faces_eq ▸ hm))⟩

end NamedTriangulation

open NamedTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {G : Type*} [Group G] {α : Sort*}

/-- **The moves of one pattern keep the quantity**: those whose new face takes the places in `P`
among the five vertices, a single vertex that leaves being the last. -/
def KeepsPattern (o : Manifold.Orientation I W)
    (v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α) (P : Finset (Fin 5)) : Prop :=
  ∀ (p q : NamedTriangulation W ℕ) (A Q : Finset ℕ) (e : Fin 5 ↪ ℕ)
    (ε : p.T.Simplex (2 + 1) → ℤˣ) (ε' : q.T.Simplex (2 + 1) → ℤˣ) (D D' : ℕ → ℕ → G),
    p.IsExchangeOf q A Q → Pachner.IsAdmissible (some (2 + 2)) p.faces A Q →
    A ∪ Q = univ.map e → P.map e = Q → p.SortedOn e → q.SortedOn e →
    (A.card = 1 → ∀ x ∈ A, ∀ y, ¬p.Before x y) →
    (∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ I.boundary W) →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    Manifold.IsFundamentalCycle o (q.T.signedChain ε') →
    Agree A Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')) →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) → (∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ)) →
    (∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) →
    v q.T ε' (q.degrees D') = v p.T ε (p.degrees D)

/-- A quantity is **invariant under renumbering** when it depends on the order only on the edges
and is kept by homeomorphisms that fix the boundary and keep the orientation. -/
structure IsRenumberingInvariant (o : Manifold.Orientation I W)
    (v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α) : Prop where
  /-- Numberings with one order on the edges. -/
  congr : ∀ (p q : NamedTriangulation W ℕ) (ε : p.T.Simplex (2 + 1) → ℤˣ)
    (η : q.T.Simplex (2 + 1) → ℤˣ) (D D' : ℕ → ℕ → G), q.faces = p.faces →
    NamedTriangulation.Coincide p q →
    (∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y) →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    Manifold.IsFundamentalCycle o (q.T.signedChain η) →
    push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η) →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) → (∀ x y, {x, y} ∈ p.faces → D' x y = D x y) →
    v q.T η (q.degrees D') = v p.T ε (p.degrees D)
  /-- Homeomorphisms that fix the boundary and keep the orientation. -/
  homeo : ∀ (T : TriangulationB W) (e : W ≃ₜ W) (ε : T.Simplex (2 + 1) → ℤˣ)
    (h : Fin T.numVertices → Fin T.numVertices → G),
    (∀ x ∈ I.boundary W, e x = x) →
    Manifold.IsFundamentalCycle o (T.signedChain ε) →
    Manifold.IsFundamentalCycle o
      ((TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).signedChain ε) →
    v (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) ε h = v T ε h

variable {o : Manifold.Orientation I W} {v : ∀ T : TriangulationB W,
  (T.Simplex (2 + 1) → ℤˣ) → (Fin T.numVertices → Fin T.numVertices → G) → α}

/-- **The pattern of the move read backwards.** -/
theorem KeepsPattern.compl {P : Finset (Fin 5)} (h : KeepsPattern o v Pᶜ) (hP : P.card ≠ 1) :
    KeepsPattern o v P := by
  intro p q A Q e ε ε' D D' hex hadm hAQ hPQ hsp hsq hlast hbd hε hε' hag hD hD' hage
  have hQ : Q.card ≠ 1 := by rwa [← hPQ, card_map]
  refine (h q p Q A e ε' ε D' D (hex.symm_of_last hlast) (hex.isAdmissible_symm hadm)
    (by rw [union_comm, hAQ]) ?_ hsq hsp (fun h1 => absurd h1 hQ)
    (fun z => hex.notMem_of_star hbd z) hε' hε (fun g h1 h2 => (hag g h2 h1).symm) hD' hD
    fun a b h1 h2 => (hage a b h2 h1).symm).symm
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    refine (mem_union.1 (hAQ.symm ▸ mem_map_of_mem e (mem_univ i))).resolve_right fun hQ' => ?_
    rw [← hPQ, mem_map'] at hQ'
    exact mem_compl.1 hi hQ'
  · intro hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 (hAQ ▸ mem_union_left Q hx)
    refine mem_map_of_mem e (mem_compl.2 fun hi => ?_)
    exact disjoint_left.1 hex.exchange.disjoint hx (hPQ ▸ mem_map_of_mem e hi)

/-- **What a chain of moves in a star keeps**: `B` is the part off the star, `u` lists the
vertices of the star and a last new one. -/
structure Reached {n : ℕ} (o : Manifold.Orientation I W)
    (v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α)
    (B : Set (Finset ℕ)) (u : Fin (n + 1) ↪ ℕ) (p : NamedTriangulation W ℕ)
    (ε : p.T.Simplex (2 + 1) → ℤˣ) (D : ℕ → ℕ → G) (p' : NamedTriangulation W ℕ)
    (ε' : p'.T.Simplex (2 + 1) → ℤˣ) (D' : ℕ → ℕ → G) : Prop where
  /-- The part off the star is in the triangulation and carries the boundary. -/
  twin : IsTwin o B p' p' ε' ε'
  /-- The degrees are flat. -/
  flat : ∀ s ∈ p'.faces, IsFlatOn D' (s : Set ℕ)
  /-- The vertices are sorted. -/
  sorted : p'.SortedOn u
  /-- The old vertices keep their order. -/
  before_iff : ∀ x y, {x} ∈ B → {y} ∈ B → (p'.Before x y ↔ p.Before x y)
  /-- The new vertex is last. -/
  not_before : ∀ y, ¬p'.Before (u (Fin.last n)) y
  /-- The degrees off the star. -/
  degrees_eq : ∀ x y, {x, y} ∈ B → D' x y = D x y
  /-- The signs off the star. -/
  signs_eq : ∀ g : Fin (2 + 1 + 1) → ℕ, univ.image g ∈ B →
    push p'.name (signedTuples p'.T ε') g = push p.name (signedTuples p.T ε) g
  /-- The boundary of the signs. -/
  boundary_eq : ∀ f : Fin (2 + 1) → ℕ, ∑ᶠ x, push p'.name (signedTuples p'.T ε') (Fin.cons x f) =
    ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f)
  /-- The points off the star. -/
  apply_eq : ∀ w z, InFaces B (p.coord w) → p.coord w = p'.coord z →
    p.T.toHomeomorph w = p'.T.toHomeomorph z
  /-- The value. -/
  value_eq : v p'.T ε' (p'.degrees D') = v p.T ε (p.degrees D)

variable [T2Space W]

/-- **One more move**: an exchange in a model of the star, whose five vertices are those of `u`
but `k`, the new face at the places `P`, keeps all of it. -/
theorem Reached.exchange {n : ℕ} {B : Set (Finset ℕ)} {u : Fin (n + 1) ↪ ℕ}
    {p p' : NamedTriangulation W ℕ} {ε : p.T.Simplex (2 + 1) → ℤˣ}
    {ε' : p'.T.Simplex (2 + 1) → ℤˣ} {D D' : ℕ → ℕ → G}
    (h : Reached o v B u p ε D p' ε' D') {e : Fin (n + 1) ↪ ℕ} {bd C : Finset (Finset (Fin (n + 1)))}
    (hm : Pachner.IsModel B p'.faces e bd C) {A Q : Finset (Fin (n + 1))}
    (hc : Pachner.IsModelExchange (2 + 2) bd C A Q)
    {P : Finset (Fin 5)} (hP : KeepsPattern o v P) {f : Fin 5 ↪ Fin (n + 1)} (hf : StrictMono f)
    (hfive : (A ∪ Q).map e = (univ.map f).map u) (hPQ : (P.map f).map u = Q.map e)
    (hA : A.card = 1 → A.map e = {u (Fin.last n)})
    (hQ : Q.map e = {u (Fin.last n)} ∨ 2 ≤ Q.card) :
    ∃ (p'' : NamedTriangulation W ℕ) (ε'' : p''.T.Simplex (2 + 1) → ℤˣ) (D'' : ℕ → ℕ → G),
      Reached o v B u p ε D p'' ε'' D'' ∧
        Pachner.IsModel B p''.faces e bd (Pachner.modelExchange C A Q) := by
  classical
  obtain ⟨hex, hadm⟩ := hm.isExchange hc
  set A' := A.map e
  set Q' := Q.map e
  have hA' : A' ∉ B := fun h' => hc.notMem_bd ((hm.map_mem_iff A).1 h')
  have hQ' : Q' ∉ B := fun h' => hc.notMem (hm.bd_subset ((hm.map_mem_iff Q).1 h'))
  obtain ⟨p'', hp⟩ := p'.exists_exchange hex
  have hor := h.twin.isOrientation
  obtain ⟨ω, hω, hag, hbd⟩ := hor.exists_of_isExchange p'.isFiniteComplex_faces
    h.twin.bound_finite h.twin.bound_subset hex hadm hA'
  rw [← hp.faces_eq] at hω
  obtain ⟨ε'', hε'', he⟩ := hp.agreeOff.exists_signs hex.nonempty_left h.twin.cycle
    hω.mem_of_ne_zero hω.natAbs_eq hω.alternating hag hbd
    (fun g hg => hor.boundary g fun hm' => hA' (h.twin.bound_finite.mem_of_subset hm' hg))
    (fun g hg => hor.boundary g fun hm' => hQ' (h.twin.bound_finite.mem_of_subset hm' hg))
  obtain ⟨D'', hD'', hage⟩ := hp.exists_degrees hadm h.flat
  have hm' : Pachner.IsModel B p''.faces e bd (Pachner.modelExchange C A Q) :=
    hp.faces_eq ▸ hm.exchange hc
  have hBp : B ⊆ p''.faces := fun t ht => (hm'.mem_iff t).2 (Or.inl ht)
  have hQc : Q' = {u (Fin.last n)} ∨ 2 ≤ Q'.card := hQ.imp_right fun h2 => by rwa [card_map]
  have hsort := hp.sortedOn h.sorted hQc
  have hag' : Agree A' Q' (push p'.name (signedTuples p'.T ε'))
      (push p''.name (signedTuples p''.T ε'')) := he ▸ hag
  refine ⟨p'', ε'', D'', ⟨IsTwin.refl h.twin.bound_finite hBp (fun z hz => ?_) hε'', hD'', hsort,
    fun x y hx hy => ?_, hp.forall_not_before h.not_before hQc, fun x y hxy => ?_, fun g hg => ?_,
    fun g => ?_, fun w z hw e' => ?_, ?_⟩, hm'⟩
  · obtain ⟨w, hw⟩ := p'.T.toHomeomorph.surjective (p''.T.toHomeomorph z)
    obtain ⟨s, hs, hrest⟩ := id (h.twin.boundary w (hw ▸ hz))
    obtain ⟨z', hz'⟩ := p''.exists_coord_eq (x := p'.coord w) ⟨s, hBp hs, hrest⟩
    obtain rfl : z' = z :=
      p''.T.toHomeomorph.injective ((hp.coincide w z' hz'.symm).symm.trans hw)
    exact hz'.symm ▸ ⟨s, hs, hrest⟩
  · exact (hp.before_iff_of_mem (hBp hx) (hBp hy) (h.twin.bound_subset hy)).trans
      (h.before_iff x y hx hy)
  · exact (hage x y (h.twin.bound_subset hxy) (hBp hxy)).trans (h.degrees_eq x y hxy)
  · exact (hag' g (fun hs => hA' (h.twin.bound_finite.mem_of_subset hg hs))
      fun hs => hQ' (h.twin.bound_finite.mem_of_subset hg hs)).trans (h.signs_eq g hg)
  · rw [← he, hbd, h.boundary_eq]
  · obtain ⟨s, hs, hrest⟩ := id hw
    obtain ⟨z', hz'⟩ := p'.exists_coord_eq (x := p.coord w) ⟨s, h.twin.bound_subset hs, hrest⟩
    exact (h.apply_eq w z' hw hz'.symm).trans (hp.coincide z' z (hz'.trans e'))
  · rw [← h.value_eq]
    refine hP p' p'' A' Q' (f.trans u) ε' ε'' D' D'' hp hadm ?_ ?_ (h.sorted.comp hf)
      (hsort.comp hf) (fun h1 x hx => ?_) (h.twin.notMem_boundary hA').1 h.twin.cycle hε''
      hag' h.flat hD'' hage
    · rw [← map_union, hfive, map_map]
    · rw [← map_map, hPQ]
    · have hA1 : A.card = 1 := (card_map e).symm.trans h1
      rw [show x = u (Fin.last n) from mem_singleton.1 (hA hA1 ▸ hx)]
      exact h.not_before

end DefectTQFT

end
