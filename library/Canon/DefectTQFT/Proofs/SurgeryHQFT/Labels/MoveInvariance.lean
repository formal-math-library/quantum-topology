/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Invariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Twins

/-!
# Quantities invariant under moves with the vertex last

A state sum is compared along an exchange by renumbering only simplices in the star: when the
exchanged face is one vertex, that vertex is asked to be the last one, and two numberings are
compared only when they have one order on every edge.

## Main definitions

* `DefectTQFT.IsMoveInvariant`: invariance under such moves, under congruence and under
  homeomorphisms.

## Main results

* `DefectTQFT.NamedTriangulation.IsExchangeOf.exists_degrees`: exchanges carry flat degrees.
* `DefectTQFT.NamedTriangulation.IsTwin.exists_exchange_degrees`: twins with degrees after an
  exchange.
* `DefectTQFT.NamedTriangulation.IsExchangeOf.before_iff_of_mem`: and keep the order of the names
  in both.
-/

open Finset Function
open DefectTQFT.Away (Agree AgreeEdges IsFlatOff)
open Canon.Stellar (push)
open StateSum (IsFlatOn)

noncomputable section

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {G : Type*} [Group G] {α : Sort*} {d : ℕ}

/-- A quantity of triangulations with signs and degrees is **invariant under moves** when it
depends on the order only on the edges and is kept by bistellar moves inside, a vertex that
leaves being the last, and by homeomorphisms fixing the boundary. -/
structure IsMoveInvariant (o : Manifold.Orientation I W)
    (v : ∀ T : TriangulationB W, (T.Simplex (d + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α) : Prop where
  /-- Numberings with one order on the edges. -/
  congr : ∀ (p q : NamedTriangulation W ℕ) (ε : p.T.Simplex (d + 1) → ℤˣ)
    (η : q.T.Simplex (d + 1) → ℤˣ) (D D' : ℕ → ℕ → G), q.faces = p.faces →
    NamedTriangulation.Coincide p q →
    (∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y) →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    Manifold.IsFundamentalCycle o (q.T.signedChain η) →
    push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η) →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) → (∀ x y, {x, y} ∈ p.faces → D' x y = D x y) →
    v q.T η (q.degrees D') = v p.T ε (p.degrees D)
  /-- Bistellar moves inside, a single vertex that leaves being the last. -/
  move : ∀ (p q : NamedTriangulation W ℕ) (A Q : Finset ℕ) (ε : p.T.Simplex (d + 1) → ℤˣ)
    (ε' : q.T.Simplex (d + 1) → ℤˣ) (D D' : ℕ → ℕ → G), p.IsExchangeOf q A Q →
    Pachner.IsAdmissible (some (d + 2)) p.faces A Q →
    (A.card = 1 → ∀ x ∈ A, ∀ y, ¬p.Before x y) →
    (∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ I.boundary W) →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    Manifold.IsFundamentalCycle o (q.T.signedChain ε') →
    Agree A Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')) →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) → (∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ)) →
    (∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) →
    v q.T ε' (q.degrees D') = v p.T ε (p.degrees D)
  /-- Homeomorphisms that fix the boundary and keep the orientation. -/
  homeo : ∀ (T : TriangulationB W) (e : W ≃ₜ W) (ε : T.Simplex (d + 1) → ℤˣ)
    (h : Fin T.numVertices → Fin T.numVertices → G), (∀ x ∈ I.boundary W, e x = x) →
    Manifold.IsFundamentalCycle o (T.signedChain ε) →
    Manifold.IsFundamentalCycle o
      ((TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).signedChain ε) →
    v (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) ε h = v T ε h

namespace NamedTriangulation

omit [ChartedSpace H W] [IsManifold I 1 W]

variable {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ} {x y : ℕ}

/-- An exchange carries flat degrees. -/
theorem IsExchangeOf.exists_degrees (h : p.IsExchangeOf q A Q) {D : ℕ → ℕ → G} {n : ℕ}
    (hadm : Pachner.IsAdmissible (some n) p.faces A Q)
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) :
    ∃ D' : ℕ → ℕ → G, (∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ)) ∧
      ∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b := by
  obtain ⟨o, hoAQ, ho⟩ := p.isFiniteComplex_faces.exists_fresh (A ∪ Q)
  rw [mem_union, not_or] at hoAQ
  obtain ⟨D', hflat, hag⟩ :=
    IsFlatOff.exists_move (o := o) (fun t ht _ => hD t ht) p.isFiniteComplex_faces h.exchange
      hadm hoAQ.1
  refine ⟨D', fun s hs => ?_, fun a b hab hab' =>
    hag a b (fun e => ho _ hab (e ▸ mem_insert_self a _))
      (fun e => ho _ hab (e ▸ mem_insert_of_mem (mem_singleton_self b))) hab (h.faces_eq ▸ hab')⟩
  rw [h.faces_eq] at hs
  refine hflat s hs fun hos => ?_
  rcases hs.2 with hm | hm
  · exact ho _ hm hos
  · exact ho _ hm (mem_union_right _ (mem_sdiff.2 ⟨hos, hoAQ.2⟩))

/-- The order is asymmetric. -/
theorem Before.not_before (h : p.Before x y) : ¬p.Before y x := by
  obtain ⟨i, j, rfl, rfl, hij⟩ := h
  exact fun h' => hij.not_gt ((p.before_iff j i).1 h')

/-- The names in both keep their order along an exchange. -/
theorem IsExchangeOf.before_iff_of_mem (h : p.IsExchangeOf q A Q) (hx : {x} ∈ q.faces)
    (hy : {y} ∈ q.faces) (hyp : {y} ∈ p.faces) : q.Before x y ↔ p.Before x y := by
  rw [h.before_iff (singleton_mem_faces_iff.1 hx) (singleton_mem_faces_iff.1 hy)]
  exact or_iff_left fun h' => h'.2 (singleton_mem_faces_iff.1 hyp)

/-- A new name comes last. -/
theorem IsExchangeOf.before_of_new (h : p.IsExchangeOf q A Q) (hx : {x} ∈ q.faces)
    (hy : {y} ∈ q.faces) (hxp : {x} ∈ p.faces) (hyp : {y} ∉ p.faces) : q.Before x y :=
  (h.before_iff (singleton_mem_faces_iff.1 hx) (singleton_mem_faces_iff.1 hy)).2
    (Or.inr ⟨singleton_mem_faces_iff.1 hxp, fun h' => hyp (singleton_mem_faces_iff.2 h')⟩)

end NamedTriangulation

/-- Twins with flat degrees after an exchange, agreeing with the first ones off it. -/
theorem NamedTriangulation.IsTwin.exists_exchange_degrees [T2Space W]
    {o : Manifold.Orientation I W} {B : Set (Finset ℕ)} {p q : NamedTriangulation W ℕ}
    {ε : p.T.Simplex (d + 1) → ℤˣ} {η : q.T.Simplex (d + 1) → ℤˣ} {A Q : Finset ℕ}
    {D : ℕ → ℕ → G} (h : IsTwin o B p q ε η) (hex : Pachner.IsExchange p.faces A Q)
    (hadm : Pachner.IsAdmissible (some (d + 2)) p.faces A Q) (hA : A ∉ B)
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) :
    ∃ (p' q' : NamedTriangulation W ℕ) (ε' : p'.T.Simplex (d + 1) → ℤˣ)
      (η' : q'.T.Simplex (d + 1) → ℤˣ) (D' : ℕ → ℕ → G), p.IsExchangeOf p' A Q ∧
      q.IsExchangeOf q' A Q ∧ IsTwin o B p' q' ε' η' ∧
      (∀ s ∈ p'.faces, IsFlatOn D' (s : Set ℕ)) ∧
      (∀ a b, {a, b} ∈ p.faces → {a, b} ∈ p'.faces → D' a b = D a b) ∧
      Agree A Q (push p.name (signedTuples p.T ε)) (push p'.name (signedTuples p'.T ε')) ∧
      Agree A Q (push q.name (signedTuples q.T η)) (push q'.name (signedTuples q'.T η')) := by
  obtain ⟨p', q', ε', η', hp, hq, h', hag⟩ := h.exists_exchange hex hadm hA
  obtain ⟨D', hD', hage⟩ := hp.exists_degrees hadm hD
  exact ⟨p', q', ε', η', D', hp, hq, h', hD', hage, hag, by rwa [← h.push_eq, ← h'.push_eq]⟩

end DefectTQFT

end
