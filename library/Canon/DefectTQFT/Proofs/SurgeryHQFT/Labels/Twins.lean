/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Reorder

/-!
# Two numberings of one triangulation along exchanges

Two signed named triangulations with the same faces and points and the same values of the signs
are twins; they may differ in the order of the vertices. An exchange away from the boundary can
be made on both, gives twins again, and does not spread the pairs on which the orders differ:
the vertices in both keep their order and a new one comes last on either side.

## Main definitions

* `DefectTQFT.NamedTriangulation.Before`: the order of the numbering, on the names.
* `DefectTQFT.NamedTriangulation.SameOrderOff`: equal orders off a set of pairs.
* `DefectTQFT.NamedTriangulation.IsTwin`: twins, with the boundary inside a subcomplex.

## Main results

* `DefectTQFT.NamedTriangulation.IsTwin.exists_exchange`: twins after an exchange.
* `DefectTQFT.NamedTriangulation.SameOrderOff.exchange`: the pairs are the same.
-/

open Finset Function
open DefectTQFT.Away (InFaces Agree)
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT.NamedTriangulation

variable {W : Type} [TopologicalSpace W] {V : Type*} [DecidableEq V]
  {p q p' q' : NamedTriangulation W V} {A Q : Finset V}

/-- The order of the numbering, read on the names. -/
def Before (p : NamedTriangulation W V) (x y : V) : Prop :=
  ∃ i j, p.name i = x ∧ p.name j = y ∧ i < j

/-- The orders agree on the pairs outside `E`. -/
def SameOrderOff (p q : NamedTriangulation W V) (E : Set (Finset V)) : Prop :=
  ∀ x y, {x, y} ∉ E → p.Before x y → q.Before x y

/-- The names are the vertices. -/
theorem singleton_mem_faces_iff {x : V} : {x} ∈ p.faces ↔ ∃ i, p.name i = x := by
  constructor
  · rintro ⟨s, -, hs⟩
    have hs' : s.image p.name = {x} := hs
    obtain ⟨i, -, hi⟩ := mem_image.1 (hs'.symm ▸ mem_singleton_self x)
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{i}, Or.inr (p.T.singleton_mem i), image_singleton _ _⟩

omit [DecidableEq V] in
/-- One of two orders holds. -/
theorem before_or_before {x y : V} (hx : ∃ i, p.name i = x) (hy : ∃ i, p.name i = y) (hxy : x ≠ y) :
    p.Before x y ∨ p.Before y x := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rcases lt_trichotomy i j with h | h | h
  · exact Or.inl ⟨i, j, rfl, rfl, h⟩
  · exact absurd (congrArg p.name h) hxy
  · exact Or.inr ⟨j, i, rfl, rfl, h⟩

omit [DecidableEq V] in
/-- The order read on indices. -/
theorem before_iff (i j : Fin p.T.numVertices) : p.Before (p.name i) (p.name j) ↔ i < j :=
  ⟨fun ⟨_, _, hi, hj, h⟩ => p.name.injective hi ▸ p.name.injective hj ▸ h,
    fun h => ⟨i, j, rfl, rfl, h⟩⟩

/-- Coinciding composes along equal faces. -/
theorem Coincide.trans {r : NamedTriangulation W V} (h : Coincide p q) (hf : q.faces = p.faces)
    (h' : Coincide q r) : Coincide p r := fun z z'' e => by
  obtain ⟨z', hz'⟩ := q.exists_coord_eq (hf.symm ▸ p.inFaces_coord z)
  exact (h z z' hz'.symm).trans (h' z' z'' (hz'.trans e))

/-- The only name that an exchange adds is its new face. -/
theorem IsExchangeOf.eq_singleton_of_new (h : p.IsExchangeOf q A Q) {x : V}
    (hq : ∃ i, q.name i = x) (hp : ¬∃ i, p.name i = x) : Q = {x} := by
  have hK := p.isFiniteComplex_faces
  have hx : {x} ∈ q.faces := singleton_mem_faces_iff.2 hq
  rw [h.faces_eq] at hx
  have hxQ : x ∈ Q := by
    by_contra hxQ
    refine hp (singleton_mem_faces_iff.1 (hx.2.elim id fun hm => hK.mem_of_subset hm ?_))
    exact singleton_subset_iff.2 (mem_union_right _ (mem_sdiff.2 ⟨mem_singleton_self x, hxQ⟩))
  have hQ : Q.card = 1 := by
    by_contra hne
    have h2 : 2 ≤ Q.card := by
      have := h.exchange.nonempty_right.card_pos
      omega
    exact hp (singleton_mem_faces_iff.1 (h.exchange.mem_vertexSet hK h2 hxQ))
  obtain ⟨y, rfl⟩ := card_eq_one.1 hQ
  rw [mem_singleton.1 hxQ]

/-- An exchange keeps the order of the old names. -/
theorem IsExchangeOf.before_of_before (h : p.IsExchangeOf q A Q) {x y : V}
    (hx : ∃ i, q.name i = x) (hy : ∃ i, q.name i = y) (hxy : p.Before x y) : q.Before x y := by
  obtain ⟨i', rfl⟩ := hx
  obtain ⟨j', rfl⟩ := hy
  obtain ⟨i, j, hi, hj, hlt⟩ := hxy
  exact ⟨i', j', rfl, rfl, h.lt_of_lt i j i' j' hi hj hlt⟩

/-- The order after an exchange: that of the old names, and the new one last. -/
theorem IsExchangeOf.before_iff (h : p.IsExchangeOf q A Q) {x y : V}
    (hx : ∃ i, q.name i = x) (hy : ∃ i, q.name i = y) :
    q.Before x y ↔ p.Before x y ∨ ((∃ i, p.name i = x) ∧ ¬∃ i, p.name i = y) := by
  constructor
  · intro hq
    have hne : x ≠ y := by
      obtain ⟨i, j, rfl, rfl, hlt⟩ := hq
      exact q.name.injective.ne hlt.ne
    by_cases hxp : ∃ i, p.name i = x
    · by_cases hyp : ∃ i, p.name i = y
      · rcases before_or_before hxp hyp hne with hp | hp
        · exact Or.inl hp
        · obtain ⟨i, j, hi, hj, hlt⟩ := hq
          obtain ⟨k, l, hk, hl, hlt'⟩ := h.before_of_before hy hx hp
          rw [← q.name.injective (hi.trans hl.symm), ← q.name.injective (hj.trans hk.symm)] at hlt'
          exact absurd hlt hlt'.not_gt
      · exact Or.inr ⟨hxp, hyp⟩
    · exfalso
      by_cases hyp : ∃ i, p.name i = y
      · obtain ⟨i', j', hi', hj', hlt⟩ := hq
        obtain ⟨j, hj⟩ := hyp
        exact hlt.not_gt (h.lt_of_new j j' i' (hj.trans hj'.symm)
          fun k hk => hxp ⟨k, hk.trans hi'⟩)
      · exact hne (singleton_injective
          ((h.eq_singleton_of_new hx hxp).symm.trans (h.eq_singleton_of_new hy hyp)))
  · rintro (hp | ⟨⟨i, hi⟩, hyp⟩)
    · exact h.before_of_before hx hy hp
    · obtain ⟨i', rfl⟩ := hx
      obtain ⟨j', rfl⟩ := hy
      exact ⟨i', j', rfl, rfl, h.lt_of_new i i' j' hi fun k hk => hyp ⟨k, hk⟩⟩

/-- Exchanges of two numberings keep the pairs of different order. -/
theorem SameOrderOff.exchange {E : Set (Finset V)} (h : SameOrderOff p q E)
    (hf : q.faces = p.faces) (hp : p.IsExchangeOf p' A Q) (hq : q.IsExchangeOf q' A Q) :
    SameOrderOff p' q' E := by
  intro x y hE hxy
  have hv : ∀ z, (∃ i, p.name i = z) ↔ ∃ i, q.name i = z := fun z => by
    rw [← singleton_mem_faces_iff, ← singleton_mem_faces_iff, hf]
  have hv' : ∀ z, (∃ i, p'.name i = z) → ∃ i, q'.name i = z := fun z hz => by
    rw [← singleton_mem_faces_iff, hq.faces_eq, hf, ← hp.faces_eq]
    exact singleton_mem_faces_iff.2 hz
  obtain ⟨hx, hy⟩ : (∃ i, p'.name i = x) ∧ ∃ i, p'.name i = y := by
    obtain ⟨i, j, hi, hj, -⟩ := hxy
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [hq.before_iff (hv' x hx) (hv' y hy), ← hv, ← hv]
  exact ((hp.before_iff hx hy).1 hxy).imp_left (h x y hE)

/-- Triangulations that differ in the order only at pairs with `A` agree outside its star. -/
theorem SameOrderOff.agreeOff {E : Set (Finset V)} (h : SameOrderOff p q E)
    (hf : q.faces = p.faces) (hco : Coincide p q) (hE : ∀ e ∈ E, A ⊆ e) : AgreeOff p q A A := by
  have hlt : ∀ {r : Finset V}, ¬A ⊆ r → ∀ i j i' j', p.name i ∈ r → p.name j ∈ r →
      p.name i = q.name i' → p.name j = q.name j' → i < j → i' < j' :=
    fun {r} hr i j i' j' hi hj ei ej hij => by
      have hq := h _ _ (fun he => hr ((hE _ he).trans
        (insert_subset hi (singleton_subset_iff.2 hj)))) ((p.before_iff i j).2 hij)
      rw [ei, ej] at hq
      exact (q.before_iff i' j').1 hq
  refine ⟨fun {d} s hs => ?_, fun {d} s hs => ?_, fun {d} s c hs => ?_⟩
  · obtain ⟨s', hv, hT⟩ := hco.exists_simplex_eq s (hf ▸ q.image_name_mem_faces s)
      fun i j i' j' hi hj ei ej => hlt hs i j i' j' (ei ▸ mem_image_of_mem _ hi)
        (ej ▸ mem_image_of_mem _ hj) ei ej
    exact ⟨s', by rwa [← p.image_name_vertex, ← hv, q.image_name_vertex], hv, hT⟩
  · obtain ⟨s', hv, hT⟩ := hco.exists_simplex_eq' s (hf.symm ▸ p.image_name_mem_faces s)
      fun i j i' j' hi hj => hlt hs i j i' j' (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
    exact ⟨s', by rwa [← q.image_name_vertex, hv, p.image_name_vertex], hv, hT⟩
  · obtain ⟨w, hw⟩ := p.exists_coord_eq (hf ▸ q.inFaces_coord
      ⟨stdSimplex.map s.vertex c, q.T.complex.map_mem_realization s.vertex s.2.1
        (Finset.orderEmbOfFin_mem _ _) c⟩)
    refine ⟨w, ?_, hco w _ hw⟩
    show InFaces _ (p.coord w)
    rw [hw]
    exact q.inFaces_coord_map s c _ ⟨hf ▸ q.image_name_mem_faces s, hs⟩ subset_rfl

/-- A change of order is one at one pair. -/
theorem IsReorderOf.sameOrderOff {a b : V} (h : p.IsReorderOf q a b) :
    SameOrderOff p q {{a, b}} := by
  rintro _ _ hE ⟨i, j, rfl, rfl, hij⟩
  have hex : ∀ k, ∃ k', q.name k' = p.name k := fun k => by
    rw [← singleton_mem_faces_iff, h.faces_eq]
    exact singleton_mem_faces_iff.2 ⟨k, rfl⟩
  obtain ⟨i', hi⟩ := hex i
  obtain ⟨j', hj⟩ := hex j
  exact ⟨i', j', hi, hj, h.lt_of_lt i j i' j' hi.symm hj.symm hij fun e => hE e⟩

variable [T2Space W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I 1 W] {d : ℕ}
  {o : Manifold.Orientation I W}

/-- Two signed named triangulations with the same faces, points and values of the signs, the
boundary of the space inside the subcomplex `B`. -/
structure IsTwin (o : Manifold.Orientation I W) (B : Set (Finset V))
    (p q : NamedTriangulation W V) (ε : p.T.Simplex (d + 1) → ℤˣ)
    (η : q.T.Simplex (d + 1) → ℤˣ) : Prop where
  faces_eq : q.faces = p.faces
  coincide : Coincide p q
  bound_finite : Pachner.IsFiniteComplex B
  bound_subset : B ⊆ p.faces
  boundary : ∀ z, p.T.toHomeomorph z ∈ I.boundary W → InFaces B (p.coord z)
  cycle : Manifold.IsFundamentalCycle o (p.T.signedChain ε)
  cycle' : Manifold.IsFundamentalCycle o (q.T.signedChain η)
  push_eq : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η)

namespace IsTwin

variable {B : Set (Finset V)} {ε : p.T.Simplex (d + 1) → ℤˣ} {η : q.T.Simplex (d + 1) → ℤˣ}

omit [T2Space W] in
/-- A signed triangulation is its own twin. -/
theorem refl (hB : Pachner.IsFiniteComplex B) (hBp : B ⊆ p.faces)
    (hb : ∀ z, p.T.toHomeomorph z ∈ I.boundary W → InFaces B (p.coord z))
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε)) : IsTwin o B p p ε ε :=
  ⟨rfl, fun _ _ h => congrArg _ (p.coord_injective h), hB, hBp, hb, hε, hε, rfl⟩

variable (h : IsTwin o B p q ε η)
include h

omit [T2Space W] in
/-- The boundary of the second. -/
theorem boundary' (z : q.T.complex.stdRealization) (hz : q.T.toHomeomorph z ∈ I.boundary W) :
    InFaces B (q.coord z) := by
  obtain ⟨w, hw⟩ := p.exists_coord_eq (h.faces_eq ▸ q.inFaces_coord z)
  exact hw ▸ h.boundary w (h.coincide w z hw ▸ hz)

omit [T2Space W] in
/-- The open star of a face outside `B` avoids the boundary, in both. -/
theorem notMem_boundary {A : Finset V} (hA : A ∉ B) :
    (∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ I.boundary W) ∧
      ∀ z, (∀ a ∈ A, q.coord z a ≠ 0) → q.T.toHomeomorph z ∉ I.boundary W := by
  refine ⟨fun z hz hb => ?_, fun z hz hb => ?_⟩
  · obtain ⟨s, hs, -, hsupp, -⟩ := h.boundary z hb
    exact hA (h.bound_finite.mem_of_subset hs fun a ha => by_contra fun has =>
      hz a ha (hsupp a has))
  · obtain ⟨s, hs, -, hsupp, -⟩ := h.boundary' z hb
    exact hA (h.bound_finite.mem_of_subset hs fun a ha => by_contra fun has =>
      hz a ha (hsupp a has))

omit [T2Space W] in
/-- The values of the signs are an orientation relative to `B`. -/
theorem isOrientation : IsOrientation (d + 1) B p.faces (push p.name (signedTuples p.T ε)) := by
  refine isOrientation_push_signedTuples fun t ht => sum_face_sign_eq_zero h.cycle t
    (b := stdSimplex.barycenter)
    ((I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_)
  have hm := p.T.complex.map_mem_realization t.vertex t.2.1 (Finset.orderEmbOfFin_mem _ _)
    stdSimplex.barycenter
  refine (h.notMem_boundary ht).1 ⟨_, hm⟩ (fun a ha => ?_) hb
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
  obtain ⟨i, rfl⟩ : x ∈ Set.range t.vertex := by
    show x ∈ Set.range (t.1.orderEmbOfFin t.2.2)
    rw [Finset.range_orderEmbOfFin]
    exact hx
  rw [p.coord_map_vertex]
  show (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))).1 i ≠ 0
  simp [stdSimplex.barycenter_apply, Nat.cast_add_one_ne_zero]

/-- **Twins after an exchange.** -/
theorem exists_exchange (hex : Pachner.IsExchange p.faces A Q)
    (hadm : Pachner.IsAdmissible (some (d + 2)) p.faces A Q) (hA : A ∉ B) :
    ∃ (p' q' : NamedTriangulation W V) (ε' : p'.T.Simplex (d + 1) → ℤˣ)
      (η' : q'.T.Simplex (d + 1) → ℤˣ), p.IsExchangeOf p' A Q ∧ q.IsExchangeOf q' A Q ∧
      IsTwin o B p' q' ε' η' ∧
      Agree A Q (push p.name (signedTuples p.T ε)) (push p'.name (signedTuples p'.T ε')) := by
  classical
  obtain ⟨p', hp⟩ := p.exists_exchange hex
  obtain ⟨q', hq⟩ := q.exists_exchange (h.faces_eq.symm ▸ hex)
  have hor := h.isOrientation
  obtain ⟨ω, hω, hag, hbd⟩ :=
    hor.exists_of_isExchange p.isFiniteComplex_faces h.bound_finite h.bound_subset hex hadm hA
  have hA0 : ∀ f : Fin (d + 1) → V, A ⊆ univ.image f →
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f) = 0 := fun f hf =>
    hor.boundary f fun hm => hA (h.bound_finite.mem_of_subset hm hf)
  have hQ0 : ∀ f : Fin (d + 1) → V, Q ⊆ univ.image f →
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f) = 0 := fun f hf =>
    hor.boundary f fun hm => hex.not_subset p.isFiniteComplex_faces (h.bound_subset hm) hf
  rw [← hp.faces_eq] at hω
  obtain ⟨ε', hε', he⟩ := hp.agreeOff.exists_signs hex.nonempty_left h.cycle
    hω.mem_of_ne_zero hω.natAbs_eq hω.alternating hag hbd hA0 hQ0
  have hf : q'.faces = p'.faces := by rw [hq.faces_eq, h.faces_eq, hp.faces_eq]
  obtain ⟨η', hη', he'⟩ := hq.agreeOff.exists_signs hex.nonempty_left h.cycle'
    (hf.symm ▸ hω.mem_of_ne_zero) (hf.symm ▸ hω.natAbs_eq) hω.alternating (h.push_eq ▸ hag)
    (h.push_eq ▸ hbd) (h.push_eq ▸ hA0) (h.push_eq ▸ hQ0)
  have hBp' : B ⊆ p'.faces := fun t ht => hp.faces_eq.symm ▸
    ⟨fun hs => hA (h.bound_finite.mem_of_subset ht hs), Or.inl (h.bound_subset ht)⟩
  have hco : Coincide p' q' := fun z z' e => by
    obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (p'.T.toHomeomorph z)
    obtain ⟨w', hw'⟩ := q.exists_coord_eq (h.faces_eq.symm ▸ p.inFaces_coord w)
    obtain ⟨y, hy, hyw⟩ := hp.apply_transfer w
    obtain ⟨y', hy', hyw'⟩ := hq.apply_transfer w'
    obtain rfl : y = z := p'.T.toHomeomorph.injective (hyw.trans hw)
    obtain rfl : y' = z' := q'.coord_injective (by rw [hy', hw', ← hy, e])
    exact hyw.trans ((h.coincide w w' hw'.symm).trans hyw'.symm)
  refine ⟨p', q', ε', η', hp, hq, ⟨hf, hco, h.bound_finite, hBp', fun z hz => ?_, hε', hη',
    DFunLike.coe_injective (he.symm.trans he')⟩, he ▸ hag⟩
  obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (p'.T.toHomeomorph z)
  obtain ⟨s, hs, hrest⟩ := id (h.boundary w (hw ▸ hz))
  obtain ⟨z', hz'⟩ := p'.exists_coord_eq (x := p.coord w) ⟨s, hBp' hs, hrest⟩
  obtain rfl : z' = z :=
    p'.T.toHomeomorph.injective ((hp.coincide w z' hz'.symm).symm.trans hw)
  exact hz'.symm ▸ ⟨s, hs, hrest⟩

end IsTwin

end DefectTQFT.NamedTriangulation

end
