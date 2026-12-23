/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.PL.Transfer
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cone
import Canon.Lemmas.DefectTQFT.Pachner.Transfer
import Canon.Lemmas.Triangulation.Realization

/-!
# Triangulations with named vertices and their exchanges

A triangulation whose vertices are named in a fixed set has the coordinates of its points on that
set. An exchange of its complex is again the complex of a triangulation of the space, equal to
the first at the common points.

## Main definitions

* `DefectTQFT.NamedTriangulation`: triangulations with named vertices.
* `DefectTQFT.NamedTriangulation.Coincide`: equal at the common points.
* `DefectTQFT.NamedTriangulation.IsExchangeOf`: related by an exchange.

## Main results

* `DefectTQFT.NamedTriangulation.exists_exchange`: exchanges are realised.
-/

open Set Function
open DefectTQFT.Away (InFaces transfer)
open Canon.Stellar (baseFaces)

noncomputable section

namespace DefectTQFT

/-- A triangulation with the vertices named in `V`. -/
structure NamedTriangulation (W : Type*) [TopologicalSpace W] (V : Type*) where
  /-- The triangulation. -/
  T : TriangulationB W
  /-- The names. -/
  name : Fin T.numVertices ↪ V

namespace NamedTriangulation

variable {W : Type*} [TopologicalSpace W] {V : Type*} (p q : NamedTriangulation W V)

/-- The coordinates of a point on the names. -/
def coord (z : p.T.complex.stdRealization) : V → ℝ :=
  Function.extend p.name (z : Fin p.T.numVertices → ℝ) 0

/-- Two named triangulations coincide when points with the same coordinates are the same. -/
def Coincide : Prop :=
  ∀ z z', p.coord z = q.coord z' → p.T.toHomeomorph z = q.T.toHomeomorph z'

theorem coord_name (z : p.T.complex.stdRealization) (i : Fin p.T.numVertices) :
    p.coord z (p.name i) = (z : Fin p.T.numVertices → ℝ) i :=
  p.name.injective.extend_apply _ _ i

theorem coord_injective : Injective p.coord := fun z z' h => Subtype.ext <| funext fun i => by
  rw [← p.coord_name z i, ← p.coord_name z' i, h]

theorem continuous_coord : Continuous p.coord := by
  refine continuous_pi fun v => ?_
  by_cases h : ∃ i, p.name i = v
  · obtain ⟨i, rfl⟩ := h
    simp only [p.coord_name]
    exact (continuous_apply i).comp continuous_subtype_val
  · simp only [coord, Function.extend_apply' _ _ _ h]
    exact continuous_const

variable [DecidableEq V]

/-- The faces, the empty one included, by their names. -/
def faces : Set (Finset V) :=
  Pachner.rename p.name (baseFaces p.T.complex)

theorem isFiniteComplex_faces : Pachner.IsFiniteComplex p.faces :=
  (isFiniteComplex_of_isComplex
    (PreAbstractSimplicialComplex.isComplex_baseFaces p.T.complex)).rename p.name

/-- The coordinates of the points are those of the points of the complex. -/
theorem inFaces_coord (z : p.T.complex.stdRealization) : InFaces p.faces (p.coord z) := by
  obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
  refine ⟨s.image p.name, ⟨s, Or.inr hs, rfl⟩, fun v => ?_, fun v hv => ?_, ?_⟩
  · by_cases h : ∃ i, p.name i = v
    · obtain ⟨i, rfl⟩ := h
      exact (p.coord_name z i).symm ▸ hz.1.1 i
    · exact (Function.extend_apply' (f := p.name) (z : Fin p.T.numVertices → ℝ) 0 v h).ge
  · by_cases h : ∃ i, p.name i = v
    · obtain ⟨i, rfl⟩ := h
      rw [p.coord_name]
      exact hz.2 i fun hi => hv (Finset.mem_image_of_mem _ hi)
    · exact Function.extend_apply' _ _ _ h
  · rw [Finset.sum_image p.name.injective.injOn]
    simp only [p.coord_name]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz.2 i hi).trans hz.1.2

/-- Every point of the complex is the coordinates of a point. -/
theorem exists_coord_eq {x : V → ℝ} (hx : InFaces p.faces x) : ∃ z, p.coord z = x := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h0, hsupp, hsum⟩ := hx
  have hsum' : ∑ i ∈ s, x (p.name i) = 1 := by
    rwa [Finset.sum_image p.name.injective.injOn] at hsum
  have hs' : s ∈ p.T.faces := hs.resolve_left fun h => by simp [h] at hsum'
  have hzero : ∀ i, i ∉ s → x (p.name i) = 0 := fun i hi =>
    hsupp _ fun h => hi (p.name.injective.mem_finset_image.1 h)
  refine ⟨⟨fun i => x (p.name i), mem_iUnion₂.2 ⟨s, hs', ⟨fun i => h0 _, ?_⟩, hzero⟩⟩,
    funext fun v => ?_⟩
  · exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hzero i hi).symm.trans hsum'
  · by_cases h : ∃ i, p.name i = v
    · obtain ⟨i, rfl⟩ := h
      exact p.coord_name _ i
    · rw [coord, Function.extend_apply' _ _ _ h]
      exact (hsupp v fun hv => h (by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        exact ⟨i, rfl⟩)).symm

omit [DecidableEq V] in
/-- Coinciding is symmetric. -/
theorem Coincide.symm {p q : NamedTriangulation W V} (h : Coincide p q) : Coincide q p :=
  fun z z' e => (h z' z e.symm).symm

omit [DecidableEq V] in
/-- A finite complex is the complex of the named faces of a complex on numbers, numbered in
keeping with given numbers of some of its vertices, the others after them. -/
theorem exists_numbering [DecidableEq V] {L : Set (Finset V)} (hL : Pachner.IsFiniteComplex L)
    {M : ℕ} (f : Fin M ↪ V) :
    ∃ (N : ℕ) (K : AbstractSimplicialComplex (Fin N)) (name : Fin N ↪ V),
      Pachner.rename name (baseFaces K) = L ∧
        (∀ i j i' j', f i = name i' → f j = name j' → i < j → i' < j') ∧
        ∀ i i' j', f i = name i' → (∀ j, f j ≠ name j') → i' < j' := by
  classical
  obtain ⟨U, hU⟩ := hL.bounded
  set U₀ := U.filter fun v => {v} ∈ L with hU₀
  have hmem : ∀ t ∈ L, t ⊆ U₀ := fun t ht v hv => Finset.mem_filter.2
    ⟨hU t ht hv, hL.mem_of_subset ht (Finset.singleton_subset_iff.2 hv)⟩
  let pos : {v // v ∈ U₀} → ℕ := fun v =>
    if h : ∃ i, f i = v.1 then h.choose else M + U₀.equivFin v
  have hpos_of : ∀ v i, f i = v.1 → pos v = i := fun v i h => by
    simp only [pos]
    rw [dif_pos ⟨i, h⟩]
    exact congrArg Fin.val (f.injective ((Exists.choose_spec (p := fun j => f j = v.1)
      ⟨i, h⟩).trans h.symm))
  have hpos_not : ∀ v : {v // v ∈ U₀}, (∀ i, f i ≠ v.1) → pos v = M + U₀.equivFin v :=
    fun v h => dif_neg fun ⟨i, hi⟩ => h i hi
  have hinj : Injective pos := fun v w e => by
    by_cases hv : ∃ i, f i = v.1
    · obtain ⟨i, hi⟩ := hv
      by_cases hw : ∃ j, f j = w.1
      · obtain ⟨j, hj⟩ := hw
        rw [hpos_of v i hi, hpos_of w j hj] at e
        exact Subtype.ext (hi.symm.trans ((congrArg f (Fin.ext e)).trans hj))
      · push Not at hw
        rw [hpos_of v i hi, hpos_not w hw] at e
        omega
    · push Not at hv
      by_cases hw : ∃ j, f j = w.1
      · obtain ⟨j, hj⟩ := hw
        rw [hpos_not v hv, hpos_of w j hj] at e
        omega
      · push Not at hw
        rw [hpos_not v hv, hpos_not w hw] at e
        exact U₀.equivFin.injective (Fin.ext (by omega))
  let := LinearOrder.lift' pos hinj
  let num := monoEquivOfFin {v // v ∈ U₀} (Fintype.card_coe U₀)
  let name : Fin U₀.card ↪ V := num.toEquiv.toEmbedding.trans (Embedding.subtype _)
  have hlt : ∀ a b, pos (num a) < pos (num b) → a < b := fun a b h => num.lt_iff_lt.1 h
  let K : AbstractSimplicialComplex (Fin U₀.card) :=
    { faces := {s | s.Nonempty ∧ s.image name ∈ L}
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
        ⟨ht, hL.mem_of_subset hs.2 (Finset.image_subset_image hts)⟩⟩
      singleton_mem := fun i => ⟨Finset.singleton_nonempty i, by
        rw [Finset.image_singleton]
        exact (Finset.mem_filter.1 (num i).2).2⟩ }
  refine ⟨U₀.card, K, name, Set.ext fun t => ⟨?_, fun ht => ?_⟩, fun i j i' j' hi hj h => ?_,
    fun i i' j' hi hj => ?_⟩
  · rintro ⟨s, hs | hs, rfl⟩
    · simpa [hs] using hL.empty_mem
    · exact hs.2
  · have hrange : ∀ v ∈ t, ∃ i, name i = v := fun v hv =>
      ⟨num.symm ⟨v, hmem t ht hv⟩, by simp [name]⟩
    have ht' : (Finset.univ.filter fun i => name i ∈ t).image name = t := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hv =>
        let ⟨i, e⟩ := hrange v hv
        ⟨i, e.symm ▸ hv, e⟩⟩
    rcases (Finset.univ.filter fun i => name i ∈ t).eq_empty_or_nonempty with he | hne
    · exact ⟨∅, Or.inl rfl, by rw [← ht', he]⟩
    · exact ⟨_, Or.inr ⟨hne, ht'.symm ▸ ht⟩, ht'⟩
  · refine hlt i' j' ?_
    rw [hpos_of (num i') i hi, hpos_of (num j') j hj]
    exact h
  · refine hlt i' j' ?_
    rw [hpos_of (num i') i hi, hpos_not (num j') hj]
    omega

/-- The second named triangulation is the first after an exchange, its points those of the first
moved by the transfer; the vertices in both keep their order and new ones come after them. -/
structure IsExchangeOf (p q : NamedTriangulation W V) (A Q : Finset V) : Prop where
  exchange : Pachner.IsExchange p.faces A Q
  faces_eq : q.faces = Pachner.exchange p.faces A Q
  apply_transfer : ∀ w, ∃ z, q.coord z = transfer A Q exchange.nonempty_left (p.coord w) ∧
    q.T.toHomeomorph z = p.T.toHomeomorph w
  lt_of_lt : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' → i < j → i' < j'
  lt_of_new : ∀ i i' j', p.name i = q.name i' → (∀ j, p.name j ≠ q.name j') → i' < j'

/-- An exchange leaves the common points. -/
theorem IsExchangeOf.coincide {p q : NamedTriangulation W V} {A Q : Finset V}
    (h : p.IsExchangeOf q A Q) : Coincide p q := fun w z e => by
  obtain ⟨z', hz', hT⟩ := h.apply_transfer w
  rw [Away.transfer_of_inFaces h.exchange p.isFiniteComplex_faces
    (h.faces_eq ▸ e ▸ q.inFaces_coord z), e] at hz'
  rw [← hT, q.coord_injective hz']

open Classical in
/-- **Exchanges are realised.** -/
theorem exists_exchange [T2Space W] {A Q : Finset V} (h : Pachner.IsExchange p.faces A Q) :
    ∃ q : NamedTriangulation W V, p.IsExchangeOf q A Q := by
  have hp := p.isFiniteComplex_faces
  obtain ⟨N, K, name, hK, hord, hnew⟩ := exists_numbering (hp.exchange h.nonempty_left Q) p.name
  have hq := h.symm hp
  have hqp := h.exchange_exchange hp
  -- the map back along the reverse exchange
  have hback : ∀ z : K.stdRealization, ∃ w, p.coord w =
      transfer Q A h.nonempty_right (Function.extend name (z : Fin N → ℝ) 0) := fun z => by
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
    refine p.exists_coord_eq ?_
    have hin : InFaces (Pachner.exchange p.faces A Q)
        (Function.extend name (z : Fin N → ℝ) 0) := by
      refine ⟨s.image name, hK ▸ ⟨s, Or.inr hs, rfl⟩, fun v => ?_, fun v hv => ?_, ?_⟩
      · by_cases hv : ∃ i, name i = v
        · obtain ⟨i, rfl⟩ := hv
          exact (name.injective.extend_apply _ _ i).symm ▸ hz.1.1 i
        · exact (Function.extend_apply' (f := name) (z : Fin N → ℝ) 0 v hv).ge
      · by_cases hv' : ∃ i, name i = v
        · obtain ⟨i, rfl⟩ := hv'
          rw [name.injective.extend_apply]
          exact hz.2 i fun hi => hv (Finset.mem_image_of_mem _ hi)
        · exact Function.extend_apply' _ _ _ hv'
      · rw [Finset.sum_image name.injective.injOn]
        simp only [name.injective.extend_apply]
        exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz.2 i hi).trans hz.1.2
    have := Away.inFaces_transfer hq (hp.exchange h.nonempty_left Q) hin
    rwa [hqp] at this
  choose f hf using hback
  have hfc : Continuous f := by
    have hemb : Topology.IsEmbedding p.coord :=
      (p.continuous_coord.isClosedEmbedding p.coord_injective).isEmbedding
    refine hemb.continuous_iff.2 ?_
    show Continuous fun z => p.coord (f z)
    simp only [hf]
    refine (Away.continuous_transfer Q A h.nonempty_right).comp (continuous_pi fun v => ?_)
    by_cases hv : ∃ i, name i = v
    · obtain ⟨i, rfl⟩ := hv
      simp only [name.injective.extend_apply]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [Function.extend_apply' _ _ _ hv]
      exact continuous_const
  have hfb : Bijective f := by
    refine ⟨fun z z' e => ?_, fun w => ?_⟩
    · let R : NamedTriangulation K.stdRealization V :=
        ⟨.ofHomeomorph K (Homeomorph.refl _), name⟩
      have hR : R.faces = Pachner.exchange p.faces A Q := hK
      have key : ∀ z, transfer A Q h.nonempty_left (p.coord (f z)) = R.coord z := fun z => by
        rw [hf]
        exact Away.transfer_transfer hq (hp.exchange h.nonempty_left Q) (hR ▸ R.inFaces_coord z)
      exact R.coord_injective
        ((key z).symm.trans ((congrArg _ (congrArg p.coord e)).trans (key z')))
    · let R : NamedTriangulation K.stdRealization V :=
        ⟨.ofHomeomorph K (Homeomorph.refl _), name⟩
      have hR : R.faces = Pachner.exchange p.faces A Q := hK
      obtain ⟨z, hz⟩ := R.exists_coord_eq
        (hR.symm ▸ Away.inFaces_transfer h hp (p.inFaces_coord w))
      refine ⟨z, p.coord_injective ((hf z).trans ?_)⟩
      show transfer Q A _ (R.coord z) = _
      rw [hz]
      exact Away.transfer_transfer h hp (p.inFaces_coord w)
  let e : K.stdRealization ≃ₜ p.T.complex.stdRealization :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  refine ⟨⟨.ofHomeomorph K (e.trans p.T.toHomeomorph), name⟩, h, hK, fun w => ?_, hord, hnew⟩
  obtain ⟨z, hz⟩ := hfb.2 w
  refine ⟨z, ?_, congrArg p.T.toHomeomorph hz⟩
  rw [← hz, hf]
  let R : NamedTriangulation K.stdRealization V :=
    ⟨.ofHomeomorph K (Homeomorph.refl _), name⟩
  exact (Away.transfer_transfer hq (hp.exchange h.nonempty_left Q) (x := R.coord z)
    (hK ▸ R.inFaces_coord z)).symm

end NamedTriangulation

end DefectTQFT

end
