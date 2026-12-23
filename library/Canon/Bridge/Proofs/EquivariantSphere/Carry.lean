/-
Patterns carried along a bijection of the vertices.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.LeastPlaced

/-!
# Patterns carried along a bijection of the vertices

A bijection of the vertices which takes the tetrahedra at the edges of a pattern onto the
tetrahedra at their images, and keeps the order on each of them, carries the pattern to the other
complex together with its places and energy. Translations of a covering and changes of the finite
complex around a pattern are of this kind.

## Main definitions

* `EquivariantSphere.movePoint`: a point carried along a bijection of the vertices.
* `EquivariantSphere.Fits`: the hypothesis on a pattern, a complex and a bijection.
* `EquivariantSphere.carry`: the carried pattern.

## Main results

* `EquivariantSphere.Fits.isConnected_carry`, `EquivariantSphere.Fits.energy_carry`.
-/

open Finset

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*}

/-- A point of an edge carried along a bijection of the vertices. -/
def movePoint (f : V ≃ V) : Finset V × ℤ ≃ Finset V × ℤ :=
  f.finsetCongr.prodCongr (Equiv.refl ℤ)

/-- A moved point lies on the moved edge. -/
theorem movePoint_fst (f : V ≃ V) (x : Finset V × ℤ) :
    (movePoint f x).1 = f.finsetCongr x.1 :=
  rfl

/-- A moved point keeps its number. -/
theorem movePoint_snd (f : V ≃ V) (x : Finset V × ℤ) : (movePoint f x).2 = x.2 :=
  rfl

/-- Moved sets are contained in one another as before. -/
theorem finsetCongr_subset (f : V ≃ V) {a b : Finset V} :
    f.finsetCongr a ⊆ f.finsetCongr b ↔ a ⊆ b :=
  Finset.map_subset_map

/-- A moved set has as many elements. -/
theorem card_finsetCongr (f : V ≃ V) (a : Finset V) : (f.finsetCongr a).card = a.card :=
  Finset.card_map _

/-- Membership in a moved set. -/
theorem apply_mem_finsetCongr (f : V ≃ V) {a : Finset V} {v : V} :
    f v ∈ f.finsetCongr a ↔ v ∈ a :=
  Finset.mem_map' f.toEmbedding

/-- A statement about the elements of a moved set. -/
theorem forall_finsetCongr (f : V ≃ V) {a : Finset V} {r : V → Prop} :
    (∀ b ∈ f.finsetCongr a, r b) ↔ ∀ b ∈ a, r (f b) :=
  Finset.forall_mem_map

variable [LinearOrder V] {K L : TetraComplex V} {P : K.Pattern} {f : V ≃ V}

/-- The rim of a triangle is read in the same way after a move that keeps its order. -/
theorem rimKey_movePoint {F : Finset V} (hf : StrictMonoOn f (F : Set V)) (x : Finset V × ℤ) :
    rimKey (f.finsetCongr F) (movePoint f x) = rimKey F x := by
  have key : ∀ r : V → V → Prop, (∀ a ∈ F, ∀ b ∈ F, r (f a) (f b) ↔ r a b) →
      ((∀ a ∈ f.finsetCongr F, a ∉ f.finsetCongr x.1 → ∀ b ∈ f.finsetCongr F, r b a) ↔
        ∀ a ∈ F, a ∉ x.1 → ∀ b ∈ F, r b a) := by
    intro r hr
    simp only [forall_finsetCongr, apply_mem_finsetCongr]
    exact forall₂_congr fun a ha => imp_congr_right fun _ => forall₂_congr fun b hb => hr b hb a ha
  have h₁ := key (· ≤ ·) fun a ha b hb => hf.le_iff_le ha hb
  have h₂ := key (fun b a => a ≤ b) fun a ha b hb => hf.le_iff_le hb ha
  simp only [rimKey, movePoint_fst, movePoint_snd, h₁, h₂]

/-- The order on the rim of a triangle is kept. -/
theorem before_movePoint {F : Finset V} (hf : StrictMonoOn f (F : Set V)) (x z : Finset V × ℤ) :
    before (f.finsetCongr F) (movePoint f x) (movePoint f z) = before F x z := by
  rw [before, before, rimKey_movePoint hf, rimKey_movePoint hf]

/-- The bijection `f` takes the tetrahedra at every edge of `P` onto those of `L` at its image,
keeping the order on each. -/
structure Fits (P : K.Pattern) (L : TetraComplex V) (f : V ≃ V) : Prop where
  tetsAt_eq : ∀ x ∈ P.pts,
    L.tetsAt (f.finsetCongr x.1) = (K.tetsAt x.1).map f.finsetCongr.toEmbedding
  mono : ∀ x ∈ P.pts, ∀ s ∈ K.tetsAt x.1, StrictMonoOn f (s : Set V)

variable (h : Fits P L f) {x : Finset V × ℤ} {F : Finset V}
include h

/-- The triangles at the edge of a point correspond. -/
theorem Fits.mem_triangles_iff (hx : x ∈ P.pts) (hxF : x.1 ⊆ F) :
    f.finsetCongr F ∈ L.triangles ↔ F ∈ K.triangles := by
  rw [L.mem_triangles, K.mem_triangles]
  constructor
  · rintro ⟨s, hs, hFs, hcard⟩
    have : s ∈ L.tetsAt (f.finsetCongr x.1) :=
      Finset.mem_filter.2 ⟨hs, ((finsetCongr_subset f).2 hxF).trans hFs⟩
    rw [h.tetsAt_eq x hx, Finset.mem_map] at this
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨t, (Finset.mem_filter.1 ht).1, (finsetCongr_subset f).1 hFs,
      (card_finsetCongr f F).symm.trans hcard⟩
  · rintro ⟨s, hs, hFs, hcard⟩
    have : f.finsetCongr s ∈ L.tetsAt (f.finsetCongr x.1) := by
      rw [h.tetsAt_eq x hx]
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨hs, hxF.trans hFs⟩)
    exact ⟨_, (Finset.mem_filter.1 this).1, (finsetCongr_subset f).2 hFs,
      (card_finsetCongr f F).trans hcard⟩

/-- The order is kept on every triangle at the edge of a point. -/
theorem Fits.strictMonoOn (hi : P.IsIncidence F x) : StrictMonoOn f (F : Set V) := by
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hi.1
  exact (h.mono x hi.2.1 s (Finset.mem_filter.2 ⟨hs, hi.2.2.trans hFs⟩)).mono (by simpa using hFs)

/-- An incidence of a moved point comes from an incidence. -/
theorem Fits.exists_incidence {G : Finset V} {y : Finset V × ℤ}
    (hy : y ∈ P.pts.map (movePoint f).toEmbedding) (hG : G ∈ L.triangles) (hyG : y.1 ⊆ G) :
    ∃ F x, P.IsIncidence F x ∧ f.finsetCongr F = G ∧ movePoint f x = y := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  obtain ⟨F, rfl⟩ := f.finsetCongr.surjective G
  have hxF : x.1 ⊆ F := (finsetCongr_subset f).1 hyG
  exact ⟨F, x, ⟨(h.mem_triangles_iff hx hxF).1 hG, hx, hxF⟩, rfl, rfl⟩

/-- The pattern carried along a bijection of the vertices that fits it. -/
def carry : L.Pattern where
  pts := P.pts.map (movePoint f).toEmbedding
  partner G y := movePoint f (P.partner (f.finsetCongr.symm G) ((movePoint f).symm y))
  mem_edges y hy := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨s, hs, hxs, hcard⟩ := K.mem_edges.1 (P.mem_edges x hx)
    have : f.finsetCongr s ∈ L.tetsAt (f.finsetCongr x.1) := by
      rw [h.tetsAt_eq x hx]
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨hs, hxs⟩)
    exact L.mem_edges.2 ⟨_, (Finset.mem_filter.1 this).1, (finsetCongr_subset f).2 hxs,
      (card_finsetCongr f _).trans hcard⟩
  partner_mem G hG y hy hyG := by
    obtain ⟨F, x, hi, rfl, rfl⟩ := h.exists_incidence hy hG hyG
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Finset.mem_map_of_mem _ hi.partner.2.1
  partner_subset G hG y hy hyG := by
    obtain ⟨F, x, hi, rfl, rfl⟩ := h.exists_incidence hy hG hyG
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, movePoint_fst]
    exact (finsetCongr_subset f).2 hi.partner.2.2
  partner_partner G hG y hy hyG := by
    obtain ⟨F, x, hi, rfl, rfl⟩ := h.exists_incidence hy hG hyG
    simp only [Equiv.symm_apply_apply]
    rw [hi.partner_partner]
  partner_ne G hG y hy hyG := by
    obtain ⟨F, x, hi, rfl, rfl⟩ := h.exists_incidence hy hG hyG
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (movePoint f).injective.ne hi.partner_ne
  noncrossing G hG y hy hyG w hw hwG hwy hwp := by
    obtain ⟨F, x, hi, rfl, rfl⟩ := h.exists_incidence hy hG hyG
    obtain ⟨F', z, hi', hF, rfl⟩ := h.exists_incidence hw hG hwG
    obtain rfl := f.finsetCongr.injective hF
    have hf := h.strictMonoOn hi
    simp only [Equiv.symm_apply_apply, before_movePoint hf] at hwp ⊢
    exact P.noncrossing _ hi.1 x hi.2.1 hi.2.2 z hi'.2.1 hi'.2.2 (fun e => hwy (e ▸ rfl))
      fun e => hwp (e ▸ rfl)

/-- The points of a carried pattern. -/
theorem Fits.movePoint_mem_carry : movePoint f x ∈ (carry h).pts ↔ x ∈ P.pts :=
  Finset.mem_map' _

/-- The arcs of a carried pattern. -/
theorem Fits.partner_carry :
    (carry h).partner (f.finsetCongr F) (movePoint f x) = movePoint f (P.partner F x) := by
  show movePoint f _ = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The incidences of a carried pattern. -/
theorem Fits.isIncidence_carry_iff :
    (carry h).IsIncidence (f.finsetCongr F) (movePoint f x) ↔ P.IsIncidence F x := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hx := h.movePoint_mem_carry.1 hi.2.1
    have hxF := (finsetCongr_subset f).1 hi.2.2
    exact ⟨(h.mem_triangles_iff hx hxF).1 hi.1, hx, hxF⟩
  · exact ⟨(h.mem_triangles_iff hi.2.1 hi.2.2).2 hi.1, h.movePoint_mem_carry.2 hi.2.1,
      (finsetCongr_subset f).2 hi.2.2⟩

/-- The weight is kept. -/
theorem Fits.weight_carry : (carry h).weight = P.weight :=
  Finset.card_map _

/-- Connectedness is kept. -/
theorem Fits.isConnected_carry (hc : P.IsConnected) : (carry h).IsConnected := by
  refine ⟨hc.1.map, fun φ hφ y hy z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
  refine hc.2 (fun p => φ (movePoint f p)) (fun F p hp => ?_) x hx w hw
  have := hφ _ _ (h.isIncidence_carry_iff.2 hp)
  rwa [h.partner_carry] at this

/-- Places are carried. -/
theorem Fits.isPlacing_carry {u : Finset V × ℤ → ℝ} (hu : IsPlacing P u) :
    IsPlacing (carry h) (u ∘ (movePoint f).symm) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy z hz he hl => ?_⟩ <;>
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  · simpa using hu.pos x hx
  · simpa using hu.lt_one x hx
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
    simpa using hu.strictMono x hx w hw (f.finsetCongr.injective he) hl

/-- The coordinates of a place are carried. -/
theorem Fits.location_carry (hi : P.IsIncidence F x) (t : ℝ) (v : V) :
    location (movePoint f x).1 t (f v) = location x.1 t v := by
  have hf := (h.strictMonoOn hi).mono (Finset.coe_subset.2 hi.2.2)
  rw [location, location, movePoint_fst]
  simp only [apply_mem_finsetCongr]
  by_cases hv : v ∈ x.1
  · rw [if_pos hv, if_pos hv]
    exact if_congr ((forall_finsetCongr f).trans (forall₂_congr fun a ha => hf.le_iff_le hv ha))
      rfl rfl
  · rw [if_neg hv, if_neg hv]

/-- The lengths of the arcs are carried. -/
theorem Fits.chordAt_carry (u : Finset V × ℤ → ℝ) (hi : P.IsIncidence F x) :
    chordAt (u ∘ (movePoint f).symm) (f.finsetCongr F) (movePoint f x)
        (movePoint f (P.partner F x)) =
      chordAt u F x (P.partner F x) := by
  simp only [chordAt, chordLength, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.finsetCongr_apply, Finset.sum_map, Equiv.coe_toEmbedding, h.location_carry hi,
    h.location_carry hi.partner]

/-- **The energy is carried.** -/
theorem Fits.energy_carry (u : Finset V × ℤ → ℝ) :
    energy (carry h) (u ∘ (movePoint f).symm) = energy P u := by
  unfold energy
  refine congrArg₂ (· + ·) (congrArg (· / 2) ?_) ?_
  · refine (Finset.sum_nbij' (fun q => (f.finsetCongr q.1, movePoint f q.2))
      (fun q => (f.finsetCongr.symm q.1, (movePoint f).symm q.2))
      (fun q hq => Pattern.mem_incidences.2
        (h.isIncidence_carry_iff.2 (Pattern.mem_incidences.1 hq))) ?_ ?_ ?_ ?_).symm
    · intro q hq
      have hq' := Pattern.mem_incidences.1 hq
      rw [← f.finsetCongr.apply_symm_apply q.1, ← (movePoint f).apply_symm_apply q.2] at hq'
      exact Pattern.mem_incidences.2 (h.isIncidence_carry_iff.1 hq')
    · exact fun q _ => Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    · exact fun q _ => Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
    · intro q hq
      show _ = chordAt _ _ _ ((carry h).partner _ _)
      rw [h.partner_carry, h.chordAt_carry u (Pattern.mem_incidences.1 hq)]
  · show ∑ y ∈ P.pts.map _, _ = _
    rw [Finset.sum_map]
    simp

end EquivariantSphere

end
