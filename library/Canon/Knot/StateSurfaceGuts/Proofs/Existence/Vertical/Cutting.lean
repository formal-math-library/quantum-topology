/-
The cuts of the slabs and balls by surfaces straight at the discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.SkeinStructure.Guts.DiscChords

/-!
# Cuttings of a disc system

A surface that is a product in wide slabs meets each disc in chords, which a homeomorphism of the
disc makes straight, and cuts the balls along squares, its walls, with their vertical sides on
such chords or on the parabolic part.

## Main definitions

* `SkeinStructure.Guts.Chords`: straightened chords of a surface on the discs.
* `SkeinStructure.Guts.Walls`: its walls in the balls.

## Main results

* `SkeinStructure.Guts.exists_straight_chords`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The chords of `S` on the discs: in the slabs of height `2` it is their product, and in each
disc a homeomorphism carries them, with their parameters, to segments. -/
structure Chords (D : DiscSystem P m) (S : Set X) where
  /-- The number of chords. -/
  count : ℕ
  /-- The disc of a chord. -/
  disc : Fin count → Fin m
  /-- The chord. -/
  chord : Fin count → C(I, closedBall (0 : ℂ) 1)
  /-- The straightening of a disc. -/
  straight : Fin m → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
  isEmbedding_chord : ∀ k, IsEmbedding (chord k)
  norm_chord : ∀ k u, ‖(chord k u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1
  disjoint_chord : Pairwise fun k l => disc k = disc l →
    Disjoint (range (chord k)) (range (chord l))
  slab_mem_iff : ∀ i z (t : ℝ), |t| ≤ 2 →
    (D.slab i (z, t) ∈ S ↔ ∃ k, disc k = i ∧ z ∈ range (chord k))
  im_pos : ∀ k u, u = 0 ∨ u = 1 → 0 < ((chord k u : ℂ) ^ D.sides (disc k)).im
  notMem_component : ∀ k, chord k 1 ∉ connectedComponentIn (D.edges (disc k)) (chord k 0)
  straight_rim : ∀ i (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → straight i z = z
  straight_chord : ∀ k u, (straight (disc k) (chord k u) : ℂ) =
    AffineMap.lineMap (chord k 0 : ℂ) (chord k 1 : ℂ) (u : ℝ)

namespace Chords

variable {D : DiscSystem P m} {S : Set X} (K : Chords D S)

/-- A point of a chord in the slab lies in the surface. -/
theorem slab_chord_mem (k : Fin K.count) (u : I) {t : ℝ} (ht : |t| ≤ 2) :
    D.slab (K.disc k) (K.chord k u, t) ∈ S :=
  (K.slab_mem_iff _ _ t ht).2 ⟨k, rfl, mem_range_self u⟩

/-- A chord on a side, or the reverse, is the vertical side of a square. -/
def IsEnd (c : C(I, X)) (k : Fin K.count) (b : Bool) : Prop :=
  (∀ u, c u = D.side (K.disc k) b (K.chord k u)) ∨
    ∀ u, c u = D.side (K.disc k) b (K.chord k (unitInterval.symm u))

end Chords

/-- The walls of `S` in the balls: squares with their horizontal sides in `P`, and each vertical
side a chord on a side or an arc of the parabolic part between different circles, all two-sided in
the balls. -/
structure Walls {D : DiscSystem P m} {S : Set X} (K : Chords D S) where
  /-- The number of walls. -/
  count : ℕ
  /-- The wall. -/
  wall : Fin count → C(I × I, X)
  isEmbedding_wall : ∀ k, IsEmbedding (wall k)
  wall_mem_iff : ∀ k p, wall k p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  iUnion_wall : (⋃ k, range (wall k)) = S ∩ D.cut
  disjoint_wall : Pairwise fun k l => Disjoint (range (wall k)) (range (wall l))
  side_end : ∀ k p i b z, wall k p = D.side i b z → p.1 = 0 ∨ p.1 = 1
  parabolic_end : ∀ k p, wall k p ∈ parabolic P → p.1 = 0 ∨ p.1 = 1
  vertical : ∀ k a, a = 0 ∨ a = 1 →
    (∃ l b, K.IsEnd ((wall k).comp ⟨fun u => (a, u), by fun_prop⟩) l b) ∨
      ((∀ u, wall k (a, u) ∈ parabolic P ∧ ∀ i b z, wall k (a, u) ≠ D.side i b z) ∧
        ¬ JoinedIn (P ∩ parabolic P) (wall k (a, 0)) (wall k (a, 1)))
  collar : ∀ k, ∃ c : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding c ∧ range c ⊆ D.cut ∧
    IsOpen (Subtype.val ⁻¹' range c : Set D.cut) ∧ (range fun z => c (z, 0)) = range (wall k)

/-- **Finitely many arcs on the discs are straightened together.** -/
theorem exists_straight_chords (D : DiscSystem P m) {S : Set X} {κ : Type*} [Finite κ]
    (di : κ → Fin m) (α : κ → C(I, closedBall (0 : ℂ) 1)) (hα : ∀ k, IsEmbedding (α k))
    (hrim : ∀ k u, ‖(α k u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun k l => di k = di l → Disjoint (range (α k)) (range (α l)))
    (hS : ∀ i z (t : ℝ), |t| ≤ 2 →
      (D.slab i (z, t) ∈ S ↔ ∃ k, di k = i ∧ z ∈ range (α k)))
    (him : ∀ k u, u = 0 ∨ u = 1 → 0 < ((α k u : ℂ) ^ D.sides (di k)).im)
    (hne : ∀ k, α k 1 ∉ connectedComponentIn (D.edges (di k)) (α k 0)) :
    Nonempty (Chords D S) := by
  classical
  have := Fintype.ofFinite κ
  have hΦ : ∀ i, ∃ Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) ∧ ∀ k, di k = i →
        Φ '' range (α k) = {z : closedBall (0 : ℂ) 1 | chordMap (α k 0) (α k 1) z = 0} :=
    fun i => by
    let e := Fintype.equivFin {k // di k = i}
    obtain ⟨Φ, h1, h2⟩ := exists_homeomorph_chords (fun j => α (e.symm j).1) (fun j => hα _)
      (fun j => hrim _) fun j j' h =>
        hd (fun h' => h (e.symm.injective (Subtype.ext h'))) ((e.symm j).2.trans (e.symm j').2.symm)
    exact ⟨Φ, h1, fun k hk => by simpa using h2 (e ⟨k, hk⟩)⟩
  choose Φ hΦrim hΦline using hΦ
  have hp : ∀ k, ‖(α k 0 : ℂ)‖ = 1 ∧ ‖(α k 1 : ℂ)‖ = 1 ∧ (α k 0 : ℂ) ≠ α k 1 := fun k =>
    ⟨(hrim k 0).2 (Or.inl rfl), (hrim k 1).2 (Or.inr rfl), fun h =>
      zero_ne_one (α := I) ((hα k).injective (Subtype.ext h))⟩
  have hseg : ∀ k (z : closedBall (0 : ℂ) 1), chordMap (α k 0) (α k 1) z = 0 ↔
      ∃ u : I, AffineMap.lineMap (α k 0 : ℂ) (α k 1 : ℂ) (u : ℝ) = (z : ℂ) := fun k z => by
    have h := Set.ext_iff.1 (setOf_chordMap_eq_zero (hp k).1 (hp k).2.1 (hp k).2.2) z
    rw [segment_eq_image_lineMap] at h
    exact ⟨fun hz => let ⟨u, hu, e⟩ := h.1 ⟨z.2, hz⟩; ⟨⟨u, hu⟩, e⟩,
      fun ⟨u, e⟩ => (h.2 ⟨u, u.2, e⟩).2⟩
  have hline : ∀ k (u : I), AffineMap.lineMap (α k 0 : ℂ) (α k 1 : ℂ) (u : ℝ) ∈
      closedBall (0 : ℂ) 1 := fun k u =>
    (convex_closedBall 0 1).lineMap_mem (α k 0).2 (α k 1).2 u.2
  let ℓ : ∀ _ : κ, C(I, closedBall (0 : ℂ) 1) := fun k =>
    ⟨fun u => ⟨AffineMap.lineMap (α k 0 : ℂ) (α k 1 : ℂ) (u : ℝ), hline k u⟩, by fun_prop⟩
  let β : κ → C(I, closedBall (0 : ℂ) 1) := fun k => ((Φ (di k)).symm : C(_, _)).comp (ℓ k)
  have hβend : ∀ k u, u = 0 ∨ u = 1 → β k u = α k u := by
    intro k u hu
    refine (Φ (di k)).symm_apply_eq.2 ?_
    rw [hΦrim _ _ ((hrim k u).2 hu)]
    rcases hu with rfl | rfl <;> exact Subtype.ext (by simp [ℓ])
  have hβi : ∀ k, Function.Injective (β k) := fun k u v h =>
    Subtype.ext (AffineMap.lineMap_injective ℝ (hp k).2.2
      (congrArg Subtype.val ((Φ (di k)).symm.injective h)))
  have hβr : ∀ k, range (β k) = range (α k) := fun k => by
    refine (Φ (di k)).injective.image_injective ?_
    rw [hΦline _ k rfl, ← range_comp]
    ext z
    simp only [β, mem_range, Function.comp_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_coe, Homeomorph.apply_symm_apply, mem_ofPred_eq, hseg]
    exact exists_congr fun u => Subtype.ext_iff
  let e := (Fintype.equivFin κ).symm
  refine ⟨{
    count := Fintype.card κ
    disc := fun k => di (e k)
    chord := fun k => β (e k)
    straight := Φ
    isEmbedding_chord := fun k => ((β _).continuous.isClosedEmbedding (hβi _)).isEmbedding
    norm_chord := fun k u => ?_
    disjoint_chord := fun k l h hkl => by
      rw [hβr, hβr]
      exact hd (e.injective.ne h) hkl
    slab_mem_iff := fun i z t ht => by
      rw [hS i z t ht]
      simp only [hβr]
      exact ⟨fun ⟨k, h⟩ => ⟨e.symm k, by simpa using h⟩, fun ⟨k, h⟩ => ⟨e k, h⟩⟩
    im_pos := fun k u hu => by
      rw [hβend _ u hu]
      exact him _ u hu
    notMem_component := fun k => by
      rw [hβend _ 1 (Or.inr rfl), hβend _ 0 (Or.inl rfl)]
      exact hne _
    straight_rim := hΦrim
    straight_chord := fun k u => ?_ }⟩
  · obtain ⟨v, hv⟩ := (hβr (e k)).subset (mem_range_self u)
    rw [← hv, hrim]
    constructor <;> intro h
    · rwa [hβi _ (hv.symm.trans (hβend _ v h).symm)]
    · have : α (e k) v = α (e k) u := hv.trans (hβend _ u h)
      rwa [(hα _).injective this]
  · rw [hβend _ 0 (Or.inl rfl), hβend _ 1 (Or.inr rfl)]
    exact congrArg Subtype.val ((Φ _).apply_symm_apply _)

end SkeinStructure.Guts

end
