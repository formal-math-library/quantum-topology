/-
Paths off the surface of a target lift to a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PulledCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkLifts

/-!
# Flat lifts to a pulled cut

Twins of the list of a pulled cut go across crossed edges and slide walks between them lift, so a
path off the surface between two images is, off the surface, the image of a path of the list, and
every label of the target is reached off the surface.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_flat_lift`: preimages of paths off the surface.
* `LowDimensionalTopology.Tower.IsPulledCut.exists_flat_reach`: every label is reached.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s w w' j : ℕ} {dY d : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g G : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ} {d₁ : ℕ × List (List ℕ)}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))} {U : Set (Fin (d.1 + 1) → ℝ)}

/-- A walk map off a surface is one of the whole complex. -/
theorem IsWalkMap.of_offFaces {α β : Type*} {G : α → α → α → Prop} {F : β → β → β → Prop}
    {C : β → β → Prop} {A B : ℕ} {h : α → β} {π : α → α → List β}
    (hπ : IsWalkMap G (offFaces F C) A B h π) : IsWalkMap G F A B h π :=
  ⟨hπ.self, hπ.ends, fun a b hab => ⟨(hπ.walk a b hab).1.imp fun _ _ e => e.1,
    (hπ.walk a b hab).2⟩, fun a b c habc => (hπ.face a b c habc).imp fun _ _ _ e => e.1⟩

variable (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
  (hmark : IsMarking (listFace dY) (IsCrossed V y))
  (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
  (hG : IsStraightenedCut w' dY V y X g d P U d₁ q f₁ π₁ G)

include hY hy hmark hU hG in
/-- **A path off the surface between images lifts off it.** -/
theorem IsPulledCut.exists_flat_lift {Φ : ℕ → ℕ}
    (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l')
    (a b : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))) (ha : (a : ℕ) ∈ d₁.2.flatten)
    (hb : (b : ℕ) ∈ d₁.2.flatten)
    (hv : (f₁ a :: v).IsChain (FlatStep (listFace dY) (IsCrossed V y)))
    (hvb : (f₁ a :: v).getLast? = some (f₁ b)) :
    ∃ l, (a :: l).IsChain (fun u z => listFace d₁ u u z) ∧ (a :: l).getLast? = some b ∧
      ∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n
        (walkImage f₁ π₁ (a :: l)) (f₁ a :: v) := by
  let Step : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → Prop := fun u z => listFace d₁ u u z
  let Cross : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → Prop := fun u z =>
    u ≠ z ∧ IsTwin q u z ∧ (u : ℕ) ∈ d₁.2.flatten ∧ (z : ℕ) ∈ d₁.2.flatten
  obtain ⟨l, hl, hlb, n, hn⟩ := hU.exists_preimage a b v ha hb (hv.imp fun _ _ e => e.1) hvb
  have hmix : ∀ (l : List (Fin (d₁.1 + 1))) (a : Fin (d₁.1 + 1)), (a : ℕ) ∈ d₁.2.flatten →
      (a :: l).IsChain (fun u z => listFace d₁ u u z ∨ IsTwin q u z ∧ (z : ℕ) ∈ d₁.2.flatten) →
      (a :: l).IsChain fun u z => Step u z ∨ Cross u z := by
    intro l
    induction l with
    | nil => exact fun a _ _ => List.isChain_singleton a
    | cons z l ih =>
      intro a ha h
      obtain ⟨haz, h'⟩ := List.isChain_cons_cons.1 h
      rcases haz with hs | ⟨ht, hz⟩
      · obtain ⟨m, hm, -, -, hzm⟩ := id hs
        exact List.isChain_cons_cons.2 ⟨.inl hs, ih z (List.mem_flatten.2 ⟨m, hm, hzm⟩) h'⟩
      · refine List.isChain_cons_cons.2 ⟨?_, ih z hz h'⟩
        rcases eq_or_ne a z with e | e
        · obtain ⟨m, hm, ham⟩ := List.mem_flatten.1 ha
          exact .inl (e ▸ ⟨m, hm, ham, ham, ham⟩)
        · exact .inr ⟨e, ht, ha, hz⟩
  have hedge : ∀ u z, IsCrossed V y u z → listFace dY u u z := by
    rintro u z ⟨t, i, i', rfl, rfl, -⟩
    exact (listFace_iff_exists hY hy.label).2
      ⟨t, mem_range_self _, mem_range_self _, mem_range_self _⟩
  have hsum : ∀ m, Φ m ≤ ∑ i ∈ Finset.range (m + 1), Φ i := fun m =>
    Finset.single_le_sum (fun i _ => Nat.zero_le (Φ i)) (Finset.mem_range.2 m.lt_succ_self)
  obtain ⟨l', hl'₁, hl'₂, hl'₃, m, hm⟩ :=
    IsWalkMap.exists_flat_preimage (Step := Step) (Cross := Cross) hmark hedge
      hU.isWalkMap.of_offFaces (Φ := fun m => ∑ i ∈ Finset.range (m + 1), Φ i)
      (fun m m' h => Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
      (fun h h' hi => (hfill h h' hi).mono (hsum _))
      (fun u z e => (hU.isWalkMap.walk u z e).1.imp fun _ _ e => e.2.2)
      (fun u z e => hU.twin u z e.2.2.1 e.2.2.2 e.1 e.2.1)
      (fun {p p' c c'} k Ls Rs hp hc hwalk => by
        obtain ⟨m, hm, hml, hmove⟩ := hG.slide_lift p p' c' c k Ls Rs hp.1 hc.1.symm hp.2.1
          (Eq.symm hc.2.1) hp.2.2.1 hp.2.2.2 hc.2.2.2 hc.2.2.1 hwalk
        exact ⟨p :: m, rfl, hml, hm, hmove⟩)
      (a := a) (w := a :: l) rfl hlb (hmix l a ha hl) (hv.imp fun _ _ e => e.2) hn
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl'₁
  exact ⟨t, hl'₃, hl'₂, m, hm⟩

include hmark hU hG in
/-- **Every label is reached off the surface.** -/
theorem IsPulledCut.exists_flat_reach (z : Fin (dY.1 + 1)) (hz : (z : ℕ) ∈ dY.2.flatten) :
    ∃ (a : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d₁.2.flatten ∧
      (f₁ a :: v).IsChain (FlatStep (listFace dY) (IsCrossed V y)) ∧
      (f₁ a :: v).getLast? = some z := by
  obtain ⟨a, v, ha, hv, hvz⟩ := hU.exists_path_to z hz
  obtain ⟨b, v', hb, hv', hlast⟩ :=
    IsWalkMap.exists_flat_path_to (f := f₁)
      (Cross := fun u z => (u : ℕ) ∈ d₁.2.flatten ∧ u ≠ z) hmark
      (fun u u' h => by
        obtain ⟨p, p', k, Ls, Rs, hne, -, hp, -, hwalk⟩ := hG.exists_twin u' u (hmark.symm h)
        exact ⟨p, p', ⟨hp, hne⟩, k, Ls, Rs, hwalk⟩)
      hv hvz
  refine ⟨b, v', ?_, hv'.imp fun _ _ e => ⟨e.1, e.2.2⟩, hlast⟩
  rcases hb with rfl | ⟨q', hq'⟩
  · exact ha
  · exact hq'.1

end LowDimensionalTopology.Tower
