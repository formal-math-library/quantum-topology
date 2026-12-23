/-
Every decorated sphere has a drawing whose equator meets like walls in like punctures.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Drawing
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Marks
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Punctures
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Rings
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Room
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Rowed
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Strands
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.TreePairs
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.TreeWords
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Proofs.Plain

/-!
# Drawings with like walls

On every decorated sphere there are two trees, one inside the other.  The circles around them are
two rows of punctures, and every wall meets them in the same way as every other wall.

## Main results

* `DefectTQFT.RTDefect.exists_isRowed`: two rows with like walls.
* `DefectTQFT.RTDefect.exists_hasLikeWalls`: a drawing with an equator and like walls.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S : StratifiedComplex (HigherLabel P E) 1}

/-- Cutting edges does not change the decorated surface. -/
theorem equivalent_of_isEdgeCut {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1}
    {B : Set (Finset ℕ)} (h : Relation.ReflTransGen (IsEdgeCut B) S S') : Equivalent S S' := by
  induction h with
  | refl => exact equivalence_equivalent.refl S
  | tail _ h ih =>
    obtain ⟨a, b, w, hab, he, -, hw, rfl⟩ := h
    exact equivalence_equivalent.trans ih ⟨isoStarEdge hab hw he⟩

/-- The words of the walls depend only on the values at the marks. -/
theorem HasWords.of_eqOn {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {M : Set ℕ}
    {N : Set (List ℕ)} {α : Type*} {f g : ℕ → α} (h : HasWords S M f N) (hfg : Set.EqOn f g M) :
    HasWords S M g N where
  nodup := h.nodup
  mem_iff := h.mem_iff
  eq_of_mem := h.eq_of_mem
  isChain := h.isChain
  exists_line := h.exists_line
  exists_isArc := h.exists_isArc
  map_eq l hl l' hl' w hw hw' hc := by
    have key (l) (hl : l ∈ N) : l.map f = l.map g := List.map_congr_left fun q hq =>
      hfg ((h.mem_iff q).1 ⟨l, hl, hq⟩).1
    rw [← key l hl, ← key l' hl']
    exact h.map_eq l hl l' hl' w hw hw' hc

/-- **On every decorated sphere there are two rows that meet like walls in the same way.** -/
theorem exists_isRowed (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hI : ∀ i, i ∈ I ↔ ∃ s, S.label s = some ⟨3, i⟩)
    (hw : ∃ v ∈ S.vertices, ∀ c, S.label {v} ≠ some ⟨3, c⟩) :
    ∃ (R : StratifiedComplex (HigherLabel P E) 1) (left right : ℕ) (row : Bool → List ℕ)
      (X : ℕ → StrandLabel P E I) (N : Set (List ℕ)), Equivalent S R ∧
        IsRowed R left right row X ∧
          HasWords R (rowMarks R row) (fun v => (decide (v ∈ row true), X v)) N := by
  obtain ⟨R, A, B, h₁, h₂⟩ := exists_isTreePair hS hI
  obtain ⟨R', a, x, y, t, h₃, h₄, h₅⟩ := h₂.exists_hasRoom
  obtain ⟨S₁, c, l, S₂, d, u, h⟩ := h₄.exists_areRings h₅
  have hw' : ∃ v ∈ R'.vertices, ∀ c, R'.label {v} ≠ some ⟨3, c⟩ := by
    obtain ⟨v, hv, hw⟩ := hw
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨s, hs⟩ := Equivalent.exists_label (equivalence_equivalent.trans h₁ h₃) ⟨_, hz⟩
    have hs' : s ∈ R'.faces := mem_faces.2 (by rw [hs]; rfl)
    obtain ⟨u, hu⟩ := nonempty_of_mem_faces hs'
    refine ⟨u, mem_vertices_of_mem hs' hu, fun c hc => ?_⟩
    rcases frontier_of_isModelledAt (higherData P E).exists_isDefectSphere R'
      h₄.isDefectSphere.1 hs (Finset.singleton_subset_iff.2 hu) hc with h | h
    · exact hw c (hz.trans (congrArg some h.symm))
    · exact absurd (i.le_last) (not_le.2 h)
  have hR : Equivalent R' S₂ := equivalence_equivalent.trans
    (equivalent_of_isEdgeCut h.lower.isEdgeCut) (equivalent_of_isEdgeCut h.upper.isEdgeCut)
  obtain ⟨X, hl, hu, hX⟩ := h.exists_hasStrands hw'
  obtain ⟨N, hN⟩ := h.exists_hasWords hl hu
  exact ⟨S₂, _, _, _, X, N, equivalence_equivalent.trans h₁ (equivalence_equivalent.trans h₃ hR),
    h.isRowed hl hu hX, hN⟩

/-- **Every decorated sphere has a drawing with an equator and like walls.** -/
theorem exists_hasLikeWalls {c : StratifiedComplex.Class (HigherLabel P E) 1}
    (hc : c ∈ defectSpheres P E) :
    ∃ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (_ : IsEquator d left right back), StratifiedComplex.Class.mk d.sphere = c ∧
        HasLikeWalls d.around d.sphere d.strand := by
  obtain ⟨S, rfl, hS⟩ := hc
  by_cases hw : ∀ v ∈ S.vertices, ∃ c, S.label {v} = some ⟨3, c⟩
  · exact exists_plain_equator hS hw
  push Not at hw
  have hfin : {i : ι | ∃ s, S.label s = some ⟨3, i⟩}.Finite := by
    let g (i : ι) : Option (Σ i, HigherLabel P E i) := some ⟨3, i⟩
    have hg : Function.Injective g := fun i j h =>
      eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2
    refine ((S.finite_faces.image S.label).preimage hg.injOn).subset fun i ⟨s, hs⟩ => ⟨s, ?_, hs⟩
    exact mem_faces.2 (by rw [hs]; rfl)
  obtain ⟨R, left, right, row, X, N, hR, h, hN⟩ :=
    exists_isRowed (I := hfin.toFinset) hS (by simp) hw
  obtain ⟨Q, row', hQ, h', hr, hrow, hN'⟩ := h.exists_marks hN
  have hSQ : Equivalent S Q := equivalence_equivalent.trans hR hQ
  have hN := hN'.of_eqOn (g := fun v => (decide (v ∈ row' true), X v)) fun v ⟨b, hv⟩ => by
    have := hrow true v
    have := (hrow b v).1 hv
    simp_all
  obtain ⟨d, back, hd, hI, rfl, rfl, hX⟩ := h'.exists_isEquator
    (isRealisable_of_isDefectSphere (D := higherData P E) h'.isDefectSphere) (fun i => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨Equivalent.exists_label hSQ, Equivalent.exists_label
      (equivalence_equivalent.symm hSQ)⟩) hr
  generalize hfin.toFinset = J at *
  subst hI
  exact ⟨d, left, right, back, hd, class_mk_eq_mk_iff.2 (equivalence_equivalent.symm hSQ),
    HasWords.hasLikeWalls d hX hN⟩

end DefectTQFT.RTDefect

end
