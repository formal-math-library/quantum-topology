/-
The strands at the vertices of two rows on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Trees
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureSet

/-!
# The strands of the rows around two trees

The new vertices of the rows around two trees lie on edges.  If the edge is in a wall, the vertex
gets the strand of this wall, with the sign that tells whether the wall runs into the tree.

## Main results

* `DefectTQFT.RTDefect.AreRings.exists_hasStrands`: the strands of both rows and of the points of
  lines.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe u v

namespace DefectTQFT.RTDefect

/-- When edges are cut, there are no new labels. -/
theorem exists_label_of_isEdgeCut {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1}
    {B : Set (Finset ℕ)} (h : Relation.ReflTransGen (IsEdgeCut B) S S') {s : Finset ℕ}
    {x : Σ i, L i} (hs : S'.label s = some x) : ∃ s, S.label s = some x := by
  induction h generalizing s with
  | refl => exact ⟨s, hs⟩
  | tail _ h ih =>
    obtain ⟨a, b, w, -, -, -, -, rfl⟩ := h
    rw [label_starEdge, starLabel] at hs
    split_ifs at hs
    exact ih hs

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S₁ S₂ : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a x y : ℕ} {t : ℕ → ℕ}
  {c d : List (ℕ × ℕ)} {l u : ℕ × ℕ → ℕ}

/-- The strands of the walls at different vertices on edges. -/
theorem exists_hasStrands_of_injOn (Y : StrandLabel P E I)
    (hI : ∀ s w, S.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I)
    (hl : Set.InjOn l {e | e ∈ c}) : ∃ X : ℕ → StrandLabel P E I, HasStrands S c l X := by
  classical
  have key (v : ℕ) : ∃ X : StrandLabel P E I, ∀ e ∈ c, l e = v → ∀ w,
      S.label {e.1, e.2} = some ⟨2, w⟩ →
        ∃ h h', X = .inr (⟨w, h, h'⟩, if IsInward S e.1 e.2 then 1 else -1) := by
    by_cases h : ∃ e ∈ c, l e = v ∧ ∃ w, S.label {e.1, e.2} = some ⟨2, w⟩
    · obtain ⟨e, he, rfl, w, hw⟩ := h
      refine ⟨.inr (⟨w, hI _ _ hw⟩, if IsInward S e.1 e.2 then 1 else -1),
        fun e' he' h w' hw' => ?_⟩
      obtain rfl := hl he' he h
      obtain rfl := eq_of_heq (Sigma.mk.inj (Option.some.inj (hw.symm.trans hw'))).2
      exact ⟨(hI _ _ hw).1, (hI _ _ hw).2, rfl⟩
    · exact ⟨Y, fun e he h' w hw => absurd ⟨e, he, h', w, hw⟩ h⟩
  choose X hX using key
  exact ⟨X, fun e he => hX _ e he rfl⟩

/-- **Strands of the rows around two trees.** -/
theorem AreRings.exists_hasStrands (h : AreRings S I A B a x y t S₁ c l S₂ d u)
    (hw : ∃ v ∈ S.vertices, ∀ c, S.label {v} ≠ some ⟨3, c⟩) :
    ∃ X : ℕ → StrandLabel P E I, HasStrands S ((a, y) :: c ++ [(a, x)]) l X ∧
      HasStrands S₁ ((a, l (a, y)) :: d ++ [(a, l (a, x))]) u X ∧
        ∀ p x, S.label {p} = some ⟨1, x⟩ → ∃ h, X p = .inl ⟨x, h⟩ := by
  classical
  have hS := h.isDefectSphere
  have hW (s w) (hs : S.label s = some ⟨2, w⟩) : w.source ∈ I ∧ w.target ∈ I :=
    ⟨(h.mem_regions _).2 (exists_regions_of_wall P E hS.1 ⟨s, hs⟩ (.inl rfl)),
      (h.mem_regions _).2 (exists_regions_of_wall P E hS.1 ⟨s, hs⟩ (.inr rfl))⟩
  have hL (p x) (hp : S.label {p} = some ⟨1, x⟩) : loopRegions x.region ⊆ I := fun r hr =>
    (h.mem_regions r).2 (exists_label_of_mem_loopRegions hS hp hr)
  -- one strand
  obtain ⟨Y⟩ : Nonempty (StrandLabel P E I) := by
    obtain ⟨v, hv, hw⟩ := hw
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hv)
    fin_cases i
    · exact z.elim
    · exact ⟨.inl ⟨z, hL _ _ hz⟩⟩
    · exact ⟨.inr (⟨z, hW _ _ hz⟩, 1)⟩
    · exact absurd hz (hw z)
  obtain ⟨X₁, h₁⟩ := exists_hasStrands_of_injOn Y hW h.lower.injOn
  obtain ⟨X₂, h₂⟩ := exists_hasStrands_of_injOn Y (fun s w hs =>
    (exists_label_of_isEdgeCut h.lower.isEdgeCut hs).elim fun s => hW s w) h.upper.injOn
  have key (p : ℕ) : ∃ X : StrandLabel P E I, ∀ x, S.label {p} = some ⟨1, x⟩ →
      ∃ h, X = .inl ⟨x, h⟩ := by
    by_cases hp : ∃ x, S.label {p} = some ⟨1, x⟩
    · obtain ⟨x, hx⟩ := hp
      refine ⟨.inl ⟨x, hL p x hx⟩, fun x' hx' => ?_⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
      exact ⟨_, rfl⟩
    · exact ⟨Y, fun x hx => absurd ⟨x, hx⟩ hp⟩
  choose X₃ h₃ using key
  refine ⟨fun v => if v ∈ S.vertices then X₃ v else if v ∈ S₁.vertices then X₁ v else X₂ v,
    fun e he w hw => ?_, fun e he w hw => ?_, fun p x hp => ?_⟩
  · have hl := (h.lower.mem_vertices_iff (l e)).2 (.inr ⟨e, he, rfl⟩)
    simp only [if_neg (h.lower.notMem e he), if_pos hl]
    exact h₁ e he w hw
  · have hu := h.upper.notMem e he
    simp only [if_neg hu, if_neg fun h' => hu ((h.lower.mem_vertices_iff _).2 (.inl h'))]
    exact h₂ e he w hw
  · have hp' : p ∈ S.vertices := mem_faces.2 (by rw [hp]; rfl)
    simp only [if_pos hp']
    exact h₃ p x hp

end DefectTQFT.RTDefect
