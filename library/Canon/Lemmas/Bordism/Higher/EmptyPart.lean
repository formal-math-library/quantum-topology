import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.BoxImage

/-!
# When a part of a family of bordisms decides whether it is empty

A family of structured bordisms with a single interval in some direction that keeps away from the
outer intervals of the directions before it lies over every point of the remaining directions or
is empty.  So it is empty as soon as its part over a smaller box is, and as soon as one of its
pullbacks is.

## Main results

* `HigherBord.StableStrTuple.eq_empty_of_reindex`: parts over smaller boxes.
* `HigherBord.StableStrTuple.eq_empty_of_spatial`: pullbacks.
-/

open Bundle

namespace HigherBord.StableStrTuple

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d m l l' : ℕ} {k k' : Fin d → ℕ}

/-- A structured simplex is empty when its graph is. -/
theorem _root_.HigherBord.StrSimplex.M_eq_empty_of_graphInf_eq_empty {r : ℕ}
    (σ : StrSimplex F E r n d k l) (h : σ.graphInf = ∅) : σ.M = ∅ :=
  Set.image_eq_empty.1 (σ.image_graphInf.symm.trans (by rw [h, Set.image_empty]))

/-- A structured simplex has an empty graph when it is empty. -/
theorem _root_.HigherBord.StrSimplex.graphInf_eq_empty_of_M_eq_empty {r : ℕ}
    (σ : StrSimplex F E r n d k l) (h : σ.M = ∅) : σ.graphInf = ∅ :=
  Set.image_eq_empty.1 (σ.image_graphInf.trans (by rw [h, Set.image_empty]))

/-- An entry that keeps away from the outer intervals of the directions before `i`. -/
abbrev KeepsInside (p : StableStrTuple F E n d m k l) (β : Fin m) (i : Fin d) : Prop :=
  ∀ z ∈ p.1.2 β, ∀ i' < i, (p.1.1 i').b 0 z.1.1.2.2 ≤ z.1.1.2.1 i' ∧
    z.1.1.2.1 i' ≤ (p.1.1 i').a (Fin.last (k i')) z.1.1.2.2

/-- With a single interval in the direction `i`, an entry that keeps away from the outer intervals of
the directions before `i` is empty when a pullback of it is. -/
theorem eq_empty_of_spatial {i : Fin d} (hk : k i = 0) (p : StableStrTuple F E n d m k l)
    {β : Fin m} (hout : p.KeepsInside β i) (f : Fin (l' + 1) → Fin (l + 1))
    (h : (p.spatial f).1.2 β = ∅) : p.1.2 β = ∅ := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hG]
  refine σ.graphInf_eq_empty_of_M_eq_empty
    (σ.toPBordSimplex.eq_empty_of_spatial_eq_empty i (fun x hx => ?_) (fun x hx i' hi' => ?_) f ?_)
  · have hb := σ.subset_box x hx i
    have hl : Fin.last (k i) = 0 := Fin.ext (by simp [hk])
    rw [hl] at hb
    exact ⟨0, hb.1.le, hb.2.le⟩
  · have hz := hout _ (hG ▸ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩ :
      (((x.toInf, (extendZero r 0, 0)), σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) :
        GraphInf F E d l) ∈ p.1.2 β) i' hi'
    rwa [← hI] at hz
  · refine (σ.spatial f).M_eq_empty_of_graphInf_eq_empty ?_
    rw [σ.graphInf_spatial f, hG]
    exact h

/-- With a single interval in the direction `i`, an entry that keeps away from the outer intervals of
the directions before `i` is empty when its part over a smaller box is, unless the box is smaller in
those directions. -/
theorem eq_empty_of_reindex {i : Fin d} (hk : k i = 0) (p : StableStrTuple F E n d m k l)
    {β : Fin m} (hout : p.KeepsInside β i) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (hg : ∀ i' < i, g i' 0 = 0 ∧ g i' (Fin.last (k' i')) = Fin.last (k i'))
    (h : (p.reindex g).1.2 β = ∅) : p.1.2 β = ∅ := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  have hmem : ∀ x (hx : x ∈ σ.M), (((x.toInf, (extendZero r 0, 0)),
      σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) : GraphInf F E d l) ∈ p.1.2 β := fun x hx =>
    hG ▸ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  have hout' : ∀ x ∈ σ.M, ∀ i' < i, (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧
      x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2 := fun x hx i' hi' => by
    have hz := hout _ (hmem x hx) i' hi'
    rwa [← hI] at hz
  rw [← hG]
  refine σ.graphInf_eq_empty_of_M_eq_empty (by_contra fun hne => ?_)
  have h1 := (σ.toPBordSimplex.eq_empty_or_image_upperCoords_eq i (fun x hx => by
    have hb := σ.subset_box x hx i
    rw [show Fin.last (k i) = 0 from Fin.ext (by simp [hk])] at hb
    exact ⟨0, hb.1.le, hb.2.le⟩) hout').resolve_left hne
  let J := fun i => (σ.I i).reindex (g i)
  let s : ExtSimplex l := ExtSimplex.vertex 0
  let q : (Fin d → ℝ) × ExtSimplex l :=
    (fun i => ((J i).a 0 s + (J i).b (Fin.last (k' i)) s) / 2, s)
  have hq : q ∈ boxFamily J := fun i => by
    have hab : (J i).a 0 s < (J i).b (Fin.last (k' i)) s :=
      ((J i).lt 0 s).trans_le ((J i).b_mono 0 _ (Fin.zero_le _) s)
    change (J i).a 0 s < ((J i).a 0 s + (J i).b (Fin.last (k' i)) s) / 2 ∧
      ((J i).a 0 s + (J i).b (Fin.last (k' i)) s) / 2 < (J i).b (Fin.last (k' i)) s
    constructor <;> linarith
  obtain ⟨x, hx, hxq⟩ := h1.superset ⟨q, boxFamily_reindex_subset σ.I g hq, rfl⟩
  have hx3 : x.2.2 = q.2 := congrArg (fun t => t.2) hxq
  refine (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨hmem x hx, fun i' => ?_⟩
  show ((p.1.1 i').reindex (g i')).a 0 x.2.2 < x.2.1 i' ∧
    x.2.1 i' < ((p.1.1 i').reindex (g i')).b (Fin.last (k' i')) x.2.2
  rw [← hI]
  by_cases hi' : i ≤ i'
  · have hx2 : x.2.1 i' = q.1 i' := congrFun (congrArg (fun t => t.1) hxq) ⟨i', hi'⟩
    rw [hx2, hx3]
    exact hq i'
  · have ho := hout' x hx i' (not_le.1 hi')
    obtain ⟨g0, g1⟩ := hg i' (not_le.1 hi')
    show (σ.I i').a (g i' 0) x.2.2 < x.2.1 i' ∧ x.2.1 i' < (σ.I i').b (g i' (Fin.last (k' i'))) x.2.2
    rw [g0, g1]
    exact ⟨((σ.I i').lt 0 _).trans_le ho.1, ho.2.trans_lt ((σ.I i').lt _ _)⟩

end HigherBord.StableStrTuple
