import Canon.DefectTQFT.Bord.DefectData.Witnesses.Representative
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.FurtherNotions.RTDefect.LostStrata

/-!
# The walls that can be deleted

A surface stratum whose deletion leaves a bordism between the same surfaces is closed: it contains
the faces of its simplices, so that it ends on no line and passes through no point, and it does not
reach the ends of the bordism.

* `FurtherNotions.RTDefect.IsWallUnion`: whole surface strata with one label.
* `FurtherNotions.RTDefect.mem_of_subset_of_isFilling`: it contains the faces of its simplices.
* `FurtherNotions.RTDefect.notMem_ends_of_isFilling`: it has no vertex on the ends.
* `FurtherNotions.RTDefect.label_beside_of_isFilling`: all simplices beside it lie in one region.
-/

noncomputable section

open Finset

universe u

namespace FurtherNotions.RTDefect

open DefectTQFT DefectTQFT.RTDefect StratifiedComplex

variable {D : DefectData.{u} 3} {M N : DefectObj D} {P P' : DefectBordism M N}
  {F : Finset (Finset ℕ)} {x : D.Label 2} {r : D.Label 3}

/-- The simplices `F` make up one or more connected surface strata of the bordism `P` with the
label `x`: with a simplex of the stratum they contain its faces and cofaces there. -/
def IsWallUnion (P : DefectBordism M N) (F : Finset (Finset ℕ)) (x : D.Label 2) : Prop :=
  F.Nonempty ∧ (∀ s ∈ F, P.complex.label s = some ⟨2, x⟩) ∧
    ∀ s ∈ F, ∀ t, P.complex.label t = some ⟨2, x⟩ → (s ⊆ t ∨ t ⊆ s) → t ∈ F

/-- At a vertex off the strata `F` and off the regions, filling them in leaves the class of the
link. -/
theorem equivalent_link_of_isFilling (h : IsFilling P P' F r) {v : ℕ} (hv : {v} ∉ F)
    {y : Σ i, D.Label i} (hy : P.complex.label {v} = some y) (hy3 : y.1 ≠ 3) :
    Equivalent (P.complex.link v) (P'.complex.link v) := by
  obtain ⟨hin, hout, hlab, hor⟩ := h
  by_cases h1 : v ∈ P.inMap '' M.complex.vertices
  · obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨e, -⟩ := P.cone_in a ha
    obtain ⟨e', -⟩ := P'.cone_in a ha
    rw [hin] at e'
    exact ⟨e.trans e'.symm⟩
  by_cases h2 : v ∈ P.outMap '' N.complex.vertices
  · obtain ⟨a, ha, rfl⟩ := h2
    obtain ⟨e, -⟩ := P.cone_out a ha
    obtain ⟨e', -⟩ := P'.cone_out a ha
    rw [hout] at e'
    exact ⟨e.trans e'.symm⟩
  have hy' : P'.complex.label {v} = some y := (hlab {v}).trans ((if_neg hv).trans hy)
  obtain ⟨j, z⟩ := y
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i.castSucc = j := Fin.exists_castSucc_eq.2 hy3
  obtain ⟨S, hS⟩ := Quot.exists_rep
    (D.adjacency i z (if (i : ℕ) = 0 then P.complex.orient {v} else 1))
  have e := (DefectDataSanity.isModelledAt_iff hy hS).1
    (P.isModelled v (mem_faces.2 (by rw [hy]; rfl)) h1 h2)
  have e' := (DefectDataSanity.isModelledAt_iff hy' (by rw [hor {v} (Or.inl hv)]; exact hS)).1
    (P'.isModelled v (mem_faces.2 (by rw [hy']; rfl)) (by rwa [hin]) (by rwa [hout]))
  rw [hor {v} (Or.inl hv)] at e'
  exact equivalence_equivalent.trans e (equivalence_equivalent.symm e')

variable (h : IsFilling P P' F r) (hF : IsWallUnion P F x)

include h hF

/-- The vertices of the strata that are deleted lie in them. -/
theorem singleton_mem_of_isFilling {s : Finset ℕ} (hs : s ∈ F) {v : ℕ} (hv : v ∈ s) : {v} ∈ F := by
  by_contra hvF
  have hlab := h.2.2.1
  have hsx := hF.2.1 s hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P.complex.isSome_of_subset (by rw [hsx]; rfl)
    (singleton_subset_iff.2 hv) (singleton_nonempty v))
  have hy2 : y.1 < 2 := (P.frontier hsx (singleton_subset_iff.2 hv) hy).resolve_left fun hyx =>
    hvF (hF.2.2 s hs {v} (hy.trans (congrArg some hyx)) (Or.inr (singleton_subset_iff.2 hv)))
  obtain ⟨e⟩ := equivalent_link_of_isFilling h hvF hy fun h3 => by simp [h3] at hy2
  have hne : s.erase v ≠ ∅ := fun h0 =>
    hvF (((erase_eq_empty_iff _ _).1 h0).resolve_left (ne_empty_of_mem hv) ▸ hs)
  have hlink : ∀ (Q : DefectBordism M N) (u : Finset ℕ), (Q.complex.link v).label u =
      if v ∈ u ∨ u = ∅ then none else Q.complex.label (insert v u) := fun _ _ => rfl
  have hFsome : ∀ t ∈ F, (P.complex.label t).isSome := fun t ht => by rw [hF.2.1 t ht]; rfl
  have key := label_eq_of_iso (x := ⟨2, x⟩) e (Set.ext fun u => by
      rw [mem_faces, mem_faces, hlink, hlink]
      split_ifs
      · rfl
      · rw [hlab]
        split_ifs with hu
        · exact iff_of_true rfl (hFsome _ hu)
        · rfl) (fun u hu => by
      rw [hlink] at hu ⊢
      split_ifs at hu ⊢
      rw [hlab] at hu
      split_ifs at hu
      · simp at hu
      · exact hu) (fun u w huw hu hw => by
      rw [hlink] at hu hw
      rw [hlink, hlink]
      split_ifs at hu hw ⊢
      rw [hlab, hlab]
      have hiff : insert v u ∈ F ↔ insert v w ∈ F :=
        ⟨fun hm => hF.2.2 _ hm _ hw (Or.inl (insert_subset_insert v huw)),
          fun hm => hF.2.2 _ hm _ hu (Or.inr (insert_subset_insert v huw))⟩
      by_cases hm : insert v u ∈ F
      · rw [if_pos hm, if_pos (hiff.1 hm)]
      · rw [if_neg hm, if_neg fun h' => hm (hiff.2 h'), hu, hw]) (s := s.erase v) (by
      rw [hlink, if_neg (not_or.2 ⟨notMem_erase v s, hne⟩), insert_erase hv, hsx])
  rw [hlink, if_neg (not_or.2 ⟨notMem_erase v s, hne⟩), insert_erase hv, hlab, if_pos hs] at key
  simp at key

/-- The strata that are deleted contain the faces of their simplices: they end on no line and pass
through no point. -/
theorem mem_of_subset_of_isFilling {s t : Finset ℕ} (hs : s ∈ F) (hts : t ⊆ s) (ht : t.Nonempty) :
    t ∈ F := by
  obtain ⟨v, hv⟩ := ht
  have hvF := singleton_mem_of_isFilling h hF hs (hts hv)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P.complex.isSome_of_subset
    (by rw [hF.2.1 s hs]; rfl) hts ⟨v, hv⟩)
  refine hF.2.2 s hs t (hy.trans (congrArg some ?_)) (Or.inr hts)
  rcases P.frontier (hF.2.1 s hs) hts hy with h1 | h1
  · exact h1
  rcases P.frontier hy (singleton_subset_iff.2 hv) (hF.2.1 _ hvF) with h2 | h2
  · exact h2.symm
  · exact absurd (h1.trans h2) (lt_irrefl _)

/-- The strata that are deleted do not reach the ends of the bordism. -/
theorem notMem_ends_of_isFilling {v : ℕ} (hv : {v} ∈ F) :
    v ∉ P.inMap '' M.complex.vertices ∧ v ∉ P.outMap '' N.complex.vertices := by
  have key : (⟨3, r⟩ : Σ i, D.Label i) ≠ ⟨2, x⟩ := fun h => by simp at h
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h1 := P.label_in {a} ha
    have h2 := P'.label_in {a} ha
    rw [h.1, h.2.2.1, image_singleton, if_pos hv] at h2
    rw [image_singleton, hF.2.1 _ hv] at h1
    exact key (Option.some_inj.1 (h2.trans h1.symm))
  · rintro ⟨a, ha, rfl⟩
    have h1 := P.label_out {a} ha
    have h2 := P'.label_out {a} ha
    rw [h.2.1, h.2.2.1, image_singleton, if_pos hv] at h2
    rw [image_singleton, hF.2.1 _ hv] at h1
    exact key (Option.some_inj.1 (h2.trans h1.symm))

/-- On both sides of the strata that are deleted lie regions of the label `r`. -/
theorem label_beside_of_isFilling (hx : LeadsBetween x r r) {s t : Finset ℕ} (hs : s ∈ F)
    (hst : s ⊆ t) (ht : t ∉ F) (htP : t ∈ P.complex.faces) : P.complex.label t = some ⟨3, r⟩ := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (P := P.complex) (mem_faces.2 (by rw [hF.2.1 s hs]; rfl))
  have hvF := singleton_mem_of_isFilling h hF hs hv
  obtain ⟨h1, h2⟩ := notMem_ends_of_isFilling h hF hvF
  obtain ⟨e⟩ := (DefectDataSanity.isModelledAt_iff (i := 2) (hF.2.1 _ hvF) hx.symm).1
    (P.isModelled v (mem_faces.2 (by rw [hF.2.1 _ hvF]; rfl)) h1 h2)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 htP
  have hne : t.erase v ≠ ∅ := fun h0 =>
    ht (((erase_eq_empty_iff _ _).1 h0).resolve_left (ne_empty_of_mem (hst hv)) ▸ hvF)
  have hl : (P.complex.link v).label (t.erase v) = some y := by
    show (if v ∈ t.erase v ∨ t.erase v = ∅ then none
      else P.complex.label (insert v (t.erase v))) = _
    rw [if_neg (not_or.2 ⟨notMem_erase v t, hne⟩), insert_erase (hst hv), hy]
  obtain ⟨u, hu⟩ := e.exists_label_eq hl
  change joinLabel _ _ _ u = some y at hu
  simp only [joinLabel] at hu
  split_ifs at hu with h3 h4
  · exact absurd (hF.2.2 s hs t (hy.trans hu.symm) (Or.inl hst)) ht
  · rw [hy, ← hu]
    change (if _ then some _ else if _ then some _ else none) = some _ at hu ⊢
    split_ifs at hu ⊢
    · rfl
    · rfl

end FurtherNotions.RTDefect

end
