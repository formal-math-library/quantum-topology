/-
The barycentric subdivision of a labelled complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.Refinement
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.RegularNeighbourhood.Existence

/-!
# Barycentric subdivisions of labelled complexes

Every labelled complex is equivalent to its barycentric subdivision: the vertices stand for the
simplices of the complex, the simplices for the chains of these, and a chain has the label of its
largest member.

## Main results

* `DefectTQFT.StratifiedComplex.exists_barycentricIso`
* `DefectTQFT.StratifiedComplex.exists_barycentricSubdivision`
-/

open Finset
open ComparisonTheorems.RegularNeighbourhood Published2.DerivedSubdivision

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The vertices with a coordinate of the barycentre of a simplex are those of the simplex. -/
theorem support_barycentre [DecidableEq (ℕ → ℝ)] {S : StratifiedComplex L c} {s : Finset ℕ}
    (hs : s ∈ S.faces) {σ : Finset (ℕ → ℝ)}
    (hσ : s.image (fun k => (Pi.single k 1 : ℕ → ℝ)) = σ) :
    S.support (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v) = s := by
  subst hσ
  have hne : (0 : ℝ) < s.card := Nat.cast_pos.2 (card_pos.2 (nonempty_of_mem_faces hs))
  rw [card_image_of_injective _ single_injective, sum_image fun _ _ _ _ h => single_injective h]
  ext l
  simp only [mem_support, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  refine ⟨fun h => by_contra fun hl => h.2 (if_neg hl), fun hl => ⟨subset_vertexFinset hs hl, ?_⟩⟩
  rw [if_pos hl]
  exact inv_ne_zero hne.ne'

/-- **Barycentric subdivision**: every labelled complex `S` is isomorphic to one whose vertices `i`
stand for the simplices `V i` of `S`, and its simplices for the chains of these.  The points inside
a chain go into the largest member. -/
theorem exists_barycentricIso (S : StratifiedComplex L c) :
    ∃ (R : StratifiedComplex L c) (V : ℕ → Finset ℕ) (e : Iso R S),
      Set.BijOn V R.vertices S.faces ∧
      (∀ s : Finset ℕ, s ∈ R.faces ↔ s.Nonempty ∧ (∀ i ∈ s, i ∈ R.vertices) ∧
        ∀ i ∈ s, ∀ j ∈ s, V i ⊆ V j ∨ V j ⊆ V i) ∧
      ∀ x, ∃ i ∈ R.support x.1, S.support (e.toHomeomorph x).1 = V i ∧
        ∀ j ∈ R.support x.1, V j ⊆ V i := by
  classical
  have hc := isCentreMap_barycentre S.realisation
  obtain ⟨R, g, e, hg, hR, hR', he⟩ := exists_iso_of_triangulation S
    (derivedSubdivision S.realisation _ hc) (finite_derivedSubdivision (finite_faces_realisation S)
      hc) ((space_derivedSubdivision hc).trans (space_realisation S))
  have hp : ∀ i ∈ R.vertices, g i ∈ S.points := fun i hi => by
    rw [← space_realisation, ← space_derivedSubdivision hc]
    exact Geometry.SimplicialComplex.subset_space (hR {i} hi)
      (mem_coe.2 (mem_image_of_mem g (mem_singleton_self i)))
  have hv : ∀ i ∈ R.vertices, ∃ σ ∈ S.realisation.faces, ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v = g i ∧
      S.support (g i) ∈ S.faces ∧
      (S.support (g i)).image (fun k => (Pi.single k 1 : ℕ → ℝ)) = σ := fun i hi => by
    obtain ⟨σ, hσ, hσi⟩ := ((mem_faces_derivedSubdivision_iff hc).1 (hR {i} hi)).2.1 (g i)
      (mem_image_of_mem g (mem_singleton_self i))
    obtain ⟨s, hs, hsσ⟩ := mem_faces_realisation.1 hσ
    have h := support_barycentre hs hsσ
    rw [← hσi, h]
    exact ⟨σ, hσ, rfl, hs, hsσ⟩
  have hsub : ∀ {s t : Finset ℕ}, s.image (fun k => (Pi.single k 1 : ℕ → ℝ)) ⊆
      t.image (fun k => (Pi.single k 1 : ℕ → ℝ)) ↔ s ⊆ t :=
    image_subset_image_iff single_injective
  have hch : ∀ s ∈ R.faces, ∀ i ∈ s, ∀ j ∈ s, S.support (g i) ⊆ S.support (g j) ∨
      S.support (g j) ⊆ S.support (g i) := fun s hs i hi j hj => by
    obtain ⟨σ, hσf, hσ, -, hσ'⟩ := hv i (mem_vertices_of_mem hs hi)
    obtain ⟨τ, hτf, hτ, -, hτ'⟩ := hv j (mem_vertices_of_mem hs hj)
    have h := ((mem_faces_derivedSubdivision_iff hc).1 (hR s hs)).2.2 σ hσf τ hτf
      (by rw [hσ]; exact mem_image_of_mem g hi) (by rw [hτ]; exact mem_image_of_mem g hj)
    rwa [← hσ', ← hτ', hsub, hsub] at h
  refine ⟨R, fun i => S.support (g i), e, ⟨fun i hi => (hv i hi).choose_spec.2.2.1,
    fun i hi j hj hij => ?_, fun t ht => ?_⟩, fun s => ⟨fun hs => ⟨nonempty_of_mem_faces hs,
      fun i hi => mem_vertices_of_mem hs hi, hch s hs⟩, ?_⟩, fun x => ?_⟩
  · obtain ⟨σ, -, hσ, -, hσ'⟩ := hv i hi
    obtain ⟨τ, -, hτ, -, hτ'⟩ := hv j hj
    refine hg hi hj ?_
    rw [← hσ, ← hτ, ← hσ', ← hτ']
    exact congrArg (fun u : Finset ℕ => ∑ v ∈ u.image (fun k => (Pi.single k 1 : ℕ → ℝ)),
      ((u.image fun k => (Pi.single k 1 : ℕ → ℝ)).card : ℝ)⁻¹ • v) hij
  · have hσ := mem_faces_realisation.2 ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hsp⟩ := hR' {_} ((mem_faces_derivedSubdivision_iff hc).2 ⟨singleton_nonempty _,
      fun p hp => ⟨_, hσ, (mem_singleton.1 hp).symm⟩, fun σ' hσ' τ' hτ' h h' => .inl
        (injOn_centre hc hσ' hτ' ((mem_singleton.1 h).trans (mem_singleton.1 h').symm)).subset⟩)
    obtain ⟨i, hi⟩ := nonempty_of_mem_faces hs
    refine ⟨i, mem_vertices_of_mem hs hi, ?_⟩
    have hgi := hsp.subset (mem_image_of_mem g hi)
    rw [mem_singleton] at hgi
    simp only [hgi, support_barycentre ht rfl]
  · rintro ⟨hne, hsV, hch⟩
    have hs : s.image g ∈ (derivedSubdivision S.realisation _ hc).faces := by
      refine (mem_faces_derivedSubdivision_iff hc).2 ⟨hne.image g, fun p hp => ?_,
        fun σ' hσ' τ' hτ' h h' => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        obtain ⟨σ, hσf, hσ, -⟩ := hv i (hsV i hi)
        exact ⟨σ, hσf, hσ⟩
      · obtain ⟨i, hi, hiσ⟩ := mem_image.1 h
        obtain ⟨j, hj, hjτ⟩ := mem_image.1 h'
        obtain ⟨σ, hσf, hσ, -, hσ''⟩ := hv i (hsV i hi)
        obtain ⟨τ, hτf, hτ, -, hτ''⟩ := hv j (hsV j hj)
        obtain rfl := injOn_centre hc hσf hσ' (hσ.trans hiσ)
        obtain rfl := injOn_centre hc hτf hτ' (hτ.trans hjτ)
        rw [← hσ'', ← hτ'', hsub, hsub]
        exact hch i hi j hj
    obtain ⟨s', hs', h⟩ := hR' _ hs
    have hs'V : ∀ i ∈ s', i ∈ R.vertices := fun i hi => mem_vertices_of_mem hs' hi
    obtain rfl : s' = s := by
      ext i
      constructor <;> intro hi
      · obtain ⟨j, hj, hji⟩ := mem_image.1 (h.subset (mem_image_of_mem g hi))
        rwa [← hg (hsV j hj) (hs'V i hi) hji]
      · obtain ⟨j, hj, hji⟩ := mem_image.1 (h.superset (mem_image_of_mem g hi))
        rwa [← hg (hs'V j hj) (hsV i hi) hji]
    exact hs'
  · obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun i => (S.support (g i)).card)
      (nonempty_of_mem_faces x.2.2.2.1)
    have hle : ∀ j ∈ R.support x.1, S.support (g j) ⊆ S.support (g i) := fun j hj =>
      (hch _ x.2.2.2.1 j hj i hi).elim id fun h => (eq_of_subset_of_card_le h (hmax j hj)).ge
    refine ⟨i, hi, ?_, hle⟩
    rw [he, evalAt_eq_sum R g x (subset_vertexFinset x.2.2.2.1) subset_rfl,
      support_sum_smul (S := S) (fun v hv => (x.2.1 v).lt_of_ne' (mem_support.1 hv).2)
        fun v hv => hp v (mem_vertices_of_mem x.2.2.2.1 hv)]
    exact subset_antisymm (biUnion_subset.2 hle)
      (subset_biUnion_of_mem (fun i => S.support (g i)) hi)

/-- **Barycentric subdivision**: every labelled complex `S` is equivalent to one whose vertices `i`
stand for the simplices `V i` of `S`, different ones for different simplices.  Its simplices stand
for chains of simplices of `S`, and have the labels of the largest members. -/
theorem exists_barycentricSubdivision (S : StratifiedComplex L c) :
    ∃ (R : StratifiedComplex L c) (V : ℕ → Finset ℕ), S.Equivalent R ∧
      (∀ i ∈ R.vertices, V i ∈ S.faces) ∧ Set.InjOn V R.vertices ∧
      ∀ s ∈ R.faces, ∃ i ∈ s, (∀ j ∈ s, V j ⊆ V i) ∧ R.label s = S.label (V i) := by
  obtain ⟨R, V, e, hV, -, he⟩ := S.exists_barycentricIso
  refine ⟨R, V, ⟨e.symm⟩, hV.mapsTo, hV.injOn, fun s hs => ?_⟩
  obtain ⟨w, rfl⟩ := exists_support_eq hs
  obtain ⟨i, hi, hwi, hle⟩ := he w
  exact ⟨i, hi, hle, hwi ▸ (e.labelAt_eq w).symm⟩

end DefectTQFT.StratifiedComplex
