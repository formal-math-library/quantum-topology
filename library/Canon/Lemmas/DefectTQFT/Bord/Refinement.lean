/-
Subdivisions of complexes and markings by places.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearSubdivision

/-!
# Subdivisions and markings

A triangulation of the realisation of a complex is a complex isomorphic to it. A complex whose
vertices are placed on those of a placed complex, simplices onto simplices, is marked in it.

## Main results

* `DefectTQFT.StratifiedComplex.exists_iso_of_triangulation`.
* `DefectTQFT.StratifiedComplex.exists_marking`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u}

/-- A triangulation of the realisation is an isomorphic complex, by a map linear on simplices. -/
theorem exists_iso_of_triangulation (S : StratifiedComplex L c) [DecidableEq (ℕ → ℝ)]
    (K' : Geometry.SimplicialComplex ℝ (ℕ → ℝ)) (hK' : K'.faces.Finite)
    (hspace : K'.space = S.points) :
    ∃ (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (E : Iso R S),
      Set.InjOn g R.vertices ∧ (∀ s ∈ R.faces, s.image g ∈ K'.faces) ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ R.faces, s.image g = σ) ∧
      ∀ x, (E.toHomeomorph x).1 = evalAt R g x := by
  obtain ⟨R, g, C, hg, hRf, hRon, hC, hlab, -, htop⟩ :=
    exists_complex_of_triangulation S K' hK' hspace
  let std : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have hinj : Function.Injective (evalAt R g) := fun x y hxy =>
    C.injective (Subtype.ext (by rw [hC, hC, hxy]))
  have hstd : Function.Injective (evalAt S std) := fun x y hxy =>
    Subtype.ext ((evalAt_single x).symm.trans (hxy.trans (evalAt_single y)))
  refine ⟨R, g, isoOfEmbeddings R S g std hinj hstd (Set.Subset.antisymm
      (Set.range_subset_iff.2 fun x => ⟨C x, by rw [evalAt_single, hC]⟩)
      (Set.range_subset_iff.2 fun z => ⟨C.symm z, by
        rw [evalAt_single, ← hC, C.apply_symm_apply]⟩))
    (fun x z hxz => by
      rw [evalAt_single] at hxz
      rw [show z = C x from Subtype.ext (hxz.symm.trans (hC x).symm), hlab])
    (fun s t k hs ht M hsT _ hM _ hMs => by
      obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
      obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hMs
      obtain rfl : V = t := Finset.eq_of_subset_of_card_le (fun l hl => by
        by_contra hlt
        obtain ⟨j, hj⟩ := hVne l hl
        exact hj (hsupp j l hlt)) (by omega)
      calc (0 : ℝ) < _ := mul_pos hsgn (mul_self_pos.2 hM)
        _ = ((R.orient s : ℤ) : ℝ) * ((S.orient V : ℤ) : ℝ) * M.det *
            (M.det * frameDet V ht fun j => g (s.orderEmbOfFin hs j)) := by ring
        _ = _ := by rw [hdet, mul_one]),
    hg, hRf, hRon, fun x => ?_⟩
  exact (evalAt_single _).symm.trans (evalAt_isoOfEmbeddings R S g std hinj hstd _ _ _ x)

/-- Places of the vertices of one complex that are vertices of another, simplices onto simplices,
give a marking, under which the places of all points agree. -/
theorem exists_marking {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {P : StratifiedComplex L c} {g : ℕ → V} (hgP : Set.InjOn g P.vertices)
    {M : StratifiedComplex L c'} {gM : ℕ → V} (hgM : Set.InjOn gM M.vertices)
    (hface : ∀ s ∈ M.faces, ∃ s' ∈ P.faces, s'.image g = s.image gM) :
    ∃ f : ℕ → ℕ, Set.InjOn f M.vertices ∧ (∀ v ∈ M.vertices, g (f v) = gM v) ∧
      (∀ s ∈ M.faces, s.image f ∈ P.faces) ∧
      ∀ (x : M.Space) (y : P.Space), y.1 = markPoint f M.vertexFinset x.1 →
        evalAt P g y = evalAt M gM x := by
  classical
  have hv : ∀ v ∈ M.vertices, ∃ i ∈ P.vertices, g i = gM v := fun v hv => by
    obtain ⟨s', hs', e⟩ := hface {v} hv
    obtain ⟨i, hi, hgi⟩ := Finset.mem_image.1 (show gM v ∈ s'.image g by simp [e])
    exact ⟨i, mem_vertices_of_mem hs' hi, hgi⟩
  choose! f hfP hgf using hv
  have hf : Set.InjOn f M.vertices := fun a ha b hb e =>
    hgM ha hb (by rw [← hgf a ha, e, hgf b hb])
  have hsub : ∀ {s}, s ∈ M.faces → (s : Set ℕ) ⊆ M.vertices := fun hs v hv =>
    mem_vertices_of_mem hs hv
  have hP : ∀ s ∈ M.faces, s.image f ∈ P.faces := fun s hs => by
    obtain ⟨s', hs', e⟩ := hface s hs
    have eg : s.image gM = (s.image f).image g := by
      rw [Finset.image_image]
      exact Finset.image_congr fun v hv => (hgf v (hsub hs hv)).symm
    have hsf : (↑(s.image f) : Set ℕ) ⊆ P.vertices := fun i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact hfP v (hsub hs hv)
    rwa [show s.image f = s' from Finset.ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩]
    · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1
        (show g i ∈ s'.image g by rw [e, eg]; exact Finset.mem_image_of_mem g hi)
      rwa [← hgP (mem_vertices_of_mem hs' hj) (hsf hi) hji]
    · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1
        (show g i ∈ (s.image f).image g by rw [← eg, ← e]; exact Finset.mem_image_of_mem g hi)
      rwa [← hgP (hsf hj) (mem_vertices_of_mem hs' hi) hji]
  refine ⟨f, hf, hgf, hP, fun x y hy => ?_⟩
  rw [evalAt_eq_sum P g y (s := (M.support x.1).image f)
      (subset_vertexFinset (hP _ x.2.2.2.1)) (fun i hi => by
        rw [← ne_zero_iff_mem_support, hy] at hi
        obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        exact Finset.mem_image.2
          ⟨v, (ne_zero_iff_mem_support x v).1 hv0, (Finset.mem_filter.1 hv).2⟩),
    Finset.sum_image (hf.mono (hsub x.2.2.2.1)),
    evalAt_eq_sum M gM x (Finset.filter_subset _ _) subset_rfl]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hgf v (hsub x.2.2.2.1 hv), hy, markPoint_apply hf (subset_vertexFinset x.2.2.2.1 hv)]

end DefectTQFT.StratifiedComplex

end
