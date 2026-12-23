import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colours
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Owners
import Canon.DefectTQFT.Orbifold.OrbifoldDatum

/-!
# The sides of a move as complexes of tetrahedra

What the state sum in colours asks of a complex holds for the sides of a move on five vertices:
every face lies in a tetrahedron, the triangles at an edge are joined through tetrahedra, and two
edges of lines over one triangle meet inside a line.

Everything here serves the proof that Turaev–Viro theory is an orbifold of the trivial
Reshetikhin–Turaev theory.

## Main results

* `DefectTQFT.exists_tetrahedron_side`, `reflTransGen_star_side`: the complex of a side.
* `DefectTQFT.exists_lineVertex_side`: two edges of lines over one triangle meet inside a line.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT

open Diagonal DualCells StratifiedComplex

variable {k : Type u} [Field k]

/-- Every face of a side lies in a tetrahedron of it. -/
theorem exists_tetrahedron_side (T : Finset (Fin 5)) :
    ∀ s ∈ (simplexBoundaryBall 3 T).faces,
      ∃ σ ∈ (simplexBoundaryBall 3 T).faces, σ.card = 4 ∧ s ⊆ σ := by
  rintro s ⟨hs, i, hi, his⟩
  refine ⟨univ.erase i, ⟨hs.mono fun x hx => mem_erase.2 ⟨fun h => his (h ▸ hx), mem_univ x⟩, i,
    hi, notMem_erase i _⟩, by rw [card_erase_of_mem (mem_univ i), card_univ]; rfl, fun x hx =>
    mem_erase.2 ⟨fun h => his (h ▸ hx), mem_univ x⟩⟩

/-- The triangles of a side at an edge are joined through its tetrahedra. -/
theorem reflTransGen_star_side (T : Finset (Fin 5)) (e : (simplexBoundaryBall 3 T).OrdEdge) :
    ∀ U U' : Finset (Fin 5), U ∈ (simplexBoundaryBall 3 T).faces →
      U' ∈ (simplexBoundaryBall 3 T).faces → U.card = 3 → U'.card = 3 →
      {e.1.1, e.1.2} ⊆ U → {e.1.1, e.1.2} ⊆ U' →
      Relation.ReflTransGen (fun V V' : Finset (Fin 5) => {e.1.1, e.1.2} ⊆ V ∧
        {e.1.1, e.1.2} ⊆ V' ∧ V.card = 3 ∧ V'.card = 3 ∧
        ∃ σ ∈ (simplexBoundaryBall 3 T).faces, σ.card = 4 ∧ V ⊆ σ ∧ V' ⊆ σ) U U' := by
  rintro U U' ⟨hU, i, hi, hiU⟩ ⟨hU', j, hj, hjU'⟩ h3 h3' he he'
  have hσ : ∀ l ∈ T, univ.erase l ∈ (simplexBoundaryBall 3 T).faces ∧
      (univ.erase l : Finset (Fin 5)).card = 4 := fun l hl => by
    have hc : (univ.erase l : Finset (Fin 5)).card = 4 := by
      rw [card_erase_of_mem (mem_univ l), card_univ]
      rfl
    exact ⟨⟨card_pos.1 (by omega), l, hl, notMem_erase l _⟩, hc⟩
  have hsub : ∀ {V : Finset (Fin 5)} {l}, l ∉ V → V ⊆ univ.erase l := fun h x hx =>
    mem_erase.2 ⟨fun hxl => h (hxl ▸ hx), mem_univ x⟩
  by_cases hij : i = j
  · subst hij
    exact .single ⟨he, he', h3, h3', _, (hσ i hi).1, (hσ i hi).2, hsub hiU, hsub hjU'⟩
  have hM : ((univ.erase i).erase j : Finset (Fin 5)).card = 3 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩), (hσ i hi).2]
  have heM : ({e.1.1, e.1.2} : Finset (Fin 5)) ⊆ (univ.erase i).erase j := fun x hx =>
    mem_erase.2 ⟨fun h => hjU' (h ▸ he' hx), mem_erase.2 ⟨fun h => hiU (h ▸ he hx), mem_univ x⟩⟩
  exact .head ⟨he, heM, h3, hM, _, (hσ i hi).1, (hσ i hi).2, hsub hiU, erase_subset _ _⟩
    (.single ⟨heM, he', hM, h3', _, (hσ j hj).1, (hσ j hj).2,
      fun x hx => mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ x⟩, hsub hjU'⟩)

variable {A : OrbifoldLabels (_root_.trivialRTData k)}

/-- A labelled vertex of the dual of the common boundary is the barycentre of one of its faces. -/
theorem mem_seam_of_singleton_mem {T U : Finset (Fin 5)} {ε : ℤˣ}
    (h : {barycentreNumber U} ∈ (A.seamComplex T ε).faces) :
    U ∈ (simplexBoundarySeam 3 T).faces := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  change A.dualLabel 1 _ _ _ = some y at hy
  rw [OrbifoldLabels.dualLabel] at hy
  split_ifs at hy with hu
  refine hu.1.2.2.1 U ?_
  rw [chainOf, image_singleton, vertexSetOf_barycentreNumber]
  exact mem_singleton_self U

/-- Two edges of lines of a side over one triangle meet at a vertex inside a line. -/
theorem exists_lineVertex_side {T : Finset (Fin 5)} {ε : ℤˣ}
    {M : StratifiedComplex (trivialRTLabel k) 1} (hM : M.faces = ∅) {fi fo : ℕ → ℕ}
    (hfo : Set.EqOn fo id (A.seamComplex T ε).vertices)
    (l l' : LineCell (A.ballComplex T ε)) (hne : l ≠ l')
    (htri : Comparison.lineTriangle l = Comparison.lineTriangle l') :
    ∃ z : GraphChoices.LineVertex (A.ballComplex T ε) M (A.seamComplex T ε) fi fo,
      z.1.1 ∈ l.cell ∧ z.1.1 ∈ l'.cell := by
  set sgn : Finset (Fin 5) → ℤˣ := fun s => simplexBoundaryOrientation 3 ε (s.sort (· ≤ ·))
  obtain ⟨U, σ, hσ, hU, h4, hsub, hl, -⟩ :=
    exists_lineChain (simplexBoundaryBall 3 T) sgn A l
  obtain ⟨U', σ', hσ', hU', h4', hsub', hl', -⟩ :=
    exists_lineChain (simplexBoundaryBall 3 T) sgn A l'
  have e₁ := Comparison.lineTriangle_eq (A := A) (sgn := sgn) hσ hU hsub hl
  have e₂ := Comparison.lineTriangle_eq (A := A) (sgn := sgn) hσ' hU' hsub' hl'
  obtain rfl : U = U' := e₁.symm.trans ((congrArg
    (fun t : (simplexBoundaryBall 3 T).OrdTriangle =>
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin 5))) htri).trans e₂)
  have hσne : σ ≠ σ' := fun h => hne (LineCell.ext_cell (hl.trans (by rw [h]; exact hl'.symm)))
  -- the triangle omits two members of the set of the side
  have hout : U ∉ (simplexBoundarySeam 3 T).faces := fun hs => by
    obtain ⟨⟨-, a, haT, haU⟩, -, b, hbT, hbU⟩ := hs
    have key : ∀ ρ ∈ (simplexBoundaryBall 3 T).faces, ρ.card = 4 → U ⊆ ρ →
        ρ = univ.erase a := by
      rintro ρ ⟨-, i, hiT, hiρ⟩ h h'
      have hU2 : (univ \ U).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hU]
        rfl
      have hab : a ≠ b := fun e => (mem_compl.1 hbT) (e ▸ haT)
      have hpair : ({a, b} : Finset (Fin 5)) = univ \ U :=
        eq_of_subset_of_card_le (by simp [insert_subset_iff, haU, hbU])
          (by rw [hU2, card_pair hab])
      have hi : i ∈ ({a, b} : Finset (Fin 5)) :=
        hpair ▸ mem_sdiff.2 ⟨mem_univ i, fun hi => hiρ (h' hi)⟩
      obtain rfl : i = a := by
        rcases mem_insert.1 hi with hi | hi
        · exact hi
        · exact absurd (mem_singleton.1 hi ▸ hiT) (mem_compl.1 hbT)
      refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun e => hiρ (e ▸ hx), mem_univ x⟩)
        (by rw [card_erase_of_mem (mem_univ i), card_univ, h]; rfl)
    exact hσne ((key σ hσ h4 hsub).trans (key σ' hσ' h4' hsub').symm)
  have hchain : ({U} : Finset (Finset (Fin 5))) ∈
      (barycentricSubdivision (simplexBoundaryBall 3 T)).faces :=
    mem_subdivision hσ (singleton_nonempty _) (by simp)
      (by simp only [mem_singleton, forall_eq]; exact ⟨hsub, card_pos.1 (by omega)⟩)
  have hlab := label_chainCell (simplexBoundaryBall 3 T) sgn A hchain (by simp [hU])
  rw [dualCell_eq _ hchain (mem_singleton_self _) (by simp), hU, chainCell, image_singleton]
    at hlab
  refine ⟨⟨(barycentreNumber U, A.label 0), hlab, ?_, ?_⟩, ?_, ?_⟩
  · rw [hM, Set.image_empty]
    exact Set.notMem_empty _
  · rintro ⟨s, hs, hsU⟩
    refine hout (mem_seam_of_singleton_mem (A := A) (ε := ε) ?_)
    change s.image fo = _ at hsU
    rwa [← hsU, show s.image fo = s from
      (image_congr fun x hx => hfo (mem_vertices_of_mem hs hx)).trans image_id]
  · exact hl.symm.subset (barycentreNumber_mem_chainCell.2 (mem_insert_self _ _))
  · exact hl'.symm.subset (barycentreNumber_mem_chainCell.2 (mem_insert_self _ _))

end DefectTQFT

end
