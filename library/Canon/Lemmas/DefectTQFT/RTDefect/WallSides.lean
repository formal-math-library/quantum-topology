/-
The regions beside a wall.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.IsoComp

/-!
# The regions beside a wall

## Main results

* `DefectTQFT.RTDefect.exists_label_side`: next to a vertex of a wall in the interior of a bordism
  the first region of the wall occurs.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {D : DefectData.{u} 3} {M N : DefectObj D} {x : D.Label 2} {a b : D.Label 3}

/-- Next to a vertex of a wall off the ends the first region of the wall occurs. -/
theorem exists_label_side (P : DefectBordism M N)
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) {v : ℕ}
    (hv : P.complex.label {v} = some ⟨2, x⟩) (hin : v ∉ P.inMap '' M.complex.vertices)
    (hout : v ∉ P.outMap '' N.complex.vertices) :
    ∃ t, v ∈ t ∧ P.complex.label t = some ⟨3, a⟩ := by
  have hvv : v ∈ P.complex.vertices := by
    show ({v} : Finset ℕ) ∈ P.complex.faces
    rw [mem_faces, hv]
    rfl
  obtain ⟨z, o, hz, -, h⟩ := P.isModelled v hvv hin hout
  obtain rfl : z = ⟨2, x⟩ := Option.some.inj (hz.symm.trans hv)
  rcases h with ⟨h, -, -⟩ | ⟨i, y, ε, S, hy, hS, -, hε, -, he⟩
  · exact absurd h (show (2 : Fin 4) ≠ Fin.last 3 by decide)
  · obtain rfl : i = 2 := Fin.castSucc_injective _ (congrArg Sigma.fst hy).symm
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hy).2
    rw [hε (by decide), hx] at hS
    have hSe : Equivalent (twoPointSphere a b) S :=
      equivalence_equivalent.eqvGen_iff.1 (Quot.eqvGen_exact hS.symm)
    obtain ⟨e⟩ := hSe
    obtain ⟨s, hs⟩ := e.exists_label_eq (s := {0}) (x := ⟨3, a⟩) rfl
    obtain ⟨u, hu⟩ : ∃ u, (joinSphere 1 (⟨2, x⟩ : Σ i, D.Label i) o S).label u = some ⟨3, a⟩ := by
      refine ⟨s.image (2 * · + 1), ?_⟩
      have hne : s.Nonempty := nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl))
      have hodd : oddPart (s.image (2 * · + 1)) = s := by
        ext w
        simp only [oddPart, mem_image, mem_filter]
        constructor
        · rintro ⟨_, ⟨⟨j, hj, rfl⟩, -⟩, rfl⟩
          rwa [show (2 * j + 1) / 2 = j by omega]
        · exact fun hw => ⟨2 * w + 1, ⟨⟨w, hw, rfl⟩, by omega⟩, by omega⟩
      have heven : evenPart (s.image (2 * · + 1)) = ∅ := by
        ext w
        simp [evenPart]
      show joinLabel _ _ _ _ = _
      rw [joinLabel, if_neg, if_neg, hodd, hs]
      · rw [hodd]; exact hne.ne_empty
      · simp [heven, hne.ne_empty, Finset.ssubset_iff_subset_ne]
        decide
    obtain ⟨e'⟩ := he
    obtain ⟨t, ht⟩ := e'.symm.exists_label_eq hu
    refine ⟨insert v t, mem_insert_self _ _, ?_⟩
    have ht' : (if v ∈ t ∨ t = ∅ then none else P.complex.label (insert v t)) = some _ := ht
    split_ifs at ht'
    exact ht'

end DefectTQFT.RTDefect

end
