/-
Words in the half twists and the twists of a block of holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.WordIsotopy

/-!
# Words for blocks of holes

The half twists and twists of some neighbouring holes of the disc with holes are those of a disc with
fewer holes, translated.  So a word in them with trivial framed braid is isotopic to the identity
inside the circle around these holes.

## Main definitions

* `AdditionalLemmas.Lego.blockWord`: the words.

## Main results

* `AdditionalLemmas.Lego.wordHomeo_blockWord`
-/

open Set BordismPresentation.GenusZero Surface
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

variable {k m s : ℕ}

/-- The half twists and the twists of the holes `s, …, s + m - 1`. -/
def blockLetter (hs : s + m ≤ k) : Fin (m - 1) ⊕ Fin m → Fin (k - 1) ⊕ Fin k :=
  Sum.map (fun i => ⟨s + i, by omega⟩) fun j => ⟨s + j, by omega⟩

/-- The words in the half twists and the twists of the holes `s, …, s + m - 1`. -/
def blockWord (hs : s + m ≤ k) :
    FreeGroup (Fin (m - 1) ⊕ Fin m) →* FreeGroup (Fin (k - 1) ⊕ Fin k) :=
  FreeGroup.map (blockLetter hs)

/-- The half twists and twists of three holes are those of the first two or of the last two. -/
theorem blockWord_of_three (hs : s + 3 ≤ k) (a : Fin (3 - 1) ⊕ Fin 3) :
    (∃ b, blockWord hs (of a) = blockWord (s := s) (m := 2) (by omega) (of b)) ∨
      ∃ b, blockWord hs (of a) = blockWord (s := s + 1) (m := 2) (by omega) (of b) := by
  simp only [blockWord, FreeGroup.map.of, FreeGroup.of_injective.eq_iff]
  rcases a with ⟨_ | i, hi⟩ | ⟨_ | _ | j, hj⟩
  · exact .inl ⟨.inl ⟨0, by norm_num⟩, rfl⟩
  · exact .inr ⟨.inl ⟨0, by norm_num⟩, by simp only [blockLetter, Sum.map_inl]; congr 2; omega⟩
  · exact .inl ⟨.inr ⟨0, by norm_num⟩, rfl⟩
  · exact .inl ⟨.inr ⟨1, by norm_num⟩, rfl⟩
  · exact .inr ⟨.inr ⟨1, by norm_num⟩, by simp only [blockLetter, Sum.map_inr]; congr 2; omega⟩

/-- Turns about translated points. -/
theorem turn_add (c a : ℂ) (θ r t : ℝ) (z : ℂ) :
    Planar.turn (c + a) θ r t (c + z) = c + Planar.turn a θ r t z := by
  rw [Planar.turn, Planar.turn, add_sub_add_left_eq_sub, add_assoc]

/-- The words are those of a disc with fewer holes, translated. -/
theorem wordHomeo_blockWord (hs : s + m ≤ k) (w : FreeGroup (Fin (m - 1) ⊕ Fin m)) (z : ℂ) :
    wordHomeo k (blockWord hs w) (nodeCentre k s m + z) = nodeCentre k s m + wordHomeo m w z := by
  set T : ℂ ≃ₜ ℂ := Homeomorph.addLeft (nodeCentre k s m)
  have h1 (i : ℕ) : holeCentre k (s + i) = nodeCentre k s m + holeCentre m i := by
    simp only [holeCentre, nodeCentre]
    push_cast
    ring
  have h2 (i : ℕ) : nodeCentre k (s + i) 2 = nodeCentre k s m + nodeCentre m i 2 := by
    simp only [nodeCentre]
    push_cast
    ring
  have h : (wordHomeo k).comp (blockWord hs) = (MulAut.conj T).toMonoidHom.comp (wordHomeo m) := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (i | j) <;> refine eq_mul_inv_of_mul_eq (Homeomorph.ext fun z => ?_)
    · show wordHomeo k (blockWord hs (of (.inl i))) (nodeCentre k s m + z) =
        nodeCentre k s m + wordHomeo m (of (.inl i)) z
      simp only [blockWord, FreeGroup.map.of, blockLetter, Sum.map_inl, wordHomeo,
        FreeGroup.lift_apply_of, Sum.elim_inl, adjacentTwist_apply, h1, h2, turn_add, add_assoc]
    · show wordHomeo k (blockWord hs (of (.inr j))) (nodeCentre k s m + z) =
        nodeCentre k s m + wordHomeo m (of (.inr j)) z
      simp only [blockWord, FreeGroup.map.of, blockLetter, Sum.map_inr, wordHomeo,
        FreeGroup.lift_apply_of, Sum.elim_inr]
      exact (congrArg (fun a => Planar.turn a _ _ _ _) (h1 j)).trans (turn_add _ _ _ _ _ z)
  exact DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.1 (DFunLike.congr_fun h w)) z

/-- Outside the circle around the block nothing moves. -/
theorem wordHomeo_blockWord_of_notMem (hm : 2 ≤ m) (hs : s + m ≤ k)
    (w : FreeGroup (Fin (m - 1) ⊕ Fin m)) {z : ℂ}
    (hz : z ∉ Metric.ball (nodeCentre k s m) (nodeRadius m)) :
    wordHomeo k (blockWord hs w) z = z := by
  obtain ⟨z, rfl⟩ := (Homeomorph.addLeft (nodeCentre k s m)).surjective z
  refine (wordHomeo_blockWord hs w z).trans (congrArg _ ?_)
  exact (mem_translatingGroup_iff_isModelHomeo.1 (wordHomeo_mem hm w)).fixed z (by simpa using hz)

end AdditionalLemmas.Lego
