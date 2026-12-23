import Canon.Lemmas.FoundationalLemmas.LittleCubes.Examples
import Canon.Lemmas.FoundationalLemmas.LittleCubesComparison
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# Pairs of disjoint cubes

In dimension at least two the space of pairs of disjoint little cubes in one cube is path-connected:
every pair is joined to pairs of opposite orthants.

## Main definitions and results

* `ComplementaryLemmas.LittleCubesTower.orthantPair`: the pairs of opposite orthants.
* `ComplementaryLemmas.LittleCubesTower.joined_of_index_eq`: the path between two pairs.
-/

open InfinityCat FoundationalLemmas.LittleCubes
open Operad (LittleCube)
open Operad.LittleCubesTensor (Hom)

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

variable {k : ℕ}

/-- The orthant of the cube in which the coordinate `i` is in the upper half if `s i` is true. -/
def orthant (s : Fin k → Bool) : LittleCube k where
  lo i := if s i then 1 / 2 else 0
  hi i := if s i then 1 else 1 / 2
  zero_le_lo i := by split_ifs <;> norm_num
  lo_lt_hi i := by split_ifs <;> norm_num
  hi_le_one i := by split_ifs <;> norm_num

/-- Two opposite orthants, as a morphism. -/
def orthantPair (s : Fin (k + 1) → Bool) : Hom (k + 1) 2 1 :=
  ⟨![some (0, orthant s), some (0, orthant fun i => !s i)], by
    have h : Disjoint (orthant s).openBox (orthant fun i => !s i).openBox :=
      (disjoint_openBox_iff_exists _ _).2 ⟨0, by cases hs : s 0 <;> simp [orthant, hs]⟩
    intro a b j c d hab ha hb
    fin_cases a <;> fin_cases b <;> simp_all
    exact h.symm⟩

/-- Both orthants of a pair lie in the one cube. -/
theorem index_orthantPair (s : Fin (k + 1) → Bool) : index (orthantPair s) = fun _ => some 0 :=
  funext fun a => by fin_cases a <;> rfl

/-- A pair of disjoint cubes is joined to the opposite orthants that are separated in the same
coordinate and the same order. -/
theorem joined_orthantPair {f : Hom (k + 1) 2 1} (hf : index f = fun _ => some 0)
    {s : Fin (k + 1) → Bool} {i : Fin (k + 1)}
    (h : if s i then (cube f 1).hi i ≤ (cube f 0).lo i else (cube f 0).hi i ≤ (cube f 1).lo i) :
    Joined f (orthantPair s) := by
  refine joined_of_separated (hf.trans (index_orthantPair s).symm) fun a b j hab _ _ => ⟨i, ?_⟩
  have h0 : cube (orthantPair s) 0 = orthant s := rfl
  have h1 : cube (orthantPair s) 1 = orthant fun i => !s i := rfl
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    cases hs : s i <;> simp_all [orthant]
  · simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    cases hs : s i <;> simp_all [orthant]
  · exact absurd rfl hab

/-- Every pair of disjoint cubes is joined to a pair of opposite orthants. -/
theorem exists_joined_orthantPair {f : Hom (k + 1) 2 1} (hf : index f = fun _ => some 0) :
    ∃ s, Joined f (orthantPair s) := by
  obtain ⟨i, hi⟩ := (disjoint_openBox_iff_exists _ _).1 (f.2 0 1 0 _ _ (by decide)
    (apply_eq_some f (congrFun hf 0)) (apply_eq_some f (congrFun hf 1)))
  rcases hi with hi | hi
  · exact ⟨fun _ => false, joined_orthantPair hf (i := i) (by simpa using hi)⟩
  · exact ⟨fun _ => true, joined_orthantPair hf (i := i) (by simpa using hi)⟩

/-- Pairs of opposite orthants that agree in one coordinate are joined by a path. -/
theorem joined_orthantPair_of_eq {s t : Fin (k + 1) → Bool} {i : Fin (k + 1)} (h : s i = t i) :
    Joined (orthantPair s) (orthantPair t) :=
  joined_orthantPair (index_orthantPair s) (i := i) (by
    have h0 : cube (orthantPair s) 0 = orthant s := rfl
    have h1 : cube (orthantPair s) 1 = orthant fun i => !s i := rfl
    rw [h0, h1, ← h]
    cases hs : s i <;> simp [orthant, hs])

/-- In dimension at least two any two pairs of disjoint cubes in one cube are joined by a path. -/
theorem joined_of_index_eq {f g : Hom (k + 2) 2 1} (hf : index f = fun _ => some 0)
    (hg : index g = fun _ => some 0) : Joined f g := by
  obtain ⟨s, hs⟩ := exists_joined_orthantPair hf
  obtain ⟨t, ht⟩ := exists_joined_orthantPair hg
  have h₀ : s 0 = Function.update s 1 (t 1) 0 := (Function.update_of_ne zero_ne_one _ _).symm
  have h₁ : Function.update s 1 (t 1) 1 = t 1 := Function.update_self _ _ _
  exact hs.trans ((joined_orthantPair_of_eq h₀).trans ((joined_orthantPair_of_eq h₁).trans ht.symm))

/-- In dimension at least two any two operations with two inputs of the little cubes are joined by
a path. -/
theorem joined_of_active {f g : CubeFam.Hom (k + 2) 2 1} (hf : ∀ i, f.index i ≠ none)
    (hg : ∀ i, g.index i ≠ none) : Joined f g := by
  have key : ∀ {f : CubeFam.Hom (k + 2) 2 1}, (∀ i, f.index i ≠ none) →
      index (homHomeo (k + 2) 2 1 f) = fun _ => some 0 := fun {f} hf => funext fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    exact (homHomeo_index f i).trans (hj.trans (congrArg some (Subsingleton.elim j 0)))
  have h := (joined_of_index_eq (key hf) (key hg)).map (homHomeo (k + 2) 2 1).symm.continuous
  rwa [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h

end ComplementaryLemmas.LittleCubesTower

end
