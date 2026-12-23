/-
Extending the points of a stage of the tower of total spaces by one level.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.FirstPage

/-!
# Extending families by one level

The points of the stages of the tower of total spaces of a cosimplicial space, based at a family for
`k < N`, are families for `k < min m N`. For `s + 1 < N` we extend such a family for `k ≤ s` by a
map `Δˢ⁺¹ → Yˢ⁺¹`.

## Main definitions

* `ComplementaryLemmas.extendTotFamily`: the extended family.
-/

universe u

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace ComplementaryLemmas

variable {Y : CosimplicialObject TopCat.{u}} {N : ℕ∞} {s : ℕ}

/-- Two families for `k ≤ s` are equal if their maps for `k < s` and their last maps are equal. -/
theorem family_ext (hs : (s : ℕ∞) < N) {f g : TotFamily Y (min (s + 1 : ℕ) N)}
    (h : TotFamily.restrict (min_le_min_right N (Nat.cast_le.2 s.le_succ)) f =
      TotFamily.restrict (min_le_min_right N (Nat.cast_le.2 s.le_succ)) g)
    (h' : topMap hs f = topMap hs g) : f = g := by
  refine Subtype.ext (funext fun ⟨k, hk⟩ => ?_)
  rcases (Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hk.trans_le (min_le_left _ _)))).eq_or_lt with rfl | hk'
  · exact h'
  · exact congrArg (fun f : TotFamily Y (min (s : ℕ∞) N) =>
      f.1 ⟨k, lt_min (Nat.cast_lt.2 hk') (hk.trans_le (min_le_right _ _))⟩) h

variable (hs : ((s + 1 : ℕ) : ℕ∞) < N)

/-- The extension of a family for `k ≤ s` by a map `Δˢ⁺¹ → Yˢ⁺¹` that agrees with it on the faces.
-/
def extendTotFamily (f : TotFamily Y (min (s + 1 : ℕ) N))
    (e : C(stdSimplex ℝ (Fin (s + 1 + 1)), Y.obj ⦋s + 1⦌))
    (he : ∀ i w, e (stdSimplex.map (Fin.succAbove i) w) =
      (Y.δ i).hom (topMap ((Nat.cast_lt.2 s.lt_succ_self).trans hs) f w)) :
    TotFamily Y (min (s + 1 + 1 : ℕ) N) :=
  TotFamily.restrict (min_le_left _ _)
    ((TotFamily.restrict (le_min le_rfl hs.le) f : TotFamily Y (s + 1 : ℕ)).extend e he)

/-- The extension of a family contains the family. -/
theorem restrict_extendTotFamily (f : TotFamily Y (min (s + 1 : ℕ) N))
    (e : C(stdSimplex ℝ (Fin (s + 1 + 1)), Y.obj ⦋s + 1⦌))
    (he : ∀ i w, e (stdSimplex.map (Fin.succAbove i) w) =
      (Y.δ i).hom (topMap ((Nat.cast_lt.2 s.lt_succ_self).trans hs) f w)) :
    TotFamily.restrict (min_le_min_right N (Nat.cast_le.2 (s + 1).le_succ))
      (extendTotFamily hs f e he) = f :=
  Subtype.ext (funext fun k =>
    TotFamily.extendMap_of_lt _ e (Nat.cast_lt.1 (k.2.trans_le (min_le_left _ _))))

/-- The last map of the extension is the given one. -/
theorem topMap_extendTotFamily (f : TotFamily Y (min (s + 1 : ℕ) N))
    (e : C(stdSimplex ℝ (Fin (s + 1 + 1)), Y.obj ⦋s + 1⦌))
    (he : ∀ i w, e (stdSimplex.map (Fin.succAbove i) w) =
      (Y.δ i).hom (topMap ((Nat.cast_lt.2 s.lt_succ_self).trans hs) f w)) :
    topMap hs (extendTotFamily hs f e he) = e := TotFamily.extendMap_last _ e

/-- The extension depends continuously on the family and the map. -/
theorem continuous_extendTotFamily {P : Type*} [TopologicalSpace P]
    {f : P → TotFamily Y (min (s + 1 : ℕ) N)}
    {e : P → C(stdSimplex ℝ (Fin (s + 1 + 1)), Y.obj ⦋s + 1⦌)} (hf : Continuous f)
    (hc : Continuous e) (he : ∀ p i w, e p (stdSimplex.map (Fin.succAbove i) w) =
      (Y.δ i).hom (topMap ((Nat.cast_lt.2 s.lt_succ_self).trans hs) (f p) w)) :
    Continuous fun p => extendTotFamily hs (f p) (e p) (he p) :=
  (TotFamily.restrict _).continuous.comp (TotFamily.continuous_extend
    ((TotFamily.restrict _).continuous.comp hf) hc he)

end ComplementaryLemmas
