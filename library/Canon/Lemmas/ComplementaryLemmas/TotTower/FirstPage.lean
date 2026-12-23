/-
The first page of the homotopy spectral sequence of the tower of total spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Groups
import Canon.Lemmas.ComplementaryLemmas.TotTower.StepFibration
import Canon.Lemmas.ComplementaryLemmas.TotTower.StrictFibre

/-!
# The first page of the tower of total spaces

The fibre of filtration `s` of the tower of total spaces of a cosimplicial space `Y`, based at a
family `b`, has the homotopy groups of the space of maps `Δˢ → Yˢ` that agree with `b` on the
boundary.

## Main definitions

* `ComplementaryLemmas.simplexFillings`: the maps of a simplex with given values on the boundary.
* `ComplementaryLemmas.fillingToFiber`: such maps as points of the fibre.

## Main results

* `ComplementaryLemmas.fillingToFiber_bijective`: they have the same homotopy groups.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas

open PointedTower

/-- The space of maps `Δᵐ → Z` that agree with a given map `β` on the boundary of the simplex, based
at `β`. -/
def simplexFillings {m : ℕ} {Z : Type u} [TopologicalSpace Z]
    (β : C(stdSimplex ℝ (Fin (m + 1)), Z)) : PointedTop.{u} :=
  ⟨{f : C(stdSimplex ℝ (Fin (m + 1)), Z) // ∀ w, (∃ i, w i = 0) → f w = β w}, ⟨β, fun _ _ => rfl⟩⟩

variable {Y : CosimplicialObject TopCat.{u}} {N : ℕ∞} (b : TotFamily Y N) {s : ℕ}
  (hs : (s : ℕ∞) < N)

/-- The `s`-th map of a family for `k ≤ s`. -/
def topMap (f : TotFamily Y (min (s + 1 : ℕ) N)) : C(stdSimplex ℝ (Fin (s + 1)), Y.obj ⦋s⦌) :=
  f.1 ⟨s, lt_min (Nat.cast_lt.2 s.lt_succ_self) hs⟩

/-- The maps of the family `b` for `k ≤ s` with another `s`-th map. -/
def replaceMap (g : simplexFillings (b.1 ⟨s, hs⟩))
    (k : {k : ℕ // (k : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N}) :
    C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌) :=
  Function.update (TotFamily.restrict (min_le_right _ _) b).1
    ⟨s, lt_min (Nat.cast_lt.2 s.lt_succ_self) hs⟩ g.1 k

/-- The `s`-th map is the new one. -/
theorem replaceMap_self (g : simplexFillings (b.1 ⟨s, hs⟩))
    (h : (s : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N) : replaceMap b hs g ⟨s, h⟩ = g.1 :=
  Function.update_self (β := fun k : {k : ℕ // (k : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N} =>
    C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) _ _ _

/-- The other maps are those of `b`. -/
theorem replaceMap_of_lt (g : simplexFillings (b.1 ⟨s, hs⟩))
    (k : {k : ℕ // (k : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N}) (h : k.1 < s) :
    replaceMap b hs g k = b.1 ⟨k.1, k.2.trans_le (min_le_right _ _)⟩ :=
  Function.update_of_ne (β := fun k : {k : ℕ // (k : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N} =>
    C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) (fun e => h.ne (congrArg Subtype.val e)) _ _

/-- The family `b` for `k ≤ s` with another `s`-th map that agrees with the given one on the
boundary of the simplex. -/
def replaceTop (g : simplexFillings (b.1 ⟨s, hs⟩)) : TotFamily Y (min (s + 1 : ℕ) N) :=
  ⟨replaceMap b hs g, by
    intro k hk i z
    have hk' : k < s := Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 (hk.trans_le (min_le_left _ _)))
    rw [replaceMap_of_lt b hs g ⟨k, (Nat.cast_lt.2 k.lt_succ_self).trans hk⟩ hk']
    obtain rfl | h := eq_or_ne (k + 1) s
    · rw [replaceMap_self]
      exact (g.2 _ ⟨i, map_succAbove_self i z⟩).trans (b.2 k hs i z)
    · rw [replaceMap_of_lt b hs g ⟨k + 1, hk⟩ (lt_of_le_of_ne hk' h)]
      exact b.2 k (hk.trans_le (min_le_right _ _)) i z⟩

/-- The other maps of the family are not changed. -/
theorem restrict_replaceTop (g : simplexFillings (b.1 ⟨s, hs⟩)) :
    TotFamily.restrict (min_le_min_right N (Nat.cast_le.2 s.le_succ)) (replaceTop b hs g) =
      TotFamily.restrict (min_le_right (s : ℕ∞) N) b :=
  Subtype.ext (funext fun k =>
    replaceMap_of_lt b hs g _ (Nat.cast_lt.1 (k.2.trans_le (min_le_left _ _))))

/-- The new family depends continuously on the new map. -/
theorem continuous_replaceTop : Continuous (replaceTop b hs) :=
  Continuous.subtype_mk (f := replaceMap b hs)
    (Continuous.update (A := fun k : {k : ℕ // (k : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N} =>
      C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) continuous_const _ continuous_subtype_val) _

/-- The maps `Δˢ → Yˢ` with the boundary values of `b` as points of the strict fibre. -/
def fillingToStrict :
    simplexFillings (b.1 ⟨s, hs⟩) ⟶ strictFibre (restriction (totTower b) s.le_succ) :=
  ⟨⟨fun g => ⟨replaceTop b hs g, restrict_replaceTop b hs g⟩,
    (continuous_replaceTop b hs).subtype_mk _⟩,
    Subtype.ext (Subtype.ext (Function.update_eq_self _ _))⟩

/-- The `s`-th map of a point of the strict fibre has the boundary values of `b`. -/
theorem topMap_eq (x : strictFibre (restriction (totTower b) s.le_succ))
    (w : stdSimplex ℝ (Fin (s + 1))) (hw : ∃ i, w i = 0) : topMap hs x.1 w = b.1 ⟨s, hs⟩ w := by
  obtain ⟨i, hi⟩ := hw
  obtain _ | s := s
  · have h := stdSimplex.sum_eq_one w
    rw [Fin.sum_univ_one, show (0 : Fin 1) = i from Fin.ext (by omega), hi] at h
    exact absurd h zero_ne_one
  · obtain ⟨z, rfl⟩ : ∃ z, stdSimplex.map i.succAbove z = w :=
      ⟨_, map_succAbove_removeCoordinate i w hi⟩
    refine (x.1.2 s _ i z).trans (Eq.trans ?_ (b.2 s hs i z).symm)
    exact congrArg (fun f : TotFamily Y (min (s + 1 : ℕ) N) => (Y.δ i).hom (topMap
      ((Nat.cast_lt.2 s.lt_succ_self).trans hs) f z)) x.2

/-- The `s`-th map of a point of the strict fibre. -/
def strictToFilling :
    strictFibre (restriction (totTower b) s.le_succ) ⟶ simplexFillings (b.1 ⟨s, hs⟩) :=
  ⟨⟨fun x => ⟨topMap hs x.1, topMap_eq b hs x⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply (A := fun k : {k : ℕ // (k : ℕ∞) < min ((s + 1 : ℕ) : ℕ∞) N} =>
      C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) _).comp
        (continuous_subtype_val.comp continuous_subtype_val)⟩, rfl⟩

/-- A map with the boundary values of `b` is the `s`-th map of its family. -/
theorem fillingToStrict_strictToFilling : fillingToStrict b hs ≫ strictToFilling b hs = 𝟙 _ :=
  Subtype.ext (ContinuousMap.ext fun g => Subtype.ext (replaceMap_self b hs g _))

/-- A point of the strict fibre is the family of its `s`-th map. -/
theorem strictToFilling_fillingToStrict : strictToFilling b hs ≫ fillingToStrict b hs = 𝟙 _ := by
  refine Subtype.ext (ContinuousMap.ext fun x => Subtype.ext (Subtype.ext
    (funext fun ⟨k, hk⟩ => ?_)))
  rcases (Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hk.trans_le (min_le_left _ _)))).eq_or_lt with rfl | h
  · exact replaceMap_self b hs _ _
  · exact (replaceMap_of_lt b hs _ _ h).trans (congrArg (fun f : TotFamily Y (min (s : ℕ∞) N) =>
      f.1 ⟨k, lt_min (Nat.cast_lt.2 h) (hk.trans_le (min_le_right _ _))⟩) x.2).symm

/-- The maps `Δˢ → Yˢ` with the boundary values of `b` as points of the fibre of filtration `s`: the
family `b` with another `s`-th map, and the constant path. -/
def fillingToFiber : simplexFillings (b.1 ⟨s, hs⟩) ⟶ fiber (totTower b) s.le_succ :=
  fillingToStrict b hs ≫ strictToFibre _

/-- The fibre of filtration `s` of the tower of total spaces has the homotopy groups of the space of
maps `Δˢ → Yˢ` with the boundary values of `b`. -/
theorem fillingToFiber_bijective (n : ℕ) :
    Function.Bijective (basedHomotopyMap (fillingToFiber b hs) n) := by
  have h₁ := bijective_basedHomotopyMap (fillingToStrict_strictToFilling b hs)
    (strictToFilling_fillingToStrict b hs) n
  have h₂ := (strictToFibre_bijective (p := restriction (totTower b) s.le_succ)
    (TotFamily.isSerreFibration_restrict (min_le_min_right N (Nat.cast_le.2 s.le_succ))
      (min_eq_left hs.le) (min_eq_left (by exact_mod_cast Order.add_one_le_of_lt hs))) n).comp h₁
  rwa [show basedHomotopyMap (fillingToFiber b hs) n = _ from funext
    (basedHomotopyMap_comp (fillingToStrict b hs) (strictToFibre _) n)]

end ComplementaryLemmas
