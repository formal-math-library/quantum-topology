/-
Knot Floer homology, the genus of a knot and fibred knots: statements.
-/
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.Grid.SignAssignment
import Canon.Knot.Fibred
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knot Floer homology, the genus and fibred knots

The hat knot Floer homology of a knot `K` in the 3-sphere is taken in its combinatorial form: for
a planar grid diagram `G` presenting `K`, a sign assignment `S` and a column `i` of `G`, the group
`HL-hat_d(K, s)` is `G.gridHomology ℤ S.sign {i} d fun _ => s`, the grid homology with integer
coefficients in Maslov grading `d` and Alexander grading `s` in which the variable of the `O` of
column `i` is set to zero.  The diagram of a knot has a single component, so one such variable is
set to zero and the Alexander multi-grading has the single entry `s`.  The part of the knot Floer
homology in Alexander grading `s` is the direct sum of these groups over all Maslov gradings `d`.

Every statement below is made for all grid diagrams presenting the knot, all sign assignments and
all columns; no diagram is chosen.

## Main statements

* `KnotFloer.isGreatest_genus`: the genus of a knot is the largest Alexander grading in which its
  knot Floer homology does not vanish.
* `KnotFloer.isFibred_of_top_addEquiv_int`: if the knot Floer homology in the top Alexander
  grading is infinite cyclic, the knot is fibred and every Seifert surface of minimal genus is a
  fibre.
* `KnotFloer.isFibred_iff_top_addEquiv_int_of_genus_eq_one`: a knot of genus one is fibred exactly
  when its knot Floer homology in Alexander grading one is infinite cyclic.
* `KnotFloer.top_addEquiv_int_of_isFibred`: the knot Floer homology of a fibred knot in the top
  Alexander grading is infinite cyclic.
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- Let `K` be a knot in the 3-sphere, presented by a grid diagram `G`, with a sign assignment `S`
and a column `i` of `G`.  Among the integers `s` for which the direct sum over all Maslov gradings
`d` of the hat grid homology groups of `G` with integer coefficients in Alexander grading `s` is
not the zero group, the genus of `K` is the greatest.

Catalogue: qt-thm-knot-floer-homology-detects-the-seifert-genus

Convention: `HL-hat_d(K, s)` is the grid homology over `ℤ` of a grid diagram `G` of `K` in which the variable of the `O` of one column `i` is set to zero, a knot diagram having a single component; the claim is made for every `G`, every sign assignment and every `i`.
First proved or stated (we believe): Ozsváth, Szabó (2003), Holomorphic disks and genus bounds. -/
theorem isGreatest_genus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    IsGreatest {s : ℤ | Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ))}
      (Knot.genus K : ℤ) :=
  sorry

/-- Let `K` be a knot in the 3-sphere of genus `g`, presented by a grid diagram `G`, with a sign
assignment `S` and a column `i` of `G`.  If the direct sum over all Maslov gradings `d` of the hat
grid homology groups of `G` with integer coefficients in Alexander grading `g` is isomorphic to
`ℤ`, then `K` is fibred, and every Seifert surface of `K` of genus `g` is a fibre surface: after
removal of the knot it is a fibre of a fibration of the complement of `K` over the circle by
interiors of Seifert surfaces.

Catalogue: qt-thm-knot-floer-homology-detects-fibred-knots

Convention: `HL-hat_d(K, s)` is the grid homology over `ℤ` of a grid diagram `G` of `K` in which the variable of the `O` of one column `i` is set to zero, a knot diagram having a single component; the claim is made for every `G`, every sign assignment and every `i`.
First proved or stated (we believe): Ni (2006), Knot Floer homology detects fibred knots; Ghiggini (2006), Knot Floer homology detects genus-one fibred knots [earlier, genus-one case]. -/
theorem isFibred_of_top_addEquiv_int
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n)
    (h : Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ)) :
    Knot.IsFibred K ∧
      ∀ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Knot.IsSeifertSurface K F → Surface.IsOfType F (Knot.genus K) 1 0 →
          Knot.IsFibreSurface K F :=
  sorry

/-- Let `K` be a knot in the 3-sphere of genus one, presented by a grid diagram `G`, with a sign
assignment `S` and a column `i` of `G`.  Then `K` is fibred if and only if the direct sum over all
Maslov gradings `d` of the hat grid homology groups of `G` with integer coefficients in Alexander
grading `1` is isomorphic to `ℤ`.

Catalogue: qt-thm-knot-floer-homology-detects-genus-one-fibred-knots

Convention: `HL-hat_d(K, s)` is the grid homology over `ℤ` of a grid diagram `G` of `K` in which the variable of the `O` of one column `i` is set to zero, a knot diagram having a single component; the claim is made for every `G`, every sign assignment and every `i`.
First proved or stated (we believe): Ghiggini (2006), Knot Floer homology detects genus-one fibred knots; the direction from fibred to ℤ is due to Ozsváth, Szabó (2002), Heegaard Floer homology and contact structures. -/
theorem isFibred_iff_top_addEquiv_int_of_genus_eq_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.genus K = 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    Knot.IsFibred K ↔
      Nonempty ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (1 : ℚ)) ≃+ ℤ) :=
  sorry

/-- Let `K` be a fibred knot in the 3-sphere, of genus `g`, presented by a grid diagram `G`, with
a sign assignment `S` and a column `i` of `G`.  Then the direct sum over all Maslov gradings `d`
of the hat grid homology groups of `G` with integer coefficients in Alexander grading `g` is
isomorphic to `ℤ`.

Catalogue: qt-thm-top-knot-floer-group-of-a-fibred-knot

Convention: `HL-hat_d(K, s)` is the grid homology over `ℤ` of a grid diagram `G` of `K` in which the variable of the `O` of one column `i` is set to zero, a knot diagram having a single component; the claim is made for every `G`, every sign assignment and every `i`.
First proved or stated (we believe): Ozsváth, Szabó (2002), Heegaard Floer homology and contact structures. -/
theorem top_addEquiv_int_of_isFibred
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFibred K)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ) :=
  sorry

end KnotFloer
