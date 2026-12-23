/-
Knots with small reduced Khovanov homology over two elements.
-/
import Canon.Khovanov.Detection.Proofs.ConwayCoefficient
import Canon.Khovanov.Detection.Proofs.RankFive
import Canon.Khovanov.Detection.Proofs.RankTwoInequality
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceRank
import Canon.Lemmas.FurtherProofs.GenusLevel.Proofs.AboveGenus

/-!
# The trefoils and the figure-eight knot by rank and Conway coefficient

A knot with reduced Khovanov homology over two elements of dimension at most five has hat grid
homology of dimension at most five.  If the `z ^ 2` coefficient of its Conway polynomial is one or
minus one, the level one carries one class and no higher level carries any.  A level from the genus
on carries classes, so the genus is one, and a least Seifert surface is a fibre surface: the knot is
a trefoil or the figure-eight knot.

## Main results

* `KhovanovB.isotopicB_of_finrank_reducedHomology_le_five`: the three knots.
-/

open scoped Manifold DirectSum
open Metric FloerAnalysis.Grid

namespace KhovanovB

open Diagram

/-- **Rank at most five leaves three knots.**  A knot with reduced Khovanov homology over two
elements of dimension at most five and `z ^ 2` Conway coefficient one or minus one is a trefoil or
the figure-eight knot. -/
theorem isotopicB_of_finrank_reducedHomology_le_five
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (ha : IsUnit ((LinkPoly.conway D o).coeff 2)) (p : D.Edge)
    (h5 : Module.finrank (ZMod 2)
      (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) ≤ 5) :
    K.IsotopicB Knot.rightTrefoil.toSphere ∨ K.IsotopicB Knot.leftTrefoil.toSphere ∨
      K.IsotopicB Knot.figureEight.toSphere := by
  obtain ⟨n, G, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  obtain ⟨H, hH⟩ := exists_isHatKnotComplex hG
  set c : Fin n := ⟨0, hn⟩
  have hlevel : ∀ a : ℤ, 0 < a → levelRank H a ≠ 0 → a = 1 ∧ levelRank H a = 1 := fun _ =>
    KnotFloer.eq_one_and_levelRank_eq_one hD hG S c
      ((FarFloer.KhovanovRank.finrank_hat_le_finrank_reducedHomology K D o hD p n G hG S c).trans
        h5) ha hH
  -- the genus is one
  have hg := Nat.pos_of_ne_zero (genus_ne_zero_of_conway_coeff_two hD ha.ne_zero)
  obtain ⟨a, hga, hnon⟩ := FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology K hg
  have hmem : a ∈ levelSupport H := (mem_levelSupport_iff_gridHomology hH hG c a).2 (by
    by_contra! h
    have := hnon n G hG c
    exact not_subsingleton (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {c} d fun _ => (a : ℚ))
      ⟨fun x y => DFinsupp.ext fun d => (h d).elim _ _⟩)
  have ha1 := (hlevel a (by omega) (levelRank_ne_zero_of_mem_levelSupport H hmem)).1
  have hg1 : Knot.genus K = 1 := by omega
  -- a least Seifert surface is a fibre surface
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  obtain ⟨F', hF', hF'g⟩ := Knot.exists_isSeifertSurface_genus hF
  refine Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight
    (FarFloer.FibredDetection.isFibreSurface_of_levelRank_le_one hH (fun b hb => ?_) hF' hF'g)
    (hg1 ▸ hF'g)
  rcases eq_or_ne (levelRank H b) 0 with h | h
  · omega
  · exact (hlevel b (by omega) h).2.le

end KhovanovB
