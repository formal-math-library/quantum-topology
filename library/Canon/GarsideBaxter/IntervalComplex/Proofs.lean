import Canon.GarsideBaxter.IntervalComplex.Statements
import Canon.Lemmas.GarsideBaxter.Artin.Hurwitz
import Canon.Lemmas.GarsideBaxter.Garside.AffineGraded
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalFlag

/-!
# Asphericity of the dual interval complex: proof

The interval of an affine Coxeter element sits in the group of a completed germ, which is a
Garside germ, and the flag complex of the interval on the subgroup that it generates there is
finitely null.
-/

open Topology

namespace GarsideBaxter

open Polyhedron

/-- **The dual interval complex is aspherical, proved.**

Route: that of Paolini and Salvetti in outline, with these departures.
* The lattice of the crystallographic completion of McCammond and Sulway is replaced by a
  completed germ, built by linear algebra: the horizontal elements of `[1, w]` split along the
  orbits of the simple horizontal roots (`GarsideBaxter.horizontalSystem`,
  `GarsideBaxter.HorizontalSystem.splitting`), the doubled components are glued to `[1, w]`, and
  the result has meets (`GarsideBaxter.PreGerm.Horizontal.exists_gluedMul_meet`), those of
  elliptic elements from simple systems of interval elements
  (`GarsideBaxter.exists_simpleBasis`, `GarsideBaxter.HorizontalSystem.exists_pre_meet`).
* The subgroup that `[1, w]` generates in the group of this germ
  (`GarsideBaxter.exists_isGradedMap_coxeter`) is used for the dual Artin group, so the
  injectivity results of McCammond and Sulway are not needed.
* Its flag complex of `[1, w]` is finitely null by removing vertices from the top
  (`GarsideBaxter.SplitInterval.isFinitelyNull_flag`), in place of the theorem of Charney, Meier
  and Whittlesey, the lemmas on the diagonal and horizontal subcomplexes, the Mayer–Vietoris
  sequence and the theorems of Hurewicz and Whitehead. It covers the interval complex
  (`GarsideBaxter.Polyhedron.intervalComplex_aspherical_of_flag`). -/
theorem intervalComplex_aspherical_proved {B W : Type*} [Finite B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsIrreducibleAffine) {w : W}
    (hw : IsCoxeterElement cs w) :
    PathConnectedSpace (IntervalComplex cs w) ∧
      ∀ x : IntervalComplex cs w, ∀ n ≥ 2, Subsingleton (π_ n (IntervalComplex cs w) x) := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨l, hl, hmem, rfl⟩ := hw
  have he : cs.mulEquiv (cs.wordProd l) = M.toCoxeterSystem.wordProd l := mulEquiv_wordProd cs l
  obtain ⟨G, _, φ, deg, hφ, hprod, hnull⟩ := exists_isGradedMap_coxeter hM hl hmem
  rw [← he] at hφ hprod hnull
  refine intervalComplex_aspherical_of_flag (hφ.comp_mulEquiv cs) (fun a ha b hb c hc h => ?_) ?_
  · refine cs.mulEquiv.injective ((map_mul cs.mulEquiv a b).trans ?_)
    exact hprod _ ((mulEquiv_mem_reflectionInterval_iff cs).2 ha) _
      ((mulEquiv_mem_reflectionInterval_iff cs).2 hb) _
      ((mulEquiv_mem_reflectionInterval_iff cs).2 hc) h
  · rwa [Set.image_comp, mulEquiv_image_reflectionInterval]

end GarsideBaxter
