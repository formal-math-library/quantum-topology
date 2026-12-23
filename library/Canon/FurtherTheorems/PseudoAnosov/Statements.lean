/-
The uniqueness of the pseudo-Anosov structure of a mapping class: statement.
-/
import Canon.FurtherTheorems.PseudoAnosov

/-!
# Uniqueness of the pseudo-Anosov structure

In the classification of Nielsen and Thurston the measured foliations of a pseudo-Anosov class are
unique up to isotopy and up to a factor for each of the two transverse measures, and the stretch
factor is unique.
-/

namespace FurtherTheorems.PseudoAnosov

/-- **Uniqueness of the pseudo-Anosov structure.**  Let `f` and `g` be homeomorphisms of a closed
orientable surface with finitely many marked points that are isotopic relative to the marked
points.  Let `f` be pseudo-Anosov with the transverse pair `F` of measured foliations and the
stretch factor `c`, and `g` with the pair `F'` and the stretch factor `c'`.  Then `c = c'`, and the
pairs `F` and `F'` are isotopic up to scaling: a homeomorphism isotopic to the identity, relative to
the marked points, carries the two foliations of `F` to those of `F'` and multiplies each of the two
transverse measures by a positive constant.

Catalogue: qt-thm-w-part-nielsen-thurston-classification-1
Convention: marked points are read as punctures: homeomorphisms and isotopies of the punctured surface extend uniquely over them. -/
theorem eq_and_isIsotopicUpToScaling {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {F F' : Surface.TransverseMeasuredFoliations ι}
    {f g : S ≃ₜ S} {c c' : ℝ} (hf : IsPseudoAnosovWith F f c) (hg : IsPseudoAnosovWith F' g c')
    (hfg : g.IsotopicB f) :
    c = c' ∧ IsIsotopicUpToScaling F F' :=
  sorry

end FurtherTheorems.PseudoAnosov
