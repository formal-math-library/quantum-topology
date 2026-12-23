/-
Unoriented dotted cobordisms between smoothings without end points, oriented alternately.
-/
import Canon.Lemmas.Export.LinkHom.SeamlessFunctor

/-!
# Alternately oriented cobordisms

Orienting the circles of a smoothing without end points alternately turns unoriented cobordisms,
modulo the local relations and with coefficients in the ring of the disoriented category, into
disoriented cobordisms without seams.

## Main definitions

* `Export.alternatingFunctor`: cobordisms without seams in the disoriented category.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Export

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The functor that **orients alternately**: unoriented dotted cobordisms between smoothings
without end points modulo the local relations (sphere, dotted sphere, two dots and neck cutting),
with coefficients in `R`, as disoriented cobordisms over `R` with parameter `ω`.  A smoothing goes
to its circles without marks and the class of a dotted cobordism to that of the same surface with
the same dots and no seam.  This is the functor that the proof of Theorem 4.1 builds; that it is
faithful, and that complexes of links compare through it, are properties.

See more: clark-morrison-walker-functoriality p.61 ; clark-morrison-walker-functoriality p.62
Convention: any commutative `R`, unit `ω`; dotted relations (a dot is half a handle where `2` is invertible), two dots zero, so genus three is zero (p.14), as in `DisCob`; surfaces are abstract, orientations only marks and seams, so the alternating one is their absence; the functor as built, not its claims. -/
noncomputable def alternatingFunctor : Cob3Dotl R 0 ⥤ DisCob R ω :=
  LinkHom.seamlessDotl R ω

end Export
