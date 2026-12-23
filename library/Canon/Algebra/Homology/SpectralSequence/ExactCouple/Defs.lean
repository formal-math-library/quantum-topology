/-
Exact couples of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic

/-!
# Exact couples

An exact couple of modules over a ring `R` is a triangle of `R`-linear maps `i : D ⟶ D`,
`j : D ⟶ E`, `k : E ⟶ D` that is exact at its three vertices.  The derived couple and the
spectral sequence of an exact couple are in `Canon.Algebra.Homology.SpectralSequence.ExactCouple`.
-/

section

open CategoryTheory

universe u v

/-- An exact couple `⟨D, E; i, j, k⟩` of modules over a ring `R`: modules `D` and `E` with
linear maps `i : D → D`, `j : D → E`, `k : E → D` such that `ker j = im i`, `ker k = im j` and
`ker i = im k`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.508.
See more: Stacks Project, Tag 011Q; May, A primer on spectral sequences, Definition 2.1; Miller,
Lectures on Algebraic Topology, Definition 63.1 -/
structure ExactCouple (R : Type u) [Ring R] where
  /-- The modules `D` and `E`. -/
  (D E : ModuleCat.{v} R)
  /-- The map `i : D → D`. -/ i : D ⟶ D
  /-- The map `j : D → E`. -/ j : D ⟶ E
  /-- The map `k : E → D`. -/ k : E ⟶ D
  /-- `ker j = im i`. -/ exact_ij : Function.Exact i.hom j.hom
  /-- `ker k = im j`. -/ exact_jk : Function.Exact j.hom k.hom
  /-- `ker i = im k`. -/ exact_ki : Function.Exact k.hom i.hom

end
