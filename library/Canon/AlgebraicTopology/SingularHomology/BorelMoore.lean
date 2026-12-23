import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

open CategoryTheory Limits Filter Topology

namespace AlgebraicTopology

/-- The Borel–Moore homology `H^BM_i(X; ℤ)` of a topological space `X`: the reduced singular
homology `H̃_i(X⁺; ℤ)` of the one-point compactification `X⁺ = OnePoint X`, the cokernel of the
map `H_i(pt; ℤ) ⟶ H_i(X⁺; ℤ)` induced by the inclusion of the point at infinity.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, p. 91, prose (unnumbered, heading 'Fundamental Class').
Catalogue: rt-def-borel-moore-homology. -/
noncomputable def borelMooreHomology (X : TopCat.{0}) (i : ℕ) : ModuleCat.{0} ℤ :=
  cokernel (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ (OnePoint.infty : OnePoint X), continuous_const⟩))

/-- The pushforward `f_* : H^BM_i(X) ⟶ H^BM_i(Y)` along a continuous map `f` with
`f⁻¹(K)` relatively compact for closed compact `K` (a proper map, e.g. a closed embedding of
Hausdorff spaces): it is induced by the extension `X⁺ ⟶ Y⁺` of `f` fixing `∞`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, p. 91, prose (unnumbered, heading 'Fundamental Class').
Catalogue: rt-def-fundamental-class -/
noncomputable def borelMooreHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Tendsto f.hom (coclosedCompact X) (coclosedCompact Y)) (i : ℕ) :
    borelMooreHomology X i ⟶ borelMooreHomology Y i :=
  cokernel.map _ _ (𝟙 _) (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
    (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨OnePoint.map f.hom, OnePoint.continuous_map f.hom.continuous hf⟩)) (by
      rw [Category.id_comp, ← Functor.map_comp]
      rfl)

end AlgebraicTopology
