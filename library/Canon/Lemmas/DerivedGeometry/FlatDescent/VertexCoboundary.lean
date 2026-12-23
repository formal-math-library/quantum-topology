import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexHomology
import Canon.Lemmas.InfinityCat.AbelianCones.Totalization

/-!
# The coboundaries of a cosimplicial diagram of modules

Let a functor `F` send the simplices into the category of a coherent diagram of modules.  The
alternating sums of the cofaces act on cycles and on homology, compatibly with the coboundary of
the vertices.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.cycleCoboundary`, `homologyCoboundary`;
* `DerivedGeometry.ModuleDiagram.mk_cycleCoboundary`, `comap_vertexCoboundary_vertexCycle`.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P]

/-- The arrow of the image of a map of simplices. -/
abbrev simplexArrow (F : SmallSimplex.{u} ⥤ P) {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') :
    F.obj (AsSmall.up.obj Δ) ⟶ F.obj (AsSmall.up.obj Δ') :=
  F.map (AsSmall.up.map f)

/-- The first vertex of a simplex. -/
abbrev firstVertex (n : ℕ) : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋n⦌ 0

variable (D : ModuleDiagram k P) (F : SmallSimplex.{u} ⥤ P)

/-- The alternating sum of the maps of the cofaces on cycles. -/
noncomputable def cycleCoboundary (e : ℤ) (s : ℕ) :
    (D.pair (F.obj (smallSimplex s))).module.toDGModule.cycles e →+
      (D.pair (F.obj (smallSimplex (s + 1)))).module.toDGModule.cycles e :=
  ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • DGModule.cyclesMapAlong
    (SemifreePair.algMap (D.arrow (simplexArrow F (SimplexCategory.δ i))))
    (DGModuleOver.Hom.map (D.arrow (simplexArrow F (SimplexCategory.δ i)))) e

/-- The alternating sum of the maps of the cofaces on homology. -/
noncomputable def homologyCoboundary (e : ℤ) (s : ℕ) :
    D.homologyGroup (F.obj (smallSimplex s)) e →+
      D.homologyGroup (F.obj (smallSimplex (s + 1))) e :=
  ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
    (D.homologyMap (simplexArrow F (SimplexCategory.δ i)) e).toAddMonoidHom

/-- The class of a coboundary is the coboundary of the class. -/
theorem mk_cycleCoboundary (e : ℤ) (s : ℕ)
    (c : (D.pair (F.obj (smallSimplex s))).module.toDGModule.cycles e) :
    (QuotientAddGroup.mk (D.cycleCoboundary F e s c) :
        D.homologyGroup (F.obj (smallSimplex (s + 1))) e) =
      D.homologyCoboundary F e s (QuotientAddGroup.mk c) := by
  simp only [cycleCoboundary, homologyCoboundary, AddMonoidHom.finsetSum_apply,
    QuotientAddGroup.mk_sum, AddMonoidHom.smul_apply, QuotientAddGroup.mk_zsmul]
  rfl

/-- The coboundary of the vertex of a cycle is the vertex of the coboundary. -/
theorem comap_vertexCoboundary_vertexCycle (e : ℤ) (s : ℕ)
    (c : (D.pair (F.obj (smallSimplex s))).module.toDGModule.cycles e) :
    (D.complex.comap F).vertexCoboundary e s (D.vertexCycle (F.obj (smallSimplex s)) e c) =
      D.vertexCycle (F.obj (smallSimplex (s + 1))) e (D.cycleCoboundary F e s c) := by
  simp only [cycleCoboundary, AddMonoidHom.finsetSum_apply, map_sum, AddMonoidHom.smul_apply,
    map_zsmul]
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    ((AbDiagram.edgeAct_comap (D.elements e) F _ _).trans (D.edgeAct_vertexCycle _ e c))

end DerivedGeometry.ModuleDiagram
