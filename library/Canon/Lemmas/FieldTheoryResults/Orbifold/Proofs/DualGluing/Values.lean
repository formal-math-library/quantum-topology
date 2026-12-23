/-
The values of dual graphs and of reversed triangulations.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.WeightFree

/-!
# Dual graphs and the values of triangulations

The value of a dual graph is that of the triangulation in the reversed order.  So dual graphs of
two triangulations of one bordism have one value when the triangulations have the same values,
and with the absorption of cylinders the orbifold exists.

## Main results

* `FieldTheoryResults.Orbifold.vertexFactor_reversed`: the two factors of the weights of vertices agree.
* `FieldTheoryResults.Orbifold.smul_map_mem_stateSet`: the values of dual graphs.
* `FieldTheoryResults.Orbifold.dualGraph_independent`: they are independent of the triangulation.
* `FieldTheoryResults.Orbifold.nonempty_orbifoldRTTheory_of_stateSet`: the orbifold exists.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold
open DGGPR DefectTQFT DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r}

/-- **The weights of the vertices in the reversed order are those of the dual graph.** -/
theorem vertexFactor_reversed {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y}
    (t : BordismTriangulation W τ τ') :
    vertexFactor D (reversed t.toTriangulation) = D.volumeFactor t := by
  refine congrArg (fun m : ℕ => ((D.phi ^ m : kˣ) : k)) ?_
  refine (Equiv.sum_comp (Fin.revPerm (n := t.toTriangulation.numVertices)) _).symm.trans
    (Finset.sum_congr rfl fun v _ => ?_)
  rw [← boundaryWeight_eq_dualWeight t (t.toTriangulation.singleton_mem v),
    ← boundaryWeight_reversed t.toTriangulation {v}]
  exact congrArg (boundaryWeight (reversed t.toTriangulation))
    (Finset.map_singleton Fin.revPerm.toEmbedding v).symm

/-- The value of a system of a triangulated bordism with exponents of the dual weights is a value
of the triangulation in the reversed order. -/
theorem smul_mem_stateSet {S S' : BordismB.ExtendedSurface}
    {W : BordismB.ExtendedBordismB S S'} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} (t : BordismTriangulation W.toBordismB τ τ')
    {n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ} (hn : HasDualWeights t n)
    {g : Z.obj (halfDualSurface D S τ) ⟶ Z.obj (halfDualSurface D S' τ')}
    (hg : (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S τ)
      (S' := halfDualSurface D S' τ') Z.map W.weight g)
    (h : Fin (reversed t.toTriangulation).numVertices →
      Fin (reversed t.toTriangulation).numVertices → PUnit.{1}) :
    D.volumeFactor t • g ∈ stateSet D Z (S := halfDualSurface D S τ)
      (S' := halfDualSurface D S' τ') W.toBordismB W.weight (reversed t.toTriangulation)
      (reversedSign t.sign) h :=
  ⟨isFundamentalCycle_reversedSign t.isOfClass t.isFundamentalCycle,
    fun r => reversedExponent (n (reversedSimplex.symm r)), (isWeighting_reversed_iff t n).2 hn,
    hasSmoothEnds_datumData D t fun a => reversedExponent (n (orbifoldTet t a)), g, hg,
    by rw [vertexFactor_reversed]⟩

variable {Θ : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
  Z.obj (halfDualSurface D S τ) ≅ Z.obj (D.dualSurface S τ)}

/-- The map of a dual graph, read between the halved surfaces, gives a value of the
triangulation in the reversed order. -/
theorem smul_map_mem_stateSet (hΘ : ReadsSystem Θ) {S S' : BordismB.ExtendedSurface}
    (W : BordismB.ExtendedBordismB S S') {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB)
    (hG : D.IsDualGraph t G)
    (h : Fin (reversed t.toTriangulation).numVertices →
      Fin (reversed t.toTriangulation).numVertices → PUnit.{1}) :
    (Θ S τ).hom ≫ (D.volumeFactor t • Z.map (graphCobordism W G)) ≫ (Θ S' τ').inv ∈
      stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
        W.weight (reversed t.toTriangulation) (reversedSign t.sign) h := by
  obtain ⟨n, g, hn, hg, e⟩ := hΘ W τ τ' t G hG
  rw [e, Linear.smul_comp, Linear.comp_smul]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact smul_mem_stateSet t hn hg h

/-- **Dual graphs give one value** when all triangulations of a bordism have the same values. -/
theorem dualGraph_independent (hΘ : ReadsSystem Θ) (hfree : IsWeightFree D Z)
    (hinv : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t t' : BordismTriangulation W.toBordismB τ τ'),
      stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
          W.weight (reversed t.toTriangulation) (reversedSign t.sign) (fun _ _ => PUnit.unit) =
        stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
          W.weight (reversed t'.toTriangulation) (reversedSign t'.sign) fun _ _ => PUnit.unit)
    {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t t' : BordismTriangulation W.toBordismB τ τ')
    (G G' : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB)
    (hG : D.IsDualGraph t G) (hG' : D.IsDualGraph t' G') :
    D.volumeFactor t • Z.map (graphCobordism W G) =
      D.volumeFactor t' • Z.map (graphCobordism W G') :=
  (cancel_epi (Θ S τ).hom).1 ((cancel_mono (Θ S' τ').inv).1
    (((Category.assoc _ _ _).trans (stateSet_subsingleton hfree
      ((hinv W τ τ' t t').subset (smul_map_mem_stateSet hΘ W t G hG _))
      (smul_map_mem_stateSet hΘ W t' G' hG' _))).trans (Category.assoc _ _ _).symm))

/-- **The orbifold exists** when dual graphs exist, have the values of dual foams and read their
systems, weightings do not change the maps of systems, and all triangulations of a bordism have the
same values. -/
theorem nonempty_orbifoldRTTheory_of_stateSet (hθ : TensorCat.IsModular k θ)
    (hfoam : ReducesFoams D Z)
    (hG : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W τ τ'), t.IsFull →
      ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
        D.IsDualGraph t G)
    (hΘ : ReadsSystem Θ) (hfree : IsWeightFree D Z)
    (hinv : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t t' : BordismTriangulation W.toBordismB τ τ'),
      stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
          W.weight (reversed t.toTriangulation) (reversedSign t.sign) (fun _ _ => PUnit.unit) =
        stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
          W.weight (reversed t'.toTriangulation) (reversedSign t'.sign) fun _ _ => PUnit.unit) :
    Nonempty (OrbifoldRTTheory D Z) :=
  nonempty_orbifoldRTTheory hG hθ hfoam (dualGraph_independent hΘ hfree hinv) fun V hV =>
    value_absorbs_cylinders hG hΘ (ignoresExponents_of_isWeightFree hfree) V hV

end FieldTheoryResults.Orbifold

end
