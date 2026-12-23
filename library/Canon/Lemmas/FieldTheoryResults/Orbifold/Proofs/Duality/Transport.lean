/-
Dual graphs and state sums along diffeomorphisms.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.Transport
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Pullback
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateSum

/-!
# State sums along diffeomorphisms

A dual graph is carried by an equivalence of bordisms, and read through a diffeomorphism of the
incoming end, to a dual graph of the same colours.  So equivalent bordisms have one value, and
reading an end through a diffeomorphism puts its operator before the value.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.value_eq_of_equiv`: equivalent bordisms.
* `FieldTheoryResults.Orbifold.IsStateSum.value_mappingCylinder`: mapping cylinders.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory MonoidalCategory DGGPR DefectTQFT RibbonGraphB Set
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {S S' T : BordismB.ExtendedSurface} {W W' : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- An equivalence of bordisms fixes the collars at height zero, so carries triangulations. -/
def transportTriangulation (t : BordismTriangulation W τ τ')
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : CGP.IsBordismEquiv W W' ψ) :
    BordismTriangulation W' τ τ' :=
  t.transport ψ hψ.1
    (fun p hp => hψ.2.1.choose_spec.2 p (lt_of_eq_of_lt hp hψ.2.1.choose_spec.1))
    fun p hp => hψ.2.2.choose_spec.2 p (lt_of_eq_of_lt hp hψ.2.2.choose_spec.1)

/-- **An equivalence of bordisms carries dual graphs to dual graphs.** -/
theorem isDualGraph_map {t : BordismTriangulation W τ τ'}
    {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : CGP.IsBordismEquiv W W' ψ)
    (hG : D.IsDualGraph t G) : D.IsDualGraph (transportTriangulation t ψ hψ) (G.map ψ hψ) := by
  obtain ⟨R, K, o, hsub, hcol, hlab, hleg, hacr, hst, hth⟩ := hG
  have hco : ∀ x, coordinates (transportTriangulation t ψ hψ).toTriangulation (ψ x) =
      coordinates t.toTriangulation x := fun x => congrArg (fun y =>
        (t.toTriangulation.toHomeomorph.symm y).1) (ψ.symm_apply_apply x)
  have hloc : ∀ (h : G.nhd.Nonempty) s i,
      D.localCoord (transportTriangulation t ψ hψ) (G.map ψ hψ) h s i = D.localCoord t G h s i :=
    fun h s i => funext fun p => congrFun (hco (G.chart h p)) _
  have hmem : ∀ x (s : Finset (Fin t.toTriangulation.numVertices)),
      ψ x ∈ (transportTriangulation t ψ hψ).toTriangulation.simplex s ↔
        x ∈ t.toTriangulation.simplex s := fun x s =>
    ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, ψ.injective he⟩, fun ⟨y, hy, he⟩ => ⟨y, hy, congrArg ψ he⟩⟩
  refine ⟨R, K, o, hsub, hcol, hlab, hleg, fun h c => ?_, fun h ρ u hu hcube => ?_,
    fun h ρ s i hi => ?_⟩
  · exact (congrArg (IsAcrossTetrahedron _)
      (funext fun i => funext fun q => congrFun (hloc h _ i) _)).mpr (hacr h c)
  · obtain ⟨hstar, s, hs, hx⟩ := hst h ρ u hu hcube
    refine ⟨?_, s, hs, (hmem _ _).2 hx⟩
    exact (hco (G.chart h (G.diagram.strand ρ u))).symm ▸ hstar
  · intro P l u hu
    have hP : P = {u | u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ u ∈ openCube ∧
        G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1} :=
      Set.ext fun u => and_congr_right fun _ => and_congr_right fun _ => hmem _ _
    have hl : l = fun j u => D.localCoord t G h s j (G.diagram.strand ρ u) :=
      funext fun j => funext fun u => congrFun (hloc h s j) _
    rw [hP] at hu ⊢
    rw [hl, show D.localCoord (transportTriangulation t ψ hψ) (G.map ψ hψ) h s =
      D.localCoord t G h s from funext (hloc h s)]
    exact hth h ρ s i hi u hu

namespace IsStateSum

variable {Z : RTTheory k θ r} {V : StateValues D Z} (hV : IsStateSum D Z V)

include hV

/-- **Equivalent bordisms of one weight have one value.** -/
theorem value_eq_of_equiv (A B : BordismB.ExtendedBordismB S S')
    (h : A.toBordismB.Equiv B.toBordismB) (hw : A.weight = B.weight)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) :
    V A τ τ' = V B τ τ' := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨t, G, hG⟩ := hV.exists_dualGraph A.toBordismB τ τ'
  rw [← hV.eq_value A τ τ' t G hG,
    ← hV.eq_value B τ τ' _ (G.map ψ hψ) (isDualGraph_map ψ hψ hG)]
  exact congrArg (D.volumeFactor t • ·)
    (Z.isGraphTQFT.1.map_congr _ _ ⟨ψ, hψ, (G.figure_map ψ hψ).symm, hw⟩)

/-- **Reading the incoming end through a diffeomorphism puts its operator before the value.** -/
theorem value_relabelIn {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    (A : BordismB.ExtendedBordismB T S') (σ : OrderedTriangulation T.surface)
    (τ' : OrderedTriangulation S'.surface) :
    V (⟨A.toBordismB.relabelIn f hf, A.weight⟩ : BordismB.ExtendedBordismB S S')
        (pullTriangulation f hf σ) τ' =
      (MappingCylinder.operator Z.isGraphTQFT.1 (pullIso D hf hL σ)).hom ≫ V A σ τ' := by
  obtain ⟨t, G, hG⟩ := hV.exists_dualGraph A.toBordismB σ τ'
  let t' : BordismTriangulation (A.toBordismB.relabelIn f hf) (pullTriangulation f hf σ) τ' :=
    { toTriangulation := t.toTriangulation
      isOfClass := t.isOfClass
      sign := t.sign
      isFundamentalCycle := t.isFundamentalCycle
      inVertex := t.inVertex
      outVertex := t.outVertex
      strictMono_inVertex := t.strictMono_inVertex
      strictMono_outVertex := t.strictMono_outVertex
      inVertex_mem := t.inVertex_mem
      outVertex_mem := t.outVertex_mem
      inVertex_apply := fun y y' s hs hy => (t.inVertex_apply y y' s hs hy).trans
        (congrArg (fun x => A.toBordismB.inCollar (s, x)) (pull_apply (hf := hf) y).symm)
      outVertex_apply := t.outVertex_apply }
  have hG' : D.IsDualGraph t' (G.relabelIn (pullIso D hf hL σ)) := hG
  rw [← hV.eq_value A σ τ' t G hG,
    ← hV.eq_value (⟨A.toBordismB.relabelIn f hf, A.weight⟩ : BordismB.ExtendedBordismB S S') _ τ' t'
      (G.relabelIn (pullIso D hf hL σ)) hG', Linear.comp_smul]
  exact congrArg (D.volumeFactor t • ·) (MappingCylinder.map_relabelIn Z.isGraphTQFT.1
    (graphCobordism A G) (pullIso D hf hL σ))

/-- **A mapping cylinder acts by the operator of the diffeomorphism followed by a cylinder.** -/
theorem value_mappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    (σ : OrderedTriangulation T.surface) :
    V (BordismB.ExtendedBordismB.mappingCylinder f hf) (pullTriangulation f hf σ) σ =
      (MappingCylinder.operator Z.isGraphTQFT.1 (pullIso D hf hL σ)).hom ≫
        V (trivialCylinder T) σ σ :=
  hV.value_relabelIn hf hL (trivialCylinder T) σ σ

end IsStateSum

end FieldTheoryResults.Orbifold

end
