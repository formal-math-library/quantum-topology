/-
Graph bases of Blanchet's field theory, proved.
-/
import Canon.Homfly.GraphBasis.Proofs.Category.Family
import Canon.Homfly.GraphBasis.Proofs.Category.Scalars
import Canon.Homfly.GraphBasis.Proofs.Closed.Unique
import Canon.Homfly.GraphBasis.Proofs.ConnectedBases
import Canon.Homfly.GraphBasis.Proofs.Count.BasisOfSpanning
import Canon.Homfly.GraphBasis.Proofs.Count.FamilyWeight
import Canon.Homfly.GraphBasis.Proofs.Count.Spine
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.CutRelation
import Canon.Homfly.GraphBasis.Proofs.Trade.HasTradeLaw
import Canon.Homfly.GraphBasis.Proofs.Existence.Spine
import Canon.Homfly.GraphBasis.Proofs.Pairing.ModelPairing
import Canon.Homfly.GraphBasis.Proofs.Spanning.Multilinear
import Canon.Homfly.GraphBasis.Proofs.Spanning.Spanning
import Canon.Homfly.GraphBasis.Proofs.Spine.Components
import Canon.Homfly.GraphBasis.Proofs.SpineVectors
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphTheory
import Canon.Homfly.GraphBasis.Statements

/-!
# Graph bases of the theory of `H^{N,K}`, proved

The category is modular with the simple objects of `Γ_{N,K}`, its graph theory exists, every
surface has a spine, and the colourings of a spine span and are no more than the dimension: for a
connected surface by spanning, pairing on a model and counting, in general by splitting off parts.

## Main results

* `Homfly.sunSkein_graphBasis_proved`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR SkeinStructure.GraphBasis
open scoped DirectSum TensorProduct

noncomputable section

universe w

namespace Homfly

/-- **Graph bases of the field theory of the `SU(N)` skein category.**

Route: that `H^{N,K}` is modular with the simple objects `V μ`, Blanchet's theorem, is
`SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein`.  The field theory, which the
source takes from Turaev, is here the universal construction on the closed invariant
(`SkeinStructure.GraphBasis.exists_graphTheory`, with the uniqueness
`SkeinStructure.GraphBasis.hasUniqueInvariant` and the finitely many spanning fillings
`SkeinStructure.GraphBasis.exists_spansBeside`).  The source states the basis without proof, for
the solid torus with its core.  Departures: the basis is proved for every surface and spine.  A
spine exists by `SkeinStructure.GraphBasis.exists_spineHandlebody`.  For a connected surface
(`SkeinStructure.GraphBasis.hasSpineBases_of_connectedSpace`) the fillings of one manifold span by
`SkeinStructure.GraphBasis.span_manifoldVectors_eq_top` and the trade law
`SkeinStructure.GraphBasis.exists_hasTradeLaw`, the colourings of the spine span these by
`SkeinStructure.GraphBasis.IsLocalTheory.fillingVector_mem_span_spineVectors`, and they are no
more than the dimension by `SkeinStructure.GraphBasis.card_edgeColourings_le_genusWeight` and the
pairing `SkeinStructure.GraphBasis.Pairing.isPaired_pairingSurface` of a standard filling with
its closings, in place of the Verlinde formula.  Any surface follows by
`SkeinStructure.GraphBasis.hasSpineBases_of_connected`; the basis and the direct sum by
`SkeinStructure.GraphBasis.exists_basis_of_multilinear_span` and
`SkeinStructure.GraphBasis.nonempty_equiv_of_finrank_eq`. -/
theorem sunSkein_graphBasis_proved {k : Type w} [Field k] [CharZero k] (N K : ℕ) (hN : 2 ≤ N)
    (hK : 1 ≤ K) (x s : kˣ) (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory k N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    let Γ := YoungDiagram.admissible N K
    let V : Γ → H := fun μ =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
        (SUNSkeinCategory.young x s μ.1)
    TensorCat.IsModular k θ ∧
    (∃ e : Γ ≃ TensorCat.SimpleClass H, ∀ μ, Nonempty ((e μ).out ≅ V μ)) ∧
    ∀ D : k, D ^ 2 = TensorCat.premodularDim k θ →
      ∃ (obj : DecoratedSurface H → ModuleCat.{w} k)
        (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
        (μ : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
        (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u ∧
      ∀ S : DecoratedSurface H, (∀ p ∈ S.marks, ∃ ν, p.colour = V ν) →
        Module.Finite k (obj S) ∧
        (∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine) ∧
        ∀ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine →
          let G := M.graph.diagram.graph
          let Col := M.edgeColourings V
          let Hom := fun (c : Col) (v : Fin G.coupons) =>
            G.baseColour (fun r => V (c.1 r)) v false ⟶ G.baseColour (fun r => V (c.1 r)) v true
          (∀ B : ∀ c v, Module.Basis (Fin (Module.finrank k (Hom c v))) k (Hom c v),
            ∃ b : Module.Basis (Σ c : Col, ∀ v, Fin (Module.finrank k (Hom c v))) k (obj S),
              ∀ j, b j = (u.hom ≫ map (M.recolour ⟨fun r => V (j.1.1 r), fun v => B j.1 v (j.2 v)⟩
                j.1.2)).hom (1 : k)) ∧
          Nonempty (obj S ≃ₗ[k] ⨁ c : Col, ⨂[k] v, Hom c v) := by
  intro H θ Γ V
  obtain ⟨hmod, he⟩ := isModular_additiveCompletion_sunSkein hN hK x s hx hs
  refine ⟨hmod, he, fun D hD => ?_⟩
  have hS := isSimpleObject_of_simple_sunSkein hN hK x s hx hs
  obtain ⟨e, he⟩ := he
  have huniq := hasUniqueInvariant (C := H) (D := D) hmod
  obtain ⟨obj, map, μ, u, hT, hloc, hsub, hfin, hval⟩ := exists_graphTheory (C := H) hmod hS hD
    huniq (anomaly_ne_zero hmod hS hD)
    (exists_spansBeside hmod hS hD)
  refine ⟨obj, map, μ, u, hT, fun S hSc => ⟨hfin S, exists_spineHandlebody S, fun M hM => ?_⟩⟩
  have := (finite_admissible hN hK).fintype
  obtain ⟨-, dual, hdual, -⟩ := exists_dual_finrank_hom hmod hS e he
  obtain ⟨a, ha, hloop⟩ := exists_eval_loopExpr_unit (C := H) hmod
  obtain ⟨G, htrade⟩ := exists_hasTradeLaw hmod hS hD hloc.functor hloc.universal hval (𝟙_ H)
  have hdom : TensorCat.Dominates k V := dominates_of_listing hmod hS e he
  have hbases : ∀ T : DecoratedSurface H, (∀ p ∈ T.marks, ∃ ν, p.colour = V ν) →
      ConnectedSpace T.surface.carrier → HasSpineBases map u V T := fun T hTc _ => by
    obtain ⟨ν, hν⟩ : ∃ ν : MarkedPoint H T.surface → Γ, ∀ p ∈ T.marks, V (ν p) = p.colour := by
      classical
      refine ⟨fun p => if h : ∃ ν, p.colour = V ν then h.choose else
        ⟨⊥, bot_mem_admissible (by omega)⟩, fun p hp => ?_⟩
      simp only [dif_pos (hTc p hp)]
      exact (hTc p hp).choose_spec.symm
    exact hasSpineBases_of_connectedSpace hmod hS e he hdual hloc hfin hval
      (fun G l r => Pairing.isPaired_pairingSurface hmod hS hD G l _) htrade
      ha hloop (fun M hM => hloc.fillingVector_mem_span_spineVectors hsub hdom
        (exists_smul_id_of_listing hS e he) (fun i j h f => hom_eq_zero_of_listing hmod e he h f)
        (fun p hp => ⟨ν p, hν p hp⟩) hM) ν hν
        (card_edgeColourings_le_genusWeight hmod hS e he hdual ν hν)
  obtain ⟨hspan, hcount⟩ := hasSpineBases_of_connected hloc.functor
    (fun T hTc hTV => hbases T hTV hTc) S hSc M hM
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ c : M.edgeColourings V, MultilinearMap k (vertexSpace V M c) (obj S),
      ∀ c f, Φ c f = fillingVector map u (M.recolour ⟨fun r => V (c.1 r), f⟩
        (eq_of_mem_edgeColourings c.2)) := by
    choose Φ hΦ using exists_multilinearMap_fillingVector hloc.functor hloc.universal hval hmod hS
      hD huniq V M
    exact ⟨Φ, hΦ⟩
  have hspan' : Submodule.span k (⋃ c, Set.range (Φ c)) = ⊤ := by
    refine Eq.trans ?_ hspan
    refine congrArg _ (Set.iUnion_congr fun c => ?_)
    exact congrArg Set.range (funext fun f => hΦ c f)
  have : TensorCat.IsFusion k H := hmod.1.1
  have : ∀ (c : M.edgeColourings V) v, FiniteDimensional k (vertexSpace V M c v) :=
    fun c v => TensorCat.IsLocallyFinite.finite_hom _ _
  refine ⟨fun B => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_basis_of_multilinear_span Φ hspan' hcount B
    exact ⟨b, fun j => (hb j).trans (hΦ _ _)⟩
  · obtain ⟨b, -⟩ := exists_basis_of_multilinear_span Φ hspan' hcount
      fun c v => Module.finBasis k (vertexSpace V M c v)
    exact nonempty_equiv_of_finrank_eq b

end Homfly
