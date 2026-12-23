/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Theory
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.ExtendedQuotient
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Dimension

/-!
# Surgery theories from all coloured graphs

The surgery theories are defined by vectors of upright coloured graphs, which span the spaces of
surfaces.  Let a theory have vectors for all coloured graphs that fill surfaces, with the numbers of
the surgery formula for closed graphs.  In characteristic zero the vectors of the upright graphs
span its spaces already, as their dimensions are numbers of closed manifolds.  So this theory is the
surgery theory.

## Main results

* `ComplementaryLemmas.ExtendedQuotient.isSurgeryExtendedHQFT_of_forall_graph`: a theory with vectors for
  all coloured graphs is the surgery theory with gluing anomaly.
* `ComplementaryLemmas.SurgeryQuotient.isSurgeryHQFT_of_extends`: a theory that extends to a graph HQFT
  with the numbers of the surgery formula is the surgery theory.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT DefectTQFT.ExtendedXSurface
open DefectTQFT.ExtendedColouredXGraph FurtherTheory FurtherTheory.GraphHQFT AlgebraicTopology
open ShortProofs.SurgeryHQFT (isoRefl act_eq_refl)
open scoped Manifold TensorProduct

universe w' v' v

noncomputable section

namespace ComplementaryLemmas.ExtendedQuotient

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- **A theory with vectors for all coloured graphs is the surgery theory**, in characteristic zero.
Let the coloured graphs that fill a surface, upright or not, have vectors in its space, such that
cobordisms act on them by gluing, disjoint unions give tensor products, and a graph in a closed
manifold has the number of the surgery formula for each of its presentations.  Then the vectors of
the upright graphs span all spaces. -/
theorem isSurgeryExtendedHQFT_of_forall_graph (hS : S.IsGModular)
    (D : {D : k // IsNeutralRank S D}) {E : ExtendedHQFT X x k}
    (v : ∀ {M : ExtendedXSurface X x}, M.Filling S T.fundamentalGroupEquiv → E.space M)
    (hglue : ∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S T.fundamentalGroupEquiv)
      (Q : W.base₁.Filling S T.fundamentalGroupEquiv),
      P.IsComposite (.ofXCobordism S _ W) Q → v Q = E.τ W (v P))
    (hunion : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L)
      (P : M.Filling S T.fundamentalGroupEquiv) (P' : N.Filling S T.fundamentalGroupEquiv)
      (Q : L.Filling S T.fundamentalGroupEquiv), IsUnion U P P' Q →
        E.tensorIso U (v Q) = v P ⊗ₜ v P')
    (hclosed : ∀ (P : (empty X x).Filling S T.fundamentalGroupEquiv)
      (Q : SurgeryPresentation P.toXGraph) (t : Q.Drawing T.fundamentalGroupEquiv) (N : G → ℕ)
      (J : ∀ a, Fin (N a) → C) (hJ : S.grading.IsRepresentativeSet k N J),
      E.unitIso (empty X x) isEmpty_empty (v P) = P.surgeryValue Q t hS D hJ) :
    IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv E := by
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨E', ⟨-, _, _, v', hspan', hglue', hunion', hclosed'⟩, -⟩ :=
    exists_surgeryHQFT_proved x T S hS D D.2
  have hQ : ∀ P : (empty X x).Filling S T.fundamentalGroupEquiv, P.graph.IsUpright →
      ConnectedSpace P.space.W → ∃ Q : SurgeryPresentation P.toXGraph,
        Nonempty (Q.Drawing T.fundamentalGroupEquiv) := fun P hP hc =>
    have hempty := isEmpty_empty (X := X) (x := x)
    exists_drawing _ ⟨@Function.isEmpty _ _ hempty P.source.toDiffeomorph.symm, hP⟩
      (@Function.isEmpty _ _ hempty P.target.toDiffeomorph.symm) hc
  have hI := isVectorSystem_of_presentations (v := fun P _ => v P) hQ hS D.2
    (fun W P _ Q _ => hglue W P Q) hglue' (fun U P _ P' _ Q _ => hunion U P P' Q) hunion'
    (fun P _ Q t N J hJ => hclosed P Q t N J hJ) hclosed'
  refine ⟨T.isEilenbergMacLaneOne, hS, D.2, fun P _ => v P, fun M => ?_,
    fun W P _ Q _ => hglue W P Q, fun U P _ P' _ Q _ => hunion U P P' Q,
    fun P _ Q t N J hJ => hclosed P Q t N J hJ⟩
  refine eq_top_iff.2 ((hI.span_eq_top (fun M => ?_) M).ge.trans (Submodule.span_mono ?_))
  · refine eq_top_iff.2 ((hspan' M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨⟨M, P, hP⟩, isoRefl M, (act_eq_refl E' _ (fun _ => rfl) _).symm⟩
  · rintro _ ⟨⟨N, P, hP⟩, e, rfl⟩
    obtain ⟨Q, hQ, h, -⟩ := exists_vector_eq_act (v := fun P _ => v P)
      (fun W P _ Q _ => hglue W P Q) hglue' e P hP
    exact ⟨Q, hQ, h.symm⟩

end ComplementaryLemmas.ExtendedQuotient

namespace ComplementaryLemmas.SurgeryQuotient

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {T : PointedEilenbergMacLaneOne G X x} {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- **The restriction of every surgery graph HQFT is the surgery HQFT**, in characteristic zero. If
an HQFT extends to a graph HQFT that has, for every coloured graph in a closed manifold, the number
of the surgery formula for each of its presentations, then it is the surgery HQFT. -/
theorem isSurgeryHQFT_of_extends (hC : S.IsGModular) (hS : IsAnomalyFree S) {H : HQFT.{0} X x 2 k}
    {Z : FurtherTheory.GraphHQFT S T} (hZ : Z.Extends H)
    (hvalue : ∀ (P : ColouredXGraph S T.fundamentalGroupEquiv) h
      (Q : SurgeryPresentation P.toXGraph) (D : Q.Drawing T.fundamentalGroupEquiv) (N : G → ℕ)
      (J : ∀ a, Fin (N a) → C) (hJ : S.grading.IsRepresentativeSet k N J),
      Z.value P h = Q.value D hS hJ) :
    IsSurgeryHQFT S hS.canonicalRank T.fundamentalGroupEquiv H := by
  have := (isGModular_iff.1 hC).1
  have hD := isNeutralRank_canonicalRank hS
  obtain ⟨h, hτ, htensor, hunit⟩ := hZ
  have hE := isEmpty_empty (X := X) (x := x)
  let e M := (eqToIso (h M)).toLinearEquiv
  let y := (Z.unitIso (.empty S T.fundamentalGroupEquiv) inferInstance).symm 1
  refine isSurgeryExtendedHQFT_ofHQFT_iff.1 (ExtendedQuotient.isSurgeryExtendedHQFT_of_forall_graph
    T hC ⟨_, hD⟩ (fun {M} P => e M.toXManifold (Z.map P.toCobordism y)) (fun W P Q hQ => ?_)
    (fun {M N L} U P P' Q hQ => ?_) fun P Q t N J hJ => ?_)
  · obtain ⟨⟨c⟩, -⟩ := hQ
    have h₁ := hτ W.toXCobordism (.refl _) (.refl _) (Z.map P.toCobordism y)
    rw [Z.map_composite c]
    exact (act_eq_refl (.ofHQFT H) (isoRefl W.base₁) (fun _ => rfl) _).symm.trans
      (h₁.trans (congrArg (H.τ W.toXCobordism)
        (act_eq_refl (.ofHQFT H) (isoRefl W.base₀) (fun _ => rfl) _)))
  · obtain ⟨⟨U₀, U₁, hi, hj, ⟨c⟩⟩, -⟩ := hQ
    obtain rfl := ColouredSurface.DisjointUnion.eq_ofXManifold hi hj
    have h₀ : Z.unionIso U₀ y = y ⊗ₜ y := by
      refine (TensorProduct.congr (.refl k _) (Z.unitIso _ hE) ≪≫ₗ TensorProduct.rid k _).injective
        ((LinearEquiv.congr_fun (Z.unionIso_unit U₀ hE (Set.ext fun m => hE.elim m)
          (ColouredSurface.IsoOnto.eq_of_toFun_eq fun m => hE.elim m)) y).trans ?_)
      exact ((congrArg (· • y) ((Z.unitIso _ hE).apply_symm_apply 1)).trans (one_smul k y)).symm
    exact (LinearEquiv.congr_fun (htensor U.toDisjointUnion) (Z.map Q.toCobordism y)).symm.trans
      (congrArg (TensorProduct.congr _ _) ((LinearMap.congr_fun (Z.map_union c) y).trans
        (congrArg (TensorProduct.map _ _) h₀)))
  · have hb : (𝓡∂ (2 + 1)).boundary P.space.W = ∅ := by
      rw [← P.space.range_union, union_empty_iff, range_eq_empty_iff, range_eq_empty_iff]
      exact ⟨@Function.isEmpty _ _ hE P.source.toDiffeomorph.symm,
        @Function.isEmpty _ _ hE P.target.toDiffeomorph.symm⟩
    refine (LinearEquiv.congr_fun (hunit (empty X x).toXManifold hE) _).symm.trans (Eq.trans ?_
      ((hvalue P.toColouredXGraph hb Q t N J hJ).trans
        (surgeryValue_eq Q t hC hS (canonicalRank_ne_zero hS) hD hJ).symm))
    obtain ⟨⟨P, s, t⟩, n⟩ := P
    refine congrArg (fun W => Z.unitIso _ _ (Z.map W y)) (congrArg₂ (ColouredCobordism.mk P) ?_ ?_)
    · exact ColouredSurface.EndIso.eq_of_toDiffeomorph_eq (Diffeomorph.ext fun m => hE.elim m)
    · exact ColouredSurface.EndIso.eq_of_toDiffeomorph_eq (Diffeomorph.ext fun m => hE.elim m)

end ComplementaryLemmas.SurgeryQuotient

end
