/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.BridgedSpanning
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.Refine
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralVectors

/-!
# Decorated refinements of a connected filling span

A coloured graph off the boxes of a filling is a filling over the point, and refined by the graph
of the filling with units it is the neutral filling of a decorated refinement.  So in a quotient
that does not see refinements of fillings over the point, the vectors of the decorated refinements
of a connected filling of a non-empty surface span.

## Main results

* `ShortProofs.SurgeryHQFT.exists_refinements_of_colours`: the two refinements.
* `ShortProofs.SurgeryHQFT.span_quotient_neutralVector_eq_top`: the span.
-/

open Set CategoryTheory TensorCat DGGPR DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)

noncomputable section

universe w w' v' v u

namespace ShortProofs.SurgeryHQFT

attribute [local instance] neutralBraided

section Colours

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Colours off the boxes of a filling, as refinements.**  They are the colours of a filling
over the point in the same manifold, of which the graph of the filling makes a refinement with
the figure of a decorated refinement of the filling. -/
theorem exists_refinements_of_colours (P : Filling S φ)
    {Γ₁ : RibbonGraph P.bare.toCobordism} (h : Disjoint (boxSet Γ₁) (boxSet P.graph))
    (γ₁ : GraphColours Γ₁ (RevNeutral S)) :
    ∃ (R : Filling S φ) (hR : R.bare = P.bare) (B : NeutralDecoration R)
      (ρ₀ : Refinement (neutralFilling R B)) (ρ : Refinement P)
      (A : NeutralDecoration ρ.toFilling),
      (hR ▸ (fillingColours (neutralFilling R B)).figure :
          BordismFigure (RevNeutral S) P.bare.W) = γ₁.figure ∧
        (hR ▸ (fillingColours ρ₀.toFilling).figure :
          BordismFigure (RevNeutral S) P.bare.W) =
            (fillingColours (neutralFilling ρ.toFilling A)).figure := by
  classical
  let P₁ : Filling S φ := ⟨P.bare, P.isEmpty₀, emptyGraph _, ContinuousMap.const _ x,
    fun _ _ _ => rfl, emptyColouring S φ _⟩
  have hempty : boxSet (emptyGraph P.bare.toCobordism) = ∅ :=
    eq_empty_of_forall_notMem fun p hp => by
      rcases hp with hp | hp <;> simp only [mem_iUnion] at hp <;> obtain ⟨i, -⟩ := hp
      exacts [i.elim0, i.1.elim0]
  have h₁ : Disjoint (boxSet P₁.graph) (boxSet Γ₁) := by
    show Disjoint (boxSet (emptyGraph P.bare.toCobordism)) (boxSet Γ₁)
    rw [hempty]
    exact disjoint_bot_left
  obtain ⟨ρ₁, hρ₁⟩ := exists_refinement_unionGraph P₁ h₁
  let γe : GraphColours (emptyGraph P.bare.toCobordism) (RevNeutral S) :=
    ⟨fun a => a.1.elim0, fun c => c.elim0⟩
  have hγe : γe.figure = ⊥ := Prod.ext
    (eq_empty_of_forall_notMem fun z hz => by obtain ⟨a, -⟩ := hz; exact a.1.elim0)
    (eq_empty_of_forall_notMem fun z hz => by obtain ⟨c, -⟩ := hz; exact c.elim0)
  obtain ⟨γ, hγ⟩ : ∃ γ : GraphColours ρ₁.graph (RevNeutral S), γ.figure = γ₁.figure := by
    rw [hρ₁]
    obtain ⟨γ, hγ⟩ := exists_colours_unionGraph h₁ γe γ₁
    exact ⟨γ, hγ.trans (by rw [hγe, bot_sup_eq])⟩
  obtain ⟨B, hB⟩ := exists_neutralDecoration ρ₁.toFilling γ
  have hdisj : Disjoint (boxSet (neutralFilling ρ₁.toFilling B).graph) (boxSet P.graph) := by
    show Disjoint (boxSet ρ₁.graph) (boxSet P.graph)
    rw [hρ₁, boxSet_unionGraph]
    show Disjoint (boxSet (emptyGraph P.bare.toCobordism) ∪ boxSet Γ₁) (boxSet P.graph)
    rw [hempty, empty_union]
    exact h
  obtain ⟨ρ₀, hρ₀⟩ := exists_refinement_unionGraph (neutralFilling ρ₁.toFilling B) hdisj
  obtain ⟨γa, γb, hsplit⟩ : ∃ (γa : GraphColours ρ₁.graph (RevNeutral S))
      (γb : GraphColours P.graph (RevNeutral S)),
      (fillingColours ρ₀.toFilling).figure = γa.figure ⊔ γb.figure := by
    have key : ∀ (Γ : RibbonGraph P.bare.toCobordism) (γ : GraphColours Γ (RevNeutral S)),
        Γ = unionGraph ρ₁.graph P.graph hdisj →
          ∃ (γa : GraphColours ρ₁.graph (RevNeutral S))
            (γb : GraphColours P.graph (RevNeutral S)), γ.figure = γa.figure ⊔ γb.figure := by
      rintro _ γ rfl
      exact exists_split_colours_unionGraph _ γ
    exact key _ _ hρ₀
  obtain ⟨ρ, A, hA⟩ := exists_decorated_refinement P hdisj.symm γb γa
  exact ⟨ρ₁.toFilling, rfl, B, ρ₀, ρ, A, (congrArg GraphColours.figure hB).trans hγ,
    hsplit.trans ((sup_comm _ _).trans hA.symm)⟩

end Colours

section Span

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  {S : BraidedGCrossed k G C} [MonoidalLinear k (RevNeutral S)] [RigidCategory (RevNeutral S)]
  {θ : 𝟭 (RevNeutral S) ≅ 𝟭 (RevNeutral S)} {D : k}
  {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
  (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (Z.obj T))

/-- The vector of a decorated refinement carried to the surface of the filling. -/
def refinedVector (P : ExtendedFilling S φ) (ρ : Refinement P.toFilling)
    (A : NeutralDecoration ρ.toFilling) : bridgedSpan Z.isGraphTQFT.1 hfin P.surface :=
  ⟨(rtExtended X x Z.isGraphTQFT.1 hfin).act ρ.surfaceIso
      (neutralVector Z.isGraphTQFT.1 hfin ρ.toExtended A),
    act_mem_bridgedSpan Z.isGraphTQFT.1 hfin ρ.surfaceIso
      (neutralVector_mem Z.isGraphTQFT.1 hfin ρ.toExtended A)⟩

/-- A linear map on the bridged vectors of a surface does not see refinements if it has equal
values on the carried vectors of a filling over the point and of each of its refinements. -/
def IgnoresRefinements {M : ExtendedXSurface X x} {Y : Type v} [AddCommGroup Y] [Module k Y]
    (π : bridgedSpan Z.isGraphTQFT.1 hfin M →ₗ[k] Y) : Prop :=
  ∀ (R : ExtendedFilling (revNeutralCrossed S) pointConcat) (ρ₀ : Refinement R.toFilling)
    (a : R.surface.Iso (forgetSurface M)),
    π ⟨(rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act (isoTrans ρ₀.surfaceIso a)
        (bridgedVector Z.isGraphTQFT.1 hfin ρ₀.toExtended),
      act_bridgedVector_mem Z.isGraphTQFT.1 hfin _ _⟩ =
    π ⟨(rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act a
        (bridgedVector Z.isGraphTQFT.1 hfin R),
      act_bridgedVector_mem Z.isGraphTQFT.1 hfin _ _⟩

include hθ hD in
/-- **The decorated refinements of a connected filling of a non-empty surface span.** -/
theorem span_quotient_neutralVector_eq_top (P : ExtendedFilling S φ)
    [ConnectedSpace P.toFilling.bare.W] [Nonempty P.surface.toXManifold.M]
    {Y : Type v} [AddCommGroup Y] [Module k Y]
    (π : bridgedSpan Z.isGraphTQFT.1 hfin P.surface →ₗ[k] Y) (hπ : Function.Surjective π)
    (hkill : IgnoresRefinements Z hfin π) :
    Submodule.span k {y | ∃ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
      y = π (refinedVector Z hfin P ρ A)} = ⊤ := by
  classical
  have : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  have : Nonempty P.toFilling.bare.base₁.M := ‹Nonempty P.surface.toXManifold.M›
  have hZ := Z.isGraphTQFT.1
  let V' := rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin
  let T := Submodule.span k {y | ∃ (ρ : Refinement P.toFilling)
    (A : NeutralDecoration ρ.toFilling), y = π (refinedVector Z hfin P ρ A)}
  let O := offVectors Z (E := ⟨toClosedSurface P.toFilling.bare.xBase₁, P.lagrangian,
    P.isLagrangian⟩) (baseOutlet P.toFilling.bare) P.toFilling.graph P.weight
  have hoff : ∀ v ∈ O, ∃ hv : v ∈ bridgedSpan Z.isGraphTQFT.1 hfin P.surface,
      π ⟨v, hv⟩ ∈ T := by
    rintro v ⟨Γ₁, γ₁, G₁, hdisj, hG₁, rfl⟩
    obtain ⟨R, hR, B, ρ₀, ρ, A, hB, hA⟩ := exists_refinements_of_colours P.toFilling hdisj γ₁
    obtain ⟨bare, hb₀, Γ, g, hg, u⟩ := R
    dsimp only at hR
    subst hR
    let R' : ExtendedFilling (revNeutralCrossed S) pointConcat :=
      ⟨neutralFilling ⟨P.toFilling.bare, hb₀, Γ, g, hg, u⟩ B, P.lagrangian, P.isLagrangian,
        P.weight⟩
    let a : R'.surface.Iso (forgetSurface P.surface) := isoRefl (forgetSurface P.surface)
    have : IsEmpty R'.toFilling.bare.base₀.M := R'.toFilling.isEmpty₀
    have e₁ : V'.act a (bridgedVector Z.isGraphTQFT.1 hfin R') =
        DefectTQFT.fillingVector Z.map Z.unit
          (⟨extendedOutletBordism (RevNeutral S) (baseOutlet P.toFilling.bare), G₁, P.weight⟩ :
            DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended
              ⟨toClosedSurface P.toFilling.bare.xBase₁, P.lagrangian, P.isLagrangian⟩)) :=
      (act_eq_refl V' a (fun _ => rfl) _).trans
        (congrArg (fun m => (Z.unit.hom ≫ m).hom (1 : k)) (map_eq_of_figure hZ
          ((((fillingColours R'.toFilling).figure_toDecorated (baseOutlet R'.toFilling.bare)
            R'.lagrangian R'.isLagrangian R'.weight).trans hB).trans hG₁.symm) _))
    have e₂ : V'.act (isoTrans ρ₀.surfaceIso a)
        (bridgedVector Z.isGraphTQFT.1 hfin (Refinement.toExtended (P := R') ρ₀)) =
          (refinedVector Z hfin P ρ A).1 := by
      refine (act_eq_refl V' _ (fun _ => rfl) _).trans ?_
      let a' := forgetIso ρ.surfaceIso
      refine Eq.trans ?_ (Eq.symm (act_eq_refl V' (M := forgetSurface P.surface)
        a' (fun _ => rfl) (neutralVector Z.isGraphTQFT.1 hfin ρ.toExtended A)))
      exact congrArg (fun m => (Z.unit.hom ≫ m).hom (1 : k)) (map_eq_of_figure hZ
        ((((fillingColours ρ₀.toFilling).figure_toDecorated (baseOutlet P.toFilling.bare)
          P.lagrangian P.isLagrangian P.weight).trans hA).trans
          ((fillingColours (neutralFilling ρ.toFilling A)).figure_toDecorated
            (baseOutlet P.toFilling.bare) P.lagrangian P.isLagrangian P.weight).symm) _)
    have hv : DefectTQFT.fillingVector Z.map Z.unit
        (⟨extendedOutletBordism (RevNeutral S) (baseOutlet P.toFilling.bare), G₁, P.weight⟩ :
          DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended
            ⟨toClosedSurface P.toFilling.bare.xBase₁, P.lagrangian, P.isLagrangian⟩)) ∈
        bridgedSpan Z.isGraphTQFT.1 hfin P.surface :=
      (congrArg (· ∈ bridgedSpan Z.isGraphTQFT.1 hfin P.surface) e₁).mp
        (act_bridgedVector_mem Z.isGraphTQFT.1 hfin R' a)
    refine ⟨hv, Submodule.subset_span ⟨ρ, A, ?_⟩⟩
    refine (congrArg π (Subtype.ext e₁.symm)).trans ((hkill R' ρ₀ a).symm.trans ?_)
    exact congrArg π (Subtype.ext e₂)
  have hle : bridgedSpan Z.isGraphTQFT.1 hfin P.surface ≤ Submodule.span k O :=
    bridgedSpan_le_span_off hθ hD Z hfin (V := P.toFilling.bare) P.lagrangian
      P.isLagrangian P.toFilling.graph P.weight
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := hπ y
  have key : ∀ v ∈ Submodule.span k O,
      ∃ hv : v ∈ bridgedSpan Z.isGraphTQFT.1 hfin P.surface, π ⟨v, hv⟩ ∈ T := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hoff v hv
    | zero => exact ⟨zero_mem _, (congrArg (· ∈ T) π.map_zero).mpr (zero_mem T)⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨hv, hT⟩ := hv
      obtain ⟨hv', hT'⟩ := hv'
      exact ⟨add_mem hv hv', (congrArg (· ∈ T) (map_add π ⟨v, hv⟩ ⟨v', hv'⟩)).mpr
        (add_mem hT hT')⟩
    | smul c v _ hv =>
      obtain ⟨hv, hT⟩ := hv
      exact ⟨Submodule.smul_mem _ c hv, (congrArg (· ∈ T) (map_smul π c ⟨v, hv⟩)).mpr
        (Submodule.smul_mem T c hT)⟩
  exact (key z (hle hz)).2

end Span

end ShortProofs.SurgeryHQFT

end
