/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.ChangeData
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.ClosedSpanning
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.EmptyValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.Induction

/-!
# The first entries of the related vectors span

In the theory of a modular category on the reversed neutral component the vectors of the decorated
refinements of a filling span, whatever the components of its manifold: they follow disjoint
unions and changes of the Lagrangian subspace and weight, and span for connected manifolds and for
the empty one.

## Main results

* `ShortProofs.SurgeryHQFT.exists_change_refinedVector`: changes of the extension data.
* `ShortProofs.SurgeryHQFT.span_fst_relatedPairs_eq_top`: the span.
-/

open CategoryTheory TensorCat DGGPR DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open DefectTQFT.MappingCylinder

noncomputable section

universe w w' v' v u

namespace ShortProofs.SurgeryHQFT

attribute [local instance] neutralBraided

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  {S : BraidedGCrossed k G C} [MonoidalLinear k (RevNeutral S)] [RigidCategory (RevNeutral S)]
  {θ : 𝟭 (RevNeutral S) ≅ 𝟭 (RevNeutral S)} {D : k}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  (Z : RTTheory k θ D)
  (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (Z.obj T))

omit [IsAlgClosed k] [MonoidalLinear k (RevNeutral S)] in
/-- The carried vector of a decorated refinement is that of the refined filling. -/
theorem refinedVector_eq (P : ExtendedFilling S φ)
    (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling) :
    (refinedVector Z hfin P ρ A).1 = neutralVector Z.isGraphTQFT.1 hfin ρ.toExtended A := by
  let V' := rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin
  let a := forgetIso ρ.surfaceIso
  exact act_eq_refl V' (M := forgetSurface P.surface) a (fun _ => rfl)
    (neutralVector Z.isGraphTQFT.1 hfin ρ.toExtended A)

omit [IsAlgClosed k] [MonoidalLinear k (RevNeutral S)] in
/-- **A change of the Lagrangian subspace and of the weight carries the vectors of the decorated
refinements onto spanning ones.** -/
theorem exists_change_refinedVector (P P' : ExtendedFilling S φ)
    (h : P.toFilling = P'.toFilling) :
    ∃ T : (rtExtended X x Z.isGraphTQFT.1 hfin).space P.surface →ₗ[k]
        (rtExtended X x Z.isGraphTQFT.1 hfin).space P'.surface,
      Function.Surjective T ∧
        ∀ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
          ∃ (ρ' : Refinement P'.toFilling) (A' : NeutralDecoration ρ'.toFilling),
            T (refinedVector Z hfin P ρ A).1 = (refinedVector Z hfin P' ρ' A').1 := by
  have hZ := Z.isGraphTQFT.1
  obtain ⟨F, L, hL, n⟩ := P
  obtain ⟨F', L', hL', n'⟩ := P'
  obtain rfl : F = F' := h
  have : IsEmpty F.bare.base₀.M := F.isEmpty₀
  let B : DecoratedSurface (RevNeutral S) :=
    DecoratedSurface.ofExtended ⟨toClosedSurface F.bare.xBase₁, L, hL⟩
  obtain ⟨m, hm⟩ := exists_map_rechoose hZ
    (S := (DecoratedSurface.empty : DecoratedSurface (RevNeutral S))) (T := B) rfl rfl
    (baseOutlet F.bare).bordism hL' n n'
  let T := (Z.map (DecoratedCobordism.plain (S := B) (S' := rechoose B L' hL') rfl rfl
    (BordismB.cylinder B.surface) m)).hom
  refine ⟨T, surjective_map_plain_rechoose hZ (T := B) rfl hL' m, fun ρ A => ⟨ρ, A, ?_⟩⟩
  let Q := neutralFilling ρ.toFilling A
  have : IsEmpty Q.bare.base₀.M := Q.isEmpty₀
  let γ := fillingColours Q
  have key := hm (γ.decorated L hL n).graph (γ.decorated L' hL' n').graph
    ((γ.figure_toDecorated (baseOutlet Q.bare) L' hL' n').trans
      (γ.figure_toDecorated (baseOutlet Q.bare) L hL n).symm)
  have e := LinearMap.congr_fun (congrArg (fun f => (Z.unit.hom ≫ f).hom) key) (1 : k)
  refine (congrArg T (refinedVector_eq Z hfin ⟨F, L, hL, n⟩ ρ A)).trans ?_
  exact e.symm.trans (refinedVector_eq Z hfin ⟨F, L', hL', n'⟩ ρ A).symm

variable [PathConnectedSpace X]
  (htop : ∀ M : ExtendedXSurface X x, bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤)
  (hclosed : ∀ (R : ExtendedFilling (revNeutralCrossed S) pointConcat)
    (h : IsEmpty R.surface.toXManifold.M), ConnectedSpace R.toFilling.bare.W →
    ∀ ρ₀ : Refinement R.toFilling,
      (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso R.surface h
        ((rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act ρ₀.surfaceIso
          (bridgedVector Z.isGraphTQFT.1 hfin ρ₀.toExtended)) =
        (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso R.surface h
          (bridgedVector Z.isGraphTQFT.1 hfin R))

omit [IsAlgClosed k] [MonoidalLinear k (RevNeutral S)] in
include htop hclosed in
/-- The decorated refinements of a filling without points span. -/
theorem span_refinedVector_eq_top_of_isEmpty (P : ExtendedFilling S φ)
    (hW : IsEmpty P.toFilling.bare.W) :
    Submodule.span k {y | ∃ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
      y = (refinedVector Z hfin P ρ A).1} = ⊤ := by
  have : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  have hM : IsEmpty P.toFilling.bare.base₁.M :=
    ⟨fun m => hW.false (P.toFilling.bare.incl₁ m)⟩
  obtain ⟨ρ, A, hne⟩ := exists_refinedVector_ne_zero Z hfin P
    ⟨emptyGraph _, ⟨fun a => a.1.elim0, fun c => c.elim0⟩,
      Set.disjoint_left.2 fun p => (hW.false p).elim,
      closedValue_ne_zero_of_isEmpty Z.isGraphTQFT.1 _ hW⟩
    (ignoresRefinements_subtype Z hfin htop hclosed P.surface)
  exact span_refinedVector_eq_top_of_ne_zero Z hfin P hM hne

variable (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {H : ExtendedHQFT X x k}
  {a : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → H.space R.surface}

include hθ hD htop hclosed in
/-- **The first entries of the related vectors span.** -/
theorem span_fst_relatedPairs_eq_top
    (hsys : IsDecoratedSystem (V := rtExtended X x Z.isGraphTQFT.1 hfin)
      (fun R A => neutralVector Z.isGraphTQFT.1 hfin R A) a) (P : ExtendedFilling S φ) :
    Submodule.span k (Prod.fst '' relatedPairs (V := rtExtended X x Z.isGraphTQFT.1 hfin)
      (fun R A => neutralVector Z.isGraphTQFT.1 hfin R A) a P) = ⊤ := by
  have heq : ∀ Q : ExtendedFilling S φ,
      Prod.fst '' relatedPairs (V := rtExtended X x Z.isGraphTQFT.1 hfin)
        (fun R A => neutralVector Z.isGraphTQFT.1 hfin R A) a Q =
      {y | ∃ (ρ : Refinement Q.toFilling) (A : NeutralDecoration ρ.toFilling),
        y = (refinedVector Z hfin Q ρ A).1} := fun Q => by
    ext y
    constructor
    · rintro ⟨_, ⟨ρ, A, rfl⟩, rfl⟩
      exact ⟨ρ, A, rfl⟩
    · rintro ⟨ρ, A, rfl⟩
      exact ⟨_, ⟨ρ, A, rfl⟩, rfl⟩
  refine span_eq_top_of_connected (E := rtExtended X x Z.isGraphTQFT.1 hfin)
    (s := fun Q => Prod.fst '' relatedPairs (V := rtExtended X x Z.isGraphTQFT.1 hfin)
      (fun R A => neutralVector Z.isGraphTQFT.1 hfin R A) a Q) ?_ ?_ ?_ ?_ P
  · rintro P P' Q D₀ D₁ F F' hi hj hc hw _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
    exact Submodule.subset_span
      ⟨_, hsys.union_relatedPairs D₀ D₁ F F' hi hj hc hw hr hr', rfl⟩
  · intro P P' h
    obtain ⟨T, hT, hTs⟩ := exists_change_refinedVector Z hfin P P' h
    refine ⟨T, hT, ?_⟩
    rintro _ ⟨_, ⟨ρ, A, rfl⟩, rfl⟩
    obtain ⟨ρ', A', e⟩ := hTs ρ A
    exact Submodule.subset_span ((heq P').ge ⟨ρ', A', e⟩)
  · intro P hc
    exact (congrArg (Submodule.span k) (heq P)).trans
      (span_refinedVector_eq_top Z hfin htop hclosed hθ hD P)
  · intro P hW
    exact (congrArg (Submodule.span k) (heq P)).trans
      (span_refinedVector_eq_top_of_isEmpty Z hfin htop hclosed P hW)

end ShortProofs.SurgeryHQFT

end
