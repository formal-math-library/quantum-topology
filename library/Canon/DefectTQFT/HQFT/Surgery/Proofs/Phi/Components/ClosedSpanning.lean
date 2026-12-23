/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.Connected
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.RefinedVectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.ClosedNonzero

/-!
# Decorated refinements in a theory spanned by bridged vectors

Where the bridged vectors span, the cap pairings with them separate the vectors of a surface, so a
refinement of a filling over the point has the vector of the filling as soon as this holds for
closed connected manifolds.  Then the decorated refinements of every connected filling span: for
a closed one some of them has a vector other than zero.

## Main results

* `ShortProofs.SurgeryHQFT.ignoresRefinements_subtype`: refinements keep the carried vectors.
* `ShortProofs.SurgeryHQFT.span_refinedVector_eq_top`: the span for a connected filling.
-/

open CategoryTheory TensorCat DGGPR DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe w w' v' v u

namespace ShortProofs.SurgeryHQFT

attribute [local instance] neutralBraided

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  {S : BraidedGCrossed k G C} [MonoidalLinear k (RevNeutral S)] [RigidCategory (RevNeutral S)]
  {θ : 𝟭 (RevNeutral S) ≅ 𝟭 (RevNeutral S)} {D : k}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (Z : RTTheory k θ D)
  (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (Z.obj T))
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
/-- **Refinements keep the carried vectors**, where the bridged vectors span and refinements of
closed connected fillings keep their numbers. -/
theorem ignoresRefinements_subtype (M : ExtendedXSurface X x) :
    IgnoresRefinements Z hfin (bridgedSpan Z.isGraphTQFT.1 hfin M).subtype :=
  fun R ρ₀ a => act_bridgedVector_refinement_eq Z.isGraphTQFT.1 hfin hclosed M (htop _) R ρ₀ a

variable [PathConnectedSpace X] {φ : FundamentalGroup.Concat X x ≃* G}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)

omit [IsAlgClosed k] [MonoidalLinear k (RevNeutral S)] in
/-- A coloured graph off the boxes of a closed filling whose number is not zero gives a decorated
refinement whose carried vector is not zero. -/
theorem exists_refinedVector_ne_zero (P : ExtendedFilling S φ)
    [IsEmpty P.toFilling.bare.base₀.M] [IsEmpty P.toFilling.bare.base₁.M]
    (hex : ∃ (Γ : RibbonGraph P.toFilling.bare.toCobordism)
      (γ : GraphColours Γ (RevNeutral S)), Disjoint (boxSet Γ) (boxSet P.toFilling.graph) ∧
        DefectTQFT.closedValue Z.map Z.unit (γ.closed P.weight) ≠ 0)
    (hkill : IgnoresRefinements Z hfin (bridgedSpan Z.isGraphTQFT.1 hfin P.surface).subtype) :
    ∃ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
      (refinedVector Z hfin P ρ A).1 ≠ 0 := by
  classical
  have hM : IsEmpty P.surface.toXManifold.M := ‹IsEmpty P.toFilling.bare.base₁.M›
  have hZ := Z.isGraphTQFT.1
  let V' := rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin
  obtain ⟨Γ₁, γ₁, hdisj, hne⟩ := hex
  obtain ⟨R, hR, B, ρ₀, ρ, A, hB, hA⟩ := exists_refinements_of_colours P.toFilling hdisj γ₁
  obtain ⟨bare, hb₀, Γ, g, hg, u⟩ := R
  dsimp only at hR
  subst hR
  let R' : ExtendedFilling (revNeutralCrossed S) pointConcat :=
    ⟨neutralFilling ⟨P.toFilling.bare, hb₀, Γ, g, hg, u⟩ B, P.lagrangian, P.isLagrangian,
      P.weight⟩
  let a : R'.surface.Iso (forgetSurface P.surface) := isoRefl (forgetSurface P.surface)
  have : IsEmpty R'.toFilling.bare.base₀.M := R'.toFilling.isEmpty₀
  have : IsEmpty R'.surface.toXManifold.M := hM
  refine ⟨ρ, A, fun h0 => hne ?_⟩
  -- the refinement has the vector of the filling over the point
  have e₁ : V'.act a (bridgedVector Z.isGraphTQFT.1 hfin R') =
      bridgedVector Z.isGraphTQFT.1 hfin R' := act_eq_refl V' a (fun _ => rfl) _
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
  have hv : bridgedVector Z.isGraphTQFT.1 hfin R' = 0 :=
    e₁.symm.trans ((hkill R' ρ₀ a).symm.trans (e₂.trans h0))
  -- hence the number of the graph is zero
  let s := rtEmpty (C := RevNeutral S) R'.surface ‹_›
  let N := (bridgedCobordism R').relabelOut s.symm
  have hN : Z.map N = Z.map (γ₁.closed P.weight) := by
    have : IsEmpty (DecoratedSurface.empty : DecoratedSurface (RevNeutral S)).surface.carrier :=
      DecoratedSurface.isEmpty_surface_empty
    refine hZ.map_congr N (γ₁.closed P.weight)
      ⟨Diffeomorph.refl (𝓡∂ (2 + 1)) N.toBordismB.carrier ∞,
      ⟨Manifold.Orientation.preserves_diffeomorph_refl N.toBordismB.orientation,
        ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, 1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ?_, rfl⟩
    refine (BordismFigure.map_id_eq _).trans ?_
    exact (((fillingColours R'.toFilling).figure_toDecorated (baseOutlet R'.toFilling.bare)
      R'.lagrangian R'.isLagrangian R'.weight).trans hB).trans
        (γ₁.figure_closed P.weight).symm
  have hNv : (Z.unit.hom ≫ Z.map N).hom (1 : k) = 0 :=
    (congrArg (fun F => (Z.unit.hom ≫ F).hom (1 : k))
      (map_relabelOut hZ (bridgedCobordism R') s.symm)).trans
      ((congrArg (fun y => (operator hZ s.symm).hom.hom y) hv).trans (map_zero _))
  show Z.unit.inv.hom ((Z.unit.hom ≫ Z.map (γ₁.closed P.weight)).hom (1 : k)) = 0
  exact (congrArg (fun F => Z.unit.inv.hom ((Z.unit.hom ≫ F).hom (1 : k))) hN.symm).trans
    ((congrArg (fun y => Z.unit.inv.hom y) hNv).trans (map_zero _))

omit [IsAlgClosed k] [MonoidalLinear k (RevNeutral S)] [PathConnectedSpace X] in
/-- The space of a surface without points is spanned by a carried vector other than zero. -/
theorem span_refinedVector_eq_top_of_ne_zero (P : ExtendedFilling S φ)
    (hM : IsEmpty P.surface.toXManifold.M) {ρ : Refinement P.toFilling}
    {A : NeutralDecoration ρ.toFilling} (hne : (refinedVector Z hfin P ρ A).1 ≠ 0) :
    Submodule.span k {y | ∃ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
      y = (refinedVector Z hfin P ρ A).1} = ⊤ := by
  let E := rtExtended X x Z.isGraphTQFT.1 hfin
  let f : E.space P.surface ≃ₗ[k] k := E.unitIso P.surface hM
  have key : ∀ v y : E.space P.surface, f v ≠ 0 → ∃ c : k, y = c • v := fun v y hv =>
    ⟨f y / f v, f.injective (by rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hv])⟩
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨c, rfl⟩ := key (refinedVector Z hfin P ρ A).1 y fun h =>
    hne (f.injective (h.trans f.map_zero.symm))
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨ρ, A, rfl⟩)

include hθ hD htop hclosed in
/-- **The decorated refinements of a connected filling span.** -/
theorem span_refinedVector_eq_top (P : ExtendedFilling S φ) [ConnectedSpace P.toFilling.bare.W] :
    Submodule.span k {y | ∃ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
      y = (refinedVector Z hfin P ρ A).1} = ⊤ := by
  rcases isEmpty_or_nonempty P.surface.toXManifold.M with hM | hM
  · have : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
    have : IsEmpty P.toFilling.bare.base₁.M := hM
    obtain ⟨ρ, A, hne⟩ := exists_refinedVector_ne_zero Z hfin P
      (exists_closed_ne_zero hθ hD Z P.toFilling.graph P.weight)
      (ignoresRefinements_subtype Z hfin htop hclosed P.surface)
    exact span_refinedVector_eq_top_of_ne_zero Z hfin P hM hne
  · let π := (bridgedSpan Z.isGraphTQFT.1 hfin P.surface).subtype
    have hπ : Function.Surjective π :=
      LinearMap.range_eq_top.1 ((Submodule.range_subtype _).trans (htop P.surface))
    exact span_quotient_neutralVector_eq_top hθ hD Z hfin P π hπ
      (ignoresRefinements_subtype Z hfin htop hclosed P.surface)

end ShortProofs.SurgeryHQFT

end
