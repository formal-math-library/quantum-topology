/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptySurface
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnknotPresentation

/-!
# The surgery invariant exists

## Main results

* `DefectTQFT.existsUnique_isXSurgeryInvariant`: every closed connected oriented 3-manifold with a
  map to a space `K(G, 1)` has exactly one surgery invariant.
* `DefectTQFT.existsUnique_isWeightedSurgeryInvariant`: so has every such manifold with a weight.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT Manifold
open FurtherTheory.GraphHQFT (closedCobordism)
open DefectTQFT.SphereCobordism (emptySurface toOrientation_ofOrientation)
open scoped ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A diffeomorphism carries the surgery presentations of a manifold with a map along. -/
theorem IsXBraidSurgery.of_diffeomorph {G : Type w'} [Group G]
    {φ : FundamentalGroup.Concat X x ≃* G} {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
    {d : ReshetikhinTuraev.Component w → G} {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H M]
    [ChartedSpace H' M'] [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {g : C(M, X)} {g' : C(M', X)}
    (h : IsXBraidSurgery φ w t d o g) (f : M ≃ₘ^∞⟮I, I'⟯ M') (ho : o.Preserves o' f)
    (hg : ∀ m, g' (f m) = g m) : IsXBraidSurgery φ w t d o' g' := by
  obtain ⟨ht, m, a, L, T, σ, hL, hT, hσ, g₁, h₁, hd⟩ := h
  have hg : g' = g.comp (⟨f.symm, f.symm.continuous⟩ : C(M', M)) :=
    ContinuousMap.ext fun m => (congrArg g' (f.apply_symm_apply m)).symm.trans (hg _)
  refine ⟨ht, m, a, L, T, fun y => f (σ y), hL, hT, hσ.comp_diffeomorph f ho,
    g₁.comp ⟨f.symm, f.symm.continuous⟩, hg ▸ h₁.comp (.refl _), fun a => ?_⟩
  obtain ⟨p, hp, hd⟩ := hd a
  exact ⟨p, fun s => (hp s).trans (congrArg g₁ (f.symm_apply_apply _).symm), hd⟩

/-- **The surgery invariant exists**: for a `G`-modular category `S` and a square root `D` of the
dimension of its neutral component, every closed connected oriented 3-manifold with a map to a
space `K(G, 1)` has exactly one surgery invariant. -/
theorem existsUnique_isXSurgeryInvariant {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C} (hS : S.IsGModular)
    {D : k} (hD : IsNeutralRank S D) (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (g : C(M.carrier, X)) :
    ∃! z, IsXSurgeryInvariant k S D T.fundamentalGroupEquiv M.orientation g z := by
  obtain ⟨E, -, h, -, -⟩ := exists_surgeryHQFT_proved x T S hS D hD
  have hE : IsEmpty emptySurface.M := inferInstance
  let f := OverHalfSpace.diffeomorph 3 M.carrier ∞
  let W : XCobordism X x 2 := ⟨(closedCobordism x M).toCobordism,
    g.comp ⟨f.symm, f.symm.continuous⟩, fun m => hE.elim m, fun m => hE.elim m⟩
  obtain ⟨z, hz, -⟩ := h (.ofClosed W hE hE 0) hE hE (f.surjective.connectedSpace f.continuous)
  have ho := toOrientation_ofOrientation (OverHalfSpace.orientation 3 M.orientation)
  have key : IsXSurgeryInvariant k S D T.fundamentalGroupEquiv M.orientation g z := fun z' => by
    refine Iff.trans ⟨?_, ?_⟩ (hz z')
    · rintro ⟨N, R, hR, n, w, t, d, h, h₁, h₂, -, h₃⟩
      exact ⟨N, R, hR, n, w, t, d, h.of_diffeomorph f (ho.symm ▸ ModelChange.preserves_equiv _ _ _)
        fun _ => rfl, h₁, h₂, f.surjective.connectedSpace f.continuous, h₃⟩
    · rintro ⟨N, R, hR, n, w, t, d, h, h₁, h₂, -, h₃⟩
      exact ⟨N, R, hR, n, w, t, d, h.of_diffeomorph f.symm
        (ho.symm ▸ ModelChange.preserves_equiv_symm _ _ M.orientation) fun _ => rfl,
        h₁, h₂, ‹_›, h₃⟩
  exact ⟨z, key, fun z' hz' => (key z').1 ((hz' z').2 rfl)⟩

/-- **The surgery invariant of a weighted manifold exists** and is unique, for every weight `n`. -/
theorem existsUnique_isWeightedSurgeryInvariant {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C} (hS : S.IsGModular)
    {D : k} (hD : IsNeutralRank S D) (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (g : C(M.carrier, X)) (n : ℤ) :
    ∃! z, IsWeightedSurgeryInvariant S D T.fundamentalGroupEquiv M.orientation g n z := by
  obtain ⟨τ, hτ, -⟩ := existsUnique_isXSurgeryInvariant T hS hD M g
  obtain ⟨N, R, hR⟩ := hS.1.exists_simples 1
  refine ⟨(D / neutralGaussSum S R hR.mem false) ^ n * τ, ⟨τ, hτ, fun N' R' hR' => ?_⟩, ?_⟩
  · rw [SurgeryHQFT.neutralGaussSum_eq hS hR hR']
  · rintro z ⟨τ', hτ', hz⟩
    rw [hz N R hR, (hτ τ').1 ((hτ' τ').2 rfl)]

end DefectTQFT

end
