/-
The map of the shell of a map of a decorated sphere is unique.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.InvariantStates
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.UniqueCylinder

/-!
# The map of a shell is unique

The shell of a map of a decorated sphere is described by a ribbon braid, by turns of the strands and
by strands along the walls.  Its map on the states does not depend on these choices.

## Main results

* `DefectTQFT.RTDefect.IsShellMap.unique`: a map of a decorated sphere has at most one shell map.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect
open Braid (BraidGroup)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
  {Z : RTTheory k (regionProduct E d.regions).twist D} {M : CGP.UnitBall.Model}
  {f : d.sphere.Space ≃ₜ d.sphere.Space}

open _root_.DefectTQFT.RTDefect.MappingCylinder

omit [IsAlgClosed k] [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- A map with a ribbon braid carries the places on the equator to places with equal strands. -/
theorem HasRibbonBraid.ends_toPerm {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ} (H : HasRibbonBraid h f β π r)
    (i : Fin (size d.marks)) : ends d (BraidGroup.toPerm _ β i) = ends d i := by
  obtain ⟨q, rfl⟩ := place_surjective _ i
  obtain ⟨h₁, h₂, h₃⟩ := H.1 q
  rw [← h₃, ends_place, ends_place]
  exact Prod.ext h₁ h₂

/-- **The map of a shell is unique.** -/
theorem IsShellMap.unique {φ φ' : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)}
    (H : IsShellMap Z M h f φ) (H' : IsShellMap Z M h f φ') : φ = φ' := by
  obtain ⟨β, π, r, ρ, ps, g, ψ, hb, hρ, hps, hg, hψ, hu⟩ := H
  obtain ⟨β', π', r', ρ', ps', g', ψ', hb', hρ', hps', hg', hψ', hu'⟩ := H'
  have hp : ps.prod = ps'.prod := prod_eq_of_isPieceStrand hps hps'
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨u, rfl⟩ := strandState_surjective Z M x
  rw [hu, hu', hp, strandState_cylinderMap Z M hb.ends_toPerm ρ hg hψ,
    strandState_cylinderMap Z M hb'.ends_toPerm ρ' hg' hψ',
    hb.cylinderMap_eq Z.isModular.1.2 hb' hρ hρ' hb.ends_toPerm hb'.ends_toPerm]

end DefectTQFT.RTDefect

end
