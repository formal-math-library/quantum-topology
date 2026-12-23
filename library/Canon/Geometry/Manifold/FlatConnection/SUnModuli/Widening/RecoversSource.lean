import Canon.Geometry.Manifold.FlatConnection.SUnModuli.Sanity

open Bundle MeasureTheory VectorField Complex FlatConnection Manifold
open scoped Manifold ContDiff InnerProductSpace Real ComplexConjugate
noncomputable section
namespace FlatConnection.SUnModuli.Sanity

/-- For every `g` (the source's statement is in §2, p. 4; `π₁(Σ_g)` below is the presented
group, and its identification with the surface's group is classical, not proved here, see
`surfaceExtensionRels`; at `g = 0` there are no letters and the statement is trivial),
`SurfaceGroupExtension` with `SurfaceGroupExtension.toSurfaceGroup` has the lifting property
that this library reads into the source's notion of universal central extension (p. 5): for
every central extension `p : H → π₁(Σ_g)` (kernel in the centre of `H`) and every choice of
lifts `s` of the letters `aᵢ`, `bᵢ`, the map `aᵢ ↦ s aᵢ`, `bᵢ ↦ s bᵢ`, `c ↦ ∏[s aᵢ, s bᵢ]`
(the lifted relator, which is central) is a homomorphism `π̃₁(Σ_g) → H` over `π₁(Σ_g)`.
Not shown in this file: for `g ≥ 1`, with `∏[aᵢ, bᵢ] = c²` in place of `∏[aᵢ, bᵢ] = c` no such
map need exist (`c` would want a square root of the lifted relator).
Given `s`, the statement fixes the map on every generator, so fixes `f`. Without `s` fixed,
existence only: for `g ≥ 1`, `π₁(Σ_g)` is not perfect (classical, not shown in this file), so a
lift over `π₁(Σ_g)` alone need not be unique (a homomorphism `π₁(Σ_g) → ker p` twists it); the
source's 'universal' is read in this lifting sense, a reading of this library rather than a
statement printed in the source (p. 5).
See more: andersen-asymptotic-faithfulness, §2, p. 4-5, prose.
Catalogue: qt-con-universal-central-extension-of-the-fundamental-group-of-a-su. -/
theorem exists_lift_of_central_of_lifts (g : ℕ) {H : Type*} [Group H]
    (p : H →* PresentedGroup {FreeGroup.mk (surfaceWord g)})
    (hc : p.ker ≤ Subgroup.center H) (s : Fin g × Fin 2 → H)
    (hs : ∀ x, p (s x) = PresentedGroup.of x) :
    ∃ f : SurfaceGroupExtension g →* H, p.comp f = SurfaceGroupExtension.toSurfaceGroup g ∧
      (∀ x, f (PresentedGroup.of (some x)) = s x) ∧
      f (SurfaceGroupExtension.centre g) = FreeGroup.lift s (FreeGroup.mk (surfaceWord g)) := by
  set z := FreeGroup.lift s (FreeGroup.mk (surfaceWord g)) with hz
  have hps : p.comp (FreeGroup.lift s) = PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of, hs]
      rfl
  have hpz : p z = 1 := by
    rw [hz, ← MonoidHom.comp_apply, hps]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hzc : z ∈ Subgroup.center H := hc (MonoidHom.mem_ker.mpr hpz)
  let F : Option (Fin g × Fin 2) → H := fun o => o.elim z s
  have hrel : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift F r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · have e : (FreeGroup.lift F).comp (FreeGroup.map some) = FreeGroup.lift s :=
        FreeGroup.ext_hom _ _ fun x => by simp [F]
      rw [map_mul, ← MonoidHom.comp_apply, e, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_cancel z
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      show z * s x * z⁻¹ * (s x)⁻¹ = 1
      rw [← Subgroup.mem_center_iff.mp hzc (s x)]
      group
  refine ⟨PresentedGroup.toGroup hrel, PresentedGroup.ext fun o => ?_, fun x =>
    PresentedGroup.toGroup.of hrel (x := some x), PresentedGroup.toGroup.of hrel (x := none)⟩
  rcases o with _ | x
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact hpz.trans (toSurfaceGroup_centre g).symm
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact (hs x).trans (toSurfaceGroup_of g x).symm

/-- For every `g` (the source's statement is in §2, p. 4; `π₁(Σ_g)` below is the presented
group, and its identification with the surface's group is classical, not proved here, see
`surfaceExtensionRels`), `SurfaceGroupExtension` over `π₁(Σ_g)` by
`SurfaceGroupExtension.toSurfaceGroup` has the lifting property that this library reads into the
source's 'universal central extension' (§2, p. 5): every central extension `p : H ↠ π₁(Σ_g)`
(onto, kernel in the centre of `H`) receives a homomorphism `f : π̃₁(Σ_g) → H` with `p ∘ f` the
projection. Existence only: the lift need not be unique (for `g ≥ 1`, `π₁(Σ_g)` is not perfect;
classical, not shown in this file).
See more: andersen-asymptotic-faithfulness, §2, p. 4-5, prose.
Catalogue: qt-con-universal-central-extension-of-the-fundamental-group-of-a-su. -/
theorem exists_lift_of_central (g : ℕ) {H : Type*} [Group H]
    (p : H →* PresentedGroup {FreeGroup.mk (surfaceWord g)}) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center H) :
    ∃ f : SurfaceGroupExtension g →* H, p.comp f = SurfaceGroupExtension.toSurfaceGroup g := by
  choose s hs using fun x : Fin g × Fin 2 => hp (PresentedGroup.of x)
  obtain ⟨f, hf, -⟩ := exists_lift_of_central_of_lifts g p hc s hs
  exact ⟨f, hf⟩

end FlatConnection.SUnModuli.Sanity
end
