/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# Transport of the state sum with a functional

A homeomorphism of two spaces carries a glued system to a glued system.  The free faces are
composed with it, and the sum with a functional is that of the system before the transport, with
the degrees and the functional pulled back.

## Main results

* `FieldTheoryResults.RimSystem.freeFaces_map`: the free faces of a transported system.
* `FieldTheoryResults.RimSystem.systemSumWith_map`: the sum of a transported system.
-/

open Function Set DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {B : Set W} {B' : Set W'}
  (T : TetraSystem W B) (h : W ≃ₜ W') (hB : h '' B = B')

/-- A system is a part of the system that a homeomorphism carries it to, along all tetrahedra. -/
theorem isPart_map : IsPart T (T.map h hB) (h : C(W, W')) id :=
  ⟨h.injective, fun _ _ => rfl, fun _ => rfl⟩

/-- A homeomorphism of two spaces carries glued systems to glued systems. -/
theorem isGlued_map (hT : T.IsGlued) : (T.map h hB).IsGlued :=
  fun x y e => hT x y (h.injective e)

/-- The free faces of a transported system. -/
theorem freeFaces_map :
    Orbifold.freeFaces (T.map h hB) = (fun f => h ∘ f) '' Orbifold.freeFaces T := by
  rw [Orbifold.freeFaces, Orbifold.freeFaces, Set.image_image]
  rfl

/-- The vertices of a transported system. -/
theorem vertexPoints_map : (T.map h hB).vertexPoints = T.vertexPoints.image h := by
  ext x
  simp only [mem_vertexPoints, Finset.mem_image]
  exact ⟨fun ⟨t, i, e⟩ => ⟨_, ⟨t, i, rfl⟩, e⟩, fun ⟨_, ⟨t, i, e⟩, e'⟩ =>
    ⟨t, i, (congrArg h e).trans e'⟩⟩

/-- The middles of the edges of a transported system. -/
theorem edgeCentres_map : (T.map h hB).edgeCentres = T.edgeCentres.image h := by
  ext x
  simp only [mem_edgeCentres, Finset.mem_image]
  exact ⟨fun ⟨t, a, b, hab, e⟩ => ⟨_, ⟨t, a, b, hab, rfl⟩, e⟩,
    fun ⟨_, ⟨t, a, b, hab, e⟩, e'⟩ => ⟨t, a, b, hab, (congrArg h e).trans e'⟩⟩

/-- The middles of the faces of a transported system. -/
theorem faceCentres_map : (T.map h hB).faceCentres = T.faceCentres.image h := by
  ext x
  simp only [mem_faceCentres, Finset.mem_image]
  exact ⟨fun ⟨t, j, e⟩ => ⟨_, ⟨t, j, rfl⟩, e⟩, fun ⟨_, ⟨t, j, e⟩, e'⟩ =>
    ⟨t, j, (congrArg h e).trans e'⟩⟩

/-- Values carried along a bijection and then along an injective map. -/
theorem extend_comp_symm {A A' Z D : Type*} {g : A' → Z} (hg : Injective g) (e : A ≃ A')
    (χ : A → D) (χ₀ : Z → D) : extend g (χ ∘ e.symm) χ₀ = extend (g ∘ e) χ χ₀ := by
  funext y
  by_cases hy : ∃ a, g (e a) = y
  · obtain ⟨a, rfl⟩ := hy
    rw [hg.extend_apply, comp_apply, e.symm_apply_apply]
    exact ((hg.comp e.injective).extend_apply χ χ₀ a).symm
  · rw [extend_apply' (f := g ∘ e) _ _ _ hy, extend_apply']
    exact fun ⟨a, ha⟩ => hy ⟨e.symm a, by rw [e.apply_symm_apply, ha]⟩

variable {G : Type w'} [Group G] {ρ : PathDegree W' G} {ρ₁ : PathDegree W G}
  {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k) [Nonempty J] [Nonempty I₀]

/-- **The sum of a transported system**: the sum before the transport, with the degrees and the
functional pulled back. -/
theorem systemSumWith_map (hT : T.IsGlued)
    (hρ : ∀ {x y : W} (p : Path x y), ρ₁.deg p = ρ.deg (p.map h.continuous))
    (Φ : (W' → J) → (W' → I₀) → k) :
    systemSumWith ρ (T.map h hB) gp gn col st d c Φ =
      systemSumWith ρ₁ T gp gn col st d c fun χ s => Φ (χ ∘ h.symm) (s ∘ h.symm) := by
  rw [(isPart_map T h hB).systemSumWith_eq (ρ := ρ) hρ gp gn col st d c
    (isGlued_map T h hB hT), systemSumWith, vertexPoints_map, edgeCentres_map, faceCentres_map]
  simp only [comp_assoc, ContinuousMap.coe_coe, Homeomorph.self_comp_symm, comp_id]
  rfl

end FieldTheoryResults.RimSystem

end
