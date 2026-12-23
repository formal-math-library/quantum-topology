/-
Single surgeries as forms of integral combinations of trees.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Decomposition
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.Tangle
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormCalculus
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Leg

/-!
# Single surgeries as forms of integral combinations of trees

A single surgery of degree `k` on the product is, modulo the next degree, the form of a pure braid
of depth `k` whose class is an integral combination of the elements of trees.

## Main results

* `FurtherTheorems.HomologySphereFiltration.cable_mem_closure_treeElements`: cabling and deleting
  strands keeps integral combinations of trees.
* `FurtherTheorems.HomologySphereFiltration.exists_isFrameForm_of_isYkSurgery`: a single surgery.
-/

open Braid ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie FiniteTypeFoundations.ChordRoot
open FiniteTypeFoundations.DeepBraid FiniteTypeFoundations.Slots

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

variable {g m n : ℕ}

/-- **Cabling and deleting strands** keeps the integral combinations of the elements of trees. -/
theorem cable_mem_closure_treeElements {k : ℕ} {π : Fin n → Fin m}
    {φ : DrinfeldKohnoLieAlgebra ℚ m →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ n}
    (hφ : ∀ p q, p ≠ q →
      φ (genFamily ℚ p q) = ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily ℚ a b)
    {y : DrinfeldKohnoLieAlgebra ℚ m} (hy : y ∈ AddSubgroup.closure (treeElements ℚ m k)) :
    φ y ∈ AddSubgroup.closure (treeElements ℚ n k) := by
  refine (AddSubgroup.closure_le ((AddSubgroup.closure (treeElements ℚ n k)).comap
    (φ : DrinfeldKohnoLieAlgebra ℚ m →+ DrinfeldKohnoLieAlgebra ℚ n))).2 ?_ hy
  rintro _ ⟨D, s, i, hc, hD, hs, rfl⟩
  refine AddSubgroup.closure_mono ?_ (cable_word_mem_closure hφ hc hD hs i)
  rintro _ ⟨s', hs', -, rfl⟩
  exact ⟨D, s', i, hc, hD, hs', rfl⟩

/-- **A single surgery of degree `k` on the product** is, modulo the next degree, the form of a
braid of depth `k` whose class is an integral combination of the elements of trees. -/
theorem exists_isFrameForm_of_isYkSurgery (k : ℕ+) {M D : Cobordism g g} {u : Cylinder g}
    (hM : Quot.mk _ M = (1 : Cylinder g).1) (hD : Quot.mk _ D = u.1) (h : M.IsYkSurgery k D) :
    ∃ (n : ℕ) (col : Fin n → LeafSite g n) (d : ↥(PureBraidGroup n)) (v : Cylinder g),
      IsFramePlaces col ∧ d ∈ pureLCS n k ∧
        infinitesimalClass ℚ k d ∈ AddSubgroup.closure (treeElements ℚ n k) ∧
        IsFrameForm col ↑d v ∧ YEquivalent ((k : ℕ) + 1) u v := by
  obtain ⟨m, R, X, X₁, c, ⟨hc, hcls⟩, hX, hX₁, hR, hu⟩ := exists_integral_leg k hM h
  obtain ⟨S, hS⟩ := exists_tangle_of_withCap hX₁ hR
  obtain ⟨n, col, π, ψ, hcol, hψ, hdec⟩ := exists_decomposition S hS hX₁ hR
  obtain ⟨φ, hφ⟩ := exists_cable (R := ℚ) π
  have hψc : ψ c ∈ pureLCS n k := Subgroup.map_mem_lowerCentralSeries ψ le_top hc
  obtain ⟨Rf, hRf⟩ := exists_isFrame col hcol
  obtain ⟨X', hX'⟩ := exists_isSlotCap (ψ c) (Subgroup.lowerCentralSeries_antitone _ k.pos hψc)
  have hu' : YkEquivalent ((k : ℕ) + 1) u.1 (withCap Rf X').1 :=
    Relation.EqvGen.trans _ _ _ (hD ▸ hu) (hdec k c X Rf X' hc hX hRf hX')
  obtain ⟨A, hA, hAc⟩ := u.2
  obtain ⟨N, hN⟩ := Quot.exists_rep (withCap Rf X').1
  have hAN : YkEquivalent ((k : ℕ) + 1) (Quot.mk _ A) (Quot.mk _ N) := by rwa [hA, hN]
  refine ⟨n, col, ψ c, .mk N (hAN.isHomologyCylinder hAc), hcol, hψc, ?_,
    ⟨Rf, X', hRf, hX', hN⟩, show YkEquivalent _ u.1 (Quot.mk _ N) by rwa [hN]⟩
  rw [infinitesimalClass_map ψ φ (fun s t hst => by
    rw [hψ s t hst, infinitesimalClass_pureA hst.ne, ← genFamily_of_ne ℚ hst.ne, hφ s t hst.ne])
    k c hc]
  exact cable_mem_closure_treeElements hφ hcls

end FurtherTheorems.HomologySphereFiltration

end
