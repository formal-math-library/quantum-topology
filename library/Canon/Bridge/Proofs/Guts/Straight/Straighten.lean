/-
Bands made straight against a disc system.
-/
import Canon.Bridge.Proofs.Guts.Straight.OfRim
import Canon.Bridge.Proofs.Guts.Straight.Rim

/-!
# Bands made straight against a disc system

A finite family of bands on the boundary of a pared manifold is made straight against a disc
system with no empty polygon by an isotopy that keeps the pared set and is supported near the
middle discs: first at the rims, then slab by slab inside.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_isStraight`
* `SkeinStructure.Guts.IsBandFamily.exists_keepsSet_isStraight`
-/

open Set Filter Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P T : Set X} {m : ℕ}

/-- **Straightening.** A set with collar coordinates meeting the curves that bound `P` finitely
often becomes straight by a motion near the middle discs. -/
theorem exists_keepsSet_isStraight (hX : IsPared P) (D : DiscSystem P m)
    (hk : ∀ i, D.sides i ≠ 0) {base : Set ℂ} {c : ↥base × ℝ → X} (hc : IsBandChart P T base c)
    (hfin : (T ∩ (P ∩ parabolic P)).Finite) {d : ℝ} (hd : 0 < d) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      D.IsStraight (h 1 '' T) := by
  have := hX.t2Space
  obtain ⟨g, hg, hgout, hT⟩ := exists_keepsSet_isRimStraight hX D hk hc hfin hd
  obtain ⟨f, hf, -, hfout, hS⟩ := exists_keepsSet_isStraight_of_rim hX D
    (hc.map (g 1) (mem_curves_iff_of_image_eq (g 1) (hg.2.2 1))) hT hd
  refine ⟨_, hg.trans hf, fun t x hx => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hgout t x hx, hfout t x hx]
  · rw [image_image] at hS
    exact hS

/-- **Families of bands made straight.** -/
theorem IsBandFamily.exists_keepsSet_isStraight (hX : IsPared P) (D : DiscSystem P m)
    (hk : ∀ i, D.sides i ≠ 0) {k l : ℕ} {a : Fin k → C(Circle × I, X)}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q) {d : ℝ} (hd : 0 < d) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      D.IsStraight (h 1 '' bandUnion a q) := by
  have := hX.t2Space
  obtain ⟨base, c, hc⟩ := H.exists_isBandChart
  exact SkeinStructure.Guts.exists_keepsSet_isStraight hX D hk hc
    (H.finite_inter_curves hX.subset_boundary) hd

end SkeinStructure.Guts

end
