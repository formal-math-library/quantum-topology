/-
Classes of braids with trivial forms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormFiltration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Mul
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafMaps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.FrameSplit
import Canon.Lemmas.FurtherNotions.Proofs.HomologyCylinderFiltration

/-!
# Braids with trivial forms

The classes of the pure braids of depth `k` whose forms at given places are trivial modulo the next
degree are an additive subgroup of the Drinfeld–Kohno Lie algebra, which maps of leaves preserve.

## Main definitions

* `FurtherTheorems.HomologySphereFiltration.trivialClasses`: the subgroup.

## Main results

* `FurtherTheorems.HomologySphereFiltration.yEquivalent_frameForm_mul`: the form of a product.
* `FurtherTheorems.HomologySphereFiltration.map_mem_trivialClasses`: maps of leaves.
-/

open Braid ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie
open FurtherNotions.HomologyCylinderFiltration

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

variable {g n m : ℕ}

/-- Equivalence of one degree is transitive. -/
theorem yEquivalent_trans {k : ℕ} {x y z : Cylinder g} (h : YEquivalent k x y)
    (h' : YEquivalent k y z) : YEquivalent k x z :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Equivalence of one degree is symmetric. -/
theorem yEquivalent_symm {k : ℕ} {x y : Cylinder g} (h : YEquivalent k x y) : YEquivalent k y x :=
  Relation.EqvGen.symm _ _ h

/-- A finer degree gives the coarser ones. -/
theorem yEquivalent_of_le {k l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) {x y : Cylinder g}
    (hxy : YEquivalent l x y) : YEquivalent k x y := by
  obtain ⟨T, hT, -⟩ := existsUnique_isYFiltration g
  exact (hT.2 ⟨k, hk⟩ x y).1 (T.rel_antitone h ((hT.2 ⟨l, hk.trans h⟩ x y).2 hxy))

/-- **The form of a product of braids** is the product of the forms, modulo one degree more than
that of the first braid. -/
theorem yEquivalent_frameForm_mul (i j : ℕ+) {col : Fin n → LeafSite g n}
    {c d : ↥(PureBraidGroup n)} {u v w : Cylinder g} (hc : c ∈ pureLCS n i) (hd : d ∈ pureLCS n j)
    (hu : IsFrameForm col ↑c u) (hv : IsFrameForm col ↑d v) (hw : IsFrameForm col ↑(c * d) w) :
    YEquivalent ((i : ℕ) + 1) w (u * v) := by
  obtain ⟨z, hz, h⟩ := exists_frameForm_mul i j hc hd hu hv
  have hj := j.pos
  exact yEquivalent_trans
    (frameForm_split i hc (Subgroup.lowerCentralSeries_antitone _ hj hd) hw hz)
    (yEquivalent_symm (yEquivalent_of_le (by omega) (by omega) h))

/-- The form of a deep braid is trivial. -/
theorem yEquivalent_frameForm_one (k : ℕ+) {col : Fin n → LeafSite g n} {c : ↥(PureBraidGroup n)}
    (hc : c ∈ pureLCS n k) {u : Cylinder g} (hu : IsFrameForm col ↑c u) : YEquivalent k u 1 := by
  obtain ⟨T, hT, -⟩ := existsUnique_isYFiltration g
  exact (hT.2 k u 1).1 (hu.rel_one hT k hc)

/-- What is left of a trivial product after a trivial factor is trivial. -/
theorem yEquivalent_one_of_mul (k : ℕ+) {u v : Cylinder g} (h : YEquivalent k (u * v) 1)
    (hu : YEquivalent k u 1) : YEquivalent k v 1 := by
  have := yEquivalent_mul k hu (Relation.EqvGen.refl v.1 : YEquivalent k v v)
  rw [one_mul] at this
  exact yEquivalent_trans (yEquivalent_symm this) h

/-- A factor which does nothing is trivial. -/
theorem yEquivalent_one_of_mul_right (k : ℕ+) {u v : Cylinder g} (h : YEquivalent k (u * v) v) :
    YEquivalent k u 1 := by
  obtain ⟨y, hy, -⟩ := exists_yEquivalent_mul_one k v
  have h₁ := yEquivalent_mul k (Relation.EqvGen.refl u.1 : YEquivalent k u u) hy
  have h₂ := yEquivalent_mul k h (Relation.EqvGen.refl y.1 : YEquivalent k y y)
  rw [mul_one] at h₁
  rw [mul_assoc] at h₂
  exact yEquivalent_trans (yEquivalent_symm h₁) (yEquivalent_trans h₂ hy)

/-- **The classes of the braids of depth `k` with trivial forms** at the places `col`, modulo the
next degree. -/
def trivialClasses (k : ℕ+) {col : Fin n → LeafSite g n} (hcol : IsFramePlaces col) :
    AddSubgroup (DrinfeldKohnoLieAlgebra ℚ n) where
  carrier := {y | ∃ c ∈ pureLCS n k, infinitesimalClass ℚ k c = y ∧
    ∀ u : Cylinder g, IsFrameForm col ↑c u → YEquivalent ((k : ℕ) + 1) u 1}
  zero_mem' := ⟨1, one_mem _, infinitesimalClass_eq_zero (one_mem _), fun u hu =>
    yEquivalent_frameForm_one (k + 1) (one_mem _) hu⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl, h⟩ ⟨d, hd, rfl, h'⟩
    refine ⟨c * d, mul_mem hc hd, infinitesimalClass_mul hc hd, fun w hw => ?_⟩
    obtain ⟨u, hu⟩ := exists_frameForm (g := g) k col hcol c hc
    obtain ⟨v, hv⟩ := exists_frameForm (g := g) k col hcol d hd
    have e := yEquivalent_mul (k + 1) (h u hu) (h' v hv)
    rw [one_mul] at e
    exact yEquivalent_trans (yEquivalent_frameForm_mul k k hc hd hu hv hw) e
  neg_mem' := by
    rintro _ ⟨c, hc, rfl, h⟩
    refine ⟨c⁻¹, inv_mem hc, DeepBraid.apply_inv_eq_neg _ (fun _ h _ h' =>
      infinitesimalClass_mul h h') hc, fun v hv => ?_⟩
    obtain ⟨u, hu⟩ := exists_frameForm (g := g) k col hcol c hc
    obtain ⟨w, hw⟩ := exists_frameForm (g := g) k col hcol (c * c⁻¹) (mul_mem hc (inv_mem hc))
    have hw₁ : YEquivalent ((k : ℕ) + 1) w 1 := yEquivalent_frameForm_one (k + 1)
      (by rw [mul_inv_cancel]; exact one_mem _) hw
    exact yEquivalent_one_of_mul (k + 1) (yEquivalent_trans (yEquivalent_symm
      (yEquivalent_frameForm_mul k k hc (inv_mem hc) hu hv hw)) hw₁) (h u hu)

/-- **Maps of leaves preserve trivial classes.** -/
theorem map_mem_trivialClasses {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T)
    (k : ℕ+) {col : Fin n → LeafSite g n} {col' : Fin m → LeafSite g m} (hcol : IsFramePlaces col)
    (hcol' : IsFramePlaces col')
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m}
    (h : HasLeafMap T k θ col col') {y : DrinfeldKohnoLieAlgebra ℚ n}
    (hy : y ∈ trivialClasses k hcol) : θ y ∈ trivialClasses k hcol' := by
  obtain ⟨ψ, hψ, hforms⟩ := h
  obtain ⟨c, hc, rfl, htriv⟩ := hy
  refine ⟨ψ c, Subgroup.map_mem_lowerCentralSeries ψ le_top hc,
    DeepBraid.infinitesimalClass_map ψ θ hψ k c hc, fun v hv => ?_⟩
  obtain ⟨u, hu⟩ := exists_frameForm (g := g) k col hcol c hc
  exact yEquivalent_trans (yEquivalent_symm ((hT.2 (k + 1) u v).1 (hforms c hc u v hu hv)))
    (htriv u hu)

end FurtherTheorems.HomologySphereFiltration

end
