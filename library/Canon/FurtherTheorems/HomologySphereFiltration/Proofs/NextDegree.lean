/-
When surgeries of one degree on the product are trivial modulo the next degree.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Filtration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Reversal
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.PureBraidDimension
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs.FreeTree
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs.IntegralForm

/-!
# One degree and the next

Homology cylinders have inverses modulo each degree.  So a surgery on one of them is, modulo the
next degree, a surgery on the product, beside it.  In the sphere the surgeries on the product of an
odd degree, three or more, are trivial modulo the next.

## Main results

* `FurtherTheorems.HomologySphereFiltration.yEquivalent_succ_of_surgeries`: when the surgeries of
  degree `k` on the product are trivial modulo degree `k + 1`, the two equivalences are the same.
* `FurtherTheorems.HomologySphereFiltration.yEquivalent_succ_of_odd`: odd degrees in the sphere.
-/

open Braid ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie FiniteTypeFoundations.ChordRoot
open FurtherNotions.HomologyCylinderFiltration

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

variable {g : ℕ}

/-- What is equivalent to a homology cylinder is one. -/
theorem exists_cylinder_eq {k : ℕ} {b : CobordismClass g g} (y : Cylinder g)
    (h : YkEquivalent k y.1 b) : ∃ z : Cylinder g, z.1 = b := by
  obtain ⟨M, hM, hMc⟩ := y.2
  obtain ⟨N, rfl⟩ := Quot.exists_rep b
  rw [← hM] at h
  exact ⟨.mk N (h.isHomologyCylinder hMc), rfl⟩

/-- **A surgery of degree `k` does nothing modulo the next degree**, when this holds for the
product. -/
theorem yEquivalent_succ_of_isYkSurgery (k : ℕ+)
    (h : ∀ (u : Cylinder g) (M D : Cobordism g g), Quot.mk _ M = (1 : Cylinder g).1 →
      Quot.mk _ D = u.1 → M.IsYkSurgery k D → YEquivalent ((k : ℕ) + 1) u 1)
    {M N : Cobordism g g} {y z : Cylinder g} (hM : Quot.mk _ M = y.1) (hN : Quot.mk _ N = z.1)
    (hMN : M.IsYkSurgery k N) : YEquivalent ((k : ℕ) + 1) z y := by
  obtain ⟨b, hyb, hby⟩ := exists_yEquivalent_mul_one (k + 1) y
  obtain ⟨B, hB⟩ := Quot.exists_rep b.1
  obtain ⟨A, hA⟩ := Cobordism.exists_isComposite B M
  obtain ⟨A', hA'⟩ := Cobordism.exists_isComposite B N
  have hAy : Quot.mk _ A = (y * b).1 := by
    show _ = CobordismClass.comp b.1 y.1
    rw [← hB, ← hM]
    exact (CobordismClass.comp_mk hA).symm
  have hAz : Quot.mk _ A' = (z * b).1 := by
    show _ = CobordismClass.comp b.1 z.1
    rw [← hB, ← hN]
    exact (CobordismClass.comp_mk hA').symm
  obtain ⟨O, D, hO, hOD, hzD⟩ := exists_isYkSurgery_transfer (m := (k : ℕ) + 1)
    Cobordism.exists_transfer (Slots.reflTransGen_surgeryStep_of_isYkSurgery (by omega))
    hyb hAy (hMN.composite_lower hA hA')
  rw [hAz] at hzD
  obtain ⟨u, hu⟩ := exists_cylinder_eq _ hzD
  have hzb : YEquivalent ((k : ℕ) + 1) (z * b) 1 := yEquivalent_trans (y := u)
    (show YkEquivalent _ (z * b).1 u.1 by rwa [hu]) (h u O D hO hu.symm hOD)
  have h₁ := yEquivalent_mul (k + 1) (Relation.EqvGen.refl z.1 : YEquivalent _ z z) hby
  have h₂ := yEquivalent_mul (k + 1) hzb (Relation.EqvGen.refl y.1 : YEquivalent _ y y)
  rw [mul_one, ← mul_assoc] at h₁
  rw [one_mul] at h₂
  exact yEquivalent_trans (yEquivalent_symm h₁) h₂

/-- **When the surgeries of degree `k` on the product are trivial modulo degree `k + 1`**,
equivalence of degree `k` of homology cylinders is that of degree `k + 1`. -/
theorem yEquivalent_succ_of_surgeries (k : ℕ+)
    (h : ∀ (u : Cylinder g) (M D : Cobordism g g), Quot.mk _ M = (1 : Cylinder g).1 →
      Quot.mk _ D = u.1 → M.IsYkSurgery k D → YEquivalent ((k : ℕ) + 1) u 1)
    {x y : Cylinder g} (hxy : YEquivalent k x y) : YEquivalent ((k : ℕ) + 1) x y := by
  suffices key : ∀ a b : CobordismClass g g, YkEquivalent k a b → ∀ y z : Cylinder g,
      y.1 = a → z.1 = b → YEquivalent ((k : ℕ) + 1) y z from key _ _ hxy x y rfl rfl
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨M, N, rfl, rfl, hMN⟩ := hab
    exact fun y z hy hz =>
      yEquivalent_symm (yEquivalent_succ_of_isYkSurgery k h hy.symm hz.symm hMN)
  | refl a =>
    intro y z hy hz
    obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
    exact .refl _
  | symm a b _ ih => exact fun y z hy hz => yEquivalent_symm (ih z y hz hy)
  | trans a b c hab _ ih ih' =>
    intro y z hy hz
    obtain ⟨x, hx⟩ := exists_cylinder_eq y (hy ▸ hab)
    exact yEquivalent_trans (ih y x hy hx) (ih' x z hx hz)

/-- **A braid with a trivial class has trivial forms.** -/
theorem yEquivalent_one_of_class_mem (k : ℕ+) {n : ℕ} {col : Fin n → LeafSite g n}
    (hcol : IsFramePlaces col) {d : ↥(PureBraidGroup n)} (hd : d ∈ pureLCS n k)
    (h : infinitesimalClass ℚ k d ∈ trivialClasses (g := g) k hcol) {u : Cylinder g}
    (hu : IsFrameForm col ↑d u) : YEquivalent ((k : ℕ) + 1) u 1 := by
  obtain ⟨c, hc, e, htriv⟩ := h
  have hq : c⁻¹ * d ∈ pureLCS n ((k : ℕ) + 1) :=
    mem_pureLCS_succ_of_infinitesimalClass_eq_zero (mul_mem (inv_mem hc) hd) (by
      rw [infinitesimalClass_mul (inv_mem hc) hd, DeepBraid.apply_inv_eq_neg _ (fun _ h _ h' =>
        infinitesimalClass_mul h h') hc, e, neg_add_cancel])
  obtain ⟨v, hv⟩ := exists_frameForm (g := g) k col hcol c hc
  obtain ⟨w, hw⟩ := exists_frameForm (g := g) (k + 1) col hcol (c⁻¹ * d) hq
  have h₁ := yEquivalent_frameForm_mul k (k + 1) hc hq hv hw (by rwa [mul_inv_cancel_left])
  have h₂ := yEquivalent_mul (k + 1) (htriv v hv) (yEquivalent_frameForm_one (k + 1) hq hw)
  rw [one_mul] at h₂
  exact yEquivalent_trans h₁ h₂

/-- **In the sphere an odd degree, three or more, adds nothing to the next**: homology cylinders
over the disc which are equivalent in that degree are equivalent in the next. -/
theorem yEquivalent_succ_of_odd (k : ℕ+) (hk : 1 < k) (hodd : Odd (k : ℕ)) {x y : Cylinder 0}
    (hxy : YEquivalent k x y) : YEquivalent ((k : ℕ) + 1) x y := by
  refine yEquivalent_succ_of_surgeries k (fun u M D hM hD h => ?_) hxy
  obtain ⟨n, col, d, v, hcol, hd, hclass, hv, huv⟩ := exists_isFrameForm_of_isYkSurgery k hM hD h
  exact yEquivalent_trans huv (yEquivalent_one_of_class_mem k hcol hd
    ((AddSubgroup.closure_le _).2 (fun _ hy => tree_mem_trivialClasses_of_odd k hk hodd hcol hy)
      hclass) hv)

end FurtherTheorems.HomologySphereFiltration

end
