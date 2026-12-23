/-
The leg: one surgery on the product is an upper class over a slot cap of a deep braid.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.TreeClasses
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.BraidCongruence
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingFactor
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.LineCap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineFilling
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.OneBox
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.PlugFilling
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermUnique
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Reversal
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.TranslationGerm
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.UpperFactor
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.UpperLagrangian
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence

/-!
# The leg of a surgery

One surgery of degree `k` on the product is a filling by a germ of a tangle, congruent to one
braid of degree `k` in a trivial slab.  Read through a cap of that braid it is, modulo degree
`k + 1`, an upper class over the slot cap of the braid.

## Main results

* `FiniteTypeFoundations.Slots.exists_integral_leg`, `FiniteTypeFoundations.Slots.exists_leg`.
-/

open Set Topology TopManifold FiniteTypeFoundations.LocalDegree AlgebraicTopology
open Braid ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra FiniteTypeFoundations.ChordRoot
open Canon (SlabTangle BraidWord)
open Canon.SlabTangle (straight braidTangle)

noncomputable section

namespace FiniteTypeFoundations.Slots

open CylinderLie

variable {g f : ℕ}

/-- A chain of forward surgeries is a congruence. -/
theorem ykEquivalent_of_reflTransGen {l : ℕ} {a b : CobordismClass g f}
    (h : Relation.ReflTransGen (surgeryStep l) a b) : YkEquivalent l a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hs ih => exact .trans _ _ _ ih (.rel _ _ hs)

/-- **The integral leg.**  One surgery of degree `k` on the product is, modulo degree `k + 1`, an
upper class over the slot cap of a braid of degree `k`, whose class is an integral combination of
trees, and over the trivial cap the product. -/
theorem exists_integral_leg
    (k : ℕ+) {M D : Cobordism g g} (hM : Quot.mk _ M = (1 : Cylinder g).1)
    (h : M.IsYkSurgery k D) : ∃ (m : ℕ) (R : LagrangianClass g (g + m))
      (X X₁ : LagrangianClass m 0) (c : ↥(PureBraidGroup m)),
      (c ∈ pureLCS m k ∧
        infinitesimalClass ℚ k c ∈ AddSubgroup.closure (treeElements ℚ m k)) ∧
      IsSlotCap ↑c X ∧ IsSlotCap 1 X₁ ∧ withCap R X₁ = idClass g ∧
      YkEquivalent ((k : ℕ) + 1) (Quot.mk _ D) (withCap R X).1 := by
  obtain ⟨n, E, h₀, U₀, Z, hE, hh, hu, hN, hZ⟩ :=
    exists_filling_lineModel k.pos h
  obtain ⟨m, e, Γ, hc, w, hw, hmem, hΓ, hZc⟩ := exists_congr_braid hZ
  obtain ⟨h₁, U₁, D₁, hh₁, hu₁, hN₁, hsteps⟩ :=
    exists_filling_of_congruent (l := (k : ℕ) + 1) (by omega) hZc hh hu hN
  obtain ⟨c, hcw⟩ := (Bridge.Braid.groupEquiv m).surjective (Canon.BraidGroup.ofWord w)
  obtain ⟨p, hp, hpk, hspan⟩ :=
    TreeClasses.mem_pureLCS_and_infinitesimalClass_mem (c := c) (hcw ▸ hmem)
  have hp1 : p ∈ pureLCS m 1 := Subgroup.lowerCentralSeries_antitone _ k.pos hpk
  have hw4 := isCongruent_four_braidTangle hp1 (hp ▸ hcw) hw
  obtain ⟨E₂, h₂, U₂, hE₂, hh₂, hu₂, hN₂⟩ := hN₁.exists_of_plug hE hc hΓ hw4 hh₁ hu₁
  obtain ⟨P, P', V, φ, G, O, h₃, U₃, ψ', hV, hside, hbot, hO, hpO, hGc, hGi, hGl, hGp, hconn,
    hh₃, hg₃, hcl, hψ', hr, hpar, hP, hP'⟩ := LineCap.exists_capChart w hw
  have hu₃ := IsUntwisted.of_translation hw4 hh₃ (fun i t => by
    simp [braidTangle, Canon.SlabTangle.trackTangle_toFun]) hg₃
  have hN₃ := hN₂.of_isIsotopic hE₂ (.refl _) hw4 hh₂ hu₂ hh₃ hu₃
  obtain ⟨R, hR, hR'⟩ := exists_factor_filling hE₂ hV φ hside hbot hO hpO hGc hGi hGl hGp hconn
    hh₃ hcl hψ' hr hpar
  obtain ⟨X, hX⟩ := exists_isSlotCap p hp1
  obtain ⟨X₁, hX₁⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup m)) (one_mem _)
  rw [OneMemClass.coe_one] at hX₁
  have eP : Quot.mk _ P = X₁.1 := by
    obtain ⟨v, hv, hX₁⟩ := hX₁
    unfold IsPlatClass at hP hX₁
    rw [platSlabs_zero] at hP hX₁
    exact hP.eq_of_ofWord_eq hX₁ fun hW hW' =>
      ofWord_capWord_congr (v := []) (by simp [FreeGroup.one_eq_mk.symm]) (by simp [hv,
        FreeGroup.one_eq_mk.symm]) hW hW'
  have eP' : Quot.mk _ P' = X.1 := by
    obtain ⟨v, hv, hX⟩ := hX
    exact PresentsWord.eq_of_ofWord_eq (hP' v (by rw [hv, hp, hcw])) hX fun _ _ => rfl
  obtain ⟨R', hR₁, hR₂⟩ := exists_upper_of_comp_tensor (Y := idClass g) (X₁ := X₁)
    (eP ▸ hR.trans hM)
  refine ⟨m, R', X, X₁, p, ⟨hpk, hspan⟩, hX, hX₁, hR₂, ?_⟩
  have := hR' D₁ hN₃
  rw [eP', ← hR₁] at this
  exact (show (withCap R' X).1 = Quot.mk _ D₁ from this) ▸ ykEquivalent_of_reflTransGen hsteps

/-- **The leg.**  One surgery of degree `k` on the product is, modulo degree `k + 1`, an upper
class over the slot cap of a braid of degree `k`, and over the trivial cap the product. -/
theorem exists_leg
    (k : ℕ+) {M D : Cobordism g g} (hM : Quot.mk _ M = (1 : Cylinder g).1)
    (h : M.IsYkSurgery k D) : ∃ (m : ℕ) (R : LagrangianClass g (g + m))
      (X X₁ : LagrangianClass m 0) (c : ↥(PureBraidGroup m)),
      (c ∈ pureLCS m k ∧
        infinitesimalClass ℚ k c ∈ Submodule.span ℚ (treeElements ℚ m k)) ∧
      IsSlotCap ↑c X ∧ IsSlotCap 1 X₁ ∧ withCap R X₁ = idClass g ∧
      YkEquivalent ((k : ℕ) + 1) (Quot.mk _ D) (withCap R X).1 := by
  obtain ⟨m, R, X, X₁, c, ⟨hc, hcls⟩, rest⟩ := exists_integral_leg k hM h
  exact ⟨m, R, X, X₁, c, ⟨hc, (AddSubgroup.closure_le (Submodule.span ℚ _).toAddSubgroup).2
    Submodule.subset_span hcls⟩, rest⟩

end FiniteTypeFoundations.Slots

end
