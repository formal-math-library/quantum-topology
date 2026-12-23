/-
A class on three strands of the unknot with framing minus one that survives.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Cabled
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Discharge
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.DotRows
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Functional
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SingleStrand
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLines
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Tube
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.UnknotBounds

/-!
# A surviving class on three strands

The class on one strand that survives in the cabled homology of the unknot with framing `-1` is,
after a dotted annulus, one on two parallels and a reversed one.

## Main results

* `FoamCat.KirbyColour.StatementNotions.exists_mk_ne_zero`: the class.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

/-- The copies of two parallels and a reversed one. -/
abbrev threeStrands : (Fin 1 → ℕ) × (Fin 1 → ℕ) :=
  Lasagna.addPair ((fun _ => 1), fun _ => 0) 0

theorem threeStrands_class (i : Fin 1) :
    ((threeStrands.1 i : ℤ) - threeStrands.2 i) = (fun _ : Fin 1 => (1 : ℤ)) i := by
  fin_cases i
  rfl

/-- **A class of degree `(0, 2)` on three strands that survives.** -/
theorem exists_mk_ne_zero {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
    (hA : A.IsKhRTwo) {T : Knot.Tube Knot.SphereTube.greatCircle}
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = -1) :
    ∃ v : A.space (cable T threeStrands) (0, 2),
      CabledHomology.mk (α := fun _ => (1 : ℤ)) threeStrands threeStrands_class (0, 2) v ≠ 0 := by
  obtain ⟨x, hx, hmapU, hdotU, htube⟩ := hA.exists_topLine_unknot hlk
    (fun x hx k u hu => hA.eq_zero_of_strandDot_unknot hx isotopic_greatCircle_unknot hlk
      (Or.inl rfl) (k.addPair 0)
      (by show u ∈ A.cableRow T (Lasagna.addPair k.1 0)
            (cableSize (Lasagna.addPair k.1 0) + 1 - 2)
          rwa [cableSize_addPair, show cableSize k.1 + 2 + 1 - 2 = cableSize k.1 + 1 by ring]))
    (fun x hx k hk a => hA.exists_dot_ne_zero_unknot isotopic_greatCircle_unknot hlk (Or.inl rfl) k
      hk (fun u hu => hA.eq_zero_of_strandDot_unknot hx isotopic_greatCircle_unknot hlk
        (Or.inl rfl) k
        (by rwa [hk, show (1 : ℤ) + 1 - 2 = 1 - 1 by norm_num])) a)
    fun x hx l => (hA.hasSaddleRelation hx T).tubeRelation l.1
  have hbU := hA.cableRow_bounds_unknot (T := T) isotopic_greatCircle_unknot hlk
    (α := fun _ => 1) (Or.inl rfl)
  have hline : A.IsTopLine T x (fun _ => 1) 1 :=
    ⟨fun k => (hbU k).1, fun k => (hbU k).2.1, fun k => (hbU k).2.2, hmapU, hdotU⟩
  let k₀ : Multiplicity fun _ : Fin 1 => (1 : ℤ) := ⟨(fun _ => 1, fun _ => 0), fun _ => by simp⟩
  let a₀ : Strand k₀.1 := ⟨0, Sum.inl 0⟩
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hline.exists_dot_ne_zero k₀ (by simp [k₀, cableSize]) a₀
  have hne := CabledHomology.cableClass_ne_zero hA hx
    (fun c => hA.factorsThroughSymmetricGroups T c) (Or.inl rfl) hline htube (k₀ := k₀) (by simp [k₀, cableSize]) a₀
    (LinearMap.mem_range_self _ u) hu
  rw [CabledHomology.cableClass_lof] at hne
  obtain ⟨w, hw⟩ := Theory.bornMap_of (T := T) (k := k₀.1) 0 x (0, (1 : ℤ) - 1) u
  have key : ∀ d : ℤ × ℤ, d = (0, 2) → ∀ w : A.space (cable T threeStrands) d,
      CabledHomology.mk (α := fun _ => (1 : ℤ)) threeStrands threeStrands_class d w ≠ 0 →
      ∃ v : A.space (cable T threeStrands) (0, 2),
        CabledHomology.mk (α := fun _ => (1 : ℤ)) threeStrands threeStrands_class (0, 2) v ≠ 0 := by
    rintro d rfl w hw
    exact ⟨w, hw⟩
  refine key _ (by simp) w fun h0 => hne ?_
  have h := cabledMk_bornMap hx k₀ 0 (DirectSum.of (fun d => A.space (cable T k₀.1) d) _ u)
  rw [hw, lev_of, lev_of] at h
  exact h.symm.trans h0

end FoamCat.KirbyColour.StatementNotions

end
