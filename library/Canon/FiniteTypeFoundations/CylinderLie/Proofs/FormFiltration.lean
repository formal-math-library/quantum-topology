/-
The Y-filtration of homology cylinders from the calculus of forms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.Tangle
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Filtration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormCalculus
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Mul
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Swap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Trivial
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Leg
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.FrameSplit
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer

/-!
# The Y-filtration from the calculus of forms

Deep braids have forms, exactly one at given places.  These have mirrors and may be swapped, so the
filtration of the monoid of homology cylinders by the `Y_k`-equivalences exists.

## Main results

* `CylinderLie.exists_frameForm`, `CylinderLie.IsFrameForm.unique`: a deep braid has one form.
* `CylinderLie.exists_yFiltration_of_rows`: the Y-filtration.
-/

open Braid ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations.ChordRoot FiniteTypeFoundations.Slots

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m : ℕ}

/-- A braid has at most one form at given places. -/
theorem IsFrameForm.unique {col : Fin m → LeafSite g m} {c : ↥(PureBraidGroup m)}
    {u u' : Cylinder g} (h : IsFrameForm col ↑c u) (h' : IsFrameForm col ↑c u') : u = u' := by
  obtain ⟨R, X, hR, hX, hu⟩ := h
  obtain ⟨R', X', hR', hX', hu'⟩ := h'
  obtain rfl : R = R' := Subtype.ext (PresentsWord.unique hR.2 hR'.2)
  obtain rfl := hX.unique hX'
  exact Subtype.ext (hu.trans hu'.symm)

/-- The form of a braid of depth `a` is trivial modulo `Y_a`. -/
theorem IsFrameForm.rel_one {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T)
    (a : ℕ+) {col : Fin m → LeafSite g m} {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m a)
    {u : Cylinder g} (h : IsFrameForm col ↑c u) : T.rel a u 1 := by
  obtain ⟨R, X, hR, hX, hu⟩ := h
  obtain ⟨X₁, hX₁⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup m)) (one_mem _)
  rw [OneMemClass.coe_one] at hX₁
  have hk := (ykEquivalent_slotCap (g := g) a hc hX hX₁).comp_left R.1
  refine (hT.2 a u 1).2 ?_
  show YkEquivalent a u.1 (1 : Cylinder g).1
  rw [hu]
  exact (congrArg Subtype.val (hR.withCap_trivial hX₁)) ▸ hk

/-- A deep braid has its form. -/
theorem exists_frameForm (k : ℕ+) (col : Fin m → LeafSite g m) (hcol : IsFramePlaces col)
    (c : ↥(PureBraidGroup m)) (hc : c ∈ pureLCS m k) :
    ∃ u : Cylinder g, IsFrameForm col ↑c u :=
  exists_isFrameForm exists_isFrame exists_isSlotCap
    (fun k {_ _ _ _} => ykEquivalent_slotCap k) IsFrame.withCap_trivial k col c hcol hc

/-- A finer degree gives the coarser one. -/
theorem yEquivalent_of_succ (k : ℕ+) {x y : Cylinder g} (h : YEquivalent ((k : ℕ) + 1) x y) :
    YEquivalent k x y :=
  Relation.EqvGen.mono (fun _ _ ⟨M, N, h₁, h₂, h₃⟩ => ⟨M, N, h₁, h₂, h₃.of_succ k.pos⟩) _ _ h

/-- Forms split, for two factors of one depth. -/
theorem frameForm_split_lcs (k : ℕ+) {m : ℕ} {col : Fin m → LeafSite g m}
    {c d : ↥(PureBraidGroup m)} {u w : Cylinder g} (hc : c ∈ pureLCS m k) (hd : d ∈ pureLCS m k)
    (hu : IsFrameForm col ↑(c * d) u)
    (hw : IsFrameForm (besideSites col col) ↑(besideBraid c d) w) :
    YEquivalent ((k : ℕ) + 1) u w :=
  frameForm_split k hc (Subgroup.lowerCentralSeries_antitone _ k.pos hd) hu hw

/-- **The Y-filtration exists**, where tangles of leaves decompose into frames. -/
theorem exists_yFiltration_of_rows
    (hdecomp : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0}
      (S : FramedTangleB (g + (g + m)) 0), IsPresentedClass S R.1 → IsSlotCap 1 X₁ →
      withCap R X₁ = idClass g →
      ∃ (n : ℕ) (col : Fin n → LeafSite g n) (π : Fin n → Fin m)
        (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)),
        IsFramePlaces col ∧
        (∀ s t : Fin m, s < t → infinitesimalClass ℚ 0 (ψ (pureA s t)) =
          ∑ a ∈ strandsOver π s, ∑ b ∈ strandsOver π t, genFamily ℚ a b) ∧
        ∀ (k : ℕ+) (c : ↥(PureBraidGroup m)) (X : LagrangianClass m 0)
          (Rf : LagrangianClass g (g + n)) (X' : LagrangianClass n 0),
          c ∈ pureLCS m k → IsSlotCap ↑c X → IsFrame col Rf → IsSlotCap ↑(ψ c) X' →
          YkEquivalent ((k : ℕ) + 1) (withCap R X).1 (withCap Rf X').1)
    (hL : LinkingCalculus) :
    ∃ T : CongruenceFiltration (Cylinder g), IsYFiltration T := by
  have hform : ∀ (k : ℕ+) {u : Cylinder g} {M D : Cobordism g g},
      Quot.mk _ M = (1 : Cylinder g).1 → Quot.mk _ D = u.1 → M.IsYkSurgery k D →
      ∃ u₀ : Cylinder g, IsForm k u₀ ∧ YEquivalent ((k : ℕ) + 1) u u₀ := by
    intro k u M D hM hD h
    refine exists_isForm_of_isYkSurgery (fun k _ _ hM h => ?_) exists_tangle_of_withCap
      (fun S hS hX₁ hR => ?_) exists_isFrame exists_isSlotCap k hM hD h
    · obtain ⟨m, R, X, X₁, c, hc, rest⟩ := exists_leg k hM h
      exact ⟨m, R, X, X₁, c, hc.1, rest⟩
    · obtain ⟨n, col, π, ψ, h₁, -, h₂⟩ := hdecomp S hS hX₁ hR
      exact ⟨n, col, ψ, h₁, h₂⟩
  refine exists_isYFiltration_of_calculus hL (fun k => yEquivalent_mul k) yEquivalent_of_succ
    (fun k _ _ h => reflTransGen_surgeryStep_of_isYkSurgery k.pos h)
    (fun _ _ _ _ _ _ h h₁ h₂ => Cobordism.exists_transfer h h₁ h₂) ?_ ?_
  · intro k u M D hM hD h
    obtain ⟨u₀, hu₀, e⟩ := hform k hM hD h
    obtain ⟨u', h₁, h₂⟩ := exists_mirror_of_forms yEquivalent_of_succ
      (fun k _ col c hcol hc => exists_frameForm k col hcol c hc)
      (eq_one_of_isFrameForm IsFrame.withCap_trivial) exists_frameForm_mul
      frameForm_split_lcs k hu₀
    have hrefl : YEquivalent ((k : ℕ) + 1) u' u' := Relation.EqvGen.refl _
    exact ⟨u', Relation.EqvGen.trans _ _ _
      (yEquivalent_mul ⟨_, Nat.succ_pos _⟩ e hrefl) h₁, Relation.EqvGen.trans _ _ _
      (yEquivalent_mul ⟨_, Nat.succ_pos _⟩ hrefl e) h₂⟩
  · intro i j u v M D M' D' hM hM' hD hD' h h'
    obtain ⟨u₀, hu₀, e⟩ := hform i hM hD h
    obtain ⟨v₀, hv₀, e'⟩ := hform j hM' hD' h'
    exact ⟨u₀, v₀, e, e', swap_of_forms exists_frameForm_mul (fun i j => frameForm_swap i j)
      i j hu₀ hv₀⟩

end FiniteTypeFoundations.CylinderLie

end
