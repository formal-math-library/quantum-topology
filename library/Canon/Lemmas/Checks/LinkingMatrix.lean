/-
The linking matrix of a braid word as the matrix of linking numbers with parallel push-offs.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ComponentWrithe
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Lemmas.Skein.FramedCurve

/-!
# The linking matrix as linking numbers with parallels

The linking matrix of a framed link has the linking numbers of different components off the diagonal
and the framings on it.  Both are the linking numbers of a component with a parallel, pushed off
along the framing (Beke and Hayden, Remark 1.17).  This file proves this form for
`ReshetikhinTuraev.linkingMatrix`, which is read off a braid word: it is the matrix of the linking
numbers in space of the components of the closed braid with their parallels.

## Main statements

* `Checks.LinkingMatrix.exists_pos_linkingIntegral_pushoff_eq`: a small push-off of one component is
  linked with the other components as the component itself.
* `Checks.LinkingMatrix.linkingMatrix_eq_curveLinkingNumber_pushoff`: the linking matrix of a word
  is the matrix of the linking numbers with the parallels, for every framed link that is the closure
  of the word with its blackboard framing.
-/

open scoped Manifold ContDiff

namespace Checks.LinkingMatrix

open Braid Knot ReshetikhinTuraev

variable {n m : ℕ}

/-- A component of a framed link is linked with a small push-off of another component as it is
linked with that component. -/
theorem exists_pos_linkingIntegral_pushoff_eq (K : FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ a b : Fin m, a ≠ b →
      linkingIntegral (K.toFun a) (K.pushoff b ε) = linkingIntegral (K.toFun a) (K.toFun b) := by
  obtain ⟨ε₀, hε₀, hband, -⟩ := K.exists_pos_band
  refine ⟨ε₀, hε₀, fun ε hε hle a b hab => ?_⟩
  have hc (i : Fin m) : ContDiff ℝ 2 (K.toFun i) :=
    (K.toLink.contDiff i).of_le ENat.LEInfty.out
  have hv : ContDiff ℝ 2 (K.framing b) := (K.contDiff_framing b).of_le ENat.LEInfty.out
  have hσ : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => K.toFun a s)
    (g₂ := fun u t => K.toFun b t + (Real.smoothTransition u * ε) • K.framing b t)
    ((hc a).comp contDiff_snd)
    (((hc b).comp contDiff_snd).add
      (((hσ.comp contDiff_fst).mul contDiff_const).smul (hv.comp contDiff_snd)))
    (fun _ => K.toLink.periodic a)
    (fun u t => by
      change K.toFun b (t + 2 * Real.pi) + _ • K.framing b (t + 2 * Real.pi) = _
      rw [K.toLink.periodic b t, K.periodic_framing b t])
    (fun u s t h => hab (hband a b s t 0 (Real.smoothTransition u * ε) (by simpa using hε₀.le)
      (by
        rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg u) hε.le)]
        exact (mul_le_of_le_one_left hε.le (Real.smoothTransition.le_one u)).trans hle)
      (by simpa using h)).1) 1 0
  simp only [Real.smoothTransition.one, Real.smoothTransition.zero, one_mul, zero_mul, zero_smul,
    add_zero] at key
  exact key

variable {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {K L : FramedLink (EuclideanSpace ℝ (Fin 3)) m}

/-- The component of a closed braid through a slot is the one whose base slot lies on the cycle of
the slot. -/
theorem baseOf_eq (hK : IsClosedBraidFrom w f K.toLink) {c : Fin m} {k : Fin n}
    (hc : (strandPerm w).SameCycle (f c) k) : hK.baseOf k = c :=
  (hK.1 k).unique ((Component.mk_eq_mk_iff w _ _).1 (mk_baseOf hK k)) hc

/-- The framing of a component of a closed braid, read off the braid word, is `1 / 4π` times the
linking integral of the component with its small push-offs along the blackboard framing. -/
theorem exists_pos_linkingIntegral_pushoff_self (hK : IsClosedBraidFrom w f K.toLink)
    (hb : K.IsBlackboard) (c : Fin m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun c) (K.pushoff c ε) =
        4 * Real.pi * (linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) : ℝ) := by
  have hD := hK.isProjectionOf_planeDiagram
  have hlab (k : Fin n) : hK.baseOf (strandPerm w k) = hK.baseOf k :=
    baseOf_eq hK (Equiv.Perm.sameCycle_apply_right.2
      ((Component.mk_eq_mk_iff w _ _).1 (mk_baseOf hK k)))
  have hlf (i : Fin m) : hK.baseOf (f i) = i := baseOf_eq hK (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨ε₀, hε₀, h⟩ := hD.exists_pos_linkingIntegral_self_add_vertical c
  refine ⟨ε₀, hε₀, fun ε hε hlt => ?_⟩
  have hp : K.pushoff c ε = fun t => K.toLink c t + ε • Diagram.vertical := by
    funext t
    change K.toFun c t + ε • K.framing c t = _
    rw [hb c t]
    rfl
  have key := hK.weightedExponent_diag hD hlab hlf fun i => if i = c then 1 else 0
  have hφ : (fun x y : Fin m => if x = y then (if x = c then (1 : ℤ) else 0) else 0) =
      fun x y => if x = c ∧ y = c then 1 else 0 := by
    funext x y
    grind
  rw [hφ, ← linkingMatrix_self_eq_weightedExponent hK.1 hlab hlf c] at key
  rw [hp, key]
  simpa using h ε hε hlt

/-- **The linking matrix is the matrix of the linking numbers with the parallels.**  Let a framed
link `L` be isotopic to the closed braid of the word `w` with its blackboard framing, the component
`c` starting in the slot `f c`.  Then, for every small `ε > 0`, the entry of the linking matrix of
`w` at the components `a` and `b` is the linking number of the component `a` of `L` with the
parallel of the component `b` at distance `ε`.  For `a = b` it is the framing. -/
theorem linkingMatrix_eq_curveLinkingNumber_pushoff (hK : IsClosedBraidFrom w f K.toLink)
    (hb : K.IsBlackboard) (hL : K.IsotopicB L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ a b : Fin m,
      linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) =
        curveLinkingNumber (L.toFun a) (L.pushoff b ε) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_linkingIntegral_pushoff_eq L
  obtain ⟨ε₂, hε₂, h2⟩ := hL.exists_pos_forall_linkingIntegral_pushoff_eq
  choose δ hδ h3 using exists_pos_linkingIntegral_pushoff_self hK hb
  obtain ⟨ε₃, hε₃, h4⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ c, ε₃ ≤ δ c := by
    rcases isEmpty_or_nonempty (Fin m) with he | hne
    · exact ⟨1, one_pos, fun c => he.elim c⟩
    · obtain ⟨c, hc⟩ := Finite.exists_min δ
      exact ⟨δ c, hδ c, hc⟩
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε hlt a b => ?_⟩
  obtain ⟨l1, l2, l3⟩ : ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by simpa [lt_min_iff] using hlt
  symm
  by_cases hab : a = b
  · subst hab
    exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq
      ((h2 ε hε l2.le a).symm.trans (h3 a ε hε (l3.trans_le (h4 a))))
  · rw [← linkingNumber_eq_linkingMatrix hK hab, hL.toLink.linkingNumber_eq, Link.linkingNumber,
      if_neg hab, curveLinkingNumber, curveLinkingNumber, h1 ε hε l1.le a b hab]

end Checks.LinkingMatrix
