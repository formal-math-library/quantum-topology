/-
Framings with as few unknowns as possible.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Framings with the fewest unknowns

The sign of a trajectory of monopoles is the sign that gluing gives for a framing of its operator,
corrected for the unknowns that the cokernel does not need.  So nothing is corrected for a framing
with as few unknowns as possible.  A framing without unknowns is of this kind, and so is one whose
equations are independent on solutions.

## Main definitions

* `AdditionalLemmas.HasFewestUnknowns D U0 T0 Q0 b`: no framing of `D` has fewer unknowns than `b`.
* `AdditionalLemmas.IsLeastBorder he u q γ β`: the same for the linearised operator of the path `γ`.

## Main results

* `AdditionalLemmas.HasFewestUnknowns.spareSign_eq_one`: there is nothing to correct.
* `AdditionalLemmas.hasFewestUnknowns_of_isPositiveOn`: equations that are independent on solutions.
-/

open scoped Manifold ContDiff
open Manifold MonopoleFloer
open SingularInstanton (Border)

namespace AdditionalLemmas

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {b : Border U T}

/-- The border `b` is a framing of the operator `D` with as few unknowns as any. -/
def HasFewestUnknowns (D : U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) (b : Border U T) :
    Prop :=
  b.IsFraming D U0 T0 Q0 ∧ ∀ b' : Border U T, b'.IsFraming D U0 T0 Q0 → b.m ≤ b'.m

/-- The border `β` frames the linearised operator of the path `γ` with as few unknowns as any. -/
abbrev IsLeastBorder {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (γ : ℝ → BlownUp Y) (β : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  HasFewestUnknowns (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
    (evalForms Y) β

section Sets

variable {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}

/-- **Nothing is corrected** for a framing with the fewest unknowns. -/
theorem HasFewestUnknowns.spareSign_eq_one (h : HasFewestUnknowns D U0 T0 Q0 b) (f : Border U T) :
    spareSign D U0 T0 Q0 b f = 1 := by
  obtain ⟨b', hb', hf⟩ := Nat.sInf_mem (s := {m | ∃ b' : Border U T, b'.m = m ∧
    b'.IsFraming D U0 T0 Q0}) ⟨_, b, rfl, h.1⟩
  rw [spareSign, ← hb', Nat.sub_eq_zero_of_le (h.2 b' hf), zero_mul, pow_zero]

/-- A framing without unknowns has the fewest. -/
theorem hasFewestUnknowns_of_m_eq_zero (h : b.IsFraming D U0 T0 Q0) (hm : b.m = 0) :
    HasFewestUnknowns D U0 T0 Q0 b :=
  ⟨h, fun _ _ => hm.trans_le (Nat.zero_le _)⟩

end Sets

/-- **Equations that are independent on solutions** leave the fewest unknowns. -/
theorem hasFewestUnknowns_of_isPositiveOn {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (hD : IsLinearMap ℝ fun u : U0 => D u) (hb : b.IsFraming D U0 T0 Q0) {k : ℕ}
    {w : Fin k → U} (hw : ∀ j, w j ∈ (U0 : Set U) ∧ D (w j) = 0) (h : IsPositiveOn b w) :
    HasFewestUnknowns D U0 T0 Q0 b := by
  refine ⟨hb, fun b' hb' => ?_⟩
  obtain ⟨hn, hdet⟩ := h
  let S : (Fin k → ℝ) →ₗ[ℝ] U0 := Fintype.linearCombination ℝ fun j => ⟨w j, (hw j).1⟩
  have hS (x : Fin k → ℝ) : D (S x) = 0 := by
    have h1 : hD.mk' _ (S x) = 0 := by
      simp only [S, Fintype.linearCombination_apply, map_sum, map_smul]
      exact Finset.sum_eq_zero fun j _ => (congrArg _ (hw j).2).trans (smul_zero _)
    exact h1
  let Q (c : Border U T) (hc : c.IsFraming D U0 T0 Q0) : U0 →ₗ[ℝ] Fin c.n → ℝ :=
    { toFun := fun v => c.Q v
      map_add' := fun v v' => hc.2.2.1 _ v.2 _ v'.2
      map_smul' := fun r v => hc.2.2.2.1 r _ v.2 }
  have hinj : Function.Injective (Q b' hb' ∘ₗ S) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h1 : (S x : U) = 0 := congrArg Prod.fst ((hb'.2.2.2.2 0 (zero_mem T0) 0).unique
      (y₁ := ((S x : U), 0)) (y₂ := (0, 0))
      ⟨(S x).2, Prod.ext (by simp [Border.extend, hS])
        ((add_eq_left.2 (Matrix.mulVec_zero _)).trans hx)⟩
      ⟨zero_mem U0, Prod.ext (by simpa [Border.extend] using (hD.mk' _).map_zero)
        ((add_eq_left.2 (Matrix.mulVec_zero _)).trans (Q b' hb').map_zero)⟩)
    have h2 : Q b hb (S x) = 0 := by rw [show S x = 0 from Subtype.ext h1, map_zero]
    have h3 : (Matrix.of fun i j : Fin k => b.Q (w j) (Fin.cast hn.symm i)).mulVec x = 0 := by
      funext i
      have h4 := congrFun h2 (Fin.cast hn.symm i)
      simp only [S, Fintype.linearCombination_apply, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h4
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h4
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet.ne' h3
  have h5 := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at h5
  have h6 := hb.index_eq hD hb'
  omega

end AdditionalLemmas
