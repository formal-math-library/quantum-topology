/-
Values of straight segments in the fundamental group of a set.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.StraightPath
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Topology.Subpath

/-!
# Values of straight segments

After a path from the base point is chosen to every point of its component, a path in a set has a
value in the fundamental group, and so has a segment.  The values add up in every convex part of
the set, and a closed curve cut into pieces in convex parts is null when the values of the pieces
multiply to one.

## Main results

* `LowDimensionalTopology.Tower.exists_segmentValues`.

This file contains auxiliary lemmas only.
-/

open Set Canon NormalSurfaces.Conjugacy
open scoped unitInterval Real

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {Z : Set E}

/-- **Values of segments.** The values of segments add up in every convex part, and a closed
curve in convex parts along which they multiply to one is null. -/
theorem exists_segmentValues (z₀ : Z) :
    ∃ e : E → E → FundamentalGroup Z z₀,
      (∀ C ⊆ Z, Convex ℝ C → ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, e a b * e b c = e a c) ∧
      ∀ (g : C(Circle, Z)) (k : ℕ), 0 < k → g 1 = z₀ →
        (∀ i < k, ∃ C ⊆ Z, Convex ℝ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          (g (Circle.exp (2 * π * ((i + t) / k))) : E) ∈ C) →
        ∀ μ : ℕ → FundamentalGroup Z z₀, μ k = μ 0 →
          (∀ i < k, μ (i + 1) = μ i * e (g (Circle.exp (2 * π * ((i : ℝ) / k))))
            (g (Circle.exp (2 * π * (((i + 1 : ℕ) : ℝ) / k))))) →
          g.Nullhomotopic := by
  classical
  let τ : ∀ a : Z, Joined z₀ a → Path.Homotopic.Quotient z₀ a := fun a h => .mk h.somePath
  let hol : PathTransport Z (FundamentalGroup Z z₀) :=
    { toFun := fun {x y} γ => if h : Joined z₀ x then FundamentalGroup.fromPath
        ((τ y (h.trans ⟨γ⟩)).trans ((Path.Homotopic.Quotient.mk γ.symm).trans (τ x h).symm)) else 1
      map_trans := fun {x y z} γ γ' => by
        by_cases h : Joined z₀ x
        · rw [dif_pos h, dif_pos h, dif_pos (h.trans ⟨γ⟩), FundamentalGroup.mul_def]
          simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.trans_assoc]
          congr 2
          rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        · rw [dif_neg h, dif_neg h, dif_neg fun hy => h (hy.trans ⟨γ.symm⟩), one_mul]
      map_homotopic := fun {x y γ γ'} hh => by
        split_ifs with h
        · simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.eq.mpr hh]
        · rfl }
  refine ⟨segVal hol, fun C hCZ hC a ha b hb c hc => segVal_mul hC hCZ ha hb hc,
    fun g k hk hg hconv μ hμk hμ => ?_⟩
  subst hg
  let γ : Path (g 1) (g 1) := turnLoop.map g.continuous
  let τI : ℕ → I := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / k)
  have hτ : ∀ i ≤ k, ((τI i : I) : ℝ) = (i : ℝ) / k := fun i hi => by
    simp only [τI]
    rw [projIcc_of_mem]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hi)⟩
  have hγ : ∀ i ≤ k, γ (τI i) = g (Circle.exp (2 * π * ((i : ℝ) / k))) := fun i hi => by
    show g (Circle.exp (2 * π * (τI i : ℝ))) = _
    rw [hτ i hi]
  have hprod : ∀ i ≤ k, μ i = μ 0 * hol.toFun (γ.subpath (τI 0) (τI i)) := fun i hi => by
    induction i with
    | zero =>
      have h := hol.map_trans (γ.subpath (τI 0) (τI 0)) (γ.subpath (τI 0) (τI 0))
      rw [hol.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩] at h
      rw [mul_eq_left.1 h.symm, mul_one]
    | succ i ih =>
      obtain ⟨C, hCZ, hC, hgC⟩ := hconv i (by omega)
      have hsub : ∀ t, (γ.subpath (τI i) (τI (i + 1)) t : E) ∈ C := fun t => by
        have h2 := hgC t t.2
        have heq : γ.subpath (τI i) (τI (i + 1)) t =
            g (Circle.exp (2 * π * (((i : ℝ) + t) / k))) := by
          refine congrArg g (congrArg Circle.exp ?_)
          show 2 * π * ((1 - (t : ℝ)) * (τI i : ℝ) + (t : ℝ) * (τI (i + 1) : ℝ)) = _
          rw [hτ _ hi, hτ _ (by omega)]
          push_cast
          ring
        rwa [heq]
      have ha : (γ (τI i) : E) ∈ C := by simpa using hsub 0
      have hb : (γ (τI (i + 1)) : E) ∈ C := by simpa using hsub 1
      obtain ⟨l, hl⟩ := exists_isStraight (γ (τI i)) (γ (τI (i + 1)))
        ((hC.segment_subset ha hb).trans hCZ)
      rw [hμ i (by omega), ih (by omega), mul_assoc, ← hγ i (by omega), ← hγ _ hi,
        segVal_eq hol hl, hol.map_homotopic (homotopic_of_convex hC hCZ
          (δ := γ.subpath (τI i) (τI (i + 1))) (fun t => hl t ▸
            hC ha hb (by linarith [t.2.2]) t.2.1 (by ring)) hsub),
        ← hol.map_trans, hol.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩]
  have hend := hprod k le_rfl
  rw [hμk] at hend
  have h0 : τI 0 = 0 := Subtype.ext (by rw [hτ 0 (Nat.zero_le _)]; simp)
  have h1 : τI k = 1 := Subtype.ext (by rw [hτ k le_rfl, div_self (by positivity)]; simp)
  have hclose : ∀ (x y : Z) (ex : x = g 1) (ey : y = g 1) (p : Path (g 1) (g 1)),
      hol.toFun (p.cast ex ey) = 1 → p.Homotopic (Path.refl (g 1)) := by
    rintro x y rfl rfl p hp
    simp only [hol, Path.cast_rfl_rfl, dif_pos (Joined.refl (g 1))] at hp
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h2 := congrArg (fun u => ((τ _ (Joined.refl _)).symm.trans u).trans (τ _ (Joined.refl _)))
      (show (τ _ _).trans ((Path.Homotopic.Quotient.mk p.symm).trans (τ _ _).symm) =
        Path.Homotopic.Quotient.refl (g 1) from hp)
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] at h2
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h2
    have h3 := congrArg (fun u => (Path.Homotopic.Quotient.mk p).trans u) h2
    simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h3
    exact h3.symm
  have hloop : γ.Homotopic (Path.refl (g 1)) := by
    refine hclose _ _ γ.source γ.target γ ?_
    rw [← Path.subpath_zero_one]
    have h2 := mul_eq_left.1 hend.symm
    rwa [h0, h1] at h2
  refine ⟨g 1, ?_⟩
  convert homotopic_circleCurve hloop using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, γ, turnLoop]

end LowDimensionalTopology.Tower
