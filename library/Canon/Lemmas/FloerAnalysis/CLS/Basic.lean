/-
Shared bookkeeping for the domains of classes of Whitney disks.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Homotopy.Path
import Canon.Lemmas.FloerAnalysis.CLS.Basic.Basic

/-!
# Windings, boundary angles and jumps

The domain of a disk in the symmetric product of a surface gives to a point off the curves the
winding, along the boundary, of a section of the lines of the divisor of the point. Across a
curve it jumps by the number of times that the boundary of the disk passes there. This file
fixes the bookkeeping for both sides of that statement.

## Main definitions

* `FloerAnalysis.HasWindingAt w u n`: `FloerAnalysis.HasDiscWinding` at the quotient map of the
  symmetric product: the disk `u` winds `n` times about the divisor of `w`.
* `FloerAnalysis.IsBoundaryLift c u t₀ t₁ v`: the angles `v k t` are continuous and give the
  tuple of the disk at `e^{it}` on the curves `c`.
* `FloerAnalysis.crossCount θ s t`: the net number of passages of `θ + 2πℤ` from `s` to `t`.
* `FloerAnalysis.HasJump f c θ n`: just left of `c` at `θ` the function `f` exceeds its value
  just right of it by `n`.
* `FloerAnalysis.curvePath c hc s t`: the path along the closed curve `c` from angle `s` to `t`.

## Main results

* `FloerAnalysis.exists_hasWindingAt`, `FloerAnalysis.HasWindingAt.unique`: a disk whose
  boundary misses the divisor has exactly one winding at the point.
* `FloerAnalysis.exists_isBoundaryLift`: boundary arcs on a torus have angles.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped Manifold ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The quotient map of the symmetric product has the orbits of the permutations as fibres. -/
theorem mk_fibres (p p' : Fin d → S) :
    SymmetricProductSpace.mk p = SymmetricProductSpace.mk p' ↔
      ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
  SymmetricProductSpace.mk_eq_mk_iff p p'

/-! ### Counting passages -/

/-- The passages of consecutive paths add up. -/
theorem crossCount_add (θ s t r : ℝ) :
    crossCount θ s t + crossCount θ t r = crossCount θ s r := by
  simp only [crossCount]; ring

/-- The reversed path passes oppositely. -/
theorem crossCount_swap (θ s t : ℝ) : crossCount θ t s = -crossCount θ s t := by
  simp only [crossCount]; ring

/-- Once around passes every angle once. -/
theorem crossCount_add_two_pi (θ s : ℝ) : crossCount θ s (s + 2 * π) = 1 := by
  have h : (2 * π : ℝ) ≠ 0 := by positivity
  have e : (s + 2 * π - θ) / (2 * π) = (s - θ) / (2 * π) + 1 := by field_simp; ring
  rw [crossCount, e, Int.floor_add_one]
  ring

/-! ### Jumps across a curve -/

section Jump

variable [ChartedSpace ℂ S]

variable {f g : S → ℤ} {c : Circle → S} {θ : ℝ} {n m : ℤ}

/-- Jumps add. -/
theorem HasJump.add (hn : HasJump f c θ n) (hm : HasJump g c θ m) :
    HasJump (f + g) c θ (n + m) := by
  filter_upwards [hn, hm] with ε h₁ h₂
  simp only [Pi.add_apply]
  omega

/-- Jumps subtract. -/
theorem HasJump.sub (hn : HasJump f c θ n) (hm : HasJump g c θ m) :
    HasJump (f - g) c θ (n - m) := by
  filter_upwards [hn, hm] with ε h₁ h₂
  simp only [Pi.sub_apply]
  omega

/-- A constant does not jump. -/
theorem hasJump_const (k : ℤ) : HasJump (fun _ : S => k) c θ 0 :=
  Eventually.of_forall fun _ => sub_self k

end Jump

/-! ### Paths along a curve -/

/-! ### Boundary angles -/

/-- The functions `v k` are *boundary angles* on the closed curves `c` of the disk `u` on the arc
`e^{it}`, `t₀ ≤ t ≤ t₁`: they are continuous and the disk there is the tuple of the points
`c k (e^{i v k t})`. -/
def IsBoundaryLift (c : Fin d → Circle → S)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (t₀ t₁ : ℝ)
    (v : Fin d → ℝ → ℝ) : Prop :=
  (∀ k, ContinuousOn (v k) (Icc t₀ t₁)) ∧ ∀ t ∈ Icc t₀ t₁,
    SymmetricProductSpace.mk (fun k => c k (Circle.exp (v k t))) =
      diskExtension u (Complex.exp (t * Complex.I))

variable [ChartedSpace ℂ S] [T2Space S]

/-- The parameters of a point on the torus of a curve family are unique and continuous. -/
theorem isClosedEmbedding_mk_curves {c : Fin d → Circle → S} (hc : CurveFamily.IsCurveFamily c) :
    IsClosedEmbedding fun σ : Fin d → Circle => SymmetricProductSpace.mk fun j => c j (σ j) := by
  refine Continuous.isClosedEmbedding (SymmetricProductSpace.isQuotientMap_mk.continuous.comp
    (continuous_pi fun j => (hc.continuous j).comp (continuous_apply j)))
    fun σ σ' h => funext fun j => hc.injective j ?_
  exact (congrFun (MaslovUnique.eq_of_forall_mem (fun p p' => (mk_fibres p p').1)
    (c := fun k => range (c k)) hc.disjoint (p := fun j => c j (σ j))
    (p' := fun j => c j (σ' j)) (fun k => mem_range_self _) (fun k => mem_range_self _) h) j).symm

/-- A boundary arc on the torus of a curve family has boundary angles. -/
theorem exists_isBoundaryLift {c : Fin d → Circle → S} (hc : CurveFamily.IsCurveFamily c)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t₀ t₁ : ℝ}
    (hu : ∀ t ∈ Icc t₀ t₁, diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ c)) :
    ∃ v, IsBoundaryLift c u t₀ t₁ v := by
  classical
  set σ : ℝ → Fin d → Circle := fun t =>
    if h : ∃ s : Fin d → Circle, SymmetricProductSpace.mk (fun j => c j (s j)) =
      diskExtension u (Complex.exp (t * Complex.I)) then h.choose else fun _ => 1 with hσ
  have hσq : ∀ t ∈ Icc t₀ t₁, SymmetricProductSpace.mk (fun j => c j (σ t j)) =
      diskExtension u (Complex.exp (t * Complex.I)) := fun t ht => by
    obtain ⟨p, hp, hqp⟩ := hu t ht
    choose s hs using hp
    have h : ∃ s : Fin d → Circle, SymmetricProductSpace.mk (fun j => c j (s j)) =
        diskExtension u (Complex.exp (t * Complex.I)) := ⟨s, by rw [funext hs]; exact hqp⟩
    simp only [hσ, dif_pos h]
    exact h.choose_spec
  have hσc : ContinuousOn σ (Icc t₀ t₁) := by
    rw [(isClosedEmbedding_mk_curves hc).isInducing.continuousOn_iff]
    refine ContinuousOn.congr ?_ hσq
    refine (MultiplicityUnique.continuousOn_diskExtension u).comp (by fun_prop) fun t _ => ?_
    simp [Complex.norm_exp_ofReal_mul_I]
  have hlift : ∀ k, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁, (σ t k : ℂ) = Complex.exp (θ t * Complex.I) := fun k =>
    exists_continuousOn_exp_eq
      (continuous_subtype_val.comp_continuousOn ((continuous_apply k).comp_continuousOn hσc))
      fun t _ => Circle.norm_coe _
  choose v hvc hv using hlift
  refine ⟨v, hvc, fun t ht => ?_⟩
  rw [← hσq t ht]
  refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg (c k) (Subtype.ext ?_))
  rw [Circle.coe_exp, hv k t ht]

/-! ### Winding at a point -/

/-- The disk `u` *winds `n` times about the divisor of `w`*: the notion
`FloerAnalysis.HasDiscWinding` at the quotient map of the symmetric product. -/
abbrev HasWindingAt (w : S) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (n : ℤ) :
    Prop :=
  HasDiscWinding SymmetricProductSpace.mk w (diskExtension u) n

variable {w : S} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- A disk whose boundary misses the divisor of `w` winds some number of times about it. -/
theorem exists_hasWindingAt
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ p, SymmetricProductSpace.mk p = diskExtension u z → ∀ k, p k ≠ w) :
    ∃ n, HasWindingAt w u n :=
  exists_hasDiscWinding SymmetricProductSpace.isQuotientMap_mk mk_fibres
    (MultiplicityUnique.continuousOn_diskExtension u)
    fun z hz => h z (mem_sphere_zero_iff_norm.1 hz)

omit [T2Space S] in
/-- The winding about a divisor is unique. -/
theorem HasWindingAt.unique {n m : ℤ} (hn : HasWindingAt w u n) (hm : HasWindingAt w u m) :
    n = m :=
  HasDiscWinding.unique SymmetricProductSpace.isQuotientMap_mk.surjective hn hm

end FloerAnalysis
