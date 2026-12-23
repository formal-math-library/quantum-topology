/-
Disks with constant boundary in a torus.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Disks in a torus

A map of the closed disk into the circle lifts to the line, so a map into a torus with constant
boundary is homotopic to the constant relative to the boundary.  The symmetric product of one
factor of a closed surface of genus one is such a torus.

## Main results

* `FloerAnalysis.DomainDetermines.exists_angle`: angles of a disk in the circle.
* `FloerAnalysis.DomainDetermines.homotopicRel_const_of_genus_one`: the disks in the surface.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.DomainDetermines

/-- A map of the closed disk into the circle that is constant on the boundary has angles that are
constant there. -/
theorem exists_angle (g : C(closedBall (0 : ℂ) 1, Circle)) {c : Circle}
    (hg : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = c) :
    ∃ (θ : C(closedBall (0 : ℂ) 1, ℝ)) (θ₀ : ℝ), (∀ z, Circle.exp (θ z) = g z) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → θ z = θ₀ := by
  have h1 : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • z ∈ closedBall (0 : ℂ) 1 := fun z => by
    have h0 : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_le_iff₀ h0, mul_one]
    exact le_max_right _ _
  have hπ : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ • z :=
    (Continuous.inv₀ (continuous_const.max continuous_norm) fun z =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id
  obtain ⟨L, hL', hLg⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℂ))
    (g := fun z => (g ⟨_, h1 z⟩ : ℂ))
    (haveI := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty
     SimplyConnectedSpace.ofContractible _) isOpen_univ
    (continuous_subtype_val.comp (g.continuous.comp (hπ.subtype_mk h1))).continuousOn
    (by rintro ⟨z, -, h⟩; exact Circle.coe_ne_zero _ h)
  have hL : Continuous L := continuousOn_univ.1 hL'
  have hθ : ∀ z : closedBall (0 : ℂ) 1, Circle.exp (L z).im = g z := fun z => by
    have h : Complex.exp (L z) = g ⟨_, h1 z⟩ := hLg (mem_univ _)
    have hz : (⟨_, h1 z⟩ : closedBall (0 : ℂ) 1) = z :=
      Subtype.ext (by simp [max_eq_left (mem_closedBall_zero_iff.1 z.2)])
    rw [hz] at h
    have hre : (L z).re = 0 := Real.exp_injective (by
      rw [← Complex.norm_exp, h, Circle.norm_coe, Real.exp_zero])
    refine Subtype.ext ?_
    rw [Circle.coe_exp, ← h, ← Complex.re_add_im (L z), hre]
    simp
  refine ⟨⟨fun z => (L z).im, by fun_prop⟩, (L 1).im, hθ, fun z hz => ?_⟩
  refine Circle.isCoveringMap_exp.constOn_of_comp
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1)
    (g := fun w => (L w).im) (by fun_prop) (fun w hw w' hw' => ?_)
    (mem_sphere_zero_iff_norm.2 hz) (by simp)
  rw [hθ ⟨w, sphere_subset_closedBall hw⟩, hθ ⟨w', sphere_subset_closedBall hw'⟩,
    hg _ (mem_sphere_zero_iff_norm.1 hw), hg _ (mem_sphere_zero_iff_norm.1 hw')]

/-- On a closed surface of genus one a disk of unordered single points with constant boundary is
homotopic to the constant relative to the boundary. -/
theorem homotopicRel_const_of_genus_one {S : Type*} [TopologicalSpace S] [Nonempty S] {d : ℕ}
    (hS : Surface.IsOfType S 1 0 0) (hd : d = 1)
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) {x : SymmetricProductSpace S d}
    (hv : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = x) :
    v.HomotopicRel (ContinuousMap.const _ x) {z | ‖(z : ℂ)‖ = 1} := by
  subst hd
  obtain ⟨e₀⟩ := SmallGenus.nonempty_homeomorph_standard hS
  have hmk : Function.Injective (SymmetricProductSpace.mk : (Fin 1 → S) → _) := fun p q h => by
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 h
    rw [hπ, Subsingleton.elim π 1]
    rfl
  let e : Circle × Circle ≃ₜ SymmetricProductSpace S 1 :=
    (Surface.torusHomeomorphStandard.trans e₀.symm).trans ((Homeomorph.funUnique (Fin 1) S).symm.trans
      ((Equiv.ofBijective _ ⟨hmk, SymmetricProductSpace.mk_surjective⟩).toHomeomorphOfContinuousOpen
        SymmetricProductSpace.mk.continuous SymmetricProductSpace.isOpenMap_mk))
  let g : C(closedBall (0 : ℂ) 1, Circle × Circle) := (e.symm : C(_, _)).comp v
  obtain ⟨θ, θ₀, hθ, hθb⟩ := exists_angle ((ContinuousMap.fst).comp g) (c := (e.symm x).1)
    fun z hz => by simp [g, hv z hz]
  obtain ⟨η, η₀, hη, hηb⟩ := exists_angle ((ContinuousMap.snd).comp g) (c := (e.symm x).2)
    fun z hz => by simp [g, hv z hz]
  have hg : ∀ z, (Circle.exp (θ z), Circle.exp (η z)) = e.symm (v z) := fun z =>
    Prod.ext (hθ z) (hη z)
  have h₀ : (Circle.exp θ₀, Circle.exp η₀) = e.symm x := by
    have h1 : ‖((⟨1, by simp⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by simp
    rw [← hθb _ h1, ← hηb _ h1, hg, hv _ h1]
  refine ⟨{
    toFun := fun p => e (Circle.exp ((1 - (p.1 : ℝ)) * θ p.2 + p.1 * θ₀),
      Circle.exp ((1 - (p.1 : ℝ)) * η p.2 + p.1 * η₀))
    continuous_toFun := by fun_prop
    map_zero_left := fun z => by simp [hg]
    map_one_left := fun z => by simp [h₀]
    prop' := fun r z hz => ?_ }⟩
  change e (_, _) = v z
  simp only [hθb z hz, hηb z hz, sub_mul, one_mul, sub_add_cancel]
  rw [h₀, Homeomorph.apply_symm_apply, hv z hz]

end FloerAnalysis.DomainDetermines
