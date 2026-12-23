/-
The number of points of a clean disc in the symmetric product over the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.SheetCurves.BasepointMultiplicity
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Clean discs over the basepoint

A clean disc in the symmetric product meets the divisor of the basepoint transversely. So the
multiplicity of its class is the number of parameters whose tuples contain the basepoint.

## Main results

* `FloerAnalysis.GenericCurves.IsCleanAt.meetsPlaneAt`: the multiplicity at one parameter.
* `FloerAnalysis.GenericCurves.eq_ncard_of_hasClassMultiplicity`: the number of the parameters.
-/

open Complex Filter HeegaardFloer Manifold3 Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {φ : OpenPartialHomeomorph S ℂ} {c w : ℂ} {r : ℝ} {g : ℕ}

open Classical in
/-- The orders of the zeros of the local polynomial in the disc are the multiplicities of the points
of the tuple. -/
theorem analyticOrderAt_localPoly (hc : closedBall c r ⊆ φ.target) (s : SymmetricProductSpace S g)
    (hw : w ∈ ball c r) :
    analyticOrderAt (localPoly φ c r s) w = (points s).count (φ.symm w) := by
  have hwt := hc (ball_subset_closedBall hw)
  suffices h : ∀ t : Multiset S, AnalyticAt ℂ (fun z => (t.map fun p =>
      if p ∈ φ.source ∧ ‖φ p - c‖ < r then z - φ p else 1).prod) w ∧
      analyticOrderAt (fun z => (t.map fun p =>
        if p ∈ φ.source ∧ ‖φ p - c‖ < r then z - φ p else 1).prod) w = t.count (φ.symm w) from
    (h _).2
  intro t
  induction t using Multiset.induction with
  | empty => simp [analyticAt_const, analyticOrderAt_eq_zero]
  | cons p t ih =>
    have hp : AnalyticAt ℂ (fun z => if p ∈ φ.source ∧ ‖φ p - c‖ < r then z - φ p else 1) w := by
      split_ifs <;> fun_prop
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨hp.mul ih.1, (analyticOrderAt_mul hp ih.1).trans ?_⟩
    rw [ih.2, Multiset.count_cons, add_comm, Nat.cast_add]
    refine congrArg _ ?_
    split_ifs with h1 h2 h2
    · refine (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ?_ ?_
      · simp [← h2, φ.right_inv hwt]
      · simp
    · refine (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero.2 fun h3 => h2 ?_
      rw [Pi.sub_apply, id, sub_eq_zero] at h3
      rw [h3, φ.left_inv h1.1]
    · refine (h1 ?_).elim
      rw [← h2, φ.right_inv hwt, ← dist_eq_norm]
      exact ⟨φ.map_target hwt, hw⟩
    · simp [analyticAt_const, analyticOrderAt_eq_zero]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {z : S}

open Classical in
/-- **Clean discs meet the divisor** of the given point once. -/
theorem IsCleanAt.meetsPlaneAt {v : ℂ → SymmetricProductSpace S g} {ζ₀ : ℂ}
    (h : IsCleanAt z v ζ₀) (hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω v ζ₀) :
    MeetsPlaneAt (fun ζ p => ((points (v ζ)).count p : ℕ∞)) (ζ₀, z)
      (if z ∈ points (v ζ₀) then 1 else 0) := by
  split_ifs with hz
  · obtain ⟨φ, hφ, c, r, hc, hzφ, hzr, hs, F, hF, -, hF0⟩ := h z hz
    have hzc : φ z ∈ ball c r := by rwa [mem_ball, dist_eq_norm]
    have ha : AnalyticAt ℂ (fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) (ζ₀, φ z) :=
      (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (ζ₀, φ z)
        (g := fun a : SymmetricProductSpace S g × ℂ => localPoly φ c r a.1 a.2)
        (f := fun a : ℂ × ℂ => (v a.1, a.2)) (contMDiffAt_localPoly hφ hc hs (φ z))
        ((hv.comp (ζ₀, φ z) contDiffAt_fst.contMDiffAt).prodMk
          contDiffAt_snd.contMDiffAt))).analyticAt
    refine ⟨φ, hφ, hzφ, _, ha, ?_, ?_⟩
    · refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) ?_ ?_
      · exact (localPoly_eq_zero_iff hc hzc).2 (by rwa [φ.left_inv hzφ])
      · exact (hF.comp_hasDerivAt ζ₀ ((hasDerivAt_id ζ₀).prodMk
          (hasDerivAt_const ζ₀ (φ z)))).deriv.trans_ne (hF0 rfl).1
    · filter_upwards [continuousAt_snd.eventually_mem (isOpen_ball.mem_nhds hzc)] with x hx
      exact (analyticOrderAt_localPoly hc _ hx).symm
  · exact meetsPlaneAt_count_zero hv hz

/-- **The multiplicity of a clean disc** at the basepoint is the number of parameters whose tuples
contain the basepoint. -/
theorem eq_ncard_of_hasClassMultiplicity {a b : Fin g → Circle → S}
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hza : z ∉ circleSet a) (hzb : z ∉ circleSet b)
    (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) z (Quot.mk _ ⟨u, hu⟩) n) :
    n = {ζ ∈ verticalStrip 0 1 | z ∈ points (stripForm u (ζ.re, ζ.im))}.ncard := by
  classical
  have hza' (k) : z ∉ range (a k) := fun h => hza (mem_iUnion.2 ⟨k, h⟩)
  have hzb' (k) : z ∉ range (b k) := fun h => hzb (mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨m, hm, rfl⟩ := ((CLS.hasClassMultiplicity_iff_hasWindingAt hza' hzb' hu).1
    hn).exists_meetsPlaneAt fun w hw => (isHolomorphicDisk_complexStructurePath_iff.1
      h).contMDiffAt (isOpen_ball.mem_nhds hw)
  have key (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) :
      m (stripMap ζ) = if z ∈ points (stripForm u (ζ.re, ζ.im)) then 1 else 0 := by
    obtain ⟨h1, h2⟩ := analyticAt_stripMap hζ
    have h3 := (hm _ (mem_ball_zero_iff.2 (norm_stripMap_lt hζ.1 hζ.2))).comp
      (N' := fun ζ p => ((points (stripForm u (ζ.re, ζ.im))).count p : ℕ∞)) h1 h2
        (Eventually.of_forall fun σ => by rw [stripForm, re_add_im])
    have h4 := (hc ζ hζ).meetsPlaneAt (contMDiffAt_stripForm h hζ)
    obtain ⟨k, hk, -⟩ := h3.exists_eq_add h4 (.of_forall fun _ _ => rfl) (ENat.natCast_ne_top _)
    obtain ⟨l, hl, -⟩ := h4.exists_eq_add h3 (.of_forall fun _ _ => rfl) (ENat.natCast_ne_top _)
    omega
  rw [← finsum_mem_eq_of_bijOn stripMap bijOn_stripMap fun _ _ => rfl, finsum_mem_congr rfl key,
    ← finsum_one]
  refine congrArg _ (finsum_congr fun ζ => ?_)
  by_cases h1 : ζ ∈ verticalStrip 0 1 <;> by_cases h2 : z ∈ points (stripForm u (ζ.re, ζ.im)) <;>
    simp [h1, h2]

end FloerAnalysis.GenericCurves
