import Canon.Lemmas.Checks.FockGoncharov.FramedSystem
import Canon.Lemmas.Checks.Proofs.FockGoncharov.SquareRoots

/-!
# The canonical function at a framed local system

Fock and Goncharov define the value of their canonical function at a framed local system, up to
its sign, by the traces of the powers of the monodromies along the curves of a lamination and by
the eigenvalues of the monodromies around the holes on the lines of the framing. Here the function
`FockGoncharov.canonicalA`, a rational function of the coordinates, is shown to have these values.
The monodromies are given by invertible matrices, to be divided by a square root of their
determinant; the square of the value needs no choice of these roots.

## Main results

* `Checks.LocalSystems.FramedSystem.value_coordinate_sq`: the square of the value at a framed local
  system.
-/

open FockGoncharov TrivalentRibbonGraph ConjectureProofs.FGDuality.IA

namespace Checks.LocalSystems.FramedSystem

open SquareRoots
open scoped MatrixGroups

variable {E K : Type*} [Field K] {Γ : TrivalentRibbonGraph E} (G : FramedSystem Γ K)

/-- The coordinates of a framed local system are not zero. -/
theorem coordinate_ne_zero (e : E) : G.coordinate e ≠ 0 := by
  obtain ⟨c₁, c₂, -, -, h₁, h₂⟩ := G.exists_glue_smul_vec (e, false)
  have h₀ (d : E × Bool) : area (G.vec d) (G.vec (Γ.rot (Γ.rot d))) ≠ 0 := fun h => by
    have := G.area_ne_zero (Γ.rot (Γ.rot d))
    rw [Γ.rot_rot_rot] at this
    simp only [area] at h this
    exact this (by linear_combination -h)
  have h₃ := mul_ne_zero (G.glue (e, false)).det_ne_zero (h₀ (otherEnd (e, false)))
  have h₄ := mul_ne_zero (G.glue (e, false)).det_ne_zero
    (G.area_ne_zero (Γ.rot (otherEnd (e, false))))
  have h₅ := G.area_ne_zero (Γ.rot (Γ.rot (e, false)))
  rw [Γ.rot_rot_rot] at h₅
  have hs (c : K) (v w : Fin 2 → K) : area (c • v) w = c * area v w := by
    simp only [area, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← area_general_smul, h₁, hs] at h₃
  rw [← area_general_smul, h₂, hs] at h₄
  exact div_ne_zero (mul_ne_zero (G.area_ne_zero _) (right_ne_zero_of_mul h₄))
    (mul_ne_zero (right_ne_zero_of_mul h₃) h₅)

/-- A representative of the monodromy along the closed path `r` on the graph. -/
def monodromy (r : List (E × Bool)) : GL (Fin 2) K := (r.map G.glue).prod

variable [Fintype E] [DecidableEq E]

/-- A representative of the monodromy around the hole on the left of `d`, along the closed path that
starts at `d` and always turns left. -/
noncomputable def holeMonodromy (d : E × Bool) : GL (Fin 2) K :=
  G.monodromy (List.iterate Γ.left d (Function.minimalPeriod Γ.left d))

/-- The square of the eigenvalue of the monodromy around a hole on the line of this hole, the
monodromy having determinant one, is the product of the coordinates around the hole. -/
theorem sq_div_det_holeMonodromy {d : E × Bool} {μ : K}
    (h : G.holeMonodromy d • G.vec (Γ.rot d) = μ • G.vec (Γ.rot d)) :
    μ ^ 2 / (G.holeMonodromy d).val.det = ∏ d' with Γ.hole d' = Γ.hole d, G.coordinate d'.1 := by
  have hd : 0 < Function.minimalPeriod Γ.left d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Γ.left.injective.mem_periodicPts d)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hc : (d :: List.iterate Γ.left (Γ.left d) n ++ [d]).IsChain fun a b => b = Γ.left a := by
    have h₁ : Γ.left^[n + 1] d = d := by
      rw [← Nat.succ_eq_add_one, ← hn, Function.iterate_minimalPeriod]
    have h₂ : d :: List.iterate Γ.left (Γ.left d) n ++ [d] =
        List.iterate Γ.left d (n + 1 + 1) := by
      rw [List.iterate_add _ _ (n + 1) 1, h₁]
      rfl
    rw [h₂, List.isChain_iff_getElem]
    intro i hi
    rw [List.getElem_iterate, List.getElem_iterate, Function.iterate_succ_apply']
  obtain ⟨ν, h₁, h₂⟩ := G.exists_hole_eigenvalue d _ hc
  have h₃ : G.holeMonodromy d = ((d :: List.iterate Γ.left (Γ.left d) n).map G.glue).prod := by
    rw [holeMonodromy, hn]
    rfl
  rw [← h₃] at h₁ h₂
  have h₄ : ν = μ := by
    have hv : G.vec (Γ.rot d) ≠ 0 := fun h₀ => G.area_ne_zero (Γ.rot d) (by simp [h₀, area])
    exact smul_left_injective K hv (h₁.symm.trans h)
  rw [← h₄, h₂, mul_div_cancel_left₀ _ (G.holeMonodromy d).det_ne_zero, prod_hole_eq, hn,
    ← prod_map_range_eq_prod_range]
  change ((List.iterate Γ.left d (n + 1)).map _).prod = _
  rw [← List.range_map_iterate, List.map_map]
  rfl

open Classical in
/-- **The canonical function at a framed local system.** Up to its sign, the value for a lamination
is the product of the eigenvalues `μ h` of the monodromies around the holes on the lines of the
framing, to the weights of the loops around the holes, and of the traces of the `k`-th powers of the
monodromies along the other curves, one for each class of parallel curves, with the number `k` of
these curves. The monodromies are made unimodular by a square root of their determinant, so that the
formula is one for the squares; `c h` is an oriented edge with the hole `h` on its left. -/
theorem value_coordinate_sq (l : ATropicalPoint Γ) (c : Γ.Hole → E × Bool)
    (hc : ∀ h, Γ.hole (c h) = h) (μ : Γ.Hole → K)
    (hμ : ∀ h, G.holeMonodromy (c h) • G.vec (Γ.rot (c h)) = μ h • G.vec (Γ.rot (c h))) :
    l.value G.coordinate ^ 2 =
      (∏ h, (μ h ^ 2 / (G.holeMonodromy (c h)).val.det) ^ l.loopWeight (c h)) *
        ∏ p ∈ l.strands.image fun s => (routeClass (l.route s),
          Matrix.trace ((G.monodromy (l.route s)).val ^ l.mult s) ^ 2 /
            (G.monodromy (l.route s)).val.det ^ l.mult s), p.2 := by
  have hw (d : E × Bool) : l.loopWeight d = l.loopWeight (c (Γ.hole d)) := by
    unfold ATropicalPoint.loopWeight
    exact Finset.inf'_congr _ (by rw [hc]) fun _ _ => rfl
  set κ : (E × Bool) × ℕ → Sym2 (Cycle (E × Bool)) := fun s => routeClass (l.route s)
  have hx := G.coordinate_ne_zero
  obtain ⟨F, hF⟩ := exists_eq_of_forall_eq l.strands κ
    (fun s => Matrix.trace (loopMatrix Γ (xLeftStep G.coordinate) (xRightStep G.coordinate)
      (l.route s) ^ l.mult s))
    fun a ha b hb h => by
      obtain ⟨h₁, h₂⟩ := mult_trace_eq_of_routeClass_eq l G.coordinate hx ha hb h
      rw [h₂, h₁]
  have hG : ∀ a ∈ l.strands,
      Matrix.trace ((G.monodromy (l.route a)).val ^ l.mult a) ^ 2 /
          (G.monodromy (l.route a)).val.det ^ l.mult a =
        (∏ t ∈ l.strands with κ t = κ a, weight G.coordinate t) * F (κ a) ^ 2 := fun a ha => by
    have hr : l.route a ≠ [] := by
      obtain ⟨r, hr⟩ := route_eq_cons l ha
      simp [hr]
    rw [← hF a ha, prod_filter_routeClass l (weight G.coordinate) (fun s hs t ht h => by
      rw [weight, weight, fst_eq_of_route_eq l hs ht h]) ha, orbitProd_weight_mul l _ ha,
      mul_comm, trace_loopMatrix_route_pow G l a hr]
    rfl
  have hh : ∀ h, μ h ^ 2 / (G.holeMonodromy (c h)).val.det =
      ∏ d with Γ.hole d = h, G.coordinate d.1 := fun h => by
    rw [G.sq_div_det_holeMonodromy (hμ h), hc]
  simp only [hh]
  rw [ATropicalPoint.value, prod_image_pair l.strands κ _ F hF, mul_pow,
    prod_image_pair l.strands κ _ (fun b => (∏ t ∈ l.strands with κ t = b, weight G.coordinate t) *
      F b ^ 2) hG,
    Finset.prod_mul_distrib, Finset.prod_fiberwise_of_maps_to
      (fun t ht => Finset.mem_image_of_mem κ ht), prod_strands_weight, ← mul_assoc,
    ← prod_sq_zpow_coord l G.coordinate hx (fun h => l.loopWeight (c h)) hw, Finset.prod_pow,
    ← Finset.prod_pow]
  simp only [← zpow_natCast, ← zpow_mul, mul_comm]

end Checks.LocalSystems.FramedSystem
