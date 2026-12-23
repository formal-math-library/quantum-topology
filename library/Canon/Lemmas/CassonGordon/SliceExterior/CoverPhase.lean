/-
The phase of a root cover.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.Topology.CirclePower

/-!
# Root covers of a map to the circle

Let `u` be a map of `X` to the circle and `W` the space of the pairs of a point `x` and an `n`-th
root of `u x`, with the projection `r` and the root `v`.  Then `r` is a cyclic covering.  When the
winding numbers of `u` on the loops at a point take every value, `W` is path connected, and a
path of `W` over a loop is a loop when the winding number of `u` along it is a multiple of `n`.

## Main definitions and results

* `Knot.CassonGordon.phaseCochain`: winding numbers as a cocycle.
* `Knot.CassonGordon.isCoveringMap_rootProjection`, `Knot.CassonGordon.exists_rootDeck`.
* `Knot.CassonGordon.eq_of_phaseCochain_eq_mul`: paths that close up.
* `Knot.CassonGordon.pathConnectedSpace_rootCover`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology
open Knot.IsZeroSurgeryOfLift (chainClass)
open SingularHomology (integralH1)
open scoped Real

noncomputable section

namespace Knot.CassonGordon

variable {Z : Type} [TopologicalSpace Z]

/-- The winding numbers of a map to the circle, as an integral cochain. -/
def phaseCochain (f : C(Z, Circle)) : singularCochain Z ℤ 1 := fun σ =>
  circleCochain ℤ 1 (singularSimplexMap 1 f σ)

/-- The winding numbers form a cocycle. -/
theorem phaseCochain_mem (f : C(Z, Circle)) : phaseCochain f ∈ singularCocyclesB ℤ Z ℤ 1 :=
  (singularCocycleMap ℤ ℤ 1 f ⟨circleCochain ℤ 1,
    (singularCocycles_one_eq ℤ Circle ℤ).ge (circleCochain_mem_oneCocycles ℤ 1)⟩).2

/-- The winding number of a path with equal ends in the circle, read on a real lift. -/
theorem phaseCochain_ofPath_eq_iff (f : C(Z, Circle)) {x y : Z} (Γ : Path x y) (h : f x = f y)
    (φ : C(unitInterval, ℝ)) (hφ : ∀ t, Circle.exp (φ t) = f (Γ t)) (k : ℤ) :
    phaseCochain f (ofPath Γ) = k ↔ φ 1 = φ 0 + k * (2 * π) := by
  let γ : Path (f x) (f x) := (Γ.map f.continuous).cast rfl h
  have h1 : singularSimplexMap 1 f (ofPath Γ) = ofPath γ := ext_toMap fun s => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    rfl
  rw [← Circle.fundamentalGroupEquiv_apply_eq_iff γ φ hφ k, phaseCochain, h1,
    circleCochain_ofPath, smul_eq_mul, mul_one]
  exact Multiplicative.toAdd.eq_symm_apply.symm

/-- The class of a loop has the winding number as its degree. -/
theorem circleHomologyOneEquiv_map_chainClass_ofPath (f : C(Z, Circle)) {x : Z} (Γ : Path x x) :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map f (chainClass (Finsupp.single (ofPath Γ) 1))) =
      phaseCochain f (ofPath Γ) := by
  rw [chainClass_ofPath, ← loopClass_path_map]
  refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (f x) _).trans ?_
  rw [phaseCochain, show singularSimplexMap 1 f (ofPath Γ) = ofPath (Γ.map f.continuous) from
    ext_toMap fun s => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
      rfl, circleCochain_ofPath]
  simp

/-- When the first homology maps onto that of the circle, the winding numbers of the loops at a
point take every value. -/
theorem exists_loop_phaseCochain_eq [PathConnectedSpace Z] {f : C(Z, Circle)}
    (hf : Function.Surjective (integralH1.map f)) (x : Z) (j : ℤ) :
    ∃ Γ : Path x x, phaseCochain f (ofPath Γ) = j := by
  obtain ⟨c, hc⟩ := hf ((Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).symm j)
  obtain ⟨g, hg⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) x c
  induction g using Additive.rec with | ofMul g =>
  induction g using Quotient.inductionOn with | h Γ =>
  refine ⟨Γ, ?_⟩
  rw [← circleHomologyOneEquiv_map_chainClass_ofPath, chainClass_ofPath]
  exact (congrArg _ ((congrArg _ hg).trans hc)).trans (LinearEquiv.apply_symm_apply _ j)

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {u : C(X, Circle)} {n : ℕ}
  {r : C(W, X)} {v : C(W, Circle)} (hv : ∀ w, v w ^ n = u (r w))
  (hW : Function.Bijective fun w => (⟨(r w, v w), hv w⟩ : {q : X × Circle // q.2 ^ n = u q.1}))
include hW

/-- Two points of the root cover over one point with the same root are equal. -/
theorem eq_of_root_eq {x y : W} (hr : r x = r y) (hxy : v x = v y) : x = y :=
  hW.1 (Subtype.ext (Prod.ext hr hxy))

/-- **The projection of the root cover is a covering.** -/
theorem isCoveringMap_rootProjection [T2Space X] [CompactSpace W] [NeZero n] :
    IsCoveringMap r := by
  intro x
  let g : W ≃ₜ {q : X × Circle // u q.1 = q.2 ^ (n : ℤ)} :=
    Continuous.homeoOfEquivCompactToT2 (f := (Equiv.ofBijective _ hW).trans
      (Equiv.subtypeEquivRight fun q => by rw [zpow_natCast, eq_comm]))
      ((r.continuous.prodMk v.continuous).subtype_mk _)
  exact (((BranchedCover.isEvenlyCovered_pullback_fst u.continuous
    ((Circle.isCoveringMap_zpow_natCast (NeZero.pos n)) (u x))).comp_homeomorph g)
      ).to_isEvenlyCovered_preimage

/-- The projection of the root cover is onto. -/
theorem surjective_rootProjection [NeZero n] : Function.Surjective r := fun x => by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = u x := ⟨_, Circle.exp_arg (u x)⟩
  obtain ⟨w, hw⟩ := hW.2 ⟨(x, Circle.exp (θ / n)), by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), hθ]⟩
  exact ⟨w, congrArg (fun q => q.1.1) hw⟩

/-- **The deck map**: multiplication of the root by a primitive root of unity. -/
theorem exists_rootDeck [T2Space X] [CompactSpace W] [NeZero n] :
    ∃ G : W ≃ₜ W, (∀ x, r (G x) = r x) ∧ (∀ x y, r x = r y → ∃ i : ℕ, y = (G ^ i) x) ∧
      G ^ n = 1 ∧ ∀ x i, 0 < i → i < n → (G ^ i) x ≠ x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  let ζ : Circle := Circle.exp (2 * π / n)
  have hζ : ζ ^ n = 1 := by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn, Circle.exp_two_pi]
  let g : W ≃ₜ {q : X × Circle // q.2 ^ n = u q.1} :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hW)
      ((r.continuous.prodMk v.continuous).subtype_mk _)
  let R : {q : X × Circle // q.2 ^ n = u q.1} ≃ₜ {q : X × Circle // q.2 ^ n = u q.1} :=
    ((Homeomorph.refl X).prodCongr (Homeomorph.mulLeft ζ)).subtype fun q => by
      show q.2 ^ n = u q.1 ↔ (ζ * q.2) ^ n = u q.1
      rw [mul_pow, hζ, one_mul]
  let G : W ≃ₜ W := (g.trans R).trans g.symm
  have hg : ∀ x, (g (G x)).1 = (r x, ζ * v x) := fun x => by
    show (g (g.symm (R (g x)))).1 = _
    rw [g.apply_symm_apply]
    rfl
  have hGi : ∀ (i : ℕ) x, r ((G ^ i) x) = r x ∧ v ((G ^ i) x) = ζ ^ i * v x := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', Homeomorph.mul_apply]
      exact ⟨(congrArg Prod.fst (hg _)).trans (ih x).1, (congrArg Prod.snd (hg _)).trans (by
        show ζ * v ((G ^ i) x) = ζ ^ (i + 1) * v x
        rw [(ih x).2, ← mul_assoc, pow_succ'])⟩
  refine ⟨G, fun x => congrArg Prod.fst (hg x), fun x y h => ?_, Homeomorph.ext fun x => ?_,
    fun x i hi hin heq => ?_⟩
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = v y * (v x)⁻¹ := ⟨_, Circle.exp_arg _⟩
    have h1 : Circle.exp (n * θ) = 1 := by
      rw [Circle.exp_natCast_mul, hθ, mul_pow, inv_pow, hv, hv, h, mul_inv_cancel]
    obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 h1
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j (Int.natCast_ne_zero.2 (NeZero.ne n)))
    refine ⟨i, eq_of_root_eq hv hW (((hGi i x).1.trans h).symm) ?_⟩
    have h2 : θ = (j / (n : ℤ) : ℤ) * (2 * π) + i * (2 * π / n) := by
      have h3 : (j : ℝ) = (n : ℝ) * (j / (n : ℤ) : ℤ) + i := by
        have := (Int.mul_ediv_add_emod j n).symm
        rw [hi] at this
        exact_mod_cast this
      field_simp
      rw [mul_comm θ, hj, h3]
      ring
    have h4 : ζ ^ i = v y * (v x)⁻¹ := by
      rw [← hθ, h2, Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul, Circle.exp_natCast_mul]
    rw [(hGi i x).2, h4, inv_mul_cancel_right]
  · refine eq_of_root_eq hv hW (hGi n x).1 ?_
    rw [(hGi n x).2, hζ, one_mul]
    rfl
  · have h1 : ζ ^ i = 1 := by
      have h := (hGi i x).2
      rw [heq] at h
      exact mul_right_cancel (h.symm.trans (one_mul (v x)).symm)
    rw [← Circle.exp_natCast_mul, Circle.exp_eq_one] at h1
    obtain ⟨j, hj⟩ := h1
    have h2 : (i : ℝ) = (j * n : ℤ) := by
      field_simp at hj
      push_cast
      linarith
    have h3 : (i : ℤ) = j * n := by exact_mod_cast h2
    have h4 : (n : ℤ) ∣ i := ⟨j, by rw [h3, mul_comm]⟩
    exact absurd (Nat.le_of_dvd hi (Int.natCast_dvd_natCast.1 h4)) hin.not_ge

omit hW in
include hv in
/-- The winding number below a loop is `n` times that of the root. -/
theorem phaseCochain_map_eq_mul {x : W} (Γ : Path x x) :
    phaseCochain u (ofPath (Γ.map r.continuous)) = n * phaseCochain v (ofPath Γ) := by
  obtain ⟨φ, hφ⟩ := Circle.exists_lift_exp (Γ.map v.continuous)
  refine (phaseCochain_ofPath_eq_iff u _ rfl ⟨fun t => n * φ t, by fun_prop⟩ (fun t => ?_) _).2 ?_
  · show Circle.exp (n * φ t) = u (r (Γ t))
    rw [Circle.exp_natCast_mul, hφ, ← hv]
    rfl
  · show (n : ℝ) * φ 1 = n * φ 0 + _
    rw [(phaseCochain_ofPath_eq_iff v Γ rfl φ hφ _).1 rfl]
    push_cast
    ring

/-- **A path over a loop closes up** when the winding number below is a multiple of `n`. -/
theorem eq_of_phaseCochain_eq_mul [NeZero n] {x y : W} (Γ : Path x y) (h : r x = r y) {j : ℤ}
    (hd : phaseCochain u (ofPath (Γ.map r.continuous)) = n * j) : x = y := by
  obtain ⟨φ, hφ⟩ := Circle.exists_lift_exp (Γ.map v.continuous)
  have h1 := (phaseCochain_ofPath_eq_iff u (Γ.map r.continuous) (congrArg u h)
    ⟨fun t => n * φ t, by fun_prop⟩ (fun t => by
      show Circle.exp (n * φ t) = u (r (Γ t))
      rw [Circle.exp_natCast_mul, hφ, ← hv]
      rfl) _).1 hd
  refine eq_of_root_eq hv hW h ?_
  have h2 : φ 1 = φ 0 + j * (2 * π) := by
    change (n : ℝ) * φ 1 = n * φ 0 + _ at h1
    push_cast at h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℝ) ≠ 0) (by linarith)
  have e0 : Circle.exp (φ 0) = v x := by rw [hφ]; simp
  have e1 : Circle.exp (φ 1) = v y := by rw [hφ]; simp
  rw [← e0, ← e1, h2, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

variable [T2Space X] [CompactSpace W] [PathConnectedSpace X] [NeZero n]

/-- **The root cover is path connected.** -/
theorem pathConnectedSpace_rootCover (hu : Function.Surjective (integralH1.map u)) :
    PathConnectedSpace W := by
  have hr := isCoveringMap_rootProjection hv hW
  obtain ⟨w₀, -⟩ := surjective_rootProjection hv hW (Nonempty.some inferInstance)
  refine ⟨⟨w₀⟩, fun x y => ?_⟩
  obtain ⟨Γ₁, hΓ₁, h₁0⟩ : ∃ Γ : C(unitInterval, W),
      r ∘ Γ = PathConnectedSpace.somePath (r x) (r y) ∧ Γ 0 = x :=
    hr.exists_path_lifts (PathConnectedSpace.somePath (r x) (r y)).toContinuousMap x
      (PathConnectedSpace.somePath (r x) (r y)).source
  let z := Γ₁ 1
  have hz : r z = r y := (congrFun hΓ₁ 1).trans (PathConnectedSpace.somePath (r x) (r y)).target
  refine Joined.trans (⟨⟨Γ₁, h₁0, rfl⟩⟩ : Joined x z) ?_
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = v y * (v z)⁻¹ := ⟨_, Circle.exp_arg _⟩
  have h1 : Circle.exp (n * θ) = 1 := by
    rw [Circle.exp_natCast_mul, hθ, mul_pow, inv_pow, hv, hv, hz, mul_inv_cancel]
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 h1
  obtain ⟨γ, hγ⟩ := exists_loop_phaseCochain_eq hu (r z) j
  obtain ⟨Γ₂, hΓ₂, h₂0⟩ : ∃ Γ : C(unitInterval, W), r ∘ Γ = γ ∧ Γ 0 = z :=
    hr.exists_path_lifts γ.toContinuousMap z γ.source
  refine ⟨⟨Γ₂, h₂0, ?_⟩⟩
  have h2 : r (Γ₂ 1) = r y := ((congrFun hΓ₂ 1).trans γ.target).trans hz
  refine eq_of_root_eq hv hW h2 ?_
  obtain ⟨φ, hφ⟩ := Circle.exists_lift_exp
    ((⟨Γ₂, h₂0, rfl⟩ : Path z (Γ₂ 1)).map v.continuous)
  have h3 := (phaseCochain_ofPath_eq_iff u γ rfl ⟨fun t => n * φ t, by fun_prop⟩ (fun t => by
    show Circle.exp (n * φ t) = u (γ t)
    rw [Circle.exp_natCast_mul, hφ, ← congrFun hΓ₂ t]
    exact hv _) _).1 hγ
  change (n : ℝ) * φ 1 = n * φ 0 + _ at h3
  have h4 : φ 1 = φ 0 + θ :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℝ) ≠ 0) (by rw [mul_add, hj]; exact h3)
  calc v (Γ₂ 1) = Circle.exp (φ 1) := (hφ 1).symm
    _ = v z * (v y * (v z)⁻¹) := by
      rw [h4, Circle.exp_add, hφ, hθ]
      exact congrArg (· * _) (congrArg v h₂0)
    _ = v y := by rw [mul_comm, inv_mul_cancel_right]

/-- The winding numbers of the loops of the root cover at a point take every value. -/
theorem exists_loop_phaseCochain_root_eq (hu : Function.Surjective (integralH1.map u)) (x : W)
    (j : ℤ) : ∃ Γ : Path x x, phaseCochain v (ofPath Γ) = j := by
  have hr := isCoveringMap_rootProjection hv hW
  obtain ⟨γ, hγ⟩ := exists_loop_phaseCochain_eq hu (r x) (n * j)
  obtain ⟨Γ₂, hΓ₂, h₂0⟩ : ∃ Γ : C(unitInterval, W), r ∘ Γ = γ ∧ Γ 0 = x :=
    hr.exists_path_lifts γ.toContinuousMap x γ.source
  let Γ : Path x (Γ₂ 1) := ⟨Γ₂, h₂0, rfl⟩
  have he : ofPath (Γ.map r.continuous) = ofPath γ := ext_toMap fun s => by
    rw [toMap_ofPath, toMap_ofPath]
    exact congrFun hΓ₂ _
  have hxy := eq_of_phaseCochain_eq_mul hv hW Γ ((congrFun hΓ₂ 1).trans γ.target).symm
    ((congrArg (phaseCochain u) he).trans hγ)
  refine ⟨Γ.cast rfl hxy, ?_⟩
  have h := phaseCochain_map_eq_mul hv (Γ.cast rfl hxy)
  rw [show ofPath ((Γ.cast rfl hxy).map r.continuous) = ofPath γ from he, hγ] at h
  exact (mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) h).symm

end Knot.CassonGordon
