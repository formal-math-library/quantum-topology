import Canon.Lemmas.Braid.ClosedBraid.Link

/-!
# Links swept by families of strands

The links of `Canon.Lemmas.Braid.ClosedBraid.Link` wind around the vertical axis and are given in
cylindrical coordinates. Here the strands are arbitrary curves in a normed space: the strand `k`
is at the parameter `θ` at the point `P k θ`, and a full turn of the parameter carries every
strand to the strand of its image under a permutation `ρ` of the slots. If the strands are
immersed and meet only as the permutation prescribes, they close up to a link with one component
for each cycle of `ρ`, and a smooth family of such families of strands gives an isotopy of their
links.

## Main definitions and results

* `Braid.ClosedBraid.sweptLink`: the link swept by a family of strands, its components taken
  through given base slots that meet every cycle of `ρ` once.
* `Braid.ClosedBraid.isotopic_of_sweptCurves`: a smooth family of families of strands with the
  same permutation gives an isotopy of the links they sweep.
* `Braid.ClosedBraid.exists_sweptLink`, `Braid.ClosedBraid.isotopic_of_sweptFamily`: the same two
  statements for strands in `ℝ³` given by their three coordinates.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family of strands in which a full turn of the parameter carries every strand to the strand
of its image under a permutation `ρ` is carried by `j` full turns to the strands of the images
under `ρ ^ j`. -/
theorem swept_add_nat_mul_two_pi {X : Type*} (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → X)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) (j : ℕ) (k : Fin n) (θ : ℝ) :
    P k (θ + j * (2 * Real.pi)) = P ((ρ ^ j) k) θ := by
  induction j generalizing k θ with
  | zero => simp
  | succ j ih =>
    have : θ + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + j * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [this, hρ, ih, pow_succ, Equiv.Perm.mul_apply]

/-- The strand of the slot `k`, followed for as many turns as the period of `k` under the
permutation of the slots, is a closed curve. -/
theorem periodic_sweptCurve {X : Type*} (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → X)
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ) (k : Fin n) :
    Function.Periodic (fun t : ℝ => P k (Function.minimalPeriod ρ k * t)) (2 * Real.pi) := by
  intro t
  have h1 : (Function.minimalPeriod ρ k : ℝ) * (t + 2 * Real.pi) =
      Function.minimalPeriod ρ k * t + (Function.minimalPeriod ρ k : ℕ) * (2 * Real.pi) := by
    ring
  simp only
  rw [h1, swept_add_nat_mul_two_pi ρ P hρ, pow_minimalPeriod_apply]

/-- An immersed strand, followed for as many turns as the period of its slot, is an immersed
curve. -/
theorem deriv_sweptCurve_ne_zero (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → F) (k : Fin n)
    (himm : ∀ θ, deriv (P k) θ ≠ 0) (t : ℝ) :
    deriv (fun t : ℝ => P k (Function.minimalPeriod ρ k * t)) t ≠ 0 := by
  rw [deriv_comp_mul_left]
  exact smul_ne_zero (Nat.cast_ne_zero.2 (minimalPeriod_pos ρ k).ne') (himm _)

/-- If the strands of a family meet only as the permutation of the slots prescribes, the closed
curves of the strands through base slots that meet every cycle once are pairwise disjoint, and
each of them passes only once through each of its points. -/
theorem sweptCurve_eq_imp {X : Type*} (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → X)
    (hinj : ∀ k l θ θ', P k θ = P l θ' → ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (ρ ^ j) k = l)
    {m : ℕ} {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    {c c' : Fin m} {s t : ℝ}
    (h : P (f c) (Function.minimalPeriod ρ (f c) * s) =
      P (f c') (Function.minimalPeriod ρ (f c') * t)) :
    c = c' ∧ ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
  obtain ⟨q, hθ, hk⟩ := hinj _ _ _ _ h
  have hc : c = c' := eq_of_sameCycle_base hf ⟨q, hk⟩
  subst hc
  refine ⟨rfl, ?_⟩
  obtain ⟨j, rfl⟩ := minimalPeriod_dvd_of_zpow_apply ρ (f c) hk
  refine ⟨j, ?_⟩
  have hd : (0 : ℝ) < Function.minimalPeriod ρ (f c) := by
    exact_mod_cast minimalPeriod_pos ρ (f c)
  have : (Function.minimalPeriod ρ (f c) : ℝ) * (s - t) =
      Function.minimalPeriod ρ (f c) * (j * (2 * Real.pi)) := by
    push_cast at hθ
    linarith
  exact mul_left_cancel₀ hd.ne' this

/-- The link swept by a family of `n` strands. The strand `k` is at the parameter `θ` at the
point `P k θ`; a full turn of the parameter carries every strand to the strand of its image
under the permutation `ρ`, the strands are immersed, and two strands pass through the same point
only at parameters that differ by full turns which carry the slot of the one to the slot of the
other. The component `c` of the link is the closed curve of the strand through the base slot
`f c`, the base slots meeting every cycle of `ρ` once. -/
noncomputable def sweptLink (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → F) {m : ℕ}
    (f : Fin m → Fin n) (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hinj : ∀ k l θ θ', P k θ = P l θ' → ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (ρ ^ j) k = l)
    (himm : ∀ k θ, deriv (P k) θ ≠ 0) : Knot.Link 𝓘(ℝ, F) F m :=
  Knot.Link.ofContDiff (fun c t => P (f c) (Function.minimalPeriod ρ (f c) * t))
    (fun c => (hP (f c)).comp (contDiff_const.mul contDiff_id))
    (fun c => periodic_sweptCurve ρ P hρ (f c))
    (fun c t => deriv_sweptCurve_ne_zero ρ P (f c) (himm (f c)) t)
    (fun _ _ _ _ h => sweptCurve_eq_imp ρ P hinj hf h)

/-- **Isotopy of links swept by strands.** Let `P u` be a family of families of strands that
depends smoothly on the parameter `u` and on the parameter of the strands. Suppose that for every
`u` in `[0, 1]` a full turn carries every strand to the strand of its image under the fixed
permutation `ρ`, the strands are immersed, and two strands pass through the same point only at
parameters that differ by full turns which carry the slot of the one to the slot of the other.
Then the link swept by the strands of `P 0` is isotopic to the link swept by the strands of
`P 1`, the components being taken through the same base slots. -/
theorem isotopic_of_sweptCurves (ρ : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (P : ℝ → Fin n → ℝ → F)
    (hP : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 k p.2)
    (hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, P u k (θ + 2 * Real.pi) = P u (ρ k) θ)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k l θ θ', P u k θ = P u l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (ρ ^ j) k = l)
    (himm : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, deriv (P u k) θ ≠ 0) (L L' : Knot.Link 𝓘(ℝ, F) F m)
    (hL : ∀ c t, L c t = P 0 (f c) (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = P 1 (f c) (Function.minimalPeriod ρ (f c) * t)) :
    L.IsotopicB L' := by
  refine Knot.Link.isotopic_of_curveFamily L L'
    (fun u c t => P u (f c) (Function.minimalPeriod ρ (f c) * t)) ?_ ?_ ?_ ?_
    (fun c t => (hL c t).symm) (fun c t => (hL' c t).symm)
  · intro c
    exact (hP (f c)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  · intro u hu c
    exact periodic_sweptCurve ρ (P u) (hρ u hu) (f c)
  · intro u hu c t
    exact deriv_sweptCurve_ne_zero ρ (P u) (f c) (himm u hu (f c)) t
  · intro u hu c c' s t h
    exact sweptCurve_eq_imp ρ (P u) (hinj u hu) hf h

/-! ### Strands in `ℝ³` given by their coordinates -/

/-- A curve in `ℝ³` with smooth coordinates is immersed wherever one of its coordinates has
nonzero derivative. -/
theorem deriv_mk3_ne_zero {x y z : ℝ → ℝ} {θ : ℝ} (hx : DifferentiableAt ℝ x θ)
    (hy : DifferentiableAt ℝ y θ) (hz : DifferentiableAt ℝ z θ)
    (h : deriv x θ ≠ 0 ∨ deriv y θ ≠ 0 ∨ deriv z θ ≠ 0) :
    deriv (fun θ : ℝ => (!₂[x θ, y θ, z θ] : EuclideanSpace ℝ (Fin 3))) θ ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (fun θ : ℝ => (!₂[x θ, y θ, z θ] : EuclideanSpace ℝ (Fin 3))) θ := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hcoord : ∀ i : Fin 3, deriv (fun θ : ℝ =>
      (!₂[x θ, y θ, z θ] : EuclideanSpace ℝ (Fin 3)) i) θ = 0 := by
    intro i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt θ
      hd.hasDerivAt
    rw [h0] at h1
    exact h1.deriv.trans (map_zero _)
  rcases h with h | h | h
  · exact h (hcoord 0)
  · exact h (hcoord 1)
  · exact h (hcoord 2)

/-- **The link swept by strands in `ℝ³`.** Let the strand `k` be at the parameter `θ` at the
point with the coordinates `X k θ`, `Y k θ`, `Z k θ`. If a full turn of the parameter carries
every strand to the strand of its image under the permutation `ρ`, the strands are immersed, and
two strands pass through the same point only at parameters that differ by full turns which carry
the slot of the one to the slot of the other, then the closed curves of the strands through base
slots that meet every cycle of `ρ` once are the components of a link. -/
theorem exists_sweptLink (ρ : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (X Y Z : Fin n → ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hY : ∀ k, ContDiff ℝ ∞ (Y k)) (hZ : ∀ k, ContDiff ℝ ∞ (Z k))
    (hρ : ∀ k θ, X k (θ + 2 * Real.pi) = X (ρ k) θ ∧ Y k (θ + 2 * Real.pi) = Y (ρ k) θ ∧
      Z k (θ + 2 * Real.pi) = Z (ρ k) θ)
    (hinj : ∀ k l θ θ', X k θ = X l θ' → Y k θ = Y l θ' → Z k θ = Z l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (ρ ^ j) k = l)
    (himm : ∀ k θ, deriv (X k) θ ≠ 0 ∨ deriv (Y k) θ ≠ 0 ∨ deriv (Z k) θ ≠ 0) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m, ∀ c t,
      L c t = !₂[X (f c) (Function.minimalPeriod ρ (f c) * t),
        Y (f c) (Function.minimalPeriod ρ (f c) * t),
        Z (f c) (Function.minimalPeriod ρ (f c) * t)] := by
  refine ⟨sweptLink ρ (fun k θ => !₂[X k θ, Y k θ, Z k θ]) f hf ?_ ?_ ?_ ?_, fun c t => rfl⟩
  · intro k
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hX k
    · exact hY k
    · exact hZ k
  · intro k θ
    rw [(hρ k θ).1, (hρ k θ).2.1, (hρ k θ).2.2]
  · intro k l θ θ' h
    have hc := fun i : Fin 3 => congrFun (congrArg (WithLp.ofLp (p := 2)) h) i
    exact hinj k l θ θ' (hc 0) (hc 1) (hc 2)
  · intro k θ
    exact deriv_mk3_ne_zero ((hX k).differentiable (by simp) θ) ((hY k).differentiable (by simp) θ)
      ((hZ k).differentiable (by simp) θ) (himm k θ)

/-- **Isotopy of links swept by strands in `ℝ³`.** Let the strand `k` of the member `u` of a
family be at the parameter `θ` at the point with the coordinates `X u k θ`, `Y u k θ`, `Z u k θ`,
smooth in `u` and `θ`. Suppose that for every `u` in `[0, 1]` a full turn carries every strand
to the strand of its image under the fixed permutation `ρ`, the strands are immersed, and two
strands pass through the same point only at parameters that differ by full turns which carry the
slot of the one to the slot of the other. Then the link swept by the strands at `u = 0` is
isotopic to the link swept by the strands at `u = 1`, the components being taken through the
same base slots. -/
theorem isotopic_of_sweptFamily (ρ : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (X Y Z : ℝ → Fin n → ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 k p.2)
    (hY : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 k p.2)
    (hZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 k p.2)
    (hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, X u k (θ + 2 * Real.pi) = X u (ρ k) θ ∧
      Y u k (θ + 2 * Real.pi) = Y u (ρ k) θ ∧ Z u k (θ + 2 * Real.pi) = Z u (ρ k) θ)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k l θ θ', X u k θ = X u l θ' → Y u k θ = Y u l θ' →
      Z u k θ = Z u l θ' → ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (ρ ^ j) k = l)
    (himm : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ,
      deriv (X u k) θ ≠ 0 ∨ deriv (Y u k) θ ≠ 0 ∨ deriv (Z u k) θ ≠ 0)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = !₂[X 0 (f c) (Function.minimalPeriod ρ (f c) * t),
      Y 0 (f c) (Function.minimalPeriod ρ (f c) * t),
      Z 0 (f c) (Function.minimalPeriod ρ (f c) * t)])
    (hL' : ∀ c t, L' c t = !₂[X 1 (f c) (Function.minimalPeriod ρ (f c) * t),
      Y 1 (f c) (Function.minimalPeriod ρ (f c) * t),
      Z 1 (f c) (Function.minimalPeriod ρ (f c) * t)]) :
    L.IsotopicB L' := by
  have hcurve : ∀ (W : ℝ → Fin n → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 k p.2) →
      ∀ u k θ, DifferentiableAt ℝ (W u k) θ := fun W hW u k θ =>
    (((hW k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) θ
  refine isotopic_of_sweptCurves ρ f hf (fun u k θ => !₂[X u k θ, Y u k θ, Z u k θ]) ?_ ?_ ?_ ?_
    L L' hL hL'
  · intro k
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hX k
    · exact hY k
    · exact hZ k
  · intro u hu k θ
    rw [(hρ u hu k θ).1, (hρ u hu k θ).2.1, (hρ u hu k θ).2.2]
  · intro u hu k l θ θ' h
    have hc := fun i : Fin 3 => congrFun (congrArg (WithLp.ofLp (p := 2)) h) i
    exact hinj u hu k l θ θ' (hc 0) (hc 1) (hc 2)
  · intro u hu k θ
    exact deriv_mk3_ne_zero (hcurve X hX u k θ) (hcurve Y hY u k θ) (hcurve Z hZ u k θ)
      (himm u hu k θ)

end ClosedBraid

end Braid
