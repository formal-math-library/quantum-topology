/-
Semilinear maps between integrable modules of quantum `sl₂` and the shifts along strings.
-/
import Canon.Lemmas.Crystal.StringLattice

/-!
# Kashiwara's operators and semilinear maps

A linear map between integrable modules of quantum `sl₂` that commutes with `E`, `F` and `T`
commutes with Kashiwara's operators (`Crystal.IsSl2.map_stringShift`).  The same holds for a map
that is semilinear for a ring map `σ` of the field inverting the parameter `v`, such as the bar
involution `q ↦ q⁻¹` of `ℚ(q)`, when it commutes with `E` and `F` and exchanges `T` with the
inverse of `T`: the quantum factorials are fixed by `σ`, and an eigenvector of `T` for `v ^ m` is
sent to an eigenvector for `v ^ m`.

## Main results

* `Crystal.map_mem_stringHead_of_semilinear`: such a map sends heads of strings to heads of
  strings.
* `Crystal.map_dividedPowerInt_of_semilinear`: it commutes with the divided powers of `F`.
* `Crystal.IsSl2.map_stringShift_of_semilinear`: it commutes with the shifts along the strings,
  in particular with `ẽ` and `f̃`.
* `Crystal.IsSl2.inv`: an integrable module at the parameter `v` is one at `v⁻¹`, for the inverse
  of `T`.
-/

namespace Crystal

open QuantumGroup

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {v : Kˣ} {σ : K →+* K}

/-- A semilinear map, for a ring map inverting `v`, that commutes with `E` and exchanges `T`
with the inverse of `T` (in the form `T' ∘ φ ∘ T = φ`) maps heads of strings to heads of
strings. -/
theorem map_mem_stringHead_of_semilinear (hσ : Units.map (σ : K →* K) v = v⁻¹)
    {E T : Module.End K V} {E' T' : Module.End K V'} (φ : V →ₛₗ[σ] V')
    (hE : ∀ x, φ (E x) = E' (φ x)) (hT : ∀ x, T' (φ (T x)) = φ x) {n : ℕ} {u : V}
    (hu : u ∈ stringHead v E T n) : φ u ∈ stringHead v E' T' n := by
  have hσv : σ (v : K) = (v : K)⁻¹ := by
    have h := congrArg Units.val hσ
    rwa [Units.coe_map, Units.val_inv_eq_inv_val] at h
  have hle : stringHead v E T n ≤ (stringHead v E' T' n).comap φ := by
    refine iSup_le fun m => iSup_le fun hm => ?_
    rintro x ⟨hx1, hx2⟩
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ⟨?_, ?_⟩)
    · change E' (φ x) = 0
      rw [← hE, show E x = 0 from hx1, map_zero]
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx2 ⊢
      have h1 := hT x
      rw [hx2, map_smulₛₗ, map_smul, map_pow, hσv] at h1
      have h2 : T' (φ x) = ((v : K) ^ m) • (((v : K)⁻¹ ^ m) • T' (φ x)) := by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ v.ne_zero, one_pow, one_smul]
      rw [h2, h1]
  exact hle hu

/-- A semilinear map, for a ring map inverting `v`, that commutes with `F` commutes with the
divided powers of `F`: the quantum factorials of `v` are fixed by the ring map. -/
theorem map_dividedPowerInt_of_semilinear (hσ : Units.map (σ : K →* K) v = v⁻¹)
    {F : Module.End K V} {F' : Module.End K V'} (φ : V →ₛₗ[σ] V')
    (hF : ∀ x, φ (F x) = F' (φ x)) (m : ℤ) (x : V) :
    φ (dividedPowerInt v F m x) = dividedPowerInt v F' m (φ x) := by
  have hpow : ∀ (k : ℕ) (y : V), φ ((F ^ k) y) = (F' ^ k) (φ y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ, Module.End.mul_apply, ih, hF, pow_succ,
        Module.End.mul_apply]
  unfold dividedPowerInt
  split_ifs
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, hpow, map_inv₀, map_qFactorial,
      hσ, qFactorial_inv]
  · simp

/-- A semilinear map between integrable modules of quantum `sl₂`, for a ring map inverting the
parameter, that commutes with `E` and `F` and exchanges `T` with the inverse of `T` commutes with
the shifts along the strings, in particular with `ẽ` and `f̃`. -/
theorem IsSl2.map_stringShift_of_semilinear (hσ : Units.map (σ : K →* K) v = v⁻¹)
    {E F T : Module.End K V} {E' F' T' : Module.End K V'} (h : IsSl2 v E F T)
    (h' : IsSl2 v E' F' T') (φ : V →ₛₗ[σ] V') (hE : ∀ x, φ (E x) = E' (φ x))
    (hF : ∀ x, φ (F x) = F' (φ x)) (hT : ∀ x, T' (φ (T x)) = φ x) (d : ℤ) (x : V) :
    φ (stringShift v (stringHead v E T) F d x) =
      stringShift v (stringHead v E' T') F' d (φ x) := by
  refine string_induction v (stringHead v E T) F h.bijective.2
    (P := fun x => φ (stringShift v (stringHead v E T) F d x) =
      stringShift v (stringHead v E' T') F' d (φ x)) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro n u hu
    rw [stringShift_apply v _ F h.bijective d n hu, map_dividedPowerInt_of_semilinear hσ φ hF,
      map_dividedPowerInt_of_semilinear hσ φ hF,
      stringShift_apply v _ F' h'.bijective d n
        (map_mem_stringHead_of_semilinear hσ φ hE hT hu)]

/-- If `T' ∘ T = 1` and `x` is an eigenvector of `T` for a unit `c`, then `x` is an eigenvector
of `T'` for `c⁻¹`. -/
theorem apply_eq_inv_smul_of_apply_eq {T T' : Module.End K V} (hl : ∀ y, T' (T y) = y) {c : Kˣ}
    {x : V} (hx : T x = (c : K) • x) : T' x = ((c⁻¹ : Kˣ) : K) • x := by
  have h := congrArg T' hx
  rw [hl, map_smul] at h
  calc T' x = ((c⁻¹ : Kˣ) : K) • ((c : K) • T' x) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = ((c⁻¹ : Kˣ) : K) • x := by rw [← h]

/-- An integrable module of quantum `sl₂` at the parameter `v`, with operators `E`, `F`, `T`, is
one at the parameter `v⁻¹` with the operators `E`, `F` and the inverse of `T`. -/
theorem IsSl2.inv {E F T T' : Module.End K V} (h : IsSl2 v E F T) (hl : ∀ y, T' (T y) = y)
    (hr : ∀ y, T (T' y) = y) : IsSl2 v⁻¹ E F T' := by
  have key : ∀ (m : ℤ) (x : V), T' x = ((v⁻¹ ^ m : Kˣ) : K) • x →
      T x = ((v ^ m : Kˣ) : K) • x := by
    intro m x hx
    have h1 := apply_eq_inv_smul_of_apply_eq hr hx
    rwa [inv_zpow, inv_inv] at h1
  have key' : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T' x = ((v⁻¹ ^ m : Kˣ) : K) • x := by
    intro m x hx
    have h1 := apply_eq_inv_smul_of_apply_eq hl hx
    rwa [← inv_zpow] at h1
  refine ⟨?_, ?_, ?_, ?_, h.nilpotent_raise, h.nilpotent_lower, ?_⟩
  · intro m hm hv
    rw [inv_zpow, inv_eq_one] at hv
    exact h.not_root m hm hv
  · intro m x hx
    exact key' _ _ (h.weight_raise m x (key m x hx))
  · intro m x hx
    exact key' _ _ (h.weight_lower m x (key m x hx))
  · intro m x hx
    rw [qInt_inv]
    exact h.comm m x (key m x hx)
  · rw [eq_top_iff, ← h.span_weight]
    refine iSup_le fun m => le_iSup_of_le m fun x hx => ?_
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    exact key' m x hx

end Crystal
