import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic

namespace Minkowski

namespace FurtherChecks3

open Matrix

variable {n : ℕ}

/-- The Minkowski pairing in coordinates: `⟨v, w⟩ = ∑ᵢ vᵢ εᵢ wᵢ` with `ε₀ = 1`, `εᵢ = -1`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem pairing_apply (v w : Space n) :
    pairing n v w = ∑ i, v i * ((if (i : ℕ) = 0 then 1 else -1) * w i) := by
  simp only [pairing, Matrix.toLinearMap₂'_apply', dotProduct, mulVec_diagonal]

/-- The Minkowski pairing is symmetric.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem pairing_comm (v w : Space n) : pairing n v w = pairing n w v := by
  rw [pairing_apply, pairing_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Polarisation: `2 ⟨x, y⟩ = q(x) + q(y) - q(x - y)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem two_mul_pairing (x y : Space n) :
    2 * pairing n x y = form n x + form n y - form n (x - y) := by
  simp only [form, LinearMap.BilinMap.toQuadraticMap_apply, map_sub, LinearMap.sub_apply]
  rw [pairing_comm y x]
  ring

/-- The Minkowski pairing is nondegenerate.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem eq_zero_of_pairing_eq_zero {v : Space n} (h : ∀ w, pairing n v w = 0) : v = 0 := by
  funext i
  have hi := h (Pi.single i 1)
  rw [pairing_apply, Finset.sum_eq_single i] at hi
  · rw [Pi.single_eq_same, mul_one] at hi
    have hε : (if (i : ℕ) = 0 then (1 : ℝ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact (mul_eq_zero.mp hi).resolve_right hε
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

/-- The action of `I_{1,n-1}` on `M^n` is faithful.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem isometryGroup_eq_of_smul_eq {g g' : IsometryGroup n} (h : ∀ x : Space n, g • x = g' • x) :
    g = g' := by
  have hs : ∀ (k : IsometryGroup n) (x : Space n),
      k • x = ((k.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + k.left.toAdd :=
    fun _ _ => rfl
  have hl : g.left = g'.left := by
    have h0 := h 0
    rw [hs, hs, mulVec_zero, mulVec_zero, zero_add, zero_add] at h0
    exact Multiplicative.toAdd.injective h0
  have hr : ((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ((g'.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have hx := h x
    rw [hs, hs, hl] at hx
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact add_right_cancel hx
  exact SemidirectProduct.ext hl (Subtype.ext (Units.ext hr))

/-- A surjection of `M^n` preserving the Minkowski interval is affine: `f x = L x + f 0` with `L`
linear, invertible and preserving the Minkowski form; so it is the action of an element of
`I_{1,n-1}`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem exists_smul_eq_of_isometry (f : Space n → Space n) (hs : Function.Surjective f)
    (hq : ∀ x y, form n (f x - f y) = form n (x - y)) :
    ∃ g : IsometryGroup n, ∀ x, g • x = f x := by
  obtain ⟨L, hLdef⟩ : ∃ L : Space n → Space n, ∀ x, L x = f x - f 0 := ⟨_, fun _ => rfl⟩
  have hLsurj : Function.Surjective L := fun w => by
    obtain ⟨z, hz⟩ := hs (w + f 0)
    exact ⟨z, by rw [hLdef, hz, add_sub_cancel_right]⟩
  have hLq : ∀ x, form n (L x) = form n x := fun x => by
    rw [hLdef, hq, sub_zero]
  have hLd : ∀ x y, form n (L x - L y) = form n (x - y) := fun x y => by
    rw [hLdef, hLdef, sub_sub_sub_cancel_right]
    exact hq x y
  have hLp : ∀ x y, pairing n (L x) (L y) = pairing n x y := fun x y => by
    have h1 := two_mul_pairing (L x) (L y)
    rw [hLq, hLq, hLd, ← two_mul_pairing x y] at h1
    linarith
  have hLadd : ∀ x y, L (x + y) = L x + L y := fun x y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_pairing_eq_zero fun w => ?_
    obtain ⟨z, rfl⟩ := hLsurj w
    rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hLp, hLp, hLp, map_add,
      LinearMap.add_apply, sub_self]
  have hLsmul : ∀ (c : ℝ) x, L (c • x) = c • L x := fun c x => by
    rw [← sub_eq_zero]
    refine eq_zero_of_pairing_eq_zero fun w => ?_
    obtain ⟨z, rfl⟩ := hLsurj w
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hLp, hLp, map_smul,
      LinearMap.smul_apply, sub_self]
  let Lin : Space n →ₗ[ℝ] Space n :=
    { toFun := L
      map_add' := hLadd
      map_smul' := hLsmul }
  have hLinj : Function.Injective Lin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : L x = 0 := hx
    refine eq_zero_of_pairing_eq_zero fun y => ?_
    rw [← hLp x y, hx', map_zero, LinearMap.zero_apply]
  let e : Space n ≃ₗ[ℝ] Space n := LinearEquiv.ofBijective Lin ⟨hLinj, hLsurj⟩
  let A : GL (Fin n) ℝ :=
    { val := LinearMap.toMatrix' e.toLinearMap
      inv := LinearMap.toMatrix' e.symm.toLinearMap
      val_inv := by rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
      inv_val := by rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id] }
  have hA : ∀ v, (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = L v := fun v =>
    LinearMap.toMatrix'_mulVec _ v
  have hAmem : A ∈ lorentzGroup n := fun v => by
    rw [hA]
    exact hLq v
  refine ⟨⟨Multiplicative.ofAdd (f 0), ⟨A, hAmem⟩⟩, fun x => ?_⟩
  change (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + f 0 = f x
  rw [hA, hLdef, sub_add_cancel]

/-- The action of an element of `I_{1,n-1}` preserves the Minkowski interval.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem form_smul_sub_smul (g : IsometryGroup n) (x y : Space n) :
    form n (g • x - g • y) = form n (x - y) := by
  change form n ((((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + g.left.toAdd) -
      (((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y + g.left.toAdd)) =
    form n (x - y)
  rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  exact g.right.2 (x - y)

end FurtherChecks3

/-- The isometry group `I_{1,n-1}` of Minkowski spacetime `M^n` is the group of its isometries:
a map `f : M^n → M^n` is a surjection preserving the Minkowski interval, `q(f x - f y) = q(x - y)`,
if and only if it is the affine action `x ↦ A x + b` of exactly one `(b, A) ∈ I_{1,n-1}`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem isometryGroup_bridge (n : ℕ) (f : Space n → Space n) :
    (Function.Surjective f ∧ ∀ x y, form n (f x - f y) = form n (x - y)) ↔
      ∃! g : IsometryGroup n, ∀ x, g • x = f x := by
  constructor
  · rintro ⟨hs, hq⟩
    obtain ⟨g, hg⟩ := FurtherChecks3.exists_smul_eq_of_isometry f hs hq
    exact ⟨g, hg, fun g' hg' =>
      FurtherChecks3.isometryGroup_eq_of_smul_eq fun x => (hg' x).trans (hg x).symm⟩
  · rintro ⟨g, hg, -⟩
    refine ⟨fun y => ⟨g⁻¹ • y, by rw [← hg, smul_inv_smul]⟩, fun x y => ?_⟩
    rw [← hg, ← hg]
    exact FurtherChecks3.form_smul_sub_smul g x y

end Minkowski
