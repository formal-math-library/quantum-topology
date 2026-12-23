import Canon.Algebra.QuadraticForm.MetricGroup
import Canon.Lemmas.MetricGroup.Examples
import Canon.Algebra.QuadraticForm.GaussSum.Widening.CheckStableEquivWittEquiv
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Tests for quadratic forms on abelian groups and metric groups

Examples over `ℂˣ`: the hyperbolic plane `(-1)^{xy}` on `(ℤ/2)²`, the semion `i^{x²}` on `ℤ/2`
and the degenerate sign form `(-1)^x` on `ℤ/2`.
-/

namespace MetricGroupSanity

open MetricGroupExamples QuadraticMap

universe u v

/-! ### Quadratic forms written multiplicatively -/

/-- The quadratic map built from `q` has the values of `q`. -/
theorem ofMul_apply {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M] (q : G → M)
    (hneg : ∀ g, q (-g) = q g)
    (hb : ∀ g₁ g₂ h, q (g₁ + g₂ + h) / (q (g₁ + g₂) * q h) =
      q (g₁ + h) / (q g₁ * q h) * (q (g₂ + h) / (q g₂ * q h))) (g : G) :
    QuadraticMap.ofMul q hneg hb g = Additive.ofMul (q g) :=
  rfl

/-- The polar form of the quadratic map built from `q` is the associated bimultiplicative form
`b (g, h) = q (g + h) / (q g * q h)`. -/
theorem ofMul_polar {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M] (q : G → M)
    (hneg : ∀ g, q (-g) = q g)
    (hb : ∀ g₁ g₂ h, q (g₁ + g₂ + h) / (q (g₁ + g₂) * q h) =
      q (g₁ + h) / (q g₁ * q h) * (q (g₂ + h) / (q g₂ * q h))) (g h : G) :
    polar (QuadraticMap.ofMul q hneg hb) g h = Additive.ofMul (q (g + h) / (q g * q h)) := by
  show Additive.ofMul (q (g + h)) - Additive.ofMul (q g) - Additive.ofMul (q h) = _
  rw [ofMul_div, ofMul_mul, sub_sub]

/-- A quadratic form satisfies `q (n g) = q g ^ (n²)`. -/
theorem ofMul_zsmul {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M] (q : G → M)
    (hneg : ∀ g, q (-g) = q g)
    (hb : ∀ g₁ g₂ h, q (g₁ + g₂ + h) / (q (g₁ + g₂) * q h) =
      q (g₁ + h) / (q g₁ * q h) * (q (g₂ + h) / (q g₂ * q h))) (n : ℤ) (g : G) :
    q (n • g) = q g ^ (n * n) := by
  have h := QuadraticMap.map_smul (QuadraticMap.ofMul q hneg hb) n g
  exact Additive.ofMul.injective (h.trans (ofMul_zpow _ _).symm)

/-- Every `ℤ`-quadratic map to `Additive M` arises from a map `q` with the two laws of a quadratic
form: `q (-g) = q g`, and `q (g + h) / (q g * q h)` multiplicative in `g`. -/
theorem exists_ofMul_eq {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) :
    ∃ (q : G → M) (hneg : ∀ g, q (-g) = q g)
      (hb : ∀ g₁ g₂ h, q (g₁ + g₂ + h) / (q (g₁ + g₂) * q h) =
        q (g₁ + h) / (q g₁ * q h) * (q (g₂ + h) / (q g₂ * q h))),
      QuadraticMap.ofMul q hneg hb = Q := by
  refine ⟨fun g => Additive.toMul (Q g), fun g => congrArg _ (QuadraticMap.map_neg Q g),
    fun g₁ g₂ h => ?_, QuadraticMap.ext fun g => rfl⟩
  have key := QuadraticMap.polar_add_left Q g₁ g₂ h
  simp only [polar, sub_sub] at key
  exact congrArg Additive.toMul key

/-- The hyperbolic plane `(x, y) ↦ (-1)^{xy}` on `(ℤ/2)²`. -/
def hypForm : QuadraticMap ℤ (ZMod 2 × ZMod 2) (Additive ℂˣ) :=
  QuadraticMap.ofMul hypFun hypFun_neg hypFun_bimul

/-- The semion `x ↦ i^{x²}` on `ℤ/2`. -/
def semForm : QuadraticMap ℤ (ZMod 2) (Additive ℂˣ) :=
  QuadraticMap.ofMul semFun semFun_neg semFun_bimul

/-- The sign form `x ↦ (-1)^x` on `ℤ/2`. -/
def sgnForm : QuadraticMap ℤ (ZMod 2) (Additive ℂˣ) :=
  QuadraticMap.ofMul sgnFun sgnFun_neg sgnFun_bimul

/-- The hyperbolic plane is `-1` at `(1, 1)` and `1` at the other three points. -/
theorem hypForm_apply (x : ZMod 2 × ZMod 2) :
    hypForm x = Additive.ofMul (if x.1 = 1 ∧ x.2 = 1 then -1 else 1) :=
  congrArg Additive.ofMul (hypFun_apply x)

/-- The semion takes the value `i` at `1`. -/
theorem semForm_one : ((Additive.toMul (semForm 1) : ℂˣ) : ℂ) = Complex.I :=
  semFun_one

/-- The polar form of the semion at `(1, 1)` is `-1`: `q (1 + 1) / (q 1 * q 1) = 1 / i²`. -/
theorem semForm_polar_one_one : polar semForm 1 1 = Additive.ofMul (-1) := by
  rw [semForm, ofMul_polar]
  refine congrArg Additive.ofMul (Units.ext ?_)
  have h0 : semFun (1 + 1) = 1 := by
    rw [show (1 + 1 : ZMod 2) = 0 from by decide]
    exact map_one _
  rw [h0, Units.val_div_eq_div_val, Units.val_mul, semFun_one, Complex.I_mul_I]
  norm_num

/-- The semion is not of the form `g ↦ β (g, g)` for a biadditive `β`: such a value at `1` would
be killed by `2`, while `i² = -1 ≠ 1`. -/
theorem semForm_ne_diagonal :
    ¬ ∃ β : ZMod 2 →+ ZMod 2 →+ Additive ℂˣ, ∀ g, semForm g = β g g := by
  rintro ⟨β, hβ⟩
  have h2 : (2 : ℤ) • β 1 1 = 0 := by
    rw [← map_zsmul, show (2 : ℤ) • (1 : ZMod 2) = 0 from by decide, map_zero]
  rw [← hβ 1] at h2
  have h3 : Additive.toMul (semForm 1) ^ (2 : ℤ) = 1 := congrArg Additive.toMul h2
  have h4 := congrArg (fun u : ℂˣ => (u : ℂ)) h3
  simp only [zpow_ofNat, Units.val_pow_eq_pow_val, semForm_one, Complex.I_sq, Units.val_one] at h4
  norm_num at h4

/-- The character `n ↦ i^n` of `ℤ/4` is not a quadratic form: `i^3 ≠ i` although `3 = -1`. -/
theorem character_not_quadratic :
    ¬ ∃ Q : QuadraticMap ℤ (ZMod 4) (Additive ℂˣ),
      ∀ n : ZMod 4, Q n = Additive.ofMul (gaussUnit (iG ^ n.val)) := by
  rintro ⟨Q, hQ⟩
  have h := QuadraticMap.map_neg Q 1
  rw [hQ, hQ] at h
  exact absurd (gaussUnit_injective (Additive.ofMul.injective h)) (by decide)

/-! ### Non-degeneracy -/

/-- Non-degeneracy says that only `0` pairs trivially with every element. -/
theorem polarNondegenerate_iff {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) :
    Q.PolarNondegenerate ↔ ∀ g, (∀ h, polar Q g h = 0) → g = 0 := by
  rw [QuadraticMap.PolarNondegenerate, injective_iff_map_eq_zero]
  refine forall_congr' fun g => ⟨fun H h => H (LinearMap.ext h), fun H h => H fun x => ?_⟩
  rw [← polarBilin_apply_apply, h, LinearMap.zero_apply]

/-- On a finite group, with values in the units of a field, a non-degenerate form induces an
isomorphism onto the dual group. -/
theorem polarNondegenerate_iff_bijective {G : Type u} [AddCommGroup G] [Finite G] {k : Type v}
    [Field k] (Q : QuadraticMap ℤ G (Additive kˣ)) :
    Q.PolarNondegenerate ↔ Function.Bijective Q.polarBilin :=
  ⟨fun h => bijective_of_injective h, fun h => h.1⟩

/-- The hyperbolic plane is non-degenerate. -/
theorem hypForm_polarNondegenerate : hypForm.PolarNondegenerate :=
  (polarBilin_bijective hypG hypForm (fun _ => rfl) hypG_nondeg).1

/-- The semion is non-degenerate. -/
theorem semForm_polarNondegenerate : semForm.PolarNondegenerate :=
  (polarBilin_bijective semG semForm (fun _ => rfl) semG_nondeg).1

/-- The sign form is degenerate: its polar form is trivial, since `(-1)^{x + y}` is
multiplicative. -/
theorem sgnForm_not_polarNondegenerate : ¬ sgnForm.PolarNondegenerate := fun h =>
  absurd ((polarNondegenerate_iff sgnForm).mp h 1 fun y =>
    (polar_eq_zero_iff sgnG sgnForm (fun _ => rfl) 1 y).mpr (by revert y; decide)) (by decide)

/-! ### Pre-metric groups and metric groups -/

/-- The hyperbolic plane `((ℤ/2)², (-1)^{xy})` as a pre-metric group over `ℂˣ`. -/
def hypPlane : PreMetricGroup.{0} ℂˣ := ⟨ZMod 2 × ZMod 2, hypForm⟩

/-- The hyperbolic plane `((ℤ/2)², (-1)^{xy})` as a metric group over `ℂˣ`. -/
def hypMetric : MetricGroup.{0} ℂˣ :=
  { hypPlane with
    polarNondegenerate := polarBilin_bijective hypG hypForm (fun _ => rfl) hypG_nondeg }

/-- The semion `(ℤ/2, i^{x²})` as a metric group over `ℂˣ`. -/
def semMetric : MetricGroup.{0} ℂˣ where
  carrier := ZMod 2
  form := semForm
  polarNondegenerate := polarBilin_bijective semG semForm (fun _ => rfl) semG_nondeg

/-- The trivial metric group over `ℂˣ`. -/
def trivMetric : MetricGroup.{0} ℂˣ where
  carrier := PUnit
  form := 0
  polarNondegenerate := bijective_of_injective fun a b _ => Subsingleton.elim a b

/-- The group of a pre-metric group is finite. -/
theorem preMetricGroup_finite (G : PreMetricGroup.{0} ℂˣ) : Finite G.carrier :=
  inferInstance

/-- The integers carry no pre-metric group structure. -/
theorem int_not_preMetricGroup : ¬ ∃ G : PreMetricGroup.{0} ℂˣ, Nonempty (G.carrier ≃ ℤ) := by
  rintro ⟨G, ⟨e⟩⟩
  have := Finite.of_equiv _ e
  exact not_finite ℤ

theorem hypG_polar : ∀ x y : ZMod 2 × ZMod 2,
    hypG (x + y) / (hypG x * hypG y) = if x.1 * y.2 + x.2 * y.1 = 1 then -1 else 1 := by decide

/-- The bicharacter of the hyperbolic plane is `b ((x₁, x₂), (y₁, y₂)) = (-1)^{x₁ y₂ + x₂ y₁}`. -/
theorem hypPlane_polar (x y : ZMod 2 × ZMod 2) :
    polar hypPlane.form x y =
      Additive.ofMul (if x.1 * y.2 + x.2 * y.1 = 1 then -1 else 1) := by
  show polar hypForm x y = _
  rw [hypForm, ofMul_polar]
  refine congrArg Additive.ofMul ?_
  show gaussUnit (hypG (x + y)) / (gaussUnit (hypG x) * gaussUnit (hypG y)) = _
  rw [← map_mul, ← map_div, hypG_polar]
  split_ifs
  · exact gaussUnit_neg_one
  · exact map_one _

/-- In a metric group only `0` pairs trivially with every element. -/
theorem metricGroup_eq_zero_of_polar {M : Type v} [CommGroup M] (G : MetricGroup.{u} M)
    (g : G.carrier) (h : ∀ x, polar G.form g x = 0) : g = 0 :=
  G.polarNondegenerate.1 ((LinearMap.ext h).trans (map_zero _).symm)

/-- In a metric group every homomorphism to the value group is `b (g, ·)` for exactly one `g`:
the polar form induces an isomorphism onto the dual group. -/
theorem metricGroup_existsUnique_polar {M : Type v} [CommGroup M] (G : MetricGroup.{u} M)
    (χ : G.carrier →+ Additive M) : ∃! g, ∀ x, polar G.form g x = χ x := by
  obtain ⟨g, hg⟩ := G.polarNondegenerate.2 χ.toIntLinearMap
  refine ⟨g, fun x => LinearMap.congr_fun hg x, fun g' hg' => G.polarNondegenerate.1 ?_⟩
  exact (LinearMap.ext fun x => (hg' x).trans (LinearMap.congr_fun hg x).symm)

/-- The sign form `(ℤ/2, (-1)^x)` is a pre-metric group that is not a metric group. -/
theorem sgnForm_not_metric :
    ¬ ∃ G : MetricGroup.{0} ℂˣ, Nonempty (G.form.IsometryEquiv sgnForm) := by
  rintro ⟨G, ⟨e⟩⟩
  have h : e.symm 1 = 0 := metricGroup_eq_zero_of_polar G _ fun x => by
    have hx : polar sgnForm (e (e.symm 1)) (e x) = 0 :=
      (polar_eq_zero_iff sgnG sgnForm (fun _ => rfl) _ _).mpr (by
        generalize e (e.symm 1) = a
        generalize e x = b
        revert a b
        decide)
    rw [polar, ← map_add, e.map_app, e.map_app, e.map_app] at hx
    exact hx
  have h1 : (1 : ZMod 2) = 0 := by
    rw [← e.apply_symm_apply 1, h, map_zero]
  exact absurd h1 (by decide)

/-! ### Orthogonal complements, isotropic subgroups and the induced form -/

/-- The subgroup `{(0, 0), (1, 0)}` of `(ℤ/2)²`. -/
def axis : Submodule ℤ (ZMod 2 × ZMod 2) := LinearMap.ker (LinearMap.snd ℤ (ZMod 2) (ZMod 2))

/-- The subgroup `{(0, 0), (1, 1)}` of `(ℤ/2)²`. -/
def diag : Submodule ℤ (ZMod 2 × ZMod 2) :=
  LinearMap.ker (LinearMap.fst ℤ (ZMod 2) (ZMod 2) - LinearMap.snd ℤ (ZMod 2) (ZMod 2))

theorem mem_axis {x : ZMod 2 × ZMod 2} : x ∈ axis ↔ x.2 = 0 := LinearMap.mem_ker

theorem mem_diag {x : ZMod 2 × ZMod 2} : x ∈ diag ↔ x.1 = x.2 :=
  LinearMap.mem_ker.trans sub_eq_zero

/-- The orthogonal complement of `H` consists of the `g` with `b (h, g) = 1` for all `h ∈ H`. -/
theorem mem_orthogonal_iff {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) (g : G) :
    g ∈ Q.orthogonal H ↔ ∀ h ∈ H, polar Q h g = 0 :=
  Iff.rfl

/-- Everything is orthogonal to the trivial subgroup. -/
theorem orthogonal_bot {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) : Q.orthogonal ⊥ = ⊤ :=
  eq_top_iff.mpr fun g _ h hh => by
    rw [(Submodule.mem_bot ℤ).mp hh]
    exact LinearMap.map_zero₂ _ _

theorem hypG_orthogonal_axis : ∀ x : ZMod 2 × ZMod 2,
    (∀ h : ZMod 2 × ZMod 2, h.2 = 0 → hypG (h + x) = hypG h * hypG x) ↔ x.2 = 0 := by decide

theorem hypG_orthogonal_diag : ∀ x : ZMod 2 × ZMod 2,
    (∀ h : ZMod 2 × ZMod 2, h.1 = h.2 → hypG (h + x) = hypG h * hypG x) ↔ x.1 = x.2 := by decide

/-- In the hyperbolic plane the subgroup `{(0, 0), (1, 0)}` is its own orthogonal complement. -/
theorem hypForm_orthogonal_axis : hypForm.orthogonal axis = axis := by
  ext x
  simp only [mem_orthogonal_iff, mem_axis, polar_eq_zero_iff hypG hypForm (fun _ => rfl)]
  exact hypG_orthogonal_axis x

/-- In the hyperbolic plane the diagonal `{(0, 0), (1, 1)}` is its own orthogonal complement. -/
theorem hypForm_orthogonal_diag : hypForm.orthogonal diag = diag := by
  ext x
  simp only [mem_orthogonal_iff, mem_diag, polar_eq_zero_iff hypG hypForm (fun _ => rfl)]
  exact hypG_orthogonal_diag x

/-- In the hyperbolic plane only `0` is orthogonal to the whole group. -/
theorem hypForm_orthogonal_top : hypForm.orthogonal ⊤ = ⊥ :=
  eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℤ).mpr <| hypG_nondeg x fun y => by
    have h := (polar_eq_zero_iff hypG hypForm (fun _ => rfl) y x).mp (hx y trivial)
    rw [add_comm, h, mul_comm]

/-- For the sign form on `ℤ/2` every element is orthogonal to the whole group. -/
theorem sgnForm_orthogonal_top : sgnForm.orthogonal ⊤ = ⊤ :=
  eq_top_iff.mpr fun x _ h _ =>
    (polar_eq_zero_iff sgnG sgnForm (fun _ => rfl) h x).mpr
      ((by decide : ∀ a b : ZMod 2, sgnG (a + b) = sgnG a * sgnG b) h x)

/-- The subgroup `{(0, 0), (1, 0)}` of the hyperbolic plane is isotropic. -/
theorem axis_isIsotropicSubgroup : hypForm.IsIsotropicSubgroup axis := fun x hx =>
  (apply_eq_zero_iff hypG hypForm (fun _ => rfl) x).mpr
    ((by decide : ∀ x : ZMod 2 × ZMod 2, x.2 = 0 → hypG x = 1) x (mem_axis.mp hx))

/-- The diagonal of the hyperbolic plane is not isotropic, as `q (1, 1) = -1`. -/
theorem diag_not_isIsotropicSubgroup : ¬ hypForm.IsIsotropicSubgroup diag := fun h =>
  absurd ((apply_eq_zero_iff hypG hypForm (fun _ => rfl) (1, 1)).mp
    (h (1, 1) (mem_diag.mpr rfl))) (by decide)

/-- An isotropic subgroup lies in its orthogonal complement. -/
theorem isIsotropicSubgroup_le_orthogonal {G : Type u} {M : Type v} [AddCommGroup G]
    [CommGroup M] (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G)
    (hH : Q.IsIsotropicSubgroup H) : H ≤ Q.orthogonal H := fun x hx y hy => by
  rw [polarBilin_apply_apply, polar, hH _ (H.add_mem hy hx), hH y hy, hH x hx, sub_zero,
    sub_zero]

/-- The induced form on `H^⊥ / H` composed with the quotient map is the restriction of `Q`. -/
theorem subquotientForm_mk {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) (hH : ∀ x ∈ H, Q x = 0)
    (x : H.orthogonalBilin Q.polarBilin) :
    Q.subquotientForm H hH (Submodule.Quotient.mk x) = Q x :=
  rfl

/-- The induced form is the only function on `H^⊥ / H` whose composite with the quotient map is
the restriction of `Q`. -/
theorem subquotientForm_unique {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) (hH : ∀ x ∈ H, Q x = 0)
    (Q' : QuadraticMap ℤ (H.orthogonalBilin Q.polarBilin ⧸
      H.comap (H.orthogonalBilin Q.polarBilin).subtype) (Additive M))
    (h : ∀ x : H.orthogonalBilin Q.polarBilin, Q' (Submodule.Quotient.mk x) = Q x) :
    Q' = Q.subquotientForm H hH :=
  QuadraticMap.ext fun p => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
    exact h x

/-! ### Lagrangian subgroups and hyperbolic forms -/

/-- The subgroup `{(0, 0), (1, 0)}` of the hyperbolic plane is Lagrangian. -/
theorem axis_isLagrangian : hypForm.IsLagrangian axis :=
  ⟨axis_isIsotropicSubgroup, hypForm_orthogonal_axis⟩

/-- The trivial subgroup of the hyperbolic plane is isotropic but not Lagrangian. -/
theorem bot_not_isLagrangian : ¬ hypForm.IsLagrangian ⊥ := fun h => by
  have h1 : ((1, 0) : ZMod 2 × ZMod 2) ∈ hypForm.orthogonal ⊥ := by
    rw [orthogonal_bot]
    trivial
  rw [h.2] at h1
  exact absurd ((Submodule.mem_bot ℤ).mp h1) (by decide)

/-- The diagonal of the hyperbolic plane equals its orthogonal complement but is not Lagrangian,
since it is not isotropic. -/
theorem diag_not_isLagrangian : hypForm.orthogonal diag = diag ∧ ¬ hypForm.IsLagrangian diag :=
  ⟨hypForm_orthogonal_diag, fun h => diag_not_isIsotropicSubgroup h.1⟩

/-- The hyperbolic plane is hyperbolic. -/
theorem hypForm_isHyperbolic : hypForm.IsHyperbolic :=
  ⟨axis, axis_isLagrangian⟩

/-- The semion is not hyperbolic: its only isotropic subgroup is trivial, and the orthogonal
complement of the trivial subgroup is everything. -/
theorem semForm_not_isHyperbolic : ¬ semForm.IsHyperbolic := by
  rintro ⟨H, hiso, horth⟩
  have h1 : (1 : ZMod 2) ∉ H := fun h =>
    absurd ((apply_eq_zero_iff semG semForm (fun _ => rfl) 1).mp (hiso 1 h)) (by decide)
  refine h1 (horth ▸ fun h hh => ?_)
  have h0 : h = 0 := by
    have key : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases key h with rfl | rfl
    · rfl
    · exact absurd hh h1
  rw [h0]
  exact LinearMap.map_zero₂ _ _

/-- A Lagrangian subgroup `H` of a metric group `G` over the units of a field has
`|H|² = |G|`. -/
theorem isLagrangian_card_sq {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    (H : Submodule ℤ G.carrier) (h : G.form.IsLagrangian H) :
    Nat.card H * Nat.card H = Nat.card G.carrier := by
  have key := GaussSumWitt.card_mul_card_orthogonal G H
  rwa [h.2] at key

/-! ### Subquotients -/

/-- Any two quadratic maps on one-element groups are isometric. -/
def isometryOfSubsingleton {G₁ G₂ N : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup N] [Subsingleton G₁] [Subsingleton G₂] (Q₁ : QuadraticMap ℤ G₁ N)
    (Q₂ : QuadraticMap ℤ G₂ N) : Q₁.IsometryEquiv Q₂ :=
  { LinearEquiv.ofSubsingleton G₁ G₂ with
    map_app' := fun m =>
      have h₁ : ∀ x : G₁, Q₁ x = 0 := fun x => by
        rw [Subsingleton.elim x 0, QuadraticMap.map_zero]
      have h₂ : ∀ x : G₂, Q₂ x = 0 := fun x => by
        rw [Subsingleton.elim x 0, QuadraticMap.map_zero]
      (h₂ _).trans (h₁ m).symm }

/-- The form is trivial on the trivial subgroup. -/
theorem isotropic_bot {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) : ∀ x ∈ (⊥ : Submodule ℤ G), Q x = 0 := fun x hx => by
  rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero]

/-- The quotient `⊥^⊥ / ⊥` with the induced form is isometric to the group itself. -/
noncomputable def isometryBot {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) : Q.IsometryEquiv (Q.subquotientForm ⊥ (isotropic_bot Q)) :=
  { LinearEquiv.ofBijective
      ((Submodule.mkQ _).comp (LinearMap.codRestrict
        ((⊥ : Submodule ℤ G).orthogonalBilin Q.polarBilin) LinearMap.id fun x n hn => by
          rw [(Submodule.mem_bot ℤ).mp hn]
          exact LinearMap.map_zero₂ _ _))
      ⟨(injective_iff_map_eq_zero _).mpr fun x hx => by
          rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
          have hx' : x ∈ (⊥ : Submodule ℤ G) := hx
          exact (Submodule.mem_bot ℤ).mp hx',
        fun p => by
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
          exact ⟨y.1, rfl⟩⟩ with
    map_app' := fun _ => rfl }

/-- Every metric group is an m-subquotient of itself, through the trivial subgroup. -/
theorem isMSubquotientOf_refl {M : Type v} [CommGroup M] (G : MetricGroup.{u} M) :
    G.IsMSubquotientOf G :=
  ⟨⊥, isotropic_bot G.form, ⟨isometryBot G.form⟩⟩

/-- An m-subquotient has at most as many elements as the group. -/
theorem isMSubquotientOf_card_le {M : Type v} [CommGroup M] {A G : MetricGroup.{u} M}
    (h : A.IsMSubquotientOf G) : Nat.card A.carrier ≤ Nat.card G.carrier := by
  obtain ⟨H, hH, ⟨e⟩⟩ := h
  calc Nat.card A.carrier = Nat.card (G.subquotient H hH).carrier :=
        Nat.card_congr e.toLinearEquiv.toEquiv
    _ ≤ Nat.card (H.orthogonalBilin G.form.polarBilin) :=
        Nat.card_le_card_of_surjective _ (Submodule.mkQ_surjective _)
    _ ≤ Nat.card G.carrier := Nat.card_le_card_of_injective _ Subtype.val_injective

/-- The hyperbolic plane, with four elements, is not an m-subquotient of the semion. -/
theorem hypMetric_not_isMSubquotientOf_semMetric : ¬ hypMetric.IsMSubquotientOf semMetric :=
  fun h => by
    have key := isMSubquotientOf_card_le h
    have h4 : Nat.card hypMetric.carrier = 4 := by
      show Nat.card (ZMod 2 × ZMod 2) = 4
      rw [Nat.card_eq_fintype_card]
      rfl
    have h2 : Nat.card semMetric.carrier = 2 := by
      show Nat.card (ZMod 2) = 2
      rw [Nat.card_eq_fintype_card]
      rfl
    omega

/-- `(-i)^{x²}` on `ℤ/2`, in Gaussian units. -/
def conjSemG (x : ZMod 2) : GaussianIntˣ := if x = 1 then iG⁻¹ else 1

theorem conjSemG_neg : ∀ g, conjSemG (-g) = conjSemG g := by decide

theorem conjSemG_bimul : ∀ g₁ g₂ k,
    conjSemG (g₁ + g₂ + k) / (conjSemG (g₁ + g₂) * conjSemG k) =
      conjSemG (g₁ + k) / (conjSemG g₁ * conjSemG k) *
        (conjSemG (g₂ + k) / (conjSemG g₂ * conjSemG k)) := by decide

theorem conjSemG_nondeg : ∀ x, (∀ y, conjSemG (x + y) = conjSemG x * conjSemG y) → x = 0 := by
  decide

/-- The conjugate semion `x ↦ (-i)^{x²}` on `ℤ/2`. -/
def conjSemForm : QuadraticMap ℤ (ZMod 2) (Additive ℂˣ) :=
  QuadraticMap.ofMul (fun x => gaussUnit (conjSemG x)) (neg_of conjSemG conjSemG_neg)
    (bimul_of conjSemG conjSemG_bimul)

/-- The conjugate semion `(ℤ/2, (-i)^{x²})` as a metric group over `ℂˣ`. -/
def conjSemMetric : MetricGroup.{0} ℂˣ where
  carrier := ZMod 2
  form := conjSemForm
  polarNondegenerate := polarBilin_bijective conjSemG conjSemForm (fun _ => rfl) conjSemG_nondeg

/-- The conjugate semion takes the value `-i` at `1`. -/
theorem conjSemForm_one : ((Additive.toMul (conjSemForm 1) : ℂˣ) : ℂ) = -Complex.I := by
  show ((gaussUnit (conjSemG 1) : ℂˣ) : ℂ) = -Complex.I
  have h : conjSemG 1 = iG⁻¹ := by decide
  rw [h, map_inv, Units.val_inv_eq_inv_val, gaussUnit_iG, Complex.inv_I]

/-- The conjugate semion is not an m-subquotient of the semion, although both are groups with two
elements: an m-subquotient carries the induced form, and no element of a subquotient of the
semion has the value `-i`. -/
theorem conjSemMetric_not_isMSubquotientOf_semMetric :
    ¬ conjSemMetric.IsMSubquotientOf semMetric := by
  rintro ⟨H, hH, ⟨e⟩⟩
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e (1 : ZMod 2))
  have h1 : semForm x.1 = conjSemForm 1 := by
    have h := e.map_app (1 : ZMod 2)
    rwa [← hx] at h
  have key : ∀ y : ZMod 2, semG y ≠ conjSemG 1 := by decide
  exact key x.1 (gaussUnit_injective (Additive.ofMul.injective h1))

/-- In the hyperbolic plane the quotient `H^⊥ / H` by `H = {(0, 0), (1, 0)}` is trivial. -/
theorem axis_subquotient_subsingleton :
    Subsingleton (hypMetric.subquotient axis axis_isIsotropicSubgroup).carrier := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
  refine (Submodule.Quotient.eq _).mpr ?_
  have hx : x.1 ∈ hypForm.orthogonal axis := x.2
  have hy : y.1 ∈ hypForm.orthogonal axis := y.2
  rw [hypForm_orthogonal_axis] at hx hy
  exact axis.sub_mem hx hy

/-- The trivial metric group is an m-subquotient of the hyperbolic plane, through its Lagrangian
subgroup `{(0, 0), (1, 0)}`. -/
theorem trivMetric_isMSubquotientOf_hypMetric : trivMetric.IsMSubquotientOf hypMetric :=
  have := axis_subquotient_subsingleton
  have : Subsingleton trivMetric.carrier := inferInstanceAs (Subsingleton PUnit)
  ⟨axis, axis_isIsotropicSubgroup, ⟨isometryOfSubsingleton _ _⟩⟩

/-! ### The anisotropic quotient -/

/-- The anisotropic metric group is `H^⊥ / H` with the induced form, for a maximal isotropic
subgroup `H`. -/
theorem anisotropicSubquotient_eq {M : Type v} [CommGroup M] (G : MetricGroup.{u} M) :
    ∃ H : {H : Submodule ℤ G.carrier //
        Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H},
      G.anisotropicSubquotient.toPreMetricGroup = G.subquotient H.1 H.2.prop :=
  ⟨_, rfl⟩

/-- For every isotropic subgroup `H` of a metric group, with values in any commutative group,
the induced form on `H^⊥ / H` is again non-degenerate: the quotient is a metric group. -/
theorem subquotient_polarNondegenerate {M : Type v} [CommGroup M] (G : MetricGroup.{u} M)
    (H : Submodule ℤ G.carrier) (hH : ∀ x ∈ H, G.form x = 0) :
    Function.Bijective (G.subquotient H hH).form.polarBilin :=
  MetricGroupLemmas.polarBilin_bijective_of_quotient G.form G.polarNondegenerate H _ fun _ => rfl

/-- Every isotropic subgroup `H` of a metric group gives an m-subquotient, the metric group
`H^⊥ / H`. -/
theorem subquotient_isMSubquotientOf {M : Type v} [CommGroup M] (G : MetricGroup.{u} M)
    (H : Submodule ℤ G.carrier) (hH : ∀ x ∈ H, G.form x = 0) :
    MetricGroup.IsMSubquotientOf ⟨G.subquotient H hH, subquotient_polarNondegenerate G H hH⟩ G :=
  ⟨H, hH, ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- For a metric group over the units of a field and an isotropic subgroup `H`, the induced form
on `H^⊥ / H` vanishes only at `0` exactly when `H` is maximal among the isotropic subgroups. -/
theorem maximal_iff_subquotient_anisotropic {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    (H : Submodule ℤ G.carrier) (hH : ∀ x ∈ H, G.form x = 0) :
    Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H ↔
      ∀ p, (G.subquotient H hH).form p = 0 → p = 0 := by
  refine ⟨fun h => GaussSumWitt.subquotientForm_anisotropic_of_maximal G h,
    fun h => ⟨hH, fun K hK hle x hx => ?_⟩⟩
  have hmem : x ∈ H.orthogonalBilin G.form.polarBilin := fun y hy => by
    rw [polarBilin_apply_apply, polar, hK _ (K.add_mem (hle hy) hx),
      hK y (hle hy), hK x hx, sub_zero, sub_zero]
  have h0 : (⟨x, hmem⟩ : H.orthogonalBilin G.form.polarBilin) ∈
      H.comap (H.orthogonalBilin G.form.polarBilin).subtype :=
    (Submodule.Quotient.mk_eq_zero _).mp (h (Submodule.Quotient.mk ⟨x, hmem⟩) (hK x hx))
  exact h0

/-- The anisotropic quotient of a metric group over the units of a field is anisotropic: its
form vanishes only at `0`. -/
theorem anisotropicSubquotient_anisotropic {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    (p : G.anisotropicSubquotient.carrier) (hp : G.anisotropicSubquotient.form p = 0) : p = 0 :=
  GaussSumWitt.subquotientForm_anisotropic_of_maximal G
    (Classical.choice G.form.nonempty_maximal_isotropic).2 p hp

/-- The choice of the maximal isotropic subgroup does not matter: over the units of a field,
every maximal isotropic subgroup `H` gives a quotient `H^⊥ / H` isometric to the anisotropic
quotient. -/
theorem anisotropicSubquotient_unique {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    {H : Submodule ℤ G.carrier}
    (hH : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H) :
    Nonempty ((G.subquotient H hH.1).form.IsometryEquiv G.anisotropicSubquotient.form) :=
  GaussSumWitt.subquotient_isometric_anisotropicSubquotient G hH

/-- The anisotropic metric group of `G` is an anisotropic metric group of `G` in the sense of
the relation, whatever the group of values. -/
theorem anisotropicSubquotient_isAnisotropicSubquotientOf {M : Type v} [CommGroup M]
    (G : MetricGroup.{u} M) : G.anisotropicSubquotient.IsAnisotropicSubquotientOf G :=
  ⟨_, (Classical.choice G.form.nonempty_maximal_isotropic).2,
    ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- The anisotropic metric group of `G` is an m-subquotient of `G`. -/
theorem anisotropicSubquotient_isMSubquotientOf {M : Type v} [CommGroup M]
    (G : MetricGroup.{u} M) : G.anisotropicSubquotient.IsMSubquotientOf G :=
  ⟨_, (Classical.choice G.form.nonempty_maximal_isotropic).2.prop,
    ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- Over the units of a field the anisotropic metric groups of `G` are exactly the metric groups
isometric to the anisotropic quotient. -/
theorem isAnisotropicSubquotientOf_iff_isometric_anisotropicSubquotient {k : Type v} [Field k]
    (A G : MetricGroup.{u} kˣ) :
    A.IsAnisotropicSubquotientOf G ↔
      Nonempty (A.form.IsometryEquiv G.anisotropicSubquotient.form) := by
  constructor
  · rintro ⟨H, hH, ⟨e⟩⟩
    obtain ⟨f⟩ := anisotropicSubquotient_unique G hH
    exact ⟨e.trans f⟩
  · rintro ⟨e⟩
    exact ⟨_, (Classical.choice G.form.nonempty_maximal_isotropic).2, ⟨e⟩⟩

/-- Two anisotropic metric groups of the same metric group over the units of a field are
isometric. -/
theorem isAnisotropicSubquotientOf_unique {k : Type v} [Field k] {A B G : MetricGroup.{u} kˣ}
    (hA : A.IsAnisotropicSubquotientOf G) (hB : B.IsAnisotropicSubquotientOf G) :
    Nonempty (A.form.IsometryEquiv B.form) := by
  obtain ⟨H₁, h₁, ⟨e₁⟩⟩ := hA
  obtain ⟨H₂, h₂, ⟨e₂⟩⟩ := hB
  obtain ⟨f⟩ := GaussSumWitt.subquotient_isometric_of_maximal G h₁ h₂
  exact ⟨(e₁.trans f).trans e₂.symm⟩

/-- An anisotropic metric group of `G` is in particular an m-subquotient of `G`. -/
theorem isAnisotropicSubquotientOf_isMSubquotientOf {M : Type v} [CommGroup M]
    {A G : MetricGroup.{u} M} (h : A.IsAnisotropicSubquotientOf G) : A.IsMSubquotientOf G := by
  obtain ⟨H, hH, e⟩ := h
  exact ⟨H, hH.prop, e⟩

/-- In the hyperbolic plane the subgroup `{(0, 0), (1, 0)}` is maximal isotropic. -/
theorem axis_maximal : Maximal (fun K : Submodule ℤ hypMetric.carrier =>
    ∀ x ∈ K, hypMetric.form x = 0) axis := by
  refine ⟨axis_isIsotropicSubgroup, fun K hK hle x hx => mem_axis.mpr ?_⟩
  have h10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ K := hle (mem_axis.mpr rfl)
  have h1 := (apply_eq_zero_iff hypG hypForm (fun _ => rfl) x).mp (hK x hx)
  have h2 := (apply_eq_zero_iff hypG hypForm (fun _ => rfl) _).mp (hK _ (K.add_mem hx h10))
  exact (by decide : ∀ x : ZMod 2 × ZMod 2, hypG x = 1 → hypG (x + (1, 0)) = 1 → x.2 = 0) x h1 h2

/-- The anisotropic quotient of the hyperbolic plane is trivial. -/
theorem hypMetric_anisotropicSubquotient_subsingleton :
    Subsingleton hypMetric.anisotropicSubquotient.carrier := by
  obtain ⟨e⟩ := anisotropicSubquotient_unique hypMetric axis_maximal
  have := axis_subquotient_subsingleton
  exact e.toLinearEquiv.toEquiv.symm.subsingleton

/-- The trivial metric group is the anisotropic metric group of the hyperbolic plane. -/
theorem trivMetric_isAnisotropicSubquotientOf_hypMetric :
    trivMetric.IsAnisotropicSubquotientOf hypMetric :=
  have := axis_subquotient_subsingleton
  have : Subsingleton trivMetric.carrier := inferInstanceAs (Subsingleton PUnit)
  ⟨axis, axis_maximal, ⟨isometryOfSubsingleton _ _⟩⟩

/-- The hyperbolic plane is an m-subquotient of itself but not its own anisotropic metric group:
the trivial subgroup is isotropic and not maximal. -/
theorem hypMetric_not_isAnisotropicSubquotientOf_hypMetric :
    hypMetric.IsMSubquotientOf hypMetric ∧ ¬ hypMetric.IsAnisotropicSubquotientOf hypMetric := by
  refine ⟨isMSubquotientOf_refl _, fun h => ?_⟩
  obtain ⟨e⟩ := isAnisotropicSubquotientOf_unique h trivMetric_isAnisotropicSubquotientOf_hypMetric
  have h1 : ((1, 0) : ZMod 2 × ZMod 2) = 0 := e.injective (Subsingleton.elim (α := PUnit) _ _)
  exact absurd h1 (by decide)

/-- The semion is its own anisotropic metric group: its only isotropic subgroup is trivial. -/
theorem semMetric_isAnisotropicSubquotientOf_semMetric :
    semMetric.IsAnisotropicSubquotientOf semMetric := by
  refine ⟨⊥, ⟨isotropic_bot semForm, fun K hK _ x hx => ?_⟩, ⟨isometryBot semForm⟩⟩
  have h1 := (apply_eq_zero_iff semG semForm (fun _ => rfl) x).mp (hK x hx)
  exact (Submodule.mem_bot ℤ).mpr ((by decide : ∀ x : ZMod 2, semG x = 1 → x = 0) x h1)

/-- The anisotropic metric group of the semion is the semion itself, up to isometry: a value
that is not trivial. -/
theorem semMetric_anisotropicSubquotient :
    Nonempty (semMetric.form.IsometryEquiv semMetric.anisotropicSubquotient.form) :=
  (isAnisotropicSubquotientOf_iff_isometric_anisotropicSubquotient _ _).mp
    semMetric_isAnisotropicSubquotientOf_semMetric

/-- The hyperbolic plane is not isometric to its anisotropic metric group, which is trivial. -/
theorem hypMetric_anisotropicSubquotient_ne :
    ¬ Nonempty (hypMetric.form.IsometryEquiv hypMetric.anisotropicSubquotient.form) := fun h =>
  hypMetric_not_isAnisotropicSubquotientOf_hypMetric.2
    ((isAnisotropicSubquotientOf_iff_isometric_anisotropicSubquotient _ _).mpr h)

end MetricGroupSanity
