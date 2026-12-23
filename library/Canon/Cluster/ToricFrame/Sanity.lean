import Canon.Cluster.ToricFrame
import Canon.Lemmas.Cluster.ToricFrameSeed
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests for toric frames

The first properties of toric frames after Berenstein and Zelevinsky: the values are not zero,
they multiply and commute by the rule of the quantum torus of the transported form, they form a
basis of a copy of the quantum torus whose fractions fill the skew field, and these properties
characterise toric frames. The examples are the frame of the generators of a quantum torus, its
composites with lattice isomorphisms and automorphisms, a rescaled frame and the frame of a
mutated seed, whose values are not monomials; maps that are not toric frames show that the
lattice map must be bijective and the ring map onto.
-/

namespace Cluster

namespace ToricFrameSanity

open Skein Matrix

section General

variable {R : Type*} [CommRing R] [IsDomain R] {v : Rˣ} {L : Type*} [AddCommGroup L]
  [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*}
  {M : (ι → ℤ) → QuantumTorus.FractionField R v ω}

/-! ### First properties -/

/-- The values of a toric frame lie in the complement of zero. -/
theorem apply_ne_zero (h : IsToricFrame v ω M) (c : ι → ℤ) : M c ≠ 0 :=
  h.ne_zero c

/-- A toric frame sends the zero vector to `1`. -/
theorem apply_zero (h : IsToricFrame v ω M) : M 0 = 1 :=
  h.apply_zero

/-- The multiplication rule of a toric frame: `M c * M d = v ^ Λ_M(c, d) • M (c + d)`, where
the form `Λ_M` is the form of the quantum torus transported by a lattice isomorphism. -/
theorem exists_mul_add (h : IsToricFrame v ω M) :
    ∃ η : (ι → ℤ) ≃+ L, ∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d) :=
  h.exists_mul

/-- The commutation rule of a toric frame: `M c * M d = v ^ (Λ_M(c, d) - Λ_M(d, c)) • (M d * M c)`,
that is `q ^ Λ_M(c, d)` for a skew-symmetric form and `v = q ^ (1 / 2)`. -/
theorem exists_mul_comm (h : IsToricFrame v ω M) :
    ∃ η : (ι → ℤ) ≃+ L, ∀ c d,
      M c * M d = (v ^ (ω (η c) (η d) - ω (η d) (η c))) • (M d * M c) := by
  obtain ⟨η, hη⟩ := h.exists_mul
  refine ⟨η, fun c d => ?_⟩
  rw [hη c d, hη d c, smul_smul, ← zpow_add, sub_add_cancel, add_comm d c]

/-- A toric frame for a form vanishing on the diagonal, in particular for a skew-symmetric
form, sends opposite vectors to inverse elements. -/
theorem apply_neg (hω : ∀ a, ω a a = 0) (h : IsToricFrame v ω M) (c : ι → ℤ) :
    M (-c) = (M c)⁻¹ := by
  obtain ⟨η, hη⟩ := h.exists_mul
  refine eq_inv_of_mul_eq_one_right ?_
  rw [hη, add_neg_cancel, h.apply_zero, map_neg, map_neg, hω, neg_zero, zpow_zero, one_smul]

/-- The values of a toric frame are linearly independent over the ground ring: they form a
basis of a copy of the quantum torus. -/
theorem linearIndependent (h : IsToricFrame v ω M) : LinearIndependent R M :=
  h.linearIndependent

/-- Distinct vectors have distinct values under a toric frame. -/
theorem injective (h : IsToricFrame v ω M) : Function.Injective M :=
  h.linearIndependent.injective

/-- Every element of the skew field is a fraction of two elements of the span of the values
of a toric frame: the skew field is the skew field of fractions of that copy of the quantum
torus. -/
theorem exists_fraction (h : IsToricFrame v ω M) (x : QuantumTorus.FractionField R v ω) :
    ∃ a ∈ Submodule.span R (Set.range M), ∃ b ∈ Submodule.span R (Set.range M),
      a ≠ 0 ∧ x = a⁻¹ * b :=
  h.exists_fraction x

/-- Toric frames without automorphisms: a map is a toric frame exactly when its values
multiply by the rule of the quantum torus of the form transported by some lattice isomorphism,
are linearly independent, and have every element of the skew field as a fraction of two
elements of their span. -/
theorem isToricFrame_iff_mul :
    IsToricFrame v ω M ↔ ∃ η : (ι → ℤ) ≃+ L,
      (∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d)) ∧ LinearIndependent R M ∧
      ∀ x : QuantumTorus.FractionField R v ω, ∃ a ∈ Submodule.span R (Set.range M),
        ∃ b ∈ Submodule.span R (Set.range M), a ≠ 0 ∧ x = a⁻¹ * b :=
  isToricFrame_iff

/-- A toric frame followed by an automorphism of the skew field is a toric frame. -/
theorem comp_algEquiv (h : IsToricFrame v ω M)
    (ψ : QuantumTorus.FractionField R v ω ≃ₐ[R] QuantumTorus.FractionField R v ω) :
    IsToricFrame v ω (fun c => ψ (M c)) := by
  obtain ⟨φ, η, hM⟩ := h
  exact ⟨φ.trans ψ, η, fun c => congrArg ψ (hM c)⟩

/-- A toric frame preceded by an isomorphism of lattices of integer vectors is a toric frame;
in particular the standard unit vectors may be permuted. -/
theorem comp_addEquiv {κ : Type*} (h : IsToricFrame v ω M) (τ : (κ → ℤ) ≃+ (ι → ℤ)) :
    IsToricFrame v ω (fun c => M (τ c)) := by
  obtain ⟨φ, η, hM⟩ := h
  exact ⟨φ, τ.trans η, fun c => hM (τ c)⟩

/-- The form `Λ_M` of a toric frame is well defined when `v` is not a root of unity: two
integer functions giving the commutation rule `M c * M d = v ^ (2 * Λ(c, d)) • (M d * M c)`
are equal. -/
theorem commutation_form_unique (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (h : IsToricFrame v ω M)
    {Ω₁ Ω₂ : (ι → ℤ) → (ι → ℤ) → ℤ}
    (h₁ : ∀ c d, M c * M d = (v ^ (2 * Ω₁ c d)) • (M d * M c))
    (h₂ : ∀ c d, M c * M d = (v ^ (2 * Ω₂ c d)) • (M d * M c)) : Ω₁ = Ω₂ := by
  obtain ⟨η, hη⟩ := h.exists_mul
  funext c d
  have h3 := (h₁ c d).symm.trans (h₂ c d)
  rw [hη d c, smul_smul, smul_smul, ← zpow_add, ← zpow_add, Units.smul_def, Units.smul_def]
    at h3
  have h4 := Units.ext (h.linearIndependent.smul_left_injective (d + c) h3)
  have h5 : v ^ (2 * Ω₁ c d + ω (η d) (η c) - (2 * Ω₂ c d + ω (η d) (η c))) = 1 := by
    rw [zpow_sub, h4, mul_inv_cancel]
  have := hv _ h5
  omega

/-- The automorphisms of the skew field as an algebra over the ground ring are linear over the
field of fractions of the ground ring, for instance over `ℚ(q ^ (1 / 2))` when the ground ring
is `ℤ[q ^ (± 1 / 2)]`. -/
theorem algEquiv_smul_fraction {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K (QuantumTorus.FractionField R v ω)]
    [IsScalarTower R K (QuantumTorus.FractionField R v ω)]
    (φ : QuantumTorus.FractionField R v ω ≃ₐ[R] QuantumTorus.FractionField R v ω) (a : K)
    (x : QuantumTorus.FractionField R v ω) : φ (a • x) = a • φ x := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  have h1 : algebraMap K (QuantumTorus.FractionField R v ω)
      (algebraMap R K r / algebraMap R K s) =
      algebraMap R (QuantumTorus.FractionField R v ω) r *
        (algebraMap R (QuantumTorus.FractionField R v ω) s)⁻¹ := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      div_eq_mul_inv]
  rw [Algebra.smul_def, Algebra.smul_def, h1, map_mul, map_mul, map_inv₀, φ.commutes,
    φ.commutes]

end General

section Examples

variable {k : Type*} [CommRing k] [IsDomain k]

/-! ### Examples -/

/-- The generators of the quantum torus of an integer matrix form a toric frame: the standard
one, with the identity for the automorphism and for the lattice isomorphism. -/
theorem isToricFrame_monomial (v : kˣ) {ι : Type*} [Fintype ι] (Λ : Matrix ι ι ℤ) :
    IsToricFrame v (TorusModel.form Λ) (TorusModel.monomial v Λ) :=
  ⟨AlgEquiv.refl, AddEquiv.refl _, fun _ => rfl⟩

/-- The inverses of the generators form a toric frame, the lattice isomorphism being the
change of sign. -/
theorem isToricFrame_monomial_neg (v : kˣ) {ι : Type*} [Fintype ι] (Λ : Matrix ι ι ℤ) :
    IsToricFrame v (TorusModel.form Λ) (fun c => TorusModel.monomial v Λ (-c)) :=
  comp_addEquiv (isToricFrame_monomial v Λ) (AddEquiv.neg (ι → ℤ))

/-- The generators rescaled by the powers `v ^ c i` of the parameter form a toric frame: it
comes from the automorphism that multiplies the generator of the basis vector of `i` by `v`. -/
theorem isToricFrame_zpow_smul_monomial (v : kˣ) {ι : Type*} [Fintype ι] (Λ : Matrix ι ι ℤ)
    (i : ι) :
    IsToricFrame v (TorusModel.form Λ) (fun c => (v ^ c i) • TorusModel.monomial v Λ c) := by
  refine isToricFrame_of_mul (AddEquiv.refl _) (fun c d => ?_) ?_ fun x => ?_
  · rw [smul_mul_smul_comm, TorusModel.monomial_mul, smul_smul, smul_smul, Pi.add_apply,
      zpow_add, mul_comm]
    rfl
  · exact (TorusModel.linearIndependent_monomial v Λ).units_smul fun c => v ^ c i
  · have hle : Submodule.span k (Set.range (TorusModel.monomial v Λ)) ≤
        Submodule.span k (Set.range fun c => (v ^ c i) • TorusModel.monomial v Λ c) := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have h1 : TorusModel.monomial v Λ c =
          (v ^ c i)⁻¹ • ((v ^ c i) • TorusModel.monomial v Λ c) := by
        rw [inv_smul_smul]
      rw [h1, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    obtain ⟨a, ha, b, hb, ha0, hx⟩ := TorusModel.exists_fraction v Λ x
    exact ⟨a, hle ha, b, hle hb, ha0, hx⟩

/-- A sum of two distinct generators of a quantum torus is not a generator. -/
theorem monomial_add_monomial_ne (v : kˣ) {ι : Type*} [Fintype ι] (Λ : Matrix ι ι ℤ)
    {p m : ι → ℤ} (hne : p ≠ m) (a : ι → ℤ) :
    TorusModel.monomial v Λ p + TorusModel.monomial v Λ m ≠ TorusModel.monomial v Λ a := by
  intro h
  have h1 : Finsupp.linearCombination k (TorusModel.monomial v Λ)
      (Finsupp.single p 1 + Finsupp.single m 1) =
      Finsupp.linearCombination k (TorusModel.monomial v Λ) (Finsupp.single a 1) := by
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul, h]
  have h2 := TorusModel.linearIndependent_monomial v Λ h1
  have h3 := DFunLike.congr_fun h2 p
  have h4 := DFunLike.congr_fun h2 m
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hne,
    if_neg (Ne.symm hne), add_zero, zero_add] at h3 h4
  have hp : a = p := by
    by_contra hap
    rw [if_neg hap] at h3
    exact one_ne_zero h3
  have hm : a = m := by
    by_contra ham
    rw [if_neg ham] at h4
    exact one_ne_zero h4
  exact hne (hp.symm.trans hm)

/-! ### Maps that are not toric frames -/

/-- The zero map is not a toric frame. -/
theorem not_isToricFrame_zero (v : kˣ) {ι : Type*} [Fintype ι] (Λ : Matrix ι ι ℤ) :
    ¬ IsToricFrame v (TorusModel.form Λ)
      (fun _ : ι → ℤ => (0 : QuantumTorus.FractionField k v (TorusModel.form Λ))) :=
  fun h => h.ne_zero 0 rfl

/-- The constant map `1` is not a toric frame in rank one: the lattice map of a toric frame
is injective. -/
theorem not_isToricFrame_one (v : kˣ) (Λ : Matrix (Fin 1) (Fin 1) ℤ) :
    ¬ IsToricFrame v (TorusModel.form Λ)
      (fun _ : Fin 1 → ℤ => (1 : QuantumTorus.FractionField k v (TorusModel.form Λ))) := by
  intro h
  have h1 : (0 : Fin 1 → ℤ) = Pi.single 0 1 := h.linearIndependent.injective rfl
  have h2 := congrFun h1 0
  simp at h2

/-- The doubled generators `2 • X ^ c` do not form a toric frame when `2 ≠ 1`: a toric frame
takes the value `1` at the zero vector. -/
theorem not_isToricFrame_two_smul_monomial (v : kˣ) (h2 : (2 : k) ≠ 1) {ι : Type*} [Fintype ι]
    (Λ : Matrix ι ι ℤ) :
    ¬ IsToricFrame v (TorusModel.form Λ) (fun c => (2 : k) • TorusModel.monomial v Λ c) := by
  intro h
  have h0 := h.apply_zero
  rw [TorusModel.monomial_zero] at h0
  have h1 : (2 : k) • (1 : QuantumTorus.FractionField k v (TorusModel.form Λ)) =
      (1 : k) • (1 : QuantumTorus.FractionField k v (TorusModel.form Λ)) := by
    rw [h0, one_smul]
  rw [← TorusModel.monomial_zero v Λ] at h1
  exact h2 ((TorusModel.linearIndependent_monomial v Λ).smul_left_injective 0 h1)

/-- The generators of the doubled vectors, `c ↦ X ^ (2 c)`, do not form a toric frame when
`2 ≠ 0`: their span is fixed by the automorphism changing the sign of one generator, which
moves that generator, so its fractions do not fill the skew field. The lattice map of a toric
frame is onto and its ring map is an automorphism. -/
theorem not_isToricFrame_monomial_two_nsmul (v : kˣ) (h2 : (2 : k) ≠ 0) {ι : Type*} [Fintype ι]
    (Λ : Matrix ι ι ℤ) (i : ι) :
    ¬ IsToricFrame v (TorusModel.form Λ) (fun c : ι → ℤ => TorusModel.monomial v Λ (2 • c)) := by
  classical
  intro h
  have huu : ∀ n : ℤ, ((-1 : kˣ) ^ n) * ((-1 : kˣ) ^ n) = 1 := by
    intro n
    rw [← mul_zpow]
    simp
  let g : QuantumTorus k v (TorusModel.form Λ) →ₐ[k] QuantumTorus k v (TorusModel.form Λ) :=
    QuantumTorus.lift
      (fun a => (((-1 : kˣ) ^ a i : kˣ) : k) • QuantumTorus.e v (TorusModel.form Λ) a)
      (fun a b => by
        rw [smul_mul_smul_comm, QuantumTorus.e_mul_e, smul_smul, smul_smul, Pi.add_apply,
          zpow_add, Units.val_mul]
        congr 1
        ring)
      (by simp [QuantumTorus.e_zero])
  have hg : ∀ a, g (QuantumTorus.e v (TorusModel.form Λ) a) =
      (((-1 : kˣ) ^ a i : kˣ) : k) • QuantumTorus.e v (TorusModel.form Λ) a :=
    QuantumTorus.lift_e _ _ _
  have hgg : g.comp g = AlgHom.id k _ := by
    apply QuantumTorus.algHom_ext
    intro a
    rw [AlgHom.comp_apply, hg, map_smul, hg, smul_smul, ← Units.val_mul, huu]
    simp
  have hinj : Function.Injective g :=
    Function.LeftInverse.injective (g := g) fun x => by
      have := congrArg (fun f : _ →ₐ[k] _ => f x) hgg
      simpa using this
  have hσ : ∀ x ∈ Submodule.span k (Set.range fun c : ι → ℤ =>
      TorusModel.monomial v Λ (2 • c)), QuantumTorus.FractionField.map g hinj x = x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ =>
      QuantumTorus.FractionField.map g hinj x = x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨c, rfl⟩
      change QuantumTorus.FractionField.map g hinj
        (QuantumTorus.toFractionField v (TorusModel.form Λ) _) = _
      rw [QuantumTorus.FractionField.map_toFractionField, hg]
      have h4 : (-1 : kˣ) ^ (2 • c) i = 1 := by
        rw [Pi.smul_apply, two_nsmul, zpow_add, huu]
      rw [h4, Units.val_one, one_smul]
      rfl
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro r x _ hx
      rw [map_smul, hx]
  have hid : ∀ x, QuantumTorus.FractionField.map g hinj x = x := by
    intro x
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h.exists_fraction x
    rw [map_mul, map_inv₀, hσ a ha, hσ b hb]
  have h3 := hid (TorusModel.monomial v Λ (Pi.single i 1))
  have h4 : QuantumTorus.FractionField.map g hinj (TorusModel.monomial v Λ (Pi.single i 1)) =
      (-1 : k) • TorusModel.monomial v Λ (Pi.single i 1) := by
    change QuantumTorus.FractionField.map g hinj
      (QuantumTorus.toFractionField v (TorusModel.form Λ) _) = _
    rw [QuantumTorus.FractionField.map_toFractionField, hg, map_smul]
    simp
    rfl
  rw [h4] at h3
  have h5 : (-1 : k) • TorusModel.monomial v Λ (Pi.single i 1) =
      (1 : k) • TorusModel.monomial v Λ (Pi.single i 1) := by
    rw [h3, one_smul]
  have h6 := (TorusModel.linearIndependent_monomial v Λ).smul_left_injective _ h5
  apply h2
  linear_combination -h6

end Examples

section Laurent

/-! ### Toric frames over `ℤ[q ^ (± 1 / 2)]` -/

/-- The variable of the ring `ℤ[q ^ (± 1 / 2)]` of Laurent polynomials in one variable, as a
unit: it stands for `q ^ (1 / 2)`. -/
noncomputable def qHalf : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  inv_val := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero

/-- The powers of `q ^ (1 / 2)` are the powers of the variable. -/
theorem qHalf_zpow (n : ℤ) :
    ((qHalf ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]; rfl

/-- The unit `q ^ (1 / 2)` is not a root of unity. -/
theorem qHalf_zpow_eq_one (n : ℤ) (h : qHalf ^ n = 1) : n = 0 := by
  have h1 := congrArg (fun u : (LaurentPolynomial ℤ)ˣ => (u : LaurentPolynomial ℤ)) h
  simp only [qHalf_zpow, Units.val_one, ← LaurentPolynomial.T_zero] at h1
  exact LaurentPolynomial.T_injective h1

/-- The standard symplectic form of rank two. -/
def Λ₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The generators of the quantum torus of the symplectic form of rank two over
`ℤ[q ^ (± 1 / 2)]` form a toric frame. -/
theorem isToricFrame_monomial_Λ₂ :
    IsToricFrame qHalf (TorusModel.form Λ₂) (TorusModel.monomial qHalf Λ₂) :=
  isToricFrame_monomial qHalf Λ₂

/-- The two variables of that toric frame `q`-commute: `X₀ * X₁ = q • (X₁ * X₀)` with `q` the
square of `q ^ (1 / 2)`. -/
theorem monomial_Λ₂_mul_comm :
    TorusModel.monomial qHalf Λ₂ (Pi.single 0 1) * TorusModel.monomial qHalf Λ₂ (Pi.single 1 1) =
      qHalf ^ (2 : ℤ) • (TorusModel.monomial qHalf Λ₂ (Pi.single 1 1) *
        TorusModel.monomial qHalf Λ₂ (Pi.single 0 1)) := by
  have h1 : (Pi.single 0 1 : Fin 2 → ℤ) ⬝ᵥ Λ₂ *ᵥ Pi.single 1 1 = 1 := by decide
  have h2 : (Pi.single 1 1 : Fin 2 → ℤ) ⬝ᵥ Λ₂ *ᵥ Pi.single 0 1 = -1 := by decide
  rw [TorusModel.monomial_mul, TorusModel.monomial_mul, h1, h2, smul_smul, ← zpow_add,
    add_comm (Pi.single 1 1 : Fin 2 → ℤ)]
  rfl

/-- The two variables of that toric frame do not commute. -/
theorem monomial_Λ₂_not_commute :
    TorusModel.monomial qHalf Λ₂ (Pi.single 0 1) * TorusModel.monomial qHalf Λ₂ (Pi.single 1 1) ≠
      TorusModel.monomial qHalf Λ₂ (Pi.single 1 1) *
        TorusModel.monomial qHalf Λ₂ (Pi.single 0 1) := by
  intro h
  have h1 := monomial_Λ₂_mul_comm
  rw [h, TorusModel.monomial_mul, smul_smul, ← zpow_add, Units.smul_def, Units.smul_def] at h1
  have h2 := Units.ext ((TorusModel.linearIndependent_monomial qHalf Λ₂).smul_left_injective _ h1)
  have h3 : qHalf ^ (2 : ℤ) = 1 := by
    have h4 := congrArg (fun u => u * (qHalf ^ ((Pi.single 1 1 : Fin 2 → ℤ) ⬝ᵥ
      Λ₂ *ᵥ Pi.single 0 1))⁻¹) h2
    simpa [zpow_add] using h4.symm
  have := qHalf_zpow_eq_one 2 h3
  omega

/-- The exchange matrix of type `A₁` with one frozen index: one column, with rows the
exchangeable index `0` and the frozen index `1`. -/
def bA₁ : Matrix (Fin 2) (({0} : Finset (Fin 2))) ℤ := Matrix.of fun i _ => ![0, 1] i

/-- The quantum seed of type `A₁` with one frozen index in the skew field of fractions of the
quantum torus of the symplectic form of rank two over `ℤ[q ^ (± 1 / 2)]`. -/
noncomputable def seedA₁ : QuantumSeed qHalf
    (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2)) where
  B := bA₁
  Λ := Λ₂
  M := TorusModel.monomial qHalf Λ₂
  principal_skew := by decide
  Λ_skew := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  compatible := ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩
  M_mul := TorusModel.monomial_mul qHalf Λ₂
  M_linearIndependent := TorusModel.linearIndependent_monomial qHalf Λ₂
  M_fractions := TorusModel.exists_fraction qHalf Λ₂

/-- The frame of the mutation of the seed of type `A₁` at its exchangeable index is a toric
frame. -/
theorem isToricFrame_mutM_seedA₁ :
    IsToricFrame qHalf (TorusModel.form Λ₂)
      (seedA₁.mutM ⟨0, Finset.mem_singleton_self 0⟩) :=
  seedA₁.isToricFrame_mutM _ (AddEquiv.refl _) fun _ _ => rfl

/-- That toric frame is not a frame of generators of the quantum torus: its value at the first
basis vector is the exchange binomial, a sum of two distinct generators. Its automorphism does
not preserve the quantum torus. -/
theorem mutM_seedA₁_single_ne_monomial (a : Fin 2 → ℤ) :
    seedA₁.mutM ⟨0, Finset.mem_singleton_self 0⟩ (Pi.single 0 1) ≠
      TorusModel.monomial qHalf Λ₂ a := by
  have h := seedA₁.mutM_single ⟨0, Finset.mem_singleton_self 0⟩
  change seedA₁.mutM ⟨0, Finset.mem_singleton_self 0⟩ (Pi.single 0 1) = _ at h
  rw [h]
  exact monomial_add_monomial_ne qHalf Λ₂ (seedA₁.ePlus_ne_eMinus _) a

end Laurent

end ToricFrameSanity

end Cluster
