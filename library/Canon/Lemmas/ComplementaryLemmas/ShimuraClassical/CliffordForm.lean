import Canon.Lemmas.ComplementaryLemmas.Clifford.Tensor
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.Families

/-!
# The special Clifford group of a form of the Clifford algebra

Let `Q` be a quadratic form on a space `V` over an algebra `L` over a field `F` of characteristic
zero, and `E` an `F`-algebra in the Clifford algebra of `Q`. This file makes the group functor whose
points are the units `x` of `E ⊗_F (F ⊗ R)` with `x (V ⊗ R) x⁻¹ = V ⊗ R`, and homomorphisms `h` from
the Deligne torus to it.
-/

open TensorProduct CategoryTheory ShimuraDatum ComplementaryLemmas.Clifford

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

variable {F L V : Type} [Field F] [CharZero F] [CommRing L] [Algebra F L] [AddCommGroup V]
  [Module F V] [Module L V] [IsScalarTower F L V] {Q : QuadraticForm L V}
  (E : Subalgebra F (CliffordAlgebra Q))

/-- The units `x` of `E ⊗ T` with `x (V ⊗ T) x⁻¹ = V ⊗ T`. -/
def formPoints (T : Type) [CommRing T] [Algebra F T] : Submonoid (E ⊗[F] T) where
  carrier := {x | IsUnit x ∧ Normalizes (tensorVectors F Q T : Set (CliffordAlgebra Q ⊗[F] T))
    (Algebra.TensorProduct.map E.val (AlgHom.id F T) x)}
  mul_mem' hx hy := ⟨hx.1.mul hy.1, by rw [map_mul]; exact hx.2.mul hy.2⟩
  one_mem' := ⟨isUnit_one, by rw [map_one]; exact Normalizes.one _⟩

variable {E} in
/-- The inclusion `E ⊗ T → C(Q) ⊗ T` is natural in `T`. -/
theorem map_val_map {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (x : E ⊗[F] (F ⊗[ℚ] R)) :
    Algebra.TensorProduct.map E.val (AlgHom.id F _) ((AlgebraFamily.restriction F E).map f x) =
      Algebra.TensorProduct.map (AlgHom.id F (CliffordAlgebra Q))
        (Algebra.TensorProduct.map (AlgHom.id F F) f.hom)
        (Algebra.TensorProduct.map E.val (AlgHom.id F _) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c t => rfl
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Maps of algebras preserve the points. -/
theorem map_mem_formPoints {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) :
    ∀ x ∈ formPoints E (F ⊗[ℚ] R),
      (AlgebraFamily.restriction F E).map f x ∈ formPoints E (F ⊗[ℚ] S) :=
  fun _ hx => ⟨hx.1.map _, by rw [map_val_map]; exact hx.2.map _⟩

/-- The inverse of a point is a point. -/
theorem formPoints_inv (R : CommAlgCat.{0} ℚ) : ∀ x ∈ formPoints E (F ⊗[ℚ] R),
    ∃ y ∈ formPoints E (F ⊗[ℚ] R), x * y = 1 ∧ y * x = 1 := by
  rintro _ ⟨⟨u, rfl⟩, hn⟩
  refine ⟨_, ⟨u⁻¹.isUnit, hn.of_mul_eq_one ?_ ?_⟩, u.mul_inv, u.inv_mul⟩
  · rw [← map_mul, u.mul_inv, map_one]
  · rw [← map_mul, u.inv_mul, map_one]

/-- The group functor with the points `formPoints`. -/
def formGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (AlgebraFamily.restriction F E).groupFunctor (fun R => formPoints E (F ⊗[ℚ] R))
    (map_mem_formPoints E)

/-- The points of `formGroup`. -/
def formGroupPoints (R : CommAlgCat.{0} ℚ) : (formGroup E).obj R ≃* formPoints E (F ⊗[ℚ] R) :=
  (AlgebraFamily.restriction F E).groupFunctorPoints (map_mem_formPoints E) (formPoints_inv E) R

/-- The values of `complexHom` are of the form `a + J b`. -/
theorem exists_complexHom_eq {M : CommAlgCat.{0} ℚ → Type} [∀ R, Ring (M R)] (𝒜 : AlgebraFamily M)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R] {J : M (.of ℚ ℝ)} (hJ : J * J = -1)
    (z : ℂ ⊗[ℝ] R) : ∃ a b : R, 𝒜.complexHom R J hJ z =
      𝒜.scalar (.of ℚ R) a + 𝒜.map (AlgebraFamily.realMap R) J * 𝒜.scalar (.of ℚ R) b := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z r => exact ⟨_, _, 𝒜.complexHom_tmul R J hJ z r⟩
  | add x y hx hy =>
    obtain ⟨a, b, h⟩ := hx
    obtain ⟨c, d, h'⟩ := hy
    exact ⟨a + c, b + d, by rw [map_add, h, h', map_add, map_add, mul_add]; abel⟩

variable {E} {u w : CliffordAlgebra Q ⊗[F] (F ⊗[ℚ] ℝ)} (hu : u ∈ tensorVectors F Q (F ⊗[ℚ] ℝ))
  (hw : w ∈ tensorVectors F Q (F ⊗[ℚ] ℝ)) {J : E ⊗[F] (F ⊗[ℚ] ℝ)}
  (hJu : Algebra.TensorProduct.map E.val (AlgHom.id F _) J = u * w) (hJ : J * J = -1)
  {e : F ⊗[ℚ] ℝ}

include hu hw hJu in
/-- The homomorphism `a + b i ↦ a + b J`, for `J = u w` a product of two vectors, has values in
`formPoints`, on the part cut out by an idempotent of `F ⊗ ℝ`. -/
theorem torusHom_mem_formPoints (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R]
    (z : (ℂ ⊗[ℝ] R)ˣ) (h1 h2) :
    (AlgebraFamily.restriction F E).torusHom R J hJ (1 ⊗ₜ e) h1 h2 z ∈
      formPoints E (F ⊗[ℚ] R) := by
  set 𝒜 := AlgebraFamily.restriction F E
  set i := Algebra.TensorProduct.map E.val (AlgHom.id F (F ⊗[ℚ] R))
  set φ := Algebra.TensorProduct.map (AlgHom.id F (CliffordAlgebra Q))
    (Algebra.TensorProduct.map (AlgHom.id F F) (AlgebraFamily.realMap R).hom)
  have hs : ∀ t : F ⊗[ℚ] R, tensorScalars F Q (F ⊗[ℚ] R) (1 ⊗ₜ t) = 1 ⊗ₜ t := fun t => by
    simp [tensorScalars]
  have hi : ∀ t : F ⊗[ℚ] R, i (1 ⊗ₜ t) = 1 ⊗ₜ t := fun t => by simp [i]
  have hiJ : i (𝒜.map (AlgebraFamily.realMap R) J) = φ u * φ w :=
    (map_val_map (AlgebraFamily.realMap R) J).trans ((congrArg φ hJu).trans (map_mul φ u w))
  obtain ⟨e', he'⟩ : ∃ e' : F ⊗[ℚ] R,
    𝒜.map (AlgebraFamily.realMap R) (1 ⊗ₜ e) = 1 ⊗ₜ e' := ⟨_, rfl⟩
  have key : ∀ z : (ℂ ⊗[ℝ] R)ˣ, ∃ a b : F ⊗[ℚ] R, i (𝒜.torusHom R J hJ (1 ⊗ₜ e) h1 h2 z) =
      tensorScalars F Q (F ⊗[ℚ] R) (1 ⊗ₜ a) +
        φ u * φ w * tensorScalars F Q (F ⊗[ℚ] R) (1 ⊗ₜ b) := fun z => by
    obtain ⟨a, b, h⟩ := exists_complexHom_eq 𝒜 R hJ z
    refine ⟨(1 ⊗ₜ a) * e' + (1 - e'), (1 ⊗ₜ b) * e', ?_⟩
    have h3 : ∀ r : R, 𝒜.scalar (.of ℚ R) r = 1 ⊗ₜ (1 ⊗ₜ r) := fun _ => rfl
    have h4 : i (𝒜.torusHom R J hJ (1 ⊗ₜ e) h1 h2 z) = (i (1 ⊗ₜ (1 ⊗ₜ a)) +
        i (𝒜.map (AlgebraFamily.realMap R) J) * i (1 ⊗ₜ (1 ⊗ₜ b))) * i (1 ⊗ₜ e') +
          (1 - i (1 ⊗ₜ e')) := by
      rw [AlgebraFamily.torusHom_apply, h, he', h3, h3, map_add, map_mul, map_add, map_mul, map_sub,
        map_one]
    rw [h4, hi, hi, hi, hiJ, hs, hs, tmul_add, tmul_sub, ← Algebra.TensorProduct.one_def, add_mul,
      mul_assoc _ (1 ⊗ₜ (1 ⊗ₜ b))]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    abel
  obtain ⟨a, b, hab⟩ := key z
  obtain ⟨c, d, hcd⟩ := key z⁻¹
  refine ⟨(Group.isUnit z).map _, ?_⟩
  change Normalizes _ (i _)
  rw [hab]
  refine normalizes_tensorVectors (map_mem_tensorVectors _ hu) (map_mem_tensorVectors _ hw)
    (c := 1 ⊗ₜ c) (d := 1 ⊗ₜ d) ?_ ?_
  · rw [← hab, ← hcd, ← map_mul i, ← map_mul, mul_inv_cancel, map_one, map_one]
  · rw [← hab, ← hcd, ← map_mul i, ← map_mul, inv_mul_cancel, map_one, map_one]

include hu hw hJu hJ in
/-- For vectors `u`, `w` over `F ⊗ ℝ` whose product `J` lies in `E ⊗ ℝ` and satisfies `J² = -1`, and
an idempotent `e` of `F ⊗ ℝ`: there is a homomorphism `h : 𝕊 → G_ℝ` with `h(a + b i) = a + b J` on
the part cut out by `e`, and `h = 1` on the other part. -/
theorem exists_formHom (he : e * e = e) :
    ∃ h : DeligneHom (formGroup E), ∀ z : ℂˣ,
      (formGroupPoints E (.of ℚ ℝ) (h.toFun z) : E ⊗[F] (F ⊗[ℚ] ℝ)) =
        (1 ⊗ₜ (1 ⊗ₜ (z : ℂ).re) + J * 1 ⊗ₜ (1 ⊗ₜ (z : ℂ).im)) * 1 ⊗ₜ e + (1 - 1 ⊗ₜ e) := by
  have h1 : (1 : E) ⊗ₜ[F] e * 1 ⊗ₜ e = 1 ⊗ₜ e := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he]
  have h2 : (1 : E) ⊗ₜ[F] e * J = J * 1 ⊗ₜ e := by
    let := Algebra.TensorProduct.rightAlgebra (R := F) (A := E) (B := F ⊗[ℚ] ℝ)
    exact Algebra.commutes e J
  exact ⟨(AlgebraFamily.restriction F E).deligneHom J hJ (1 ⊗ₜ e) h1 h2
    (map_mem_formPoints E) fun R _ _ _ z => torusHom_mem_formPoints hu hw hJu hJ R z h1 h2,
    (AlgebraFamily.restriction F E).coe_deligneHom_toFun J hJ (1 ⊗ₜ e) h1 h2
      (map_mem_formPoints E) fun R _ _ _ z => torusHom_mem_formPoints hu hw hJu hJ R z h1 h2⟩

end ComplementaryLemmas.ShimuraClassical
