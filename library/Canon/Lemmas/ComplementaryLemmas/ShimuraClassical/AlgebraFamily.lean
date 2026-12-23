import Canon.AlgebraicGeometry.Shimura.Datum

/-!
# Unit groups of families of algebras, and homomorphisms from the Deligne torus

Many classical groups over `ℚ` are given by their points `E(R)`, a group of units in an `R`-algebra
`M(R)` depending functorially on the commutative `ℚ`-algebra `R`. This file makes a group functor of
such a family, and a homomorphism `h : 𝕊 → G_ℝ` of an element `J ∈ M(ℝ)` with `J² = -1`:
`h(a + b i) = a + b J`, possibly only on the part of `M(ℝ)` cut out by a central idempotent.
-/

open TensorProduct CategoryTheory

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

/-- A functorial family of algebras `M(R)`, `R` running through the commutative `ℚ`-algebras. -/
structure AlgebraFamily (M : CommAlgCat.{0} ℚ → Type) [∀ R, Ring (M R)] where
  /-- The map `M(R) → M(S)` of `f : R → S`. -/
  map : ∀ {R S : CommAlgCat.{0} ℚ}, (R ⟶ S) → M R →+* M S
  map_id : ∀ R x, map (𝟙 R) x = x
  map_comp : ∀ {R S T : CommAlgCat.{0} ℚ} (f : R ⟶ S) (g : S ⟶ T) x,
    map (f ≫ g) x = map g (map f x)
  /-- The scalars `R → M(R)`. -/
  scalar : ∀ R : CommAlgCat.{0} ℚ, R →+* M R
  scalar_comm : ∀ R r x, scalar R r * x = x * scalar R r
  map_scalar : ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) r, map f (scalar R r) = scalar S (f.hom r)

namespace AlgebraFamily

variable {M : CommAlgCat.{0} ℚ → Type} [∀ R, Ring (M R)] (𝒜 : AlgebraFamily M)

/-- The group functor `R ↦ {x ∈ M(R)ˣ : x, x⁻¹ ∈ E(R)}`. -/
def groupFunctor (E : ∀ R, Submonoid (M R))
    (hE : ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S), ∀ x ∈ E R, 𝒜.map f x ∈ E S) :
    CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (E R).units
  map {R S} f := GrpCat.ofHom (((Units.map (𝒜.map f : M R →* M S)).comp
    (E R).units.subtype).codRestrict (E S).units fun x => ⟨hE f _ x.2.1, hE f _ x.2.2⟩)
  map_id R := by
    ext x : 3
    exact Units.ext (𝒜.map_id R _)
  map_comp f g := by
    ext x : 3
    exact Units.ext (𝒜.map_comp f g _)

/-- The inclusion of the points of `groupFunctor` in `M(R)`. -/
def groupFunctorVal {E : ∀ R, Submonoid (M R)}
    (hE : ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S), ∀ x ∈ E R, 𝒜.map f x ∈ E S)
    (R : CommAlgCat.{0} ℚ) : (𝒜.groupFunctor E hE).obj R →* M R :=
  (Units.coeHom (M R)).comp (E R).units.subtype

/-- The points of `groupFunctor` are the given ones, when these are closed under inverses. -/
def groupFunctorPoints {E : ∀ R, Submonoid (M R)}
    (hE : ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S), ∀ x ∈ E R, 𝒜.map f x ∈ E S)
    (hinv : ∀ R, ∀ x ∈ E R, ∃ y ∈ E R, x * y = 1 ∧ y * x = 1) (R : CommAlgCat.{0} ℚ) :
    (𝒜.groupFunctor E hE).obj R ≃* E R where
  toFun x := ⟨(x.1 : M R), x.2.1⟩
  invFun x := ⟨⟨x.1, (hinv R x x.2).choose, (hinv R x x.2).choose_spec.2.1,
    (hinv R x x.2).choose_spec.2.2⟩, x.2, (hinv R x x.2).choose_spec.1⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

section ComplexHom

variable (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R]

/-- The structure map `ℝ → R` of a commutative `ℝ`-algebra, as a map of `ℚ`-algebras. -/
def realMap : CommAlgCat.of ℚ ℝ ⟶ CommAlgCat.of ℚ R :=
  CommAlgCat.ofHom ((Algebra.ofId ℝ R).restrictScalars ℚ)

variable (J : M (.of ℚ ℝ)) (hJ : J * J = -1)

/-- For `J ∈ M(ℝ)` with `J² = -1`, the ring homomorphism `ℂ ⊗ R → M(R)`,
`(a + b i) ⊗ r ↦ (a + b J) r`. -/
def complexHom : ℂ ⊗[ℝ] R →+* M (.of ℚ R) :=
  letI : Algebra R (M (.of ℚ R)) := (𝒜.scalar (.of ℚ R)).toAlgebra' (𝒜.scalar_comm (.of ℚ R))
  letI : Algebra ℝ (M (.of ℚ R)) := Algebra.compHom _ (algebraMap ℝ R)
  haveI : IsScalarTower ℝ R (M (.of ℚ R)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  (Algebra.TensorProduct.lift (Complex.liftAux (𝒜.map (realMap R) J)
    (by rw [← map_mul, hJ, map_neg, map_one])) (IsScalarTower.toAlgHom ℝ R (M (.of ℚ R)))
    fun _ r => (Algebra.commutes r _).symm).toRingHom

/-- `complexHom` on a pure tensor: `z ⊗ r ↦ (Re z + J Im z) r`. -/
theorem complexHom_tmul (z : ℂ) (r : R) :
    𝒜.complexHom R J hJ (z ⊗ₜ r) = 𝒜.scalar (.of ℚ R) (algebraMap ℝ R z.re * r) +
      𝒜.map (realMap R) J * 𝒜.scalar (.of ℚ R) (algebraMap ℝ R z.im * r) := by
  let : Algebra R (M (.of ℚ R)) := (𝒜.scalar (.of ℚ R)).toAlgebra' (𝒜.scalar_comm (.of ℚ R))
  let : Algebra ℝ (M (.of ℚ R)) := Algebra.compHom _ (algebraMap ℝ R)
  have : IsScalarTower ℝ R (M (.of ℚ R)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : ∀ x : ℝ, algebraMap ℝ (M (.of ℚ R)) x = 𝒜.scalar (.of ℚ R) (algebraMap ℝ R x) :=
    fun _ => rfl
  have h2 : ∀ x : R, algebraMap R (M (.of ℚ R)) x = 𝒜.scalar (.of ℚ R) x := fun _ => rfl
  calc 𝒜.complexHom R J hJ (z ⊗ₜ r)
      = (algebraMap ℝ (M (.of ℚ R)) z.re + z.im • 𝒜.map (realMap R) J) *
          algebraMap R (M (.of ℚ R)) r :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
    _ = _ := by
        rw [Algebra.smul_def, h1, h1, h2, add_mul, ← map_mul, 𝒜.scalar_comm (.of ℚ R) _ (𝒜.map _ J),
          mul_assoc, ← map_mul]

variable {R} in
/-- `complexHom` is natural in the `ℝ`-algebra `R`. -/
theorem map_complexHom {S : Type} [CommRing S] [Algebra ℚ S] [Algebra ℝ S] (f : R →ₐ[ℝ] S)
    (u : ℂ ⊗[ℝ] R) :
    𝒜.map (CommAlgCat.ofHom (f.restrictScalars ℚ)) (𝒜.complexHom R J hJ u) =
      𝒜.complexHom S J hJ (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z r =>
    have hf : realMap R ≫ CommAlgCat.ofHom (f.restrictScalars ℚ) = realMap S :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => f.commutes x)
    have hs : ∀ x : R, 𝒜.map (CommAlgCat.ofHom (f.restrictScalars ℚ)) (𝒜.scalar (.of ℚ R) x) =
        𝒜.scalar (.of ℚ S) (f x) := fun x =>
      𝒜.map_scalar (CommAlgCat.ofHom (f.restrictScalars ℚ)) x
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, complexHom_tmul, complexHom_tmul,
      map_add (𝒜.map _), map_mul (𝒜.map _) (𝒜.map _ J), hs, hs, ← 𝒜.map_comp, hf, map_mul f,
      map_mul f, f.commutes, f.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (e : M (.of ℚ ℝ)) (he : e * e = e) (heJ : e * J = J * e)

/-- The homomorphism `(ℂ ⊗ R)ˣ → M(R)` that is `a + b i ↦ a + b J` on the part cut out by the
idempotent `e` and trivial on the other part. -/
def torusHom : (ℂ ⊗[ℝ] R)ˣ →* M (.of ℚ R) where
  toFun u := 𝒜.complexHom R J hJ u * 𝒜.map (realMap R) e + (1 - 𝒜.map (realMap R) e)
  map_one' := by rw [Units.val_one, map_one, one_mul, add_sub_cancel]
  map_mul' u v := by
    have h1 : 𝒜.map (realMap R) e * 𝒜.map (realMap R) e = 𝒜.map (realMap R) e := by
      rw [← map_mul, he]
    have h2 : ∀ w : ℂ ⊗[ℝ] R, 𝒜.map (realMap R) e * 𝒜.complexHom R J hJ w =
        𝒜.complexHom R J hJ w * 𝒜.map (realMap R) e := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, mul_zero, zero_mul]
      | tmul z r =>
        have hs : ∀ x : R, 𝒜.scalar (.of ℚ R) x * 𝒜.map (realMap R) e =
            𝒜.map (realMap R) e * 𝒜.scalar (.of ℚ R) x := fun x => 𝒜.scalar_comm _ _ _
        rw [complexHom_tmul, mul_add, add_mul, hs, mul_assoc (𝒜.map _ J), hs, ← mul_assoc,
          ← mul_assoc, ← map_mul (𝒜.map _), ← map_mul (𝒜.map _), heJ]
      | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
    set E := 𝒜.map (realMap R) e
    set U := 𝒜.complexHom R J hJ u
    set V := 𝒜.complexHom R J hJ v with hV
    have h3 : E * V = V * E := h2 v
    have h4 : U * E * (V * E) = U * V * E := by
      rw [mul_assoc, ← mul_assoc E, h3, mul_assoc V, h1, mul_assoc]
    have h5 : (1 - E) * (V * E) = 0 := by
      rw [sub_mul, one_mul, ← mul_assoc, h3, mul_assoc, h1, sub_self]
    rw [Units.val_mul, map_mul, add_mul, mul_add, mul_add, h4, h5, zero_add]
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h1]
    abel

/-- The value of `torusHom`: `a + b J` times `e`, plus `1 - e`. -/
theorem torusHom_apply (u : (ℂ ⊗[ℝ] R)ˣ) : 𝒜.torusHom R J hJ e he heJ u =
    𝒜.complexHom R J hJ u * 𝒜.map (realMap R) e + (1 - 𝒜.map (realMap R) e) :=
  rfl

variable {R} in
/-- `torusHom` is natural in the `ℝ`-algebra `R`. -/
theorem map_torusHom {S : Type} [CommRing S] [Algebra ℚ S] [Algebra ℝ S] (f : R →ₐ[ℝ] S)
    (u : (ℂ ⊗[ℝ] R)ˣ) :
    𝒜.map (CommAlgCat.ofHom (f.restrictScalars ℚ)) (𝒜.torusHom R J hJ e he heJ u) =
      𝒜.torusHom S J hJ e he heJ
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f : ℂ ⊗[ℝ] R →* ℂ ⊗[ℝ] S) u) := by
  have hf : realMap R ≫ CommAlgCat.ofHom (f.restrictScalars ℚ) = realMap S :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => f.commutes x)
  rw [torusHom_apply, torusHom_apply, map_add, map_mul, map_sub, map_one, map_complexHom,
    ← 𝒜.map_comp, hf]
  rfl

/-- The homomorphism `h : 𝕊 → G_ℝ` with `h(a + b i) = a + b J` on the part cut out by the idempotent
`e` and `h = 1` on the other part. -/
def deligneHom {E : ∀ R, Submonoid (M R)}
    (hE : ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S), ∀ x ∈ E R, 𝒜.map f x ∈ E S)
    (hmem : ∀ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R] (u : (ℂ ⊗[ℝ] R)ˣ),
      𝒜.torusHom R J hJ e he heJ u ∈ E (.of ℚ R)) :
    ShimuraDatum.DeligneHom (𝒜.groupFunctor E hE) where
  hom :=
    { app := fun R => GrpCat.ofHom
        (letI : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ ℝ)
        { toFun := fun u => ⟨(𝒜.torusHom R J hJ e he heJ).toHomUnits u, hmem R u, hmem R u⁻¹⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun u v => Subtype.ext (map_mul _ u v) })
      naturality := fun R S f => by
        let : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ ℝ)
        let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)
        exact GrpCat.hom_ext (MonoidHom.ext fun u => Subtype.ext (Units.ext
          (𝒜.map_torusHom J hJ e he heJ f.hom u).symm)) }

/-- The structure map `ℝ → ℝ` acts trivially on `M(ℝ)`. -/
theorem map_realMap_real (x : M (.of ℚ ℝ)) : 𝒜.map (realMap ℝ) x = x := by
  have h : realMap ℝ = 𝟙 (CommAlgCat.of ℚ ℝ) := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  rw [h, 𝒜.map_id]

/-- On real points `h(a + b i)` is `a + b J` on the part cut out by `e`, and `1` on the other
part. -/
theorem coe_deligneHom_toFun {E : ∀ R, Submonoid (M R)}
    (hE : ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S), ∀ x ∈ E R, 𝒜.map f x ∈ E S)
    (hmem : ∀ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R] (u : (ℂ ⊗[ℝ] R)ˣ),
      𝒜.torusHom R J hJ e he heJ u ∈ E (.of ℚ R)) (z : ℂˣ) :
    𝒜.groupFunctorVal hE (.of ℚ ℝ) ((𝒜.deligneHom J hJ e he heJ hE hmem).toFun z) =
      (𝒜.scalar (.of ℚ ℝ) (z : ℂ).re + J * 𝒜.scalar (.of ℚ ℝ) (z : ℂ).im) * e + (1 - e) := by
  have h := 𝒜.torusHom_apply ℝ J hJ e he heJ
    (Units.map (Algebra.TensorProduct.rid ℝ ℝ ℂ).symm.toMonoidHom z)
  rw [map_realMap_real] at h
  refine h.trans ?_
  have h1 : 𝒜.complexHom ℝ J hJ ((z : ℂ) ⊗ₜ 1) =
      𝒜.scalar (.of ℚ ℝ) (z : ℂ).re + J * 𝒜.scalar (.of ℚ ℝ) (z : ℂ).im := by
    rw [complexHom_tmul, map_realMap_real]
    simp
  rw [← h1]
  rfl

end ComplexHom

end AlgebraFamily

end ComplementaryLemmas.ShimuraClassical
