import Canon.AlgebraicGeometry.Group.Reductive
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.SpecialLinearBorel

/-!
# The universal torus quotient of the upper triangular matrices

The upper left entry is a homomorphism from the upper triangular matrices of determinant one to the
multiplicative group. Over a field with more than three elements it is the quotient by the derived
group: the unitriangular matrices are commutators.

## Main results

* `isTorus_units`: the multiplicative group is a torus.
* `isQuotientByDerivedGroup_toUnits`: the upper left entry is the quotient by the derived group.
-/

universe u

noncomputable section

open CategoryTheory

namespace ComplementaryLemmas.SpecialLinearBorel

variable (K : Type u) [Field K]

/-- The multiplicative group. -/
def units : CommAlgCat.{u} K ⥤ CommGrpCat.{u} where
  obj R := .of Rˣ
  map f := CommGrpCat.ofHom (Units.map f.hom.toRingHom.toMonoidHom)

/-- The multiplicative group is a torus. -/
theorem isTorus_units : AlgebraicTorus.IsTorus (units K) :=
  ⟨(AlgebraicGeometry.AffineGroupScheme.multiplicativeGroupCorepresentableBy K).isCorepresentable,
    K, inferInstance, inferInstance, 1, inferInstance, inferInstance,
    fun R _ _ _ _ => (MulEquiv.funUnique (Fin 1) Rˣ).symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- The upper left entry of an upper triangular matrix. -/
def toUnits : functor K ⟶ units K ⋙ forget₂ CommGrpCat GrpCat where
  app R := GrpCat.ofHom (cornerHom (R := R)).toHomUnits
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

section Ring

variable {R : Type*} [CommRing R]

/-- The diagonal matrix with the upper left entry `a`. -/
def diagonal : Rˣ →* upperTriangular R where
  toFun a := ⟨⟨!![(a : R), 0; 0, (a⁻¹ : Rˣ)], by simp⟩, rfl⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext ?_)
    simp [Matrix.one_fin_two]
  map_mul' a b := by
    refine Subtype.ext (Subtype.ext ?_)
    change _ = !![(a : R), 0; 0, (a⁻¹ : Rˣ)] * !![(b : R), 0; 0, (b⁻¹ : Rˣ)]
    simp [mul_comm]

theorem toHomUnits_diagonal (a : Rˣ) : cornerHom.toHomUnits (diagonal a) = a :=
  Units.ext rfl

/-- Every upper triangular matrix is a unitriangular matrix times a diagonal one. -/
theorem unipotent_mul_diagonal (g : upperTriangular R) :
    unipotent (.ofAdd (g.1.1 0 0 * g.1.1 0 1)) * diagonal (cornerHom.toHomUnits g) = g := by
  have h := det_eq g
  have hd : ((cornerHom.toHomUnits g)⁻¹ : Rˣ).1 = g.1.1 1 1 :=
    Units.inv_eq_of_mul_eq_one_right h
  refine Subtype.ext (Subtype.ext ?_)
  change !![1, g.1.1 0 0 * g.1.1 0 1; 0, 1] *
    !![g.1.1 0 0, 0; 0, ((cornerHom.toHomUnits g)⁻¹ : Rˣ).1] = g.1.1
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination g.1.1 0 1 * h
  · exact (mem_upperTriangular.1 g.2).symm

/-- A homomorphism to a commutative group is trivial on the unitriangular matrices. -/
theorem map_unipotent {A : Type*} [CommGroup A] (φ : upperTriangular R →* A) {t : Rˣ}
    (ht : IsUnit ((t : R) ^ 2 - 1)) (x : R) : φ (unipotent (.ofAdd x)) = 1 := by
  obtain ⟨s, hs⟩ := ht
  have h : diagonal t * unipotent (.ofAdd (s⁻¹ * x)) =
      unipotent (.ofAdd x) * unipotent (.ofAdd (s⁻¹ * x)) * diagonal t := by
    rw [← map_mul, ← ofAdd_add]
    refine Subtype.ext (Subtype.ext ?_)
    change !![(t : R), 0; 0, (t⁻¹ : Rˣ)] * !![1, s⁻¹ * x; 0, 1] =
      !![1, x + s⁻¹ * x; 0, 1] * !![(t : R), 0; 0, (t⁻¹ : Rˣ)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    have h1 := t.mul_inv
    have h2 := s.mul_inv
    rw [hs] at h2
    linear_combination (t⁻¹ : Rˣ) * x * h2 - (t : R) * (s⁻¹ : Rˣ) * x * h1
  have h' := congrArg φ h
  rw [map_mul φ, map_mul φ, map_mul φ, mul_comm, mul_left_inj] at h'
  exact right_eq_mul.1 h'

end Ring

/-- The upper left entry of an upper triangular matrix is the quotient by the derived group. -/
theorem isQuotientByDerivedGroup_toUnits {t : K} (h0 : t ≠ 0) (h1 : t ^ 2 ≠ 1) :
    AlgebraicGroup.IsQuotientByDerivedGroup (toUnits K) := by
  refine ⟨(isTorus_units K).1, fun T _ φ => ?_⟩
  have hd {R : CommAlgCat.{u} K} (g : upperTriangular R) :
      (φ.app R).hom (diagonal (cornerHom.toHomUnits g)) = (φ.app R).hom g := by
    let ψ : upperTriangular R →* T.obj R := (φ.app R).hom
    have ht : IsUnit (((Units.mk0 t h0).map (algebraMap K R).toMonoidHom : R) ^ 2 - 1) := by
      have := (IsUnit.mk0 _ (sub_ne_zero.2 h1)).map (algebraMap K R)
      rwa [map_sub, map_pow, map_one] at this
    have := congrArg ψ (unipotent_mul_diagonal g)
    rwa [map_mul, map_unipotent ψ ht, one_mul] at this
  refine ⟨{ app R := CommGrpCat.ofHom ((φ.app R).hom.comp diagonal), naturality R S f := ?_ },
    ?_, fun ψ hψ => ?_⟩
  · ext a
    refine Eq.trans (congrArg (φ.app S).hom ?_)
      (congrArg (fun χ => GrpCat.Hom.hom χ (diagonal a)) (φ.naturality f))
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact (map_zero f.hom).symm
    · exact (map_zero f.hom).symm
    · rfl
  · ext R g
    exact hd g
  · ext R a
    exact Eq.trans (congrArg (ψ.app R).hom (toHomUnits_diagonal a).symm)
      (congrArg (fun χ => GrpCat.Hom.hom (NatTrans.app χ R) (diagonal a)) hψ)

end ComplementaryLemmas.SpecialLinearBorel
