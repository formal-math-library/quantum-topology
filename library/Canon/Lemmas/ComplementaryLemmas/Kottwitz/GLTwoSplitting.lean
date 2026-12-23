import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Corepresentable
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Exponent

/-!
# The splitting of `GL₂`

* `ComplementaryLemmas.Kottwitz.GLTwo.splitting`: the splitting by the diagonal torus.
* `ComplementaryLemmas.Kottwitz.GLTwo.generator`: the generator of `π₁(GL₂)_Γ = ℤ`.
-/

open CategoryTheory HopfAlgebra ReductivePinningSanity.GL2

noncomputable section

namespace ComplementaryLemmas.Kottwitz.GLTwo

section Points

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]

/-- The matrix of a point of `GL₂`. -/
def toMatrix : Points k (GL2 k) R →* Matrix (Fin 2) (Fin 2) R where
  toFun p := Matrix.of fun i j => p.val.ofConv (x i j)
  map_one' := by
    ext i j
    refine (congrArg (algebraMap k R) (counit_x i j)).trans ?_
    rw [Matrix.one_apply]
    split <;> simp only [map_one, map_zero]
  map_mul' p q := by
    ext i j
    exact mul_val p q i j

/-- The points of `GL₂` are the invertible matrices. -/
def pointsEquiv : Points k (GL2 k) R ≃* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  MulEquiv.ofBijective (toMatrix k R).toHomUnits <| by
    constructor
    · intro p q h
      have h' : toMatrix k R p = toMatrix k R q := congrArg Units.val h
      exact point_ext fun i j => congrFun (congrFun h' i) j
    · intro g
      have hg : IsUnit (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by
        rw [← Matrix.det_fin_two]
        exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
      refine ⟨Points.ofAlgHom k (GL2 k) (liftGL2 g.1 hg), Units.ext (Matrix.ext fun i j => ?_)⟩
      exact liftGL2_x g.1 hg i j

theorem pointsEquiv_symm_apply (g : (Matrix (Fin 2) (Fin 2) R)ˣ) (i j : Fin 2) :
    ((pointsEquiv k R).symm g).val.ofConv (x i j) = g.1 i j := by
  have h : toMatrix k R ((pointsEquiv k R).symm g) = g.1 :=
    congrArg Units.val ((pointsEquiv k R).apply_symm_apply g)
  exact congrFun (congrFun h i) j

end Points

/-- The invertible matrix of a transvection. -/
def transvectionUnit {R : Type} [CommRing R] {i j : Fin 2} (hij : i ≠ j) (c : R) :
    (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by rw [Matrix.transvection_mul_transvection_same _ _ hij, add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same _ _ hij, neg_add_cancel,
    Matrix.transvection_zero]

/-- The invertible diagonal matrix. -/
def diagonalUnit {R : Type} [CommRing R] : (Fin 2 → Rˣ) →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun d :=
    { val := Matrix.diagonal fun i => (d i : R)
      inv := Matrix.diagonal fun i => ((d i)⁻¹ : Rˣ)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg _ (funext fun i => (d i).mul_inv)
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg _ (funext fun i => (d i).inv_mul) }
  map_one' := Units.ext Matrix.diagonal_one
  map_mul' d e := Units.ext (Matrix.diagonal_mul_diagonal _ _).symm

theorem map_diagonalUnit {L R S : Type} [CommRing L] [CommRing R] [Algebra L R] [CommRing S]
    [Algebra L S] (φ : R →ₐ[L] S) (i : Fin 2) (x : Rˣ) :
    Units.map (φ.toRingHom.mapMatrix (m := Fin 2)).toMonoidHom (diagonalUnit (Pi.mulSingle i x)) =
      diagonalUnit (Pi.mulSingle i (Units.map (φ : R →* S) x)) := by
  refine Units.ext ((Matrix.diagonal_map (map_zero φ)).trans ?_)
  exact congrArg Matrix.diagonal (funext fun j => congrArg Units.val
    (Pi.apply_mulSingle (fun _ => Units.map (φ : R →* S)) (fun _ => map_one _) i x j))

variable (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]

/-- The group functor `GL₂` over `F`. -/
abbrev group : CommAlgCat.{0} F ⥤ GrpCat.{0} := Module.GeneralLinearBasis.matrixUnits F 2

/-- The splitting of `GL₂` by the diagonal torus. -/
def splitting : GeometricSplitting (group F) Ω Bool XG (ℤ × ℤ) where
  isCorepresentable :=
    isCorepresentable_of_universalPoint (Module.GeneralLinearBasis.universalPoint F 2)
  coord := GL2 Ω
  split := gl2Split
  points R _ _ _ _ := (pointsEquiv Ω R).symm
  points_map R S _ _ _ _ _ _ _ _ φ g := point_ext fun i j =>
    (pointsEquiv_symm_apply Ω S _ i j).trans
      (congrArg φ (pointsEquiv_symm_apply Ω R g i j).symm)

/-- The cocharacter `(a, b)` is `z ↦ diag(z ^ a, z ^ b)`. -/
theorem cocharacterValue_apply (y : ℤ × ℤ) (z : Ωˣ) :
    Units.val (α := Matrix (Fin 2) (Fin 2) Ω) ((splitting F Ω).cocharacterValue y z) =
      Matrix.diagonal ![((z ^ y.1 : Ωˣ) : Ω), ((z ^ y.2 : Ωˣ) : Ω)] := by
  ext i j
  refine (torusPoint_val _ (x i j)).trans ?_
  rw [torusAlgHom_x]
  fin_cases i <;> fin_cases j
  · simp [AddMonoidAlgebra.lift_single, HopfAlgebra.cocharacterPoint]
    rfl
  · simp
  · simp
  · simp [AddMonoidAlgebra.lift_single, HopfAlgebra.cocharacterPoint]
    rfl

/-- The determinant. -/
def det (R : CommAlgCat.{0} F) : (group F).obj R →* Rˣ :=
  Units.map (Matrix.detMonoidHom (n := Fin 2) (R := R))

theorem det_map {R S : CommAlgCat.{0} F} (φ : R ⟶ S) (g : (group F).obj R) :
    det F S (((group F).map φ).hom g) = Units.map (φ.hom : R →* S) (det F R g) :=
  Units.ext (RingHom.map_det φ.hom.toRingHom (Units.val (α := Matrix (Fin 2) (Fin 2) R) g)).symm

/-- The determinant of the cocharacter `(a, b)` is `z ^ (a + b)`. -/
theorem det_cocharacterValue (y : ℤ × ℤ) (z : Ωˣ) :
    det F (.of F Ω) ((splitting F Ω).cocharacterValue y z) =
      z ^ (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) y := by
  have h := congrArg Matrix.det (cocharacterValue_apply F Ω y z)
  rw [Matrix.det_diagonal, Fin.prod_univ_two] at h
  exact Units.ext (h.trans (congrArg Units.val (zpow_add z y.1 y.2)).symm)

/-- The class of the cocharacter `z ↦ diag(z, 1)`. -/
abbrev generator : (splitting F Ω).FundamentalCoinvariants :=
  (splitting F Ω).split.rootDatum.cocharacterImage (splitting F Ω).cocharacterGaloisRep (1, 0)

/-- The class of the cocharacter `(a, b)` is `a + b` times the generator. -/
theorem cocharacterImage_eq (y : ℤ × ℤ) :
    (splitting F Ω).split.rootDatum.cocharacterImage (splitting F Ω).cocharacterGaloisRep y =
      (y.1 + y.2) • generator F Ω := by
  refine Eq.trans ?_ (map_smul (Submodule.mkQ _) _ _)
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left ?_)
  have h : y - (y.1 + y.2) • ((1, 0) : ℤ × ℤ) = y.2 • gl2Datum.coroot false := by
    ext <;> simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩)

/-- The generator of `π₁(GL₂)_Γ = ℤ` has infinite order. -/
theorem smul_generator_eq_zero [Infinite Ω] {n : ℤ} (h : n • generator F Ω = 0) : n = 0 := by
  have h1 := congrArg (exponent (splitting F Ω) (det F) (det_map F) _ (det_cocharacterValue F Ω)
    fun i => by cases i <;> rfl) h
  rw [map_smul, map_zero] at h1
  exact (mul_one n).symm.trans h1

end ComplementaryLemmas.Kottwitz.GLTwo
