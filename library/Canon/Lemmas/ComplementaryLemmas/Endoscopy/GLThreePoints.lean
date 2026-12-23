import Canon.Lemmas.AlgebraicGroup.GLThree.Points
import Canon.Lemmas.AlgebraicGroup.GLThree.Split
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Instances.Matrix

/-!
# The complex points of `GL₃`

The complex points of the group scheme `GL₃`, given by its Hopf algebra, are the invertible complex
`3 × 3` matrices. The topology of `GL₃(ℂ)` is the coarsest for which the functions of the Hopf
algebra are continuous, and the points of the torus are the diagonal matrices.
-/

open HopfAlgebra HopfAlgebra.GLThree Matrix

noncomputable section

namespace ComplementaryLemmas.GLThreePoints

/-- The entries of an invertible matrix as continuous functions on `GL₃(ℂ)`. -/
def entry (i j : Fin 3) : C(GL (Fin 3) ℂ, ℂ) :=
  ⟨fun g => g.1 i j, Units.continuous_val.matrix_elem i j⟩

/-- The functions of the Hopf algebra as continuous functions on `GL₃(ℂ)`. -/
def toContinuousMap : GL3 ℂ →ₐ[ℂ] C(GL (Fin 3) ℂ, ℂ) :=
  liftGL3 entry ((ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun g => by
    have h := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rwa [show g.1 = Matrix.of fun i j => g.1 i j from rfl, ← det3_eq_det] at h)

/-- The complex point of `GL₃` with a given invertible matrix. -/
def ofGL (g : GL (Fin 3) ℂ) : Points ℂ (GL3 ℂ) ℂ :=
  Points.ofAlgHom ℂ _ ((ContinuousMap.evalAlgHom ℂ ℂ g).comp toContinuousMap)

/-- The matrix of the point `ofGL g` is `g`. -/
theorem toMatrix_ofGL (g : GL (Fin 3) ℂ) : toMatrix (ofGL g) = g.1 := by
  ext i j
  show toContinuousMap (x i j) g = g.1 i j
  rw [toContinuousMap, liftGL3_x]
  rfl

/-- The complex points of `GL₃` are the invertible matrices. -/
def equiv : GL (Fin 3) ℂ ≃* Points ℂ (GL3 ℂ) ℂ where
  toFun := ofGL
  invFun := (toMatrix (k := ℂ) (R := ℂ)).toHomUnits
  left_inv g := Units.ext (toMatrix_ofGL g)
  right_inv g := toMatrix_injective (toMatrix_ofGL _)
  map_mul' g h := toMatrix_injective (by
    rw [map_mul, toMatrix_ofGL, toMatrix_ofGL, toMatrix_ofGL, Units.val_mul])

/-- The topology of `GL₃(ℂ)` is the coarsest for which the functions of the Hopf algebra are
continuous. -/
theorem isInducing_equiv :
    Topology.IsInducing fun (g : GL (Fin 3) ℂ) (h : GL3 ℂ) => (equiv g).val.ofConv h := by
  let m (φ : GL3 ℂ → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => φ (x i j)
  have hm : Continuous m := continuous_matrix fun i j => continuous_apply _
  refine .of_comp (continuous_pi fun h => (toContinuousMap h).continuous)
    (g := fun φ => (m φ, MulOpposite.op (φ dinv • (m φ).adjugate)))
    (hm.prodMk (MulOpposite.continuous_op.comp ((continuous_apply _).smul hm.matrix_adjugate))) ?_
  convert Units.isInducing_embedProduct using 1
  funext g
  have h1 : m (fun h => (equiv g).val.ofConv h) = g.1 := toMatrix_ofGL g
  have h2 : g.1.det * (equiv g).val.ofConv dinv = 1 := by
    have h := congrArg (equiv g).val.ofConv (det_mul_dinv (k := ℂ))
    rwa [map_mul, map_one, map_det3, det3_eq_det, show Matrix.of (fun i j =>
      (equiv g).val.ofConv (x i j)) = g.1 from h1] at h
  refine Prod.ext h1 (congrArg MulOpposite.op ?_)
  show (equiv g).val.ofConv dinv • (m fun h => (equiv g).val.ofConv h).adjugate = (g⁻¹).1
  rw [h1, coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv, eq_inv_of_mul_eq_one_right h2]

/-- The point of the torus with coordinates `t` is the diagonal matrix with entries `t`. -/
theorem equiv_eq_torusPoint_iff (g : GL (Fin 3) ℂ) (t : Multiplicative XG →* ℂ) :
    equiv g = torusPoint ((gl3Split (k := ℂ)).torus : GL3 ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ XG) t ↔
      g.1 = Matrix.diagonal fun a => t (.ofAdd (e a)) := by
  rw [← toMatrix_injective.eq_iff, gl3Split_torus, toMatrix_torusPoint]
  exact Eq.congr_left (toMatrix_ofGL g)

/-- The value of the root `e_a - e_b` at a point of the torus is the quotient of the diagonal
entries with indices `a` and `b`. -/
theorem apply_root (t : Multiplicative XG →* ℂ) (r : Fin 6) :
    t (.ofAdd (RootPairingExamples.gl3.root r)) =
      t (.ofAdd (e (pos r).1)) / t (.ofAdd (e (pos r).2)) := by
  rw [gl3_root_eq, ofAdd_sub]
  show (t.toHomUnits _ : ℂ) = t.toHomUnits _ / t.toHomUnits _
  rw [map_div, Units.val_div_eq_div_val]

/-- The torus of diagonal matrices in `GL₃(ℂ)`. -/
def diagonalTorus : Subgroup (GL (Fin 3) ℂ) :=
  (Units.map (diagonalRingHom (Fin 3) ℂ).toMonoidHom).range

/-- The character of `ℤ³` with the values `d` on the standard basis. -/
def character (d : Fin 3 → ℂˣ) : Multiplicative XG →* ℂ where
  toFun y := ((d 0 ^ y.toAdd.1 * d 1 ^ y.toAdd.2.1 * d 2 ^ y.toAdd.2.2 : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' y y' := by
    rw [← Units.val_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add,
      zpow_add, zpow_add, zpow_add]
    exact congrArg Units.val (by ac_rfl)

/-- The values of `character d` on the standard basis. -/
theorem character_e (d : Fin 3 → ℂˣ) (a : Fin 3) : character d (.ofAdd (e a)) = d a := by
  fin_cases a <;> simp [character, e]

/-- The points of the torus are the diagonal matrices. -/
theorem mem_diagonalTorus_iff (g : GL (Fin 3) ℂ) : g ∈ diagonalTorus ↔
    ∃ t : Multiplicative XG →* ℂ, equiv g =
      torusPoint ((gl3Split (k := ℂ)).torus : GL3 ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ XG) t := by
  simp only [equiv_eq_torusPoint_iff]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨character (MulEquiv.piUnits d), ?_⟩
    simp only [character_e]
    rfl
  · rintro ⟨t, ht⟩
    exact ⟨MulEquiv.piUnits.symm fun a => t.toHomUnits (.ofAdd (e a)), Units.ext ht.symm⟩

end ComplementaryLemmas.GLThreePoints
