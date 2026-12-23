import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualToriConj
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoPoints

/-!
# `GL₂` is dual to itself

The root datum of `GL₂` is isomorphic to its dual, so the diagonal torus of `GL₂` is in duality with
itself, also with the Frobenius endomorphism that raises the matrix entries to the power `q`.
-/

noncomputable section

open HopfAlgebra HopfPoint ReductivePinningSanity.GL2

namespace ComplementaryLemmas.GLTwoFrobenius

/-- The characters of the diagonal torus of `GL₂` as pairs of integers. -/
def coordinates : Module.Dual ℤ (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun χ := (χ (1, 0), χ (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := v.1 • e₁ + v.2 • e₂
  left_inv χ := LinearMap.prod_ext (LinearMap.ext_ring (by simp)) (LinearMap.ext_ring (by simp))
  right_inv v := by simp

theorem apply_eq (χ : Module.Dual ℤ (ℤ × ℤ)) (v : ℤ × ℤ) :
    χ v = v.1 * χ (1, 0) + v.2 * χ (0, 1) := by
  have h : v = v.1 • ((1 : ℤ), (0 : ℤ)) + v.2 • ((0 : ℤ), (1 : ℤ)) := by simp
  conv_lhs => rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

variable (k : Type) [Field k]

/-- The diagonal torus of `GL₂` with the dual root datum. -/
def dualSplitting : SplitReductiveGroup k (GLTwo k) Bool (ℤ × ℤ) XG :=
  renameSplitting (split k) gl2Datum.flip coordinates coordinates.symm
    (fun χ v => by
      change (v.1 • e₁ + v.2 • e₂ : Module.Dual ℤ (ℤ × ℤ)) (χ (1, 0), χ (0, 1)) = χ v
      rw [apply_eq χ v]
      simp)
    (fun i => by cases i <;> rfl)
    (fun i => by cases i <;> exact LinearMap.prod_ext (LinearMap.ext_ring rfl) (LinearMap.ext_ring rfl))

variable (p f : ℕ) [hp : Fact p.Prime] [CharP k p]

omit hp [CharP k p] in
theorem torus_x (i j : Fin 2) : (split k).torus (GLTwo.x i j) =
    ![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]] i j :=
  torusAlgHom_x i j

theorem torus_frobenius (h : GLTwo k) : (split k).torus (frobenius k p f h) =
    AddMonoidAlgebra.mapDomain (DistribSMul.toAddMonoidHom XG (p ^ f)) ((split k).torus h) := by
  have key : ((split k).torus : GLTwo k →ₐ[k] AddMonoidAlgebra k XG).comp
      (frobenius k p f : GLTwo k →ₐ[k] GLTwo k) =
      (AddMonoidAlgebra.mapDomainAlgHom k k (DistribSMul.toAddMonoidHom XG (p ^ f))).comp
        ((split k).torus : GLTwo k →ₐ[k] AddMonoidAlgebra k XG) := GLTwo.algHom_ext fun i j => by
    change (split k).torus (frobenius k p f (GLTwo.x i j)) =
      AddMonoidAlgebra.mapDomain (DistribSMul.toAddMonoidHom XG (p ^ f)) ((split k).torus (GLTwo.x i j))
    rw [frobenius_x, map_pow, torus_x]
    fin_cases i <;> fin_cases j <;> simp [AddMonoidAlgebra.single_pow, hp.out.ne_zero]
  exact DFunLike.congr_fun key h

omit hp [CharP k p] in
theorem mapDomain_smul_comm {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] (q : ℕ) (a : X →+ X')
    (b : AddMonoidAlgebra k X) :
    AddMonoidAlgebra.mapDomain a (AddMonoidAlgebra.mapDomain (DistribSMul.toAddMonoidHom X q) b) =
      AddMonoidAlgebra.mapDomain (DistribSMul.toAddMonoidHom X' q) (AddMonoidAlgebra.mapDomain a b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [hx, hy, AddMonoidAlgebra.mapDomain_add]
  | single x r => simp

/-- The diagonal torus of `GL₂` is dual to itself. -/
def dualTori : DualTori (frobenius k p f) (frobenius k p f) Bool XG (ℤ × ℤ) where
  splitting := split k
  splitting' := dualSplitting k
  rootDatum_eq := rfl
  frobenius := DistribSMul.toAddMonoidHom _ (p ^ f)
  frobenius' := DistribSMul.toAddMonoidHom _ (p ^ f)
  torus_apply := torus_frobenius k p f
  torus_apply' h := by
    change AddMonoidAlgebra.mapDomain (coordinates : XG →+ ℤ × ℤ) ((split k).torus (frobenius k p f h)) =
      AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain (coordinates : XG →+ ℤ × ℤ)
        ((split k).torus h))
    rw [torus_frobenius, mapDomain_smul_comm]
  adjoint χ v := by
    change ((p ^ f : ℕ) • χ) v = χ ((p ^ f : ℕ) • v)
    rw [map_nsmul, LinearMap.smul_apply]

/-- `GL₂` with its Frobenius endomorphism and the dual root datum, the dual group of `GL₂`. -/
abbrev dualWithFrobenius [IsAlgClosed k] (hf : 1 ≤ f) :
    ReductiveGroupWithFrobenius k (GLTwo k) Bool (ℤ × ℤ) XG where
  group := dualSplitting k
  frobenius := frobenius k p f
  q := p ^ f
  isFrobenius := isFrobeniusEndomorphism_frobenius k p f hf

end ComplementaryLemmas.GLTwoFrobenius

end
