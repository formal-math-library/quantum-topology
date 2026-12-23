/-
The quotient of a general linear group by a closed linearly reductive subgroup is affine.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction
import Canon.Lemmas.InvariantTheory.Comodule.Finiteness

/-!
# The affine quotient `GL_n / G`

Let `c` be an `n × n` matrix of coefficients generating a commutative Hopf algebra `H` over a
field `k`, that is, a closed embedding of `G = Spec H` in `GL_n`. Then `G` acts on `GL_n` by
right translation, `x ↦ x c`, and this action is free. If `H` has a normalised integral, then the
invariant functions form a finitely generated algebra `B`, the coordinate ring of `GL_n` is
faithfully flat over `B` and the shear map is bijective: `GL_n → Spec B` is a `G`-torsor, so the
quotient `GL_n / G` is affine and of finite type.
-/

noncomputable section

open TensorProduct Coalgebra Module.GeneralLinearBasis

universe u

namespace HopfAlgebra.GeneralLinearQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

variable (k n) in
/-- The coordinate function `x_{ij}` of the general linear group. -/
def entry (i j : Fin n) : CoordRing k n :=
  Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))

/-- Two algebra maps out of the coordinate ring of `GL_n` that agree on the entries `x_{ij}` are
equal. -/
theorem algHom_ext {Y : Type u} [CommRing Y] [Algebra k Y] {f g : CoordRing k n →ₐ[k] Y}
    (h : ∀ i j, f (entry k n i j) = g (entry k n i j)) : f = g :=
  (points k n Y).injective (Units.ext (Matrix.ext h))

/-- The universal invertible matrix. -/
def universalMatrix (k : Type u) [Field k] (n : ℕ) : (Matrix (Fin n) (Fin n) (CoordRing k n))ˣ :=
  points k n _ (AlgHom.id k _)

/-- The entries of the universal matrix are the functions `x_{ij}`. -/
theorem universalMatrix_apply (i j : Fin n) :
    (universalMatrix k n : Matrix (Fin n) (Fin n) (CoordRing k n)) i j = entry k n i j :=
  rfl

/-- A generating matrix of coefficients as an invertible matrix. -/
def comatrixUnit : (Matrix (Fin n) (Fin n) H)ˣ where
  val := Matrix.of c
  inv := Matrix.of fun i j ↦ HopfAlgebra.antipode k (c i j)
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_mul_antipode]
  inv_val := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_antipode_mul]

/-- Right translation `x ↦ x c` on functions. -/
def translate : CoordRing k n →ₐ[k] CoordRing k n ⊗[k] H :=
  (points k n (CoordRing k n ⊗[k] H)).symm
    (Units.map ((Algebra.TensorProduct.includeLeft :
        CoordRing k n →ₐ[k] CoordRing k n ⊗[k] H).toRingHom.mapMatrix).toMonoidHom
      (universalMatrix k n) *
    Units.map ((Algebra.TensorProduct.includeRight :
        H →ₐ[k] CoordRing k n ⊗[k] H).toRingHom.mapMatrix).toMonoidHom (comatrixUnit hc))

/-- Right translation on an entry: `x_{ij} ↦ ∑ x_{il} ⊗ c_{lj}`. -/
theorem translate_entry (i j : Fin n) :
    translate hc (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] c l j := by
  refine (points_symm_apply (k := k) _ _ false i j).trans ?_
  simp [Matrix.mul_apply, universalMatrix_apply, comatrixUnit]

/-- The coaction of right translation. -/
def coaction : RightComodule k H (CoordRing k n) :=
  RightComodule.ofAlgHom (translate hc)
    (by
      have key : (Algebra.TensorProduct.assoc k k k (CoordRing k n) H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (translate hc) (AlgHom.id k H)).comp (translate hc)) =
          (Algebra.TensorProduct.map (AlgHom.id k (CoordRing k n))
            (Bialgebra.comulAlgHom k H)).comp (translate hc) := by
        refine algHom_ext (k := k) (Y := CoordRing k n ⊗[k] (H ⊗[k] H)) fun i j ↦ ?_
        simp [translate_entry, hc.1, sum_tmul, tmul_sum]
        exact Finset.sum_comm
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun key a)
    (by
      have key : (Algebra.TensorProduct.rid k k (CoordRing k n)).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k (CoordRing k n))
            (Bialgebra.counitAlgHom k H)).comp (translate hc)) = AlgHom.id k _ := by
        refine algHom_ext fun i j ↦ ?_
        simp [translate_entry, hc.2]
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun key a)

/-- Right translation is a comodule algebra. -/
theorem isAlgebraCoaction : (coaction hc).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- The coaction on an entry. -/
theorem coaction_entry (i j : Fin n) :
    (coaction hc).coact (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] c l j :=
  translate_entry hc i j

/-- Right translation by a closed subgroup is free: the shear map is onto. -/
theorem surjective_shear
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    Function.Surjective (isAlgebraCoaction hc).shear := by
  refine (isAlgebraCoaction hc).surjective_shear_of_adjoin htop ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let Y := ((universalMatrix k n)⁻¹ : (Matrix (Fin n) (Fin n) (CoordRing k n))ˣ).val
  have hY : ∀ m, ∑ l, Y i l * entry k n l m = if i = m then 1 else 0 := fun m ↦ by
    have := congrFun (congrFun (universalMatrix k n).inv_mul i) m
    simpa [Y, Matrix.mul_apply, Matrix.one_apply, universalMatrix_apply] using this
  refine ⟨∑ l, Y i l ⊗ₜ entry k n l j, ?_⟩
  simp only [map_sum, RightComodule.IsAlgebraCoaction.shear_tmul, coaction_entry, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_comm]
  simp only [← sum_tmul, hY, ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end HopfAlgebra.GeneralLinearQuotient

namespace HopfAlgebra

open GeneralLinearQuotient

/-- A linearly reductive affine group of finite type over a field is a closed subgroup of some
`GL_n` with affine quotient: for a finitely generated commutative Hopf algebra with a normalised
integral there is a free coaction on the coordinate ring `A` of some `GL_n` whose invariants `B`
are of finite presentation, with `A` faithfully flat over `B` and bijective shear map. -/
theorem exists_affine_generalLinearQuotient {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (n : ℕ) (P : RightComodule k H (CoordRing k n)) (hP : P.IsAlgebraCoaction),
      Algebra.FinitePresentation k hP.invariantSubalgebra ∧
      Module.FaithfullyFlat hP.invariantSubalgebra (CoordRing k n) ∧
      Function.Bijective hP.shear := by
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  have hfree := surjective_shear hc htop
  refine ⟨n, coaction hc, isAlgebraCoaction hc, ?_,
    (isAlgebraCoaction hc).faithfullyFlat hμ hfree,
    (isAlgebraCoaction hc).bijective_shear hμ hfree⟩
  have : Algebra.FiniteType k (isAlgebraCoaction hc).invariantSubalgebra :=
    (Subalgebra.fg_iff_finiteType _).1 (RightComodule.fg_invariantSubalgebra _ hμ)
  exact Algebra.FinitePresentation.of_finiteType.1 this

end HopfAlgebra
