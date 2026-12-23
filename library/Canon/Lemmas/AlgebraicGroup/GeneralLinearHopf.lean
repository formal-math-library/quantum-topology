import Canon.Lemmas.AffineGroup.GeneralLinearQuotient
import Canon.Lemmas.RingTheory.HopfAlgebra.OfPointGroup
import Canon.RingTheory.HopfAlgebra.Points

/-!
# The Hopf algebra of functions on `GL_n` and closed embeddings into it

The coordinate ring of `GL_n` corepresents invertible matrices, so it is a Hopf algebra whose
points multiply as matrices.  An affine group of finite type over a field is a closed subgroup:
a matrix of coefficients that generates its functions gives a surjection of Hopf algebras out of
the coordinate ring of some `GL_n`.

## Main definitions and results

* `Module.GeneralLinearBasis.universalPoint`: the universal invertible matrix.
* `Module.GeneralLinearBasis.pointsMulEquiv`, `Module.GeneralLinearBasis.groupPointsEquiv`: the
  points as a group.
* `HopfAlgebra.exists_surjective_bialgHom_coordRing`: the closed embedding.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct WithConv

namespace Module.GeneralLinearBasis

variable (k : Type u) [CommRing k] (n : ℕ)

/-- Invertible matrices as a group valued functor. -/
def matrixUnits : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix (Fin n) (Fin n) R)ˣ
  map f := GrpCat.ofHom (Units.map f.hom.toRingHom.mapMatrix.toMonoidHom)

/-- The matrix of the coordinates is universal among invertible matrices. -/
def universalPoint : CommAlgCat.UniversalPoint (matrixUnits k n) (CoordRing k n) where
  point := points k n (CoordRing k n) (AlgHom.id k _)
  bijective C := by
    have h : (fun f : CommAlgCat.of k (CoordRing k n) ⟶ C ↦
        (matrixUnits k n).map f (points k n (CoordRing k n) (AlgHom.id k _))) =
        fun f ↦ points k n C f.hom := funext fun f ↦ Units.ext <| Matrix.ext fun i j ↦ rfl
    rw [h]
    exact (points k n C).bijective.comp
      ⟨fun _ _ e ↦ CommAlgCat.hom_ext e, fun g ↦ ⟨CommAlgCat.ofHom g, rfl⟩⟩

/-- The coordinate ring of `GL_n` is a Hopf algebra. -/
instance : HopfAlgebra k (CoordRing k n) := (universalPoint k n).hopfAlgebra

/-- The points of `GL_n` multiply as matrices. -/
def pointsMulEquiv (R : Type u) [CommRing R] [Algebra k R] :
    WithConv (CoordRing k n →ₐ[k] R) ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  (universalPoint k n).pointsEquiv

/-- The matrix of a point. -/
theorem pointsMulEquiv_apply (R : Type u) [CommRing R] [Algebra k R]
    (g : WithConv (CoordRing k n →ₐ[k] R)) :
    pointsMulEquiv k n R g = points k n R g.ofConv :=
  Units.ext <| Matrix.ext fun _ _ ↦ rfl

/-- The group of points of `GL_n` is that of invertible matrices. -/
def groupPointsEquiv (R : Type u) [CommRing R] [Algebra k R] :
    HopfAlgebra.Points k (CoordRing k n) R ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  (Units.mapEquiv (pointsMulEquiv k n R)).trans toUnits.symm

/-- The matrix of an element of the group of points. -/
theorem groupPointsEquiv_apply (R : Type u) [CommRing R] [Algebra k R]
    (g : HopfAlgebra.Points k (CoordRing k n) R) :
    groupPointsEquiv k n R g = points k n R (g : WithConv (CoordRing k n →ₐ[k] R)).ofConv :=
  pointsMulEquiv_apply k n R _

end Module.GeneralLinearBasis

namespace HopfAlgebra

open Module.GeneralLinearBasis GeneralLinearQuotient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Comultiplication of an entry is the matrix product. -/
theorem comul_entry {n : ℕ} (i j : Fin n) :
    Coalgebra.comul (R := k) (entry k n i j) =
      ∑ l, entry k n i l ⊗ₜ[k] entry k n l j := by
  have h := congrArg (fun U : (Matrix (Fin n) (Fin n) (CoordRing k n ⊗[k] CoordRing k n))ˣ ↦
    (U : Matrix (Fin n) (Fin n) (CoordRing k n ⊗[k] CoordRing k n)) i j)
    ((Module.GeneralLinearBasis.universalPoint k n).value_comul)
  refine h.trans ((Matrix.mul_apply).trans ?_)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]; rfl)

/-- The counit of an entry is that of the identity matrix. -/
theorem counit_entry {n : ℕ} (i j : Fin n) :
    Coalgebra.counit (R := k) (entry k n i j) = if i = j then 1 else 0 :=
  (congrArg (fun U : (Matrix (Fin n) (Fin n) k)ˣ ↦ (U : Matrix (Fin n) (Fin n) k) i j)
    ((Module.GeneralLinearBasis.universalPoint k n).value_counit)).trans Matrix.one_apply

/-- A generating matrix of coefficients gives a closed embedding into `GL_n` by its entries. -/
theorem exists_bialgHom_entry_eq {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    ∃ π : CoordRing k n →ₐc[k] H,
      Function.Surjective π ∧ ∀ i j, π (entry k n i j) = c i j := by
  let f : CoordRing k n →ₐ[k] H := (points k n H).symm (comatrixUnit hc)
  have hf : ∀ i j, f (entry k n i j) = c i j := fun i j ↦
    congrArg (fun U : (Matrix (Fin n) (Fin n) H)ˣ ↦ (U : Matrix (Fin n) (Fin n) H) i j)
      ((points k n H).apply_symm_apply (comatrixUnit hc))
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, ?_, hf⟩
  · exact GeneralLinearQuotient.algHom_ext fun i j ↦ by simp [counit_entry, hf, hc.2]
  · exact GeneralLinearQuotient.algHom_ext fun i j ↦ by simp [comul_entry, hf, hc.1]
  · refine (AlgHom.range_eq_top f).1 (eq_top_iff.2 (htop ▸ Algebra.adjoin_le ?_))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨entry k n i j, hf i j⟩

variable (k H)

/-- **An affine group of finite type over a field is a closed subgroup of some `GL_n`.** -/
theorem exists_surjective_bialgHom_coordRing [Algebra.FiniteType k H] :
    ∃ (n : ℕ) (π : CoordRing k n →ₐc[k] H), Function.Surjective π := by
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨π, hπ, -⟩ := exists_bialgHom_entry_eq hc htop
  exact ⟨n, π, hπ⟩

end HopfAlgebra
