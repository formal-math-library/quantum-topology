/-
The Grothendieck groups of graded projective modules of the two parts of the library agree along an
anti-isomorphism of graded algebras.
-/
import Canon.Lemmas.KTheory.EulerForm
import Canon.Other.Proofs.Category.GradedProjective.Biproduct

/-!
# The Grothendieck groups of graded projective modules of the two parts of the library

Both parts of the library present a finitely generated graded projective module by a homogeneous idempotent
matrix. Along an anti-isomorphism `θ` of graded algebras, the transpose of the image of the matrix,
with the shifts negated, gives an isomorphism of the Grothendieck groups which turns a shift into
the opposite shift and reverses homomorphisms.

## Main definitions

* `KTheory.GradedK0.otherEquiv θ hmul hdeg`: the isomorphism of the Grothendieck groups.
* `IdemModule.Datum.homSpaceEquivOther`: the homomorphisms of each degree correspond.
-/

noncomputable section

universe u u' v

open CategoryTheory

namespace IdemModule

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {B : Type u'} [Ring B]
  [Algebra k B]

/-- The transpose of the image of a matrix under an anti-homomorphism. -/
def antiTranspose {ι κ : Type*} (θ : A → B) (u : Matrix ι κ A) : Matrix κ ι B :=
  Matrix.of fun j i => θ (u i j)

omit [Ring A] [Ring B] in
/-- The entries of the transpose of the image. -/
@[simp]
theorem antiTranspose_apply {ι κ : Type*} (θ : A → B) (u : Matrix ι κ A) (j : κ) (i : ι) :
    antiTranspose θ u j i = θ (u i j) := rfl

variable (θ : A ≃ₗ[k] B) (hmul : ∀ a b, θ (a * b) = θ b * θ a)

include hmul in
/-- The transpose of the image reverses products. -/
theorem antiTranspose_mul {ι κ μ : Type*} [Fintype κ] (u : Matrix ι κ A) (v : Matrix κ μ A) :
    antiTranspose θ (u * v) = antiTranspose θ v * antiTranspose θ u := by
  ext j i
  simp [Matrix.mul_apply, hmul]

include hmul in
/-- The inverse map reverses products. -/
theorem symm_map_mul (a b : B) : θ.symm (a * b) = θ.symm b * θ.symm a :=
  θ.injective (by simp [hmul])

/-- The transpose of the image is undone by that of the inverse. -/
theorem antiTranspose_symm {ι κ : Type*} (u : Matrix ι κ A) :
    antiTranspose θ.symm (antiTranspose θ u) = u := by
  ext i j
  simp

/-- The transpose of the image undoes that of the inverse. -/
theorem antiTranspose_apply_symm {ι κ : Type*} (u : Matrix ι κ B) :
    antiTranspose θ (antiTranspose θ.symm u) = u := by
  ext i j
  simp

namespace Datum

variable {𝒜 : ℤ → Submodule k A} [GradedRing 𝒜] {ℬ : ℤ → Submodule k B}
  [SetLike.GradedMonoid ℬ] (hdeg : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, θ a ∈ ℬ n ↔ a ∈ 𝒜 n)
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The object of the other part of the library of an idempotent matrix: the transpose of its image, with the
shifts negated. -/
def toOther (P : Datum 𝒜 ι) : Canon.GradedProjective ℬ where
  index := ι
  deg i := -P.shift i
  idem := antiTranspose θ P.matrix
  idem_mem i j := by
    rw [antiTranspose_apply, neg_sub_neg]
    exact hdeg.2 (P.homog j i)
  idem_mul_idem := by rw [← antiTranspose_mul θ hmul, P.idem]

/-- The idempotent matrix of an object of the other part of the library. -/
def ofOther (X : Canon.GradedProjective ℬ) : Datum 𝒜 X.index where
  shift i := -X.deg i
  matrix := antiTranspose θ.symm X.idem
  idem := by rw [← antiTranspose_mul θ.symm (symm_map_mul θ hmul), X.idem_mul_idem]
  homog i j := by
    refine hdeg.1 ?_
    rw [antiTranspose_apply, θ.apply_symm_apply, neg_sub_neg]
    exact X.idem_mem j i

omit [GradedRing 𝒜] [SetLike.GradedMonoid ℬ] in
/-- The idempotent matrix of the object of a matrix is the matrix. -/
theorem ofOther_toOther (P : Datum 𝒜 ι) :
    (P.toOther θ hmul hdeg).index = ι ∧ ofOther θ hmul hdeg (P.toOther θ hmul hdeg) = P :=
  ⟨rfl, ext' (funext fun i => neg_neg (P.shift i)) (antiTranspose_symm θ P.matrix)⟩

/-- The object of the idempotent matrix of an object is the object. -/
def toOtherOfOtherIso (X : Canon.GradedProjective ℬ) :
    (ofOther (𝒜 := 𝒜) θ hmul hdeg X).toOther θ hmul hdeg ≅ X :=
  Canon.GradedProjective.isoOfEquiv (Equiv.refl X.index) (fun i => (neg_neg (X.deg i)).symm)
    (antiTranspose_apply_symm θ X.idem).symm

/-- Equivalent idempotent matrices give isomorphic objects. -/
theorem nonempty_toOther_iso {P : Datum 𝒜 ι} {P' : Datum 𝒜 κ}
    (h : Equivalent 𝒜 P.shift P.matrix P'.shift P'.matrix) :
    Nonempty (P.toOther θ hmul hdeg ≅ P'.toOther θ hmul hdeg) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  have hpu : P.matrix * u = u * P'.matrix := by rw [← huv, ← hvu, Matrix.mul_assoc]
  have hvp : v * P.matrix = P'.matrix * v := by rw [← huv, ← hvu, Matrix.mul_assoc]
  refine ⟨
    { hom := Canon.GradedProjective.homMk (antiTranspose θ (v * P.matrix)) (fun i j => ?_) ?_ ?_
      inv := Canon.GradedProjective.homMk (antiTranspose θ (P.matrix * u)) (fun i j => ?_) ?_ ?_
      hom_inv_id := Canon.GradedProjective.hom_ext ?_
      inv_hom_id := Canon.GradedProjective.hom_ext ?_ }⟩
  · show θ ((v * P.matrix) j i) ∈ ℬ (-P.shift i - -P'.shift j)
    rw [neg_sub_neg]
    exact hdeg.2 (hv.mul 𝒜 P.homog j i)
  · show antiTranspose θ P.matrix * antiTranspose θ (v * P.matrix) = _
    rw [← antiTranspose_mul θ hmul, Matrix.mul_assoc, P.idem]
    rfl
  · show antiTranspose θ (v * P.matrix) * antiTranspose θ P'.matrix = _
    rw [← antiTranspose_mul θ hmul, hvp, ← Matrix.mul_assoc, P'.idem]
    rfl
  · show θ ((P.matrix * u) j i) ∈ ℬ (-P'.shift i - -P.shift j)
    rw [neg_sub_neg]
    exact hdeg.2 (P.homog.mul 𝒜 hu j i)
  · show antiTranspose θ P'.matrix * antiTranspose θ (P.matrix * u) = _
    rw [← antiTranspose_mul θ hmul, hpu, Matrix.mul_assoc, P'.idem]
    rfl
  · show antiTranspose θ (P.matrix * u) * antiTranspose θ P.matrix = _
    rw [← antiTranspose_mul θ hmul, ← Matrix.mul_assoc, P.idem]
    rfl
  · show antiTranspose θ (v * P.matrix) * antiTranspose θ (P.matrix * u) =
      antiTranspose θ P.matrix
    rw [← antiTranspose_mul θ hmul, Matrix.mul_assoc, ← Matrix.mul_assoc u, huv, P.idem, P.idem]
  · show antiTranspose θ (P.matrix * u) * antiTranspose θ (v * P.matrix) =
      antiTranspose θ P'.matrix
    rw [← antiTranspose_mul θ hmul, Matrix.mul_assoc, ← Matrix.mul_assoc P.matrix, P.idem, hpu,
      ← Matrix.mul_assoc, hvu, P'.idem]

omit [GradedRing 𝒜] in
/-- Isomorphic objects of the other part of the library have equivalent idempotent matrices. -/
theorem equivalent_ofOther {X Y : Canon.GradedProjective ℬ} (e : X ≅ Y) :
    Equivalent 𝒜 (ofOther (𝒜 := 𝒜) θ hmul hdeg X).shift (ofOther (𝒜 := 𝒜) θ hmul hdeg X).matrix
      (ofOther (𝒜 := 𝒜) θ hmul hdeg Y).shift (ofOther (𝒜 := 𝒜) θ hmul hdeg Y).matrix := by
  refine ⟨antiTranspose θ.symm (Canon.GradedProjective.matrix e.inv),
    antiTranspose θ.symm (Canon.GradedProjective.matrix e.hom), fun i j => hdeg.1 ?_,
    fun i j => hdeg.1 ?_, ?_, ?_⟩
  · show θ (θ.symm (Canon.GradedProjective.matrix e.inv j i)) ∈ ℬ (-X.deg i - -Y.deg j)
    rw [θ.apply_symm_apply, neg_sub_neg]
    exact Canon.GradedProjective.matrix_mem e.inv j i
  · show θ (θ.symm (Canon.GradedProjective.matrix e.hom j i)) ∈ ℬ (-Y.deg i - -X.deg j)
    rw [θ.apply_symm_apply, neg_sub_neg]
    exact Canon.GradedProjective.matrix_mem e.hom j i
  · rw [← antiTranspose_mul θ.symm (symm_map_mul θ hmul),
      ← Canon.GradedProjective.matrix_comp e.hom e.inv, e.hom_inv_id]
    rfl
  · rw [← antiTranspose_mul θ.symm (symm_map_mul θ hmul),
      ← Canon.GradedProjective.matrix_comp e.inv e.hom, e.inv_hom_id]
    rfl

/-- The object of a block diagonal sum is the direct sum of the objects. -/
def toOtherSumIso (P : Datum 𝒜 ι) (P' : Datum 𝒜 κ) :
    (P.sum P').toOther θ hmul hdeg ≅
      Canon.GradedProjective.sumObj (P.toOther θ hmul hdeg) (P'.toOther θ hmul hdeg) :=
  Canon.GradedProjective.isoOfEquiv (Equiv.refl (ι ⊕ κ))
    (by rintro (i | i) <;> rfl)
    (by
      ext (i | i) (j | j)
      exacts [rfl, (map_zero θ).symm, (map_zero θ).symm, rfl])

omit [GradedRing 𝒜] [SetLike.GradedMonoid ℬ] in
/-- The idempotent matrix of a direct sum is the block diagonal sum. -/
theorem ofOther_sumObj (X Y : Canon.GradedProjective ℬ) :
    ofOther θ hmul hdeg (Canon.GradedProjective.sumObj X Y) =
      (ofOther (𝒜 := 𝒜) θ hmul hdeg X).sum (ofOther θ hmul hdeg Y) :=
  ext' (funext (by rintro (i | i) <;> rfl))
    (by
      ext (i | i) (j | j)
      exacts [rfl, map_zero θ.symm, map_zero θ.symm, rfl])

end Datum

end IdemModule

namespace Canon.GradedProjective

open Limits

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {X Y : GradedProjective 𝒜}

/-- The direct sum is a biproduct. -/
def sumBiconeIsBilimit (X Y : GradedProjective 𝒜) : (sumBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext (fromRows_mul_fromCols_add X Y))

/-- A biproduct is isomorphic to the direct sum. -/
def biconeIso (b : BinaryBicone X Y) (hb : b.IsBilimit) : b.pt ≅ sumObj X Y :=
  hb.isColimit.coconePointUniqueUpToIso (sumBiconeIsBilimit X Y).isColimit

end Canon.GradedProjective

namespace KTheory.GradedK0

open IdemModule

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {B : Type u'} [Ring B]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} [GradedRing 𝒜] {ℬ : ℤ → Submodule k B}
  [SetLike.GradedMonoid ℬ] (θ : A ≃ₗ[k] B) (hmul : ∀ a b, θ (a * b) = θ b * θ a)
  (hdeg : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, θ a ∈ ℬ n ↔ a ∈ 𝒜 n)

/-- The map to the Grothendieck group of the other part of the library. -/
def toOther : GradedK0 𝒜 →+ Canon.GradedProjective.K0 ℬ :=
  liftIdem (fun _ _ P => Canon.GradedProjective.K0.of (P.toOther θ hmul hdeg))
    (fun _ _ _ _ _ _ h => (Datum.nonempty_toOther_iso θ hmul hdeg h).elim fun e =>
      Canon.GradedProjective.K0.of_eq_of_iso e)
    (fun _ _ _ _ P P' =>
      (Canon.GradedProjective.K0.of_eq_of_iso (Datum.toOtherSumIso θ hmul hdeg P P')).trans
        (Canon.SplitK0.of_bicone (Canon.GradedProjective.sumBicone _ _)
          (Canon.GradedProjective.sumBiconeIsBilimit _ _)))

/-- The map to the other part of the library on the class of an idempotent matrix. -/
@[simp]
theorem toOther_ofIdem {ι : Type} [Fintype ι] (P : Datum 𝒜 ι) :
    toOther θ hmul hdeg (ofIdem P) = Canon.GradedProjective.K0.of (P.toOther θ hmul hdeg) :=
  liftIdem_ofIdem _ _ _ P

/-- The map from the Grothendieck group of the other part of the library. -/
def fromOther : Canon.GradedProjective.K0 ℬ →+ GradedK0 𝒜 :=
  Canon.SplitK0.lift (fun X => ofIdem (Datum.ofOther θ hmul hdeg X))
    (fun _ _ e => ofIdem_eq_of_equivalent (Datum.equivalent_ofOther θ hmul hdeg e))
    (fun X Y b hb => by
      rw [← ofIdem_sum, ← Datum.ofOther_sumObj]
      exact ofIdem_eq_of_equivalent
        (Datum.equivalent_ofOther θ hmul hdeg (Canon.GradedProjective.biconeIso b hb)))

/-- The map from the other part of the library on a class. -/
@[simp]
theorem fromOther_of (X : Canon.GradedProjective ℬ) :
    fromOther θ hmul hdeg (Canon.GradedProjective.K0.of X) =
      ofIdem (Datum.ofOther (𝒜 := 𝒜) θ hmul hdeg X) :=
  Canon.SplitK0.lift_of _ _ _ X

/-- The Grothendieck groups of the two parts of the library are isomorphic along an anti-isomorphism of
graded algebras. -/
def otherEquiv : GradedK0 𝒜 ≃+ Canon.GradedProjective.K0 ℬ where
  toFun := toOther θ hmul hdeg
  invFun := fromOther θ hmul hdeg
  left_inv x := by
    refine DFunLike.congr_fun (hom_ext_ofIdem (f := (fromOther θ hmul hdeg).comp
      (toOther θ hmul hdeg)) (g := AddMonoidHom.id _) fun n P => ?_) x
    rw [AddMonoidHom.comp_apply, toOther_ofIdem, fromOther_of]
    exact congrArg ofIdem (P.ofOther_toOther θ hmul hdeg).2
  right_inv x := by
    refine DFunLike.congr_fun (Canon.SplitK0.hom_ext (f := (toOther θ hmul hdeg).comp
      (fromOther θ hmul hdeg)) (g := AddMonoidHom.id _) fun X => ?_) x
    show toOther θ hmul hdeg (fromOther θ hmul hdeg (Canon.GradedProjective.K0.of X)) =
      Canon.GradedProjective.K0.of X
    rw [fromOther_of, toOther_ofIdem]
    exact Canon.GradedProjective.K0.of_eq_of_iso (Datum.toOtherOfOtherIso θ hmul hdeg X)
  map_add' := map_add _

/-- The isomorphism on the class of an idempotent matrix. -/
@[simp]
theorem otherEquiv_ofIdem {ι : Type} [Fintype ι] (P : Datum 𝒜 ι) :
    otherEquiv θ hmul hdeg (ofIdem P) = Canon.GradedProjective.K0.of (P.toOther θ hmul hdeg) :=
  toOther_ofIdem θ hmul hdeg P

/-- The isomorphism turns a shift into the opposite shift. -/
theorem otherEquiv_T_smul (a : ℤ) (x : GradedK0 𝒜) :
    otherEquiv θ hmul hdeg ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-a) : LaurentPolynomial ℤ) • otherEquiv θ hmul hdeg x := by
  refine DFunLike.congr_fun (hom_ext_ofIdem
    (f := (otherEquiv θ hmul hdeg).toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (LaurentPolynomial.T a : LaurentPolynomial ℤ)))
    (g := (DistribSMul.toAddMonoidHom (Canon.GradedProjective.K0 ℬ)
      (LaurentPolynomial.T (-a) : LaurentPolynomial ℤ)).comp
        (otherEquiv θ hmul hdeg).toAddMonoidHom) fun n P => ?_) x
  show otherEquiv θ hmul hdeg ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofIdem P) =
    (LaurentPolynomial.T (-a) : LaurentPolynomial ℤ) • otherEquiv θ hmul hdeg (ofIdem P)
  rw [T_smul_ofIdem, otherEquiv_ofIdem, otherEquiv_ofIdem, Canon.GradedProjective.K0.T_smul_of]
  exact Canon.GradedProjective.K0.of_eq_of_iso <|
    Canon.GradedProjective.isoOfEquiv (X := (P.shiftBy a).toOther θ hmul hdeg)
      (Equiv.refl (Fin n)) (fun i => show -P.shift i + -a = -(P.shift i + a) by rw [neg_add])
      rfl

end KTheory.GradedK0

namespace IdemModule.Datum

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {B : Type u'} [Ring B]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B}
  [SetLike.GradedMonoid ℬ] (θ : A ≃ₗ[k] B) (hmul : ∀ a b, θ (a * b) = θ b * θ a)
  (hdeg : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, θ a ∈ ℬ n ↔ a ∈ 𝒜 n)
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The homomorphisms of degree `n` correspond to those of the other part of the library in the opposite
direction. -/
def homSpaceEquivOther (P : Datum 𝒜 ι) (P' : Datum 𝒜 κ) (n : ℤ) :
    IdemModule.homSpace P P' n ≃ₗ[k]
      ((Canon.GradedProjective.shift n).obj (P'.toOther θ hmul hdeg) ⟶
        P.toOther θ hmul hdeg) where
  toFun u := Canon.GradedProjective.homMk (antiTranspose θ u.1)
    (fun j i => by
      show θ (u.1 i j) ∈ ℬ (-P'.shift j + n - -P.shift i)
      rw [show -P'.shift j + n - -P.shift i = n + P.shift i - P'.shift j by ring]
      exact hdeg.2 (u.2.2 i j))
    (by
      show antiTranspose θ P'.matrix * antiTranspose θ u.1 = _
      rw [← antiTranspose_mul θ hmul, mul_eq_of_mem_homSpace u.2]
      rfl)
    (by
      show antiTranspose θ u.1 * antiTranspose θ P.matrix = _
      rw [← antiTranspose_mul θ hmul, eq_mul_of_mem_homSpace u.2]
      rfl)
  map_add' u v := Canon.GradedProjective.hom_ext (Matrix.ext fun j i => map_add θ _ _)
  map_smul' c u := Canon.GradedProjective.hom_ext (Matrix.ext fun j i => map_smul θ c _)
  invFun f := ⟨antiTranspose θ.symm (Canon.GradedProjective.matrix f), by
    refine ⟨?_, fun i j => hdeg.1 ?_⟩
    · refine (antiTranspose_symm θ _).symm.trans ((congrArg (antiTranspose θ.symm) ?_).trans rfl)
      rw [antiTranspose_mul θ hmul, antiTranspose_mul θ hmul]
      let M : Matrix κ ι B := Canon.GradedProjective.matrix f
      show antiTranspose θ P'.matrix *
          (antiTranspose θ (antiTranspose θ.symm M) * antiTranspose θ P.matrix) = M
      rw [antiTranspose_apply_symm, show M * antiTranspose θ P.matrix = M from
        Canon.GradedProjective.matrix_mul_idem f]
      exact Canon.GradedProjective.idem_mul_matrix f
    · show θ (θ.symm (Canon.GradedProjective.matrix f j i)) ∈ ℬ (n + P.shift i - P'.shift j)
      rw [θ.apply_symm_apply,
        show n + P.shift i - P'.shift j = -P'.shift j + n - -P.shift i by ring]
      exact Canon.GradedProjective.matrix_mem f j i⟩
  left_inv u := Subtype.ext (antiTranspose_symm θ u.1)
  right_inv f := Canon.GradedProjective.hom_ext (antiTranspose_apply_symm θ _)

end IdemModule.Datum

end
