import Canon.Lemmas.AlgebraicGeometry.Grassmannian.AffineChart
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Moving a product of Grassmannian charts by a family of matrices

On a product of charts, a family of matrices `C` over `K'` acts by `M ↦ (MC|J)⁻¹ (MC)` where all
the minors `det (MC|J)` are invertible. The ring of that locus is a localisation of polynomials
over `K'`; a derivation of `K'` with `δ C = C Ξ` extends to it, killing the variables, and lies
over the vector field of the infinitesimal action of `Ξ` on the charts.

## Main definitions

* `Grassmannian.SourceRing`, `Grassmannian.actionHom`, `Grassmannian.projectionHom`: the ring of
  the locus and the two maps to it.
* `Grassmannian.sourceLift`: maps out of it.
* `Grassmannian.sourceDerivation`, `Grassmannian.vectorField`: the two derivations.
-/

open MvPolynomial

universe u v

noncomputable section

namespace Grassmannian

section Matrix

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A derivation differentiates a product of matrices entrywise by the Leibniz rule. -/
theorem map_derivation_mul {R : Type*} [CommRing R] [Algebra R A] {l m n : Type*} [Fintype m]
    (D : Derivation R A A) (M : Matrix l m A) (N : Matrix m n A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem submatrix_mul_right {l m n o : Type*} [Fintype m] (M : Matrix l m A) (N : Matrix m n A)
    (f : o → n) : (M * N).submatrix id f = M * N.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply]

/-- An invertible matrix times the quotient is the matrix divided. -/
theorem eq_inv_mul_of_mul_eq {n m : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n A}
    {Y Z : Matrix n m A} (hX : IsUnit X.det) (h : X * Y = Z) : Y = X⁻¹ * Z := by
  rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX, Matrix.one_mul]

end Matrix

variable {α : Type} {ι : α → Type u} {d : α → ℕ} (J : ∀ a, Fin (d a) → ι a)

/-- The variables of a product of charts. -/
abbrev ProductVariables : Type u :=
  Σ a, ChartVariables (J a)

variable (K : Type u) [CommRing K]

/-- The matrix of one factor in the variables of a product of charts. -/
def productNormal (a : α) : Matrix (Fin (d a)) (ι a) (MvPolynomial (ProductVariables J) K) :=
  (normalMatrix K (J a)).map (rename (Sigma.mk (β := fun a => ChartVariables (J a)) a))

variable {K}

theorem productNormal_apply (a : α) (i : Fin (d a)) {l : ι a} (h : l ∉ Set.range (J a)) :
    productNormal J K a i l = X ⟨a, i, ⟨l, h⟩⟩ := by
  rw [productNormal, Matrix.map_apply, normalMatrix_apply _ h, rename_X]

variable {J} in
theorem productNormal_submatrix (hJ : ∀ a, Function.Injective (J a)) (a : α) :
    (productNormal J K a).submatrix id (J a) = 1 := by
  rw [productNormal, Matrix.submatrix_map, normalMatrix_submatrix (hJ a),
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- A map of rings carries the matrix of a factor to any matrix with the same values on the
variables and the identity in the columns of the chart. -/
theorem map_productNormal (hJ : ∀ a, Function.Injective (J a)) {S : Type*} [CommRing S]
    {F : Type*} [FunLike F (MvPolynomial (ProductVariables J) K) S]
    [RingHomClass F (MvPolynomial (ProductVariables J) K) S] (f : F) {a : α}
    {M : Matrix (Fin (d a)) (ι a) S} (hM : M.submatrix id (J a) = 1)
    (h : ∀ p : ChartVariables (J a), f (X ⟨a, p⟩) = M p.1 p.2.1) :
    (productNormal J K a).map f = M := by
  classical
  ext i l
  by_cases hl : l ∈ Set.range (J a)
  · obtain ⟨b, rfl⟩ := hl
    have e1 := congrFun (congrFun (productNormal_submatrix (K := K) hJ a) i) b
    have e2 := congrFun (congrFun hM i) b
    simp only [Matrix.submatrix_apply, id] at e1 e2
    rw [Matrix.map_apply, e1, e2]
    by_cases hib : i = b <;> simp [Matrix.one_apply, hib]
  · rw [Matrix.map_apply, productNormal_apply J a i hl]
    exact h (i, ⟨l, hl⟩)

section Source

variable [Fintype α] [∀ a, Fintype (ι a)] {K' : Type u} [CommRing K'] [Algebra K K']
  (C : ∀ a, Matrix (ι a) (ι a) K')

/-- The product of the minors of the columns of the charts of `M * C`. -/
def minorProduct : MvPolynomial (ProductVariables J) K' :=
  ∏ a, ((productNormal J K' a * (C a).map MvPolynomial.C).submatrix id (J a)).det

/-- The ring of the locus of a product of charts moved into itself. -/
abbrev SourceRing : Type u :=
  Localization.Away (minorProduct J C)

/-- The matrix `M * C` on that locus. -/
def sourceMatrix (a : α) : Matrix (Fin (d a)) (ι a) (SourceRing J C) :=
  (productNormal J K' a * (C a).map MvPolynomial.C).map (algebraMap _ _)

theorem isUnit_det_sourceMatrix (a : α) :
    IsUnit ((sourceMatrix J C a).submatrix id (J a)).det := by
  rw [sourceMatrix, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h : IsUnit (algebraMap _ (SourceRing J C) (minorProduct J C)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have e : algebraMap _ (SourceRing J C) (minorProduct J C) = ∏ b, algebraMap _ (SourceRing J C)
      ((productNormal J K' b * (C b).map MvPolynomial.C).submatrix id (J b)).det :=
    map_prod _ _ _
  exact IsUnit.prod_iff.1 (e ▸ h) a (Finset.mem_univ a)

/-- The matrix of the image: `M * C` brought to the identity in the columns of the chart. -/
def actionMatrix (a : α) : Matrix (Fin (d a)) (ι a) (SourceRing J C) :=
  ((sourceMatrix J C a).submatrix id (J a))⁻¹ * sourceMatrix J C a

theorem actionMatrix_submatrix (a : α) : (actionMatrix J C a).submatrix id (J a) = 1 := by
  rw [actionMatrix, submatrix_mul_right,
    Matrix.nonsing_inv_mul _ (isUnit_det_sourceMatrix J C a)]

theorem submatrix_mul_actionMatrix (a : α) :
    (sourceMatrix J C a).submatrix id (J a) * actionMatrix J C a = sourceMatrix J C a := by
  rw [actionMatrix, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_sourceMatrix J C a), Matrix.one_mul]

variable (K) in
/-- The map from the charts given by the matrices `C`. -/
def actionHom : MvPolynomial (ProductVariables J) K →ₐ[K] SourceRing J C :=
  MvPolynomial.aeval fun p => actionMatrix J C p.1 p.2.1 p.2.2.1

variable (K) in
/-- The map from the charts keeping the variables. -/
def projectionHom : MvPolynomial (ProductVariables J) K →ₐ[K] SourceRing J C :=
  MvPolynomial.aeval fun p => algebraMap (MvPolynomial (ProductVariables J) K') _ (X p)

theorem actionHom_X (p : ProductVariables J) :
    actionHom J K C (X p) = actionMatrix J C p.1 p.2.1 p.2.2.1 :=
  aeval_X _ p

theorem projectionHom_X (p : ProductVariables J) :
    projectionHom J K C (X p) = algebraMap (MvPolynomial (ProductVariables J) K') _ (X p) :=
  aeval_X _ p

variable {J} (hJ : ∀ a, Function.Injective (J a))
include hJ

theorem map_actionHom_productNormal (a : α) :
    (productNormal J K a).map (actionHom J K C) = actionMatrix J C a :=
  map_productNormal J hJ _ (actionMatrix_submatrix J C a) fun _ => actionHom_X J C _

theorem map_projectionHom_productNormal (a : α) :
    (productNormal J K a).map (projectionHom J K C) =
      (productNormal J K' a).map (algebraMap _ (SourceRing J C)) :=
  map_productNormal J hJ _
    (by rw [Matrix.submatrix_map, productNormal_submatrix hJ, Matrix.map_one _ (map_zero _)
      (map_one _)])
    fun p => by rw [projectionHom_X, Matrix.map_apply, productNormal_apply J a p.1 p.2.2]

omit [Fintype α] [∀ a, Fintype (ι a)] in
theorem map_sourceLiftAux_productNormal {S : Type*} [CommRing S] [Algebra K S] (γ : K' →ₐ[K] S)
    (χ : MvPolynomial (ProductVariables J) K →ₐ[K] S) (a : α) :
    (productNormal J K' a).map (aevalTower γ fun p => χ (X p)) = (productNormal J K a).map χ :=
  map_productNormal J hJ _
    (by rw [Matrix.submatrix_map, productNormal_submatrix hJ, Matrix.map_one _ (map_zero _)
      (map_one _)])
    fun p => by rw [aevalTower_X, Matrix.map_apply, productNormal_apply J a p.1 p.2.2]

theorem isUnit_sourceLiftAux_minorProduct {S : Type*} [CommRing S] [Algebra K S]
    (γ : K' →ₐ[K] S) (χ : MvPolynomial (ProductVariables J) K →ₐ[K] S)
    (h : ∀ a, IsUnit (((productNormal J K a).map χ * (C a).map γ).submatrix id (J a)).det) :
    IsUnit (aevalTower γ (fun p => χ (X p)) (minorProduct J C)) := by
  rw [minorProduct, map_prod]
  refine IsUnit.prod_iff.2 fun a _ => ?_
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, Matrix.map_mul,
    map_sourceLiftAux_productNormal hJ, Matrix.map_map,
    show ⇑(aevalTower γ fun p => χ (X p)) ∘ ⇑MvPolynomial.C = ⇑γ from
      funext fun c => aevalTower_C γ (fun p => χ (X p)) c]
  exact h a

/-- A map out of the ring of the locus is given by one of `K'` and one of the charts making every
minor invertible. -/
def sourceLift {S : Type*} [CommRing S] [Algebra K S] (γ : K' →ₐ[K] S)
    (χ : MvPolynomial (ProductVariables J) K →ₐ[K] S)
    (h : ∀ a, IsUnit (((productNormal J K a).map χ * (C a).map γ).submatrix id (J a)).det) :
    SourceRing J C →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (minorProduct J C))
    (f := aevalTower γ fun p => χ (X p)) fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact (isUnit_sourceLiftAux_minorProduct C hJ γ χ h).pow n

section Lift

variable {S : Type*} [CommRing S] [Algebra K S] (γ : K' →ₐ[K] S)
  (χ : MvPolynomial (ProductVariables J) K →ₐ[K] S)
  (h : ∀ a, IsUnit (((productNormal J K a).map χ * (C a).map γ).submatrix id (J a)).det)

theorem sourceLift_polynomial (x : MvPolynomial (ProductVariables J) K') :
    sourceLift C hJ γ χ h (algebraMap _ _ x) = aevalTower γ (fun p => χ (X p)) x :=
  IsLocalization.lift_eq _ x

theorem sourceLift_algebraMap (c : K') :
    sourceLift C hJ γ χ h (algebraMap K' _ c) = γ c := by
  rw [IsScalarTower.algebraMap_apply K' (MvPolynomial (ProductVariables J) K'),
    sourceLift_polynomial, MvPolynomial.algebraMap_eq, aevalTower_C]

theorem sourceLift_comp_projectionHom :
    (sourceLift C hJ γ χ h).comp (projectionHom J K C) = χ :=
  MvPolynomial.algHom_ext fun p => by
    rw [AlgHom.comp_apply, projectionHom_X, sourceLift_polynomial, aevalTower_X]

theorem map_sourceLift_sourceMatrix (a : α) :
    (sourceMatrix J C a).map (sourceLift C hJ γ χ h) =
      (productNormal J K a).map χ * (C a).map γ := by
  rw [sourceMatrix, Matrix.map_map, show ⇑(sourceLift C hJ γ χ h) ∘ ⇑(algebraMap _ _) =
    ⇑(aevalTower γ fun p => χ (X p)) from funext (sourceLift_polynomial C hJ γ χ h),
    Matrix.map_mul, map_sourceLiftAux_productNormal hJ, Matrix.map_map]
  congr 2
  exact funext fun c => aevalTower_C γ (fun p => χ (X p)) c

/-- The moved charts go to `M * C` brought to the identity in the columns of the charts. -/
theorem map_sourceLift_comp_actionHom (a : α) :
    (productNormal J K a).map ((sourceLift C hJ γ χ h).comp (actionHom J K C)) =
      (((productNormal J K a).map χ * (C a).map γ).submatrix id (J a))⁻¹ *
        ((productNormal J K a).map χ * (C a).map γ) := by
  refine eq_inv_mul_of_mul_eq (h a) ?_
  have e := congrArg (fun M : Matrix (Fin (d a)) (ι a) (SourceRing J C) =>
    M.map (sourceLift C hJ γ χ h)) (submatrix_mul_actionMatrix J C a)
  simp only [Matrix.map_mul, ← Matrix.submatrix_map, map_sourceLift_sourceMatrix C hJ γ χ h] at e
  rw [AlgHom.coe_comp, ← Matrix.map_map, map_actionHom_productNormal C hJ]
  exact e

end Lift

omit hJ in
/-- Maps out of the ring of the locus agree if they agree on `K'` and on the charts. -/
theorem sourceHom_ext {S : Type*} [CommRing S] [Algebra K S] {f f' : SourceRing J C →ₐ[K] S}
    (hK : ∀ c : K', f (algebraMap K' _ c) = f' (algebraMap K' _ c))
    (hX : f.comp (projectionHom J K C) = f'.comp (projectionHom J K C)) : f = f' := by
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
    (Submonoid.powers (minorProduct J C)) (MvPolynomial.ringHom_ext (fun c => ?_) fun p => ?_))
  · have := hK c
    rwa [IsScalarTower.algebraMap_apply K' (MvPolynomial (ProductVariables J) K') (SourceRing J C),
      MvPolynomial.algebraMap_eq] at this
  · have := DFunLike.congr_fun hX (X p)
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, projectionHom_X] at this

variable [∀ a, DecidableEq (ι a)]

omit [Fintype α] in
theorem isUnit_det_sourceSection {ε : K' →ₐ[K] K} (hε : ∀ a, (C a).map ε = 1) (a : α) :
    IsUnit (((productNormal J K a).map (AlgHom.id K (MvPolynomial (ProductVariables J) K)) *
      (C a).map ((Algebra.ofId K (MvPolynomial (ProductVariables J) K)).comp ε)).submatrix id
        (J a)).det := by
  rw [AlgHom.coe_comp, ← Matrix.map_map, hε a, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one, AlgHom.coe_id, Matrix.map_id, productNormal_submatrix hJ, Matrix.det_one]
  exact isUnit_one

/-- Where `C` is the identity both maps to the locus have one section. -/
def sourceSection (ε : K' →ₐ[K] K) (hε : ∀ a, (C a).map ε = 1) :
    SourceRing J C →ₐ[K] MvPolynomial (ProductVariables J) K :=
  sourceLift C hJ ((Algebra.ofId K _).comp ε) (AlgHom.id K _)
    (isUnit_det_sourceSection C hJ hε)

theorem sourceSection_comp_projectionHom (ε : K' →ₐ[K] K) (hε : ∀ a, (C a).map ε = 1) :
    (sourceSection C hJ ε hε).comp (projectionHom J K C) = AlgHom.id K _ :=
  sourceLift_comp_projectionHom C hJ _ _ _

theorem sourceSection_comp_actionHom (ε : K' →ₐ[K] K) (hε : ∀ a, (C a).map ε = 1) :
    (sourceSection C hJ ε hε).comp (actionHom J K C) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun p => ?_
  have e := map_sourceLift_comp_actionHom C hJ _ _ (isUnit_det_sourceSection C hJ hε) p.1
  rw [AlgHom.coe_comp (φ₁ := Algebra.ofId K _), ← Matrix.map_map (g := Algebra.ofId K _), hε p.1,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, AlgHom.coe_id (R := K),
    Matrix.map_id, productNormal_submatrix hJ, inv_one, Matrix.one_mul] at e
  have e' := congrFun (congrFun e p.2.1) p.2.2.1
  rw [Matrix.map_apply, productNormal_apply J p.1 p.2.1 p.2.2.2] at e'
  exact e'

end Source

/-- If the columns of the chart of `C` vanish outside its rows of the chart, the chart is stable:
the minor of `M * C` is the minor of `C`. -/
theorem submatrix_mul_of_triangular {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] {d : ℕ}
    {J : Fin d → ι} (hJ : Function.Injective J) {M : Matrix (Fin d) ι A}
    (hM : M.submatrix id J = 1) {C : Matrix ι ι A}
    (hC : ∀ i ∉ Set.range J, ∀ b, C i (J b) = 0) :
    (M * C).submatrix id J = C.submatrix J J := by
  classical
  ext a b
  rw [Matrix.submatrix_apply, id, Matrix.mul_apply, Matrix.submatrix_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image J)) fun i _ hi => by
      rw [hC i (fun ⟨x, hx⟩ => hi (Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx⟩)) b, mul_zero],
    Finset.sum_image hJ.injOn]
  have h : ∀ x, M a (J x) = (1 : Matrix (Fin d) (Fin d) A) a x := fun x =>
    congrFun (congrFun hM a) x
  simp [h, Matrix.one_apply]

end Grassmannian
