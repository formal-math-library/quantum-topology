import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ChartTransition

/-!
# Fields on a product of charts moved by a family of matrices

A derivation `δ` of `K'` with `δ C = C Ξ`, `Ξ` over the base ring, extends to the ring of the locus
where `C` keeps the charts, killing the variables, and lies along the map of the matrices over the
vector field `M ↦ M Ξ − (M Ξ|J) M` of the charts.

## Main results

* `Grassmannian.sourceDerivation_actionHom`: the compatibility with the vector field.
* `Grassmannian.sourceLift_sourceDerivation`: maps out intertwine the extensions.
* `Grassmannian.vectorField_X_of_diagonal`: the field of a diagonal matrix on the variables.
-/

open MvPolynomial

universe u v

noncomputable section

namespace Grassmannian

variable {α : Type} {ι : α → Type u} {d : α → ℕ} (J : ∀ a, Fin (d a) → ι a)
  [∀ a, Fintype (ι a)] {K : Type u} [CommRing K]

/-- The infinitesimal action of the matrices `Ξ` on a product of charts. -/
def vectorField (Ξ : ∀ a, Matrix (ι a) (ι a) K) :
    Derivation K (MvPolynomial (ProductVariables J) K) (MvPolynomial (ProductVariables J) K) :=
  mkDerivation K fun p =>
    let V := productNormal J K p.1 * (Ξ p.1).map (MvPolynomial.C (σ := ProductVariables J))
    (V - V.submatrix id (J p.1) * productNormal J K p.1) p.2.1 p.2.2.1

theorem vectorField_X (Ξ : ∀ a, Matrix (ι a) (ι a) K) (p : ProductVariables J) :
    vectorField J Ξ (X p) =
      (productNormal J K p.1 * (Ξ p.1).map MvPolynomial.C -
        (productNormal J K p.1 * (Ξ p.1).map MvPolynomial.C).submatrix id (J p.1) *
          productNormal J K p.1 : Matrix (Fin (d p.1)) (ι p.1)
            (MvPolynomial (ProductVariables J) K)) p.2.1 p.2.2.1 :=
  mkDerivation_X _ _ _

/-- A diagonal matrix acts on each variable by the difference of its two weights. -/
theorem vectorField_X_of_diagonal (hJ : ∀ a, Function.Injective (J a)) [∀ a, DecidableEq (ι a)]
    {Ξ : ∀ a, Matrix (ι a) (ι a) K} {a : α} {w : ι a → K} (hw : Ξ a = Matrix.diagonal w)
    (p : ChartVariables (J a)) :
    vectorField J Ξ (X ⟨a, p⟩) =
      (w p.2.1 - w (J a p.1)) • X (R := K) (σ := ProductVariables J) ⟨a, p⟩ := by
  have hs : ∀ (i : Fin (d a)) (l : ι a),
      (productNormal J K a * (Ξ a).map (MvPolynomial.C (σ := ProductVariables J))) i l =
        productNormal J K a i l * C (w l) := fun i l => by
    rw [hw, Matrix.diagonal_map (map_zero C), Matrix.mul_diagonal]
  rw [vectorField_X, Matrix.sub_apply, hs, Matrix.mul_apply, Finset.sum_eq_single p.1]
  · have h1 := congrFun (congrFun (productNormal_submatrix (K := K) hJ a) p.1) p.1
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply_eq] at h1
    rw [Matrix.submatrix_apply, id, hs, h1, productNormal_apply J a p.1 p.2.2, one_mul,
      MvPolynomial.smul_eq_C_mul, map_sub]
    ring
  · intro b _ hb
    have h1 := congrFun (congrFun (productNormal_submatrix (K := K) hJ a) p.1) b
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply_ne (Ne.symm hb)] at h1
    rw [Matrix.submatrix_apply, id, hs, h1, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ p.1) h

variable [Fintype α] {K' : Type u} [CommRing K'] [Algebra K K']
  (C : ∀ a, Matrix (ι a) (ι a) K') (δ : Derivation K K' K')

/-- The first order thickening of `K'` along a derivation, in the dual numbers of the locus. -/
def sourceThickening : K' →ₐ[K] TrivSqZeroExt (SourceRing J C) (SourceRing J C) where
  toFun c := TrivSqZeroExt.inl (algebraMap K' _ c) + TrivSqZeroExt.inr (algebraMap K' _ (δ c))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' c := TrivSqZeroExt.ext
    (by simp [TrivSqZeroExt.algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply])
    (by simp [TrivSqZeroExt.algebraMap_eq_inl'])

/-- The thickening extended to the polynomials, killing the variables. -/
def sourceThickeningPolynomial :
    MvPolynomial (ProductVariables J) K' →ₐ[K]
      TrivSqZeroExt (SourceRing J C) (SourceRing J C) :=
  aevalTower (sourceThickening J C δ) fun p =>
    TrivSqZeroExt.inl (algebraMap (MvPolynomial (ProductVariables J) K') _ (X p))

theorem fst_sourceThickeningPolynomial (x : MvPolynomial (ProductVariables J) K') :
    (sourceThickeningPolynomial J C δ x).fst = algebraMap _ (SourceRing J C) x := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [sourceThickeningPolynomial, aevalTower_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    simp [sourceThickening]
  | add x y hx hy => simp [hx, hy]
  | mul_X x p hx =>
    rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hx, sourceThickeningPolynomial, aevalTower_X,
      TrivSqZeroExt.fst_inl]

/-- The thickening extended to the ring of the locus. -/
def sourceThickeningLocus :
    SourceRing J C →ₐ[K] TrivSqZeroExt (SourceRing J C) (SourceRing J C) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (minorProduct J C))
    (f := sourceThickeningPolynomial J C δ) fun y =>
      TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
        rw [fst_sourceThickeningPolynomial]
        exact IsLocalization.map_units _ y)

theorem sourceThickeningLocus_polynomial (x : MvPolynomial (ProductVariables J) K') :
    sourceThickeningLocus J C δ (algebraMap _ _ x) = sourceThickeningPolynomial J C δ x :=
  IsLocalization.lift_eq _ x

theorem fst_sourceThickeningLocus (z : SourceRing J C) :
    (sourceThickeningLocus J C δ z).fst = z := by
  have h : ((TrivSqZeroExt.fstHom K (SourceRing J C) (SourceRing J C)).comp
      (sourceThickeningLocus J C δ)).toRingHom = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (minorProduct J C))
      (RingHom.ext fun x => ?_)
    change (sourceThickeningLocus J C δ (algebraMap _ (SourceRing J C) x)).fst = _
    rw [sourceThickeningLocus_polynomial]
    exact fst_sourceThickeningPolynomial J C δ x
  exact RingHom.congr_fun h z

/-- The extension of a derivation of `K'` to the ring of the locus, killing the variables. -/
def sourceDerivation : Derivation K (SourceRing J C) (SourceRing J C) :=
  Derivation.mk'
    ((TrivSqZeroExt.sndHom (SourceRing J C) (SourceRing J C)).restrictScalars K ∘ₗ
      (sourceThickeningLocus J C δ).toLinearMap)
    fun a b => by
      simp [fst_sourceThickeningLocus, mul_comm]

theorem sourceDerivation_polynomial (x : MvPolynomial (ProductVariables J) K') :
    sourceDerivation J C δ (algebraMap _ _ x) = (sourceThickeningPolynomial J C δ x).snd :=
  congrArg TrivSqZeroExt.snd (sourceThickeningLocus_polynomial J C δ x)

theorem sourceDerivation_algebraMap (c : K') :
    sourceDerivation J C δ (algebraMap K' _ c) = algebraMap K' _ (δ c) := by
  rw [IsScalarTower.algebraMap_apply K' (MvPolynomial (ProductVariables J) K') (SourceRing J C),
    sourceDerivation_polynomial, MvPolynomial.algebraMap_eq, sourceThickeningPolynomial,
    aevalTower_C]
  simp [sourceThickening]

theorem sourceDerivation_X (p : ProductVariables J) :
    sourceDerivation J C δ (algebraMap (MvPolynomial (ProductVariables J) K') _ (X p)) = 0 := by
  rw [sourceDerivation_polynomial, sourceThickeningPolynomial, aevalTower_X, TrivSqZeroExt.snd_inl]

/-- The extension kills the functions of the projection. -/
theorem sourceDerivation_projectionHom (x : MvPolynomial (ProductVariables J) K) :
    sourceDerivation J C δ (projectionHom J K C x) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C c => rw [projectionHom, aeval_C, Derivation.map_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul_X x p hx =>
    rw [map_mul, Derivation.leibniz, hx, projectionHom_X, sourceDerivation_X, smul_zero,
      smul_zero, add_zero]

variable {J} (hJ : ∀ a, Function.Injective (J a))
include hJ

theorem map_sourceDerivation_sourceMatrix {Ξ : ∀ a, Matrix (ι a) (ι a) K}
    (hδ : ∀ a, (C a).map δ = C a * (Ξ a).map (algebraMap K K')) (a : α) :
    (sourceMatrix J C a).map (sourceDerivation J C δ) =
      sourceMatrix J C a * (Ξ a).map (algebraMap K (SourceRing J C)) := by
  have hN : ((productNormal J K' a).map (algebraMap _ (SourceRing J C))).map
      (sourceDerivation J C δ) = 0 := by
    rw [← map_projectionHom_productNormal (K := K) C hJ a, Matrix.map_map]
    ext i l
    exact sourceDerivation_projectionHom J C δ _
  have hC : ((C a).map (algebraMap K' (SourceRing J C))).map (sourceDerivation J C δ) =
      (C a).map (algebraMap K' _) * (Ξ a).map (algebraMap K (SourceRing J C)) := by
    rw [Matrix.map_map, show ⇑(sourceDerivation J C δ) ∘ ⇑(algebraMap K' (SourceRing J C)) =
      ⇑(algebraMap K' (SourceRing J C)) ∘ δ from funext (sourceDerivation_algebraMap J C δ),
      ← Matrix.map_map, hδ a, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp,
      ← IsScalarTower.algebraMap_eq]
  have he : sourceMatrix J C a = (productNormal J K' a).map (algebraMap _ (SourceRing J C)) *
      (C a).map (algebraMap K' (SourceRing J C)) := by
    rw [sourceMatrix, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  rw [he, map_derivation_mul, hN, hC, Matrix.zero_mul, zero_add, Matrix.mul_assoc]

/-- Along the matrices `C` the extension lies over the vector field of `Ξ`. -/
theorem sourceDerivation_actionHom {Ξ : ∀ a, Matrix (ι a) (ι a) K}
    (hδ : ∀ a, (C a).map δ = C a * (Ξ a).map (algebraMap K K'))
    (x : MvPolynomial (ProductVariables J) K) :
    sourceDerivation J C δ (actionHom J K C x) = actionHom J K C (vectorField J Ξ x) := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [actionHom, aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq,
      Derivation.map_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul_X x p hx =>
    obtain ⟨a, p⟩ := p
    suffices h : sourceDerivation J C δ (actionHom J K C (X ⟨a, p⟩)) =
        actionHom J K C (vectorField J Ξ (X ⟨a, p⟩)) by
      simp only [map_mul, Derivation.leibniz, hx, h, smul_eq_mul, map_add]
    have hM := map_sourceDerivation_sourceMatrix C δ hJ hδ a
    have e := congrArg (fun M : Matrix (Fin (d a)) (ι a) (SourceRing J C) =>
      M.map (sourceDerivation J C δ)) (submatrix_mul_actionMatrix J C a)
    simp only [map_derivation_mul, ← Matrix.submatrix_map, hM, submatrix_mul_right] at e
    generalize hA : (sourceMatrix J C a).submatrix id (J a) = A at e
    have hAM : A * actionMatrix J C a = sourceMatrix J C a := by
      rw [← hA, submatrix_mul_actionMatrix]
    have hu : IsUnit A.det := by rw [← hA]; exact isUnit_det_sourceMatrix J C a
    have key : (actionMatrix J C a).map (sourceDerivation J C δ) =
        actionMatrix J C a * (Ξ a).map (algebraMap K _) -
          (actionMatrix J C a * (Ξ a).map (algebraMap K _)).submatrix id (J a) *
            actionMatrix J C a := by
      rw [eq_inv_mul_of_mul_eq hu (eq_sub_of_add_eq' e), submatrix_mul_right]
      refine (eq_inv_mul_of_mul_eq hu ?_).symm
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAM]
    have hE : (productNormal J K a * (Ξ a).map MvPolynomial.C -
        (productNormal J K a * (Ξ a).map MvPolynomial.C).submatrix id (J a) *
          productNormal J K a).map (actionHom J K C) =
        actionMatrix J C a * (Ξ a).map (algebraMap K _) -
          (actionMatrix J C a * (Ξ a).map (algebraMap K _)).submatrix id (J a) *
            actionMatrix J C a := by
      rw [Matrix.map_sub _ (map_sub (actionHom J K C)), Matrix.map_mul, Matrix.map_mul,
        ← Matrix.submatrix_map, Matrix.map_mul, map_actionHom_productNormal C hJ, Matrix.map_map]
      rw [show ⇑(actionHom J K C) ∘ ⇑(MvPolynomial.C : K →+* MvPolynomial (ProductVariables J) K) =
        ⇑(algebraMap K (SourceRing J C)) from funext (actionHom J K C).commutes]
    rw [actionHom_X, vectorField_X]
    exact (congrFun (congrFun key p.1) p.2.1).trans (congrFun (congrFun hE p.1) p.2.1).symm

/-- A map out of the ring of the locus intertwines the extension with a derivation that kills
the charts and is `δ` on `K'`. -/
theorem sourceLift_sourceDerivation {S : Type*} [CommRing S] [Algebra K S] (γ : K' →ₐ[K] S)
    (χ : MvPolynomial (ProductVariables J) K →ₐ[K] S)
    (h : ∀ a, IsUnit (((productNormal J K a).map χ * (C a).map γ).submatrix id (J a)).det)
    (D : Derivation K S S) (hγ : ∀ c, D (γ c) = γ (δ c)) (hχ : ∀ p, D (χ (X p)) = 0)
    (z : SourceRing J C) :
    D (sourceLift C hJ γ χ h z) = sourceLift C hJ γ χ h (sourceDerivation J C δ z) := by
  have hP : ∀ x : MvPolynomial (ProductVariables J) K',
      D (sourceLift C hJ γ χ h (algebraMap _ _ x)) =
        sourceLift C hJ γ χ h (sourceDerivation J C δ (algebraMap _ _ x)) := fun x => by
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        sourceDerivation_algebraMap, sourceLift_algebraMap, sourceLift_algebraMap, hγ]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul_X x p hx =>
      have hXp : D (sourceLift C hJ γ χ h (algebraMap _ (SourceRing J C)
          (X p : MvPolynomial (ProductVariables J) K'))) = 0 := by
        rw [sourceLift_polynomial, aevalTower_X, hχ]
      simp only [map_mul, Derivation.leibniz, sourceDerivation_X, hXp, hx, zero_add, smul_eq_mul,
        mul_zero]
  obtain ⟨⟨x, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (minorProduct J C)) z
  have e := congrArg (fun z => D (sourceLift C hJ γ χ h z)) hz
  have e' := congrArg (fun z => sourceLift C hJ γ χ h (sourceDerivation J C δ z)) hz
  simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hP] at e e'
  refine (((IsLocalization.map_units (SourceRing J C) s).map
    (sourceLift C hJ γ χ h)).mul_right_cancel ?_)
  linear_combination e - e'

end Grassmannian
