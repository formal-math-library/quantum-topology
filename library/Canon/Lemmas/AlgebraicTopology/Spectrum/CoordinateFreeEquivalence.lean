/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Coordinates

/-!
# Orthogonal spectra in coordinates are continuous functors

Let `O` be the category of finite-dimensional real inner product spaces whose morphisms are pairs of
an isometric embedding and a vector orthogonal to its image, with a base point. Every inner product
space is isometric to some `ℝⁿ`, and every morphism `ℝⁿ → ℝᵏ` is an inclusion of coordinates with a
vector, followed by an orthogonal matrix. So the based continuous functors on `O` are the sequences
of based spaces with actions of the orthogonal groups and structure maps.

## Main results

* `OrthogonalSpectrum.isEquivalence_toOrthogonalSpectrum`: the equivalence of categories.
* `MatrixGroupSpectrum.exists_continuousFunctor`: every spectrum in coordinates is a functor.
* `MatrixGroupSpectrum.Hom.bijective_naturalTransformation`: the morphisms of spectra are the
  natural transformations.
-/

open CategoryTheory CoordinateFreeOrthogonalSpectrum ComplementaryLemmas.BoxProduct
open scoped OnePoint

noncomputable section

namespace MatrixGroupSpectrum

/-- The coordinates of an orthonormal basis of `V`. -/
def coordinateIsometry (V : LinearIsometryEquivCat.{0}) :
    V.carrier ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V.carrier)) :=
  (stdOrthonormalBasis ℝ V.carrier).repr

/-- A morphism of coordinatized spectra is natural for the morphisms `ℝⁿ → ℝᵏ` of `O`. -/
theorem Hom.f_act_coordinates {X Y : CoordinateFreeOrthogonalSpectrum.{0}}
    (φ : toOrthogonalSpectrum.obj X ⟶ toOrthogonalSpectrum.obj Y) {n k : ℕ} (x : X.X (euclid n))
    (g : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    φ.f k (X.act (euclid n) (euclid k) x g) = Y.act (euclid n) (euclid k) (φ.f n x) g :=
  (map_act φ x g).trans (map_act (𝟙 (toOrthogonalSpectrum.obj Y)) (φ.f n x) g).symm

instance : toOrthogonalSpectrum.Faithful where
  map_injective {X Y} φ ψ h := by
    have h₁ (n : ℕ) (x : X.X (euclid n)) : φ.f (euclid n) x = ψ.f (euclid n) x :=
      congrFun (congrFun (congrArg Hom.f h) n) x
    refine ComplementaryLemmas.BoxProduct.hom_ext fun V x => ?_
    have h₂ := congrArg (Y.act (euclid _) V · (isoPt (coordinateIsometry V).symm))
      (h₁ _ (X.act V (euclid _) x (isoPt (coordinateIsometry V))))
    simpa only [φ.f_act, ψ.f_act, Y.act_comp, isoPt_comp_symm, Y.act_id] using h₂

instance : toOrthogonalSpectrum.Full where
  map_surjective {X Y} φ := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ n, X.X (euclid n) → Y.X (euclid n), ψ = φ.f := ⟨_, rfl⟩
    have hc (n : ℕ) : Continuous (ψ n) := hψ ▸ φ.continuous_f n
    have hb (n : ℕ) : ψ n (X.base (euclid n)) = Y.base (euclid n) := hψ ▸ φ.f_base n
    have ha {n k : ℕ} (x : X.X (euclid n)) (g : OrthogonalEmbeddingSpace
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
        ψ k (X.act (euclid n) (euclid k) x g) = Y.act (euclid n) (euclid k) (ψ n x) g :=
      hψ ▸ Hom.f_act_coordinates φ x g
    refine ⟨{ f := fun V x => Y.act (euclid _) V (ψ _ (X.act V (euclid _) x
                (isoPt (coordinateIsometry V)))) (isoPt (coordinateIsometry V).symm)
              continuous_f := fun V => (Y.continuous_act _ V).comp (((hc _).comp
                ((X.continuous_act V _).comp (continuous_id.prodMk continuous_const))).prodMk
                  continuous_const)
              f_base := fun V => by rw [X.act_base, hb, Y.act_base]
              f_act := fun V W x g => ?_ }, OrthogonalSpectrum.hom_ext ?_⟩
    · have h : X.act W (euclid _) (X.act V W x g) (isoPt (coordinateIsometry W)) =
          X.act (euclid _) (euclid _) (X.act V (euclid _) x (isoPt (coordinateIsometry V)))
            ((isoPt (coordinateIsometry V).symm).comp (g.comp (isoPt (coordinateIsometry W)))) := by
        rw [X.act_comp, X.act_comp, ← comp_assoc, isoPt_comp_symm, id_comp]
      rw [h, ha, Y.act_comp, Y.act_comp, comp_assoc, comp_assoc, isoPt_comp_symm, comp_id]
    · refine Eq.trans (funext fun n => funext fun x => ?_) hψ
      refine (congrArg (Y.act _ (euclid n) · _) (ha x _)).trans ?_
      rw [Y.act_comp, isoPt_comp_symm, Y.act_id]

/-- The based continuous functor on `O` of a coordinatized spectrum. -/
def coordinateFree (Z : OrthogonalSpectrum.{0}) : CoordinateFreeOrthogonalSpectrum.{0} where
  X V := Z.X (Module.finrank ℝ V.carrier)
  base V := Z.base _
  act V W x f := evalAt Z x
    ((isoPt (coordinateIsometry V).symm).comp (f.comp (isoPt (coordinateIsometry W))))
  continuous_act V W := (continuous_evalAt Z _ _).comp (continuous_fst.prodMk
    ((continuous_orthogonalEmbeddingSpace_comp _ _ _).comp (continuous_const.prodMk
      ((continuous_orthogonalEmbeddingSpace_comp _ _ _).comp
        (continuous_snd.prodMk continuous_const)))))
  act_base _ _ _ := evalAt_base Z _
  act_infty _ _ x := evalAt_infty Z x
  act_id V x := by rw [id_comp, isoPt_symm_comp, evalAt_id]
  act_comp U V W x f g := by
    rw [evalAt_evalAt, comp_assoc, comp_assoc, ← comp_assoc (isoPt (coordinateIsometry V)),
      isoPt_comp_symm, id_comp, ← comp_assoc f]

/-- A coordinatized spectrum is that of its functor on `O`. -/
def coordinateFreeIso (Z : OrthogonalSpectrum.{0}) :
    toOrthogonalSpectrum.obj (coordinateFree Z) ≅ Z where
  hom :=
    { f := fun n x => evalAt Z x (isoPt (coordinateIsometry (euclid n)).symm)
      continuous_f := fun n => (continuous_evalAt Z _ n).comp
        (continuous_id.prodMk continuous_const)
      f_base := fun n => evalAt_base Z _
      f_act := fun n A (x : Z.X (Module.finrank ℝ (euclid n).carrier)) => by
        refine (evalAt_evalAt Z _ _ _).trans ?_
        rw [← evalAt_matrixPt, evalAt_evalAt, comp_assoc, comp_assoc, isoPt_comp_symm, comp_id]
      f_σ := fun n m k h (x : Z.X (Module.finrank ℝ (euclid n).carrier)) v => by
        refine (evalAt_evalAt Z _ _ _).trans ?_
        rw [← evalAt_structurePt, evalAt_evalAt, comp_assoc, comp_assoc, isoPt_comp_symm, comp_id] }
  inv :=
    { f := fun n x => evalAt Z x (isoPt (coordinateIsometry (euclid n)))
      continuous_f := fun n => (continuous_evalAt Z n _).comp
        (continuous_id.prodMk continuous_const)
      f_base := fun n => evalAt_base Z _
      f_act := fun n A x => by
        refine Eq.trans ?_ (evalAt_evalAt Z _ _ _).symm
        rw [← evalAt_matrixPt, evalAt_evalAt, ← comp_assoc (isoPt _), isoPt_comp_symm, id_comp]
      f_σ := fun n m k h x v => by
        refine Eq.trans ?_ (evalAt_evalAt Z _ _ _).symm
        rw [← evalAt_structurePt, evalAt_evalAt, ← comp_assoc (isoPt _), isoPt_comp_symm,
          id_comp] }
  hom_inv_id := OrthogonalSpectrum.hom_ext (funext fun n => funext fun x =>
    (evalAt_evalAt Z _ _ _).trans ((congrArg (evalAt Z x) (isoPt_symm_comp _)).trans
      (evalAt_id Z x)))
  inv_hom_id := OrthogonalSpectrum.hom_ext (funext fun n => funext fun x =>
    (evalAt_evalAt Z _ _ _).trans ((congrArg (evalAt Z x) (isoPt_comp_symm _)).trans
      (evalAt_id Z x)))

/-- Every spectrum in coordinates, based spaces `X n` with actions of the orthogonal groups and
equivariant structure maps, comes from a based continuous functor on the category `O`. -/
theorem exists_continuousFunctor
    (Z : MatrixGroupSpectrum.{0} ℝ fun n => Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ X : CoordinateFreeOrthogonalSpectrum.{0}, Nonempty (toOrthogonalSpectrum.obj X ≅ Z) :=
  ⟨coordinateFree Z, ⟨coordinateFreeIso Z⟩⟩

/-- **Morphisms of orthogonal spectra are natural transformations**: restriction to the spaces `ℝⁿ`
is a bijection from the natural transformations of based continuous functors on `O` onto the
morphisms of the spectra in coordinates. -/
theorem Hom.bijective_naturalTransformation (X Y : CoordinateFreeOrthogonalSpectrum.{0}) :
    Function.Bijective fun φ : CoordinateFreeOrthogonalSpectrum.Hom X Y =>
      (toOrthogonalSpectrum.map φ :
        MatrixGroupSpectrum.Hom (toOrthogonalSpectrum.obj X) (toOrthogonalSpectrum.obj Y)) :=
  ⟨toOrthogonalSpectrum.map_injective, toOrthogonalSpectrum.map_surjective⟩

end MatrixGroupSpectrum

/-- **Orthogonal spectra are continuous functors**: the category of orthogonal spectra in
coordinates is equivalent to that of the based continuous functors on the category `O` of
finite-dimensional inner product spaces. -/
theorem OrthogonalSpectrum.isEquivalence_toOrthogonalSpectrum :
    (toOrthogonalSpectrum :
      CoordinateFreeOrthogonalSpectrum.{0} ⥤ OrthogonalSpectrum.{0}).IsEquivalence :=
  have : toOrthogonalSpectrum.EssSurj := ⟨MatrixGroupSpectrum.exists_continuousFunctor⟩
  { }
