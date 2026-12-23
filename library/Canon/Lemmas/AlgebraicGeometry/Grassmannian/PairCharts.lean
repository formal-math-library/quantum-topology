/-
The affine charts of a product of two Grassmannians.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.AffineChart
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The affine charts of a product of two Grassmannians

For an injective list `J` of columns the Grassmannian has an affine space as chart: its coordinates
are the entries off the columns `J` of a matrix with the identity in these columns.  Two such lists
give a chart of the product of two Grassmannians over the base.

## Main definitions

* `Grassmannian.affineChart k hJ`: the chart of the list `J`.
* `Grassmannian.pairChart k hI hJ`: the chart of the product for the lists `I` and `J`.

## Main results

* `Grassmannian.exists_mem_range_pairChart`: these open immersions cover the product.
-/

open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open scoped TensorProduct

universe u

noncomputable section

namespace Grassmannian

variable (k : Type u) [CommRing k] {ι : Type u} {a b : ℕ} {I : Fin a → ι} {J : Fin b → ι}

theorem isUnit_det_normalMatrix (hJ : Function.Injective J) :
    IsUnit ((normalMatrix k J).submatrix id J).det := by
  rw [normalMatrix_submatrix hJ, Matrix.det_one]
  exact isUnit_one

/-- The chart of the Grassmannian for an injective list of columns, an affine space. -/
def affineChart (hJ : Function.Injective J) :
    Spec (.of (MvPolynomial (ChartVariables J) k)) ⟶ scheme k ι b :=
  chartPoint (normalMatrix k J) J (isUnit_det_normalMatrix k hJ)

/-- An affine chart is the open set where its Plücker coordinate does not vanish. -/
theorem exists_affineChart_eq (hJ : Function.Injective J) :
    ∃ e : Spec (.of (MvPolynomial (ChartVariables J) k)) ≅
        Spec (.of (HomogeneousLocalization.Away (grading k ι b) (coordinate (k := k) J))),
      affineChart k hJ = e.hom ≫ Proj.awayι _ _ (coordinate_mem_grading J) one_pos :=
  have : IsIso (CommRingCat.ofHom
      (liftPoint (normalMatrix k J) (isUnit_eval_normalMatrix (k := k) hJ)).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (chartEquiv k hJ).symm.bijective
  ⟨asIso (Spec.map (CommRingCat.ofHom
    (liftPoint (normalMatrix k J) (isUnit_eval_normalMatrix (k := k) hJ)).toRingHom)), rfl⟩

instance (hJ : Function.Injective J) : IsOpenImmersion (affineChart k hJ) := by
  obtain ⟨e, he⟩ := exists_affineChart_eq k hJ
  rw [he]
  infer_instance

variable (ι b) in
/-- The affine charts cover the Grassmannian. -/
theorem exists_mem_range_affineChart (x : scheme k ι b) :
    ∃ (J : Fin b → ι) (hJ : Function.Injective J), x ∈ Set.range (affineChart k hJ) := by
  have hx : x ∈ ⨆ J : Fin b → ι, Proj.basicOpen (grading k ι b) (coordinate J) := by
    rw [iSup_basicOpen_coordinate]
    trivial
  obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  have hinj : Function.Injective J := by
    by_contra hJ'
    have h0 : coordinate (k := k) J = 0 := by
      obtain ⟨c, d, he, hcd⟩ := Function.not_injective_iff.1 hJ'
      refine Subtype.ext ?_
      rw [coe_coordinate, minorInAmbient, Matrix.det_zero_of_column_eq hcd (fun i ↦ by simp [he]),
        map_zero]
      rfl
    rw [h0, Proj.basicOpen_zero] at hJ
    exact hJ
  obtain ⟨e, he⟩ := exists_affineChart_eq k hinj
  rw [← Proj.opensRange_awayι _ _ (coordinate_mem_grading J) one_pos] at hJ
  obtain ⟨y, rfl⟩ := hJ
  exact ⟨J, hinj, e.inv y, by rw [he, ← Scheme.Hom.comp_apply, e.inv_hom_id_assoc]⟩

theorem affineChart_toBase (hJ : Function.Injective J) : affineChart k hJ ≫ toBase k ι b =
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (ChartVariables J) k))) :=
  point_toBase _ _ _ _

/-- An affine space with two lists of coordinates is the product of two affine spaces. -/
theorem exists_iso_pullback (σ τ : Type u) :
    ∃ e : Spec (.of (MvPolynomial (σ ⊕ τ) k)) ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))))
          (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial τ k)))),
      e.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (rename Sum.inl).toRingHom) ∧
        e.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (rename Sum.inr).toRingHom) := by
  let φ : MvPolynomial σ k ⊗[k] MvPolynomial τ k →ₐ[k] MvPolynomial (σ ⊕ τ) k :=
    (tensorEquivSum k σ τ k).toAlgHom
  have : IsIso (CommRingCat.ofHom φ.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (tensorEquivSum k σ τ k).bijective
  have h1 : φ.comp Algebra.TensorProduct.includeLeft = rename Sum.inl := by ext; simp [φ]
  have h2 : φ.comp Algebra.TensorProduct.includeRight = rename Sum.inr := by ext; simp [φ]
  refine ⟨asIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ≪≫ (pullbackSpecIso k _ _).symm, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackSpecIso_inv_fst, asIso_hom,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h1]
    rfl
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackSpecIso_inv_snd, asIso_hom,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h2]
    rfl

section Pair

variable (hI : Function.Injective I) (hJ : Function.Injective J)

/-- The chart of the product of two Grassmannians for two injective lists of columns: the
coordinates are the entries of two matrices with the identity in these columns. -/
def pairChart : Spec (.of (MvPolynomial (ChartVariables I ⊕ ChartVariables J) k)) ⟶
    pullback (toBase k ι a) (toBase k ι b) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (rename Sum.inl).toRingHom) ≫ affineChart k hI)
    (Spec.map (CommRingCat.ofHom (rename Sum.inr).toRingHom) ≫ affineChart k hJ) (by
      rw [Category.assoc, Category.assoc, affineChart_toBase, affineChart_toBase, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
      ext c
      simp)

/-- The chart of the product is the product of the charts. -/
theorem exists_pairChart_eq :
    ∃ e : Spec (.of (MvPolynomial (ChartVariables I ⊕ ChartVariables J) k)) ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (ChartVariables I) k))))
          (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (ChartVariables J) k)))),
      pairChart k hI hJ = e.hom ≫ pullback.map _ _ (toBase k ι a) (toBase k ι b)
        (affineChart k hI) (affineChart k hJ) (𝟙 _)
        ((Category.comp_id _).trans (affineChart_toBase k hI).symm)
        ((Category.comp_id _).trans (affineChart_toBase k hJ).symm) := by
  obtain ⟨e, h1, h2⟩ := exists_iso_pullback k (ChartVariables I) (ChartVariables J)
  refine ⟨e, pullback.hom_ext ?_ ?_⟩
  · rw [pairChart, pullback.lift_fst, Category.assoc, pullback.map, pullback.lift_fst,
      reassoc_of% h1]
  · rw [pairChart, pullback.lift_snd, Category.assoc, pullback.map, pullback.lift_snd,
      reassoc_of% h2]

instance : IsOpenImmersion (pairChart k hI hJ) := by
  obtain ⟨e, he⟩ := exists_pairChart_eq k hI hJ
  rw [he]
  infer_instance

/-- The chart of the product consists of the points with both projections in the charts. -/
theorem range_pairChart : Set.range (pairChart k hI hJ) =
    pullback.fst (toBase k ι a) (toBase k ι b) ⁻¹' Set.range (affineChart k hI) ∩
      pullback.snd (toBase k ι a) (toBase k ι b) ⁻¹' Set.range (affineChart k hJ) := by
  obtain ⟨e, he⟩ := exists_pairChart_eq k hI hJ
  rw [he, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (e.hom.homeomorph.surjective.range_comp _).trans
    (Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _)

theorem pairChart_toBase :
    pairChart k hI hJ ≫ pullback.fst (toBase k ι a) (toBase k ι b) ≫ toBase k ι a =
      Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial (ChartVariables I ⊕ ChartVariables J) k))) := by
  rw [pairChart, pullback.lift_fst_assoc, Category.assoc, affineChart_toBase, ← Spec.map_comp]
  congr 1
  ext c
  simp

end Pair

/-- The charts cover the product of two Grassmannians. -/
theorem exists_mem_range_pairChart (x : ↥(pullback (toBase k ι a) (toBase k ι b))) :
    ∃ (I : Fin a → ι) (J : Fin b → ι) (hI : Function.Injective I) (hJ : Function.Injective J),
      x ∈ Set.range (pairChart k hI hJ) := by
  obtain ⟨I, hI, h1⟩ :=
    exists_mem_range_affineChart k ι a (pullback.fst (toBase k ι a) (toBase k ι b) x)
  obtain ⟨J, hJ, h2⟩ :=
    exists_mem_range_affineChart k ι b (pullback.snd (toBase k ι a) (toBase k ι b) x)
  exact ⟨I, J, hI, hJ, (range_pairChart k hI hJ).ge ⟨h1, h2⟩⟩

end Grassmannian
