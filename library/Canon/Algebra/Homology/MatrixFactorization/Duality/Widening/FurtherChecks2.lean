import Canon.Algebra.Homology.MatrixFactorization.Duality
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.PowerSeries.Inverse

universe v u

open CategoryTheory IsLocalRing TensorProduct

namespace TwoPeriodicComplex

variable {K : Type u} [CommRing K] {C D : TwoPeriodicComplex.{v} K}

/-- Homotopic homomorphisms of 2-complexes induce the same map on cohomology: if
`f - g = h d + d h` then `H(f) = H(g)`, in both degrees, over any commutative ring.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem cohomologyMap_eq_of_homotopic {f g : C ⟶ D} (h : Duplex.homotopic f g) :
    cohomologyMap f = cohomologyMap g := by
  obtain ⟨H⟩ := h
  have h₀ : cohomologyZeroMap f = cohomologyZeroMap g := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    refine Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨H.h₀ x.1, ?_⟩)
    have e := LinearMap.congr_fun H.eq₀ x.1
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.mp x.2, map_zero, zero_add] at e
    exact e.symm
  have h₁ : cohomologyOneMap f = cohomologyOneMap g := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    refine Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨H.h₁ x.1, ?_⟩)
    have e := LinearMap.congr_fun H.eq₁ x.1
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.mp x.2, map_zero, zero_add] at e
    exact e.symm
  change (cohomologyZeroMap f).prodMap (cohomologyOneMap f) =
    (cohomologyZeroMap g).prodMap (cohomologyOneMap g)
  rw [h₀, h₁]

end TwoPeriodicComplex

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

section Reduction

variable [IsLocalRing R]

/-- The `R`-linear isomorphism `k ⊗_R X ≅ X/mX` of a module `X` over a commutative local ring `R`
with residue field `k`, the base change against the source's quotient:
`TensorProduct.quotTensorEquivQuotSMul` at the maximal ideal `m`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
noncomputable def tensorEquivQuotient (X : Type v) [AddCommGroup X] [Module R X] :
    ResidueField R ⊗[R] X ≃ₗ[R] X ⧸ (maximalIdeal R • (⊤ : Submodule R X)) :=
  TensorProduct.quotTensorEquivQuotSMul X (maximalIdeal R)

/-- The isomorphism `k ⊗_R X ≅ X/mX` is `k`-linear: the residue `r̄ ∈ k` of `r ∈ R` acts on
`k ⊗_R X` as `r` acts on `X/mX`, for a commutative local ring `R` with residue field `k`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotient_residue_smul (X : Type v) [AddCommGroup X] [Module R X] (r : R)
    (x : ResidueField R ⊗[R] X) :
    tensorEquivQuotient X (residue R r • x) = r • tensorEquivQuotient X x := by
  rw [← ResidueField.algebraMap_eq, algebraMap_smul, map_smul]

/-- The isomorphism `k ⊗_R X ≅ X/mX` carries the base change `k ⊗ d` of a linear map `d : X → Y`
to the map `X/mX → Y/mY` that `d` induces on the quotients, for a commutative local ring `R`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotient_comp_baseChange {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (d : X →ₗ[R] Y) (x : ResidueField R ⊗[R] X) :
    tensorEquivQuotient Y (d.baseChange (ResidueField R) x) =
      (maximalIdeal R • (⊤ : Submodule R X)).mapQ (maximalIdeal R • (⊤ : Submodule R Y)) d
        (Submodule.smul_top_le_comap_smul_top _ d) (tensorEquivQuotient X x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    change TensorProduct.quotTensorEquivQuotSMul Y (maximalIdeal R)
        (Ideal.Quotient.mk (maximalIdeal R) r ⊗ₜ[R] d x) =
      Submodule.mapQ _ _ d _ (TensorProduct.quotTensorEquivQuotSMul X (maximalIdeal R)
        (Ideal.Quotient.mk (maximalIdeal R) r ⊗ₜ[R] x))
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Submodule.mapQ_apply, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- For an `(R, w)`-factorization `M`, `w ∈ m`, the isomorphism `k ⊗_R M⁰ ≅ M⁰/mM⁰` carries the
differential `d₀` of the reduction `k ⊗_R M` to the map `M⁰/mM⁰ → M¹/mM¹` induced by `d₀`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotient_reduction_d₀ (hw : w ∈ maximalIdeal R)
    (M : MatrixFactorization.{v} R w) (x : ResidueField R ⊗[R] M.obj.X₀) :
    tensorEquivQuotient M.obj.X₁ (((reduction hw).obj M).d₀ x) =
      (maximalIdeal R • (⊤ : Submodule R M.obj.X₀)).mapQ
        (maximalIdeal R • (⊤ : Submodule R M.obj.X₁)) M.obj.d₀
        (Submodule.smul_top_le_comap_smul_top _ _) (tensorEquivQuotient M.obj.X₀ x) :=
  tensorEquivQuotient_comp_baseChange M.obj.d₀ x

/-- For an `(R, w)`-factorization `M`, `w ∈ m`, the isomorphism `k ⊗_R M¹ ≅ M¹/mM¹` carries the
differential `d₁` of the reduction `k ⊗_R M` to the map `M¹/mM¹ → M⁰/mM⁰` induced by `d₁`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotient_reduction_d₁ (hw : w ∈ maximalIdeal R)
    (M : MatrixFactorization.{v} R w) (x : ResidueField R ⊗[R] M.obj.X₁) :
    tensorEquivQuotient M.obj.X₀ (((reduction hw).obj M).d₁ x) =
      (maximalIdeal R • (⊤ : Submodule R M.obj.X₁)).mapQ
        (maximalIdeal R • (⊤ : Submodule R M.obj.X₀)) M.obj.d₁
        (Submodule.smul_top_le_comap_smul_top _ _) (tensorEquivQuotient M.obj.X₁ x) :=
  tensorEquivQuotient_comp_baseChange M.obj.d₁ x

/-- The isomorphisms `k ⊗_R Mⁱ ≅ Mⁱ/mMⁱ` are natural in the factorization: for a homomorphism
`f : M → N` of `(R, w)`-factorizations, `w ∈ m`, they carry the reduction `k ⊗ f` to the maps
`Mⁱ/mMⁱ → Nⁱ/mNⁱ` induced by `f⁰` and `f¹`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem tensorEquivQuotient_reduction_map (hw : w ∈ maximalIdeal R)
    {M N : MatrixFactorization.{v} R w} (f : M ⟶ N) :
    (∀ x : ResidueField R ⊗[R] M.obj.X₀,
      tensorEquivQuotient N.obj.X₀ (((reduction hw).map f).f₀ x) =
        (maximalIdeal R • (⊤ : Submodule R M.obj.X₀)).mapQ
          (maximalIdeal R • (⊤ : Submodule R N.obj.X₀)) f.hom.f₀
          (Submodule.smul_top_le_comap_smul_top _ _) (tensorEquivQuotient M.obj.X₀ x)) ∧
    (∀ x : ResidueField R ⊗[R] M.obj.X₁,
      tensorEquivQuotient N.obj.X₁ (((reduction hw).map f).f₁ x) =
        (maximalIdeal R • (⊤ : Submodule R M.obj.X₁)).mapQ
          (maximalIdeal R • (⊤ : Submodule R N.obj.X₁)) f.hom.f₁
          (Submodule.smul_top_le_comap_smul_top _ _) (tensorEquivQuotient M.obj.X₁ x)) :=
  ⟨tensorEquivQuotient_comp_baseChange f.hom.f₀, tensorEquivQuotient_comp_baseChange f.hom.f₁⟩

/-- Homotopic homomorphisms `f ≃ g : M → N` of `(R, w)`-factorizations, `w ∈ m`, induce the same
map `H(M) → H(N)` on cohomology (`cohomologyMap` of their reductions), so that `H` descends to
HMF^all_w; `R` is any commutative local ring.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem cohomologyMap_reduction_eq_of_homotopic (hw : w ∈ maximalIdeal R)
    {M N : MatrixFactorization.{v} R w} {f g : M ⟶ N} (h : homotopic f g) :
    TwoPeriodicComplex.cohomologyMap ((reduction hw).map f) =
      TwoPeriodicComplex.cohomologyMap ((reduction hw).map g) := by
  obtain ⟨H⟩ := h
  refine TwoPeriodicComplex.cohomologyMap_eq_of_homotopic
    ⟨⟨H.h₀.baseChange (ResidueField R), H.h₁.baseChange (ResidueField R), ?_, ?_⟩⟩
  · have e := congrArg (LinearMap.baseChange (ResidueField R)) H.eq₀
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_comp,
      LinearMap.baseChange_comp] at e
    exact e
  · have e := congrArg (LinearMap.baseChange (ResidueField R)) H.eq₁
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_comp,
      LinearMap.baseChange_comp] at e
    exact e

end Reduction

/-- The residue field of the source's ring `ℚ⟦x⟧` is `ℚ`: a ring isomorphism
`ResidueField ℚ⟦x⟧ ≃+* ℚ` sending the residue of a power series to its constant coefficient, so
that for `R = ℚ⟦x⟧` the reduction `k ⊗_R M` is over the source's `ℚ`.
Catalogue: qt-def-cohomology-h-m-of-a-factorization. -/
theorem exists_residueField_powerSeries_rat_equiv :
    ∃ e : ResidueField (PowerSeries ℚ) ≃+* ℚ,
      ∀ p : PowerSeries ℚ, e (residue (PowerSeries ℚ) p) = PowerSeries.constantCoeff p :=
  ⟨PowerSeries.residueFieldOfPowerSeries, fun _ => rfl⟩

section Homotopy

variable [IsLocalRing R] (hw : w ∈ maximalIdeal R)

/-- The homotopy relation on MF_w: two homomorphisms of factorizations with finite-dimensional
cohomology are related when they are homotopic as homomorphisms of factorizations.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
def finiteCohomologyHomotopic_w : HomRel (FiniteCohomologyCategory.{v} hw) :=
  fun _ _ f g => homotopic f.hom g.hom

/-- The homotopy relation on MF_w is a congruence, inherited from homotopy of factorizations.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
theorem finiteCohomologyHomotopic_congruence :
    Congruence (finiteCohomologyHomotopic_w.{v} hw) where
  equivalence :=
    { refl := fun f => (Congruence.equivalence (r := homotopic)).refl f.hom
      symm := fun h => (Congruence.equivalence (r := homotopic)).symm h
      trans := fun h h' => (Congruence.equivalence (r := homotopic)).trans h h' }
  comp_left := fun f _ _ h => HomRel.comp_left (r := homotopic) f.hom h
  comp_right := fun g h => HomRel.comp_right (r := homotopic) g.hom h

/-- The canonical functor MF_w ⥤ HMF_w, `M ↦ M` on objects and `f ↦` the homotopy class of `f`.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
def finiteCohomologyToHomotopy_w :
    FiniteCohomologyCategory.{v} hw ⥤ FiniteCohomologyHomotopyCategory.{v} hw :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Quotient.functor homotopic) fun M => M.property

/-- The canonical functor from the quotient of MF_w by the homotopy relation to
`FiniteCohomologyHomotopyCategory` (HMF_w), induced by `finiteCohomologyToHomotopy_w`, for a
commutative local ring `R` and `w ∈ m`.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
def quotientToFiniteCohomologyHomotopyCategory :
    CategoryTheory.Quotient (finiteCohomologyHomotopic_w.{v} hw) ⥤
      FiniteCohomologyHomotopyCategory.{v} hw :=
  CategoryTheory.Quotient.lift _ (finiteCohomologyToHomotopy_w hw) fun _ _ _ _ h =>
    ObjectProperty.hom_ext _ (CategoryTheory.Quotient.sound _ h)

/-- The canonical functor from the quotient of MF_w by the homotopy relation to HMF_w is the
identity on objects: the class of `M` goes to `M`.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
theorem quotientToFiniteCohomologyHomotopyCategory_obj (M : FiniteCohomologyCategory.{v} hw) :
    ((quotientToFiniteCohomologyHomotopyCategory hw).obj
        ((Quotient.functor (finiteCohomologyHomotopic_w hw)).obj M)).obj.as = M.obj :=
  rfl

/-- The canonical functor from the quotient of MF_w by the homotopy relation to HMF_w is bijective
on objects.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
theorem quotientToFiniteCohomologyHomotopyCategory_obj_bijective :
    Function.Bijective (quotientToFiniteCohomologyHomotopyCategory.{v} hw).obj := by
  refine ⟨fun X Y h => ?_, fun Y => ⟨⟨⟨Y.obj.as, Y.property⟩⟩, rfl⟩⟩
  obtain ⟨⟨X, hX⟩⟩ := X
  obtain ⟨⟨Y, hY⟩⟩ := Y
  have e : X = Y := congrArg (fun Z => Z.obj.as) h
  subst e
  rfl

/-- The canonical functor from the quotient of MF_w by the homotopy relation to HMF_w is bijective
on homomorphisms: `Hom_{MF_w}(M, N)/homotopy ≅ Hom_{HMF_w}(M, N)`. With the bijection on objects
this makes the functor an isomorphism of categories. Here `R` is any commutative local ring with
`w ∈ m` (the source's `ℚ⟦x⟧`, `w ∈ m²`, widened); `w` need not be a potential.
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
theorem quotientToFiniteCohomologyHomotopyCategory_map_bijective
    (X Y : CategoryTheory.Quotient (finiteCohomologyHomotopic_w.{v} hw)) :
    Function.Bijective
      fun f : X ⟶ Y => (quotientToFiniteCohomologyHomotopyCategory hw).map f := by
  have := finiteCohomologyHomotopic_congruence hw
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    change (finiteCohomologyToHomotopy_w hw).map f = (finiteCohomologyToHomotopy_w hw).map g at h
    have h' : (CategoryTheory.Quotient.functor homotopic).map f.hom =
        (CategoryTheory.Quotient.functor homotopic).map g.hom :=
      congrArg (fun φ => φ.hom) h
    exact (CategoryTheory.Quotient.functor_map_eq_iff (finiteCohomologyHomotopic_w hw) f g).mpr
      ((CategoryTheory.Quotient.functor_map_eq_iff homotopic f.hom g.hom).mp h')
  · obtain ⟨g', hg'⟩ : ∃ g' : X.obj ⟶ Y.obj,
        (CategoryTheory.Quotient.functor homotopic).map g' = g.hom :=
      (CategoryTheory.Quotient.functor homotopic).map_surjective g.hom
    exact ⟨(CategoryTheory.Quotient.functor _).map (ObjectProperty.homMk g'),
      ObjectProperty.hom_ext _ hg'⟩

/-- The canonical functor from the quotient of MF_w by the homotopy relation to HMF_w is an
equivalence of categories (it is bijective on objects and on homomorphisms).
Catalogue: qt-def-categories-mf-w-and-hmf-w-of-finite-dimensional-cohomology-f. -/
theorem quotientToFiniteCohomologyHomotopyCategory_isEquivalence :
    (quotientToFiniteCohomologyHomotopyCategory.{v} hw).IsEquivalence where
  faithful := ⟨fun h => (quotientToFiniteCohomologyHomotopyCategory_map_bijective hw _ _).1 h⟩
  full := ⟨fun f => (quotientToFiniteCohomologyHomotopyCategory_map_bijective hw _ _).2 f⟩
  essSurj := ⟨fun Y => ⟨⟨⟨Y.obj.as, Y.property⟩⟩, ⟨Iso.refl _⟩⟩⟩

end Homotopy

end MatrixFactorization
