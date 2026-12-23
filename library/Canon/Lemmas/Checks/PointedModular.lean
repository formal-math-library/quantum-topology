/-
The S-matrix of the pointed category of a quadratic form.
-/
import Canon.Algebra.QuadraticForm.MulQuadraticForms
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.SimpleEndScalar
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.TensorCat.PreMetricGroupCategory

/-!
# The modular data of `C(G, q)`

Example 8.13.5 of Etingof, Gelaki, Nikshych and Ostrik: for a quadratic form `q` on a finite abelian
group `G` with values in the units of an algebraically closed field, the S-matrix of the pointed
category `C(G, q)` is the bicharacter `b` of `q`, so this category is modular exactly when `q` is
non-degenerate.  The example is proved here for every category `C(G, q)`, not for a model of it.

* `exists_equiv_sMatrix`: the simple objects, their twists and dimensions, and the S-matrix.
* `isModular_iff`: the criterion.
* `premodularDim_eq`: the dimension of the category is the order of the group.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u x

namespace Checks.PointedModular

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A simple object on which the twist and the self-braiding are the same scalar has dimension
`1`. -/
theorem ribbonDim_eq_id (hC : IsPremodular k θ) {X : C} [Simple X] {a : kˣ}
    (hβ : (β_ X X).hom = (a : k) • 𝟙 (X ⊗ X)) (hθ : θ.hom.app X = (a : k) • 𝟙 X) :
    ribbonDim θ X = 𝟙 (𝟙_ C) := by
  have := hC.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have h := hC.2.ribbonTrace_eq_ribbonTrace_leftPartialTrace (β_ X X).hom
  rw [hC.2.leftPartialTrace_braiding_self, hβ, hθ, ribbonTrace_smul, ribbonTrace_smul] at h
  have h1 : ribbonDim θ X ≫ ribbonDim θ X = ribbonDim θ X :=
    (ribbonDim_tensor hC.2.1 X X).symm.trans (smul_right_injective _ a.ne_zero h)
  obtain ⟨d, hd⟩ := simple_end_scalar_of_isAlgClosed k _ hu (ribbonDim θ X)
  have hd0 : d ≠ 0 := fun h0 => ribbonScalarDim_ne_zero k θ X (by
    rw [ribbonScalarDim, hd, h0, zero_smul, endScalar_zero])
  rw [hd, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
  rw [hd]
  exact smul_right_injective _ hd0 h1

omit [IsAlgClosed k] [RightRigidCategory C] in
/-- The double braiding of two objects is the scalar `c / (a * b)` when their twists and that of
their product are the scalars `a`, `b` and `c`. -/
theorem braiding_comp_braiding_eq_smul [MonoidalPreadditive C] [MonoidalLinear k C]
    (hθ : IsTwist θ) {X Y : C} {a b c : kˣ} (ha : θ.hom.app X = (a : k) • 𝟙 X)
    (hb : θ.hom.app Y = (b : k) • 𝟙 Y) (hc : θ.hom.app (X ⊗ Y) = (c : k) • 𝟙 (X ⊗ Y)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = ((c / (a * b) : kˣ) : k) • 𝟙 (X ⊗ Y) := by
  have h := hθ X Y
  have hab : ((a : k) • 𝟙 X) ⊗ₘ ((b : k) • 𝟙 Y) = ((a * b : kˣ) : k) • 𝟙 (X ⊗ Y) := by
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [ha, hb, hc, hab, Linear.comp_smul, Linear.comp_smul, Category.comp_id] at h
  refine smul_right_injective _ (a * b).ne_zero (h.symm.trans ?_)
  change _ = ((a * b : kˣ) : k) • ((c / (a * b) : kˣ) : k) • 𝟙 (X ⊗ Y)
  rw [smul_smul, ← Units.val_mul, mul_div_cancel]

variable {G : Type x} [CommGroup G] {q : G → kˣ}

/-- **Example 8.13.5.** The simple objects of a category `C(G, q)` are labelled by `G`.  The object
with label `g` has twist `q g` and dimension `1`, and the entry of the S-matrix at `g` and `h` is
`b(g, h) = q (g * h) / (q g * q h)`. -/
theorem exists_equiv_sMatrix (hC : IsPreMetricGroupCategory k θ q) :
    ∃ e : G ≃ SimpleClass C, (∀ g, twistScalar k θ (e g).out = q g) ∧
      (∀ g, ribbonScalarDim k θ (e g).out = 1) ∧
      ∀ g h, sMatrix k θ (e g) (e h) = ((q (g * h) / (q g * q h) : kˣ) : k) := by
  obtain ⟨hP, -, X, hs, hu, hm, hβ, ht⟩ := hC
  have := hP.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hone : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hdim (g : G) : ribbonDim θ (X g) = 𝟙 (𝟙_ C) :=
    have := hs g
    ribbonDim_eq_id hP (hβ g) (ht g)
  have hb : Function.Bijective fun g => SimpleClass.mk (h := hs g) (X g) := by
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · have := hs a
      have := hs b
      exact eq_of_iso_of_simple_family hs hu ((SimpleClass.mk_eq_mk_iff (X a) (X b)).1 hab)
    · obtain ⟨g, ⟨e⟩, -⟩ := hu a.out inferInstance
      have := hs g
      exact ⟨g, ((SimpleClass.mk_eq_mk_iff (X g) a.out).2 ⟨e.symm⟩).trans (SimpleClass.mk_out a)⟩
  have hout (g : G) : Nonempty ((SimpleClass.mk (h := hs g) (X g)).out ≅ X g) :=
    have := hs g
    SimpleClass.nonempty_out_mk_iso (X g)
  refine ⟨Equiv.ofBijective _ hb, fun g => ?_, fun g => ?_, fun g h => ?_⟩
  · have := hs g
    exact (twistScalar_eq_of_iso k θ (hout g).some).trans
      ((congrArg (endScalar k) (ht g)).trans (endScalar_smul_id k (id_nonzero (X g)) _))
  · exact (ribbonScalarDim_eq_of_iso k θ (hout g).some).trans
      ((congrArg (endScalar k) (hdim g)).trans (endScalar_id k (id_nonzero _)))
  · have := hs g
    have := hs h
    obtain ⟨m⟩ := hm g h
    have hgh := braiding_comp_braiding_eq_smul hP.2.1 (ht g) (ht h)
      (app_eq_smul_of_iso θ m.symm (ht (g * h)))
    have hd : ribbonTrace θ (𝟙 (X g ⊗ X h)) = 𝟙 (𝟙_ C) :=
      (ribbonDim_tensor hP.2.1 (X g) (X h)).trans (by rw [hdim, hdim, Category.comp_id])
    change sMatrix k θ (SimpleClass.mk (X g)) (SimpleClass.mk (X h)) = _
    rw [sMatrix_mk_mk, sPairing, hgh, ribbonTrace_smul, hd]
    exact endScalar_smul_id k (id_nonzero _) _

/-- The dimension of a category `C(G, q)` is the order of `G`. -/
theorem premodularDim_eq (hC : IsPreMetricGroupCategory k θ q) :
    premodularDim k θ = (Nat.card G : k) := by
  obtain ⟨e, -, hd, -⟩ := exists_equiv_sMatrix hC
  have := hC.1.1
  have := SimpleClass.finite_of_isFiniteAbelian k (C := C)
  have : Finite G := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite G
  rw [premodularDim, if_pos hC.1, premodularDimAux, ← finsum_comp_equiv e]
  simp [hd, finsum_eq_sum_of_fintype]

/-- **Example 8.13.5.** For a quadratic form `q`, a category `C(G, q)` is modular exactly when `q`
is non-degenerate: only `g = 1` has `q (g * h) = q g * q h` for every `h`. -/
theorem isModular_iff (hC : IsPreMetricGroupCategory k θ q) (hq : q ∈ mulQuadraticForms G kˣ) :
    IsModular k θ ↔ ∀ g, (∀ h, q (g * h) = q g * q h) → g = 1 := by
  classical
  obtain ⟨e, -, -, hS⟩ := exists_equiv_sMatrix hC
  have := hC.1.1
  have := SimpleClass.finite_of_isFiniteAbelian k (C := C)
  have : Finite G := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (SimpleClass C)
  have hmat : sMatrix k θ = (PairingMatrix.matrix (k := k) fun g h : G =>
      q (g * h) / (q g * q h)).submatrix e.symm e.symm := by
    ext a b
    obtain ⟨g, rfl⟩ := e.surjective a
    obtain ⟨h, rfl⟩ := e.surjective b
    rw [hS, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
      PairingMatrix.matrix_apply]
  have hl (x y z : G) := hq.2 x y z
  have hr (x y z : G) : q (x * (y * z)) / (q x * q (y * z)) =
      q (x * y) / (q x * q y) * (q (x * z) / (q x * q z)) := by
    rw [mul_comm x, mul_comm (q x), hl, mul_comm y x, mul_comm z x, mul_comm (q y), mul_comm (q z)]
  have hdet := PairingMatrix.det_matrix_ne_zero_iff (k := k)
    (fun g h : G => q (g * h) / (q g * q h)) hl hr
  simp only [div_eq_one] at hdet
  rw [← hdet, ← Matrix.det_submatrix_equiv_self e.symm, ← hmat,
    ← Matrix.nondegenerate_iff_det_ne_zero]
  exact ⟨fun h => h.2.2, fun h => ⟨hC.1, inferInstance, h⟩⟩

end Checks.PointedModular
