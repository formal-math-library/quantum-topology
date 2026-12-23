/-
The loops coloured by weighted sums of the simple objects of a modular category.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.LoopAround
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.SimpleClassDecomposition

/-!
# Loops of the regular colour, with and without a twist

In a modular category over an algebraically closed field a strand `V` is encircled by loops
coloured by the simple objects `a`, weighted by `d(a)` times a power of the twist of `a`.

* `BordismPresentation.sum_dim_twist_smul_loopAround`: with weights `d(a) θ(a)` the sum of the
  loops is `τ⁺ θ_V⁻¹`.
* `BordismPresentation.sum_dim_inv_twist_smul_loopAround`: with weights `d(a) θ(a)⁻¹` it is
  `τ⁻ θ_V`.
* `BordismPresentation.sum_dim_smul_loopAround_eq_zero` and
  `BordismPresentation.sum_dim_smul_loopAround_eq_smul`: with weights `d(a)` it is the dimension
  of the category times the projection on the part of `V` isomorphic to sums of the unit, on
  objects where this part is zero or one copy of the unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat

universe w v u

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

section Linear

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C}

include k in
omit [BraidedCategory C] [RightRigidCategory C] [IsAlgClosed k] in
/-- Morphisms out of an object of a fusion category that agree after every morphism from a
chosen simple object are equal. -/
theorem hom_ext_of_out {V W : C} {F G : V ⟶ W}
    (h : ∀ (a : SimpleClass C) (g : a.out ⟶ V), g ≫ F = g ≫ G) : F = G := by
  obtain ⟨n, f, b, ⟨hb⟩, ⟨e⟩⟩ := exists_bilimit_simpleClass_out (C := C) V
  rw [← cancel_epi e.hom]
  refine hb.isColimit.hom_ext fun x => ?_
  exact ((Category.assoc _ _ _).symm.trans (h _ (b.ι x.as ≫ e.hom))).trans (Category.assoc _ _ _)

variable (k) in
include k in
omit [BraidedCategory C] [RightRigidCategory C] [IsAlgClosed k] in
/-- Two natural endomorphisms of the identity functor of a fusion category that agree on the
chosen simple objects agree on every object. -/
theorem natural_ext_of_out {φ ψ : ∀ X : C, X ⟶ X}
    (hφ : ∀ {X Y : C} (g : X ⟶ Y), g ≫ φ Y = φ X ≫ g)
    (hψ : ∀ {X Y : C} (g : X ⟶ Y), g ≫ ψ Y = ψ X ≫ g)
    (h : ∀ a : SimpleClass C, φ a.out = ψ a.out) (V : C) : φ V = ψ V :=
  hom_ext_of_out (k := k) fun a g => by rw [hφ, hψ, h]

omit [IsAlgClosed k] [IsFusion k C] in
/-- A weighted sum of loops is natural in the encircled strand. -/
theorem sum_smul_loopAround_naturality {ι : Type*} [Fintype ι] (c : ι → k) (X : ι → C)
    (θ : 𝟭 C ≅ 𝟭 C) {V W : C} (g : V ⟶ W) :
    g ≫ (∑ i, c i • loopAround θ (X i) W) = (∑ i, c i • loopAround θ (X i) V) ≫ g := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    loopAround_naturality]

variable [Fintype (SimpleClass C)]

variable (k) in
/-- A weighted sum of loops around a simple object is the scalar given by the S-matrix. -/
theorem sum_smul_loopAround_out (hθ : IsTwist θ) (c : SimpleClass C → k) (w : SimpleClass C) :
    ∑ a : SimpleClass C, c a • loopAround θ a.out w.out =
      ((∑ a : SimpleClass C, c a * sMatrix k θ a w) / ribbonScalarDim k θ w.out) • 𝟙 w.out := by
  rw [Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [loopAround_out_eq_smul k hθ, smul_smul, sMatrix_symm k θ w a, mul_div_assoc]

variable (k) in
/-- **The loop of the twisted regular colour.**  The sum over the simple objects `a` of
`d(a) θ(a)` times the loop coloured `a` around `V` is `τ⁺ θ_V⁻¹`. -/
theorem sum_dim_twist_smul_loopAround (h : IsPremodular k θ) (V : C) :
    ∑ a : SimpleClass C,
        (ribbonScalarDim k θ a.out * twistScalar k θ a.out) • loopAround θ a.out V =
      gaussSum k θ 1 • θ.inv.app V := by
  refine natural_ext_of_out k
    (φ := fun X => ∑ a : SimpleClass C,
      (ribbonScalarDim k θ a.out * twistScalar k θ a.out) • loopAround θ a.out X)
    (ψ := fun X => gaussSum k θ 1 • θ.inv.app X)
    (fun g => sum_smul_loopAround_naturality _ _ θ g) (fun g => ?_) (fun w => ?_) V
  · rw [Linear.comp_smul, Linear.smul_comp]
    exact congrArg _ (θ.inv.naturality g)
  · rw [sum_smul_loopAround_out k h.2.1, inv_app_out (k := k), smul_smul]
    congr 1
    have hd : ribbonScalarDim k θ w.out ≠ 0 := ribbonScalarDim_ne_zero k θ w.out
    rw [div_eq_iff hd]
    calc ∑ a : SimpleClass C,
        ribbonScalarDim k θ a.out * twistScalar k θ a.out * sMatrix k θ a w
        = ∑ a : SimpleClass C,
          twistScalar k θ a.out * ribbonScalarDim k θ a.out * sMatrix k θ a w :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
          rw [h.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix w]
          ring

variable [DecidableEq (SimpleClass C)]

variable (k) in
/-- **The loop of the inversely twisted regular colour.**  In a modular category the sum over the
simple objects `a` of `d(a) θ(a)⁻¹` times the loop coloured `a` around `V` is `τ⁻ θ_V`. -/
theorem sum_dim_inv_twist_smul_loopAround (h : IsModular k θ) (V : C) :
    ∑ a : SimpleClass C,
        (ribbonScalarDim k θ a.out * (twistScalar k θ a.out)⁻¹) • loopAround θ a.out V =
      gaussSum k θ (-1) • θ.hom.app V := by
  refine natural_ext_of_out k
    (φ := fun X => ∑ a : SimpleClass C,
      (ribbonScalarDim k θ a.out * (twistScalar k θ a.out)⁻¹) • loopAround θ a.out X)
    (ψ := fun X => gaussSum k θ (-1) • θ.hom.app X)
    (fun g => sum_smul_loopAround_naturality _ _ θ g) (fun g => ?_) (fun w => ?_) V
  · rw [Linear.comp_smul, Linear.smul_comp]
    exact congrArg _ (θ.hom.naturality g)
  · rw [sum_smul_loopAround_out k h.1.2.1,
      ← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k w.out), smul_smul]
    congr 1
    have hd : ribbonScalarDim k θ w.out ≠ 0 := ribbonScalarDim_ne_zero k θ w.out
    rw [div_eq_iff hd]
    calc ∑ a : SimpleClass C,
        ribbonScalarDim k θ a.out * (twistScalar k θ a.out)⁻¹ * sMatrix k θ a w
        = ∑ a : SimpleClass C,
          (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out * sMatrix k θ a w :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
          rw [h.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix w]
          ring

variable (k) in
/-- The loop of the regular colour around a simple object is zero unless this is the unit, when
it is the dimension of the category. -/
theorem sum_dim_smul_loopAround_out (h : IsModular k θ) (w : SimpleClass C) :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out • loopAround θ a.out w.out =
      (if w = SimpleClass.unit k C then premodularDim k θ else 0) • 𝟙 w.out := by
  rw [sum_smul_loopAround_out k h.1.2.1,
    h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k)]
  split_ifs with hw
  · subst hw
    rw [ribbonScalarDim_unit_out k θ h.1.2.1, div_one]
  · rw [zero_div]

variable (k) in
/-- The loop of the regular colour kills an object without invariants. -/
theorem sum_dim_smul_loopAround_eq_zero (h : IsModular k θ) {V : C}
    (hV : ∀ g : 𝟙_ C ⟶ V, g = 0) :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out • loopAround θ a.out V = 0 := by
  refine hom_ext_of_out (k := k) fun w g => ?_
  rw [sum_smul_loopAround_naturality, sum_dim_smul_loopAround_out k h, comp_zero]
  split_ifs with hw
  · subst hw
    obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso (k := k) (C := C)
    rw [← cancel_epi e1.inv, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      hV (e1.inv ≫ g), smul_zero, comp_zero]
  · rw [zero_smul, zero_comp]

variable (k) in
/-- The loop of the regular colour around an object with one copy of the unit is the dimension
of the category times the projection on this copy. -/
theorem sum_dim_smul_loopAround_eq_smul (h : IsModular k θ) {V : C} (ι₀ : 𝟙_ C ⟶ V)
    (π₀ : V ⟶ 𝟙_ C) (hι : ι₀ ≫ π₀ = 𝟙 _) (hV : ∀ g : 𝟙_ C ⟶ V, ∃ c : k, g = c • ι₀) :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out • loopAround θ a.out V =
      premodularDim k θ • (π₀ ≫ ι₀) := by
  refine hom_ext_of_out (k := k) fun w g => ?_
  rw [sum_smul_loopAround_naturality, sum_dim_smul_loopAround_out k h]
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso (k := k) (C := C)
  split_ifs with hw
  · subst hw
    obtain ⟨c, hc⟩ := hV (e1.inv ≫ g)
    have hg : g = c • (e1.hom ≫ ι₀) := by
      rw [← Linear.comp_smul, ← hc, e1.hom_inv_id_assoc]
    rw [hg, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    simp only [Linear.smul_comp, Category.assoc, reassoc_of% hι]
  · have h0 : g ≫ π₀ = 0 := by
      rw [← cancel_mono e1.inv, zero_comp]
      exact hom_eq_zero_of_ne k hw _
    rw [zero_smul, zero_comp, Linear.comp_smul, ← Category.assoc, h0, zero_comp, smul_zero]

end Linear

end BordismPresentation
