import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidLineBundle
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The dual algebra of a multiplicative line bundle over a finite groupoid

A multiplicative line bundle `K` over a groupoid `N` gives a line `L_f` for every arrow `f` and
gluing isomorphisms `L_f ⊗ L_g ≃ L_{f ≫ g}`.  The direct sum `A` of the lines is a coalgebra, and
this file constructs its dual algebra `A* = ⊕ L_f*`: the product of a functional `ξ₁` on `L_f`
with a functional `ξ₂` on `L_g` is the functional on `L_{f ≫ g}` which corresponds to `ξ₁ ⊗ ξ₂`
under the dual of the gluing isomorphism, and it is zero when the arrows are not composable.

In a gauge theory with finite gauge group `Γ`, the groupoid is that of the classes of
`Γ`-bundles over the cylinder, of which `Γ` acting on itself by conjugation is a model, and
`A*` is the dual algebra of the coalgebra which the theory attaches to the circle.

## Main definitions

* `CategoryTheory.Groupoid.MultiplicativeLineBundle.DualAlgebra`: the space `⊕ L_f*`, with its
  product, its unit and its structure of algebra over `ℂ`.
* `CategoryTheory.Groupoid.MultiplicativeLineBundle.dualAlgebra`: the same as an object of the
  category of algebras over `ℂ`.
-/

open CategoryTheory TensorProduct

universe u v w

noncomputable section

namespace CategoryTheory.Groupoid.MultiplicativeLineBundle

variable {N : Type u} [Groupoid.{v} N] (K : MultiplicativeLineBundle.{u, v, w} N)

/-- The dual of the gluing isomorphism `L_f ⊗ L_g ≃ L_h` of a multiplicative line bundle, for
`f ≫ g = h`: it sends functionals `φ` on `L_f` and `ψ` on `L_g` to the functional on `L_h` whose
value at the gluing of `a ⊗ b` is `φ a * ψ b`. -/
def dualGlue {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) :
    Module.Dual ℂ (K.line f) →ₗ[ℂ] Module.Dual ℂ (K.line g) →ₗ[ℂ] Module.Dual ℂ (K.line h) :=
  TensorProduct.curry (Module.Dual.transpose (R := ℂ) (K.mul e).symm.toLinearMap ∘ₗ
    TensorProduct.dualDistrib ℂ (K.line f) (K.line g))

theorem dualGlue_apply_mul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (φ : Module.Dual ℂ (K.line f)) (ψ : Module.Dual ℂ (K.line g)) (a : K.line f) (b : K.line g) :
    K.dualGlue e φ ψ (K.mul e (a ⊗ₜ b)) = φ a * ψ b := by
  simp [dualGlue, Module.Dual.transpose_apply]

/-- A functional on the line of a composite is determined by its values on the gluings. -/
theorem dual_ext_mul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    {φ ψ : Module.Dual ℂ (K.line h)}
    (H : ∀ (a : K.line f) (b : K.line g), φ (K.mul e (a ⊗ₜ b)) = ψ (K.mul e (a ⊗ₜ b))) :
    φ = ψ := by
  have key : φ ∘ₗ (K.mul e).toLinearMap = ψ ∘ₗ (K.mul e).toLinearMap := TensorProduct.ext' H
  ext c
  simpa using congrArg (fun l : Module.Dual ℂ (K.line f ⊗[ℂ] K.line g) => l ((K.mul e).symm c)) key

/-- The dual gluing is associative, as the gluing of the lines is. -/
theorem dualGlue_assoc {W X Y Z : N} {f : W ⟶ X} {g : X ⟶ Y} {k : Y ⟶ Z} {fg : W ⟶ Y}
    {gk : X ⟶ Z} {h : W ⟶ Z} (efg : f ≫ g = fg) (egk : g ≫ k = gk) (e₁ : fg ≫ k = h)
    (e₂ : f ≫ gk = h) (φ : Module.Dual ℂ (K.line f)) (ψ : Module.Dual ℂ (K.line g))
    (χ : Module.Dual ℂ (K.line k)) :
    K.dualGlue e₁ (K.dualGlue efg φ ψ) χ = K.dualGlue e₂ φ (K.dualGlue egk ψ χ) := by
  refine K.dual_ext_mul e₁ fun ab c => ?_
  obtain ⟨t, rfl⟩ := (K.mul efg).surjective ab
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [dualGlue_apply_mul, dualGlue_apply_mul, K.mul_assoc efg egk e₁ e₂, dualGlue_apply_mul,
      dualGlue_apply_mul, _root_.mul_assoc]
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- The functional on the line of an identity arrow which is `1` at the unit vector. -/
def dualUnit (X : N) : Module.Dual ℂ (K.line (𝟙 X)) := innerₛₗ ℂ (K.unit X)

/-- The unit vector of a multiplicative line bundle has norm one. -/
private theorem norm_unit (X : N) : ‖K.unit X‖ = 1 := by
  have : Nontrivial (K.line (𝟙 X)) :=
    Module.nontrivial_of_finrank_eq_succ (K.line (𝟙 X)).finrank_eq_one
  have h := congrArg norm (K.mul_unit_left (𝟙 X) (K.unit X))
  rw [K.norm_mul] at h
  have h0 : K.unit X ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := exists_ne (0 : K.line (𝟙 X))
    exact ha (by rw [← K.mul_unit_left (𝟙 X) a, h0, zero_tmul, map_zero])
  have hpos := norm_pos_iff.2 h0
  nlinarith

theorem dualUnit_apply_unit (X : N) : K.dualUnit X (K.unit X) = 1 := by
  simp [dualUnit, K.norm_unit X]

theorem eq_dualUnit_smul_unit (X : N) (a : K.line (𝟙 X)) : a = K.dualUnit X a • K.unit X := by
  have h0 : K.unit X ≠ 0 := fun h => by simpa [h] using K.norm_unit X
  obtain ⟨c, rfl⟩ :=
    (finrank_eq_one_iff_of_nonzero' (K.unit X) h0).1 (K.line (𝟙 X)).finrank_eq_one a
  rw [map_smul, K.dualUnit_apply_unit, smul_eq_mul, mul_one]

theorem dualGlue_dualUnit_left {X Y : N} (f : X ⟶ Y) (ψ : Module.Dual ℂ (K.line f)) :
    K.dualGlue (Category.id_comp f) (K.dualUnit X) ψ = ψ := by
  refine K.dual_ext_mul (Category.id_comp f) fun a b => ?_
  rw [dualGlue_apply_mul]
  conv_rhs => rw [K.eq_dualUnit_smul_unit X a, ← smul_tmul', map_smul, K.mul_unit_left, map_smul]
  rfl

theorem dualGlue_dualUnit_right {X Y : N} (f : X ⟶ Y) (φ : Module.Dual ℂ (K.line f)) :
    K.dualGlue (Category.comp_id f) φ (K.dualUnit Y) = φ := by
  refine K.dual_ext_mul (Category.comp_id f) fun a b => ?_
  rw [dualGlue_apply_mul]
  conv_rhs => rw [K.eq_dualUnit_smul_unit Y b, tmul_smul, map_smul, K.mul_unit_right, map_smul]
  exact mul_comm _ _

/-- The space `A* = ⊕ L_f*` of the dual algebra of a multiplicative line bundle over a groupoid
with finitely many arrows: a family of functionals, one on the line of each arrow. -/
def DualAlgebra : Type max u v w := ∀ f : Σ X Y : N, X ⟶ Y, Module.Dual ℂ (K.line f.2.2)

namespace DualAlgebra

instance : AddCommGroup K.DualAlgebra :=
  inferInstanceAs (AddCommGroup (∀ f : Σ X Y : N, X ⟶ Y, Module.Dual ℂ (K.line f.2.2)))

instance : Module ℂ K.DualAlgebra :=
  inferInstanceAs (Module ℂ (∀ f : Σ X Y : N, X ⟶ Y, Module.Dual ℂ (K.line f.2.2)))

variable {K}

@[ext]
theorem ext {ξ η : K.DualAlgebra} (h : ∀ {X Y : N} (f : X ⟶ Y), ξ ⟨X, Y, f⟩ = η ⟨X, Y, f⟩) :
    ξ = η :=
  funext fun f => h f.2.2

theorem dualGlue_congr {X Y Z : N} {f : X ⟶ Y} {g g' : Y ⟶ Z} {h : X ⟶ Z} (hg : g = g')
    (e : f ≫ g = h) (e' : f ≫ g' = h) (φ : Module.Dual ℂ (K.line f)) (η : K.DualAlgebra) :
    K.dualGlue e φ (η ⟨Y, Z, g⟩) = K.dualGlue e' φ (η ⟨Y, Z, g'⟩) := by
  subst hg
  rfl

theorem add_apply (ξ η : K.DualAlgebra) (f : Σ X Y : N, X ⟶ Y) : (ξ + η) f = ξ f + η f :=
  rfl

theorem zero_apply (f : Σ X Y : N, X ⟶ Y) : (0 : K.DualAlgebra) f = 0 :=
  rfl

theorem smul_apply (c : ℂ) (ξ : K.DualAlgebra) (f : Σ X Y : N, X ⟶ Y) : (c • ξ) f = c • ξ f :=
  rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (ξ : ι → K.DualAlgebra) (f : Σ X Y : N, X ⟶ Y) :
    (∑ i ∈ s, ξ i) f = ∑ i ∈ s, ξ i f :=
  Finset.sum_apply (M := fun f : Σ X Y : N, X ⟶ Y => Module.Dual ℂ (K.line f.2.2)) f s ξ

section Single

variable [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)]

variable (K) in
/-- The inclusion of the summand `L_f*` of `A*`: a functional on the line of the arrow `f`, as the
element of `A*` which is zero on the lines of the other arrows. -/
def single {X Y : N} (f : X ⟶ Y) : Module.Dual ℂ (K.line f) →ₗ[ℂ] K.DualAlgebra :=
  LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => Module.Dual ℂ (K.line f.2.2)) ⟨X, Y, f⟩

theorem single_apply_same {X Y : N} (f : X ⟶ Y) (φ : Module.Dual ℂ (K.line f)) :
    single K f φ ⟨X, Y, f⟩ = φ :=
  Pi.single_eq_same _ _

theorem single_apply_of_ne {X Y : N} (f : X ⟶ Y) (φ : Module.Dual ℂ (K.line f))
    {g : Σ X Y : N, X ⟶ Y} (h : g ≠ ⟨X, Y, f⟩) : single K f φ g = 0 :=
  Pi.single_eq_of_ne h _

/-- Every element of `A*` is the sum of its components. -/
theorem sum_single [Fintype N] [∀ X Y : N, Fintype (X ⟶ Y)] (ξ : K.DualAlgebra) :
    ∑ f : Σ X Y : N, X ⟶ Y, single K f.2.2 (ξ f) = ξ :=
  Finset.univ_sum_single (M := fun f : Σ X Y : N, X ⟶ Y => Module.Dual ℂ (K.line f.2.2)) ξ

end Single

section Conv

variable [Fintype N] [∀ X Y : N, Fintype (X ⟶ Y)]

/-- The product of `A*`: the component of `conv ξ η` at an arrow `h` is the sum, over the
factorisations `h = f ≫ g`, of the dual gluings of the components of `ξ` at `f` and of `η` at
`g`.  The factorisations of `h : X ⟶ Z` are indexed by the arrows `f` out of `X`, with
`g = f⁻¹ ≫ h`. -/
def conv (ξ η : K.DualAlgebra) : K.DualAlgebra := fun h =>
  ∑ f : Σ Y : N, h.1 ⟶ Y,
    K.dualGlue (show f.2 ≫ Groupoid.inv f.2 ≫ h.2.2 = h.2.2 by simp)
      (ξ ⟨h.1, f.1, f.2⟩) (η ⟨f.1, h.2.1, Groupoid.inv f.2 ≫ h.2.2⟩)

theorem conv_apply (ξ η : K.DualAlgebra) {X Z : N} (h : X ⟶ Z) :
    conv ξ η ⟨X, Z, h⟩ = ∑ f : Σ Y : N, X ⟶ Y,
      K.dualGlue (show f.2 ≫ Groupoid.inv f.2 ≫ h = h by simp)
        (ξ ⟨X, f.1, f.2⟩) (η ⟨f.1, Z, Groupoid.inv f.2 ≫ h⟩) :=
  rfl

theorem add_conv (ξ ξ' η : K.DualAlgebra) : conv (ξ + ξ') η = conv ξ η + conv ξ' η := by
  refine DualAlgebra.ext fun h => ?_
  rw [add_apply, conv_apply, conv_apply, conv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by rw [add_apply, map_add, LinearMap.add_apply]

theorem conv_add (ξ η η' : K.DualAlgebra) : conv ξ (η + η') = conv ξ η + conv ξ η' := by
  refine DualAlgebra.ext fun h => ?_
  rw [add_apply, conv_apply, conv_apply, conv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by rw [add_apply, map_add]

theorem zero_conv (η : K.DualAlgebra) : conv 0 η = 0 := by
  refine DualAlgebra.ext fun h => ?_
  rw [conv_apply, zero_apply]
  exact Finset.sum_eq_zero fun f _ => by rw [zero_apply, map_zero, LinearMap.zero_apply]

theorem conv_zero (ξ : K.DualAlgebra) : conv ξ 0 = 0 := by
  refine DualAlgebra.ext fun h => ?_
  rw [conv_apply, zero_apply]
  exact Finset.sum_eq_zero fun f _ => by rw [zero_apply, map_zero]

theorem smul_conv (c : ℂ) (ξ η : K.DualAlgebra) : conv (c • ξ) η = c • conv ξ η := by
  refine DualAlgebra.ext fun h => ?_
  rw [smul_apply, conv_apply, conv_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [smul_apply, map_smul, LinearMap.smul_apply]

theorem conv_smul (c : ℂ) (ξ η : K.DualAlgebra) : conv ξ (c • η) = c • conv ξ η := by
  refine DualAlgebra.ext fun h => ?_
  rw [smul_apply, conv_apply, conv_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [smul_apply, map_smul]

/-- The arrows out of `X` and the arrows out of the target of `k : X ⟶ W` correspond by
`f ↦ k⁻¹ ≫ f`. -/
def shiftEquiv {X W : N} (k : X ⟶ W) : (Σ Y : N, X ⟶ Y) ≃ Σ Y : N, W ⟶ Y where
  toFun f := ⟨f.1, Groupoid.inv k ≫ f.2⟩
  invFun g := ⟨g.1, k ≫ g.2⟩
  left_inv f := by simp
  right_inv g := by simp

theorem conv_assoc (ξ η ζ : K.DualAlgebra) : conv (conv ξ η) ζ = conv ξ (conv η ζ) := by
  refine DualAlgebra.ext fun {X Z} h => ?_
  rw [conv_apply, conv_apply]
  simp only [conv_apply, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Fintype.sum_equiv (shiftEquiv k.2) _ _ fun f => ?_
  rw [K.dualGlue_assoc (k := Groupoid.inv f.2 ≫ h) (gk := Groupoid.inv k.2 ≫ h) _ (by simp) _
    (by simp)]
  congr 1
  exact dualGlue_congr (by simp [shiftEquiv]) _ _ _ ζ

/-- The product of functionals on the lines of composable arrows `f` and `g` is their dual gluing,
a functional on the line of `f ≫ g`. -/
theorem conv_single_single [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)] {X Y Z : N}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (φ : Module.Dual ℂ (K.line f))
    (ψ : Module.Dual ℂ (K.line g)) :
    conv (single K f φ) (single K g ψ) = single K h (K.dualGlue e φ ψ) := by
  subst e
  refine DualAlgebra.ext fun {X' Z'} h' => ?_
  rw [conv_apply]
  by_cases hh : (⟨X', Z', h'⟩ : Σ X Y : N, X ⟶ Y) = ⟨X, Z, f ≫ g⟩
  · obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hh
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hh)
    obtain rfl : h' = f ≫ g := eq_of_heq hh
    rw [single_apply_same, Finset.sum_eq_single (⟨Y, f⟩ : Σ Y : N, X' ⟶ Y)]
    · rw [single_apply_same, dualGlue_congr (g' := g) (by simp) _ rfl, single_apply_same]
    · rintro ⟨Y', f'⟩ _ hf
      rw [single_apply_of_ne, map_zero, LinearMap.zero_apply]
      intro he
      apply hf
      dsimp only at he
      obtain ⟨-, he⟩ := Sigma.mk.inj_iff.1 he
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq he)
      rw [eq_of_heq he]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [single_apply_of_ne _ _ hh]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (⟨X', k.1, k.2⟩ : Σ X Y : N, X ⟶ Y) = ⟨X, Y, f⟩
    · have h2 : (⟨k.1, Z', Groupoid.inv k.2 ≫ h'⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨Y, Z, g⟩ := by
        intro h2
        apply hh
        obtain ⟨k1, k2⟩ := k
        obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
        obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h1)
        obtain rfl : k2 = f := eq_of_heq h1
        obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h2
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
        have h3 : Groupoid.inv k2 ≫ h' = g := eq_of_heq h2
        rw [← h3]
        simp
      rw [single_apply_of_ne _ _ h2, map_zero]
    · rw [single_apply_of_ne _ _ h1, map_zero, LinearMap.zero_apply]

/-- The product of functionals on the lines of arrows which are not composable is zero. -/
theorem conv_single_single_of_ne [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    {X Y Y' Z : N} (f : X ⟶ Y) (g : Y' ⟶ Z) (hY : Y ≠ Y') (φ : Module.Dual ℂ (K.line f))
    (ψ : Module.Dual ℂ (K.line g)) : conv (single K f φ) (single K g ψ) = 0 := by
  refine DualAlgebra.ext fun {X' Z'} h' => ?_
  rw [conv_apply, zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : (⟨X', k.1, k.2⟩ : Σ X Y : N, X ⟶ Y) = ⟨X, Y, f⟩
  · have h2 : (⟨k.1, Z', Groupoid.inv k.2 ≫ h'⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨Y', Z, g⟩ := fun h2 =>
      hY ((congrArg (fun s : Σ X Y : N, X ⟶ Y => s.2.1) h1).symm.trans (congrArg Sigma.fst h2))
    rw [single_apply_of_ne _ _ h2, map_zero]
  · rw [single_apply_of_ne _ _ h1, map_zero, LinearMap.zero_apply]

end Conv

section One

variable [Fintype N] [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)]

variable (K) in
/-- The unit of `A*`: the functional `dualUnit` on the line of every identity arrow, and zero on
the lines of the other arrows. -/
def one : K.DualAlgebra := ∑ X : N, single K (𝟙 X) (K.dualUnit X)

theorem one_apply_id (X : N) : one K ⟨X, X, 𝟙 X⟩ = K.dualUnit X := by
  rw [one, sum_apply, Finset.sum_eq_single X, single_apply_same]
  · exact fun X' _ hne => single_apply_of_ne _ _ fun h => hne (congrArg Sigma.fst h).symm
  · exact fun h => absurd (Finset.mem_univ X) h

theorem one_apply_of_ne {X Y : N} (g : X ⟶ Y)
    (hg : ∀ X' : N, (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨X', X', 𝟙 X'⟩) : one K ⟨X, Y, g⟩ = 0 := by
  rw [one, sum_apply]
  exact Finset.sum_eq_zero fun X' _ => single_apply_of_ne _ _ (hg X')

variable [∀ X Y : N, Fintype (X ⟶ Y)]

theorem one_conv (η : K.DualAlgebra) : conv (one K) η = η := by
  refine DualAlgebra.ext fun {X Z} h => ?_
  rw [conv_apply, Finset.sum_eq_single (⟨X, 𝟙 X⟩ : Σ Y : N, X ⟶ Y)]
  · rw [one_apply_id, dualGlue_congr (g' := h) (by simp) _ (Category.id_comp h),
      K.dualGlue_dualUnit_left]
  · rintro ⟨Y, f⟩ _ hf
    rw [one_apply_of_ne, map_zero, LinearMap.zero_apply]
    rintro X' he
    dsimp only at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq he)
    exact hf (by rw [eq_of_heq he])
  · exact fun h' => absurd (Finset.mem_univ _) h'

theorem conv_one (ξ : K.DualAlgebra) : conv ξ (one K) = ξ := by
  refine DualAlgebra.ext fun {X Z} h => ?_
  rw [conv_apply, Finset.sum_eq_single (⟨Z, h⟩ : Σ Y : N, X ⟶ Y)]
  · rw [dualGlue_congr (g' := 𝟙 Z) (by simp) _ (Category.comp_id h), one_apply_id,
      K.dualGlue_dualUnit_right]
  · rintro ⟨Y, f⟩ _ hf
    rw [one_apply_of_ne, map_zero]
    rintro X' he
    apply hf
    dsimp only at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq he)
    have he' : Groupoid.inv f ≫ h = 𝟙 _ := eq_of_heq he
    have hfh : f = h := by
      calc f = f ≫ Groupoid.inv f ≫ h := by rw [he', Category.comp_id]
        _ = h := by simp
    rw [hfh]
  · exact fun h' => absurd (Finset.mem_univ _) h'

end One

variable [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]

instance instRing : Ring K.DualAlgebra :=
  { (inferInstance : AddCommGroup K.DualAlgebra) with
    mul := conv
    one := one K
    mul_assoc := conv_assoc
    one_mul := one_conv
    mul_one := conv_one
    left_distrib := conv_add
    right_distrib := add_conv
    zero_mul := zero_conv
    mul_zero := conv_zero }

instance instAlgebra : Algebra ℂ K.DualAlgebra :=
  Algebra.ofModule smul_conv conv_smul

end DualAlgebra

variable [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]

/-- The dual algebra `A*` of the coalgebra `A = ⊕ L_f` of a multiplicative line bundle over a
groupoid with finitely many arrows, as an algebra over `ℂ`.  Its space is the direct sum
`⊕ L_f*` of the duals of the lines, over the arrows `f` of the groupoid.  The product of
`ξ₁ ∈ L_f*` and `ξ₂ ∈ L_g*` is zero unless `f` and `g` are composable, and is then the element
of the dual of `L_{f ≫ g}` which corresponds to `ξ₁ ⊗ ξ₂` under the dual of the gluing
isomorphism `L_f ⊗ L_g ≃ L_{f ≫ g}`; the unit is the sum of the functionals on the lines of the
identity arrows which are `1` at their unit vectors.

The source takes for the groupoid the classes of `Γ`-bundles over the cylinder, for a finite
group `Γ`, composed by gluing the cylinders end to end, and for the lines those of the gauge
theory of a cocycle; the algebra is then the dual algebra of the coalgebra of the circle.  The
groupoid of `Γ` acting on itself by conjugation is a model of that groupoid.
See more: freed-quinn-finite-gauge-group p.24
See more: freed-quinn-finite-gauge-group p.24 -/
abbrev dualAlgebra : AlgCat.{max u v w} ℂ := AlgCat.of ℂ K.DualAlgebra

end CategoryTheory.Groupoid.MultiplicativeLineBundle
