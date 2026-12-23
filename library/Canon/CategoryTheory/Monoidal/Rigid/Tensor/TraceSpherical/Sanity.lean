import Canon.CategoryTheory.Monoidal.Rigid.Tensor.TraceSpherical
import Mathlib.RingTheory.RootsOfUnity.Complex

universe w v u

noncomputable section

namespace CategoryTheory.TraceSphericalSanity

open MonoidalCategory MonoidalCategory.DoubleDualIso

/-- The objects of `Ln k G`. -/
structure Ln (k : Type) [Field k] (G : Type) [Group G] : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure. -/
instance : Category (Ln k G) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Ln k G} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Ln k G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Ln k G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Ln k G} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Ln k G} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Ln k G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Ln k G) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Ln k G} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Ln k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Ln k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance lnMonoidalStruct : MonoidalCategoryStruct (Ln k G) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Ln k G) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma v_whiskerLeft (X : Ln k G) {Y Z : Ln k G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Ln k G} (f : X ⟶ Y) (Z : Ln k G) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln k G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Ln k G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Ln k G) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Ln k G) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Ln k G) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Ln k G) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Ln k G) : v (ρ_ X).inv = 1 := by simp [v]; rfl

/-- The monoidal category `Ln k G`. -/
instance : MonoidalCategory (Ln k G) where
  tensorHom_def _ _ := hom_ext (by simp only [v_tensorHom, v_comp, v_whiskerRight, v_whiskerLeft])
  id_tensorHom_id _ _ := hom_ext (by simp only [v_tensorHom, v_id, mul_one])
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp only [v_comp, v_tensorHom]; ring)
  whiskerLeft_id _ _ := hom_ext (by simp only [v_whiskerLeft, v_id])
  id_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_id])
  associator_naturality _ _ _ := hom_ext (by
      simp only [v_comp, v_tensorHom, v_associator_hom, mul_one, one_mul]; ring)
  leftUnitor_naturality _ := hom_ext (by
      simp only [v_comp, v_whiskerLeft, v_leftUnitor_hom, mul_one, one_mul])
  rightUnitor_naturality _ := hom_ext (by
      simp only [v_comp, v_whiskerRight, v_rightUnitor_hom, mul_one, one_mul])
  pentagon _ _ _ _ := hom_ext (by
      simp only [v_comp, v_whiskerRight, v_associator_hom, v_whiskerLeft, mul_one])
  triangle _ _ := hom_ext (by
      simp only [v_comp, v_associator_hom, v_whiskerLeft, v_leftUnitor_hom, mul_one, v_whiskerRight,
        v_rightUnitor_hom])

/-- `gᘁ = g⁻¹`, with unit and counit `1`. -/
instance : RightRigidCategory (Ln k G) where
  rightDual X :=
    { rightDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (mul_inv_cancel X.as).symm) 1
          evaluation' := ofEq (by exact inv_mul_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by
              simp only [v_comp, v_whiskerLeft, v_ofEq, v_associator_inv, v_whiskerRight, mul_one,
                v_rightUnitor_hom, v_leftUnitor_inv])
          evaluation_coevaluation' := hom_ext (by
              simp only [v_comp, v_whiskerRight, v_ofEq, v_associator_hom, v_whiskerLeft, mul_one,
                v_leftUnitor_hom, v_rightUnitor_inv]) } }

@[simp] lemma rightDual_as (X : Ln k G) : (Xᘁ).as = X.as⁻¹ := rfl
@[simp] lemma v_coev (X : Ln k G) : v (η_ X Xᘁ) = 1 := rfl
@[simp] lemma v_ev (X : Ln k G) : v (ε_ X Xᘁ) = 1 := rfl
@[simp] lemma v_rightAdjointMate {X Y : Ln k G} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp [rightAdjointMate]

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Ln k G) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `k`-linear structure. -/
instance : Linear k (Ln k G) where
  homModule X Y := inferInstanceAs (Module k ↥(diag k X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

@[simp] lemma v_smul {X Y : Ln k G} (r : k) (f : X ⟶ Y) : v (r • f) = r * v f := rfl
@[simp] lemma v_zero {X Y : Ln k G} : v (0 : X ⟶ Y) = 0 := rfl

/-- Every object of `Ln k G` is simple. -/
lemma simple_ln (X : Ln k G) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hf h0
      have h : v (𝟙 Y) = v (f ≫ inv f) := by rw [IsIso.hom_inv_id]
      subst h0
      rw [Limits.zero_comp, v_id, v_zero] at h
      exact one_ne_zero h
    · intro hf
      have hY : Y.as = X.as := by
        by_contra h; exact hf (hom_ext (by rw [v_eq_zero f h]; rfl))
      have hv : v f ≠ 0 := fun h => hf (hom_ext (by rw [h]; rfl))
      exact ⟨⟨ofEq hY.symm (v f)⁻¹, hom_ext (by simp [hv]), hom_ext (by simp [hv])⟩⟩

/-- The natural (not necessarily tensor) isomorphism `ψ_g = χ(g)` of a function `χ`. -/
def psi (χ : G → kˣ) : DoubleDualIso (Ln k G) where
  iso X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)
  naturality {X Y} f := by
    apply hom_ext
    simp only [v_comp, v_isoOfEq_hom, v_rightAdjointMate]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring

/-- The pivotal structure `ψ_g = χ(g)` of a character `χ`. -/
def piv (χ : G →* kˣ) : PivotalStructure (Ln k G) where
  iso := (psi χ).iso
  naturality := (psi χ).naturality
  tensor X Y := by
    apply hom_ext
    simp [psi, rightDualTensorIso, rightDualIso, rightAdjointMate,
      ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, monoidalComp]

variable (χ : G → kˣ) {X Y : Ln k G}

lemma v_tracePlus (f : X ⟶ X) : v ((psi χ).tracePlus f) = v f * χ X.as := by
  simp [tracePlus, psi]

lemma v_traceMinus (f : X ⟶ X) : v ((psi χ).traceMinus f) = ↑(χ X.as)⁻¹ * v f := by
  simp [traceMinus, psi]

lemma piv_toDoubleDualIso (χ : G →* kˣ) : (piv χ).toDoubleDualIso = psi χ := rfl

/-- The embedding `ℚ → ℝ` of the subfield `⊤ ⊆ ℚ`. -/
def ϕQ : (⊤ : Subfield ℚ) →+* ℝ := (Rat.castHom ℝ).comp (⊤ : Subfield ℚ).subtype

/-- The sign character `ℤˣ → ℚˣ`. -/
def sgn : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The sign pivotal structure `ψ_{±1} = ±1` on `Ln ℚ ℤˣ` is spherical but not positive:
`d(-1) = -1` at the simple object `-1`. -/
theorem sign_spherical_not_positive :
    (∀ X : Ln ℚ ℤˣ, (piv sgn).toDoubleDualIso.dimPlus X = (piv sgn).toDoubleDualIso.dimMinus X) ∧
      ¬ (piv sgn).IsPositiveSpherical ϕQ := by
  refine ⟨fun X => ?_, fun h => ?_⟩
  · have hi : (sgn X.as)⁻¹ = sgn X.as :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, Int.units_mul_self, map_one])
    apply hom_ext
    rw [piv_toDoubleDualIso, dimPlus, dimMinus, v_tracePlus, v_traceMinus, hi, v_id, one_mul,
      mul_one]
  · obtain ⟨c, hc, hpos⟩ := h.pos ⟨-1⟩ (simple_ln _)
    have hv := congrArg v hc
    rw [piv_toDoubleDualIso, dimPlus, v_tracePlus] at hv
    simp [sgn] at hv
    have hϕ : ϕQ c = ((c : ℚ) : ℝ) := rfl
    rw [hϕ, ← hv] at hpos
    norm_num at hpos

end CategoryTheory.TraceSphericalSanity

namespace CategoryTheory

open MonoidalCategory

section TraceSpherical

namespace MonoidalCategory

variable (k : Type w) [Field k]

/-- The pivotal structure `ψ_g = χ(g)` on the lines of `Vec_{ℤ/3}` over `ℂ`, for the character
`χ : μ₃ → ℂˣ` (the inclusion of the cube roots of unity), is not spherical: at a primitive cube
root `ω`, `d₊(ω) = ω` and `d₋(ω) = ω⁻¹ = ω²`. Every pivotal structure is spherical relative to
`(𝟙, P²)` (`isSphericalRelativeTo_of_radford_eq_square`). -/
theorem PivotalStructure.not_isTraceSpherical_vecZ3 :
    ¬ (TraceSphericalSanity.piv (k := ℂ) (rootsOfUnity 3 ℂ).subtype).IsTraceSpherical := by
  intro h
  have hω := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hv := congrArg TraceSphericalSanity.v (h ⟨hω.toRootsOfUnity⟩)
  rw [TraceSphericalSanity.piv_toDoubleDualIso, DoubleDualIso.dimPlus,
    DoubleDualIso.dimMinus, TraceSphericalSanity.v_tracePlus,
    TraceSphericalSanity.v_traceMinus, TraceSphericalSanity.v_id, one_mul,
    mul_one] at hv
  have hu := Units.ext hv
  have h2 : (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) ^ 2 = 1 := by
    rw [← hω.val_toRootsOfUnity_coe, sq, ← Units.val_mul]
    change (((rootsOfUnity 3 ℂ).subtype hω.toRootsOfUnity *
      (rootsOfUnity 3 ℂ).subtype hω.toRootsOfUnity : ℂˣ) : ℂ) = 1
    conv_lhs => enter [1, 1]; rw [hu]
    rw [inv_mul_cancel, Units.val_one]
  exact absurd ((hω.pow_eq_one_iff_dvd 2).mp h2) (by decide)

/-- Classical sphericality is not automatic: there is a pivotal structure with `d₊(X) ≠ d₋(X)` for
some `X`, namely the `χ`-twisted one on the lines of `Vec_{ℤ/3}` over `ℂ`
(`not_isTraceSpherical_vecZ3`). -/
theorem PivotalStructure.exists_not_isTraceSpherical :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : RightRigidCategory C)
      (P : PivotalStructure C), ¬ P.IsTraceSpherical :=
  ⟨_, _, _, _, _, PivotalStructure.not_isTraceSpherical_vecZ3⟩

/-- The untwisted pivotal structure `ψ_g = 1` on the lines of `Vec_{ℤ/3}` over `ℂ` is spherical:
`d₊(g) = d₋(g) = 1`. -/
theorem PivotalStructure.isTraceSpherical_vecZ3_one :
    (TraceSphericalSanity.piv (k := ℂ) (1 : rootsOfUnity 3 ℂ →* ℂˣ)).IsTraceSpherical := by
  intro X
  apply TraceSphericalSanity.hom_ext
  rw [TraceSphericalSanity.piv_toDoubleDualIso, DoubleDualIso.dimPlus,
    DoubleDualIso.dimMinus, TraceSphericalSanity.v_tracePlus,
    TraceSphericalSanity.v_traceMinus]
  simp only [MonoidHom.one_apply, inv_one, Units.val_one, TraceSphericalSanity.v_id, mul_one]

/-- A `ϕ`-positive spherical structure (DGNO Definition 2.15) is spherical. -/
theorem PivotalStructure.isTraceSpherical_of_isPositiveSpherical {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {K : Subfield k}
    {ϕ : K →+* ℝ} (P : PivotalStructure C) (h : P.IsPositiveSpherical ϕ) : P.IsTraceSpherical :=
  h.dimPlus_eq_dimMinus

/-- Sphericality is strictly weaker than positivity: the sign pivotal structure `ψ_{±1} = ±1` on
the lines of `Vec_{ℤ/2}` over `ℚ` is spherical and not positive (`d(-1) = -1`). -/
theorem PivotalStructure.isTraceSpherical_sgn_and_not_isPositiveSpherical :
    (TraceSphericalSanity.piv TraceSphericalSanity.sgn).IsTraceSpherical ∧
      ¬ (TraceSphericalSanity.piv TraceSphericalSanity.sgn).IsPositiveSpherical
        TraceSphericalSanity.ϕQ :=
  TraceSphericalSanity.sign_spherical_not_positive

end MonoidalCategory

end TraceSpherical

end CategoryTheory
