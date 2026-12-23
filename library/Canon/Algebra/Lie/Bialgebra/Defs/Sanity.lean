import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Algebra.Lie.Bialgebra.Defs.Widening.Agreement
import Canon.Lemmas.Lie.Cohomology.Basic
import Mathlib.Algebra.Lie.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

universe u v

open TensorProduct

section Tests

/-- The underlying module `ℚ²` of the two-dimensional non-abelian Lie algebra. -/
def AffineLie : Type := ℚ × ℚ

namespace AffineLie

instance : AddCommGroup AffineLie := inferInstanceAs (AddCommGroup (ℚ × ℚ))
instance : Module ℚ AffineLie := inferInstanceAs (Module ℚ (ℚ × ℚ))

/-- First coordinate. -/
def fst (a : AffineLie) : ℚ := @Prod.fst ℚ ℚ a
/-- Second coordinate. -/
def snd (a : AffineLie) : ℚ := @Prod.snd ℚ ℚ a

theorem ext {a b : AffineLie} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b :=
  Prod.ext h₁ h₂

@[simp] theorem fst_add (a b : AffineLie) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem snd_add (a b : AffineLie) : (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem fst_smul (t : ℚ) (a : AffineLie) : (t • a).fst = t * a.fst := rfl
@[simp] theorem snd_smul (t : ℚ) (a : AffineLie) : (t • a).snd = t * a.snd := rfl
@[simp] theorem fst_zero : (0 : AffineLie).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : AffineLie).snd = 0 := rfl
@[simp] theorem fst_neg (a : AffineLie) : (-a).fst = -a.fst := rfl
@[simp] theorem snd_neg (a : AffineLie) : (-a).snd = -a.snd := rfl

/-- The bracket `⁅(a₁, a₂), (b₁, b₂)⁆ = (0, a₁ b₂ - a₂ b₁)`. -/
instance : Bracket AffineLie AffineLie :=
  ⟨fun a b => ((0, a.fst * b.snd - a.snd * b.fst) : ℚ × ℚ)⟩

@[simp] theorem fst_lie (a b : AffineLie) : (⁅a, b⁆ : AffineLie).fst = 0 := rfl
@[simp] theorem snd_lie (a b : AffineLie) :
    (⁅a, b⁆ : AffineLie).snd = a.fst * b.snd - a.snd * b.fst := rfl

instance : LieRing AffineLie :=
  { (inferInstance : AddCommGroup AffineLie), (inferInstance : Bracket AffineLie AffineLie) with
    add_lie := fun _ _ _ => ext (by simp) (by simp; ring)
    lie_add := fun _ _ _ => ext (by simp) (by simp; ring)
    lie_self := fun _ => ext (by simp) (by simp; ring)
    leibniz_lie := fun _ _ _ => ext (by simp) (by simp; ring) }

instance : LieAlgebra ℚ AffineLie :=
  { (inferInstance : Module ℚ AffineLie) with
    lie_smul := fun _ _ _ => ext (by simp) (by simp; ring) }

/-- `x = (1, 0)`. -/
def x : AffineLie := ((1, 0) : ℚ × ℚ)
/-- `y = (0, 1)`. -/
def y : AffineLie := ((0, 1) : ℚ × ℚ)

@[simp] theorem fst_x : x.fst = 1 := rfl
@[simp] theorem snd_x : x.snd = 0 := rfl
@[simp] theorem fst_y : y.fst = 0 := rfl
@[simp] theorem snd_y : y.snd = 1 := rfl

theorem lie_x_y : ⁅x, y⁆ = y := ext (by simp) (by simp)
theorem lie_y_x : ⁅y, x⁆ = -y := ext (by simp) (by simp)
theorem decomp (a : AffineLie) : a = a.fst • x + a.snd • y := ext (by simp) (by simp)
theorem y_ne_zero : y ≠ 0 := fun h => by have := congrArg snd h; simp at this

/-- The coordinate functional `a ↦ a₁`. -/
def fstL : AffineLie →ₗ[ℚ] ℚ where
  toFun := fst
  map_add' := fst_add
  map_smul' t a := by simp
@[simp] theorem fstL_apply (a : AffineLie) : fstL a = a.fst := rfl
/-- The coordinate functional `a ↦ a₂`. -/
def sndL : AffineLie →ₗ[ℚ] ℚ where
  toFun := snd
  map_add' := snd_add
  map_smul' t a := by simp
@[simp] theorem sndL_apply (a : AffineLie) : sndL a = a.snd := rfl

/-- The Jordanian element `r = x ∧ y = x ⊗ y - y ⊗ x`. -/
def r : AffineLie ⊗[ℚ] AffineLie := x ⊗ₜ y - y ⊗ₜ x

theorem lie_r (a : AffineLie) : ⁅a, r⁆ = a.fst • r := by
  have hx : ⁅a, x⁆ = (-a.snd) • y := ext (by simp) (by simp)
  have hy : ⁅a, y⁆ = a.fst • y := ext (by simp) (by simp)
  simp only [r, lie_sub, LieModule.lie_tmul_right, hx, hy, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_sub]
  abel

theorem dr_apply (a : AffineLie) :
    LieAlgebra.coboundaryCobracket ℚ r a = a.fst • (x ⊗ₜ y - y ⊗ₜ x) :=
  lie_r a

/-- `(𝔞𝔣𝔣(1), d(x ∧ y))`, the Lie bialgebra with cocommutator the coboundary of the
Jordanian element, `δ x = x ∧ y`, `δ y = 0`. -/
def jordanian : LieBialgebra ℚ AffineLie where
  cobracket := LieAlgebra.coboundaryCobracket ℚ r
  cobracket_mem_span a := by
    rw [dr_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, y, rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    simp [dr_apply, -LieAlgebra.coboundaryCobracket_apply, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    simp [lie_lie]

/-- Drinfeld's nondegenerate `(𝔞𝔣𝔣(1), δ)` with `δ x = 0`, `δ y = x ∧ y`. -/
def drinfeldNondeg : LieBialgebra ℚ AffineLie where
  cobracket := sndL.smulRight r
  cobracket_mem_span a := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, y, rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    simp [r, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    simp [lie_r]
    module

end AffineLie

open AffineLie

/-- Example. Every Lie algebra is a Lie bialgebra with the cobracket zero. -/
theorem LieBialgebra.exists_cobracket_eq_zero (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : ∃ B : LieBialgebra R L, B.cobracket = 0 :=
  ⟨{ cobracket := 0
     cobracket_mem_span _ := Submodule.zero_mem _
     coJacobi := by simp
     cocycle := by simp }, rfl⟩

section SourceExample

/-- The example of the source on `𝔞𝔣𝔣(1)`, with `⁅x, y⁆ = y`: there is a Lie bialgebra structure
with `δ x = 0` and `δ y = x ⊗ y - y ⊗ x`. -/
theorem LieBialgebra.exists_cobracket_affineLie :
    ∃ B : LieBialgebra ℚ AffineLie, B.cobracket x = 0 ∧ B.cobracket y = x ⊗ₜ y - y ⊗ₜ x :=
  ⟨drinfeldNondeg, by simp [drinfeldNondeg], by simp [drinfeldNondeg, r]⟩

end SourceExample

/-- Property. The cobracket is a 1-cocycle in the explicit form `δ ⁅x, y⁆ = ⁅x, δ y⁆ - ⁅y, δ x⁆`,
for the adjoint action on `L ⊗ L`. -/
theorem LieBialgebra.isCocycle_cobracket {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (B : LieBialgebra R L) (a b : L) :
    B.cobracket ⁅a, b⁆ = ⁅a, B.cobracket b⁆ - ⁅b, B.cobracket a⁆ :=
  (LieModule.Cohomology.d₁₂_eq_zero_iff B.cobracket).1 B.cocycle a b

/-- Property. The flip `τ` of the two factors negates the cobracket, `τ ∘ δ = -δ`. -/
theorem LieBialgebra.comm_comp_cobracket {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (B : LieBialgebra R L) :
    (TensorProduct.comm R L L).toLinearMap ∘ₗ B.cobracket = -B.cobracket :=
  LieBialgebra.Agreement.comm_comp_eq_neg B.cobracket B.cobracket_mem_span

/-- The cyclic permutation `a ⊗ b ⊗ c ↦ c ⊗ a ⊗ b`. -/
def LieBialgebra.rotate (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L] :
    (L ⊗[R] L) ⊗[R] L →ₗ[R] (L ⊗[R] L) ⊗[R] L :=
  (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
    (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap

/-- Agreement with the definition by the flip. Where `2` is invertible, as over a field of
characteristic not `2`, a map `δ : L → L ⊗ L` is the cobracket of a Lie bialgebra exactly when the
flip of the two factors negates its values, the cyclic permutations of `(δ ⊗ 1) (δ x)` add up to
zero, and `δ` is a 1-cocycle. -/
theorem LieBialgebra.exists_cobracket_eq_iff_comm {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] (h2 : IsUnit (2 : R)) (δ : L →ₗ[R] L ⊗[R] L) :
    (∃ B : LieBialgebra R L, B.cobracket = δ) ↔
      (∀ x, TensorProduct.comm R L L (δ x) = -δ x) ∧
      (∀ x, δ.rTensor L (δ x) + rotate R L (δ.rTensor L (δ x)) +
        rotate R L (rotate R L (δ.rTensor L (δ x))) = 0) ∧
      ∀ a b, δ ⁅a, b⁆ = ⁅a, δ b⁆ - ⁅b, δ a⁆ := by
  have hs : (∀ x, TensorProduct.comm R L L (δ x) = -δ x) ↔
      ∀ x, δ x ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a} := by
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · have h' := Agreement.sub_comm_mem_span (δ x)
      rw [h, sub_neg_eq_add, ← two_smul R, ← h2.unit_spec] at h'
      exact (Submodule.smul_mem_iff_of_isUnit _ h2.unit.isUnit).1 h'
    · exact LinearMap.congr_fun (Agreement.comm_comp_eq_neg δ h) x
  rw [← LieModule.Cohomology.d₁₂_eq_zero_iff, hs]
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B.cobracket_mem_span, fun x => LinearMap.congr_fun
      ((Agreement.coJacobi_iff_cyclic _ B.cobracket_mem_span).1 B.coJacobi) x, B.cocycle⟩
  · rintro ⟨h₁, hj, h₃⟩
    exact ⟨⟨δ, h₁, (Agreement.coJacobi_iff_cyclic _ h₁).2 (LinearMap.ext hj), h₃⟩, rfl⟩

section Dual

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- The product on the dual space that is the transpose of a map `δ : L → L ⊗ L`: its value at `x`
is that of `f ⊗ g` at `δ x`. -/
def LieBialgebra.dualProduct (δ : L →ₗ[K] L ⊗[K] L) (f g : Module.Dual K L) : Module.Dual K L :=
  TensorProduct.dualDistrib K L L (f ⊗ₜ g) ∘ₗ δ

/-- Agreement with the definition by the dual, over a field of any characteristic. A map
`δ : L → L ⊗ L` is the cobracket of a Lie bialgebra exactly when its transpose makes the dual space
a Lie algebra, with `[f, f] = 0` and the Jacobi identity, and `δ` is a 1-cocycle. -/
theorem LieBialgebra.exists_cobracket_eq_iff_dual (δ : L →ₗ[K] L ⊗[K] L) :
    (∃ B : LieBialgebra K L, B.cobracket = δ) ↔
      (∀ f, dualProduct δ f f = 0) ∧
      (∀ f g h, dualProduct δ f (dualProduct δ g h) + dualProduct δ g (dualProduct δ h f) +
        dualProduct δ h (dualProduct δ f g) = 0) ∧
      ∀ a b, δ ⁅a, b⁆ = ⁅a, δ b⁆ - ⁅b, δ a⁆ := by
  rw [← LieModule.Cohomology.d₁₂_eq_zero_iff, ← and_assoc]
  refine Iff.trans ⟨?_, ?_⟩ (and_congr_left'
    (Agreement.memSpan_and_coJacobi_iff_dual_alternating_and_jacobi δ))
  · rintro ⟨B, rfl⟩
    exact ⟨⟨B.cobracket_mem_span, B.coJacobi⟩, B.cocycle⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨δ, h₁, h₂, h₃⟩, rfl⟩

end Dual

section CharTwo

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Non-example in characteristic `2`. On the abelian Lie algebra `𝔽₂²` the map
`δ (a, b) = a • e₂ ⊗ e₂`, with `e₂ = (0, 1)`, is not a cobracket, although the flip negates it, as
`-1 = 1`: the value `e₂ ⊗ e₂` is not in `∧²L`, and the transpose of `δ` is not alternating, so it is
no Lie bracket on the dual space. -/
theorem LieBialgebra.not_exists_cobracket_eq_fst_smulRight_tmul_self :
    ¬ ∃ B : LieBialgebra (ZMod 2) (ZMod 2 × ZMod 2),
      B.cobracket = (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight
        (((0, 1) : ZMod 2 × ZMod 2) ⊗ₜ ((0, 1) : ZMod 2 × ZMod 2)) := by
  rintro ⟨B, hB⟩
  let φ := TensorProduct.lift ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))
  have hle : Submodule.span (ZMod 2)
      {t | ∃ a b : ZMod 2 × ZMod 2, t = a ⊗ₜ b - b ⊗ₜ a} ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro t ⟨a, b, rfl⟩
    simp [φ, mul_comm]
  have h := hle (B.cobracket_mem_span (1, 0))
  rw [hB, LinearMap.mem_ker] at h
  simp [φ] at h

end CharTwo

/-- Non-instance: the two-dimensional non-abelian Lie algebra carries no Manin triple (an
invariant form has `y = ⁅x, y⁆` in its radical, so none is nondegenerate).
Catalogue: qt-def-manin-triple. -/
theorem ManinTriple.isEmpty_affineLie : IsEmpty (ManinTriple ℚ AffineLie) := by
  refine ⟨fun M => ?_⟩
  have h1 := M.lieInvariant x y x
  have h2 := M.lieInvariant x y y
  rw [lie_x_y, lie_self, map_zero, neg_zero] at h1
  rw [lie_x_y] at h2
  have hyy : M.form y y = 0 := by linarith
  refine y_ne_zero (M.nondegenerate.1 y fun n => ?_)
  rw [decomp n, map_add, map_smul, map_smul, h1, hyy, smul_zero, smul_zero, add_zero]

/-- Characterisation: the scalar product pairs `p₁` nondegenerately with `p₂`: an element of `p₁`
orthogonal to `p₂` is zero (so `p₁ ↪ p₂*`).
Catalogue: qt-def-manin-triple. -/
theorem ManinTriple.eq_zero_of_mem_p₁ {R : Type u} {P : Type v} [CommRing R] [LieRing P]
    [LieAlgebra R P] (M : ManinTriple R P) {a : P} (ha : a ∈ M.p₁)
    (h : ∀ b ∈ M.p₂, M.form a b = 0) : a = 0 := by
  refine M.nondegenerate.1 a fun z => ?_
  have hz : z ∈ M.p₁.toSubmodule ⊔ M.p₂.toSubmodule := by
    rw [M.isCompl.sup_eq_top]; trivial
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, M.isotropic₁ a ha z₁ hz₁, h z₂ hz₂, add_zero]

/-- The square of an element is twice the pairing of its two parts, as in the double
`g ⊕ g*` with `⟨a + α, a + α⟩ = 2 α(a)`. -/
theorem ManinTriple.form_add_self {P : Type} [LieRing P] [LieAlgebra ℚ P]
    (M : ManinTriple ℚ P) (a b : P) (ha : a ∈ M.p₁) (hb : b ∈ M.p₂) :
    M.form (a + b) (a + b) = 2 * M.form a b := by
  simp only [map_add, LinearMap.add_apply]
  rw [M.isotropic₁ a ha a ha, M.isotropic₂ b hb b hb, M.isSymm.eq b a]
  ring

section AbelianManin

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Degenerate case: the zero Lie algebra with the zero form and `p₁ = p₂ = ⊥` (which is also `⊤`)
is a Manin triple.
Catalogue: qt-def-manin-triple. -/
theorem ManinTriple.exists_unit : ∃ M : ManinTriple ℚ Unit, M.p₁ = ⊥ ∧ M.p₂ = ⊥ :=
  ⟨{ form := 0
     isSymm := ⟨fun _ _ => rfl⟩
     nondegenerate := ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
     lieInvariant := fun _ _ _ => by simp
     p₁ := ⊥
     p₂ := ⊥
     isotropic₁ := fun _ _ _ _ => rfl
     isotropic₂ := fun _ _ _ _ => rfl
     isCompl := ⟨disjoint_bot_left, codisjoint_iff.mpr (Subsingleton.elim _ _)⟩ }, rfl, rfl⟩

/-- Instance: the abelian Lie algebra `ℚ × ℚ` with the hyperbolic form
`⟪(a, b), (c, d)⟫ = a d + b c`, `p₁ = ℚ × 0` and `p₂ = 0 × ℚ` is a Manin triple.
Catalogue: qt-def-manin-triple. -/
theorem ManinTriple.exists_hyperbolic : ∃ M : ManinTriple ℚ (ℚ × ℚ),
    (∀ x y : ℚ × ℚ, M.form x y = x.1 * y.2 + x.2 * y.1) ∧
      M.p₁.toSubmodule = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) ∧
      M.p₂.toSubmodule = LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := by
  have hlie : ∀ x y : ℚ × ℚ, ⁅x, y⁆ = 0 := fun x y => by rw [Ring.lie_def, mul_comm, sub_self]
  let Φ : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) +
      (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)
  have hf : ∀ x y : ℚ × ℚ, Φ x y = x.1 * y.2 + x.2 * y.1 := fun _ _ => rfl
  let q₁ : LieSubalgebra ℚ (ℚ × ℚ) :=
    { LinearMap.range (LinearMap.inl ℚ ℚ ℚ) with
      lie_mem' := fun {x y} _ _ => by rw [hlie]; exact Submodule.zero_mem _ }
  let q₂ : LieSubalgebra ℚ (ℚ × ℚ) :=
    { LinearMap.range (LinearMap.inr ℚ ℚ ℚ) with
      lie_mem' := fun {x y} _ _ => by rw [hlie]; exact Submodule.zero_mem _ }
  refine ⟨{ form := Φ
            isSymm := ⟨fun x y => by simp only [hf]; ring⟩
            nondegenerate := ⟨fun x hx => ?_, fun y hy => ?_⟩
            lieInvariant := fun x y z => by simp [hlie]
            p₁ := q₁
            p₂ := q₂
            isotropic₁ := ?_
            isotropic₂ := ?_
            isCompl := LinearMap.isCompl_range_inl_inr }, hf, rfl, rfl⟩
  · have h1 := hx (1, 0)
    have h2 := hx (0, 1)
    simp only [hf] at h1 h2
    ext <;> simp_all
  · have h1 := hy (1, 0)
    have h2 := hy (0, 1)
    simp only [hf] at h1 h2
    ext <;> simp_all
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp [hf]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp [hf]

end AbelianManin

namespace HopfAlgebra

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- Characterisation: `𝔤 = (𝔪/𝔪²)*`, `𝔪 = ker ε`: a functional `D` on `Fun(G)` is a tangent
vector (an `ε`-derivation) iff it kills `1` and `𝔪 · 𝔪` (write `a = (a - ε a) + ε a · 1`).
Catalogue: qt-con-tangent-lie-bialgebra-of-a-poisson-lie-group. -/
theorem mem_tangentLieSubalgebra_iff (D : FunctionAlgebra R G →ₗ[R] R) :
    WithConv.toConv D ∈ tangentLieSubalgebra R G ↔ D 1 = 0 ∧
      ∀ m₁ m₂ : FunctionAlgebra R G, Coalgebra.counit (R := R) m₁ = 0 →
        Coalgebra.counit (R := R) m₂ = 0 → D (m₁ * m₂) = 0 := by
  change (∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b) ↔ _
  constructor
  · intro hD
    have h1 := hD 1 1
    simp only [mul_one, Bialgebra.counit_one, one_mul] at h1
    refine ⟨by linear_combination -h1, fun m₁ m₂ h₁ h₂ => ?_⟩
    rw [hD, h₁, h₂, zero_mul, mul_zero, add_zero]
  · rintro ⟨h1, h𝔪⟩ a b
    have hm : ∀ c : FunctionAlgebra R G,
        Coalgebra.counit (R := R) (c - algebraMap R _ (Coalgebra.counit (R := R) c)) = 0 :=
      fun c => by rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
    have key := h𝔪 _ _ (hm a) (hm b)
    simp only [sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, map_sub, map_smul, h1, smul_eq_mul, mul_zero, sub_zero] at key
    linear_combination key

/-- Non-instance: over a nontrivial ring the counit `ε` is not a tangent vector
(`ε (1 · 1) = 1`, while the derivation rule would give `2 ε 1 = 2`; equivalently `ε 1 ≠ 0`).
Catalogue: qt-con-tangent-lie-bialgebra-of-a-poisson-lie-group. -/
theorem toConv_counit_notMem_tangentLieSubalgebra [Nontrivial R] :
    WithConv.toConv (Coalgebra.counit (R := R) (A := FunctionAlgebra R G)) ∉
      tangentLieSubalgebra R G := by
  rw [mem_tangentLieSubalgebra_iff]
  rintro ⟨h, -⟩
  rw [Bialgebra.counit_one] at h
  exact one_ne_zero h

end HopfAlgebra

namespace PoissonGroup

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- Characterisation: the Poisson structure of a Poisson group vanishes at the identity,
`ε {a, b} = 0` (apply `ε ⊗ ε` to `Δ {a, b} = {Δ a, Δ b}`).
Catalogue: qt-def-poisson-lie-group. -/
theorem counit_bracket (P : PoissonGroup R G) (a b : HopfAlgebra.FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (P.bracket a b) = 0 := by
  let A := HopfAlgebra.FunctionAlgebra R G
  let ε : A →ₗ[R] R := Coalgebra.counit
  let Lε : A ⊗[R] A →ₗ[R] A := (TensorProduct.lid R A).toLinearMap ∘ₗ ε.rTensor A
  let Rε : A ⊗[R] A →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ ε.lTensor A
  have key : ∀ s t : A ⊗[R] A, ε (Rε (P.toPoissonAlgebra.tensorBracket s t)) =
      ε (P.bracket (Lε s) (Lε t)) + ε (P.bracket (Rε s) (Rε t)) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
        simp [Lε, Rε, ε, PoissonAlgebra.tensorBracket, Bialgebra.counit_mul]
        ring
      | add t₁ t₂ h₁ h₂ =>
        simp only [map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]; ring
    | add s₁ s₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]; ring
  have hL : ∀ c : A, Lε (Coalgebra.comul (R := R) c) = c := fun c => by
    simp [Lε, ε, Coalgebra.rTensor_counit_comul]
  have hR : ∀ c : A, Rε (Coalgebra.comul (R := R) c) = c := fun c => by
    simp [Rε, ε, Coalgebra.lTensor_counit_comul]
  have h := congrArg (fun s => ε (Rε s)) (P.comul_bracket a b)
  rw [key, hL, hL, hR, hR, hR] at h
  show ε (P.bracket a b) = 0
  linear_combination -h

/-- Degenerate case: the zero bracket is a Poisson group structure on every affine group.
Catalogue: qt-def-poisson-lie-group. -/
theorem exists_bracket_eq_zero (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) :
    ∃ P : PoissonGroup R G, P.bracket = 0 := by
  have h0 : TensorProduct.lift (0 : HopfAlgebra.FunctionAlgebra R G →ₗ[R]
      HopfAlgebra.FunctionAlgebra R G →ₗ[R] HopfAlgebra.FunctionAlgebra R G) = 0 :=
    TensorProduct.ext' fun _ _ => by simp
  exact ⟨{ bracket := 0
           bracket_self := fun _ => rfl
           jacobi := fun _ _ _ => by simp
           leibniz := fun _ _ _ => by simp
           comul_bracket := fun _ _ => by
             simp [PoissonAlgebra.tensorBracket, h0, TensorProduct.map_zero_left,
               TensorProduct.map_zero_right] }, rfl⟩

end PoissonGroup

/-- Instance: the Jordanian element `r = x ∧ y` of `𝔞𝔣𝔣(1)` (`⁅x, y⁆ = y`) solves the classical
Yang–Baxter equation.
Catalogue: qt-def-classical-yang-baxter-equation. -/
theorem LieAlgebra.isClassicalYangBaxter_affineLie_r : LieAlgebra.IsClassicalYangBaxter ℚ r := by
  simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter, r,
    LieModule.toModuleHom_apply, lie_x_y, lie_y_x, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- Non-instance: `x ⊗ y` does not solve the classical Yang–Baxter equation in `𝔞𝔣𝔣(1)`; its
Yang–Baxter expression is `x ⊗ ⁅y, x⁆ ⊗ y = -x ⊗ y ⊗ y ≠ 0`.
Catalogue: qt-def-classical-yang-baxter-equation. -/
theorem LieAlgebra.not_isClassicalYangBaxter_x_tmul_y :
    ¬ LieAlgebra.IsClassicalYangBaxter ℚ (x ⊗ₜ[ℚ] y) := by
  intro h
  let F : AffineLie ⊗[ℚ] (AffineLie ⊗[ℚ] AffineLie) →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ fstL
      (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ sndL sndL)))
  have key : F (LieAlgebra.classicalYangBaxter ℚ (x ⊗ₜ[ℚ] y)) = -1 := by
    simp [F, LieAlgebra.classicalYangBaxter, LieModule.toModuleHom_apply, lie_y_x]
  rw [LieAlgebra.IsClassicalYangBaxter] at h
  rw [h, map_zero] at key
  norm_num at key

/-- Degenerate case: `r = 0` solves the classical Yang–Baxter equation in every Lie algebra.
Catalogue: qt-def-classical-yang-baxter-equation. -/
theorem LieAlgebra.isClassicalYangBaxter_zero (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : LieAlgebra.IsClassicalYangBaxter R (0 : L ⊗[R] L) := by
  simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter]

/-- Degenerate case: in an abelian Lie algebra every `r ∈ L ⊗ L` solves the classical Yang–Baxter
equation.
Catalogue: qt-def-classical-yang-baxter-equation. -/
theorem LieAlgebra.isClassicalYangBaxter_of_forall_lie_eq_zero {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] (h : ∀ x y : L, ⁅x, y⁆ = 0) (r : L ⊗[R] L) :
    LieAlgebra.IsClassicalYangBaxter R r := by
  have hμ : (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) = 0 :=
    TensorProduct.ext' fun x y => by simp [LieModule.toModuleHom_apply, h]
  simp only [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter, hμ,
    LinearMap.rTensor_zero, LinearMap.lTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero,
    add_zero, LinearMap.zero_apply]

namespace LieAlgebra

/-- Value on a pure tensor: the classical Yang–Baxter expression of `a ⊗ b` is
`a ⊗ ⁅b, a⁆ ⊗ b`; its two other terms carry `⁅a, a⁆` and `⁅b, b⁆`, which vanish. -/
theorem classicalYangBaxter_tmul {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (a b : L) :
    LieAlgebra.classicalYangBaxter R (a ⊗ₜ[R] b) = a ⊗ₜ (⁅b, a⁆ ⊗ₜ b) := by
  simp [LieAlgebra.classicalYangBaxter, LieModule.toModuleHom_apply]

/-- The expression is quadratic in `r`. -/
theorem classicalYangBaxter_smul {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (c : R) (r : L ⊗[R] L) :
    LieAlgebra.classicalYangBaxter R (c • r) = c ^ 2 • LieAlgebra.classicalYangBaxter R r := by
  simp only [LieAlgebra.classicalYangBaxter, TensorProduct.smul_tmul_smul, map_smul, pow_two]

/-- The Jordanian solution, in any Lie algebra: if `⁅x, y⁆ = y` then `r = x ⊗ y - y ⊗ x` has
classical Yang–Baxter expression `0`. The three terms are `y ⊗ x ⊗ y - y ⊗ y ⊗ x`,
`y ⊗ y ⊗ x - x ⊗ y ⊗ y` and `x ⊗ y ⊗ y - y ⊗ x ⊗ y`, and only their sum vanishes. -/
theorem classicalYangBaxter_jordanian {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {x y : L} (h : ⁅x, y⁆ = y) :
    LieAlgebra.classicalYangBaxter R (x ⊗ₜ[R] y - y ⊗ₜ x) = 0 := by
  have h' : ⁅y, x⁆ = -y := by rw [← lie_skew, h]
  simp [LieAlgebra.classicalYangBaxter, LieModule.toModuleHom_apply, h, h', TensorProduct.tmul_sub,
    TensorProduct.sub_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- The tensor `a ⊗ a` solves the classical Yang–Baxter equation in every Lie algebra: the
equation is also asked of tensors that are not skew-symmetric. -/
theorem isClassicalYangBaxter_tmul_self {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] (a : L) : LieAlgebra.IsClassicalYangBaxter R (a ⊗ₜ[R] a) := by
  rw [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter_tmul, lie_self,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero]

/-- The expression of a skew-symmetric tensor `a ⊗ b - b ⊗ a` is the antisymmetrisation of
`⁅a, b⁆ ⊗ a ⊗ b`. -/
theorem classicalYangBaxter_tmul_sub {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {a b c : L} (h : ⁅a, b⁆ = c) :
    LieAlgebra.classicalYangBaxter R (a ⊗ₜ[R] b - b ⊗ₜ a) =
      c ⊗ₜ (a ⊗ₜ b - b ⊗ₜ a) + (a ⊗ₜ (b ⊗ₜ c - c ⊗ₜ b) + b ⊗ₜ (c ⊗ₜ a - a ⊗ₜ c)) := by
  have h' : ⁅b, a⁆ = -c := by rw [← lie_skew, h]
  simp [LieAlgebra.classicalYangBaxter, LieModule.toModuleHom_apply, h, h', TensorProduct.tmul_sub,
    TensorProduct.sub_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

section Gl2

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Non-example: in `gl₂` the tensor `e ⊗ f - f ⊗ e` of the matrices `e = E₀₁` and `f = E₁₀` is no
solution. Its expression, the antisymmetrisation of `⁅e, f⁆ ⊗ e ⊗ f`, is invariant, so it does solve
the modified classical Yang–Baxter equation. -/
theorem not_isClassicalYangBaxter_gl2 :
    ¬ LieAlgebra.IsClassicalYangBaxter ℚ ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
      !![0, 0; 1, 0] - !![0, 0; 1, 0] ⊗ₜ !![0, 1; 0, 0]) := by
  intro h
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ := Matrix.entryLinearMap ℚ ℚ i j
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (E 0 0)
    (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (E 0 1) (E 1 0))))) h
  rw [classicalYangBaxter_tmul_sub rfl] at h1
  simp [E, tmul_sub, LieRing.of_associative_ring_bracket] at h1

end Gl2

end LieAlgebra

/-- Sign convention: `dr (x) = ⁅x, r⁆ = [x ⊗ 1 + 1 ⊗ x, r]`; for the Jordanian `r = x ∧ y`,
`dr (x) = r`.
Catalogue: qt-def-coboundary-lie-bialgebra. -/
theorem LieAlgebra.coboundaryCobracket_r_x : LieAlgebra.coboundaryCobracket ℚ r x = r := by
  rw [LieAlgebra.coboundaryCobracket_apply, lie_r, fst_x, one_smul]

/-- Instance: `(𝔞𝔣𝔣(1), d(x ∧ y))` with `r = x ∧ y` is a triangular (in particular coboundary) Lie
bialgebra.
Catalogue: qt-def-triangular-and-quasitriangular-lie-bialgebra. -/
theorem LieBialgebra.isTriangular_jordanian : jordanian.IsTriangular r :=
  ⟨⟨Submodule.subset_span ⟨x, y, rfl⟩, rfl⟩, LieAlgebra.isClassicalYangBaxter_affineLie_r⟩

/-- Characterisation: the `r` of a coboundary Lie bialgebra is skew, `τ r = -r` (`τ` the flip),
since it lies in the span of the `a ⊗ b - b ⊗ a`. The converse fails when 2 is not invertible
(`LieBialgebra.exists_skew_isQuasitriangular_not_isTriangular_zmod_two`).
Catalogue: qt-def-coboundary-lie-bialgebra. -/
theorem LieBialgebra.IsCoboundary.comm_eq_neg {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {B : LieBialgebra R L} {r : L ⊗[R] L} (h : B.IsCoboundary r) :
    TensorProduct.comm R L L r = -r := by
  refine Submodule.span_induction (p := fun t _ => TensorProduct.comm R L L t = -t)
    ?_ ?_ ?_ ?_ h.1
  · rintro t ⟨a, b, rfl⟩
    simp only [map_sub, TensorProduct.comm_tmul, neg_sub]
  · simp only [map_zero, neg_zero]
  · intro s t _ _ hs ht
    rw [map_add, hs, ht, neg_add]
  · intro c t _ ht
    rw [map_smul, ht, smul_neg]

/-- Non-instance: with zero cocommutator on `𝔞𝔣𝔣(1)`, `r = x ∧ y` solves the classical
Yang–Baxter equation but is not a quasitriangular structure, since `dr ≠ 0`.
Catalogue: qt-def-triangular-and-quasitriangular-lie-bialgebra. -/
theorem LieBialgebra.not_isQuasitriangular_of_cobracket_eq_zero (B : LieBialgebra ℚ AffineLie)
    (hB : B.cobracket = 0) : ¬ B.IsQuasitriangular r := by
  rintro ⟨h, -⟩
  have h' := LinearMap.congr_fun h x
  rw [hB, LinearMap.zero_apply, dr_apply, fst_x, one_smul] at h'
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ fstL sndL)) h'
  simp at this

section Abelian

attribute [local instance] LieRing.ofAssociativeRing

/-- Non-instance: on the abelian Lie algebra `ℚ` with `δ = 0`, the symmetric `r = 1 ⊗ 1` is a
quasitriangular structure (`dr = 0`, CYBE holds) but neither coboundary nor triangular
(`r ∉ ∧²𝔤`).
Catalogue: qt-def-triangular-and-quasitriangular-lie-bialgebra. -/
theorem LieBialgebra.isQuasitriangular_not_isTriangular_rat :
    ∃ B : LieBialgebra ℚ ℚ, B.cobracket = 0 ∧ B.IsQuasitriangular ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∧
      ¬ B.IsCoboundary ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∧ ¬ B.IsTriangular ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  obtain ⟨B, hB⟩ := LieBialgebra.exists_cobracket_eq_zero ℚ ℚ
  have hskew : (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∉ Submodule.span ℚ {t | ∃ a b : ℚ, t = a ⊗ₜ b - b ⊗ₜ a} := by
    intro hmem
    have hle : Submodule.span ℚ {t | ∃ a b : ℚ, t = a ⊗ₜ b - b ⊗ₜ a} ≤
        LinearMap.ker (LinearMap.mul' ℚ ℚ) := by
      refine Submodule.span_le.mpr ?_
      rintro t ⟨a, b, rfl⟩
      simp [mul_comm]
    have h := hle hmem
    simp at h
  refine ⟨B, hB, ⟨?_, ?_⟩, fun h => hskew h.1, fun h => hskew h.1.1⟩
  · rw [hB]
    refine LinearMap.ext_ring ?_
    simp [LieModule.lie_tmul_right]
  · simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter,
      LieModule.toModuleHom_apply]

end Abelian

section CharTwoCoboundary

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Non-instance (characteristic 2): on the abelian Lie algebra `𝔽₂` with `δ = 0`, `r = 1 ⊗ 1`
is skew (`τ r = r = -r`), `dr = 0 = δ` and `r` solves the classical Yang–Baxter equation, so
the Lie bialgebra `B` with zero cobracket is quasitriangular with respect to `r`; but `r ∉ ∧²L`
(the multiplication pairing kills every `a ⊗ b - b ⊗ a` and is `1` on `r`), so `(B, r)` is
neither coboundary nor triangular.
Catalogue: qt-def-coboundary-lie-bialgebra. -/
theorem LieBialgebra.exists_skew_isQuasitriangular_not_isTriangular_zmod_two :
    ∃ B : LieBialgebra (ZMod 2) (ZMod 2), B.cobracket = 0 ∧
      B.IsQuasitriangular ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) ∧
      TensorProduct.comm (ZMod 2) (ZMod 2) (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) =
        -((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) ∧
      ¬ B.IsCoboundary ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) ∧
      ¬ B.IsTriangular ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) := by
  obtain ⟨B, hB⟩ := LieBialgebra.exists_cobracket_eq_zero (ZMod 2) (ZMod 2)
  have hspan : (1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2) ∉
      Submodule.span (ZMod 2) {t | ∃ a b : ZMod 2, t = a ⊗ₜ b - b ⊗ₜ a} := by
    intro hmem
    have hle : Submodule.span (ZMod 2) {t | ∃ a b : ZMod 2, t = a ⊗ₜ b - b ⊗ₜ a} ≤
        LinearMap.ker (LinearMap.mul' (ZMod 2) (ZMod 2)) := by
      refine Submodule.span_le.mpr ?_
      rintro t ⟨a, b, rfl⟩
      simp [mul_comm]
    have h := hle hmem
    simp at h
  refine ⟨B, hB, ⟨?_, ?_⟩, ?_, fun h => hspan h.1, fun h => hspan h.1.1⟩
  · rw [hB]
    refine LinearMap.ext fun a => ?_
    simp [LieModule.lie_tmul_right, Ring.lie_def, mul_comm]
  · simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter,
      LieModule.toModuleHom_apply]
  · rw [TensorProduct.comm_tmul]
    exact (ZModModule.neg_eq_self _).symm

end CharTwoCoboundary

/-- Non-instance: `(𝔞𝔣𝔣(1), d(x ∧ y))` (`δ x = x ∧ y`, `δ y = 0`) is degenerate: the composite
`∧²𝔤 → 𝔤 → ∧²𝔤` is zero, although `[-,-] ∘ δ : 𝔤 → 𝔤` is not (so the order matters).
Catalogue: qt-def-nondegenerate-two-dimensional-lie-bialgebra. -/
theorem LieBialgebra.not_isNondegenerateTwoDimensional_jordanian :
    ¬ jordanian.IsNondegenerateTwoDimensional := by
  rintro ⟨-, h⟩
  refine h (TensorProduct.ext' fun a b => ?_)
  simp [jordanian, lie_r]
  module

/-- The triangular structure `r = x ∧ y` of the same Lie bialgebra is nondegenerate as a tensor:
`φ ↦ (φ ⊗ 1) r` is a bijection from the dual of `𝔞𝔣𝔣(1)` to `𝔞𝔣𝔣(1)`. So a nondegenerate
triangular structure does not make a two-dimensional Lie bialgebra nondegenerate. -/
theorem LieBialgebra.bijective_rTensor_r :
    Function.Bijective fun φ : Module.Dual ℚ AffineLie =>
      TensorProduct.lid ℚ AffineLie (φ.rTensor AffineLie r) := by
  have key (φ : Module.Dual ℚ AffineLie) :
      TensorProduct.lid ℚ AffineLie (φ.rTensor AffineLie r) = φ x • y + (-φ y) • x := by
    simp [r, sub_eq_add_neg]
  constructor
  · intro φ ψ h
    simp only [key] at h
    have h₁ : φ y = ψ y := by simpa using congrArg fst h
    have h₂ : φ x = ψ x := by simpa using congrArg snd h
    refine LinearMap.ext fun a => ?_
    rw [decomp a]
    simp [h₁, h₂]
  · intro a
    refine ⟨a.snd • fstL - a.fst • sndL, ?_⟩
    simp only [key]
    exact ext (by simp) (by simp)

/-- Instance: Drinfeld's `(𝔞𝔣𝔣(1), δ)` with `⁅x, y⁆ = y`, `δ x = 0`, `δ y = x ∧ y` is
nondegenerate: `δ ⁅x, y⁆ = x ∧ y ≠ 0`.
Catalogue: qt-def-nondegenerate-two-dimensional-lie-bialgebra. -/
theorem LieBialgebra.isNondegenerateTwoDimensional_drinfeldNondeg :
    drinfeldNondeg.IsNondegenerateTwoDimensional := by
  refine ⟨⟨?_, ?_, ?_⟩, fun h => ?_⟩
  · show Module.Free ℚ (ℚ × ℚ)
    infer_instance
  · show Module.Finite ℚ (ℚ × ℚ)
    infer_instance
  · show Module.finrank ℚ (ℚ × ℚ) = 2
    simp [Module.finrank_prod]
  · have := congrArg (fun f => TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ fstL sndL)
      (f (x ⊗ₜ[ℚ] y))) h
    simp [drinfeldNondeg, LieModule.toModuleHom_apply, lie_x_y, r] at this

/-- Characterisation: a nondegenerate two-dimensional Lie bialgebra is non-abelian.
Catalogue: qt-def-nondegenerate-two-dimensional-lie-bialgebra. -/
theorem LieBialgebra.IsNondegenerateTwoDimensional.exists_lie_ne_zero {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}
    (h : B.IsNondegenerateTwoDimensional) : ∃ a b : L, ⁅a, b⁆ ≠ 0 := by
  by_contra hc
  simp only [not_exists, ne_eq, not_not] at hc
  refine h.2 (TensorProduct.ext' fun a b => ?_)
  simp [LieModule.toModuleHom_apply, hc]

/-- Drinfeld's structure on the first factor of `𝔞𝔣𝔣(1) × 𝔞𝔣𝔣(1)`, and zero on the
second. -/
def AffineLie.drinfeldNondegProd : LieBialgebra ℚ (AffineLie × AffineLie) where
  cobracket := (sndL ∘ₗ LinearMap.fst ℚ AffineLie AffineLie).smulRight
    (((x, 0) : AffineLie × AffineLie) ⊗ₜ ((y, 0) : AffineLie × AffineLie) -
      ((y, 0) : AffineLie × AffineLie) ⊗ₜ ((x, 0) : AffineLie × AffineLie))
  cobracket_mem_span a := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(x, 0), (y, 0), rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    simp [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    have hx (c : AffineLie × AffineLie) :
        ⁅c, ((x, 0) : AffineLie × AffineLie)⁆ = (-c.1.snd) • ((y, 0) : AffineLie × AffineLie) :=
      Prod.ext (ext (by simp) (by simp)) (by simp)
    have hy (c : AffineLie × AffineLie) :
        ⁅c, ((y, 0) : AffineLie × AffineLie)⁆ = c.1.fst • ((y, 0) : AffineLie × AffineLie) :=
      Prod.ext (ext (by simp) (by simp)) (by simp)
    have hr (c : AffineLie × AffineLie) :
        ⁅c, ((x, 0) : AffineLie × AffineLie) ⊗ₜ[ℚ] ((y, 0) : AffineLie × AffineLie) -
          ((y, 0) : AffineLie × AffineLie) ⊗ₜ[ℚ] ((x, 0) : AffineLie × AffineLie)⁆ =
        c.1.fst • (((x, 0) : AffineLie × AffineLie) ⊗ₜ[ℚ] ((y, 0) : AffineLie × AffineLie) -
          ((y, 0) : AffineLie × AffineLie) ⊗ₜ[ℚ] ((x, 0) : AffineLie × AffineLie)) := by
      simp only [lie_sub, LieModule.lie_tmul_right, hx, hy, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, smul_sub]
      abel
    simp [hr]
    module

/-- Non-instance: a Lie bialgebra of rank four whose cobracket does not vanish on brackets. Only
Lie bialgebras of rank two are called nondegenerate. -/
theorem LieBialgebra.exists_not_isNondegenerateTwoDimensional :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L) (B : LieBialgebra ℚ L),
      B.cobracket ∘ₗ (LieModule.toModuleHom ℚ L L : L ⊗[ℚ] L →ₗ[ℚ] L) ≠ 0 ∧
        ¬ B.IsNondegenerateTwoDimensional := by
  refine ⟨AffineLie × AffineLie, inferInstance, inferInstance, drinfeldNondegProd,
    fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun f => TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
      (fstL ∘ₗ LinearMap.fst ℚ AffineLie AffineLie) (sndL ∘ₗ LinearMap.fst ℚ AffineLie AffineLie))
      (f (((x, 0) : AffineLie × AffineLie) ⊗ₜ[ℚ] ((y, 0) : AffineLie × AffineLie)))) h
    simp [drinfeldNondegProd, LieModule.toModuleHom_apply, lie_x_y] at this
  · have h4 : Module.finrank ℚ ((ℚ × ℚ) × (ℚ × ℚ)) = 2 := h.1.2.2
    simp [Module.finrank_prod] at h4

section Gl2Manin

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ManinTriple.Gl2

/-- The invariant scalar product `⟪A, B⟫ = tr(AB) - tr A · tr B` on `gl₂(ℚ)`, Drinfeld's
`(,)_𝔤 - (,)_𝔥` transported along `sl₂ × 𝔥 ≅ gl₂`. -/
def gl2Form : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LinearMap.mk₂ ℚ (fun A B => Matrix.trace (A * B) - Matrix.trace A * Matrix.trace B)
    (fun A A' B => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
      ring)
    (fun c A B => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul]
      ring)
    (fun A B B' => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
      ring)
    (fun c A B => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul]
      ring)

/-- The scalar product in matrix entries. -/
theorem gl2Form_apply (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    gl2Form A B = A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1 + A 1 1 * B 1 1 -
      (A 0 0 + A 1 1) * (B 0 0 + B 1 1) := by
  simp only [gl2Form, LinearMap.mk₂_apply, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- The scalar product is symmetric. -/
theorem gl2Form_comm (A B : Matrix (Fin 2) (Fin 2) ℚ) : gl2Form A B = gl2Form B A := by
  rw [gl2Form_apply, gl2Form_apply]; ring

/-- The scalar product is nondegenerate on the left (test against the matrix units). -/
theorem gl2Form_separatingLeft : gl2Form.SeparatingLeft := by
  intro A hA
  have h00 := hA !![1, 0; 0, 0]
  have h01 := hA !![0, 1; 0, 0]
  have h10 := hA !![0, 0; 1, 0]
  have h11 := hA !![0, 0; 0, 1]
  simp only [gl2Form_apply] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The scalar product is nondegenerate. -/
theorem gl2Form_nondegenerate : gl2Form.Nondegenerate :=
  ⟨gl2Form_separatingLeft, fun B hB =>
    gl2Form_separatingLeft B fun A => by rw [gl2Form_comm]; exact hB A⟩

/-- The scalar product is invariant, `⟪⁅A, B⁆, C⟫ = -⟪B, ⁅A, C⁆⟫`. -/
theorem gl2Form_lieInvariant : gl2Form.lieInvariant (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro A B C
  simp only [gl2Form_apply, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `p₁ = Im ψ₊ = span{E₁₁, E₁₂}`, the matrices with zero second row. -/
def upperRow : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 1 0 = 0 ∧ A 1 1 = 0}
  add_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    exact ⟨by simp [hA0, hB0], by simp [hA1, hB1]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c A ⟨hA0, hA1⟩
    exact ⟨by simp [hA0], by simp [hA1]⟩
  lie_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    constructor <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
        hB0, hB1]

/-- Membership in `p₁`. -/
theorem mem_upperRow {A : Matrix (Fin 2) (Fin 2) ℚ} : A ∈ upperRow ↔ A 1 0 = 0 ∧ A 1 1 = 0 :=
  Iff.rfl

/-- `p₂ = Im ψ₋ = span{E₂₂, E₂₁}`, the matrices with zero first row. -/
def lowerRow : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 0 0 = 0 ∧ A 0 1 = 0}
  add_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    exact ⟨by simp [hA0, hB0], by simp [hA1, hB1]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c A ⟨hA0, hA1⟩
    exact ⟨by simp [hA0], by simp [hA1]⟩
  lie_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    constructor <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
        hB0, hB1]

/-- Membership in `p₂`. -/
theorem mem_lowerRow {A : Matrix (Fin 2) (Fin 2) ℚ} : A ∈ lowerRow ↔ A 0 0 = 0 ∧ A 0 1 = 0 :=
  Iff.rfl

/-- `p₁` is isotropic. -/
theorem gl2Form_eq_zero_of_mem_upperRow {A B : Matrix (Fin 2) (Fin 2) ℚ} (hA : A ∈ upperRow)
    (hB : B ∈ upperRow) : gl2Form A B = 0 := by
  obtain ⟨hA0, hA1⟩ := mem_upperRow.mp hA
  obtain ⟨hB0, hB1⟩ := mem_upperRow.mp hB
  rw [gl2Form_apply, hA0, hA1, hB0, hB1]; ring

/-- `p₂` is isotropic. -/
theorem gl2Form_eq_zero_of_mem_lowerRow {A B : Matrix (Fin 2) (Fin 2) ℚ} (hA : A ∈ lowerRow)
    (hB : B ∈ lowerRow) : gl2Form A B = 0 := by
  obtain ⟨hA0, hA1⟩ := mem_lowerRow.mp hA
  obtain ⟨hB0, hB1⟩ := mem_lowerRow.mp hB
  rw [gl2Form_apply, hA0, hA1, hB0, hB1]; ring

/-- `gl₂ = p₁ ⊕ p₂` as modules (split a matrix into its two rows). -/
theorem isCompl_upperRow_lowerRow : IsCompl upperRow.toSubmodule lowerRow.toSubmodule := by
  constructor
  · rw [Submodule.disjoint_def]
    intro A hA hB
    obtain ⟨h10, h11⟩ : A 1 0 = 0 ∧ A 1 1 = 0 := hA
    obtain ⟨h00, h01⟩ : A 0 0 = 0 ∧ A 0 1 = 0 := hB
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> assumption
  · rw [codisjoint_iff, eq_top_iff]
    intro A _
    refine Submodule.mem_sup.mpr
      ⟨Matrix.of fun i j => if i = 0 then A i j else 0, ?_,
        Matrix.of fun i j => if i = 1 then A i j else 0, ?_, ?_⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp

end ManinTriple.Gl2

open ManinTriple.Gl2 in
/-- Instance: Drinfeld's Manin triple of `b₊ ⊂ sl₂` (ICM 1986, Example 3.2):
`(𝔤 × 𝔥, Im ψ₊, Im ψ₋)` for `𝔤 = sl(2)`, with `ψ±(a) = (a, ±a_𝔥)` and scalar product
`(,)_𝔤 - (,)_𝔥`, written on `gl₂(ℚ) ≅ sl₂ × 𝔥`: the commutator Lie algebra `gl₂(ℚ)` with
`⟪A, B⟫ = tr(AB) - tr A · tr B`, `p₁ = span{E₁₁, E₁₂}` (zero second row) and
`p₂ = span{E₂₂, E₂₁}` (zero first row).
Catalogue: qt-def-manin-triple. -/
def ManinTriple.gl2ManinTriple_prepWitness : ManinTriple ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  form := gl2Form
  isSymm := ⟨gl2Form_comm⟩
  nondegenerate := gl2Form_nondegenerate
  lieInvariant := gl2Form_lieInvariant
  p₁ := upperRow
  p₂ := lowerRow
  isotropic₁ := fun _ hA _ hB => gl2Form_eq_zero_of_mem_upperRow hA hB
  isotropic₂ := fun _ hA _ hB => gl2Form_eq_zero_of_mem_lowerRow hA hB
  isCompl := isCompl_upperRow_lowerRow

/-- Instance: the first isotropic subalgebra of the `gl₂(ℚ)` Manin triple is non-abelian,
`⁅E₁₁, E₁₂⁆ = E₁₂ ≠ 0` with `E₁₁, E₁₂ ∈ p₁` (so `p₁ ≅ b₊ ≅ 𝔞𝔣𝔣(1)`): the triple is not the
abelian/hyperbolic one.
Catalogue: qt-def-manin-triple. -/
theorem ManinTriple.exists_lie_ne_zero_p₁_gl2ManinTriple_prepWitness :
    ∃ a ∈ ManinTriple.gl2ManinTriple_prepWitness.p₁,
      ∃ b ∈ ManinTriple.gl2ManinTriple_prepWitness.p₁, ⁅a, b⁆ ≠ 0 := by
  refine ⟨!![1, 0; 0, 0], ⟨rfl, rfl⟩, !![0, 1; 0, 0], ⟨rfl, rfl⟩, fun h => ?_⟩
  have := congrFun (congrFun h 0) 1
  simp [LieRing.of_associative_ring_bracket] at this

end Gl2Manin

end Tests

end
