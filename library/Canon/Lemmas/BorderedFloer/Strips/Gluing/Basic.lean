/-
Gluing two spaces of sections along a common strip-like end.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Gluing spaces along ends

Two levels of a broken curve are joined along necks, one strip for each point of the middle
generator.  The sections over one level only meet the neck through two maps: reading a section in
the strips at the end, and inserting a section of the strips supported at the end.  If the two ends
overlap after a translation and the cut-offs `φ`, `χ₁`, `χ₂` split the neck, a section of the glued
surface is the pair of its products with `χ₁` and `χ₂`, and these pairs are the range of a
projector of the product.  The cut-offs enter only through an algebra acting on the sections of
the neck, so the translation does not appear here.

## Main definitions

* `BorderedFloer.Strips.Gluing.End`: an end of a space of sections.
* `BorderedFloer.Strips.Gluing.IsSplit`: cut-offs splitting two overlapping ends.
* `BorderedFloer.Strips.Gluing.gluedSpace`: the sections of the glued surface.

## Main results

* `BorderedFloer.Strips.Gluing.glue_glue`: the projector is idempotent.
* `BorderedFloer.Strips.Gluing.cut_out_fst_eq`: the two components agree on the neck.
-/

noncomputable section

namespace BorderedFloer.Strips.Gluing

open ContinuousLinearMap

variable {A : Type*} [CommRing A] [Algebra ℝ A] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {X X₁ X₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]

/-- An end of a space `X` of sections modelled on the sections `W` of the neck: cut-offs in the
ideal `U` vanish away from the end, where reading undoes inserting. -/
structure End (ρ : A →ₐ[ℝ] W →L[ℝ] W) (U : Ideal A) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] where
  /-- Reading a section in the neck. -/
  out : X →L[ℝ] W
  /-- Inserting a section of the neck. -/
  inn : W →L[ℝ] X
  cut_out_inn : ∀ a ∈ U, ∀ b ∈ U, ∀ w, ρ a (out (inn (ρ b w))) = ρ (a * b) w

variable {ρ : A →ₐ[ℝ] W →L[ℝ] W} {U U₁ U₂ : Ideal A}

theorem cut_sub (a b : A) (w : W) : ρ (a - b) w = ρ a w - ρ b w := by simp

/-- Multiplication by a function that is one away from the end. -/
def End.mul (e : End ρ U X) (a : A) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - e.inn.comp ((ρ (1 - a)).comp e.out)

theorem End.mul_apply (e : End ρ U X) (a : A) (x : X) :
    e.mul a x = x - e.inn (ρ (1 - a) (e.out x)) :=
  rfl

/-- Reading a multiplied section at the end. -/
theorem End.cut_out_mul (e : End ρ U X) {a ν : A} (ha : 1 - a ∈ U) (hν : ν ∈ U) (x : X) :
    ρ ν (e.out (e.mul a x)) = ρ (ν * a) (e.out x) := by
  rw [End.mul_apply, map_sub, map_sub, e.cut_out_inn _ hν _ ha, ← cut_sub]
  exact congrArg (fun c => ρ c (e.out x)) (by ring)

/-- Multiplying an inserted section. -/
theorem End.mul_inn (e : End ρ U X) {a μ : A} (ha : 1 - a ∈ U) (hμ : μ ∈ U) (w : W) :
    e.mul a (e.inn (ρ μ w)) = e.inn (ρ (a * μ) w) := by
  rw [End.mul_apply, e.cut_out_inn _ ha _ hμ, ← map_sub, ← cut_sub]
  exact congrArg (fun c => e.inn (ρ c w)) (by ring)

/-- Multiplications compose. -/
theorem End.mul_mul (e : End ρ U X) {a b : A} (ha : 1 - a ∈ U) (hb : 1 - b ∈ U) (x : X) :
    e.mul a (e.mul b x) = e.mul (a * b) x := by
  conv_lhs => rw [End.mul_apply e b, map_sub, e.mul_inn ha hb, End.mul_apply e a]
  rw [End.mul_apply, sub_sub, ← map_add]
  congr 2
  have h : 1 - a + a * (1 - b) = 1 - a * b := by ring
  rw [← h, map_add, add_apply]

/-- Cut-offs splitting two overlapping ends: `φ` and `1 - φ` are the weights of the pieces and
`χ₁`, `χ₂` are one where these weights are not zero. -/
structure IsSplit (U₁ U₂ : Ideal A) (φ χ₁ χ₂ : A) : Prop where
  compl_mem : 1 - φ ∈ U₁
  mem : φ ∈ U₂
  left_compl_mem : 1 - χ₁ ∈ U₁
  left_mem : χ₁ ∈ U₂
  right_mem : χ₂ ∈ U₁
  right_compl_mem : 1 - χ₂ ∈ U₂
  left_mul : χ₁ * φ = φ
  right_mul : χ₂ * (1 - φ) = 1 - φ

variable {φ χ₁ χ₂ : A} (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂)

variable (φ χ₁ χ₂) in
/-- The pair of products with `χ₁` and `χ₂` of the section whose products with `φ` and `1 - φ`
are those of the pieces. -/
def glue : X₁ × X₂ →L[ℝ] X₁ × X₂ :=
  ((e₁.mul φ).comp (fst ℝ X₁ X₂) +
      e₁.inn.comp ((ρ (χ₁ * (1 - φ))).comp (e₂.out.comp (snd ℝ X₁ X₂)))).prod
    (e₂.inn.comp ((ρ (χ₂ * φ)).comp (e₁.out.comp (fst ℝ X₁ X₂))) +
      (e₂.mul (1 - φ)).comp (snd ℝ X₁ X₂))

theorem glue_apply (x : X₁ × X₂) :
    glue φ χ₁ χ₂ e₁ e₂ x = (e₁.mul φ x.1 + e₁.inn (ρ (χ₁ * (1 - φ)) (e₂.out x.2)),
      e₂.inn (ρ (χ₂ * φ) (e₁.out x.1)) + e₂.mul (1 - φ) x.2) :=
  rfl

omit [Algebra ℝ A] in
/-- The function of the first neck piece vanishes away from both ends. -/
theorem IsSplit.left_cross_mem (h : IsSplit U₁ U₂ φ χ₁ χ₂) :
    χ₁ * (1 - φ) ∈ U₁ ∧ χ₁ * (1 - φ) ∈ U₂ :=
  ⟨U₁.mul_mem_left _ h.compl_mem, U₂.mul_mem_right _ h.left_mem⟩

omit [Algebra ℝ A] in
/-- The function of the second neck piece vanishes away from both ends. -/
theorem IsSplit.right_cross_mem (h : IsSplit U₁ U₂ φ χ₁ χ₂) : χ₂ * φ ∈ U₁ ∧ χ₂ * φ ∈ U₂ :=
  ⟨U₁.mul_mem_right _ h.right_mem, U₂.mul_mem_left _ h.mem⟩

omit [Algebra ℝ A] in
/-- Interchanging the two ends. -/
theorem IsSplit.symm (h : IsSplit U₁ U₂ φ χ₁ χ₂) : IsSplit U₂ U₁ (1 - φ) χ₂ χ₁ :=
  ⟨by simpa using h.mem, h.compl_mem, h.right_compl_mem, h.right_mem, h.left_mem,
    h.left_compl_mem, h.right_mul, by simpa using h.left_mul⟩

/-- Interchanging the two pieces interchanges the components of the gluing. -/
theorem glue_swap (x : X₁ × X₂) :
    glue (1 - φ) χ₂ χ₁ e₂ e₁ x.swap = (glue φ χ₁ χ₂ e₁ e₂ x).swap := by
  simp only [glue_apply, Prod.fst_swap, Prod.snd_swap, sub_sub_cancel, Prod.swap_prod_mk]
  rw [add_comm, add_comm (e₁.inn _)]

/-- The first component of the gluing, glued again. -/
theorem fst_glue_glue (h : IsSplit U₁ U₂ φ χ₁ χ₂) (x : X₁ × X₂) :
    (glue φ χ₁ χ₂ e₁ e₂ (glue φ χ₁ χ₂ e₁ e₂ x)).1 = (glue φ χ₁ χ₂ e₁ e₂ x).1 := by
  obtain ⟨hν₁, hν₂⟩ := h.left_cross_mem
  obtain ⟨hμ₁, hμ₂⟩ := h.right_cross_mem
  have hφ : 1 - (1 - φ) ∈ U₂ := by simpa using h.mem
  have h₁ : χ₁ * (1 - φ) * (χ₂ * φ) = φ * (1 - φ) := by
    linear_combination (χ₂ * (1 - φ)) * h.left_mul + φ * h.right_mul
  have h₂ : χ₁ * (1 - φ) * (1 - φ) = χ₁ * (1 - φ) - φ * (χ₁ * (1 - φ)) := by ring
  simp only [glue_apply, map_add, e₁.mul_mul h.compl_mem h.compl_mem,
    e₁.mul_inn h.compl_mem hν₁, e₂.cut_out_inn _ hν₂ _ hμ₂, e₂.cut_out_mul hφ hν₂, h₁, h₂]
  simp only [End.mul_apply]
  rw [show φ * (1 - φ) = (1 - φ * φ) - (1 - φ) by ring]
  simp only [map_sub, sub_apply]
  abel

/-- The gluing is a projector. -/
theorem glue_glue (h : IsSplit U₁ U₂ φ χ₁ χ₂) (x : X₁ × X₂) :
    glue φ χ₁ χ₂ e₁ e₂ (glue φ χ₁ χ₂ e₁ e₂ x) = glue φ χ₁ χ₂ e₁ e₂ x := by
  refine Prod.ext (fst_glue_glue e₁ e₂ h x) ?_
  have := fst_glue_glue e₂ e₁ h.symm x.swap
  rwa [glue_swap e₁ e₂, glue_swap e₁ e₂, Prod.fst_swap, Prod.fst_swap] at this

variable (φ χ₁ χ₂) in
/-- The sections of the glued surface. -/
def gluedSpace : Submodule ℝ (X₁ × X₂) :=
  (glue φ χ₁ χ₂ e₁ e₂ - ContinuousLinearMap.id ℝ (X₁ × X₂)).ker

theorem mem_gluedSpace {x : X₁ × X₂} :
    x ∈ gluedSpace φ χ₁ χ₂ e₁ e₂ ↔ glue φ χ₁ χ₂ e₁ e₂ x = x := by
  simp [gluedSpace, sub_eq_zero]

variable (φ χ₁ χ₂) in
theorem isClosed_gluedSpace :
    IsClosed (gluedSpace φ χ₁ χ₂ e₁ e₂ : Set (X₁ × X₂)) :=
  ContinuousLinearMap.isClosed_ker _

instance [CompleteSpace X₁] [CompleteSpace X₂] :
    CompleteSpace (gluedSpace φ χ₁ χ₂ e₁ e₂) :=
  (isClosed_gluedSpace φ χ₁ χ₂ e₁ e₂).completeSpace_coe

/-- The gluing as a map onto the sections of the glued surface. -/
def toGlued (h : IsSplit U₁ U₂ φ χ₁ χ₂) : X₁ × X₂ →L[ℝ] gluedSpace φ χ₁ χ₂ e₁ e₂ :=
  (glue φ χ₁ χ₂ e₁ e₂).codRestrict _ fun x =>
    (mem_gluedSpace e₁ e₂).2 (glue_glue e₁ e₂ h x)

@[simp]
theorem coe_toGlued (h : IsSplit U₁ U₂ φ χ₁ χ₂) (x : X₁ × X₂) :
    (toGlued e₁ e₂ h x : X₁ × X₂) = glue φ χ₁ χ₂ e₁ e₂ x :=
  rfl

/-- On the neck the two components come from one section. -/
theorem cut_out_fst_eq (h : IsSplit U₁ U₂ φ χ₁ χ₂) {x : X₁ × X₂}
    (hx : x ∈ gluedSpace φ χ₁ χ₂ e₁ e₂) (a : A) :
    ρ (a * χ₂) (e₁.out x.1) = ρ (a * χ₁) (e₂.out x.2) := by
  obtain ⟨hν₁, -⟩ := h.left_cross_mem
  obtain ⟨-, hμ₂⟩ := h.right_cross_mem
  have ha₁ : a * χ₂ ∈ U₁ := U₁.mul_mem_left _ h.right_mem
  have ha₂ : a * χ₁ ∈ U₂ := U₂.mul_mem_left _ h.left_mem
  have hφ : 1 - (1 - φ) ∈ U₂ := by simpa using h.mem
  rw [← (mem_gluedSpace e₁ e₂).1 hx, glue_apply]
  simp only [map_add, e₁.cut_out_inn _ ha₁ _ hν₁, e₂.cut_out_inn _ ha₂ _ hμ₂,
    e₁.cut_out_mul h.compl_mem ha₁, e₂.cut_out_mul hφ ha₂]
  congr 1
  · exact congrArg (fun c => ρ c (e₁.out x.1)) (by linear_combination (-a * χ₂) * h.left_mul)
  · exact congrArg (fun c => ρ c (e₂.out x.2)) (by linear_combination (a * χ₁) * h.right_mul)

end BorderedFloer.Strips.Gluing
