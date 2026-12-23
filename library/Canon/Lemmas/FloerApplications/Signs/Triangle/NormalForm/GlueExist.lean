/-
Signs of gluing at the outer ends of the triangle exist.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSide
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant

/-!
# Gluing signs at the outer ends

For orientations of the normal forms on the strip and on the triangle, gluing at an outer end
multiplies them by the sign of reordering and one further sign, the same for all static pieces
and all their framings.

## Main definitions

* `FarFloer.Signs.IsSideValue`: the further sign for one pair of framed pieces.
* `FarFloer.Signs.IsSideSign`: the further sign; at the two ends it is `IsIncomingSign` and
  `IsOutgoingSign`.

## Main results

* `FarFloer.Signs.exists_isSideSign`: it exists.
-/

open Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripForms StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- For long necks gluing `S'` at the end `σ` of `S` multiplies `s` and `sgn` into `sgn'` by `κ`
and the sign of reordering, at the borders `f` and `g`. -/
def IsSideValue (σ : ℤˣ) (s sgn sgn' : SignFunction d)
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (g f : StripBorder d) (κ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀,
    IsTriangleFraming (sideAppend σ (sideBorder σ f T) g) (sideField σ S S' T) ∧
    sgn' (sideField σ S S' T) (sideAppend σ (sideBorder σ f T) g) =
      κ * (sideReorder σ f g * (s S' f * sgn S g))

/-- `κ` is the sign by which gluing at the end `σ`, where `x` is replaced by `y`, multiplies `s`
and `sgn` into `sgn'`, next to the sign of reordering; `o` is the other outer end. -/
def IsSideSign (σ : ℤˣ) (y x o b : Fin d → ℝ) (s sgn sgn' : SignFunction d) (κ : ℤ) : Prop :=
  ∀ (R : ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (g f : StripBorder d),
    IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) S →
    IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) R S →
    IsPotential (firstOf σ y x) (firstOf (-σ) y x) S' →
    IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S' →
    IsTriangleFraming g S → IsModelFraming f S' → IsSideValue σ s sgn sgn' S S' g f κ

variable {a' a b c c' y x o : Fin d → ℝ} {σ : ℤˣ} {s sgn sgn' : SignFunction d} {κ : ℤ}

/-- Gluing at the first corner. -/
theorem isIncomingSign_iff :
    IsIncomingSign a' a b c s sgn sgn' κ ↔ IsSideSign (-1) a' a c b s sgn sgn' κ := by
  simp only [IsIncomingSign, IsSideSign, IsSideValue, sideAppend, sideReorder, neg_neg,
    firstOf_one, firstOf_neg_one, sideField_neg_one, sideBorder_neg_one]
  exact ⟨fun h R S S' g f h₁ h₂ h₃ h₄ h₅ h₆ => h R S' S f g h₃ h₄ h₁ h₂ h₆ h₅,
    fun h R S' S f g h₃ h₄ h₁ h₂ h₆ h₅ => h R S S' g f h₁ h₂ h₃ h₄ h₅ h₆⟩

/-- Gluing at the last corner. -/
theorem isOutgoingSign_iff :
    IsOutgoingSign a b c c' sgn s sgn' κ ↔ IsSideSign 1 c' c a b s sgn sgn' κ := by
  simp only [IsOutgoingSign, IsSideSign, IsSideValue, sideAppend, sideReorder,
    firstOf_one, firstOf_neg_one, sideField_one, sideBorder_one]
  refine forall_congr' fun R => forall_congr' fun S => forall_congr' fun S' =>
    forall_congr' fun g => forall_congr' fun f => ?_
  simp only [mul_comm (sgn S g)]

/-- Borders on either side move continuously when the two do. -/
theorem IsContinuousBorder.sideAppend {K : Set ℝ} {h g : ℝ → StripBorder d}
    (hh : IsContinuousBorder K h) (hg : IsContinuousBorder K g) (σ : ℤˣ) :
    IsContinuousBorder K fun τ => sideAppend σ (h τ) (g τ) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [Signs.sideAppend, neg_neg, firstOf_one, firstOf_neg_one]
  exacts [hg.append hh, hh.append hg]

/-- The sign of reordering after a change of both borders. -/
theorem neg_one_pow_reorder (u v : ℕ) {p q p' q' : ℕ} (h : q + p' = q' + p) :
    ((-1 : ℤ) ^ (u * (p + q))) * (-1) ^ ((u + v) * (p + q)) = (-1) ^ (v * (p' + q')) := by
  have he : ((-1 : ℤ) ^ (p' + q')) = (-1) ^ (p + q) := by
    have h2 := congrArg (fun k => ((-1 : ℤ) ^ k))
      (show p' + q' + 2 * p = p + q + 2 * p' by omega)
    simpa [pow_add, pow_mul] using h2
  have hsq : ((-1 : ℤ) ^ (u * (p + q))) * (-1) ^ (u * (p + q)) = 1 := by simp [← mul_pow]
  rw [mul_comm v, pow_mul (-1 : ℤ) (p' + q') v, he, ← pow_mul, add_mul, pow_add, ← mul_assoc,
    hsq, one_mul, mul_comm (p + q)]

/-- The segment between static potentials on the triangle. -/
theorem isTriangleStaticPotential_combination {S₀ S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {R₀ R₁ : ℝ} (h₀ : IsTriangleStaticPotential a b c R₀ S₀)
    (h₁ : IsTriangleStaticPotential a b c R₁ S₁) (τ : ℝ) :
    IsTriangleStaticPotential a b c (max R₀ R₁) (fun p => (1 - τ) • S₀ p + τ • S₁ p) := by
  refine ⟨h₀.1.trans (le_max_left _ _), fun s t => ?_⟩
  obtain ⟨l₀, r₀, c₀⟩ := (h₀.mono (le_max_left R₀ R₁)).2 s t
  obtain ⟨l₁, r₁, c₁⟩ := (h₁.mono (le_max_right R₀ R₁)).2 s t
  refine ⟨fun ht => by simp only [l₀ ht, l₁ ht]; module,
    fun ht => by simp only [r₀ ht, r₁ ht]; module, fun hs ht => ?_⟩
  have e : cornerPotential (fun p => (1 - τ) • S₀ p + τ • S₁ p) (s, t) =
      (1 - τ) • cornerPotential S₀ (s, t) + τ • cornerPotential S₁ (s, t) :=
    ContinuousLinearMap.ext fun w => by simp [cornerPotential]
  rw [e, c₀ hs ht, c₁ hs ht]
  module

/-- The segment between static potentials on the strip. -/
theorem isStatic_combination {S₀ S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R₀ R₁ : ℝ}
    (h₀ : IsStatic a b R₀ S₀) (h₁ : IsStatic a b R₁ S₁) (τ : ℝ) :
    IsStatic a b (max R₀ R₁) (fun p => (1 - τ) • S₀ p + τ • S₁ p) := fun s t => by
  obtain ⟨l₀, r₀⟩ := (h₀.mono (le_max_left R₀ R₁)) s t
  obtain ⟨l₁, r₁⟩ := (h₁.mono (le_max_right R₀ R₁)) s t
  exact ⟨fun ht => by simp only [l₀ ht, l₁ ht]; module,
    fun ht => by simp only [r₀ ht, r₁ ht]; module⟩

/-- A pair of framed static pieces at the end `σ`. -/
theorem exists_side_pieces (hy : IsGeneric y) (hx : IsGeneric x) (ho : IsGeneric o)
    (hb : IsGeneric b) (σ : ℤˣ) :
    ∃ R S S' g f, IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) S ∧
      IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) R S ∧
      IsPotential (firstOf σ y x) (firstOf (-σ) y x) S' ∧
      IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S' ∧
      IsTriangleFraming g S ∧ IsModelFraming f S' := by
  obtain ⟨R, S, hS, hR⟩ := exists_static_trianglePotential (firstOf σ x o) b (firstOf (-σ) x o)
  obtain ⟨S', hS', hR'⟩ := exists_static_potential (firstOf σ y x) (firstOf (-σ) y x)
  obtain ⟨g, hg⟩ := exists_isTriangleFraming (isGeneric_firstOf hx ho σ) hb
    (isGeneric_firstOf hx ho (-σ)) hS
  obtain ⟨f, hf⟩ := (realisation d).exists_framing
    ((Orientation.stripModel d).realises _ _ _ (isGeneric_firstOf hy hx σ)
      (isGeneric_firstOf hy hx (-σ)) hS')
    ((Orientation.stripModel d).isFredholm _ _ _ (isGeneric_firstOf hy hx σ)
      (isGeneric_firstOf hy hx (-σ)) hS')
  exact ⟨R, S, S', g, f, hS, hR, hS', hR'.mono hR.1, hg, hf⟩

variable (hy : IsGeneric y) (hx : IsGeneric x) (ho : IsGeneric o) (hb : IsGeneric b)
  (hs : IsModelSign (firstOf σ y x) (firstOf (-σ) y x) s)
  (hsgn : IsTriangleModelSign (firstOf σ x o) b (firstOf (-σ) x o) sgn)
  (hsgn' : IsTriangleModelSign (firstOf σ y o) b (firstOf (-σ) y o) sgn')
  {R : ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

section Framed

include hy hx ho hb

/-- Long gluings of a compact family of framed static pieces are framed potentials. -/
theorem exists_framed_sideField {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {A A' : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ τ ∈ K, IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) (A τ) ∧
      IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) R (A τ))
    (hAc : IsTriangleSupContinuous A K)
    (hA' : ∀ τ ∈ K, IsPotential (firstOf σ y x) (firstOf (-σ) y x) (A' τ) ∧
      IsStatic (firstOf σ y x) (firstOf (-σ) y x) R (A' τ))
    (hAc' : IsSupContinuous A' K) {g f : StripBorder d}
    (hg : ∀ τ ∈ K, IsTriangleFraming g (A τ)) (hf : ∀ τ ∈ K, IsModelFraming f (A' τ)) :
    ∃ L, R ≤ L ∧ ∀ T ≥ L, ∀ τ ∈ K,
      IsTrianglePotential (firstOf σ y o) b (firstOf (-σ) y o) (sideField σ (A τ) (A' τ) T) ∧
      IsTriangleFraming (sideAppend σ (sideBorder σ f T) g) (sideField σ (A τ) (A' τ) T) := by
  obtain ⟨L₁, h₁⟩ := exists_isTrianglePotential_side σ y x o b R
  obtain ⟨C, L₂, h₂⟩ := exists_hasInverse_sideField (σ := σ) (R := R) (V := diagI x) hK
    (isGeneric_firstOf hx ho σ) hb (isGeneric_firstOf hx ho (-σ)) (isGeneric_firstOf hy hx σ)
    (isGeneric_firstOf hy hx (-σ)) (fun τ hτ => (hA τ hτ).1) hAc (fun τ hτ => (hA' τ hτ).1) hAc'
    (fun τ hτ => isJunction_side (hA τ hτ).2 (hA' τ hτ).2) hg hf
  refine ⟨max R (max L₁ L₂), le_max_left _ _, fun T hT τ hτ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  have hP := h₁ T hT.2.1 _ _ _ (hA τ hτ).1 (hA' τ hτ).1 (isJunction_side (hA τ hτ).2 (hA' τ hτ).2)
  exact ⟨hP, (HasInverse.sideAppend (h₂ T hT.2.2 τ hτ _ _ _ hP) σ).isTriangleFraming
    (isGeneric_firstOf hy ho σ) hb (isGeneric_firstOf hy ho (-σ)) hP⟩

end Framed

section Value

variable (hS : IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) S)
  (hR : IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) R S)
  (hS' : IsPotential (firstOf σ y x) (firstOf (-σ) y x) S')
  (hR' : IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S')

include hy hx ho hb hs hsgn hsgn' hS hR hS' hR'

/-- For long necks the value does not change. -/
theorem exists_isSideValue {g f : StripBorder d} (hg : IsTriangleFraming g S)
    (hf : IsModelFraming f S') :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ IsSideValue σ s sgn sgn' S S' g f κ := by
  obtain ⟨L₀, hL₀, h⟩ := exists_framed_sideField hy hx ho hb (σ := σ) (R := R)
    (K := ({()} : Set Unit)) isCompact_singleton (A := fun _ => S) (fun _ _ => ⟨hS, hR⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (A' := fun _ => S') (fun _ _ => ⟨hS', hR'⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => hg) (fun _ _ => hf)
  obtain ⟨L₁, hL₁⟩ := exists_isContinuousBorder_sideBorder hf.1 hf.2.1
  set L := max L₀ L₁
  have hmove : ∀ T ≥ L, sgn' (sideField σ S S' T) (sideAppend σ (sideBorder σ f T) g) =
      sgn' (sideField σ S S' L) (sideAppend σ (sideBorder σ f L) g) := fun T hT => by
    have hge : ∀ τ ∈ Icc L T, L₀ ≤ τ := fun τ hτ => (le_max_left _ _).trans hτ.1
    refine hsgn'.eq_of_continuous (isGeneric_firstOf hy ho σ) hb (isGeneric_firstOf hy ho (-σ))
      isPreconnected_Icc (A := fun τ => sideField σ S S' τ)
      (β := fun τ => sideAppend σ (sideBorder σ f τ) g) (fun τ hτ => (h τ (hge τ hτ) () rfl).1)
      (isTriangleSupContinuous_sideField (A := fun _ => S) (A' := fun _ => S') (U := fun τ => τ)
        (R := R) (W := fun _ => diagI x) continuousOn_id
        (fun _ _ => isJunction_side hR hR') (fun τ hτ => hL₀.trans (hge τ hτ))
        (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
        (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
        fun _ _ => ⟨_, _, _, hS', hR'⟩) ?_ (fun τ hτ => (h τ (hge τ hτ) () rfl).2)
      (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
    exact (hL₁ σ (Icc L T) (fun τ => τ) continuousOn_id
      fun τ hτ => (le_max_right _ _).trans hτ.1).sideAppend (isContinuousBorder_const _ g) σ
  set ρ := sideReorder σ f g * (s S' f * sgn S g) with hρdef
  have hρ : ρ = 1 ∨ ρ = -1 := Int.isUnit_iff.1 <| by
    rw [hρdef]
    exact (isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (hs.eq_one_or _ _ hS' hf)).mul
      (Int.isUnit_iff.2 (hsgn.eq_one_or _ _ hS hg)))
  refine ⟨sgn' (sideField σ S S' L) (sideAppend σ (sideBorder σ f L) g) * ρ, ?_, L,
    fun T hT => ⟨(h T ((le_max_left _ _).trans hT) () rfl).2, ?_⟩⟩
  · obtain ⟨hP, hF⟩ := h L (le_max_left _ _) () rfl
    rcases hsgn'.eq_one_or _ _ hP hF with e | e <;> rcases hρ with hρ | hρ <;> simp [e, hρ]
  · rw [hmove T hT, ← hρdef, mul_assoc]
    rcases hρ with hρ | hρ <;> simp [hρ]

/-- The value is the same for all framings. -/
theorem isSideValue_congr {g f g₁ f₁ : StripBorder d} (hg : IsTriangleFraming g S)
    (hf : IsModelFraming f S') (hg₁ : IsTriangleFraming g₁ S) (hf₁ : IsModelFraming f₁ S')
    (h : IsSideValue σ s sgn sgn' S S' g f κ) : IsSideValue σ s sgn sgn' S S' g₁ f₁ κ := by
  obtain ⟨T₀, hT₀⟩ := h
  obtain ⟨L₁, -, h₁⟩ := exists_framed_sideField hy hx ho hb (σ := σ) (R := R)
    (K := ({()} : Set Unit)) isCompact_singleton (A := fun _ => S) (fun _ _ => ⟨hS, hR⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (A' := fun _ => S') (fun _ _ => ⟨hS', hR'⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => hg₁) (fun _ _ => hf₁)
  obtain ⟨L₂, h₂⟩ := exists_relSign_sideField (σ := σ) (isGeneric_firstOf hx ho σ) hb
    (isGeneric_firstOf hx ho (-σ)) (isGeneric_firstOf hy hx σ) (isGeneric_firstOf hy hx (-σ))
    hS hS' (isJunction_side hR hR') hg hg₁ hf hf₁
  refine ⟨max T₀ (max L₁ L₂), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨hP, hF⟩ := h₁ T hT.2.1 () rfl
  obtain ⟨hF₀, hv⟩ := hT₀ T hT.1
  refine ⟨hF, ?_⟩
  have hrel := h₂ T hT.2.2 _ _ _ (isGeneric_firstOf hy ho σ) hb (isGeneric_firstOf hy ho (-σ)) hP
  rw [hsgn'.mul_relSign _ _ _ hP hF₀ hF, hv, hsgn.mul_relSign S g g₁ hS hg hg₁,
    hs.mul_relSign S' f f₁ hS' hf hf₁]
  have hif : f.n + f₁.m = f₁.n + f.m := Border.IsFraming.index_eq (T0 := targetSubmodule d)
    (Q0 := stripForms d) ((Orientation.stripModel d).realises _ _ S' (isGeneric_firstOf hy hx σ)
      (isGeneric_firstOf hy hx (-σ)) hS').isLinearMap hf hf₁
  have hig : g.n + g₁.m = g₁.n + g.m := Border.IsFraming.index_eq
    (U0 := triangleSectionSubmodule d) (T0 := triangleTargetSubmodule d) (Q0 := triangleForms d)
    (realises_triangleModelMap (isGeneric_firstOf hx ho σ) hb (isGeneric_firstOf hx ho (-σ))
      hS).isLinearMap hg hg₁
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideAppend, sideReorder, neg_neg, firstOf_one, firstOf_neg_one] at hrel ⊢
  · rw [hrel.1, ← neg_one_pow_reorder g.m g₁.m hif]
    ring
  · rw [hrel.2, ← neg_one_pow_reorder f.m f₁.m hig]
    ring

omit hy hx ho hb hsgn' hR hR' in
/-- A value is determined. -/
theorem IsSideValue.unique {g f : StripBorder d} (hg : IsTriangleFraming g S)
    (hf : IsModelFraming f S') {κ' : ℤ} (h : IsSideValue σ s sgn sgn' S S' g f κ)
    (h' : IsSideValue σ s sgn sgn' S S' g f κ') : κ = κ' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  have := (hT (max T T') (le_max_left _ _)).2.symm.trans (hT' _ (le_max_right _ _)).2
  refine mul_right_cancel₀ ?_ this
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero
    ((Int.isUnit_iff.2 (hs.eq_one_or _ _ hS' hf)).ne_zero)
    ((Int.isUnit_iff.2 (hsgn.eq_one_or _ _ hS hg)).ne_zero))

end Value

include hy hx ho hb hs hsgn hsgn'

/-- **Gluing signs exist at the outer ends.** -/
theorem exists_isSideSign :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ IsSideSign σ y x o b s sgn sgn' κ := by
  obtain ⟨R₀, S₀, S₀', g₀, f₀, hS₀, hR₀, hS₀', hR₀', hg₀, hf₀⟩ := exists_side_pieces hy hx ho hb σ
  obtain ⟨κ, hκ, hv₀⟩ := exists_isSideValue hy hx ho hb hs hsgn hsgn' hS₀ hR₀ hS₀' hR₀' hg₀ hf₀
  refine ⟨κ, hκ, fun R S S' g f hS hR hS' hR' hg hf => ?_⟩
  have hx₁ := isGeneric_firstOf hx ho σ
  have hx₂ := isGeneric_firstOf hx ho (-σ)
  have hy₁ := isGeneric_firstOf hy hx σ
  have hy₂ := isGeneric_firstOf hy hx (-σ)
  let P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀ p + τ • S p
  let P' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀' p + τ • S' p
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) (P τ) ∧
      IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) (max R₀ R) (P τ) :=
    fun τ hτ => ⟨convex_isTrianglePotential _ _ _ hS₀ hS (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ), isTriangleStaticPotential_combination hR₀ hR τ⟩
  have hP' : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential (firstOf σ y x) (firstOf (-σ) y x) (P' τ) ∧
      IsStatic (firstOf σ y x) (firstOf (-σ) y x) (max R₀ R) (P' τ) := fun τ hτ =>
    ⟨convex_isPotential _ _ hS₀' hS' (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ),
      isStatic_combination hR₀' hR' τ⟩
  have hPc : IsTriangleSupContinuous P (Icc 0 1) :=
    isTriangleSupContinuous_segment continuousOn_id hS₀ hS
  obtain ⟨C, hC⟩ := hS₀'.exists_bound
  obtain ⟨C', hC'⟩ := hS'.exists_bound
  have hPc' : IsSupContinuous P' (Icc 0 1) := isSupContinuous_segment continuousOn_id
    (C := C' + C) fun p hp => (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))
  choose! k hk hkv using fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    show ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ g f, IsTriangleFraming g (P τ) → IsModelFraming f (P' τ) →
        IsSideValue σ s sgn sgn' (P τ) (P' τ) g f k by
      obtain ⟨g, hg⟩ := exists_isTriangleFraming hx₁ hb hx₂ (hP τ hτ).1
      obtain ⟨f, hf⟩ := (realisation d).exists_framing
        ((Orientation.stripModel d).realises _ _ _ hy₁ hy₂ (hP' τ hτ).1)
        ((Orientation.stripModel d).isFredholm _ _ _ hy₁ hy₂ (hP' τ hτ).1)
      obtain ⟨k, hk, hv⟩ := exists_isSideValue hy hx ho hb hs hsgn hsgn' (hP τ hτ).1 (hP τ hτ).2
        (hP' τ hτ).1 (hP' τ hτ).2 hg hf
      exact ⟨k, hk, fun g₁ f₁ h₁ h₂ => isSideValue_congr hy hx ho hb hs hsgn hsgn' (hP τ hτ).1
        (hP τ hτ).2 (hP' τ hτ).1 (hP' τ hτ).2 hg hf h₁ h₂ hv⟩
  have hloc : ContinuousOn k (Icc 0 1) := by
    intro τ₀ hτ₀
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => k τ₀) continuousWithinAt_const
      ?_ rfl
    obtain ⟨g, hg⟩ := exists_isTriangleFraming hx₁ hb hx₂ (hP τ₀ hτ₀).1
    obtain ⟨f, hf⟩ := (realisation d).exists_framing
      ((Orientation.stripModel d).realises _ _ _ hy₁ hy₂ (hP' τ₀ hτ₀).1)
      ((Orientation.stripModel d).isFredholm _ _ _ hy₁ hy₂ (hP' τ₀ hτ₀).1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((triangleSpaces d).eventually_isFraming
          (fun τ hτ => realises_triangleModelMap hx₁ hb hx₂ (hP τ hτ).1)
          (fun τ hτ => isFredholm_triangleModelMap (hP τ hτ).1 hx₁ hb hx₂)
          (continuousOn_triangleModelMap (fun τ hτ => (hP τ hτ).1) hPc) hτ₀ hg).and
        ((realisation d).eventually_isFraming
          (fun τ hτ => (Orientation.stripModel d).realises _ _ _ hy₁ hy₂ (hP' τ hτ).1)
          (fun τ hτ => (Orientation.stripModel d).isFredholm _ _ _ hy₁ hy₂ (hP' τ hτ).1)
          ((Orientation.stripModel d).continuousOn _ _ _ _ hy₁ hy₂ (fun τ hτ => (hP' τ hτ).1) hPc')
          hτ₀ hf))
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Metric.ball_mem_nhds τ₀ hδ)] with τ hτ
    have hsub : uIcc τ₀ τ ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hτ₀ hτ.1
    have hin : ∀ ν ∈ uIcc τ₀ τ, IsTriangleFraming g (P ν) ∧ IsModelFraming f (P' ν) :=
      fun ν hν => hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq]
        refine lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hν) ?_
        simpa [Real.dist_eq, abs_sub_comm] using hτ.2, hsub hν⟩
    have hPs : IsTriangleSupContinuous P (uIcc τ₀ τ) := fun ν hν ε hε =>
      (hPc ν (hsub hν) ε hε).filter_mono (nhdsWithin_mono ν hsub)
    have hPs' : IsSupContinuous P' (uIcc τ₀ τ) := hPc'.comp continuousOn_id hsub
    obtain ⟨L, hRL, hL⟩ := exists_framed_sideField hy hx ho hb (σ := σ) (R := max R₀ R)
      isCompact_uIcc (fun ν hν => hP ν (hsub hν)) hPs (fun ν hν => hP' ν (hsub hν)) hPs'
      (fun ν hν => (hin ν hν).1) fun ν hν => (hin ν hν).2
    obtain ⟨T₁, hT₁⟩ := hkv τ₀ hτ₀ g f hg hf
    refine (hkv τ hτ.1 g f (hin τ right_mem_uIcc).1 (hin τ right_mem_uIcc).2).unique hs hsgn
      (hP τ hτ.1).1 (hP' τ hτ.1).1 (hin τ right_mem_uIcc).1 (hin τ right_mem_uIcc).2
      ⟨max L T₁, fun T hT => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hT
    refine ⟨(hL T hT.1 τ right_mem_uIcc).2, ?_⟩
    rw [hsgn'.eq_of_framing (isGeneric_firstOf hy ho σ) hb (isGeneric_firstOf hy ho (-σ))
        (S := fun ν => sideField σ (P ν) (P' ν) T) (u := τ₀) (fun ν hν => (hL T hT.1 ν hν).1)
        (isTriangleSupContinuous_sideField (U := fun _ => T) (R := max R₀ R)
          (W := fun _ => diagI x) continuousOn_const
          (fun ν hν => isJunction_side (hP ν (hsub hν)).2 (hP' ν (hsub hν)).2)
          (fun _ _ => hRL.trans hT.1) hPs hPs'
          fun ν hν => ⟨_, _, _, hP' ν (hsub hν)⟩)
        (fun ν hν => (hL T hT.1 ν hν).2),
      (hT₁ T hT.2).2,
      hsgn.eq_of_framing hx₁ hb hx₂ (u := τ₀) (fun ν hν => (hP ν (hsub hν)).1) hPs
        (fun ν hν => (hin ν hν).1),
      hs.eq_of_framing hy₁ hy₂ (u := τ₀) (fun ν hν => (hP' ν (hsub hν)).1) hPs'
        fun ν hν => (hin ν hν).2]
  have h01 : k 0 = k 1 :=
    isPreconnected_Icc.constant hloc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hP0 : P 0 = S₀ := funext fun p => by simp only [P]; module
  have hP0' : P' 0 = S₀' := funext fun p => by simp only [P']; module
  have hP1 : P 1 = S := funext fun p => by simp only [P]; module
  have hP1' : P' 1 = S' := funext fun p => by simp only [P']; module
  have e₀ : k 0 = κ := by
    have := hkv 0 (left_mem_Icc.2 zero_le_one) g₀ f₀ (by rwa [hP0]) (by rwa [hP0'])
    rw [hP0, hP0'] at this
    exact this.unique hs hsgn hS₀ hS₀' hg₀ hf₀ hv₀
  have := hkv 1 (right_mem_Icc.2 zero_le_one) g f (by rwa [hP1]) (by rwa [hP1'])
  rwa [hP1, hP1', ← h01, e₀] at this

end FarFloer.Signs
