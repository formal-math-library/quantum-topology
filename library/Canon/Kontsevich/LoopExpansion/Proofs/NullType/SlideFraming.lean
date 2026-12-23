import Canon.Kirby.HandleSlide
import Canon.Lemmas.Kirby.SlideLinking

/-!
# The framing of a knot that slides over a framed link

A knot off a framed link is *balanced* when it is, on linking numbers, an integral combination of
the rows of the linking matrix and has the framing that this combination gives: after surgery on
the link it then links nothing and has framing zero. Isotopies and handle slides of the knot keep
this.

## Main definitions

* `SkeinStructure.NullType.IsBalanced`: the component `0` of a framed link is balanced.

## Main results

* `SkeinStructure.NullType.IsBalanced.of_isotopicB`: isotopies keep it.
* `SkeinStructure.NullType.isBalanced_iff_of_slide`: slides keep it.
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric

namespace SkeinStructure.NullType

/-- The unit 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ}

/-- The linking numbers of the component `0` with the others. -/
def coreLinking (K : Knot.Link (𝓡 3) S3 (m + 1)) : Fin m → ℤ :=
  fun a => K.sphereLinkingNumber 0 a.succ

/-- The linking matrix of the components other than `0`. -/
def coreMatrix (L : Knot.IntFramedLink (𝓡 3) S3 (m + 1)) : Matrix (Fin m) (Fin m) ℤ :=
  (L.toLink.linkingMatrix L.framing).submatrix Fin.succ Fin.succ

/-- **The component `0` is balanced**: its linking numbers are the combination `x` of the rows of
the linking matrix of the others, and its framing is the value of `x` on them. -/
def IsBalanced (L : Knot.IntFramedLink (𝓡 3) S3 (m + 1)) : Prop :=
  ∃ x : Fin m → ℤ,
    x ᵥ* coreMatrix L = coreLinking L.toLink ∧ L.framing 0 = x ⬝ᵥ coreLinking L.toLink

variable {L L' : Knot.IntFramedLink (𝓡 3) S3 (m + 1)}

/-- An entry on the diagonal. -/
theorem coreMatrix_apply_self (L : Knot.IntFramedLink (𝓡 3) S3 (m + 1)) (a : Fin m) :
    coreMatrix L a a = L.framing a.succ := by
  simp [coreMatrix, Knot.Link.linkingMatrix]

/-- An entry off the diagonal. -/
theorem coreMatrix_apply_of_ne (L : Knot.IntFramedLink (𝓡 3) S3 (m + 1)) {a b : Fin m}
    (h : a ≠ b) : coreMatrix L a b = L.toLink.sphereLinkingNumber a.succ b.succ := by
  simp [coreMatrix, Knot.Link.linkingMatrix, h]

/-- The matrix is symmetric. -/
theorem coreMatrix_isSymm (L : Knot.IntFramedLink (𝓡 3) S3 (m + 1)) : (coreMatrix L).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [coreMatrix_apply_of_ne L h, coreMatrix_apply_of_ne L h.symm,
      L.toLink.sphereLinkingNumber_symm]

/-- The framing of a balanced component is read off any combination that gives its linking
numbers. -/
theorem IsBalanced.framing_eq (h : IsBalanced L) {y : Fin m → ℤ}
    (hy : y ᵥ* coreMatrix L = coreLinking L.toLink) :
    L.framing 0 = y ⬝ᵥ coreLinking L.toLink := by
  obtain ⟨x, hx, hf⟩ := h
  rw [hf]
  conv_lhs => rw [← hy]
  conv_rhs => rw [← hx]
  rw [dotProduct_comm x, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (coreMatrix_isSymm L).eq]

/-- A component with framing zero that links no other component is balanced. -/
theorem isBalanced_of_linking_eq_zero (hf : L.framing 0 = 0)
    (hl : ∀ a : Fin m, L.toLink.sphereLinkingNumber 0 a.succ = 0) : IsBalanced L :=
  ⟨0, by rw [Matrix.zero_vecMul]; exact funext fun a => (hl a).symm,
    by rw [zero_dotProduct, hf]⟩

/-- **Isotopies keep it.** -/
theorem IsBalanced.of_isotopicB (h : IsBalanced L) (hiso : L.toLink.IsotopicB L'.toLink)
    (hf : ∀ a, L'.framing a = L.framing a) : IsBalanced L' := by
  have hlk : ∀ a b, L'.toLink.sphereLinkingNumber a b = L.toLink.sphereLinkingNumber a b :=
    fun a b => (hiso.sphereLinkingNumber_eq a b).symm
  have hM : coreMatrix L' = coreMatrix L := by
    ext a b
    simp only [coreMatrix, Matrix.submatrix_apply, Knot.Link.linkingMatrix, Matrix.of_apply,
      hlk, hf]
  have hv : coreLinking L'.toLink = coreLinking L.toLink := funext fun a => hlk _ _
  simpa only [IsBalanced, hM, hv, hf] using h

/-- The linking numbers of a slid component `0`, and the matrix of the others. -/
theorem exists_sign_coreLinking {j : Fin m}
    (h : Kirby.IsHandleSlideAt (Equiv.refl _) 0 j.succ L L') :
    ∃ s t : ℤ, s * s = 1 ∧ t * t = 1 ∧ coreMatrix L' = coreMatrix L ∧
      coreLinking L'.toLink = s • coreLinking L.toLink + t • coreMatrix L j ∧
      L'.framing 0 = L.framing 0 + coreMatrix L j j + 2 * (s * t * coreLinking L.toLink j) := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁,
    hc₂, hfr'⟩ := h
  obtain ⟨s, t, hs, ht, hii, hij', hik⟩ := Kirby.exists_sign_slide (Equiv.refl _) hij hkeep ε T
    hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  refine ⟨s, t, by rcases hs with rfl | rfl <;> rfl, by rcases ht with rfl | rfl <;> rfl, ?_,
    funext fun a => ?_, ?_⟩
  · ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [coreMatrix_apply_self, coreMatrix_apply_self]
      exact (hkeep a.succ (Fin.succ_ne_zero a)).2
    · rw [coreMatrix_apply_of_ne _ hab, coreMatrix_apply_of_ne _ hab]
      exact Kirby.sphereLinkingNumber_eq_of_eq (fun e => hab (Fin.succ_injective _ e))
        (hkeep _ (Fin.succ_ne_zero a)).1 (hkeep _ (Fin.succ_ne_zero b)).1
  · simp only [coreLinking, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne a j with rfl | haj
    · rw [coreMatrix_apply_self]
      exact hij'
    · rw [coreMatrix_apply_of_ne _ haj.symm]
      exact hik a.succ (Fin.succ_ne_zero a) fun e => haj (Fin.succ_injective _ e)
  · rw [coreMatrix_apply_self]
    exact hii

/-- **Slides keep it.** -/
theorem isBalanced_iff_of_slide {j : Fin m}
    (h : Kirby.IsHandleSlideAt (Equiv.refl _) 0 j.succ L L') : IsBalanced L ↔ IsBalanced L' := by
  obtain ⟨s, t, hs, ht, hM, hv, hf⟩ := exists_sign_coreLinking h
  set A := coreMatrix L
  set v := coreLinking L.toLink
  have hrow : ∀ x : Fin m → ℤ, x ⬝ᵥ A j = (x ᵥ* A) j := fun x => by
    refine Finset.sum_congr rfl fun l _ => ?_
    exact congrArg (x l * ·) ((coreMatrix_isSymm L).apply l j)
  constructor
  · rintro ⟨x, hx, hfx⟩
    refine ⟨s • x + t • Pi.single j 1, ?_, ?_⟩
    · rw [hM, hv, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
        Matrix.single_one_vecMul, hx]
      rfl
    · have hj : x ⬝ᵥ A j = v j := by rw [hrow, hx]
      rw [hf, hfx, hv]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        single_dotProduct, one_mul, smul_eq_mul, hj]
      linear_combination (-(x ⬝ᵥ v)) * hs + (-(A j j)) * ht
  · rintro ⟨x, hx, hfx⟩
    rw [hM, hv] at hx
    rw [hv] at hfx
    refine ⟨s • (x - t • Pi.single j 1), ?_, ?_⟩
    · rw [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul, hx]
      change s • (s • v + t • A j - t • A j) = v
      rw [add_sub_cancel_right, smul_smul, hs, one_smul]
    · have hj : x ⬝ᵥ A j = s * v j + t * A j j := by
        rw [hrow, hx]
        rfl
      simp only [smul_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_smul,
        single_dotProduct, one_mul, smul_eq_mul, hj] at hfx ⊢
      linear_combination hfx - hf + A j j * ht

end SkeinStructure.NullType

end
