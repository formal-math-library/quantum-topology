/-
Graded pieces of a free complex with one variable on every component.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MonomialPieces

/-!
# The hat homology of a complex with one variable on every component

In a free complex over `F₂[U_1, …, U_l]` whose variables lie on distinct components, every
variable and every inclusion of a lower level leaves at a bidegree the generators of that bidegree
alone.  The differential left there is the entries of constant coefficient between generators of
one multi-grading, the hat differential.

## Main results

* `FloerAnalysis.Link.nonempty_quotientHomology_addEquiv_bigradedHomology`.
-/

noncomputable section

namespace FloerAnalysis.Link

open MvPolynomial HeegaardFloer

variable {Γ : Type*} {l : ℕ} {ι : Type} [DecidableEq ι] (comp : Fin l ≃ ι) (M : Γ → ℤ)
  (A : Γ → Fin l → ℚ)

/-- The complex modulo all variables and lower levels has the bigraded homology of the entries of
constant coefficient that keep the multi-grading. -/
theorem nonempty_quotientHomology_addEquiv_bigradedHomology
    {d : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →+ (Γ →₀ MvPolynomial (Fin l) (ZMod 2))}
    (dhat : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2))
    (hhat : ∀ x y, dhat (Finsupp.single x 1) y =
      if A x = A y then constantCoeff (d (Finsupp.single x 1) y) else 0)
    (ops : List (Fin l ⊕ ι)) (hops : ∀ ω, ω ∈ ops) {ε : ι → ℚ} (hε : ∀ c, 0 < ε c)
    {g : Fin l → ι → ℚ} (hg : ∀ k, g k = Pi.single (comp k) 1)
    (hX : IsOperatorComplex (degreeShift ι) (levelShift g ε)
      (monomialPiece M comp fun x c => A x (comp.symm c)) d (monomialOp id))
    (s : ι → ℚ) (hwin : ∀ (x : Γ) c (z : ℤ), A x (comp.symm c) + z ≤ s c →
      s c - ε c < A x (comp.symm c) + z → A x (comp.symm c) + z = s c) (e : ℤ) :
    Nonempty (quotientHomology (degreeShift ι) (monomialPiece M comp fun x c => A x (comp.symm c))
        (modPart (levelShift g ε) (monomialPiece M comp fun x c => A x (comp.symm c))
          (monomialOp id) ops) d (e, s) ≃+
      bigradedHomology dhat M A e (s ∘ comp)) := by
  classical
  set A' : Γ → ι → ℚ := fun x c => A x (comp.symm c) with hA'
  let ρ : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →+ (Γ →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom (constantCoeff (R := ZMod 2) (σ := Fin l)).toAddMonoidHom
  have hρapp : ∀ c y, ρ c y = constantCoeff (c y) := fun c y => rfl
  have hlvl : ∀ x (j : ι), monomialLevel comp A' x 0 j = A' x j := fun x j => by
    simp [monomialLevel]
  have hlev : ∀ x, monomialLevel comp A' x 0 = s ↔ A x = s ∘ comp := fun x => by
    constructor
    · intro h
      funext k
      have h1 := congrFun h (comp k)
      rw [hlvl] at h1
      simpa [hA'] using h1
    · intro h
      funext j
      rw [hlvl]
      simp [hA', h]
  have hleft : ∀ i : ℤ × (ι → ℚ), i.2 = s → ∀ x m, (IsLeft M comp A' id ε ops i x m ↔
      m = 0 ∧ M x = i.1 ∧ A x = s ∘ comp) := fun i hi x m => by
    rw [isLeft_iff hops hε (hi ▸ hwin)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain rfl : m = 0 := Finsupp.ext h1
      exact ⟨rfl, by simpa using h2, (hlev x).1 (h3.trans hi)⟩
    · rintro ⟨rfl, h2, h3⟩
      exact ⟨fun k => rfl, by simpa using h2, hi ▸ (hlev x).2 h3⟩
  let T : ℤ × (ι → ℚ) → AddSubgroup (Γ →₀ ZMod 2) :=
    fun i => (bigradedPiece M A i.1 (s ∘ comp)).toAddSubgroup
  have hT : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      (monomialSpan (IsLeft M comp A' id ε ops i)).map ρ = T i := fun i hi => by
    ext v
    constructor
    · rintro ⟨c, hc, rfl⟩ y hy
      have h1 : coeff 0 (c y) ≠ 0 := by
        simpa [hρapp, constantCoeff_eq] using Finsupp.mem_support_iff.1 hy
      exact ((hleft i hi y 0).1 (hc y 0 h1)).2
    · intro hv
      have hv' : v ∈ bigradedPiece M A i.1 (s ∘ comp) := hv
      refine ⟨Finsupp.mapRange C (map_zero C) v, fun y m hm => ?_, Finsupp.ext fun y => ?_⟩
      · rw [Finsupp.mapRange_apply, coeff_C] at hm
        split_ifs at hm with h0
        · exact (hleft i hi y m).2 ⟨h0.symm, hv' (Finsupp.mem_support_iff.2 hm)⟩
        · exact absurd rfl hm
      · simp [hρapp]
  have hρ : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      ∀ c ∈ monomialSpan (IsLeft M comp A' id ε ops i), ρ c = 0 → c = 0 := fun i hi c hc h => by
    ext y m
    by_contra hne
    obtain ⟨rfl, -⟩ := (hleft i hi y m).1 (hc y m hne)
    exact hne (by simpa [hρapp, constantCoeff_eq] using DFunLike.congr_fun h y)
  have hdrop : ∀ x y, constantCoeff (d (Finsupp.single x 1) y) ≠ 0 → M y = M x - 1 := by
    intro x y hne
    have hx : Finsupp.single x (1 : MvPolynomial (Fin l) (ZMod 2)) ∈
        monomialPiece M comp A' ((M x - 1, A' x) + degreeShift ι) := fun y' m hm => by
      rw [Finsupp.single_apply] at hm
      split_ifs at hm with hy
      · subst hy
        rw [coeff_one] at hm
        split_ifs at hm with h0
        · subst h0
          exact ⟨by simp, fun j => by simp [hlvl]⟩
        · exact absurd rfl hm
      · simp at hm
    have := (hX.d_mem _ _ hx y 0 (by simpa [constantCoeff_eq] using hne)).1
    simpa using this
  have hsingle : ∀ i x m, i.2 = s → IsLeft M comp A' id ε ops (i + degreeShift ι) x m →
      ρ (monomialFilter (IsLeft M comp A' id ε ops i) (d (Finsupp.single x (monomial m 1)))) =
        dhat.toAddMonoidHom (ρ (Finsupp.single x (monomial m 1))) := fun i x m hi hxm => by
    obtain ⟨rfl, hM, hA⟩ := (hleft _ (by simp [hi]) x m).1 hxm
    have hρx : ρ (Finsupp.single x (monomial (0 : Fin l →₀ ℕ) 1)) = Finsupp.single x 1 := by
      simp [ρ]
    rw [hρx]
    ext y
    change constantCoeff (monomialFilter _ _ y) = dhat (Finsupp.single x 1) y
    rw [hhat, constantCoeff_eq, coeff_monomialFilter, hleft i hi]
    rw [show monomial (0 : Fin l →₀ ℕ) (1 : ZMod 2) = 1 from rfl]
    by_cases h0 : constantCoeff (d (Finsupp.single x 1) y) = 0
    · simp [constantCoeff_eq] at h0
      simp [h0]
    have hMy := hdrop x y h0
    simp only [Prod.fst_add, true_and, hA, eq_comm (a := s ∘ comp)] at hM ⊢
    refine if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_monomial hg (fun c => (hε c).le) hX ops ρ T s
    hT hρ hsingle e
  obtain ⟨F⟩ := nonempty_quotient_addEquiv_submodule (k := ZMod 2)
    (S := T (e, s) ⊓ dhat.toAddMonoidHom.ker)
    (T := (T ((e, s) + degreeShift ι)).map dhat.toAddMonoidHom)
    (P := bigradedPiece M A e (s ∘ comp) ⊓ LinearMap.ker dhat)
    (N := (bigradedPiece M A (e + 1) (s ∘ comp)).map dhat)
    (fun v => Iff.rfl) (fun v => by simp [T])
  exact ⟨E.trans F⟩

end FloerAnalysis.Link
