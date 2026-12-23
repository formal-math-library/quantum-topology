/-
The sign that compares two one-equation framings on a vector of the kernel.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# One-equation framings and the kernel

Two framings with no unknown and one equation differ by the sign of the product of their values
on a vector of the kernel.  So where both frame the operator of a joining with one sign, their
values there have one sign, and the form with the opposite values has the opposite sign.

## Main results

* `FarFloer.Signs.relSign_eq_sign_of_kernel`: the comparison.
* `FarFloer.Signs.pos_of_familySign_eq`: equal orientations give values of one sign.
* `FarFloer.Signs.familySign_evalBorder_neg`: the opposite form.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator sectionSubmodule targetSubmodule)

noncomputable section

namespace FarFloer.Signs

/-- Two framings with no unknown and one equation differ by the sign of the product of their
values on a vector of the kernel on which the second does not vanish. -/
theorem relSign_eq_sign_of_kernel {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hfm : f.m = 0) (hfn : f.n = 1) (hgm : g.m = 0) (hgn : g.n = 1)
    {v : U} (hv : v ∈ U0) (hDv : D v = 0) (i : Fin f.n) (j : Fin g.n) (hgv : g.Q v j ≠ 0) :
    relSign D (U0 : Set U) T0 Q0 f g = (SignType.sign ((g.Q v j)⁻¹ * f.Q v i) : ℤ) := by
  obtain ⟨m, n, ψ, Q, A⟩ := f
  obtain ⟨m', n', ψ', Q', A'⟩ := g
  obtain rfl : m = 0 := hfm
  obtain rfl : m' = 0 := hgm
  obtain rfl : n = 1 := hfn
  obtain rfl : n' = 1 := hgn
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [relSign_eq hD hf hg (μ := 0) (ν := 1) (a := 0) (b := 0) rfl rfl rfl rfl]
  set f : Border U T := ⟨0, 1, ψ, Q, A⟩
  set g : Border U T := ⟨0, 1, ψ', Q', A'⟩
  have H := hg.isUniquelySolvable_pad 0 (μ := 0) (ν := 1) rfl rfl
  have hQf : ∀ u i, f.padQ 1 u i = Q u i := fun u i => dif_pos i.isLt
  have hQg : ∀ u i, g.padQ 1 u i = Q' u i := fun u i => dif_pos i.isLt
  have hb : Q' v 0 ≠ 0 := hgv
  have hcQ : ∀ i, Q' ((Q' v 0)⁻¹ • v) i = 1 := fun i => by
    have := congrFun (hg.2.2.2.1 (Q' v 0)⁻¹ v hv) i
    rw [Subsingleton.elim i 0] at this ⊢
    exact this.trans (inv_mul_cancel₀ hb)
  have hDcv : D ((Q' v 0)⁻¹ • v) = 0 := by
    have := hD.map_smul (Q' v 0)⁻¹ ⟨v, hv⟩
    simpa [hDv] using this
  have hsolve : Border.solve D (U0 : Set U) (g.padψ 0) (g.padQ 1) (g.padM 0 1)
      (0, Pi.single 0 1) = ((Q' v 0)⁻¹ • v, 0) := by
    refine Border.solve_eq (H.existsUnique 0 T0.zero_mem _) ⟨U0.smul_mem _ hv, ?_⟩
    refine Prod.ext (by simp [Border.extend, hDcv]) (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa [Border.extend, hQg] using hcQ 0
  have hdet : (Border.compMatrix D (U0 : Set U) (f.padψ 0) (g.padψ 0) (f.padQ 1) (g.padQ 1)
      (f.padM 0 1) (g.padM 0 1)).det = (Q' v 0)⁻¹ * Q v 0 := by
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) (Sum.inr 0 : Fin 0 ⊕ Fin 1)]
    have hQc : Q ((Q' v 0)⁻¹ • v) 0 = (Q' v 0)⁻¹ * Q v 0 :=
      congrFun (hf.2.2.2.1 (Q' v 0)⁻¹ v hv) 0
    simp [Border.compMatrix, hsolve, hQf, hQg, hcQ 0, hQc]
  rw [hdet]
  rfl

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'} {r : StripRep d X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {b b' : StripBorder d}
  {v : ℝ × ℝ → Fin d → ℂ}

/-- A vector of the kernel on which every value of a framing with no unknown vanishes is zero. -/
theorem eq_zero_of_Q_eq_zero {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] {D : U → V} {U0 : Submodule ℝ U} {T0 : Submodule ℝ V} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {f : Border U V} (hf : f.IsFraming D U0 T0 Q0)
    (hfm : f.m = 0) {v : U} (hv : v ∈ U0) (hDv : D v = 0) (hQ : f.Q v = 0) : v = 0 := by
  obtain ⟨m, n, ψ, Q, A⟩ := f
  obtain rfl : m = 0 := hfm
  obtain ⟨x, -, huniq⟩ := hf.2.2.2.2 0 T0.zero_mem 0
  have h0 : Q 0 = 0 := by
    have h1 : Q ((0 : ℝ) • (0 : U)) = (0 : ℝ) • Q 0 := hf.2.2.2.1 0 0 U0.zero_mem
    rwa [zero_smul, zero_smul] at h1
  have hD0 : D 0 = 0 := hD.map_zero
  have hQ' : Q v = 0 := hQ
  have e1 := huniq (v, 0) ⟨hv, by
    show Border.extend D ψ Q A (v, 0) = (0, 0)
    simp [Border.extend, hDv, hQ']⟩
  have e2 := huniq (0, 0) ⟨U0.zero_mem, by
    show Border.extend D ψ Q A (0, 0) = (0, 0)
    simp [Border.extend, hD0, h0]⟩
  exact congrArg Prod.fst (e1.trans e2.symm)

variable (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
  (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
  (hb : b.IsFraming (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
    (stripTargets d) (stripForms d))
  (hbm : b.m = 0) (hbn : b.n = 1) (hv : v ∈ stripSections d)
  (hDv : fieldOperator (Orientation.familyLead r K) r.potential v = 0)
include hI hF hK hr hb hbm hbn hv hDv

/-- **Equal orientations give values of one sign** on the kernel. -/
theorem pos_of_familySign_eq
    (hb' : b'.IsFraming (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hbm' : b'.m = 0) (hbn' : b'.n = 1)
    (he : Orientation.familySign o φ r K b' = Orientation.familySign o φ r K b)
    {i : Fin b.n} (hpos : 0 < b.Q v i) (j : Fin b'.n) : 0 < b'.Q v j := by
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d =>
      fieldOperator (Orientation.familyLead r K) r.potential u :=
    (hK.realises (p := 4) Orientation.two_lt_four Orientation.four_ne_top hF hr).isLinearMap
  have hne : b'.Q v j ≠ 0 := fun h0 => by
    have : v = 0 := eq_zero_of_Q_eq_zero (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      hlin hb' hbm' hv hDv (funext fun k => by
        rw [Fin.ext (by omega : (k : ℕ) = j)]; exact h0)
    subst this
    have h1 := hb.2.2.2.1 0 0 (sectionSubmodule d).zero_mem
    simp only [zero_smul] at h1
    exact hpos.ne' (congrFun h1 i)
  have h := Orientation.familySign_mul_relSign (o := o) hI hF hK hr hb hb'
  have hs : relSign (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d) b b' = (SignType.sign ((b'.Q v j)⁻¹ * b.Q v i) : ℤ) :=
    relSign_eq_sign_of_kernel (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hb hb'
      hbm hbn hbm' hbn' hv hDv i j hne
  rw [hs, he] at h
  rcases Orientation.familySign_eq_one_or (o := o) hI hF hK hr hb with e | e <;> rw [e] at h <;>
    rcases lt_or_gt_of_ne hne with hneg | hp <;>
    first
    | exact hp
    | (have hm : (b'.Q v j)⁻¹ * b.Q v i < 0 := mul_neg_of_neg_of_pos (inv_lt_zero.2 hneg) hpos
       rw [sign_neg hm] at h
       simp at h)

omit hbm hbn in
/-- The form with the opposite values has the opposite sign. -/
theorem familySign_evalBorder_neg {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbe : b = evalBorder p₀ ℓ)
    (hb' : (evalBorder p₀ (-ℓ)).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d)) (hne : ℓ (v p₀) ≠ 0) :
    Orientation.familySign o φ r K (evalBorder p₀ (-ℓ)) =
      -Orientation.familySign o φ r K (evalBorder p₀ ℓ) := by
  subst hbe
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d =>
      fieldOperator (Orientation.familyLead r K) r.potential u :=
    (hK.realises (p := 4) Orientation.two_lt_four Orientation.four_ne_top hF hr).isLinearMap
  have hs : relSign (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d) (evalBorder p₀ ℓ) (evalBorder p₀ (-ℓ)) =
        (SignType.sign (((-ℓ) (v p₀))⁻¹ * ℓ (v p₀)) : ℤ) :=
    relSign_eq_sign_of_kernel (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hb hb'
      rfl rfl rfl rfl hv hDv (0 : Fin 1) (0 : Fin 1) (show (-ℓ) (v p₀) ≠ 0 by simpa using hne)
  rw [Orientation.familySign_mul_relSign (o := o) hI hF hK hr hb hb', hs,
    neg_apply, inv_neg, neg_mul, inv_mul_cancel₀ hne]
  simp

end FarFloer.Signs
