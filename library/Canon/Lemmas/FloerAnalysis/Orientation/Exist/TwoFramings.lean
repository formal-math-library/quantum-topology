/-
Two complex framings of one complex linear map have relative sign one.
-/
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Two complex framings of one map

Two complex framings give the same orientation, also if the complex structure of the targets is only
known on the admitted ones.

## Main results

* `FloerAnalysis.Orientation.exists_eq_ofComplex`: complex framings come from complex borders whose
  vectors are admitted together with their images.
* `FloerAnalysis.Orientation.relSign_complexFramings`: two complex framings have relative sign one.
-/

open SingularInstanton

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {J : U → U} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b c : Border U T}

/-- The vectors of a complex framing are admitted, and so are their images. -/
theorem exists_eq_ofComplex {JT : T → T} (hb : b.IsComplexFraming D J JT U0 T0 Q0) :
    ∃ (k l : ℕ) (ψ : Fin k → T) (Q : U → Fin l → ℂ) (M : Matrix (Fin l) (Fin k) ℂ),
      b = .ofComplex JT k l ψ Q M ∧ (∀ u ∈ U0, ∀ i, Q (J u) i = Complex.I * Q u i) ∧
        b.IsFraming D U0 T0 Q0 ∧ ∀ j, ψ j ∈ T0 ∧ JT (ψ j) ∈ T0 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf⟩ := hb
  have h1 (j : Fin k) (e : Fin 2) : (if e = 0 then ψ j else JT (ψ j)) ∈ T0 := by
    have h2 := hf.1 (finProdFinEquiv (j, e))
    have h3 : (finProdFinEquiv (j, e)).divNat = j ∧ (finProdFinEquiv (j, e)).modNat = e :=
      Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (j, e))
    have h4 : (Border.ofComplex JT k l ψ Q M).ψ (finProdFinEquiv (j, e)) =
        if e = 0 then ψ j else JT (ψ j) := by
      change (if ((finProdFinEquiv (j, e)).modNat : ℕ) = 0 then _ else _) = _
      rw [h3.1, h3.2]
      simp only [Fin.ext_iff, Fin.val_zero]
    exact h4 ▸ h2
  exact ⟨k, l, ψ, Q, M, rfl, hQ, hf, fun j => ⟨h1 j 0, h1 j 1⟩⟩

/-- Two complex framings of one index of a complex linear map have relative sign one, for a complex
structure `JT` that agrees on the admitted targets with a complex structure `K`. -/
theorem relSign_complexFramings (hD : IsLinearMap ℝ fun u : U0 => D u) (hJ : ∀ u ∈ U0, J u ∈ U0)
    {JT : T → T} {K : T →ₗ[ℝ] T} (hK : ∀ x ∈ T0, JT x = K x)
    (hcomm : ∀ u ∈ U0, D (J u) = K (D u)) (hK2 : ∀ x, K (K x) = -x)
    (hb : b.IsComplexFraming D J JT U0 T0 Q0) (hc : c.IsComplexFraming D J JT U0 T0 Q0)
    (hidx : b.n + c.m = c.n + b.m) : relSign D (U0 : Set U) T0 Q0 b c = 1 := by
  let T1 : Submodule ℝ T := T0 ⊓ T0.comap K
  have h1 {b : Border U T} (hb : b.IsComplexFraming D J JT U0 T0 Q0) :
      b.IsFraming D U0 T0 Q0 ∧ b.IsComplexFraming D J K U0 T1 Q0 := by
    obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf, hψ⟩ := exists_eq_ofComplex hb
    have h2 : Border.ofComplex JT k l ψ Q M = Border.ofComplex K k l ψ Q M := by
      simp only [Border.ofComplex, hK _ (hψ _).1]
      rfl
    refine ⟨hf, k, l, ψ, Q, M, h2, hQ, fun j => ⟨hf.1 j, ?_⟩, hf.2.1, hf.2.2.1, hf.2.2.2.1,
      fun g hg => hf.2.2.2.2 g hg.1⟩
    change K (if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat)) ∈ T0
    split_ifs
    · exact hK _ (hψ _).1 ▸ (hψ _).2
    · rw [hK _ (hψ _).1, hK2]
      exact T0.neg_mem (hψ _).1
  have h2 := FarFloer.Taubes.relSign_eq_one_of_isComplexFraming (T0 := T1) hD hJ hcomm
    (fun x hx => ⟨hx.2, Submodule.mem_comap.2 (hK2 x ▸ T0.neg_mem hx.1)⟩) hK2 (h1 hb).2 (h1 hc).2
    hidx
  rw [relSign, if_pos (isFraming_of_relSign_ne_zero (h2.trans_ne one_ne_zero))] at h2
  rw [relSign, if_pos ⟨(h1 hb).1, (h1 hc).1, hidx⟩, h2]

end FloerAnalysis.Orientation
