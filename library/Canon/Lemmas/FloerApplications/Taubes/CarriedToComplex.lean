/-
Which borders are carried to a complex framing along a constant family.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.InstantonFloer.ComplexFraming

/-!
# Borders carried to a complex framing

Along the constant family of a bijective complex linear map exactly the borders with the
orientation of the empty border are carried to a complex framing.

## Main results

* `FarFloer.Taubes.isCarriedToComplex_const_iff`.
* `FarFloer.Taubes.IsCarriedToComplex.transportSign`: the complex framing at the end is arbitrary.
* `FarFloer.Taubes.IsCarriedToComplex.relSign_eq_one`: all borders carried along one family have
  one orientation.
-/

open Set SingularInstanton

noncomputable section

namespace FarFloer.Taubes

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {J : U → U}
  {JT : T → T}

/-- Along the constant family of a bijective complex linear map a border is carried to a complex
framing exactly when its sign against the empty border is one. -/
theorem isCarriedToComplex_const_iff (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hJ : ∀ u ∈ U0, J u ∈ U0) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u)) (hb : Set.BijOn D U0 T0)
    {e : Border U T} (he : e.IsComplexFraming D J JT U0 T0 Q0) (he0 : e.m = 0 ∧ e.n = 0)
    (b : Border U T) :
    IsCarriedToComplex (fun _ => D) J JT (U0 : Set U) T0 Q0 b ↔
      relSign D (U0 : Set U) T0 Q0 b e = 1 := by
  refine ⟨?_, fun h => ⟨e, he, (transportSign_const_iff hD one_ne_zero).2 h⟩⟩
  rintro ⟨c, ⟨k, l, ψ, Q, M, rfl, hQ, hc⟩, ht⟩
  obtain ⟨-, -, -, -, -, -, -, hef⟩ := he
  have h1 := (transportSign_const_iff hD one_ne_zero).1 ht
  have h2 := relSign_ofComplex_of_bijOn hD hJ hcomm hb hQ hc hef he0
  obtain ⟨hbf, -, hi⟩ := isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
  obtain ⟨-, -, hi'⟩ := isFraming_of_relSign_ne_zero (h2.trans_ne one_ne_zero)
  rw [← relSign_mul hD hbf hc hef hi hi', h1, h2, one_mul]

/-- The ends of a transport of non-zero sign are framings of one index. -/
theorem isFraming_ends_of_transportSign {D : ℝ → U → T} {b c : Border U T} {s : ℤ} (hs : s ≠ 0)
    (h : TransportSign D (U0 : Set U) T0 Q0 b c s) :
    b.IsFraming (D 0) U0 T0 Q0 ∧ b.n + c.m = c.n + b.m := by
  obtain ⟨-, N, r, g, -, -, -, -, -, hp⟩ := h
  rw [← hp, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  obtain ⟨hb, -, h1'⟩ := isFraming_of_relSign_ne_zero h1
  have h3' := (isFraming_of_relSign_ne_zero h3).2.2
  have hidx : ∀ i : Fin (N + 1), b.n + (g i).m = (g i).n + b.m := fun i => by
    induction i using Fin.induction with
    | zero => exact h1'
    | succ k hk =>
      have := (isFraming_of_relSign_ne_zero (h2 k (Finset.mem_univ k))).2.2
      omega
  have := hidx (Fin.last N)
  exact ⟨hb, by omega⟩

/-- A border that is carried to one complex framing of the complex linear map at the end is
carried with the sign one to every complex framing of its index. -/
theorem IsCarriedToComplex.transportSign {D : ℝ → U → T} {JT : T →ₗ[ℝ] T}
    (hD : IsLinearMap ℝ fun u : U0 => D 1 u) (hJ : ∀ u ∈ U0, J u ∈ U0)
    (hcomm : ∀ u ∈ U0, D 1 (J u) = JT (D 1 u)) (hJT : ∀ w ∈ T0, JT w ∈ T0)
    (hJT2 : ∀ w, JT (JT w) = -w) {b c' : Border U T}
    (h : IsCarriedToComplex D J JT (U0 : Set U) T0 Q0 b)
    (hc' : c'.IsComplexFraming (D 1) J JT U0 T0 Q0) (hb : b.n + c'.m = c'.n + b.m) :
    TransportSign D (U0 : Set U) T0 Q0 b c' 1 := by
  obtain ⟨c, hc, ht⟩ := h
  have hends := (isFraming_ends_of_transportSign one_ne_zero ht).2
  obtain ⟨hl, N, r, g, h0, h1, hm, hf, hcont, hp⟩ := ht
  refine ⟨hl, N, r, g, h0, h1, hm, hf, hcont, ?_⟩
  have hidx : c.n + c'.m = c'.n + c.m := by omega
  have hs := relSign_eq_one_of_isComplexFraming hD hJ hcomm hJT hJT2 hc hc' hidx
  have hne : relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) c ≠ 0 := fun e => by
    rw [e, mul_zero] at hp
    exact zero_ne_one hp
  obtain ⟨hg, hcf, hi⟩ := isFraming_of_relSign_ne_zero hne
  obtain ⟨-, hcf', -⟩ := isFraming_of_relSign_ne_zero (hs.trans_ne one_ne_zero)
  have := relSign_mul hD hg hcf hcf' hi hidx
  rw [hs, mul_one] at this
  rw [← this]
  exact hp

/-- Two borders of one index that are carried along the same family to complex framings give one
orientation of the map at the start. -/
theorem IsCarriedToComplex.relSign_eq_one {D : ℝ → U → T} {JT : T →ₗ[ℝ] T}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u) (hJ : ∀ u ∈ U0, J u ∈ U0)
    (hcomm : ∀ u ∈ U0, D 1 (J u) = JT (D 1 u)) (hJT : ∀ w ∈ T0, JT w ∈ T0)
    (hJT2 : ∀ w, JT (JT w) = -w) {b b' : Border U T}
    (h : IsCarriedToComplex D J JT (U0 : Set U) T0 Q0 b)
    (h' : IsCarriedToComplex D J JT (U0 : Set U) T0 Q0 b') (hidx : b.n + b'.m = b'.n + b.m) :
    relSign (D 0) (U0 : Set U) T0 Q0 b b' = 1 := by
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨c', hc', hl, N, r, g, h0, h1, hm, hf, hcont, hp⟩ := h'
  have ht' : TransportSign D (U0 : Set U) T0 Q0 b' c' 1 := ⟨hl, N, r, g, h0, h1, hm, hf, hcont, hp⟩
  obtain ⟨hb, hi⟩ := isFraming_ends_of_transportSign one_ne_zero ht
  obtain ⟨hb', hi'⟩ := isFraming_ends_of_transportSign one_ne_zero ht'
  have h1' := hD 1 (right_mem_Icc.2 zero_le_one)
  have h0' := hD 0 (left_mem_Icc.2 zero_le_one)
  have hs := relSign_eq_one_of_isComplexFraming h1' hJ hcomm hJT hJT2 hc' hc (by omega)
  have hne1 : relSign (D 0) (U0 : Set U) T0 Q0 b' (g 0) ≠ 0 := fun e => by simp [e] at hp
  have hne3 : relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) c' ≠ 0 := fun e => by simp [e] at hp
  obtain ⟨-, hg0, hi0⟩ := isFraming_of_relSign_ne_zero hne1
  obtain ⟨hgN, hc'f, hiN⟩ := isFraming_of_relSign_ne_zero hne3
  obtain ⟨-, hcf, hic⟩ := isFraming_of_relSign_ne_zero (hs.trans_ne one_ne_zero)
  refine TransportSign.unique hD ⟨hl, N, r, g, h0, h1, hm, hf, hcont, ?_⟩ ht
    (relSign_ne_zero h0' hb hb' hidx) one_ne_zero
  rw [← relSign_mul h0' hb hb' hg0 hidx hi0, ← relSign_mul h1' hgN hc'f hcf hiN hic, hs, mul_one,
    mul_assoc, mul_assoc, ← mul_assoc (relSign (D 0) (U0 : Set U) T0 Q0 b' (g 0)), hp, mul_one]

end FarFloer.Taubes

end
