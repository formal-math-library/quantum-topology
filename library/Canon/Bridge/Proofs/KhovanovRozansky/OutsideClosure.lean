import Canon.Bridge.Proofs.KhovanovRozansky.ExchangeAlgebra
import Canon.Lemmas.KhovanovRozansky.InsideEquivalence

/-!
# Maps linear over the outside of a disc

Maps linear over the outside of a matching, and homogeneous ones, form a vector space; composing
one with an exchange at a crossing inside gives another, with parity and degrees added.

## Main results

* `Canon.Bridge.KhovanovRozansky.isOutsideLinear_exchange_comp`,
  `Canon.Bridge.KhovanovRozansky.isOutsideLinear_comp_exchange`: composites with exchanges inside.
* `Canon.Bridge.KhovanovRozansky.hasTridegree_replaceGen`: the degrees of an exchange.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking DiscMatching)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genDeg)
open MatrixFactorization (paritySign)

variable {n : ℕ}

theorem genParity_cast {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (a : FactorGen n k) :
    genParity n k' (e ▸ a) = genParity n k a := by
  subst e
  rfl

theorem genHeight_cast {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (a : FactorGen n k) :
    genHeight n k' (e ▸ a) = genHeight n k a := by
  subst e
  rfl

section Degrees

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)

open Classical in
theorem sum_choices_update {A : Type*} [AddCommGroup A] (F : ∀ s, FactorGen n (m.kind s) → A)
    (γ : m.Index n) (r : m.Position) (g : FactorGen n (m.kind r)) :
    ∑ s, F s (Function.update γ r g s) = (∑ s, F s (γ s)) - F r (γ r) + F r g := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase (f := fun s => F s (γ s)) _ (Finset.mem_univ r), Function.update_self,
    Finset.sum_congr (g := fun s => F s (γ s)) rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]]
  abel

/-- An exchange changes the three degrees by those of its two basis elements. -/
theorem hasTridegree_replaceGen {v : m.Chain n} {ε : ZMod 2} {i j : ℤ}
    (hv : m.HasTridegree n ε i j v) (r : m.Position) (a b : FactorGen n (m.kind r)) :
    m.HasTridegree n (ε + (genParity n (m.kind r) b - genParity n (m.kind r) a))
      (i + (genHeight n (m.kind r) b - genHeight n (m.kind r) a))
      (j + (genDeg n (m.kind r) b - genDeg n (m.kind r) a)) (m.replaceGen n r a b v) := by
  classical
  intro γ e he
  rw [replaceGen_apply'] at he
  by_cases hγ : γ r = b
  · rw [if_pos hγ] at he
    have he' : e ∈ (v (Function.update γ r a)).support := Finsupp.support_smul he
    obtain ⟨h₁, h₂, h₃⟩ := hv _ e he'
    obtain ⟨d₁, d₂, d₃⟩ := m.degrees_indexEquiv n γ
    obtain ⟨e₁, e₂, e₃⟩ := m.degrees_indexEquiv n (Function.update γ r a)
    have k₁ := e₁.symm.trans h₁
    have k₂ := e₂.symm.trans h₂
    have k₃ := (congrArg (· + 2 * _) e₃).symm.trans h₃
    rw [sum_choices_update m (fun s => genParity n (m.kind s)), hγ] at k₁
    rw [sum_choices_update m (fun s => genHeight n (m.kind s)), hγ] at k₂
    rw [sum_choices_update m (fun s => genDeg n (m.kind s)), hγ] at k₃
    refine ⟨d₁.trans ?_, d₂.trans ?_, (congrArg (· + 2 * _) d₃).trans ?_⟩
    · rw [← k₁]; abel
    · rw [← k₂]; abel
    · rw [← k₃]; abel
  · rw [if_neg hγ] at he
    simp at he

theorem hasTridegree_zero (ε : ZMod 2) (i j : ℤ) : m.HasTridegree n ε i j 0 := by
  intro γ a ha
  simp at ha

variable {m}

theorem hasTridegree_add {v w : m.Chain n} {ε : ZMod 2} {i j : ℤ}
    (hv : m.HasTridegree n ε i j v) (hw : m.HasTridegree n ε i j w) :
    m.HasTridegree n ε i j (v + w) := by
  intro γ a ha
  rw [MvPolynomial.mem_support_iff, Finsupp.add_apply, MvPolynomial.coeff_add] at ha
  by_cases h : (v γ).coeff a = 0
  · rw [h, zero_add] at ha
    exact hw γ a (MvPolynomial.mem_support_iff.2 ha)
  · exact hv γ a (MvPolynomial.mem_support_iff.2 h)

theorem hasTridegree_zsmul {v : m.Chain n} {ε : ZMod 2} {i j : ℤ}
    (hv : m.HasTridegree n ε i j v) (k : ℤ) : m.HasTridegree n ε i j (k • v) := by
  intro γ a ha
  rw [Finsupp.smul_apply] at ha
  exact hv γ a (Finsupp.support_smul ha)

end Degrees

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {p : ZMod 2} {h q : ℤ}
  {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

theorem isOutsideLinear_zero : L.IsOutsideLinear n p h 0 := by
  refine ⟨fun x x' _ v => ?_, fun r r' _ e a b v => ?_⟩ <;> simp

theorem isOutsideLinear_add (hf : L.IsOutsideLinear n p h f) (hg : L.IsOutsideLinear n p h g) :
    L.IsOutsideLinear n p h (f + g) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, hf.1 x x' hx, hg.1 x x' hx, smul_add]
  · rw [LinearMap.add_apply, LinearMap.add_apply, hf.2 r r' hr e, hg.2 r r' hr e, map_add,
      smul_add]

theorem isOutsideLinear_zsmul (hf : L.IsOutsideLinear n p h f) (k : ℤ) :
    L.IsOutsideLinear n p h (k • f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.1 x x' hx, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2 r r' hr e, map_zsmul, smul_comm]

theorem isOutsideLinear_sum {κ : Type*} (s : Finset κ)
    {F : κ → L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hF : ∀ k ∈ s, L.IsOutsideLinear n p h (F k)) : L.IsOutsideLinear n p h (∑ k ∈ s, F k) :=
  Finset.sum_induction F (L.IsOutsideLinear n p h) (fun _ _ => isOutsideLinear_add)
    isOutsideLinear_zero hF

theorem isHomogeneous_zero : L.IsHomogeneous n p h q 0 :=
  fun _ _ _ _ _ => hasTridegree_zero _ _ _ _

theorem isHomogeneous_add (hf : L.IsHomogeneous n p h q f) (hg : L.IsHomogeneous n p h q g) :
    L.IsHomogeneous n p h q (f + g) :=
  fun ε i j v hv => hasTridegree_add (hf ε i j v hv) (hg ε i j v hv)

theorem isHomogeneous_zsmul (hf : L.IsHomogeneous n p h q f) (k : ℤ) :
    L.IsHomogeneous n p h q (k • f) :=
  fun ε i j v hv => hasTridegree_zsmul (hf ε i j v hv) k

theorem isHomogeneous_sum {κ : Type*} (s : Finset κ)
    {F : κ → L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hF : ∀ k ∈ s, L.IsHomogeneous n p h q (F k)) : L.IsHomogeneous n p h q (∑ k ∈ s, F k) :=
  Finset.sum_induction F (L.IsHomogeneous n p h q) (fun _ _ => isHomogeneous_add)
    isHomogeneous_zero hF

/-- The signs of two composed maps multiply. -/
theorem outsideSign_add (p P : ZMod 2) (h Δ : ℤ) :
    paritySign (p * P) * (h * Δ).negOnePow * paritySign (P + (Δ : ZMod 2)) =
      paritySign ((p + 1) * P) * ((h + 1) * Δ).negOnePow := by
  rw [negOnePow_eq_paritySign, negOnePow_eq_paritySign, ← paritySign_mul, ← paritySign_mul,
    ← paritySign_mul]
  push_cast
  ring_nf

/-- A map linear over the outside followed by an exchange at a factor inside. -/
theorem isOutsideLinear_exchange_comp (hf : L.IsOutsideLinear n p h f) {r₀ : L.marking'.Position}
    (h0 : L.positions.symm r₀ = none) (u w : FactorGen n (L.marking'.kind r₀))
    (hP : genParity n (L.marking'.kind r₀) u + genParity n (L.marking'.kind r₀) w = 1)
    (hW : (genHeight n (L.marking'.kind r₀) u : ZMod 2) +
      (genHeight n (L.marking'.kind r₀) w : ZMod 2) = 1) :
    L.IsOutsideLinear n (p + 1) (h + 1)
      ((L.marking'.replaceGen n r₀ u w).restrictScalars ℚ ∘ₗ f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hf.1 x x' hx, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, map_smul]
  · have hne : r₀ ≠ r' := by
      rintro rfl
      rw [(PEquiv.mem_iff_mem _).2 hr] at h0
      exact Option.some_ne_none _ h0
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf.2 r r' hr e a b v,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_zsmul,
      replaceGen_replaceGen_comm _ n hne, hP, hW, one_mul, one_mul, smul_smul,
      genParity_cast, genParity_cast, genHeight_cast, genHeight_cast]
    refine congrArg (· • _) ?_
    rw [← outsideSign_add, Int.cast_sub, CharTwo.sub_eq_add (R := ZMod 2),
      add_comm (genHeight n (L.marking.kind r) b : ZMod 2)]

/-- An exchange at a factor inside followed by a map linear over the outside. -/
theorem isOutsideLinear_comp_exchange (hf : L.IsOutsideLinear n p h f) {r₀ : L.marking.Position}
    (h0 : L.positions r₀ = none) (u w : FactorGen n (L.marking.kind r₀))
    (hP : genParity n (L.marking.kind r₀) u + genParity n (L.marking.kind r₀) w = 1)
    (hW : (genHeight n (L.marking.kind r₀) u : ZMod 2) +
      (genHeight n (L.marking.kind r₀) w : ZMod 2) = 1) :
    L.IsOutsideLinear n (p + 1) (h + 1)
      (f ∘ₗ (L.marking.replaceGen n r₀ u w).restrictScalars ℚ) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, map_smul, hf.1 x x' hx]
  · have hne : r₀ ≠ r := by
      rintro rfl
      rw [hr] at h0
      exact Option.some_ne_none _ h0
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, replaceGen_replaceGen_comm _ n hne, hP, hW, one_mul,
      one_mul, map_zsmul, hf.2 r r' hr e a b, smul_smul]
    refine congrArg (· • _) ?_
    rw [mul_comm, ← outsideSign_add, Int.cast_sub, CharTwo.sub_eq_add (R := ZMod 2),
      add_comm (genHeight n (L.marking.kind r) b : ZMod 2)]

end Canon.Bridge.KhovanovRozansky
