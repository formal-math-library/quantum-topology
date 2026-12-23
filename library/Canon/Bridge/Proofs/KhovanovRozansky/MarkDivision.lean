import Canon.Bridge.Proofs.KhovanovRozansky.FactorMap
import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.KhovanovRozansky.EndPower
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Dividing the chains of a marked diagram by powers of marks

On the complex of a marked link diagram the power `xⁿ` of a mark inside a disc is null homotopic, by
a homotopy inside the disc.  So the identity is homotopic to a map that is linear over the outside
and takes all multiples of these powers to zero.

## Main results

* `Canon.Bridge.KhovanovRozansky.exists_reduction`: the map that takes the multiples to zero.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking DiscMatching)
open MvPolynomial

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {n : ℕ}

/-- Dividing the coefficients of a chain by the power `xⁿ` of a mark, without remainder. -/
def divPow (x : m.MarkVar) : m.Chain n →ₗ[ℚ] m.Chain n :=
  Finsupp.mapRange.linearMap
    { toFun := fun p => p.divMonomial (Finsupp.single x n)
      map_add' := fun p q => add_divMonomial p q _
      map_smul' := fun c p => by ext; simp }

/-- The coefficients of the quotient. -/
theorem divPow_apply (x : m.MarkVar) (v : m.Chain n) (γ : m.Index n) :
    divPow x v γ = (v γ).divMonomial (Finsupp.single x n) :=
  rfl

/-- Dividing a multiple of the power. -/
theorem divPow_pow_smul (x : m.MarkVar) (v : m.Chain n) :
    divPow x ((MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v) = v := by
  refine Finsupp.ext fun γ => ?_
  rw [divPow_apply, Finsupp.smul_apply, smul_eq_mul, X_pow_eq_monomial, divMonomial_monomial_mul]

/-- The division commutes with the other marks. -/
theorem divPow_X_smul {x y : m.MarkVar} (hxy : y ≠ x) (v : m.Chain n) :
    divPow x ((MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • divPow x v := by
  classical
  refine Finsupp.ext fun γ => MvPolynomial.ext _ _ fun e => ?_
  have h0 : (Finsupp.single x n : m.MarkVar →₀ ℕ) y = 0 := Finsupp.single_eq_of_ne hxy
  rw [divPow_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    coeff_divMonomial, coeff_X_mul', coeff_X_mul', divPow_apply, coeff_divMonomial]
  by_cases hy : y ∈ e.support
  · rw [if_pos hy, if_pos (by
      rw [Finsupp.mem_support_iff] at hy ⊢
      rwa [Finsupp.add_apply, h0, zero_add]), add_tsub_assoc_of_le]
    exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hy))
  · rw [if_neg hy, if_neg (by
      rw [Finsupp.mem_support_iff, not_not] at hy ⊢
      rwa [Finsupp.add_apply, h0, zero_add])]

/-- The division commutes with the changes of basis elements. -/
theorem divPow_replaceGen (x : m.MarkVar) (r : m.Position) (a b : FactorGen n (m.kind r))
    (v : m.Chain n) : divPow x (m.replaceGen n r a b v) = m.replaceGen n r a b (divPow x v) := by
  classical
  refine Finsupp.ext fun γ => ?_
  rw [divPow_apply, replaceGen_apply', replaceGen_apply']
  split_ifs
  · exact map_zsmul (⟨⟨fun p => p.divMonomial _, zero_divMonomial _⟩, fun p q =>
      add_divMonomial p q _⟩ : MvPolynomial m.MarkVar ℚ →+ MvPolynomial m.MarkVar ℚ) _ _
  · exact zero_divMonomial _

/-- The division lowers the internal degree by that of the power. -/
theorem hasTridegree_divPow (x : m.MarkVar) {v : m.Chain n} {ε : ZMod 2} {i j : ℤ}
    (hv : m.HasTridegree n ε i j v) : m.HasTridegree n ε i (j - 2 * n) (divPow x v) := by
  intro γ a ha
  rw [mem_support_iff, divPow_apply, coeff_divMonomial, ← mem_support_iff] at ha
  obtain ⟨h₁, h₂, h₃⟩ := hv γ _ ha
  refine ⟨h₁, h₂, ?_⟩
  rw [map_add, Finsupp.degree_single] at h₃
  push_cast at h₃
  linarith

/-- A matching of a marked diagram with itself that keeps some factors and marks, among them the
marks at the ends of these factors. -/
structure IsKept (m : LinkMarking X) (P : m.Position ≃. m.Position)
    (M : m.MarkVar ≃. m.MarkVar) : Prop where
  position_eq : ∀ r r', r' ∈ P r → r' = r
  mark_eq : ∀ x x', x' ∈ M x → x' = x
  mem_of_ends : ∀ r, P r ≠ none → ∀ x ∈ m.ends r, x ∈ M x

variable {P : m.Position ≃. m.Position} {M : m.MarkVar ≃. m.MarkVar}

/-- A matched mark is matched with itself. -/
theorem IsKept.mem_of_ne_none (h : IsKept m P M) {x : m.MarkVar} (hx : M x ≠ none) : x ∈ M x := by
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hx
  exact h.mark_eq x x' hx' ▸ hx'

/-- The pairs of a matching that keeps factors and marks pass through the diagram. -/
theorem passesThrough_of_eq (hP : ∀ r r', r' ∈ P r → r' = r) (hM : ∀ x x', x' ∈ M x → x' = x) :
    DiscMatching.PassesThrough P M P M P M :=
  ⟨fun x x'' hx => ⟨x, hM x x'' hx ▸ hx, hx⟩, fun r r'' hr => ⟨r, hP r r'' hr ▸ hr, hr, rfl⟩⟩

/-- The pairs of such a matching pass through the diagram. -/
theorem IsKept.passesThrough (h : IsKept m P M) : DiscMatching.PassesThrough P M P M P M :=
  passesThrough_of_eq h.position_eq h.mark_eq

/-- A map of parity `1` that is linear over the outside anticommutes with the part of the
differential at a factor outside. -/
theorem factorMap_dEntry_comm (hk : IsKept m P M) {K : m.Chain n →ₗ[ℚ] m.Chain n}
    (hK : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0 K) {r : m.Position}
    (hr : P r ≠ none) (v : m.Chain n) :
    K (factorMap m n r (m.dEntry n r) v) = -factorMap m n r (m.dEntry n r) (K v) := by
  have hr' : r ∈ P r := by
    obtain ⟨r', h⟩ := Option.ne_none_iff_exists'.1 hr
    exact hk.position_eq r r' h ▸ h
  simp only [factorMap_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [m.map_dEntry_smul n (fun x hx w => hK.1 x x (hk.mem_of_ends r hr x hx) w)]
  by_cases h : m.dEntry n r b a = 0
  · simp [h]
  have e : K (m.replaceGen n r a b v) = -m.replaceGen n r a b (K v) := by
    refine (hK.2 r r hr' rfl a b v).trans ?_
    rw [one_mul, zero_mul, Int.negOnePow_zero, (dEntry_ne_zero m n r b a h).1]
    exact neg_one_zsmul _
  rw [e, smul_neg]

/-- The anticommutator of a map with the differential of the factorizations. -/
def anticommutator (K : m.Chain n →ₗ[ℚ] m.Chain n) : m.Chain n →ₗ[ℚ] m.Chain n :=
  (m.factorDifferential n).restrictScalars ℚ ∘ₗ K +
    K ∘ₗ (m.factorDifferential n).restrictScalars ℚ

/-- The value of the anticommutator. -/
theorem anticommutator_apply (K : m.Chain n →ₗ[ℚ] m.Chain n) (v : m.Chain n) :
    anticommutator K v = m.factorDifferential n (K v) + K (m.factorDifferential n v) :=
  rfl

/-- The anticommutator with a map of the degrees of a homotopy keeps all degrees. -/
theorem hasTridegree_anticommutator {K : m.Chain n →ₗ[ℚ] m.Chain n}
    (hK : ∀ ε i j v, m.HasTridegree n ε i j v → m.HasTridegree n (ε + 1) i (j - (n + 1)) (K v))
    {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (hv : m.HasTridegree n ε i j v) :
    m.HasTridegree n ε i j (anticommutator K v) := by
  have h₁ := (hK ε i j v hv).factorDifferential
  have h₂ := hK _ _ _ _ hv.factorDifferential
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h₁ h₂
  rw [sub_add_cancel] at h₁
  rw [add_sub_cancel_right] at h₂
  exact hasTridegree_add h₁ h₂

/-- The anticommutator of the differential with a map linear over the outside is linear over the
outside. -/
theorem isOutsideLinear_anticommutator (hk : IsKept m P M) {K : m.Chain n →ₗ[ℚ] m.Chain n}
    (hK : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0 K) :
    DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 (anticommutator K) := by
  classical
  have e : anticommutator K =
      ∑ r ∈ Finset.univ.filter (fun r => P r = none),
        ((factorMap m n r (m.dEntry n r)).restrictScalars ℚ ∘ₗ K +
          K ∘ₗ (factorMap m n r (m.dEntry n r)).restrictScalars ℚ) := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply, Finset.sum_filter]
    simp only [anticommutator_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, factorDifferential_eq_sum, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rfl
    · rw [factorMap_dEntry_comm hk hK h, add_neg_cancel]
  rw [e]
  refine isOutsideLinear_sum (L := ⟨m, m, P, M⟩) _ fun r hr => ?_
  have hD := isOutsideLinear_factorMap hk.position_eq hk.mark_eq (Finset.mem_filter.1 hr).2
    (m.dEntry_parity_height n)
  have h₁ := DiscMatching.isOutsideLinear_comp hk.passesThrough hK hD
  have h₂ := DiscMatching.isOutsideLinear_comp hk.passesThrough hD hK
  exact isOutsideLinear_add (L := ⟨m, m, P, M⟩) h₁ h₂

/-- The power `xⁿ` of a mark inside is null homotopic, by a homotopy inside. -/
theorem exists_homotopy_pow (hk : IsKept m P M) {x : m.MarkVar} (hx : M x = none) :
    ∃ H : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n,
      DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0 (H.restrictScalars ℚ) ∧
      (∀ ε i j v, m.HasTridegree n ε i j v → m.HasTridegree n (ε + 1) i (j + (n - 1)) (H v)) ∧
      ∀ v, m.factorDifferential n (H v) + H (m.factorDifferential n v) =
        (MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v := by
  obtain ⟨r, hr⟩ := m.exists_mem_ends x
  have hr0 : P r = none := by
    by_contra h
    have := hk.mem_of_ends r h x hr
    rw [hx] at this
    cases this
  obtain ⟨A, hp, hd, hA⟩ := m.exists_anticommutator_eq_pow n hr
  refine ⟨factorMap m n r A, isOutsideLinear_factorMap hk.position_eq hk.mark_eq hr0 hp,
    fun ε i j v hv => hasTridegree_factorMap hp hd hv, fun v => ?_⟩
  rw [factorDifferential_factorMap_add m n r hp]
  simp only [hA]
  exact factorMap_scalar m n r _ v

/-- The identity is linear over the outside. -/
theorem isOutsideLinear_id (hk : IsKept m P M) :
    DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 LinearMap.id := by
  refine ⟨fun y y' hy v => ?_, fun r r' hr e a b v => ?_⟩
  · obtain rfl := hk.mark_eq y y' hy
    rfl
  · obtain rfl := hk.position_eq r r' hr
    rw [zero_mul, zero_mul, Int.negOnePow_zero]
    exact (one_zsmul _).symm

/-- Dividing by the power of a mark inside is linear over the outside. -/
theorem isOutsideLinear_divPow (hk : IsKept m P M) {x : m.MarkVar} (hx : M x = none) :
    DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 (divPow x) := by
  refine ⟨fun y y' hy v => ?_, fun r r' hr e a b v => ?_⟩
  · obtain rfl := hk.mark_eq y y' hy
    refine divPow_X_smul ?_ v
    rintro rfl
    rw [hx] at hy
    cases hy
  · obtain rfl := hk.position_eq r r' hr
    rw [zero_mul, zero_mul, Int.negOnePow_zero]
    exact (divPow_replaceGen x r' a b v).trans (one_zsmul _).symm

/-- There is a homotopy inside between the identity and a map that takes the multiples of the powers
`xⁿ` of some marks inside to zero. -/
theorem exists_reduction (hk : IsKept m P M) (S : Finset m.MarkVar) (hS : ∀ x ∈ S, M x = none) :
    ∃ K : m.Chain n →ₗ[ℚ] m.Chain n,
      DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0 K ∧
      DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0 (-(n + 1 : ℤ)) K ∧
      (∀ y ∉ S, ∀ v, K ((MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • v) =
        (MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • K v) ∧
      ∀ x ∈ S, ∀ v, anticommutator K ((MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v) =
        (MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, isOutsideLinear_zero (L := ⟨m, m, P, M⟩), isHomogeneous_zero (L := ⟨m, m, P, M⟩),
      fun _ _ _ => by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert x S hxS ih =>
    obtain ⟨K, hK₁, hK₂, hK₃, hK₄⟩ := ih fun y hy => hS y (Finset.mem_insert_of_mem hy)
    obtain ⟨H, hH₁, hH₂, hH₃⟩ := exists_homotopy_pow (n := n) hk (hS x (Finset.mem_insert_self x S))
    let J : m.Chain n →ₗ[ℚ] m.Chain n := H.restrictScalars ℚ ∘ₗ divPow x
    have hJ₁ : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 1 0 J := by
      have h := DiscMatching.isOutsideLinear_comp hk.passesThrough
        (isOutsideLinear_divPow (n := n) hk (hS x (Finset.mem_insert_self x S))) hH₁
      rwa [zero_add, zero_add] at h
    have hJ₂ : ∀ ε i j v, m.HasTridegree n ε i j v →
        m.HasTridegree n (ε + 1) i (j - (n + 1)) (J v) := fun ε i j v hv => by
      have h := hH₂ _ _ _ _ (hasTridegree_divPow x hv)
      rwa [show j - 2 * (n : ℤ) + (n - 1) = j - (n + 1) by ring] at h
    have hJ₃ : ∀ y ≠ x, ∀ v, J ((MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • v) =
        (MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • J v := fun y hy v =>
      (congrArg H (divPow_X_smul hy v)).trans (map_smul H _ _)
    have hJ₄ : ∀ v, anticommutator J ((MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v) =
        (MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v := fun v => by
      show m.factorDifferential n (H (divPow x _)) + H (divPow x (m.factorDifferential n _)) = _
      rw [LinearMap.map_smul (m.factorDifferential n), divPow_pow_smul, divPow_pow_smul, hH₃]
    have hd : ∀ v, m.factorDifferential n (anticommutator J v) =
        anticommutator J (m.factorDifferential n v) := fun v => by
      rw [anticommutator_apply, anticommutator_apply, map_add,
        m.factorDifferential_factorDifferential, m.factorDifferential_factorDifferential, map_zero,
        zero_add, add_zero]
    let e : m.Chain n →ₗ[ℚ] m.Chain n := LinearMap.id + -anticommutator J
    have he : ∀ v, e v = v - anticommutator J v := fun v => (sub_eq_add_neg _ _).symm
    have he₃ : ∀ y ≠ x, ∀ v, e ((MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • v) =
        (MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) • e v := fun y hy v => by
      rw [he, he, anticommutator_apply, anticommutator_apply, hJ₃ y hy,
        LinearMap.map_smul (m.factorDifferential n), LinearMap.map_smul (m.factorDifferential n),
        hJ₃ y hy, smul_sub, smul_add]
    have hK' : ∀ v, anticommutator (J + K ∘ₗ e) v = anticommutator J v + anticommutator K (e v) :=
      fun v => by
        have h : e (m.factorDifferential n v) = m.factorDifferential n (e v) := by
          rw [he, he, map_sub, hd]
        simp only [anticommutator_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add, h]
        abel
    refine ⟨J + K ∘ₗ e, ?_, ?_, fun y hy v => ?_, fun y hy v => ?_⟩
    · have h : DiscMatching.IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 e :=
        DiscMatching.isOutsideLinear_add (isOutsideLinear_id (n := n) hk)
          (DiscMatching.isOutsideLinear_neg (isOutsideLinear_anticommutator hk hJ₁))
      have h' := DiscMatching.isOutsideLinear_comp hk.passesThrough h hK₁
      rw [zero_add, zero_add] at h'
      exact DiscMatching.isOutsideLinear_add hJ₁ h'
    · have h : DiscMatching.IsHomogeneous (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 e := by
        intro ε i j v hv
        rw [add_zero, add_zero, add_zero]
        have h := hasTridegree_zsmul (hasTridegree_anticommutator hJ₂ hv) (-1)
        rw [neg_one_zsmul] at h
        exact hasTridegree_add hv h
      have h' := DiscMatching.isHomogeneous_comp (P'' := P) (M'' := M) h hK₂
      rw [zero_add, zero_add, zero_add] at h'
      refine DiscMatching.isHomogeneous_add (fun ε i j v hv => ?_) h'
      rw [add_zero, ← sub_eq_add_neg]
      exact hJ₂ ε i j v hv
    · obtain ⟨hx, hyS⟩ := not_or.1 (fun h => hy (Finset.mem_insert.2 h))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hJ₃ y hx, he₃ y hx, hK₃ y hyS, smul_add]
    · rw [hK']
      by_cases hyx : y = x
      · subst hyx
        rw [he, hJ₄, sub_self, map_zero, add_zero]
      · have hyS : y ∈ S := (Finset.mem_insert.1 hy).resolve_left hyx
        have h : ∀ (k : ℕ) v, e ((MvPolynomial.X y ^ k : MvPolynomial m.MarkVar ℚ) • v) =
            (MvPolynomial.X y ^ k : MvPolynomial m.MarkVar ℚ) • e v := by
          intro k
          induction k with
          | zero => intro v; rw [pow_zero, one_smul, one_smul]
          | succ k ih => intro v; rw [pow_succ, mul_smul, mul_smul, ih, he₃ y hyx]
        rw [h, hK₄ y hyS, ← h, he, add_sub_cancel]

end Canon.Bridge.KhovanovRozansky

end
