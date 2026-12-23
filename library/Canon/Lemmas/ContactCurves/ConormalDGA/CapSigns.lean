/-
Signs of discs when equations of capping operators are reversed.
-/
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# Reversing equations of capping operators

Let each equation of each capping operator be multiplied by a sign and let `t c` be the product of
these signs at the chord `c`.  Then the sign of a rigid disc is multiplied by `t` of its positive
chord and by `t` of each of its negative chords, whether or not some of these chords are equal.

## Main definition

* `KnotContact.EndOperator.signRows C e`: the operator `C` with the signs `e` on its equations.

## Main results

* `ContactCurves.ConormalDGA.isFraming_signRows`: signs on the equations keep a framing.
* `ContactCurves.ConormalDGA.transportSign_signRows`: signs on the equations of the first
  border multiply a transported sign by their product.
* `KnotContact.DiscProblem.HasSign.signRows`: the sign of a problem for the changed operators.
* `KnotContact.ConeDisc.HasFramedSign.signRows`, `KnotContact.exists_hasFramedSign_mul`: other
  capping operators and the signs of discs.
-/

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact SingularInstanton

section Border

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- A border does not change when its equations are renumbered along an equality. -/
theorem border_cast {m n n' : ℕ} (h : n' = n) (ψ : Fin m → T) {Q : U → Fin n → ℝ}
    {Q' : U → Fin n' → ℝ} (hQ : ∀ u i, Q' u i = Q u (Fin.cast h i)) :
    (⟨m, n', ψ, Q', 0⟩ : Border U T) = ⟨m, n, ψ, Q, 0⟩ := by
  subst h
  obtain rfl : Q' = Q := funext fun u => funext fun i => by simpa using hQ u i
  rfl

omit [AddCommGroup U] [Module ℝ U] in
/-- A property of systems of equations that survives the reversal of one equation, the sign
being changed, survives signs on all equations, the product being recorded. -/
theorem signRows_induction {n : ℕ} {P : (U → Fin n → ℝ) → ℤˣ → Prop} {Q : U → Fin n → ℝ}
    (h0 : P Q 1) (hneg : ∀ R v a, P R v → P (fun u => Function.update (R u) a (-R u a)) (-v))
    (e : Fin n → ℤˣ) : P (fun u i => ((e i : ℤ) : ℝ) * Q u i) (∏ i, e i) := by
  classical
  suffices ∀ S : Finset (Fin n),
      P (fun u i => (((if i ∈ S then e i else 1) : ℤˣ) : ℤ) * Q u i) (∏ i ∈ S, e i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    rcases Int.units_eq_one_or (e a) with hea | hea
    · rw [hea, one_mul]
      refine (congrArg (fun R => P R _) (funext fun u => funext fun i => ?_)).mp ih
      by_cases hi : i = a
      · simp [hi, ha, hea]
      · simp [hi]
    · rw [hea, neg_one_mul]
      refine (congrArg (fun R => P R _) (funext fun u => funext fun i => ?_)).mp (hneg _ _ a ih)
      by_cases hi : i = a
      · subst hi
        simp [ha, hea]
      · simp [hi]

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- Reversing an equation of a border without a matrix leaves it without one. -/
theorem negRow_zero {m n : ℕ} (ψ : Fin m → T) (R : U → Fin n → ℝ) (a : Fin n) :
    Border.negRow (⟨m, n, ψ, R, 0⟩ : Border U T) a =
      ⟨m, n, ψ, fun u => Function.update (R u) a (-R u a), 0⟩ := by
  have hM : ((0 : Matrix (Fin n) (Fin m) ℝ).updateRow a (-(0 : Matrix (Fin n) (Fin m) ℝ) a)) =
      0 := by
    ext i j
    by_cases hi : i = a <;> simp [hi]
  exact congrArg (fun M => (⟨m, n, ψ, fun u => Function.update (R u) a (-R u a), M⟩ : Border U T))
    hM

variable {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}

/-- Signs on the equations of a framing without a matrix give a framing. -/
theorem isFraming_signRows {E : U → T} (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) {m n : ℕ}
    {ψ : Fin m → T} {Q : U → Fin n → ℝ}
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) E U0 T0 Q0) (e : Fin n → ℤˣ) :
    Border.IsFraming (⟨m, n, ψ, fun u i => ((e i : ℤ) : ℝ) * Q u i, 0⟩ : Border U T) E U0 T0 Q0 :=
  signRows_induction
    (P := fun R _ => Border.IsFraming (⟨m, n, ψ, R, 0⟩ : Border U T) E U0 T0 Q0) h
    (fun R _ a hR => negRow_zero ψ R a ▸ hR.negRow hQ a) e

/-- Signs on the equations of the first of two borders without a matrix multiply the transported
sign by their product. -/
theorem transportSign_signRows (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (hT0 : (0 : T) ∈ T0)
    (hsub : ∀ a ∈ T0, ∀ b ∈ T0, a - b ∈ T0) {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ}
    {f : Border U T} {s : ℤ} (h : TransportSign D U0 T0 Q0 ⟨m, n, ψ, Q, 0⟩ f s)
    (e : Fin n → ℤˣ) :
    TransportSign D U0 T0 Q0 ⟨m, n, ψ, fun u i => ((e i : ℤ) : ℝ) * Q u i, 0⟩ f
      (s * ((∏ i, e i : ℤˣ) : ℤ)) :=
  signRows_induction
    (P := fun R v => TransportSign D U0 T0 Q0 ⟨m, n, ψ, R, 0⟩ f (s * ((v : ℤˣ) : ℤ)))
    (by simpa using h)
    (fun R v a hR => by simpa [mul_neg] using negRow_zero ψ R a ▸ hR.negRow_left hQ hT0 hsub a) e

/-- The same for a list of equations, each with its sign. -/
theorem transportSign_signList (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (hT0 : (0 : T) ∈ T0)
    (hsub : ∀ a ∈ T0, ∀ b ∈ T0, a - b ∈ T0) {m : ℕ} {ψ : Fin m → T} (P : List (ℤˣ × (U → ℝ)))
    {L L' : List (U → ℝ)} (hL : L = P.map Prod.snd)
    (hL' : L' = P.map fun p u => ((p.1 : ℤ) : ℝ) * p.2 u) (Φ : U → U) {f : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 ⟨m, L.length, ψ, fun u i => L.get i (Φ u), 0⟩ f s) :
    TransportSign D U0 T0 Q0 ⟨m, L'.length, ψ, fun u i => L'.get i (Φ u), 0⟩ f
      (s * ((P.map Prod.fst).prod : ℤˣ)) := by
  subst hL hL'
  rw [border_cast (List.length_map ..) ψ (Q := fun u i => (P.get i).2 (Φ u))
    fun u i => by simp] at h
  rw [border_cast (List.length_map ..) ψ (Q := fun u i =>
    (((P.get i).1 : ℤ) : ℝ) * (P.get i).2 (Φ u)) fun u i => by simp,
    show (P.map Prod.fst).prod = ∏ i, (P.get i).1 by
      rw [← List.prod_ofFn]
      exact congrArg List.prod ((List.ofFn_getElem_eq_map P Prod.fst).symm)]
  exact transportSign_signRows hQ hT0 hsub h _

end Border

end ContactCurves.ConormalDGA

namespace KnotContact

open ContactCurves.ConormalDGA SingularInstanton

/-- An operator with one end with signs on its equations. -/
def EndOperator.signRows (C : EndOperator) (e : Fin C.index → ℤˣ) : EndOperator :=
  ⟨C.frame, C.potential, C.index, fun i ξ => ((e i : ℤ) : ℝ) * C.forms i ξ⟩

/-- Signs on the equations of the operators at infinity and at the punctures multiply the sign of a
problem. -/
theorem DiscProblem.HasSign.signRows {P : DiscProblem} {top : EndOperator}
    {C : Fin P.arity → EndOperator} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {s : ℤˣ}
    (h : P.HasSign top C Q s) (e : Fin top.index → ℤˣ) (f : ∀ j, Fin (C j).index → ℤˣ) :
    P.HasSign (top.signRows e) (fun j => (C j).signRows (f j)) Q
      (s * (∏ i, e i) * ∏ j, ∏ i, f j i) := by
  obtain ⟨ε₀, hε, hall⟩ := h
  refine ⟨ε₀, hε, fun ε hε' => ⟨(hall ε hε').1, fun Φ hΦ => ?_⟩⟩
  have hT := (hall ε hε').2 Φ hΦ
  let L : List (ℤˣ × ((ℂ → Vec) → ℝ)) :=
    (List.ofFn fun k => ((1 : ℤˣ), Q k)) ++
      (List.ofFn fun j => List.ofFn fun l => (f j l, fun ξ : ℂ → Vec =>
        (C j).forms l fun ζ => ξ (insertedPoint (P.puncture j) ε ζ))).flatten
  have hL : P.cappedForms C Q ε = L.map Prod.snd := by
    simp [L, cappedForms, List.map_flatten, List.map_ofFn, Function.comp_def]
  have hL' : P.cappedForms (fun j => (C j).signRows (f j)) Q ε =
      L.map fun p u => ((p.1 : ℤ) : ℝ) * p.2 u := by
    simp [L, cappedForms, List.map_flatten, List.map_ofFn, Function.comp_def, EndOperator.signRows,
      EndOperator.forms, EndOperator.index]
  have hP1 : (L.map Prod.fst).prod = ∏ j, ∏ i, f j i := by
    simp only [L, List.map_append, List.map_flatten, List.map_ofFn, Function.comp_def,
      List.prod_append, List.prod_flatten, List.prod_ofFn, Finset.prod_const_one, one_mul]
  dsimp only at hT ⊢
  obtain ⟨⟨E, hE, -⟩, G, hG⟩ := hT.1 0 ⟨le_rfl, zero_le_one⟩
  change TransportSign _ (discSections _ top.frame P.radial) _ _ _ _ _
  rw [← hE, ← hG] at hT ⊢
  have hneg : ∀ q ∈ discForms (Fin.elim0 : Fin 0 → ℝ), (fun u => -q u) ∈
      discForms (Fin.elim0 : Fin 0 → ℝ) := fun q hq => Submodule.neg_mem _ hq
  have hsub : ∀ a ∈ (G : Set (ℂ → Vec)), ∀ b ∈ (G : Set (ℂ → Vec)), a - b ∈ (G : Set (ℂ → Vec)) :=
    fun a ha b hb => G.sub_mem ha hb
  have h1 := (transportSign_signList hneg G.zero_mem hsub L hL hL' _ hT).reverse
    fun t ht => (hT.1 t ht).isLinearMap
  have h2 := (transportSign_signRows hneg G.zero_mem hsub h1 e).reverse
    fun t ht => (hT.1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).isLinearMap
  simp only [hP1, sub_sub_cancel] at h2
  rw [mul_right_comm, Units.val_mul, Units.val_mul]
  exact h2

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- Signs on the equations of the capping operators multiply the sign of a disc. -/
theorem ConeDisc.HasFramedSign.signRows {D : ConeDisc K J}
    {E E' : ∀ c : ReebChord K, FramedCapping J c} {σ : ℤˣ} (h : D.HasFramedSign E σ)
    (τ : ∀ c : ReebChord K, Fin (c.degree + 2) → ℤˣ)
    (hE : ∀ c, (E' c).toEndOperator = (E c).toEndOperator.signRows (τ c)) :
    D.HasFramedSign E' (σ * (∏ i, τ D.positive i) * ∏ j, ∏ i, τ (D.negative j) i) := by
  refine ⟨h.1, fun Q hQ => ?_⟩
  rw [hE, funext fun j => hE (D.negative j)]
  exact (h.2 Q hQ).signRows (τ D.positive) fun j => τ (D.negative j)

/-- **Other capping operators**, which multiply the sign of each disc by those of its chords. -/
theorem exists_hasFramedSign_mul (cap : ∀ c : ReebChord K, FramedCapping J c)
    (t : ReebChord K → ℤˣ) : ∃ cap' : ∀ c : ReebChord K, FramedCapping J c,
      ∀ (D : ConeDisc K J) (σ : ℤˣ), D.HasFramedSign cap σ →
        D.HasFramedSign cap' (σ * t D.positive * ∏ j, t (D.negative j)) := by
  let τ : ∀ c : ReebChord K, Fin (c.degree + 2) → ℤˣ := fun c => Function.update 1 0 (t c)
  have hτ (c) : ∏ i, τ c i = t c := by simp [τ, Finset.prod_update_of_mem]
  refine ⟨fun c => { cap c with
    forms := fun i ξ => ((τ c i : ℤ) : ℝ) * (cap c).forms i ξ
    isFraming := isFraming_signRows (fun q hq => Submodule.neg_mem _ hq) (cap c).isFraming (τ c) },
    fun D σ h => ?_⟩
  simpa only [hτ] using h.signRows τ fun c => rfl

end KnotContact

end
