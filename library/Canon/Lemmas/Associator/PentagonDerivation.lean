import Canon.Lemmas.Associator.Infinitesimal
import Canon.Lemmas.ChordDiagram.Horizontal

/-!
# The derivation of horizontal chord diagrams of an infinitesimal symmetry

An infinitesimal symmetry `ψ` of the associator relations gives a derivation of the algebra of
horizontal chord diagrams on four strands that sends `t₂₃` to `0` and is inner on every pair of
elements related by a defining relation: it is the infinitesimal action on the braid relations
under which the pentagon relation is carried along.

## Main statements

* `ChordDiagram.HorizontalAlgebra.exists_derivation`: derivations with prescribed values at the
  chords.
* `Associator.IsInfinitesimalSymmetry.exists_pentagon_derivation`: the derivation of `ψ`, with
  the values used at the five factors of the pentagon relation.
-/

attribute [local instance] LieRing.ofAssociativeRing

namespace ChordDiagram.HorizontalAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

/-- A symmetric family of values at the chords that respects the two defining relations extends
to a derivation of `A_h(n)`. -/
theorem exists_derivation (v : Fin n → Fin n → HorizontalAlgebra k n)
    (hsymm : ∀ i j, v i j = v j i)
    (h4T : ∀ (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      ⁅v i j, chord k i l hil + chord k j l hjl⁆ + ⁅chord k i j hij, v i l + v j l⁆ = 0)
    (hcomm : ∀ (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m), i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      ⁅v i j, chord k l m hlm⁆ + ⁅chord k i j hij, v l m⁆ = 0) :
    ∃ θ : HorizontalAlgebra k n →ₗ[k] HorizontalAlgebra k n,
      (∀ x y, θ (x * y) = θ x * y + x * θ y) ∧
        ∀ (i j : Fin n) (hij : i ≠ j), θ (chord k i j hij) = v i j := by
  set f : Chord n → Matrix (Fin 2) (Fin 2) (HorizontalAlgebra k n) := fun c =>
    !![ι k c, Sym2.lift ⟨v, hsymm⟩ c.1; 0, ι k c] with hf
  have hmk : ∀ (i j : Fin n) (hij : i ≠ j),
      f (Chord.mk i j hij) = !![chord k i j hij, v i j; 0, chord k i j hij] :=
    fun _ _ _ => rfl
  let D := lift (k := k) f
    (fun i j l hij hil hjl => by
      have e := h4T i j l hij hil hjl
      have r := chord_mul_add (k := k) i j l hij hil hjl
      rw [hmk, hmk, hmk]
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, r]
      rw [← sub_eq_zero, ← e, Ring.lie_def, Ring.lie_def]
      abel)
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      have e := hcomm i j l m hij hlm h1 h2 h3 h4
      have r := chord_mul_chord_of_disjoint (k := k) i j l m hij hlm h1 h2 h3 h4
      rw [hmk, hmk]
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, r]
      rw [← sub_eq_zero, ← e, Ring.lie_def, Ring.lie_def]
      abel)
  have hdiag : ∀ x, D x 0 0 = x ∧ D x 1 1 = x := by
    intro x
    have h10 : ∀ x, D x 1 0 = 0 := by
      intro x
      induction x using induction_on with
      | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
      | ι c => simp [D, hf]
      | add a b ha hb => rw [map_add, Matrix.add_apply, ha, hb, add_zero]
      | mul a b ha hb => rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]; simp
    induction x using induction_on with
    | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
    | ι c => simp [D, hf]
    | add a b ha hb =>
      exact ⟨by rw [map_add, Matrix.add_apply, ha.1, hb.1],
        by rw [map_add, Matrix.add_apply, ha.2, hb.2]⟩
    | mul a b ha hb =>
      constructor
      · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1, h10 b, mul_zero, add_zero]
      · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2, h10 a, zero_mul, zero_add]
  refine ⟨{ toFun := fun x => D x 0 1
            map_add' := fun x y => by rw [map_add, Matrix.add_apply]
            map_smul' := fun r x => by rw [map_smul, Matrix.smul_apply, RingHom.id_apply] },
    fun x y => ?_, fun i j hij => ?_⟩
  · change D (x * y) 0 1 = D x 0 1 * y + x * D y 0 1
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (hdiag x).1, (hdiag y).2, add_comm]
  · change D (chord k i j hij) 0 1 = v i j
    simp [D, lift_chord, hmk]

/-- An antisymmetric pairing of the six pairs of four strands that vanishes against the sum of
all pairs respects all defining relations of `A_h(4)` as soon as it respects eight of them. -/
theorem relations_of_eight {M : Type*} [AddCommGroup M] (B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M)
    (sym₁ : ∀ i j l m, B i j l m = B j i l m) (sym₂ : ∀ i j l m, B i j l m = B i j m l)
    (skew : ∀ i j l m, B i j l m = -B l m i j) (self : ∀ i j, B i j i j = 0)
    (total : ∀ i j, B i j 0 1 + B i j 0 2 + B i j 0 3 + B i j 1 2 + B i j 1 3 + B i j 2 3 = 0)
    (r012 : B 0 1 0 2 + B 0 1 1 2 = 0) (r120 : B 1 2 0 1 + B 1 2 0 2 = 0)
    (r013 : B 0 1 0 3 + B 0 1 1 3 = 0) (r123 : B 1 2 1 3 + B 1 2 2 3 = 0)
    (r231 : B 2 3 1 2 + B 2 3 1 3 = 0) (p₁ : B 0 1 2 3 = 0) (p₂ : B 1 2 0 3 = 0)
    (p₃ : B 0 2 1 3 = 0) :
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → B i j i l + B i j j l = 0) ∧
      ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m → B i j l m = 0 := by
  have r021 : B 0 2 0 1 + B 0 2 1 2 = 0 := by
    rw [skew 0 2 0 1, skew 0 2 1 2]
    rw [skew 1 2 0 1] at r120
    linear_combination (norm := abel) -r012 - r120
  have r132 : B 1 3 1 2 + B 1 3 2 3 = 0 := by
    rw [skew 1 3 1 2, skew 1 3 2 3]
    rw [skew 2 3 1 2] at r231
    linear_combination (norm := abel) -r123 - r231
  have p₃' : B 1 3 0 2 = 0 := by rw [skew, p₃, neg_zero]
  have p₂' : B 0 3 1 2 = 0 := by rw [skew, p₂, neg_zero]
  have p₁' : B 2 3 0 1 = 0 := by rw [skew, p₁, neg_zero]
  have r023 : B 0 2 0 3 + B 0 2 2 3 = 0 := by
    linear_combination (norm := abel) total 0 2 - r021 - self 0 2 - p₃
  have r230 : B 2 3 0 2 + B 2 3 0 3 = 0 := by
    linear_combination (norm := abel) total 2 3 - r231 - self 2 3 - p₁'
  have r130 : B 1 3 0 1 + B 1 3 0 3 = 0 := by
    linear_combination (norm := abel) total 1 3 - r132 - self 1 3 - p₃'
  have r031 : B 0 3 0 1 + B 0 3 1 3 = 0 := by
    rw [skew 0 3 0 1, skew 0 3 1 3]
    rw [skew 1 3 0 1] at r130
    linear_combination (norm := abel) -r013 - r130
  have r032 : B 0 3 0 2 + B 0 3 2 3 = 0 := by
    rw [skew 0 3 0 2, skew 0 3 2 3]
    rw [skew 2 3 0 2] at r230
    linear_combination (norm := abel) -r023 - r230
  refine ⟨fun i j l hij hil hjl => ?_, fun i j l m hij hlm h1 h2 h3 h4 => ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hil
        | exact absurd rfl hjl
        | assumption
        | (simp [sym₁ 1 0, sym₁ 2 0, sym₁ 3 0, sym₁ 2 1, sym₁ 3 1, sym₁ 3 2, sym₂ _ _ 1 0,
            sym₂ _ _ 2 0, sym₂ _ _ 3 0, sym₂ _ _ 2 1, sym₂ _ _ 3 1, sym₂ _ _ 3 2]
           first | assumption | (rw [add_comm]; assumption))
  · fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hlm
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | exact absurd rfl h4
        | simp [sym₁ 1 0, sym₁ 2 0, sym₁ 3 0, sym₁ 2 1, sym₁ 3 1, sym₁ 3 2, sym₂ _ _ 1 0,
            sym₂ _ _ 2 0, sym₂ _ _ 3 0, sym₂ _ _ 2 1, sym₂ _ _ 3 1, sym₂ _ _ 3 2, p₁, p₁', p₂,
            p₂', p₃, p₃']

end ChordDiagram.HorizontalAlgebra

namespace Associator.IsInfinitesimalSymmetry

open ChordDiagram.HorizontalAlgebra

variable {k : Type*} [CommRing k] [Algebra ℚ k] {n : ℕ} {ψ : FreeAlgebra k (Fin 2)}

omit [Algebra ℚ k] in
/-- The linearised pentagon relation with the middle two strands exchanged. -/
theorem pentagon_swap (h : IsInfinitesimalSymmetry n ψ) :
    FreeAlgebra.lift k ![chord k (0 : Fin 4) 2 (by decide),
        chord k (1 : Fin 4) 2 (by decide) + chord k (2 : Fin 4) 3 (by decide)] ψ +
      FreeAlgebra.lift k ![chord k (0 : Fin 4) 1 (by decide) + chord k (1 : Fin 4) 2 (by decide),
        chord k (1 : Fin 4) 3 (by decide)] ψ =
    FreeAlgebra.lift k ![chord k (1 : Fin 4) 2 (by decide), chord k (1 : Fin 4) 3 (by decide)] ψ +
      FreeAlgebra.lift k ![chord k (0 : Fin 4) 1 (by decide) + chord k (0 : Fin 4) 2 (by decide),
        chord k (1 : Fin 4) 3 (by decide) + chord k (2 : Fin 4) 3 (by decide)] ψ +
      FreeAlgebra.lift k ![chord k (0 : Fin 4) 2 (by decide),
        chord k (1 : Fin 4) 2 (by decide)] ψ := by
  let σ : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  have hσ : Function.Injective σ := by decide
  have e := congrArg (restrict k σ hσ) h.pentagon
  have hc : ∀ (a b : Fin 4) (hab : σ a ≠ σ b),
      restrict k σ hσ (chord k (σ a) (σ b) hab) = chord k a b fun e => hab (congrArg σ e) :=
    restrict_chord σ hσ
  have e01 : restrict k σ hσ (chord k (0 : Fin 4) 1 (by decide)) = chord k 0 2 (by decide) :=
    hc 0 2 (by decide)
  have e02 : restrict k σ hσ (chord k (0 : Fin 4) 2 (by decide)) = chord k 0 1 (by decide) :=
    hc 0 1 (by decide)
  have e12 : restrict k σ hσ (chord k (1 : Fin 4) 2 (by decide)) = chord k 1 2 (by decide) :=
    (hc 2 1 (by decide)).trans (chord_comm _ _ _ _)
  have e13 : restrict k σ hσ (chord k (1 : Fin 4) 3 (by decide)) = chord k 2 3 (by decide) :=
    hc 2 3 (by decide)
  have e23 : restrict k σ hσ (chord k (2 : Fin 4) 3 (by decide)) = chord k 1 3 (by decide) :=
    hc 1 3 (by decide)
  simp only [map_add, map_lift, e01, e02, e12, e13, e23] at e
  rw [add_comm (chord k (0 : Fin 4) 2 _) (chord k (0 : Fin 4) 1 _),
    add_comm (chord k (2 : Fin 4) 3 _) (chord k (1 : Fin 4) 3 _)] at e
  exact e

/-- The derivation of `A_h(4)` attached to `ψ`, with its values at the arguments of the five
factors of the pentagon relation: writing `a = t₁₂`, `b = t₂₃`, `c = t₁₃`, `d = t₃₄`, `e = t₂₄`
and `w = -ψ(a + c, e + d) - ψ(b, d)`, `u = ψ(a, b) - ψ(c + b, d)`, it sends `a` to `[ψ(a, b), a]`
and to `[u, a]`, `b` to `0`, `c + b` to `[u, c + b] + [ψ(c + b, d), c + b]`, `e + d` to
`[-ψ(a + c, e + d), e + d]`, `d` to `[w, d]` and `b + e` to `[w, b + e]`. -/
theorem exists_pentagon_derivation (h : IsInfinitesimalSymmetry n ψ) :
    ∃ θ : ChordDiagram.HorizontalAlgebra k 4 →ₗ[k] ChordDiagram.HorizontalAlgebra k 4,
      ∀ (a b c d e : ChordDiagram.HorizontalAlgebra k 4),
        a = chord k (0 : Fin 4) 1 (by decide) → b = chord k (1 : Fin 4) 2 (by decide) →
        c = chord k (0 : Fin 4) 2 (by decide) → d = chord k (2 : Fin 4) 3 (by decide) →
        e = chord k (1 : Fin 4) 3 (by decide) →
        ∀ (pa pb pc pl pr : ChordDiagram.HorizontalAlgebra k 4),
          pa = FreeAlgebra.lift k ![a, b] ψ → pb = FreeAlgebra.lift k ![a + c, e + d] ψ →
          pc = FreeAlgebra.lift k ![b, d] ψ → pl = FreeAlgebra.lift k ![a, b + e] ψ →
          pr = FreeAlgebra.lift k ![c + b, d] ψ →
          (∀ x y, θ (x * y) = θ x * y + x * θ y) ∧
          pl + pr = pc + pb + pa ∧
          θ a = ⁅pa, a⁆ ∧ θ a = ⁅pa - pr, a⁆ ∧ θ b = 0 ∧ θ b = ⁅-pb, b⁆ ∧ θ (a + c) = 0 ∧
          θ (c + b) = ⁅pa, c + b⁆ ∧ θ (e + d) = ⁅-pb, e + d⁆ ∧ θ d = ⁅-pb - pc, d⁆ ∧
          θ d = ⁅pa - pr, d⁆ ∧ θ (b + e) = ⁅-pb - pc, b + e⁆ := by
  -- the six chords and the defining relations
  set a := chord k (0 : Fin 4) 1 (by decide) with ha
  set b := chord k (1 : Fin 4) 2 (by decide) with hb
  set c := chord k (0 : Fin 4) 2 (by decide) with hc
  set d := chord k (2 : Fin 4) 3 (by decide) with hd
  set e := chord k (1 : Fin 4) 3 (by decide) with he
  set f := chord k (0 : Fin 4) 3 (by decide) with hf
  have cs : ∀ (i j : Fin 4) (hij : i ≠ j), chord k i j hij = chord k j i hij.symm := chord_comm k
  have Kad : Commute a d := chord_mul_chord_of_disjoint 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have Kce : Commute c e := chord_mul_chord_of_disjoint 0 2 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have Kfb : Commute f b := chord_mul_chord_of_disjoint 0 3 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have rel : ∀ (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      Commute (chord k i j hij) (chord k i l hil + chord k j l hjl) :=
    fun i j l hij hil hjl => chord_mul_add i j l hij hil hjl
  have Kabc : Commute a (c + b) := rel 0 1 2 (by decide) (by decide) (by decide)
  have Kbac : Commute b (a + c) := by
    simpa [cs (1 : Fin 4) 0, cs (2 : Fin 4) 0] using rel 1 2 0 (by decide) (by decide) (by decide)
  have Kcab : Commute c (a + b) := by
    simpa [cs (2 : Fin 4) 1] using rel 0 2 1 (by decide) (by decide) (by decide)
  have Kaef : Commute a (f + e) := rel 0 1 3 (by decide) (by decide) (by decide)
  have Keaf : Commute e (a + f) := by
    simpa [cs (1 : Fin 4) 0, cs (3 : Fin 4) 0] using rel 1 3 0 (by decide) (by decide) (by decide)
  have Kfae : Commute f (a + e) := by
    simpa [cs (3 : Fin 4) 1] using rel 0 3 1 (by decide) (by decide) (by decide)
  have Kbde : Commute b (e + d) := rel 1 2 3 (by decide) (by decide) (by decide)
  have Kdbe : Commute d (b + e) := by
    simpa [cs (2 : Fin 4) 1, cs (3 : Fin 4) 1] using rel 2 3 1 (by decide) (by decide) (by decide)
  have Kebd : Commute e (b + d) := by
    simpa [cs (3 : Fin 4) 2] using rel 1 3 2 (by decide) (by decide) (by decide)
  have Kcdf : Commute c (f + d) := rel 0 2 3 (by decide) (by decide) (by decide)
  have Kdcf : Commute d (c + f) := by
    simpa [cs (2 : Fin 4) 0, cs (3 : Fin 4) 0] using rel 2 3 0 (by decide) (by decide) (by decide)
  have Kfcd : Commute f (c + d) := by
    simpa [cs (3 : Fin 4) 2] using rel 0 3 2 (by decide) (by decide) (by decide)
  have Z : ∀ {x y : ChordDiagram.HorizontalAlgebra k 4}, Commute x y → ⁅x, y⁆ = 0 :=
    fun {x y} hxy => by rw [Ring.lie_def, hxy.eq, sub_self]
  -- the sum of all chords is central
  let C : Fin 4 → Fin 4 → ChordDiagram.HorizontalAlgebra k 4 :=
    ![![0, a, c, f], ![a, 0, b, e], ![c, b, 0, d], ![f, e, d, 0]]
  have hC2 : ∀ i j, C i j = C j i := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hCeq : ∀ (i j : Fin 4) (hij : i ≠ j), chord k i j hij = C i j := fun i j hij => by
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | rfl
        | exact cs _ _ hij
  set T := a + b + c + d + e + f with hT
  have rearr : ∀ {x y : ChordDiagram.HorizontalAlgebra k 4}, Commute x y → y = T →
      Commute x T := fun hxy hy => hy ▸ hxy
  have Ta : Commute a T :=
    rearr ((((Commute.refl a).add_right Kabc).add_right Kad).add_right Kaef) (by rw [hT]; abel)
  have Tb : Commute b T :=
    rearr ((((Commute.refl b).add_right Kbac).add_right Kbde).add_right Kfb.symm)
      (by rw [hT]; abel)
  have Tc : Commute c T :=
    rearr ((((Commute.refl c).add_right Kcab).add_right Kcdf).add_right Kce) (by rw [hT]; abel)
  have Td : Commute d T :=
    rearr ((((Commute.refl d).add_right Kad.symm).add_right Kdbe).add_right Kdcf)
      (by rw [hT]; abel)
  have Te : Commute e T :=
    rearr ((((Commute.refl e).add_right Keaf).add_right Kebd).add_right Kce.symm)
      (by rw [hT]; abel)
  have Tf : Commute f T :=
    rearr ((((Commute.refl f).add_right Kfae).add_right Kfcd).add_right Kfb) (by rw [hT]; abel)
  -- the values of `ψ`
  set pa := FreeAlgebra.lift k ![a, b] ψ with hpa
  set pb := FreeAlgebra.lift k ![a + c, e + d] ψ with hpb
  set pc := FreeAlgebra.lift k ![b, d] ψ with hpc
  set pl := FreeAlgebra.lift k ![a, b + e] ψ with hpl
  set pr := FreeAlgebra.lift k ![c + b, d] ψ with hpr
  have P : pl + pr = pc + pb + pa := h.pentagon
  -- the values of the derivation
  set w := -pb - pc with hw
  obtain ⟨ta, hta⟩ : ∃ x, x = ⁅pa, a⁆ := ⟨_, rfl⟩
  obtain ⟨tc, htc⟩ : ∃ x, x = -⁅pa, a⁆ := ⟨_, rfl⟩
  obtain ⟨td, htd⟩ : ∃ x, x = ⁅w, d⁆ := ⟨_, rfl⟩
  obtain ⟨te, hte⟩ : ∃ x, x = -td - ⁅pb, e + d⁆ := ⟨_, rfl⟩
  obtain ⟨tf, htf⟩ : ∃ x, x = ⁅pb, e + d⁆ := ⟨_, rfl⟩
  have hsum : ta + 0 + tc + td + te + tf = 0 := by
    rw [htc, hte, htf, hta]; abel
  -- commutations of the values
  have pbb : ⁅pb, b⁆ = 0 := Z (commute_lift (Kbac.symm) (Kbde.symm) ψ)
  have pa3 : ⁅pa, a + b + c⁆ = 0 := Z (commute_lift
    (by simpa [add_assoc, add_comm b c] using (Commute.refl a).add_right Kabc)
    (by simpa [add_assoc, add_left_comm a b c] using (Commute.refl b).add_right Kbac) ψ)
  have paT : ⁅pa, T⁆ = 0 := Z (commute_lift Ta Tb ψ)
  have pra : ⁅pr, a⁆ = 0 := Z (commute_lift Kabc.symm Kad.symm ψ)
  have pld : ⁅pl, d⁆ = 0 := Z (commute_lift Kad Kdbe.symm ψ)
  have pc3 : ⁅pc, b + d + e⁆ = 0 := Z (commute_lift
    (by simpa [add_assoc, add_comm d e] using (Commute.refl b).add_right Kbde)
    (by simpa [add_assoc, add_left_comm d b e] using (Commute.refl d).add_right Kdbe) ψ)
  have wR : ⁅w, d⁆ = ⁅pa - pr, d⁆ := by
    have : w = pa - pr - pl := by
      rw [hw]
      linear_combination (norm := abel) P
    rw [this, sub_lie, pld, sub_zero]
  -- three elements with a central sum
  have cab : Commute a (a + b + c) := by
    simpa [add_assoc, add_comm b c] using (Commute.refl a).add_right Kabc
  have cb3 : Commute b (a + b + c) := by
    simpa [add_assoc, add_left_comm a b c] using (Commute.refl b).add_right Kbac
  have mb3 : Commute b (b + d + e) := by
    simpa [add_assoc, add_comm d e] using (Commute.refl b).add_right Kbde
  have md3 : Commute d (b + d + e) := by
    simpa [add_assoc, add_left_comm d b e] using (Commute.refl d).add_right Kdbe
  have hcbef : c + b + d + (e + f) = T - a := by rw [hT]; abel
  have hacedf : a + c + (e + d) + f = T - b := by rw [hT]; abel
  have q1 : ⁅pr, d⁆ = ⁅FreeAlgebra.lift k ![e + f, c + b] ψ, e + f⁆ := by
    refine h.lift_bracket' ?_ ?_
    · rw [hcbef]; exact (Tc.add_left Tb).sub_right Kabc.symm
    · rw [hcbef]; exact Td.sub_right Kad.symm
  have q2 : ⁅pb, e + d⁆ = ⁅FreeAlgebra.lift k ![f, a + c] ψ, f⁆ := by
    refine h.lift_bracket' ?_ ?_
    · rw [hacedf]; exact (Ta.add_left Tc).sub_right Kbac.symm
    · rw [hacedf]; exact (Te.add_left Td).sub_right Kbde.symm
  have q3 : ⁅pc, d⁆ = ⁅FreeAlgebra.lift k ![e, b] ψ, e⁆ := h.lift_bracket' mb3 md3
  have q4 : ⁅pa, a⁆ = ⁅FreeAlgebra.lift k ![b, c] ψ, c⁆ := h.lift_bracket cab cb3
  -- the symmetrised Leibniz defect
  have inner : ∀ (u x y tx ty : ChordDiagram.HorizontalAlgebra k 4), Commute x y →
      tx = ⁅u, x⁆ → ty = ⁅u, y⁆ → ⁅tx, y⁆ + ⁅x, ty⁆ = 0 := by
    intro u x y tx ty hxy htx hty
    rw [htx, hty, ← leibniz_lie, Z hxy, lie_zero]
  -- the relations between the values
  have Z1 : ⁅ta, c + b⁆ + ⁅a, tc + 0⁆ = 0 := by
    refine inner pa a _ _ _ Kabc hta ?_
    have : ⁅pa, a⁆ + ⁅pa, c + b⁆ = 0 := by
      rw [← lie_add, show a + (c + b) = a + b + c by abel, pa3]
    rw [htc, add_zero]
    linear_combination (norm := abel) -this
  have Z2 : ⁅(0 : ChordDiagram.HorizontalAlgebra k 4), a + c⁆ + ⁅b, ta + tc⁆ = 0 := by
    rw [zero_lie, htc, hta, add_neg_cancel, lie_zero, add_zero]
  have Z3 : ⁅ta, f + e⁆ + ⁅a, tf + te⁆ = 0 := by
    refine inner (pa + FreeAlgebra.lift k ![e + f, c + b] ψ) a _ _ _ Kaef ?_ ?_
    · have z : ⁅FreeAlgebra.lift k ![e + f, c + b] ψ, a⁆ = 0 :=
        Z (commute_lift (by simpa [add_comm e f] using Kaef.symm) Kabc.symm ψ)
      rw [add_lie, z, add_zero, hta]
    · have e1 : ⁅pa, e + f⁆ + ⁅pa, d⁆ = 0 := by
        have : ⁅pa, a + b + c⁆ + ⁅pa, e + f⁆ + ⁅pa, d⁆ = 0 := by
          rw [← lie_add, ← lie_add, ← paT, hT]
          congr 1
          abel
        rwa [pa3, zero_add] at this
      rw [add_comm f e, add_lie, ← q1, hte, htf, htd, wR, sub_lie]
      linear_combination (norm := abel) -e1
  have Z4 : ⁅(0 : ChordDiagram.HorizontalAlgebra k 4), e + d⁆ + ⁅b, te + td⁆ = 0 := by
    refine inner (-pb) b _ _ _ Kbde (by rw [neg_lie, pbb, neg_zero]) ?_
    rw [hte, neg_lie]
    abel
  have Z5 : ⁅td, b + e⁆ + ⁅d, 0 + te⁆ = 0 := by
    refine inner w d _ _ _ Kdbe htd ?_
    have e1 : ⁅w, d⁆ + ⁅w, b + e⁆ + ⁅pb, e + d⁆ = 0 := by
      rw [← lie_add, show d + (b + e) = b + d + e by abel, hw, sub_lie, neg_lie, pc3, sub_zero,
        show b + d + e = b + (e + d) by abel, lie_add, pbb]
      abel
    rw [zero_add, hte, htd]
    linear_combination (norm := abel) -e1
  have Z6 : ⁅ta, d⁆ + ⁅a, td⁆ = 0 :=
    inner (pa - pr) a _ _ _ Kad (by rw [sub_lie, pra, sub_zero, hta]) (htd.trans wR)
  have Z7 : ⁅(0 : ChordDiagram.HorizontalAlgebra k 4), f⁆ + ⁅b, tf⁆ = 0 := by
    refine inner (FreeAlgebra.lift k ![f, a + c] ψ) b _ _ _ Kfb.symm ?_ (htf.trans q2)
    exact (Z (commute_lift Kfb Kbac.symm ψ)).symm
  have Z8 : ⁅tc, e⁆ + ⁅c, te⁆ = 0 := by
    refine inner (FreeAlgebra.lift k ![c, b] ψ - FreeAlgebra.lift k ![a + b, e] ψ) c _ _ _ Kce
      ?_ ?_
    · rw [sub_lie, Z (commute_lift Kcab.symm Kce.symm ψ), sub_zero, h.lift_swap b c, neg_lie,
        ← q4]
      exact htc
    · have hP := h.pentagon_swap
      rw [← ha, ← hb, ← hc, ← hd, ← he, ← hpb] at hP
      have hu : FreeAlgebra.lift k ![c, b] ψ - FreeAlgebra.lift k ![a + b, e] ψ =
          FreeAlgebra.lift k ![c, b + d] ψ - FreeAlgebra.lift k ![b, e] ψ - pb := by
        linear_combination (norm := abel) -hP
      have z : ⁅FreeAlgebra.lift k ![c, b + d] ψ, e⁆ = 0 :=
        Z (commute_lift Kce Kebd.symm ψ)
      have q3' : ⁅pc, d⁆ = -⁅FreeAlgebra.lift k ![b, e] ψ, e⁆ := by
        rw [q3, h.lift_swap b e, neg_lie]
      rw [hu, sub_lie, sub_lie, z, hte, htd, hw, sub_lie, neg_lie, lie_add]
      linear_combination (norm := abel) q3'
  -- bilinearity gives the remaining relations
  have Tall : ∀ y : ChordDiagram.HorizontalAlgebra k 4, Commute y T := by
    have gen : ∀ (i j : Fin 4) (hij : i ≠ j), Commute (chord k i j hij) T := by
      intro i j hij
      rw [hCeq i j hij]
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact Ta | exact Tb | exact Tc | exact Td | exact Te | exact Tf
    intro y
    induction y using induction_on with
    | algebraMap r => exact Algebra.commute_algebraMap_left r T
    | ι x =>
      obtain ⟨i, j, hij, rfl⟩ := ChordDiagram.Chord.exists_eq_mk x
      exact gen i j hij
    | add x y hx hy => exact hx.add_left hy
    | mul x y hx hy => exact hx.mul_left hy
  let v : Fin 4 → Fin 4 → ChordDiagram.HorizontalAlgebra k 4 :=
    ![![0, ta, tc, tf], ![ta, 0, 0, te], ![tc, 0, 0, td], ![tf, te, td, 0]]
  have hv2 : ∀ i j, v i j = v j i := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨B, hB⟩ : ∃ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ChordDiagram.HorizontalAlgebra k 4,
      ∀ i j l m, F i j l m = ⁅v i j, C l m⁆ + ⁅C i j, v l m⁆ := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨h4T, hdis⟩ := relations_of_eight B
    (fun i j l m => by rw [hB, hB, hv2 i j, hC2 i j])
    (fun i j l m => by rw [hB, hB, hv2 l m, hC2 l m])
    (fun i j l m => by rw [hB, hB, ← lie_skew (v i j), ← lie_skew (C i j)]; abel)
    (fun i j => by rw [hB, ← lie_skew (C i j)]; abel)
    (fun i j => by
      have e : ⁅v i j, T⁆ + ⁅C i j, ta + 0 + tc + td + te + tf⁆ = 0 := by
        rw [hsum, lie_zero, Z (Tall (v i j)), add_zero]
      simp only [hB]
      refine Eq.trans ?_ e
      simp only [hT, lie_add, v, C, Matrix.cons_val, lie_zero]
      abel)
    (by
      simp [hB, v, C]
      simp [lie_add] at Z1
      linear_combination (norm := abel) Z1)
    (by
      simp [hB, v, C]
      simp [lie_add] at Z2
      linear_combination (norm := abel) Z2)
    (by
      simp [hB, v, C]
      simp [lie_add] at Z3
      linear_combination (norm := abel) Z3)
    (by
      simp [hB, v, C]
      simp [lie_add] at Z4
      linear_combination (norm := abel) Z4)
    (by
      simp [hB, v, C]
      simp [lie_add] at Z5
      linear_combination (norm := abel) Z5)
    ((hB _ _ _ _).trans Z6) ((hB _ _ _ _).trans Z7) ((hB _ _ _ _).trans Z8)
  obtain ⟨θ, hθ, hv⟩ := exists_derivation v hv2
    (fun i j l hij hil hjl => by
      rw [hCeq i j hij, hCeq i l hil, hCeq j l hjl, lie_add, lie_add]
      have e := h4T i j l hij hil hjl
      rw [hB, hB] at e
      linear_combination (norm := abel) e)
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      rw [hCeq i j hij, hCeq l m hlm, ← hB]
      exact hdis i j l m hij hlm h1 h2 h3 h4)
  refine ⟨θ, ?_⟩
  intro a' b' c' d' e' h1 h2 h3 h4 h5 pa' pb' pc' pl' pr' g1 g2 g3 g4 g5
  subst h1 h2 h3 h4 h5 g1 g2 g3 g4 g5
  simp only [← hpa, ← hpb, ← hpc, ← hpl, ← hpr]
  have va : θ a = ta := hv 0 1 (by decide)
  have vb : θ b = 0 := hv 1 2 (by decide)
  have vc : θ c = tc := hv 0 2 (by decide)
  have vd : θ d = td := hv 2 3 (by decide)
  have ve : θ e = te := hv 1 3 (by decide)
  refine ⟨hθ, P, va.trans hta, ?_, vb, ?_, ?_, ?_, ?_, vd.trans htd, (vd.trans htd).trans wR, ?_⟩
  · rw [va, sub_lie, pra, sub_zero, hta]
  · rw [vb, neg_lie, pbb, neg_zero]
  · rw [map_add, va, vc, htc, hta, add_neg_cancel]
  · have e1 : ⁅pa, a⁆ + ⁅pa, c + b⁆ = 0 := by
      rw [← lie_add, show a + (c + b) = a + b + c by abel, pa3]
    rw [map_add, vc, vb, htc]
    linear_combination (norm := abel) -e1
  · rw [map_add, ve, vd, hte, neg_lie]
    abel
  · rw [map_add, vb, ve, zero_add]
    have e1 : ⁅w, d⁆ + ⁅w, b + e⁆ + ⁅pb, e + d⁆ = 0 := by
      rw [← lie_add, show d + (b + e) = b + d + e by abel, hw, sub_lie, neg_lie, pc3, sub_zero,
        show b + d + e = b + (e + d) by abel, lie_add, pbb]
      abel
    rw [hte, htd]
    linear_combination (norm := abel) -e1

end Associator.IsInfinitesimalSymmetry
