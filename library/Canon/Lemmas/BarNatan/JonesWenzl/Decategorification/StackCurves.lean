/-
Stacking Temperley–Lieb diagrams by the planar composition of smoothings.
-/
import Canon.BarNatan.PlanarSmoothing
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.CurveColourings

/-!
# Stacking by planar composition

Let `D` be an arc diagram with two holes whose arcs join the bottom points of the outer circle to
those of the lower hole, the top points to those of the upper hole, and the top points of the
lower hole to the bottom points of the upper one, whatever the names of the points. Placing two
pairings into the holes gives the pairing and the number of closed curves that Temperley–Lieb
stacking gives.

## Main results

* `BarNatan.card_colourings_stack`: colourings of two stacked pairings.
* `BarNatan.ArcDiagram.stacking_smoothing`: the pairing and the number of closed curves.
-/

namespace BarNatan

open TemperleyLiebB (Compat wt stack colMatrix IsPairing)

variable {l m p : ℕ} {C : Type*} [Fintype C]

/-- The colourings of the middle points of two stacked pairings that are compatible with both
number `card C ^ loops` when the ends are compatible with the stacked pairing, and none
otherwise. -/
theorem card_colourings_stack [Nonempty C] {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (g : Fin l ⊕ Fin p → C) :
    Nat.card {β : Fin m → C // Compat σ (Sum.elim (g ∘ Sum.inl) β) ∧
        Compat τ (Sum.elim β (g ∘ Sum.inr))} =
      Fintype.card C ^ (stack σ τ).2 * wt (stack σ τ).1 g := by
  classical
  have h := congrFun (congrFun (TemperleyLiebB.colMatrix_mul (C := C) hσ hτ) (g ∘ Sum.inl))
    (g ∘ Sum.inr)
  simp only [Matrix.mul_apply, Matrix.smul_apply, colMatrix, smul_eq_mul, Sum.elim_comp_inl_inr]
    at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun β _ => by
    unfold TemperleyLiebB.wt
    split_ifs <;> simp_all

namespace ArcDiagram

variable {k : ℕ} {ks : Fin 2 → ℕ} (D : ArcDiagram (Fin 2) ks k)

/-- Placing two pairings into the holes of an arc diagram that stacks gives the stacked pairing
and its number of closed curves. -/
theorem stacking_smoothing (O : ∀ i, Smoothing (ks i)) {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (e₀ : Fin m ⊕ Fin p ≃ Fin (ks 0)) (e₁ : Fin l ⊕ Fin m ≃ Fin (ks 1))
    (eo : Fin l ⊕ Fin p ≃ Fin k) (hbot : ∀ i,
      D.pair (Sum.inl (eo (Sum.inl i))) = Sum.inr ⟨1, e₁ (Sum.inl i)⟩)
    (htop : ∀ i, D.pair (Sum.inl (eo (Sum.inr i))) = Sum.inr ⟨0, e₀ (Sum.inr i)⟩)
    (hmid : ∀ j, D.pair (Sum.inr ⟨1, e₁ (Sum.inr j)⟩) = Sum.inr ⟨0, e₀ (Sum.inl j)⟩)
    (h₀ : ∀ x, (O 0).pair (e₀ x) = e₀ (τ x)) (h₁ : ∀ x, (O 1).pair (e₁ x) = e₁ (σ x)) :
    Fintype.card (D.SubstLoop fun i => (O i).toArcDiagram) = (stack σ τ).2 ∧
      ∀ x, D.smoothingPair O (eo x) = eo ((stack σ τ).1 x) := by
  classical
  have : IsEmpty (Σ _ : Fin 2, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  set a := D.substArc fun i => (O i).toArcDiagram with ha_def
  have ha : Function.Involutive a := ArcDiagram.substArc_involutive D fun i => (O i).toArcDiagram
  have hb : Function.Involutive (ArcDiagram.substSeam (ι := Fin 2) (ks := ks) (k := k)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)) := ArcDiagram.substSeam_involutive
  let ι : Fin l ⊕ Fin p → SubstEnd (Fin 2) ks k (fun _ => Fin 0) (fun _ i => i.elim0) :=
    fun x => Sum.inl (Sum.inl (eo x))
  have hι : Function.Injective ι := fun x y h =>
    eo.injective (Sum.inl_injective (Sum.inl_injective h))
  have hfree : ∀ w, ArcDiagram.substSeam w = w ↔ ∃ x, ι x = w := by
    rintro ((q | ⟨i, q⟩) | ⟨i, (q | y)⟩)
    · exact ⟨fun _ => ⟨eo.symm q, by simp [ι]⟩, fun _ => rfl⟩
    · exact ⟨fun h => absurd h Sum.inr_ne_inl,
        fun ⟨x, hx⟩ => absurd (Sum.inl_injective hx) Sum.inl_ne_inr⟩
    · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun ⟨x, hx⟩ => absurd hx Sum.inl_ne_inr⟩
    · exact y.1.elim0
  let th : Fin l ⊕ Fin p → Fin l ⊕ Fin p := fun x => eo.symm (D.smoothingPair O (eo x))
  have hth : ∀ x, ι (th x) = through a ArcDiagram.substSeam (ι x) := by
    intro x
    have h1 := substIncl_subst_pair D (fun i => (O i).toArcDiagram) (Sum.inl (eo x))
    rw [← inl_outerPair] at h1
    simp only [ι, th, Equiv.apply_symm_apply]
    exact h1
  -- the colourings of the composed system are those of the middle points
  have hcount : ∀ g : Fin l ⊕ Fin p → Bool,
      2 ^ Fintype.card (ClosedCurve ha hb) * wt th g =
        2 ^ (stack σ τ).2 * wt (stack σ τ).1 g := by
    intro g
    have hL := card_curveColourings ha hb hι hfree th hth g
    have hR := card_colourings_stack hσ hτ g
    rw [Fintype.card_bool] at hL hR
    rw [← hL, ← hR]
    let col : (Fin m → Bool) → SubstEnd (Fin 2) ks k (fun _ => Fin 0) (fun _ i => i.elim0) → Bool :=
      fun β => Sum.elim
        (Sum.elim (fun q => g (eo.symm q)) fun y =>
          (Fin.cases (motive := fun i => Fin (ks i) → Bool)
            (fun q => Sum.elim β (g ∘ Sum.inr) (e₀.symm q))
            (fun i => Fin.cases (motive := fun i : Fin 1 => Fin (ks i.succ) → Bool)
              (fun q => Sum.elim (g ∘ Sum.inl) β (e₁.symm q)) (fun i => i.elim0) i) y.1) y.2)
        fun y => Sum.elim
          ((Fin.cases (motive := fun i => Fin (ks i) → Bool)
            (fun q => Sum.elim β (g ∘ Sum.inr) (e₀.symm q))
            (fun i => Fin.cases (motive := fun i : Fin 1 => Fin (ks i.succ) → Bool)
              (fun q => Sum.elim (g ∘ Sum.inl) β (e₁.symm q)) (fun i => i.elim0) i) y.1))
          (fun z => z.1.elim0) y.2
    have c0o : ∀ β q, col β (Sum.inl (Sum.inl q)) = g (eo.symm q) := fun _ _ => rfl
    have c00 : ∀ β x, col β (Sum.inl (Sum.inr ⟨0, e₀ x⟩)) = Sum.elim β (g ∘ Sum.inr) x :=
      fun β x => congrArg (Sum.elim β (g ∘ Sum.inr)) (e₀.symm_apply_apply x)
    have c01 : ∀ β x, col β (Sum.inl (Sum.inr ⟨1, e₁ x⟩)) = Sum.elim (g ∘ Sum.inl) β x :=
      fun β x => congrArg (Sum.elim (g ∘ Sum.inl) β) (e₁.symm_apply_apply x)
    have c10 : ∀ β x, col β (Sum.inr ⟨0, Sum.inl (e₀ x)⟩) = Sum.elim β (g ∘ Sum.inr) x :=
      fun β x => congrArg (Sum.elim β (g ∘ Sum.inr)) (e₀.symm_apply_apply x)
    have c11 : ∀ β x, col β (Sum.inr ⟨1, Sum.inl (e₁ x)⟩) = Sum.elim (g ∘ Sum.inl) β x :=
      fun β x => congrArg (Sum.elim (g ∘ Sum.inl) β) (e₁.symm_apply_apply x)
    refine (Nat.card_congr
      { toFun := fun z => ⟨fun j => z.1 (Sum.inl (Sum.inr ⟨1, e₁ (Sum.inr j)⟩)), ?_, ?_⟩
        invFun := fun β => ⟨col β.1, ?_, ?_, ?_⟩
        left_inv := fun z => ?_
        right_inv := fun β => Subtype.ext (funext fun j => c01 β.1 (Sum.inr j)) })
    · obtain ⟨z, za, zb, zg⟩ := z
      have key : ∀ x : Fin l ⊕ Fin m,
          Sum.elim (g ∘ Sum.inl) (fun j => z (Sum.inl (Sum.inr ⟨1, e₁ (Sum.inr j)⟩))) x =
            z (Sum.inl (Sum.inr ⟨1, e₁ x⟩)) := by
        rintro (i | j)
        · show g (Sum.inl i) = _
          rw [← zg, ← za (ι (Sum.inl i))]
          exact congrArg z (congrArg Sum.inl (hbot i))
        · rfl
      intro x
      rw [key, key]
      have h2 := za (Sum.inr ⟨1, Sum.inl (e₁ x)⟩)
      have h3 : ∀ y, z (Sum.inl (Sum.inr ⟨1, e₁ y⟩)) = z (Sum.inr ⟨1, Sum.inl (e₁ y)⟩) :=
        fun y => zb (Sum.inr ⟨1, Sum.inl (e₁ y)⟩)
      rw [h3, h3, ← h₁ x]
      exact h2
    · obtain ⟨z, za, zb, zg⟩ := z
      have key : ∀ x : Fin m ⊕ Fin p,
          Sum.elim (fun j => z (Sum.inl (Sum.inr ⟨1, e₁ (Sum.inr j)⟩))) (g ∘ Sum.inr) x =
            z (Sum.inl (Sum.inr ⟨0, e₀ x⟩)) := by
        rintro (j | i)
        · rw [← congrArg z (congrArg Sum.inl (hmid j))]
          exact (za (Sum.inl (Sum.inr ⟨1, e₁ (Sum.inr j)⟩))).symm
        · show g (Sum.inr i) = _
          rw [← zg, ← za (ι (Sum.inr i))]
          exact congrArg z (congrArg Sum.inl (htop i))
      intro x
      rw [key, key]
      have h2 := za (Sum.inr ⟨0, Sum.inl (e₀ x)⟩)
      have h3 : ∀ y, z (Sum.inl (Sum.inr ⟨0, e₀ y⟩)) = z (Sum.inr ⟨0, Sum.inl (e₀ y)⟩) :=
        fun y => zb (Sum.inr ⟨0, Sum.inl (e₀ y)⟩)
      rw [h3, h3, ← h₀ x]
      exact h2
    · obtain ⟨β, hβσ, hβτ⟩ := β
      rintro ((q | ⟨i, q⟩) | ⟨i, (q | y)⟩)
      · obtain ⟨(x | x), rfl⟩ := eo.surjective q
        · show col β (Sum.inl (D.pair _)) = col β _
          rw [hbot, c01, c0o, Equiv.symm_apply_apply]
          rfl
        · show col β (Sum.inl (D.pair _)) = col β _
          rw [htop, c00, c0o, Equiv.symm_apply_apply]
          rfl
      · fin_cases i
        · obtain ⟨(x | x), rfl⟩ := e₀.surjective q
          · show col β (Sum.inl (D.pair (Sum.inr ⟨0, e₀ _⟩))) = col β (Sum.inl (Sum.inr ⟨0, e₀ _⟩))
            rw [← hmid, D.pair_pair, hmid, c01, c00]
            rfl
          · show col β (Sum.inl (D.pair (Sum.inr ⟨0, e₀ _⟩))) = col β (Sum.inl (Sum.inr ⟨0, e₀ _⟩))
            rw [← htop, D.pair_pair, htop, c0o, c00, Equiv.symm_apply_apply]
            rfl
        · obtain ⟨(x | x), rfl⟩ := e₁.surjective q
          · show col β (Sum.inl (D.pair (Sum.inr ⟨1, e₁ _⟩))) = col β (Sum.inl (Sum.inr ⟨1, e₁ _⟩))
            rw [← hbot, D.pair_pair, hbot, c0o, c01, Equiv.symm_apply_apply]
            rfl
          · show col β (Sum.inl (D.pair (Sum.inr ⟨1, e₁ _⟩))) = col β (Sum.inl (Sum.inr ⟨1, e₁ _⟩))
            rw [hmid, c00, c01]
            rfl
      · fin_cases i
        · obtain ⟨x, rfl⟩ := e₀.surjective q
          show col β (Sum.inr ⟨0, Sum.inl ((O 0).pair (e₀ x))⟩) = col β (Sum.inr ⟨0, Sum.inl (e₀ x)⟩)
          rw [h₀, c10, c10]
          exact hβτ x
        · obtain ⟨x, rfl⟩ := e₁.surjective q
          show col β (Sum.inr ⟨1, Sum.inl ((O 1).pair (e₁ x))⟩) = col β (Sum.inr ⟨1, Sum.inl (e₁ x)⟩)
          rw [h₁, c11, c11]
          exact hβσ x
      · exact y.1.elim0
    · rintro ((q | ⟨i, q⟩) | ⟨i, (q | y)⟩)
      · rfl
      · rfl
      · rfl
      · exact y.1.elim0
    · intro x
      show g (eo.symm (eo x)) = g x
      rw [Equiv.symm_apply_apply]
    · obtain ⟨z, za, zb, zg⟩ := z
      refine Subtype.ext (funext ?_)
      set β := fun j => z (Sum.inl (Sum.inr ⟨1, e₁ (Sum.inr j)⟩)) with hβ
      have k1 : ∀ x : Fin l ⊕ Fin m,
          Sum.elim (g ∘ Sum.inl) β x = z (Sum.inl (Sum.inr ⟨1, e₁ x⟩)) := by
        rintro (i | j)
        · show g (Sum.inl i) = _
          rw [← zg, ← za (ι (Sum.inl i))]
          exact congrArg z (congrArg Sum.inl (hbot i))
        · rfl
      have k0 : ∀ x : Fin m ⊕ Fin p,
          Sum.elim β (g ∘ Sum.inr) x = z (Sum.inl (Sum.inr ⟨0, e₀ x⟩)) := by
        rintro (j | i)
        · rw [← congrArg z (congrArg Sum.inl (hmid j))]
          exact (za (Sum.inl (Sum.inr ⟨1, e₁ (Sum.inr j)⟩))).symm
        · show g (Sum.inr i) = _
          rw [← zg, ← za (ι (Sum.inr i))]
          exact congrArg z (congrArg Sum.inl (htop i))
      rintro ((q | ⟨i, q⟩) | ⟨i, (q | y)⟩)
      · show g (eo.symm q) = _
        rw [← zg]
        exact congrArg z (by simp [ι])
      · fin_cases i
        · obtain ⟨x, rfl⟩ := e₀.surjective q
          exact (c00 β x).trans (k0 x)
        · obtain ⟨x, rfl⟩ := e₁.surjective q
          exact (c01 β x).trans (k1 x)
      · fin_cases i
        · obtain ⟨x, rfl⟩ := e₀.surjective q
          exact ((c10 β x).trans (k0 x)).trans (zb (Sum.inr ⟨0, Sum.inl (e₀ x)⟩))
        · obtain ⟨x, rfl⟩ := e₁.surjective q
          exact ((c11 β x).trans (k1 x)).trans (zb (Sum.inr ⟨1, Sum.inl (e₁ x)⟩))
      · exact y.1.elim0
  obtain ⟨h1, h2⟩ := eq_of_card_colourings_eq (th := th) (th' := (stack σ τ).1)
    (fun x => by simp [th, D.smoothingPair_smoothingPair])
    (fun x => fun e => ((TemperleyLiebB.isPairing_stack hσ hτ).2 x).1 e) hcount
  refine ⟨h2, fun x => ?_⟩
  rw [← h1]
  simp [th]

end ArcDiagram

end BarNatan
