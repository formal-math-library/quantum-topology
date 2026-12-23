/-
Lemmas only: a signed count of rectangles on the states as the complex of the decorations, level by
level.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.TildeGauge
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.Ungraded
import Canon.Lemmas.Grid.EulerCharacteristicKnot

/-!
# Signed rectangle counts level by level

Let a complex have the states of the diagram of a knot as generators, levels that differ from the
Alexander gradings by a constant, and as differential between two states the signed count of the
empty rectangles free of decorations, for signs that make every square anticommute.  Its homology
on a level is that of the complex of the decorations
(`FarFloer.Signs.nonempty_supportedHomology_addEquiv_markCells`).
-/

open Finsupp Grid Grid.Diagram
open scoped DirectSum Manifold

namespace FarFloer.Signs

variable {n : ℕ} {β : Type*}

open Classical in
/-- **A signed count on the states is the complex of the decorations on each level.** -/
theorem nonempty_supportedHomology_addEquiv_markCells [NeZero n] (G : Diagram n)
    [Subsingleton G.Component]
    (S : SignAssignment n) (σ : EmptyRectB n → ℤˣ)
    (hσ : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
      r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
      juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup → σ r₁ * σ r₂ = -(σ r₁' * σ r₂'))
    (e : Equiv.Perm (Fin n) ≃ β) (D : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (hD : ∀ x y, D (single (e x) 1) (e y) = ∑ r ∈ Finset.univ.filter
      (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ r.rect.Avoids G.markCells), (σ r : ℤ))
    (L : β → ℤ) {c : ℤ} (hL : ∀ x, L (e x) = G.totalAlexander x + c) (a : ℤ) :
    Nonempty (supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
        {x | G.alexander x = fun _ => (a : ℚ)} {x | G.alexander x = fun _ => (a : ℚ)} ≃+
      supportedHomology D {b | L b = a + c} {b | L b = a + c}) := by
  obtain ⟨f, hf⟩ := exists_gauge_of_anticommuting G S σ hσ
  let Φ : (Equiv.Perm (Fin n) →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ) :=
    (Finsupp.domLCongr e).toLinearMap ∘ₗ
      Finsupp.linearCombination ℤ fun x => single x (f x : ℤ)
  have hΦ : ∀ x b, Φ (single x b) = single (e x) (b * (f x : ℤ)) := fun x b => by
    simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [Finsupp.linearCombination_single, smul_single, smul_eq_mul, Finsupp.domLCongr_single]
  have hcoef : ∀ v x, Φ v (e x) = v x * (f x : ℤ) := fun v x => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, add_mul]
    | single y b =>
      rw [hΦ]
      rcases eq_or_ne y x with rfl | h
      · simp
      · simp [h, e.injective.ne h]
  have hinj : Function.Injective Φ := fun v w h => Finsupp.ext fun x =>
    mul_right_cancel₀ (Units.ne_zero (f x)) (by rw [← hcoef, ← hcoef, h])
  have hcomm : ∀ v, D (Φ v) = Φ (avoidingBoundary ℤ S.sign G.markCells v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x b =>
      rw [hΦ, show single (e x) (b * (f x : ℤ)) = (b * (f x : ℤ)) • single (e x) 1 by
          rw [smul_single, smul_eq_mul, mul_one],
        show single x b = b • single x (1 : ℤ) by rw [smul_single, smul_eq_mul, mul_one],
        map_smul, map_smul, map_smul]
      ext q
      obtain ⟨y, rfl⟩ := e.surjective q
      rw [Finsupp.smul_apply, Finsupp.smul_apply, hcoef, hD, avoidingBoundary_single,
        Finsupp.finsetSum_apply]
      simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finsupp.single_apply, ite_mul,
        zero_mul, mul_ite, mul_zero, Int.cast_id]
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr (by ext r; simp [and_comm, and_left_comm]) fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨⟨hsrc, hav⟩, htgt⟩ := hr
      rw [hf r (fun i => hav _ (Or.inl rfl)) (fun i => hav _ (Or.inr rfl)), hsrc, htgt,
        Units.val_mul, Units.val_mul]
      generalize f x = p
      rcases Int.units_eq_one_or p with rfl | rfl <;> simp [mul_comm]
  have hsupp : (supported ℤ ℤ {x | G.alexander x = fun _ => (a : ℚ)}).map Φ =
      supported ℤ ℤ {b | L b = a + c} := by
    have hlev : ∀ x, e x ∈ {b | L b = a + c} ↔ x ∈ {x | G.alexander x = fun _ => (a : ℚ)} :=
      fun x => by
      simp only [Set.mem_ofPred_eq, hL, add_left_inj, funext_iff,
        G.alexander_eq_totalAlexander fun i j => Subsingleton.elim (G.comp i) (G.comp j),
        Int.cast_inj]
      exact ⟨fun h _ => h, fun h => h (G.comp 0)⟩
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine (Finsupp.mem_supported' ℤ _).2 fun q hq => ?_
      obtain ⟨x, rfl⟩ := e.surjective q
      rw [hcoef, (Finsupp.mem_supported' ℤ v).1 hv x fun h => hq ((hlev x).2 h), zero_mul]
    · intro hw
      refine ⟨Finsupp.equivFunOnFinite.symm fun x => w (e x) * (f x : ℤ),
        (Finsupp.mem_supported' ℤ _).2 fun x hx => ?_, Finsupp.ext fun q => ?_⟩
      · simp [(Finsupp.mem_supported' ℤ w).1 hw _ fun h => hx ((hlev x).1 h)]
      · obtain ⟨x, rfl⟩ := e.surjective q
        rw [hcoef]
        simp [mul_assoc, ← Units.val_mul, Int.units_mul_self]
  obtain ⟨E⟩ := nonempty_cyclesModBoundaries_map_equiv _ D Φ hinj hcomm
    (supported ℤ ℤ {x | G.alexander x = fun _ => (a : ℚ)})
    (supported ℤ ℤ {x | G.alexander x = fun _ => (a : ℚ)})
  rw [hsupp] at E
  exact ⟨E.toAddEquiv⟩

end FarFloer.Signs
