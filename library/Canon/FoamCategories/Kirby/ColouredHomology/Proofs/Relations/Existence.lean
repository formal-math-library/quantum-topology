/-
Cabling functors along every tube.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Family
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorCabling
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Presentation
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value

/-!
# Cabling functors exist

The family of the cables is exact and its maps are those of shells over births, deaths and handled
cylinders, so it gives a cabling functor along the tube.

## Main results

* `FoamCat.KirbyColour.exists_isCablingFunctor_of_relations`: cabling functors.
-/

open CategoryTheory
open scoped Manifold DirectSum

noncomputable section

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  (A : Lasagna.Theory.{0} k 2) (x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

omit [CharZero k] in
/-- A shell whose map is that of a generator has its images. -/
theorem isShellImage_of_totalMap {K K' : Lasagna.SphereLink}
    (E : Lasagna.Diagram (fun _ : Unit => K) K') {p q : ℤ × ℤ} (v : A.space K p) (w : A.space K' q)
    (h : A.totalMap E (DirectSum.of (fun r => A.space K r) p v) =
      DirectSum.of (fun r => A.space K' r) q w) : IsShellImage E v w :=
  (A.totalMap_of E p v).symm.trans h

/-- **Cabling functors exist**, given the circle, the neck and handles that are two dots. -/
theorem exists_isCablingFunctor_of_relations (hA : A.IsKhRTwo)
    (hH : ∀ (m : Fin n → ℕ) (a : Parallel m), ∃ S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      IsHandledCylinder T m a S ∧ E.IsShellOver S ∧
        A.totalMap E = (2 : k) • parallelDot T A a x)
    (hcircle : ∀ {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) (hm : addPair m i = m'),
      deathMap A T hj hm ∘ₗ birthMap A T hj hm = (2 : k) • LinearMap.id)
    (hneck : ∀ {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) (hm : addPair m i = m')
      (h₀ : j < m' i) (h₁ : j + 1 < m' i),
      parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x + parallelDot T A ⟨i, ⟨j + 1, h₁⟩⟩ x =
        (birthMap A T hj hm ∘ₗ deathMap A T hj hm) ∘ₗ parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x +
          parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x ∘ₗ (birthMap A T hj hm ∘ₗ deathMap A T hj hm))
    (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    ∃ Φ : MultilinearFunctor k n, IsCablingFunctor A T Φ d := by
  refine exists_isCablingFunctor_of_genFamily T A (cableFamily T A x d)
    (isExact_cableFamily T A x d hA hcircle hneck) d (fun t m p => LinearEquiv.refl k _)
    (fun t m i j hj => ?_) (fun t m i j hj => ?_) fun t m a => ?_
  · obtain ⟨q, l, y, h, S, E, hS, hE, hmap⟩ := exists_birth_shell A T hj
    have hn : j + DottedTLGen.cup.dom + (m i - j) = m i := by
      simp only [DottedTLGen.dom]; omega
    have hm : j + DottedTLGen.cup.cod + (m i - j) = addPair m i i := by
      simp only [DottedTLGen.cod, addPair, Pi.add_apply, Pi.single_eq_same]; omega
    have ho : ∀ l, l ≠ i → t l = t l ∧ m l = addPair m i l :=
      fun l h => ⟨rfl, by simp [addPair, h]⟩
    have hd : DottedTLGen.degree .cup = t i - t i := (sub_self _).symm
    refine ⟨hn, hm, hd, ho, S, E, hS, hE,
      fun p v => isShellImage_of_totalMap A E _ _ ?_⟩
    rw [hmap, h.map_eq_birthMap A T rfl]
    exact genMap_of_cableFamily T A x d hn hm hd ho p v
  · obtain ⟨q, l, y, h, S, E, hS, hE, hmap⟩ := exists_death_shell A T hj
    have hn : j + DottedTLGen.cap.dom + (m i - j) = addPair m i i := by
      simp only [DottedTLGen.dom, addPair, Pi.add_apply, Pi.single_eq_same]; omega
    have hm : j + DottedTLGen.cap.cod + (m i - j) = m i := by
      simp only [DottedTLGen.cod]; omega
    have ho : ∀ l, l ≠ i → t l = t l ∧ addPair m i l = m l :=
      fun l h => ⟨rfl, by simp [addPair, h]⟩
    have hd : DottedTLGen.degree .cap = t i - t i := (sub_self _).symm
    refine ⟨hn, hm, hd, ho, S, E, hS, hE,
      fun p v => isShellImage_of_totalMap A E _ _ ?_⟩
    rw [hmap, h.map_flip_eq_deathMap A T rfl]
    exact genMap_of_cableFamily T A x d hn hm hd ho p v
  · obtain ⟨S, E, hS, hE, hmap⟩ := hH m a
    have hn : (a.2 : ℕ) + DottedTLGen.dot.dom + (m a.1 - 1 - a.2) = m a.1 := by
      have := a.2.isLt
      simp only [DottedTLGen.dom]; omega
    have hd : DottedTLGen.degree .dot = t a.1 - (t - Pi.single a.1 2 : Fin n → ℤ) a.1 := by
      simp [DottedTLGen.degree]
    have ho : ∀ l, l ≠ a.1 → t l = (t - Pi.single a.1 2 : Fin n → ℤ) l ∧ m l = m l :=
      fun l h => ⟨by simp [h], rfl⟩
    refine ⟨hn, hn, hd, ho, S, E, hS, hE,
      fun p v => isShellImage_of_totalMap A E _ _ ?_⟩
    rw [hmap, LinearMap.smul_apply, DirectSum.of_smul]
    exact congrArg _ (genMap_of_cableFamily T A x d (t₁ := t - Pi.single a.1 2) hn hn hd ho p v)

end FoamCat.KirbyColour

end
