/-
Births, deaths and dots of parallels in the values of a cabling functor.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Dots
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Cabling
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.GeneratorShells
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.NeckMaps

/-!
# The operators of the parallels in a cabling functor

If all shells over each generator have one map and some handled cylinder on each parallel acts as
twice a dot, a cabling functor sends cups, caps and dots to the births, deaths and dots of the
parallels.  The neck relation between neighbouring parallels is then that of the dotted
Temperley–Lieb category.

## Main results

* `FoamCat.KirbyColour.HasDottedHandles A T x`: handled cylinders act as twice a dot.
* `FoamCat.KirbyColour.totalMap_eq_birthMap`, `totalMap_eq_deathMap`: the shells of generators.
* `FoamCat.KirbyColour.IsCablingFunctor.exists_operatorIso`: the values on generators.
* `FoamCat.KirbyColour.IsCablingFunctor.parallelDot_add_parallelDot`: the neck of two parallels.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {k : Type} [Field k] [CharZero k] {p₀ : ℤ × ℤ}

/-- On each parallel some shell over a handled cylinder acts as twice the dot of the label `x`. -/
abbrev HasDottedHandles (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L)
    (x : A.space Lasagna.roundUnknot p₀) : Prop :=
  ∀ (m : Fin n → ℕ) (a : Parallel m), ∃ S,
    ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      IsHandledCylinder T m a S ∧ E.IsShellOver S ∧
        A.totalMap E = (2 : k) • parallelDot T A a x

variable {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L} {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

variable {x : A.space Lasagna.roundUnknot p₀} {Φ : MultilinearFunctor k n}
  {d : (Fin n → ZMod 2) → ℤ × ℤ}

/-- **The values of a cabling functor on generators** are the births, deaths and dots. -/
theorem IsCablingFunctor.exists_operatorIso (hU : HasUniqueGeneratorShells A T)
    (hdot : HasDottedHandles A T x) (hΦ : IsCablingFunctor A T Φ d) :
    ∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
        A.space (framedCable T m) (cableDegree t m p d),
      (∀ t m i j, ∀ hj : j ≤ m i, ∀ p y,
        birthMap A T hj rfl (DirectSum.of (fun q => A.space (framedCable T m) q) _ (η t m p y)) =
          DirectSum.of (fun q => A.space (framedCable T (addPair m i)) q) _
            (η t (addPair m i) p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom y))) ∧
      (∀ t m i j, ∀ hj : j ≤ m i, ∀ p y,
        deathMap A T hj rfl (DirectSum.of (fun q => A.space (framedCable T (addPair m i)) q) _
            (η t (addPair m i) p y)) =
          DirectSum.of (fun q => A.space (framedCable T m) q) _
            (η t m p ((Φ.toFunctor.map (capAt t m i j hj) p).hom y))) ∧
      ∀ t m, ∀ a : Parallel m, ∀ p y,
        parallelDot T A a x (DirectSum.of (fun q => A.space (framedCable T m) q) _ (η t m p y)) =
          DirectSum.of (fun q => A.space (framedCable T m) q) _
            (η (t - Pi.single a.1 2) m p ((Φ.toFunctor.map (dotAt t m a) p).hom y)) := by
  obtain ⟨η, hu, ha, hh⟩ := hΦ.exists_cableIso
  refine ⟨η, fun t m i j hj p y => ?_, fun t m i j hj p y => ?_, fun t m a p y => ?_⟩
  · obtain ⟨S, E, hS, hE, hx⟩ := hu t m i j hj
    rw [← totalMap_eq_birthMap hU hS hE]
    exact (hx p y).totalMap_of_eq
  · obtain ⟨S, E, hS, hE, hx⟩ := ha t m i j hj
    rw [← totalMap_eq_deathMap hU hS hE]
    exact (hx p y).totalMap_of_eq
  · obtain ⟨S, E, hS, hE, hx⟩ := hh t m a
    obtain ⟨S', E', hS', hE', e⟩ := hdot m a
    have h := (hx p y).totalMap_of_eq
    rw [hU.handle _ _ _ _ _ _ hS hE hS' hE', e, LinearMap.smul_apply,
      ← DirectSum.lof_eq_of k (ℤ × ℤ) (fun q => A.space (framedCable T m) q)
        (cableDegree (t - Pi.single a.1 2) m p d), map_smul, DirectSum.lof_eq_of] at h
    exact smul_right_injective _ (two_ne_zero : (2 : k) ≠ 0) h

/-- **The dots of two neighbouring parallels add up to the two dotted turnbacks.** -/
theorem IsCablingFunctor.parallelDot_add_parallelDot (hU : HasUniqueGeneratorShells A T)
    (hdot : HasDottedHandles A T x) (hΦ : IsCablingFunctor A T Φ d) (hj : j ≤ m i) :
    parallelDot T A (pairParallel hj false) x + parallelDot T A (pairParallel hj true) x =
      birthMap A T hj rfl ∘ₗ deathMap A T hj rfl ∘ₗ parallelDot T A (pairParallel hj false) x +
        parallelDot T A (pairParallel hj false) x ∘ₗ birthMap A T hj rfl ∘ₗ
          deathMap A T hj rfl := by
  obtain ⟨η, hu, ha, hd⟩ := hΦ.exists_operatorIso hU hdot
  refine DirectSum.linearMap_ext k fun q => LinearMap.ext fun v => ?_
  obtain ⟨p, rfl⟩ : ∃ p, cableDegree 0 (addPair m i) p d = q :=
    ⟨q + d fun l => ((addPair m i l : ℕ) : ZMod 2), by simp [cableDegree]⟩
  obtain ⟨y, rfl⟩ := (η 0 (addPair m i) p).surjective v
  simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.lof_eq_of]
  have h₁ : j < addPair m i i := (pairParallel hj false).2.isLt
  have h₂ : j + 1 < addPair m i i := (pairParallel hj true).2.isLt
  have hn := congrFun (Φ.map_neck 0 m i j hj h₁ h₂) p
  change Φ.toFunctor.map (dotAt 0 _ ⟨i, ⟨j, h₁⟩⟩) p +
      Φ.toFunctor.map (dotAt 0 _ ⟨i, ⟨j + 1, h₂⟩⟩) p =
    Φ.toFunctor.map (dotAt 0 _ ⟨i, ⟨j, h₁⟩⟩) p ≫ Φ.toFunctor.map (capAt _ m i j hj) p ≫
        Φ.toFunctor.map (cupAt _ m i j hj) p +
      Φ.toFunctor.map (capAt 0 m i j hj) p ≫ Φ.toFunctor.map (cupAt 0 m i j hj) p ≫
        Φ.toFunctor.map (dotAt 0 _ ⟨i, ⟨j, h₁⟩⟩) p at hn
  have h := congrArg (fun f => DirectSum.of (fun q => A.space (framedCable T (addPair m i)) q)
    (cableDegree (0 - Pi.single i 2) (addPair m i) p d)
      (η ((0 : Fin n → ℤ) - Pi.single i 2) (addPair m i) p (f.hom y))) hn
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.add_apply,
    map_add] at h
  rw [hd, hd, ha, hu, ha, hu, hd]
  exact h

end FoamCat.KirbyColour

end
