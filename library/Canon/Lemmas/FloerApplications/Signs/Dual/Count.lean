/-
Signed counts of the turned system.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.System
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# The counts of the turned system

A rigid disc and the turned one have signs that differ by `-1` and by the sign of the levels of
their ends, so the signed counts for the turned system and the reversed path are the transposed
ones up to these signs.

## Main results

* `FarFloer.Signs.diskSign_turnedOrientation`: the signs of turned orbits.
* `FarFloer.Signs.signedCount_turnedOrientation`: the transposed counts.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ)
  {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
  (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) (h' : MapsTo revPath 𝒥' 𝒥)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}

/-- **The sign of a turned orbit.** -/
theorem diskSign_turnedOrientation (hJ : J ∈ 𝒥) (hJ' : revPath J ∈ 𝒥')
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (turnedOrientation o hF h𝒥 h').diskSign (x := swapPoint Tα Tβ y) (y := swapPoint Tα Tβ x)
        (revPath J) (Duality.classEquiv φ) (Duality.halfTurn '' O) =
      -turnSign (levelSum F x) (levelSum F y) * o.diskSign J φ O := by
  set c := turnSign (levelSum F (x : X)) (levelSum F (y : X))
  set o' := turnedOrientation o hF h𝒥 h'
  have hc : c * c = 1 := by
    rcases turnSign_eq_one_or (levelSum F x) (levelSum F y) with e | e <;> simp [c, e]
  have hm : ∀ r : StripRep d X, r.IsOver φ →
      MapsTo (r.operator J) (stripSections d) (stripTargets d) := fun r hr ξ hξ =>
    ((h𝒥 J hJ).realises two_lt_four four_ne_top hF hr).mapsTo ⟨ξ, hξ⟩
  have hto : ∀ ε, o.HasDiskSign J φ O ε → o'.HasDiskSign (x := swapPoint Tα Tβ y)
      (y := swapPoint Tα Tβ x) (revPath J) (Duality.classEquiv φ) (Duality.halfTurn '' O)
      (-c * ε) := fun ε h => by
    refine hasDiskSign_turn hJ' hm (c := c) (fun r b _ _ => ?_) h
    show c * o.sign (x := x) (y := y) (Duality.classEquiv (Duality.classEquiv φ))
      (revPath (revPath J)) (turnRep (turnRep r)) (turnBorder (turnBorder b)) = _
    rw [classEquiv_classEquiv, revPath_revPath, turnRep_turnRep, turnBorder_turnBorder]
  have hfrom : ∀ ε, o'.HasDiskSign (x := swapPoint Tα Tβ y) (y := swapPoint Tα Tβ x) (revPath J)
      (Duality.classEquiv φ) (Duality.halfTurn '' O) ε → o.HasDiskSign J φ O (-c * ε) :=
    fun ε h => by
      have hm' : ∀ r : StripRep d X, r.IsOver (Duality.classEquiv φ) →
          MapsTo (r.operator (revPath J)) (stripSections d) (stripTargets d) := fun r hr => by
        have hr' := isOver_turnRep hr
        rw [classEquiv_classEquiv] at hr'
        have := mapsTo_turnRep (hm _ hr')
        rwa [turnRep_turnRep] at this
      have := hasDiskSign_turn (o := o') (o' := o) (c := c)
        (by rwa [revPath_revPath]) hm' (fun r b _ _ => by
          show _ = c * (c * o.sign (x := x) (y := y) (Duality.classEquiv (Duality.classEquiv φ))
            (revPath (revPath J)) (turnRep r) (turnBorder b))
          rw [← mul_assoc, hc, one_mul]
          rfl) h
      rw [image_image, image_congr (fun u _ => Duality.halfTurn_halfTurn u), image_id',
        revPath_revPath] at this
      exact (congrArg (fun ψ => o.HasDiskSign J ψ O (-c * ε)) (classEquiv_classEquiv φ)).mp this
  by_cases h : ∃ ε, o.HasDiskSign J φ O ε
  · obtain ⟨ε, hε⟩ := h
    rw [diskSign_eq o hε, diskSign_eq o' (hto ε hε)]
  · simp only [not_exists] at h
    have h0 : ∀ ε, ¬ o'.HasDiskSign (x := swapPoint Tα Tβ y) (y := swapPoint Tα Tβ x) (revPath J)
        (Duality.classEquiv φ) (Duality.halfTurn '' O) ε := fun ε hε => h _ (hfrom ε hε)
    simp [CoherentOrientation.diskSign, h, h0]

/-- **The counts of the turned system** are the transposed counts up to a sign of the ends. -/
theorem signedCount_turnedOrientation (hJ : J ∈ 𝒥) (hJ' : revPath J ∈ 𝒥')
    {P : WhitneyClass Tα Tβ (x : X) y → Prop}
    {P' : WhitneyClass Tβ Tα (swapPoint Tα Tβ y : X) (swapPoint Tα Tβ x) → Prop}
    (hP : ∀ φ, P' (Duality.classEquiv φ) ↔ P φ) :
    (turnedOrientation o hF h𝒥 h').signedCount (revPath J) (swapPoint Tα Tβ y)
        (swapPoint Tα Tβ x) P' =
      -turnSign (levelSum F x) (levelSum F y) * o.signedCount J x y P := by
  have hinj : Function.Injective fun O : Set C(Metric.closedBall (0 : ℂ) 1, X) =>
      Duality.halfTurn '' O :=
    image_injective.2 (Function.LeftInverse.injective Duality.halfTurn_halfTurn)
  simp only [CoherentOrientation.signedCount]
  rw [mul_finsum]
  refine (finsum_comp_equiv (Duality.classEquiv (Tα := Tα) (Tβ := Tβ) (x := (x : X))
    (y := (y : X)))).symm.trans (finsum_congr fun φ => ?_)
  by_cases h : P φ
  · rw [if_pos h, mul_finsum_mem]
    refine (if_pos ((hP φ).2 h)).trans ((finsum_mem_congr
      (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin d → ℂ) (J := J) (x := (x : X))
        (y := (y : X)) (φ := φ)) fun _ _ => rfl).trans ((finsum_mem_image hinj.injOn).trans ?_))
    exact finsum_congr fun O => finsum_congr fun _ =>
      diskSign_turnedOrientation o hF h𝒥 h' hJ hJ' φ O
  · rw [if_neg h, mul_zero]
    exact if_neg fun e => h ((hP φ).1 e)

omit [T2Space X] in
/-- An orbit with a sign joins crossings of levels of different parities. -/
theorem even_one_add_levels_of_diskSign_ne_zero {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} (hF : F.ExtendsLocally)
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) (h : o.diskSign J φ O ≠ 0) :
    Even (1 + levelSum F x + levelSum F y) := by
  obtain ⟨ε, hJ, -, u, -, r, b, hr, -, -, hm0, hn1, hb, -⟩ : ∃ ε, o.HasDiskSign J φ O ε := by
    by_contra hne
    exact h (by simp [CoherentOrientation.diskSign, not_exists.1 hne])
  simpa [hm0, hn1] using even_index_add_levels hF (h𝒥 J hJ) hr.1 hb

/-- **The counts of the turned system up to signs of the sources**: the transposed counts times
signs of the crossings that change along them. -/
theorem exists_signs_signedCount_turnedOrientation :
    ∃ s : ↥(Tα ∩ Tβ) → ℤˣ, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X), J ∈ 𝒥 → revPath J ∈ 𝒥' →
      ∀ (x y : ↥(Tα ∩ Tβ)) (P : WhitneyClass Tα Tβ (x : X) y → Prop)
        (P' : WhitneyClass Tβ Tα (swapPoint Tα Tβ y : X) (swapPoint Tα Tβ x) → Prop),
        (∀ φ, P' (Duality.classEquiv φ) ↔ P φ) →
          (turnedOrientation o hF h𝒥 h').signedCount (revPath J) (swapPoint Tα Tβ y)
              (swapPoint Tα Tβ x) P' = (s x : ℤ) * o.signedCount J x y P ∧
            (o.signedCount J x y P ≠ 0 → s y = -s x) := by
  refine ⟨fun x => if Odd (levelSum F (x : X)) then 1 else -1,
    fun J hJ hJ' x y P P' hP => ?_⟩
  rw [signedCount_turnedOrientation o hF h𝒥 h' hJ hJ' hP]
  rcases eq_or_ne (o.signedCount J x y P) 0 with h0 | h0
  · simp [h0]
  obtain ⟨φ, hφ⟩ := not_forall.1 fun hall => h0 <| finsum_eq_zero_of_forall_eq_zero hall
  split_ifs at hφ with hPφ
  · obtain ⟨O, -, hO⟩ := exists_ne_zero_of_finsum_mem_ne_zero hφ
    have he := even_one_add_levels_of_diskSign_ne_zero o hF h𝒥 hO
    rcases Int.even_or_odd (levelSum F (x : X)) with hx | hx <;>
      rcases Int.even_or_odd (levelSum F (y : X)) with hy | hy <;>
      simp_all [turnSign, Int.even_add, ← Int.not_even_iff_odd]
  · exact absurd rfl hφ

end FarFloer.Signs

end
