/-
The systems of orientations of framed tori in the two orders.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.Dual.FlipRight
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.TurnedTamed
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscHalfTurn

/-!
# Framed tori in the two orders

Framed tori orient the discs between them.  The half turn of a disc is a disc between the tori in
the other order, and framed tori in this order orient it, too.  For coordinate frames the two signs
of a disc differ by signs at the generators and by a sign that changes along the disc.

## Main results

* `FarFloer.Signs.exists_hasSignRatio_turnedOrientation`: the turned system of coordinate frames.
* `FarFloer.Signs.diskSign_halfTurn_eq_turnedOrientation`: the signs of half turned orbits.
* `FarFloer.Signs.IsCoordinateSystem.exists_diskSign_halfTurn`: **the signs of half turned discs**
  on a pointed diagram.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory FloerTheory.RectangleSigns FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- Over a class from a crossing to itself the two orientations are the same. -/
private theorem hasSignRatio_turned_loop {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
    {F : FramedTori (d := d) Tβ Tα} {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    (hF : F.ExtendsLocally) (hR : (reversedTori F).ExtendsLocally) {x : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) x) :
    HasSignRatio (turnedOrientation (orientationOfSigns hsys hins hF fun _ h => h) hF
      (fun _ h => h) fun _ h => isTamedPath_revPath h)
        (orientationOfSigns hsys hins hR fun _ h => h) φ 1 := by
  intro J r hJ hr b hb
  have hJ' : IsTamedPath Tβ Tα (revPath J) := isTamedPath_revPath hJ
  have hr' := isOver_turnRep hr
  have hb' : (turnBorder b).IsFraming ((turnRep r).operator (revPath J)) (stripSections d)
      (stripTargets d) (stripForms d) :=
    (FarFloer.Signs.turnChange d).isFraming (intertwines_turnRep_swap hF hJ' hr) hb
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr'
  have e := orientationSign_turn_eq hsys hF (c := 1) (gauge_shift_index hF hJ' hr' hG hb').symm
    (fun S f hS hf => (flip_shiftEnd_self hsys hins (F.isGeneric _ ⟨x.2.2, x.2.1⟩) k hS hf).trans
      (one_mul _).symm) hJ' ((revPath_revPath J).symm ▸ hJ) hr' hb' rfl
  rw [revPath_revPath, turnRep_turnRep, turnBorder_turnBorder] at e
  have ht : turnSign (levelSum F (x : X)) (levelSum F (x : X)) = 1 :=
    if_neg fun h => Int.not_even_iff_odd.2 h.1 h.2
  show orientationSign sgn (reversedTori F) x x J r b = _ * (turnSign _ _ *
    orientationSign sgn F x x (revPath J) (turnRep r) (turnBorder b))
  rw [e, ht]
  simp

/-- The sign of a level from a sign of two levels of different parities. -/
private theorem eq_negOnePow_mul {a b X Y : ℤ} (h : Y = -turnSign b a * X)
    (h0 : X ≠ 0 → Even (1 + b + a)) : X = a.negOnePow * Y := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [h, mul_zero, mul_zero]
  have h2 := h0 hX
  rcases Int.even_or_odd a with ha | ha
  · have hb : Odd b := by
      rw [← Int.not_even_iff_odd]
      exact fun hb => by simp [Int.even_add, ha, hb] at h2
    simp [h, turnSign, ha, hb, Int.negOnePow_even]
  · simp [h, turnSign, Int.not_even_iff_odd.2 ha, Int.negOnePow_odd _ ha]

/-- The signs of half turned orbits are those in the turned system, times a sign of the level. -/
theorem diskSign_halfTurn_eq_turnedOrientation {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
    {F : FramedTori (d := d) Tβ Tα} (hF : F.ExtendsLocally)
    (o : CoherentOrientation {J | IsTamedPath Tβ Tα J} Tβ Tα)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ J) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    o.diskSign (x := swapPoint _ _ y) (y := swapPoint _ _ x) (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      (levelSum F (x : X)).negOnePow *
        (turnedOrientation o hF (fun _ h => h) (𝒥' := {J | IsTamedPath Tα Tβ J})
          fun _ h => isTamedPath_revPath h).diskSign J φ O := by
  have h := diskSign_turnedOrientation o hF (fun _ h => h) (𝒥' := {J | IsTamedPath Tα Tβ J})
    (fun _ h => isTamedPath_revPath h) (x := swapPoint _ _ y) (y := swapPoint _ _ x)
    (isTamedPath_revPath hJ) (isTamedPath_revPath (isTamedPath_revPath hJ))
    (Duality.classEquiv φ) (Duality.halfTurn '' O)
  rw [image_image, image_congr (fun u _ => Duality.halfTurn_halfTurn u), image_id',
    revPath_revPath] at h
  exact eq_negOnePow_mul ((congrArg (fun ψ => CoherentOrientation.diskSign _ J ψ O)
    (classEquiv_classEquiv φ)).symm.trans h)
      fun h0 => even_one_add_levels_of_diskSign_ne_zero _ hF (fun _ h => h) h0

section Families

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  [NeZero d] {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)

include ha hb hab has hbs

/-- **Coordinate frames of the two tori in the other order**, turned, orient the discs as a given
coordinate system does, up to signs at the generators. -/
theorem exists_hasSignRatio_turnedOrientation {o : CoherentOrientation
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J} (torus (range ∘ a))
      (torus (range ∘ b))} (ho : IsCoordinateSystem o)
    {F : FramedTori (d := d) (torus (range ∘ b)) (torus (range ∘ a))} (hF : F.ExtendsLocally)
    (hFb : IsCoordinateFrame (torus (range ∘ b)) F.frameα)
    (hFa : IsCoordinateFrame (torus (range ∘ a)) F.frameβ) :
    ∃ μ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤˣ, ∀ (x y : ↥(torus (range ∘ a) ∩
        torus (range ∘ b))) (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y),
      HasSignRatio o (turnedOrientation (orientationOfSigns hsys hins hF fun _ h => h) hF
        (fun _ h => h) fun _ h => isTamedPath_revPath h) φ (μ x * μ y) := by
  by_cases hJ : ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
    IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J
  swap
  · exact ⟨1, fun _ _ _ J _ h => (hJ ⟨J, h⟩).elim⟩
  have hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexPath d (SymmetricProductSpace S d)) := hJ.choose_spec.complex
  have hR : (reversedTori F).ExtendsLocally := hF.symm
  set o₁ := turnedOrientation (orientationOfSigns hsys hins hF fun _ h => h) hF (fun _ h => h)
    (𝒥' := {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J})
    fun _ h => isTamedPath_revPath h
  obtain ⟨μ, hμ⟩ := exists_hasSignRatio_of_isCoordinateSystem ha hb hab has hbs ho
    (isCoordinateSystem_orientationOfSigns hsys hins hR hFa hFb)
  obtain ⟨χ, hχ, hmul, -⟩ := exists_ratio_character ha hb hab has hbs (fun _ h => h)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_tamed h₀ h₁) hI (fun _ _ _ => rfl) o₁
    (orientationOfSigns hsys hins hR fun _ h => h)
  obtain ⟨ν, hν⟩ := exists_signs_of_loops hmul fun x φ => by
    obtain ⟨-, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori ha hb hab has hbs) hR
      x.2 x.2 φ 0
    obtain ⟨b, hb⟩ := hI.exists_framing hR hr
    exact (hχ φ _ r hI hr).unique (hasSignRatio_turned_loop hsys hins hF hR φ _ r hI hr) hI hr hb
  refine ⟨fun x => μ x * ν x, fun x y φ J r hJ hr b hb => ?_⟩
  have e := (hχ φ J r hJ hr b hb).symm.trans (hμ x y φ J r hJ hr b hb)
  rw [hν] at e
  push_cast at e ⊢
  linear_combination (ν x * ν y : ℤ) * e - (o₁.sign φ J r b * ν y ^ 2 : ℤ) *
    Int.units_coe_mul_self (ν x) - (o₁.sign φ J r b : ℤ) * Int.units_coe_mul_self (ν y)

end Families

variable {P : PointedDiagram}

/-- **The signs of half turned discs** in coordinate frames of the two tori in the other order.
They are those of a given coordinate system, up to signs at the generators and a sign that changes
along each disc. -/
theorem IsCoordinateSystem.exists_diskSign_halfTurn {o : TwistedInfinity.TamedSystem P}
    (ho : IsCoordinateSystem o) {sgn : (Fin P.d → ℝ) → (Fin P.d → ℝ) →
      (ℝ × ℝ → (Fin P.d → ℂ) →L[ℝ] (Fin P.d → ℂ)) → StripBorder P.d → ℤ}
    (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    {F : FramedTori (d := P.d) (torus (range ∘ P.upper)) (torus (range ∘ P.lower))}
    (hF : F.ExtendsLocally) (hFα : IsCoordinateFrame (torus (range ∘ P.upper)) F.frameα)
    (hFβ : IsCoordinateFrame (torus (range ∘ P.lower)) F.frameβ) :
    ∃ μ ν : P.Generator → ℤˣ, ∀ {J} {x y : P.Generator} {φ : Cls P.lower P.upper x y}
      {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)},
      IsTamedPath (torus (range ∘ P.lower)) (torus (range ∘ P.upper)) J →
        o.diskSign (x := x) (y := y) J φ O ≠ 0 → ν y = -ν x ∧
          (orientationOfSigns hsys hins hF fun _ h => h).diskSign (x := swapPoint _ _ y)
            (y := swapPoint _ _ x) (revPath J) (Duality.classEquiv φ) (Duality.halfTurn '' O) =
              μ x * μ y * ν x * o.diskSign (x := x) (y := y) J φ O := by
  have : NeZero P.d := ⟨P.d_pos.ne'⟩
  obtain ⟨μ, hμ⟩ := exists_hasSignRatio_turnedOrientation P.isCurveFamily_lower
    P.isCurveFamily_upper P.crosses P.contMDiff_lower P.contMDiff_upper hsys hins ho hF hFα hFβ
  refine ⟨μ, fun x => (levelSum F (x : SymmetricProductSpace P.Surface P.d)).negOnePow,
    fun {J x y φ O} hJ h => ?_⟩
  have h1 := (diskSign_halfTurn_eq_turnedOrientation hF
    (orientationOfSigns hsys hins hF fun _ h => h) hJ φ O).trans (congrArg _
      (diskSign_eq_mul_of_hasSignRatio (hμ x y φ) J O))
  refine ⟨?_, h1.trans (by push_cast; ring)⟩
  have h3 := Int.negOnePow_even _ (even_one_add_levels_of_diskSign_ne_zero _ hF (fun _ h => h)
    (h1.trans_ne (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) h))))
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_one, neg_one_mul] at h3
  exact neg_eq_iff_eq_neg.1 ((mul_eq_one_iff_eq_inv.1 h3).trans (Int.units_inv_eq_self _))

end FarFloer.Signs
