import Canon.AlgebraicTopology.InstantonFloer.Singular.Reduced
import Canon.Lemmas.InstantonFloer.TorusBasedLink
import Canon.Lemmas.Manifold.FramingWinding

/-!
# Tests for auxiliary data, lifts of singular links to `blink^`, and oriented based links
-/

namespace InstantonFloer

/-- The system with one choice at each object and the signs `±1`, composed by multiplication. -/
def AuxiliaryData.signs : AuxiliaryData where
  Metrics _ := PUnit
  Perturbations _ := PUnit
  Basepoints _ := PUnit
  nonempty_metrics _ := inferInstance
  nonempty_perturbations _ := inferInstance
  nonempty_basepoints _ := inferInstance
  IOr _ _ _ := ℤˣ
  ne_neg _ _ _ o := by rcases Int.units_eq_one_or o with rfl | rfl <;> decide
  eq_or_eq_neg _ _ _ o o' := by
    rcases Int.units_eq_one_or o with rfl | rfl <;>
      rcases Int.units_eq_one_or o' with rfl | rfl <;> decide
  card_eq_two _ _ _ := by simp [Nat.card_eq_fintype_card]
  compose := fun {_ _ _ _ _} _ {_ _ _} o₁ o₂ => o₁ * o₂
  unit _ _ := 1
  compose_neg_left := fun {_ _ _ _ _} _ {_ _ _} o₁ o₂ => neg_mul o₁ o₂
  compose_neg_right := fun {_ _ _ _ _} _ {_ _ _} o₁ o₂ => mul_neg o₁ o₂
  compose_assoc := fun {_ _ _ _ _ _ _ _ _ _} _ _ _ _ {_ _ _ _} o₁ o₂ o₃ => mul_assoc o₁ o₂ o₃
  compose_unit _ _ _ _ _ := one_mul 1

/-- Every object of `blink` underlies an object of `blink^`. -/
theorem SingularLinkHat.exists_toSingularLink (A : AuxiliaryData) (X : SingularLink) :
    ∃ Y : SingularLinkHat A, Y.toSingularLink = X :=
  ⟨⟨X, (A.nonempty_metrics X).some, (A.nonempty_perturbations X).some,
    (A.nonempty_basepoints X).some⟩, rfl⟩

/-- In every system a morphism of `blink` has exactly two lifts between given objects of
`blink^`. -/
theorem AuxiliaryData.natCard_iOr (A : AuxiliaryData) {X₁ X₀ : SingularLinkHat A}
    (c : SingularLinkCobordism X₁.1 X₀.1) :
    Nat.card (A.IOr c X₁.basepointConn X₀.basepointConn) = 2 :=
  A.card_eq_two c _ _

section OrientedBasedLink

open Manifold Set Topology

variable (X : OrientedBasedLink) (y : X.link)

/-- Every point of an oriented link has positive tangent vectors. -/
theorem OrientedBasedLink.positive_nonempty : (X.positive y).Nonempty := by
  obtain ⟨τ, -, -, hpos⟩ := X.exists_tangent
  rw [hpos]
  exact ⟨τ y, 1, mem_Ioi.2 one_pos, one_smul _ _⟩

/-- A positive tangent vector is not zero, and the positive tangent vectors at its point are its
positive multiples. -/
theorem OrientedBasedLink.positive_eq_of_mem {u : TangentSpace (𝓡 3) (y : X.Y)}
    (hu : u ∈ X.positive y) : u ≠ 0 ∧ X.positive y = (fun c : ℝ => c • u) '' Ioi 0 := by
  obtain ⟨τ, -, hτ, hpos⟩ := X.exists_tangent
  rw [hpos] at hu
  obtain ⟨a, ha : 0 < a, rfl⟩ := hu
  refine ⟨smul_ne_zero ha.ne' (hτ y).1, ?_⟩
  rw [hpos]
  ext w
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c / a, div_pos hc ha, by simp [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c * a, mul_pos hc ha, mul_smul _ _ _⟩

/-- A tangent vector and its negative are not both positive. -/
theorem OrientedBasedLink.neg_notMem_positive {u : TangentSpace (𝓡 3) (y : X.Y)}
    (hu : u ∈ X.positive y) : -u ∉ X.positive y := by
  obtain ⟨h0, h⟩ := X.positive_eq_of_mem y hu
  rw [h]
  rintro ⟨c, hc : 0 < c, hcu : c • u = -u⟩
  have h1 : (c + 1) • u = 0 := by rw [add_smul, one_smul, hcu, neg_add_cancel]
  exact (smul_eq_zero.1 h1).elim (by positivity) h0

/-- **A circle has exactly two orientations.**  For the circle of the points `(t, 0, 0)` of the
flat three-torus the positive tangent vectors are the positive multiples of the first coordinate
vector, at every point, or those of its negative, at every point. -/
theorem exists_orientedBasedLink_torus_iff
    (P : ∀ y : TorusAxis.basedLink.link, Set (TangentSpace (𝓡 3) (y : TorusAxis.basedLink.Y))) :
    (∃ X : OrientedBasedLink, X.toBasedLink = TorusAxis.basedLink ∧ HEq X.positive P) ↔
      ∃ s : ℤˣ, ∀ y, P y = (fun c : ℝ =>
        c • ((s : ℤ) : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) '' Ioi 0 := by
  constructor
  · rintro ⟨⟨B, Q, hQ⟩, h, hQP⟩
    obtain rfl : B = TorusAxis.basedLink := h
    obtain rfl := eq_of_heq hQP
    obtain ⟨τ, hc, hτ, hpos⟩ := id hQ
    let f : TorusAxis.basedLink.link → EuclideanSpace ℝ (Fin 3) := fun y => τ y
    have hf : Continuous fun y => f y 0 :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        FlatTorus.continuous_tangentBundle_snd).comp hc
    have hv : ∀ y, f y = f y 0 • EuclideanSpace.single 0 1 := fun y => by
      obtain ⟨-, γ, -, hγ, hd⟩ := hτ y
      exact TorusAxis.eq_smul_of_hasMFDerivAt hγ hd
    have hne : ∀ y, f y 0 ≠ 0 := fun y h0 => (hτ y).1 (by
      have := hv y
      rwa [h0, zero_smul] at this)
    have key : ∀ s : ℤˣ, (∀ y, 0 < ((s : ℤ) : ℝ) * f y 0) → ∀ y, Q y = (fun c : ℝ =>
        c • ((s : ℤ) : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) '' Ioi 0 :=
      fun s hs y => by
      refine ((⟨TorusAxis.basedLink, Q, hQ⟩ : OrientedBasedLink).positive_eq_of_mem y
        (u := ((s : ℤ) : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ?_).2
      change _ ∈ Q y
      rw [hpos]
      refine ⟨(((s : ℤ) : ℝ) * f y 0)⁻¹, inv_pos.2 (hs y), ?_⟩
      change (((s : ℤ) : ℝ) * f y 0)⁻¹ • f y = ((s : ℤ) : ℝ) • EuclideanSpace.single 0 1
      have h0 := hne y
      rw [hv y, smul_smul]
      congr 1
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h0]
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn hf.abs.continuousOn
      (fun y _ => by simp) (fun {y} _ => abs_ne_zero.2 (hne y)) with h | h
    · exact ⟨1, key 1 fun y => by simpa [← h (mem_univ y)] using abs_pos.2 (hne y)⟩
    · refine ⟨-1, key (-1) fun y => ?_⟩
      have hy := h (mem_univ y)
      have hp := abs_pos.2 (hne y)
      simp only [Pi.neg_apply] at hy
      simpa using (by linarith : f y 0 < 0)
  · rintro ⟨s, hs⟩
    refine ⟨⟨TorusAxis.basedLink, P, fun _ => ((s : ℤ) : ℝ) •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
      FlatTorus.continuous_tangentBundle_mk continuous_subtype_val continuous_const,
      fun y => ⟨?_, TorusAxis.exists_curve_circle y.2 _⟩, hs⟩, rfl, HEq.rfl⟩
    exact smul_ne_zero (by exact_mod_cast s.ne_zero)
      (by simp : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0)

end OrientedBasedLink

end InstantonFloer
