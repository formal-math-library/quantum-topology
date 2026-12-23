/-
Triangles, families over the triangle and level maps in genus zero.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.HeegaardFloer.PointModel
import Mathlib.Tactic

/-!
# Triangles in genus zero

The zero-fold symmetric product is a point: there is one triangle, of index and multiplicity zero,
and every family of structures over the triangle is the same family.

## Main results

* `FloerAnalysis.GenusZeroTriangles.ncard_counted`: the count of rigid triangles by multiplicity
  is one at multiplicity zero and zero elsewhere.
* `FloerAnalysis.GenusZeroTriangles.holdsForGenericTriangleFamily`: what holds for all families
  holds for generic ones.
* `FloerAnalysis.GenusZeroTriangles.levelMap_eq_id`: such counts give the identity.
-/

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.GenusZeroTriangles

/-- For one generator the coefficients one at difference zero and zero elsewhere give the
identity. -/
theorem levelMap_eq_id {R G : Type*} [CommRing R] [Subsingleton G] (L : Set ℤ) {c : G → G → ℤ → R}
    (hc : ∀ x y n, c x y n = if n = 0 then 1 else 0) : levelMap c L = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [levelMap, Finsupp.linearCombination_single, LinearMap.id_apply]
  rw [finsum_eq_single _ p]
  · simp [hc]
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero, hc, if_neg]
    exact fun hj => hne (Prod.ext (Subsingleton.elim _ _)
      (Subtype.ext (show (j : ℤ) = (p.2 : ℤ) by simp at hj; omega)))

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin 0 → Set S} {x y v : SymmetricProductSpace S 0}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Every map of the disk into the point is a Whitney triangle. -/
theorem isWhitneyTriangle (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S 0)) :
    IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ _ => ⟨Fin.elim0, fun k => k.elim0,
      Subsingleton.elim _ _⟩, fun _ _ _ _ => ⟨Fin.elim0, fun k => k.elim0, Subsingleton.elim _ _⟩,
    fun _ _ _ _ => ⟨Fin.elim0, fun k => k.elim0, Subsingleton.elim _ _⟩⟩

/-- Every class has index zero and no other. -/
theorem isTriangleIndex_iff (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) (μ : ℤ) :
    IsTriangleIndex a b c ψ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨u, -, -, Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, -, ha, hc, hb, hx, hy, hv, h⟩
    have e₁ := PointModel.boundaryAngle_eq _ (by linarith [Real.pi_pos]) ha
    have e₂ := PointModel.boundaryAngle_eq _ (by linarith [Real.pi_pos]) hb
    have e₃ := PointModel.boundaryAngle_eq _ (by linarith [Real.pi_pos]) hc
    obtain ⟨_, _, _, -, -, rfl⟩ := hx
    obtain ⟨_, _, _, -, -, rfl⟩ := hy
    obtain ⟨_, _, _, -, -, rfl⟩ := hv
    rw [e₁, e₂, e₃] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, add_zero, mul_zero] at h
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hpi
  · rintro rfl
    induction ψ using Quot.ind with
    | _ U =>
      have angle : ∀ (t₀ t₁ : ℝ) (e : Fin 0 → Set S),
          IsBoundaryAngle SymmetricProductSpace.mk e U.1 (fun _ => 0) t₀ t₁ fun _ => 0 :=
        fun _ _ e => ⟨continuousOn_const, fun _ k => k.elim0, fun _ k => k.elim0, fun _ => 1,
          fun t _ => ⟨Subsingleton.elim _ _, fun k => k.elim0, by rw [Matrix.det_fin_zero],
            one_ne_zero, by simp⟩⟩
      have corner : ∀ (d e : Fin 0 → Set S) (p : SymmetricProductSpace S 0),
          IsCornerAngle SymmetricProductSpace.mk d e p 0 :=
        fun d e p => ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
          Subsingleton.elim _ _, fun k => k.elim0, by simp⟩
      refine ⟨U.1, U.2, rfl, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0,
        fun z₀ _ => ⟨⟨0, ContinuousLinearMap.ext fun v =>
          Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩, ?_⟩, angle _ _ _, angle _ _ _, angle _ _ _,
        corner _ _ _, corner _ _ _, corner _ _ _, by simp⟩
      exact (continuous_of_const fun z z' => ContinuousLinearMap.ext fun v =>
        Subsingleton.elim (α := Fin 0 → ℂ) _ _).continuousWithinAt

omit [RiemannSurface S] [Nonempty S] in
/-- Every class has multiplicity zero at every point and no other. -/
theorem isTriangleMultiplicity_iff (p : S)
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) (m : ℤ) :
    IsTriangleMultiplicity p ψ m ↔ m = 0 := by
  constructor
  · rintro ⟨u, -, -, h⟩
    exact (PointModel.hasMultiplicity_iff _ p u m).1 h
  · rintro rfl
    induction ψ using Quot.ind with
    | _ U => exact ⟨U.1, U.2, rfl, (PointModel.hasMultiplicity_iff _ p U.1 0).2 rfl⟩

/-- The one triangle is rigid and holomorphic and is counted at multiplicity zero alone. -/
theorem ncard_counted (p : S) (J : ℂ → ∀ q : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q) (n : ℤ) :
    ({u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
        (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
        (∀ m, IsTriangleMultiplicity p ψ m ↔ m = n) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin 0 → ℂ) J ψ} :
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S 0)).ncard =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    refine Set.ncard_eq_one.2 ⟨PointModel.disk SymmetricProductSpace.mk,
      eq_singleton_iff_unique_mem.2 ⟨⟨Quot.mk _ ⟨_, isWhitneyTriangle _⟩, isTriangleIndex_iff _,
        isTriangleMultiplicity_iff p _, isWhitneyTriangle _, rfl, ?_,
        fun _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩,
      fun u _ => PointModel.disk_eq _ u⟩⟩
    exact contMDiffOn_of_subsingleton
  · rw [Set.ncard_eq_zero (Set.Subsingleton.finite fun u _ u' _ =>
      (PointModel.disk_eq SymmetricProductSpace.mk u).trans
        (PointModel.disk_eq SymmetricProductSpace.mk u').symm), eq_empty_iff_forall_notMem]
    rintro u ⟨ψ, -, hm, -⟩
    exact hn ((isTriangleMultiplicity_iff p ψ n).1 ((hm n).2 rfl))

end Classes

section Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin 0 → Set S} {B : Set S} {V : Set (SymmetricProductSpace S 0)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- What holds for all families holds for generic ones, for any three paths at the corners. -/
theorem holdsForGenericTriangleFamily
    {F : ∀ q : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q}
    (hab : IsNearlySymmetric a b B V g F) (hbc : IsNearlySymmetric b c B V g F)
    (Jab Jbc Jac : ℝ → ∀ q : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q)
    {P : (ℂ → ∀ q : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q) → Prop}
    (h : ∀ K, P K) : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P := by
  have hF : ∀ A A' : ∀ q : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) q, A = A' :=
    fun _ _ => funext fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := Fin 0 → ℂ) _ _
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => by
      obtain ⟨p, v⟩ := v
      obtain ⟨p', w⟩ := w
      obtain rfl : p = p' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
  exact fun T _ => ⟨⟨fun _ => F, contMDiffOn_of_subsingleton, fun _ _ => ⟨hab, hbc⟩,
    fun _ _ _ => hF _ _, fun _ _ _ => hF _ _, fun _ _ _ => hF _ _⟩,
    univ, IsGδ.univ, dense_univ, fun J _ => h J.1⟩

end Families

end FloerAnalysis.GenusZeroTriangles
