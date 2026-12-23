/-
Lemmas only: the values of a function of holomorphic curves for two tests of frames.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.TurnedFrames
import Canon.Lemmas.BareCurves.TameExtension
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.BareCurves.Value.Weight
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# Values for another test of frames

The signs of the curves in a count depend on the test of frames along the boundary.  Another test
changes the sign of a curve if the tests differ on an odd number of its boundary circles.  If this
happens for all curves or for none, then the value of a function of curves changes by a sign.

## Main definition

* `BareCurves.DifferBy i closes₁ closes₂ u s`: the tests differ along the boundary of `u` by the
  sign `s`.

## Main results

* `BareCurves.exists_forall_exists_isTamed`: frozen structures agree near a solution with tame ones.
* `BareCurves.exists_forall_hasWeight`: the weights for another test.
* `BareCurves.IsValue.of_differBy`: the values for another test.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Frozen structures** agree near a solution with tame ones, for all small perturbations. -/
theorem exists_forall_exists_isTamed {L : Set X}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {K : Set X}
    {a ε₀ : ℝ} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ Λ : StaticFamily σ J L, Λ.IsSmall ε → ∀ u ∈ Λ.solutions 𝒜 n (),
      ∀ J', Λ.IsFrozenNear () u J' → ∀ k, u.IsHolomorphic (Λ.branch () u k) →
        ∃ J₂, IsAlmostComplexStructure J₂ ∧ σ.IsTamed J₂ ∧
          ∀ᶠ x in 𝓝ˢ (range u.toFun), J₂ x = J' k () x := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isTamed_of_isWithin hJ hσ hK
  refine ⟨min ε₀ ε₁, by positivity, fun Λ hΛ u hu J' ⟨h1, O, huO, _, h2⟩ k hk => ?_⟩
  have hsmall {r : ℝ} (h : min ε₀ ε₁ ≤ r) (k p x) : IsWithin σ J r x (Λ.branch () u k p x) (J x) :=
    isWithin_mono hσ (by positivity) h (hΛ () u k p x)
  have huK := (hA u (Λ.branch () u k) (fun p => hsmall (min_le_left _ _) _ _ _) hk hu.2.1 hu.2.2).1
  obtain ⟨π, hπ⟩ := h2 _ huO
  refine h₁ (J' k ()) (h1 k hk).self_of_nhds (range u.toFun) (range_subset_iff.2 huK)
    (isCompact_range u.continuous_toFun).isClosed ?_
  rintro _ ⟨p, rfl⟩
  rw [← hπ k hk p _ mem_connectedComponent]
  exact hsmall (min_le_right _ _) _ _ _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes₁ closes₂ : C(Circle, OrientedFrameBundle o) → Prop}

/-- The tests `closes₁` and `closes₂` of frames along the boundary of the curve `u` differ by the
sign `s`: it is negative if they differ on an odd number of circles. -/
def DifferBy (i : M → X) (closes₁ closes₂ : C(Circle, OrientedFrameBundle o) → Prop)
    (u : BareMap (range i)) (s : ℤˣ) : Prop :=
  ∀ (n : ℕ) (γ : Fin n → ℝ → u.carrier), IsBoundaryLoops γ →
    ∀ b : Fin n → C(Circle, OrientedFrameBundle o),
      (∀ j t, i (b j (Circle.exp (2 * Real.pi * t))).1.1 = u.toFun (γ j t)) →
        ∀ δ : Fin n → ℤˣ, (∀ j, δ j = 1 ↔ (closes₁ (b j) ↔ closes₂ (b j))) → ∏ j, δ j = s

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {K : Set X} {a ε₀ : ℝ}

/-- **The weight of a curve for another test of frames.** -/
theorem exists_forall_hasWeight (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : IsConfined σ J 𝒜 n K a ε₀) (h₂ : IsSpinTest closes₂) :
    ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε → ∀ u ∈ Λ.solutions 𝒜 n (),
      IsClean E u → ∀ s, DifferBy i closes₁ closes₂ u s → ∀ w, HasWeight closes₁ Λ () u w →
        HasWeight closes₂ Λ () u ((s : ℤ) * w) := by
  classical
  obtain ⟨ε, hε, h⟩ := exists_forall_exists_isTamed hJ hσ hK hε₀ hA
  refine ⟨ε, hε, fun Λ hΛ u hu hu' s hs w ⟨J', e, h1, h3, h4, h5⟩ =>
    ⟨J', fun k => s * e k, h1, h3, fun k hk => ?_, ?_⟩⟩
  · obtain ⟨J₂, g1, g2, g3⟩ := h Λ hΛ u hu J' h1 k hk
    have g4 := (h4 k hk).congr g3
    obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
      (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
    have g5 : u.IsHolomorphic fun _ => J₂ := ⟨hk.1, fun p => by
      have h6 := g4.1 p (EuclideanSpace.single 1 1)
      rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h6⟩
    obtain ⟨b, hb, hb'⟩ := g4.exists_mul_prod (isBorderedCurve_of_isHolomorphic hi g1 g2 g5
      hu'.2.2.1) h₂ hγ
    have g6 := hb' (fun j => if closes₁ (b j) ↔ closes₂ (b j) then 1 else -1) fun j => by
      split_ifs with h <;> simp [h]
    rw [hs n γ hγ b hb _ fun j => by split_ifs with h <;> simp [h]] at g6
    rw [mul_comm] at g6
    exact g6.congr (g3.mono fun x hx => hx.symm)
  · have h6 := mul_finsum_mem (s := {k | u.IsHolomorphic (Λ.branch () u k)})
      (fun k => (e k : ℤ)) (s : ℤ)
    rw [h5, ← mul_div_assoc]
    congr 1
    exact_mod_cast h6

/-- **The value of a function of curves for another test of frames.** -/
theorem IsValue.of_differBy {V : Type*} [AddCommGroup V] [Module ℚ V] {f : BareMap (range i) → V}
    {x : V} (hx : IsValue closes₁ 𝒜 n σ J f x) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : IsConfined σ J 𝒜 n K a ε₀) (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂) {s : ℤˣ}
    (hs : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) → DifferBy i closes₁ closes₂ u s) :
    IsValue closes₂ 𝒜 n σ J f ((s : ℤ) • x) := by
  obtain ⟨ε₁, hε₁, g₁⟩ := exists_forall_hasWeight (closes₁ := closes₁) hJ hσ hi hK hε₀ hA h₂
  obtain ⟨ε₂, hε₂, g₂⟩ := exists_forall_hasWeight (closes₁ := closes₂) hJ hσ hi hK hε₀ hA h₁
  have hs' {u : BareMap (range i)} (h : DifferBy i closes₁ closes₂ u s) :
      DifferBy i closes₂ closes₁ u s := fun n γ hγ b hb δ hδ =>
    h n γ hγ b hb δ fun j => (hδ j).trans iff_comm
  filter_upwards [hx, Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with ε ⟨⟨Λ, h3, h4⟩, h5⟩ hε
  have hsm {Λ : StaticFamily σ J (range i)} (hΛ : Λ.IsSmall ε) {r : ℝ} (h : min ε₁ ε₂ ≤ r) :
      Λ.IsSmall r := fun t u k p x => isWithin_mono hσ hε.1.le (hε.2.le.trans h) (hΛ t u k p x)
  have hsol {Λ : StaticFamily σ J (range i)} {u} (hu : u ∈ Λ.solutions 𝒜 n ()) :
      DifferBy i closes₁ closes₂ u s := hs u hu.1.choose_spec.1 hu.2.2
  refine ⟨⟨Λ, h3, fun u hu => ⟨(h4 u hu).1, (h4 u hu).2.imp' _ fun w hw =>
    g₁ Λ (hsm h3 (min_le_left _ _)) u hu (h4 u hu).1 s (hsol hu) w hw⟩⟩, fun Λ hΛ hr => ?_⟩
  have hw {u} (hu : u ∈ Λ.solutions 𝒜 n ()) (w) (hw : HasWeight closes₂ Λ () u w) :=
    g₂ Λ (hsm hΛ (min_le_right _ _)) u hu (hr u hu).1 s (hs' (hsol hu)) w hw
  obtain ⟨h6, h7⟩ := h5 Λ hΛ fun u hu => ⟨(hr u hu).1, (hr u hu).2.imp' _ (hw hu)⟩
  refine ⟨h6, fun m u w hu hw' => ?_⟩
  rw [← h7 m u _ hu fun k => hw (hu.1 k) _ (hw' k), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h8 : ((s : ℤ) : ℚ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← mul_assoc, h8, one_mul]

end BareCurves
