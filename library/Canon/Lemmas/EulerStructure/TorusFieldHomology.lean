/-
Homotopies of torus-invariant fields on the two solid tori of the 3-sphere.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.SphereTorusField

/-!
# Homologous torus-invariant fields

On the solid torus `|z₂|² ≤ 1 / 2` of a twisted tube of the great circle, and on its exterior,
two fields `A T₁ + B R + C T₂` are homologous when their profiles point the same way on the core
and on the boundary: the segment between the profiles, pushed off by a third profile, consists of
fields without zeros.

## Main results

* `Manifold3.IsChargeStructure.HomologousOn.trans`, `homologousOn_quatFrame`: homologous fields.
* `Knot.SphereTube.homologousOn_solid`, `Knot.SphereTube.homologousOn_exterior`: the criterion.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.IsChargeStructure

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {C : Set (ℝ × ℝ × ℝ → Y)} {R : Set Y}
  {u v w : ∀ x : Y, TangentSpace (𝓡 3) x}

/-- Being homologous is transitive: two homotopies are run one after the other. -/
theorem HomologousOn.trans (h₁ : HomologousOn C R u v) (h₂ : HomologousOn C R v w) :
    HomologousOn C R u w := by
  refine ⟨h₁.1, h₂.2.1, fun x hx => ?_⟩
  obtain ⟨F₁, hF₁, hout₁, h01₁⟩ := h₁.2.2 x hx
  obtain ⟨F₂, hF₂, hout₂, h01₂⟩ := h₂.2.2 x hx
  set A : Set Y := connectedComponentIn R x \ {x} with hA
  refine ⟨fun t y => if t ≤ 1 / 2 then F₁ (2 * t) y else F₂ (2 * t - 1) y, ?_, ?_, ?_⟩
  · have hp : ∀ a ∈ (Icc (0 : ℝ) 1 ×ˢ A) ∩ frontier {a : ℝ × Y | a.1 ≤ 1 / 2},
        (⟨a.2, F₁ (2 * a.1) a.2⟩ : TangentBundle (𝓡 3) Y) = ⟨a.2, F₂ (2 * a.1 - 1) a.2⟩ := by
      rintro ⟨t, y⟩ ⟨⟨-, hy⟩, hfr⟩
      have ht : t = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hfr
      have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      have e2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      subst ht
      simp only [e1, sub_self]
      rw [(h01₁ y hy).2, (h01₂ y hy).1]
    have hf : ContinuousOn (fun a : ℝ × Y => (⟨a.2, F₁ (2 * a.1) a.2⟩ : TangentBundle (𝓡 3) Y))
        ((Icc (0 : ℝ) 1 ×ˢ A) ∩ closure {a : ℝ × Y | a.1 ≤ 1 / 2}) := by
      have hmap : MapsTo (fun a : ℝ × Y => ((2 * a.1, a.2) : ℝ × Y))
          ((Icc (0 : ℝ) 1 ×ˢ A) ∩ closure {a : ℝ × Y | a.1 ≤ 1 / 2}) (Icc (0 : ℝ) 1 ×ˢ A) := by
        rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, hcl⟩
        have ht2 : t ≤ 1 / 2 :=
          closure_minimal (s := {a : ℝ × Y | a.1 ≤ 1 / 2}) subset_rfl
            (isClosed_le continuous_fst continuous_const) hcl
        exact ⟨⟨by linarith [ht.1], by linarith⟩, hy⟩
      exact hF₁.comp (Continuous.continuousOn (by fun_prop)) hmap
    have hg : ContinuousOn
        (fun a : ℝ × Y => (⟨a.2, F₂ (2 * a.1 - 1) a.2⟩ : TangentBundle (𝓡 3) Y))
        ((Icc (0 : ℝ) 1 ×ˢ A) ∩ closure {a : ℝ × Y | ¬ a.1 ≤ 1 / 2}) := by
      have hmap : MapsTo (fun a : ℝ × Y => ((2 * a.1 - 1, a.2) : ℝ × Y))
          ((Icc (0 : ℝ) 1 ×ˢ A) ∩ closure {a : ℝ × Y | ¬ a.1 ≤ 1 / 2}) (Icc (0 : ℝ) 1 ×ˢ A) := by
        rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, hcl⟩
        have hcl' : (t, y) ∈ closure {a : ℝ × Y | 1 / 2 < a.1} := by
          simpa only [not_le] using hcl
        have ht2 : 1 / 2 ≤ t := closure_lt_subset_le continuous_const continuous_fst hcl'
        exact ⟨⟨by linarith, by linarith [ht.2]⟩, hy⟩
      exact hF₂.comp (Continuous.continuousOn (by fun_prop)) hmap
    have key := ContinuousOn.if hp hf hg
    refine key.congr ?_
    rintro ⟨t, y⟩ -
    by_cases ht : t ≤ 1 / 2
    · dsimp only
      rw [if_pos ht, if_pos ht]
    · dsimp only
      rw [if_neg ht, if_neg ht]
  · intro t ht
    by_cases h : t ≤ 1 / 2
    · simp only [h, if_true]
      exact hout₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · simp only [h, if_false]
      exact hout₂ (2 * t - 1) ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  · intro y hy
    constructor
    · simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero]
      exact (h01₁ y hy).1
    · simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, if_false]
      have e : (2 : ℝ) * 1 - 1 = 1 := by norm_num
      rw [e]
      exact (h01₂ y hy).2

/-- Being homologous is symmetric: a homotopy is run backwards. -/
theorem HomologousOn.symm (h : HomologousOn C R u v) : HomologousOn C R v u := by
  refine ⟨h.2.1, h.1, fun x hx => ?_⟩
  obtain ⟨F, hc, ho, h01⟩ := h.2.2 x hx
  refine ⟨fun t => F (1 - t), ?_, fun t ht => ho (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun y hy => ⟨by simpa using (h01 y hy).2, by simpa using (h01 y hy).1⟩⟩
  have hg : Continuous fun p : ℝ × Y => ((1 - p.1, p.2) : ℝ × Y) := by fun_prop
  exact hc.comp hg.continuousOn
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- A homotopy of coefficients in the quaternion frame of the 3-sphere, through fields which
have no zeros on the region and are directed outside on its boundary, shows that the fields at
its two ends are homologous. -/
theorem homologousOn_quatFrame
    {C : Set (ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {c : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => c p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn C R fun x => Manifold.quatFrame x (c t x)) :
    HomologousOn C R (fun x => Manifold.quatFrame x (c 0 x))
      (fun x => Manifold.quatFrame x (c 1 x)) := by
  have hrel : ∀ t ∈ Icc (0 : ℝ) 1, IsRelativeOn C R fun x => Manifold.quatFrame x (c t x) :=
    fun t ht => ⟨(Manifold.continuous_quatFrame.comp (continuous_id.prodMk
      (hc.comp (continuous_const.prodMk continuous_id)))).continuousOn, hout t ht⟩
  refine ⟨hrel 0 (by simp), hrel 1 (by simp), fun x _ =>
    ⟨fun t y => Manifold.quatFrame y (c t y), ?_, fun t ht => ?_, fun y _ => ⟨rfl, rfl⟩⟩⟩
  · exact (Manifold.continuous_quatFrame.comp (continuous_snd.prodMk hc)).continuousOn
  · have hsub : connectedComponentIn R x \ {x} ⊆ R :=
      sdiff_subset.trans (connectedComponentIn_subset R x)
    exact ⟨fun y hy => (hout t ht).1 y (hsub hy),
      fun c' hc' p hp hcp => (hout t ht).2 c' hc' p hp (hsub hcp)⟩

end Manifold3.IsChargeStructure

namespace Knot.SphereTube

open Manifold3.IsChargeStructure

/-- A convex combination of negative numbers is negative. -/
theorem combination_neg {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a < 0) (hb : b < 0) :
    (1 - t) * a + t * b < 0 := by
  rcases ht.1.eq_or_lt with h | h
  · subst h
    linarith
  · have h1 : t * b < 0 := mul_neg_of_pos_of_neg h hb
    have h2 : (1 - t) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) ha.le
    linarith

/-- A convex combination of two numbers of the same strict sign is not zero. -/
theorem combination_ne_zero {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : 0 < a * b) :
    (1 - t) * a + t * b ≠ 0 := by
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := combination_neg ht (neg_lt_zero.2 ha) (neg_lt_zero.2 hb)
    linarith
  · exact (combination_neg ht ha hb).ne

/-- The collar of the exterior of a tube is a polar chart of the tube. -/
theorem collar_eq_polar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (i : Fin n) (ε : ℝ) :
    collar T i ε = fun q => T i (Knot.Tube.polarMap 1 (ε / 2) q) := by
  funext q
  unfold collar Knot.Tube.polarMap
  congr 4
  ring

/-- The seam of a tube is a polar chart of the tube. -/
theorem seam_eq_polar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (i : Fin n) :
    seam T i = fun q => T i (Knot.Tube.polarMap (3 / 2) (-1) q) := by
  funext q
  unfold seam Knot.Tube.polarMap
  congr 4
  ring

/-- The solid torus of a twisted tube of the great circle is where `Q ≤ 1 / 2`. -/
theorem mem_solidTorus_tube_iff (k : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ solidTorus (tube k) 0 ↔ sndSq x ≤ 1 / 2 := by
  have h : (tube k).closedTube = solidTorus (tube k) 0 := by
    unfold Knot.Tube.closedTube solidTorus
    exact le_antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
      (subset_iUnion (fun i => tube k i '' (univ ×ˢ closedBall (0 : ℂ) 1)) 0)
  rw [← h]
  exact mem_closedTube_tube_iff k x

/-- The exterior of a twisted tube of the great circle is where `1 / 2 ≤ Q`. -/
theorem mem_exterior_tube_iff (k : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (tube k).exterior ↔ 1 / 2 ≤ sndSq x := by
  unfold Knot.Tube.exterior
  rw [Surgery.Unknot.openTube_tube, Surgery.Unknot.openTube_tube_zero, mem_compl_iff]
  simp only [mem_ofPred_eq, not_lt]
  rfl

/-- The collar charts of the exterior of a twisted tube of the great circle form one chart. -/
theorem range_collar_tube (k : ℤ) :
    (range fun i => collar (tube k) i 1) = {collar (tube k) 0 1} := range_unique

/-- A field with profiles is outward on a region of the sphere along a collar of a twisted tube
when it has no zeros there and its radial profile has the sign of the side on the boundary. -/
theorem isOutwardOn_torusField {A B C : ℝ → ℝ} (k : ℤ) {ε : ℝ}
    (hε : ε ≠ 0) {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hne : ∀ x ∈ R, torusCoeff A B C x ≠ 0) (hB : B (1 / 2) / ε < 0) :
    IsOutwardOn {collar (tube k) 0 ε} R (torusField A B C) := by
  refine ⟨fun x hx h => hne x hx ((Manifold.quatFrame x).map_eq_zero_iff.1 h), ?_⟩
  intro c hc p hp _
  rw [mem_singleton_iff] at hc
  subst hc
  rw [collar_eq_polar]
  refine ⟨_, torusField_polar A B C k (div_ne_zero hε two_ne_zero) p, ?_⟩
  simp only [hp, mul_zero, add_zero, one_pow]
  norm_num
  have e : (1 : ℝ) / (ε / 2) * B (1 / 2) = 2 * (B (1 / 2) / ε) := by field_simp
  norm_num at e hB ⊢
  rw [e]
  linarith

/-- A segment of profiles of fields without zeros on a region, of the right sign on the boundary,
is a homotopy that shows its ends homologous. -/
theorem homologousOn_torusField {A B C A' B' C' : ℝ → ℝ} (k : ℤ) {ε : ℝ} (hε : ε ≠ 0)
    {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hA' : Continuous A') (hB' : Continuous B') (hC' : Continuous C')
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ R,
      torusCoeff (fun q => (1 - t) * A q + t * A' q) (fun q => (1 - t) * B q + t * B' q)
        (fun q => (1 - t) * C q + t * C' q) x ≠ 0)
    (hout : B (1 / 2) / ε < 0) (hout' : B' (1 / 2) / ε < 0) :
    HomologousOn {collar (tube k) 0 ε} R (torusField A B C) (torusField A' B' C') := by
  have key := homologousOn_quatFrame (C := {collar (tube k) 0 ε}) (R := R)
    (c := fun t x => torusCoeff (fun q => (1 - t) * A q + t * A' q)
      (fun q => (1 - t) * B q + t * B' q) (fun q => (1 - t) * C q + t * C' q) x) ?_ ?_
  · simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
    exact key
  · unfold torusCoeff
    have hc : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (p.2 : EuclideanSpace ℝ (Fin 4)) := continuous_subtype_val.comp continuous_snd
    have hq := continuous_sndSq.comp hc
    have hr := continuous_radialCoeff.comp hc
    have hf : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 :=
      continuous_fst
    have hfst := (show Continuous fstRotCoeff by unfold fstRotCoeff; fun_prop).comp hc
    have hsnd := (show Continuous sndRotCoeff by unfold sndRotCoeff; fun_prop).comp hc
    exact (((((continuous_const (y := (1 : ℝ))).sub hf).mul (hA.comp hq)).add
      (hf.mul (hA'.comp hq))).smul hfst).add
      (((((continuous_const (y := (1 : ℝ))).sub hf).mul (hB.comp hq)).add
        (hf.mul (hB'.comp hq))).smul hr) |>.add
      (((((continuous_const (y := (1 : ℝ))).sub hf).mul (hC.comp hq)).add
        (hf.mul (hC'.comp hq))).smul hsnd)
  · intro t ht
    refine isOutwardOn_torusField k hε (hreg t ht) ?_
    rw [add_div, mul_div_assoc, mul_div_assoc]
    exact combination_neg ht hout hout'

/-- On the solid torus, two fields whose third profile is a constant multiple `m` of the first
are homologous when their first profiles have the same sign on the core and their radial profiles
are positive on the boundary. -/
theorem homologousOn_solid {A B A' B' : ℝ → ℝ} (k : ℤ) (m : ℝ) (hA : Continuous A)
    (hB : Continuous B) (hA' : Continuous A') (hB' : Continuous B')
    (hne : ∀ q ∈ Icc (0 : ℝ) (1 / 2), A q ≠ 0 ∨ B q ≠ 0)
    (hne' : ∀ q ∈ Icc (0 : ℝ) (1 / 2), A' q ≠ 0 ∨ B' q ≠ 0)
    (h0 : 0 < A 0 * A' 0) (hout : 0 < B (1 / 2)) (hout' : 0 < B' (1 / 2)) :
    HomologousOn {innerCollar (tube k) 0} (solidTorus (tube k) 0)
      (torusField A B fun q => m * A q) (torusField A' B' fun q => m * A' q) := by
  have hA0 : A 0 ≠ 0 := left_ne_zero_of_mul h0.ne'
  have hA0' : A' 0 ≠ 0 := right_ne_zero_of_mul h0.ne'
  have hneg : B (1 / 2) / (-1 : ℝ) < 0 := by linarith
  have hneg' : B' (1 / 2) / (-1 : ℝ) < 0 := by linarith
  have hreg : ∀ (a b c : ℝ → ℝ), (∀ q ∈ Icc (0 : ℝ) (1 / 2), a q ≠ 0 ∨ b q ≠ 0 ∨ c q ≠ 0) →
      a 0 ≠ 0 → ∀ x ∈ solidTorus (tube k) 0, torusCoeff a b c x ≠ 0 := fun a b c h ha x hx => by
    have hq := (mem_solidTorus_tube_iff k x).1 hx
    refine torusCoeff_ne_zero x (h _ ⟨(sndSq_mem_Icc x).1, hq⟩) (fun e => by rwa [e]) fun e => ?_
    rw [e] at hq
    norm_num at hq
  have hcA : Continuous fun q => m * A q := continuous_const.mul hA
  have hcA' : Continuous fun q => m * A' q := continuous_const.mul hA'
  have hsh : Continuous fun q => m * A q + 1 := hcA.add continuous_const
  have hsh' : Continuous fun q => m * A' q + 1 := hcA'.add continuous_const
  have step : ∀ (a b : ℝ → ℝ), Continuous a → Continuous b → 0 < b (1 / 2) → a 0 ≠ 0 →
      (∀ q ∈ Icc (0 : ℝ) (1 / 2), a q ≠ 0 ∨ b q ≠ 0) →
      HomologousOn {innerCollar (tube k) 0} (solidTorus (tube k) 0)
        (torusField a b fun q => m * a q) (torusField a b fun q => m * a q + 1) := by
    intro a b ha hb hb0 ha0 hab
    refine homologousOn_torusField k (ε := -1) (by norm_num) ha hb (continuous_const.mul ha) ha hb
      ((continuous_const.mul ha).add continuous_const) (fun t _ => hreg _ _ _ (fun q hq => ?_) ?_)
      (by linarith) (by linarith)
    · rcases hab q hq with h | h
      · exact Or.inl (by convert h using 1; ring)
      · exact Or.inr (Or.inl (by convert h using 1; ring))
    · convert ha0 using 1
      ring
  have mid : HomologousOn {innerCollar (tube k) 0} (solidTorus (tube k) 0)
      (torusField A B fun q => m * A q + 1) (torusField A' B' fun q => m * A' q + 1) := by
    refine homologousOn_torusField k (ε := -1) (by norm_num) hA hB hsh hA' hB' hsh'
      (fun t ht => hreg _ _ _ (fun q _ => ?_) ?_) hneg hneg'
    · by_cases h : (1 - t) * A q + t * A' q = 0
      · refine Or.inr (Or.inr ?_)
        have : (1 - t) * (m * A q + 1) + t * (m * A' q + 1) = 1 := by
          linear_combination m * h
        rw [this]
        exact one_ne_zero
      · exact Or.inl h
    · exact combination_ne_zero ht h0
  have hstep' := (step A' B' hA' hB' hout' hA0' hne')
  exact (step A B hA hB hout hA0 hne).trans (mid.trans (hstep'.symm))

/-- On the exterior, two fields whose first profile is a constant multiple `m` of the third are
homologous when their third profiles have the same sign on the core and their radial profiles are
negative on the boundary. -/
theorem homologousOn_exterior {B C B' C' : ℝ → ℝ} (k : ℤ) (m : ℝ) (hB : Continuous B)
    (hC : Continuous C) (hB' : Continuous B') (hC' : Continuous C')
    (hne : ∀ q ∈ Icc (1 / 2 : ℝ) 1, C q ≠ 0 ∨ B q ≠ 0)
    (hne' : ∀ q ∈ Icc (1 / 2 : ℝ) 1, C' q ≠ 0 ∨ B' q ≠ 0)
    (h1 : 0 < C 1 * C' 1) (hout : B (1 / 2) < 0) (hout' : B' (1 / 2) < 0) :
    HomologousOn {collar (tube k) 0 1} (tube k).exterior
      (torusField (fun q => m * C q) B C) (torusField (fun q => m * C' q) B' C') := by
  have hC1 : C 1 ≠ 0 := left_ne_zero_of_mul h1.ne'
  have hC1' : C' 1 ≠ 0 := right_ne_zero_of_mul h1.ne'
  have hreg : ∀ (a b c : ℝ → ℝ), (∀ q ∈ Icc (1 / 2 : ℝ) 1, a q ≠ 0 ∨ b q ≠ 0 ∨ c q ≠ 0) →
      c 1 ≠ 0 → ∀ x ∈ (tube k).exterior, torusCoeff a b c x ≠ 0 := fun a b c h hc x hx => by
    have hq := (mem_exterior_tube_iff k x).1 hx
    refine torusCoeff_ne_zero x (h _ ⟨hq, (sndSq_mem_Icc x).2⟩) (fun e => ?_) fun e => by rwa [e]
    rw [e] at hq
    norm_num at hq
  have step : ∀ (b c : ℝ → ℝ), Continuous b → Continuous c → b (1 / 2) < 0 → c 1 ≠ 0 →
      (∀ q ∈ Icc (1 / 2 : ℝ) 1, c q ≠ 0 ∨ b q ≠ 0) →
      HomologousOn {collar (tube k) 0 1} (tube k).exterior
        (torusField (fun q => m * c q) b c) (torusField (fun q => m * c q + 1) b c) := by
    intro b c hb hc hb0 hc1 hcb
    refine homologousOn_torusField k one_ne_zero (continuous_const.mul hc) hb hc
      ((continuous_const.mul hc).add continuous_const) hb hc
      (fun t _ => hreg _ _ _ (fun q hq => ?_) ?_) (by linarith) (by linarith)
    · rcases hcb q hq with h | h
      · exact Or.inr (Or.inr (by convert h using 1; ring))
      · exact Or.inr (Or.inl (by convert h using 1; ring))
    · convert hc1 using 1
      ring
  have mid : HomologousOn {collar (tube k) 0 1} (tube k).exterior
      (torusField (fun q => m * C q + 1) B C) (torusField (fun q => m * C' q + 1) B' C') := by
    refine homologousOn_torusField k one_ne_zero ((continuous_const.mul hC).add continuous_const)
      hB hC ((continuous_const.mul hC').add continuous_const) hB' hC'
      (fun t ht => hreg _ _ _ (fun q _ => ?_) ?_) (by linarith) (by linarith)
    · by_cases h : (1 - t) * C q + t * C' q = 0
      · refine Or.inl ?_
        have : (1 - t) * (m * C q + 1) + t * (m * C' q + 1) = 1 := by linear_combination m * h
        rw [this]
        exact one_ne_zero
      · exact Or.inr (Or.inr h)
    · exact combination_ne_zero ht h1
  exact (step B C hB hC hout hC1 hne).trans (mid.trans (step B' C' hB' hC' hout' hC1' hne').symm)

end Knot.SphereTube
