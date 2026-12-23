/-
Tests for the Spin^c structure of a generator.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.FurtherTheory.SpinClass.SlabBesideHole
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.HeegaardFloer.FourSlabs
import Canon.Lemmas.HeegaardFloer.SlabDiagram
import Canon.Lemmas.HeegaardFloer.SphereSpinClass
import Canon.Lemmas.HeegaardFloer.StandardZero
import Canon.Lemmas.HeegaardFloer.TwoHalfSpaces
import Canon.Models.FurtherTheory.SpinClass.SphereCircleBasepoints
import Canon.Models.FloerAnalysis.CliffordSpinClass
import Canon.Models.FloerAnalysis.SphereCircleFingerSpinClass
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Tests for `HeegaardFloer.IsGeneratorSpinClass`

* The diagram of genus zero of the 3-sphere: the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`, no circle,
  the point `z = -1` of the equator and the empty tuple.  The field `-e₁ + x₁ x` is compatible,
  its trajectory through `z` is half of a great circle in the ball `x₀ ≤ 1/2`, and the class of
  any field of the sphere without zeros is `s_z`.
* The diagram of genus one of the 3-sphere: the solid tori `x₀² + x₁² ≤ x₂² + x₃²` and its
  reverse, the circles `(u, -1) / √2` and `(-1, u) / √2` of their common torus, their crossing and
  the point `(1, -i) / √2`.  Every class of the sphere is the class of the crossing.
* On four slabs of `ℝ³` a field with a source, a saddle of index `1` and two sinks is not
  compatible: the zero on the upper side paired with the circle must have index `2`.
* A zero is standard of one index only, and on the four slabs the linear field with any four
  indices at the centres is compatible exactly when these are `0`, `1`, `2` and `3`.
* On two half spaces, with a source on one side, a sink on the other and the point `z` at the
  source, no class is given: no ball about the trajectory of `z` reaches the sink, outside the
  balls the class is that of the field itself, and this vanishes at the sink.
* For a gradient-like field and balls the class is one: every field without zeros equal to it
  outside the balls has it, whatever the extension over them.
* On a closed manifold, for one compatible field, a point of the surface and a tuple with one
  point on each lower and each upper circle, the class does not depend on the balls either: the
  zeros of the field are on the closed trajectories, and two systems of balls have one class.
* The class does not depend on the Morse function: on a closed manifold with a global frame two
  classes of one tuple are equal, whatever compatible fields give them.  A generator of a diagram
  with analytic data and a compatible field so has exactly one, and generators joined by a class
  of Whitney disks have the same.
* For the reversed diagram, with the handlebodies and the circles exchanged, the class is that
  of the negated fields.
* On the diagram of genus one of `S² × S¹` with two crossings and the basepoint in a bigon no
  tuple on the circles has the class of the frame.
* On that diagram each crossing has exactly one class for each basepoint off the circles, and
  moving the basepoint from outside the bigons into the bigon `0 < t < h` raises the pairing of
  the first Chern class with the difference of the bigons by two.
* On a slab beside a punctured half space the class is that of a field pointing away from the
  hole, as the gradient does, and not that of its opposite: this fixes the sign of the field.
* No class is given when one piece is the whole space, when a point of the tuple is `z`, when two
  entries of the tuple are equal, or when two lower circles meet.
-/

namespace HeegaardFloer

namespace SpinClassSanity

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric Manifold

/-- The hemispheres meet in the equator and the gradient is compatible with them. -/
theorem isCompatibleField_gradientField (α β : Fin 0 → Circle → S3) :
    IsGeneratorSpinClass.IsCompatibleField upperHemisphere lowerHemisphere α β gradientField :=
  gradientField_isCompatible α β

/-- Example: every field of the sphere with continuous coefficients without common zero in the
quaternion frame gives the class `s_z` of the diagram of genus zero. -/
theorem isGeneratorSpinClass_sphere (α β : Fin 0 → Circle → S3) (x : Fin 0 → S3)
    {c : S3 → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hc0 : ∀ q, c q ≠ 0)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun q => quatFrame q (c q)) :
    IsGeneratorSpinClass upperHemisphere lowerHemisphere α β basepoint x
      (Manifold.VectorFieldClass.mk (fun q => quatFrame q (c q)) hu) :=
  sphere_isGeneratorSpinClass α β x hc hc0 hu

/-- Example: on the diagram of genus one of the sphere every class is the class of the crossing
`(-1, 0, -1, 0) / √2`. -/
theorem isGeneratorSpinClass_torus {α β : Fin 1 → Circle → S3}
    (hα : ∀ u : Circle, (α 0 u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -(1 / √2), 0])
    (hβ : ∀ u : Circle, (β 0 u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-(1 / √2), 0, (u : ℂ).re / √2, (u : ℂ).im / √2])
    {z : S3} (hz : (z : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -(1 / √2)])
    {x : Fin 1 → S3} (hx : (x 0 : EuclideanSpace ℝ (Fin 4)) = !₂[-(1 / √2), 0, -(1 / √2), 0])
    (s : Manifold.VectorFieldClass (𝓡 3) S3) :
    IsGeneratorSpinClass
      {q : S3 | (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {q : S3 | (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β z x s :=
  FloerAnalysis.CliffordGradient.isGeneratorSpinClass_of_coe hα hβ hz hx s

section Uniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}

/-- The class does not depend on the extension over the balls: two fields without zeros equal to
`w` outside disjoint chart balls have one class. -/
theorem class_eq_of_eqOn_compl_balls {w : ∀ q : M, TangentSpace (𝓡 3) q} {B₀ : Set M}
    {B : Fin g → Set M} (h₀ : IsGeneratorSpinClass.IsChartBall B₀)
    (hB : ∀ k, IsGeneratorSpinClass.IsChartBall (B k)) (hd : ∀ k, Disjoint B₀ (B k))
    (hd' : Pairwise fun k l => Disjoint (B k) (B l)) {v v' : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (e : ∀ q ∉ B₀ ∪ ⋃ k, B k, v q = w q) (e' : ∀ q ∉ B₀ ∪ ⋃ k, B k, v' q = w q) :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv' := by
  refine Quotient.sound (SmoothEulerStructure.homologous_of_eqOn_compl_balls hv hv'
    (fun i : Option (Fin g) => i.elim B₀ B) ?_ ?_ fun q hq => ?_)
  · rintro (_ | k)
    exacts [h₀, hB k]
  · rintro (_ | k) (_ | l) hkl
    exacts [absurd rfl hkl, hd l, (hd k).symm, hd' fun h => hkl (congrArg some h)]
  · have hq' : q ∉ B₀ ∪ ⋃ k, B k := fun hm => hq <| by
      rcases hm with hm | hm
      · exact mem_iUnion.2 ⟨none, hm⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨some k, hk⟩
    exact (e q hq').trans (e' q hq').symm

/-- For one compatible field of a closed manifold, a point of the surface and a tuple with one
point on each lower and on each upper circle, every zero of the field is on the closed trajectory
through a point of the tuple or through the point of the surface, when balls about these are
disjoint. -/
theorem zero_mem_closure_trajectories [CompactSpace M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {z : M} {x : Fin g → M} {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsGeneratorSpinClass.IsCompatibleField H₁ H₂ α β w) {B₀ : Set M} {B : Fin g → Set M}
    {γ₀ : ℝ → M} {γ : Fin g → ℝ → M} (hd : ∀ k, Disjoint B₀ (B k))
    (h₀ : IsMIntegralCurve γ₀ w ∧ γ₀ 0 = z ∧ closure (range γ₀) ⊆ interior B₀)
    (h : ∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧ closure (range (γ k)) ⊆ interior (B k))
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) {p : M} (hp : w p = 0) :
    p ∈ closure (range γ₀) ∪ ⋃ k, closure (range (γ k)) :=
  FloerAnalysis.SpinBalls.zero_mem_closure hw hd h₀ h σ τ hxα hxβ hz hp

/-- The class does not depend on the balls: for one compatible field of a closed manifold, a point
of the surface and a tuple with one point on each lower and on each upper circle, two systems of
balls with fields without zeros equal to the field off them give one class. -/
theorem class_eq_of_balls [CompactSpace M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {z : M} {x : Fin g → M} {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsGeneratorSpinClass.IsCompatibleField H₁ H₂ α β w)
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) {v v' : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : FloerAnalysis.SpinBalls.IsBallChange w z x v)
    (h' : FloerAnalysis.SpinBalls.IsBallChange w z x v') :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv' :=
  FloerAnalysis.SpinBalls.class_eq hw σ τ hxα hxβ hz hv hv' h h'

end Uniqueness

section MorseFunction

open FloerAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The class does not depend on the Morse function: on a closed manifold with a global frame
any two classes of one tuple with a point on each lower and each upper circle are equal,
whatever compatible fields, balls and extensions give them. -/
theorem isGeneratorSpinClass_unique {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
    {x : Fin g → M} (hH : H₁ ∪ H₂ = univ) (hαc : ∀ i, Continuous (α i))
    (hβc : ∀ j, Continuous (β j)) (σ τ : Equiv.Perm (Fin g))
    (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂)
    (hzα : ∀ i, z ∉ range (α i)) (hzβ : ∀ j, z ∉ range (β j))
    {c c' : Manifold.VectorFieldClass (𝓡 3) M}
    (hc : IsGeneratorSpinClass H₁ H₂ α β z x c) (hc' : IsGeneratorSpinClass H₁ H₂ α β z x c') :
    c = c' :=
  SpinClass.isGeneratorSpinClass_unique he hH hαc hβc σ τ hxα hxβ hz hzα hzβ hc hc'

include he in
/-- Given a compatible field, every generator of a diagram with analytic data has exactly one
class, for some numbering, and a generator that a class of Whitney disks joins to it has the
same one. -/
theorem existsUnique_isGeneratorSpinClass {o : Manifold.Orientation (𝓡 3) M}
    (D : AnalyticDiagram o) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsGeneratorSpinClass.IsCompatibleField D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) w)
    (x : D.Generator) :
    ∃ s, (∀ t, (∃ p : Fin (D.genus + 1 - 1) → D.Surface, SymmetricProductSpace.mk p = x.1 ∧
        IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ p) t) ↔
        t = s) ∧
      ∀ y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) →
        ∃ q : Fin (D.genus + 1 - 1) → D.Surface, SymmetricProductSpace.mk q = y.1 ∧
          IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
            (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ q) s := by
  obtain ⟨s, hs⟩ := SpinClass.exists_mem_spinGenerators D hw x
  exact ⟨s, fun t => ⟨fun ht => SpinClass.eq_of_mem_spinGenerators he D ht hs, fun ht => ht ▸ hs⟩,
    fun y ⟨φ⟩ => SpinClass.mem_spinGenerators_of_whitneyClass D he hs φ⟩

end MorseFunction

section Reversal

/-- Reversal: on the diagram with the handlebodies and the two families of circles exchanged the
class is the conjugate one, the class of the negated fields. -/
theorem isGeneratorSpinClass_conj {M : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
    {x : Fin g → M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    IsGeneratorSpinClass H₂ H₁ β α z x (SmoothEulerStructure.conj s) :=
  h.conjugate (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl

end Reversal

section NonExamples

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {α β : Fin g → Circle → M} {z : M} {x : Fin g → M}
  {H₁ H₂ : Set M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- Nothing is given when the upper piece is the whole space. -/
theorem not_isGeneratorSpinClass_univ :
    ¬ IsGeneratorSpinClass H₁ univ α β z x s := by
  rintro ⟨w, ⟨-, a₀, b₀, a, b, f, c, h, -⟩, -⟩
  exact (h (mem_insert _ _)).2 (mem_univ _)

/-- Nothing is given when a point of the tuple is the basepoint. -/
theorem IsGeneratorSpinClass.apply_ne (h : IsGeneratorSpinClass H₁ H₂ α β z x s) (k : Fin g) :
    x k ≠ z := by
  obtain ⟨w, -, B₀, B, γ₀, γ, -, -, hd, -, ⟨-, h0, hB0⟩, hγ, -⟩ := h
  intro e
  exact Set.disjoint_left.1 (hd k)
    (interior_subset (hB0 (subset_closure ⟨0, h0.trans e.symm⟩)))
    (interior_subset ((hγ k).2.2 (subset_closure ⟨0, (hγ k).2.1⟩)))

/-- The points of the tuple are distinct. -/
theorem IsGeneratorSpinClass.injective (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    Function.Injective x := by
  obtain ⟨w, -, B₀, B, γ₀, γ, -, -, -, hp, -, hγ, -⟩ := h
  intro k l e
  by_contra hkl
  exact Set.disjoint_left.1 (hp hkl)
    (interior_subset ((hγ k).2.2 (subset_closure ⟨0, (hγ k).2.1⟩)))
    (interior_subset ((hγ l).2.2 (subset_closure ⟨0, (hγ l).2.1.trans e.symm⟩)))

end NonExamples

/-- Non-example: no class is given to a tuple with a point at the basepoint. -/
theorem not_isGeneratorSpinClass_basepoint (α β : Fin 1 → Circle → S3)
    (s : Manifold.VectorFieldClass (𝓡 3) S3) :
    ¬ IsGeneratorSpinClass upperHemisphere lowerHemisphere α β basepoint (fun _ => basepoint) s :=
  fun h => IsGeneratorSpinClass.apply_ne h 0 rfl

open FourSlabs in
/-- Non-example: the field on four slabs is not compatible, as it has no zero of index `2` on the
upper side, though it has a function increasing along it and the circles are cut out by
trajectories. -/
theorem not_isCompatibleField_fourSlabs :
    ¬ IsGeneratorSpinClass.IsCompatibleField low high lowerCircle upperCircle field := by
  rintro ⟨-, a₀, b₀, a, b, f, c, -, hb, -, -, -, -, -, ⟨-, -, hs, -⟩, -⟩
  obtain ⟨hbh, hbl⟩ := hb (mem_insert_of_mem _ (mem_range_self (0 : Fin 1)))
  obtain ⟨i, hi, hbi⟩ : ∃ i : Fin 4, (i = 2 ∨ i = 3) ∧ b 0 = centrePoint i := by
    simp only [low, high, mem_insert_iff, mem_singleton_iff, not_or] at hbh hbl
    rcases hbh with h | h | h | h
    · exact ⟨2, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, h⟩
    · exact absurd h hbl.2.2.1
    · exact absurd h hbl.2.2.2
  obtain ⟨e, he, hp, h0, hw⟩ := hs 0
  rw [hbi] at hp h0
  have hmin : IsLocalMin (fun q => -height q) (centrePoint i) := by
    filter_upwards [(continuous_subtype_val.tendsto _).eventually
      (eventually_slabIndex_eq (centrePoint i))] with q hq
    have hsi : slabIndex (centrePoint i).1 = i := slabIndex_point i 0 rfl
    rw [neg_le_neg_iff, height, height, fieldFun, fieldFun, hq, hsi]
    have hd : ∀ v : V, diag (index i) v = -v := fun v => by
      ext j
      rcases hi with rfl | rfl <;> simp [diag_apply, FourSlabs.index, j.is_lt]
    rw [hd, hd]
    simp only [centrePoint, point, add_zero, sub_self, neg_zero, inner_zero_right,
      inner_neg_right]
    linarith [real_inner_self_nonneg (x := q.1 - centre i)]
  refine not_isLocalMin_of_linear_on_line (w := field) contMDiff_height.neg one_ne_zero
    (fun q hq => ?_) he hp h0
    (S := fun y => WithLp.toLp 2 fun j : Fin 3 => (if (j : ℕ) < 2 then -1 else 1) * y j) hw
    (v := EuclideanSpace.single 2 (1 : ℝ)) (by simp) (fun t => ?_) hmin
  · have h := height_increases q hq
    have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => -height q) q =
        -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height q := mfderiv_neg
    rw [one_mul]
    exact lt_of_eq_of_lt (DFunLike.congr_fun hd (field q)) (neg_lt_zero.2 h)
  · ext j
    fin_cases j <;> simp

section Index

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The trace of the diagonal map with `k` negative entries. -/
theorem trace_diag {k : ℕ} (hk : k ≤ 3) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (FourSlabs.diag k).toLinearMap = 3 - 2 * k := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [Fin.sum_univ_three, PiLp.inner_apply, EuclideanSpace.basisFun_apply]
  interval_cases k <;> simp [FourSlabs.diag_apply] <;> norm_num

/-- A change of charts is smooth where it is defined. -/
theorem contDiffAt_transition {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (he' : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {q : M} (hq : q ∈ e.source) (hq' : q ∈ e'.source) :
    ContDiffAt ℝ ∞ (e' ∘ e.symm) (e q) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hq))
  have h2 := (contMDiffOn_of_mem_maximalAtlas he').contMDiffAt (e'.open_source.mem_nhds hq')
  exact ContMDiffAt.comp_of_eq h2 h1 (e.left_inv hq)

/-- Property: a zero is standard of one index only. -/
theorem hasStandardZero_unique [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q}
    {p : M} {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 3)
    (h : IsGeneratorSpinClass.HasStandardZero w p k)
    (h' : IsGeneratorSpinClass.HasStandardZero w p l) : k = l := by
  obtain ⟨e, he, hp, h0, hw⟩ := h
  obtain ⟨e', he', hp', h0', hw'⟩ := h'
  set A := fderiv ℝ (e' ∘ e.symm) 0 with hA
  set B := fderiv ℝ (e ∘ e'.symm) 0 with hB
  have hτ : ContDiffAt ℝ ∞ (e' ∘ e.symm) 0 := h0 ▸ contDiffAt_transition he he' hp hp'
  have hτ' : ContDiffAt ℝ ∞ (e ∘ e'.symm) 0 := h0' ▸ contDiffAt_transition he' he hp' hp
  have hτ0 : (e' ∘ e.symm) 0 = 0 := by rw [Function.comp_apply, ← h0, e.left_inv hp, h0', h0]
  have hAB : A.comp B = .id ℝ _ := by
    have h1 : HasFDerivAt ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) (A.comp B) 0 := by
      refine HasFDerivAt.comp 0 ?_ (hτ'.differentiableAt (by simp)).hasFDerivAt
      have : (e ∘ e'.symm) 0 = 0 := by rw [Function.comp_apply, ← h0', e'.left_inv hp', h0, h0']
      rw [this]
      exact (hτ.differentiableAt (by simp)).hasFDerivAt
    refine h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
    have h2 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e'.target := h0' ▸ e'.map_source hp'
    have h3 : e'.symm 0 = p := by rw [← h0', e'.left_inv hp']
    filter_upwards [e'.open_target.mem_nhds h2, (e'.continuousAt_symm h2).preimage_mem_nhds
      (e.open_source.mem_nhds (h3 ▸ hp))] with y hy hy'
    simp [e.left_inv hy', e'.right_inv hy]
  have hkl : A.comp (FourSlabs.diag k) = (FourSlabs.diag l).comp A := by
    have h1 : HasFDerivAt (fun y => fderiv ℝ (e' ∘ e.symm) y (FourSlabs.diag k y))
        (A.comp (FourSlabs.diag k)) 0 := by
      have h2 : DifferentiableAt ℝ (fderiv ℝ (e' ∘ e.symm)) 0 :=
        (hτ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
      refine (h2.hasFDerivAt.clm_apply (FourSlabs.diag k).hasFDerivAt).congr_fderiv ?_
      ext v i
      simp [hA]
    have h2 : HasFDerivAt (fun y => FourSlabs.diag l ((e' ∘ e.symm) y))
        ((FourSlabs.diag l).comp A) 0 :=
      (FourSlabs.diag l).hasFDerivAt.comp 0 (hτ.differentiableAt (by simp)).hasFDerivAt
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have h3 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e.target := h0 ▸ e.map_source hp
    have h4 : e.symm 0 = p := by rw [← h0, e.left_inv hp]
    filter_upwards [e.open_target.mem_nhds h3, (e.continuousAt_symm h3).preimage_mem_nhds
      (e'.open_source.mem_nhds (h4 ▸ hp'))] with y hy hy'
    set q := e.symm y with hq
    have hqs : q ∈ e.source := e.map_target hy
    have heq : e q = y := e.right_inv hy
    have h5 : HasMFDerivAt (𝓡 3) (𝓡 3) e q (mfderiv (𝓡 3) (𝓡 3) e q) :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hqs)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have h6 : HasMFDerivAt (𝓡 3) (𝓡 3) (e' ∘ e.symm) (e q) (fderiv ℝ (e' ∘ e.symm) (e q)) :=
      ((contDiffAt_transition he he' hqs hy').differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h7 : (e' : M → _) =ᶠ[𝓝 q] (e' ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hqs] with x hx
      simp [e.left_inv hx]
    have h8 := ((h6.comp q h5).congr_of_eventuallyEq h7).mfderiv
    have h9 := hw' q hy'
    rw [h8] at h9
    have h10 : fderiv ℝ (e' ∘ e.symm) (e q) (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) e q (w q)) = FourSlabs.diag l (e' q) := h9
    rw [hw q hqs, heq] at h10
    exact h10
  have htr : LinearMap.trace ℝ _ (FourSlabs.diag l).toLinearMap =
      LinearMap.trace ℝ _ (FourSlabs.diag k).toLinearMap := by
    have h1 : (FourSlabs.diag l).toLinearMap =
        A.toLinearMap * ((FourSlabs.diag k).toLinearMap * B.toLinearMap) := by
      ext v i
      have h2 := DFunLike.congr_fun hkl (B v)
      have h3 := DFunLike.congr_fun hAB v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2 h3
      rw [h3] at h2
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) h2.symm
    have h4 : B.toLinearMap * A.toLinearMap = 1 := by
      refine mul_eq_one_comm.1 ?_
      ext v i
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) (DFunLike.congr_fun hAB v)
    rw [h1, LinearMap.trace_mul_comm, mul_assoc, h4, mul_one]
  rw [trace_diag hk, trace_diag hl] at htr
  exact_mod_cast (by linarith : (k : ℝ) = l)

end Index

open FourSlabs in
/-- Example and non-examples: on the four slabs the field that is linear about the centres, with
`n i` negative directions about the `i`-th one, is compatible with two points as circles, one on a
trajectory out of the second centre and one on a trajectory into the third, exactly when the four
zeros have the indices `0`, `1`, `2` and `3`. -/
theorem isCompatibleField_slabs_iff (n : Fin 4 → Fin 4) :
    IsGeneratorSpinClass.IsCompatibleField low high lowerCircle upperCircle
      (Export.SlabFlow.field fun i => n i) ↔ n = id := by
  have hs : ∀ (n : Fin 4 → ℕ) i, IsGeneratorSpinClass.HasStandardZero (Export.SlabFlow.field n)
      (centrePoint i) (n i) := fun n i => by
    obtain ⟨e, he, hp, h0, -, hw⟩ := Export.SlabFlow.exists_chart n i
    exact ⟨e, he, hp, h0, hw⟩
  constructor
  · rintro ⟨-, a₀, b₀, a, b, f, c, ha, hb, -, -, ha₀, hb₀, hz, ⟨h0, h1, h2, h3⟩, -, -, -, hα, hβ⟩
    have hzero : ∀ q ∈ insert a₀ (range a) ∪ insert b₀ (range b), q = centrePoint (slabIndex q.1) :=
      fun q hq => (Export.SlabFlow.field_eq_zero_iff _ q).1 ((hz q).2 hq)
    have ea : a 0 = centrePoint 1 := by
      obtain ⟨-, γ, hγ, h, hlim⟩ := (hα 0).subset ⟨1, rfl⟩
      rw [hzero (a 0) (Or.inl (mem_insert_of_mem _ ⟨0, rfl⟩)),
        slabIndex_eq_of_tendsto hγ.continuous hlim, h]
      exact congrArg centrePoint slabIndex_outPoint
    have eb : b 0 = centrePoint 2 := by
      obtain ⟨-, γ, hγ, h, hlim⟩ := (hβ 0).subset ⟨1, rfl⟩
      rw [hzero (b 0) (Or.inr (mem_insert_of_mem _ ⟨0, rfl⟩)),
        slabIndex_eq_of_tendsto hγ.continuous hlim, h]
      exact congrArg centrePoint slabIndex_inPoint
    have ea₀ : a₀ = centrePoint 0 := by
      have h := ha (mem_insert _ _)
      rw [low_sdiff_high] at h
      exact h.resolve_right fun h => ha₀ ⟨0, ea.trans h.symm⟩
    have eb₀ : b₀ = centrePoint 3 := by
      have h := hb (mem_insert _ _)
      rw [high_sdiff_low] at h
      exact h.resolve_left fun h => hb₀ ⟨0, eb.trans h.symm⟩
    have hi : ∀ i : Fin 4, (n i : ℕ) ≤ 3 := fun i => Nat.lt_succ_iff.1 (n i).is_lt
    funext i
    refine Fin.ext ?_
    fin_cases i
    · exact hasStandardZero_unique (hi 0) (by norm_num) (hs _ 0) (ea₀ ▸ h0)
    · exact hasStandardZero_unique (hi 1) (by norm_num) (hs _ 1) (ea ▸ h1 0)
    · exact hasStandardZero_unique (hi 2) (by norm_num) (hs _ 2) (eb ▸ h2 0)
    · exact hasStandardZero_unique (hi 3) (by norm_num) (hs _ 3) (eb₀ ▸ h3)
  · rintro rfl
    have hh := height_sets (n := fun i => (i : ℕ)) le_rfl one_lt_two
    refine ⟨Export.SlabFlow.contMDiff_field _, centrePoint 0, centrePoint 3, fun _ => centrePoint 1,
      fun _ => centrePoint 2, Export.SlabFlow.height _, 0, ?_, ?_,
      fun x y _ => Subsingleton.elim x y, fun x y _ => Subsingleton.elim x y, ?_, ?_, fun q => ?_,
      ⟨hs _ 0, fun _ => hs _ 1, fun _ => hs _ 2, hs _ 3⟩, Export.SlabFlow.contMDiff_height _,
      Export.SlabFlow.height_increases _, hh, range_lowerCircle le_rfl,
      range_upperCircle one_lt_two⟩
    · rw [range_const, low_sdiff_high]
    · rw [range_const, high_sdiff_low, pair_comm]
    · rw [range_const]
      exact centrePoint_injective.ne (by decide)
    · rw [range_const]
      exact centrePoint_injective.ne (by decide)
    · rw [range_const, range_const]
      exact field_eq_zero_iff_mem q

open TwoHalfSpaces in
/-- Non-example: with the basepoint at a source and the sink in another component no class is
given, since a field without zeros cannot agree with the gradient at the sink. -/
theorem not_isGeneratorSpinClass_twoHalfSpaces (α β : Fin 0 → Circle → space)
    (x : Fin 0 → space) (s : Manifold.VectorFieldClass (𝓡 3) space) :
    ¬ IsGeneratorSpinClass ({source} : Set space) {sink} α β source x s := by
  rintro ⟨w, ⟨-, a₀, b₀, a, b, f, c, -, hb, -, -, -, -, hz, -⟩, B₀, B, γ₀, γ, hB₀, -, -, -,
    ⟨-, h0, hsub⟩, -, v, hv, hoff, -⟩
  have hb₀ : b₀ = sink := (hb (mem_insert _ _)).1
  subst hb₀
  obtain ⟨e, -, ctr, r, hr, htgt, rfl⟩ := hB₀
  have hconn : IsPreconnected (e.symm '' Metric.closedBall ctr r) :=
    (convex_closedBall ctr r).isPreconnected.image _ (e.continuousOn_symm.mono htgt)
  have hmem : source ∈ e.symm '' Metric.closedBall ctr r :=
    interior_subset (hsub (subset_closure ⟨0, h0⟩))
  have hloc : IsLocallyConstant fun q : space => side q.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun q =>
      (continuous_subtype_val.tendsto q).eventually (eventually_side_eq q)
  have hout : sink ∉ e.symm '' Metric.closedBall ctr r := fun hs => by
    have h := hloc.apply_eq_of_isPreconnected hconn hmem hs
    rw [side_source, side_sink] at h
    norm_num at h
  refine hv.2.1 sink ((hoff sink ?_).trans ((hz sink).2 (Or.inr (mem_insert _ _))))
  rintro (h | h)
  · exact hout h
  · exact (mem_iUnion.1 h).choose.elim0

section SphereCircle

open Manifold3.SphereCircle
open FloerAnalysis.SphereCircleFinger (lowerCircle upperCircle bigonPoint)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Non-example: on the diagram of genus one of `S² × S¹` whose circles meet twice, with the
basepoint in a bigon, no crossing has the class of the frame, whatever field and balls are
chosen, and there are crossings. -/
theorem not_isGeneratorSpinClass_sphereCircle :
    (∀ x : Fin 1 → SphereCircleModel.Space, x 0 ∈ range (lowerCircle 0) →
      x 0 ∈ range (upperCircle 0) →
        ¬ IsGeneratorSpinClass lower upper lowerCircle upperCircle bigonPoint x
          SphereCircleModel.frameClass) ∧
      (range (lowerCircle 0) ∩ range (upperCircle 0)).Nonempty :=
  ⟨fun _ hα hβ => FloerAnalysis.SphereCircleFinger.not_isGeneratorSpinClass_frame hα hβ,
    equator 1 1, ⟨1, rfl⟩, ⟨1, by
      show equator (Circle.exp ((1 : Circle) : ℂ).im) 1 = _
      simp⟩⟩

open FloerAnalysis.SphereCircleFinger (outerPoint bigons offCircles)

/-- On that diagram each crossing has exactly one class for each basepoint off the circles: a
gradient-like field is compatible with the diagram and no choice of field or balls matters. -/
theorem existsUnique_class_sphereCircle {z : SphereCircleModel.Space} (hz : z ∈ offCircles)
    {x : Fin 1 → SphereCircleModel.Space} (hα : x 0 ∈ range (lowerCircle 0))
    (hβ : x 0 ∈ range (upperCircle 0)) :
    ∃! s, IsGeneratorSpinClass lower upper lowerCircle upperCircle z x s :=
  FurtherTheory.SpinClassSign.existsUnique_class hz hα hβ

/-- Lemma 2.19 and the sign: when the basepoint moves from outside the bigons into the bigon
`0 < t < h`, where their difference is `-1`, the pairing of the first Chern class of the class of
a crossing with that difference rises by two, so the two classes differ. -/
theorem pairing_sub_basepoints {x : Fin 1 → SphereCircleModel.Space}
    (hα : x 0 ∈ range (lowerCircle 0)) (hβ : x 0 ∈ range (upperCircle 0))
    {s t : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space}
    (hs : IsGeneratorSpinClass lower upper lowerCircle upperCircle bigonPoint x s)
    (ht : IsGeneratorSpinClass lower upper lowerCircle upperCircle outerPoint x t) :
    (∃ k l : ℤ, HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle
        bigons s k ∧
      HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle bigons t l ∧
      k = l + 2) ∧ s ≠ t := by
  obtain ⟨k, l, hk, hl, h⟩ := FurtherTheory.SpinClassSign.exists_pairings hα hβ hs ht
  refine ⟨⟨k, l, hk, hl, h⟩, fun e => ?_⟩
  have := FloerAnalysis.SphereCircleFinger.hasChernPairing_unique
    FloerAnalysis.SphereCircleFinger.bigons_outerPoint.1 (e ▸ hk) hl
  omega

end SphereCircle

section Sign

open FurtherTheory SlabHole

/-- The field of the slab beside the punctured half space is compatible. -/
theorem isCompatibleField_slabBesideHole (α β : Fin 0 → Circle → space) :
    IsGeneratorSpinClass.IsCompatibleField lowerPiece upperPiece α β field := by
  obtain ⟨e, he, hp, h0, hl⟩ := exists_linearising_chart 1 (Or.inl rfl)
  obtain ⟨e', he', hp', h0', hl'⟩ := exists_linearising_chart (-1) (Or.inr rfl)
  refine ⟨contMDiff_field, source, sink, Fin.elim0, Fin.elim0, level, 0, ?_, ?_,
    fun i => i.elim0, fun i => i.elim0, by simp, by simp, fun q => ?_,
    ⟨⟨e, he, hp, h0, fun q hq => (hl q hq).trans ?_⟩, fun i => i.elim0, fun i => i.elim0,
      ⟨e', he', hp', h0', fun q hq => (hl' q hq).trans ?_⟩⟩,
    contMDiff_level, level_increases,
    ⟨fun q hq => le_antisymm hq.1 hq.2, fun q hq => lt_of_le_of_ne hq.1 fun h => hq.2 h.ge,
      fun q hq => lt_of_le_of_ne hq.1 fun h => hq.2 h.ge⟩,
    fun i => i.elim0, fun j => j.elim0⟩
  · simp only [range_eq_empty, insert_empty_eq, singleton_subset_iff]
    exact ⟨level_source_sink.1.le, fun h => absurd h (not_le.2 level_source_sink.1)⟩
  · simp only [range_eq_empty, insert_empty_eq, singleton_subset_iff]
    exact ⟨level_source_sink.2.le, fun h => absurd h (not_le.2 level_source_sink.2)⟩
  · rw [field_eq_zero_iff]
    simp [or_comm]
  · ext i
    simp
  · ext i
    have : (i : ℕ) < 3 := i.is_lt
    simp [this]

/-- Example: on the slab beside the punctured half space a field pointing away from the hole, as
the gradient does, gives the class. -/
theorem isGeneratorSpinClass_slabBesideHole (α β : Fin 0 → Circle → space) (x : Fin 0 → space) :
    IsGeneratorSpinClass lowerPiece upperPiece α β SlabHole.basepoint x
      (Manifold.VectorFieldClass.mk turnedField isRelativeVectorField_turnedField) := by
  obtain ⟨e, he, ht, hb⟩ := exists_chart_ball₀
  exact ⟨field, isCompatibleField_slabBesideHole α β, ball₀, Fin.elim0, axisCurve, Fin.elim0,
    ⟨e, he, 0, 5 / 4, by norm_num, ht, hb⟩, fun k => k.elim0, fun k => k.elim0,
    fun k => k.elim0, ⟨isMIntegralCurve_axisCurve, axisCurve_zero, closure_axisCurve_subset⟩,
    fun k => k.elim0, turnedField, isRelativeVectorField_turnedField,
    fun q hq => turnedField_eq q fun h => hq (Or.inl h), rfl⟩

/-- Non-example: the opposite of that field, which points into the sphere about the hole as the
opposite of the gradient does, does not give the class, whatever compatible field and balls are
chosen. -/
theorem not_isGeneratorSpinClass_slabBesideHole_neg (α β : Fin 0 → Circle → space)
    (x : Fin 0 → space) :
    ¬ IsGeneratorSpinClass lowerPiece upperPiece α β SlabHole.basepoint x
      (Manifold.VectorFieldClass.mk (fun q => -turnedField q)
        isRelativeVectorField_neg_turnedField) := by
  rintro ⟨w, ⟨-, a₀, b₀, a, b, f, c, ha, hb, -, -, -, -, hz, -, hf, hd, hlev, -⟩, B₀, B, γ₀, γ,
    ⟨e, -, ctr, r, -, ht, rfl⟩, -, -, -, ⟨-, h0, hsub⟩, -, v, hv, hoff, hmk⟩
  have hne : ∀ q ∈ lowerPiece ∩ upperPiece, w q ≠ 0 := fun q hq h => by
    simp only [range_eq_empty, insert_empty_eq, singleton_subset_iff] at ha hb hz
    rcases (hz q).1 h with h | h <;> rw [mem_singleton_iff.1 h] at hq
    exacts [ha.2 hq.2, hb.2 hq.1]
  have hconn : IsPreconnected (e.symm '' Metric.closedBall ctr r) :=
    (convex_closedBall ctr r).isPreconnected.image _ (e.continuousOn_symm.mono ht)
  have hmem : SlabHole.basepoint ∈ e.symm '' Metric.closedBall ctr r :=
    interior_subset (hsub (subset_closure ⟨0, h0⟩))
  refine not_homologous_of_inner_neg (v := fun q => -turnedField q) (u := v) (fun q hq => ?_)
    (fun q hq => ?_) (Quotient.exact hmk.symm)
  · show ⟪q.1 - hole, -vec (turnedField q)⟫_ℝ < 0
    rw [vec_turnedField_of_sphere hq, inner_neg_right, real_inner_self_eq_norm_sq, hq]
    norm_num
  · rw [hoff q fun h => h.elim (sphere_notMem hconn hmem hq) fun h => (mem_iUnion.1 h).choose.elim0]
    exact inner_pos_of_increasing hf hd hlev hne hq

end Sign

end SpinClassSanity

end HeegaardFloer
