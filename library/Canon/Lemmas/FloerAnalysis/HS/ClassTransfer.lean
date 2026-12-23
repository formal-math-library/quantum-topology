/-
Classes of disks pass along triangles with the top generator of a quadruple.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleAssembly
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Passing classes along triangles

Let `θ` be a generator of the pair `(1, 2)` of a quadruple, with periodic classes of index zero
that jump by any given numbers across the curves of either family.  Along two `w`-free triangles
of index zero with `θ` the classes of disks of the pair `(0, 1)` then pass to those of `(0, 2)` and
back, with index, multiplicities at the basepoints and differences of compatible levels kept.

## Main results

* `FloerAnalysis.HS.HasPrescribedJumps`: the hypothesis on `θ`.
* `FloerAnalysis.HS.passesClasses_of_topJoined`: the passage.
* `FloerAnalysis.HS.exists_int_level_of_topJoined`: the levels along one triangle differ by an
  integer.
* `FloerAnalysis.HS.isLevelSystem_empty`: zero levels for no points.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.HS

/-- Classes of disks from `θ` to itself of index zero, zero at the basepoints, take all jumps
across the curves of the first of the two families, and all across those of the second. -/
def HasPrescribedJumps (Q : MultiDiagram 4) (θ : Q.Generator 1 2) : Prop :=
  (∀ n : Fin Q.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) θ.1 θ.1) (f : Q.Surface → ℤ),
    IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ f ∧
    IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ 0 ∧ (∀ i, f (Q.w i) = 0) ∧
    ∀ k t, (∀ j, Q.curve 1 k (Circle.exp t) ∉ range (Q.curve 2 j)) →
      HasJump f (Q.curve 1 k) t (n k)) ∧
  ∀ n : Fin Q.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) θ.1 θ.1) (f : Q.Surface → ℤ),
    IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ f ∧
    IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ 0 ∧ (∀ i, f (Q.w i) = 0) ∧
    ∀ k t, (∀ j, Q.curve 2 k (Circle.exp t) ∉ range (Q.curve 1 j)) →
      HasJump f (Q.curve 2 k) t (n k)

variable {Q : MultiDiagram 4}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {θ : Q.Generator 1 2} {A : ∀ i j, Q.Generator i j → ℚ} {u : Finset Q.Surface}

/-- Two families of a quadruple cross. -/
theorem crosses_curve {i j : Fin 4} (h : i ≠ j) :
    CurveFamily.Crosses (Q.curve i) (Q.curve j) :=
  (Q.pair i j h).crosses

/-- A basepoint is off every circle. -/
theorem w_notMem_range (m : Fin Q.k) (i : Fin 4) (k : Fin Q.d) :
    Q.w m ∉ range (Q.curve i k) := fun h => Q.w_notMem m i (mem_iUnion.2 ⟨k, h⟩)

/-- A point off two families is off their curves. -/
theorem mem_offCurves_of_forall {i j : Fin 4} {p : Q.Surface}
    (hi : ∀ k, p ∉ range (Q.curve i k)) (hj : ∀ k, p ∉ range (Q.curve j k)) :
    p ∈ offCurves (range ∘ Q.curve i) (range ∘ Q.curve j) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨hi, hj⟩

/-- Zero levels are compatible for no points. -/
theorem isLevelSystem_empty : Q.IsLevelSystem ∅ fun _ _ _ => 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩

/-- The level relation of a triangle with `θ`, read from its multiplicities. -/
theorem level_triangle (hA : Q.IsLevelSystem u A)
    (hu : ∀ p ∈ u, ∀ i k, p ∉ range (Q.curve i k))
    {x : Q.Generator 0 1} {x' : Q.Generator 0 2}
    {ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 x'.1}
    (hw : IsWFreeTriangle Q.w ψ) {f : Q.Surface → ℤ}
    (hf : IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2) ψ f) :
    A 0 1 x + A 1 2 θ - A 0 2 x' = ((∑ p ∈ u, f p : ℤ) : ℚ) := by
  rw [hA.2 0 1 2 (by decide) (by decide) x θ x' ψ hw f
    fun p hp => hf p (hu p hp 0) (hu p hp 1) (hu p hp 2)]
  push_cast
  rfl

/-- **Integrality.**  Along a triangle with `θ` the compatible levels differ by an integer. -/
theorem exists_int_level_of_topJoined (hA : Q.IsLevelSystem u A)
    (hu : ∀ p ∈ u, ∀ i k, p ∉ range (Q.curve i k)) {x : Q.Generator 0 1} {x' : Q.Generator 0 2}
    (h : TopJoined Q K θ x x') : ∃ m : ℤ, (m : ℚ) = A 0 1 x + A 1 2 θ - A 0 2 x' := by
  obtain ⟨-, ψ, hw, -, -⟩ := h
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  exact ⟨_, (level_triangle hA hu hw hf).symm⟩

/-- A periodic class at `θ` does not shift the levels. -/
theorem sum_eq_zero_of_periodic (hA : Q.IsLevelSystem u A)
    (hu : ∀ p ∈ u, ∀ i k, p ∉ range (Q.curve i k))
    {φ : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 θ.1}
    {f : Q.Surface → ℤ} (hf : IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ f)
    (hw : ∀ i, f (Q.w i) = 0) : ((∑ p ∈ u, f p : ℤ) : ℚ) = 0 := by
  have hfree : IsWFree (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w φ := fun i n => by
    rw [hf _ (mem_offCurves_of_forall (w_notMem_range i 1) (w_notMem_range i 2)) n, hw i]
  have h := hA.1 1 2 (by decide) θ θ φ hfree f
    fun p hp => (hf p (mem_offCurves_of_forall (hu p hp 1) (hu p hp 2)) _).2 rfl
  push_cast
  linarith

/-- **Passage of classes.**  Along two `w`-free triangles of index zero with `θ` the classes pass
in both directions, compatibly with the levels. -/
theorem passesClasses_of_topJoined (hθ : HasPrescribedJumps Q θ) (hA : Q.IsLevelSystem u A)
    (hu : ∀ p ∈ u, ∀ i k, p ∉ range (Q.curve i k)) {x y : Q.Generator 0 1}
    {x' y' : Q.Generator 0 2} (hx : TopJoined Q K θ x x') (hy : TopJoined Q K θ y y') :
    PassesClasses (Q.pair 0 1 (by decide)) (Q.pair 0 2 (by decide)) rfl u u (A 0 1) (A 0 2)
        x y x' y' ∧
      PassesClasses (Q.pair 0 2 (by decide)) (Q.pair 0 1 (by decide)) rfl u u (A 0 2) (A 0 1)
        x' y' x y := by
  obtain ⟨-, ψx, hwx, hμx, -⟩ := hx
  obtain ⟨-, ψy, hwy, hμy, -⟩ := hy
  obtain ⟨fx, hfx⟩ := exists_isTriangleMultiplicities ψx
  obtain ⟨fy, hfy⟩ := exists_isTriangleMultiplicities ψy
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  have hw0 : ∀ {f : Q.Surface → ℤ} {x₁ : Q.Generator 0 1} {x₂ : Q.Generator 0 2}
      {ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x₁.1 θ.1 x₂.1},
      IsWFreeTriangle Q.w ψ →
      IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2) ψ f → ∀ i, f (Q.w i) = 0 :=
    fun h hf i => (h i _).1
      (hf _ (w_notMem_range i 0) (w_notMem_range i 1) (w_notMem_range i 2))
  have hlx := level_triangle hA hu hwx hfx
  have hly := level_triangle hA hu hwy hfy
  constructor
  · intro φ μ f hμ hf
    -- the jumps at one point of each curve of the middle family
    choose t hta htc using fun k => exists_angle_notMem_two ha hb hc
      (crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 0 by decide)) hbc k
    choose jx hjx using fun k => exists_hasJump_second ha hb hc hfx (hta k) (htc k)
    choose jy hjy using fun k => exists_hasJump_second ha hb hc hfy (hta k) (htc k)
    obtain ⟨-, -, s', t', -, -, -, -, -, hjf⟩ := exists_boundary_jumps ha hb hf
    obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ :=
      hθ.1 fun k => jx k - (crossCount (t k) (s' k) (t' k) + jy k)
    have hμ' := Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ
      (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ ((hμy 0).2 rfl))
    have hF : IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
        (spliceSecond π₀ (spliceFirst φ ψy)) (fπ + (f + fy)) := fun p h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
        (c := range ∘ Q.curve 2) h₁ h₂ h₃
        ((hfπ p (mem_offCurves_of_forall h₂ h₃) _).2 rfl)
        (isTriangleMultiplicity_spliceFirst (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
          (c := range ∘ Q.curve 2) h₁ h₂ h₃
          ((hf p (mem_offCurves_of_forall h₁ h₂) _).2 rfl) (hfy p h₁ h₂ h₃))
    obtain ⟨φ', hμφ', hφ'⟩ := exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
      θ.2.1 θ.2.2 x'.2.1 x'.2.2 y'.2.1 y'.2.2 ((hμx 0).2 rfl) hμ' hfx hF fun k =>
        ⟨t k, jx k, hta k, htc k, by
          have h := (hjπ k (t k) (htc k)).add ((hjf k (t k) (hta k)).add (hjy k))
          rwa [sub_add_cancel] at h, hjx k⟩
    obtain ⟨f', hf'⟩ := exists_isDomain φ'
    have hval : ∀ p, (∀ k, p ∉ range (Q.curve 0 k)) → (∀ k, p ∉ range (Q.curve 1 k)) →
        (∀ k, p ∉ range (Q.curve 2 k)) → f' p = fπ p + (f p + fy p) - fx p :=
      fun p h₁ h₂ h₃ => ((hf' p (mem_offCurves_of_forall h₁ h₃) _).1 (hφ' p h₁ h₂ h₃)).symm
    refine ⟨φ', f', by simpa using hμφ', hf', fun i => ?_, ?_⟩
    · change f' (Q.w i) = f (Q.w i)
      rw [hval _ (w_notMem_range i 0) (w_notMem_range i 1) (w_notMem_range i 2), hwπ i,
        hw0 hwy hfy i, hw0 hwx hfx i]
      ring
    · rw [Finset.sum_congr rfl fun p hp => hval p (hu p hp 0) (hu p hp 1) (hu p hp 2)]
      have h0 := sum_eq_zero_of_periodic hA hu hfπ hwπ
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      push_cast at h0 hlx hly ⊢
      linarith
  · intro φ μ f hμ hf
    -- the jumps at one point of each curve of the last family
    choose t hta htb using fun k => exists_angle_notMem_two ha hc hb
      (crosses_curve (Q := Q) (show (2 : Fin 4) ≠ 0 by decide))
      (crosses_curve (Q := Q) (show (2 : Fin 4) ≠ 1 by decide)) k
    choose jx hjx using fun k => exists_hasJump_third ha hb hc hfx (hta k) (htb k)
    choose jy hjy using fun k => exists_hasJump_third ha hb hc hfy (hta k) (htb k)
    obtain ⟨-, -, s', t', -, -, -, -, -, hjf⟩ := exists_boundary_jumps ha hc hf
    obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ :=
      hθ.2 fun k => jy k - (jx k + crossCount (t k) (s' k) (t' k))
    have hμ' := Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ
      (Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac ((hμx 0).2 rfl) hμ)
    have hF : IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
        (spliceSecond π₀ (spliceThird ψx φ)) (fπ + (fx + f)) := fun p h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
        (c := range ∘ Q.curve 2) h₁ h₂ h₃
        ((hfπ p (mem_offCurves_of_forall h₂ h₃) _).2 rfl)
        (isTriangleMultiplicity_spliceThird (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
          (c := range ∘ Q.curve 2) h₁ h₂ h₃ (hfx p h₁ h₂ h₃)
          ((hf p (mem_offCurves_of_forall h₁ h₃) _).2 rfl))
    obtain ⟨φ', hμφ', hφ'⟩ := exists_class_difference_third ha hb hc hab hbc hac x.2.1 x.2.2
      y.2.1 y.2.2 θ.2.1 θ.2.2 y'.2.1 y'.2.2 ((hμy 0).2 rfl) hμ' hfy hF fun k =>
        ⟨t k, jy k, hta k, htb k, by
          have h := (hjπ k (t k) (htb k)).add ((hjx k).add (hjf k (t k) (hta k)))
          rwa [sub_add_cancel] at h, hjy k⟩
    obtain ⟨f', hf'⟩ := exists_isDomain φ'
    have hval : ∀ p, (∀ k, p ∉ range (Q.curve 0 k)) → (∀ k, p ∉ range (Q.curve 1 k)) →
        (∀ k, p ∉ range (Q.curve 2 k)) → f' p = fπ p + (fx p + f p) - fy p :=
      fun p h₁ h₂ h₃ => ((hf' p (mem_offCurves_of_forall h₁ h₂) _).1 (hφ' p h₁ h₂ h₃)).symm
    refine ⟨φ', f', by simpa using hμφ', hf', fun i => ?_, ?_⟩
    · change f' (Q.w i) = f (Q.w i)
      rw [hval _ (w_notMem_range i 0) (w_notMem_range i 1) (w_notMem_range i 2), hwπ i,
        hw0 hwy hfy i, hw0 hwx hfx i]
      ring
    · rw [Finset.sum_congr rfl fun p hp => hval p (hu p hp 0) (hu p hp 1) (hu p hp 2)]
      have h0 := sum_eq_zero_of_periodic hA hu hfπ hwπ
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      push_cast at h0 hlx hly ⊢
      linarith

end FloerAnalysis.HS
