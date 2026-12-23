/-
Discs of two pairs of a triple pass to each other along triangles with one middle corner.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HS.DiagramAssembly
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Discs and levels along triangles

Let `θ` be a generator of `(b, c)` with classes of discs to itself of index zero and of any jumps
across the circles of either family that vanish at the marked points.  Take two triangles of index
zero through `θ` that vanish at the marked points.  A disc of `(a, c)` between their last corners
then gives one of `(a, b)` between their first corners with the same index and the same values at
the marked points, and conversely.  So levels of `(a, b)` and of `(a, c)` differ alike along such
triangles.

## Main results

* `FarFloer.Signs.IsTriangleStep`: a triangle of index zero through `θ` that vanishes at the marked
  points.
* `FarFloer.Signs.HasFreeJumps`: the hypothesis on `θ`.
* `FarFloer.Signs.exists_class_of_isTriangleStep`: the discs, from the last corners to the first.
* `FarFloer.Signs.exists_class_of_isTriangleStep_symm`: the discs, from the first corners to the
  last.
* `FarFloer.Signs.level_sub_level_eq_of_isTriangleStep`: the levels.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram}

/-- Some class of triangles through `θ` from `x` to `v` has index zero and vanishes at the
basepoints and at the points `z`. -/
def IsTriangleStep (D : PointedDiagram) (z : Finset D.Surface)
    (a b c : Fin D.d → Circle → D.Surface) (θ x v : SymmetricProductSpace D.Surface D.d) : Prop :=
  ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    (f : D.Surface → ℤ),
    IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0 ∧ IsTriangleMultiplicities a b c ψ f ∧
      ∀ p ∈ range D.w ∪ (z : Set D.Surface), f p = 0

/-- The classes of discs of index zero from `θ` to itself that vanish at the basepoints and at the
points `z` take all jumps across the circles of `b`, and all jumps across those of `c`. -/
def HasFreeJumps (D : PointedDiagram) (z : Finset D.Surface) (b c : Fin D.d → Circle → D.Surface)
    (θ : SymmetricProductSpace D.Surface D.d) : Prop :=
  ∀ n : Fin D.d → ℤ,
    (∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (f : D.Surface → ℤ),
      IsDomain (range ∘ b) (range ∘ c) φ f ∧ IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧
        (∀ p ∈ range D.w ∪ (z : Set D.Surface), f p = 0) ∧
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (n k)) ∧
    ∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (f : D.Surface → ℤ),
      IsDomain (range ∘ b) (range ∘ c) φ f ∧ IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧
        (∀ p ∈ range D.w ∪ (z : Set D.Surface), f p = 0) ∧
        ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump f (c k) t (n k)

/-- A point off the circles of two families is off their curves. -/
private theorem mem_offCurves {p : D.Surface} {u v : Fin D.d → Circle → D.Surface}
    (hu : ∀ k, p ∉ range (u k)) (hv : ∀ k, p ∉ range (v k)) :
    p ∈ offCurves (range ∘ u) (range ∘ v) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨hu, hv⟩

variable {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}
  {θ : SymmetricProductSpace D.Surface D.d} (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
  (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
  (hac : CurveFamily.Crosses a c)
  (hz : ∀ p ∈ range D.w ∪ (z : Set D.Surface),
    p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
  (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c)) (hθ : HasFreeJumps D z b c θ)
  {x y : (withCircles ha hb hab).Generator} {x' y' : (withCircles ha hc hac).Generator}
  (hx : IsTriangleStep D z a b c θ x.1 x'.1) (hy : IsTriangleStep D z a b c θ y.1 y'.1)
include hbc hz hθb hθc hθ hx hy

/-- **Discs pass along triangles** from the last corners to the first. -/
theorem exists_class_of_isTriangleStep
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x'.1 y'.1) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) φ μ) :
    ∃ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1,
      IsMaslovIndex (range ∘ a) (range ∘ b) φ' μ ∧
        ∀ p ∈ range D.w ∪ (z : Set D.Surface), ∀ n,
          IsClassMultiplicity (range ∘ a) (range ∘ c) p φ n →
            IsClassMultiplicity (range ∘ a) (range ∘ b) p φ' n := by
  obtain ⟨ψx, fx, hμx, hfx, hx₀⟩ := hx
  obtain ⟨ψy, fy, hμy, hfy, hy₀⟩ := hy
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hA : CurveFamily.IsCurveFamily a := (withCircles ha hb hab).isCurveFamily_lower
  have hB : CurveFamily.IsCurveFamily b := (withCircles ha hb hab).isCurveFamily_upper
  have hC : CurveFamily.IsCurveFamily c := (withCircles ha hc hac).isCurveFamily_upper
  choose t hta htb using fun k => exists_angle_notMem_two hA hC hB
    (crosses_swap hac) (crosses_swap hbc) k
  choose jx hjx using fun k => exists_hasJump_third hA hB hC hfx (hta k) (htb k)
  choose jy hjy using fun k => exists_hasJump_third hA hB hC hfy (hta k) (htb k)
  obtain ⟨-, -, s', t', -, -, -, -, -, hjf⟩ := exists_boundary_jumps hA hC hf
  obtain ⟨-, π₀, fπ, hfπ, hμπ, hπ₀, hjπ⟩ :=
    hθ fun k => jy k - (jx k + crossCount (t k) (s' k) (t' k))
  have hF : IsTriangleMultiplicities a b c (spliceSecond π₀ (spliceThird ψx φ))
      (fπ + (fx + f)) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hfπ p (mem_offCurves h₂ h₃) _).2 rfl)
      (isTriangleMultiplicity_spliceThird (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
        h₁ h₂ h₃ (hfx p h₁ h₂ h₃) ((hf p (mem_offCurves h₁ h₃) _).2 rfl))
  obtain ⟨φ', hμ', hφ'⟩ := exists_class_difference_third hA hB hC hab hbc hac x.2.1 x.2.2 y.2.1
    y.2.2 hθb hθc y'.2.1 y'.2.2 hμy (Polygon.isTriangleIndex_spliceSecond hA hB hC hab hbc hac hμπ
      (Polygon.isTriangleIndex_spliceThird hA hB hC hab hbc hac hμx hμ)) hfy hF fun k =>
      ⟨t k, jy k, hta k, htb k, by
        have h := (hjπ k (t k) (htb k)).add ((hjx k).add (hjf k (t k) (hta k)))
        rwa [sub_add_cancel] at h, hjy k⟩
  refine ⟨φ', by simpa using hμ', fun p hp n hn => ?_⟩
  have off : ∀ {u : Fin D.d → Circle → D.Surface}, p ∉ circleSet u → ∀ k, p ∉ range (u k) :=
    fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨h₁, h₂, h₃⟩ := hz p hp
  have h := hφ' p (off h₁) (off h₂) (off h₃)
  rwa [show (fπ + (fx + f)) p - fy p = n by
    simp [hπ₀ p hp, hx₀ p hp, hy₀ p hp, ((hf p (mem_offCurves (off h₁) (off h₃)) n).1 hn)]] at h

/-- **Discs pass along triangles** from the first corners to the last. -/
theorem exists_class_of_isTriangleStep_symm
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) :
    ∃ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x'.1 y'.1,
      IsMaslovIndex (range ∘ a) (range ∘ c) φ' μ ∧
        ∀ p ∈ range D.w ∪ (z : Set D.Surface), ∀ n,
          IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n →
            IsClassMultiplicity (range ∘ a) (range ∘ c) p φ' n := by
  obtain ⟨ψx, fx, hμx, hfx, hx₀⟩ := hx
  obtain ⟨ψy, fy, hμy, hfy, hy₀⟩ := hy
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hA : CurveFamily.IsCurveFamily a := (withCircles ha hb hab).isCurveFamily_lower
  have hB : CurveFamily.IsCurveFamily b := (withCircles ha hb hab).isCurveFamily_upper
  have hC : CurveFamily.IsCurveFamily c := (withCircles ha hc hac).isCurveFamily_upper
  choose t hta htc using fun k => exists_angle_notMem_two hA hB hC (crosses_swap hab) hbc k
  choose jx hjx using fun k => exists_hasJump_second hA hB hC hfx (hta k) (htc k)
  choose jy hjy using fun k => exists_hasJump_second hA hB hC hfy (hta k) (htc k)
  obtain ⟨-, -, s', t', -, -, -, -, -, hjf⟩ := exists_boundary_jumps hA hB hf
  obtain ⟨⟨π₀, fπ, hfπ, hμπ, hπ₀, hjπ⟩, -⟩ :=
    hθ fun k => jx k - (crossCount (t k) (s' k) (t' k) + jy k)
  have hF : IsTriangleMultiplicities a b c (spliceSecond π₀ (spliceFirst φ ψy))
      (fπ + (f + fy)) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hfπ p (mem_offCurves h₂ h₃) _).2 rfl)
      (isTriangleMultiplicity_spliceFirst (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
        h₁ h₂ h₃ ((hf p (mem_offCurves h₁ h₂) _).2 rfl) (hfy p h₁ h₂ h₃))
  obtain ⟨φ', hμ', hφ'⟩ := exists_class_difference_second hA hB hC hab hbc hac x.2.1 x.2.2 hθb hθc
    x'.2.1 x'.2.2 y'.2.1 y'.2.2 hμx (Polygon.isTriangleIndex_spliceSecond hA hB hC hab hbc hac hμπ
      (Polygon.isTriangleIndex_spliceFirst hA hB hC hab hbc hac hμ hμy)) hfx hF fun k =>
      ⟨t k, jx k, hta k, htc k, by
        have h := (hjπ k (t k) (htc k)).add ((hjf k (t k) (hta k)).add (hjy k))
        rwa [sub_add_cancel] at h, hjx k⟩
  refine ⟨φ', by simpa using hμ', fun p hp n hn => ?_⟩
  have off : ∀ {u : Fin D.d → Circle → D.Surface}, p ∉ circleSet u → ∀ k, p ∉ range (u k) :=
    fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨h₁, h₂, h₃⟩ := hz p hp
  have h := hφ' p (off h₁) (off h₂) (off h₃)
  rwa [show (fπ + (f + fy)) p - fx p = n by
    simp [hπ₀ p hp, hx₀ p hp, hy₀ p hp, ((hf p (mem_offCurves (off h₁) (off h₂)) n).1 hn)]] at h

/-- **Levels differ alike along triangles** whose corners on one side are joined. -/
theorem level_sub_level_eq_of_isTriangleStep {L : (withCircles ha hb hab).Generator → ℤ}
    (hL : (withCircles ha hb hab).IsLevel z L) {B : (withCircles ha hc hac).Generator → ℤ}
    (hB : (withCircles ha hc hac).IsLevel z B)
    (hj : Joined (withCircles ha hc hac) x' y' ∨ Joined (withCircles ha hb hab) x y) :
    L x - L y = B x' - B y' := by
  rcases hj with ⟨φ, n, hn⟩ | ⟨φ, n, hn⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (withCircles ha hc hac).isCurveFamily_lower (withCircles ha hc hac).isCurveFamily_upper hac φ
    obtain ⟨φ', -, hφ'⟩ := exists_class_of_isTriangleStep ha hb hc hab hbc hac hz hθb hθc hθ hx hy
      φ hμ
    have hfz : ∀ p ∈ z, IsClassMultiplicity (range ∘ a) (range ∘ c) p φ (f p) := fun p hp =>
      (hf p (mem_offCurves (fun k hk => (hz p (Or.inr hp)).1 (mem_iUnion.2 ⟨k, hk⟩))
        fun k hk => (hz p (Or.inr hp)).2.2 (mem_iUnion.2 ⟨k, hk⟩)) _).2 rfl
    rw [hL x y φ' n f (fun i => hφ' _ (Or.inl ⟨i, rfl⟩) _ (hn i)) fun p hp =>
      hφ' _ (Or.inr hp) _ (hfz p hp), hB x' y' φ n f hn hfz]
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (withCircles ha hb hab).isCurveFamily_lower (withCircles ha hb hab).isCurveFamily_upper hab φ
    obtain ⟨φ', -, hφ'⟩ := exists_class_of_isTriangleStep_symm ha hb hc hab hbc hac hz hθb hθc hθ
      hx hy φ hμ
    have hfz : ∀ p ∈ z, IsClassMultiplicity (range ∘ a) (range ∘ b) p φ (f p) := fun p hp =>
      (hf p (mem_offCurves (fun k hk => (hz p (Or.inr hp)).1 (mem_iUnion.2 ⟨k, hk⟩))
        fun k hk => (hz p (Or.inr hp)).2.1 (mem_iUnion.2 ⟨k, hk⟩)) _).2 rfl
    rw [hL x y φ n f hn hfz, hB x' y' φ' n f (fun i => hφ' _ (Or.inl ⟨i, rfl⟩) _ (hn i))
      fun p hp => hφ' _ (Or.inr hp) _ (hfz p hp)]

end FarFloer.Signs

end
