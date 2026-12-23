/-
With rigid indices triangles of small index do not bubble.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.CoreTurns
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.SpliceTurns
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Bounded charts from rigidity

Triangles that bubble leave a composite of a triangle and discs whose index is not negative and
whose multiplicities at the basepoints sum to less, by at least one, than those of triangles of
the sequence, and along which given maps to the circle turn as along one of these.  If the index
minus twice this sum depends only on the corners, the index is smaller by at least two, so
triangles of index at most one of bounded energy have bounded charts.

## Main results

* `FloerAnalysis.MultiAnalyticData.multiplicity_nonneg_of_holomorphicIn`: positivity for the discs.
* `FloerAnalysis.MultiAnalyticData.exists_deficit_class`: the composite.
* `FloerAnalysis.MultiAnalyticData.hasBoundedCharts_of_sum_rigid`,
  `FloerAnalysis.MultiAnalyticData.hasBoundedCharts_of_rigid`: bounded charts, for any number of
  basepoints and for one.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FloerAnalysis

open FamilySpace (Family)

/-- The multiplicity of the class of a disc does not depend on the names of its ends. -/
theorem hasClassMultiplicity_congr_ends {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S}
    {x y x' y' : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {p : S} {n : ℤ}
    (hx : x = x') (hy : y = y') (h : IsWhitneyDisk (torus a) (torus b) x y u)
    (h' : IsWhitneyDisk (torus a) (torus b) x' y' u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p (Quot.mk _ ⟨u, h⟩) n) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p (Quot.mk _ ⟨u, h'⟩) n := by
  subst hx hy
  exact hn

namespace MultiDiagram

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {κ : Type*} {q : κ → D.Surface} {κ' : Type*}
  {h : κ' → C(SymmetricProductSpace D.Surface D.d, Circle)} {t : κ' → ℝ × ℝ}

/-- A class of index at least `μ` is one of index at least any smaller number. -/
theorem IndexAtLeast.mono {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {c : D.TriClass x y v} {μ μ' : ℤ} (h : D.IndexAtLeast c μ) (hle : μ' ≤ μ) :
    D.IndexAtLeast c μ' := by
  obtain ⟨ν, hν, hν'⟩ := h
  exact ⟨ν, hν, hle.trans hν'⟩

/-- A chain of discs at the first vertex splices into a class of triangles, to which it
adds its turns. -/
theorem exists_spliceFirst_chain (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) (h1 : D.HasPositiveIndex i j Jab)
    {x x' : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {m : ℕ}
    {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {L : ℕ}
    {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator i j}
    (hch : D.IsDiscChain Jab x x' xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (xs k) (ys k)
      (w k))
    {n : κ → Fin m → ℤ}
    (hn : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) (q o) (Quot.mk _ ⟨w k, hw k⟩) (n o k))
    {c : D.TriClass x' y v} {n₀ : κ → ℤ} {μ : ℤ} (hc : D.IndexAtLeast c μ)
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) c (n₀ o)) {f : Fin m → κ' → ℝ}
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (w k z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a) (ht : HasTurns h c t) :
    ∃ c' : D.TriClass x y v, D.IndexAtLeast c' μ ∧
      (∀ o, IsTriangleMultiplicity (q o) c' (n₀ o + ∑ k, n o (ι k))) ∧
      HasTurns h c' (fun a => ((t a).1 + ∑ k, f (ι k) a, (t a).2 + ∑ k, f (ι k) a)) := by
  induction L generalizing x with
  | zero =>
    obtain rfl : x = x' := hch.first.symm.trans hch.last
    exact ⟨c, hc, fun o => by simpa using hn₀ o, by simpa using ht⟩
  | succ L ih =>
    have hch' : D.IsDiscChain Jab (p (0 : Fin (L + 1)).succ) x' xs ys w (ι ∘ Fin.succ)
        (p ∘ Fin.succ) :=
      { injective := hch.injective.comp (Fin.succ_injective _)
        first := rfl
        last := by simpa [Fin.succ_last] using hch.last
        source := fun k => by simpa [Fin.castSucc_succ] using hch.source k.succ
        target := fun k => hch.target k.succ
        mem := fun k => by simpa [Fin.castSucc_succ] using hch.mem k.succ }
    obtain ⟨c₁, hc₁, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (0 : Fin (L + 1)).castSucc = x := by simpa using hch.first
    obtain ⟨hwd, hmem, hne⟩ := hch.mem 0
    refine ⟨spliceFirst (Quot.mk _ ⟨w (ι 0), hwd⟩) c₁, (IndexAtLeast.spliceFirst hij hjl hil h1
      ⟨w (ι 0), hmem, hne⟩ hc₁).mono (by linarith), fun o => ?_, ?_⟩
    · have h := isTriangleMultiplicity_spliceFirst (hq o i) (hq o j) (hq o l)
        (hasClassMultiplicity_congr_ends (hch.source 0) (hch.target 0) (hw _) hwd (hn o _)) (hn₁ o)
      rw [show n₀ o + ∑ k, n o (ι k) = n o (ι 0) + (n₀ o + ∑ k, n o ((ι ∘ Fin.succ) k)) by
        rw [Fin.sum_univ_succ]; simp only [Function.comp_apply]; ring]
      exact h
    · convert ht₁.spliceFirst hwd (hf (ι 0)) using 1
      funext a
      refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_succ] <;> ring

/-- A chain of discs at the second vertex splices into a class of triangles, to which it
adds its turns. -/
theorem exists_spliceSecond_chain (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) (h1 : D.HasPositiveIndex j l Jbc)
    {x : D.Generator i j} {y y' : D.Generator j l} {v : D.Generator i l} {m : ℕ}
    {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {L : ℕ}
    {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator j l}
    (hch : D.IsDiscChain Jbc y y' xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (xs k) (ys k)
      (w k))
    {n : κ → Fin m → ℤ}
    (hn : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) (q o) (Quot.mk _ ⟨w k, hw k⟩) (n o k))
    {c : D.TriClass x y' v} {n₀ : κ → ℤ} {μ : ℤ} (hc : D.IndexAtLeast c μ)
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) c (n₀ o)) {f : Fin m → κ' → ℝ}
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (w k z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a) (ht : HasTurns h c t) :
    ∃ c' : D.TriClass x y v, D.IndexAtLeast c' μ ∧
      (∀ o, IsTriangleMultiplicity (q o) c' (n₀ o + ∑ k, n o (ι k))) ∧
      HasTurns h c' (fun a => ((t a).1 - ∑ k, f (ι k) a, (t a).2)) := by
  induction L generalizing y with
  | zero =>
    obtain rfl : y = y' := hch.first.symm.trans hch.last
    exact ⟨c, hc, fun o => by simpa using hn₀ o, by simpa using ht⟩
  | succ L ih =>
    have hch' : D.IsDiscChain Jbc (p (0 : Fin (L + 1)).succ) y' xs ys w (ι ∘ Fin.succ)
        (p ∘ Fin.succ) :=
      { injective := hch.injective.comp (Fin.succ_injective _)
        first := rfl
        last := by simpa [Fin.succ_last] using hch.last
        source := fun k => by simpa [Fin.castSucc_succ] using hch.source k.succ
        target := fun k => hch.target k.succ
        mem := fun k => by simpa [Fin.castSucc_succ] using hch.mem k.succ }
    obtain ⟨c₁, hc₁, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (0 : Fin (L + 1)).castSucc = y := by simpa using hch.first
    obtain ⟨hwd, hmem, hne⟩ := hch.mem 0
    refine ⟨spliceSecond (Quot.mk _ ⟨w (ι 0), hwd⟩) c₁, (IndexAtLeast.spliceSecond hij hjl hil h1
      ⟨w (ι 0), hmem, hne⟩ hc₁).mono (by linarith), fun o => ?_, ?_⟩
    · have h := isTriangleMultiplicity_spliceSecond (hq o i) (hq o j) (hq o l)
        (hasClassMultiplicity_congr_ends (hch.source 0) (hch.target 0) (hw _) hwd (hn o _)) (hn₁ o)
      rw [show n₀ o + ∑ k, n o (ι k) = n o (ι 0) + (n₀ o + ∑ k, n o ((ι ∘ Fin.succ) k)) by
        rw [Fin.sum_univ_succ]; simp only [Function.comp_apply]; ring]
      exact h
    · convert ht₁.spliceSecond hwd (hf (ι 0)) using 1
      funext a
      refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_succ]
      ring

/-- A chain of discs at the third vertex splices into a class of triangles, to which it
adds its turns. -/
theorem exists_spliceThird_chain (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) (h1 : D.HasPositiveIndex i l Jac)
    {x : D.Generator i j} {y : D.Generator j l} {v v' : D.Generator i l} {m : ℕ}
    {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {L : ℕ}
    {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator i l}
    (hch : D.IsDiscChain Jac v' v xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) (xs k) (ys k)
      (w k))
    {n : κ → Fin m → ℤ}
    (hn : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) (q o) (Quot.mk _ ⟨w k, hw k⟩) (n o k))
    {c : D.TriClass x y v'} {n₀ : κ → ℤ} {μ : ℤ} (hc : D.IndexAtLeast c μ)
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) c (n₀ o)) {f : Fin m → κ' → ℝ}
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (w k z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a) (ht : HasTurns h c t) :
    ∃ c' : D.TriClass x y v, D.IndexAtLeast c' μ ∧
      (∀ o, IsTriangleMultiplicity (q o) c' (n₀ o + ∑ k, n o (ι k))) ∧
      HasTurns h c' (fun a => ((t a).1, (t a).2 + ∑ k, f (ι k) a)) := by
  induction L generalizing v with
  | zero =>
    obtain rfl : v' = v := hch.first.symm.trans hch.last
    exact ⟨c, hc, fun o => by simpa using hn₀ o, by simpa using ht⟩
  | succ L ih =>
    have hch' : D.IsDiscChain Jac v' (p (Fin.last L).castSucc) xs ys w (ι ∘ Fin.castSucc)
        (p ∘ Fin.castSucc) :=
      { injective := hch.injective.comp (Fin.castSucc_injective _)
        first := by simpa using hch.first
        last := rfl
        source := fun k => hch.source k.castSucc
        target := fun k => by simpa [← Fin.castSucc_succ] using hch.target k.castSucc
        mem := fun k => by simpa [← Fin.castSucc_succ] using hch.mem k.castSucc }
    obtain ⟨c₁, hc₁, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (Fin.last L).succ = v := by simpa [Fin.succ_last] using hch.last
    obtain ⟨hwd, hmem, z, hne⟩ := hch.mem (Fin.last L)
    obtain ⟨z', hne'⟩ : ∃ z', w (ι (Fin.last L)) z' ≠ (p (Fin.last L).castSucc).1 := by
      by_contra hno
      push Not at hno
      exact hne ((hno z).trans
        ((hno ⟨I, by simp⟩).symm.trans (hwd.2.1 ⟨I, by simp⟩ rfl)))
    refine ⟨spliceThird c₁ (Quot.mk _ ⟨w (ι (Fin.last L)), hwd⟩),
      (IndexAtLeast.spliceThird hij hjl hil h1 ⟨w (ι (Fin.last L)), hmem, z', hne'⟩ hc₁).mono
        (by linarith), fun o => ?_, ?_⟩
    · have h := isTriangleMultiplicity_spliceThird (hq o i) (hq o j) (hq o l) (hn₁ o)
        (hasClassMultiplicity_congr_ends (hch.source _) (hch.target _) (hw _) hwd (hn o _))
      rw [show n₀ o + ∑ k, n o (ι k) =
          (n₀ o + ∑ k, n o ((ι ∘ Fin.castSucc) k)) + n o (ι (Fin.last L)) by
        rw [Fin.sum_univ_castSucc]; simp only [Function.comp_apply]; ring]
      exact h
    · convert ht₁.spliceThird hwd (hf (ι (Fin.last L))) using 1
      funext a
      refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_castSucc]
      ring

end MultiDiagram

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- A disc that is holomorphic in the set of the data has non-negative multiplicity at a marked
point. -/
theorem multiplicity_nonneg_of_holomorphicIn {w₀ : D.Surface} (hw₀ : w₀ ∈ Δ.marked) {a b : Fin N}
    {x y : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x y u)
    (hhol : Bubble.IsHolomorphicIn Δ.nearDiagonal u) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
      w₀ (Quot.mk _ ⟨u, hu⟩) n) : 0 ≤ n := by
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  obtain ⟨G, -, hwG, hGoff, -, hGV, -, -⟩ := Δ.exists_nhds_marked hw₀
  exact (Nat.cast_nonneg _).trans (Bubble.finite_and_ncard_preimage_le hV
    (D.notMem_circle (hGoff w₀ hwG) a) (D.notMem_circle (hGoff w₀ hwG) b) (hGV w₀ hwG) hn hu rfl
    hhol).2

variable {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (h1ab : D.HasPositiveIndex i j Jab) (h1bc : D.HasPositiveIndex j l Jbc)
  (h1ac : D.HasPositiveIndex i l Jac)
  (h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)

include hij hjl hil hab hbc hac hfam he h1ab h1bc h1ac h0 in
/-- **The composite of bubbling.**  Triangles of energy at most `A` and multiplicities at most `b`
at the basepoints without bounded charts leave a class of their corners whose index is not
negative, whose multiplicities sum to less than those of one of the triangles and along which
given maps to the circle turn as along that triangle. -/
theorem exists_deficit_class {κ : Type*} [Finite κ]
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (ψ n)) {b : ℕ}
    (hb : ∀ n m k, IsTriangleMultiplicity (D.w m) (ψ n) k → k ≤ (b : ℤ)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => J) J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => J) J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' (fun _ => J) J Jac u) :
    ∃ k, ∃ c : D.TriClass x y v, D.IndexAtLeast c 0 ∧ (∃ n a : Fin D.k → ℤ,
      (∀ m, IsTriangleMultiplicity (D.w m) c (n m)) ∧
      (∀ m, IsTriangleMultiplicity (D.w m) (ψ k) (a m)) ∧ ∑ m, n m + 1 ≤ ∑ m, a m) ∧
      ∃ (uc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (huc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc), Quot.mk _ ⟨uc, huc⟩ = c ∧
        ∀ a (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h a (uc z)) →
          (∀ z, Circle.exp (Θ z) = h a (u k z)) → ∀ z z' : closedBall (0 : ℂ) 1,
          (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) → (z' : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
          Θ z' - Θ z = Θc z' - Θc z := by
  classical
  obtain ⟨φ₀, x', y', v', c₀, U, B₀, K₁, K₂, K₃, hφ₀, hU, hK₀, hconc⟩ :=
    Δ.exists_bubbling hij hjl hil hab hbc hac hfam he G hu h hA hnot
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hoff : ∀ m a k, D.w m ∉ (range ∘ D.curve a) k := fun m a => D.w_notMem_circle' m a
  -- along a subsequence the multiplicities of the triangles are constant
  choose a ha _ using fun n m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) (ψ n)
  have hnn : ∀ n m, 0 ≤ a n m := fun n m => (Δ.multiplicity_nonneg_of_triangle hfam (hu n)
    (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) (ha n m)).1
  have hfin : (range fun k => a (φ₀ k)).Finite :=
    (Set.Finite.pi' fun _ : Fin D.k => finite_Icc (0 : ℤ) b).subset <| range_subset_iff.2
      fun k m => ⟨hnn _ m, hb _ m _ (ha _ m)⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∃ᶠ k in atTop, a (φ₀ k) = a₀ := by
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := ((eventually_all_finite hfin).2 fun c _ => hno c).exists
    exact hk _ (mem_range_self k) rfl
  obtain ⟨χ, hχ, hχa⟩ := extraction_of_frequently_atTop ha₀
  set φ : ℕ → ℕ := fun k => φ₀ (χ k) with hφ
  let L₁ := K₁.compSubseq hχ
  let L₂ := K₂.compSubseq hχ
  let L₃ := K₃.compSubseq hχ
  have hmeet₀ : ∀ z ∈ B₀, ∃ w₀ ∈ range D.w,
      Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (u (φ k)))) z := fun z hz =>
    (hK₀.meets z hz).imp fun _ h => ⟨h.1, MeetsNear.comp_tendsto Δ h.2 hχ.tendsto_atTop⟩
  have hlim₀ : TendstoLocallyUniformlyOn (fun k z => e (cornerForm 1 (diskExtension (u (φ k))) z))
      (fun z => e (cornerForm 1 (diskExtension U) z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B₀ ∪ {0})) := fun V hV z hz =>
    (hK₀.tendsto V hV z hz).imp fun _ ht => ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩
  choose n₀ hn₀ _ using fun m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) c₀
  choose n₁ hn₁ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m j)
    (Quot.mk _ ⟨L₁.disc k, L₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₁.source k) (L₁.target k))
  choose n₂ hn₂ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m j) (hoff m l)
    (Quot.mk _ ⟨L₂.disc k, L₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₂.source k) (L₂.target k))
  choose n₃ hn₃ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m l)
    (Quot.mk _ ⟨L₃.disc k, L₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (L₃.source k) (L₃.target k))
  -- the points near which the region of a basepoint is met cover all
  have hcover : ∀ {h : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {B : Set (ℝ × ℝ)},
      B.Finite → (∀ z ∈ B, ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀ h z) →
      (B.ncard : ℤ) ≤ ∑ m, ({z ∈ B | Δ.MeetsNear (D.w m) h z}.ncard : ℤ) := fun {h B} hB hc => by
    refine le_trans (Int.ofNat_le.2 ((ncard_le_ncard (t := ⋃ m ∈ (Finset.univ : Finset (Fin D.k)),
      {z ∈ B | Δ.MeetsNear (D.w m) h z}) (fun z hz => ?_)
      (hB.subset (iUnion₂_subset fun _ _ _ hz => hz.1))).trans
        (Finset.set_ncard_biUnion_le _ _))) (le_of_eq (Nat.cast_sum _ _))
    obtain ⟨-, ⟨m, rfl⟩, hm⟩ := hc z hz
    exact mem_iUnion₂.2 ⟨m, Finset.mem_univ m, hz, hm⟩
  -- the count at each basepoint, summed
  have hcount := fun m => Δ.add_sum_le_of_windows hfam (he i j hij).isClosedEmbedding.isInducing
    (Δ.w_mem m) (fun k => hu (φ k)) (b := (a₀ m).toNat)
    (fun k => ⟨a (φ k) m, by rw [hφ, ← hχa k]; exact Int.self_le_toNat _, ha _ m⟩) hU (hn₀ m)
    hK₀.finite hK₀.subset hlim₀ L₁.windows L₂.windows L₃.windows (hn₁ m) (hn₂ m) (hn₃ m)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun m (_ : m ∈ Finset.univ) => hcount m
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun m k => (({z ∈ L₁.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ)),
    Finset.sum_comm (f := fun m k => (({z ∈ L₂.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ)),
    Finset.sum_comm (f := fun m k => (({z ∈ L₃.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ))]
    at hsum
  have hB₀ := hcover hK₀.finite hmeet₀
  have hB₁ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₁.windows.finite k) (L₁.windows.meets k)
  have hB₂ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₂.windows.finite k) (L₂.windows.meets k)
  have hB₃ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₃.windows.finite k) (L₃.windows.meets k)
  have hone : (1 : ℤ) ≤ B₀.ncard + ∑ k, ((L₁.points k).ncard : ℤ) +
      ∑ k, ((L₂.points k).ncard : ℤ) + ∑ k, ((L₃.points k).ncard : ℤ) := by
    have hpos : ∀ {m : ℕ} {B : Fin m → Set (ℝ × ℝ)}, (∀ k, (B k).Finite) →
        (∃ k, (B k).Nonempty) → (1 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) := by
      rintro m B hB ⟨k, hk⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => ((B k).ncard : ℤ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k))
      exact_mod_cast (ncard_pos (hB k)).2 hk
    have h0' : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), (0 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) :=
      fun B => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have := h0' L₁.points
    have := h0' L₂.points
    have := h0' L₃.points
    rcases hconc with h | h | h | h
    · have : (1 : ℤ) ≤ B₀.ncard := by exact_mod_cast (ncard_pos hK₀.finite).2 h
      linarith
    all_goals have := Nat.cast_nonneg (α := ℤ) B₀.ncard
    · linarith [hpos L₁.windows.finite (EndBreaking.exists_nonempty_points Δ hχ h)]
    · linarith [hpos L₂.windows.finite (EndBreaking.exists_nonempty_points Δ hχ h)]
    · linarith [hpos L₃.windows.finite (EndBreaking.exists_nonempty_points Δ hχ h)]
  -- the turns of the limit and of the discs of the chains
  have hU' := hU
  obtain ⟨hUW, hUc, -, -⟩ := hU
  let pm : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hturn : ∀ (g : C(closedBall (0 : ℂ) 1, Circle)),
      ∃ τ : ℝ × ℝ, ∀ Θ : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (Θ z) = g z) →
        (Θ pm - Θ StripPath.bottomPoint, Θ StripPath.topPoint - Θ StripPath.bottomPoint) = τ := by
    intro g
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    obtain ⟨Λ, hΛ⟩ := Bubble.exists_angle_closedBall g
    refine ⟨(Λ pm - Λ StripPath.bottomPoint, Λ StripPath.topPoint - Λ StripPath.bottomPoint),
      fun Θ hΘ => ?_⟩
    have heq := Bubble.sub_eq_sub_of_exp_eq Θ.continuous Λ.continuous
      (fun z => (hΘ z).trans (hΛ z).symm)
    exact Prod.ext
      (show Θ pm - Θ StripPath.bottomPoint = Λ pm - Λ StripPath.bottomPoint by
        linarith [heq pm StripPath.bottomPoint])
      (show _ = Λ StripPath.topPoint - Λ StripPath.bottomPoint by
        linarith [heq StripPath.topPoint StripPath.bottomPoint])
  choose t₀ ht₀ using fun o => hturn ((h o).comp U)
  have hT₀ : HasTurns h c₀ t₀ := ⟨U, hUW, hUc, fun o Θ hΘ z hz => by
    rw [show z = pm from Subtype.ext hz]
    exact ht₀ o Θ hΘ⟩
  choose f₁ hf₁ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₁.disc k))
  choose f₂ hf₂ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₂.disc k))
  choose f₃ hf₃ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₃.disc k))
  have hc₀ : D.IndexAtLeast c₀ 0 := by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) c₀
    exact ⟨ν, hν, h0 _ _ _ _ _ ⟨U, hU'⟩ hν⟩
  obtain ⟨c₁, hc₁, hm₁, hT₁⟩ := MultiDiagram.exists_spliceFirst_chain hij hjl hil hoff h1ab
    L₁.chain L₁.windows.whitney hn₁ hc₀ hn₀ hf₁ hT₀
  obtain ⟨c₂, hc₂, hm₂, hT₂⟩ := MultiDiagram.exists_spliceSecond_chain hij hjl hil hoff h1bc
    L₂.chain L₂.windows.whitney hn₂ hc₁ hm₁ hf₂ hT₁
  obtain ⟨c₃, hc₃, hm₃, uc, huc, hcq, hT₃⟩ := MultiDiagram.exists_spliceThird_chain hij hjl hil
    hoff h1ac L₃.chain L₃.windows.whitney hn₃ hc₂ hm₂ hf₃ hT₂
  -- late in the sequence the triangles turn between the vertices as the composite does
  have hvtx : ∀ k, u (φ k) StripPath.bottomPoint = x.1 ∧ u (φ k) pm = y.1 ∧
      u (φ k) StripPath.topPoint = v.1 := fun k => by
    obtain ⟨hw, -, -, -⟩ := hu (φ k)
    exact ⟨hw.1 _ rfl, hw.2.1 _ rfl, hw.2.2.1 _ rfl⟩
  have hlim := Bubble.tendstoLocallyUniformlyOn_ball_of_strip hlim₀
  have hF : ((fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B₀).Finite := hK₀.finite.image _
  have hp₁ : ∀ k, (L₁.disc ∘ L₁.place) k StripPath.bottomPoint = (L₁.corner k.castSucc).1 ∧
      (L₁.disc ∘ L₁.place) k StripPath.topPoint = (L₁.corner k.succ).1 := fun k =>
    ⟨((L₁.windows.whitney _).1 _ rfl).trans (L₁.chain.source k),
      ((L₁.windows.whitney _).2.1 _ rfl).trans (L₁.chain.target k)⟩
  have hp₂ : ∀ k, (L₂.disc ∘ L₂.place) k StripPath.bottomPoint = (L₂.corner k.castSucc).1 ∧
      (L₂.disc ∘ L₂.place) k StripPath.topPoint = (L₂.corner k.succ).1 := fun k =>
    ⟨((L₂.windows.whitney _).1 _ rfl).trans (L₂.chain.source k),
      ((L₂.windows.whitney _).2.1 _ rfl).trans (L₂.chain.target k)⟩
  have hp₃ : ∀ k, (L₃.disc ∘ L₃.place) k StripPath.bottomPoint = (L₃.corner k.castSucc).1 ∧
      (L₃.disc ∘ L₃.place) k StripPath.topPoint = (L₃.corner k.succ).1 := fun k =>
    ⟨((L₃.windows.whitney _).1 _ rfl).trans (L₃.chain.source k),
      ((L₃.windows.whitney _).2.1 _ rfl).trans (L₃.chain.target k)⟩
  have hV₁ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U V = (L₁.corner 0).1 ∧ (∀ n, u (φ n) V = (L₁.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U V = (L₁.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₁.corner 0).1 := fun V hV => by
    obtain rfl : V = StripPath.bottomPoint := Subtype.ext (hV.trans (by
      show (1 : ℂ) * ((-1 : ℝ) * I) = -I
      simp))
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₁.chain.last]; exact hUW.1 _ rfl
    · rw [L₁.chain.first]; exact (hvtx n).1
  have hV₂ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U V = (L₂.corner 0).1 ∧ (∀ n, u (φ n) V = (L₂.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U V = (L₂.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₂.corner 0).1 := fun V hV => by
    obtain rfl : V = pm := Subtype.ext (hV.trans (by
      show -I * ((-1 : ℝ) * I) = -1
      simp))
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₂.chain.last]; exact hUW.2.1 _ rfl
    · rw [L₂.chain.first]; exact (hvtx n).2.1
  have hV₃ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((1 : ℝ) * I) →
      (1 : ℝ) = 1 ∧ U V = (L₃.corner 0).1 ∧ (∀ n, u (φ n) V = (L₃.corner (Fin.last _)).1) ∨
        (1 : ℝ) = -1 ∧ U V = (L₃.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₃.corner 0).1 := fun V hV => by
    obtain rfl : V = StripPath.topPoint := Subtype.ext (hV.trans (by
      show (1 : ℂ) * ((1 : ℝ) * I) = I
      simp))
    refine Or.inl ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₃.chain.first]; exact hUW.2.2.1 _ rfl
    · rw [L₃.chain.last]; exact (hvtx n).2.2
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have h12 := fun o => L₁.turns.eventually_end_eq hemb L₂.turns norm_one (by simp) (Or.inr rfl)
    (Or.inr rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₂.corner k).1) hp₁ hp₂ hV₁ hV₂
    hF hlim o
  have h13 := fun o => L₁.turns.eventually_end_eq hemb L₃.turns norm_one norm_one (Or.inr rfl)
    (Or.inl rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₃.corner k).1) hp₁ hp₃ hV₁ hV₃
    hF hlim o
  obtain ⟨k, hk⟩ := (eventually_all.2 fun o => (h12 o).and (h13 o)).exists
  have hsum' : ∀ o (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h o (uc z)) →
      (∀ z, Circle.exp (Θ z) = h o (u (φ k) z)) →
      Θ pm - Θc pm = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint ∧
      Θ StripPath.topPoint - Θc StripPath.topPoint =
        Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := by
    intro o Θc Θ hΘc hΘ
    obtain ⟨h12', h13'⟩ := hk o
    obtain ⟨ΘU, hΘU⟩ := Bubble.exists_angle_closedBall ((h o).comp U)
    choose Θ₁ hΘ₁ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₁.disc (L₁.place a)))
    choose Θ₂ hΘ₂ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₂.disc (L₂.place a)))
    choose Θ₃ hΘ₃ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₃.disc (L₃.place a)))
    have e12 := h12' Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₂ hΘ₂ StripPath.bottomPoint pm
      (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (-1 : ℂ) = -I * ((-1 : ℝ) * I) by simp)
    have e13 := h13' Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₃ hΘ₃ StripPath.bottomPoint StripPath.topPoint
      (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (I : ℂ) = 1 * ((1 : ℝ) * I) by simp)
    have hc := Prod.ext_iff.1 (hT₃ o Θc hΘc pm rfl)
    have hU₀ := Prod.ext_iff.1 (ht₀ o ΘU hΘU)
    simp only [hf₁ _ o _ (hΘ₁ _), hf₂ _ o _ (hΘ₂ _)] at e12
    simp only [hf₁ _ o _ (hΘ₁ _), hf₃ _ o _ (hΘ₃ _)] at e13
    constructor <;> linarith [hc.1, hc.2, hU₀.1, hU₀.2]
  refine ⟨φ k, c₃, hc₃, ⟨_, a (φ k), hm₃, ha (φ k), ?_⟩, uc, huc, hcq,
    fun o Θc Θ hΘc hΘ z z' hz hz' => ?_⟩
  swap
  · obtain ⟨h₁, h₂⟩ := hsum' o Θc Θ hΘc hΘ
    have hcases : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
        Θ z - Θc z = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := fun z hz => by
      rcases hz with hz | hz | hz
      · rw [show z = StripPath.bottomPoint from Subtype.ext hz]
      · rw [show z = pm from Subtype.ext hz, h₁]
      · rw [show z = StripPath.topPoint from Subtype.ext hz, h₂]
    linarith [hcases z hz, hcases z' hz']
  have ha0 : ∀ m, ((a₀ m).toNat : ℤ) = a (φ k) m := fun m => by
    rw [hφ, ← hχa k]
    exact Int.toNat_of_nonneg (hnn _ _)
  simp only [ha0] at hsum
  have hle : ∀ {m' L : ℕ} {ι : Fin L → Fin m'}, Function.Injective ι →
      ∀ {n : Fin D.k → Fin m' → ℤ}, (∀ m k, 0 ≤ n m k) →
      ∑ m, ∑ k, n m (ι k) ≤ ∑ m, ∑ k, n m k := fun {_ _ ι} hι {n} hn =>
    Finset.sum_le_sum fun m _ => by
      rw [← Finset.sum_image (f := n m) (fun a _ b _ h => hι h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hn m k
  simp only [Finset.sum_add_distrib]
  linarith [hle L₁.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₁.windows.whitney k) (L₁.windows.holo k) (hn₁ m k),
    hle L₂.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₂.windows.whitney k) (L₂.windows.holo k) (hn₂ m k),
    hle L₃.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₃.windows.whitney k) (L₃.windows.holo k) (hn₃ m k)]

include hij hjl hil hab hbc hac hfam he h1ab h1bc h1ac h0 in
/-- **Bounded charts from rigidity.**  When the index minus twice the sum of the multiplicities
at the basepoints depends only on the corners, triangles of index at most one of bounded energy
have bounded charts. -/
theorem hasBoundedCharts_of_sum_rigid
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (hrigid : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ ψ' : D.TriClass x y v) (μ μ' : ℤ) (n n' : Fin D.k → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ' →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ (n m)) →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ' (n' m)) →
        μ - 2 * ∑ m, n m = μ' - 2 * ∑ m, n' m)
    {μ₀ : ℤ} (hμ₀ : μ₀ ≤ 1) : D.HasBoundedCharts i j l G e Jab Jbc Jac J μ₀ := by
  intro x y v ψ u b A hu hμ hb hA
  by_contra hnot
  obtain ⟨k, c, ⟨ν, hν, hν0⟩, ⟨n, a, hn, ha, hlt⟩, -⟩ := Δ.exists_deficit_class hij hjl hil hab
    hbc hac hfam he h1ab h1bc h1ac h0 (κ := Empty) Empty.elim G hu hb hA hnot
  obtain ⟨μ, hle, hμk⟩ := hμ k
  have := hrigid x y v c (ψ k) ν μ n a hν hμk hn ha
  omega

include hij hjl hil hab hbc hac hfam he h1ab h1bc h1ac h0 in
/-- **Bounded charts from rigidity with one basepoint**, where `μ - 2 n_w` depends only on the
corners. -/
theorem hasBoundedCharts_of_rigid [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (hrigid : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ ψ' : D.TriClass x y v) (μ μ' n n' : ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ' →
      IsTriangleMultiplicity (D.w m₀) ψ n → IsTriangleMultiplicity (D.w m₀) ψ' n' →
        μ - 2 * n = μ' - 2 * n')
    {μ₀ : ℤ} (hμ₀ : μ₀ ≤ 1) : D.HasBoundedCharts i j l G e Jab Jbc Jac J μ₀ :=
  Δ.hasBoundedCharts_of_sum_rigid hij hjl hil hab hbc hac hfam he h1ab h1bc h1ac h0 G
    (fun x y v ψ ψ' μ μ' n n' hμ hμ' hn hn' => by
      rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀]
      exact hrigid x y v ψ ψ' μ μ' _ _ hμ hμ' (hn m₀) (hn' m₀)) hμ₀

end MultiAnalyticData

end FloerAnalysis
