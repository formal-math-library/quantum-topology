/-
Bounds and finiteness for triangles of every multiplicity at the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite

/-!
# Bounds for the triangles of the minus complexes

In an admissible multi-diagram the domains of triangle classes between three generators with
bounded multiplicities at the basepoints, as far as they are non-negative, are bounded at the
marked points, so the holomorphic triangles in these classes have bounded energy; where only the
multi-periodic domains that also vanish at some further points are controlled, the multiplicities
there are bounded as well.  When bounded energy gives three bounded charts for classes of small
index, finitely many such classes carry triangles, and the triangles of any one class have bounded
energy.  If moreover the index minus twice the sum of the multiplicities at the basepoints
depends on the corners only, non-constant discs have index at least one and triangles index at
least zero, the rigid triangles are finitely many as soon as they are isolated (Ozsváth and Szabó, Lemma 8.9 and Theorem 8.12).

## Main definitions

* `FloerAnalysis.MultiDiagram.HasBoundedCharts`: bounded energy gives bounded charts.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_triangle_at`,
  `exists_energy_bound_triangle_le`, `exists_energy_bound_class`: the energy bounds.
* `FloerAnalysis.MultiAnalyticData.finite_triangleClasses_of_energy`,
  `finite_triangleClasses_of_charts`: finitely many classes.
* `FloerAnalysis.MultiAnalyticData.finite_rigidTriangles_of_energy`: finitely many rigid
  triangles of chosen classes.
* `FloerAnalysis.MultiAnalyticData.finite_triangleModuli_of_charts`,
  `FloerAnalysis.MultiAnalyticData.finite_rigidTriangles_of_charts_of_sum`,
  `FloerAnalysis.MultiAnalyticData.finite_rigidTriangles_of_charts`: finitely many rigid
  triangles.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FloerAnalysis

open FamilySpace (Family)

/-- Bounded energy gives bounded charts: a sequence of triangles of the family `J` between three
generators, in classes of index at most `μ₀` with multiplicities at most `b` at the basepoints
and with energy at most `A`, has bounded charts at the three vertices. -/
def MultiDiagram.HasBoundedCharts {N : ℕ} (D : MultiDiagram N) (i j l : Fin N)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W)
    (Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (μ₀ : ℤ) : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (ψ : ℕ → D.TriClass x y v)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (b : ℕ) (A : ℝ≥0),
    (∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (ψ n)) →
    (∀ n, ∃ μ ≤ μ₀,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ) →
    (∀ n m k, IsTriangleMultiplicity (D.w m) (ψ n) k → k ≤ (b : ℤ)) →
    (∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) →
    ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => J) J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => J) J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' (fun _ => J) J Jac u

/-- Every non-constant holomorphic disc of the path between two generators of the pair has index
at least one. -/
def MultiDiagram.HasPositiveIndex {N : ℕ} (D : MultiDiagram N) (a b : Fin N)
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) : Prop :=
  ∀ (p q : D.Generator a b) (φ : D.DiscClass p q),
    ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 q.1 φ, (∃ z z', w z ≠ w z') →
    ∀ μ, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ → 1 ≤ μ

/-- The class has index at least `μ`. -/
def MultiDiagram.IndexAtLeast {N : ℕ} (D : MultiDiagram N) {i j l : Fin N} {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (c : D.TriClass x y v) (μ : ℤ) : Prop :=
  ∃ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c ν ∧ μ ≤ ν

namespace MultiDiagram

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- A non-constant disc at the first vertex adds at least one to the index. -/
theorem IndexAtLeast.spliceFirst (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h1 : D.HasPositiveIndex i j Jab)
    {p p' : D.Generator i j} {q : D.Generator j l} {m : D.Generator i l}
    {d : D.DiscClass p p'} {c : D.TriClass p' q m}
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1 p'.1 d, ∃ z, w z ≠ p'.1)
    {μ : ℤ} (hc : D.IndexAtLeast c μ) : D.IndexAtLeast (spliceFirst d c) (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  obtain ⟨ν, hν, hle⟩ := hc
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) d
  have hρ1 := h1 _ _ d w hw (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) hne) ρ hρ
  exact ⟨ρ + ν, Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) hρ hν, by omega⟩

/-- A non-constant disc at the second vertex adds at least one to the index. -/
theorem IndexAtLeast.spliceSecond (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h1 : D.HasPositiveIndex j l Jbc)
    {p : D.Generator i j} {q q' : D.Generator j l} {m : D.Generator i l}
    {d : D.DiscClass q q'} {c : D.TriClass p q' m}
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) q.1 q'.1 d, ∃ z, w z ≠ q'.1)
    {μ : ℤ} (hc : D.IndexAtLeast c μ) : D.IndexAtLeast (spliceSecond d c) (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  obtain ⟨ν, hν, hle⟩ := hc
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse j l hjl) d
  have hρ1 := h1 _ _ d w hw (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) hne) ρ hρ
  exact ⟨ρ + ν, Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) hρ hν, by omega⟩

/-- A non-constant disc at the third vertex adds at least one to the index. -/
theorem IndexAtLeast.spliceThird (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h1 : D.HasPositiveIndex i l Jac)
    {p : D.Generator i j} {q : D.Generator j l} {m m' : D.Generator i l}
    {d : D.DiscClass m' m} {c : D.TriClass p q m'}
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) m'.1 m.1 d, ∃ z, w z ≠ m'.1)
    {μ : ℤ} (hc : D.IndexAtLeast c μ) : D.IndexAtLeast (spliceThird c d) (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  obtain ⟨ν, hν, hle⟩ := hc
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) (D.transverse i l hil) d
  have hρ1 := h1 _ _ d w hw (exists_apply_ne_apply (Or.inl hw.2.choose.1) hne) ρ hρ
  exact ⟨ν + ρ, Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) hν hρ, by omega⟩

end MultiDiagram

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- Let every nowhere negative multi-periodic domain that vanishes at the further points `q` be
zero.  Then the non-negative multiplicities of triangle classes between three generators, at most
`b` at the basepoints and between `0` and `b` at `q`, are bounded at the marked points. -/
theorem exists_multiplicity_bound_triangle_le {κ : Type*} [Finite κ] (q : κ → D.Surface)
    (hq : ∀ o, q o ∉ ⋃ a, familySet D.curve a)
    (hadm : ∀ φ, D.IsMultiPeriodicDomain φ → (∀ o, φ (q o) = 0) →
      (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ φ p) → ∀ p ∉ ⋃ a, familySet D.curve a, φ p = 0)
    (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (b : ℕ) :
    ∃ M : ℕ, ∀ ψ : D.TriClass x y v,
      (∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ)) →
      (∀ o k, IsTriangleMultiplicity (q o) ψ k → 0 ≤ k ∧ k ≤ (b : ℤ)) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := by
  classical
  have := Fintype.ofFinite κ
  have hoff := Δ.marked_finite_and_off
  let s : (Fin D.k ⊕ κ → Fin (b + 1)) → Set (D.Surface → ℤ) := fun c =>
    {f | ContinuousOn f (⋃ a, familySet D.curve a)ᶜ ∧
      (∀ m, Sum.elim (fun m => f (D.w m)) (fun o => f (q o)) m = ((c m).1 : ℤ)) ∧
      ∀ a a' p κ δ Ψ, a ≠ a' → IsCrossingData D.curve a a' p κ δ Ψ →
        2 * (f (pencilPoint p κ) - f (pencilPoint p (I * κ)) + f (pencilPoint p (-κ)) -
          f (pencilPoint p (-(I * κ)))) = Finsupp.linearCombination ℤ (D.crossWeight a a' p)
            (Finsupp.single ⟨(i, j), x⟩ 1 + Finsupp.single ⟨(j, l), y⟩ 1 -
              Finsupp.single ⟨(i, l), v⟩ 1)}
  choose M hM using fun c => D.exists_bound_of_alternating (Q := range q)
    (fun _ hφ hQ h0 => hadm _ hφ (fun o => hQ _ (mem_range_self o)) h0) hoff.1 hoff.2
    Δ.meetsEveryRegion (s c)
    (fun f hf => hf.1) (fun f hf f' hf' m => (hf.2.1 (.inl m)).trans (hf'.2.1 (.inl m)).symm)
    (fun f hf f' hf' _ ⟨o, ho⟩ => ho ▸ (hf.2.1 (.inr o)).trans (hf'.2.1 (.inr o)).symm)
    fun f hf f' hf' a a' p κ δ Ψ ha hd => mul_left_cancel₀ two_ne_zero
      ((hf.2.2 a a' p κ δ Ψ ha hd).trans (hf'.2.2 a a' p κ δ Ψ ha hd).symm)
  refine ⟨∑ c, M c, fun ψ hb hbq h0 z hz k hk => ?_⟩
  obtain ⟨f, hfc, halt, hf⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  have hw : ∀ m, 0 ≤ Sum.elim (fun m => f (D.w m)) (fun o => f (q o)) m ∧
      Sum.elim (fun m => f (D.w m)) (fun o => f (q o)) m ≤ (b : ℤ) := by
    rintro (m | o)
    · have hm := (hf _ (D.w_notMem_familySet m) _).2 rfl
      exact ⟨h0 _ (Δ.w_mem m) _ hm, hb m _ hm⟩
    · exact hbq o _ ((hf _ (hq o) _).2 rfl)
  set c : Fin D.k ⊕ κ → Fin (b + 1) := fun m =>
    ⟨(Sum.elim (fun m => f (D.w m)) (fun o => f (q o)) m).toNat, by have := hw m; omega⟩ with hc
  rw [(hf z (hoff.2 z hz) k).1 hk]
  refine (hM c f ⟨hfc, fun m => ?_, halt⟩
    (fun p hp => h0 p hp _ ((hf p (hoff.2 p hp) _).2 rfl)) z hz).trans ?_
  · exact (Int.toNat_of_nonneg (hw m).1).symm
  · exact_mod_cast Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include hij hjl hil hab hbc hac hfam in
/-- **One bound for bounds at the basepoints and at further points.**  When the nowhere negative
multi-periodic domains that vanish at the further points are zero, the holomorphic triangles
between three generators with multiplicities at most `b` at these and at the basepoints have
bounded energy. -/
theorem exists_energy_bound_triangle_at {κ : Type*} [Finite κ] (q : κ → D.Surface)
    (hq : ∀ o, q o ∉ ⋃ a, familySet D.curve a)
    (hadm : ∀ φ, D.IsMultiPeriodicDomain φ → (∀ o, φ (q o) = 0) →
      (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ φ p) → ∀ p ∉ ⋃ a, familySet D.curve a, φ p = 0)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (b : ℕ) :
    ∃ A : ℝ≥0, ∀ ψ : D.TriClass x y v,
      (∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ)) →
      (∀ o k, IsTriangleMultiplicity (q o) ψ k → k ≤ (b : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
        energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hab hbc hac hfam
  obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_triangle_le q hq hadm hij hjl hil x y v b
  refine ⟨C * M, fun ψ hψ hψq u hu => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  exact hC x y v ψ u hu (Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac hfam hu) M
    (hM ψ hψ (fun o k hk => ⟨(Δ.multiplicity_nonneg_of_triangle hfam hu (hq o) hk).1, hψq o k hk⟩)
      fun z hz k hk =>
        (Δ.multiplicity_nonneg_of_triangle hfam hu (Δ.marked_finite_and_off.2 z hz) hk).1)

include hij hjl hil hab hbc hac hfam in
/-- **One bound for a bound at the basepoints.**  In an admissible multi-diagram the holomorphic
triangles between three generators with multiplicities at most `b` at the basepoints have bounded
energy. -/
theorem exists_energy_bound_triangle_le (hadm : D.IsAdmissible)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (b : ℕ) :
    ∃ A : ℝ≥0, ∀ ψ : D.TriClass x y v,
      (∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
        energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_triangle_at hij hjl hil hab hbc hac hfam G
    (fun o : Empty => o.elim) (fun o => o.elim)
    (fun _ hφ _ h0 _ hp => hadm.eq_zero_of_nonneg hφ h0 hp)
    x y v b
  exact ⟨A, fun ψ hψ => hA ψ hψ fun o => o.elim⟩

include hij hjl hil hab hbc hac hfam in
/-- **One class.**  The holomorphic triangles of one class have bounded energy. -/
theorem exists_energy_bound_class {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (ψ : D.TriClass x y v) :
    ∃ A : ℝ≥0, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hab hbc hac hfam
  obtain ⟨f, -, -, hf⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  have hoff := Δ.marked_finite_and_off
  set M : ℕ := ∑ z ∈ hoff.1.toFinset, (f z).toNat with hMdef
  refine ⟨C * M, fun u hu => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  refine hC x y v ψ u hu (Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac hfam hu) M
    fun z hz k hk => ?_
  rw [(hf z (hoff.2 z hz) k).1 hk]
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
    (f := fun z => (f z).toNat) (fun _ _ => Nat.zero_le _) (hoff.1.mem_toFinset.2 hz)))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {μ₀ : ℤ} (hcharts : D.HasBoundedCharts i j l G e Jab Jbc Jac J μ₀)

include hfam in
/-- The structures of the family square to minus one in the open disc. -/
theorem triangleFamily_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (p : SymmetricProductSpace D.Surface D.d) (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) :
    J z p (J z p w) = -w :=
  (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ p w

include hij hjl hil hab hbc hac hfam he hcharts in
/-- **Finitely many classes of bounded energy.**  Finitely many classes of index at most `μ₀`
between three generators carry triangles among those with multiplicities at most `b` at the
basepoints and energy at most `A`. -/
theorem finite_triangleClasses_of_energy
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (P : D.TriClass x y v → Prop) (b : ℕ) (A : ℝ≥0)
    (hb : ∀ ψ, P ψ → ∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ))
    (hA : ∀ ψ, P ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
      energy G (ball 0 1) (diskExtension u) ≤ A) :
    {ψ : D.TriClass x y v | (∃ μ ≤ μ₀,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ) ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty ∧ P ψ}.Finite := by
  refine Set.not_infinite.1 fun hinf => ?_
  set ψ := Set.Infinite.natEmbedding _ hinf
  choose u hu using fun n => (ψ n).2.2.1
  obtain ⟨T', A', h₁, h₂, h₃⟩ := hcharts x y v (fun n => (ψ n).1) u b A hu
    (fun n => (ψ n).2.1) (fun n => hb _ (ψ n).2.2.2) fun n => hA _ (ψ n).2.2.2 _ (hu n)
  obtain ⟨φ, x', y', v', c₀, U, hφ, -, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil
    (J := fun _ => J) hu (fun z hz => triangleFamily_sq Δ hfam hz) hab.1 hbc.1 hac.1 he h₁ h₂ h₃
  obtain ⟨-, c, -, hev, -⟩ := hR (fun _ _ _ _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ _ => trivial
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  exact (hφ (Nat.lt_succ_self n₀)).ne
    (ψ.injective (Subtype.ext ((hn₀ n₀ le_rfl).trans (hn₀ (n₀ + 1) n₀.le_succ).symm)))

include hij hjl hil hab hbc hac hfam he hcharts in
/-- **Finitely many classes.**  Under each bound at the basepoints finitely many classes of index
at most `μ₀` between three generators carry triangles. -/
theorem finite_triangleClasses_of_charts (hadm : D.IsAdmissible)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (b : ℕ) :
    {ψ : D.TriClass x y v | (∃ μ ≤ μ₀,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ) ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty ∧
      ∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ)}.Finite := by
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_triangle_le hij hjl hil hab hbc hac hfam G hadm x y v b
  exact Δ.finite_triangleClasses_of_energy hij hjl hil hab hbc hac hfam G he hcharts x y v _ b A
    (fun _ h => h) hA

variable (h1ab : D.HasPositiveIndex i j Jab) (h1bc : D.HasPositiveIndex j l Jbc)
  (h1ac : D.HasPositiveIndex i l Jac)
  (h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)

include hij hjl hil hab hbc hac hfam he hcharts h1ab h1bc h1ac h0 in
/-- **Compactness in index zero.**  Triangles of one class of index zero with bounded charts have
a uniformly convergent subsequence, so the isolated ones are finitely many. -/
theorem finite_triangleModuli_of_charts (hμ₀ : 0 ≤ μ₀)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    (hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0)
    (hiso : DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) :
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Finite := by
  refine Set.not_infinite.1 fun hinf => ?_
  set f := Set.Infinite.natEmbedding _ hinf
  choose k hk hku using fun m => existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ
  have hb : ∀ m n, IsTriangleMultiplicity (D.w m) ψ n →
      n ≤ ((∑ m, (k m).toNat : ℕ) : ℤ) := fun m n hn => by
    rw [hku m n hn]
    exact (Int.self_le_toNat _).trans (Int.ofNat_le.2
      (Finset.single_le_sum (f := fun m => (k m).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ m)))
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_class hij hjl hil hab hbc hac hfam G ψ
  obtain ⟨T', A', h₁, h₂, h₃⟩ := hcharts x y v (fun _ => ψ) (fun n => (f n).1) _ A
    (fun n => (f n).2) (fun _ => ⟨0, hμ₀, hψ⟩) (fun _ => hb) fun n => hA _ (f n).2
  obtain ⟨φ, x', y', v', c₀, U, hφ, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil
    (J := fun _ => J) (fun n => (f n).2) (fun z hz => triangleFamily_sq Δ hfam hz)
    hab.1 hbc.1 hac.1 he h₁ h₂ h₃
  obtain ⟨ν₀, hν₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  obtain ⟨b', c, ⟨hcB, hcU⟩, hev, huni⟩ := hR
    (fun b p q m c => D.IndexAtLeast c (if b then 1 else 0) ∧
      (b = false → ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) p.1 q.1 m.1 U, c = Quot.mk _ ⟨U, h⟩))
    ⟨⟨ν₀, hν₀, h0 _ _ _ _ _ ⟨U, hU⟩ hν₀⟩, fun _ => ⟨hU.1, hU.2.1.symm⟩⟩
    (fun b p p' q m d c hd ⟨hc, _⟩ => by
      obtain ⟨ν, hν, hle⟩ := hc.spliceFirst hij hjl hil h1ab hd
      exact ⟨⟨ν, hν, by cases b <;> simp at hle ⊢ <;> omega⟩, by simp⟩)
    (fun b p q q' m d c hd ⟨hc, _⟩ => by
      obtain ⟨ν, hν, hle⟩ := hc.spliceSecond hij hjl hil h1bc hd
      exact ⟨⟨ν, hν, by cases b <;> simp at hle ⊢ <;> omega⟩, by simp⟩)
    (fun b p q m m' d c hd ⟨hc, _⟩ => by
      obtain ⟨ν, hν, hle⟩ := hc.spliceThird hij hjl hil h1ac hd
      exact ⟨⟨ν, hν, by cases b <;> simp at hle ⊢ <;> omega⟩, by simp⟩)
  obtain rfl : ψ = c := hev.exists.choose_spec
  obtain ⟨ν, hν, hle⟩ := hcB
  obtain rfl : ν = 0 := (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) ψ).unique hν hψ
  cases b' with
  | true => simp at hle
  | false =>
    obtain ⟨h, hψU⟩ := hcU rfl
    have hlim : Tendsto (fun n => f (φ n)) atTop (𝓝 ⟨U, h, hψU.symm, hU.2.2⟩) :=
      tendsto_subtype_rng.2 (huni rfl)
    rw [nhds_discrete] at hlim
    obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_pure.1 hlim)
    exact absurd (f.injective ((hn n le_rfl).trans (hn (n + 1) n.le_succ).symm))
      (hφ n.lt_succ_self).ne

include hij hjl hil hab hbc hac hfam he hcharts h1ab h1bc h1ac h0 in
/-- **Finitely many rigid triangles of chosen classes**, when the multiplicities at the basepoints
and the energies of the triangles of these classes are bounded and the triangles are isolated. -/
theorem finite_rigidTriangles_of_energy (hμ₀ : 0 ≤ μ₀)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (P : D.TriClass x y v → Prop) (b : ℕ) (A : ℝ≥0)
    (hb : ∀ ψ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty → P ψ →
        ∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ))
    (hA : ∀ ψ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      P ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
        energy G (ball 0 1) (diskExtension u) ≤ A)
    (hiso : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) :
    Finite {t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) J x.1 y.1 v.1 // P t.1.1} := by
  let Q : D.TriClass x y v → Prop := fun ψ =>
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty ∧ P ψ
  have hcls := Δ.finite_triangleClasses_of_energy hij hjl hil hab hbc hac hfam G he hcharts x y v
    Q b A (fun ψ h => hb ψ h.1 h.2.1 h.2.2) fun ψ h => hA ψ h.1 h.2.2
  have hS : {ψ | Q ψ}.Finite := hcls.subset fun ψ h => ⟨⟨0, hμ₀, h.1⟩, h.2.1, h⟩
  have : Finite {ψ // Q ψ} := hS.to_subtype
  have := fun c : {ψ // Q ψ} => (Δ.finite_triangleModuli_of_charts hij hjl hil hab hbc hac hfam G he
    hcharts h1ab h1bc h1ac h0 hμ₀ c.2.1 (hiso c.1 c.2.1)).to_subtype
  refine Finite.of_injective (β := Σ c : {ψ // Q ψ}, triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c.1)
    (fun t => ⟨⟨t.1.1.1, t.1.1.2, ⟨t.1.2.1, t.1.2.2⟩, t.2⟩, t.1.2⟩) ?_
  rintro ⟨⟨⟨c, hc⟩, q⟩, h⟩ ⟨⟨⟨c', hc'⟩, q'⟩, h'⟩ e
  cases e
  rfl

include hij hjl hil hab hbc hac hfam he hcharts h1ab h1bc h1ac h0 in
/-- **Finitely many rigid triangles**, of all multiplicities at the basepoints, when the index minus twice the
sum of the multiplicities at the basepoints depends only on the corners. -/
theorem finite_rigidTriangles_of_charts_of_sum (hμ₀ : 0 ≤ μ₀) (hadm : D.IsAdmissible)
    (hrigid : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ ψ' : D.TriClass x y v) (μ μ' : ℤ) (n n' : Fin D.k → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ' →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ (n m)) →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ' (n' m)) →
        μ - 2 * ∑ m, n m = μ' - 2 * ∑ m, n' m)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (hiso : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) :
    Finite (MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      J x.1 y.1 v.1) := by
  choose a ha ha' using fun (ψ : D.TriClass x y v) m =>
    existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i) (D.w_notMem_circle' m j)
      (D.w_notMem_circle' m l) ψ
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
      ∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ) := by
    by_cases h : ∃ ψ : D.TriClass x y v,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0
    · obtain ⟨ψ₀, hψ₀⟩ := h
      refine ⟨(∑ m, a ψ₀ m).toNat, fun ψ hψ ⟨u, hu⟩ m k hk => ?_⟩
      have hsum := hrigid x y v ψ ψ₀ 0 0 (a ψ) (a ψ₀) hψ hψ₀ (ha ψ) (ha ψ₀)
      have hle := Finset.single_le_sum (f := a ψ) (fun m' _ => (Δ.multiplicity_nonneg_of_triangle
        hfam hu (Δ.marked_finite_and_off.2 _ (Δ.w_mem m')) (ha ψ m')).1) (Finset.mem_univ m)
      rw [ha' ψ m k hk]
      omega
    · exact ⟨0, fun ψ hψ => (h ⟨ψ, hψ⟩).elim⟩
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_triangle_le hij hjl hil hab hbc hac hfam G hadm x y v b
  have := Δ.finite_rigidTriangles_of_energy hij hjl hil hab hbc hac hfam G he hcharts h1ab h1bc
    h1ac h0 hμ₀ x y v (fun _ => True) b A (fun ψ h hne _ => hb ψ h hne)
    (fun ψ h _ u hu => hA ψ (hb ψ h ⟨u, hu⟩) u hu) hiso
  exact Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)

include hij hjl hil hab hbc hac hfam he hcharts h1ab h1bc h1ac h0 in
/-- **Finitely many rigid triangles**, of all multiplicities at the basepoint, when `μ - 2 n_w`
depends only on the corners. -/
theorem finite_rigidTriangles_of_charts [Subsingleton (Fin D.k)] (hμ₀ : 0 ≤ μ₀)
    (hadm : D.IsAdmissible) (m₀ : Fin D.k)
    (hrigid : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ ψ' : D.TriClass x y v) (μ μ' n n' : ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ' →
      IsTriangleMultiplicity (D.w m₀) ψ n → IsTriangleMultiplicity (D.w m₀) ψ' n' →
        μ - 2 * n = μ' - 2 * n')
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (hiso : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) :
    Finite (MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      J x.1 y.1 v.1) :=
  Δ.finite_rigidTriangles_of_charts_of_sum hij hjl hil hab hbc hac hfam G he hcharts h1ab h1bc h1ac
    h0 hμ₀ hadm
    (fun x y v ψ ψ' μ μ' n n' hμ hμ' hn hn' => by
      rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀]
      exact hrigid x y v ψ ψ' μ μ' _ _ hμ hμ' (hn m₀) (hn' m₀))
    x y v hiso

end MultiAnalyticData

end FloerAnalysis
