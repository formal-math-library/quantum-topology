/-
Positivity and the energy bound for the holomorphic triangles of a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EnergyBound
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains
import Canon.Lemmas.FloerAnalysis.TRI.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# The energy of holomorphic triangles

For data of a multi-diagram and a family of structures over the triangle the multiplicities of a
class with a holomorphic triangle are non-negative at every point off the circles, and there is
one constant `C` such that a holomorphic triangle of finite energy has energy at most `C` times
a bound on its multiplicities at the marked points.  In an admissible diagram the energies of the
triangles in the classes that avoid the basepoints and connect three given generators are
finite, by regularity and exponential convergence at the vertices, and therefore bounded (Ozsváth and Szabó, Lemmas 3.5 and 8.9).

## Main results

* `FloerAnalysis.MultiAnalyticData.multiplicity_nonneg_of_triangle`: positivity.
* `FloerAnalysis.MultiAnalyticData.exists_energy_le_of_isTamedField`,
  `FloerAnalysis.MultiAnalyticData.exists_energy_le_triangle`: the energy bound.
* `FloerAnalysis.MultiAnalyticData.triangle_energy_ne_top`: the energy is finite.
* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_triangle`: one bound for all the classes
  that avoid the basepoints and connect three generators.
-/

open Complex Metric Set Filter Function HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- The circles of all the families form a null set. -/
theorem isChartNull_circles (D : MultiDiagram n) : IsChartNull (⋃ l, familySet D.curve l) :=
  isChartNull_iUnion fun l => isChartNull_iUnion fun k =>
    isChartNull_range (D.curve_isSmoothEmbedding l k).contMDiff

/-- The conditions on the data that the energy bound uses. -/
theorem data_conditions :
    IsOpen Δ.nearDiagonal ∧
      SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ Δ.nearDiagonal ∧
      SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ∃ k, p k ∈ Δ.marked} ⊆
        Δ.nearDiagonal ∧
      IsInvariantI Δ.metric := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  have hn : 0 < n := lt_of_lt_of_le two_pos D.two_le
  obtain ⟨hV, hdiag, hB, -, hg⟩ := (hJ ⟨0, hn⟩ ⟨0, hn⟩).1.2.2
  exact ⟨hV, hdiag, hB, hg⟩

variable {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The boundary values of a triangle are tuples of points of the circles. -/
theorem mem_circles_of_isWhitneyTriangle
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) {q : Fin D.d → D.Surface}
    (hq : SymmetricProductSpace.mk q = diskExtension u z) (k : Fin D.d) :
    q k ∈ ⋃ a, familySet D.curve a := by
  have hzb := sphere_subset_closedBall hz
  rw [diskExtension, dif_pos hzb] at hq
  have key : ∀ a, u ⟨z, hzb⟩ ∈ torus (range ∘ D.curve a) → q k ∈ ⋃ a, familySet D.curve a := by
    rintro a ⟨p, hp, hpq⟩
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p q).1 (hpq.trans hq.symm)
    exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨σ k, hp (σ k)⟩⟩
  have hz1 := mem_sphere_zero_iff_norm.1 hz
  rcases le_total 0 z.re with hre | hre
  · exact key i (hu.2.2.2.1 ⟨z, hzb⟩ hz1 hre)
  · rcases le_total z.im 0 with him | him
    · exact key j (hu.2.2.2.2.1 ⟨z, hzb⟩ hz1 hre him)
    · exact key l (hu.2.2.2.2.2 ⟨z, hzb⟩ hz1 hre him)

/-- **Positivity for triangles.**  The class of a holomorphic triangle has no negative
multiplicity off the circles, and these are bounded by a bound at the marked points. -/
theorem multiplicity_nonneg_of_triangle
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {p : D.Surface}
    (hp : p ∉ ⋃ a, familySet D.curve a) {m : ℤ} (hm : IsTriangleMultiplicity p ψ m) :
    0 ≤ m ∧ ∀ M : ℤ, (∀ z ∈ Δ.marked, ∀ m', IsTriangleMultiplicity z ψ m' → m' ≤ M) → m ≤ M := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  have hiff : ∀ {p}, p ∉ ⋃ a, familySet D.curve a → ∀ {m}, IsTriangleMultiplicity p
      (Quot.mk _ ⟨u, hW⟩ : TriangleClass _ _ _ x.1 y.1 v.1) m ↔
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) m := fun hp =>
    isTriangleMultiplicity_mk_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
      (D.notMem_circle hp l) hW
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩
  have hsame : (⋃ a, familySet D.curve a) = ⋃ a, ⋃ c, range (D.curve a c) := rfl
  obtain ⟨h0, hle⟩ := discWinding_nonneg_and_le (N := ⋃ a, familySet D.curve a)
    (B := Δ.marked) (hsame ▸ Δ.meetsEveryRegion) hV hB
    (fun z hz => ((hfam.2.1 z (hmem z hz)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)))
    hsm hhol (fun z hz q hq => mem_circles_of_isWhitneyTriangle hW hz hq) hp ((hiff hp).1 hm)
  exact ⟨h0, fun M hM => hle M fun z hz hzoff m' hm' => hM z hz m' ((hiff hzoff).2 hm')⟩

variable (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
  fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- **The energy bound with the constant of taming.**  One constant `K` serves all families over
the triangle, whatever their paths: if such a family is tamed with the constant `C`, its
triangles of finite energy have energy at most `C K M` when `M` bounds the multiplicities of
their classes at the marked points. -/
theorem exists_energy_le_of_isTamedField :
    ∃ K : ℝ≥0, ∀ {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} {T : ℝ}
      (F : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) (C : ℝ≥0),
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T F →
      (∀ z ∈ puncturedTriangle, IsTamedField Δ.metric G Δ.nearDiagonal C (F z)) →
      ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
        (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ →
        energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
        ∀ M : ℕ, (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) →
        energy G (ball 0 1) (diskExtension u) ≤ C * K * M := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨K, hK⟩ := exists_energy_le_of_windings (g := Δ.metric) G hg
  refine ⟨K, fun {_ _ _ _} F C hfam hC x y v ψ u hu hfin M hM => ?_⟩
  have hle := fun {p} hp {m} hm =>
    (multiplicity_nonneg_of_triangle Δ hfam hu (p := p) hp (m := m) hm).2 M hM
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩
  refine hK Δ.nearDiagonal C F u hV hdiag hsm
    (fun z hz => ⟨hC z (hmem z hz),
      (hfam.2.1 z (hmem z hz)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
    hhol _ (isChartNull_circles D) (fun z hz q hq => mem_circles_of_isWhitneyTriangle hW hz hq)
    ⟨1, by simp, ?_⟩ hfin M fun p hp m hm => hle hp
      ((isTriangleMultiplicity_mk_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
        (D.notMem_circle hp l) hW).2 hm)
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨q, hq, hqv⟩ := hW.2.2.2.1 ⟨1, h1⟩ (by simp) (by simp)
  rw [diskExtension, dif_pos h1, ← hqv, nodup_points_mk]
  exact not_not.1 fun h => disjoint_left.1 (Δ.disjoint_closure i)
    (subset_closure (hdiag ⟨q, h, rfl⟩)) ⟨q, hq, rfl⟩

/-- **The energy bound for triangles.**  For a family over the triangle one constant `C` serves
all classes: a holomorphic triangle of finite energy has energy at most `C M` when `M` bounds the
multiplicities of its class at the marked points. -/
theorem exists_energy_le_triangle
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J) :
    ∃ C : ℝ≥0, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      ∀ M : ℕ, (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C, hC⟩ := hfam.exists_isTamedField G hg hab hbc hac hV hdiag
  obtain ⟨K, hK⟩ := Δ.exists_energy_le_of_isTamedField G (i := i) (j := j) (l := l)
  refine ⟨C * K, fun x y v ψ u hu hfin M hM => ?_⟩
  rw [ENNReal.coe_mul]
  exact hK J C hfam hC x y v ψ u hu hfin M hM

/-- **Finite energy.**  A holomorphic triangle has finite energy. -/
theorem triangle_energy_ne_top (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) :
    energy G (ball 0 1) (diskExtension u) ≠ ⊤ := by
  obtain ⟨hsm, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac hfam hu
  exact energy_ball_ne_top_of_ends hsm hx hv hy

/-- **One bound for all the classes.**  In an admissible diagram the holomorphic triangles
in the classes that avoid the basepoints and connect three given generators have
bounded energy. -/
theorem exists_energy_bound_triangle (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    ∃ A : ℝ≥0, ∀ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hab hbc hac hfam
  obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
  refine ⟨C * M, fun ψ hψ u hu => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  exact hC x y v ψ u hu (Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac hfam hu) M (hM ψ hψ fun z hz m hm =>
    (multiplicity_nonneg_of_triangle Δ hfam hu (Δ.marked_finite_and_off.2 z hz) hm).1)

end MultiAnalyticData

end FloerAnalysis
