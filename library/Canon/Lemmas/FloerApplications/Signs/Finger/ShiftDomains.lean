/-
Lemmas only: the one non-negative class of triangles through the top of two waves to a short shift.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.WaveTriple
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains

/-!
# The classes of triangles to a short shift

In the triple of a family and two nearby waves let a class of triangles avoid the basepoints and
vanish outside a small set `E`, as the class of small regions at the crossings does.  A non-negative
class with the same vertices that avoids the basepoints differs from it by a multi-periodic domain
that is non-negative off `E`, so has the same multiplicities.  Hence the rigid triangles at these
vertices are those of index zero in the classes that vanish at given points outside `E`.

## Main results

* `FarFloer.Signs.isTriangleMultiplicity_iff_of_waves`: the uniqueness.
* `FarFloer.Signs.rigidTriangles_eq_of_waves`: the rigid triangles.
-/

open Set Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold

noncomputable section

namespace FarFloer.Signs

variable {M : MultiDiagram 3} {G : Fin M.d → ℝ × ℝ → M.Surface} {K Q E : Set M.Surface}
  {v v' : ℝ × ℝ} (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
  (hv' : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|)) (hne : v ≠ v')
  (h1 : M.curve 1 = bandCurve G v) (h2 : M.curve 2 = bandCurve G v')
  (hbQ : range M.w ∪ Q ⊆ K) (hW : IsCircleWitness (range M.w) Q (M.curve 0) (bandCurve G v))
  (hEQ : Disjoint Q E)
  (htest : ∀ i, (∃ t z, wave v t < z ∧ z < wave v' t ∧ G i (t, z) ∉ circleSet (M.curve 0) ∪ E) ∧
    ∃ t z, wave v' t < z ∧ z < wave v t ∧ G i (t, z) ∉ circleSet (M.curve 0) ∪ E)
  {x : M.Generator 0 1} {y : M.Generator 1 2} {u : M.Generator 0 2}
  {ψ₀ : TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
    (torus (range ∘ M.curve 2)) x.1 y.1 u.1}
  (hw₀ : IsWFreeTriangle M.w ψ₀)
  (hzero : ∀ p ∉ ⋃ i, circleSet (M.curve i), p ∉ E → IsTriangleMultiplicity p ψ₀ 0)
include hG hv hv' hne h1 h2 hbQ hW hEQ htest hw₀ hzero

/-- **One class to a short shift.**  A class with the vertices of `ψ₀` that avoids the basepoints
and is nowhere negative has the multiplicities of `ψ₀`. -/
theorem isTriangleMultiplicity_iff_of_waves
    {ψ : TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
      (torus (range ∘ M.curve 2)) x.1 y.1 u.1} (hw : IsWFreeTriangle M.w ψ)
    (hpos : ∀ p ∉ ⋃ i, circleSet (M.curve i), ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n)
    {p : M.Surface} (hp : p ∉ ⋃ i, circleSet (M.curve i)) (n : ℤ) :
    IsTriangleMultiplicity p ψ n ↔ IsTriangleMultiplicity p ψ₀ n := by
  obtain ⟨N, hNc, halt, hN⟩ :=
    M.exists_triangleDomain_of_class (by decide) (by decide) (by decide) ψ
  obtain ⟨N₀, hN₀c, halt₀, hN₀⟩ :=
    M.exists_triangleDomain_of_class (by decide) (by decide) (by decide) ψ₀
  set φ := fun q => N q - N₀ q
  have hφw : ∀ m, φ (M.w m) = 0 := fun m => by
    have hm := M.w_notMem_familySet m
    simp only [φ, ← (hN _ hm 0).1 ((hw m 0).2 rfl), ← (hN₀ _ hm 0).1 ((hw₀ m 0).2 rfl), sub_self]
  have hφ : M.IsMultiPeriodicDomain φ :=
    M.isMultiPeriodicDomain_of_alternating (hNc.sub hN₀c) hφw fun a b q κ δ Ψ hab hd => by
      linear_combination mul_left_cancel₀ two_ne_zero ((halt a b q κ δ Ψ hab hd).trans
        (halt₀ a b q κ δ Ψ hab hd).symm)
  have : ConnectedSpace M.Surface := M.isOfType.connectedSpace
  have hcurve : ∀ i, circleSet (![M.curve 0, bandCurve G v, bandCurve G v'] i) =
      circleSet (M.curve i) := by
    intro i
    fin_cases i <;> simp [h1, h2]
  have hall : ∀ {q}, (∀ i, q ∉ circleSet (![M.curve 0, bandCurve G v, bandCurve G v'] i)) ↔
      q ∉ ⋃ i, circleSet (M.curve i) := fun {q} => by simp [hcurve]
  have h3 : circleSet (M.curve 0) ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅ := by
    rw [← h1, ← h2]
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hq.1.1
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hq.1.2
    obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hq.2
    exact (M.no_triple_point 0 1 2 (by decide) (by decide) (by decide) k₀ k₁ k₂).le
      ⟨⟨hk₀, hk₁⟩, hk₂⟩
  have hb0 : (range M.w).Nonempty :=
    let ⟨m, _, _⟩ := M.component 0 p fun h => hp (mem_iUnion.2 ⟨0, h⟩)
    ⟨_, mem_range_self m⟩
  have := eq_zero_of_nonneg_waves_off hG hv hv' hne (M.isCurveFamily_curve 0) h3
    (h2 ▸ M.finite_inter (show (0 : Fin 3) ≠ 2 by decide))
    (h1 ▸ fun q hq => (M.pair 0 1 (by decide)).exists_isCrossingChart hq) hbQ hb0 hW
    (φ := φ) (fun i => by simp only [hcurve]; exact hφ.isSplit i) (by
      rintro _ ⟨m, rfl⟩
      exact hφw m) hEQ (fun q hq hqE => by
      have hq' := hall.1 hq
      have h := hpos q hq' _ ((hN q hq' _).2 rfl)
      simpa [φ, ← (hN₀ q hq' 0).1 (hzero q hq' hqE)] using h)
    htest (p := p) (hall.2 hp)
  rw [hN p hp n, hN₀ p hp n, sub_eq_zero.1 this]

/-- **The rigid triangles to a short shift.**  For every family over the triangle they are those
of index zero in the classes that vanish at given points outside `E`, the basepoints among them. -/
theorem rigidTriangles_eq_of_waves (Δ : MultiAnalyticData M) {P : Set M.Surface}
    (hwP : range M.w ⊆ P) (hPoff : ∀ p ∈ P, p ∉ ⋃ i, circleSet (M.curve i))
    (hPE : Disjoint P E)
    {Jab Jbc Jac : ℝ → ∀ q : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q}
    {T : ℝ} {J : ℂ → ∀ q : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q}
    (hfam : IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J) :
    rigidTriangles (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w J x.1 y.1 u.1 =
      {h | ∃ ψ : TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
          (torus (range ∘ M.curve 2)) x.1 y.1 u.1,
        (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) ψ μ ↔
          μ = 0) ∧
        h ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) J ψ} := by
  have hcirc : ∀ {p}, p ∉ ⋃ i, circleSet (M.curve i) → ∀ i, p ∉ circleSet (M.curve i) :=
    fun hp i h => hp (mem_iUnion.2 ⟨i, h⟩)
  ext h
  constructor
  · rintro ⟨ψ, hψ, hμ, hh⟩
    obtain ⟨f, -, -, hnn, hm⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hh
    refine ⟨ψ, fun p hp => ?_, hμ, hh⟩
    refine (isTriangleMultiplicity_iff_of_waves hG hv hv' hne h1 h2 hbQ hW hEQ htest hw₀ hzero hψ
      (fun q hq n hn => ?_) (hPoff p hp) 0).2
      (hzero p (hPoff p hp) (disjoint_left.1 hPE hp))
    have hq' := hcirc hq
    rw [(hm q (hq' 0) (hq' 1) (hq' 2) n).1 hn]
    exact hnn q ⟨⟨mem_univ _, fun h => h.elim (hq' 0) (hq' 1)⟩, hq' 2⟩
  · rintro ⟨ψ, hψ, hμ, hh⟩
    refine ⟨ψ, fun i n => ⟨fun hn => ?_, fun hn => hn ▸ hψ _ (hwP ⟨i, rfl⟩)⟩, hμ, hh⟩
    refine (existsUnique_isTriangleMultiplicity (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk => ?_) ψ).unique hn (hψ _ (hwP ⟨i, rfl⟩))
    all_goals exact M.w_notMem i _ (mem_iUnion.2 ⟨k, hk⟩)

end FarFloer.Signs

end
