/-
The classes that carry triangles with given vertices in a model with few test points.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideModelAdmissible
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains

/-!
# The classes of triangles at given vertices

Two classes of triangles with the same vertices that avoid the basepoints differ by a
multi-periodic domain.  If such a domain vanishes as soon as it is non-negative off a set `O`
where a reference class has multiplicity zero, then every class that carries a holomorphic
triangle has the multiplicities of the reference.  In a slide model it is enough that the test
points of the model avoid the support of the reference.

## Main results

* `FloerAnalysis.MultiDiagram.isMultiPeriodicDomain_sub`: the difference of two domains.
* `FloerAnalysis.HS.isTriangleMultiplicity_of_mem_moduli`: the multiplicities of a triangle.
* `FloerAnalysis.HS.SlideModel.eq_zero_of_nonneg_on`: the test points of a slide model suffice.
-/

noncomputable section

open Set Filter HeegaardFloer Finsupp Manifold3
open scoped Manifold Topology

namespace FloerAnalysis

/-- Two domains with the same vertices differ by a multi-periodic domain. -/
theorem MultiDiagram.isMultiPeriodicDomain_sub {n : ℕ} (D : MultiDiagram n)
    {r : (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ} {N N' : D.Surface → ℤ}
    (h : D.IsDomainRelation r N) (h' : D.IsDomainRelation r N') :
    D.IsMultiPeriodicDomain fun p => N p - N' p := by
  classical
  set c : Bool →₀ ℤ := single true 1 - single false 1
  have key := D.isMultiPeriodicDomain_sum (K := Bool) (r := fun _ => r)
    (N := fun b => cond b N N') (fun b => by cases b <;> assumption) c (by simp [c])
  convert key using 2 with p
  show _ = c.sum fun b m => m * cond b N N' p
  rw [Finsupp.sum_fintype c (fun b m => m * cond b N N' p) (by simp)]
  simp [c, sub_eq_add_neg]

namespace HS

variable {n : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M) {i j l : Fin n}

/-- **The multiplicities of a triangle.**  A class that carries a holomorphic triangle has the
multiplicities of a reference class with the same vertices. -/
theorem isTriangleMultiplicity_of_mem_moduli (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    {ψ₀ ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x.1 y.1 v.1}
    (hw₀ : IsWFreeTriangle M.w ψ₀) {O : Set M.Surface}
    (hO : ∀ p ∈ O, p ∉ (⋃ a, ⋃ c, range (M.curve a c)) → IsTriangleMultiplicity p ψ₀ 0)
    (hzero : ∀ φ, M.IsMultiPeriodicDomain φ →
      (∀ p ∈ O, p ∉ (⋃ a, ⋃ c, range (M.curve a c)) → 0 ≤ φ p) →
      ∀ p ∉ ⋃ a, ⋃ c, range (M.curve a c), φ p = 0)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    (hw : IsWFreeTriangle M.w ψ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) K ψ)
    {p : M.Surface} (hp : p ∉ ⋃ a, ⋃ c, range (M.curve a c)) {m : ℤ}
    (h₀ : IsTriangleMultiplicity p ψ₀ m) : IsTriangleMultiplicity p ψ m := by
  obtain ⟨f, -, -, hnn, hf⟩ := exists_nonneg_domain_of_mem_moduli Δ hfam hw hu
  obtain ⟨N, hN, hNm⟩ := M.exists_triangleDomain hij hjl hil ψ hw
  obtain ⟨N₀, hN₀, hN₀m⟩ := M.exists_triangleDomain hij hjl hil ψ₀ hw₀
  have hoff : ∀ q, q ∉ (⋃ a, ⋃ c, range (M.curve a c)) → ∀ a, q ∉ circleSet (M.curve a) :=
    fun q hq a ha => hq (mem_iUnion.2 ⟨a, ha⟩)
  have hval : ∀ q, q ∉ (⋃ a, ⋃ c, range (M.curve a c)) → f q = N q := fun q hq =>
    (hNm q hq _).1 ((hf q (hoff q hq i) (hoff q hq j) (hoff q hq l) _).2 rfl)
  have hφ := hzero _ (M.isMultiPeriodicDomain_sub hN hN₀) fun q hqO hq => by
    have h1 : (0 : ℤ) = N₀ q := (hN₀m q hq 0).1 (hO q hqO hq)
    have h2 := hnn q ⟨⟨trivial, fun h => h.elim (hoff q hq i) (hoff q hq j)⟩, hoff q hq l⟩
    rw [hval q hq] at h2
    simp only [← h1, sub_zero]
    exact h2
  refine (hNm p hp m).2 ?_
  have := hφ p hp
  rw [(hN₀m p hp m).1 h₀]
  linarith

variable {M : MultiDiagram 4}

/-- **In a slide model** it is enough to be non-negative near the test points. -/
theorem SlideModel.eq_zero_of_nonneg_on (h : SlideModel M) {Q : Set M.Surface}
    (ht : HasTips M Q) (hQ : Disjoint Q (⋃ a, ⋃ c, range (M.curve a c))) {O : Set M.Surface}
    (hQO : Q ⊆ O)
    (hband : ∀ l, ∀ θ ∈ ({h.angle₀ l, h.angle₁ l} : Set ℝ), ∀ y ∈ Ioo (-1 : ℝ) 1,
      (∀ c, y ≠ h.height l c θ) → O ∈ 𝓝 (h.band l (θ, y)))
    (hpants : ∀ x ∈ Icc (h.mark 0) (h.mark 1) ∪ Icc (h.mark 2) (h.mark 4) ∪
        Icc (h.mark 5) (h.mark 6),
      (∀ c, x ≠ h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ∧
        x ≠ h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2) →
        O ∈ 𝓝 (h.chart x))
    {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ)
    (hnn : ∀ p ∈ O, p ∉ (⋃ a, ⋃ c, range (M.curve a c)) → 0 ≤ φ p) {p : M.Surface}
    (hp : p ∉ ⋃ a, ⋃ c, range (M.curve a c)) : φ p = 0 :=
  h.eq_zero_of_test ht hφ (fun q hq => hnn q (hQO hq) (disjoint_left.1 hQ hq))
    (fun l θ hθ y hy hne => Filter.mem_of_superset (hband l θ hθ y hy hne) fun q hq => hnn q hq)
    (fun x hx hne => Filter.mem_of_superset (hpants x hx hne) fun q hq => hnn q hq) hp

end HS

end FloerAnalysis
