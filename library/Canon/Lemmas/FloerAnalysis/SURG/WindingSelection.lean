/-
The levels and the selected triangles of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingIdentity
import Canon.Lemmas.FloerAnalysis.SURG.WindingMaps

/-!
# The selected triangles of a winding frame

The levels `coreGrading` are those of the discs of the knot's diagram, and a disc of the winding
family and the cores has one multiplicity at both basepoints: the two fields on discs of
`HasSelectedCounts`.  A triangle of the column or of the row from a generator of the class of `t`
has at the basepoints the multiplicities `0` and `t - coreGrading v`, or `coreGrading v - t` and
`0`, and does not jump across the winding curve outside the band.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.level_coreGrading`, `level_theta_eq`: the two fields.
* `FloerAnalysis.Surgery.WindingFrame.columnSelection_spec`, `rowSelection_spec`: the triangles.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ}

omit [RiemannSurface S] [Nonempty S] in
/-- A point at the height `t` of the middle radius is off the curves of a pair of families. -/
theorem mid_mem_offCurves {A B : Fin d → Circle → S} {t : ℝ}
    (hA : F.band F.μ (F.s₀, t) ∉ circleSet A) (hB : F.band F.μ (F.s₀, t) ∉ circleSet B) :
    F.band F.μ (F.s₀, t) ∈ offCurves (range ∘ A) (range ∘ B) :=
  fun h => h.elim hA hB

/-- **The levels of the discs of the knot's diagram**: the field `level` of the counts. -/
theorem level_coreGrading (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) :
    ∀ x y (φ : (F.tripleW a b).DiscClass (i := 0) (j := 2) x y) (m n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
        φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.zPoint
        φ n → n - m = F.coreGrading Hb x.1 - F.coreGrading Hb y.1 := by
  intro x y φ m n hm hn
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hmem : ∀ t : ℝ, |t| < 1 → t ≠ 0 →
      F.band F.μ (F.s₀, t) ∈ offCurves (range ∘ F.lower) (range ∘ F.core) := fun t h h0 =>
    mid_mem_offCurves (F.notMem_lower h) (F.notMem_core h h0)
  rw [(hg F.zPoint (hmem _ (by norm_num) (by norm_num)) n).1 hn,
    (hg F.wPoint (hmem _ (by norm_num) (by norm_num)) m).1 hm]
  exact sub_eq_of_core_disc hW x.2 y.2 hg

/-- **The discs of the winding family and the cores**: the field `level_theta` of the counts. -/
theorem level_theta_eq (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) :
    ∀ y y' (φ : (F.tripleW a b).DiscClass (i := 1) (j := 2) y y') (m n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
        F.wPoint φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
        F.zPoint φ n → n = m := by
  intro y y' φ m n hm hn
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hmem : ∀ t : ℝ, |t| ≤ 1 / 4 → t ≠ 0 →
      F.band F.μ (F.s₀, t) ∈ offCurves (range ∘ F.winding a b) (range ∘ F.core) := fun t h h0 =>
    mid_mem_offCurves (F.notMem_winding a b h) (F.notMem_core (h.trans_lt (by norm_num)) h0)
  rw [(hg F.zPoint (hmem _ (by norm_num) (by norm_num)) n).1 hn,
    (hg F.wPoint (hmem _ (by norm_num) (by norm_num)) m).1 hm]
  exact (eq_of_translate_disc hW y.2 y'.2 hg).1

/-- **Triangles with the selected difference.**  A class from the generator with `k` full turns
over `σ` whose multiplicities at the basepoints differ by `t - coreGrading v`, for
`t = k - a - baseTurns σ`, has no jump across the winding curve outside the band. -/
theorem selected_spec (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) {x : SymmetricProductSpace S d}
    (hx : x = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    {v : SymmetricProductSpace S d} (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x (F.theta a b) v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ g)
    {nw nz : ℤ} (hnw : IsTriangleMultiplicity F.wPoint ψ nw)
    (hnz : IsTriangleMultiplicity F.zPoint ψ nz)
    (he : nz - nw = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ - F.coreGrading Hb v) :
    g F.wPoint = nw ∧ g F.zPoint = nz ∧ ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
      F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
        HasJump g (F.winding a b F.μ) θ₁ 0 := by
  have hval : ∀ {r : ℝ}, |r| ≤ 1 / 4 → r ≠ 0 → ∀ {n : ℤ},
      IsTriangleMultiplicity (F.band F.μ (F.s₀, r)) ψ n → g (F.band F.μ (F.s₀, r)) = n := by
    intro r hr h0 n hn
    have h1 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.lower i) := fun i h =>
      F.notMem_lower (hr.trans_lt (by norm_num)) (mem_iUnion.2 ⟨i, h⟩)
    have h2 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.winding a b i) := fun i h =>
      F.notMem_winding a b hr (mem_iUnion.2 ⟨i, h⟩)
    have h3 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.core i) := fun i h =>
      F.notMem_core (hr.trans_lt (by norm_num)) h0 (mem_iUnion.2 ⟨i, h⟩)
    exact (existsUnique_isTriangleMultiplicity h1 h2 h3 ψ).unique (hg _ h1 h2 h3) hn
  have ew : g F.wPoint = nw := hval (by norm_num) (by norm_num) hnw
  have ez : g F.zPoint = nz := hval (by norm_num) (by norm_num) hnz
  refine ⟨ew, ez, fun θ₁ hθ₁ hoff => ?_⟩
  exact (triangleClass_level_iff hW hσ hk hv hx hg hθ₁ hoff).2 (by rw [ew, ez]; exact he)

/-- **The triangles of the column** from the class of `t` avoid `w`, have `t - coreGrading v` at
`z` and do not jump across the winding curve outside the band. -/
theorem columnSelection_spec (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) {t : ℤ} (ht : t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ)
    {x : (F.tripleW a b).Generator 0 1} (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    {v : (F.tripleW a b).Generator 0 2}
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x.1 (F.theta a b) v.1}
    (hwf : IsWFreeTriangle (fun _ : Fin 1 => F.wPoint) ψ)
    (hsel : F.columnSelection a b (fun v => F.coreGrading Hb v.1) t x
      ⟨F.theta a b, F.theta_mem a b⟩ v ψ) {g : S → ℤ}
    (hg : HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ g) :
    g F.wPoint = 0 ∧ g F.zPoint = t - F.coreGrading Hb v.1 ∧
      ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
        F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
          HasJump g (F.winding a b F.μ) θ₁ 0 :=
  selected_spec hW hσ hk hx v.2 hg ((hwf 0 0).2 rfl) hsel (by rw [sub_zero, ht])

/-- **The triangles of the row** from the class of `t` avoid `z`, have `coreGrading v - t` at `w`
and do not jump across the winding curve outside the band. -/
theorem rowSelection_spec (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) {t : ℤ} (ht : t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ)
    {x : (F.tripleZ a b).Generator 0 1} (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    {v : (F.tripleZ a b).Generator 0 2}
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x.1 (F.theta a b) v.1}
    (hwf : IsWFreeTriangle (fun _ : Fin 1 => F.zPoint) ψ)
    (hsel : F.rowSelection a b (fun v => F.coreGrading Hb v.1) t x
      ⟨F.theta a b, F.theta_mem a b⟩ v ψ) {g : S → ℤ}
    (hg : HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ g) :
    g F.wPoint = F.coreGrading Hb v.1 - t ∧ g F.zPoint = 0 ∧
      ∀ θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2),
        F.winding a b F.μ (Circle.exp θ₁) ∉ circleSet F.lower →
          HasJump g (F.winding a b F.μ) θ₁ 0 :=
  selected_spec hW hσ hk hx v.2 hg hsel ((hwf 0 0).2 rfl) (by rw [ht]; ring)

end WindingFrame

end FloerAnalysis.Surgery
