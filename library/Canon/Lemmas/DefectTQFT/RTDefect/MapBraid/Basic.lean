/-
The ribbon braid of a map of a decorated sphere to itself.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.FurtherNotions.RTDefect.Triangles
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The ribbon braid of a map of a decorated sphere

A map `f` of a drawn sphere to itself that keeps the punctures moves them like a braid and turns the
walls at them.  Both are read off from what `f` does to paths on the sphere without the punctures.
For this the sphere becomes the plane with infinity, by a chart in which the equator is the real
line, cut at infinity, with the punctures at `0, 1, …` and the back of the sphere above.

## Main definitions

* `DefectTQFT.RTDefect.wordPath w`: the loops around the punctures.
* `DefectTQFT.RTDefect.IsEquatorChart`: the equator is the real line in a chart.
* `DefectTQFT.RTDefect.HasRibbonBraid h f β π r`: the map `f` moves the punctures by the braid `β`
  and turns the walls at them by `r`.
-/

open CategoryTheory
open scoped OnePoint
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Plane

variable (N : ℕ)

/-- The sphere without the points `0, …, N - 1`. -/
abbrev Unmarked : Type :=
  {z : OnePoint ℂ // ∀ i : Fin N, z ≠ ((i : ℂ) : OnePoint ℂ)}

/-- The points off the real line, and those of the real line between `i - 1` and `i`. -/
def slit (i : ℕ) : Set (OnePoint ℂ) :=
  {z | ∃ w : ℂ, z = w ∧ (w.im = 0 → (i : ℝ) - 1 < w.re ∧ w.re < i)}

/-- The points of the slit plane are not marked. -/
theorem ne_of_mem_slit {i : ℕ} {z : OnePoint ℂ} (hz : z ∈ slit i) (j : Fin N) :
    z ≠ ((j : ℂ) : OnePoint ℂ) := by
  obtain ⟨w, rfl, h⟩ := hz
  intro e
  obtain rfl := OnePoint.coe_injective e
  obtain ⟨h₁, h₂⟩ := h (Complex.natCast_im _)
  rw [Complex.natCast_re] at h₁ h₂
  have h₃ : i < (j : ℕ) + 1 := by exact_mod_cast (by linarith : (i : ℝ) < (j : ℕ) + 1)
  have h₄ : (j : ℕ) < i := by exact_mod_cast h₂
  omega

/-- The point `i` above the real line. -/
def above : Unmarked N :=
  ⟨Complex.I, ne_of_mem_slit N (i := 0) ⟨_, rfl, fun h => by simp at h⟩⟩

/-- The point `-i` below the real line. -/
def below : Unmarked N :=
  ⟨(-Complex.I : ℂ), ne_of_mem_slit N (i := 0) ⟨_, rfl, fun h => by simp at h⟩⟩

/-- The path from `i` to `-i` that crosses the real line at `k - 1 / 2`. -/
def crossing (k : ℕ) : Path (above N) (below N) where
  toFun t := ⟨((⟨(k - 1 / 2) * (4 * t * (1 - t)), 1 - 2 * t⟩ : ℂ) : OnePoint ℂ),
    ne_of_mem_slit N (i := k) ⟨_, rfl, fun h => by
      have ht : (t : ℝ) = 1 / 2 := by
        simp only at h
        linarith
      simp only [ht]
      constructor <;> linarith⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun t : unitInterval => (((k : ℝ) - 1 / 2) * (4 * t * (1 - t)), 1 - 2 * (t : ℝ)))
  source' := Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (by simp [Complex.ext_iff]))
  target' := Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (by norm_num [Complex.ext_iff]))

/-- The loops at `i` that words in the loops around the marked points stand for: the letter `j` is
the counterclockwise loop around the point `j`, and words are read from the left to the right. -/
def wordPath (w : FreeGroup (Fin N)) : Path.Homotopic.Quotient (above N) (above N) :=
  (FreeGroup.lift (fun j : Fin N => MulOpposite.op (FundamentalGroup.fromPath
    (.mk ((crossing N j).trans (crossing N (j + 1)).symm)))) w).unop.toPath

variable {N}

/-- A path that crosses the real line at most between `i - 1` and `i`. -/
def IsThrough (i : ℕ) {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b) : Prop :=
  ∃ p : Path a b, .mk p = γ ∧ ∀ t, (p t : OnePoint ℂ) ∈ slit i

end Plane

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- In the chart `c` of the sphere `d` the equator is the real line with infinity, cut at its right
end, with the punctures at `0, 1, …` in the order of `place`; the triangles on the left of its edges
lie above it. -/
def IsEquatorChart (_ : IsEquator d left right back) (c : d.sphere.Space ≃ₜ OnePoint ℂ) : Prop :=
  let equator := left :: d.marks true ++ right :: (d.marks false).reverse ++ [left]
  (∀ x, (∃ z : ℂ, c x = z ∧ z.im ≠ 0) ↔
    ∀ u w, [u, w] <:+: equator → ¬ d.sphere.support x.1 ⊆ {u, w}) ∧
  (∀ x, d.sphere.support x.1 = {right} → c x = ∞) ∧
  (∀ x q, d.sphere.support x.1 = {(d.marks q.1)[q.2]} → c x = ((place q : ℂ) : OnePoint ℂ)) ∧
  ∀ x u w t, [u, w] <:+: equator → FurtherNotions.RTDefect.IsTri d.sphere 1 u w t →
    d.sphere.support x.1 = {u, w, t} → ∃ z : ℂ, c x = z ∧ 0 < z.im

/-- The path `γ` comes from behind the equator straight to the puncture `q` and turns there, from the
tangent vector on, until it meets the wall `m` at a point near `q`: counterclockwise at the upper
punctures and clockwise at the lower ones, where walls are counted again and again. -/
def IsTurned (q : Puncture d.marks) (m : ℤ) {a : Unmarked (size d.marks)}
    (γ : Path.Homotopic.Quotient (above _) a) : Prop :=
  let c := m / (d.around q.1 q.2).length
  ∃ δ, IsThrough (if q.1 then place q else place q + 1) δ ∧
    γ = (wordPath _ (FreeGroup.of (place q) ^ if q.1 then c else -c)).trans δ

/-- The map `f` of the sphere `d` has the **ribbon braid** `(β, r)`: it carries the punctures to like
punctures by `π`, it moves them like the braid `β`, and it turns the walls at `q` by `r q`.

In a chart of the sphere `f` acts on the paths from a point behind the equator, which it moves along
`ε`.  On loops around the punctures it acts like the braid.  A path to a puncture `q` that turns there
until it meets the wall `m` is carried to the path along the strand of the braid that turns until it
meets the wall `m + r q`. -/
def HasRibbonBraid (h : IsEquator d left right back) (f : d.sphere.Space ≃ₜ d.sphere.Space)
    (β : BraidGroup (size d.marks)) (π : Equiv.Perm (Puncture d.marks))
    (r : Puncture d.marks → ℤ) : Prop :=
  (∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2 ∧
    place (π q) = BraidGroup.toPerm _ β (place q)) ∧
  (∀ q x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
    d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2]}) ∧
  ∃ (c : d.sphere.Space ≃ₜ OnePoint ℂ) (g : C(Unmarked (size d.marks), Unmarked (size d.marks)))
    (ε : Path.Homotopic.Quotient (above _) (g (above _))),
    IsEquatorChart h c ∧ (∀ a, (g a : OnePoint ℂ) = c (f (c.symm a))) ∧
    (∀ w, ε.trans ((wordPath _ w).map g) = (wordPath _ (artinRepresentation _ β w)).trans ε) ∧
    ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} → ∀ᶠ x in nhds x₀,
      ∀ (m : ℤ) u, (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u →
        d.sphere.support x.1 = {(d.marks q.1)[q.2], u} →
        (∃ u', (d.around (π q).1 (π q).2)[((m + r q) % (d.around q.1 q.2).length).toNat]? = some u' ∧
          d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2], u'}) ∧
        ∀ (a : Unmarked _) γ γ', (a : OnePoint ℂ) = c x → IsTurned q m (a := a) γ →
          IsTurned (π q) (m + r q) γ' →
            ε.trans (γ.map g) = (wordPath _ (closedBraidLongitude.strand β (place q))).trans γ'

end DefectTQFT.RTDefect

end
