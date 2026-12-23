/-
Triangle maps of the classes with prescribed multiplicity at a further point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts

/-!
# Triangles with a prescribed multiplicity at a second point

In a triple diagram with basepoints `w` fix a further point `z` and a number `c v` for every
generator `v` of the third pair.  When the discs of the first two pairs that avoid `w` avoid `z`
as well and those of the third pair have at `z` the difference of `c` at their ends, the classes
of triangles with multiplicity `c v` at `z` are invariant under splicing.  So the count of those
of index zero with a cycle in the second slot is a chain map; it only meets generators with
`c v ≥ 0`, since holomorphic triangles have non-negative multiplicities.  This is the map of a
large surgery to one line of the full knot complex.

## Main definitions

* `FloerAnalysis.Surgery.pointSelection`: the selection.

## Main results

* `FloerAnalysis.Surgery.isSpliceInvariant_pointSelection`: it is invariant.
* `FloerAnalysis.Surgery.exists_selectedMap`: the chain map.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.Surgery

variable {n : ℕ} (D : MultiDiagram n) (z : D.Surface) {i j l : Fin n}

/-- The classes of triangles with multiplicity `c v` at `z`, for their third vertex `v`. -/
def pointSelection (c : D.Generator i l → ℤ) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) (ψ : D.TriClass x y v) : Prop :=
  IsTriangleMultiplicity z ψ (c v)

variable {D z} {c : D.Generator i l → ℤ}

/-- The selection is invariant under splicing. -/
theorem isSpliceInvariant_pointSelection (hz : z ∉ ⋃ m, familySet D.curve m)
    (hij : ∀ (x x' : D.Generator i j) (φ : D.DiscClass x x'),
      IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) z φ 0)
    (hjl : ∀ (y y' : D.Generator j l) (φ : D.DiscClass y y'),
      IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ →
        IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) z φ 0)
    (hil : ∀ (v' v : D.Generator i l) (φ : D.DiscClass v' v),
      IsWFree (range ∘ D.curve i) (range ∘ D.curve l) D.w φ →
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve l) z φ (c v - c v')) :
    D.IsSpliceInvariant (pointSelection D z (i := i) (j := j) (l := l) c) := by
  have key : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      (ψ : D.TriClass x y v), ∃! k, IsTriangleMultiplicity z ψ k := fun ψ =>
    existsUnique_isTriangleMultiplicity (D.notMem_circle hz i) (D.notMem_circle hz j)
      (D.notMem_circle hz l) ψ
  refine ⟨fun x x' y v φ ψ hφ => ?_, fun x y y' v φ ψ hφ => ?_, fun x y v' v ψ φ hφ => ?_⟩ <;>
    obtain ⟨k, hk, -⟩ := key ψ
  · have := isTriangleMultiplicity_spliceFirst (D.notMem_circle hz i) (D.notMem_circle hz j)
      (D.notMem_circle hz l) (hij x x' φ hφ) hk
    rw [zero_add] at this
    unfold pointSelection
    exact ⟨fun h => by rwa [(key _).unique h this], fun h => by rwa [(key _).unique h hk]⟩
  · have := isTriangleMultiplicity_spliceSecond (D.notMem_circle hz i) (D.notMem_circle hz j)
      (D.notMem_circle hz l) (hjl y y' φ hφ) hk
    rw [zero_add] at this
    unfold pointSelection
    exact ⟨fun h => by rwa [(key _).unique h this], fun h => by rwa [(key _).unique h hk]⟩
  · have := isTriangleMultiplicity_spliceThird (D.notMem_circle hz i) (D.notMem_circle hz j)
      (D.notMem_circle hz l) hk (hil v' v φ hφ)
    unfold pointSelection
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := (key _).unique h this
      rwa [show c v' = k by omega]
    · have e := (key _).unique h hk
      rwa [show c v = k + (c v - c v') by omega]

/-- **The chain map of the selected triangles.**  For a selection that is invariant under
splicing, evenly many broken configurations over every selected class of index one and a cycle
`θ`, the count of the selected triangles of index zero with second vertex `θ` commutes with the
differentials. -/
theorem exists_selectedMap (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop} (hS : D.IsSpliceInvariant S)
    {M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
    [∀ x x', Finite (D.DiscPoints Jij (i := i) (j := j) x x')]
    [∀ y y', Finite (D.DiscPoints Jjl (i := j) (j := l) y y')]
    [∀ v' v, Finite (D.DiscPoints Jil (i := i) (j := l) v' v)]
    [∀ x y v, Finite (D.TrianglePoints S 0 M x y v)]
    (heven : ∀ x y v (k : D.TriClass x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
      S x y v k →
      (Nat.card {t // D.breakingClass Jij Jjl Jil S 0 M t = k} : ZMod 2) = 0)
    {θ : D.Generator j l} (hθ : (D.pair j l hjl).hatDifferential Jjl (Finsupp.single θ 1) = 0) :
    ∃ P : (D.Generator i j →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator i l →₀ ZMod 2),
      (∀ x v, P (Finsupp.single x 1) v =
        (Nat.card (D.TrianglePoints S 0 M x θ v) : ZMod 2)) ∧
      (D.pair i l hil).hatDifferential Jil ∘ₗ P =
        P ∘ₗ (D.pair i j hij).hatDifferential Jij := by
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨f, hf⟩ := exists_linearMap_two (A := D.Generator i j) (B := D.Generator j l)
    fun x y v => (Nat.card (D.TrianglePoints S 0 M x y v) : ZMod 2)
  have hchain := D.chainMap_of_ends hij hjl hil hS hf heven
  refine ⟨f ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip (Finsupp.single θ 1),
    fun x v => hf x θ v, ?_⟩
  refine LinearMap.ext fun u => ?_
  have h := LinearMap.congr_fun hchain (u ⊗ₜ Finsupp.single θ 1)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, hθ, TensorProduct.tmul_zero, add_zero] at h
  simpa using h

/-- A generator met by the selected count has a non-negative prescribed multiplicity, when the
classes with points are non-negative at `z`. -/
theorem nonneg_of_natCard_ne_zero {M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hpos : ∀ ψ : D.TriClass x y v, Nonempty (M x y v ψ) →
      ∀ m, IsTriangleMultiplicity z ψ m → 0 ≤ m)
    (h : (Nat.card (D.TrianglePoints (pointSelection D z c) 0 M x y v) : ZMod 2) ≠ 0) :
    0 ≤ c v := by
  obtain ⟨⟨ψ, hψ⟩, u⟩ : Nonempty (D.TrianglePoints (pointSelection D z c) 0 M x y v) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (by simp)
  exact hpos ψ ⟨u⟩ _ hψ.2.2

end FloerAnalysis.Surgery
