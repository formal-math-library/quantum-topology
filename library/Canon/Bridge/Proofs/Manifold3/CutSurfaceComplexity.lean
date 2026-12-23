/-
The complexity of cut surfaces, and surfaces that cannot be least.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.ComponentCut
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# Least cut surfaces

The complexity of a surface of genus `g` with `b` boundary circles is `(2 g + b, g)`, ordered
lexicographically: the Euler characteristic is to be large, and then the boundary is to be large.
A cut surface of least complexity admits no surgery that keeps the Euler characteristic, the
injectivity and the class, makes no disc and no annulus, and adds boundary circles when it does
not disconnect.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.surfaceComplexity`

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_isSurfaceOfType`
* `NormalSurfaces.Haken.Hierarchy.false_of_surfaceComplexity_le_component`
* `NormalSurfaces.Haken.Hierarchy.false_of_minimal_of_surgery`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon

/-- The complexity `(2 g + b, g)` of a surface of genus `g` with `b` boundary circles, and zero on
the sets that are no such surfaces. -/
def surfaceComplexity {X : Type*} [TopologicalSpace X] (S : Set X) : ℕ ×ₗ ℕ :=
  open scoped Classical in
  if h : ∃ t : ℕ × ℕ, IsSurfaceOfType t.1 t.2 S then
    toLex (2 * h.choose.1 + h.choose.2, h.choose.1)
  else toLex (0, 0)

/-- The complexity of a surface of a given type. -/
theorem surfaceComplexity_eq {X : Type*} [TopologicalSpace X] {S : Set X} {g b : ℕ}
    (h : IsSurfaceOfType g b S) : surfaceComplexity S = toLex (2 * g + b, g) := by
  have h' : ∃ t : ℕ × ℕ, IsSurfaceOfType t.1 t.2 S := ⟨(g, b), h⟩
  obtain ⟨hg, hb⟩ := h'.choose_spec.unique h
  rw [surfaceComplexity, dif_pos h', hg, hb]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A connected bounded smooth two-sided surface in an orientable manifold is of some type with
boundary, whose Euler characteristic it has. -/
theorem exists_isSurfaceOfType (hor : IsOrientableManifold 3 M) (hS : IsSmoothTwoSidedSurface S)
    (hc : IsConnected S) (hb : (S ∩ manifoldBoundary 3 M).Nonempty) :
    ∃ g b : ℕ, 0 < b ∧ IsSurfaceOfType g b S ∧ HasEulerChar S (surfaceEulerChar g b) := by
  have := hor.1.secondCountable
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hc
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  obtain ⟨x, hx, hxb⟩ := hb
  let u : ℝ ≃ₜ Ioo (-3 : ℝ) 3 :=
    (orderIsoIooNegOneOne ℝ).toHomeomorph.trans
      { toFun := fun t => ⟨3 * (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
        invFun := fun t => ⟨(t : ℝ) / 3, by constructor <;> linarith [t.2.1, t.2.2]⟩
        left_inv := fun t => Subtype.ext (by simp)
        right_inv := fun t => Subtype.ext (by simp [mul_div_cancel₀])
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hS2 : IsOrientableManifold 2 S :=
    have : Nonempty (S × ℝ) := ⟨(⟨x, hx⟩, 0)⟩
    isOrientableManifold_two_of_prod_real hS.isTopologicalManifoldWithBoundary
      (hor.of_isOpenEmbedding
        (D.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap u.isOpenEmbedding)))
  obtain ⟨g, b, hg, -, -⟩ := hS2.exists_isSurfaceOfType ⟨x, hx⟩
  have hb0 : 0 < b := by
    obtain ⟨σ⟩ := hg.boundaryComponents
    exact Fin.pos (σ (ConnectedComponents.mk ⟨⟨x, hx⟩, (hS.mem_boundary_iff _).2 hxb⟩))
  exact ⟨g, b, hb0, hg, hg.hasEulerChar hb0⟩

/-- A surface with the Euler characteristic of a connected surface `S`, all components bounded and
neither discs nor annuli, with more boundary circles when it is connected, has no component whose
complexity is at least that of `S`. -/
theorem false_of_surfaceComplexity_le_component (hor : IsOrientableManifold 3 M) {g b : ℕ}
    (hSt : IsSurfaceOfType g b S) {T : Set M} (hT : IsSmoothTwoSidedSurface T)
    (hTb : ∀ x ∈ T, (connectedComponentIn T x ∩ manifoldBoundary 3 M).Nonempty)
    {x : M} (hx : x ∈ T)
    (hle : surfaceComplexity S ≤ surfaceComplexity (connectedComponentIn T x))
    (hχ : HasEulerChar T (surfaceEulerChar g b))
    (hcomp : ∀ x ∈ T, ∀ g' b' : ℕ,
      IsSurfaceOfType g' b' (connectedComponentIn T x) → 3 ≤ 2 * g' + b')
    (hrim : IsConnected T → ∀ g' b' : ℕ, IsSurfaceOfType g' b' T → b < b') : False := by
  classical
  obtain ⟨g₀, b₀, -, ht₀, hχ₀⟩ := exists_isSurfaceOfType hor (hT.component x)
    (isConnected_connectedComponentIn_iff.2 hx) (hTb x hx)
  rw [surfaceComplexity_eq hSt, surfaceComplexity_eq ht₀, Prod.Lex.le_iff] at hle
  simp only [ofLex_toLex] at hle
  -- the components and their characteristics
  have hk : ∀ y : T, connectedComponentIn T y = Subtype.val '' connectedComponent y := fun y =>
    connectedComponentIn_eq_image y.2
  have hfin : (range (connectedComponent : T → Set T)).Finite :=
    Set.Finite.of_finite_image (hT.finite_components.subset (by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, y.2, hk y⟩)) Subtype.val_injective.image_injective.injOn
  let φ : ∀ y : T, connectedComponentIn T y ≃ₜ connectedComponent y := fun y =>
    (Homeomorph.setCongr (hk y)).trans (IsEmbedding.subtypeVal.homeomorphImage _).symm
  let w : Set T → ℤ := fun A => if h : ∃ χ, HasEulerChar A χ then h.choose else 0
  have hw : ∀ y : T, ∃ g' b' : ℕ, IsSurfaceOfType g' b' (connectedComponentIn T y) ∧
      HasEulerChar (connectedComponent y) (w (connectedComponent y)) ∧
      w (connectedComponent y) = surfaceEulerChar g' b' := fun y => by
    obtain ⟨g', b', -, ht, hχ'⟩ := exists_isSurfaceOfType hor (hT.component (y : M))
      (isConnected_connectedComponentIn_iff.2 y.2) (hTb y y.2)
    have h : ∃ χ, HasEulerChar (connectedComponent y) χ := ⟨_, hχ'.of_homeomorph (φ y)⟩
    have e : w (connectedComponent y) = h.choose := dif_pos h
    exact ⟨g', b', ht, e ▸ h.choose_spec,
      e.trans (h.choose_spec.unique (hχ'.of_homeomorph (φ y)))⟩
  have hsum := (hasEulerChar_of_components hfin w fun y => (hw y).choose_spec.choose_spec.2.1
    ).unique hχ
  set C : Set T := connectedComponent ⟨x, hx⟩ with hCdef
  have hCmem : C ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨_, rfl⟩
  have hwC : w C = surfaceEulerChar g₀ b₀ := by
    obtain ⟨g', b', ht, -, he⟩ := hw ⟨x, hx⟩
    obtain ⟨rfl, rfl⟩ := ht.unique ht₀
    exact he
  rw [← Finset.add_sum_erase _ _ hCmem, hwC] at hsum
  rcases (hfin.toFinset.erase C).eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty, add_zero] at hsum
    have hall : ∀ y : T, connectedComponent y = C := fun y => by
      by_contra hne
      exact Finset.notMem_empty _ (he ▸ Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 ⟨y, rfl⟩⟩)
    have hTC : connectedComponentIn T x = T :=
      (connectedComponentIn_subset _ _).antisymm fun y hy => by
        rw [hk ⟨x, hx⟩]
        exact ⟨⟨y, hy⟩, hCdef ▸ hall ⟨y, hy⟩ ▸ mem_connectedComponent, rfl⟩
    rw [hTC] at ht₀
    have hlt := hrim (hTC ▸ isConnected_connectedComponentIn_iff.2 hx) g₀ b₀ ht₀
    simp only [surfaceEulerChar] at hsum
    omega
  · have hneg : ∀ A ∈ hfin.toFinset.erase C, w A ≤ -1 := fun A hA => by
      obtain ⟨y, rfl⟩ := hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hA)
      obtain ⟨g', b', ht, -, he'⟩ := hw y
      have := hcomp y y.2 g' b' ht
      rw [he', surfaceEulerChar]
      omega
    have h1 := Finset.sum_le_sum hneg
    have h2 := he.card_pos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h1
    simp only [surfaceEulerChar] at hsum
    omega

/-- A cut surface of least complexity has no surgery to an injective surface with the same Euler
characteristic and a map with lift off it and none on the boundary, all components bounded and
neither discs nor annuli, with more boundary circles when it is connected. -/
theorem false_of_minimal_of_surgery (hor : IsOrientableManifold 3 M) {g b : ℕ}
    (hSt : IsSurfaceOfType g b S)
    (hmin : ∀ U : Set M, IsCutSurface U → surfaceComplexity S ≤ surfaceComplexity U) {T : Set M}
    (hT : IsSmoothTwoSidedSurface T) (hinj : Canon.IsPi1Injective T)
    (hTb : ∀ x ∈ T, (connectedComponentIn T x ∩ manifoldBoundary 3 M).Nonempty)
    (f : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ Tᶜ)
    (hθf : ∀ x ∉ T, Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x)
    (hχ : HasEulerChar T (surfaceEulerChar g b))
    (hcomp : ∀ x ∈ T, ∀ g' b' : ℕ,
      IsSurfaceOfType g' b' (connectedComponentIn T x) → 3 ≤ 2 * g' + b')
    (hrim : IsConnected T → ∀ g' b' : ℕ, IsSurfaceOfType g' b' T → b < b') : False := by
  obtain ⟨x, hx, hC⟩ := exists_component_isCutSurface hT hinj hTb f hθ hθf hno
  exact false_of_surfaceComplexity_le_component hor hSt hT hTb hx (hmin _ hC) hχ hcomp hrim

end NormalSurfaces.Haken.Hierarchy

end
