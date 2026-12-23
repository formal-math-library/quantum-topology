/-
Curves in the closures of sutured manifolds.
-/
import Mathlib.Geometry.Manifold.ContMDiffMap
import Canon.Sutured.Closure

/-!
# Curves in the closures of sutured manifolds

Instanton homology needs a bundle of odd degree on some surface.  It is given by a closed curve dual
to it, which meets the surface transversely in an odd number of points.  In a closure of a sutured
manifold the surface is that of the closure, and the circle through a base point of the auxiliary
surface is such a curve.

## Main definitions

* `InstantonFloer.Admissible.IsTransverseCurve θ w`: closed curves transverse to a fibre.
* `InstantonFloer.Admissible.MeetsOddly R w`: closed curves that meet a surface an odd number of
  times.
* `InstantonFloer.Admissible.IsOddCurve C w`: the curves allowed for a closure.
* `InstantonFloer.Admissible.IsStandardCurve C w`: the standard curves of a closure.
-/

open scoped Manifold ContDiff
open Set Module Topology

noncomputable section

namespace InstantonFloer.Admissible

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold I Y] {oY : Manifold.Orientation I Y}

variable (I) in
/-- The set `w` is a closed curve, a union of finitely many disjoint smoothly embedded circles,
which is transverse to the fibre over `1` of the circle-valued map `θ`.

See more: kronheimer-mrowka-knots-sutures-excision p.44 ; standard
Convention: the curve need not be connected and has no orientation, as only the class of its dual line bundle modulo two enters. -/
def IsTransverseCurve (θ : Y → ℂ) (w : Set Y) : Prop :=
  ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; I, Y⟯), (∀ k, IsEmbedding (c k)) ∧
    (Pairwise fun k l => Disjoint (range (c k)) (range (c l))) ∧ w = ⋃ k, range (c k) ∧
    ∀ k (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) ≠ 0 ∧
      (θ (c k (Circle.exp t)) = 1 → Manifold.angularForm I θ (c k (Circle.exp t))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ)) ≠ 0)

/-- The set `w` is a closed curve that meets the surface `R` transversely in an odd number of
points, so that a line bundle dual to it has odd degree on the surface. -/
def MeetsOddly (R : FibreSurface I Y) (w : Set Y) : Prop :=
  IsTransverseCurve I R.map w ∧ Odd (w ∩ R.carrier).ncard

/-- The set `w` may be used for the closure `C`: it is a closed curve that meets the surface of
the closure transversely in an odd number of points, so that a line bundle dual to it has odd
degree on the surface.

See more: kronheimer-mrowka-knots-sutures-excision p.41 ; standard
Convention: any such curve, of which the circle through the base point of the auxiliary surface is one. -/
def IsOddCurve (C : γ.Closure oY) (w : Set Y) : Prop :=
  IsTransverseCurve I C.dual w ∧ Odd (w ∩ C.surface).ncard

/-- The set `w` is a standard curve of the closure `C`: the circle through an interior base point
`t₀` of the auxiliary surface.  The identification fixes `t₀`, so `[-1, 1] × {t₀}` maps onto a
closed curve, which is smooth and crosses the surface transversely.

See more: kronheimer-mrowka-knots-sutures-excision p.44
Convention: the base point is off the boundary of `T`; that its circle is smooth and transverse is a condition on the maps of the closure, which are only topological on the product piece. -/
def IsStandardCurve (C : γ.Closure oY) (w : Set Y) : Prop :=
  IsTransverseCurve I C.dual w ∧
    ∃ t₀ ∉ TopManifold.boundary 2 C.T,
      C.inclT (⟨1, by norm_num⟩, t₀) = C.inclT (⟨-1, by norm_num⟩, t₀) ∧
        w = C.inclT '' {p | p.2 = t₀}

variable {C : γ.Closure oY} {w : Set Y}

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- A curve that may be used for a closure meets its surface oddly. -/
theorem IsOddCurve.meetsOddly (h : IsOddCurve C w) : MeetsOddly C.fibreSurface w :=
  ⟨h.1, C.carrier_fibreSurface ▸ h.2⟩

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- A curve that meets the surface of a closure oddly may be used for it. -/
theorem MeetsOddly.isOddCurve (h : MeetsOddly C.fibreSurface w) : IsOddCurve C w :=
  ⟨h.1, C.carrier_fibreSurface ▸ h.2⟩

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- A standard curve crosses the surface of the closure in one point, the image of the top of its
segment. -/
theorem IsStandardCurve.exists_inter_surface (h : IsStandardCurve C w) :
    ∃ t₀, w ∩ C.surface = {C.inclT (⟨1, by norm_num⟩, t₀)} := by
  obtain ⟨-, t₀, ht₀, hends, rfl⟩ := h
  have off : ∀ i z, t₀ ≠ C.edge i z := fun i z e =>
    ht₀ (C.boundary_eq ▸ mem_iUnion.2 ⟨i, z, e.symm⟩)
  refine ⟨t₀, subset_antisymm ?_ (singleton_subset_iff.2
    ⟨⟨(_, t₀), rfl, rfl⟩, Or.inr ⟨(⟨1, by norm_num⟩, t₀), rfl, rfl⟩⟩)⟩
  rintro _ ⟨⟨⟨t, u⟩, rfl, rfl⟩, hs⟩
  rw [mem_singleton_iff]
  by_cases hb : (t : ℝ) = -1
  · rw [show t = ⟨-1, by norm_num⟩ from Subtype.ext hb, hends]
  rcases hs with ⟨x, hx, e⟩ | ⟨⟨t', u'⟩, ht', e⟩
  · obtain ⟨i, z, hu, -⟩ :=
      C.meet_plus x (disjoint_left.1 γ.disjoint_rPlus_rMinus hx) t hb u e
    exact absurd hu (off i z)
  · have h1 : (t' : ℝ) = 1 := ht'
    have := C.injOn_inclT_plus (x₁ := (t', u')) (x₂ := (t, u))
      (show (t' : ℝ) ≠ -1 by rw [h1]; norm_num) hb e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    rw [show t' = ⟨1, by norm_num⟩ from Subtype.ext h1]

/-- A standard curve may be used for the closure. -/
theorem IsStandardCurve.isOddCurve (h : IsStandardCurve C w) : IsOddCurve C w :=
  ⟨h.1, by
    obtain ⟨t₀, e⟩ := h.exists_inter_surface
    rw [e, ncard_singleton]
    exact odd_one⟩

end InstantonFloer.Admissible
