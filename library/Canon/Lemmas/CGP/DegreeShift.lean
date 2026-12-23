/-
Changing the class of a decorated cobordism by the coboundary of a function on the components
of its outgoing end.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass

/-!
# The degree shift of a decorated cobordism

Let `M` be a decorated cobordism from `S` to `S'` and let `φ` be a function on the components of
`S'` with values in `ℂ / 2ℤ`, a class of `H⁰(S'; ℂ / 2ℤ)`.  The function on the complement of
the graph of `M` which takes the value `φ i` at the points of the `i`-th component of the
outgoing end and `0` elsewhere has a coboundary class, relative to the base points of the two
ends.  This class vanishes on loops, restricts to zero on the two ends, and takes the value
`φ i` on every path from a base point of the incoming end to the `i`-th base point of the
outgoing end.  Adding it to the class of `M` gives a decorated cobordism, the degree shift of
`M`; for an identity cylinder it is the degree cylinder of `φ`.

## Main definitions and results

* `CGP.DecoratedSurface.componentIndex`: the index of the component of a point.
* `CGP.DecoratedCobordism.addClass`: a decorated cobordism with its class changed by a class
  which vanishes on loops and on the two ends.
* `CGP.DecoratedCobordism.shiftClass`, `CGP.DecoratedCobordism.degreeShift`: the coboundary
  class of a function on the components of the outgoing end, and the decorated cobordism with
  its class changed by it.
* `CGP.DecoratedCobordism.evalLoop_shiftClass`, `CGP.DecoratedCobordism.evalPath_shiftClass`:
  the values of the class.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

namespace DecoratedSurface

/-- The index of the connected component of a point of a decorated surface: the index of the
base point of its component. -/
def componentIndex (S : DecoratedSurface r) (x : S.surface.carrier) : Fin S.numComponentsB :=
  (S.existsUnique_base x).exists.choose

/-- The base point of the component of a point lies in the component of the point. -/
theorem base_componentIndex_mem (S : DecoratedSurface r) (x : S.surface.carrier) :
    S.base (S.componentIndex x) ∈ connectedComponent x :=
  (S.existsUnique_base x).exists.choose_spec

/-- The index of a component is determined by its base point. -/
theorem componentIndex_eq (S : DecoratedSurface r) {x : S.surface.carrier}
    {i : Fin S.numComponentsB} (hi : S.base i ∈ connectedComponent x) : S.componentIndex x = i :=
  (S.existsUnique_base x).unique (S.base_componentIndex_mem x) hi

/-- The `i`-th base point lies in the `i`-th component. -/
theorem componentIndex_base (S : DecoratedSurface r) (i : Fin S.numComponentsB) :
    S.componentIndex (S.base i) = i :=
  S.componentIndex_eq mem_connectedComponent

/-- Two points joined by a path lie in the same component. -/
theorem componentIndex_eq_of_joined (S : DecoratedSurface r) {x y : S.surface.carrier}
    (h : Joined x y) : S.componentIndex x = S.componentIndex y := by
  have hy : y ∈ connectedComponent x :=
    pathComponent_subset_component x (mem_pathComponent_iff.2 h)
  refine S.componentIndex_eq ?_
  rw [connectedComponent_eq hy]
  exact S.base_componentIndex_mem y

/-- Two base points of a decorated surface which are joined by a path of base points, in the
complement of the marked points, are equal: the base points form a finite set. -/
theorem eq_of_joined_base (S : DecoratedSurface r)
    (x y : (Subtype.val ⁻¹' range S.base : Set ↥(MarkedPoint.pt '' S.marks)ᶜ))
    (h : Joined x y) : x = y := by
  have hfin : (Subtype.val ⁻¹' range S.base : Set ↥(MarkedPoint.pt '' S.marks)ᶜ).Finite :=
    (finite_range S.base).preimage Subtype.val_injective.injOn
  have : Finite (Subtype.val ⁻¹' range S.base : Set ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
    finite_coe_iff.2 hfin
  exact eq_of_joined_of_totallyDisconnectedSpace x y h

end DecoratedSurface

variable [NeZero r] {S S' : DecoratedSurface r}

/-- Two base points of the ends of a bordism which are joined by a path of base points, in the
complement of a graph, are equal: the base points form a finite set. -/
theorem CobordismGraph.eq_of_joined_basePoints {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (x y : T.basePoints) (h : Joined x y) : x = y := by
  have hfin : T.basePoints.Finite :=
    (((finite_range S.base).image _).union ((finite_range S'.base).image _)).preimage
      Subtype.val_injective.injOn
  have : Finite T.basePoints := finite_coe_iff.2 hfin
  exact eq_of_joined_of_totallyDisconnectedSpace x y h

namespace DecoratedCobordism

/-- The decorated cobordism `M` with its class changed by a class `e` of the complement of its
graph, relative to the base points, which takes the value `0` on every loop and whose
restrictions to the two ends are zero.  The manifold, the graph and the weight are those of
`M`; the colours are still compatible with the new class, and the components are still
admissible, since the two classes have the same values on loops. -/
def addClass (M : DecoratedCobordism S S')
    (e : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (h_in : ∀ (ι : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(M.graph.support)ᶜ))
      (hι : MapsTo ι (Subtype.val ⁻¹' range S.base) M.graph.basePoints),
      (∀ x, (ι x : M.toBordismB.carrier) = M.toBordismB.inEnd x) →
        relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι e = 0)
    (h_out : ∀ (ι : C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥(M.graph.support)ᶜ))
      (hι : MapsTo ι (Subtype.val ⁻¹' range S'.base) M.graph.basePoints),
      (∀ x, (ι x : M.toBordismB.carrier) = M.toBordismB.outEnd x) →
        relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι e = 0)
    (h_loop : ∀ (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ e = 0) :
    DecoratedCobordism S S' where
  toBordismB := M.toBordismB
  graph := M.graph
  cohomologyClass := M.cohomologyClass + e
  restrict_in := by
    obtain ⟨ι, hι, hιf, hc⟩ := M.restrict_in
    exact ⟨ι, hι, hιf, by rw [map_add, hc, h_in ι hι hιf, add_zero]⟩
  restrict_out := by
    obtain ⟨ι, hι, hιf, hc⟩ := M.restrict_out
    exact ⟨ι, hι, hιf, by rw [map_add, hc, h_out ι hι hιf, add_zero]⟩
  compatible := fun ρ => by
    obtain ⟨h, p, u, v, y, γ, hd, hnhd, hγ, hdeg⟩ := M.compatible ρ
    exact ⟨h, p, u, v, y, γ, hd, hnhd, hγ, by rwa [map_add, h_loop, add_zero]⟩
  weight := M.weight
  admissible := fun x hx => by
    rcases M.admissible x hx with ⟨y, γ, hy, hn⟩ | h
    · exact Or.inl ⟨y, γ, hy, fun n => by rw [map_add, h_loop, add_zero]; exact hn n⟩
    · exact Or.inr h

variable (M : DecoratedCobordism S S')
  (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The function on the complement of the graph of `M` which takes the value `φ i` at the
points of the `i`-th component of the outgoing end, and the value `0` at the other points. -/
def outFunction (x : ↥(M.graph.support)ᶜ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  open Classical in
  if h : ∃ y, M.toBordismB.outEnd y = (x : M.toBordismB.carrier) then
    φ (S'.componentIndex h.choose) else 0

/-- The value of the function at a point of the outgoing end. -/
theorem outFunction_outEnd {x : ↥(M.graph.support)ᶜ} {y : S'.surface.carrier}
    (h : M.toBordismB.outEnd y = (x : M.toBordismB.carrier)) :
    M.outFunction φ x = φ (S'.componentIndex y) := by
  have hex : ∃ y, M.toBordismB.outEnd y = (x : M.toBordismB.carrier) := ⟨y, h⟩
  have hy : hex.choose = y := by
    have h1 : M.toBordismB.outEnd hex.choose = M.toBordismB.outEnd y := hex.choose_spec.trans h.symm
    exact (Prod.ext_iff.1 (M.toBordismB.injective_outCollar h1)).2
  rw [outFunction, dif_pos hex, hy]

/-- The function vanishes at the points of the incoming end. -/
theorem outFunction_inEnd {x : ↥(M.graph.support)ᶜ} {y : S.surface.carrier}
    (h : M.toBordismB.inEnd y = (x : M.toBordismB.carrier)) : M.outFunction φ x = 0 := by
  rw [outFunction, dif_neg]
  rintro ⟨y', hy'⟩
  exact Set.disjoint_left.1 M.toBordismB.disjoint_range ⟨_, h⟩ ⟨_, hy'⟩

/-- The value of the function at a point which is not on the outgoing end. -/
theorem outFunction_of_not_exists {x : ↥(M.graph.support)ᶜ}
    (h : ¬ ∃ y, M.toBordismB.outEnd y = (x : M.toBordismB.carrier)) : M.outFunction φ x = 0 := by
  rw [outFunction, dif_neg h]

/-- The class `δ φ` of the complement of the graph of `M`, relative to the base points of the
two ends: the coboundary class of the function which is `φ` on the outgoing end and `0`
elsewhere. -/
def shiftClass : relativeCohomology ℤ ↥(M.graph.support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M.graph.basePoints 1 :=
  relativeCohomology.coboundaryClass ℤ M.graph.eq_of_joined_basePoints (M.outFunction φ)

/-- The class `δ φ` of the zero function is zero. -/
theorem shiftClass_zero : M.shiftClass 0 = 0 := by
  refine relativeCohomology.coboundaryClass_eq_zero ℤ _ fun x y _ => ?_
  have h0 : ∀ z, M.outFunction 0 z = 0 := by
    intro z
    rw [outFunction]
    split_ifs <;> rfl
  rw [h0, h0]

/-- The class `δ φ` takes the value `0` on every loop. -/
theorem evalLoop_shiftClass {y : ↥(M.graph.support)ᶜ} (γ : Path y y) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ (M.shiftClass φ) =
      0 :=
  relativeCohomology.evalLoop_coboundaryClass ℤ _ _ γ

/-- The class `δ φ` takes the value `φ i` on every path from a base point of the incoming end
to the `i`-th base point of the outgoing end. -/
theorem evalPath_shiftClass {y₀ y₁ : ↥(M.graph.support)ᶜ} (h₀ : y₀ ∈ M.graph.basePoints)
    (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁) {x : S.surface.carrier}
    (hx : M.toBordismB.inEnd x = (y₀ : M.toBordismB.carrier)) {i : Fin S'.numComponentsB}
    (hi : M.toBordismB.outEnd (S'.base i) = (y₁ : M.toBordismB.carrier)) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      (M.shiftClass φ) = φ i := by
  rw [shiftClass, relativeCohomology.evalPath_coboundaryClass, M.outFunction_outEnd φ hi,
    M.outFunction_inEnd φ hx, sub_zero, S'.componentIndex_base]

/-- The restriction of the class `δ φ` to the incoming end is zero. -/
theorem map_shiftClass_inEnd (ι : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(M.graph.support)ᶜ))
    (hι : MapsTo ι (Subtype.val ⁻¹' range S.base) M.graph.basePoints)
    (h : ∀ x, (ι x : M.toBordismB.carrier) = M.toBordismB.inEnd x) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι (M.shiftClass φ) =
      0 := by
  rw [shiftClass, relativeCohomology.map_coboundaryClass ℤ S.eq_of_joined_base]
  refine relativeCohomology.coboundaryClass_eq_zero ℤ _ fun x y _ => ?_
  rw [Function.comp_apply, Function.comp_apply, M.outFunction_inEnd φ (h x).symm,
    M.outFunction_inEnd φ (h y).symm]

/-- The restriction of the class `δ φ` to the outgoing end is zero: there it is the coboundary
of a function which is constant on the components. -/
theorem map_shiftClass_outEnd (ι : C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥(M.graph.support)ᶜ))
    (hι : MapsTo ι (Subtype.val ⁻¹' range S'.base) M.graph.basePoints)
    (h : ∀ x, (ι x : M.toBordismB.carrier) = M.toBordismB.outEnd x) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι (M.shiftClass φ) =
      0 := by
  rw [shiftClass, relativeCohomology.map_coboundaryClass ℤ S'.eq_of_joined_base]
  refine relativeCohomology.coboundaryClass_eq_zero ℤ _ fun x y hxy => ?_
  rw [Function.comp_apply, Function.comp_apply, M.outFunction_outEnd φ (h x).symm,
    M.outFunction_outEnd φ (h y).symm,
    S'.componentIndex_eq_of_joined (hxy.map continuous_subtype_val)]

/-- The **degree shift** of the decorated cobordism `M` by the function `φ` on the components
of its outgoing end: the decorated cobordism with the manifold, the graph and the weight of
`M`, and with the class of `M` plus the class `δ φ`. -/
def degreeShift : DecoratedCobordism S S' :=
  M.addClass (M.shiftClass φ) (M.map_shiftClass_inEnd φ) (M.map_shiftClass_outEnd φ)
    fun _ γ => M.evalLoop_shiftClass φ γ

end DecoratedCobordism

end CGP
