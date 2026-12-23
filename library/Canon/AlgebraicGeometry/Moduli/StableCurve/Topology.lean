/-
The topology of the Deligne–Mumford space of stable pointed curves.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# The topology of the Deligne–Mumford space

A stable curve is given by its normalisation, the pairs of branches at its nodes and its marked
points (`StableNodalCurve`).  A stable curve `D` is close to a stable curve `C` when there is a
deformation `D → C` which pinches some simple closed curves of `D` to nodes of `C`, is a
homeomorphism elsewhere, respects the marked points, and whose inverse is almost conformal on a
large compact set of smooth points of `C`.  These neighbourhoods give the topology of
`M̄_{g,n}`.

## Main definitions

* `StableNodalCurve.IsDeformationWithin C K ε D`: there is a deformation of `D` onto `C` whose
  inverse has dilatation at most `ε` on `K`.
* `StableNodalCurve.Moduli.topologicalSpace`: the topology of `M̄_{g,n}`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableNodalCurve

variable {g n : ℕ}

/-- The nodal curve of a stable curve: its normalisation with the two branches of every node
identified. -/
abbrev Glued (C : StableNodalCurve g n) : Type :=
  Quot fun x y : C.carrier => ∃ k, C.node k = (x, y)

/-- The projection of the normalisation onto the nodal curve. -/
def toGlued (C : StableNodalCurve g n) (x : C.carrier) : C.Glued :=
  Quot.mk _ x

/-- The branches of the nodes, as a subset of the normalisation. -/
def branchSet (C : StableNodalCurve g n) : Set C.carrier :=
  range (fun k => (C.node k).1) ∪ range (fun k => (C.node k).2)

/-- The nodes, as a subset of the nodal curve. -/
def nodeSet (C : StableNodalCurve g n) : Set C.Glued :=
  range fun k => C.toGlued (C.node k).1

/-- The stable curve `D` has a **deformation onto** the stable curve `C` whose inverse is
almost conformal, up to `ε`, on the set `K` of the normalisation of `C`.  That is: there is a
continuous surjection `f` of the nodal curves which sends the `i`-th marked point to the `i`-th
one and nodes to nodes, is injective over the smooth points of `C`, and over a node of `C` is
either a single node of `D` or a simple closed curve of smooth points of `D`, pinched by `f`;
and near `K` a `C¹` lift `h` of the inverse of `f` has at the points of `K` an invertible
derivative `L` with `|∂̄h| ≤ ε |∂h|`, where `2 ∂h = L(1) - i L(i)` and `2 ∂̄h = L(1) + i L(i)`. -/
def IsDeformationWithin (C : StableNodalCurve g n) (K : Set C.carrier) (ε : ℝ)
    (D : StableNodalCurve g n) : Prop :=
  ∃ f : C(D.Glued, C.Glued),
    Surjective f ∧ (∀ i, f (D.toGlued (D.mark i)) = C.toGlued (C.mark i)) ∧
    MapsTo f D.nodeSet C.nodeSet ∧ InjOn f (f ⁻¹' C.nodeSetᶜ) ∧
    (∀ p ∈ C.nodeSet, (∃ q ∈ D.nodeSet, f ⁻¹' {p} = {q}) ∨
      ∃ c : C(Circle, D.Glued), Injective c ∧ Disjoint (range c) D.nodeSet ∧
        f ⁻¹' {p} = range c) ∧
    ∃ (U : Set C.carrier) (h : C.carrier → D.carrier), IsOpen U ∧ K ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ (∀ x ∈ U, f (D.toGlued (h x)) = C.toGlued x) ∧
      ∀ x ∈ K, ∀ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x →
        Bijective L ∧ ‖L 1 + Complex.I * L Complex.I‖ ≤ ε * ‖L 1 - Complex.I * L Complex.I‖

/-- A larger set and a smaller bound give fewer deformations. -/
theorem IsDeformationWithin.mono {C D : StableNodalCurve g n} {K K' : Set C.carrier} {ε ε' : ℝ}
    (hK : K' ⊆ K) (hε : ε ≤ ε') (h : C.IsDeformationWithin K ε D) :
    C.IsDeformationWithin K' ε' D := by
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅, U, l, hU, hKU, hl, hfl, hL⟩ := h
  exact ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅, U, l, hU, hK.trans hKU, hl, hfl, fun x hx L hLx =>
    ⟨(hL x (hK hx) L hLx).1, (hL x (hK hx) L hLx).2.trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg _))⟩⟩

/-- The **topology of the Deligne–Mumford space** `M̄_{g,n}`, the space that classifies Lefschetz
fibrations with stable fibres: a set `S` of classes of stable curves is open exactly when, in every
such holomorphic fibration over a ball of `ℂ^d`, the points whose fibre has its class in `S` form
an open set (`StableMappingClass.Moduli.isOpen_iff_forall_lefschetzFibration`).  This is the
analytic topology of the coarse moduli space.  With it `M̄_{g,n}` is a compact Hausdorff space
(`StableMappingClass.Moduli.compactSpace_moduli`, `StableMappingClass.Moduli.t2Space`), in which the
smooth curves are open and dense (`StableMappingClass.Moduli.isOpen_smooth`,
`StableMappingClass.Moduli.dense_smooth`), and `M̄_{0,4}` is the Riemann sphere
(`ComplementaryLemmas.StableCurve.nonempty_homeomorph_onePoint`).

Convention: `M̄_{g,n}` is taken as the coarse space of the orbifold, the set of isomorphism classes of stable curves over `ℂ` with this conformal topology; for cohomology with complex coefficients it has the cohomology of the orbifold. 

The definition says the same with deformations: `S` is open when for each stable curve `C` with
class in `S` there are a compact set `K` of smooth points of `C` and an `ε > 0` such that `S`
contains the classes of all curves with a deformation onto `C` whose inverse has dilatation at most
`ε` on `K`.  So a sequence converges to `C` when curves are pinched to its nodes while the complex
structure away from them tends to that of `C`.

See more: teleman-five-lectures-tft p.5 ; teleman-five-lectures-tft p.6 -/
instance Moduli.topologicalSpace : TopologicalSpace (StableNodalCurve.Moduli g n) where
  IsOpen S := ∀ C : StableNodalCurve g n, Moduli.mk C ∈ S →
    ∃ K : Set C.carrier, IsCompact K ∧ Disjoint K C.branchSet ∧ ∃ ε > (0 : ℝ),
      ∀ D, C.IsDeformationWithin K ε D → Moduli.mk D ∈ S
  isOpen_univ C _ := ⟨∅, isCompact_empty, empty_disjoint _, 1, one_pos, fun _ _ => trivial⟩
  isOpen_inter S T hS hT C hC := by
    obtain ⟨K, hK, hKd, ε, hε, hKS⟩ := hS C hC.1
    obtain ⟨K', hK', hK'd, ε', hε', hKT⟩ := hT C hC.2
    exact ⟨K ∪ K', hK.union hK', disjoint_union_left.2 ⟨hKd, hK'd⟩, min ε ε', lt_min hε hε',
      fun D hD => ⟨hKS D (hD.mono subset_union_left (min_le_left _ _)),
        hKT D (hD.mono subset_union_right (min_le_right _ _))⟩⟩
  isOpen_sUnion 𝒮 h C hC := by
    obtain ⟨S, hS, hCS⟩ := hC
    obtain ⟨K, hK, hKd, ε, hε, hKS⟩ := h S hS C hCS
    exact ⟨K, hK, hKd, ε, hε, fun D hD => ⟨S, hS, hKS D hD⟩⟩

end StableNodalCurve
