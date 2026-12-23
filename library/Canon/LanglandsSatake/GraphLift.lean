import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.LanglandsSatake.GraphComposition
import Canon.LanglandsSatake.SupportedSections
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The lift of D-modules to graphs of loops

Over the part of level `b - a` of the affine Grassmannian the locus of loop graphs in the graph
ambient of levels `a`, `b` is a torsor under the jets of order `2a`.  A D-module `M` on the
window of level `b` gives on the graph ambient the cohomology of `RΓ_E q^! M` in degree
`-d(a)`, `d(a) = 2a dim G` being the dimension of these jets, `q` the lattice of a graph and `E`
the locus: for `M` of the Satake category this is the pullback of `M` to the torsor.

## Main definitions

* `LanglandsSatake.jetsDimension`: the dimension of the jets of a given order.
* `LanglandsSatake.graphLocus`: the locus of loop graphs for free levels.
* `LanglandsSatake.graphLift`: the functor `M ↦ H^{-d(a)} RΓ_E q^! M`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

variable (k H) in
/-- The dimension of the jets of order `m` of the smooth group `Spec H`: `m` times the rank of
its module of differentials. -/
def jetsDimension (m : ℕ) : ℕ :=
  m * Module.finrank H (Ω[H⁄k])

/-- The locus of the graphs, from the window of level `a` to that of level `b`, of the loops of
level `b - a`; empty for `b < a`. -/
def graphLocus (a b : ℕ) : TopologicalSpace.Closeds (graphAmbient ρ a b).left :=
  if h : a ≤ b then
    Nat.add_sub_cancel' h ▸
      (⟨loopGraphLocus ρ a (b - a), isClosed_loopGraphLocus ρ a (b - a)⟩ :
        TopologicalSpace.Closeds (graphAmbient ρ a (a + (b - a))).left)
  else ⊥

/-- The locus of the graphs from `a` to `a + N` is that of the loops of level `N`. -/
theorem coe_graphLocus (a N : ℕ) : (graphLocus ρ a (a + N) : Set _) = loopGraphLocus ρ a N := by
  have key : ∀ (M : ℕ) (h : a + M = a + N),
      ((h ▸ (⟨loopGraphLocus ρ a M, isClosed_loopGraphLocus ρ a M⟩ :
        TopologicalSpace.Closeds (graphAmbient ρ a (a + M)).left)) :
          TopologicalSpace.Closeds (graphAmbient ρ a (a + N)).left) =
        ⟨loopGraphLocus ρ a N, isClosed_loopGraphLocus ρ a N⟩ := by
    intro M h
    obtain rfl : M = N := Nat.add_left_cancel h
    rfl
  rw [graphLocus, dif_pos (Nat.le_add_right a N), key]
  rfl

/-- The Grassmannians of a finite set of coordinates, together, are quasi-compact. -/
theorem quasiCompact_latticeFactor (ι : Type u) [Fintype ι] :
    QuasiCompact (latticeFactor k ι).hom :=
  have : IsProper (latticeFactor k ι).hom :=
    isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase k ι d
  inferInstance

/-- The graph ambient is quasi-compact. -/
theorem quasiCompact_graphAmbient (a b : ℕ) : QuasiCompact (graphAmbient ρ a b).hom := by
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact
  refine ObjectProperty.prop_product (P := MorphismProperty.overObj @QuasiCompact) fun j => ?_
  have : IsProper (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom :=
    isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase k _ d
  have := quasiCompact_latticeFactor (k := k) (ρ.Slots j a ⊕ ρ.Slots j b)
  have : IsLocallyNoetherian (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom
  exact inferInstanceAs (QuasiCompact ((graphOpens k (ρ.Slots j a) (ρ.Slots j b)).ι ≫
    (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom))

/-- The graph ambient is quasi-compact, as an instance. -/
instance instQuasiCompactGraphAmbient (a b : ℕ) : QuasiCompact (graphAmbient ρ a b).hom :=
  quasiCompact_graphAmbient ρ a b

/-- The pullback `p^* M` of a D-module `M` on the bounded part `Gr^(N)` of the affine Grassmannian,
`N = b - a`, to the torsor `p : E ⟶ Gr^(N)`, `E = LG^(N) / L_{2a}`, of the loops of level `N` modulo
the congruence subgroup of order `2a`. It is shifted by the dimension `d` of the fibres, the jets of
order `2a`, so that it is a module again, from which the twisted exterior products are formed. A
loop is given by the graph of its action from the window of level `a` to the window of level `b`, in
which `M` lives, and `p` by the lattice `q` of a graph. The functor of points records a graph, the
row span of its matrix, by the kernel, its annihilator, and images likewise by `relationImage`.

See more: ginzburg-perverse-loop-group p.30, ginzburg-perverse-loop-group p.31, zhu-intro-affine-grassmannians p.86
Convention: points are row spans, kernels their annihilators; modules on `E` lie on the smooth ambient, supported on `E`; `p^! M = p^* M⟦2d⟧` is `RΓ_E q^! M`, degree `-d` kept for all `M`. `E` is the closure of the graphs over `k`. Meant for `G` reductive, `k` alg. closed of char 0, `a ≤ b`; zero for `b < a`. -/
def graphLift (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)))
  DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback (graphLattice ρ a b) ⋙
    derivedSupportedSections (graphLocus ρ a b) (differentialOperatorSheaf (graphAmbient ρ a b)) ⋙
      DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))

end LanglandsSatake

end
