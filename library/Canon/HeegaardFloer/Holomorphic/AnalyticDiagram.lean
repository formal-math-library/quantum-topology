/-
Pointed Heegaard diagrams of a three-manifold with the analytic data of Heegaard Floer homology.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold.Orientation
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Heegaard diagrams with analytic data, and total Floer groups

A closed oriented three-manifold has its Heegaard Floer groups computed from a pointed Heegaard
diagram, a complex structure on the Heegaard surface, the data of nearly symmetric almost complex
structures and a generic path of them.  All but the path are collected here in one structure.

## Main definitions

* `HeegaardFloer.AnalyticDiagram o`: a pointed Heegaard diagram of the oriented manifold `(M, o)`
  with a generic complex structure and data for nearly symmetric almost complex structures.
* `HeegaardFloer.AnalyticDiagram.HoldsForGenericPath D P`: the property `P` holds for a generic
  path of almost complex structures near the complex structure of the symmetric product.
* `HeegaardFloer.IsTotalHatHomology o V`, `HeegaardFloer.IsTotalPlusHomology o V`: `V` is the sum
  over all `Spin^c` structures of the hat, respectively plus, homology of `(M, o)` over the field
  with two elements.
-/

open scoped Manifold ContDiff Polynomial

namespace HeegaardFloer

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A *pointed Heegaard diagram* `(Σ, α, β, z)` *of the oriented three-manifold* `(M, o)` *with
analytic data*: a Riemann surface embedded in `M` as the surface of a splitting of genus `genus`,
oriented as the boundary of the lower piece; `genus` lower and `genus` upper circles in general
position and the basepoint; no non-constant holomorphic sphere in `Sym^g(Σ)` (two entire maps
agreeing under `z ↦ 1/z`) passes through `T_α ∩ T_β`; and data `(j, η, V)` for nearly symmetric
almost complex structures, with a marked point in every region, the basepoint among them, so that
`{z} × Sym^{g-1}(Σ)` lies in `V`, and the closure of `V` off the two tori.  By
`exists_isNearlySymmetric` the set `V` is open and contains the diagonal and `{w} × Sym^{g-1}(Σ)`
for every marked point `w`, and the nearly symmetric structures are `Sym^g(j)` on `V`.

The later choices are arguments of what depends on them: the `Spin^c` structure as its set of
generators (`homology`), admissibility (`IsAdmissible`, `IsAdmissibleFor`) and the path `J`,
generic by `HoldsForGenericPath`.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.19 ; ozsvath-szabo-holomorphic-disks p.40
Convention: any b₁ (p.40); data omit paths (`HoldsForGenericPath`), orientation systems (none over F₂); Spin^c classes are generator sets; `exists J`: only that (η,V) fits Def 3.1 (then Sym^g(j) does); surface embedded, universe 0, genus 0 allowed; closure of V, not just V, misses tori, else, as we formalise it in Lean, Thm 3.4 fails. -/
structure AnalyticDiagram (o : Manifold.Orientation (𝓡 3) M) where
  /-- The genus of the splitting, the number of circles of each kind. -/
  genus : ℕ
  /-- The handlebody of the lower circles. -/
  lowerBody : Set M
  /-- The handlebody of the upper circles. -/
  upperBody : Set M
  /-- The Heegaard surface as a Riemann surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [riemannSurface : RiemannSurface Surface]
  [nonemptySurface : Nonempty Surface]
  /-- The inclusion of the surface in the manifold. -/
  inclusion : Surface → M
  /-- The lower circles on the surface. -/
  lower : Fin (genus + 1 - 1) → Circle → Surface
  /-- The upper circles on the surface. -/
  upper : Fin (genus + 1 - 1) → Circle → Surface
  /-- The basepoint. -/
  basepoint : Surface
  /-- The data form a pointed Heegaard diagram in general position with a complex structure. -/
  isDiagram : IsComplexHeegaardDiagram o genus 1 lowerBody upperBody
    (fun i => inclusion ∘ lower i) (fun i => inclusion ∘ upper i)
    (fun _ => inclusion basepoint) inclusion
  /-- No non-constant holomorphic sphere passes through a generator. -/
  sphere_eq_const : ∀ u v : ℂ → SymmetricProductSpace Surface (genus + 1 - 1),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (genus + 1 - 1) → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (genus + 1 - 1) → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (Set.range ∘ lower) ∩ torus (Set.range ∘ upper) → ∀ z, u z = u 0
  /-- The marked points of the triple. -/
  marked : Set Surface
  /-- The open set of the triple. -/
  nearDiagonal : Set (SymmetricProductSpace Surface (genus + 1 - 1))
  /-- The Hermitian metric of the Kähler form of the triple. -/
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : Surface => TangentSpace 𝓘(ℝ, ℂ) p
  /-- The triple has nearly symmetric almost complex structures. -/
  exists_isNearlySymmetric : ∃ J, IsNearlySymmetric (Set.range ∘ lower) (Set.range ∘ upper)
    marked nearDiagonal metric J
  /-- Every region contains a marked point. -/
  meetsEveryRegion : MeetsEveryRegion (Set.range ∘ lower) (Set.range ∘ upper) marked
  /-- The basepoint is one of the marked points. -/
  basepoint_mem_marked : basepoint ∈ marked := by simp
  /-- The closure of the open set of the triple misses the two tori. -/
  disjoint_closure : Disjoint (closure nearDiagonal)
    (torus (Set.range ∘ lower) ∪ torus (Set.range ∘ upper)) := by simp

namespace AnalyticDiagram

variable {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

instance : TopologicalSpace D.Surface := D.topology

instance : ChartedSpace ℂ D.Surface := D.chartedSpace

instance : RiemannSurface D.Surface := D.riemannSurface

instance : Nonempty D.Surface := D.nonemptySurface

/-- The symmetric product of the Heegaard surface that carries the Floer theory of the diagram. -/
abbrev SymProduct : Type :=
  SymmetricProductSpace D.Surface (D.genus + 1 - 1)

/-- The families of endomorphisms of the tangent spaces of the symmetric product of the diagram,
indexed by a real parameter. -/
abbrev StructurePath : Type :=
  ℝ → ∀ x : D.SymProduct, TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x

/-- The generators of the diagram: the points of `T_α ∩ T_β`. -/
abbrev Generator : Type :=
  ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))

/-- The property `P` holds for a generic path of nearly symmetric almost complex structures of the
diagram in a neighbourhood of the complex structure: there is an open set of structures that
contains `Sym^g(j)` in whose nearly symmetric paths `P` holds on a dense countable intersection
of open sets.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.20
Convention: the neighbourhood of the complex structure, the source's open set `U`, may be as small as needed, and generic means a dense countable intersection of open sets in the `C^∞` topology. -/
def HoldsForGenericPath (P : D.StructurePath → Prop) : Prop :=
  ∃ U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
    IsOpen U ∧ complexStructure D.SymProduct ∈ U ∧
      HeegaardFloer.HoldsForGenericPath.model SymmetricProductSpace.mk D.nearDiagonal D.metric
        ({F | IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked
          D.nearDiagonal D.metric F} ∩ U) P

/-- The diagram is admissible: every non-zero periodic domain has a positive and a negative
multiplicity, that is, the diagram is weakly admissible for every `Spin^c` structure. -/
def IsAdmissible : Prop :=
  Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ D.lower i)
    (fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint}

/-- The *Heegaard Floer homology* `HF^f(H)` *of the diagram with analytic data* `H` over the field
with two elements: the homology of flavour `f` of its circles and basepoint on its Riemann
surface, for the path `J` of almost complex structures and the generators in the set `G`.

See more: ozsvath-szabo-holomorphic-disks p.36 ; ozsvath-szabo-holomorphic-disks p.40
Convention: s enters only through G: the group of s is the value at the generators x with s_z(x) = s (`AnalyticDiagram.spinGenerators s`), all generators give the sum over s. Over F₂, any path and set, defaults as `HeegaardFloer.floerHomology`; the source's group for a generic path and admissible diagram. -/
noncomputable def homology (J : D.StructurePath) (f : Flavour) (G : Set D.Generator) :
    ModuleCat (ZMod 2)[X] :=
  floerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J f G

end AnalyticDiagram

/-- The vector space `V` is the *total hat Heegaard Floer homology* `ĤF(M)` of the oriented
three-manifold `(M, o)` over the field with two elements, the direct sum of `ĤF(M, s)` over all
`Spin^c` structures `s`: `V` is isomorphic to the homology of the hat complex, on all generators,
of a pointed Heegaard diagram of `(M, o)` that is admissible for every `Spin^c` structure, for a
generic path of almost complex structures.

See more: ozsvath-szabo-holomorphic-disks p.36 ; ozsvath-szabo-holomorphic-disks p.38
Convention: over F₂ (p.36 allows ℤ/2), so without orientation systems; a relation between manifold and ungraded vector space: some admissible diagram with analytic data computes V for a generic path; that all do is the invariance theorem, which the definition does not use. -/
def IsTotalHatHomology (o : Manifold.Orientation (𝓡 3) M) (V : ModuleCat (ZMod 2)) : Prop :=
  ∃ D : AnalyticDiagram o, D.IsAdmissible ∧ D.HoldsForGenericPath fun J =>
    Nonempty (hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) J ≃ₗ[ZMod 2] V)

/-- The module `V` over `F₂[U]` is the *total plus Heegaard Floer homology* `HF⁺(M)` of the
oriented three-manifold `(M, o)` over the field with two elements, the direct sum of `HF⁺(M, s)`
over all `Spin^c` structures `s`: `V` is isomorphic to the homology of `CF⁺`, on all generators,
of a pointed Heegaard diagram of `(M, o)` that is admissible for every `Spin^c` structure, for a
generic path of almost complex structures.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.38
Convention: over F₂[U] (p.36 allows ℤ/2), so without orientation systems; a relation between manifold and ungraded module: some admissible diagram with analytic data computes V for a generic path; that all do is the invariance theorem, which the definition does not use. -/
def IsTotalPlusHomology (o : Manifold.Orientation (𝓡 3) M) (V : ModuleCat (ZMod 2)[X]) : Prop :=
  ∃ D : AnalyticDiagram o, D.IsAdmissible ∧ D.HoldsForGenericPath fun J =>
    Nonempty (D.homology J .plus Set.univ ≃ₗ[(ZMod 2)[X]] V)

end HeegaardFloer
