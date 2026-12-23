import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.AlgebraicTopology.LocalCoefficients.Cellular
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

open Set Topology Filter CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

/-- `ζ₀ e^{isℓt}`: the arc of angle `ℓ` from `ζ₀`, with `∂Σ` (`s = 1`, increasing `arg z`) or
against it.
See more: Costello, TCFTs and Calabi–Yau categories, §1.2, unnumbered.
Catalogue: qt-def-riemann-surface-with-open-closed-boundary. -/
def circleArc (ζ₀ : Circle) (s ℓ t : ℝ) : Circle := ζ₀ * Circle.exp (s * ℓ * t)

/-- A compact open-closed surface presented by capping: a closed Riemann surface, coordinate discs
removed, closed boundaries the parametrised circles selected by `closed`, open boundaries arcs on
the others, linear in the angle. It is an auxiliary presentation for `CappedDBraneSurface`; the general
notion is `OpenClosedRiemannSurface`. -/
structure CappedOpenClosedSurface (cIn cOut oIn oOut : ℕ) where
  /-- The closed Riemann surface capping `Σ`. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [riemannSurface : RiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  /-- The number of boundary circles. -/
  holes : ℕ
  /-- The boundary circles: `Σ = coords.surface`. -/
  coords : BoundaryCoordinates carrier holes
  /-- The closed boundaries, incoming then outgoing. -/
  closed : Fin cIn ⊕ Fin cOut ↪ Fin holes
  /-- The circle carrying each open boundary. -/
  openHole : Fin oIn ⊕ Fin oOut → Fin holes
  /-- The start of each open boundary. -/
  openStart : Fin oIn ⊕ Fin oOut → Circle
  /-- The angle `ℓ ∈ (0, 2π)` of each open boundary. -/
  openLength : Fin oIn ⊕ Fin oOut → ℝ
  openLength_mem : ∀ o, openLength o ∈ Ioo 0 (2 * Real.pi)
  openHole_not_mem : ∀ o, openHole o ∉ range closed
  disjoint_open : Pairwise fun o o' => openHole o = openHole o' → ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ t' ∈ Icc (0 : ℝ) 1, circleArc (openStart o) (Sum.elim 1 (-1) o) (openLength o) t ≠
      circleArc (openStart o') (Sum.elim 1 (-1) o') (openLength o') t'
  standing : ∀ x : carrier, ∃ i, coords.point i ∈ connectedComponent x ∧
    (i ∈ range (closed ∘ Sum.inl) ∨ ∃ ζ, i ∉ range closed ∧ ∀ o, ∀ t ∈ Icc (0 : ℝ) 1,
      openHole o = i → circleArc (openStart o) (Sum.elim 1 (-1) o) (openLength o) t ≠ ζ)

namespace CappedOpenClosedSurface

variable {cIn cOut oIn oOut : ℕ} (S T : CappedOpenClosedSurface cIn cOut oIn oOut)

attribute [instance] topologicalSpace chartedSpace riemannSurface compactSpace

/-- The point at time `t` of open boundary `o` (`t ∈ [0, 1]`; outside it, the continuation). -/
def arcParam (o : Fin oIn ⊕ Fin oOut) (t : ℝ) : S.carrier :=
  S.coords.boundaryParam (S.openHole o)
    (circleArc (S.openStart o) (Sum.elim 1 (-1) o) (S.openLength o) t)

/-- The free boundary: points of non-closed boundary circles outside every open boundary. -/
def freeBoundary : Set S.carrier :=
  {x | ∃ i ζ, (i ∉ range S.closed ∧ ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, S.openHole o = i →
    circleArc (S.openStart o) (Sum.elim 1 (-1) o) (S.openLength o) t ≠ ζ) ∧
    x = S.coords.boundaryParam i ζ}

/-- `Φ : Σ ≅ Σ'`: homeomorphic, holomorphic inside off `D`, preserving closed and open
parametrisations. -/
def IsoVia (D : Set S.carrier) (Φ : S.carrier → T.carrier) : Prop :=
  ∃ Ψ : T.carrier → S.carrier, BijOn Φ S.coords.surface T.coords.surface ∧
    InvOn Ψ Φ S.coords.surface T.coords.surface ∧ ContinuousOn Φ S.coords.surface ∧
    ContinuousOn Ψ T.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior S.coords.surface \ D) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (interior T.coords.surface \ Φ '' D) ∧
    (∀ c ζ, Φ (S.coords.boundaryParam (S.closed c) ζ) = T.coords.boundaryParam (T.closed c) ζ) ∧
    ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, Φ (S.arcParam o t) = T.arcParam o t

/-- `H^j(Σ; K)`: the `K`-dual of singular homology `H_j(Σ; K)`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-determinant-line-of-a-surface-orientation-local-system-on-mo. -/
abbrev cohomology (K : Type) [Field K] (j : ℕ) : Type :=
  Module.Dual K (((singularHomologyFunctor (ModuleCat.{0} K) j).obj (ModuleCat.of K K)).obj
    (TopCat.of S.coords.surface))

end CappedOpenClosedSurface

/-- A genus-`g` Riemann surface with `n` distinct ordered marked points.
See more: Dijkgraaf, thesis, §3.3, p. 36, prose.
Catalogue: qt-def-moduli-space-m-g-n-of-riemann-surfaces-with-n-marked-points. -/
structure PointedRiemannSurface (g n : ℕ) where
  /-- The surface. -/
  surface : GenusRiemannSurface g
  /-- The marked points. -/
  mark : Fin n ↪ surface.carrier

/-- `M_{g,n}`: pointed surfaces up to biholomorphisms carrying each mark to the same-index mark.
See more: Dijkgraaf, thesis, §3.3, p. 36, prose.
Catalogue: qt-def-moduli-space-m-g-n-of-riemann-surfaces-with-n-marked-points. -/
def PointedRiemannSurface.Moduli (g n : ℕ) : Type 1 :=
  Quot fun S T : PointedRiemannSurface g n => ∃ e : RiemannSurface.Biholomorph S.surface.carrier
    T.surface.carrier, ∀ i, e.toEquiv (S.mark i) = T.mark i

/-- The class map: a pointed surface as a point of `M_{g,n}`.
See more: Dijkgraaf, thesis, §3.3, p. 36, prose.
Catalogue: qt-def-moduli-space-m-g-n-of-riemann-surfaces-with-n-marked-points. -/
def PointedRiemannSurface.Moduli.mk {g n : ℕ} (S : PointedRiemannSurface g n) :
    PointedRiemannSurface.Moduli g n :=
  Quot.mk _ S

/-- A morphism `I → J` of Segal's `M`: every boundary circle closed (parametrised), `I` incoming.
Parametrisations are the analytic ones of coordinate discs, narrower than smooth
parametrisations; `I`, `J` are `ℕ`. The type consists of capped open-closed surfaces with no open
boundary, subject to the requirement that `closed` is surjective. Costello, p. 3, describes
Segal's category of Riemann surfaces, whose morphisms this type models.
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-segal-s-category-of-riemann-surfaces. -/
abbrev SegalSurface (I J : ℕ) : Type 1 :=
  {S : CappedOpenClosedSurface I J 0 0 // Function.Surjective S.closed}

/-- The morphism set `M(I, J)`: Segal surfaces up to isomorphism.
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-segal-s-category-of-riemann-surfaces. -/
def SegalSurface.Moduli (I J : ℕ) : Type 1 :=
  Quot fun S T : SegalSurface I J => ∃ Φ, S.1.IsoVia T.1 ∅ Φ

/-- The class map: a Segal surface as a point of `M(I, J)`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-segal-s-category-of-riemann-surfaces. -/
def SegalSurface.Moduli.mk {I J : ℕ} (S : SegalSurface I J) : SegalSurface.Moduli I J :=
  Quot.mk _ S

/-- The composite `T ∘ S` as a space: `Σ_S ⊔ Σ_T` with outgoing `j` of `S` glued to incoming `j` of
`T` by `ζ ~ ζ⁻¹`; its complex structure is not constructed.
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-segal-s-category-of-riemann-surfaces. -/
abbrev SegalSurface.Glued {I J L : ℕ} (S : SegalSurface I J) (T : SegalSurface J L) : Type :=
  Quot fun a b : S.1.coords.surface ⊕ T.1.coords.surface => ∃ j ζ,
    (∃ x, a = .inl x ∧ x.1 = S.1.coords.boundaryParam (S.1.closed (.inr j)) ζ) ∧
      ∃ y, b = .inr y ∧ y.1 = T.1.coords.boundaryParam (T.1.closed (.inl j)) ζ⁻¹

/-- A capped presentation of a surface with labelled free boundary between two objects of `M_Λ`,
without thin components; the general notion is `DBraneSurface`. -/
structure CappedDBraneSurface {Λ : Type*} (α β : OpenClosedBoundary Λ) where
  /-- The surface. -/
  surface : CappedOpenClosedSurface α.numClosed β.numClosed α.numOpen β.numOpen
  /-- The D-brane labels of the free boundary. -/
  label : surface.freeBoundary → Λ
  isLocallyConstant_label : IsLocallyConstant label
  label_start : ∀ o, ∀ᶠ t in 𝓝[<] (0 : ℝ),
    ∃ h : surface.arcParam o t ∈ surface.freeBoundary, label ⟨_, h⟩ = Sum.elim α.src β.src o
  label_end : ∀ o, ∀ᶠ t in 𝓝[>] (1 : ℝ),
    ∃ h : surface.arcParam o t ∈ surface.freeBoundary, label ⟨_, h⟩ = Sum.elim α.tgt β.tgt o

namespace CappedDBraneSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- `Φ` carries the labels of `S` to those of `T`. -/
def PreservesLabels (S T : CappedDBraneSurface α β)
    (Φ : S.surface.carrier → T.surface.carrier) : Prop :=
  ∀ x (hx : x ∈ S.surface.freeBoundary) (hy : Φ x ∈ T.surface.freeBoundary),
    T.label ⟨_, hy⟩ = S.label ⟨x, hx⟩

/-- Capped surfaces up to label-preserving isomorphism. -/
def Moduli (α β : OpenClosedBoundary Λ) : Type _ :=
  Quot fun S T : CappedDBraneSurface α β =>
    ∃ Φ, S.surface.IsoVia T.surface ∅ Φ ∧ S.PreservesLabels T Φ

/-- The class of a capped surface. -/
def Moduli.mk (S : CappedDBraneSurface α β) : Moduli α β :=
  Quot.mk _ S

end CappedDBraneSurface

/-- A space `X` with a locally constant system `E = (E^d)_d` of `ℤ`-graded `K`-vector spaces:
every point has one neighbourhood on which all the degrees are constant. The product and the
symmetry of these pairs are `GradedSpaceWithLocalSystem.monoidalCategory` and
`GradedSpaceWithLocalSystem.symmetricCategory`.

See more: costello-tcft-calabi-yau p.19 -/
structure GradedSpaceWithLocalSystem (K : Type u) [Field K] where
  /-- The space. -/
  space : TopCat.{u}
  /-- The degree-`d` local system. -/
  system : ℤ → TopCat.LocallyConstantSheaf K space
  /-- All degrees are constant on a common neighbourhood of each point. -/
  exists_isConstant : ∀ x : space, ∃ U : TopologicalSpace.Opens space, x ∈ U ∧ ∀ d,
    (U.sheafRestrict.obj (system d).sheaf).IsConstant (Opens.grothendieckTopology U)

namespace GradedSpaceWithLocalSystem

variable {K : Type u} [Field K]

/-- A morphism `(X, E) → (Y, F)`: a map `f` and degree-preserving `E → f*F`.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-def-category-of-spaces-with-graded-local-systems. -/
structure Hom (A B : GradedSpaceWithLocalSystem K) where
  /-- The map of spaces. -/
  base : A.space ⟶ B.space
  /-- The degree-`d` part of `E → f*F`. -/
  toHomOver : ∀ d, (A.system d).sheaf.HomOver (B.system d).sheaf base

/-- The category of spaces with graded local systems: a morphism is a map of the underlying
spaces together with maps of the local systems over it in each degree; identities and
composition are taken componentwise.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-def-category-of-spaces-with-graded-local-systems. -/
instance category : Category (GradedSpaceWithLocalSystem K) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ => TopCat.Sheaf.HomOver.id _⟩
  comp f g := ⟨f.base ≫ g.base, fun d => (f.toHomOver d).comp (g.toHomOver d)⟩

/-- The Koszul sign `(-1)^{pq}` of the symmetry on degree `(p, q)` parts.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-def-category-of-spaces-with-graded-local-systems. -/
def koszulSign (p q : ℤ) : ℤˣ := (-1) ^ (p * q)

/-- The degree-`d` summand of `C_*` (before the shift by `d`) as a functor: `(X, E)` goes to the
singular chains of `X` with coefficients in `E^d`, and `f : (X, E) → (Y, F)` acts by `σ ↦ f ∘ σ`
on simplices and by `E^d → f*F^d` on coefficients (`TopCat.Sheaf.mapChainMap`).
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-c-m-det-and-its-geometric-description-as-families-of-surface. -/
def chainFunctor (d : ℤ) : GradedSpaceWithLocalSystem K ⥤ ChainComplex (ModuleCat.{u} K) ℕ where
  obj A := (A.system d).sheaf.singularChainComplex (𝟙 A.space)
  map {A B} f := TopCat.Sheaf.mapChainMap (A.system d).sheaf (𝟙 A.space) (B.system d).sheaf
    (𝟙 B.space) f.base (f.toHomOver d) (by simp only [Category.comp_id, Category.id_comp])
  map_id A := TopCat.Sheaf.mapChainMap_id (A.system d).sheaf (𝟙 A.space) _
  map_comp {A B C} f g := (TopCat.Sheaf.mapChainMap_comp (A.system d).sheaf (𝟙 A.space)
    (B.system d).sheaf (𝟙 B.space) (C.system d).sheaf (𝟙 C.space) f.base g.base (f.toHomOver d)
    (g.toHomOver d) ((f.toHomOver d).comp (g.toHomOver d)) _ _ _ fun _ _ => rfl).symm

/-- The degree-`d` summand of `C_*(X, E)` (before the shift by `d`): singular simplices `σ` with a
section of `σ*E^d`, the Appendix chains with local coefficients.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-c-m-det-and-its-geometric-description-as-families-of-surface. -/
def chainComplex (A : GradedSpaceWithLocalSystem K) (d : ℤ) : ChainComplex (ModuleCat.{u} K) ℕ :=
  (chainFunctor d).obj A

/-- The shifted summand `C_*(X; E^d)[d]` as a functor to `ℤ`-graded cochain complexes:
`chainFunctor d`, extended along `ComplexShape.embeddingDownNat` (chain degree `m` goes to cochain
degree `-m`), then shifted by `d` (`(C⟦d⟧)^n = C^{n+d}`). A degree-`m` chain with coefficients in
`E^d` sits in cochain degree `-(m + d)`, that is, in homological degree `m + d`.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-c-m-det-and-its-geometric-description-as-families-of-surface. -/
def shiftedChainFunctor (d : ℤ) :
    GradedSpaceWithLocalSystem K ⥤ CochainComplex (ModuleCat.{u} K) ℤ :=
  chainFunctor d ⋙ ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} K) ⋙
    shiftFunctor (CochainComplex (ModuleCat.{u} K) ℤ) d

open Limits in
/-- `C_*(X, E) = ⊕_d C_*(X; E^d)[d]` as a functor to `ℤ`-graded cochain complexes: the coproduct
over `d` of the shifted summands, a morphism acting summand by summand. Grading: cochain degree `n`
is homological degree `-n`, and a degree-`m` chain with coefficients in `E^d` has total degree
`m + d` (cochain degree `-(m + d)`).
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-c-m-det-and-its-geometric-description-as-families-of-surface. -/
def totalChainFunctor : GradedSpaceWithLocalSystem K ⥤ CochainComplex (ModuleCat.{u} K) ℤ where
  obj A := ∐ fun d => (shiftedChainFunctor d).obj A
  map f := Limits.Sigma.map fun d => (shiftedChainFunctor d).map f
  map_id A := by
    simp only [CategoryTheory.Functor.map_id]
    exact Limits.Sigma.map_id
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp]
    exact (Limits.Sigma.map_comp_map _ _).symm

end GradedSpaceWithLocalSystem

/-- The degree `dim V − dim W − o` of `det(V ⊕ K^o) ⊗ (det W)⁻¹` (`χ(Σ) − O₋`; `o = 0`: closed).
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-determinant-line-of-a-surface-orientation-local-system-on-mo. -/
def determinantDegree (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (o : ℕ) : ℤ :=
  Module.finrank K V - Module.finrank K W - o

/-- Auxiliary: the line `det(V ⊕ K^o) ⊗ (det W)⁻¹`, `det` the top exterior power (a `K`-module,
reducibly), of free `V`, `W`, `o`; `o = 0` is the closed case `det V ⊗ (det W)⁻¹`. The tie to `Σ`
(`V = H⁰(Σ)`, `W = H¹(Σ)`, `o = O₋`) lives in `OpenClosedRiemannSurface.det`, the shift
`[O₋ − χ(Σ)]` in `determinantDegree`. Not claimed: the local system `det` on the moduli spaces.
See more: Costello, TCFTs and Calabi–Yau categories, §3, unnumbered.
Catalogue: qt-con-determinant-line-of-a-surface-orientation-local-system-on-mo. -/
abbrev determinantLine (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (o : ℕ) : Type _ :=
  ↥(⋀[K]^(Module.finrank K (V × (Fin o → K))) (V × (Fin o → K))) ⊗[K]
    Module.Dual K ↥(⋀[K]^(Module.finrank K W) W)

/-- The fibre `det(Σ)` of `det` at `Σ`, in degree `detDegree = χ(Σ) − O₋`.
See more: Costello, TCFTs and Calabi–Yau categories, §1.1, unnumbered.
Catalogue: qt-con-determinant-line-of-a-surface-orientation-local-system-on-mo. -/
def OpenClosedRiemannSurface.det {cIn cOut oIn oOut : ℕ} (K : Type) [Field K]
    (S : CappedOpenClosedSurface cIn cOut oIn oOut) : ModuleCat.{0} K × ℤ :=
  (ModuleCat.of K (determinantLine K (S.cohomology K 0) (S.cohomology K 1) oOut),
    determinantDegree K (S.cohomology K 0) (S.cohomology K 1) oOut)
