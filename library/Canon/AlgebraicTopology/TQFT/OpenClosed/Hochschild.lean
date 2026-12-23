import Canon.Algebra.Homology.DerivedCategory.Basic
import Canon.Algebra.Homology.Kunneth
import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.RingTheory.Nilpotent.Socle
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Category.CompHaus.Basic

universe w v u

open CategoryTheory Limits

namespace CategoryTheory

variable (K : Type w) [Field K] (B : Type u) [Category.{v} B] [Preadditive B] [Linear K B]

/-- A Frobenius category (Moore–Segal): a `K`-linear category with finite-dimensional
morphism spaces and traces `θ_a : O_aa → K` such that `θ_a(f ≫ g) = θ_b(g ≫ f)` and the pairing
`O_ab × O_ba → K`, `(f, g) ↦ θ_a(f ≫ g)` is non-degenerate.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §3.3, p. 28, prose.
Catalogue: qt-con-the-map-j-b-obb-e-via-the-cardy-condition. -/
structure FrobeniusTrace where
  /-- The trace `θ_a` on the endomorphism algebra `O_aa`. -/
  trace : ∀ a : B, (a ⟶ a) →ₗ[K] K
  /-- The trace is symmetric: `θ_a(f ≫ g) = θ_b(g ≫ f)`. -/
  trace_comp_comm {a b : B} (f : a ⟶ b) (g : b ⟶ a) : trace a (f ≫ g) = trace b (g ≫ f)
  /-- Morphism spaces are finite-dimensional. -/
  finiteDimensional (a b : B) : FiniteDimensional K (a ⟶ b)
  /-- The trace pairing is non-degenerate. -/
  nondegenerate {a b : B} (f : a ⟶ b) : (∀ g : b ⟶ a, trace a (f ≫ g) = 0) → f = 0

namespace FrobeniusTrace

variable {K B} (θ : FrobeniusTrace K B)

/-- The trace form `(p, x) ↦ θ_a(p ≫ x)` on `O_aa`.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §3.3, p. 28, prose.
Catalogue: qt-con-the-map-j-b-obb-e-via-the-cardy-condition. -/
def pairing (a : B) : LinearMap.BilinForm K (a ⟶ a) :=
  (Linear.comp a a a).compr₂ (θ.trace a)

/-- For `ψ ∈ O_bb`, the functional `x ↦ tr_{O_ab}(z ↦ ψ ≫ z ≫ x)` on `O_aa`; with dual bases
`ψ_μ ∈ O_ab`, `ψ^μ ∈ O_ba` it is `x ↦ θ_a(x ≫ Σ_μ ψ^μ ≫ ψ ≫ ψ_μ)`.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §3.3, p. 28, prose.
Catalogue: qt-con-the-map-j-b-obb-e-via-the-cardy-condition. -/
noncomputable def cardyFunctional (a : B) {b : B} (ψ : b ⟶ b) : Module.Dual K (a ⟶ a) :=
  LinearMap.trace K (b ⟶ a) ∘ₗ
    LinearMap.llcomp K (b ⟶ a) (b ⟶ a) (b ⟶ a) (Linear.leftComp K a ψ) ∘ₗ (Linear.comp b a a).flip

/-- The map `π_a^b : O_bb → O_aa`, `π_a^b(ψ) = Σ_μ ψ^μ ≫ ψ ≫ ψ_μ` over dual bases of `O_ba`
and `O_ab`: the unique `p ∈ O_aa` with `θ_a(p ≫ x) = tr_{O_ab}(z ↦ ψ ≫ z ≫ x)` for all `x`.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §3.3, p. 28, prose.
Catalogue: qt-con-the-map-j-b-obb-e-via-the-cardy-condition. -/
noncomputable def cardyMap (a : B) {b : B} (ψ : b ⟶ b) : a ⟶ a :=
  haveI := θ.finiteDimensional a a
  ((θ.pairing a).toDual (show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _ from
    ⟨by intro x hx; exact θ.nondegenerate x hx,
      by intro y hy; exact θ.nondegenerate y fun x => (θ.trace_comp_comm y x).trans (hy x)⟩)).symm
    (cardyFunctional a ψ)

/-- The map `j^b : O_bb → HH⁰(B) = CatCenter B`, `j^b(ψ)_a = π_a^b(ψ)`: the family `π_a^b(ψ)`
is natural in `a`, and `ι_a ∘ j^b = π_a^b` (the Cardy condition) holds by construction.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §3.3, p. 28, prose.
Catalogue: qt-con-the-map-j-b-obb-e-via-the-cardy-condition. -/
noncomputable def cardyCentre {b : B} (ψ : b ⟶ b) : CatCenter B where
  app a := θ.cardyMap a ψ
  naturality a a' η := by
    have spec (c : B) (x : c ⟶ c) :
        θ.trace c (θ.cardyMap c ψ ≫ x) = cardyFunctional c ψ x := by
      have := θ.finiteDimensional c c
      exact LinearMap.BilinForm.apply_toDual_symm_apply (B := θ.pairing c) _ x
    have := θ.finiteDimensional b a
    have := θ.finiteDimensional b a'
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [← sub_eq_zero]
    refine θ.nondegenerate _ fun g => ?_
    rw [Preadditive.sub_comp, map_sub, sub_eq_zero, Category.assoc, θ.trace_comp_comm,
      Category.assoc, Category.assoc, spec, spec]
    have key (φ : b ⟶ b) : LinearMap.trace K (b ⟶ a')
        (LinearMap.llcomp K _ _ _ (Linear.leftComp K a' φ) ((Linear.comp b a' a').flip (g ≫ η))) =
        LinearMap.trace K (b ⟶ a)
        (LinearMap.llcomp K _ _ _ (Linear.leftComp K a φ) ((Linear.comp b a a).flip (η ≫ g))) := by
      convert (LinearMap.trace_comp_comm' (Linear.rightComp K b η)
        (Linear.leftComp K a φ ∘ₗ Linear.rightComp K b g)).symm using 2 <;> ext z <;>
        simp only [LinearMap.llcomp_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          Linear.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]
    simp only [cardyFunctional, LinearMap.comp_apply]
    exact key _

end FrobeniusTrace

end CategoryTheory

namespace OpenClosedTransition

variable {K : Type w} [Field K] {B₀ : Type v} {C : ClosedStringAlgebra.{u} K}
  {A : OpenSectorAlgebra.{u} K B₀}

/-- The closed-to-open map `C → HH⁰(B)`, `ξ ↦ (ι_a ξ)_a`, of an open-closed TFT: each `ι_a(ξ)` is
an endomorphism of `a` in the boundary category `B`, the family is natural by centrality
`ι_a(ξ) ψ = ψ ι_b(ξ)`, and `ξ ↦ (ι_a ξ)_a` is a ring homomorphism since every `ι_a` is.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §3.3, p. 28, prose.
Catalogue: qt-def-hochschild-cohomology-hh. -/
noncomputable def toCatCenter (T : OpenClosedTransition C A) :
    C.carrier →+* CategoryTheory.CatCenter A.BoundaryCondition where
  toFun φ :=
    { app := fun a => T.closedToOpen a φ
      naturality := fun a a' η => T.central a' a φ η }
  map_one' := by ext a; exact T.map_one a
  map_mul' φ₁ φ₂ := by ext a; exact T.map_mul a φ₁ φ₂
  map_zero' := CatCenter.ext _ _ fun (a : B₀) => show T.closedToOpen a 0 = 0 from map_zero _
  map_add' φ₁ φ₂ := CatCenter.ext _ _ fun (a : B₀) =>
    show T.closedToOpen a (φ₁ + φ₂) = T.closedToOpen a φ₁ + T.closedToOpen a φ₂ from map_add _ _ _

end OpenClosedTransition

namespace CochainComplex

/-- A cochain complex of abelian groups is bounded with finitely generated free components.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §2, unnumbered,
p. 22-23.
Catalogue: qt-def-derived-category-bounded-of-finitely-generated-abelian-group. -/
def IsBoundedFGFree (X : CochainComplex (ModuleCat.{u} ℤ) ℤ) : Prop :=
  CochainComplex.bounded _ X ∧ ∀ n, Module.Free ℤ (X.X n) ∧ Module.Finite ℤ (X.X n)

/-- The two-term complex `C_A = (R_A → F_A)` of a presentation `p : F_A ↠ A` by a free abelian
group, `R_A = ker p` in degree `-1` and `F_A` in degree `0`, the differential the inclusion.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, footnote 9, p. 23.
Catalogue: qt-con-two-term-complex-associated-to-an-abelian-group. -/
noncomputable def twoTermComplex {A F : Type u} [AddCommGroup A] [AddCommGroup F]
    [Module.Free ℤ F] (p : F →ₗ[ℤ] A) (_hp : Function.Surjective p) :
    CochainComplex (ModuleCat.{u} ℤ) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom (LinearMap.ker p).subtype)
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)

/-- The dual complex `C^*` of a cochain complex `C` of abelian groups: `(C^*)^i = Hom(C^{-i}, ℤ)`,
with differential the transpose of `d : C^{-i-1} → C^{-i}` (no sign).
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, p. 23, prose.
Catalogue: qt-def-dual-complex. -/
noncomputable def dual (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) :
    CochainComplex (ModuleCat.{u} ℤ) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of ℤ (Module.Dual ℤ (C.X (-i))))
    (fun i => ModuleCat.ofHom (C.d (-(i + 1)) (-i)).hom.dualMap) fun i => by
      ext φ x
      change φ ((C.d (-(i + 1 + 1)) (-(i + 1)) ≫ C.d (-(i + 1)) (-i)).hom x) = 0
      simp only [HomologicalComplex.d_comp_d, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

end CochainComplex

namespace HomotopyCategory

/-- The objects of the homotopy category of cochain complexes of abelian groups represented by
bounded complexes of finitely generated free abelian groups.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §2, unnumbered,
p. 22-23.
Catalogue: qt-def-derived-category-bounded-of-finitely-generated-abelian-group. -/
def boundedFGFree : ObjectProperty (HomotopyCategory (ModuleCat.{u} ℤ) (ComplexShape.up ℤ)) :=
  fun X => CochainComplex.IsBoundedFGFree X.as

/-- The category `K`: bounded cochain complexes of finitely generated free abelian groups, with
cochain-homotopy classes of cochain maps as morphisms (the derived category of f.g. abelian
groups).
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §2, unnumbered,
p. 22-23.
Catalogue: qt-def-derived-category-bounded-of-finitely-generated-abelian-group. -/
abbrev BoundedFGFree := (boundedFGFree.{u}).FullSubcategory

/-- Cohomology in degree `n`, `K → (abelian groups)`.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, §2, unnumbered,
p. 22-23.
Catalogue: qt-def-derived-category-bounded-of-finitely-generated-abelian-group. -/
noncomputable abbrev BoundedFGFree.cohomology (n : ℤ) : BoundedFGFree.{u} ⥤ ModuleCat.{u} ℤ :=
  boundedFGFree.ι ⋙ homologyFunctor _ _ n

end HomotopyCategory

namespace CompHaus

/-- The embedding `n ↦ n` of `down ℕ` into `down ℤ`, along which singular chains are extended by
zero to a `ℤ`-indexed chain complex.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, p. 23, prose.
Catalogue: qt-con-cochain-functor-from-compact-spaces-to-the-derived-category. -/
def embeddingDownNatInt : ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => n) (fun _ _ h => by simpa only [Nat.cast_inj] using h)
    (by intro i j; simp only [ComplexShape.down_Rel]; omega)

/-- The singular chain complex `C_•(X; ℤ)` of a compact Hausdorff space, `C_n` in degree `n ≥ 0`
and `0` in negative degrees (Mathlib's `singularChainComplexFunctor` extended by zero).
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, p. 23, prose.
Catalogue: qt-con-cochain-functor-from-compact-spaces-to-the-derived-category. -/
noncomputable def singularChains : CompHaus.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  compHausToTop ⋙ (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ) ⋙ embeddingDownNatInt.extendFunctor _

/-- The singular cochain complex `C^•(X; ℤ) = Hom(C_•(X; ℤ), ℤ)` (Canon's `dualCochainComplex`,
May's sign), contravariant in `X`; its cohomology is singular cohomology `H^•(X; ℤ)`.
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, p. 23, prose.
Catalogue: qt-con-cochain-functor-from-compact-spaces-to-the-derived-category. -/
noncomputable def singularCochains : CompHaus.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ where
  obj X := (singularChains.obj X.unop).dualCochainComplex
  map f := ChainComplex.homCochainComplexPrecomp (singularChains.map f.unop) _
  map_id X := by
    rw [show (𝟙 X).unop = 𝟙 X.unop from rfl, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    rw [show (f ≫ g).unop = g.unop ≫ f.unop from rfl, CategoryTheory.Functor.map_comp]
    rfl

/-- A cochain functor on a class `P` of (locally well-behaved) compact Hausdorff spaces with values
in `K`: its value at `X` is the singular cochain complex `C^•(X; ℤ)` as an object of the derived
category of abelian groups, by one isomorphism natural in `X` (the field `cochainIso`); it sends
the point to `ℤ` in degree `0`, and products to tensor products of complexes up to homotopy,
naturally in both factors. The tensor product is that of the underlying complexes, taken in the
homotopy category.

Moore–Segal (p. 23) state this in a remark: they assert that one canonical such functor exists
and give no axioms.
Differences from the source: (1) This structure is not that one functor: it is the class of
functors on `P` whose values are identified, naturally, with the singular cochains in the
derived category. That such a functor is unique up to natural isomorphism is a statement about
the structure, not a part of it. (2) "Locally well-behaved" is not made precise in the source;
here the class `P` is a parameter. (3) The comparison is made in `DerivedCategory (ModuleCat ℤ)`,
through `DerivedCategory.Qh` on the values in `K` and `DerivedCategory.Q` on the singular
cochains, for a localisation given by the binder `[HasDerivedCategory (ModuleCat ℤ)]` (the form
this library uses for the derived category; a convention of this library, not settled by the
source).
See more: Moore–Segal, *D-branes and K-theory in 2D topological field theory*, p. 23.
Catalogue: qt-con-cochain-functor-from-compact-spaces-to-the-derived-category. -/
structure CochainFunctor (P : ObjectProperty CompHaus.{0})
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] where
  /-- The point lies in `P`. -/
  point_mem : P (CompHaus.of PUnit)
  /-- The contravariant cochain functor. -/
  functor : P.FullSubcategoryᵒᵖ ⥤ HomotopyCategory.BoundedFGFree.{0}
  /-- The value at `X` is the singular cochain complex of `X`, as an object of the derived
  category of abelian groups, naturally in `X`. -/
  cochainIso : functor ⋙ HomotopyCategory.boundedFGFree.{0}.ι ⋙ DerivedCategory.Qh ≅
    P.ι.op ⋙ singularCochains ⋙ DerivedCategory.Q
  /-- The cochains of the point are `ℤ` in degree `0`. -/
  pointIso : (functor.obj (Opposite.op ⟨_, point_mem⟩)).obj ≅
    (HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ))
  /-- The cochains of a product are the tensor product of the cochains. -/
  productIso (X Y : CompHaus.{0}) (hX : P X) (hY : P Y) (hXY : P (CompHaus.of (X × Y))) :
    (functor.obj (Opposite.op ⟨_, hXY⟩)).obj ≅ (HomotopyCategory.quotient _ _).obj
      (HomologicalComplex.tensorObj (functor.obj (Opposite.op ⟨X, hX⟩)).obj.as
        (functor.obj (Opposite.op ⟨Y, hY⟩)).obj.as)
  /-- `productIso` is natural in both factors (the tensor product of homotopy classes computed on
  representatives). -/
  productIso_natural {X Y X' Y' : CompHaus.{0}} (hX : P X) (hY : P Y)
      (hXY : P (CompHaus.of (X × Y))) (hX' : P X') (hY' : P Y') (hXY' : P (CompHaus.of (X' × Y')))
      (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (functor.map (ObjectProperty.homMk (X := ⟨_, hXY'⟩) (Y := ⟨_, hXY⟩)
        (CompHausLike.ofHom _ (f.hom.hom.prodMap g.hom.hom))).op).hom ≫
      (productIso X' Y' hX' hY' hXY').hom =
    (productIso X Y hX hY hXY).hom ≫ (HomotopyCategory.quotient _ _).map
      (HomologicalComplex.tensorHom
        ((HomotopyCategory.quotient _ _).preimage
          (X := (functor.obj (Opposite.op ⟨X, hX⟩)).obj.as)
          (Y := (functor.obj (Opposite.op ⟨X', hX'⟩)).obj.as)
          (functor.map (ObjectProperty.homMk (X := ⟨_, hX'⟩) (Y := ⟨_, hX⟩) f).op).hom)
        ((HomotopyCategory.quotient _ _).preimage
          (X := (functor.obj (Opposite.op ⟨Y, hY⟩)).obj.as)
          (Y := (functor.obj (Opposite.op ⟨Y', hY'⟩)).obj.as)
          (functor.map (ObjectProperty.homMk (X := ⟨_, hY'⟩) (Y := ⟨_, hY⟩) g).op).hom))

end CompHaus

namespace Ring

variable (A : Type u) [CommRing A] [IsArtinianRing A]

/-- The socle series `0 = N_0 ⊆ N_1 ⊆ N_2 ⊆ ⋯` of a commutative Artinian ring `A`: `N_{k+1}` is
the preimage in `A` of the socle `Ring.socle (A / N_k)` (so `N_1` is the socle of `A`).
See more: Sawin, *Direct sum decompositions and indecomposable TQFTs*, §4, unnumbered.
Catalogue: qt-con-socle-filtration. -/
def socleSeries : ℕ → Ideal A
  | 0 => ⊥
  | k + 1 => (Ring.socle (A ⧸ socleSeries k)).comap (Ideal.Quotient.mk (socleSeries k))

end Ring

namespace LinearMap.IsNilpotentFrobenius

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] {τ : A →ₗ[K] K}

/-- The socle element `s` of a nilpotent Frobenius algebra `N_{A,τ}`: the element of the
(one-dimensional) socle with `τ s = 1`, namely `τ(s₀)⁻¹ s₀` for a socle element `s₀` with
`τ s₀ ≠ 0`.
See more: Sawin, *Direct sum decompositions and indecomposable TQFTs*, §4, unnumbered.
Catalogue: qt-con-socle-filtration. -/
noncomputable def socleElement (h : IsNilpotentFrobenius K τ) : A :=
  (τ h.exists_mem_socle_ne_zero.choose)⁻¹ • h.exists_mem_socle_ne_zero.choose

end LinearMap.IsNilpotentFrobenius
