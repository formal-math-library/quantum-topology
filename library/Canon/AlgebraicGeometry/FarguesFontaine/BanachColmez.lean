import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Subfunctor.Basic

universe u v w
open CategoryTheory Opposite TensorProduct WittVector
open scoped Isocrystal

noncomputable section

namespace FarguesFontaine
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- The `K(p, k)`-algebras `S ↦ O(Y_S)` on `C` with Frobenius `φ_S` extending `φ`, natural in `S`.
See more: fargues-scholze-geometrization, §II.2.2, unnumbered.
Catalogue: nt-not-absolute-banach-colmez-space. -/
structure YRingFamily (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) where
  /-- `S ↦ O(Y_S)`. Catalogue: nt-not-absolute-banach-colmez-space. -/
  ring : Cᵒᵖ ⥤ CommAlgCat.{w} K(p, k)
  /-- The Frobenius `φ_S`. Catalogue: nt-not-absolute-banach-colmez-space. -/
  σ : ∀ S, ring.obj S ≃+* ring.obj S
  /-- `φ_S` extends `φ`. Catalogue: nt-not-absolute-banach-colmez-space. -/
  σ_algebraMap : ∀ S a, σ S (algebraMap K(p, k) (ring.obj S) a) =
    algebraMap K(p, k) (ring.obj S) (φ(p, k) a)
  /-- `φ` is natural. Catalogue: nt-not-absolute-banach-colmez-space. -/
  σ_natural : ∀ {S S' : Cᵒᵖ} (f : S ⟶ S') (x : ring.obj S),
    (ring.map f).hom (σ S x) = σ S' ((ring.map f).hom x)

namespace PhiModule
variable {R : Type*} [CommRing R] {σ : R ≃+* R} {M : Type*} [AddCommGroup M] [Module R M]

/-- `H⁰(X_S, E) = M^{Φ=1}`: the `Φ`-fixed vectors of the `φ`-module `(M, Φ)` on `Y_S`.
See more: fargues-scholze-geometrization, §II.2.2, unnumbered.
Catalogue: nt-not-absolute-banach-colmez-space. -/
def sections (E : PhiModule σ M) : AddSubgroup M where
  carrier := {x | E.frob x = x}
  add_mem' {x y} hx hy := by simp_all only [Set.mem_ofPred_eq, map_add]
  zero_mem' := show E.frob 0 = 0 from map_zero _
  neg_mem' {x} hx := by simp_all only [Set.mem_ofPred_eq, map_neg]

/-- `H¹(X_S, E) = M/(Φ - 1)M`, the cokernel of `Φ - 1` on `M = H⁰(Y_S, E)`.
See more: fargues-scholze-geometrization, §II.2.2, unnumbered.
Catalogue: nt-not-absolute-banach-colmez-space. -/
abbrev firstCohomology (E : PhiModule σ M) : Type _ :=
  M ⧸ (E.frob.toAddMonoidHom - AddMonoidHom.id M).range

end PhiModule
namespace YRingFamily
variable {p k} {C : Type u} [Category.{v} C] (Y : YRingFamily.{u, v, w} p k C)
  (D : Type) [AddCommGroup D] [Isocrystal p k D] [FiniteDimensional K(p, k) D]

set_option hygiene false in
local notation "𝓔[" S "]" => ofIsocrystal (YRingFamily.σ Y S) (YRingFamily.σ_algebraMap Y S) D
set_option hygiene false in
local notation "coord[" R ", " d "]" => (TensorProduct.rid K(p, k) R).toLinearMap ∘ₗ
  LinearMap.lTensor R (⟨⟨fun c => c, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    StandardOneDimIsocrystal p k (-(d : ℤ)) →ₗ[K(p, k)] K(p, k))

/-- `E(D)` as the presheaf `S ↦ H⁰(Y_S, E(D)) = O(Y_S) ⊗_L D`, base change along `O(Y_S) → O(Y_T)`.
See more: fargues-scholze-geometrization, §II.2.2, unnumbered.
Catalogue: nt-not-absolute-banach-colmez-space. -/
def bundleFunctor : Cᵒᵖ ⥤ Type w where
  obj S := Y.ring.obj S ⊗[K(p, k)] D
  map f := TypeCat.ofHom (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap)
  map_id S := ConcreteCategory.hom_ext _ _ fun x => by
    rw [CategoryTheory.Functor.map_id]; exact LinearMap.congr_fun (LinearMap.rTensor_id _ _) x
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    change LinearMap.rTensor D (Y.ring.map (f ≫ g)).hom.toLinearMap x = LinearMap.rTensor D
      (Y.ring.map g).hom.toLinearMap (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap x)
    rw [CategoryTheory.Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_toLinearMap,
      LinearMap.rTensor_comp_apply]

/-- The absolute Banach–Colmez space `BC(D)`: `S ↦ H⁰(X_S, E(D)) = (O(Y_S) ⊗ D)^{Φ=1}`, a
subpresheaf of `E(D)`; `BC(O(λ)) = BC(D_{-λ})`.
See more: fargues-scholze-geometrization, §II.2.2, unnumbered.
Catalogue: nt-not-absolute-banach-colmez-space. -/
def absoluteBC : Subfunctor (Y.bundleFunctor D) where
  obj S := ((𝓔[S]).sections : Set (Y.ring.obj S ⊗[K(p, k)] D))
  map {S S'} f x hx := by
    have comm : ∀ y, (𝓔[S']).frob (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap y) =
        LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap ((𝓔[S]).frob y) := fun y => by
      induction y using TensorProduct.induction_on <;>
        simp_all only [ofIsocrystal, map_zero, map_add, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, isocrystalFrobenius_tmul, Y.σ_natural]
    change (𝓔[S]).frob x = _ at hx
    change (𝓔[S']).frob (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap x) = _
    exact (comm x).trans ((congrArg _ hx).trans rfl)

/-- `BC(D[1])`: `S ↦ H¹(X_S, E(D)) = (O(Y_S) ⊗ D)/(Φ - 1)`, maps induced by base change.
See more: fargues-scholze-geometrization, §II.2.2, unnumbered.
Catalogue: nt-not-absolute-banach-colmez-space. -/
def absoluteBCOne : Cᵒᵖ ⥤ Type w where
  obj S := (𝓔[S]).firstCohomology
  map {S S'} f := TypeCat.ofHom (QuotientAddGroup.map _ _
    (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap).toAddMonoidHom (by
      have comm : ∀ y, (𝓔[S']).frob (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap y) =
          LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap ((𝓔[S]).frob y) := fun y => by
        induction y using TensorProduct.induction_on <;>
          simp_all only [ofIsocrystal, map_zero, map_add, LinearMap.rTensor_tmul,
            AlgHom.toLinearMap_apply, isocrystalFrobenius_tmul, Y.σ_natural]
      rintro _ ⟨y, rfl⟩
      exact ⟨LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap y, by simp [comm]⟩))
  map_id S := ConcreteCategory.hom_ext _ _ fun x => x.induction_on fun y => by
    have h : LinearMap.rTensor D (Y.ring.map (𝟙 S)).hom.toLinearMap y = y := by
      rw [CategoryTheory.Functor.map_id]; exact LinearMap.congr_fun (LinearMap.rTensor_id _ _) y
    exact congrArg (QuotientAddGroup.mk (s := _)) h
  map_comp {S S' S''} f g := ConcreteCategory.hom_ext _ _ fun x => x.induction_on fun y => by
    have h : LinearMap.rTensor D (Y.ring.map (f ≫ g)).hom.toLinearMap y = LinearMap.rTensor D
        (Y.ring.map g).hom.toLinearMap (LinearMap.rTensor D (Y.ring.map f).hom.toLinearMap y) := by
      rw [CategoryTheory.Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_toLinearMap,
        LinearMap.rTensor_comp_apply]
    exact congrArg (QuotientAddGroup.mk (s := _)) h

/-- The punctured absolute Banach–Colmez space `BC(D) \ {0}`: sections nonzero at geometric points.
See more: fargues-scholze-geometrization, §II.3.3, unnumbered, prose.
Catalogue: nt-con-punctured-absolute-banach-colmez-space. -/
def puncturedBC (P : ObjectProperty C) : Subfunctor (Y.bundleFunctor D) where
  obj S := {x | x ∈ (Y.absoluteBC D).obj S ∧ ∀ ⦃T : C⦄ (g : T ⟶ S.unop), P T →
    (Y.bundleFunctor D).map g.op x ≠ (0 : Y.ring.obj (op T) ⊗[K(p, k)] D)}
  map {S S'} i x hx := ⟨(Y.absoluteBC D).map i hx.1, fun T g hT => by
    have h := hx.2 (g ≫ i.unop) hT
    rwa [op_comp, Quiver.Hom.op_unop, CategoryTheory.Functor.map_comp_apply] at h⟩

/-- `BC(D[1]) \ {0}`: sections of `BC(D[1])` nonzero at every geometric point `T → S`.
See more: fargues-scholze-geometrization, §II.3.3, unnumbered, prose.
Catalogue: nt-con-punctured-absolute-banach-colmez-space. -/
def puncturedBCOne (P : ObjectProperty C) : Subfunctor (Y.absoluteBCOne D) where
  obj S := {x | ∀ ⦃T : C⦄ (g : T ⟶ S.unop), P T →
    (Y.absoluteBCOne D).map g.op x ≠ (0 : (𝓔[op T]).firstCohomology)}
  map {S S'} i x hx T g hT := by
    have h := hx (g ≫ i.unop) hT
    rwa [op_comp, Quiver.Hom.op_unop, CategoryTheory.Functor.map_comp_apply] at h

/-- The presheaf `S ↦ {ideals of O(Y_S)}`, pushed forward along `O(Y_S) → O(Y_T)`.
See more: fargues-scholze-geometrization, p. 81, prose.
Catalogue: nt-con-moduli-space-of-cartier-divisors-on-the-fargues-fontaine-cur. -/
def idealFunctor : Cᵒᵖ ⥤ Type w where
  obj S := Ideal (Y.ring.obj S)
  map f := TypeCat.ofHom (Ideal.map (Y.ring.map f).hom.toRingHom)
  map_id S := ConcreteCategory.hom_ext _ _ fun I => by
    rw [CategoryTheory.Functor.map_id]; exact Ideal.map_id I
  map_comp f g := ConcreteCategory.hom_ext _ _ fun I => by
    rw [CategoryTheory.Functor.map_comp]; exact (Ideal.map_map _ _).symm

/-- The global `Div^d`, `d ≥ 0`: the ideals `(f)` of the zero loci of `f ∈ (BC(O(d)) \ {0})(S)`, in
the coordinate `O(Y_S) ⊗ D_{-d} = O(Y_S)`: divisors with a generator `I ≅ O(-d)` on all of `S`.
See more: fargues-scholze-geometrization, p. 81, prose.
Catalogue: nt-con-moduli-space-of-cartier-divisors-on-the-fargues-fontaine-cur. -/
def globalCartierDivisorOfDegree (P : ObjectProperty C) (d : ℕ) : Subfunctor Y.idealFunctor :=
  letI : FiniteDimensional K(p, k) (StandardOneDimIsocrystal p k (-d)) :=
    inferInstanceAs (FiniteDimensional K(p, k) K(p, k))
  { obj S := {I | ∃ x ∈ (Y.puncturedBC (StandardOneDimIsocrystal p k (-d)) P).obj S,
      I = Ideal.span {coord[Y.ring.obj S, d] x}}
    map {S S'} f := by
      rintro _ ⟨x, hx, rfl⟩; refine ⟨_, (Y.puncturedBC _ P).map f hx, ?_⟩
      have key : ∀ y, coord[Y.ring.obj S', d]
          (LinearMap.rTensor (StandardOneDimIsocrystal p k (-d)) (Y.ring.map f).hom.toLinearMap y) =
            (Y.ring.map f).hom (coord[Y.ring.obj S, d] y) := fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul r c => exact (map_smul (Y.ring.map f).hom (show K(p, k) from c) r).symm
        | add y z hy hz => simp only [map_add, hy, hz]
      change Ideal.map (Y.ring.map f).hom.toRingHom _ = Ideal.span {coord[Y.ring.obj S', d]
        (LinearMap.rTensor (StandardOneDimIsocrystal p k (-d)) (Y.ring.map f).hom.toLinearMap x)}
      rw [Ideal.map_span, Set.image_singleton]; exact congrArg (Ideal.span {·}) (key x).symm }

/-- `Div^d`, `d ≥ 0`: closed relative Cartier divisors of degree `d` on `X_S`, the ideals which are
`J`-locally on `S` of the form `(f)`, `f ∈ BC(O(d)) \ {0}` (the `E^×`-torsor of isomorphisms
`I ≅ O(-d)` of Theorem II.2.19 is trivial only locally): the `J`-sheafification of the global
`Div^d`.
See more: fargues-scholze-geometrization, p. 81, prose.
Catalogue: nt-con-moduli-space-of-cartier-divisors-on-the-fargues-fontaine-cur. -/
def cartierDivisorOfDegree (J : GrothendieckTopology C) (P : ObjectProperty C) (d : ℕ) :
    Subfunctor Y.idealFunctor :=
  (Y.globalCartierDivisorOfDegree P d).sheafify J

/-- `Div = ⊔_{d ≥ 0} Div^d`: closed relative Cartier divisors on `X_S`, `J`-locally of some degree
`d`: the `J`-sheafification of the union of the global `Div^d`.
See more: fargues-scholze-geometrization, p. 81, prose.
Catalogue: nt-con-moduli-space-of-cartier-divisors-on-the-fargues-fontaine-cur. -/
def cartierDivisors (J : GrothendieckTopology C) (P : ObjectProperty C) :
    Subfunctor Y.idealFunctor :=
  (⨆ d : ℕ, Y.globalCartierDivisorOfDegree P d).sheafify J

end YRingFamily
end FarguesFontaine

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) (I : Type w)

/-- The `I`-th power `F^I`, `S ↦ F(S)^I`: for `F = Div¹`, the moduli
`(Div¹)^I` of `I`-tuples of degree-`1` Cartier divisors `D_i ⊂ X_S`.
See more: fargues-scholze-geometrization, §I.6, unnumbered.
Catalogue: nt-def-moduli-of-degree-1-cartier-divisors-div-1-i-and-the-completi. -/
def piPower : Cᵒᵖ ⥤ Type w where
  obj S := I → F.obj S
  map f := TypeCat.ofHom fun s i => F.map f (s i)
  map_id S := ConcreteCategory.hom_ext _ _ fun (s : I → F.obj S) => by
    funext i; exact F.map_id_apply S (s i)
  map_comp {S _ _} f g := ConcreteCategory.hom_ext _ _ fun (s : I → F.obj S) => by
    funext i; exact F.map_comp_apply f g (s i)

end CategoryTheory.Functor
