/-
Homomorphisms of the algebras of a net as functions.
-/
import Canon.ConformalNet.Net
import Canon.Lemmas.VonNeumann.Coercions

/-!
# Homomorphisms of the algebras of a net as functions

The local instances of this file write homomorphisms and representations of the algebras of a net
as functions, with the rings, the algebras and the adjoints behind abbreviations, as
`VonNeumannAlgebra.instHomCoe` does for other algebras.

## Main definitions

* `ConformalNet.instElementsCoe`: normal homomorphisms as functions.
* `ConformalNet.instElementsRepCoe`: representations as functions.
* `VonNeumannAlgebra.NormalStarAlgHom.toLinear`: normal homomorphisms as linear maps.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

variable (M N : VonNeumannAlgCat.{0})

/-- The unital `*`-homomorphisms from `M` to `N`. -/
abbrev ElementsHom : Type := M.alg.toStarSubalgebra →⋆ₐ[ℂ] N.alg.toStarSubalgebra

/-- Unital `*`-homomorphisms as functions. -/
abbrev ElementsHom.funLike : FunLike (ElementsHom M N) M.Elements N.Elements :=
  StarAlgHom.instFunLike

variable {M N} in
/-- The unital `*`-homomorphism of a normal one. -/
abbrev ElementsHom.of (g : NormalStarAlgHom M.alg N.alg) : ElementsHom M N := g.toStarAlgHom

/-- Normal homomorphisms of algebras of nets as functions. -/
local instance instElementsCoe :
    CoeFun (NormalStarAlgHom M.alg N.alg) fun _ => M.Elements → N.Elements :=
  ⟨fun g => @DFunLike.coe (ElementsHom M N) M.Elements (fun _ => N.Elements)
    (ElementsHom.funLike M N) (ElementsHom.of g)⟩

variable {M N} in
/-- Equal homomorphisms have equal values. -/
theorem congr_elements {g h : NormalStarAlgHom M.alg N.alg} (x : M.Elements) (e : g = h) :
    g x = h x :=
  congrArg (fun k : NormalStarAlgHom M.alg N.alg => k x) e

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsStar

variable {M N} in
/-- A normal homomorphism as a linear map. -/
abbrev _root_.VonNeumannAlgebra.NormalStarAlgHom.toLinear (g : NormalStarAlgHom M.alg N.alg) :
    M.Elements →ₗ[ℂ] N.Elements :=
  g.toStarAlgHom.toAlgHom.toLinearMap

variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The representations of `M` on `K`. -/
abbrev ElementsRep : Type := M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)

/-- Representations as functions. -/
abbrev ElementsRep.funLike : FunLike (ElementsRep M K) M.Elements (K →L[ℂ] K) :=
  StarAlgHom.instFunLike

/-- Representations as functions. -/
local instance instElementsRepCoe :
    CoeFun (M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) fun _ => M.Elements → (K →L[ℂ] K) :=
  ⟨fun π => @DFunLike.coe (ElementsRep M K) M.Elements (fun _ => K →L[ℂ] K)
    (ElementsRep.funLike M K) π⟩

end ConformalNet
