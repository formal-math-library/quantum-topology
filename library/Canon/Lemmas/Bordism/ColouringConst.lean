/-
The colouring theory at constant colourings.
-/
import Canon.Bordism.OfDiffeo
import Canon.Lemmas.Bordism.Colouring

/-!
# The colouring theory at constant colourings

A connected closed manifold has one colouring for every colour, so the space of the colouring
theory on it is the space of functions on the colours.  Many morphisms of the bordism category
act on these functions in the simplest way, keeping the value at every colour: classes of
connected bordisms, classes of diffeomorphisms, and their composites.  From this we read off the
multiplication, the unit and the trace that such morphisms give.

## Main definitions

* `BordismB.Colouring.evalConst k κ M`: for a connected manifold `M`, the linear isomorphism from
  the functions on the colourings of `M` to the functions on the colours.
* `BordismB.Colouring.KeepsConst k κ f`: the morphism `f` keeps the values at constant colourings.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped TensorProduct Manifold ContDiff

universe u

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

namespace Colouring

/-- A connected closed manifold has exactly one colouring for every colour. -/
def constEquivOfConnected (κ : Type*) (M : ClosedOrientedManifold m) [ConnectedSpace M.carrier] :
    κ ≃ LocallyConstant M.carrier κ where
  toFun a := LocallyConstant.const M.carrier a
  invFun c := c (Classical.arbitrary M.carrier)
  left_inv _ := rfl
  right_inv c := (c.eq_const _).symm

/-- For a connected closed manifold `M`, the functions on the colourings of `M` are the functions
on the colours: a function `x` goes to `a ↦ x (the constant colouring of colour a)`. -/
def evalConst (k : Type*) [CommSemiring k] (κ : Type*) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] : (LocallyConstant M.carrier κ → k) ≃ₗ[k] (κ → k) :=
  LinearEquiv.funCongrLeft k k (constEquivOfConnected κ M)

/-- The value of `evalConst k κ M x` at a colour `a` is the value of `x` at the constant colouring
of colour `a`. -/
@[simp]
theorem evalConst_apply {k : Type*} [CommSemiring k] {κ : Type*} [ConnectedSpace M.carrier]
    (x : LocallyConstant M.carrier κ → k) (a : κ) :
    evalConst k κ M x a = x (LocallyConstant.const M.carrier a) :=
  rfl

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The morphism `f` of the bordism category **keeps the values at constant colourings** in the
colouring theory: the image of a function `x` on the colourings of `M` takes, at the constant
colouring of `N` of colour `a`, the value of `x` at the constant colouring of `M` of colour
`a`. -/
def KeepsConst (f : M ⟶ N) : Prop :=
  ∀ (x : LocallyConstant M.carrier κ → k) (a : κ),
    ((colouringTQFT k κ m).map f).hom x (LocallyConstant.const N.carrier a) =
      x (LocallyConstant.const M.carrier a)

variable {k κ}

/-- The class of a connected bordism with nonempty outgoing end keeps the values at constant
colourings. -/
theorem keepsConst_mk (W : BordismB M N) [ConnectedSpace W.carrier] [Nonempty N.carrier] :
    KeepsConst k κ (Hom.mk W : M ⟶ N) :=
  fun x a => colourMap_apply_const W x a

/-- The class of a diffeomorphism keeps the values at constant colourings. -/
theorem keepsConst_ofDiffeo (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hg : M.orientation.Preserves N.orientation g) :
    KeepsConst k κ (Hom.ofDiffeo g hg : M ⟶ N) := by
  intro x a
  change colourMap k κ (ofDiffeo g hg) x _ = _
  rw [colourMap_ofDiffeo, pushforward_apply]
  rfl

/-- Identities keep the values at constant colourings. -/
theorem keepsConst_id (M : ClosedOrientedManifold m) : KeepsConst k κ (𝟙 M) := by
  intro x a
  change colourMap k κ (cylinder M) x _ = _
  rw [colourMap_cylinder]
  rfl

/-- A composite of morphisms that keep the values at constant colourings keeps them. -/
theorem KeepsConst.comp {f : M ⟶ N} {g : N ⟶ P} (hf : KeepsConst k κ f)
    (hg : KeepsConst k κ g) : KeepsConst k κ (f ≫ g) := by
  intro x a
  rw [Functor.map_comp]
  exact (hg _ a).trans (hf x a)

/-- **The multiplication.**  Let `f` and `g` keep the values at constant colourings, and let `h`,
from the disjoint union of their targets, keep them too.  Then the colouring theory on
`(f ⊔ g) ≫ h`, read on tensors of functions, multiplies the values at each colour. -/
theorem map_tensorHom_comp_apply_const {f : M ⟶ N} {g : M' ⟶ N'} {h : N ⊗ N' ⟶ P}
    (hf : KeepsConst k κ f) (hg : KeepsConst k κ g) (hh : KeepsConst k κ h)
    (x : LocallyConstant M.carrier κ → k) (y : LocallyConstant M'.carrier κ → k) (a : κ) :
    (μ (colouringTQFT k κ m).toFunctor M M' ≫ (colouringTQFT k κ m).map ((f ⊗ₘ g) ≫ h)).hom
        (x ⊗ₜ[k] y) (LocallyConstant.const P.carrier a) =
      x (LocallyConstant.const M.carrier a) * y (LocallyConstant.const M'.carrier a) := by
  rw [Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc]
  refine (hh _ a).trans ?_
  exact congrArg₂ (· * ·) (hf x a) (hg y a)

/-- **The unit.**  If `b`, from the empty manifold, keeps the values at constant colourings, the
colouring theory on `b` sends the scalar `1` to the function with value `1` at every colour. -/
theorem map_unit_apply_const {b : 𝟙_ (ClosedOrientedManifold m) ⟶ N} (hb : KeepsConst k κ b)
    (a : κ) :
    (ε (colouringTQFT k κ m).toFunctor ≫ (colouringTQFT k κ m).map b).hom (1 : k)
        (LocallyConstant.const N.carrier a) = 1 :=
  hb _ a

/-- The inverse of the unit comparison of the colouring theory reads a function on the
colourings of the empty manifold at any colouring. -/
theorem η_apply (x : LocallyConstant (ClosedOrientedManifold.empty m).carrier κ → k)
    (ψ : LocallyConstant (ClosedOrientedManifold.empty m).carrier κ) :
    (η (colouringTQFT k κ m).toFunctor).hom x = x ψ := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (Functor.Monoidal.η_ε (colouringTQFT k κ m).toFunctor)) x
  exact congrFun h ψ

/-- The colouring theory on a morphism followed by a connected bordism `C` to the empty manifold,
read in the scalars, sums over the colours the values at the constant colourings of the image
under the morphism. -/
theorem map_comp_mk_η_apply_eq_sum [Fintype κ] (f : M ⟶ N)
    (C : BordismB N (ClosedOrientedManifold.empty m)) [ConnectedSpace C.carrier]
    (x : LocallyConstant M.carrier κ → k) :
    ((colouringTQFT k κ m).map (f ≫ (Hom.mk C : N ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
        η (colouringTQFT k κ m).toFunctor).hom x =
      ∑ a : κ, ((colouringTQFT k κ m).map f).hom x (LocallyConstant.const N.carrier a) := by
  obtain ⟨ψ, -⟩ := exists_forall_eq_empty m κ
  rw [Functor.map_comp]
  refine (η_apply _ ψ).trans ?_
  exact colourMap_apply_of_isEmpty C _ ψ

/-- **The trace.**  If `f` keeps the values at constant colourings and `C` is a connected
bordism from its target to the empty manifold, the colouring theory on `f ≫ C`, read in the
scalars, sums the values of a function over the colours. -/
theorem map_comp_mk_η_apply [Fintype κ] {f : M ⟶ N} (hf : KeepsConst k κ f)
    (C : BordismB N (ClosedOrientedManifold.empty m)) [ConnectedSpace C.carrier]
    (x : LocallyConstant M.carrier κ → k) :
    ((colouringTQFT k κ m).map (f ≫ (Hom.mk C : N ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
        η (colouringTQFT k κ m).toFunctor).hom x =
      ∑ a : κ, x (LocallyConstant.const M.carrier a) :=
  (map_comp_mk_η_apply_eq_sum f C x).trans (Finset.sum_congr rfl fun a _ => hf x a)

end Colouring

end BordismB
