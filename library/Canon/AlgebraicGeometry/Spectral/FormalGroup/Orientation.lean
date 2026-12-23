import Canon.AlgebraicGeometry.Spectral.FormalGroup.DualizingLine
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation.Auxiliary
import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Preorientations of formal hyperplanes

A pointed formal hyperplane `X` over a connective `E∞`-ring `R` has an `E∞`-ring of functions
(`HyperplaneFunctions`), whose formal spectrum gives the spaces `X(A)` for the connective
`E∞`-algebras `A` over `R`. A preorientation is a based map `e : S² → X(A)`.
-/

universe u

open CategoryTheory Opposite TopPair TensorProduct ComplementaryLemmas.EInfinityRing
open scoped Topology Topology.Homotopy

noncomputable section

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

namespace PointedFormalHyperplaneCat

variable (X : PointedFormalHyperplaneCat R₀)

theorem isFormalHyperplane : IsFormalHyperplane R₀ (X.obj ⋙ forget Pointed) := X.property

/-- The ring of functions `π₀O_X`, read off the values of `X` on discrete algebras.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
abbrev functions : Type u := X.isFormalHyperplane.ringOfFunctions

/-- The augmentation `π₀O_X → π₀R` of the base point of `X`.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2, unnumbered, p. 172.
Catalogue: ht-def-cotangent-fiber. -/
def augmentation : X.functions →ₐ[R₀.ring] R₀.ring :=
  X.isFormalHyperplane.pi0Augmentation (X.obj.obj (CommAlgCat.of R₀.ring R₀.ring)).point

end PointedFormalHyperplaneCat

/-- The `E∞`-ring of functions `O_X` on a pointed formal hyperplane `X` over the connective
`E∞`-ring `R`, with `X = Spf O_X`: an adic `E∞`-algebra over `R` with a point `η` over `R`, such
that `π₀O_X` is the ring of functions of `X` on discrete algebras, `η` is there the base point, and
`πₙO_X` is, for `n ≥ 1`, the completion of `π₀O_X ⊗ πₙR` along the kernel `I` of the augmentation.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
See more: Lurie, Elliptic Cohomology II: Orientations, Proposition 1.4.11, p. 48.
Catalogue: ht-not-ring-of-functions-2. -/
structure HyperplaneFunctions (X : PointedFormalHyperplaneCat R₀) extends
    AdicEInfinityAlgebra R where
  /-- The identification of `π₀O_X` with the functions of `X` on discrete algebras. -/
  pi0Equiv : pi0.ring ≃+* X.functions
  isHomeomorph_pi0Equiv : IsHomeomorph pi0Equiv
  pi0Equiv_pi0Map (r : R₀.ring) :
    pi0Equiv (unit.pi0Map R₀ pi0 r) = algebraMap R₀.ring X.functions r
  /-- The base point `η ∈ X(R)`, an augmentation `O_X → R`. -/
  η : toAdicEInfinityAlgebra.formalSpectrum.obj (Under.mk (𝟙 R))
  pi0Map_η (x : pi0.ring) : Hom.pi0Map η.1.1.1 ((cofibrantReplacement ring).pi0Ring pi0) R₀ x =
    X.augmentation (pi0Equiv x)
  /-- `πₙ₊₁O_X` is `I`-adically complete, and modulo `Iᵏ` it is `π₀O_X / Iᵏ ⊗ πₙ₊₁R`. -/
  flat (n : ℕ) : ∃ (M : R.HomotopyModule R₀ n) (N : ring.HomotopyModule pi0 n),
    IsAdicComplete ((RingHom.ker X.augmentation).comap pi0Equiv) N.mod ∧
      ∀ k, ∃ f : (X.functions ⧸ RingHom.ker X.augmentation ^ k) ⊗[R₀.ring] M.mod ≃+
          N.mod ⧸ ((RingHom.ker X.augmentation).comap pi0Equiv ^ k • ⊤ : Submodule pi0.ring N.mod),
        ∀ (a : pi0.ring) (γ : Ω^ (Fin (n + 1)) R.carrier R.zero)
          (γ' : Ω^ (Fin (n + 1)) ring.carrier ring.zero),
          (∀ t, γ' t = unit.toContinuousMap (γ t)) →
            f (Ideal.Quotient.mk _ (pi0Equiv a) ⊗ₜ M.equiv.symm ⟦γ⟧) =
              Submodule.Quotient.mk (a • N.equiv.symm ⟦γ'⟧)

/-- The base point of the sphere `S²`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.3.1, p. 181.
Catalogue: ht-def-preorientation-of-a-pointed-formal-hyperplane. -/
def sphereBase : TopCat.sphere.{u} 2 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩

namespace HyperplaneFunctions

variable {X : PointedFormalHyperplaneCat R₀} (O : HyperplaneFunctions X)

/-- The base point of `X(A)`, the image of `η`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.3.6, p. 181.
Catalogue: ht-def-preorientation-of-a-pointed-formal-hyperplane. -/
def point (A : Under R) : O.formalSpectrum.obj A :=
  O.formalSpectrum.map (Under.homMk A.hom (Category.id_comp _) : Under.mk (𝟙 R) ⟶ A) O.η

/-- `Pre(X_A) = Ω²X(A)`, the space of *preorientations* of `X` over a connective `E∞`-algebra `A`:
the based maps `e : S² → X(A)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.3.1, p. 181.
Catalogue: ht-def-preorientation-of-a-pointed-formal-hyperplane. -/
abbrev Preorientation (A : Under R) : Type u :=
  {e : C(TopCat.sphere.{u} 2, O.formalSpectrum.obj A) // e sphereBase = O.point A}

variable {O} {A B : Under R}

/-- The preorientation `f_*e` over `B` obtained from a preorientation `e` over `A` by the map
`X(A) → X(B)` that `f : A → B` induces.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.3.6, p. 181.
Catalogue: ht-def-preorientation-of-a-pointed-formal-hyperplane. -/
def Preorientation.push (e : O.Preorientation A) (f : A ⟶ B) : O.Preorientation B :=
  ⟨(O.formalSpectrum.map f).hom.comp e.1, by
    have h : (Under.homMk A.hom (Category.id_comp _) : Under.mk (𝟙 R) ⟶ A) ≫ f =
        Under.homMk B.hom (Category.id_comp _) := Under.UnderMorphism.ext (Under.w f)
    have h' := congrArg (fun g => O.formalSpectrum.map g O.η) h
    rw [Functor.map_comp] at h'
    exact (congrArg (O.formalSpectrum.map f) e.2).trans h'⟩

end HyperplaneFunctions

/-- A *preoriented formal hyperplane* `(X, e)` over `R`: a pointed formal hyperplane `X` with its
`E∞`-ring of functions, and a preorientation `e : S² → X(R)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.3.1, p. 181.
Catalogue: ht-def-preorientation-of-a-pointed-formal-hyperplane. -/
structure PreorientedFormalHyperplane (R₀ : R.Pi0Ring) where
  /-- The pointed formal hyperplane `X`. -/
  X : PointedFormalHyperplaneCat R₀
  /-- The `E∞`-ring of functions of `X`. -/
  functions : HyperplaneFunctions X
  /-- The preorientation `e`. -/
  e : functions.Preorientation (Under.mk (𝟙 R))

open ComplementaryLemmas.ModuleFunctor

/-- The underlying pointed formal hyperplane `Ω^∞Ĝ` of `Ĝ : CAlg → Mod^cn_ℤ`, pointed at `0`, by its
values on ordinary algebras: `S ↦ (π₀Ĝ(S), 0)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.3.19, p. 187.
Catalogue: ht-def-preorientation-of-a-formal-group. -/
def underlyingPointedHyperplane (R₀ : R.Pi0Ring)
    (G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}) :
    CommAlgCat.{u} R₀.ring ⥤ Pointed.{u} where
  obj S := ⟨(discrete R₀ G).obj S, 0⟩
  map f := ⟨(discrete R₀ G).map f, map_zero ((discrete R₀ G).map f).hom⟩

variable {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}

/-- `Ω^∞Ĝ`, pointed by the identity, as a pointed formal hyperplane.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.3.19, p. 187.
Catalogue: ht-def-preorientation-of-a-formal-group. -/
def IsFormalGroup.toPointedFormalHyperplane (hG : IsFormalGroup R₀ G) :
    PointedFormalHyperplaneCat R₀ :=
  ⟨underlyingPointedHyperplane R₀ G, hG.isFormalHyperplane⟩

end EInfinityRingSpace

/-- The `E∞`-ring of functions `O_Ĝ` on a formal group `Ĝ`: the one on its underlying pointed formal
hyperplane whose formal spectrum gives the spaces `Ω^∞Ĝ(A)` for all connective algebras `A`. -/
structure ComplementaryLemmas.FormalGroupFunctions {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}
    {R₀ : R.Pi0Ring}
    {G : Under (ModuleFunctor.openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}
    (hG : EInfinityRingSpace.IsFormalGroup R₀ G) extends
    EInfinityRingSpace.HyperplaneFunctions hG.toPointedFormalHyperplane where
  areEquivalent : ModuleFunctor.AreEquivalent (ModuleFunctor.underlyingSpaces G)
    (ModuleFunctor.formalSpectrumSSet toAdicEInfinityAlgebra)

namespace EInfinityRingSpace

open ComplementaryLemmas ComplementaryLemmas.ModuleFunctor

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}

/-- `Pre(Ĝ) := Pre(Ω^∞Ĝ)`, the space of *preorientations* of a formal group `Ĝ` over a connective
`E∞`-algebra `A`, for the `E∞`-ring of functions `O_Ĝ`: the based maps `(S², ∗) → (Ω^∞Ĝ(A), 0)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.3.19, p. 187.
Catalogue: ht-def-preorientation-of-a-formal-group. -/
abbrev FormalGroupPreorientation {hG : IsFormalGroup R₀ G} (O : FormalGroupFunctions hG)
    (A : Under R) : Type u :=
  O.Preorientation A

end EInfinityRingSpace
