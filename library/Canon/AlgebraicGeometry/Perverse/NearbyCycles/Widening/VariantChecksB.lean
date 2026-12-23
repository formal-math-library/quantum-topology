import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.AlgebraicGeometry.Perverse.Recollement
import Canon.AlgebraicGeometry.Perverse.NearbyCycles
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Data.Set.Lattice.Image

universe w v u

noncomputable section

namespace AlgebraicGeometry.Scheme

open CategoryTheory Limits IsLocalRing

/-- `S' ⟶ S`, `S'` the spectrum of the integral closure of `R` in `k(η')`. -/
local notation "ι[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap (TameTraitExtension.R E)
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E))))
/-- `η' ⟶ S'`. -/
local notation "η[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E)) (TameTraitExtension.L E)))

/-- Not the library's main version. BBD's generalised nearby cycles
`ψ'(K) = i'^* j'_* K : D(X'_η') ⥤ D(X'_s)`, `X' = X ×_S S'`,
`j' : X'_η' = X' ×_S' η' ⟶ X'`, `i' : X'_s = X' ×_S s ⟶ X'`.
In the pull-push formalism `F`, it is the push-forward along `j'` followed by the pull-back
along `i'`.
Catalogue:
rt-con-generalized-nearby-cycles-functor-intermediate-residue-field. -/
def PullPushFormalism.generalizedNearbyCyclesOld (F : PullPushFormalism.{w, v, u}) {ℓ : ℕ}
    (E : TameTraitExtension.{u} ℓ) {X : Scheme.{u}} (f : X ⟶ Spec E.R) :
    F.D (pullback (pullback.snd f ι[E]) η[E]) ⥤
      F.D (pullback (pullback.fst f ι[E] ≫ f)
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue E.R)))) :=
  F.push (pullback.fst (pullback.snd f ι[E]) η[E]) ⋙ F.pull (pullback.fst
    (pullback.fst f ι[E] ≫ f) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue E.R))))

namespace PullPushFormalism.OldForm

/-- The discrete formalism: `D(X) = Set X`, `f^* = f⁻¹`, `f_* = kernImage f`. This is a thin test
formalism. -/
abbrev discrete : PullPushFormalism.{u, u, u} where
  D X := Set X
  pull f := (Set.preimage_kernImage (f := ⇑f)).monotone_l.functor
  push f := (Set.preimage_kernImage (f := ⇑f)).monotone_u.functor
  adj f := (Set.preimage_kernImage (f := ⇑f)).adjunction
  pullId X := NatIso.ofComponents (fun K => eqToIso (Set.ext fun x =>
    show (𝟙 X : X ⟶ X) x ∈ K ↔ x ∈ K by simp)) fun _ => Subsingleton.elim _ _
  pullComp f g := NatIso.ofComponents (fun K => eqToIso (Set.ext fun x =>
    show (f ≫ g) x ∈ K ↔ g (f x) ∈ K by rw [Scheme.Hom.comp_apply])) fun _ =>
      Subsingleton.elim _ _

local notation "σ[" E "]" =>
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue (TameTraitExtension.R E)))

variable {ℓ : ℕ} (E : TameTraitExtension.{u} ℓ) {X : Scheme.{u}} (f : X ⟶ Spec E.R)

/-- As it stood:
In `discrete`, `z ∈ ψ'(K)` iff `K` holds at every point of `X'_η'` over `z`. -/
theorem discrete_mem_generalizedNearbyCycles_old (K : Set ↥(pullback (pullback.snd f ι[E]) η[E]))
    (z : ↥(pullback (pullback.fst f ι[E] ≫ f) σ[E])) :
    z ∈ (discrete.generalizedNearbyCyclesOld E f).obj K ↔
      ∀ w : ↥(pullback (pullback.snd f ι[E]) η[E]),
        pullback.fst (pullback.snd f ι[E]) η[E] w = pullback.fst (pullback.fst f ι[E] ≫ f) σ[E] z →
          w ∈ K :=
  Iff.rfl

end PullPushFormalism.OldForm

end AlgebraicGeometry.Scheme
