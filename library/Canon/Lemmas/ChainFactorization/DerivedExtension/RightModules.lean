/-
Flatness against right modules.
-/
import Canon.ChainFactorization.DGModule

/-!
# Flatness against right modules

A right module without its pairing is a contravariant dg functor, and a contravariant dg functor
with the zero pairing is a right module.  So a module is flat exactly when tensoring with it takes
quasi-isomorphisms of right modules to quasi-isomorphisms.

* `ofRight`, `zeroPairing`: the two passages.
* `isFlat_iff_rightModules`: the equivalence.
-/

universe w u v v'

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- The contravariant dg functor of a right module. -/
@[reducible]
def ofRight (P : RightModule.{w, v, u, v'} R A) : ContravariantFunctor.{w, u, v, v'} R A where
  __ := P

/-- A morphism of right modules as one of contravariant dg functors. -/
def ofRightHom {P Q : RightModule.{w, v, u, v'} R A} (φ : RightModule.Hom P Q) :
    ContravariantFunctor.Hom (ofRight P) (ofRight Q) where
  app := φ.app
  app_mem := φ.app_mem
  d_app := φ.d_app
  app_act := φ.app_act

/-- A contravariant dg functor with the zero pairing is a right module. -/
@[reducible]
def zeroPairing (P : ContravariantFunctor.{w, u, v, v'} R A) : RightModule.{w, v, u, v'} R A where
  __ := P
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ _ _ _ := by simp
  μ_assoc _ _ _ := by simp
  μ_braiding _ _ := by simp

/-- A morphism of contravariant dg functors respects zero pairings. -/
def zeroPairingHom {P Q : ContravariantFunctor.{w, u, v, v'} R A}
    (g : ContravariantFunctor.Hom P Q) : RightModule.Hom (zeroPairing P) (zeroPairing Q) where
  app := g.app
  app_mem := g.app_mem
  d_app := g.d_app
  app_act := g.app_act
  app_μ _ _ := by simp

/-- **A module is flat exactly when tensoring with it is exact on right modules.** -/
theorem isFlat_iff_rightModules {N : LeftModule.{w, v, u, v'} R A} :
    IsFlat N ↔ ∀ (P Q : RightModule.{w, v, u, v'} R A) (φ : RightModule.Hom P Q),
      (∀ a, IsHomologyIso (P.d a) (Q.d a) (φ.app a)) →
        IsHomologyIso (coendD (ofRight P) N) (coendD (ofRight Q) N) (coendMap N (ofRightHom φ)) :=
  ⟨fun h _ _ φ hφ => h _ _ (ofRightHom φ) hφ,
    fun h P Q g hg => h (zeroPairing P) (zeroPairing Q) (zeroPairingHom g) hg⟩

end ChainFactorization.DerivedExtension
