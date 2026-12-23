/-
Strict homomorphisms to the oriented bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.Signature
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict homomorphisms to the oriented bordism bicategory

A bicategory whose cells are manifolds, bordisms and classes of bordisms with further structure, as
componentwise signature structures, maps to the oriented bordism bicategory by forgetting the
structure.  This map is a strict homomorphism: it preserves every operation on the nose.  Strict
homomorphisms are described here by their three maps, between any two bicategories and between any
two symmetric monoidal bicategories.

A natural number stands for a bordism bicategory: `m`, read as a bicategory, is the bicategory
`Oriented.CobBicat m` of closed oriented `m`-manifolds, and, read as a symmetric monoidal
bicategory, it is `BordismB.BordismBicat m`.

## Main definitions

* `BordismB.IsProduct S f c`: the bordism `S` is a product `[0, 1] × M` whose outgoing end is read
  through the map `f`.
* `BordismB.TwoBordism.Class.IsMappingCylinder c ψ`: the class `c` is the class of the mapping
  cylinder of the map `ψ`.
* `BordismB.BicategoryCells D C obj hom hom₂`: the three maps are a strict homomorphism from the
  bicategory `C` to the bicategory `D`.
* `BordismB.MonoidalCells N M obj hom hom₂`: the three maps are a strict symmetric monoidal
  homomorphism from `M` to `N`.
* `BordismB.BicategoryCells.inl`, `BordismB.BicategoryCells.inr`: for a strict homomorphism to a
  bordism bicategory, the two pieces of the bordism of a composite.
* `BordismB.MonoidalCells.sumInl`, `BordismB.MonoidalCells.sumInr`: likewise, the two summands of
  the bordism of a tensor product.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The bordism `S` from `M` to `N` is the *bordism of the map* `f : M → N`: the product
`[0, 1] × M`, through the diffeomorphism `c : [0, 1] × M → S`, whose end `{0} × M` is identified
with `M` by the identity and whose end `{1} × M` is identified with `N` by `f`.  That is, `c`
preserves the product orientation, the collar of the incoming end is
`(t, x) ↦ c (t / (1 + 2 t), x)` and the collar of the outgoing end is
`(t, f x) ↦ c (1 - t / (1 + 2 t), x)`.  Such an `f` is a diffeomorphism, and the cylinder over
`M` is the case `N = M`, `f = id`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the collars, which the source leaves to a choice, are those of `BordismB.cylinder`: the half-line coordinate `t` of a collar is the coordinate `t / (1 + 2 t)` of the segment at the incoming end and `1 - t / (1 + 2 t)` at the outgoing end. -/
def IsProduct {M N : ClosedOrientedManifold m} (S : BordismB M N) (f : M.carrier → N.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier) :
    Prop :=
  ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves S.orientation c ∧
  (∀ (t : EuclideanHalfSpace 1) (x : M.carrier) (u : Set.Icc (0 : ℝ) 1),
    (u : ℝ) = t.1 0 / (1 + 2 * t.1 0) → S.inCollar (t, x) = c (u, x)) ∧
  ∀ (t : EuclideanHalfSpace 1) (x : M.carrier) (u : Set.Icc (0 : ℝ) 1),
    (u : ℝ) = 1 - t.1 0 / (1 + 2 * t.1 0) → S.outCollar (t, f x) = c (u, x)

/-- The class `c` of bordisms from `S` to `T` is the class of the mapping cylinder of the map
`ψ : S → T`: the map `ψ` is an orientation-preserving diffeomorphism which carries the collars
of `S` to the collars of `T` near the boundary, and `c` is the class of its mapping cylinder. -/
def TwoBordism.Class.IsMappingCylinder {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (c : Class S T) (ψ : S.carrier → T.carrier) : Prop :=
  ∃ (Ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hΨ : S.orientation.Preserves T.orientation Ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      Ψ (S.outCollar p) = T.outCollar p),
    (∀ p, Ψ p = ψ p) ∧ c = Class.mk (mappingCylinder Ψ hΨ hin hout)

/-- A number `m`, read as a bicategory, is the bicategory of closed oriented `m`-manifolds, oriented
bordisms and classes of bordisms between bordisms. -/
instance : Coe ℕ Bicat.{1, 1, 1} :=
  ⟨fun m => .of (Oriented.CobBicat m)⟩

instance (m : ℕ) : OfNat Bicat.{1, 1, 1} m :=
  ⟨m⟩

/-- A number `m`, read as a symmetric monoidal bicategory, is the bicategory of closed oriented
`m`-manifolds, oriented bordisms and classes of bordisms between bordisms, with the disjoint
union. -/
instance : Coe ℕ SymMonBicat.{1, 1, 1} :=
  ⟨BordismBicat⟩

instance (m : ℕ) : OfNat SymMonBicat.{1, 1, 1} m :=
  ⟨m⟩

/-- The three maps `obj`, `hom` and `hom₂`, from the objects, the 1-cells and the 2-cells of the
bicategory `C` to those of the bicategory `D`, are a **strict homomorphism**: they are the maps of a
homomorphism of bicategories whose comparison 2-cells are identities.  So they preserve the
identities and the composites of 1-cells on the nose, and with them all operations of a bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.276
See more: standard textbooks
Convention: a strict homomorphism is determined by its three maps, so being one is a property of these. -/
structure BicategoryCells (D : Bicat.{w₂, v₂, u₂}) (C : Type u₁) [Bicategory.{w₁, v₁} C]
    (obj : C → D)
    (hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b))
    (hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)) : Prop where
  exists_strictPseudofunctor : ∃ F : StrictPseudofunctor C D,
    F.toPrelaxFunctorStruct = { obj := obj, map := hom, map₂ := hom₂ }

namespace BicategoryCells

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C → Oriented.CobBicat m}
  {hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
  (K : BicategoryCells m C obj hom hom₂) {a b c : C}

include K in
/-- The bordism of a composite is the composite of the bordisms. -/
theorem hom_comp (f : a ⟶ b) (g : b ⟶ c) : hom (f ≫ g) = hom f ≫ hom g := by
  obtain ⟨F, h⟩ := K.exists_strictPseudofunctor
  have e := F.map_comp f g
  rw [show F.toPrelaxFunctorStruct = _ from h] at e
  exact e

/-- The inclusion of the bordism of `f` in the bordism of `f ≫ g`, the gluing of the two. -/
def inl (f : a ⟶ b) (g : b ⟶ c) : (hom f).carrier → (hom (f ≫ g)).carrier :=
  cast (by rw [K.hom_comp f g]; rfl) (glueInl (hom f) (hom g))

/-- The inclusion of the bordism of `g` in the bordism of `f ≫ g`, the gluing of the two. -/
def inr (f : a ⟶ b) (g : b ⟶ c) : (hom g).carrier → (hom (f ≫ g)).carrier :=
  cast (by rw [K.hom_comp f g]; rfl) (glueInr (hom f) (hom g))

end BicategoryCells

/-- The three maps `obj`, `hom` and `hom₂`, from the objects, the 1-cells and the 2-cells of the
symmetric monoidal bicategory `M` to those of `N`, are a **strict symmetric monoidal homomorphism**:
they are a strict homomorphism of bicategories (`BordismB.BicategoryCells`), and they carry every
operation and every structure cell of the symmetric monoidal bicategory `M` to that of `N`.  These
are the tensor product of objects, 1-cells and 2-cells with its comparison cells, the unit object,
the associator, the two unitors and the braiding with their inverses, naturality 2-cells, units and
counits, the pentagonator, the 2-unitors, the hexagonators and the syllepsis.

See more: schommer-pries-thesis-2d-extended-tqft p.119
See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
Convention: strict in the form of Remark 2.6 (p.119), as a morphism of algebras: a map of the cells that preserves all operations of a symmetric monoidal bicategory on the nose, the chosen adjoint inverses included. -/
structure MonoidalCells (N : SymMonBicat.{w₂, v₂, u₂}) (M : SymMonBicat.{w₁, v₁, u₁})
    (obj : M.carrier → N.carrier)
    (hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b))
    (hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)) : Prop
    extends BicategoryCells (.of N) M obj hom hom₂ where
  map_tensorObj : ∀ a b : M.carrier,
    obj (M.monoidal.tensorObj a b) = N.monoidal.tensorObj (obj a) (obj b)
  map_tensorUnit : obj M.monoidal.tensorUnit.unit = N.monoidal.tensorUnit.unit
  map_tensorHom : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    HEq (hom (M.monoidal.tensorHom f g)) (N.monoidal.tensorHom (hom f) (hom g))
  map_tensorMap₂ : ∀ {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g'),
    HEq (hom₂ (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))))
      (N.monoidal.tensor.map₂ (hom₂ η ×ₘ hom₂ θ : (hom f ×ₘ hom g) ⟶ (hom f' ×ₘ hom g')))
  map_tensorIdIso : ∀ a b : M.carrier,
    HEq (hom₂ (M.monoidal.tensorIdIso a b).hom) (N.monoidal.tensorIdIso (obj a) (obj b)).hom
  map_tensorMapComp : ∀ {a a' a'' b b' b'' : M.carrier} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b''),
    HEq (hom₂ (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom)
      (N.monoidal.tensor.mapComp (hom f ×ₘ hom g) (hom f' ×ₘ hom g')).hom
  map_associator : ∀ a b c : M.carrier,
    HEq (hom (M.monoidal.assocApp a b c)) (N.monoidal.assocApp (obj a) (obj b) (obj c)) ∧
    HEq (hom (M.monoidal.assocInvApp a b c)) (N.monoidal.assocInvApp (obj a) (obj b) (obj c)) ∧
    HEq (hom₂ (M.monoidal.assocUnitIso a b c).hom)
      (N.monoidal.assocUnitIso (obj a) (obj b) (obj c)).hom ∧
    HEq (hom₂ (M.monoidal.assocCounitIso a b c).hom)
      (N.monoidal.assocCounitIso (obj a) (obj b) (obj c)).hom
  map_assocNat : ∀ {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    HEq (hom₂ (M.monoidal.assocNat f g h).hom) (N.monoidal.assocNat (hom f) (hom g) (hom h)).hom
  map_pentagonator : ∀ a b c d : M.carrier,
    HEq (hom₂ (M.monoidal.pentagonator.app a b c d).hom)
      (N.monoidal.pentagonator.app (obj a) (obj b) (obj c) (obj d)).hom
  map_leftUnitor : ∀ a : M.carrier,
    HEq (hom (M.monoidal.tensorUnit.lApp a)) (N.monoidal.tensorUnit.lApp (obj a)) ∧
    HEq (hom (M.monoidal.tensorUnit.leftUnitor.inv.app a))
      (N.monoidal.tensorUnit.leftUnitor.inv.app (obj a)) ∧
    HEq (hom₂ (M.monoidal.tensorUnit.leftUnitor.unit.hom.as.app a))
      (N.monoidal.tensorUnit.leftUnitor.unit.hom.as.app (obj a)) ∧
    HEq (hom₂ (M.monoidal.tensorUnit.leftUnitor.counit.hom.as.app a))
      (N.monoidal.tensorUnit.leftUnitor.counit.hom.as.app (obj a))
  map_leftUnitorNat : ∀ {a a' : M.carrier} (f : a ⟶ a'),
    HEq (hom₂ (M.monoidal.tensorUnit.lNat f).hom) (N.monoidal.tensorUnit.lNat (hom f)).hom
  map_rightUnitor : ∀ a : M.carrier,
    HEq (hom (M.monoidal.tensorUnit.rApp a)) (N.monoidal.tensorUnit.rApp (obj a)) ∧
    HEq (hom (M.monoidal.tensorUnit.rightUnitor.inv.app a))
      (N.monoidal.tensorUnit.rightUnitor.inv.app (obj a)) ∧
    HEq (hom₂ (M.monoidal.tensorUnit.rightUnitor.unit.hom.as.app a))
      (N.monoidal.tensorUnit.rightUnitor.unit.hom.as.app (obj a)) ∧
    HEq (hom₂ (M.monoidal.tensorUnit.rightUnitor.counit.hom.as.app a))
      (N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app (obj a))
  map_rightUnitorNat : ∀ {a a' : M.carrier} (f : a ⟶ a'),
    HEq (hom₂ (M.monoidal.tensorUnit.rNat f).hom) (N.monoidal.tensorUnit.rNat (hom f)).hom
  map_twoUnitors : ∀ a b : M.carrier,
    HEq (hom₂ (M.monoidal.twoUnitors.lambda a b).hom)
      (N.monoidal.twoUnitors.lambda (obj a) (obj b)).hom ∧
    HEq (hom₂ (M.monoidal.twoUnitors.mu a b).hom) (N.monoidal.twoUnitors.mu (obj a) (obj b)).hom ∧
    HEq (hom₂ (M.monoidal.twoUnitors.rho a b).hom) (N.monoidal.twoUnitors.rho (obj a) (obj b)).hom
  map_braiding : ∀ a b : M.carrier,
    HEq (hom (M.symmetric.braiding.bApp a b)) (N.symmetric.braiding.bApp (obj a) (obj b)) ∧
    HEq (hom (M.symmetric.braiding.bInvApp a b)) (N.symmetric.braiding.bInvApp (obj a) (obj b)) ∧
    HEq (hom₂ (M.symmetric.braiding.unit.hom.as.app (a, b)))
      (N.symmetric.braiding.unit.hom.as.app (obj a, obj b)) ∧
    HEq (hom₂ (M.symmetric.braiding.bCounitIso a b).hom)
      (N.symmetric.braiding.bCounitIso (obj a) (obj b)).hom
  map_braidingNat : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    HEq (hom₂ (M.symmetric.braiding.bNat f g).hom) (N.symmetric.braiding.bNat (hom f) (hom g)).hom
  map_hexagonators : ∀ a b c : M.carrier,
    HEq (hom₂ (M.symmetric.hexagonators.hexR a b c).hom)
      (N.symmetric.hexagonators.hexR (obj a) (obj b) (obj c)).hom ∧
    HEq (hom₂ (M.symmetric.hexagonators.hexS a b c).hom)
      (N.symmetric.hexagonators.hexS (obj a) (obj b) (obj c)).hom
  map_syllepsis : ∀ a b : M.carrier,
    HEq (hom₂ (M.symmetric.syllepsis.app a b).hom) (N.symmetric.syllepsis.app (obj a) (obj b)).hom

namespace MonoidalCells

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → (BordismBicat m).carrier}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' : M.carrier}

/-- Equal bordisms, between equal manifolds, have the same points. -/
theorem carrier_congr {X Y X' Y' : (BordismBicat m).carrier} {S : X ⟶ Y} {S' : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (h : HEq S S') : S.carrier = S'.carrier := by
  subst hX hY
  rw [eq_of_heq h]

include K in
/-- The points of the bordism of a tensor product are those of the two bordisms. -/
theorem carrier_tensorHom (f : a ⟶ a') (g : b ⟶ b') :
    (hom (M.monoidal.tensorHom f g)).carrier = ((hom f).carrier ⊕ (hom g).carrier) :=
  carrier_congr (K.map_tensorObj a b) (K.map_tensorObj a' b') (K.map_tensorHom f g)

/-- The inclusion of the bordism of `f` in the bordism of `f ⊗ g`, the disjoint union. -/
def sumInl (f : a ⟶ a') (g : b ⟶ b') :
    (hom f).carrier → (hom (M.monoidal.tensorHom f g)).carrier :=
  cast (by rw [K.carrier_tensorHom f g]) Sum.inl

/-- The inclusion of the bordism of `g` in the bordism of `f ⊗ g`, the disjoint union. -/
def sumInr (f : a ⟶ a') (g : b ⟶ b') :
    (hom g).carrier → (hom (M.monoidal.tensorHom f g)).carrier :=
  cast (by rw [K.carrier_tensorHom f g]) Sum.inr

end MonoidalCells

end BordismB
