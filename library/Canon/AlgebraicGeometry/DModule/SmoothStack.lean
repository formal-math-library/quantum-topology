import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Sites.SheafOfTypes

noncomputable section

open CategoryTheory Opposite

universe u v w
namespace Algebra

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- An Ω-complex on the affine variety `Spec A` over `k` (BD §7.2; the equivalent form of
§7.11.12): `A`-modules `F^i` with additive `k`-linear `d : F^i → F^{i+1}`, `d² = 0`, such that
`d` is a differential operator of order `≤ 1`: `[[d, a], b] = 0`, and the `Ω¹`-action
`da ↦ [d, a]` squares to zero, `[d, a] ∘ [d, a] = 0`, so that `Ω_A = ⋀ Ω¹_A` acts (this is
automatic when `2` is invertible, as over BD's `ℂ`). `A` is not assumed smooth. The building
block of `Ω`-complexes on charts of a smooth stack.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.3.1–7.3.2, p. 245, prose.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
structure OmegaComplex where
  /-- The term `F^i`, an `A`-module. -/
  X : ℤ → ModuleCat.{u} A
  /-- The differential `d : F^i → F^{i+1}`. -/
  d (i : ℤ) : X i →+ X (i + 1)
  d_d (i : ℤ) (x : X i) : d (i + 1) (d i x) = 0
  d_algebraMap (i : ℤ) (c : k) (x : X i) :
    d i (algebraMap k A c • x) = algebraMap k A c • d i x
  order_le_one (i : ℤ) (a b : A) (x : X i) :
    d i (a • b • x) - a • d i (b • x) - b • d i (a • x) + a • b • d i x = 0
  /-- `[d, a] ∘ [d, a] = 0`, where `[d, a] x = d (a x) - a d x` is the action of `da`. -/
  commutator_commutator (i : ℤ) (a : A) (x : X i) :
    d (i + 1) (a • (d i (a • x) - a • d i x)) - a • d (i + 1) (d i (a • x) - a • d i x) = 0

namespace OmegaComplex

variable {k A}

/-- A morphism of Ω-complexes on `Spec A`: `A`-linear maps `F^i → G^i` commuting with `d`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.3.1–7.3.2, p. 245, prose.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
@[ext]
structure Hom (F G : OmegaComplex k A) where
  /-- The component in degree `i`. -/
  f (i : ℤ) : F.X i ⟶ G.X i
  comm (i : ℤ) (x : F.X i) : (f (i + 1)).hom (F.d i x) = G.d i ((f i).hom x)

/-- The category `C(Spec A, Ω)` of Ω-complexes (closed degree-zero morphisms).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.3.1–7.3.2, p. 245.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
instance : Category (OmegaComplex k A) where
  Hom := Hom
  id F := ⟨fun _ => 𝟙 _, fun _ _ => rfl⟩
  comp α β := ⟨fun i => Hom.f α i ≫ Hom.f β i, fun i x => by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Hom.comm]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The push-forward `f_·` along `f : Spec A → Spec B` given by `φ : B →ₐ[k] A` (affine, so
`f_·` is exact): the same complex, `B` acting through `φ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.2.8.
Catalogue: rt-con-pull-back-functor-complexes-along-morphism-smooth-varieties. -/
def pushforward (φ : B →ₐ[k] A) : OmegaComplex k A ⥤ OmegaComplex k B where
  obj F :=
    { X := fun i => (ModuleCat.restrictScalars φ.toRingHom).obj (F.X i)
      d := F.d
      d_d := F.d_d
      d_algebraMap := fun i c x => by
        change F.d i (φ (algebraMap k B c) • x) = φ (algebraMap k B c) • F.d i x
        rw [φ.commutes]
        exact F.d_algebraMap i c x
      order_le_one := fun i a b x => F.order_le_one i (φ a) (φ b) x
      commutator_commutator := fun i a x => F.commutator_commutator i (φ a) x }
  map α := ⟨fun i => (ModuleCat.restrictScalars φ.toRingHom).map (Hom.f α i), Hom.comm α⟩
  map_id F := Hom.ext (funext fun i => (ModuleCat.restrictScalars φ.toRingHom).map_id (F.X i))
  map_comp _ _ :=
    Hom.ext (funext fun _ => (ModuleCat.restrictScalars φ.toRingHom).map_comp _ _)

end OmegaComplex
end Algebra

namespace AlgebraicGeometry

open Algebra.OmegaComplex (pushforward)

/-- An Ω-complex on a smooth stack `Y` with (310): a DG `Ω_Y`-module on `Y_sm`, quasi-coherent
over `O_Y`, read on a site `(𝒞, J)` of affine objects `U` of `Y_sm` with rings `O(U)`. It is an
Ω-complex `F_U` on each `U` with `Ω`-linear restrictions `F_U → f_· F_V` for `f : V ⟶ U`,
functorial and Cartesian (BD p. 245, Remark: a Cartesian section of `C(Y_sm, Ω)`): each
restriction is a universal arrow from `F_U` to `f_·`, i.e. the map `f_Ω^· F_U → F_V` adjoint to
it is an isomorphism; the terms `U ↦ F_U^i` are `J`-sheaves.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.3.1–7.3.2, p. 245.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
structure OmegaComplex (k : Type u) [CommRing k] {𝒞 : Type v} [Category.{w} 𝒞]
    (J : GrothendieckTopology 𝒞) (O : 𝒞ᵒᵖ ⥤ CommAlgCat.{u} k) where
  /-- The Ω-complex `F_U` on the chart `U`. -/
  obj (U : 𝒞) : Algebra.OmegaComplex k (O.obj (op U))
  /-- The restriction along `f : V ⟶ U`, over `O(U) → O(V)`. -/
  res {U V : 𝒞} (f : V ⟶ U) : obj U ⟶ (pushforward (O.map f.op).hom).obj (obj V)
  res_id (U : 𝒞) (i : ℤ) (x : (obj U).X i) :
    (Algebra.OmegaComplex.Hom.f (res (𝟙 U)) i).hom x = x
  res_comp {U V W : 𝒞} (f : V ⟶ U) (g : W ⟶ V) (i : ℤ) (x : (obj U).X i) :
    (Algebra.OmegaComplex.Hom.f (res (g ≫ f)) i).hom x =
      (Algebra.OmegaComplex.Hom.f (res g) i).hom ((Algebra.OmegaComplex.Hom.f (res f) i).hom x)
  /-- Cartesian: `res f` is a universal arrow from `F_U` to `f_·`. -/
  res_universal {U V : 𝒞} (f : V ⟶ U) (G : Algebra.OmegaComplex k (O.obj (op V)))
    (g : obj U ⟶ (pushforward (O.map f.op).hom).obj G) :
    ∃! h : obj V ⟶ G, res f ≫ (pushforward (O.map f.op).hom).map h = g
  isSheaf (i : ℤ) : Presieve.IsSheaf J
    { obj := fun U => ((obj U.unop).X i : Type u)
      map := fun f => TypeCat.ofHom fun x => (Algebra.OmegaComplex.Hom.f (res f.unop) i).hom x
      map_id := fun U => by ext x; exact res_id U.unop i x
      map_comp := fun f g => by ext x; exact res_comp f.unop g.unop i x }

namespace OmegaComplex

variable {k : Type u} [CommRing k] {𝒞 : Type v} [Category.{w} 𝒞]
  {J : GrothendieckTopology 𝒞} {O : 𝒞ᵒᵖ ⥤ CommAlgCat.{u} k}

/-- A morphism of Ω-complexes on `Y`: morphisms `F_U → G_U` of Ω-complexes on the charts,
compatible with the restrictions.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.3.1–7.3.2, p. 245.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
@[ext]
structure Hom (F G : OmegaComplex k J O) where
  /-- The component on the chart `U`. -/
  app (U : 𝒞) : F.obj U ⟶ G.obj U
  naturality {U V : 𝒞} (f : V ⟶ U) :
    F.res f ≫ (pushforward (O.map f.op).hom).map (app V) = app U ≫ G.res f

/-- The category `C(Y, Ω)` of Ω-complexes on `Y` (closed degree-zero morphisms).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.3.1–7.3.2, p. 245.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
instance category : Category (OmegaComplex k J O) where
  Hom := Hom
  id F := ⟨fun _ => 𝟙 _, fun f => by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]⟩
  comp α β := ⟨fun U => Hom.app α U ≫ Hom.app β U, fun f => by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, Hom.naturality, Category.assoc,
      Hom.naturality, Category.assoc]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

end OmegaComplex

end AlgebraicGeometry
