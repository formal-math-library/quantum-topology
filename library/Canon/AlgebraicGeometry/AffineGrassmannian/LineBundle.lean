import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Pi.Monoidal

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.AffineGrassmannian

/-- The critical line bundle `L_c`: for `Ad : G → GL(𝔤)`, `f_Ad^* L_det^{-1}` has a unique
rigidified square root. Here: a square root `L_c ⊗ L_c ≅ f(L_detᘁ)` in a monoidal category `C` of
line bundles on `Gr_G`, with a rigidification `e(L_c) ≅ 𝟙` at the base point (`e` the monoidal
fibre functor there, `κ` the rigidification of `f(L_detᘁ)`) such that
`e(L_c) ⊗ e(L_c) ≅ e(L_c ⊗ L_c) ≅ e(f(L_detᘁ)) ≅ 𝟙` is `rigid ⊗ rigid` followed by `𝟙 ⊗ 𝟙 ≅ 𝟙`.
`f = f_Ad^*`, `L_det`, `e` and `κ` are inputs; the inverse `L_det^{-1}` is the right dual.
Uniqueness (up to unique isomorphism, `Gr_G` connected) is a theorem, not part of the data.
See more: zhu-intro-affine-grassmannians, Remark 2.4.4.
Catalogue: rt-con-critical-line-bundle. -/
structure CriticalLineBundle {C C' D : Type*} [Category C] [MonoidalCategory C] [Category C']
    [MonoidalCategory C'] [Category D] [MonoidalCategory D] (f : C' ⥤ C) (e : C ⥤ D) [e.Monoidal]
    (Ldet : C') [HasRightDual Ldet] (κ : e.obj (f.obj Ldetᘁ) ≅ 𝟙_ D)
    extends SquareRoot (f.obj Ldetᘁ) where
  /-- The rigidification `e(L_c) ≅ 𝟙` at the base point. -/
  rigid : e.obj root ≅ 𝟙_ D
  rigid_sq : (rigid.hom ⊗ₘ rigid.hom) ≫ (λ_ (𝟙_ D)).hom =
    (Functor.Monoidal.μIso e root root).hom ≫ e.map iso.hom ≫ κ.hom

namespace CriticalLineBundle

variable {C C' D : Type*} [Category C] [MonoidalCategory C] [Category C'] [MonoidalCategory C']
  [Category D] [MonoidalCategory D] {f : C' ⥤ C} {e : C ⥤ D} [e.Monoidal] {Ldet : C'}
  [HasRightDual Ldet] {κ : e.obj (f.obj Ldetᘁ) ≅ 𝟙_ D}

/-- A morphism of critical line bundles (of rigidified square roots) `c ⟶ c'`: a map
`φ : L_c → L_c'` compatible with the squaring isomorphisms, `(φ ⊗ φ) ≫ iso' = iso`, and with the
rigidifications, `e(φ) ≫ rigid' = rigid`.
See more: zhu-intro-affine-grassmannians, Remark 2.4.4.
Catalogue: rt-con-critical-line-bundle. -/
@[ext]
structure Hom (c c' : CriticalLineBundle f e Ldet κ) where
  /-- The underlying map `L_c → L_c'`. -/
  hom : c.root ⟶ c'.root
  comm_iso : (hom ⊗ₘ hom) ≫ c'.iso.hom = c.iso.hom
  comm_rigid : e.map hom ≫ c'.rigid.hom = c.rigid.hom

/-- The category of critical line bundles (rigidified square roots of `f(L_detᘁ)`), with the
morphisms `CriticalLineBundle.Hom`.
See more: zhu-intro-affine-grassmannians, Remark 2.4.4.
Catalogue: rt-con-critical-line-bundle. -/
instance : Category (CriticalLineBundle f e Ldet κ) where
  Hom := Hom
  id c := ⟨𝟙 _, by rw [id_tensorHom_id, Category.id_comp],
    by rw [CategoryTheory.Functor.map_id, Category.id_comp]⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom,
    by rw [← tensorHom_comp_tensorHom, Category.assoc, ψ.comm_iso, φ.comm_iso],
    by rw [CategoryTheory.Functor.map_comp, Category.assoc, ψ.comm_rigid, φ.comm_rigid]⟩

end CriticalLineBundle

end AlgebraicGeometry.AffineGrassmannian

namespace LinearMap.BilinForm.LagrangianTriple

variable {k V : Type*} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  (T : LagrangianTriple k V)

/-- The diagonal point `(Λ₂, Λ₂)` of a finite-dimensional model `(W; L₊, L₋)` of
`(Λ₁, Λ₂) ∈ OGr(V, B) × OGr(V, B)`: the Lagrangian triple `(W; L₋, L₋)`, at which the Pfaffian
line bundle is normalised. `W` is finite-dimensional (`W = Λ^⊥/Λ`), not the Tate space itself.
See more: zhu-intro-affine-grassmannians, Remark 1.5.10.
Catalogue: rt-con-pfaffian-line-bundle-2. -/
def diagMinus : LagrangianTriple k V :=
  { T with plus := T.minus, orthogonal_plus := T.orthogonal_minus }

/-- The fibre `LPf(Λ₁|Λ₂)` of the Pfaffian line bundle on `OGr(V, B) × OGr(V, B)` (`char k ≠ 2`),
the canonical square root of the restriction of `L_det`, `det(Λ₁|Λ₂)`: on a finite-dimensional
model `(W; L₊, L₋) = (Λ^⊥/Λ; Λ₁/Λ, Λ₂/Λ)` it is `Pf(W; L₊, L₋) ⊗ Pf(W; L₋, L₋)^∨
= det((Λ₁ ∩ Λ₂)/Λ) ⊗ det(Λ₂/Λ)^∨`, Laszlo–Sorger's `Pf = det(L₊ ∩ L₋)` normalised at the diagonal
(so it does not depend on `Λ`, and `LPf(Λ|Λ)` is canonically trivial). `W` must be
finite-dimensional, an instance argument of this declaration: on an infinite-dimensional `L₋`,
`det(L₋)` would be `⋀⁰ = k`.
See more: zhu-intro-affine-grassmannians, Remark 1.5.10.
Catalogue: rt-con-pfaffian-line-bundle-2. -/
abbrev relativePfaffian [FiniteDimensional k V] : Type _ := T.normalizedPfaffian T.diagMinus

/-- The relative determinant line `det(Λ₁|Λ₂)` at `(Λ₁, Λ₂) ∈ OGr(V, B) × OGr(V, B)`, on a
finite-dimensional model `(W; L₊, L₋)`: `det(L₊/(L₊ ∩ L₋)) ⊗ det(L₋/(L₊ ∩ L₋))^∨`, the fibre of
`L_det` restricted to `OGr × OGr`, of which `relativePfaffian` is the canonical square root.
`W` must be finite-dimensional, an instance argument of this declaration.
See more: zhu-intro-affine-grassmannians, Remark 1.5.10.
Catalogue: rt-con-pfaffian-line-bundle-2. -/
abbrev relativeDet [FiniteDimensional k V] : Type _ :=
  TensorProduct k (Module.detLine k (↥T.plus ⧸ (T.plus ⊓ T.minus).comap T.plus.subtype))
    (Module.Dual k (Module.detLine k (↥T.minus ⧸ (T.plus ⊓ T.minus).comap T.minus.subtype)))

end LinearMap.BilinForm.LagrangianTriple

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {Z : Type u} [CommGroup Z]

/-- The morphism (235) `Z → H⁰(GR, O^*)`, `z ↦ f_z⁻¹`, where `f_z(x) = χ_x(z)` for the character
`χ_x = c x ∈ Z^∨` labelling the connected component of `x` (`π₀(GR) ≅ Z^∨`, an input `c`).
See more: beilinson-drinfeld-hitchin, §4.6.9 (Remark).
Catalogue: rt-con-picard-functor-z-torsors-affine-grassmannian. -/
def zAction (c : AffineGrassmannian k H R → (Z →* Rˣ)) :
    Z →* (AffineGrassmannian k H R → Rˣ) where
  toFun z x := (c x z)⁻¹
  map_one' := funext fun x => by simp only [map_one, inv_one, Pi.one_apply]
  map_mul' z w := funext fun x => by simp only [map_mul, mul_inv, Pi.mul_apply]

/-- The fibre at `x ∈ GR(R)` of the `E`-twist `E ×^Z O_GR` of the structure sheaf, `Z` acting on
`O_GR` through `ζ : Z → H⁰(GR, O^*)`: the functions `s : E → R` with `s(z e) = ζ(z)(x)⁻¹ s(e)`.
This is the rule for the coordinate function `e ↦ s(e)` of a point `[e, s(e)]` of `E ×^Z O_GR`,
where `[z e, f] = [e, ζ(z) f]`.
See more: beilinson-drinfeld-hitchin, §4.6.9 (Remark).
Catalogue: rt-con-picard-functor-z-torsors-affine-grassmannian. -/
def twistFibre (ζ : Z →* (AffineGrassmannian k H R → Rˣ)) (E : Action (Type u) Z)
    (x : AffineGrassmannian k H R) : Submodule R (E.V → R) where
  carrier := {s | ∀ z e, s (E.ρ z e) = ((ζ z x)⁻¹ : Rˣ) * s e}
  add_mem' {s t} hs ht := fun z e => by
    rw [Pi.add_apply, Pi.add_apply, hs z e, ht z e, mul_add]
  zero_mem' := fun z e => by rw [Pi.zero_apply, Pi.zero_apply, mul_zero]
  smul_mem' r s hs := fun z e => by
    rw [Pi.smul_apply, Pi.smul_apply, hs z e, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The `Z`-structure (§3.4.4) on line bundles on `GR` (here: families of `R`-modules over the
`R`-points) given by `ζ : Z → H⁰(GR, O^*)`: `z` acts on `L` by `ζ(z)(x)` on the fibre at `x`.
See more: beilinson-drinfeld-hitchin, §4.6.9 (Remark).
Catalogue: rt-con-picard-functor-z-torsors-affine-grassmannian. -/
def zStructure (ζ : Z →* (AffineGrassmannian k H R → Rˣ)) :
    Z →* End (𝟭 (AffineGrassmannian k H R → ModuleCat.{u} R)) where
  toFun z :=
    { app := fun L x => ModuleCat.ofHom ((ζ z x : R) • LinearMap.id)
      naturality := fun L L' f => funext fun x => ModuleCat.hom_ext <| LinearMap.ext fun v => by
        simp only [Functor.id_map, Functor.id_obj, Pi.comp_apply, ModuleCat.hom_comp,
          ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_smul] }
  map_one' := NatTrans.ext <| funext fun L => funext fun x => ModuleCat.hom_ext <|
    LinearMap.ext fun v => by
      simp only [map_one, Pi.one_apply, Units.val_one, one_smul, ModuleCat.hom_ofHom, End.one_def,
        NatTrans.id_app, Pi.id_apply, ModuleCat.hom_id, LinearMap.id_apply]
  map_mul' z w := NatTrans.ext <| funext fun L => funext fun x => ModuleCat.hom_ext <|
    LinearMap.ext fun v => by
      simp only [map_mul, Pi.mul_apply, Units.val_mul, mul_smul, ModuleCat.hom_ofHom]
      rfl

/-- The Picard functor (236) `Z^tors → {line bundles on GR}`, `E ↦ E ×^Z O_GR` (§3.4.7(i) for the
object `O_GR` of the `Z`-category `zStructure ζ`), on the groupoid of `Z`-torsors, fibrewise at the
`R`-points of `GR`: an isomorphism `φ : E ≅ E'` acts by `s ↦ s ∘ φ⁻¹`, so that the automorphism
`z ∈ Z` of a torsor acts on its line bundle by `ζ(z)`. For `ζ = zAction k H c`, this is BD's functor
for the `Z`-action (235).
See more: beilinson-drinfeld-hitchin, §4.6.9 (Remark).
Catalogue: rt-con-picard-functor-z-torsors-affine-grassmannian. -/
def picardFunctor (ζ : Z →* (AffineGrassmannian k H R → Rˣ)) :
    Core (ObjectProperty.FullSubcategory fun E : Action (Type u) Z => E.IsTorsor) ⥤
      (AffineGrassmannian k H R → ModuleCat.{u} R) where
  obj E x := ModuleCat.of R (twistFibre k H ζ E.of.obj x)
  map {E E'} φ x := ModuleCat.ofHom
    { toFun := fun s => ⟨fun e => s.1 (φ.iso.inv.hom.hom e), fun z e => by
        have h := congrArg (fun g => g e) (φ.iso.inv.hom.comm z)
        simp only [types_comp_apply] at h
        beta_reduce
        rw [h]
        exact s.2 z _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id E := funext fun x => ModuleCat.hom_ext <| LinearMap.ext fun s => rfl
  map_comp f g := funext fun x => ModuleCat.hom_ext <| LinearMap.ext fun s => rfl

end AlgebraicGeometry.AffineGrassmannian
