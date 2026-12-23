import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.EllipticCurve

attribute [local instance] grpObj

/-- The moduli stack of elliptic curves: the category of pairs `(R, E)` of a ring `R` and an
elliptic curve `E` over `R`, fibred over the opposite of the category of rings by `(R, E) ↦ R`. The
maps are cartesian and preserve zero, so the fibre over `R` is the groupoid of elliptic curves over
`R`.
See more: Lurie, Elliptic Cohomology I, Remark 2.4.2.
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
See more: Lurie, A survey of elliptic cohomology, p. 28, prose (§4.1).
Catalogue: ht-def-moduli-stack-of-elliptic-curves. -/
abbrev moduliStack : BasedCategory.{u, u + 1} CommRingCat.{u}ᵒᵖ where
  obj := Total.{u}
  p :=
    { obj X := op X.R
      map f := (Total.Hom.ring f).op
      map_id _ := rfl
      map_comp _ _ := rfl }

/-- `Spec R[ε] → Spec R`, the dual numbers `R[ε] = R ⊕ Rε` over `R`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbers (R : CommRingCat.{u}) : Over (Spec R) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))))

/-- `Spec R → Spec R[ε]`, from `ε ↦ 0`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def dualNumbersFst (R : CommRingCat.{u}) : Over.mk (𝟙 (Spec R)) ⟶ dualNumbers R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = 𝟙 (Spec R)
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))

/-- `Spec R[ε] → Spec R[ε]` over `Spec R`, from `ε ↦ rε`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def dualNumbersScale {R : CommRingCat.{u}} (r : R) : dualNumbers R ⟶ dualNumbers R :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (r • LinearMap.id : R →ₗ[R] R)).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun x => TrivSqZeroExt.map_inl _ x)))

/-- `A → A[ε]`, the inclusion of `A` into the dual numbers.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersInl (A : CommRingCat.{u}) : A ⟶ .of (DualNumber A) :=
  CommRingCat.ofHom (algebraMap A (DualNumber A))

/-- `A[ε] → A`, `ε ↦ 0`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersFstHom (A : CommRingCat.{u}) : CommRingCat.of (DualNumber A) ⟶ A :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom

/-- `A[ε] → A[ε]`, `ε ↦ sε`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersScaleHom {A : CommRingCat.{u}} (s : A) :
    CommRingCat.of (DualNumber A) ⟶ .of (DualNumber A) :=
  CommRingCat.ofHom (TrivSqZeroExt.map (s • LinearMap.id : A →ₗ[A] A)).toRingHom

/-- `A[ε] → B[ε]`, `a + a'ε ↦ h(a) + h(a')ε`, along a ring map `h : A → B`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def dualNumbersMap {A B : CommRingCat.{u}} (h : A ⟶ B) :
    CommRingCat.of (DualNumber A) ⟶ .of (DualNumber B) :=
  CommRingCat.ofHom
    { toFun x := TrivSqZeroExt.inl (h x.fst) + TrivSqZeroExt.inr (h x.snd)
      map_one' := by
        simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, map_one, map_zero,
          TrivSqZeroExt.inl_one, TrivSqZeroExt.inr_zero, add_zero]
      map_mul' x y := by
        ext <;> simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, map_mul, map_add, zero_add, mul_comm, add_comm]
      map_zero' := by
        simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, map_zero,
          TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
      map_add' x y := by
        ext <;> simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_add, add_zero,
          zero_add] }

/-- `A[ε₁, ε₂] = A ⊕ Aε₁ ⊕ Aε₂` (all products of the `εᵢ` zero), which carries a pair of
tangent vectors.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersPair (A : CommRingCat.{u}) : CommRingCat.{u} :=
  .of (TrivSqZeroExt A (A × A))

/-- `A[ε₁, ε₂] → A[ε]`, `ε₁ ↦ ε`, `ε₂ ↦ 0`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersPr₁ (A : CommRingCat.{u}) : dualNumbersPair A ⟶ .of (DualNumber A) :=
  CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.fst A A A)).toRingHom

/-- `A[ε₁, ε₂] → A[ε]`, `ε₁ ↦ 0`, `ε₂ ↦ ε`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersPr₂ (A : CommRingCat.{u}) : dualNumbersPair A ⟶ .of (DualNumber A) :=
  CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.snd A A A)).toRingHom

/-- `A[ε₁, ε₂] → A[ε]`, `ε₁, ε₂ ↦ ε`; precomposing with it adds tangent vectors.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev dualNumbersAdd (A : CommRingCat.{u}) : dualNumbersPair A ⟶ .of (DualNumber A) :=
  CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.fst A A A + LinearMap.snd A A A)).toRingHom

variable {R : CommRingCat.{u}}

open scoped MonObj in
/-- Helper (values at `S = R`): `Lie E = ker(E(R[ε]) → E(R))` with its group law, the maps
`Spec R[ε] → E` over `Spec R` restricting to the zero section along `ε ↦ 0`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def tangentSpace (E : EllipticCurve R) : Subgroup (dualNumbers R ⟶ E.obj.right) where
  carrier := {x | dualNumbersFst R ≫ x = 1}
  one_mem' := MonObj.comp_one _
  mul_mem' := fun {x y} hx hy => by
    change dualNumbersFst R ≫ (x * y) = 1
    rw [MonObj.comp_mul, hx.out, hy.out, mul_one]
  inv_mem' := fun {x} hx => by
    change dualNumbersFst R ≫ x⁻¹ = 1
    rw [GrpObj.comp_inv, hx.out, inv_one]

/-- `Lie_E(S) = ker(E(S[ε]) → E(S))` for an `R`-algebra `S`: the maps `x : Spec S[ε] → E`
over `Spec R` whose restriction along `ε ↦ 0` is the zero section.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def lie (E : EllipticCurve R) (S : Under R) :
    Set (Spec (.of (DualNumber S)) ⟶ E.obj.right.left) :=
  {x | x ≫ E.obj.right.hom = Spec.map (S.hom ≫ dualNumbersInl S.right) ∧
    Spec.map (dualNumbersFstHom S.right) ≫ x = Spec.map S.hom ≫ E.obj.hom.left}

/-- The `R`-module `ω_E` of invariant differentials of an elliptic curve `E` over `R`, the value at
`E` of the line bundle `ω` on the moduli stack. An invariant differential is given as a linear form
on the tangent vectors at zero: a family of maps `ℓ_S : Lie_E(S) → S` for all `R`-algebras `S` that
is additive, compatible with the multiplication by elements of `S`, and natural in `S`. -/
def hodge (E : EllipticCurve R) : Submodule R (∀ S : Under R, E.lie S → S) where
  carrier := {ℓ |
    (∀ (S : Under R) (s : S) (x y : E.lie S), y.1 = Spec.map (dualNumbersScaleHom s) ≫ x.1 →
      ℓ S y = s * ℓ S x) ∧
    (∀ (S : Under R) (z : Spec (dualNumbersPair S.right) ⟶ E.obj.right.left) (x y w : E.lie S),
      x.1 = Spec.map (dualNumbersPr₁ S.right) ≫ z → y.1 = Spec.map (dualNumbersPr₂ S.right) ≫ z →
      w.1 = Spec.map (dualNumbersAdd S.right) ≫ z → ℓ S w = ℓ S x + ℓ S y) ∧
    (∀ (S S' : Under R) (h : S ⟶ S') (x : E.lie S) (y : E.lie S'),
      y.1 = Spec.map (dualNumbersMap h.right) ≫ x.1 → ℓ S' y = h.right (ℓ S x))}
  zero_mem' := ⟨fun _ s _ _ _ => (mul_zero s).symm, fun _ _ _ _ _ _ _ _ => (add_zero 0).symm,
    fun _ _ h _ _ _ => (map_zero h.right.hom).symm⟩
  add_mem' := fun {a b} ha hb => ⟨fun S s x y h => by
      simp only [Pi.add_apply, ha.1 S s x y h, hb.1 S s x y h, mul_add],
    fun S z x y w h₁ h₂ h₃ => by
      simp only [Pi.add_apply, ha.2.1 S z x y w h₁ h₂ h₃, hb.2.1 S z x y w h₁ h₂ h₃]; ring,
    fun S S' h x y hy => by
      simp only [Pi.add_apply, ha.2.2 S S' h x y hy, hb.2.2 S S' h x y hy, map_add]⟩
  smul_mem' := fun c ℓ hℓ => ⟨fun S s x y h => by
      simp only [Pi.smul_apply, hℓ.1 S s x y h, mul_smul_comm],
    fun S z x y w h₁ h₂ h₃ => by
      simp only [Pi.smul_apply, hℓ.2.1 S z x y w h₁ h₂ h₃, smul_add],
    fun S S' h x y hy => by
      simp only [Pi.smul_apply, hℓ.2.2 S S' h x y hy, Algebra.smul_def]
      rw [map_mul]; congr 1; exact ((CommRingCat.toAlgHom h).commutes c).symm⟩

/-- A map `f : (R', E') → (R, E)` of `Mc` carries `Lie_{E'}(S)` to `Lie_E(S)` for an
`R'`-algebra `S` (regarded as an `R`-algebra), by composing with `E' → E`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def lieMap {X Y : Total.{u}} (f : Y ⟶ X) (S : Under Y.R) (x : Y.E.lie S) :
    X.E.lie ((Under.map f.ring).obj S) :=
  ⟨x.1 ≫ f.map, by
    change (x.1 ≫ f.map) ≫ _ = Spec.map (f.ring ≫ S.hom ≫ dualNumbersInl S.right)
    rw [Category.assoc, f.isPullback.w, ← Category.assoc, x.2.1, ← Spec.map_comp],
   by
    change Spec.map (dualNumbersFstHom S.right) ≫ x.1 ≫ f.map = Spec.map (f.ring ≫ S.hom) ≫ _
    rw [← Category.assoc, x.2.2, Category.assoc, f.zero_comp, ← Category.assoc,
      ← Spec.map_comp]⟩

/-- The base-change map `ω_E → ω_{E'}` of `ω` along `f : (R', E') → (R, E)`, semilinear over
`R → R'`: `(f^*ℓ)_S(x) = ℓ_S(x ≫ f)`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def hodgeMap {X Y : Total.{u}} (f : Y ⟶ X) : X.E.hodge →ₛₗ[f.ring.hom] Y.E.hodge where
  toFun ℓ := ⟨fun S x => ℓ.1 ((Under.map f.ring).obj S) (lieMap f S x),
    fun S s x y h => ℓ.2.1 _ s (lieMap f S x) (lieMap f S y) (by
      change y.1 ≫ f.map = _; rw [h, Category.assoc]; rfl),
    fun S z x y w h₁ h₂ h₃ => ℓ.2.2.1 _ (z ≫ f.map) _ _ _
      (by change x.1 ≫ f.map = _; rw [h₁, Category.assoc]; rfl)
      (by change y.1 ≫ f.map = _; rw [h₂, Category.assoc]; rfl)
      (by change w.1 ≫ f.map = _; rw [h₃, Category.assoc]; rfl),
    fun S S' h x y hy => ℓ.2.2.2 _ _ ((Under.map f.ring).map h) (lieMap f S x) (lieMap f S' y)
      (by change y.1 ≫ f.map = _; rw [hy, Category.assoc]; rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The structure sheaf `O_{M_{1,1}}` on `U` lifted to `Type (u + 1)`,
`(R, E) ↦ ULift R`. `ω_E` lives in `Type (u + 1)` (it quantifies over all `R`-algebras), and
Mathlib's tensor product of presheaves of modules needs the ring and the modules in one universe.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
abbrev uliftStructurePresheaf : EtaleSite.{u}ᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj X := .of (ULift.{u + 1} X.unop.obj.R)
  map f := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    ((structurePresheaf.map f).hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ω` as a presheaf of modules over the structure sheaf `O_{M_{1,1}}` on the étale site `U`:
`(R, E) ↦ ω_E`, with the base-change maps `hodgeMap`. The ring is `ULift R`
(`uliftStructurePresheaf`), in the universe of `ω_E`, so Mathlib's monoidal structure on presheaves
of modules applies: `ω^{⊗k}` is `hodgePresheaf ⊗ ⋯ ⊗ hodgePresheaf`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
def hodgePresheaf : PresheafOfModules.{u + 1} (uliftStructurePresheaf.{u} ⋙ forget₂ _ _) where
  obj X := ModuleCat.of (ULift.{u + 1} X.unop.obj.R) X.unop.obj.E.hodge
  map {X Y} f := ModuleCat.semilinearMapAddEquiv (uliftStructurePresheaf.map f).hom
    (ModuleCat.of (ULift.{u + 1} X.unop.obj.R) X.unop.obj.E.hodge)
    (ModuleCat.of (ULift.{u + 1} Y.unop.obj.R) Y.unop.obj.E.hodge)
    { hodgeMap f.unop.hom with map_smul' := fun r ℓ => (hodgeMap f.unop.hom).map_smul' r.down ℓ }
  map_id X := by
    refine ModuleCat.hom_ext (DFunLike.ext _ _ fun ℓ =>
      Subtype.ext (funext fun S => funext fun x => ?_))
    change ℓ.1 S ⟨x.1 ≫ 𝟙 _, _⟩ = ℓ.1 S x
    congr 1
  map_comp f g := by
    refine ModuleCat.hom_ext (DFunLike.ext _ _ fun ℓ =>
      Subtype.ext (funext fun S => funext fun x => ?_))
    exact congrArg (ℓ.1 _) (Subtype.ext (Category.assoc _ _ _).symm)

end AlgebraicGeometry.EllipticCurve
