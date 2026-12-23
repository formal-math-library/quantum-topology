import Canon.Algebra.Central.PositiveInvolution.Cone
import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Canon.NumberTheory.ComplexMultiplication.CMType
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u v w

namespace AlgebraicGeometry

variable {K : Type u} [Field K]

/-- The homomorphisms `A → B`, a subgroup of `A ⟶ B` under the pointwise group law of `B`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
def homSubgroup (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B] [IsCommMonObj B] :
    Subgroup (A ⟶ B) where
  carrier := {f | IsMonHom f}
  mul_mem' {f g} (hf : IsMonHom f) (hg : IsMonHom g) := by
    change IsMonHom (f * g); rw [Hom.mul_def]; infer_instance
  one_mem' := by change IsMonHom (1 : A ⟶ B); rw [Hom.one_def]; infer_instance
  inv_mem' {f} (hf : IsMonHom f) := by change IsMonHom f⁻¹; infer_instance

/-- The `ℤ`-module `Hom(A, B)` of homomorphisms `A → B`, written additively.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
def HomGroup (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B] [IsCommMonObj B] : Type u :=
  Additive (homSubgroup A B)

namespace HomGroup

variable {A B C : Over (Spec (.of K))} [GrpObj A] [GrpObj B] [GrpObj C] [IsCommMonObj B]
  [IsCommMonObj C]

/-- The additive group of `Hom(A, B)`: the pointwise group law of `B`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable instance : AddCommGroup (HomGroup A B) :=
  inferInstanceAs (AddCommGroup (Additive _))

/-- The morphism `A → B` underlying an element of `Hom(A, B)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
def hom (f : HomGroup A B) : A ⟶ B := (Additive.toMul f : homSubgroup A B)

/-- The morphism underlying an element of `Hom(A, B)` is a homomorphism.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
instance (f : HomGroup A B) : IsMonHom f.hom := (Additive.toMul f).2

/-- A homomorphism `A → B` as an element of `Hom(A, B)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable def mk (f : A ⟶ B) [IsMonHom f] : HomGroup A B := Additive.ofMul ⟨f, ‹_›⟩

/-- Elements of `Hom(A, B)` are determined by their underlying morphisms.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
@[ext]
theorem ext {f g : HomGroup A B} (h : f.hom = g.hom) : f = g :=
  Additive.toMul.injective (Subtype.ext h)

/-- Composition `Hom(B, C) × Hom(A, B) → Hom(A, C)`, `(g, f) ↦ g ∘ f`, biadditive.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable def comp : HomGroup B C →ₗ[ℤ] HomGroup A B →ₗ[ℤ] HomGroup A C :=
  let φ : HomGroup B C →+ HomGroup A B →+ HomGroup A C :=
    AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (fun f => mk (f.hom ≫ g.hom))
      fun f f' => ext (MonObj.mul_comp f.hom f'.hom g.hom))
      fun g g' => AddMonoidHom.ext fun f => ext (MonObj.comp_mul f.hom g.hom g'.hom)
  LinearMap.mk₂ ℤ (fun g f => φ g f) (fun g g' f => by rw [map_add]; rfl)
    (fun n g f => by rw [map_zsmul]; rfl) (fun g f f' => map_add (φ g) f f')
    (fun n g f => map_zsmul (φ g) n f)

end HomGroup

/-- Abelian varieties over `K` up to `R`-isogeny (zero included), `Hom_R(A, B) = R ⊗_ℤ Hom(A, B)`;
an `R`-isogeny is an isomorphism `A ≅ B` of this `R`-linear category.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
structure IsogenyCategory (K : Type u) [Field K] (R : Type v) [CommRing R] where
  /-- The underlying group scheme over `K`. -/
  toOver : Over (Spec (.of K))
  /-- Its group law. -/ [grpObj : GrpObj toOver]
  /-- It is proper. -/ [isProper : IsProper toOver.hom]
  /-- It is geometrically integral. -/ [geometricallyIntegral : GeometricallyIntegral toOver.hom]

attribute [instance] IsogenyCategory.grpObj IsogenyCategory.isProper
  IsogenyCategory.geometricallyIntegral

namespace IsogenyCategory

variable {R : Type v} [CommRing R]

/-- An abelian variety is commutative.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
instance (A : IsogenyCategory K R) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

/-- Composition `Hom_R(B, C) × Hom_R(A, B) → Hom_R(A, C)`, `(r ⊗ g, s ⊗ f) ↦ rs ⊗ (g ∘ f)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable def compR {A B C : IsogenyCategory K R} :
    R ⊗[ℤ] HomGroup B.toOver C.toOver →ₗ[R]
      R ⊗[ℤ] HomGroup A.toOver B.toOver →ₗ[R] R ⊗[ℤ] HomGroup A.toOver C.toOver :=
  LinearMap.liftBaseChange R (LinearMap.baseChangeHom ℤ R _ _ ∘ₗ HomGroup.comp)

/-- `(r ⊗ g) ∘ (s ⊗ f) = rs ⊗ (g ∘ f)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
@[simp]
theorem compR_tmul {A B C : IsogenyCategory K R} (r s : R) (g : HomGroup B.toOver C.toOver)
    (f : HomGroup A.toOver B.toOver) :
    compR (r ⊗ₜ g) (s ⊗ₜ f) = (r * s) ⊗ₜ HomGroup.mk (f.hom ≫ g.hom) := rfl

/-- The category structure: `Hom_R(A, B) = R ⊗_ℤ Hom(A, B)`, identity `1 ⊗ id_A`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable instance : Category (IsogenyCategory K R) where
  Hom A B := R ⊗[ℤ] HomGroup A.toOver B.toOver
  id A := (1 : R) ⊗ₜ HomGroup.mk (𝟙 A.toOver)
  comp f g := compR g f
  id_comp {A B} (f : R ⊗[ℤ] HomGroup A.toOver B.toOver) := by
    change compR f ((1 : R) ⊗ₜ HomGroup.mk (𝟙 A.toOver)) = f
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul r g =>
      rw [compR_tmul, _root_.mul_one]; exact congrArg _ (HomGroup.ext (Category.id_comp _))
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  comp_id {A B} (f : R ⊗[ℤ] HomGroup A.toOver B.toOver) := by
    change compR ((1 : R) ⊗ₜ HomGroup.mk (𝟙 B.toOver)) f = f
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r g =>
      rw [compR_tmul, _root_.one_mul]; exact congrArg _ (HomGroup.ext (Category.comp_id _))
    | add x y hx hy => rw [map_add, hx, hy]
  assoc {A B C D} (f : R ⊗[ℤ] HomGroup A.toOver B.toOver) (g : R ⊗[ℤ] HomGroup B.toOver C.toOver)
      (h : R ⊗[ℤ] HomGroup C.toOver D.toOver) := by
    change compR h (compR g f) = compR (compR h g) f
    induction h using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add h h' ih ih' => simp only [map_add, LinearMap.add_apply, ih, ih']
    | tmul t c =>
      induction g using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add g g' ih ih' => simp only [map_add, LinearMap.add_apply, ih, ih']
      | tmul s b =>
        induction f using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add f f' ih ih' => simp only [map_add, ih, ih']
        | tmul r a =>
          rw [compR_tmul, compR_tmul, compR_tmul, compR_tmul, _root_.mul_assoc]
          exact congrArg _ (HomGroup.ext (Category.assoc a.hom b.hom c.hom))

/-- The additive group `Hom_R(A, B) = R ⊗_ℤ Hom(A, B)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable instance (A B : IsogenyCategory K R) : AddCommGroup (A ⟶ B) :=
  inferInstanceAs (AddCommGroup (R ⊗[ℤ] HomGroup A.toOver B.toOver))

/-- The `R`-module `Hom_R(A, B) = R ⊗_ℤ Hom(A, B)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable instance (A B : IsogenyCategory K R) : Module R (A ⟶ B) :=
  inferInstanceAs (Module R (R ⊗[ℤ] HomGroup A.toOver B.toOver))

/-- The category of abelian varieties over `K` up to isogeny, with coefficients in `R`, is
preadditive.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable instance : Preadditive (IsogenyCategory K R) where
  add_comp X Y Z f f' g := map_add (compR (A := X) (B := Y) (C := Z) g) f f'
  comp_add X Y Z f g g' := LinearMap.map_add₂ (compR (A := X) (B := Y) (C := Z)) g g' f

/-- The category `IsogenyCategory K R` of abelian varieties up to `R`-isogeny is `R`-linear:
composition is `R`-bilinear.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-category-of-abelian-varieties-up-to-isogeny. -/
noncomputable instance : Linear R (IsogenyCategory K R) where
  smul_comp X Y Z r f g := (compR (A := X) (B := Y) (C := Z) g).map_smul r f
  comp_smul X Y Z f r g := by
    change compR (r • g) f = r • compR g f
    rw [LinearMap.map_smul]
    rfl

end IsogenyCategory

/-- A `B`-abelian variety up to `R`-isogeny, for a `ℚ`-algebra `R` (Kottwitz, §9):
`A` up to `R`-isogeny with a unital ring map `i : B → End(A)` (`ℚ`-linear automatically since
`R ⊇ ℚ`). The hypothesis `[Algebra ℚ R]` is the source's; without it, at `R = ℤ` or `ℤ_(p)`
the unital map `ℚ ⊆ B → End(A)` would invert every nonzero integer in `End(A)`, which (`End(A)`
being finitely generated) leaves only zero objects.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
structure BAbelianVariety (K : Type u) [Field K] (R : Type v) [CommRing R] [Algebra ℚ R]
    (B : Type w) [Ring B] [Algebra ℚ B] where
  /-- The underlying abelian variety up to `R`-isogeny. -/
  toObj : IsogenyCategory K R
  /-- The action `i : B → End(A)`. -/
  action : B →+* End toObj

namespace BAbelianVariety

variable {R : Type v} [CommRing R] [Algebra ℚ R] {B : Type w} [Ring B] [Algebra ℚ B]

/-- `Hom_B(A₁, A₂)`: the `R`-submodule of the `f : A₁ → A₂` with `f ∘ i₁(b) = i₂(b) ∘ f` for all
`b`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
def homB (X Y : BAbelianVariety K R B) : Submodule R (X.toObj ⟶ Y.toObj) where
  carrier := {f | ∀ b : B, X.action b ≫ f = f ≫ Y.action b}
  add_mem' := by
    intro f g hf hg b
    exact (Preadditive.comp_add _ _ _ _ f g).trans ((congrArg₂ (· + ·) (hf b) (hg b)).trans
      (Preadditive.add_comp _ _ _ f g _).symm)
  zero_mem' := fun _ => Limits.comp_zero.trans Limits.zero_comp.symm
  smul_mem' := by
    intro r f hf b
    exact (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (r • ·) (hf b)).trans
      (Linear.smul_comp _ _ _ _ _ _).symm)

/-- The category of `B`-abelian varieties up to `R`-isogeny, with morphisms
`Hom(A₁, A₂) = Hom_B(A₁, A₂)`, the morphisms up to `R`-isogeny commuting with the `B`-actions.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
noncomputable instance : Category (BAbelianVariety K R B) where
  Hom X Y := X.homB Y
  id X := ⟨𝟙 X.toObj, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun b => by
    rw [← Category.assoc, f.2 b, Category.assoc, g.2 b, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The morphism underlying a composite of `B`-homomorphisms is the composite.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
@[simp]
theorem comp_val {X Y Z : BAbelianVariety K R B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X.homB Z).1 = (f : X.homB Y).1 ≫ (g : Y.homB Z).1 := rfl

/-- The additive group `Hom_B(A₁, A₂)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
noncomputable instance (X Y : BAbelianVariety K R B) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (X.homB Y))

/-- The `R`-module `Hom_B(A₁, A₂)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
noncomputable instance (X Y : BAbelianVariety K R B) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (X.homB Y))

/-- The category of `B`-abelian varieties up to `R`-isogeny is preadditive.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
noncomputable instance : Preadditive (BAbelianVariety K R B) where
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- The category of `B`-abelian varieties up to `R`-isogeny is `R`-linear.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
noncomputable instance : Linear R (BAbelianVariety K R B) where
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

end BAbelianVariety

end AlgebraicGeometry

namespace NumberField

section Torus

variable (F : Type) [CommRing F] [Algebra ℚ F] [StarRing F]

/-- The involution `x ↦ x*` of `F ⊗_ℚ R`, acting by `*` on `F` and trivially on `R`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §13, prose, unnumbered.
Catalogue: nt-def-the-q-torus-t-x-f-xx-q-attached-to-a-cm-algebra. -/
noncomputable def tensorStar (R : Type) [CommRing R] [Algebra ℚ R] : F ⊗[ℚ] R →ₐ[ℚ] F ⊗[ℚ] R :=
  Algebra.TensorProduct.map (starRingEnd F).toRatAlgHom (AlgHom.id ℚ R)

/-- The points `T(R) = {x ∈ (F ⊗_ℚ R)ˣ : x x* ∈ Rˣ}` of the torus of a CM-algebra `(F, *)`
(stated for any commutative `ℚ`-algebra with involution).
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §13, prose, unnumbered.
Catalogue: nt-def-the-q-torus-t-x-f-xx-q-attached-to-a-cm-algebra. -/
noncomputable def cmTorusPoints (R : Type) [CommRing R] [Algebra ℚ R] : Subgroup (F ⊗[ℚ] R)ˣ :=
  (Units.map ((Algebra.TensorProduct.includeRight : R →ₐ[ℚ] F ⊗[ℚ] R) : R →* F ⊗[ℚ] R)).range.comap
    (MonoidHom.id _ * Units.map (tensorStar F R : F ⊗[ℚ] R →* F ⊗[ℚ] R))

/-- The `ℚ`-torus `T` of a CM-algebra `F`, `R ↦ T(R)`, a group functor on `ℚ`-algebras.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §13, prose, unnumbered.
Catalogue: nt-def-the-q-torus-t-x-f-xx-q-attached-to-a-cm-algebra. -/
noncomputable def cmTorus : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} where
  obj R := CommGrpCat.of (cmTorusPoints F R)
  map {R S} f := CommGrpCat.ofHom (((Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ F) f.hom
      : F ⊗[ℚ] R →* F ⊗[ℚ] S)).comp (cmTorusPoints F R).subtype).codRestrict _ fun x => by
    obtain ⟨r, hr⟩ := MonoidHom.mem_range.1 (Subgroup.mem_comap.1 x.2)
    have hσ : (Algebra.TensorProduct.map (AlgHom.id ℚ F) f.hom).comp (tensorStar F R) =
        (tensorStar F S).comp (Algebra.TensorProduct.map (AlgHom.id ℚ F) f.hom) :=
      Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
    refine Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨Units.map (f.hom : R →* S) r, ?_⟩)
    refine Units.ext ?_
    have h := congrArg (fun y : (F ⊗[ℚ] R)ˣ =>
      Algebra.TensorProduct.map (AlgHom.id ℚ F) f.hom (y : F ⊗[ℚ] R)) hr
    simp only [Units.coe_map, MonoidHom.coe_coe, MonoidHom.mul_apply, MonoidHom.id_apply,
      MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, Units.val_mul, map_mul,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply] at h ⊢
    rw [h, ← AlgHom.comp_apply, hσ, AlgHom.comp_apply])
  map_id R := CommGrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext (Units.ext (by
    change Algebra.TensorProduct.map (AlgHom.id ℚ F) (AlgHom.id ℚ R)
      ((x : (F ⊗[ℚ] R)ˣ) : F ⊗[ℚ] R) = ((x : (F ⊗[ℚ] R)ˣ) : F ⊗[ℚ] R)
    rw [Algebra.TensorProduct.map_id]; rfl)))
  map_comp {X Y Z} f g := CommGrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext (Units.ext (by
    change Algebra.TensorProduct.map (AlgHom.id ℚ F) (g.hom.comp f.hom)
      ((x : (F ⊗[ℚ] X)ˣ) : F ⊗[ℚ] X) = _
    rw [Algebra.TensorProduct.map_id_comp]; rfl)))

end Torus

section Symplectic

variable {E V : Type*} [Field E] [Algebra ℚ E] [AddCommGroup V] [Module E V]

/-- A symplectic space with CM by `(F, *)` over a field `E` of characteristic `0`: an
`E ⊗_ℚ F`-module `V` (an `E`-space with an `F`-action) with a nondegenerate alternating
`E`-bilinear form satisfying `(xv, w) = (v, x* w)`, and `V` free of rank one over `E ⊗_ℚ F`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §13, prose, unnumbered.
Catalogue: nt-def-symplectic-space-with-cm-by-f-and-isomorphisms-between-them. -/
structure IsSymplecticCMSpace (F : Type) [CommRing F] [Algebra ℚ F] [StarRing F]
    [Module (E ⊗[ℚ] F) V] [IsScalarTower E (E ⊗[ℚ] F) V] (ψ : LinearMap.BilinForm E V) : Prop where
  /-- The form is alternating. -/
  isAlt : LinearMap.BilinForm.IsAlt ψ
  /-- The form is nondegenerate. -/
  nondegenerate : LinearMap.BilinForm.Nondegenerate ψ
  /-- `(xv, w) = (v, x* w)` for `x ∈ F`. -/
  apply_smul_left : ∀ (x : F) (v w : V),
    ψ (((1 : E) ⊗ₜ[ℚ] x) • v) w = ψ v (((1 : E) ⊗ₜ[ℚ] star x) • w)
  /-- `V` is free of rank one over `E ⊗_ℚ F`. -/
  free_rank_one : Nonempty (V ≃ₗ[E ⊗[ℚ] F] E ⊗[ℚ] F)

/-- An isomorphism `(V₁, ψ₁) → (V₂, ψ₂)` of symplectic spaces with CM by `F`: an `E`-linear
isomorphism commuting with `F` (an `E ⊗_ℚ F`-linear one, `E`-linear since the `E`-structures are
those through `E ⊗_ℚ F`) with `ψ₂(fv, fw) = c ψ₁(v, w)`, `c ∈ Eˣ`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §13, prose, unnumbered.
Catalogue: nt-def-symplectic-space-with-cm-by-f-and-isomorphisms-between-them. -/
structure SymplecticCMSpaceIso (F : Type) [CommRing F] [Algebra ℚ F] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (E ⊗[ℚ] F) V₁] [AddCommGroup V₂] [Module (E ⊗[ℚ] F) V₂]
    [Module E V₁] [Module E V₂] [IsScalarTower E (E ⊗[ℚ] F) V₁] [IsScalarTower E (E ⊗[ℚ] F) V₂]
    (ψ₁ : LinearMap.BilinForm E V₁) (ψ₂ : LinearMap.BilinForm E V₂) where
  /-- The underlying `E ⊗_ℚ F`-linear isomorphism. -/
  toLinearEquiv : V₁ ≃ₗ[E ⊗[ℚ] F] V₂
  /-- It carries `ψ₂` to a scalar multiple `c ψ₁`, `c ∈ Eˣ`. -/
  exists_scalar : ∃ c : Eˣ, ∀ v w, ψ₂ (toLinearEquiv v) (toLinearEquiv w) = (c : E) * ψ₁ v w

end Symplectic

end NumberField
