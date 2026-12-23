import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.RingTheory.TensorProduct.Basic

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj TensorProduct

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- A homomorphism `f : A → B` of group schemes over `K` is an isogeny if it is surjective and its
kernel `A ×_B Spec K` (the fibre of `f` over the identity section of `B`) is finite over `K`.
See more: milne-intro-shimura-varieties, p. 98, prose.
See more: clay-harmonic-analysis-trace-formula, p. 334 (pdf 346), unnumbered.
Original citation: Milne (2008), Abelian Varieties, §10.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (5.13); Poonen,
Lectures on rational points on curves, Definition 4.1.14.
Original citation: Milne (2008), Abelian Varieties, §7.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (5.2), (5.3);
Genestier, Ngô, Lectures on Shimura varieties.
Catalogue: nt-def-isogenous-abelian-varieties. -/
structure IsIsogeny {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (f : A ⟶ B) : Prop where
  /-- An isogeny is a homomorphism of group schemes. -/
  isMonHom : IsMonHom f
  /-- An isogeny is surjective. -/
  surjective : Surjective f.left
  /-- The kernel of an isogeny is finite over the base field. -/
  isFinite_kernel : IsFinite (pullback.snd f.left η[B].left)

/-- Two group schemes over `K` (in the sources: abelian varieties) are isogenous if there is an
isogeny from the first to the second.
See more: milne-intro-shimura-varieties, p. 98, prose.
See more: clay-harmonic-analysis-trace-formula, p. 334 (pdf 346), unnumbered.
Original citation: Milne (2008), Abelian Varieties, §10.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (5.13); Poonen,
Lectures on rational points on curves, Definition 4.1.14.
Original citation: Milne (2008), Abelian Varieties, §7.
See more: Poonen, Lectures on rational points on curves, Definition 4.1.14; Edixhoven, van der Geer,
Moonen, Abelian Varieties (preliminary version), (5.3); Ribet, Stein, Modular Forms, Hecke
Operators, and Modular Abelian Varieties.
Catalogue: nt-def-isogenous-abelian-varieties. -/
def Isogenous (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B] : Prop :=
  ∃ f : A ⟶ B, IsIsogeny f

/-- An abelian variety `A` over `K` is simple if it is nonzero (`A → Spec K` is not an isomorphism)
and every abelian subvariety, i.e. every homomorphism `B → A` from an abelian variety that is a
closed immersion, is either zero or all of `A`.
See more: milne-intro-shimura-varieties, p. 98, prose.
See more: clay-harmonic-analysis-trace-formula, p. 334 (pdf 346), unnumbered.
Original citation: Milne (2008), Abelian Varieties, §10.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (12.4); Poonen,
Lectures on rational points on curves, Definition 4.1.10.
Catalogue: nt-def-simple-abelian-variety. -/
def IsSimpleAbelianVariety (A : Over (Spec (.of K))) [GrpObj A] : Prop :=
  IsProper A.hom ∧ GeometricallyIntegral A.hom ∧ ¬ IsIso A.hom ∧
    ∀ (B : Over (Spec (.of K))) [GrpObj B], IsProper B.hom → GeometricallyIntegral B.hom →
      ∀ i : B ⟶ A, IsMonHom i → IsClosedImmersion i.left → IsIso B.hom ∨ IsIso i.left

variable (K) in
/-- The geometric point `Spec Kᵃ → Spec K` attached to the algebraic closure of `K`, as an object of
`Over (Spec K)`; morphisms from it to `A` are the points `A(Kᵃ)`.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable abbrev geometricPointOver : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

/-- The adelic Tate module `T_f A = lim_m A(Kᵃ)[m]` of a commutative group scheme `A` over `K`: the
compatible systems `(x_m)_{m ≥ 1}` of points `x_m ∈ A(Kᵃ)` with `x_1 = 1` and `x_{mn}^n = x_m`, the
limit being over `m` ordered by divisibility with transition maps multiplication by `n`. The
condition forces `x_m^m = 1`, so `x_m ∈ A(Kᵃ)[m]`.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable def adelicTateModule (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] :
    Subgroup (ℕ+ → (geometricPointOver K ⟶ A)) where
  carrier := {x | x 1 = 1 ∧ ∀ m n : ℕ+, x (m * n) ^ (n : ℕ) = x m}
  mul_mem' := by
    rintro x y ⟨hx₁, hx⟩ ⟨hy₁, hy⟩
    exact ⟨by simp only [Pi.mul_apply, hx₁, hy₁, _root_.mul_one],
      fun m n => by simp only [Pi.mul_apply, mul_pow, hx, hy]⟩
  one_mem' := ⟨rfl, fun m n => by simp only [Pi.one_apply, one_pow]⟩
  inv_mem' := by
    rintro x ⟨hx₁, hx⟩
    exact ⟨by simp only [Pi.inv_apply, hx₁, inv_one],
      fun m n => by simp only [Pi.inv_apply, inv_pow, hx]⟩

/-- The rational adelic Tate module `V_f A = T_f A ⊗_ℤ ℚ`, written `ℚ ⊗_ℤ T_f A` (with `T_f A`
written additively) so that it is a `ℚ`-module through the left factor.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
abbrev rationalAdelicTateModule (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] : Type u :=
  ℚ ⊗[ℤ] Additive (adelicTateModule A)

/-- The automorphism `Spec σ` of the geometric point `Spec Kᵃ → Spec K` over `K` induced by a
`K`-automorphism `σ ∈ Gal(Kᵃ/K)` of `Kᵃ`.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable def geometricPointOver.galoisHom
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    geometricPointOver K ⟶ geometricPointOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    dsimp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext σ.commutes)

/-- The homomorphism `T_f A → T_f B` induced levelwise by a homomorphism of point groups
`A(Kᵃ) → B(Lᵃ)`.
See more: milne-intro-shimura-varieties, p. 97, prose.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable def adelicTateModule.map {L : Type u} [Field L] {A : Over (Spec (.of K))} [GrpObj A]
    [IsCommMonObj A] {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
    (φ : (geometricPointOver K ⟶ A) →* (geometricPointOver L ⟶ B)) :
    adelicTateModule A →* adelicTateModule B where
  toFun x := ⟨fun m => φ (x.1 m), ⟨by change φ (x.1 1) = 1; rw [x.2.1, map_one], fun m n => by
    change φ (x.1 (m * n)) ^ (n : ℕ) = φ (x.1 m); rw [← map_pow, x.2.2]⟩⟩
  map_one' := Subtype.ext (funext fun _ => map_one φ)
  map_mul' x y := Subtype.ext (funext fun m => map_mul φ (x.1 m) (y.1 m))

/-- The `ℚ`-linear map `V_f A → V_f B` induced by a homomorphism `T_f A → T_f B`.
See more: milne-intro-shimura-varieties, p. 97, prose.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable def rationalAdelicTateModule.map {L : Type u} [Field L] {A : Over (Spec (.of K))}
    [GrpObj A] [IsCommMonObj A] {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
    (f : adelicTateModule A →* adelicTateModule B) :
    rationalAdelicTateModule A →ₗ[ℚ] rationalAdelicTateModule B :=
  (MonoidHom.toAdditive f).toIntLinearMap.baseChange ℚ

/-- The linear action of `Gal(Kᵃ/K)` on `T_f A`: `σ ∈ Gal(Kᵃ/K)` sends a compatible system
`(x_m)` of points `x_m : Spec Kᵃ → A` to `(x_m ∘ Spec σ)`, i.e. `σ` acts on the coordinates of
the points. Each `σ` acts by a group automorphism.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable instance adelicTateModule.instMulDistribMulAction (A : Over (Spec (.of K)))
    [GrpObj A] [IsCommMonObj A] :
    MulDistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (adelicTateModule A) where
  smul σ := adelicTateModule.map ((yonedaMonObj A).map (geometricPointOver.galoisHom σ).op).hom
  one_smul x := Subtype.ext (funext fun m => by
    change geometricPointOver.galoisHom 1 ≫ x.1 m = x.1 m
    convert Category.id_comp (x.1 m)
    ext1
    exact Spec.map_id _)
  mul_smul σ τ x := Subtype.ext (funext fun m => by
    change geometricPointOver.galoisHom (σ * τ) ≫ x.1 m =
      geometricPointOver.galoisHom σ ≫ geometricPointOver.galoisHom τ ≫ x.1 m
    rw [← Category.assoc]
    congr 1
    ext1
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl)
  smul_mul σ :=
    map_mul (adelicTateModule.map ((yonedaMonObj A).map (geometricPointOver.galoisHom σ).op).hom)
  smul_one σ :=
    map_one (adelicTateModule.map ((yonedaMonObj A).map (geometricPointOver.galoisHom σ).op).hom)

/-- The profinite topology on `T_f A = lim_m A(Kᵃ)[m]`: the inverse-limit topology, i.e. the
subspace topology from the product `∏_{m ≥ 1} A(Kᵃ)` of the point groups, each discrete. (For an
abelian variety each `A(Kᵃ)[m]` is finite, so `T_f A` is profinite.) It needs no `Ẑ`.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
instance adelicTateModule.instTopologicalSpace (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] : TopologicalSpace (adelicTateModule A) :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace ℕ+ _ fun _ => ⊥)

/-- The linear action of `Gal(Kᵃ/K)` on `V_f A = ℚ ⊗_ℤ T_f A`, induced from the action on `T_f A`
through `rationalAdelicTateModule.map`: `σ (q ⊗ x) = q ⊗ σx`. Each `σ` acts by a `ℚ`-linear map
(`rationalAdelicTateModule.instSMulCommClass`).
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
noncomputable instance rationalAdelicTateModule.instDistribMulAction (A : Over (Spec (.of K)))
    [GrpObj A] [IsCommMonObj A] :
    DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (rationalAdelicTateModule A) where
  smul σ := rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ σ)
  one_smul v := by
    change rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ 1) v = v
    induction v using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul q x =>
      rw [rationalAdelicTateModule.map, LinearMap.baseChange_tmul]
      exact congrArg (q ⊗ₜ[ℤ] ·) (Additive.toMul.injective
        (one_smul (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (Additive.toMul x)))
    | add v w hv hw => rw [map_add, hv, hw]
  mul_smul σ τ v := by
    change rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ (σ * τ)) v =
      rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ σ)
        (rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ τ) v)
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul q x =>
      simp only [rationalAdelicTateModule.map, LinearMap.baseChange_tmul]
      exact congrArg (q ⊗ₜ[ℤ] ·) (Additive.toMul.injective (mul_smul σ τ (Additive.toMul x)))
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
  smul_zero σ := map_zero (rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ σ))
  smul_add σ := map_add (rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ σ))

/-- `Gal(Kᵃ/K)` acts on `V_f A` by `ℚ`-linear maps: `σ (q v) = q (σ v)`.
See more: milne-intro-shimura-varieties, p. 97, prose.
Catalogue: nt-con-adelic-tate-module. -/
instance rationalAdelicTateModule.instSMulCommClass (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] :
    SMulCommClass (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ℚ (rationalAdelicTateModule A) where
  smul_comm σ q v :=
    (rationalAdelicTateModule.map (MulDistribMulAction.toMonoidHom _ σ)).map_smul q v

/-- The endomorphisms of a commutative group scheme `A` that are homomorphisms, as a subgroup of
`Hom(A, A)` under the pointwise group law.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
def endHomSubgroup (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] :
    Subgroup (A ⟶ A) where
  carrier := {f | IsMonHom f}
  mul_mem' {f g} (hf : IsMonHom f) (hg : IsMonHom g) := by
    change IsMonHom (f * g); rw [Hom.mul_def]; infer_instance
  one_mem' := by change IsMonHom (1 : A ⟶ A); rw [Hom.one_def]; infer_instance
  inv_mem' {f} (hf : IsMonHom f) := by change IsMonHom f⁻¹; infer_instance

/-- The endomorphism ring `End(A)` of a commutative group scheme `A`: the homomorphisms `A → A`,
with addition the pointwise group law of `A` and multiplication composition, `f * g = f ∘ g`.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
def EndHom (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] : Type u :=
  Additive (endHomSubgroup A)

namespace EndHom

variable {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]

/-- The additive group of `End(A)`: the pointwise group law of `A`, written additively.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable instance : AddCommGroup (EndHom A) := inferInstanceAs (AddCommGroup (Additive _))

/-- The morphism `A → A` underlying an element of `End(A)`.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
def hom (f : EndHom A) : A ⟶ A := (Additive.toMul f : endHomSubgroup A)

/-- The morphism underlying an element of `End(A)` is a homomorphism.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
instance (f : EndHom A) : IsMonHom f.hom := (Additive.toMul f).2

/-- A homomorphism `A → A` as an element of `End(A)`.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def mk (f : A ⟶ A) [IsMonHom f] : EndHom A := Additive.ofMul ⟨f, ‹_›⟩

/-- Elements of `End(A)` are determined by their underlying morphisms.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
@[ext]
theorem ext {f g : EndHom A} (h : f.hom = g.hom) : f = g :=
  Additive.toMul.injective (Subtype.ext h)

/-- The ring structure on `End(A)`: multiplication is composition, `f * g = f ∘ g`.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable instance : Ring (EndHom A) where
  __ := (inferInstance : AddCommGroup (EndHom A))
  mul f g := mk (g.hom ≫ f.hom)
  one := mk (𝟙 A)
  mul_assoc f g h := ext (Category.assoc h.hom g.hom f.hom).symm
  one_mul f := ext (Category.comp_id f.hom)
  mul_one f := ext (Category.id_comp f.hom)
  left_distrib f g h := ext (MonObj.mul_comp g.hom h.hom f.hom)
  right_distrib f g h := ext (MonObj.comp_mul h.hom f.hom g.hom)
  zero_mul f := ext (MonObj.comp_one f.hom)
  mul_zero f := ext (MonObj.one_comp f.hom)

end EndHom

/-- The endomorphism algebra `End⁰(A) = End(A) ⊗ ℚ` of a commutative group scheme `A`, written
`ℚ ⊗_ℤ End(A)`; a `ℚ`-algebra.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
abbrev EndRat (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] : Type u :=
  ℚ ⊗[ℤ] EndHom A

/-- An action of a field `E` on a commutative group scheme `A`: a ring homomorphism
`i : E → End⁰(A)`.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
abbrev EndAction (E : Type*) [Field E] (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] :=
  E →+* EndRat A

variable {L : Type u} [Field L]

/-- The base change `A^τ = A ×_{Spec K} Spec L` of a scheme over `K` along a field homomorphism
`τ : K → L`, which turns a `K`-scheme into an `L`-scheme.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable abbrev baseChange (τ : K →+* L) (A : Over (Spec (.of K))) : Over (Spec (.of L)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom τ))).obj A

/-- The group structure on `A^τ` induced by that of `A` (base change is monoidal).
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable instance instGrpObjBaseChange (τ : K →+* L) (A : Over (Spec (.of K))) [GrpObj A] :
    GrpObj (baseChange τ A) :=
  Functor.grpObjObj

/-- The base change `A^τ` of a commutative group scheme is commutative. Stated against the group
structure `instGrpObjBaseChange`, so that `T_f(A^τ)` and `V_f(A^τ)` carry their module instances.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable instance instIsCommMonObjBaseChange (τ : K →+* L) (A : Over (Spec (.of K)))
    [GrpObj A] [IsCommMonObj A] : IsCommMonObj (baseChange τ A) :=
  Functor.isCommMonObj_obj

/-- The base change `τα : A^τ → B^τ` of a morphism `α : A → B` along `τ : K → L`.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable abbrev baseChangeMap (τ : K →+* L) {A B : Over (Spec (.of K))} (α : A ⟶ B) :
    baseChange τ A ⟶ baseChange τ B :=
  (Over.pullback (Spec.map (CommRingCat.ofHom τ))).map α

/-- The ring homomorphism `End(A) → End(A^τ)`, `α ↦ τα`, given by base change along `τ : K → L`.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def EndHom.baseChange (τ : K →+* L) (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] : EndHom A →+* EndHom (baseChange τ A) where
  toFun f := mk (baseChangeMap τ f.hom)
  map_one' := ext (CategoryTheory.Functor.map_id (Over.pullback _) A)
  map_mul' f g := ext (CategoryTheory.Functor.map_comp (Over.pullback _) g.hom f.hom)
  map_zero' := ext (CategoryTheory.Functor.map_one (X := A) (M := A) (Over.pullback _))
  map_add' f g := ext (CategoryTheory.Functor.map_mul (Over.pullback _) f.hom g.hom)

/-- The ring homomorphism `End⁰(A) → End⁰(A^τ)` induced by base change along `τ : K → L`.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def EndRat.baseChange (τ : K →+* L) (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] : EndRat A →+* EndRat (baseChange τ A) :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) (EndHom.baseChange τ A).toIntAlgHom).toRingHom

/-- The base change `τ(A, i) = (A^τ, τi)` of an `E`-action along `τ : K → L`, with
`(τi)(e) = τ(i(e))`: the composite `E → End⁰(A) → End⁰(A^τ)`.
See more: milne-intro-shimura-varieties, p. 108, prose.
See more: clay-harmonic-analysis-trace-formula, p. 342, prose
(Statement of the main theorem of complex multiplication).
See more: clay-harmonic-analysis-trace-formula, p. 342, unnumbered (before Theorem 11.2).
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def EndAction.baseChange {E : Type*} [Field E] (τ : K →+* L)
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] (i : EndAction E A) :
    EndAction E (baseChange τ A) :=
  (EndRat.baseChange τ A).comp i

/-- A chosen embedding `Kᵃ → Lᵃ` of algebraic closures extending `τ : K → L`
(`IsAlgClosed.lift`).
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def algebraicClosureLift (τ : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := ((algebraMap L (AlgebraicClosure L)).comp τ).toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

/-- The chosen embedding `Kᵃ → Lᵃ` extends `τ : K → L`.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
theorem algebraicClosureLift_comp_algebraMap (τ : K →+* L) :
    (algebraicClosureLift τ).comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp τ := by
  let := ((algebraMap L (AlgebraicClosure L)).comp τ).toAlgebra
  exact RingHom.ext (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K)
    (M := AlgebraicClosure L)).commutes

/-- The morphism `Spec σ : Spec Lᵃ → Spec Kᵃ` over `Spec K` induced by an embedding
`σ : Kᵃ → Lᵃ` extending `τ : K → L`, from the geometric point of `L` (viewed over `K` through
`Spec τ`) to the geometric point of `K`.
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def geometricPointOver.baseChangeHom (τ : K →+* L)
    (σ : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : σ.comp (algebraMap K _) = (algebraMap L _).comp τ) :
    (Over.map (Spec.map (CommRingCat.ofHom τ))).obj (geometricPointOver L) ⟶
      geometricPointOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ)) (by
    dsimp
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h])

/-- The homomorphism `A(Kᵃ) → A^τ(Lᵃ)`, `P ↦ P^τ`, along an embedding `σ : Kᵃ → Lᵃ` extending
`τ : K → L`: `P^τ` is the point of the pullback `A^τ = A ×_{Spec K} Spec L` with components
`P ∘ Spec σ : Spec Lᵃ → A` and `Spec Lᵃ → Spec L` (universal property of the pullback, as the
adjunction `Over.map ⊣ Over.pullback`).
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def pointsBaseChange (τ : K →+* L) (σ : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : σ.comp (algebraMap K _) = (algebraMap L _).comp τ) (A : Over (Spec (.of K)))
    [GrpObj A] : (geometricPointOver K ⟶ A) →* (geometricPointOver L ⟶ baseChange τ A) :=
  ((yonedaMonObj (baseChange τ A)).map
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom τ))).unit.app
        (geometricPointOver L)).op).hom.comp
    ((Functor.homMonoidHom (Over.pullback (Spec.map (CommRingCat.ofHom τ)))).comp
      ((yonedaMonObj A).map (geometricPointOver.baseChangeHom τ σ h).op).hom)

/-- The homomorphism `τ : T_f(A) → T_f(A^τ)` induced by base change along `τ : K → L` and an
embedding `σ : Kᵃ → Lᵃ` extending it (for `σ` take `algebraicClosureLift τ`).
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def adelicTateModule.baseChange (τ : K →+* L)
    (σ : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : σ.comp (algebraMap K _) = (algebraMap L _).comp τ) (A : Over (Spec (.of K)))
    [GrpObj A] [IsCommMonObj A] : adelicTateModule A →* adelicTateModule (baseChange τ A) :=
  adelicTateModule.map (pointsBaseChange τ σ h A)

/-- The `ℚ`-linear map `τ : V_f(A) → V_f(A^τ)` induced by base change along `τ : K → L` and an
embedding `σ : Kᵃ → Lᵃ` extending it (for `σ` take `algebraicClosureLift τ`).
See more: milne-intro-shimura-varieties, p. 108, prose.
Catalogue: nt-con-base-change-of-an-abelian-variety-with-e-action-along-a-fiel. -/
noncomputable def rationalAdelicTateModule.baseChange (τ : K →+* L)
    (σ : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : σ.comp (algebraMap K _) = (algebraMap L _).comp τ) (A : Over (Spec (.of K)))
    [GrpObj A] [IsCommMonObj A] :
    rationalAdelicTateModule A →ₗ[ℚ] rationalAdelicTateModule (baseChange τ A) :=
  rationalAdelicTateModule.map (adelicTateModule.baseChange τ σ h A)

end AlgebraicGeometry
