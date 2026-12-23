import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Tate
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Basic
import Canon.InfinityCat.ClassifyingDiagram
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TensorProduct.Maps

universe u

open CategoryTheory Opposite Simplicial TensorProduct

noncomputable section

/-- `M_BT(R) = BT^p(R)^≃`, the moduli stack of p-divisible groups at a connective `E∞`-ring `R`: the
space of p-divisible groups over `R` and their equivalences.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.2.1.
Catalogue: ht-def-moduli-stack-of-p-divisible-groups. -/
def EInfinityRingSpace.pDivisibleModuli {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}
    (R₀ : R.Pi0Ring) (p : ℕ) [Fact p.Prime] : SSet.{u + 1} :=
  InfinityCat.core (ComplementaryLemmas.pDivisibleGroups R₀ p)

namespace ComplementaryLemmas.LineBundle

open WeierstrassCurve

section

variable (R L : Type u) [CommRing R] [AddCommGroup L] [Module R L]

/-- `L^{⊗n}` for a line bundle `L`: the part of degree `n` of the symmetric algebra. -/
def power (n : ℕ) : Submodule R (SymmetricAlgebra R L) :=
  LinearMap.range (SymmetricAlgebra.ι R L) ^ n

variable {R L} in
theorem mul_mem_power {a b : SymmetricAlgebra R L} {m n : ℕ} (ha : a ∈ power R L m)
    (hb : b ∈ power R L n) : a * b ∈ power R L (m + n) := by
  rw [power, pow_add]
  exact Submodule.mul_mem_mul ha hb

/-- The coordinate changes `x = x' + r`, `y = y' + s x' + t` with `s ∈ L`, `r ∈ L^{⊗2}` and
`t ∈ L^{⊗3}`. -/
def changes : Subgroup (VariableChange (SymmetricAlgebra R L)) where
  carrier := {C | C.u = 1 ∧ C.s ∈ power R L 1 ∧ C.r ∈ power R L 2 ∧ C.t ∈ power R L 3}
  one_mem' := ⟨rfl, zero_mem _, zero_mem _, zero_mem _⟩
  mul_mem' {C D} hC hD := by
    rw [Set.mem_ofPred_eq, VariableChange.mul_def, hC.1, hD.1]
    simp only [one_mul, mul_one, one_pow, Units.val_one, true_and]
    exact ⟨add_mem hC.2.1 hD.2.1, add_mem hC.2.2.1 hD.2.2.1,
      add_mem (add_mem hC.2.2.2 (mul_mem_power hC.2.2.1 hD.2.1)) hD.2.2.2⟩
  inv_mem' {C} hC := by
    rw [Set.mem_ofPred_eq, VariableChange.inv_def, hC.1]
    simp only [inv_one, mul_one, one_pow, Units.val_one, true_and]
    exact ⟨neg_mem hC.2.1, neg_mem hC.2.2.1, sub_mem (mul_mem_power hC.2.2.1 hC.2.1) hC.2.2.2⟩

end

variable {R S T L M N : Type u} [CommRing R] [CommRing S] [CommRing T] [AddCommGroup L]
  [AddCommGroup M] [AddCommGroup N] [Module R L] [Module S M] [Module T N]

/-- The map of symmetric algebras that a semilinear map induces. -/
def map (f : R →+* S) (g : L →+ M) (h : ∀ r x, g (r • x) = f r • g x) :
    SymmetricAlgebra R L →+* SymmetricAlgebra S M :=
  letI := ((algebraMap S (SymmetricAlgebra S M)).comp f).toAlgebra
  (SymmetricAlgebra.lift (R := R) (A := SymmetricAlgebra S M)
    { toFun x := SymmetricAlgebra.ι S M (g x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' r x := by
        rw [h, map_smul, Algebra.smul_def, Algebra.smul_def]
        rfl }).toRingHom

variable {f : R →+* S} {g : L →+ M} (h : ∀ r x, g (r • x) = f r • g x)

@[simp]
theorem map_ι (x : L) : map f g h (SymmetricAlgebra.ι R L x) = SymmetricAlgebra.ι S M (g x) :=
  letI := ((algebraMap S (SymmetricAlgebra S M)).comp f).toAlgebra
  SymmetricAlgebra.lift_ι_apply (R := R) (A := SymmetricAlgebra S M) _ x

@[simp]
theorem map_algebraMap (r : R) : map f g h (algebraMap R _ r) = algebraMap S _ (f r) :=
  letI := ((algebraMap S (SymmetricAlgebra S M)).comp f).toAlgebra
  AlgHom.commutes (R := R) (B := SymmetricAlgebra S M) _ r

theorem hom_ext {A : Type*} [CommRing A] {φ ψ : SymmetricAlgebra R L →+* A}
    (h₀ : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (h₁ : ∀ x, φ (SymmetricAlgebra.ι R L x) = ψ (SymmetricAlgebra.ι R L x)) : φ = ψ := by
  refine RingHom.ext fun a => ?_
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact h₀ r
  | ι x => exact h₁ x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem map_id (h : ∀ (r : R) (x : L), AddMonoidHom.id L (r • x) = RingHom.id R r • x) :
    map (RingHom.id R) (AddMonoidHom.id L) h = RingHom.id _ :=
  hom_ext (map_algebraMap h) (map_ι h)

theorem map_map {f' : S →+* T} {g' : M →+ N} (h' : ∀ r x, g' (r • x) = f' r • g' x)
    (h'' : ∀ r x, g'.comp g (r • x) = f'.comp f r • g'.comp g x) :
    (map f' g' h').comp (map f g h) = map (f'.comp f) (g'.comp g) h'' :=
  hom_ext (fun r => by simp) fun x => by simp

theorem map_mem {n : ℕ} {a : SymmetricAlgebra R L} (ha : a ∈ power R L n) :
    map f g h a ∈ power S M n := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => exact map_algebraMap h r ▸ Submodule.algebraMap_mem _
  | add x y i _ _ hx hy => exact map_add (map f g h) x y ▸ add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨y, rfl⟩ := hm
    rw [map_mul, map_ι, power, pow_succ']
    exact Submodule.mul_mem_mul ⟨_, rfl⟩ hx

theorem map_mem_changes {C : VariableChange (SymmetricAlgebra R L)} (hC : C ∈ changes R L) :
    C.map (map f g h) ∈ changes S M :=
  ⟨by rw [VariableChange.map, hC.1, map_one], map_mem h hC.2.1, map_mem h hC.2.2.1,
    map_mem h hC.2.2.2⟩

end ComplementaryLemmas.LineBundle

namespace WeierstrassCurve

open ComplementaryLemmas LineBundle

/-- An object of `M_weier`: a commutative ring `R`, a line bundle `L` on `Spec R` and a Weierstrass
equation `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` with `aᵢ ∈ L^{⊗i}`. The curve has a Weierstrass
equation over `R` itself when `L` is trivial; in general it has one locally on `Spec R`.
See more: Behrens, Topological automorphic forms, Example 1.6.3 (p. 25).
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
structure Family where
  /-- The base ring. -/
  R : CommRingCat.{u}
  /-- The line bundle; its sections are the invariant differentials of the curve. -/
  L : ModuleCat.{u} R
  /-- `L` is a line bundle. -/
  [invertible : Module.Invertible R L]
  /-- The Weierstrass equation. -/
  W : WeierstrassCurve (SymmetricAlgebra R L)
  /-- `aᵢ ∈ L^{⊗i}`. -/
  mem_power : W.a₁ ∈ power R L 1 ∧ W.a₂ ∈ power R L 2 ∧ W.a₃ ∈ power R L 3 ∧
    W.a₄ ∈ power R L 4 ∧ W.a₆ ∈ power R L 6

/-- A map `(S, L', W') → (R, L, W)`: a ring map `f : R → S`, an isomorphism `S ⊗ L → L'` and a
coordinate change `x = x' + r`, `y = y' + s x' + t` that carries `f_*W` to `W'`.
See more: Behrens, Topological automorphic forms, Example 1.6.3 (p. 25).
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
@[ext]
structure Family.Hom (X Y : Family.{u}) where
  /-- The ring map `Y.R → X.R`. -/
  ring : Y.R ⟶ X.R
  /-- The map of line bundles. -/
  line : Y.L →+ X.L
  /-- The map of line bundles is linear over the ring map. -/
  line_smul : ∀ (r : Y.R) (x : Y.L), line (r • x) = ring.hom r • line x
  /-- The map `X.R ⊗ Y.L → X.L` is onto; both sides are line bundles, so it is bijective. -/
  span_line : Submodule.span X.R (Set.range line) = ⊤
  /-- The coordinate change over `X.R`. -/
  change : VariableChange (SymmetricAlgebra X.R X.L)
  /-- The coordinate change is homogeneous, with `u = 1`; the scaling by `u` is in `line`. -/
  change_mem : change ∈ changes X.R X.L
  /-- The coordinate change carries the base change of `Y.W` to `X.W`. -/
  smul_map : change • Y.W.map (LineBundle.map ring.hom line line_smul) = X.W

/-- The category of Weierstrass curves over varying rings; the coordinate change of
`(f, C) ≫ (g, D)` is `C · f_*D`. -/
instance : Category Family.{u} where
  Hom := Family.Hom
  id X := {
    ring := 𝟙 X.R
    line := .id _
    line_smul _ _ := rfl
    span_line := Submodule.eq_top_iff'.2 fun x => Submodule.subset_span ⟨x, rfl⟩
    change := 1
    change_mem := one_mem _
    smul_map := by
      rw [one_smul]
      exact (congrArg X.W.map (LineBundle.map_id _)).trans X.W.map_id }
  comp {X Y Z} f g := {
    ring := g.ring ≫ f.ring
    line := f.line.comp g.line
    line_smul r x := by
      rw [AddMonoidHom.comp_apply, g.line_smul, f.line_smul]
      rfl
    span_line := by
      refine top_unique (f.span_line.ge.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ Submodule.span Y.R (Set.range g.line) := g.span_line ▸ trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, rfl⟩ := hy
        exact Submodule.subset_span ⟨z, rfl⟩
      | zero => exact f.line.map_zero ▸ zero_mem _
      | add y z _ _ hy hz => exact f.line.map_add y z ▸ add_mem hy hz
      | smul r y _ hy => exact f.line_smul r y ▸ Submodule.smul_mem _ _ hy
    change := f.change * g.change.map (LineBundle.map _ _ f.line_smul)
    change_mem := mul_mem f.change_mem (map_mem_changes f.line_smul g.change_mem)
    smul_map := by
      rw [← f.smul_map, ← g.smul_map, mul_smul, ← WeierstrassCurve.map_variableChange,
        WeierstrassCurve.map_map, LineBundle.map_map]
      rfl }
  id_comp f := Family.Hom.ext (Category.comp_id _) (AddMonoidHom.id_comp _) <|
    (one_mul _).trans <| (congrArg f.change.map (LineBundle.map_id _)).trans f.change.map_id
  comp_id f := Family.Hom.ext (Category.id_comp _) (AddMonoidHom.comp_id _) <|
    (congrArg (f.change * ·) (map_one (VariableChange.mapHom _))).trans (mul_one _)
  assoc f g h := Family.Hom.ext (Category.assoc _ _ _).symm (AddMonoidHom.comp_assoc _ _ _) <| by
    change _ * h.change.map _ = f.change * VariableChange.mapHom _ (g.change * h.change.map _)
    rw [map_mul, ← mul_assoc]
    exact congrArg (_ * ·) (congrArg h.change.map
      (LineBundle.map_map g.line_smul f.line_smul _).symm)

/-- `M_weier`: Weierstrass curves fibred over `CommRingᵒᵖ` by `(R, L, W) ↦ R`. The fibre over `R` is
the groupoid of the curves that have a Weierstrass equation locally on `Spec R`. Where `L` is
trivial, its maps are the coordinate changes `x = u²x' + r`, `y = u³y' + u²sx' + t`.
See more: Behrens, Topological automorphic forms, Example 1.6.3 (p. 25).
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
abbrev moduliStack : BasedCategory.{u, u + 1} CommRingCat.{u}ᵒᵖ where
  obj := Family.{u}
  p := { obj X := op X.R, map f := (Family.Hom.ring f).op, map_id _ := rfl, map_comp _ _ := rfl }

end WeierstrassCurve

namespace AddCommGrpCat

/-- The pointwise kernel `c ↦ ker(α_c)` of `α : F ⟶ G`, group-valued functors.
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
def natKer {C : Type*} [Category C] {F G : C ⥤ AddCommGrpCat.{u}} (α : F ⟶ G) :
    C ⥤ AddCommGrpCat.{u} where
  obj c := AddCommGrpCat.of (α.app c).hom.ker
  map f := AddCommGrpCat.ofHom (((F.map f).hom.comp (AddSubgroup.subtype _)).codRestrict _
    fun x => by
      have h := congr_arg (fun g => g.hom x.1) (α.naturality f)
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, h,
        (AddMonoidHom.mem_ker).1 x.2, map_zero])
  map_id c := by
    ext x
    simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_comp,
      ConcreteCategory.hom_ofHom, AddMonoidHom.codRestrict_apply, AddSubgroup.subtype_apply,
      Subtype.coe_eta, AddMonoidHom.id_apply]
  map_comp f g := by
    ext x
    simp only [Functor.map_comp, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp, AddSubgroup.coe_subtype,
      Function.comp_apply]

end AddCommGrpCat

namespace CommAlgCat

variable {R : Type u} [CommRing R]

/-- An `R`-module as a right `R`-module by the same action (so `R ⊕ M` is commutative).
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
scoped instance moduleOp (M : ModuleCat.{u} R) : Module Rᵐᵒᵖ M :=
  Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)

/-- The right and left actions of `R` on `M` agree.
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
scoped instance isCentralScalar (M : ModuleCat.{u} R) : IsCentralScalar R M := ⟨fun _ _ => rfl⟩

/-- `M ↦ R ⊕ M`, the trivial square-zero extension, as a commutative `R`-algebra.
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
def sqZeroExtFunctor : ModuleCat.{u} R ⥤ CommAlgCat.{u} R where
  obj M := of R (TrivSqZeroExt R M)
  map f := ofHom (TrivSqZeroExt.map f.hom)
  map_id M := by
    ext x <;> simp only [ModuleCat.hom_id, TrivSqZeroExt.map_id, ofHom_id, hom_id,
      AlgHom.toLinearMap_id, LinearMap.restrictScalars_self, LinearMap.id_comp,
      TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
  map_comp f g := by
    ext x <;> simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom,
      LinearMap.restrictScalars_self, TrivSqZeroExt.map_comp_inrHom, LinearMap.coe_comp,
      Function.comp_apply, TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, hom_comp, AlgHom.comp_toLinearMap, AlgHom.coe_toLinearMap,
      TrivSqZeroExt.map_inr]

/-- The projections `R ⊕ M → R`, a natural transformation to the constant functor `R`.
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
def sqZeroExtFst : sqZeroExtFunctor ⟶ (Functor.const (ModuleCat.{u} R)).obj (of R R) where
  app M := ofHom (TrivSqZeroExt.fstHom R R M)
  naturality _ _ f := by
    ext x
    simp only [Functor.const_obj_obj, sqZeroExtFunctor, hom_comp, ConcreteCategory.hom_ofHom,
      TrivSqZeroExt.fstHom_comp_map, Functor.const_obj_map, Category.comp_id]

/-- `T_e(Y; M) = ker(Y(R ⊕ M) → Y(R))`: the tangent space at the identity of a group functor `Y`
on `R`-algebras with coefficients in `M`, natural in the `R`-module `M`.
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
abbrev tangentAtIdentity (Y : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) :
    ModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  AddCommGrpCat.natKer (Functor.whiskerRight sqZeroExtFst Y)

/-- `ω = e*L_{X/Spec R}` for a group `X` over `R` (identity `e`, points `Y` on discrete algebras):
an `R`-module with `Hom_R(ω, M) ≅ ker(Y(R ⊕ M) → Y(R))` natural in `M` (cotangent complex at `e`).
See more: Lurie, Elliptic Cohomology I, Proposition 2.1.2 (p. 21, embedded notation).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
structure InvariantDifferentials (Y : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) where
  /-- The module `ω`. -/
  cotangent : ModuleCat.{u} R
  /-- `Hom_R(ω, M) ≅ ker(Y(R ⊕ M) → Y(R))`, natural in `M`. -/
  corepresents : preadditiveCoyoneda.obj (op cotangent) ≅ tangentAtIdentity Y

/-- `A ↦ A ⊗_R (R ⊕ N) = A ⊕ (A ⊗_R N)`, a trivial square-zero extension of `A`.
See more: Lurie, Elliptic Cohomology I, p. 135, prose (within the proof of Proposition 7.2.1).
Catalogue: ht-con-e-n-functor. -/
def sqZeroBaseChange (N : ModuleCat.{u} R) : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj A := of R (A ⊗[R] TrivSqZeroExt R N)
  map f := ofHom (Algebra.TensorProduct.map f.hom (AlgHom.id R _))
  map_id A := by
    ext <;> simp only [hom_id, Algebra.TensorProduct.map_id, ofHom_id, AlgHom.id_comp,
      Algebra.TensorProduct.includeLeft_apply, AlgHom.comp_toLinearMap,
      AlgHom.toLinearMap_restrictScalars, AlgHom.toLinearMap_id, LinearMap.restrictScalars_self,
      Algebra.TensorProduct.toLinearMap_includeRight, AlgebraTensorModule.mk_apply,
      LinearMap.id_comp, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      TrivSqZeroExt.inrHom_apply]
  map_comp f g := by
    ext <;> simp only [hom_comp, ConcreteCategory.hom_ofHom,
      Algebra.TensorProduct.map_comp_includeLeft, AlgHom.coe_comp, Function.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul,
      id_eq, Algebra.TensorProduct.map_restrictScalars_comp_includeRight, AlgHom.comp_id,
      Algebra.TensorProduct.toLinearMap_includeRight, AlgebraTensorModule.mk_apply,
      LinearMap.restrictScalars_self, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
      TrivSqZeroExt.inrHom_apply, AlgHom.comp_toLinearMap, AlgHom.toLinearMap_restrictScalars,
      Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id, AlgebraTensorModule.map_tmul,
      AlgHom.toLinearMap_apply, map_one, LinearMap.id_coe]

/-- The projections `A ⊕ (A ⊗_R N) → A`, `a ⊗ x ↦ a · fst x`.
See more: Lurie, Elliptic Cohomology I, p. 135, prose (within the proof of Proposition 7.2.1).
Catalogue: ht-con-e-n-functor. -/
def sqZeroRetraction (N : ModuleCat.{u} R) : sqZeroBaseChange N ⟶ 𝟭 (CommAlgCat.{u} R) where
  app A := ofHom (Algebra.TensorProduct.lift (AlgHom.id R A)
    ((Algebra.ofId R A).comp (TrivSqZeroExt.fstHom R R N)) fun _ _ => Commute.all _ _)
  naturality _ _ f := CommAlgCat.hom_ext <| by
    apply Algebra.TensorProduct.ext <;> ext <;>
      simp only [Functor.id_obj, sqZeroBaseChange, hom_comp, ConcreteCategory.hom_ofHom,
        AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.TensorProduct.lift_tmul,
        TrivSqZeroExt.fstHom_apply, map_one, mul_one,
        Functor.id_map, AlgHom.comp_toLinearMap, AlgHom.toLinearMap_restrictScalars,
        Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
        LinearMap.restrictScalars_self, Algebra.TensorProduct.toLinearMap_includeRight,
        AlgebraTensorModule.mk_apply, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.inrHom_apply,
        AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
        TrivSqZeroExt.fst_inr, map_zero, mul_zero]

/-- `E_N : A ↦ fib(Y(A ⊕ (A ⊗_R N)) → Y(A)) = ker(Y(A ⊗_R (R ⊕ N)) → Y(A))` for a group functor
`Y` on `R`-algebras (the functor of points of a strict abelian variety) and an `R`-module `N`.
See more: Lurie, Elliptic Cohomology I, p. 135, prose (within the proof of Proposition 7.2.1).
Catalogue: ht-con-e-n-functor. -/
abbrev sqZeroFibre (Y : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (N : ModuleCat.{u} R) :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} :=
  AddCommGrpCat.natKer (Functor.whiskerRight (sqZeroRetraction N) Y)

end CommAlgCat
