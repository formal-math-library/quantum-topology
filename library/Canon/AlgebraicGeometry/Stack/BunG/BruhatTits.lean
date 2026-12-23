import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj Matrix

namespace AlgebraicGeometry

/-- The constant group scheme `G ×_S C → C` of a group scheme `G → S`, along `p : C → S`
(`S = Spec k` in the source).
See more: heinloth-uniformization-g-bundles, §Introduction, Examples (1).
Catalogue: rt-con-constant-group-scheme-automorphism-group-scheme-torsor. -/
abbrev constantGroupScheme {S G C : Scheme.{u}} (f : G ⟶ S) (p : C ⟶ S) : Over C :=
  Over.mk (pullback.snd f p)

/-- The group law of `G ×_S C`, base-changed from that of `G`.
See more: heinloth-uniformization-g-bundles, §Introduction, Examples (1).
Catalogue: rt-con-constant-group-scheme-automorphism-group-scheme-torsor. -/
instance {S G C : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)] (p : C ⟶ S) :
    GrpObj (constantGroupScheme f p) :=
  Over.grpObjMkPullbackSnd

/-- A homomorphism `i : G → G'` of group schemes over `S` base-changes to a homomorphism
`G ×_S C → G' ×_S C` of constant group schemes over `C` (as for `B ×_k C ⊆ G ×_k C`).
See more: heinloth-uniformization-g-bundles, Definition 22.
Catalogue: rt-def-borel-subgroup-bruhat-tits-group-scheme. -/
instance isMonHom_pullback_map_constantGroupScheme {S G G' C : Scheme.{u}} {f : G ⟶ S}
    {f' : G' ⟶ S} [GrpObj (Over.mk f)] [GrpObj (Over.mk f')] (i : Over.mk f ⟶ Over.mk f')
    [IsMonHom i] (p : C ⟶ S) :
    IsMonHom (M := constantGroupScheme f p) (N := constantGroupScheme f' p)
      ((Over.pullback p).map i) :=
  ((Over.pullback p).mapGrp.map (Grp.homMk (A := .mk (Over.mk f)) (B := .mk (Over.mk f')) i)).hom
    |>.isMonHom_hom

/-- `Aut_𝒢(P/C)` for a `𝒢`-torsor `P → C`: a group scheme `𝒜` over `C` acting on `P` by
`(φ, p) ↦ φ(p)`, commuting with `𝒢`, with `(φ, p) ↦ (φ(p), p)` an isomorphism
`𝒜 ×_C P ≅ P ×_C P`; this characterises `Aut_𝒢(P/C)` up to unique isomorphism.
See more: heinloth-uniformization-g-bundles, §Introduction, Examples (1).
Catalogue: rt-con-constant-group-scheme-automorphism-group-scheme-torsor. -/
structure Scheme.Torsor.AutGroupScheme {C : Scheme.{u}} {𝒢 : Over C} [GrpObj 𝒢]
    (P : Scheme.Torsor 𝒢 (Over.mk (𝟙 C))) where
  /-- The group scheme `𝒜 = Aut_𝒢(P/C)` over `C`. -/
  grp : Over C
  [grpObj : GrpObj grp]
  /-- The tautological action `𝒜 ×_C P → P`, `(φ, p) ↦ φ(p)`. -/
  act : grp ⊗ P.tot ⟶ P.tot
  one_act : MonObj.one ▷ P.tot ≫ act = (λ_ P.tot).hom
  mul_act : MonObj.mul ▷ P.tot ≫ act = (α_ grp grp P.tot).hom ≫ grp ◁ act ≫ act
  act_smul : 𝒢 ◁ act ≫ ModObj.smul (M := 𝒢) (X := P.tot) =
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
      grp ◁ ModObj.smul (M := 𝒢) (X := P.tot) ≫ act
  isIso_act : IsIso (lift act (snd grp P.tot))

attribute [instance] Scheme.Torsor.AutGroupScheme.grpObj

section EvenUnitary
variable {C C' : Scheme.{u}}

/-- The `T`-points of `SU_{C̃/C}(2n) = (Res_{C̃/C} SL_{2n})^σ`, `π : C̃ → C` with deck
transformation `τ` and `σ(g) = (τ^* g)ᵀ⁻¹`: the `g ∈ SL_{2n}(Γ(C̃ ×_C T))` with `τ^*(g) gᵀ = 1`.
See more: heinloth-uniformization-g-bundles, p. 21, item (4), unnumbered construction.
Catalogue: rt-con-even-unitary-group-scheme-su-c-c. -/
def evenUnitarySubgroup (π : C' ⟶ C) (τ : Over.mk π ⟶ Over.mk π) (n : ℕ) (T : Over C) :
    Subgroup (Matrix.SpecialLinearGroup (Fin (2 * n)) Γ((Over.mk π ⊗ T).left, ⊤)) where
  carrier := {g | (τ ▷ T).left.appTop.hom.mapMatrix g.1 * g.1ᵀ = 1}
  one_mem' := by
    simp only [Over.tensorObj_left, Over.mk_left, Over.mk_hom, RingHom.mapMatrix_apply,
      Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_one, map_zero, map_one, Matrix.map_one,
      Matrix.transpose_one, mul_one]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, map_mul,
      Matrix.transpose_mul] at ha hb ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ b.1ᵀ, hb, Matrix.one_mul, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv] at ha ⊢
    rw [RingHom.map_adjugate, Matrix.adjugate_transpose, ← Matrix.adjugate_mul_distrib,
      mul_eq_one_comm.mp ha, Matrix.adjugate_one]

/-- The even unitary group `SU_{C̃/C}(2n)`, as a group functor on `Sch/C`: the fixed points of
`σ = (τ^*)ᵀ⁻¹` in the Weil restriction `T ↦ SL_{2n}(Γ(C̃ ×_C T))` of `SL_{2n}` along `C̃ → C`.
See more: heinloth-uniformization-g-bundles, p. 21, item (4), unnumbered construction.
Catalogue: rt-con-even-unitary-group-scheme-su-c-c. -/
def evenUnitaryGroup (π : C' ⟶ C) (τ : Over.mk π ⟶ Over.mk π) (n : ℕ) :
    (Over C)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (evenUnitarySubgroup π τ n T.unop)
  map {T T'} u := GrpCat.ofHom <| MonoidHom.codRestrict
    ((Matrix.SpecialLinearGroup.map (Over.mk π ◁ u.unop).left.appTop.hom).comp
      (evenUnitarySubgroup π τ n T.unop).subtype) _ fun g => by
    have key : (τ ▷ T'.unop).left.appTop.hom.comp (Over.mk π ◁ u.unop).left.appTop.hom =
        (Over.mk π ◁ u.unop).left.appTop.hom.comp (τ ▷ T.unop).left.appTop.hom := by
      rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
        ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left, whisker_exchange]
    have h2 : (τ ▷ T.unop).left.appTop.hom.mapMatrix g.1.1 * g.1.1ᵀ = 1 := g.2
    have e1 : (τ ▷ T'.unop).left.appTop.hom.mapMatrix
        ((Over.mk π ◁ u.unop).left.appTop.hom.mapMatrix g.1.1) =
        (Over.mk π ◁ u.unop).left.appTop.hom.mapMatrix
          ((τ ▷ T.unop).left.appTop.hom.mapMatrix g.1.1) :=
      Matrix.ext fun i j => RingHom.congr_fun key _
    have e2 : ((Over.mk π ◁ u.unop).left.appTop.hom.mapMatrix g.1.1)ᵀ =
        (Over.mk π ◁ u.unop).left.appTop.hom.mapMatrix g.1.1ᵀ := Matrix.transpose_map.symm
    show (τ ▷ T'.unop).left.appTop.hom.mapMatrix
        ((Over.mk π ◁ u.unop).left.appTop.hom.mapMatrix g.1.1) *
        ((Over.mk π ◁ u.unop).left.appTop.hom.mapMatrix g.1.1)ᵀ = 1
    rw [e1, e2, ← map_mul, h2, map_one]
  map_id T := by
    ext g i j
    simp only [Over.tensorObj_left, Over.mk_left, Over.mk_hom, unop_id, whiskerLeft_id,
      Over.id_left, Scheme.Hom.id_app, CommRingCat.hom_id, ConcreteCategory.hom_ofHom,
      MonoidHom.codRestrict_apply, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_id, RingHom.id_apply,
      GrpCat.hom_id, MonoidHom.id_apply]
  map_comp u v := by
    ext g i j
    simp only [Over.tensorObj_left, Over.mk_left, Over.mk_hom, unop_comp, whiskerLeft_comp,
      Over.comp_left, Scheme.Hom.comp_app, TopologicalSpace.Opens.map_top,
      ConcreteCategory.hom_ofHom, MonoidHom.codRestrict_apply, MonoidHom.coe_comp,
      Subgroup.coe_subtype, Function.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, GrpCat.hom_comp]
    rfl

end EvenUnitary

section Fibres
variable {C : Scheme.{u}}

/-- The geometric point `Spec κ(x)‾ → C` over `x ∈ C`, `κ(x)‾` an algebraic closure of `κ(x)`.
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered, condition (3) of the def.
Catalogue: rt-not-ramification-locus-ram-bruhat-tits-group-scheme. -/
def geometricPointAt (C : Scheme.{u}) (x : C) :
    Spec (.of (AlgebraicClosure (C.residueField x))) ⟶ C :=
  Spec.map (CommRingCat.ofHom (algebraMap (C.residueField x)
    (AlgebraicClosure (C.residueField x)))) ≫ C.fromSpecResidueField x

/-- The geometric fibre `𝒢_x̄ = 𝒢 ×_C Spec κ(x)‾`, a group scheme over `Spec κ(x)‾`.
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered, condition (3) of the def.
Catalogue: rt-not-ramification-locus-ram-bruhat-tits-group-scheme. -/
abbrev geometricFibre (𝒢 : Over C) (x : C) :
    Over (Spec (.of (AlgebraicClosure (C.residueField x)))) :=
  (Over.pullback (geometricPointAt C x)).obj 𝒢

/-- A split reductive model of a group scheme `𝒢` over a field `K`: a split reductive group
`Spec H` over `K` (connected, with a split maximal torus and a big cell) and an isomorphism of
group schemes `𝒢 ≅ Spec H`.
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered, condition (3) of the def.
Catalogue: rt-not-ramification-locus-ram-bruhat-tits-group-scheme. -/
structure SplitReductiveModel {K : Type u} [Field K] (𝒢 : Over (Spec (.of K))) [GrpObj 𝒢] where
  /-- The coordinate Hopf algebra `H` of the model. -/
  H : Type u
  [commRing : CommRing H] [hopfAlgebra : HopfAlgebra K H]
  /-- The roots' index set `ι`, the characters `X = X^*(T)` and the cocharacters `Y = X_*(T)`. -/
  (ι X Y : Type)
  [finite : Finite ι] [addCommGroupX : AddCommGroup X] [addCommGroupY : AddCommGroup Y]
  [finiteX : Module.Finite ℤ X] [finiteY : Module.Finite ℤ Y]
  /-- The split reductive structure on `Spec H`. -/
  split : HopfAlgebra.SplitReductiveGroup K H ι X Y
  /-- The isomorphism `𝒢 ≅ Spec H` over `Spec K`. -/
  iso : 𝒢 ≅ (Spec (.of H)).asOver (Spec (.of K))
  isMonHom : IsMonHom iso.hom

attribute [instance] SplitReductiveModel.commRing SplitReductiveModel.hopfAlgebra
  SplitReductiveModel.finite SplitReductiveModel.addCommGroupX SplitReductiveModel.addCommGroupY
  SplitReductiveModel.finiteX SplitReductiveModel.finiteY

/-- `𝒢_x` is semisimple: the geometric fibre `𝒢_x̄` has a split reductive model whose roots span
`X^*(T) ⊗ ℚ` (the trivial group, with no roots and `X^*(T) = 0`, is semisimple).
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered, condition (3) of the def.
Catalogue: rt-not-ramification-locus-ram-bruhat-tits-group-scheme. -/
def IsGeometricallySemisimpleAt (𝒢 : Over C) [GrpObj 𝒢] (x : C) : Prop :=
  ∃ M : SplitReductiveModel (geometricFibre 𝒢 x), ∀ χ : M.X, ∃ m : ℕ, 0 < m ∧
    m • χ ∈ Submodule.span ℤ (Set.range M.split.rootDatum.root)

/-- `Ram(𝒢) ⊆ C`: the points `x` whose fibre `𝒢_x` is not semisimple.
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered, condition (3) of the def.
Catalogue: rt-not-ramification-locus-ram-bruhat-tits-group-scheme. -/
def ramificationLocus (𝒢 : Over C) [GrpObj 𝒢] : Set C :=
  {x | ¬ IsGeometricallySemisimpleAt 𝒢 x}

/-- `Bad(G) ⊆ C`, the bad points indexing `∏_{x ∈ Bad(G)} X^*(G_x)`: an alias of `Ram(𝒢)`, the
points where `𝒢_x` is not semisimple (a point with `𝒢_x` semisimple has `X^*(𝒢_x) = 0`).
See more: heinloth-uniformization-g-bundles, §6, unnumbered, used without definition in the
statement of the Rapoport–Pappas conjecture.
Catalogue: rt-def-bad. -/
abbrev badLocus (𝒢 : Over C) [GrpObj 𝒢] : Set C := ramificationLocus 𝒢

/-- The image of `i : ℬ → 𝒢` over a field `K` on `R`-points is the Borel `B_b(R)` of a split
reductive model `Spec H` of `𝒢`: for every `K`-algebra `R`, `g ∈ G(R)` lies in the Borel `B(R)`
of the positive roots of a base `b` exactly when `Spec R → Spec H` factors through `ℬ`. `i` need
not be a monomorphism (`fst ≫ i : ℬ ⊗ ℬ → 𝒢` also qualifies); it is a Borel subgroup only for a
monomorphism `i`, as `IsBorelSubgroup.isClosedImmersion` supplies.
See more: heinloth-uniformization-g-bundles, Definition 22.
Catalogue: rt-def-borel-subgroup-bruhat-tits-group-scheme. -/
def IsSplitBorelSubgroup {K : Type u} [Field K] {𝒢 ℬ : Over (Spec (.of K))} [GrpObj 𝒢]
    (i : ℬ ⟶ 𝒢) : Prop :=
  ∃ (M : SplitReductiveModel 𝒢) (b : M.split.rootDatum.Base), ∀ (R : Type u) [CommRing R]
    [Algebra K R] (g : HopfAlgebra.Points K M.H R), g ∈ M.split.borel b R ↔
      ∃ y : (Spec (.of R)).asOver (Spec (.of K)) ⟶ ℬ, y ≫ i ≫ M.iso.hom = Spec.mapMulEquiv g.val

/-- `ℬ ⊆ 𝒢` is a Borel subgroup of the group scheme `𝒢` over the irreducible `C`: a closed
subgroup which is the schematic closure of its generic fibre `ℬ_η` (`ℬ_η → ℬ` is schematically
dominant) and whose geometric generic fibre is a Borel subgroup of `𝒢_η̄`.
See more: heinloth-uniformization-g-bundles, Definition 22.
Catalogue: rt-def-borel-subgroup-bruhat-tits-group-scheme. -/
structure IsBorelSubgroup [IrreducibleSpace C] {𝒢 ℬ : Over C} [GrpObj 𝒢] [GrpObj ℬ]
    (i : ℬ ⟶ 𝒢) [IsMonHom i] : Prop where
  isClosedImmersion : IsClosedImmersion i.left
  ker_eq_bot : (pullback.fst ℬ.hom (C.fromSpecResidueField (genericPoint C))).ker = ⊥
  isSplitBorel : IsSplitBorelSubgroup ((Over.pullback (geometricPointAt C (genericPoint C))).map i)

end Fibres

end AlgebraicGeometry
