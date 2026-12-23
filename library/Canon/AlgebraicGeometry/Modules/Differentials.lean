import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Elements

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- The right action of `Γ(X, U)` on `Γ(F, U)`, equal to the left one.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.19.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
noncomputable local instance (F : X.Modules) (U : X.Opens) : Module Γ(X, U)ᵐᵒᵖ Γ(F, U) :=
  Module.compHom _ ((RingHom.id Γ(X, U)).fromOpposite mul_comm)

/-- The two actions of `Γ(X, U)` on `Γ(F, U)` agree.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.19.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
local instance (F : X.Modules) (U : X.Opens) : IsCentralScalar Γ(X, U) Γ(F, U) := ⟨fun _ _ => rfl⟩

/-- The square-zero extension `O_X ⋊ F` of `O_X` by an `O_X`-module `F`: the presheaf of
commutative rings `U ↦ Γ(X, U) ⋊ Γ(F, U)`, `(a, m)(b, n) = (ab, an + bm)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.19.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
noncomputable def Modules.trivSqZeroExt (F : X.Modules) : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (TrivSqZeroExt Γ(X, U.unop) Γ(F, U.unop))
  map {U V} i := CommRingCat.ofHom
    { toFun := fun x => (X.presheaf.map i x.fst, F.presheaf.map i x.snd)
      map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
      map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul _ _ _) <| (map_add _ _ _).trans <|
        congrArg₂ (· + ·) (Modules.map_smul F i.unop x.fst y.snd)
          (Modules.map_smul F i.unop y.fst x.snd)
      map_add' := fun _ _ => TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _) }
  map_id U := by
    ext x <;> simp only [op_unop, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      RingHom.id_apply, AddCommGrpCat.hom_id, AddMonoidHom.id_apply, ConcreteCategory.hom_ofHom,
      RingHom.coe_mk, MonoidHom.coe_mk] <;> rfl
  map_comp f g := by
    ext x <;> simp only [op_unop, Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp,
      Function.comp_apply, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
      ConcreteCategory.hom_ofHom, RingHom.coe_mk, MonoidHom.coe_mk] <;> rfl

/-- The projection `p₁ : O_X ⋊ F → O_X`, `(a, m) ↦ a`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.19.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
noncomputable def Modules.trivSqZeroExtFst (F : X.Modules) : F.trivSqZeroExt ⟶ X.presheaf where
  app U := CommRingCat.ofHom
    { toFun := TrivSqZeroExt.fst, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }

/-- A derivation of `X` with coefficients in `F`: a morphism of (pre)sheaves of commutative rings
`f : O_X → O_X ⋊ F` splitting the projection, `p₁ ∘ f = id`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.19.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
structure Derivation (F : X.Modules) where
  /-- The ring map `f : O_X → O_X ⋊ F`. -/
  toHom : X.presheaf ⟶ F.trivSqZeroExt
  /-- `p₁ ∘ f = id`. -/
  toHom_fst : toHom ≫ F.trivSqZeroExtFst = 𝟙 _

/-- An `S`-derivation of `X` (over `q : X ⟶ S`) with coefficients in `F`: a derivation `f` with
`q_* f` a map of `O_S`-algebras, i.e. `f(q^# s) = (q^# s, 0)`; `Der_S(X, F)` is `q.Derivation F`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.19.
Catalogue: ht-def-derivation-relative-with-coefficients-in-a-quasi-coherent-sh. -/
structure Hom.Derivation (q : X ⟶ S) (F : X.Modules) extends X.Derivation F where
  /-- `q_* f` is `O_S`-linear. -/
  over (V : S.Opens) (s : Γ(S, V)) :
    toHom.app (op (q ⁻¹ᵁ V)) (q.app V s) = TrivSqZeroExt.inl (q.app V s)

/-- The sections of `Der_S(X, F)` over `U`: families of additive Leibniz maps `Γ(X, V) → Γ(F, V)`,
`V ≤ U`, compatible with restriction and killing the sections `q^# s` of `O_S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 22, prose.
Catalogue: ht-def-sheaf-of-s-derivations. -/
def Hom.derivationSubgroup (q : X ⟶ S) (F : X.Modules) (U : X.Opens) :
    AddSubgroup (∀ V : X.Opens, (V ⟶ U) → Γ(X, V) →+ Γ(F, V)) where
  carrier := {D | (∀ V i (a b : Γ(X, V)), D V i (a * b) = a • D V i b + b • D V i a) ∧
    (∀ V W i (j : W ⟶ V) a, D W (j ≫ i) (X.presheaf.map j.op a) =
      F.presheaf.map j.op (D V i a)) ∧
    ∀ (T : S.Opens) V i (k : V ⟶ q ⁻¹ᵁ T) s, D V i (X.presheaf.map k.op (q.app T s)) = 0}
  zero_mem' := ⟨fun _ _ _ _ => by
      simp only [Pi.zero_apply, AddMonoidHom.zero_apply, smul_zero, add_zero],
    fun _ _ _ _ _ => by simp only [Pi.zero_apply, AddMonoidHom.zero_apply, map_zero],
    fun _ _ _ _ _ => rfl⟩
  add_mem' {D E} hD hE := ⟨fun V i a b => (congrArg₂ (· + ·) (hD.1 V i a b) (hE.1 V i a b)).trans
      ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (smul_add _ _ _).symm
        (smul_add _ _ _).symm)),
    fun V W i j a => (congrArg₂ (· + ·) (hD.2.1 V W i j a) (hE.2.1 V W i j a)).trans
      (map_add (F.presheaf.map j.op).hom _ _).symm,
    fun T V i k s => (congrArg₂ (· + ·) (hD.2.2 T V i k s) (hE.2.2 T V i k s)).trans (add_zero 0)⟩
  neg_mem' {D} hD := ⟨fun V i a b => (congrArg Neg.neg (hD.1 V i a b)).trans ((neg_add _ _).trans
      (congrArg₂ (· + ·) (smul_neg _ _).symm (smul_neg _ _).symm)),
    fun V W i j a => (congrArg Neg.neg (hD.2.1 V W i j a)).trans
      (map_neg (F.presheaf.map j.op).hom _).symm,
    fun T V i k s => (congrArg Neg.neg (hD.2.2 T V i k s)).trans neg_zero⟩

/-- The scalar action `(r • D)_V = r|_V • D_V` of `Γ(X, U)` on `Der_S(X, F)(U)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 22, prose.
Catalogue: ht-def-sheaf-of-s-derivations. -/
noncomputable instance (q : X ⟶ S) (F : X.Modules) (U : X.Opens) :
    SMul Γ(X, U) (q.derivationSubgroup F U) :=
  ⟨fun r D => ⟨fun V i => AddMonoidHom.mk' (fun a => X.presheaf.map i.op r • D.1 V i a)
      (by simp only [map_add, smul_add, implies_true]), show _ ∧ _ ∧ _ from
    ⟨fun V i a b => by
      rw [AddMonoidHom.mk'_apply, D.2.1]
      simp only [smul_add, smul_comm (X.presheaf.map i.op r)],
    fun V W i j a => by
      rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, D.2.2.1, Modules.map_smul,
        ← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl,
    fun T V i k s => by simp only [AddMonoidHom.mk'_apply, D.2.2.2, smul_zero]⟩⟩⟩

/-- `(r • D)_V = r|_V • D_V`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 22, prose.
Catalogue: ht-def-sheaf-of-s-derivations. -/
@[simp] lemma Hom.derivationSubgroup_smul_apply (q : X ⟶ S) (F : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (D : q.derivationSubgroup F U) (V : X.Opens) (i : V ⟶ U) (a : Γ(X, V)) :
    (r • D).1 V i a = X.presheaf.map i.op r • D.1 V i a := rfl

/-- `Der_S(X, F)(U)` is a `Γ(X, U)`-module.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 22, prose.
Catalogue: ht-def-sheaf-of-s-derivations. -/
noncomputable instance (q : X ⟶ S) (F : X.Modules) (U : X.Opens) :
    Module Γ(X, U) (q.derivationSubgroup F U) where
  one_smul D := Subtype.ext <| funext₂ fun _ _ => AddMonoidHom.ext fun _ => by
    simp only [Hom.derivationSubgroup_smul_apply, map_one, one_smul]
  mul_smul r s D := Subtype.ext <| funext₂ fun _ _ => AddMonoidHom.ext fun _ => by
    simp only [Hom.derivationSubgroup_smul_apply, map_mul, mul_smul]
  smul_zero r := Subtype.ext <| funext₂ fun _ _ => AddMonoidHom.ext fun _ => by
    simp only [Hom.derivationSubgroup_smul_apply, ZeroMemClass.coe_zero, Pi.zero_apply,
      AddMonoidHom.zero_apply, smul_zero]
  smul_add r D E := Subtype.ext <| funext₂ fun _ _ => AddMonoidHom.ext fun _ => by
    simp only [Hom.derivationSubgroup_smul_apply, AddSubgroup.coe_add, Pi.add_apply,
      AddMonoidHom.add_apply, smul_add]
  add_smul r s D := Subtype.ext <| funext₂ fun _ _ => AddMonoidHom.ext fun _ => by
    simp only [Hom.derivationSubgroup_smul_apply, map_add, add_smul, AddSubgroup.coe_add,
      Pi.add_apply, AddMonoidHom.add_apply]
  zero_smul D := Subtype.ext <| funext₂ fun _ _ => AddMonoidHom.ext fun _ => by
    simp only [Hom.derivationSubgroup_smul_apply, map_zero, zero_smul, ZeroMemClass.coe_zero,
      Pi.zero_apply, AddMonoidHom.zero_apply]

/-- The sheaf `Der_S(X, F)` of `S`-derivations (over `q : X ⟶ S`) with coefficients in `F`: the
presheaf of `O_X`-modules `U ↦ Der_S(U, F|_U)`, restriction restricting the family `(D_V)_{V ≤ U}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 22, prose.
Catalogue: ht-def-sheaf-of-s-derivations. -/
noncomputable def Hom.derivations (q : X ⟶ S) (F : X.Modules) : X.PresheafOfModules :=
  letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) (q.derivationSubgroup F U.unop) :=
    inferInstanceAs (Module Γ(X, U.unop) (q.derivationSubgroup F U.unop))
  { obj U := ModuleCat.of _ (q.derivationSubgroup F U.unop)
    map {U U'} i := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
        (ModuleCat.of _ (q.derivationSubgroup F U'.unop)))
      { toFun := fun D => ⟨fun V j => D.1 V (j ≫ i.unop), show _ ∧ _ ∧ _ from
          ⟨fun V j => D.2.1 V _, fun V W j j' => D.2.2.1 V W _ j', fun T V j k => D.2.2.2 T V _ k⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun r D => by
          refine Subtype.ext (funext fun V => funext fun j => AddMonoidHom.ext fun a => ?_)
          exact congrArg (fun c : Γ(X, V) => c • D.1 V (j ≫ i.unop) a)
            (ConcreteCategory.congr_hom (X.presheaf.map_comp i j.op) r) } }

end AlgebraicGeometry.Scheme

namespace ComplementaryLemmas.FunctorOfPoints

open AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The affine opens of an `R`-functor `X`: the points `x ∈ X(B)` whose map `Spec B → X` is an open
immersion, that is, injective with an open subfunctor of `X` as its image.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 20, prose, §1.2.
Catalogue: ht-def-sheaf-of-k-hler-differentials. -/
def affineOpens (X : CommAlgCat.{u} R ⥤ Type u) : ObjectProperty X.Elements := fun p =>
  Mono (coyonedaEquiv.symm p.2) ∧ IsOpenSubfunctor (Subfunctor.range (coyonedaEquiv.symm p.2))

end ComplementaryLemmas.FunctorOfPoints

namespace AlgebraicGeometry.FunctorOfPoints

open ComplementaryLemmas.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The structure presheaf on the affine points of an `R`-functor `X`: `(Spec B → X) ↦ B`, a
presheaf on `(X.Elements)ᵒᵖ`, whose objects are the points `x ∈ X(B)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 20, prose, §1.2.
Catalogue: ht-def-sheaf-of-k-hler-differentials. -/
def pointsStructurePresheaf (X : CommAlgCat.{u} R ⥤ Type u) : X.Elementsᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ CategoryOfElements.π X ⋙ forget₂ _ _

/-- The structure map `R → O_X`, `R → B` at a point `Spec B → X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 20, prose, §1.2.
Catalogue: ht-def-sheaf-of-k-hler-differentials. -/
def pointsStructureMap (X : CommAlgCat.{u} R ⥤ Type u) :
    (Functor.const _).obj (CommRingCat.of R) ⟶ pointsStructurePresheaf X where
  app p := CommRingCat.ofHom (algebraMap R p.unop.unop.1)
  naturality _ _ g := by ext r; exact (g.unop.unop.1.hom.commutes r).symm

/-- The sheaf of differentials `Ω_{X/R}` of an `R`-functor `X`, as a presheaf of `O_X`-modules on
the affine opens of `X` in the Zariski topology: `Ω_{X/R}(Spec B ⊆ X) = Ω_{B/R}`. Only the maps
`Spec B → X` that are open immersions are taken: there the restriction maps are base changes, so
that `Ω_{X/R}` is quasi-coherent. At another point `x : Spec B → X` the module `x^*Ω_{X/R}` is in
general not `Ω_{B/R}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 20, prose, §1.2.
Catalogue: ht-def-sheaf-of-k-hler-differentials. -/
noncomputable def kaehlerDifferentials (X : CommAlgCat.{u} R ⥤ Type u) :
    PresheafOfModules.{u} (((affineOpens X).ι.op.op ⋙ pointsStructurePresheaf X) ⋙ forget₂ _ _) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (Functor.whiskerLeft (affineOpens X).ι.op.op (pointsStructureMap X))

/-- The universal derivation `d : O_X → Ω_{X/R}` on the affine opens of `X`: `b ↦ db ∈ Ω_{B/R}` on
`Spec B ⊆ X`. Its universality is
`PresheafOfModules.DifferentialsConstruction.isUniversal'`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 1.20.
Catalogue: ht-def-sheaf-of-k-hler-differentials. -/
noncomputable def universalDerivation (X : CommAlgCat.{u} R ⥤ Type u) :
    (kaehlerDifferentials X).Derivation'
      (Functor.whiskerLeft (affineOpens X).ι.op.op (pointsStructureMap X)) :=
  PresheafOfModules.DifferentialsConstruction.derivation' _

end AlgebraicGeometry.FunctorOfPoints
