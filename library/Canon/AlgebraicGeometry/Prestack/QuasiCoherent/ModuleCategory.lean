import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Perfect
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Monoidal
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pushforward
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace CommRingCat

/-- The dual numbers `R ↦ R[ε] = R[ε]/(ε²)` as an endofunctor of commutative rings,
`f ↦ (a + bε ↦ f(a) + f(b)ε)`.
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def dualNumbers : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := of (DualNumber R)
  map f := ofHom
    { toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
      map_one' := by
        ext <;> simp only [TrivSqZeroExt.fst_one, map_one, TrivSqZeroExt.inl_one,
          TrivSqZeroExt.snd_one, map_zero, DualNumber.inr_eq_smul_eps, zero_smul, add_zero]
      map_mul' x y := by
        ext <;> simp only [TrivSqZeroExt.fst_mul, map_mul, TrivSqZeroExt.inl_mul,
          TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          map_add, DualNumber.inr_eq_smul_eps, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_smul, DualNumber.fst_eps, mul_zero, add_zero, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, smul_zero, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, mul_one,
          zero_add]
      map_zero' := by
        ext <;> simp only [TrivSqZeroExt.fst_zero, map_zero, TrivSqZeroExt.inl_zero,
          TrivSqZeroExt.snd_zero, DualNumber.inr_eq_smul_eps, zero_smul, add_zero]
      map_add' x y := by
        ext <;> simp only [TrivSqZeroExt.fst_add, map_add, TrivSqZeroExt.inl_add,
          TrivSqZeroExt.snd_add, DualNumber.inr_eq_smul_eps, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_eq_mul, mul_zero, add_zero,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, mul_one, zero_add] }
  map_id _ := by
    ext <;> simp only [hom_id, RingHom.id_apply, DualNumber.inr_eq_smul_eps,
      ConcreteCategory.hom_ofHom, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Function.comp_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_eq_mul, mul_zero, add_zero,
      RingHomCompTriple.comp_eq, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_smul, DualNumber.snd_eps, mul_one, zero_add, TrivSqZeroExt.inl_zero,
      one_smul]
  map_comp _ _ := by
    ext <;> simp only [hom_comp, RingHom.coe_comp, Function.comp_apply,
      DualNumber.inr_eq_smul_eps, ConcreteCategory.hom_ofHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_smul,
      DualNumber.fst_eps, smul_eq_mul, mul_zero, add_zero, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, mul_one, zero_add,
      map_zero, TrivSqZeroExt.inl_zero, map_one, one_smul]

/-- The augmentation `R[ε] → R`, `ε ↦ 0`.
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def dualNumbersFst : dualNumbers.{u} ⟶ 𝟭 CommRingCat.{u} where
  app R := ofHom (TrivSqZeroExt.fstHom R R _).toRingHom
  naturality _ _ f := by
    ext x
    exact add_zero (f.hom x.fst)

/-- The reduction `R ↦ R_red = R ⧸ nil(R)` as an endofunctor of commutative rings.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §0.2.4,
unnumbered.
Catalogue: rt-con-quasi-coherent-sheaves-connection-along-fibers-p-p-spec. -/
def reduction : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := of (R ⧸ nilradical R)
  map f := ofHom (Ideal.quotientMap _ f.hom fun _ hx =>
    mem_nilradical.2 ((mem_nilradical.1 hx).map f.hom))
  map_id _ := by
    ext; simp only [hom_id, ConcreteCategory.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      Ideal.quotientMap_mk, RingHom.id_apply, RingHomCompTriple.comp_eq]
  map_comp _ _ := by ext; rfl

/-- The quotient map `R → R_red`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §0.2.4,
unnumbered.
Catalogue: rt-con-quasi-coherent-sheaves-connection-along-fibers-p-p-spec. -/
def toReduction : 𝟭 CommRingCat.{u} ⟶ reduction.{u} where
  app R := ofHom (Ideal.Quotient.mk _)
  naturality _ _ _ := by ext; rfl

end CommRingCat

namespace AlgebraicGeometry

namespace AffineScheme

/-- The prestack `S ↦ Y(Spec E(Γ(S)))` for an endofunctor `E` of commutative rings.
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def ringPrecomp (E : CommRingCat.{u} ⥤ CommRingCat.{u}) (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  (equivCommRingCat.functor ⋙ E.op ⋙ equivCommRingCat.inverse).op ⋙ Y

/-- `Y(Spec E(Γ S)) → Y(Spec E'(Γ S))`, induced by `φ : E ⟶ E'`.
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def ringPrecompMap {E E' : CommRingCat.{u} ⥤ CommRingCat.{u}} (φ : E ⟶ E')
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : ringPrecomp E Y ⟶ ringPrecomp E' Y :=
  Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft _
    (Functor.whiskerRight (NatTrans.op φ) _))) Y

/-- `Y(S) ≅ Y(Spec Γ(S))`, by `S ≅ Spec Γ(S)`.
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def ringPrecompId (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Y ≅ ringPrecomp (𝟭 _) Y :=
  (Functor.isoWhiskerRight (NatIso.op equivCommRingCat.unitIso) Y).symm

variable (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The tangent prestack `TY : Spec R ↦ Y(R[ε]/(ε²))` (Laumon–Moret-Bailly, Définition 17.13).
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def tangent : AffineScheme.{u}ᵒᵖ ⥤ Type u := ringPrecomp CommRingCat.dualNumbers Y

/-- The projection `TY → Y`, restriction along `ε ↦ 0`.
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def tangentProj : tangent Y ⟶ Y :=
  ringPrecompMap CommRingCat.dualNumbersFst Y ≫ (ringPrecompId Y).inv

/-- The tangent prestack of `Y` at `y ∈ Y(S)`: the fibre `TY ×_Y S` of `TY → Y` over `y` (for
`Y = Bun_G`, `S = Spec k`, `y = P₀`: Heinloth's `[H¹(C_k, Ad P₀)/H⁰(C_k, Ad P₀)]`).
See more: Heinloth, Uniformization of G-bundles, Proof of Proposition 1, unnumbered.
Catalogue: rt-con-tangent-stack. -/
def tangentAt {S : AffineScheme.{u}} (y : Y.obj (op S)) : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  Limits.pullback (tangentProj Y) (CategoryTheory.yonedaEquiv.symm y)

/-- The de Rham prestack `Y_dR : S ↦ Y(S_red)`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §0.2.4,
unnumbered.
Catalogue: rt-con-quasi-coherent-sheaves-connection-along-fibers-p-p-spec. -/
def deRham : AffineScheme.{u}ᵒᵖ ⥤ Type u := ringPrecomp CommRingCat.reduction Y

/-- The map `Y → Y_dR`, restriction along `S_red → S`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §0.2.4,
unnumbered.
Catalogue: rt-con-quasi-coherent-sheaves-connection-along-fibers-p-p-spec. -/
def toDeRham : Y ⟶ deRham Y := (ringPrecompId Y).hom ≫ ringPrecompMap CommRingCat.toReduction Y

/-- The relative de Rham prestack `Y_{dR/Z} = Y_dR ×_{Z_dR} Z` of `p : Y → Z`, the quotient of `Y`
by the formal groupoid of `p`: `S ↦ {(y, z) ∈ Y(S_red) × Z(S) | p(y) = z|_{S_red}}`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §0.2.4,
unnumbered.
Catalogue: rt-con-quasi-coherent-sheaves-connection-along-fibers-p-p-spec. -/
def relativeDeRham {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (p : Y ⟶ Z) :
    AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  Limits.pullback (Functor.whiskerLeft _ p : deRham Y ⟶ deRham Z) (toDeRham Z)

end AffineScheme

variable {V : SSet.{u + 1}} {μ : V.MonoidalData}

/-- `QCoh(Y)` as a `QCoh(Z)`-module along `π : Y → Z`: `(V, F) ↦ π^*V ⊗ F`. The source's instance,
the `Rep(G) = QCoh(pt/G)`-module structure on `QCoh(Y'/G)` along `Y'/G → pt/G`, is NOT available
here: `pt/G` and `Y'/G` are groupoid-valued, and on `Type`-valued prestacks the quotient of `pt` by
`G` is `pt`, so along `Y → pt` this is only the `Vect`-action.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.8.7, unnumbered.
Catalogue: rt-con-qcoh-qcoh-module-categories-y-y-g. -/
def AffineQCoh.actAlong (Q : AffineQCoh.{w} V μ) {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (π : Y ⟶ Z) : Q.qcoh Z ⊗ Q.qcoh Y ⟶ Q.qcoh Y :=
  Q.pullbackPrestack π ▷ Q.qcoh Y ≫ Q.tensor Y

/-- `QCoh(Y')` as a `QCoh(G)`-module for a group prestack `G` acting on `Y'` by `a : G × Y' → Y'`:
the convolution `(F, M) ↦ a_*(F ⊠ M)`, with `F ⊠ M = pr₁^*F ⊗ pr₂^*M ∈ QCoh(G × Y')` (the external
product `boxProductAlong` for the product projections of `G × Y'`) and `a_*` a direct image of `a`
(`Pushforward` data).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.8.7, unnumbered.
Catalogue: rt-con-qcoh-qcoh-module-categories-y-y-g. -/
def AffineQCoh.convolution (Q : AffineQCoh.{w} V μ) (G : AffineScheme.{u}ᵒᵖ ⥤ Type u) [GrpObj G]
    {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} [ModObj G Y'] [(Q.qcoh (G ⊗ Y')).Quasicategory]
    [(Q.qcoh Y').Quasicategory] (a : Q.Pushforward (ModObj.smul (M := G) (X := Y') : G ⊗ Y' ⟶ Y')) :
    Q.qcoh G ⊗ Q.qcoh Y' ⟶ Q.qcoh Y' :=
  Q.boxProductAlong (fst G Y') (snd G Y') ≫ a.push

/-- Quasi-coherent sheaves on `Y` with a connection along the fibres of `p : Y → Z`
: `QCoh(Y_{dR/Z})`. Informally this is compared with `F_P̌-mod(QCoh(LocSys_P̌))` for
`p = p_{P̌,spec}` (§6.5). That comparison is informal and is not formalised here.
`LocSys_P̌` is a derived stack, not a `Type`-valued prestack on classical affines.
The monad `F_P̌` is not defined in this module.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §0.2.4,
unnumbered.
Catalogue: rt-con-quasi-coherent-sheaves-connection-along-fibers-p-p-spec. -/
def AffineQCoh.qcohAlongFibres (Q : AffineQCoh.{w} V μ) {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Z) : SSet.{u + 1} :=
  Q.qcoh (AffineScheme.relativeDeRham p)

end AlgebraicGeometry

end
