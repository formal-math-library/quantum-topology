import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.CategoryTheory.Action
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Group
import Mathlib.Topology.LocallyConstant.Basic

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

@[nolint unusedArguments]
def MonoidHom.TwistedConj {Γ : Type} [Group Γ] (_σ : Γ →* Γ) : Type := Γ

instance MonoidHom.TwistedConj.instMulAction {Γ : Type} [Group Γ] (σ : Γ →* Γ) :
    MulAction Γ σ.TwistedConj where
  smul g (b : Γ) := (g * b * (σ g)⁻¹ : Γ)
  one_smul (b : Γ) := by
    change 1 * b * (σ 1)⁻¹ = b; simp only [one_mul, map_one, inv_one, mul_one]
  mul_smul g h (b : Γ) := by
    change g * h * b * (σ (g * h))⁻¹ = g * (h * b * (σ h)⁻¹) * (σ g)⁻¹
    rw [map_mul]; group

def MonoidHom.TwistedConj.map {Γ Γ' : Type} [Group Γ] [Group Γ'] {σ : Γ →* Γ} {σ' : Γ' →* Γ'}
    (h : Γ →* Γ') (hh : ∀ g, h (σ g) = σ' (h g)) :
    ActionCategory Γ σ.TwistedConj ⥤ ActionCategory Γ' σ'.TwistedConj where
  obj x := ActionCategory.objEquiv Γ' σ'.TwistedConj (show Γ' from h (show Γ from x.back))
  map {x y} f := ⟨h f.val, by
    have e : (show Γ from f.val) * (show Γ from x.back) * (σ f.val)⁻¹ = (show Γ from y.back) :=
      f.2
    change h f.val * h (show Γ from x.back) * (σ' (h f.val))⁻¹ = h (show Γ from y.back)
    rw [← e, ← hh, map_mul, map_mul, map_inv]⟩
  map_id _ := Subtype.ext (map_one h)
  map_comp _ _ := Subtype.ext (map_mul h _ _)

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] [Fintype k₀] (O : Type) [CommRing O]
  [Algebra (WittVector p k₀) O] (π : O) (R : Type) [CommRing R] [Algebra k₀ R]

abbrev algebraOfAlgebra : Algebra (WittVector p k₀) (WittVector p R) :=
  (WittVector.map (p := p) (algebraMap k₀ R)).toAlgebra

attribute [local instance] algebraOfAlgebra

abbrev RamifiedWittVector : Type :=
  AdicCompletion (Ideal.span {π ⊗ₜ[WittVector p k₀] (1 : WittVector p R)})
    (O ⊗[WittVector p k₀] WittVector p R)

def RamifiedWittVector.teichmuller : R →* RamifiedWittVector p k₀ O π R where
  toFun x := algebraMap _ _ ((1 : O) ⊗ₜ[WittVector p k₀] WittVector.teichmuller p x)
  map_one' := by rw [map_one]; exact map_one _
  map_mul' x y := by
    rw [← map_mul (algebraMap _ (RamifiedWittVector p k₀ O π R)),
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]

variable {k₀ R} (E : Type) [Field E] [Algebra (WittVector p k₀) E]

def frobeniusAlgHom : WittVector p R →ₐ[WittVector p k₀] WittVector p R :=
  { WittVector.map (p := p) (FiniteField.frobeniusAlgHom k₀ R).toRingHom with
    commutes' w := by ext n; exact (FiniteField.frobeniusAlgHom k₀ R).commutes (w.coeff n) }

variable (k₀ R)

abbrev loopGroup (G : CommAlgCat.{0} E ⥤ GrpCat.{0}) : GrpCat.{0} :=
  G.obj (CommAlgCat.of E (E ⊗[WittVector p k₀] WittVector p R))

abbrev IsocrystalFamily (G : CommAlgCat.{0} E ⥤ GrpCat.{0}) : Type :=
  ActionCategory (G.obj (CommAlgCat.of E (E ⊗[WittVector p k₀] WittVector p R)))
    (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id E E)
      (frobeniusAlgHom p (k₀ := k₀) (R := R))))).hom.TwistedConj

variable {p k₀ R E} in
def IsocrystalFamily.map {G : CommAlgCat.{0} E ⥤ GrpCat.{0}} {R' : Type} [CommRing R']
    [Algebra k₀ R'] (f : R →ₐ[k₀] R') :
    IsocrystalFamily p k₀ R E G ⥤ IsocrystalFamily p k₀ R' E G :=
  MonoidHom.TwistedConj.map (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id E E)
    { WittVector.map (p := p) f.toRingHom with
      commutes' w := by ext n; exact f.commutes (w.coeff n) }))).hom fun g => by
    rw [← GrpCat.comp_apply, ← GrpCat.comp_apply, ← G.map_comp, ← G.map_comp]
    congr 3
    refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun e w => ?_)
    change Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (e ⊗ₜ w)) =
      Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (e ⊗ₜ w))
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    ext n
    change f.toRingHom ((w.coeff n) ^ Fintype.card k₀) = (f.toRingHom (w.coeff n)) ^ Fintype.card k₀
    exact map_pow _ _ _

end WittVector

namespace LaurentSeries

variable (k₀ R : Type) [Field k₀] [Fintype k₀] [CommRing R] [Algebra k₀ R]

abbrev algebraOfAlgebra : Algebra (LaurentSeries k₀) (LaurentSeries R) :=
  (LaurentSeries.mapAlgHom (Algebra.ofId k₀ R)).toRingHom.toAlgebra

attribute [local instance] algebraOfAlgebra

def frobenius : LaurentSeries R →ₐ[LaurentSeries k₀] LaurentSeries R :=
  { LaurentSeries.mapAlgHom (FiniteField.frobeniusAlgHom k₀ R) with
    commutes' c := by ext n; exact (FiniteField.frobeniusAlgHom k₀ R).commutes (c.coeff n) }

abbrev loopGroup (G : CommAlgCat.{0} (LaurentSeries k₀) ⥤ GrpCat.{0}) : GrpCat.{0} :=
  G.obj (CommAlgCat.of (LaurentSeries k₀) (LaurentSeries R))

@[nolint unusedArguments]
abbrev IsocrystalFamily (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
    (G : CommAlgCat.{0} (LaurentSeries k₀) ⥤ GrpCat.{0}) : Type :=
  ActionCategory (G.obj (CommAlgCat.of (LaurentSeries k₀) (LaurentSeries R)))
    (G.map (CommAlgCat.ofHom (frobenius k₀ R))).hom.TwistedConj

variable {k₀ R} in
@[nolint unusedArguments]
def IsocrystalFamily.map {G : CommAlgCat.{0} (LaurentSeries k₀) ⥤ GrpCat.{0}}
    (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] {R' : Type}
    [CommRing R'] [Algebra k₀ R'] [CharP R' p] [PerfectRing R' p] (f : R →ₐ[k₀] R') :
    IsocrystalFamily k₀ R p G ⥤ IsocrystalFamily k₀ R' p G :=
  MonoidHom.TwistedConj.map (G.map (CommAlgCat.ofHom
    { LaurentSeries.mapAlgHom f with
      commutes' c := by ext n; exact f.commutes (c.coeff n) })).hom fun g => by
    rw [← GrpCat.comp_apply, ← GrpCat.comp_apply, ← G.map_comp, ← G.map_comp]
    congr 3
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    ext n
    change f (x.coeff n ^ Fintype.card k₀) = f (x.coeff n) ^ Fintype.card k₀
    exact map_pow _ _ _

end LaurentSeries

namespace AlgebraicGroup

variable {F : Type} [Field F] (G : CommAlgCat.{0} F ⥤ GrpCat.{0})

set_option hygiene false in
local notation "Fˢ" => CommAlgCat.of F (SeparableClosure F)

def galoisAct (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) : G.obj Fˢ →* G.obj Fˢ :=
  (G.map (CommAlgCat.ofHom (σ : SeparableClosure F →ₐ[F] SeparableClosure F))).hom

def discretePoints : Subgroup (G.obj Fˢ) where
  carrier := {g | IsLocallyConstant fun σ => galoisAct G σ g}
  mul_mem' {a b} ha hb := by
    change IsLocallyConstant fun σ => galoisAct G σ (a * b)
    simp only [map_mul]; exact IsLocallyConstant.mul ha hb
  one_mem' := by
    change IsLocallyConstant fun σ => galoisAct G σ 1
    simp only [map_one]; exact IsLocallyConstant.const 1
  inv_mem' {a} ha := by
    change IsLocallyConstant fun σ => galoisAct G σ a⁻¹
    simp only [map_inv]; exact IsLocallyConstant.inv ha

@[ext]
structure GaloisCocycle where
  toFun : (SeparableClosure F ≃ₐ[F] SeparableClosure F) → G.obj Fˢ
  isLocallyConstant : IsLocallyConstant toFun
  cocycle (σ τ) : toFun (σ * τ) = toFun σ * galoisAct G σ (toFun τ)

instance GaloisCocycle.instMulAction : MulAction (discretePoints G) (GaloisCocycle G) where
  smul g a := ⟨fun σ => g * a.toFun σ * (galoisAct G σ g)⁻¹,
    ((IsLocallyConstant.const _).mul a.isLocallyConstant).mul g.2.inv, fun σ τ => by
      have h : ∀ x, galoisAct G (σ * τ) x = galoisAct G σ (galoisAct G τ x) := fun x => by
        change _ = (G.map _ ≫ G.map _).hom x; rw [← G.map_comp]; rfl
      simp only [a.cocycle, h, _root_.map_mul, _root_.map_inv]; group⟩
  one_smul a := GaloisCocycle.ext (funext fun σ => by
    change 1 * a.toFun σ * (galoisAct G σ 1)⁻¹ = _
    simp only [one_mul, map_one, inv_one, mul_one])
  mul_smul g h a := GaloisCocycle.ext (funext fun σ => by
    change (g * h : G.obj Fˢ) * a.toFun σ * (galoisAct G σ (g * h))⁻¹ =
      g * (h * a.toFun σ * (galoisAct G σ h)⁻¹) * (galoisAct G σ g)⁻¹
    rw [_root_.map_mul]; group)

abbrev TorsorGroupoid : Type := ActionCategory (discretePoints G) (GaloisCocycle G)

def pureInnerForm (a : GaloisCocycle G) : Subgroup (discretePoints G) :=
  MulAction.stabilizer (discretePoints G) a

section TwistedStabilizer

open MonoidalCategory

def twistedStabilizerSubgroup {B : CommAlgCat.{0} F} {ι : Type} (τ : ι → (B ⟶ B)) (x : ι → G.obj B)
    (A : CommAlgCat.{0} F) : Subgroup (G.obj (B ⊗ A)) :=
  ⨅ i, MulAction.stabilizer (G.obj (B ⊗ A)) (show (G.map (τ i ▷ A)).hom.TwistedConj from
    (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[F] B ⊗[F] A))).hom (x i))

def twistedStabilizerFunctor {B : CommAlgCat.{0} F} {ι : Type} (τ : ι → (B ⟶ B)) (x : ι → G.obj B) :
    CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj A := GrpCat.of (twistedStabilizerSubgroup G τ x A)
  map {A A'} f := GrpCat.ofHom
    { toFun g := ⟨(G.map (B ◁ f)).hom g, by
        have hc : ∀ {X Y Z : CommAlgCat.{0} F} (u : X ⟶ Y) (v : Y ⟶ Z) (y : G.obj X),
            (G.map (u ≫ v)).hom y = (G.map v).hom ((G.map u).hom y) := fun u v y => by
          rw [G.map_comp]; rfl
        have hinc : CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[F] B ⊗[F] A) ≫
            B ◁ f = CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[F] B ⊗[F] A') :=
          CommAlgCat.hom_ext (AlgHom.ext fun c => by
            change c ⊗ₜ[F] f.hom 1 = c ⊗ₜ[F] (1 : A'); rw [map_one])
        refine Subgroup.mem_iInf.2 fun i => ?_
        have hg := Subgroup.mem_iInf.1 g.2 i
        rw [MulAction.mem_stabilizer_iff] at hg ⊢
        have h1 := hc (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[F] B ⊗[F] A))
          (B ◁ f) (x i)
        have h2 : (G.map (τ i ▷ A')).hom ((G.map (B ◁ f)).hom g) =
            (G.map (B ◁ f)).hom ((G.map (τ i ▷ A)).hom g) := by
          rw [← hc, ← hc, whisker_exchange]
        rw [hinc] at h1
        change (G.map (B ◁ f)).hom g * _ *
          ((G.map (τ i ▷ A')).hom ((G.map (B ◁ f)).hom g))⁻¹ = _
        change (g : G.obj (B ⊗ A)) * _ * ((G.map (τ i ▷ A)).hom g)⁻¹ = _ at hg
        rw [h1, h2, ← map_inv, ← map_mul, ← map_mul, hg]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _) }
  map_id A := by
    ext g
    change (G.map (B ◁ 𝟙 A)).hom g.1 = g.1
    rw [MonoidalCategory.whiskerLeft_id, G.map_id]; rfl
  map_comp f f' := by
    ext g
    change (G.map (B ◁ (f ≫ f'))).hom g.1 = (G.map (B ◁ f')).hom ((G.map (B ◁ f)).hom g.1)
    rw [MonoidalCategory.whiskerLeft_comp, G.map_comp]; rfl

end TwistedStabilizer

def GaloisCocycle.innerForm (a : GaloisCocycle G) : CommAlgCat.{0} F ⥤ GrpCat.{0} :=
  twistedStabilizerFunctor G (B := Fˢ)
    (fun σ : SeparableClosure F ≃ₐ[F] SeparableClosure F =>
      CommAlgCat.ofHom (σ : SeparableClosure F →ₐ[F] SeparableClosure F)) a.toFun

end AlgebraicGroup

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
  (G : CommAlgCat.{0} (FractionRing.frobeniusFixedField p k) ⥤ GrpCat.{0})

set_option hygiene false in
local notation "L₀" => FractionRing.frobeniusFixedField p k

set_option hygiene false in
local notation "𝕃" => CommAlgCat.of L₀ K(p, k)

def GIsocrystal.frobeniusPoints : G.obj 𝕃 →* G.obj 𝕃 :=
  (G.map (CommAlgCat.ofHom (FractionRing.frobeniusAlgEquiv p k).toAlgHom)).hom

abbrev GIsocrystal.Groupoid : Type :=
  ActionCategory (G.obj 𝕃) (GIsocrystal.frobeniusPoints p k G).TwistedConj

variable {p k G}

def GIsocrystal.rationalAutomorphismGroup (b : G.obj 𝕃) : Subgroup (G.obj 𝕃) :=
  MulAction.stabilizer (G.obj 𝕃) (show (GIsocrystal.frobeniusPoints p k G).TwistedConj from b)

def GIsocrystal.innerForm (b : G.obj 𝕃) : CommAlgCat.{0} L₀ ⥤ GrpCat.{0} :=
  AlgebraicGroup.twistedStabilizerFunctor G
    (fun _ : Unit => CommAlgCat.ofHom (FractionRing.frobeniusAlgEquiv p k).toAlgHom) fun _ => b

def GIsocrystal.IsBasic (b : G.obj 𝕃) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V]
    (ρ : AlgebraicGroup.Representation G V) (slope : ℚ) (g : G.obj 𝕃)
    (x : IsocrystalOfElement b ρ), x ∈ GIsocrystal.slopeMorphism b ρ slope →
      (show IsocrystalOfElement b ρ from (ρ.act 𝕃 g).1 x) ∈
        GIsocrystal.slopeMorphism b ρ slope

variable (p k G)

def KottwitzSet.basic : Set (KottwitzSet p k G) :=
  Quot.mk _ '' {b | GIsocrystal.IsBasic b}

def GIsocrystal.extendedPureInnerForms (β : KottwitzSet.basic p k G) :
    CommAlgCat.{0} L₀ ⥤ GrpCat.{0} :=
  GIsocrystal.innerForm (Quot.out (β : KottwitzSet p k G))

@[nolint unusedArguments]
abbrev GIsocrystal.NaiveStack (A : CommAlgCat.{0} L₀) [Module.Finite L₀ A] : Type :=
  ActionCategory (G.obj (CommAlgCat.of L₀ (K(p, k) ⊗[L₀] A))) (G.map (CommAlgCat.ofHom
    (Algebra.TensorProduct.map (FractionRing.frobeniusAlgEquiv p k).toAlgHom
      (AlgHom.id L₀ A)))).hom.TwistedConj

variable {p k G}

def GIsocrystal.NaiveStack.map {A A' : CommAlgCat.{0} L₀} [Module.Finite L₀ A]
    [Module.Finite L₀ A'] (f : A ⟶ A') :
    GIsocrystal.NaiveStack p k G A ⥤ GIsocrystal.NaiveStack p k G A' :=
  MonoidHom.TwistedConj.map (G.map (MonoidalCategory.whiskerLeft 𝕃 f)).hom fun g => by
    change (G.map (MonoidalCategory.whiskerRight
        (CommAlgCat.ofHom (FractionRing.frobeniusAlgEquiv p k).toAlgHom) A) ≫
        G.map (MonoidalCategory.whiskerLeft 𝕃 f)).hom g =
      (G.map (MonoidalCategory.whiskerLeft 𝕃 f) ≫ G.map (MonoidalCategory.whiskerRight
        (CommAlgCat.ofHom (FractionRing.frobeniusAlgEquiv p k).toAlgHom) A')).hom g
    rw [← G.map_comp, ← G.map_comp, MonoidalCategory.whisker_exchange]

end WittVector
