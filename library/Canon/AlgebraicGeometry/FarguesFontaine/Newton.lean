import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian


set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct PeriodSheaf
open scoped Isocrystal

set_option hygiene false in
local notation "L₀" => WittVector.FractionRing.frobeniusFixedField p k

set_option hygiene false in
local notation "𝕃" => CommAlgCat.of L₀ K(p, k)

namespace WittVector.KottwitzSet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}}

@[nolint unusedArguments]
def IsBasic {V : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V]
    (ρ : AlgebraicGroup.Representation G V)
    (_hρ : ∀ R, Function.Injective (ρ.act R)) (β : KottwitzSet p k G) : Prop :=
  ∃ b : G.obj 𝕃, Quot.mk _ b = β ∧ ∀ (s : ℚ) (g : G.obj 𝕃) (x : IsocrystalOfElement b ρ),
    x ∈ GIsocrystal.slopeMorphism b ρ s →
      (show IsocrystalOfElement b ρ from (ρ.act 𝕃 g).1 x) ∈ GIsocrystal.slopeMorphism b ρ s

end WittVector.KottwitzSet

namespace AlgebraicGroup

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  (G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}) {A C : Type} [CommRing A] [CommRing C] [Algebra L₀ A]
  [Algebra L₀ C] (θ : A →ₐ[L₀] C) (ξ : A) {B : Type} [CommRing B] [Algebra L₀ B]
  (σB : B ≃ₐ[L₀] B) (ι : K(p, k) →ₐ[L₀] B) (loc : B →ₐ[L₀] BdR (θ : A →+* C) ξ)
  (μ : AlgebraicTorus.weilRestrictionGm (F := L₀) L₀ ⋙ forget₂ CommGrpCat GrpCat ⟶ G)

@[nolint unusedArguments]
def newtonStratum (_hι : ∀ a, σB (ι a) = ι (φ(p, k) a)) (β : WittVector.KottwitzSet p k G) :
    Set (BdRAffineGrassmannian G (θ : A →+* C) ξ) :=
  {x | ∃ (b : G.obj 𝕃) (c : G.obj (CommAlgCat.of L₀ B)), Quot.mk _ b = β ∧
    (G.map (CommAlgCat.ofHom σB.toAlgHom)).hom c = c * (G.map (CommAlgCat.ofHom ι)).hom b ∧
    (QuotientGroup.mk ((G.map (CommAlgCat.ofHom loc)).hom c) :
      BdRAffineGrassmannian G (θ : A →+* C) ξ) = x}

def bdRPlusTheta : BdRPlus (θ : A →+* C) →ₐ[L₀] C :=
  ((Ideal.kerLiftAlg θ).comp (Ideal.quotientEquivAlgOfEq L₀ (pow_one _)).toAlgHom).comp
    ((AdicCompletion.evalₐ (RingHom.ker (θ : A →+* C)) 1).restrictScalars L₀)

def flagNewtonStratum (hι : ∀ a, σB (ι a) = ι (φ(p, k) a)) (β : WittVector.KottwitzSet p k G) :
    Set (G.obj (CommAlgCat.of L₀ C) ⧸ cocharacterParabolic μ (CommAlgCat.of L₀ C)) :=
  {y | ∃ g : G.obj (CommAlgCat.of L₀ (BdRPlus (θ : A →+* C))),
    (QuotientGroup.mk ((G.map (CommAlgCat.ofHom (bdRPlusTheta θ))).hom g) :
      G.obj (CommAlgCat.of L₀ C) ⧸ cocharacterParabolic μ (CommAlgCat.of L₀ C)) = y ∧
    (QuotientGroup.mk ((G.map (bdRPlusToBdR L₀ (θ : A →+* C) ξ)).hom g *
      ((μ.app (CommAlgCat.of L₀ (BdR (θ : A →+* C) ξ))).hom (xiUnit L₀ (θ : A →+* C) ξ))⁻¹) :
        BdRAffineGrassmannian G (θ : A →+* C) ξ) ∈ newtonStratum G θ ξ σB ι loc hι β}

def basicLocus (hι : ∀ a, σB (ι a) = ι (φ(p, k) a)) {V : Type} [AddCommGroup V] [Module L₀ V]
    [FiniteDimensional L₀ V] (ρ : Representation G V) (hρ : ∀ R, Function.Injective (ρ.act R)) :
    Set (G.obj (CommAlgCat.of L₀ C) ⧸ cocharacterParabolic μ (CommAlgCat.of L₀ C)) :=
  {y | ∃ β : WittVector.KottwitzSet p k G, β.IsBasic ρ hρ ∧
    y ∈ flagNewtonStratum G θ ξ σB ι loc μ hι β}

def gmPointP : (L₀ ⊗[L₀] K(p, k))ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := L₀) (A := L₀) (B := K(p, k))).toMonoidHom
    (Units.mk0 (p : K(p, k)) (WittVector.FractionRing.p_nonzero p k))

def muOrdinaryElement : WittVector.KottwitzSet p k G :=
  Quot.mk _ ((μ.app 𝕃).hom gmPointP)⁻¹

def muOrdinaryLocus (hι : ∀ a, σB (ι a) = ι (φ(p, k) a)) :
    Set (G.obj (CommAlgCat.of L₀ C) ⧸ cocharacterParabolic μ (CommAlgCat.of L₀ C)) :=
  flagNewtonStratum G θ ξ σB ι loc μ hι (muOrdinaryElement G μ)

end AlgebraicGroup
