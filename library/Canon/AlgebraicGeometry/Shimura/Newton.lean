import Canon.RingTheory.WittVector.Isocrystal.Kottwitz


set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

set_option hygiene false in
local notation "L₀" => WittVector.FractionRing.frobeniusFixedField p k

set_option hygiene false in
local notation "𝕃" => CommAlgCat.of L₀ K(p, k)

namespace WittVector.KottwitzSet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}}

def IsBasicClass (β : KottwitzSet p k G) : Prop :=
  ∀ b : G.obj 𝕃, Quot.mk _ b = β → ∀ {V : Type} [AddCommGroup V] [Module L₀ V]
    [FiniteDimensional L₀ V] (ρ : AlgebraicGroup.Representation G V) (slope : ℚ) (g : G.obj 𝕃)
    (x : IsocrystalOfElement b ρ), x ∈ GIsocrystal.slopeMorphism b ρ slope →
      (show IsocrystalOfElement b ρ from (ρ.act 𝕃 g).1 x) ∈ GIsocrystal.slopeMorphism b ρ slope

end WittVector.KottwitzSet

namespace ShimuraDatum.PEL

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}} {X : Type*}

def specialFiberNewtonMap (isoc : X → WittVector.GIsocrystal p k G) (δ : X → G.obj 𝕃)
    (_hδ : ∀ x, isoc x = WittVector.GIsocrystal.ofElement (δ x)) (x : X) :
    WittVector.KottwitzSet p k G :=
  Quot.mk _ (δ x)

end ShimuraDatum.PEL
