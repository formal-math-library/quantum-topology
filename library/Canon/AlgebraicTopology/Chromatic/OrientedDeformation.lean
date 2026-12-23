import Canon.AlgebraicTopology.Chromatic.EilenbergMacLaneSpaces
import Canon.AlgebraicTopology.Chromatic.SpectralCartierDuality
import Canon.AlgebraicTopology.ComplexOriented.MoravaETheory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

universe u w
open CategoryTheory Limits Simplicial

namespace AddCommGrpCat

/-- `M` is a finite abelian `p`-group: `M` is finite of order `p^k` for some `k`.
See more: lurie-ec2, Notation 4.6.1.
See more: lurie-ec1, §3, opening paragraphs.
See more: hopkins-lurie-ambidexterity, Notation 5.3.5.
See more: lurie-ec3, Remark 2.4.2.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
def IsFinitePGroup (p : ℕ) : ObjectProperty AddCommGrpCat.{0} :=
  fun M ↦ Finite M ∧ ∃ k : ℕ, Nat.card M = p ^ k

/-- The category `Ab^p_fin` of finite abelian `p`-groups, full in `Ab`.
See more: lurie-ec2, Notation 4.6.1.
See more: lurie-ec1, §3, opening paragraphs.
See more: hopkins-lurie-ambidexterity, Notation 5.3.5.
See more: lurie-ec3, Remark 2.4.2.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
abbrev FinitePGroup (p : ℕ) : Type 1 := (IsFinitePGroup p).FullSubcategory

/-- The Pontryagin dual `M ↦ M^* = Hom_ℤ(M, ℚ/ℤ)`, a functor `Ab^op → Ab`, with
`ℚ/ℤ = AddCircle (1 : ℚ)` (on objects, Mathlib's `CharacterModule M`).
See more: lurie-ec2, Notation 4.6.1.
See more: lurie-ec1, §3, opening paragraphs.
See more: hopkins-lurie-ambidexterity, Notation 5.3.5.
See more: lurie-ec3, Remark 2.4.2.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
def pontryaginDual : AddCommGrpCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  preadditiveYoneda.obj (AddCommGrpCat.of (AddCircle (1 : ℚ)))

end AddCommGrpCat

namespace AlgebraicGeometry.Spectral

/-- The functor `M ↦ BM` from abelian groups to spaces: the classifying space `BM` is the
Eilenberg–MacLane space of `M` in degree `1`.
See more: lurie-ec2, Construction 4.6.2.
Catalogue: ht-con-quillen-p-divisible-group. -/
def ClassifyingSpaces.toMap : nerve AddCommGrpCat.{0} ⟶ SSet.infinityCategoryOfSpaces.{0} :=
  nerveMap (HomologicalComplex.single AddCommGrpCat.{0} (.up ℤ) (-((1 : ℕ) : ℤ)) ⋙
    ComplementaryLemmas.EilenbergMacLane.kanFunctor) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{0}

/-- The functor `M ↦ C*(BM^*; A)` from finite abelian `p`-groups to `E∞`-algebras over `A`. The
Quillen `p`-divisible group of `A` sends `M` to the spectrum of this algebra.
See more: lurie-ec2, Construction 4.6.2.
Catalogue: ht-con-quillen-p-divisible-group. -/
def quillenPDivisibleGroup {C : AlgebrasOver.{0}} (p : ℕ) (Ch : CochainAlgebras C) :
    SSet.op (nerve (AddCommGrpCat.FinitePGroup p)ᵒᵖ) ⟶ C.algebras :=
  SSet.opFunctor.map (nerveMap ((ObjectProperty.ι _).op ⋙ AddCommGrpCat.pontryaginDual) ≫
    ClassifyingSpaces.toMap) ≫ Ch.cochains

end AlgebraicGeometry.Spectral

namespace FormalGroup

variable {p n : ℕ} [Fact p.Prime] {U : UniversalFGL.{u}} {W : U.UniversalIso}
  {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) (ComplexShape.down ℤ)}
  {ρ : UniversalFGL.Coaction W H} {D : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
  {L : LubinTateFunctor D} {hD : ∀ X : FG.{u} p n, (D X).toDef.G.IsLandweberExact}
  {LE : ∀ X : FG.{u} p n, UniversalFGL.LandweberEquivalence ρ (D X).E}

/-- The action of the Morava stabilizer group `Aut(κ, Ĝ₀)` (`Aut X` in `FG`) on `E(κ, Ĝ₀)`:
`γ ↦ E(γ⁻¹)`, a homomorphism, `E` being contravariant on `FG`.
See more: lurie-ec2, Remark 5.0.8.
See more: Barthel–Beaudry, Remark 3.15.
See more: goerss-quasi-coherent-sheaves, §7.2.
Catalogue: ht-def-morava-stabilizer-group-2. -/
def MoravaETheory.stabilizerAction (E : MoravaETheory U ρ L hD LE) (X : FG.{u} p n) :
    Aut X →* Aut (E.toFunctor.obj (Opposite.op X)) where
  toFun γ := E.toFunctor.mapIso γ.symm.op
  map_one' := CategoryTheory.Iso.ext (E.toFunctor.map_id _)
  map_mul' γ δ := CategoryTheory.Iso.ext (E.toFunctor.map_comp δ.inv.op γ.inv.op)

end FormalGroup
