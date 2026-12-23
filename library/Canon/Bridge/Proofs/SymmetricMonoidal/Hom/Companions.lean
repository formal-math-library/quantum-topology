/-
Homomorphisms into symmetric monoidal bicategories of companions.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions.Cells

/-!
# Homomorphisms into symmetric monoidal bicategories of companions

Let `F` be a pseudofunctor into a symmetric monoidal bicategory of companions which carries
structure 1-morphisms to marked ones and structure cells to canonical ones.  With a coherent
tight comparison of tensor products it is a symmetric monoidal homomorphism: both sides of each
of the five equations are canonical 2-morphisms, hence equal.

## Main definitions

* `Canon.Bridge.TensorComparison.IsCoherent.homomorphism`: the homomorphism.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.TensorComparison.IsCoherent

open SymmetricMonoidalBicategoryData

variable {S : Type u'} [Bicategory.{w', v'} S] [SymmetricMonoidalBicategoryData S]
  {B : Type u} [Bicategory.{w, v} B] {K : TensorCompanions.{t, s} B}
  {M : SymMonCompanions K} {F : S ⥤ᵖ B} [ImageMarking K F] [IsCanonicalImage K F]
  {T : TensorComparison M F} (hT : T.IsCoherent)

set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

/-- The equation (HTA1): both sides are canonical. -/
theorem hta1 (a b c d : S) :
    @SymmetricMonoidalHomomorphismData.HTA1 S _ _ B _ (companionsData M) hT.data a b c d := by
  let := companionsData M
  have := @hT.chi_canonical
  dsimp only [SymmetricMonoidalHomomorphismData.HTA1, data]
  exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The equation (HTA2): both sides are canonical. -/
theorem hta2 (a b : S) :
    @SymmetricMonoidalHomomorphismData.HTA2 S _ _ B _ (companionsData M) hT.data a b := by
  let := companionsData M
  have := @hT.chi_canonical
  dsimp only [SymmetricMonoidalHomomorphismData.HTA2, data]
  exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The equation (BHA1): both sides are canonical. -/
theorem bha1 (a b c : S) :
    @SymmetricMonoidalHomomorphismData.BHA1 S _ _ B _ (companionsData M) hT.data a b c := by
  let := companionsData M
  have := @hT.chi_canonical
  dsimp only [SymmetricMonoidalHomomorphismData.BHA1, data]
  exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The equation (BHA2): both sides are canonical. -/
theorem bha2 (a b c : S) :
    @SymmetricMonoidalHomomorphismData.BHA2 S _ _ B _ (companionsData M) hT.data a b c := by
  let := companionsData M
  have := @hT.chi_canonical
  dsimp only [SymmetricMonoidalHomomorphismData.BHA2, data]
  exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The equation (SHA1): both sides are canonical. -/
theorem sha1 (a b : S) :
    @SymmetricMonoidalHomomorphismData.SHA1 S _ _ B _ (companionsData M) hT.data a b := by
  let := companionsData M
  have := @hT.chi_canonical
  dsimp only [SymmetricMonoidalHomomorphismData.SHA1, data]
  exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The homomorphism of a coherent tight comparison. -/
def homomorphism : @SymmetricMonoidalHomomorphism S _ _ B _ (companionsData M) :=
  letI := companionsData M
  { toSymmetricMonoidalHomomorphismData := hT.data
    hta1 := hT.hta1
    hta2 := hT.hta2
    bha1 := hT.bha1
    bha2 := hT.bha2
    sha1 := hT.sha1 }

end Canon.Bridge.TensorComparison.IsCoherent
