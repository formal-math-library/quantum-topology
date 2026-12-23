import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact

universe w w' u' v u

open CategoryTheory
open Limits Simplicial

set_option linter.checkUnivs false

namespace AlgebraicGeometry

namespace SheafCategories.SingularSupport

variable {A : Type u} [Category.{v} A]
  {K : SSet.{u'}} {mon : K.MonoidalData}
  {T : SheafCategories.{w'} A K mon}
  (sp : T.SingularSupport) {Y : Aᵒᵖ}

/-- `F ∈ QC^!(Y)` is an object of `Ind(Coh_N(Y))`: the apex of a colimit cocone, in
`QC^!(Y)`, of a small filtered diagram `p : K ⟶ QC^!(Y)` all of whose vertices lie in
`Coh_N(Y)`, i.e. are coherent with singular support in `N`.
See more: Gaitsgory, Recent progress in geometric Langlands theory, §3.2.6, prose.
Catalogue: rt-con-indcoh-support-condition. -/
def IsFilteredColimitOfCohWithSupport
    (Λ : Set (sp.sing Y)) (G : (T.indCoh Y).carrier _⦋0⦌) :
    Prop :=
  ∃ (I : SSet.{u'}) (_ : ∀ n, Small.{w'} (I.obj n))
    (D : I ⟶ (T.indCoh Y).carrier) (c : (SSet.coconeSpace D) _⦋0⦌),
    SSet.IsCardinalFiltered.{w'} Cardinal.aleph0 I ∧
      (∀ i : I _⦋0⦌, T.isCoh (D.app _ i) ∧ sp.singSupp (D.app _ i) ⊆ Λ) ∧
      SSet.IsColimitCocone c ∧ SSet.coconeApex c = G

/-- `IndCoh_N(Y)`, the large (cocomplete, compactly generated) category corresponding to
`Coh_N(Y)` under ind-completion, `Ind(Coh_N(Y))`, realised in `QC^!(Y) = Ind(Coh(Y))` as the
full simplicial subset on the filtered colimits of objects of `Coh_N(Y)`
(`IsFilteredColimitOfCohWithSupport`), for any `N ⊆ Sing(Y)`.
See more: Gaitsgory, Recent progress in geometric Langlands theory, §3.2.6, prose.
Catalogue: rt-con-indcoh-support-condition. -/
def indCompletionCohWithSupport
    (Λ : Set (sp.sing Y)) :
    (T.indCoh Y).carrier.Subcomplex :=
  (T.indCoh Y).carrier.fullSubcomplex
    (sp.IsFilteredColimitOfCohWithSupport Λ)

end SheafCategories.SingularSupport

namespace MicrolocalSheafTheory.SheavesOnStack

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k)
  [ComplementaryLemmas.SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}

/-- A pair `(Y, N)`, `Y = [U/R]` a quasi-compact algebraic stack and `N ⊆ T*Y` conical
Zariski-closed, is *renormalization-adapted* if `Shv_N(Y)^access` is generated under colimits by its
objects that are compact in `Shv(Y)`: every object of `Shv_N(Y)^access` lies in each iso-closed
triangulated subcategory of `Shv(Y)` closed under coproducts that contains
`Shv_N(Y)^access ∩ Shv(Y)^c`.
See more: Arinkin et al., The stack of local systems with restricted variation, Definition F.7.4.
Catalogue: rt-def-renormalization-adapted-pair. -/
def IsRenormalizationAdapted
    (hY : 𝒳.IsQuasiCompact)
    (N : ComplementaryLemmas.ArtinStack.ConicalSubset 𝒳) :
    Prop :=
  accessible (P := P) hY N ≤
    sInf {Q | (accessible hY N ⊓ fun H => IsHomCoproductCompact H) ≤ Q ∧
      Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulated ∧
      ∀ κ : Type u, Q.IsClosedUnderColimitsOfShape (Discrete κ)}

end MicrolocalSheafTheory.SheavesOnStack

end AlgebraicGeometry
