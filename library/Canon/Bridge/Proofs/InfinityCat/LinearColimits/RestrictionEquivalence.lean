import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Balanced
import Canon.Lemmas.InfinityCat.Generation.ClosureImage
import Canon.Lemmas.InfinityCat.Proofs.FreeFunctorsPrecomposition
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction

/-!
# Relative tensor products recognised on free balanced functors

Let `P` be a balanced functor out of a bar construction `M ×_A N` into `T`, and let a family of
adjunctions `Fᵢ ⊣ Gᵢ` join the bar construction with a quasicategory `D'` on which functors in a
given class are determined by their restriction along `σ : B ⟶ D'`, the composites `σ ≫ Fᵢ ≫ P`
having right adjoints.  If the transposes of the maps given by zigzags over `[0]` are invertible
and the functors `Gᵢ ≫ z` generate all balanced functors under colimits, then restriction along
`P` is an equivalence as soon as it is conservative and preserves colimits.

See more: Ben-Zvi–Francis–Nadler, proof of Theorem 4.7.

## Main results

* `InfinityCat.isEquivalence_balancedRestriction_of_free`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  [hD : Quasicategory (pullback r l)] {B D' T E : SSet.QCat.{u}}

/-- **Relative tensor products recognised on free balanced functors.**  A conservative restriction
along a balanced `P` that preserves small colimits is an equivalence when it is fully faithful out
of the restrictions along right adjoints of the `σ ≫ Fᵢ ≫ P` and the functors `Gᵢ ≫ z` generate
the balanced functors. -/
theorem isEquivalence_balancedRestriction_of_free {P : pullback r l ⟶ T.obj}
    (hP : IsBalancedCocontinuous.{w} p r l P)
    (hbar : IsCoCartesianFibration (barToBase p r l))
    (hX : IsCocomplete.{w} (cocontinuousFunctors.{w} T.obj E.obj : SSet.{u}))
    (hR : PreservesSmallColimits.{w} (balancedRestriction hP E.obj))
    (hcons : IsConservative (balancedRestriction hP E.obj))
    {SB : Set ((funQCat B.obj E).obj _⦋0⦌)} {SD' : Set ((funQCat D'.obj E).obj _⦋0⦌)}
    {σ : B ⟶ D'} {ι : Type*} {F : ι → (D' ⟶ (⟨_, hD⟩ : SSet.QCat.{u}))}
    {G : ι → ((⟨_, hD⟩ : SSet.QCat.{u}) ⟶ D')} (adj : ∀ i, Adjunction (F i) (G i))
    {K : ι → (T ⟶ B)}
    (adjK : ∀ i, Adjunction (σ ≫ F i ≫ (ObjectProperty.homMk P : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ T))
      (K i))
    (hσ : ∀ g ∈ SD', (funQCatPre E σ).hom.app _ g ∈ SB)
    (hff : IsFullyFaithful (fullQCatMap (funQCatPre E σ) hσ).hom)
    (hF : ∀ i g, IsBalancedCocontinuous.{w} p r l
        ((homVertexEquiv (pullback r l) E.obj).symm g) → (funQCatPre E (F i)).hom.app _ g ∈ SD')
    (hG : ∀ i, ∀ g ∈ SD', IsBalancedCocontinuous.{w} p r l
      ((homVertexEquiv (pullback r l) E.obj).symm ((funQCatPre E (G i)).hom.app _ g)))
    (hK : ∀ i, ∀ g ∈ SB, (funQCatPre E (K i)).hom.app _ g ∈
      (cocontinuousFunctors.{w} T.obj E.obj).obj (op ⦋0⦌))
    (hzig : ∀ i, ∀ v ∈ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      ∃ (b : B.obj _⦋0⦌) (x : D'.obj _⦋0⦌) (e₀ : Edge x (σ.hom.app _ b))
        (e₁ : Edge x ((G i).hom.app _ v))
        (θ : Edge ((σ ≫ F i ≫ (ObjectProperty.homMk P :
          (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ T)).hom.app _ b) (P.app _ v)),
      (∀ g ∈ SD', IsInvertibleEdge (e₀.map ((homVertexEquiv D'.obj E.obj).symm g)) ∧
        IsInvertibleEdge (e₁.map ((homVertexEquiv D'.obj E.obj).symm g))) ∧
      HomotopyCategory.homMk (e₁.map ((F i).hom ≫ P)).toTruncated ≫
          HomotopyCategory.homMk ((TwoCells.componentEdge (f := G i ≫ F i)
            (g := 𝟙 (⟨_, hD⟩ : SSet.QCat.{u})) (adj i).counit
            (adj i).ι₀_counit (adj i).ι₁_counit v).map P).toTruncated =
        HomotopyCategory.homMk (e₀.map ((F i).hom ≫ P)).toTruncated ≫
          HomotopyCategory.homMk θ.toTruncated ∧
      IsIso (HoCat.component (f := 𝟙 B) (g := (σ ≫ F i ≫ (ObjectProperty.homMk P :
          (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ T)) ≫ K i) (adjK i).unit (adjK i).ι₀_unit
          (adjK i).ι₁_unit b ≫ HomotopyCategory.homMk (θ.map (K i).hom).toTruncated))
    (hgen : ∀ z, z ∈ Generation.smallColimitClosure.{w}
      (balancedFunctors.{w} p r l E.obj : SSet.{u})
        {y | ∃ i, ∃ g ∈ SD', y.1 = (funQCatPre E (G i)).hom.app _ g}) :
    IsEquivalence (balancedRestriction hP E.obj) := by
  have := E.property
  let SD : Set ((funQCat (pullback r l) E).obj _⦋0⦌) :=
    {x | IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E.obj).symm x)}
  let fK (i : ι) (g : (fullQCat (funQCat D'.obj E) SD').obj _⦋0⦌) :
      (cocontinuousFunctors.{w} T.obj E.obj : SSet.{u}) _⦋0⦌ :=
    ⟨(funQCatPre E (K i)).hom.app _ ((funQCatPre E σ).hom.app _ g.1),
      hK i _ (hσ _ ((vertex_mem_fullSubcomplex_iff _).1 g.2))⟩
  have key := fun (i : ι) (g : (fullQCat (funQCat D'.obj E) SD').obj _⦋0⦌) =>
    isHomotopyEquivalence_mapSpaceMap_precomp (adj i) (adjK i) (SD := SD)
      (ST := {g | SSet.PreservesSmallColimits.{w} (lift (𝟙 T.obj)
        (SSet.stdSimplex.isTerminalObj₀.from T.obj) ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm g))})
      hσ (hF i) (hG i) (fun x hx => (vertex_mem_fullSubcomplex_iff _).1
        ((balancedRestriction hP E.obj).app _ ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).2)
      (fun x hx => (vertex_mem_fullSubcomplex_iff _).1 (hK i x hx)) hff
      (S := (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌)) (fun v => ?_)
      (hzig i) g
  · refine isEquivalence_of_isConservative_of_closure _ hX hR hcons {x | ∃ i g, x = fK i g}
      (fun x ⟨i, g, hx⟩ => hx ▸ (key i g).2) fun z => ?_
    refine Generation.forall_smallColimitClosure
      (P := Generation.smallColimitClosure.{w} _ _) (fun y hy => ?_)
      Generation.isReplete_smallColimitClosure
      Generation.isClosedUnderSmallColimits_smallColimitClosure (hgen z)
    obtain ⟨i, g, hg, hy⟩ := hy
    let g' : (fullQCat (funQCat D'.obj E) SD').obj _⦋0⦌ :=
      ⟨g, (vertex_mem_fullSubcomplex_iff _).2 hg⟩
    obtain ⟨t, ht⟩ := (key i g').1
    have := (fullQCat (funQCat (pullback r l) E) SD).property
    obtain ⟨I⟩ := ht.nonempty_invStruct
    have hy' : y = ((fullQCatMap (funQCatPre E (G i)) (hG i)).hom.app _ g') := Subtype.ext hy
    exact hy' ▸ Generation.isReplete_smallColimitClosure I.inv
      ⟨t, t, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
      (Generation.subset_smallColimitClosure ⟨fK i g', ⟨i, g', rfl⟩, rfl⟩)
  · obtain ⟨v', hv', c, hc⟩ := exists_coCartesianEdge_to_zero hbar v
    exact ⟨v', hv', c, fun g hg => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hg.1 _ hc)⟩

end InfinityCat
