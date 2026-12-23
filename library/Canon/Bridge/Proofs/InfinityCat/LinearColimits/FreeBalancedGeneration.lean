import Canon.Bridge.Proofs.InfinityCat.LinearColimits.PartialEvaluation
import Canon.Lemmas.InfinityCat.Proofs.JointlyConservativeGeneration
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# Free balanced functors generate

Let adjunctions `Fᵢ ⊣ Gᵢ` join a bar construction `M ×_A N` with a quasicategory `D'`, restricting
to balanced functors and a class of functors out of `D'`.  Restriction along `Fᵢ` is then right
adjoint to restriction along `Gᵢ` and preserves colimits, which are computed object by object.  So
if the restrictions along the `Fᵢ` are jointly conservative, the functors `Gᵢ ≫ z` generate all
balanced functors under small colimits.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
proof of Theorem 4.7; Lurie, *Higher algebra*, Proposition 4.7.3.14.

## Main results

* `InfinityCat.mem_smallColimitClosure_free_balancedFunctors`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  [hD : Quasicategory (pullback r l)] [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})] {D' E : SSet.QCat.{u}}

/-- **Free balanced functors generate under small colimits** when the restrictions along the
left adjoints are jointly conservative. -/
theorem mem_smallColimitClosure_free_balancedFunctors
    (hbar : IsCoCartesianFibration (barToBase p r l)) (hends : IsEquivalence (barEnds p r l))
    (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E.obj)
    {SD' : Set ((funQCat D'.obj E).obj _⦋0⦌)}
    (hseq : HasColimitsOfShape natNerve.{u} (fullQCat (funQCat D'.obj E) SD').obj)
    {ι : Type*} [Small.{w} ι] [Small.{u} ι] {F : ι → (D' ⟶ (⟨_, hD⟩ : SSet.QCat.{u}))}
    {G : ι → ((⟨_, hD⟩ : SSet.QCat.{u}) ⟶ D')} (adj : ∀ i, Adjunction (F i) (G i))
    (hF : ∀ i g, IsBalancedCocontinuous.{w} p r l
        ((homVertexEquiv (pullback r l) E.obj).symm g) → (funQCatPre E (F i)).hom.app _ g ∈ SD')
    (hG : ∀ i, ∀ g ∈ SD', IsBalancedCocontinuous.{w} p r l
      ((homVertexEquiv (pullback r l) E.obj).symm ((funQCatPre E (G i)).hom.app _ g)))
    (hcons : ∀ {x y : (balancedFunctors.{w} p r l E.obj : SSet.{u}) _⦋0⦌} (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E.obj).ι ≫
        (funQCatPre E (F i)).hom))) → IsInvertibleEdge e)
    (z : (balancedFunctors.{w} p r l E.obj : SSet.{u}) _⦋0⦌) :
    z ∈ Generation.smallColimitClosure.{w} (balancedFunctors.{w} p r l E.obj : SSet.{u})
        {y | ∃ i, ∃ g ∈ SD', y.1 = (funQCatPre E (G i)).hom.app _ g} := by
  have := E.property
  let SD : Set ((funQCat (pullback r l) E).obj _⦋0⦌) :=
    {x | IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E.obj).symm x)}
  have : Quasicategory (balancedFunctors.{w} p r l E.obj : SSet.{u}) :=
    (fullQCat (funQCat (pullback r l) E) SD).property
  have := (fullQCat (funQCat D'.obj E) SD').property
  have : Quasicategory (fullQCat (funQCat (⟨_, hD⟩ : SSet.QCat.{u}).obj E) SD).obj :=
    (fullQCat (funQCat (pullback r l) E) SD).property
  have : Small.{u} (Shrink.{w} ι) := small_map (equivShrink.{w} ι).symm
  have hY : SSet.IsCocomplete.{w} (balancedFunctors.{w} p r l E.obj : SSet.{u}) :=
    isCocomplete_of_hasColimitsOfShape fun K hK d => by
      obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_balancedFunctors hbar hends hE hK d
      exact ⟨h, x, hd, hh⟩
  let q (i : ι) := fullQCatMap (P := SD) (funQCatPre E (F i)) (hF i)
  refine mem_smallColimitClosure_of_jointlyConservative (ι := Shrink.{w} ι)
    (Z := fun _ => (fullQCat (funQCat D'.obj E) SD').obj) hY (fun _ => hseq)
    (fun j => (q ((equivShrink.{w} ι).symm j)).hom)
    (fun j => (@preservesSmallColimits_iff _ _ (fullQCat (funQCat _ E) SD).property
      (fullQCat (funQCat D'.obj E) SD').property _).1
        (preservesSmallColimits_fullQCatMap_balanced hbar hends hE _ (hF _)) _ small_natNerve)
    ?_ ?_ z
  · intro a b e he
    refine hcons e fun i => ?_
    obtain ⟨j, rfl⟩ := (equivShrink.{w} ι).symm.surjective i
    refine isInvertibleEdge_of_edge_eq
      (f := (e.map (q ((equivShrink.{w} ι).symm j)).hom).map (fullSubcomplex _ SD').ι) ?_ ((he j).map _)
    exact congrArg (fun k : (fullQCat (funQCat (pullback r l) E) SD).obj ⟶
      (funQCat D'.obj E).obj => k.app _ e.edge) (fullQCatMap_ι _ (hF _))
  · intro j w
    let i := (equivShrink.{w} ι).symm j
    let aG : Adjunction (fullQCatMap (funQCatPre E (G i)) (hG i)) (q i) :=
      ((adj i).precompFunctors E).restrict (hG i) (hF i)
    obtain ⟨-, -, hu⟩ := aG.isUnitTransformation
    obtain ⟨η, -, hη⟩ := hu w
    exact ⟨_, ⟨i, w.1, (vertex_mem_fullSubcomplex_iff _).1 w.2, rfl⟩, η, hη.bijective_homMk⟩

end InfinityCat
