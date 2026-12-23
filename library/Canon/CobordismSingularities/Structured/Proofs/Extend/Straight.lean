import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Structured.OfFramedShape
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Bordisms over discrete labels with straight walls

A bordism over the structured shape of a framed one has straight walls below a codimension when
its identifications of the walls of the smaller codimensions are the products of the strata with
the links.  With all walls straight its strata form a bordism of the framed shape.

## Main definitions

* `CobordismSingularities.Extend.IsStraightBelow X a p`: straight walls below the codimension.
* `CobordismSingularities.Extend.straightSub X m K a`: the subcomplex of these bordisms.

## Main results

* `CobordismSingularities.Extend.IsStraightBelow.isTuple`: the framed bordism of a straight one.
* `CobordismSingularities.Extend.isWeakEquivalence_of_straight`: the criterion for a map onto
  the straight bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l l' : ℕ} (X : SingularityShape n k)

/-- The walls of codimension at most `a` are the products of the strata with the links. -/
def IsStraightBelow (a : ℕ) {K : Fin n → ℕ} (p : X.toStructured.Tuple m K l) : Prop :=
  ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), (i : ℕ) < a →
    p.walls i j β = X.productWalls p.strata i j β

/-- Product walls commute with maps of extended simplices. -/
theorem productWalls_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (β : Fin m) :
    X.productWalls (fun j β => GraphInf.map f ⁻¹' G j β) i j β =
      WallGraph.map f ⁻¹' X.productWalls G i j β := by
  ext w
  constructor
  · rintro ⟨s, ⟨zS, hS, zE, hE, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨GraphInf.map f zS, hS, zE, hE, hx, rfl⟩, rfl⟩
  · rintro ⟨s, ⟨zS, hS, zE, hE, hx, rfl⟩, hw⟩
    have hsrc : ((zS.1, zE.1.1) : FamilyVector n l × PointVector) = mapSource f w.1 :=
      congrArg Prod.fst hw
    have e1 : GraphInf.map f (w.1.1, zS.2) = zS :=
      Prod.ext (congrArg Prod.fst hsrc).symm rfl
    refine ⟨w.1, ⟨(w.1.1, zS.2), e1.symm ▸ hS, zE, hE, hx, Prod.ext rfl ?_⟩,
      Prod.ext rfl ?_⟩
    · exact (congrArg Prod.snd hsrc).symm
    · have h2 : productPoint k i (zS.1.1.1, zS.1.2.1) zE.1.1 = w.2 := congrArg Prod.snd hw
      rw [← h2]
      exact congrArg₂ (productPoint k i) (congrArg (fun x => (x.1.1.1, x.1.2.1)) hsrc.symm :)
        (congrArg Prod.snd hsrc).symm

/-- Straight walls stay straight under maps of extended simplices. -/
theorem IsStraightBelow.spatial {a : ℕ} {K : Fin n → ℕ} {p : X.toStructured.Tuple m K l}
    (h : IsStraightBelow X a p) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsStraightBelow X a (StructuredShape.Tuple.spatial f p) := fun i j β hi => by
  show WallGraph.map f ⁻¹' p.walls i j β = _
  rw [h i j β hi]
  exact (productWalls_preimage X f p.strata i j β).symm

/-- The bordisms with straight walls below `a`. -/
def straightSub (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (a : ℕ) :
    ((X.toStructured.bord.obj m).obj K).Subcomplex where
  obj _ := {p | IsStraightBelow X a p}
  map f _ hp := hp.spatial X f.unop.toOrderHom

/-- With no condition all bordisms are straight. -/
theorem straightSub_zero (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    straightSub X m K 0 = ⊤ := by
  ext L p
  exact iff_of_true (fun i _ _ hi => absurd hi (Nat.not_lt_zero _)) trivial

/-- **With all walls straight the strata form a framed bordism.** -/
theorem IsStraightBelow.isTuple (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) {K : Fin n → ℕ}
    {p : X.toStructured.Tuple m K l}
    (h : IsStraightBelow X k p) : X.IsTuple p.intervals p.strata := by
  refine ⟨fun j => isBundleStratum_iff.1 (p.2.1 j), ⟨p.2.2.1, fun i j β => ?_⟩, hX, hk⟩
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i j β
  refine ⟨ε, hc, hpos, fun z hz => (hε z hz).trans (Set.ext_iff.1 ?_ z)⟩
  exact (congrArg (X.toStructured.coneGraph i j (p.strata i.succ β)) (h i j β i.isLt)).trans
    (SingularityShape.coneGraph_productWalls i j β)

/-- **The criterion.** A map that keeps the strata and gives straight walls is a weak equivalence
when the straight bordisms are a deformation of all. -/
theorem isWeakEquivalence_of_straight (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (f : (X.bord.obj m).obj K ⟶ (X.toStructured.bord.obj m).obj K)
    (hf : ∀ (L : SimplexCategoryᵒᵖ) p, ((f.app L p).1.1 = p.1.1 ∧ (f.app L p).1.2.1 = p.1.2) ∧
      IsStraightBelow X k (f.app L p))
    (h : IsWeakEquivalence (straightSub X m K k).ι) : IsWeakEquivalence f := by
  let g : (X.bord.obj m).obj K ⟶ (straightSub X m K k : SSet.{0}) :=
    SSet.Subcomplex.lift f (by
      rintro L _ ⟨p, rfl⟩
      exact (hf L p).2)
  have hg : ∀ L, Function.Bijective (g.app L) := by
    intro L
    refine ⟨fun p p' he => ?_, fun q => ?_⟩
    · have he' : f.app L p = f.app L p' := congrArg Subtype.val he
      exact Subtype.ext (Prod.ext ((hf L p).1.1.symm.trans
        ((congrArg (fun q => q.1.1) he').trans (hf L p').1.1))
        ((hf L p).1.2.symm.trans ((congrArg (fun q => q.1.2.1) he').trans (hf L p').1.2)))
    · refine ⟨⟨(q.1.1.1, q.1.1.2.1), IsStraightBelow.isTuple X hk hX q.2⟩, Subtype.ext ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf L ⟨(q.1.1.1, q.1.1.2.1), IsStraightBelow.isTuple X hk hX q.2⟩
      refine StructuredShape.Tuple.ext h1 (fun j β => congrFun (congrFun h2 j) β) fun i j β => ?_
      refine (h3 i j β i.isLt).trans ((?_ : _ = _).trans (q.2 i j β i.isLt).symm)
      show X.productWalls (f.app L ⟨_, _⟩).1.2.1 i j β = _
      rw [h2]
  have : IsIso g := by
    have : ∀ L, IsIso (g.app L) := fun L => (isIso_iff_bijective (g.app L)).2 (hg L)
    exact NatIso.isIso_of_isIso_app g
  exact (isWeakEquivalence_of_isIso g).comp h

end CobordismSingularities.Extend
