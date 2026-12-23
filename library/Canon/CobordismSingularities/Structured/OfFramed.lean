import Canon.CobordismSingularities.Structured.Datum
import Canon.CobordismSingularities.Structured.OfFramedShape
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedLinks

/-!
# Framed singularity data as structured ones

A framed singularity datum is a singularity datum whose spaces of labels are discrete and whose
bundles are trivial.  A framed bordism is a bordism of that datum, its walls the products of the
strata with the links.

## Main definitions

* `CobordismSingularities.SingularityDatum.toStructured X`: the structured datum of a framed one.
* `CobordismSingularities.SingularityDatum.toStructuredBord X`: the map of bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

namespace SingularityDatum

variable {n k : ℕ}

/-- The singularity datum of a framed one: the sets of labels with the discrete topology, the
trivial bundles, and the links with their frame read at the radial component and a vector of the
bundle.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: framed case: discrete X_j, trivial ζ_j, product walls in links; ℝ and ζ_x are orthogonal summands, read in the box as the direction i of the cone and those after it; in the frames at the end of the half-interval the radial vector then comes last, as ζ_x ⊕ ℝ is written. -/
noncomputable def toStructured (X : SingularityDatum n k) : StructuredSingularityDatum n k where
  bundle := X.toShape.toStructured.bundle
  link := X.toShape.toStructured.link
  linkWall := X.toShape.toStructured.linkWall
  length_le := X.length_le
  isLink := SingularityShape.isLinkFibre_toStructured X.isLink
  isLinkBundle := SingularityShape.isLinkBundle_toStructured X.isLink

/-- The structured datum of the shorter datum is the shorter one of the structured datum. -/
theorem toStructured_below (X : SingularityDatum n (k + 1)) :
    X.below.toStructured = X.toStructured.below :=
  rfl

/-- A bordism of a framed datum as one of its structured datum: the same strata, the walls the
products of the strata with the links. -/
noncomputable def toStructuredTuple (X : SingularityDatum n k) {m l : ℕ} {K : Fin n → ℕ}
    (p : X.toShape.Tuple m K l) : X.toStructured.toStructuredShape.Tuple m K l :=
  ⟨(p.1.1, p.1.2, X.toShape.productWalls p.1.2),
    (SingularityShape.isStratified_productWalls X.isLink p.2).isTuple X.toStructured.isDatumShape⟩

/-- The product walls commute with the spatial structure maps. -/
theorem toStructuredTuple_spatial (X : SingularityDatum n k) {m l l' : ℕ} {K : Fin n → ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) (p : X.toShape.Tuple m K l) :
    X.toStructuredTuple (SingularityShape.Tuple.spatial f p) =
      StructuredShape.Tuple.spatial f (X.toStructuredTuple p) := by
  refine StructuredShape.Tuple.ext rfl (fun _ _ => rfl) fun i j β => Set.ext fun w => ?_
  refine SingularityShape.mem_productWalls.trans
    (Iff.trans ?_ SingularityShape.mem_productWalls.symm)
  constructor
  · rintro ⟨⟨zS, hS, zE, hE, hx, hq⟩, hp⟩
    exact ⟨⟨GraphInf.map f zS, hS, zE, hE, hx, congrArg (mapSource f) hq⟩, hp⟩
  · rintro ⟨⟨zS, hS, zE, hE, hx, hq⟩, hp⟩
    have e : GraphInf.map f (w.1.1, zS.2) = zS := Prod.ext (congrArg Prod.fst hq :) rfl
    exact ⟨⟨(w.1.1, zS.2), e.symm ▸ hS, zE, hE, hx, Prod.ext rfl (congrArg Prod.snd hq :)⟩,
      hp⟩

/-- The product walls commute with the simplicial structure maps. -/
theorem toStructuredTuple_reindex (X : SingularityDatum n k) {m l : ℕ} {K K' : Fin n → ℕ}
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.toShape.Tuple m K l) :
    X.toStructuredTuple (SingularityShape.Tuple.reindex g p) =
      StructuredShape.Tuple.reindex g (X.toStructuredTuple p) := by
  refine StructuredShape.Tuple.ext rfl (fun _ _ => rfl) fun i j β => Set.ext fun w => ?_
  refine SingularityShape.mem_productWalls.trans
    (Iff.trans ?_ (and_congr_left' SingularityShape.mem_productWalls).symm)
  constructor
  · rintro ⟨⟨zS, ⟨hS, hB⟩, zE, hE, hx, hq⟩, hp⟩
    have ht : w.1.1.1.2 = zS.1.1.2 := congrArg (fun q => q.1.1.2) hq
    exact ⟨⟨⟨zS, hS, zE, hE, hx, hq⟩, hp⟩, (Set.mem_of_eq_of_mem ht hB :)⟩
  · rintro ⟨⟨⟨zS, hS, zE, hE, hx, hq⟩, hp⟩, hB⟩
    have ht : w.1.1.1.2 = zS.1.1.2 := congrArg (fun q => q.1.1.2) hq
    exact ⟨⟨zS, ⟨hS, (Set.mem_of_eq_of_mem ht.symm hB :)⟩, zE, hE, hx, hq⟩, hp⟩

/-- The product walls commute with the action of pointed maps. -/
theorem toStructuredTuple_gamma (X : SingularityDatum n k) {m m' l : ℕ} {K : Fin n → ℕ}
    (f : Fin (m + 1) → Fin (m' + 1)) (p : X.toShape.Tuple m K l) :
    X.toStructuredTuple (SingularityShape.Tuple.gamma f p) =
      StructuredShape.Tuple.gamma f (X.toStructuredTuple p) := by
  refine StructuredShape.Tuple.ext rfl (fun _ _ => rfl) fun i j b => Set.ext fun w => ?_
  refine SingularityShape.mem_productWalls.trans ?_
  constructor
  · rintro ⟨⟨zS, hS, h⟩, hp⟩
    obtain ⟨β, hβ, hS⟩ := Set.mem_iUnion₂.1 hS
    exact Set.mem_iUnion₂.2
      ⟨β, hβ, SingularityShape.mem_productWalls.2 ⟨⟨zS, hS, h⟩, hp⟩⟩
  · intro h
    obtain ⟨β, hβ, hw⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨⟨zS, hS, h⟩, hp⟩ := SingularityShape.mem_productWalls.1 hw
    exact ⟨⟨zS, Set.mem_iUnion₂.2 ⟨β, hβ, hS⟩, h⟩, hp⟩

/-- The bordisms of a framed datum as bordisms of its structured datum: the same strata, the
identifications of the walls those of the products with the links.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: a framed bordism has walls that are products of embedded manifolds; its identifications are the inclusions of these products in complementary coordinates. -/
noncomputable def toStructuredBord (X : SingularityDatum n k) :
    X.bord ⟶ X.toStructured.bord where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom X.toStructuredTuple
          naturality := fun L L' f => by
            ext p : 3
            exact X.toStructuredTuple_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact X.toStructuredTuple_reindex (fun d => (g.unop d).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact X.toStructuredTuple_gamma f.hom.toFun p

/-- Product walls are moved off a new hyperplane with their strata. -/
theorem toStructuredTuple_toLonger (X : SingularityDatum n (k + 1)) {m l : ℕ} {K : Fin n → ℕ}
    (p : X.below.toShape.Tuple m K l) :
    X.toStructuredTuple (X.toLonger p) = X.toStructured.toLonger (X.below.toStructuredTuple p) := by
  refine StructuredShape.Tuple.ext rfl (fun _ _ => rfl) fun i j β => ?_
  show X.toShape.productWalls (X.toShape.shiftGraphs p.1.2) i j β =
    StructuredShape.shiftWalls (X.below.toShape.productWalls p.1.2) i j β
  induction i using Fin.lastCases with
  | last =>
    simp only [StructuredShape.shiftWalls, Fin.lastCases_last]
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨⟨zS, hS, -⟩, -⟩ := SingularityShape.mem_productWalls.1 hw
    have hS' : zS ∈ X.toShape.shiftGraphs p.1.2 (Fin.last (k + 1)) β := hS
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_last] at hS'
    exact hS'
  | cast i =>
    simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
    have hG : X.toShape.shiftGraphs p.1.2 i.castSucc.succ β =
        GraphInf.shift 1 '' p.1.2 i.succ β := by
      show X.toShape.shiftGraphs p.1.2 i.succ.castSucc β = _
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
      rfl
    have hpt : ∀ s e : PointVector,
        productPoint (k + 1) i (shiftInf 1 s.1, shiftInf 0 s.2) e =
          (shiftInf 1 (productPoint k i s e).1, shiftInf 0 (productPoint k i s e).2) := by
      intro s e
      simp only [productPoint, linkEmb_succ i.isLt.le]
      refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;> cases p <;>
        simp [shiftInf]
    ext w
    constructor
    · intro hw
      obtain ⟨⟨_, hS, zE, hE, hx, hq⟩, hp⟩ := SingularityShape.mem_productWalls.1 hw
      rw [hG] at hS
      obtain ⟨z, hz, rfl⟩ := hS
      refine ⟨((z.1, w.1.2), productPoint k i (z.1.1.1, z.1.2.1) w.1.2),
        SingularityShape.mem_productWalls.2 ⟨⟨z, hz, zE, hE, hx,
          Prod.ext rfl (congrArg Prod.snd hq :)⟩, rfl⟩, ?_⟩
      refine Prod.ext (Prod.ext (congrArg Prod.fst hq :).symm rfl) ?_
      rw [hp, show w.1.1 = (GraphInf.shift 1 z).1 from congrArg Prod.fst hq]
      exact (hpt (z.1.1.1, z.1.2.1) w.1.2).symm
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨⟨z, hz, zE, hE, hx, hq⟩, hp⟩ := SingularityShape.mem_productWalls.1 hv
      refine SingularityShape.mem_productWalls.2
        ⟨⟨GraphInf.shift 1 z, ?_, zE, hE, hx, ?_⟩, ?_⟩
      · rw [hG]
        exact ⟨z, hz, rfl⟩
      · exact congrArg (fun q : FamilyVector n l × PointVector =>
          (((shiftInf 1 q.1.1.1, q.1.1.2), (shiftInf 0 q.1.2.1, q.1.2.2)), q.2)) hq
      · show (shiftInf 1 v.2.1, shiftInf 0 v.2.2) = _
        rw [hp]
        exact (hpt (v.1.1.1.1, v.1.1.2.1) v.1.2).symm

/-- The framed inclusion of the shorter datum becomes the structured one. -/
theorem inclusion_toStructuredBord (X : SingularityDatum n (k + 1)) :
    X.inclusion ≫ X.toStructuredBord = X.below.toStructuredBord ≫ X.toStructured.inclusion := by
  refine NatTrans.ext (funext fun m => ?_)
  ext K L : 4
  refine TypeCat.Fun.ext (funext fun p => ?_)
  exact X.toStructuredTuple_toLonger p

end SingularityDatum

end CobordismSingularities
