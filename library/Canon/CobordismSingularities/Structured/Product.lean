import Canon.CobordismSingularities.Structured.LoopTheories
import Canon.Lemmas.CobordismSingularities.Structured.Product
import Canon.Lemmas.CobordismSingularities.Structured.ProductBdry
import Canon.Lemmas.CobordismSingularities.Structured.ProductOperations

/-!
# Products of bordisms with smoothed fibres

For a singularity datum `X` of length `k + 1` let `d = n - (k + 1)`.  A framed bordism of
dimension `d + 1` times the fibres along a family of frames of the bundle of the greatest
codimension is a bordism of the shorter datum, and a manifold with free boundary times the fibres,
with the cones filled in along the free boundary, is a bordism of `X`.

Both are natural pairings of the cube products with the smoothed frames into the bordisms, which
do not change when the orthogonal group acts on both arguments, and they agree along the
inclusions of the bordisms without singularity.

## Main definitions

* `CobordismSingularities.StructuredSingularityDatum.product`: the products of framed bordisms
  with smoothed fibres.
* `CobordismSingularities.StructuredSingularityDatum.linkObject`: the objects of the fibres.
* `CobordismSingularities.StructuredSingularityDatum.productBdry`: the products of manifolds with
  free boundary with smoothed fibres.

## Main results

* `product_natural`, `productBdry_natural`: they are natural.
* `product_invariant`, `productBdry_invariant`: they do not change under the action of the
  orthogonal group on both arguments.
* `product_inclusion`: they agree along the inclusions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

namespace StructuredSingularityDatum

variable {n k l l' m m' : ℕ} (X : StructuredSingularityDatum n (k + 1))
  {c c' : Fin n → SimplexCategory}

/-- The framed tuples in the last directions of a multi-index. -/
abbrev LastFramed (m : ℕ) (c : Fin n → SimplexCategory) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
    (Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1)
    (n - (k + 1) + 1) m (fun q => (c (lastDirection X.length_eq q)).len) l

/-- The tuples of manifolds with free boundary in the last directions of a multi-index. -/
abbrev LastBdry (m : ℕ) (c : Fin n → SimplexCategory) (l : ℕ) : Type :=
  (halfIntervalEnd (n - (k + 1))).datum.toShape.Tuple m
    (fun q => (c (lastDirection X.length_eq q)).len) l

/-- The product of a tuple of framed bordisms, empty when `φ` is looped, with smoothed fibres. -/
noncomputable def productTuple (φ : c ⟶ morphismIndex n k) (p : X.LastFramed m c l)
    (hp : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ b, p.1.2 b = ∅)
    (s : X.SmoothFrame l) : X.below.toStructuredShape.Tuple m (fun i => (c i).len) l :=
  ⟨(productIntervals X.length_eq φ p.1.1, X.productStrata s.1.1 s.1.2 p.1.2,
    X.productWalls s.1.1 s.1.2 p.1.2), X.isTuple_product s.2 φ p hp⟩

/-- The product of a tuple of manifolds with free boundary, empty when `φ` is looped, with
smoothed fibres. -/
noncomputable def productBdryTuple (φ : c ⟶ morphismIndex n k) (p : X.LastBdry m c l)
    (hp : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ j b, p.1.2 j b = ∅)
    (s : X.SmoothFrame l) : X.toStructuredShape.Tuple m (fun i => (c i).len) l :=
  ⟨(productIntervals X.length_eq φ p.1.1, X.productBdryStrata s.1.1 s.1.2 (p.1.2 0) (p.1.2 1),
    X.productBdryWalls s.1.1 s.1.2 (p.1.2 0) (p.1.2 1)), X.isTuple_productBdry s.2 φ p hp⟩

/-- A product commutes with restriction along maps of extended simplices. -/
theorem productTuple_spatial (φ : c ⟶ morphismIndex n k) (p : X.LastFramed m c l) (hp)
    (s : X.SmoothFrame l) (f : Fin (l' + 1) →o Fin (l + 1))
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ →
      ∀ b, (StableStrTuple.spatial f p).1.2 b = ∅) :
    X.productTuple φ (StableStrTuple.spatial f p) hp'
        ⟨(s.1.1.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩, s.1.2.spatial f),
          IsSmoothing.spatial X s.2 f⟩ =
      StructuredShape.Tuple.spatial f (X.productTuple φ p hp s) :=
  StructuredShape.Tuple.ext (productIntervals_spatial X.length_eq φ p.1.1 f).symm
    (fun j b => X.productStratum_preimage s.1.1 s.1.2 _ _ f (p.1.2 b) j)
    fun i j b => X.productWall_preimage s.1.1 s.1.2 _ _ f (p.1.2 b) i j

/-- A product with free boundary commutes with restriction along maps of extended simplices. -/
theorem productBdryTuple_spatial (φ : c ⟶ morphismIndex n k) (p : X.LastBdry m c l) (hp)
    (s : X.SmoothFrame l) (f : Fin (l' + 1) →o Fin (l + 1))
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ →
      ∀ j b, (SingularityShape.Tuple.spatial f p).1.2 j b = ∅) :
    X.productBdryTuple φ (SingularityShape.Tuple.spatial f p) hp'
        ⟨(s.1.1.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩, s.1.2.spatial f),
          IsSmoothing.spatial X s.2 f⟩ =
      StructuredShape.Tuple.spatial f (X.productBdryTuple φ p hp s) :=
  StructuredShape.Tuple.ext (productIntervals_spatial X.length_eq φ p.1.1 f).symm
    (fun j b => (X.productBdry_preimage s.1.1 s.1.2 (p.1.2 0) (p.1.2 1) f).1 j b)
    fun i j b => (X.productBdry_preimage s.1.1 s.1.2 (p.1.2 0) (p.1.2 1) f).2 i j b

/-- A product commutes with selecting intervals, the tuples being emptied where the selection is
looped. -/
theorem productTuple_reindex (φ : c ⟶ morphismIndex n k) (g : c' ⟶ c) (p : X.LastFramed m c l)
    (hp) (p' : X.LastFramed m c' l) (hp')
    (hI : p'.1.1 = fun q => (p.1.1 q).reindex (g (lastDirection X.length_eq q)).toOrderHom)
    (hG : ∀ b, p'.1.2 b = p.1.2 b ∩ {z | ¬ (UnitPart.looped k (morphismIndex n k)).Mem (g ≫ φ) ∧
      z.1.1.2 ∈ boxFamily p'.1.1})
    (s : X.SmoothFrame l) :
    X.productTuple (g ≫ φ) p' hp' s =
      StructuredShape.Tuple.reindex (fun i => (g i).toOrderHom) (X.productTuple φ p hp s) := by
  have hJ := (productIntervals_reindex X.length_eq φ p.1.1 g).trans
    (congrArg (productIntervals X.length_eq (g ≫ φ)) hI.symm)
  have hbox := fun t s => (lastTimes_mem_box X.length_eq (g ≫ φ) p'.1.1 t s)
  refine StructuredShape.Tuple.ext hJ.symm (fun j b => ?_) fun i j b => ?_
  · show X.productStrata _ _ p'.1.2 j b = X.productStrata _ _ p.1.2 j b ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (productIntervals X.length_eq φ p.1.1 i).reindex
        (g i).toOrderHom}
    rw [hJ]
    simp only [productStrata, hG b]
    exact X.productStratum_inter s.1.1 s.1.2 _ _ {q | _ ∧ q ∈ boxFamily p'.1.1} _ hbox _ j
  · show X.productWalls _ _ p'.1.2 i j b = X.productWalls _ _ p.1.2 i j b ∩
      {w | w.1.1.1.2 ∈ boxFamily fun i => (productIntervals X.length_eq φ p.1.1 i).reindex
        (g i).toOrderHom}
    rw [hJ]
    simp only [productWalls, hG b]
    exact X.productWall_inter s.1.1 s.1.2 _ _ {q | _ ∧ q ∈ boxFamily p'.1.1} _ hbox _ i j

/-- A product with free boundary commutes with selecting intervals, the tuples being emptied where
the selection is looped. -/
theorem productBdryTuple_reindex (φ : c ⟶ morphismIndex n k) (g : c' ⟶ c)
    (p : X.LastBdry m c l) (hp) (p' : X.LastBdry m c' l) (hp')
    (hI : p'.1.1 = fun q => (p.1.1 q).reindex (g (lastDirection X.length_eq q)).toOrderHom)
    (hG : ∀ j b, p'.1.2 j b = p.1.2 j b ∩
      {z | ¬ (UnitPart.looped k (morphismIndex n k)).Mem (g ≫ φ) ∧ z.1.1.2 ∈ boxFamily p'.1.1})
    (s : X.SmoothFrame l) :
    X.productBdryTuple (g ≫ φ) p' hp' s =
      StructuredShape.Tuple.reindex (fun i => (g i).toOrderHom)
        (X.productBdryTuple φ p hp s) := by
  have hJ := (productIntervals_reindex X.length_eq φ p.1.1 g).trans
    (congrArg (productIntervals X.length_eq (g ≫ φ)) hI.symm)
  have hbox := fun t s => (lastTimes_mem_box X.length_eq (g ≫ φ) p'.1.1 t s)
  have h := X.productBdry_inter s.1.1 s.1.2 (p.1.2 0) (p.1.2 1)
    {q | ¬ (UnitPart.looped k (morphismIndex n k)).Mem (g ≫ φ) ∧ q ∈ boxFamily p'.1.1} _ hbox
  have hG' : ∀ j, p'.1.2 j = fun b => p.1.2 j b ∩ {z | ¬ (UnitPart.looped k
      (morphismIndex n k)).Mem (g ≫ φ) ∧ z.1.1.2 ∈ boxFamily p'.1.1} := fun j => funext (hG j)
  refine StructuredShape.Tuple.ext hJ.symm (fun j b => ?_) fun i j b => ?_
  · show X.productBdryStrata _ _ (p'.1.2 0) (p'.1.2 1) j b = X.productBdryStrata _ _ _ _ j b ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (productIntervals X.length_eq φ p.1.1 i).reindex
        (g i).toOrderHom}
    rw [hJ, hG' 0, hG' 1]
    exact h.1 j b
  · show X.productBdryWalls _ _ (p'.1.2 0) (p'.1.2 1) i j b = X.productBdryWalls _ _ _ _ i j b ∩
      {w | w.1.1.1.2 ∈ boxFamily fun i => (productIntervals X.length_eq φ p.1.1 i).reindex
        (g i).toOrderHom}
    rw [hJ, hG' 0, hG' 1]
    exact h.2 i j b

/-- A product commutes with the unions over the fibres of a pointed map. -/
theorem productTuple_gamma (φ : c ⟶ morphismIndex n k) (p : X.LastFramed m c l) (hp)
    (s : X.SmoothFrame l) (f : Fin (m + 1) → Fin (m' + 1))
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ →
      ∀ b, (StableStrTuple.gamma f p).1.2 b = ∅) :
    X.productTuple φ (StableStrTuple.gamma f p) hp' s =
      StructuredShape.Tuple.gamma f (X.productTuple φ p hp s) := by
  refine StructuredShape.Tuple.ext rfl (fun j b => ?_) fun i j b => ?_
  · show X.productStratum _ _ _ _ (⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, p.1.2 β) j = _
    simp only [productStratum_iUnion]
    rfl
  · show X.productWall _ _ _ _ (_ '' ⋃ β : Fin m, ⋃ _ : f β.succ = b.succ, p.1.2 β) i j = _
    simp only [Set.image_iUnion, productWall_iUnion]
    rfl

/-- A product with free boundary commutes with the unions over the fibres of a pointed map. -/
theorem productBdryTuple_gamma (φ : c ⟶ morphismIndex n k) (p : X.LastBdry m c l) (hp)
    (s : X.SmoothFrame l) (f : Fin (m + 1) → Fin (m' + 1))
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ →
      ∀ j b, (SingularityShape.Tuple.gamma f p).1.2 j b = ∅) :
    X.productBdryTuple φ (SingularityShape.Tuple.gamma f p) hp' s =
      StructuredShape.Tuple.gamma f (X.productBdryTuple φ p hp s) :=
  StructuredShape.Tuple.ext rfl
    (fun j b => (X.productBdry_iUnion s.1.1 s.1.2 (p.1.2 0) (p.1.2 1) f).1 j b)
    fun i j b => (X.productBdry_iUnion s.1.1 s.1.2 (p.1.2 0) (p.1.2 1) f).2 i j b

/-- Rotating a framed tuple and the frames together does not change the product. -/
theorem productTuple_smul (φ : c ⟶ morphismIndex n k)
    (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (p : X.LastFramed m c l) (hp)
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ →
      ∀ b, (p.rotate ((blockInclusion (n - (k + 1))).toContinuousMap.comp γ)).1.2 b = ∅)
    (s : X.SmoothFrame l) :
    X.productTuple φ (p.rotate ((blockInclusion (n - (k + 1))).toContinuousMap.comp γ)) hp'
        ⟨(HigherCat.extSing.smulSimplex (n := op (SimplexCategory.mk l)) _ _ γ s.1.1, s.1.2),
          IsSmoothing.smul X s.2 γ⟩ =
      X.productTuple φ p hp s := by
  refine StructuredShape.Tuple.ext rfl (fun j b => ?_) fun i j b => ?_
  · show X.productStratum _ _ _ _ (GraphInf.post (rotateTotal _) '' p.1.2 b) j = _
    refine X.productStratum_image s.1.1 s.1.2 _ _ (fun s' => γ s' • s.1.1 s')
      (GraphInf.post (rotateTotal fun s' => blockInclusion (n - (k + 1)) (γ s')))
      (fun z => ⟨rfl, ?_, ?_⟩) _ j
    · exact (splitLast_blockInclusion (γ z.1.1.2.2) z.2.snd).1
    · show (⟨(γ z.1.1.2.2 • s.1.1 z.1.1.2.2).proj,
          (γ z.1.1.2.2 • s.1.1 z.1.1.2.2).basis.repr.symm (splitLast
            (orthogonalLinearEquiv (blockInclusion _ (γ z.1.1.2.2)) z.2.snd)).2⟩ :
          X.topBundle.Total) = _
      rw [(splitLast_blockInclusion (γ z.1.1.2.2) z.2.snd).2]
      exact X.repr_symm_smul _ _ _
  · show X.productWall _ _ _ _ (_ '' (GraphInf.post (rotateTotal _) '' p.1.2 b)) i j = _
    rw [Set.image_image]
    exact X.productWall_congr s.1.1 s.1.2 _ _ _ (fun _ => rfl) _ i j

/-- Rotating a tuple with free boundary and the frames together does not change the product. -/
theorem productBdryTuple_smul (φ : c ⟶ morphismIndex n k)
    (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (p : X.LastBdry m c l) (hp)
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ j b, (rotateTuple γ p).1.2 j b = ∅)
    (s : X.SmoothFrame l) :
    X.productBdryTuple φ (rotateTuple γ p) hp'
        ⟨(HigherCat.extSing.smulSimplex (n := op (SimplexCategory.mk l)) _ _ γ s.1.1, s.1.2),
          IsSmoothing.smul X s.2 γ⟩ =
      X.productBdryTuple φ p hp s := by
  have h := X.productBdry_image s.1.1 s.1.2 (p.1.2 0) (p.1.2 1) (fun s' => γ s' • s.1.1 s')
    (rotateStratumGraph fun s' => strataMatrix _ 0 (γ s'))
    (rotateStratumGraph fun s' => strataMatrix _ 1 (γ s')) (fun _ => rfl)
    (fun z => ⟨rfl, (splitLast_blockInclusion (γ z.1.1.2.2) z.2.snd).1,
      (congrArg (fun v : EuclideanSpace ℝ (Fin (n - (k + 1))) =>
        (⟨_, (γ z.1.1.2.2 • s.1.1 z.1.1.2.2).basis.repr.symm v⟩ : X.topBundle.Total))
          (splitLast_blockInclusion (γ z.1.1.2.2) z.2.snd).2).trans (X.repr_symm_smul _ _ _)⟩)
    fun z => ⟨rfl, X.repr_symm_smul _ _ _⟩
  exact StructuredShape.Tuple.ext rfl h.1 h.2

/-- The zero map leaves no bordism of a framed tuple. -/
theorem framed_empty_of_unitPoint {K : Fin (n - (k + 1) + 1) → SimplexCategory}
    (a : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1)
      (n - (k + 1) + 1) m (fun q => (K q).len) l)
    (h : StableStrTuple.reindex (fun _ => OrderHom.id)
      (StableStrTuple.gamma (toBasePoint m).hom.toFun a) = a) (b : Fin m) : a.1.2 b = ∅ := by
  rw [← h]
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz.1
  obtain ⟨he, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero b) (he.symm.trans (toBasePoint_toFun m _))

/-- The zero map leaves no manifold of a tuple with free boundary. -/
theorem bdry_empty_of_unitPoint {K : Fin (n - (k + 1) + 1) → SimplexCategory}
    (a : (halfIntervalEnd (n - (k + 1))).datum.toShape.Tuple m (fun q => (K q).len) l)
    (h : SingularityShape.Tuple.reindex (fun _ => OrderHom.id)
      (SingularityShape.Tuple.gamma (toBasePoint m).hom.toFun a) = a) (j : Fin 2) (b : Fin m) :
    a.1.2 j b = ∅ := by
  rw [← h]
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz.1
  obtain ⟨he, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero b) (he.symm.trans (toBasePoint_toFun m _))

/-- A product commutes with restriction along maps of extended simplices, on the suspension. -/
theorem product_spatial (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (θ : L ⟶ L') (q : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ ⋙
      tensorRight X.smoothFrames).obj x).obj L) :
    let q' := ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ ⋙
      tensorRight X.smoothFrames).obj x).map θ q
    X.productTuple q'.1.1.1 q'.1.1.2 (fun h b => framed_empty_of_unitPoint _ (q'.1.2 h) b) q'.2 =
      ((X.below.bord.obj x.1).obj x.2).map θ (X.productTuple q.1.1.1 q.1.1.2
        (fun h b => framed_empty_of_unitPoint _ (q.1.2 h) b) q.2) :=
  X.productTuple_spatial q.1.1.1 q.1.1.2
    (fun h b => framed_empty_of_unitPoint _ (q.1.2 h) b) q.2 θ.unop.toOrderHom
    fun h b => (congrArg (GraphInf.map θ.unop.toOrderHom ⁻¹' ·)
      (framed_empty_of_unitPoint _ (q.1.2 h) b)).trans Set.preimage_empty

/-- A product commutes with maps of the levels of the suspension. -/
theorem product_step {x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : x ⟶ y)
    (L : SimplexCategoryᵒᵖ) (q : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ ⋙
      tensorRight X.smoothFrames).obj x).obj L) :
    let q' := ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ ⋙
      tensorRight X.smoothFrames).map f).app L q
    X.productTuple q'.1.1.1 q'.1.1.2 (fun h b => framed_empty_of_unitPoint _ (q'.1.2 h) b) q'.2 =
      ((Functor.uncurry.obj X.below.bord).map f).app L (X.productTuple q.1.1.1 q.1.1.2
        (fun h b => framed_empty_of_unitPoint _ (q.1.2 h) b) q.2) := by
  have hp : (UnitPart.looped k (morphismIndex n k)).Mem q.1.1.1 →
      ∀ b, (StableStrTuple.gamma f.1.hom.toFun q.1.1.2).1.2 b = ∅ := fun h b => by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
    rw [framed_empty_of_unitPoint _ (q.1.2 h) β] at hz'
    exact hz'
  refine Eq.trans ?_ (congrArg (StructuredShape.Tuple.reindex fun i => (f.2.unop i).toOrderHom)
    (X.productTuple_gamma q.1.1.1 q.1.1.2 (fun h b => framed_empty_of_unitPoint _ (q.1.2 h) b)
      q.2 f.1.hom.toFun hp))
  let Q := (((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).map f ▷
    X.smoothFrames).app L q).1
  have hI : Q.1.2.1.1 = fun i => ((StableStrTuple.gamma f.1.hom.toFun q.1.1.2).1.1 i).reindex
      (f.2.unop (lastDirection X.length_eq i)).toOrderHom := by
    show (pointedProductStep _ _ f q.1.1.1 L q.1.1.2).1.1 = _
    unfold pointedProductStep
    split <;> rfl
  refine X.productTuple_reindex q.1.1.1 f.2.unop _ hp Q.1.2
    (fun h b => framed_empty_of_unitPoint _ (Q.2 h) b) hI (fun b => ?_) q.2
  by_cases h : (UnitPart.looped k (morphismIndex n k)).Mem (f.2.unop ≫ q.1.1.1)
  · exact (framed_empty_of_unitPoint _ (Q.2 h) b).trans
      (Set.eq_empty_of_forall_notMem fun z hz => hz.2.1 h).symm
  · have e : Q.1.2.1.2 b = (StableStrTuple.gamma f.1.hom.toFun q.1.1.2).1.2 b ∩
        {z | z.1.1.2 ∈ boxFamily fun i =>
          ((StableStrTuple.gamma f.1.hom.toFun q.1.1.2).1.1 i).reindex
            (f.2.unop (lastDirection X.length_eq i)).toOrderHom} := by
      show (pointedProductStep _ _ f q.1.1.1 L q.1.1.2).1.2 b = _
      rw [pointedProductStep, if_neg h]
      rfl
    rw [e, hI]
    exact Set.ext fun z => ⟨fun hz => ⟨hz.1, h, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

/-- The products with the objects `E` of the fibres: a natural map of `Γ`-objects in `n`-uple
simplicial spaces from the suspended framed bordisms times the smoothed frames to the bordisms of
the shorter datum, unchanged when `O(d)` acts on both variables.  It is the equivariant assignment
of `E` to the frames of `ζ`, each object of the looping written as a theory of framed bordisms.
At a level a selection `φ` in the first `k` directions, a tuple of framed bordisms `N`
in the last `d + 1` and a smoothed family of frames go to the bordisms `N × E`, the fibres, which
form a continuous family only, moved by the smoothing: a vector of `N` with frame components
`(v, b)` and a vector of the fibre have the value of the fibre at the radial component `b` and the vector of coordinates `v`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.102
Convention: x̃ ↦ E_x̃ extended from the point to every framed N, N ↦ N × E_x̃, as the functor classifying it in the proof of 4.3.11 (p.102, Cor. 2.4.10); at the half-interval's end, framed (x̃, radial last), it is linkObject. k is k+1, d = n-(k+1); a frame has a smoothing, a contractible choice over X̃. -/
noncomputable def product :
    {f : framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ ⋙
          tensorRight X.smoothFrames ⟶ Functor.uncurry.obj X.below.bord //
      ∀ x L (g : (orthogonalSing (n - (k + 1))).obj L)
        (p : ((framedSuspension k (n - (k + 1)) X.length_eq).obj x).X.obj L)
        (s : X.smoothFrames.obj L),
        (f.app x).app L (smulApp _ ((framedSuspension k (n - (k + 1)) X.length_eq).obj x).X g p,
          smulApp _ _ g s) = (f.app x).app L (p, s)} :=
  ⟨{ app := fun x =>
       { app := fun _ => ↾fun q => X.productTuple q.1.1.1 q.1.1.2
           (fun h b => framed_empty_of_unitPoint _ (q.1.2 h) b) q.2
         naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ (X.product_spatial x θ) }
     naturality := fun _ _ f =>
       NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ (X.product_step f L)) },
    fun _ _ g p s => X.productTuple_smul p.1.1 g p.1.2
      (fun h b => framed_empty_of_unitPoint _ (p.2 h) b)
      (fun h b => (congrArg (GraphInf.post _ '' ·)
        (framed_empty_of_unitPoint _ (p.2 h) b)).trans (Set.image_empty _)) s⟩

/-- The objects `E` of the fibres: a smoothed family of frames of `ζ` goes to the moved fibres read
through the frames, closed `k`-morphisms of the bordisms of the shorter datum.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: E_x̃, one per smoothed frame, a frame x̃ with an embedding of the fibre; the radial vector comes first, in direction k, then x̃; an object of Ω^k of the shorter datum's bordisms (k is k + 1) is a cell (1^k, 0…) empty on looped faces, here at time 1/2 in the looped directions. -/
noncomputable def linkObject :
    X.smoothFrames ⟶ (X.below.bord.obj (1 : ℕ)).obj (op (morphismIndex n k)) where
  app L := ↾fun s => X.viewedFibre s
  naturality L L' θ := ConcreteCategory.hom_ext _ _ fun s => by
    let f := θ.unop.toOrderHom
    have hI : (fun d => (linkIntervalsOver n k L.unop.len d).spatial f) =
        linkIntervalsOver n k L'.unop.len :=
      funext fun d => (IntSimplex.spatial_comp f (fun _ => 0) (linkIntervals n k d)).symm
    have hbox : ∀ q : (Fin n → ℝ) × ExtSimplex L'.unop.len,
        (q.1, ExtSimplex.map f q.2) ∈ boxFamily (linkIntervalsOver n k L.unop.len) ↔
          q ∈ boxFamily (linkIntervalsOver n k L'.unop.len) := fun q => by
      rw [← hI]
      rfl
    refine StructuredShape.Tuple.ext hI.symm (fun j _ => ?_) fun i j _ => ?_ <;> ext z <;>
      exact ⟨fun ⟨hb, h'⟩ => ⟨(hbox _).2 hb, h'⟩, fun ⟨hb, h'⟩ => ⟨(hbox _).1 hb, h'⟩⟩

/-- The products of manifolds with free boundary with the fibres along smoothed frames, the cones
on the fibres filled in along the free boundary: the boundary, framed by the frames, is the stratum
of the greatest codimension, and the moved fibres identify its wall with the links.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the maps N ↦ N × E_x with cones on E_x along ∂N, behind η_x : 1 → Z₀(E_x), the value on the cone: N the half-interval; manifolds with free boundary are the bordisms of halfIntervalEnd, the coordinate across the boundary the new radial one; conventions as for product. -/
noncomputable def productBdry (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (cubeProductUnitOnBoundary X.length_eq (Functor.uncurry.obj (halfIntervalEndMod (n - (k + 1))) ⋙
        Mod.forget _)).obj x ⊗ X.smoothFrames ⟶ (X.bord.obj x.1).obj x.2 where
  app _ := ↾fun q => X.productBdryTuple q.1.1.1 q.1.1.2
    (fun h j b => bdry_empty_of_unitPoint _ (q.1.2 h) j b) q.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun q =>
    X.productBdryTuple_spatial q.1.1.1 q.1.1.2
      (fun h j b => bdry_empty_of_unitPoint _ (q.1.2 h) j b) q.2 θ.unop.toOrderHom
      fun h j b => (congrArg (GraphInf.map θ.unop.toOrderHom ⁻¹' ·)
        (bdry_empty_of_unitPoint _ (q.1.2 h) j b)).trans Set.preimage_empty

/-- The products of framed bordisms with smoothed fibres are natural. -/
theorem product_natural (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y) :
    (framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).map f ▷ X.smoothFrames ≫
        X.product.1.app y =
      X.product.1.app x ≫ (Functor.uncurry.obj X.below.bord).map f :=
  X.product.1.naturality f

/-- The products of manifolds with free boundary with smoothed fibres are natural. -/
theorem productBdry_natural (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y) :
    (boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).map f ▷
        X.smoothFrames ≫ X.productBdry y =
      X.productBdry x ≫ (Functor.uncurry.obj X.bord).map f := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun q => ?_)
  have hp : (UnitPart.looped k (morphismIndex n k)).Mem q.1.1.1 →
      ∀ j b, (SingularityShape.Tuple.gamma f.1.hom.toFun q.1.1.2).1.2 j b = ∅ := fun h j b => by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
    rw [bdry_empty_of_unitPoint _ (q.1.2 h) j β] at hz'
    exact hz'
  refine Eq.trans ?_ (congrArg (StructuredShape.Tuple.reindex fun i => (f.2.unop i).toOrderHom)
    (X.productBdryTuple_gamma q.1.1.1 q.1.1.2
      (fun h j b => bdry_empty_of_unitPoint _ (q.1.2 h) j b) q.2 f.1.hom.toFun hp))
  let Q := (((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).map f ▷
    X.smoothFrames).app L q).1
  have hI : Q.1.2.1.1 = fun i =>
      ((SingularityShape.Tuple.gamma f.1.hom.toFun q.1.1.2).1.1 i).reindex
      (f.2.unop (lastDirection X.length_eq i)).toOrderHom := by
    show (pointedProductStep _ _ f q.1.1.1 L q.1.1.2).1.1 = _
    unfold pointedProductStep
    split <;> rfl
  refine X.productBdryTuple_reindex q.1.1.1 f.2.unop _ hp Q.1.2
    (fun h j b => bdry_empty_of_unitPoint _ (Q.2 h) j b) hI (fun j b => ?_) q.2
  by_cases h : (UnitPart.looped k (morphismIndex n k)).Mem (f.2.unop ≫ q.1.1.1)
  · exact (bdry_empty_of_unitPoint _ (Q.2 h) j b).trans
      (Set.eq_empty_of_forall_notMem fun z hz => hz.2.1 h).symm
  · have e : Q.1.2.1.2 j b = (SingularityShape.Tuple.gamma f.1.hom.toFun q.1.1.2).1.2 j b ∩
        {z | z.1.1.2 ∈ boxFamily fun i =>
          ((SingularityShape.Tuple.gamma f.1.hom.toFun q.1.1.2).1.1 i).reindex
            (f.2.unop (lastDirection X.length_eq i)).toOrderHom} := by
      show (pointedProductStep _ _ f q.1.1.1 L q.1.1.2).1.2 j b = _
      rw [pointedProductStep, if_neg h]
      rfl
    rw [e, hI]
    exact Set.ext fun z => ⟨fun hz => ⟨hz.1, h, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

/-- The products of framed bordisms with smoothed fibres do not change when the orthogonal group
acts on both arguments. -/
theorem product_invariant (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (p : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) :
    (X.product.1.app x).app L
        (smulApp _ ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x) g p,
          smulApp _ _ g s) = (X.product.1.app x).app L (p, s) :=
  X.product.2 x L g p s

/-- The products of manifolds with free boundary with smoothed fibres do not change when the
orthogonal group acts on both arguments. -/
theorem productBdry_invariant (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (p : ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) :
    (X.productBdry x).app L
        (smulApp _ ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x) g p,
          smulApp _ _ g s) =
      (X.productBdry x).app L (p, s) :=
  X.productBdryTuple_smul p.1.1 g p.1.2 (fun h j b => bdry_empty_of_unitPoint _ (p.2 h) j b)
    (fun h j b => (congrArg (rotateStratumGraph _ '' ·)
      (bdry_empty_of_unitPoint _ (p.2 h) j b)).trans (Set.image_empty _)) s

/-- The product of a framed tuple followed by the inclusion of the shorter datum is the product
of the tuple with empty free boundary. -/
theorem productTuple_toLonger (φ : c ⟶ morphismIndex n k) (p : X.LastFramed m c l) (hp)
    (hp' : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ j b,
      ((halfIntervalEnd (n - (k + 1))).datum.toLonger
        ((halfIntervalEnd (n - (k + 1))).datum.below.ofFramedTuple (Link.regularLabel 0) p)).1.2 j b
          = ∅)
    (s : X.SmoothFrame l) :
    X.toLonger (X.productTuple φ p hp s) =
      X.productBdryTuple φ ((halfIntervalEnd (n - (k + 1))).datum.toLonger
        ((halfIntervalEnd (n - (k + 1))).datum.below.ofFramedTuple (Link.regularLabel 0) p))
        hp' s := by
  let G₀ : Fin m → Set ((halfIntervalEnd (n - (k + 1))).datum.toShape.Graph 0 l) := fun b =>
    GraphInf.shift 1 '' ((halfIntervalEnd (n - (k + 1))).datum.below.labelGraph
      (Link.regularLabel 0) '' p.1.2 b)
  refine StructuredShape.Tuple.ext rfl (fun j b => ?_) fun i j b => ?_
  · induction j using Fin.lastCases with
    | last =>
      refine Eq.trans (congrFun (Fin.lastCases_last
        (motive := fun j => Fin m → Set (X.toStructuredShape.Graph j l))) b) ?_
      refine Eq.trans ?_ (X.productBdryStrata_last _ _ _ _ b).symm
      refine (Set.eq_empty_of_forall_notMem ?_).symm
      rintro z ⟨zS, hS, -⟩
      exact hS
    | cast j =>
      refine Eq.trans (congrFun (Fin.lastCases_castSucc
        (motive := fun j => Fin m → Set (X.toStructuredShape.Graph j l)) j) b) ?_
      refine Eq.trans ?_ (X.productBdryStrata_castSucc _ _ _ _ j b).symm
      show GraphInf.shift 1 '' X.productStratum s.1.1 s.1.2 (bodySlotEmb k) id (p.1.2 b) j =
        X.productStratum s.1.1 s.1.2 (wallSlotEmb k) (shiftInf 0) (G₀ b) j
      have hG : G₀ b = (fun z => GraphInf.shift 1 ((halfIntervalEnd (n - (k + 1))).datum.below
          |>.labelGraph (Link.regularLabel 0) z)) '' p.1.2 b := Set.image_image _ _ _
      rw [hG]
      exact (X.productStratum_shift s.1.1 s.1.2 _ (wallSlotEmb_shiftInf_add k)
        (fun z => GraphInf.shift 1 ((halfIntervalEnd (n - (k + 1))).datum.below.labelGraph
          (Link.regularLabel 0) z))
        (fun z => ⟨rfl, rfl⟩) (p.1.2 b) j).symm
  · induction i using Fin.lastCases with
    | last =>
      refine Eq.trans (congrFun (congrFun (Fin.lastCases_last (motive := fun i : Fin (k + 1) =>
        Fin ((i : ℕ) + 1) → Fin m → Set (WallGraph n l))) j) b) ?_
      refine Eq.trans ?_ (congrFun (congrFun (Fin.lastCases_last (motive := fun i : Fin (k + 1) =>
        Fin ((i : ℕ) + 1) → Fin m → Set (WallGraph n l))) j) b).symm
      refine (Set.eq_empty_of_forall_notMem ?_).symm
      rintro w ⟨q, ⟨z, hz, -⟩, -⟩
      exact hz
    | cast i =>
      refine Eq.trans (congrFun (congrFun (Fin.lastCases_castSucc (motive := fun i : Fin (k + 1) =>
        Fin ((i : ℕ) + 1) → Fin m → Set (WallGraph n l)) i) j) b) ?_
      refine Eq.trans ?_ (congrFun (congrFun (Fin.lastCases_castSucc
        (motive := fun i : Fin (k + 1) => Fin ((i : ℕ) + 1) → Fin m → Set (WallGraph n l))
          i) j) b).symm
      show WallGraph.shift '' X.productWall s.1.1 s.1.2 (bodySlotEmb k) id
          ((fun z => z.1) '' p.1.2 b) i j =
        X.productWall s.1.1 s.1.2 (wallSlotEmb k) (shiftInf 0) ((fun z => z.1) '' G₀ b) i j
      rw [← X.productWall_shift s.1.1 s.1.2 _ (wallSlotEmb_shiftInf_add k)]
      have hG : G₀ b = (fun z => GraphInf.shift 1 ((halfIntervalEnd (n - (k + 1))).datum.below
          |>.labelGraph (Link.regularLabel 0) z)) '' p.1.2 b := Set.image_image _ _ _
      rw [hG]
      exact congrArg (fun G => X.productWall s.1.1 s.1.2 _ _ G i j)
        ((Set.image_image _ _ (p.1.2 b)).trans
          (Set.image_image (fun z => z.1) (fun z => GraphInf.shift 1
            ((halfIntervalEnd (n - (k + 1))).datum.below.labelGraph (Link.regularLabel 0) z))
              (p.1.2 b)).symm)

/-- An empty framed tuple has no manifold with free boundary. -/
theorem toLonger_empty (p : X.LastFramed m c l) (hp : ∀ b, p.1.2 b = ∅) (j : Fin 2) (b : Fin m) :
    ((halfIntervalEnd (n - (k + 1))).datum.toLonger
      ((halfIntervalEnd (n - (k + 1))).datum.below.ofFramedTuple (Link.regularLabel 0) p)).1.2 j b =
        ∅ := by
  induction j using Fin.lastCases with
  | last => rfl
  | cast j =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    show GraphInf.shift 1 ''
        ((halfIntervalEnd (n - (k + 1))).datum.below.labelGraph _ '' p.1.2 b) = ∅
    rw [hp b, Set.image_empty, Set.image_empty]

/-- The products agree along the inclusions: a product of a framed bordism, as a bordism with
empty deepest stratum, is the product of the manifold with empty free boundary. -/
theorem product_inclusion (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    X.product.1.app x ≫ (X.inclusion.app x.1).app x.2 =
      (Functor.whiskerRight (cubeProductModMap _ k X.length_eq
          (Functor.uncurry.map (halfIntervalEndModInclusion (n - (k + 1))))) (Mod.forget _)).app x ▷
        X.smoothFrames ≫ X.productBdry x :=
  NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun q =>
    X.productTuple_toLonger q.1.1.1 q.1.1.2
      (fun h b => framed_empty_of_unitPoint _ (q.1.2 h) b)
      (fun h j b => by
        exact X.toLonger_empty q.1.1.2 (fun b => framed_empty_of_unitPoint _ (q.1.2 h) b) j b)
      q.2)

end StructuredSingularityDatum

end CobordismSingularities
