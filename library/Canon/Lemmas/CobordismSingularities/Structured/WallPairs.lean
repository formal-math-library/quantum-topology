import Canon.Lemmas.CobordismSingularities.SignedCountTheory
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.WallConnected
import Canon.CobordismSingularities.Structured.Evaluation

/-!
# A pair at the wall of a domain wall with values in the integers

In dimension one the two sides of a domain wall carry framed points.  Counting them with signs,
whatever their side, is a functor out of the bordisms of the shorter datum with values in the
integers.  The two points of the link have opposite signs, so it vanishes on every product with a
smoothed link and makes a pair over the frames with the zero family.

## Main definitions and results

* `CobordismSingularities.WallPairs.sidesFramed`: forgetting the sides.
* `CobordismSingularities.WallPairs.sidesCount`: the count.
* `CobordismSingularities.WallPairs.sidesCount_product`: it vanishes on the products with links.
* `CobordismSingularities.WallPairs.linkValues_multipleCount`: so every multiple of it pairs with
  the zero family.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherBord HigherCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace CobordismSingularities.WallPairs

open SignedCount (LineTuples)

/-- The datum of domain walls in dimension one. -/
abbrev datum : StructuredSingularityDatum (0 + 1) (0 + 1) := (wallDatum 0).toStructured

variable {m m' l l' : ℕ} {K K' : Fin (0 + 1) → ℕ}

/-- A vector with its value, the side forgotten. -/
def forgetSide (z : datum.below.toStructuredShape.Graph 0 l) : LineGraph l :=
  (z.1, (⟨PUnit.unit, z.2.snd⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1)))))

/-- The framed tuple of a tuple of the shorter datum. -/
def framedTuple (p : datum.below.toStructuredShape.Tuple m K l) : LineTuples m K l :=
  ⟨(p.1.1, fun β => forgetSide '' p.1.2.1 0 β),
    StableStrTuple.relabel_property (X := WithDiscreteTopology Bool) (Y := PUnit)
      (F := EuclideanSpace ℝ (Fin 1)) (h := fun _ => PUnit.unit) continuous_const
      ⟨(p.1.1, p.1.2.1 0), (isBundleStratum_zero_iff (n := 0 + 1) (j := 0) _ _).1
        ((StructuredShape.isTuple_zero_iff _ _ _ _).1 p.2)⟩⟩

/-- Forgetting the sides commutes with the spatial maps. -/
theorem framedTuple_spatial (f : Fin (l' + 1) → Fin (l + 1))
    (p : datum.below.toStructuredShape.Tuple m K l) :
    framedTuple (StructuredShape.Tuple.spatial f p) = (framedTuple p).spatial f := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩
  · rintro ⟨w, hw, hz⟩
    refine ⟨(z.1, w.2), ?_, Prod.ext rfl (congrArg (fun u : LineGraph l => u.2) hz :)⟩
    have h : GraphInf.map f ((z.1, w.2) : datum.below.toStructuredShape.Graph 0 l') = w :=
      Prod.ext (congrArg (fun u : LineGraph l => u.1) hz :).symm rfl
    show GraphInf.map f ((z.1, w.2) : datum.below.toStructuredShape.Graph 0 l') ∈ p.1.2.1 0 β
    rw [h]
    exact hw

/-- Forgetting the sides commutes with selecting intervals. -/
theorem framedTuple_reindex (g : ∀ d : Fin (0 + 1), Fin (K' d + 1) →o Fin (K d + 1))
    (p : datum.below.toStructuredShape.Tuple m K l) :
    framedTuple (StructuredShape.Tuple.reindex g p) = (framedTuple p).reindex g := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  constructor
  · rintro ⟨w, ⟨hw, hb⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, hb⟩
  · rintro ⟨⟨w, hw, rfl⟩, hb⟩
    exact ⟨w, ⟨hw, hb⟩, rfl⟩

/-- Forgetting the sides commutes with unions over the fibres of pointed maps. -/
theorem framedTuple_gamma (f : Fin (m + 1) → Fin (m' + 1))
    (p : datum.below.toStructuredShape.Tuple m K l) :
    framedTuple (StructuredShape.Tuple.gamma f p) = (framedTuple p).gamma f := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  show forgetSide '' (⋃ b, ⋃ _ : f b.succ = β.succ, p.1.2.1 0 b) =
    ⋃ b, ⋃ _ : f b.succ = β.succ, forgetSide '' p.1.2.1 0 b
  simp only [Set.image_iUnion]

/-- The map to the framed bordisms that forgets the sides. -/
def sidesFramed : datum.below.bord ⟶ PBordFrGamma (0 + 1) (0 + 1) where
  app m :=
    { app := fun K => { app := fun L => ↾fun p => framedTuple p
                        naturality := fun L L' f => by
                          ext p : 3
                          exact framedTuple_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact framedTuple_reindex (fun d => (g.unop d).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact framedTuple_gamma f.hom.toFun p

/-- The signed count of the points of both sides. -/
def sidesCount : datum.below.bord ⟶ (gammaConst (0 + 1)).obj (AddCommMonCat.of ℤ) :=
  sidesFramed ≫ SignedCount.signedCountGamma

/-- The sign of a side: the frame of its point is the end of the half-interval on `true`, and
reversed on `false`. -/
theorem wallFrame_zero (side : Bool) (f : Fin (0 + 1) → ℝ) :
    wallFrame 0 side f 0 = if side then f 0 else -f 0 := by
  cases side <;>
    simp [wallFrame, CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex,
      EuclideanSpace.basisFun, finRotate_one, Equiv.piCongrLeft']

/-- The place in the product of a point of a bordism and a place of the smoothed link. -/
def productPlace {r : ℕ} (P : Fin r → ℝ) (y : TotalInf 1 0) : TotalInf (0 + 1) 0 :=
  (bodySlotEmb 0 y.1 + extendZero r P, (lastTimes (0 + 1) 0 (1 / 2) y.2.1, y.2.2))

/-- Two places of the product are equal only if the points and the places of the link are. -/
theorem productPlace_inj {r : ℕ} {P P' : Fin r → ℝ}
    (h : ∀ q, extendZero r P (bodySlot 0 q) = 0) (h' : ∀ q, extendZero r P' (bodySlot 0 q) = 0)
    {y y' : TotalInf 1 0} (e : productPlace P y = productPlace P' y') : P = P' ∧ y = y' := by
  have e1 : bodySlotEmb 0 y.1 + extendZero r P = bodySlotEmb 0 y'.1 + extendZero r P' :=
    congrArg Prod.fst e
  have hy : y.1 = y'.1 := funext fun q => by
    have := congrFun e1 (bodySlot 0 q)
    simpa [bodySlotEmb, (bodySlot_injective 0).extend_apply, h q, h' q] using this
  refine ⟨extendZero_injective r (add_left_cancel (hy ▸ e1)), Prod.ext hy (Prod.ext ?_ ?_)⟩
  · funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact congrFun (congrArg (fun u : TotalInf (0 + 1) 0 => u.2.1) e :) 0
  · exact (congrArg (fun u : TotalInf (0 + 1) 0 => u.2.2) e :)

variable {c : Fin (0 + 1) → SimplexCategory}

/-- The signed points of the product at a height: those of the bordism, at the two places of the
link, the sign reversed at the place of the side `false`. -/
theorem signedPoints_product (φ : c ⟶ morphismIndex (0 + 1) 0) (p : datum.LastFramed m c 0) (hp)
    (s : datum.SmoothFrame 0) {r : ℕ} (P : Fin 2 → Fin r → ℝ)
    (hS : s.1.2 = WallConnected.wallMove fun β _ => P β) (β : Fin m) (t : ℝ) (b : Bool) :
    GraphInf.signedPoints ((framedTuple (datum.productTuple φ p hp s)).1.2 β) t
        (ExtSimplex.vertex 0) b =
      productPlace (P 0) '' GraphInf.signedPoints (p.1.2 β) t (ExtSimplex.vertex 0) b ∪
        productPlace (P 1) '' GraphInf.signedPoints (p.1.2 β) t (ExtSimplex.vertex 0) (!b) := by
  have hneg : ∀ (v : Bool) (a : ℝ), HasSign v (-a) ↔ HasSign (!v) a := fun v a => by
    cases v <;> simp [HasSign]
  have hv : ∀ (zN : LineGraph 0),
      linkDirection (0 + 1) 0 (splitLast (d := 0) zN.2.snd).1
        (((s.1.1 zN.1.1.2.2).basis.repr.symm (splitLast (d := 0) zN.2.snd).2)) 0 =
          (zN.2.snd : EuclideanSpace ℝ (Fin 1)) 0 := fun zN => by
    simp [linkDirection, splitLast]
  ext y
  constructor
  · rintro ⟨hy, -, z, ⟨w, hw, rfl⟩, rfl, hsign⟩
    obtain ⟨zN, hN, e, q, hq, hz, hlink⟩ : w ∈ datum.productStratum s.1.1 s.1.2 (bodySlotEmb 0)
      id (p.1.2 β) 0 := hw
    rw [hS] at hq
    obtain ⟨i, he, hi⟩ := hq
    dsimp only at he hi
    obtain ⟨i', he', hval⟩ := WallConnected.mem_link_iff.1 hlink
    obtain rfl : i = i' := WallConnected.wallPlace_injective (he.symm.trans he')
    subst hi
    obtain ⟨z1, z2⟩ := w
    dsimp only at hz hval
    subst hz hval
    have hpl : (productVector (n := 0 + 1) (k := 0) (bodySlotEmb 0) zN.1
        (id (extendZero r (P i)), id (0 : ℕ → ℝ))).1 = productPlace (P i) zN.1.1 := rfl
    have hs' : HasSign b (if wallPointSide i then LineGraph.product (l := 0) zN
        else -LineGraph.product (l := 0) zN) := by
      refine cast (congrArg (HasSign b) ?_) hsign
      show lastTimes (0 + 1) 0 0 zN.1.2.2 0 * wallFrame 0 (wallPointSide i) _ 0 = _
      rw [wallFrame_zero, hv]
      simp only [LineGraph.product, mul_ite, mul_neg]
      rfl
    have hmem : zN.1.1.2.1 0 = t := hy
    have hvert : zN.1.1.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    fin_cases i
    · exact Or.inl ⟨zN.1.1,
        ⟨hmem, hvert, zN, hN, rfl, by simpa [wallPointSide] using hs'⟩, hpl.symm⟩
    · exact Or.inr ⟨zN.1.1, ⟨hmem, hvert, zN, hN, rfl,
        (hneg b _).1 (by simpa [wallPointSide] using hs')⟩, hpl.symm⟩
  · have key : ∀ (i : Fin 2) (v : Bool), (∀ a : ℝ, HasSign v a →
        HasSign b (if wallPointSide i then a else -a)) →
        ∀ y' ∈ GraphInf.signedPoints (p.1.2 β) t (ExtSimplex.vertex 0) v,
          productPlace (P i) y' ∈ GraphInf.signedPoints
            ((framedTuple (datum.productTuple φ p hp s)).1.2 β) t (ExtSimplex.vertex 0) b := by
      rintro i v hiv y' ⟨hy, hys, zN, hN, rfl, hsign⟩
      let val : datum.below.toStructuredShape.bundle 0 |>.Total :=
        ⟨WithTopology.toTopology ⊥ (wallPointSide i), wallFrame 0 (wallPointSide i)
          (linkDirection (0 + 1) 0 (splitLast (d := 0) zN.2.snd).1
            ((s.1.1 zN.1.1.2.2).basis.repr.symm (splitLast (d := 0) zN.2.snd).2))⟩
      let w : datum.below.toStructuredShape.Graph 0 0 :=
        (productVector (n := 0 + 1) (k := 0) (bodySlotEmb 0) zN.1 (id (extendZero r (P i)), id 0),
          val)
      refine ⟨hy, hys, forgetSide w, ⟨w, ⟨zN, hN, WallConnected.wallPlace i,
        (extendZero r (P i), 0),
        ?_, rfl, WallConnected.mem_link_iff.2 ⟨i, rfl, rfl⟩⟩, rfl⟩, rfl, ?_⟩
      · rw [hS]
        exact ⟨i, rfl, rfl⟩
      refine cast (congrArg (HasSign b) ?_) (hiv _ hsign)
      show _ = lastTimes (0 + 1) 0 0 zN.1.2.2 0 * wallFrame 0 (wallPointSide i) _ 0
      rw [wallFrame_zero, hv]
      simp only [LineGraph.product, mul_ite, mul_neg]
      rfl
    rintro (⟨y', hy, rfl⟩ | ⟨y', hy, rfl⟩)
    · exact key 0 b (fun a ha => by simpa [wallPointSide] using ha) y' hy
    · exact key 1 (!b) (fun a ha => by simpa [wallPointSide] using (hneg b a).2 ha) y' hy

/-- The count of a product with a smoothed link is zero. -/
theorem signedCount_product (φ : c ⟶ morphismIndex (0 + 1) 0) (p : datum.LastFramed m c 0) (hp)
    (s : datum.SmoothFrame 0) (β : Fin m) :
    PBordFrGamma.signedCount (SignedCount.entry (framedTuple (datum.productTuple φ p hp s)) β) =
      0 := by
  obtain ⟨r, P, hinj, hfree, hS⟩ := WallConnected.exists_eq_wallMove (d := 0) s
  let q := SignedCount.entry (k := fun i => (c (lastDirection datum.length_eq i)).len) p β
  have hfin : ∀ v, (GraphInf.signedPoints (p.1.2 β)
      (PBordFrGamma.middle q (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0) v).Finite :=
    SignedCount.finite_signedPoints_entry p β
  let N : Bool → ℕ := fun v => (GraphInf.signedPoints (p.1.2 β)
    (PBordFrGamma.middle q (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0) v).ncard
  have hmid : PBordFrGamma.middle
      (SignedCount.entry (framedTuple (datum.productTuple φ p hp s)) β) (ExtSimplex.vertex 0) =
        PBordFrGamma.middle q (ExtSimplex.vertex 0) := rfl
  have hN : ∀ v, (GraphInf.signedPoints ((framedTuple (datum.productTuple φ p hp s)).1.2 β)
      (PBordFrGamma.middle q (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0) v).ncard = N v + N !v :=
    fun v => by
      rw [signedPoints_product φ p hp s P hS, Set.ncard_union_eq ?_ ((hfin v).image _)
        ((hfin _).image _)]
      · exact congrArg₂ (· + ·)
          (Set.ncard_image_of_injective _ fun a a' e => (productPlace_inj (hfree 0) (hfree 0) e).2)
          (Set.ncard_image_of_injective _ fun a a' e => (productPlace_inj (hfree 1) (hfree 1) e).2)
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨a, -, rfl⟩ ⟨a', -, e⟩
        exact absurd (hinj (productPlace_inj (hfree 1) (hfree 0) e).1) (by decide)
  show ((GraphInf.signedPoints _ _ _ true).ncard : ℤ) -
    (GraphInf.signedPoints _ _ _ false).ncard = 0
  erw [hmid, hN true, hN false]
  simp only [Bool.not_true, Bool.not_false, Nat.cast_add]
  ring

/-- The count vanishes on every product with a smoothed link, in every dimension of simplices. -/
theorem sidesCount_product (d : SegalGamma × (Fin (0 + 1) → SimplexCategory)ᵒᵖ)
    {L : SimplexCategoryᵒᵖ}
    (x : ((framedSuspension 0 (0 + 1 - (0 + 1)) datum.length_eq ⋙ Mod.forget _).obj d).obj L)
    (s : datum.smoothFrames.obj L) :
    (((sidesCount.app d.1).app d.2).app L ((datum.product.1.app d).app L (x, s)) :
      Fin d.1 → ℤ) = fun _ => 0 := by
  let F := (framedSuspension 0 (0 + 1 - (0 + 1)) datum.length_eq ⋙ Mod.forget _).obj d
  let f := (SimplexCategory.const ⦋0⦌ L.unop 0).op
  let q : F.obj L × datum.smoothFrames.obj L := (x, s)
  have h1 := ConcreteCategory.congr_hom ((datum.product.1.app d).naturality f) q
  have h2 := ConcreteCategory.congr_hom (((sidesCount.app d.1).app d.2).naturality f)
    ((datum.product.1.app d).app L q)
  refine h2.symm.trans ((congrArg (((sidesCount.app d.1).app d.2).app (op ⦋0⦌)) h1.symm).trans ?_)
  funext β
  let y := F.map f x
  refine Eq.trans (congrArg PBordFrGamma.signedCount ?_)
    (signedCount_product y.1.1 y.1.2 (fun h b =>
      StructuredSingularityDatum.framed_empty_of_unitPoint
      _ (y.2 h) b) (datum.smoothFrames.map f s) β)
  have h : (fun _ : Fin (0 + 1) => (0 : Fin (0 + 1))) = id :=
    funext fun i => Subsingleton.elim (α := Fin 1) _ i
  exact (congrArg (StableStrTuple.spatial · _) h).trans (StableStrTuple.spatial_id _)

/-- The integers with only identity morphisms. -/
abbrev integers : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  (gammaConst (0 + 1)).obj (AddCommMonCat.of ℤ)

/-- The map to the integers that is zero everywhere. -/
def zeroTrans (F : SegalGamma × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    F ⟶ Functor.uncurry.obj integers where
  app d := { app := fun _ => ↾fun _ => (fun _ => 0 : Fin d.1 → ℤ) }
  naturality d d' f := by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (funext fun j => by simp [gammaPush] : (fun _ => (0 : ℤ)) =
      gammaPush f.1.hom.toFun fun _ : Fin d.1 => (0 : ℤ))

/-- The family that is zero at every frame. -/
def zeroFamily : (equivariantHom (orthogonalSing (0 + 1 - (0 + 1))) datum.singularFrames
    (boundaryLoopTheories 0 (0 + 1 - (0 + 1)) datum.length_eq integers).X).toSSet _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (SSet.const (coherentNat.ofNatTrans (zeroTrans _))),
    fun c b g p => by
      rw [show g = oneApp (orthogonalSing (0 + 1 - (0 + 1))) c from ContinuousMap.ext fun s =>
        Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
      rw [oneApp_smulApp, oneApp_smulApp]⟩

/-- A multiple of the count. -/
def multipleCount (a : ℤ) : datum.below.bord ⟶ integers :=
  sidesCount ≫ (gammaConst (0 + 1)).map
    (AddCommMonCat.ofHom (X := ℤ) (Y := ℤ) (AddMonoidHom.mulLeft a))

/-- Every multiple of the count has at the links the values of the zero family. -/
theorem linkValues_multipleCount (a : ℤ) :
    (datum.linkValues integers).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (multipleCount a)) =
      (CobordismLow.equivariantPostcomp datum.singularFrames
        (loopTheoriesRestriction 0 (0 + 1 - (0 + 1)) datum.length_eq integers) ≫
          datum.forgetFramed integers).app (op ⦋0⦌) zeroFamily := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext s
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  refine NatTrans.ext (funext fun q => ?_)
  ext x
  let z : ((Functor.uncurry.obj integers).obj σ.left).obj q := (fun _ => 0 : Fin σ.left.1 → ℤ)
  have hz : (((multipleCount a).app σ.left.1).app σ.left.2).app q
      ((datum.product.1.app σ.left).app q
      (@Prod.mk _ (datum.smoothFrames.obj q) x.1
        ((SSet.yonedaEquiv.symm s).app q x.2.2))) = z :=
    (congrArg (fun v : Fin σ.left.1 → ℤ => fun i => a * v i)
      (sidesCount_product σ.left x.1 _)).trans
      (funext fun _ => mul_zero a)
  let F := fst (Functor.uncurry.obj datum.below.bord)
    (CategoryTheory.Prod.snd SegalGamma (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} (0 + 1)).obj (zeroIndex (0 + 1))) ≫
        Functor.uncurry.map (multipleCount a)
  refine Eq.trans (b := ((Functor.uncurry.obj integers).map σ.hom).app q z) ?_ ?_
  · refine Eq.trans ?_ (congrArg (((Functor.uncurry.obj integers).map σ.hom).app q) hz)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality σ.hom) q) _
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((zeroTrans
      (framedSuspension 0 (0 + 1 - (0 + 1)) datum.length_eq ⋙ Mod.forget _)).naturality σ.hom) q)
        x.1).symm

end CobordismSingularities.WallPairs
