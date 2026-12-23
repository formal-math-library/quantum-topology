import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Active
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.FoldCylinder
import Canon.FactorizationHomology.ChiralHomology
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# The slices of cubes and of unions of cubes over a manifold

Folding identifies the active families of single cubes over a framed manifold in the collage with
the unions of cubes over it in the underlying infinity-category of framed manifolds: the slices
over the manifold are isomorphic.

## Main definitions and results

* `FactorizationHomology.CubeCollage.collapseFoldable`, `unionEnd`.
* `FactorizationHomology.CubeCollage.unionSlice`, `isIso_unionSlice`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory InfinityCat
open CartesianMonoidalCategory (fst snd)

noncomputable section

/-- A chain below an element in the image of an order embedding comes from its source. -/
theorem CoherentNerve.Chains.exists_push_eq {K J : Type} [LinearOrder K] [LinearOrder J]
    (f : K →o J) (hf : ∀ k l, f k ≤ f l → k ≤ l) {i j : K} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (f i) (f j)).obj d) (hs : ∀ x, x ≤ f j → x ∈ Set.range f) :
    ∃ s', Chains.push f s' = s := by
  let pre : (SimplicialThickening.mk (f i) ⟶ SimplicialThickening.mk (f j)) ⥤
      (SimplicialThickening.mk i ⟶ SimplicialThickening.mk j) :=
    { obj := fun p =>
        { I := f ⁻¹' p.I
          left := p.left
          right := p.right
          left_le := fun k hk => hf _ _ (p.left_le _ hk)
          le_right := fun k hk => hf _ _ (p.le_right _ hk) }
      map := fun g => ⟨⟨⟨Set.preimage_mono g.1.1.1⟩⟩⟩ }
  refine ⟨s ⋙ pre, Chains.ext fun k => ?_⟩
  show f '' (f ⁻¹' (s.obj k).I) = (s.obj k).I
  ext x
  refine ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ?_⟩
  obtain ⟨y, rfl⟩ := hs x ((s.obj k).le_right x hx)
  exact ⟨y, hx, rfl⟩

namespace FactorizationHomology.CubeCollage

open Canon.coherentNerve (objAt arrowToPoint SliceRetraction)

variable {n : ℕ}

theorem isUnary_familyObj {X : FrFam.{0} n} (hX : X.card = 1) : IsUnary (familyObj X) :=
  Or.inr hX

theorem objAt_last {X : FrFam.{0} n} {m : SimplexCategoryᵒᵖ}
    (x : (SSet.overVertex (familyVertex X)).obj m) :
    objAt x.1 ⟨⟨Fin.last _⟩⟩ = familyObj X :=
  (Canon.coherentNerve.point_eq x ⟨⟨Fin.last _⟩⟩ rfl).symm.trans (point_familyVertex X)

theorem isCubes_objAt {X : FrFam.{0} n} {m : SimplexCategoryᵒᵖ}
    (x : (activeSlice X : SSet.{0}).obj m) (i : Fin (m.unop.len + 1)) :
    IsCubes (objAt x.1.1 ⟨⟨i.castSucc⟩⟩) :=
  (((activeRetraction (familyVertex X)).mem_fixedSlice_iff x.1).1 x.2 i).1

/-- A simplex of the active slice over a family with one piece, with the vertex, is foldable. -/
theorem mem_foldable {X : FrFam.{0} n} (hX : X.card = 1) {m : SimplexCategoryᵒᵖ}
    (x : (activeSlice X : SSet.{0}).obj m) :
    x.1.1 ∈ (foldable n).obj (op ⦋m.unop.len + 1⦌) := by
  refine ⟨fun z => ?_, fun z w L p t i hi => ?_⟩
  · obtain ⟨⟨z⟩⟩ := z
    induction z using Fin.lastCases with
    | last => rw [objAt_last]; exact isUnary_familyObj hX
    | cast k => exact Or.inl (isCubes_objAt x k)
  · have h := Canon.coherentNerve.map_comp_arrowToPoint (toGamma n) x.1 p
    have hfix : ∀ i, (arrowToPoint (toGamma n) x.1 z).toFun i ≠ none := by
      obtain ⟨⟨z⟩⟩ := z
      induction z using Fin.lastCases with
      | last =>
        rw [Canon.coherentNerve.arrowToPoint_of_eq_last (toGamma n) x.1 rfl]
        have key : ∀ {a b : Canon.SegalGamma} (e : a = b) j, (eqToHom e).toFun j ≠ none := by
          rintro a _ rfl j
          exact Option.some_ne_none j
        exact key _
      | cast k => exact (((activeRetraction (familyVertex X)).mem_fixedSlice_iff x.1).1 x.2 k).2
    refine hfix i ((congrArg (fun φ => φ.toFun i) h).symm.trans ?_)
    show (((toGamma n).map ((x.1.1.map z w).app L p)).toFun i).bind _ = none
    rw [show ((toGamma n).map ((x.1.1.map z w).app L p)).toFun i = none from
      (congrArg (fun φ : index (objAt x.1.1 z) ⟶ index (objAt x.1.1 w) => φ.toFun i)
        (indexMap_homAt_eq ((x.1.1.map z w).app L p) (stdSimplex.vertex 0) t)).trans hi]
    rfl

/-- The simplices of the active slice collapsing onto the vertex, as foldable simplices. -/
def collapseFoldable {X : FrFam.{0} n} (hX : X.card = 1) :
    SSet.uliftFunctor.{w, 0}.obj (activeSlice X : SSet.{0}) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) where
  app m := ↾fun q => ⟨⟨(nerve n).map
      (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv q.2)).op q.1.down.1.1,
    (foldable n).map _ (mem_foldable hX q.1.down)⟩⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun q => by
    refine ULift.ext _ _ (Subtype.ext ?_)
    show (nerve n).map _ ((nerve n).map _ q.1.down.1.1) =
      (nerve n).map g ((nerve n).map _ q.1.down.1.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine congrArg (fun k => (nerve n).map k q.1.down.1.1) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    show (SSet.overVertex.extendLast g.unop).toOrderHom
        (if (SSet.stdSimplex.objEquiv q.2).toOrderHom (g.unop.toOrderHom i) = 0 then i.castSucc
          else Fin.last _) =
      if (SSet.stdSimplex.objEquiv q.2).toOrderHom (g.unop.toOrderHom i) = 0 then
        (g.unop.toOrderHom i).castSucc else Fin.last _
    split_ifs
    · exact SSet.overVertex.extendLast_castSucc g.unop i
    · exact SSet.overVertex.extendLast_last g.unop

/-- The map putting the cubes of a foldable simplex in their unions. -/
def unionEnd (n : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⟶ FrOp.{w} n :=
  SSet.ι₁ ≫ foldCylinder n

theorem isSideLift_unionEnd {m : SimplexCategoryᵒᵖ} (S : (foldable n : SSet.{0}).obj m)
    (i j : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) {d : SimplexCategoryᵒᵖ}
    (e : (i ⟶[SSet.{0}] j).obj d) (t) :
    IsSideLift 1 1 (homAt ((S.1.map i j).app d e) t)
      (FrFam.simplexMap ((((unionEnd.{w} n).app m ⟨S⟩).map i j).app d e) t) :=
  isSideLift_sideSimplex (s := 1) (t := 1) le_rfl (S.2.1 j) _ (S.2.2 i j d e) t

theorem mem_underlying_unionEnd {m : SimplexCategoryᵒᵖ}
    (S : (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).obj m) :
    (unionEnd.{w} n).app m S ∈ (underlying (FrOp.proj.{w} n)).obj m := by
  refine (mem_underlying_proj_iff _).2 ⟨fun i => card_unionObj (S.down.2.1 i),
    fun i j d e t k => ?_⟩
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ((isSideLift_unionEnd S.down i j e t).2 k)
  obtain ⟨ε, hε⟩ := FrFam.Hom.exists_slot _ hl
  exact ⟨l, ε, hε, trivial⟩

/-- The map putting the cubes in their unions, into the underlying infinity-category. -/
def unionMap (n : ℕ) : SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⟶
    (underlying (FrOp.proj.{w} n) : SSet.{w}) :=
  SSet.Subcomplex.lift (unionEnd n) (by rintro m _ ⟨S, rfl⟩; exact mem_underlying_unionEnd S)

theorem familyVertex_mem_foldable {X : FrFam.{0} n} (hX : X.card = 1) :
    familyVertex X ∈ (foldable n).obj (op ⦋0⦌) :=
  ⟨fun _ => isUnary_familyObj hX, fun z w L p t i => by
    obtain ⟨⟨z⟩⟩ := z
    obtain ⟨⟨w⟩⟩ := w
    obtain rfl : z = w := Subsingleton.elim (α := Fin 1) z w
    exact (congrArg (fun e => FrFam.Hom.index (homAt e t).1 i)
      (Canon.coherentNerve.map_self_eq_eId (familyVertex X) ⟨⟨z⟩⟩ L p)).trans_ne
        (Option.some_ne_none i)⟩

/-- A piece as a vertex among the foldable simplices. -/
def pieceFoldable (P : Piece n) :
    (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})) _⦋0⦌ :=
  ⟨⟨familyVertex (FrFam.single P), familyVertex_mem_foldable rfl⟩⟩

theorem unionMap_pieceFoldable (P : Piece n) :
    (unionMap.{w} n).app _ (pieceFoldable P) = IsChiralHomology.pieceVertex P := by
  refine Subtype.ext (EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
    (Category.comp_id _).trans ?_)
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  ext d e
  rw [CoherentNerve.Chains.eq_id e]
  exact (congrArg (fun φ => φ.app d PUnit.unit)
    (((unionMap.{w} n).app _ (pieceFoldable P)).1.map_id ⟨⟨i⟩⟩)).trans
      (congrArg (fun φ => φ.app d PUnit.unit)
        ((FrOp.vertex (FrFam.single.{w} P)).map_id ⟨⟨i⟩⟩)).symm

/-- The unions of cubes in the underlying infinity-category. -/
abbrev unionPart (n : ℕ) : (underlying (FrOp.proj.{w} n) : SSet.{w}).Subcomplex :=
  (CubeUnions n).preimage (underlying (FrOp.proj n)).ι

/-- The unions of cubes in the slice over a piece. -/
abbrev unionsOver (P : Piece n) :
    (SSet.overVertex (IsChiralHomology.pieceVertex.{w} P)).Subcomplex :=
  (unionPart n).preimage (SSet.overVertex.forget _)

/-- A simplex of the active slice with the vertex, as a simplex of the underlying
infinity-category. -/
def coneSimplex {P : Piece n} {m : SimplexCategoryᵒᵖ}
    (x : (activeSlice (FrFam.single.{0} P) : SSet.{0}).obj m) :
    (underlying (FrOp.proj.{w} n) : SSet.{w}).obj (op ⦋m.unop.len + 1⦌) :=
  (unionMap n).app _ ⟨⟨x.1.1, mem_foldable rfl x⟩⟩

theorem map_last_coneSimplex {P : Piece n} {m : SimplexCategoryᵒᵖ}
    (x : (activeSlice (FrFam.single.{0} P) : SSet.{0}).obj m) :
    (underlying (FrOp.proj.{w} n) : SSet.{w}).map
        (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op (coneSimplex x) =
      IsChiralHomology.pieceVertex P := by
  refine (NatTrans.naturality_apply (unionMap.{w} n) _ _).symm.trans
    ((congrArg ((unionMap.{w} n).app _) ?_).trans (unionMap_pieceFoldable P))
  exact ULift.ext _ _ (Subtype.ext x.1.2)

theorem coneSimplex_mem {P : Piece n} {m : SimplexCategoryᵒᵖ}
    (x : (activeSlice (FrFam.single.{0} P) : SSet.{0}).obj m) :
    (underlying (FrOp.proj.{w} n) : SSet.{w}).map (SSet.overVertex.initialFace m.unop).op
      (coneSimplex x) ∈ (unionPart.{w} n).obj m := by
  refine ⟨((underlying (FrOp.proj.{w} n) : SSet.{w}).map _ (coneSimplex x)).2, ?_⟩
  let S : (foldable n : SSet.{0}).obj m :=
    (foldable n : SSet.{0}).map (SSet.overVertex.initialFace m.unop).op
      ⟨x.1.1, mem_foldable rfl x⟩
  have hcube : ∀ z, IsCubes (objAt S.1 z) := fun z => isCubes_objAt x z.as.down
  refine (congrArg (fun T => T ∈ (FrOp.rectilinearPart.{w} n).obj m)
    (show ((underlying (FrOp.proj.{w} n) : SSet.{w}).map
      (SSet.overVertex.initialFace m.unop).op (coneSimplex x)).1 = (unionEnd.{w} n).app m ⟨S⟩ from
        congrArg Subtype.val (NatTrans.naturality_apply (unionMap.{w} n) _ _).symm)).mpr
    fun i j d e t => ?_
  exact (isSideLift_unionEnd.{w} S i j e t).isRectilinear_of_isCubes (hcube i) (hcube j)

/-- Folding the cubes over a piece. -/
def unionSlice (P : Piece n) :
    SSet.uliftFunctor.{w, 0}.obj (activeSlice (FrFam.single.{0} P) : SSet.{0}) ⟶
      (unionsOver.{w} P : SSet.{w}) where
  app _ := ↾fun x => ⟨⟨coneSimplex x.down, map_last_coneSimplex x.down⟩, coneSimplex_mem x.down⟩
  naturality m _ g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Subtype.ext
    (NatTrans.naturality_apply (unionMap.{w} n) (SSet.overVertex.extendLast g.unop).op
      (⟨⟨x.down.1.1, mem_foldable rfl x.down⟩⟩ :
        (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).obj (op ⦋m.unop.len + 1⦌))))

theorem eq_of_unionEnd_eq {m : SimplexCategoryᵒᵖ} (A A' : (foldable n : SSet.{0}).obj m)
    (hobj : ∀ z, objAt A.1 z = objAt A'.1 z)
    (hS : (unionEnd.{w} n).app _ ⟨A⟩ = (unionEnd.{w} n).app _ ⟨A'⟩) : A = A' := by
  obtain ⟨⟨o, f, hid, hcomp⟩, hA⟩ := A
  obtain ⟨⟨o', f', hid', hcomp'⟩, hA'⟩ := A'
  obtain rfl : o = o' := funext hobj
  obtain rfl : f = f' := funext fun i => funext fun j => by
    ext d e
    have hm : ((unionEnd.{w} n).app _ ⟨⟨⟨o, f, hid, hcomp⟩, hA⟩⟩).map i j =
        ((unionEnd.{w} n).app _ ⟨⟨⟨o, f', hid', hcomp'⟩, hA'⟩⟩).map i j :=
      eq_of_heq (congr_arg_heq (fun F : EnrichedFunctor SSet.{0} _ (FrFam.{w} n) => F.map i j) hS)
    refine homAt_ext fun t => ?_
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    have : Nonempty (stdSimplex ℝ (Fin (d.unop.len + 1))) := ⟨stdSimplex.vertex 0⟩
    let Y := FrFam.simplexMap ((((unionEnd.{w} n).app _ ⟨⟨_, hA⟩⟩).map i j).app d e)
    have hy : ∀ t, IsSideLift.{w} 1 1 (homAt ((f i j).app d e) t) (Y t) :=
      isSideLift_unionEnd.{w} ⟨_, hA⟩ i j e
    have hY : ∀ t, FrFam.simplexMap
        ((((unionEnd.{w} n).app _ ⟨⟨⟨o, f', hid', hcomp'⟩, hA'⟩⟩).map i j).app d e) t = Y t :=
      fun t => (congrArg (fun φ : (i ⟶[SSet.{0}] j) ⟶
        (((unionEnd.{w} n).app _ ⟨⟨⟨o, f, hid, hcomp⟩, hA⟩⟩).obj i ⟶[SSet.{0}]
          ((unionEnd.{w} n).app _ ⟨⟨⟨o, f, hid, hcomp⟩, hA⟩⟩).obj j) =>
            FrFam.simplexMap (φ.app d e) t) hm).symm
    have hy' : ∀ t, IsSideLift.{w} 1 1 (homAt ((f' i j).app d e) t) (Y t) := fun t => by
      have h2 := isSideLift_unionEnd.{w} ⟨⟨o, f', hid', hcomp'⟩, hA'⟩ i j e t
      exact hY t ▸ h2
    exact DFunLike.congr_fun ((existsUnique_collageLift.{w} (homAt ((f i j).app d e) t).2.2 Y
      (fun t => (hy t).2) fun hB hC t => (hy t).isRectilinear_of_isCubes hB hC).unique
        (y₁ := TopCat.toSSetObjEquiv
          (TopCat.of ((show CubeCollage n from o i) ⟶ (show CubeCollage n from o j))) d
          ((f i j).app d e))
        (y₂ := TopCat.toSSetObjEquiv
          (TopCat.of ((show CubeCollage n from o i) ⟶ (show CubeCollage n from o j))) d
          ((f' i j).app d e)) hy hy') t
  rfl

theorem injective_unionSlice (P : Piece n) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((unionSlice.{w} P).app m) := by
  rintro ⟨x⟩ ⟨x'⟩ h
  have hS : (unionEnd.{w} n).app _ ⟨⟨x.1.1, mem_foldable rfl x⟩⟩ =
      (unionEnd.{w} n).app _ ⟨⟨x'.1.1, mem_foldable rfl x'⟩⟩ :=
    congrArg (fun z => z.1.1.1) h
  have hobj : ∀ z, objAt x.1.1 z = objAt x'.1.1 z := by
    rintro ⟨⟨z⟩⟩
    induction z using Fin.lastCases with
    | last => rw [objAt_last, objAt_last]
    | cast k =>
      exact eq_of_unionObj_eq.{w} (isCubes_objAt x k) (isCubes_objAt x' k)
        (congrFun (congrArg EnrichedFunctor.obj hS) ⟨⟨k.castSucc⟩⟩)
  have key := eq_of_unionEnd_eq ⟨x.1.1, mem_foldable rfl x⟩ ⟨x'.1.1, mem_foldable rfl x'⟩ hobj hS
  exact ULift.ext _ _ (Subtype.ext (Subtype.ext (congrArg Subtype.val key :)))

/-- A coherent diagram of unions of cubes and pieces comes from the collage. -/
theorem exists_foldable {m : SimplexCategoryᵒᵖ} (S : (FrOp.{w} n).obj m)
    (κ : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → CubeCollage n)
    (hκ : ∀ z, S.obj z = unionObj (κ z)) (hu : ∀ z, IsUnary (κ z))
    (hle : ∀ z w, z.as ≤ w.as → IsCubes (κ w) → IsCubes (κ z))
    (hact : ∀ z w d e t i, FrFam.Hom.index (FrFam.simplexMap ((S.map z w).app d e) t) i ≠ none)
    (hrect : ∀ z w, IsCubes (κ z) → IsCubes (κ w) → ∀ d e t,
      FrFam.Hom.IsRectilinear (FrFam.simplexMap ((S.map z w).app d e) t)) :
    ∃ A : (foldable n : SSet.{0}).obj m,
      (∀ z, objAt A.1 z = κ z) ∧ (unionEnd.{w} n).app m ⟨A⟩ = S := by
  obtain ⟨o, f, hid, hcomp⟩ := S
  obtain rfl : o = fun z => unionObj (κ z) := funext hκ
  have hex : ∀ (i j : ULift.{0} (Fin (m.unop.len + 1))) (d : SimplexCategoryᵒᵖ)
      (e : (CoherentNerve.Chains i j).obj d), ∃! x : (κ ⟨i⟩ ⟶[SSet.{0}] κ ⟨j⟩).obj d,
        ∀ t, IsSideLift.{w} 1 1 (homAt x t) (FrFam.simplexMap ((f ⟨i⟩ ⟨j⟩).app d e) t) := by
    intro i j d e
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    have : Nonempty (stdSimplex ℝ (Fin (d.unop.len + 1))) := ⟨stdSimplex.vertex 0⟩
    refine ((TopCat.toSSetObjEquiv (TopCat.of (κ ⟨i⟩ ⟶ κ ⟨j⟩)) d).existsUnique_congr
      (q := fun x => ∀ t, IsSideLift.{w} 1 1 (x t)
        (FrFam.simplexMap ((f ⟨i⟩ ⟨j⟩).app d e) t)) fun _ => Iff.rfl).2 ?_
    exact existsUnique_collageLift.{w}
      (hle ⟨i⟩ ⟨j⟩ (CoherentNerve.Chains.le_of_chain e)) (FrFam.simplexMap ((f ⟨i⟩ ⟨j⟩).app d e))
      (hact ⟨i⟩ ⟨j⟩ d e) fun hB hC => hrect ⟨i⟩ ⟨j⟩ hB hC d e
  choose L hL hLu using hex
  let D : CoherentNerve.Diagram fun i : ULift.{0} (Fin (m.unop.len + 1)) => κ ⟨i⟩ :=
    { app := L
      app_map := fun i j d d' θ e => by
        refine (hLu i j d' _ _ fun t => ?_).symm
        rw [NatTrans.naturality_apply (f ⟨i⟩ ⟨j⟩) θ e]
        exact hL i j d e (stdSimplex.map θ.unop t)
      app_id := fun i d => by
        refine (hLu i i d _ _ fun t => ?_).symm
        have hid' : (f ⟨i⟩ ⟨i⟩).app d (CoherentNerve.Chains.id i d) =
            (eId SSet.{0} (unionObj.{w} (κ ⟨i⟩))).app d PUnit.unit :=
          congrArg (fun φ => φ.app d PUnit.unit) (hid ⟨i⟩)
        rw [hid']
        exact isSideLift_id 1 (κ ⟨i⟩)
      app_comp := fun i j k d e e' => by
        refine (hLu i k d _ _ fun t => ?_).symm
        have hcomp' : (f ⟨i⟩ ⟨k⟩).app d (CoherentNerve.Chains.comp e e') =
            CoherentNerve.sComp ((f ⟨i⟩ ⟨j⟩).app d e) ((f ⟨j⟩ ⟨k⟩).app d e') :=
          congrArg (fun φ : ((SimplicialThickening.mk i ⟶[SSet] SimplicialThickening.mk j) ⊗
            (SimplicialThickening.mk j ⟶[SSet] SimplicialThickening.mk k) : SSet.{0}) ⟶
              (unionObj.{w} (κ ⟨i⟩) ⟶[SSet.{0}] unionObj (κ ⟨k⟩)) => φ.app d (e, e'))
                (hcomp ⟨i⟩ ⟨j⟩ ⟨k⟩)
        rw [hcomp']
        refine (congrArg₂ (IsSideLift.{w} 1 1) (homAt_comp _ _ t)
          (FrFam.simplexMap_sComp _ _ t)).mpr ?_
        exact (hL i j d e t).comp (hL j k d e' t) }
  let A : (nerve n).obj m := show EnrichedFunctor SSet.{0} _ (CubeCollage n) from D.toFunctor
  have hA : A ∈ (foldable n).obj m :=
    ⟨hu, fun z w d e t => (hL z.as w.as d e t).index_ne_none⟩
  refine ⟨⟨A, hA⟩, fun _ => rfl, EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
    (Category.comp_id _).trans ?_⟩
  ext d e
  exact Eq.symm (eq_sideSimplex.{w} (s := 1) (t := 1) le_rfl (hu j) ((A.map i j).app d e)
    (hA.2 i j d e) fun t => hL i.as j.as d e t)

theorem eq_familyVertex {P : Piece n} (v : (foldable n : SSet.{0}) _⦋0⦌)
    (h : objAt v.1 ⟨⟨0⟩⟩ = familyObj (FrFam.single P))
    (hU : (unionEnd.{w} n).app _ ⟨v⟩ = (IsChiralHomology.pieceVertex.{w} P).1) :
    v.1 = familyVertex (FrFam.single P) := by
  refine congrArg Subtype.val (eq_of_unionEnd_eq.{w} v
    ⟨_, familyVertex_mem_foldable (X := FrFam.single P) rfl⟩ (fun z => ?_)
      (hU.trans (congrArg Subtype.val (unionMap_pieceFoldable.{w} P)).symm))
  obtain ⟨⟨z⟩⟩ := z
  obtain rfl : (0 : Fin 1) = z := Subsingleton.elim (α := Fin 1) _ _
  exact h

theorem map_const_eq_familyVertex {P : Piece n} {k : SimplexCategory}
    (A : (foldable n : SSet.{0}).obj (op k)) (i : Fin (k.len + 1))
    (h : objAt A.1 ⟨⟨i⟩⟩ = familyObj (FrFam.single P))
    (hU : (FrOp.{w} n).map (SimplexCategory.const ⦋0⦌ k i).op ((unionEnd.{w} n).app _ ⟨A⟩) =
      (IsChiralHomology.pieceVertex.{w} P).1) :
    (nerve n).map (SimplexCategory.const ⦋0⦌ k i).op A.1 = familyVertex (FrFam.single P) :=
  have key : ∀ {Y : SSet.{0}} {Z : SSet.{w}} (τ : SSet.uliftFunctor.{w, 0}.obj Y ⟶ Z)
      {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (a : Y.obj m),
      τ.app m' ⟨Y.map g a⟩ = Z.map g (τ.app m ⟨a⟩) :=
    fun τ _ _ g a => NatTrans.naturality_apply τ g ⟨a⟩
  eq_familyVertex ((foldable n : SSet.{0}).map (SimplexCategory.const ⦋0⦌ k i).op A) h
    ((key (unionEnd.{w} n) _ A).trans hU)

theorem surjective_unionSlice (P : Piece n) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((unionSlice.{w} P).app m) := by
  intro u
  obtain ⟨hcard, hin⟩ := (mem_underlying_proj_iff u.1.1.1).1 u.1.1.2
  have hlast : u.1.1.1.obj ⟨⟨Fin.last _⟩⟩ = FrFam.single P :=
    congrArg (fun z => EnrichedFunctor.obj z.1 ⟨⟨0⟩⟩) u.1.2
  let ι : ULift.{0} (Fin (m.unop.len + 1)) →o ULift.{0} (Fin (m.unop.len + 1 + 1)) :=
    (SSet.overVertex.initialFace m.unop).toOrderHom.uliftMap
  have hrect : ∀ (i j : Fin (m.unop.len + 1)) (d : SimplexCategoryᵒᵖ)
      (e : (CoherentNerve.Chains (ι ⟨i⟩) (ι ⟨j⟩)).obj d) (t), FrFam.Hom.IsRectilinear
        (FrFam.simplexMap ((u.1.1.1.map ⟨ι ⟨i⟩⟩ ⟨ι ⟨j⟩⟩).app d e) t) := by
    intro i j d e t
    have hrange : ∀ x, x ≤ ι ⟨j⟩ → x ∈ Set.range ι := by
      rintro ⟨x⟩ hx
      refine ⟨⟨x.castLT ?_⟩, rfl⟩
      exact lt_of_le_of_lt (show x.val ≤ j.val from hx) j.isLt
    obtain ⟨e', rfl⟩ := CoherentNerve.Chains.exists_push_eq ι
      (fun k l h => Fin.castSucc_le_castSucc_iff.1 h) e hrange
    exact (show ((underlying (FrOp.proj.{w} n) : SSet.{w}).map
      (SSet.overVertex.initialFace m.unop).op u.1.1) ∈ (unionPart.{w} n).obj m from u.2).2
        ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ d e' t
  have hobj : ∀ z, ∃ B : CubeCollage n, u.1.1.1.obj z = unionObj B ∧
      (z.as.down ≠ Fin.last _ → IsCubes B) ∧
      (z.as.down = Fin.last _ → B = familyObj (FrFam.single P)) := by
    rintro ⟨⟨z⟩⟩
    induction z using Fin.lastCases with
    | last =>
      exact ⟨familyObj (FrFam.single P), hlast, fun h => absurd rfl h, fun _ => rfl⟩
    | cast k =>
      have hone := hcard ⟨⟨k.castSucc⟩⟩
      have hrid : FrFam.Hom.IsRectilinear (𝟙 (u.1.1.1.obj ⟨⟨k.castSucc⟩⟩)) := by
        have h := hrect k k (op ⦋0⦌) (CoherentNerve.Chains.id _ _) (stdSimplex.vertex 0)
        refine (congrArg FrFam.Hom.IsRectilinear ?_).mp h
        exact congrArg (fun x => FrFam.simplexMap x (stdSimplex.vertex 0))
          (congrArg (fun φ => φ.app (op ⦋0⦌) PUnit.unit) (u.1.1.1.map_id ⟨⟨k.castSucc⟩⟩))
      obtain ⟨l, hl⟩ := (isRectilinear_id_iff _).1 hrid ⟨0, hone.symm ▸ Nat.one_pos⟩
      refine ⟨cubesObj n l, ?_, fun _ => rfl,
        fun h => absurd h (Fin.castSucc_lt_last k).ne⟩
      have key : ∀ (X : FrFam.{w} n) (h : X.card = 1),
          X.piece ⟨0, h.symm ▸ Nat.one_pos⟩ = Sum.inl l → X = FrFam.single (Sum.inl l) := by
        rintro ⟨⟨c⟩, Q⟩ h hQ
        obtain rfl : c = 1 := h
        exact congrArg (Sigma.mk (⟨1⟩ : ULift ℕ))
          (funext fun p => (congrArg Q (Subsingleton.elim (α := Fin 1) p 0)).trans hQ)
      exact key _ hone hl
  choose κ hκ hκc hκl using hobj
  have hu : ∀ z, IsUnary (κ z) := fun z => by
    by_cases h : z.as.down = Fin.last _
    · rw [hκl z h]
      exact isUnary_familyObj rfl
    · exact Or.inl (hκc z h)
  have hnot : ∀ z, IsCubes (κ z) → z.as.down ≠ Fin.last _ := fun z hz h =>
    not_isCubes_familyObj _ (hκl z h ▸ hz)
  obtain ⟨A, hA, hAS⟩ := exists_foldable u.1.1.1 κ hκ hu
    (fun z w hzw hw => hκc z fun h => hnot w hw (Fin.last_le_iff.1 (h ▸ hzw)))
    (fun z w d e t i => by
      obtain ⟨l, ε, hε, -⟩ := hin z w d e t i
      exact (congrArg FrFam.Slot.index hε).trans_ne (Option.some_ne_none l))
    (fun z w hz hw d e t => by
      obtain ⟨⟨z⟩⟩ := z
      obtain ⟨⟨w⟩⟩ := w
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hnot _ hz)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hnot _ hw)
      exact hrect i j d e t)
  have hv : (nerve n).map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op A.1 =
      familyVertex (FrFam.single P) :=
    map_const_eq_familyVertex A (Fin.last _) ((hA _).trans (hκl _ rfl))
      ((congrArg ((FrOp.{w} n).map _) hAS).trans (congrArg Subtype.val u.1.2))
  let x : (SSet.overVertex (familyVertex (FrFam.single.{0} P))).obj m := ⟨A.1, hv⟩
  have hx : x ∈ (activeSlice (FrFam.single.{0} P)).obj m := by
    refine ((activeRetraction (familyVertex (FrFam.single P))).mem_fixedSlice_iff x).2
      fun k => ⟨(hA _).symm ▸ hκc _ (Fin.castSucc_lt_last k).ne, fun i => ?_⟩
    let q := Canon.CoherentProjection.twoPointPath
      (J := ULift.{0} (Fin (m.unop.len + 1 + 1))) ⟨⟨k.castSucc⟩⟩
      (Canon.coherentNerve.coneVertex m) (Fin.le_last _)
    let qn : (CategoryTheory.nerve
      ((⟨⟨k.castSucc⟩⟩ : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) ⟶
        Canon.coherentNerve.coneVertex m)).obj (op ⦋0⦌) := ComposableArrows.mk₀ q
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1
      (A.2.2 ⟨⟨k.castSucc⟩⟩ (Canon.coherentNerve.coneVertex m) (op ⦋0⦌) qn (stdSimplex.vertex 0) i)
    unfold arrowToPoint
    rw [← (toGamma n).map_map_app x.1 qn q]
    show (((toGamma n).map ((x.1.map _ _).app (op ⦋0⦌) qn)).toFun i).bind _ ≠ none
    rw [show ((toGamma n).map ((x.1.map _ _).app (op ⦋0⦌) qn)).toFun i = some l from hl]
    have key : ∀ {a b : Canon.SegalGamma} (e : a = b) j, (eqToHom e).toFun j ≠ none := by
      rintro a _ rfl j
      exact Option.some_ne_none j
    exact key (a := (toGamma n).obj (objAt x.1 (Canon.coherentNerve.coneVertex m))) _ l
  exact ⟨⟨⟨x, hx⟩⟩, Subtype.ext (Subtype.ext (Subtype.ext hAS))⟩

instance isIso_unionSlice (P : Piece n) : IsIso (unionSlice.{w} P) :=
  have : ∀ m, IsIso ((unionSlice.{w} P).app m) := fun m => (isIso_iff_bijective _).2
    ⟨injective_unionSlice P m, surjective_unionSlice P m⟩
  NatIso.isIso_of_isIso_app _

end FactorizationHomology.CubeCollage
