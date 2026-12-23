import Canon.FurtherTheory.CubesProduct
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.CubeAlgebras
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairsRight
import Canon.Lemmas.FurtherTheory.DefectTriples.GridRestriction
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.FurtherNotions.LittleCubes.Product
import Canon.Lemmas.FurtherNotions.SlidingIntervals

/-!
# Tests for products of families of unions of cubes

The product multiplies numbers of cubes member by member, lies over the smash product, places
the coordinates of the first factor first, is symmetric monoidal in each variable, and gives back
the bifunctor of ∞-operads on little cubes and the product of grids of intervals with cubes.
-/

namespace FurtherTheory

universe w

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat FactorizationHomology
open ChainFactorization

noncomputable section

/-- A member of each factor gives a member of the product, with a cube for each pair of their
cubes. -/
theorem cubesProduct_app_vertex {k l n : ℕ} (h : k + l = n) {a b : ℕ} (c : Fin a → ℕ)
    (r : Fin b → ℕ) :
    (cubesProduct.{w} h).app (op ⦋0⦌) (cubesVertex (d := k) c, cubesVertex (d := l) r) =
      cubesVertex fun z : Fin (a * b) =>
        c (finProdFinEquiv.symm z).1 * r (finProdFinEquiv.symm z).2 :=
  Subtype.ext (FrOp.family_injective rfl)

/-- In words of the families alone: a family with unions of `a i` cubes and one with unions of `b j`
cubes go to the family with unions of `a i * b j` cubes, a member for each pair. -/
theorem cubesProduct_family {k l n : ℕ} (h : k + l = n)
    (x : (cubeFamilies.{w} k : SSet.{w}) _⦋0⦌) (y : (cubeFamilies.{w} l : SSet.{w}) _⦋0⦌)
    {p q : ℕ} {a : Fin p → ℕ} {b : Fin q → ℕ}
    (hx : FrOp.family x.1 = FrFam.of fun i => Sum.inl (a i))
    (hy : FrOp.family y.1 = FrFam.of fun j => Sum.inl (b j)) :
    FrOp.family ((cubesProduct h).app (op ⦋0⦌) (x, y)).1 =
      FrFam.of fun z : Fin (p * q) =>
        Sum.inl (a (finProdFinEquiv.symm z).1 * b (finProdFinEquiv.symm z).2) := by
  change CubePairs.pairFam n (FrOp.family x.1) (FrOp.family y.1) = _
  rw [hx, hy]
  rfl

/-- The product lies over the smash product of the members. -/
theorem cubesProduct_over_smash {k l n : ℕ} (h : k + l = n) :
    cubesProduct.{w} h ≫ cubeFamilies.proj n =
      smashProj (cubeFamilies.proj k) (cubeFamilies.proj l) :=
  cubesProduct_comp_proj h

/-- The left half of the interval. -/
def leftHalfInterval : RectMap 1 :=
  ⟨(fun _ => 1 / 2, fun _ => -(1 / 2)), fun _ => by norm_num⟩

/-- The product of morphisms sends a pair of members to the pair of their images, and to the
base point where one of them goes there. -/
theorem pairHom_index {k l n : ℕ} (h : k + l = n) {X X' : FrFam.{w} k} {Y Y' : FrFam.{w} l}
    (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Y') (hg : FrFam.Hom.IsRectilinear g)
    (i : Fin X.card) (j : Fin Y.card) :
    ((CubePairs.pairHom h f hf g hg).1 (finProdFinEquiv (i, j))).index =
      ((f.1 i).index).bind fun i' => ((g.1 j).index).map fun j' => finProdFinEquiv (i', j') := by
  refine (congrFun (index_pairHom h f hf g hg) (finProdFinEquiv (i, j))).trans ?_
  change (((FrFam.indexFunctor k).map f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).bind
    fun i' => ((FrFam.indexFunctor l).map g (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).map
      fun j' => finProdFinEquiv (i', j')) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The product of two identities is the identity. -/
theorem pairHom_identities {k l n : ℕ} (h : k + l = n) (X : FrFam.{w} k) (Y : FrFam.{w} l)
    (hf : FrFam.Hom.IsRectilinear (𝟙 X)) (hg : FrFam.Hom.IsRectilinear (𝟙 Y)) :
    CubePairs.pairHom h (𝟙 X) hf (𝟙 Y) hg = 𝟙 (CubePairs.pairFam n X Y) :=
  CubePairs.pairHom_id h X Y hf hg

/-- On families of single cubes the product is the construction on little cubes: where `i` goes to
`i'` by the rectilinear map `σ` and `j` to `j'` by `ρ`, the pair `(i, j)` goes to `(i', j')` by
`(t, y) ↦ (σ t, ρ y)`. -/
theorem pairHom_single_cubes {k l n : ℕ} (h : k + l = n) {a a' b b' : ℕ}
    (f : FrFam.of.{w} (fun _ : Fin a => (Sum.inl 1 : Piece k)) ⟶
      FrFam.of fun _ : Fin a' => Sum.inl 1) (hf : FrFam.Hom.IsRectilinear f)
    (g : FrFam.of.{w} (fun _ : Fin b => (Sum.inl 1 : Piece l)) ⟶
      FrFam.of fun _ : Fin b' => Sum.inl 1) (hg : FrFam.Hom.IsRectilinear g)
    (i : Fin a) (j : Fin b) {i' : Fin a'} {j' : Fin b'} {σ : RectMap k} {ρ : RectMap l}
    (hi : f.1 i = Sum.inr ⟨i', Emb1.ofRect σ⟩) (hj : g.1 j = Sum.inr ⟨j', Emb1.ofRect ρ⟩) :
    ∃ τ : RectMap n,
      (CubePairs.pairHom h f hf g hg).1 (finProdFinEquiv (i, j)) =
        Sum.inr ⟨finProdFinEquiv (i', j'), Emb1.ofRect τ⟩ ∧
      ∀ y : Cube n,
        (∀ u : Fin k, (τ.apply y).1 ((Fin.castAdd l u).cast h) =
          σ.scale u * y.1 ((Fin.castAdd l u).cast h) + σ.shift u) ∧
        ∀ v : Fin l, (τ.apply y).1 ((Fin.natAdd k v).cast h) =
          ρ.scale v * y.1 ((Fin.natAdd k v).cast h) + ρ.shift v := by
  subst h
  refine ⟨CubePairs.joinRect rfl σ ρ, ?_, fun y => ⟨fun u => ?_, fun v => ?_⟩⟩
  · have hp : ∀ {m : ℕ} (σ : RectMap m) c,
        rectPart (Emb1.ofRect σ) (Emb1.isRect_ofRect σ) c = σ := fun σ c =>
      Subtype.ext (rectCoeffs_eq _ (Emb1.isRect_ofRect σ) (ρ := σ) (c' := c) fun z => rfl).2
    have hx : (f.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).index =
        some (finProdFinEquiv.symm (finProdFinEquiv (i', j'))).1 := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hi]; rfl
    have hy : (g.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).index =
        some (finProdFinEquiv.symm (finProdFinEquiv (i', j'))).2 := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hj]; rfl
    have hs : f.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 =
        Sum.inr ⟨(finProdFinEquiv.symm (finProdFinEquiv (i', j'))).1, Emb1.ofRect σ⟩ := by
      have key : ∀ z z', z = i → z' = i' → f.1 z = Sum.inr ⟨z', Emb1.ofRect σ⟩ := by
        rintro _ _ rfl rfl; exact hi
      exact key _ _ (congrArg Prod.fst (Equiv.symm_apply_apply _ (i, j)))
        (congrArg Prod.fst (Equiv.symm_apply_apply _ (i', j')))
    have ht : g.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 =
        Sum.inr ⟨(finProdFinEquiv.symm (finProdFinEquiv (i', j'))).2, Emb1.ofRect ρ⟩ := by
      have key : ∀ z z', z = j → z' = j' → g.1 z = Sum.inr ⟨z', Emb1.ofRect ρ⟩ := by
        rintro _ _ rfl rfl; exact hj
      exact key _ _ (congrArg Prod.snd (Equiv.symm_apply_apply _ (i, j)))
        (congrArg Prod.snd (Equiv.symm_apply_apply _ (i', j')))
    have hz : CubePairs.pairIndex f g (finProdFinEquiv (i, j)) =
        some (finProdFinEquiv (i', j')) := by
      have := (pairHom_index rfl f hf g hg i j).symm.trans
        (congrFun (index_pairHom rfl f hf g hg) (finProdFinEquiv (i, j))) |>.symm
      refine this.trans ?_
      rw [hi, hj]; rfl
    refine (congrArg (fun o => FrFam.Slot.ofOption o _) hz).trans
      (FrFam.Slot.ofOption_some_of_eq_some ((CubePairs.pairData_eq rfl hf hg hx hy).trans ?_))
    simp only [slotEmb_eq hx hs, slotEmb_eq hy ht]
    refine congrArg some (Emb1.eq_of_isRect_of_map_eq
      (CubePairs.isRect_pairPieceEmb rfl _ (Emb1.isRect_ofRect σ) _ (Emb1.isRect_ofRect ρ))
      (Emb1.isRect_ofRect _) (ContinuousMap.ext fun p => ?_))
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (congrArg₂ (fun α β => (CubePairs.joinRect rfl α β).apply p.2) (hp σ _) (hp ρ _))
  · simp [CubePairs.joinRect, RectMap.apply, RectMap.affine, RectMap.scale, RectMap.shift]
  · simp [CubePairs.joinRect, RectMap.apply, RectMap.affine, RectMap.scale, RectMap.shift]

/-- The product of two embeddings of unions of cubes is the product map on every pair of cubes. -/
theorem pairHom_unions_of_cubes {k l n : ℕ} (h : k + l = n) {a a' b b' : ℕ}
    (e : Emb1 (Sum.inl a : Piece k) (Sum.inl a')) (he : e.IsRect)
    (e' : Emb1 (Sum.inl b : Piece l) (Sum.inl b')) (he' : e'.IsRect) :
    ∃ E : Emb1 (Sum.inl (a * b) : Piece n) (Sum.inl (a' * b')),
      CubePairs.pairHom h (FrFam.singleHom.{w} e) (fun _ => he) (FrFam.singleHom.{w} e')
        (fun _ => he') = FrFam.singleHom.{w} E ∧
      ∀ (i : Fin a) (j : Fin b) (y : Cube n),
        (E.map (finProdFinEquiv (i, j), y)).1 =
          finProdFinEquiv ((e.map (i, CubePairs.leftPt h y)).1,
            (e'.map (j, CubePairs.rightPt h y)).1) ∧
        (∀ u, (E.map (finProdFinEquiv (i, j), y)).2.1 ((Fin.castAdd l u).cast h) =
          (e.map (i, CubePairs.leftPt h y)).2.1 u) ∧
        ∀ v, (E.map (finProdFinEquiv (i, j), y)).2.1 ((Fin.natAdd k v).cast h) =
          (e'.map (j, CubePairs.rightPt h y)).2.1 v := by
  have hA : FrFam.Hom.IsRectilinear (FrFam.singleHom.{w} e) := fun _ => he
  have hB : FrFam.Hom.IsRectilinear (FrFam.singleHom.{w} e') := fun _ => he'
  refine ⟨CubePairs.pairEmb h e he e' he', ?_, fun i j y => ?_⟩
  · refine Subtype.ext (funext fun z => ?_)
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hi : CubePairs.pairIndex (FrFam.singleHom.{w} e) (FrFam.singleHom.{w} e') (0 : Fin 1) =
        some (0 : Fin 1) := rfl
    obtain ⟨hx, hy⟩ := CubePairs.pairIndex_eq_some hi
    refine (congrArg (fun o => FrFam.Slot.ofOption o _) hi).trans
      (FrFam.Slot.ofOption_some_of_eq_some (Y := CubePairs.pairFam n
        (FrFam.single.{w} (Sum.inl a' : Piece k)) (FrFam.single (Sum.inl b')))
        ((CubePairs.pairData_eq h hA hB hx hy).trans ?_))
    have hs (z z' : Fin 1) : (FrFam.singleHom.{w} e).1 z = Sum.inr ⟨z', e⟩ := by
      rw [Subsingleton.elim z' 0]
      rfl
    have ht (z z' : Fin 1) : (FrFam.singleHom.{w} e').1 z = Sum.inr ⟨z', e'⟩ := by
      rw [Subsingleton.elim z' 0]
      rfl
    simp only [slotEmb_eq hx (hs _ _), slotEmb_eq hy (ht _ _)]
    rfl
  · have hm : (CubePairs.pairEmb h e he e' he').map (finProdFinEquiv (i, j), y) =
        (finProdFinEquiv (rectTarget e i, rectTarget e' j),
          (CubePairs.joinRect h (rectPart e he i) (rectPart e' he' j)).apply y) :=
      congrArg (fun q : Fin a × Fin b => (finProdFinEquiv (rectTarget e q.1, rectTarget e' q.2),
        (CubePairs.joinRect h (rectPart e he q.1) (rectPart e' he' q.2)).apply y))
        (finProdFinEquiv.symm_apply_apply (i, j))
    rw [hm, map_eq_rectPart e he, map_eq_rectPart e' he']
    refine ⟨rfl, fun u => ?_, fun v => ?_⟩
    · exact congrFun (congrArg Subtype.val (CubePairs.leftPt_joinRect h _ _ y)) u
    · exact congrFun (congrArg Subtype.val (CubePairs.rightPt_joinRect h _ _ y)) v

/-- The point `y` of the `n`-cube is the pair of the points `x` and `x'`, with the coordinates of
`x` first. -/
def IsPair {k l n : ℕ} (h : k + l = n) (x : Cube k) (x' : Cube l) (y : Cube n) : Prop :=
  (∀ u, y.1 ((Fin.castAdd l u).cast h) = x.1 u) ∧ ∀ v, y.1 ((Fin.natAdd k v).cast h) = x'.1 v

/-- The product of morphisms of families of unions of cubes: where the member `i` goes to `i'` by
the embedding `e` and `j` goes to `j'` by `e'`, the pair `(i, j)` goes to `(i', j')` by the product
of `e` and `e'` on each pair of cubes. -/
theorem pairHom_members {k l n : ℕ} (h : k + l = n) {p p' q q' a a' b b' : ℕ}
    (f : FrFam.of.{w} (fun _ : Fin p => (Sum.inl a : Piece k)) ⟶
      FrFam.of fun _ : Fin p' => Sum.inl a') (hf : FrFam.Hom.IsRectilinear f)
    (g : FrFam.of.{w} (fun _ : Fin q => (Sum.inl b : Piece l)) ⟶
      FrFam.of fun _ : Fin q' => Sum.inl b') (hg : FrFam.Hom.IsRectilinear g)
    {i : Fin p} {j : Fin q} {i' : Fin p'} {j' : Fin q'} {e : Emb1 (Sum.inl a) (Sum.inl a')}
    {e' : Emb1 (Sum.inl b) (Sum.inl b')} (hi : f.1 i = Sum.inr ⟨i', e⟩)
    (hj : g.1 j = Sum.inr ⟨j', e'⟩) :
    ∃ E : Emb1 (Sum.inl (a * b) : Piece n) (Sum.inl (a' * b')),
      (CubePairs.pairHom h f hf g hg).1 (finProdFinEquiv (i, j)) =
        Sum.inr ⟨finProdFinEquiv (i', j'), E⟩ ∧
      ∀ c d x x' y, IsPair h x x' y →
        (E.map (finProdFinEquiv (c, d), y)).1 =
          finProdFinEquiv ((e.map (c, x)).1, (e'.map (d, x')).1) ∧
        IsPair h (e.map (c, x)).2 (e'.map (d, x')).2 (E.map (finProdFinEquiv (c, d), y)).2 := by
  have he : e.IsRect := (congrArg FrFam.Slot.IsRect hi).mp (hf i)
  have he' : e'.IsRect := (congrArg FrFam.Slot.IsRect hj).mp (hg j)
  refine ⟨CubePairs.pairEmb h e he e' he', ?_, fun c d x x' y hy => ?_⟩
  · have hz : CubePairs.pairIndex f g (finProdFinEquiv (i, j)) =
        some (finProdFinEquiv (i', j')) := by
      refine ((congrFun (index_pairHom h f hf g hg) (finProdFinEquiv (i, j))).symm.trans
        (pairHom_index h f hf g hg i j)).trans ?_
      rw [hi, hj]; rfl
    obtain ⟨hx, hy⟩ := CubePairs.pairIndex_eq_some hz
    have key : ∀ z z', z = i → z' = i' → f.1 z = Sum.inr ⟨z', e⟩ := by
      rintro _ _ rfl rfl; exact hi
    have key' : ∀ z z', z = j → z' = j' → g.1 z = Sum.inr ⟨z', e'⟩ := by
      rintro _ _ rfl rfl; exact hj
    have hs := key _ _ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv (i, j)))
      (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv (i', j')))
    have ht := key' _ _ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (i, j)))
      (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (i', j')))
    refine (congrArg (fun o => FrFam.Slot.ofOption o _) hz).trans
      (FrFam.Slot.ofOption_some_of_eq_some ((CubePairs.pairData_eq h hf hg hx hy).trans ?_))
    simp only [slotEmb_eq hx hs, slotEmb_eq hy ht]
    rfl
  · obtain rfl : x = CubePairs.leftPt h y := Subtype.ext (funext fun u => (hy.1 u).symm)
    obtain rfl : x' = CubePairs.rightPt h y := Subtype.ext (funext fun v => (hy.2 v).symm)
    have hm : (CubePairs.pairEmb h e he e' he').map (finProdFinEquiv (c, d), y) =
        (finProdFinEquiv (rectTarget e c, rectTarget e' d),
          (CubePairs.joinRect h (rectPart e he c) (rectPart e' he' d)).apply y) :=
      congrArg (fun q : Fin a × Fin b => (finProdFinEquiv (rectTarget e q.1, rectTarget e' q.2),
        (CubePairs.joinRect h (rectPart e he q.1) (rectPart e' he' q.2)).apply y))
        (finProdFinEquiv.symm_apply_apply (c, d))
    rw [hm, map_eq_rectPart e he, map_eq_rectPart e' he']
    exact ⟨rfl, fun u => congrFun (congrArg Subtype.val (CubePairs.leftPt_joinRect h _ _ y)) u,
      fun v => congrFun (congrArg Subtype.val (CubePairs.rightPt_joinRect h _ _ y)) v⟩

/-- The product of two composites is the composite of the products. -/
theorem pairHom_composites {k l n : ℕ} (h : k + l = n) {X X' X'' : FrFam.{w} k}
    {Y Y' Y'' : FrFam.{w} l} (f : X ⟶ X') (f' : X' ⟶ X'') (hf : FrFam.Hom.IsRectilinear f)
    (hf' : FrFam.Hom.IsRectilinear f') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (hg : FrFam.Hom.IsRectilinear g) (hg' : FrFam.Hom.IsRectilinear g') :
    CubePairs.pairHom h (f ≫ f') (hf.comp hf') (g ≫ g') (hg.comp hg') =
      CubePairs.pairHom h f hf g hg ≫ CubePairs.pairHom h f' hf' g' hg' :=
  CubePairs.pairHom_comp h f f' hf hf' _ g g' hg hg' _

/-- The product of the morphisms of a grid of intervals and of a family is the product of grids
with families. -/
theorem pairHom_on_grids {d : ℕ} (h : 1 + d = d + 1) {g g' : CubeGrid.{w} 1} (γ : g ⟶ g')
    {X Y : FrFam.{w} d} (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) :
    HEq (CubePairs.pairHom h (CubeGrid.cubesMap γ) (CubeGrid.isRectilinear_cubesMap γ) f hf)
      (prodHom γ f hf) :=
  heq_pairHom_cubesMap h γ _ f hf

/-- The left half of an interval times a whole interval is the left half of the square: the
first coordinate is that of the first factor. -/
theorem pairHom_leftHalf :
    ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
      CubePairs.pairHom (rfl : 1 + 1 = 2) (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval))
          (fun _ => Emb1.isRect_ofRect _)
          (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1)))
          (fun _ => Emb1.isRect_ofRect _) = FrFam.singleHom.{w} e ∧
      ∀ y : Cube 2, (e.map ((0 : Fin 1), y)).2.1 0 = y.1 0 / 2 - 1 / 2 ∧
        (e.map ((0 : Fin 1), y)).2.1 1 = y.1 1 := by
  have hA : FrFam.Hom.IsRectilinear (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval)) :=
    fun _ => Emb1.isRect_ofRect _
  have hB : FrFam.Hom.IsRectilinear
      (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1))) :=
    fun _ => Emb1.isRect_ofRect _
  refine ⟨CubePairs.pairEmb (rfl : 1 + 1 = 2) (Emb1.ofRect leftHalfInterval)
      (Emb1.isRect_ofRect _) (Emb1.ofRect RectMap.one) (Emb1.isRect_ofRect _), ?_, fun y => ?_⟩
  · refine Subtype.ext (funext fun z => ?_)
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hi : CubePairs.pairIndex (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval))
        (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1))) (0 : Fin 1) =
        some (0 : Fin 1) := rfl
    obtain ⟨hx, hy⟩ := CubePairs.pairIndex_eq_some hi
    refine (congrArg (fun o => FrFam.Slot.ofOption o _) hi).trans
      (FrFam.Slot.ofOption_some_of_eq_some (Y := CubePairs.pairFam 2
        (FrFam.single.{w} (Sum.inl 1 : Piece 1)) (FrFam.single (Sum.inl 1)))
        ((CubePairs.pairData_eq rfl hA hB hx hy).trans ?_))
    simp only [slotEmb_eq hx rfl, slotEmb_eq hy rfl]
    rfl
  · have hp : ∀ (σ : RectMap 1) c, rectPart (Emb1.ofRect σ) (Emb1.isRect_ofRect σ) c = σ :=
      fun σ c => Subtype.ext (rectCoeffs_eq _ (Emb1.isRect_ofRect σ) (ρ := σ) (c' := c)
        fun z => rfl).2
    have hmap : (CubePairs.pairEmb (rfl : 1 + 1 = 2) (Emb1.ofRect leftHalfInterval)
        (Emb1.isRect_ofRect _) (Emb1.ofRect (RectMap.one : RectMap 1))
          (Emb1.isRect_ofRect _)).map ((0 : Fin 1), y) =
        (_, (CubePairs.joinRect rfl leftHalfInterval RectMap.one).apply y) :=
      congrArg (Prod.mk _) (congrArg₂ (fun σ ρ => (CubePairs.joinRect rfl σ ρ).apply y)
        (hp _ _) (hp _ _))
    rw [hmap]
    constructor
    · change (Fin.append (fun _ => (1 / 2 : ℝ)) (fun _ => (1 : ℝ)) (Fin.castAdd 1 (0 : Fin 1))) *
        y.1 0 + Fin.append (fun _ => -(1 / 2 : ℝ)) (fun _ => (0 : ℝ))
          (Fin.castAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_left, Fin.append_left]
      ring
    · change (Fin.append (fun _ => (1 / 2 : ℝ)) (fun _ => (1 : ℝ)) (Fin.natAdd 1 (0 : Fin 1))) *
        y.1 1 + Fin.append (fun _ => -(1 / 2 : ℝ)) (fun _ => (0 : ℝ))
          (Fin.natAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_right, Fin.append_right]
      ring

/-- A whole interval times the left half of an interval is the bottom half of the square: the
last coordinate is that of the second factor. -/
theorem pairHom_bottomHalf :
    ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
      CubePairs.pairHom (rfl : 1 + 1 = 2)
          (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1)))
          (fun _ => Emb1.isRect_ofRect _)
          (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval))
          (fun _ => Emb1.isRect_ofRect _) = FrFam.singleHom.{w} e ∧
      ∀ y : Cube 2, (e.map ((0 : Fin 1), y)).2.1 0 = y.1 0 ∧
        (e.map ((0 : Fin 1), y)).2.1 1 = y.1 1 / 2 - 1 / 2 := by
  have hA : FrFam.Hom.IsRectilinear (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1))) :=
    fun _ => Emb1.isRect_ofRect _
  have hB : FrFam.Hom.IsRectilinear
      (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval)) :=
    fun _ => Emb1.isRect_ofRect _
  refine ⟨CubePairs.pairEmb (rfl : 1 + 1 = 2) (Emb1.ofRect (RectMap.one : RectMap 1))
      (Emb1.isRect_ofRect _) (Emb1.ofRect leftHalfInterval) (Emb1.isRect_ofRect _), ?_, fun y => ?_⟩
  · refine Subtype.ext (funext fun z => ?_)
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hi : CubePairs.pairIndex (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1)))
        (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval)) (0 : Fin 1) =
        some (0 : Fin 1) := rfl
    obtain ⟨hx, hy⟩ := CubePairs.pairIndex_eq_some hi
    refine (congrArg (fun o => FrFam.Slot.ofOption o _) hi).trans
      (FrFam.Slot.ofOption_some_of_eq_some (Y := CubePairs.pairFam 2
        (FrFam.single.{w} (Sum.inl 1 : Piece 1)) (FrFam.single (Sum.inl 1)))
        ((CubePairs.pairData_eq rfl hA hB hx hy).trans ?_))
    simp only [slotEmb_eq hx rfl, slotEmb_eq hy rfl]
    rfl
  · have hp : ∀ (σ : RectMap 1) c, rectPart (Emb1.ofRect σ) (Emb1.isRect_ofRect σ) c = σ :=
      fun σ c => Subtype.ext (rectCoeffs_eq _ (Emb1.isRect_ofRect σ) (ρ := σ) (c' := c)
        fun z => rfl).2
    have hmap : (CubePairs.pairEmb (rfl : 1 + 1 = 2) (Emb1.ofRect (RectMap.one : RectMap 1))
        (Emb1.isRect_ofRect _) (Emb1.ofRect leftHalfInterval)
          (Emb1.isRect_ofRect _)).map ((0 : Fin 1), y) =
        (_, (CubePairs.joinRect rfl (RectMap.one : RectMap 1) leftHalfInterval).apply y) :=
      congrArg (Prod.mk _) (congrArg₂ (fun σ ρ => (CubePairs.joinRect rfl σ ρ).apply y)
        (hp _ _) (hp _ _))
    rw [hmap]
    constructor
    · change (Fin.append (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) (Fin.castAdd 1 (0 : Fin 1))) *
        y.1 0 + Fin.append (fun _ => (0 : ℝ)) (fun _ => -(1 / 2 : ℝ))
          (Fin.castAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_left, Fin.append_left]
      ring
    · change (Fin.append (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) (Fin.natAdd 1 (0 : Fin 1))) *
        y.1 1 + Fin.append (fun _ => (0 : ℝ)) (fun _ => -(1 / 2 : ℝ))
          (Fin.natAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_right, Fin.append_right]
      ring

/-- On edges the product is the product of morphisms. -/
theorem cubesProduct_app_morphism {k l n : ℕ} (h : k + l = n) {X X' : FrFam.{w} k}
    (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) {Y Y' : FrFam.{w} l} (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g) (hm) (hm') :
    ((cubesProduct h).app (op ⦋1⦌) (edgeOf f hm, edgeOf g hm')).1 =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubePairs.pairHom h f hf g hg)) :=
  cubesProduct_app_edge h f hf hm g hg hm'

/-- On simplices of any dimension it is the product of morphisms at every moment: a simplex of
families gives a morphism at every point `t` of every simplex `e` of its coherence data, and the
morphism of the product there is the product of those of the factors. -/
theorem cubesProduct_app_simplex {k l n : ℕ} (h : k + l = n) {m : ℕ}
    (S : (cubeFamilies.{w} k : SSet.{w}) _⦋m⦌) (T : (cubeFamilies.{w} l : SSet.{w}) _⦋m⦌)
    (i j : SimplicialThickening (ULift (Fin (m + 1)))) {d : SimplexCategoryᵒᵖ}
    (e : (i ⟶[SSet] j).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    FrFam.simplexMap ((((cubesProduct h).app (op ⦋m⦌) (S, T)).1.map i j).app d e) t =
      CubePairs.pairHom h (FrFam.simplexMap ((S.1.map i j).app d e) t) (S.2 i j d e t)
        (FrFam.simplexMap ((T.1.map i j).app d e) t) (T.2 i j d e t) :=
  rfl

/-- The edge of one interval to one interval by which it is embedded. -/
def intervalEdge (σ : RectMap 1) : (cubeFamilies.{w} 1 : SSet).obj (op ⦋1⦌) :=
  edgeOf (FrFam.singleHom.{w} (Emb1.ofRect σ)) <| edge_mem_cubeFamilies _ (fun _ => ⟨1, rfl⟩)
    (fun _ => ⟨1, rfl⟩) fun _ => Emb1.isRect_ofRect _

/-- On edges the product is the product of morphisms: so the left half of an interval times a
whole interval goes to the left half of the square. -/
theorem cubesProduct_app_leftHalf :
    ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
      ((cubesProduct (rfl : 1 + 1 = 2)).app (op ⦋1⦌)
          (intervalEdge.{w} leftHalfInterval, intervalEdge.{w} RectMap.one)).1 =
          (FrOp.ofNerve 2).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} e)) ∧
      ∀ y : Cube 2, (e.map ((0 : Fin 1), y)).2.1 0 = y.1 0 / 2 - 1 / 2 ∧
        (e.map ((0 : Fin 1), y)).2.1 1 = y.1 1 := by
  obtain ⟨e, he, hy⟩ := pairHom_leftHalf.{w}
  refine ⟨e, ?_, hy⟩
  refine (cubesProduct_app_edge (rfl : 1 + 1 = 2)
    (FrFam.singleHom.{w} (Emb1.ofRect leftHalfInterval)) (fun _ => Emb1.isRect_ofRect _) _
    (FrFam.singleHom.{w} (Emb1.ofRect (RectMap.one : RectMap 1)))
    (fun _ => Emb1.isRect_ofRect _) _).trans ?_
  exact congrArg (fun f : (FrFam.single.{w} (Sum.inl 1 : Piece 2)) ⟶ FrFam.single (Sum.inl 1) =>
    (FrOp.ofNerve 2).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) he

/-- On homotopies the product is the product at every moment: two half intervals that slide from
left to right together give a square that moves along the diagonal. -/
theorem cubesProduct_app_slide (t : stdSimplex ℝ (Fin 2)) :
    ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
      FrFam.simplexMap (CoherentNerve.twoCell ((cubesProduct (rfl : 1 + 1 = 2)).app (op ⦋2⦌)
        (FurtherNotions.slideTriangle.{w}, FurtherNotions.slideTriangle.{w})).1) t =
          FrFam.singleHom.{w} e ∧
      ∀ y : Cube 2, (e.map ((0 : Fin 1), y)).2.1 0 = y.1 0 / 2 + (t.1 1 - 1 / 2) ∧
        (e.map ((0 : Fin 1), y)).2.1 1 = y.1 1 / 2 + (t.1 1 - 1 / 2) := by
  have hr : (Emb1.ofRect (FurtherNotions.slide t)).IsRect := Emb1.isRect_ofRect _
  have hs := FurtherNotions.simplexMap_twoCell_slideTriangle.{w} t
  let q : ((SimplicialThickening.mk (⟨0⟩ : ULift (Fin 3))) ⟶[SSet] ⟨⟨2⟩⟩).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ CoherentNerve.shortToLong
  obtain ⟨E, hE, hy⟩ := pairHom_unions_of_cubes.{w} (rfl : 1 + 1 = 2) _ hr _ hr
  refine ⟨E, (CubePairs.pairPath_eq rfl FurtherNotions.slideTriangle FurtherNotions.slideTriangle q t hs hs
    (fun _ => hr) fun _ => hr).trans hE, fun y => ⟨((hy 0 0 y).2.1 0).trans ?_,
      ((hy 0 0 y).2.2 0).trans ?_⟩⟩
  · change (1 / 2 : ℝ) * y.1 0 + (t.1 1 - 1 / 2) = _
    ring
  · change (1 / 2 : ℝ) * y.1 1 + (t.1 1 - 1 / 2) = _
    ring

/-- A coCartesian edge times a point is coCartesian: the product is symmetric monoidal in a
variable. -/
theorem cubesProduct_preserves_coCartesian {k l n : ℕ} (h : k + l = n)
    (e : (cubeFamilies.{w} k : SSet.{w}) _⦋1⦌)
    (he : IsCoCartesianEdge (cubeFamilies.proj k) e)
    (x : (cubeFamilies.{w} l : SSet.{w}) _⦋0⦌) :
    IsCoCartesianEdge (cubeFamilies.proj n)
      ((cubesProduct h).app _ (e, (cubeFamilies.{w} l : SSet.{w}).σ 0 x)) :=
  isCoCartesianEdge_cubesProduct_σ h e he x

/-- A point times a coCartesian edge is coCartesian: the product is symmetric monoidal in its
second variable too, so it is a bifunctor of operads. -/
theorem cubesProduct_preserves_coCartesian_right {k l n : ℕ} (h : k + l = n)
    (x : (cubeFamilies.{w} k : SSet.{w}) _⦋0⦌)
    (e : (cubeFamilies.{w} l : SSet.{w}) _⦋1⦌)
    (he : IsCoCartesianEdge (cubeFamilies.proj l) e) :
    IsCoCartesianEdge (cubeFamilies.proj n)
      ((cubesProduct h).app _ ((cubeFamilies.{w} k : SSet.{w}).σ 0 x, e)) :=
  isCoCartesianEdge_cubesProduct_σ_left h x e he

/-- Pairs of coCartesian edges go to coCartesian edges: the product is a functor of two variables
that is symmetric monoidal in each, the form on envelopes of a bifunctor of ∞-operads. -/
theorem cubesProduct_mem_funBitensor {k l n : ℕ} (h : k + l = n) :
    homVertexEquiv _ _ (cubesProduct.{w} h) ∈ (FunBitensor (cubeFamilies.proj k)
      (cubeFamilies.proj l) (cubeFamilies.proj n)).obj (op ⦋0⦌) := by
  refine ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) (cubesProduct_comp_proj h)),
    (vertex_mem_fullSubcomplex_iff _).2 fun e e' he he' => ?_⟩
  rw [Equiv.symm_apply_apply]
  let C : SSet.{w} := cubeFamilies.{w} k
  let D : SSet.{w} := cubeFamilies.{w} l
  let t : (C ⊗ D) _⦋2⦌ := (C.σ 1 e, D.σ 0 e')
  have t₂ : (C ⊗ D).δ 2 t = (e, D.σ 0 (D.δ 1 e')) :=
    Prod.ext (δ_comp_σ_succ_apply (S := C) 1 e)
      (δ_comp_σ_of_gt_apply (S := D) (i := (1 : Fin 2)) (j := 0) (by decide) e')
  have t₁ : (C ⊗ D).δ 1 t = (e, e') :=
    Prod.ext (δ_comp_σ_self_apply (S := C) 1 e) (δ_comp_σ_succ_apply (S := D) 0 e')
  have t₀ : (C ⊗ D).δ 0 t = (C.σ 0 (C.δ 0 e), e') :=
    Prod.ext (δ_comp_σ_of_le_apply (S := C) (i := (0 : Fin 2)) (j := 0) (by decide) e)
      (δ_comp_σ_self_apply (S := D) 0 e')
  have ht := IsCoCartesianEdge.comp_triangle (isCoCartesianFibration_cubeFamilies.{w} n).1
    ((cubesProduct h).app _ t)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, t₀, t₁, t₂] at ht
  exact ht (isCoCartesianEdge_cubesProduct_σ h e he _)
    (isCoCartesianEdge_cubesProduct_σ_left h _ e' he')

/-- The ∞-operad of little `m`-cubes lies in the families of unions of `m`-cubes as the families of
single cubes, for every `m`, and there the product is a bifunctor of ∞-operads: a map from little
`k`-cubes and `l`-cubes to little `(k + l)`-cubes that sends pairs of inert edges to inert edges. -/
theorem exists_littleCubes_bifunctor :
    ∃ ι : ∀ m, LittleCubesOperad.lift.{1} m ⟶ (cubeFamilies.{1} m : SSet.{1}),
      (∀ m, Mono (ι m) ∧ ι m ≫ cubeFamilies.proj m = LittleCubesOperad.liftProj m ∧
        ∀ d S, (∃ x, (ι m).app d x = S) ↔ ∀ i c, (S.1.obj i).piece c = Sum.inl 1) ∧
      ∀ {k l n : ℕ} (h : k + l = n),
        ∃ ρ : LittleCubesOperad.lift.{1} k ⊗ LittleCubesOperad.lift.{1} l ⟶
            LittleCubesOperad.lift.{1} n,
          ρ ≫ ι n = (ι k ⊗ₘ ι l) ≫ cubesProduct h ∧
          ∀ e e', IsInertEdgeOver (LittleCubesOperad.liftProj k) e →
            IsInertEdgeOver (LittleCubesOperad.liftProj l) e' →
              IsInertEdgeOver (LittleCubesOperad.liftProj n) (ρ.app _ (e, e')) := by
  refine ⟨FurtherNotions.SingleCube.littleToUnions, fun m => ⟨inferInstance,
    FurtherNotions.SingleCube.littleToUnions_comp_proj m, fun d S =>
      FurtherNotions.SingleCube.exists_littleToUnions_eq S⟩, fun h => ?_⟩
  obtain ⟨ρ, hρ, -, hi⟩ := FurtherNotions.SingleCube.exists_littleProduct h
  exact ⟨ρ, hρ, hi⟩

/-- On grids of intervals in the first factor it is the product of grids with cubes. -/
theorem cubesProduct_on_grids (d : ℕ) :
    (CubeGrid.toCubeFamilies.{w} 1 ▷ (cubeFamilies.{w} d : SSet.{w})) ≫
      cubesProduct (Nat.add_comm 1 d) = gridProduct d :=
  toCubeFamilies_cubesProduct d _

end

end FurtherTheory
