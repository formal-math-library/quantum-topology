import Canon.ChainFactorization.CubeProduct
import Canon.Lemmas.ChainFactorization.GridOrder
import Canon.Lemmas.ChainFactorization.CubeProductFunctor
import Canon.FactorizationHomology.IteratedAlgebra.Sanity
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.RectilinearFamilies

/-!
# Tests for products of intervals with families of unions of cubes

The values of the products on points and on paths, their behaviour on identities, composites and
indices, their numbering, and the product of two intervals in one with two intervals in one: four
squares, in the four quarters of a square.
-/

namespace ChainFactorization

universe w

open CategoryTheory FactorizationHomology InfinityCat

noncomputable section

variable {d k l : ℕ}

/-- On the cube `c` the product sends `(t, y)` into the cube to which the embedding sends `c`,
to `(σ t, ρ y)`: the interval is the first coordinate and `y` keeps the others in their order. -/
theorem prodPiece_map_apply (σ : RectMap 1) (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l))
    (he : e.IsRect) (c : Fin k) (c' : Fin l) (ρ : RectMap d)
    (h : ∀ y : Cube d, e.map (c, y) = (c', ρ.apply y)) (p : Cube (d + 1)) :
    ((prodPiece σ e he).map (c, p)).1 = c' ∧
      ((prodPiece σ e he).map (c, p)).2.1 0 = σ.scale 0 * p.1 0 + σ.shift 0 ∧
        ∀ i : Fin d, ((prodPiece σ e he).map (c, p)).2.1 i.succ =
          ρ.scale i * p.1 i.succ + ρ.shift i := by
  obtain ⟨h₁, h₂⟩ := rectCoeffs_eq e he h
  have hp : rectPart e he c = ρ := Subtype.ext h₂
  change (rectTarget e c) = c' ∧
    ((consRect σ (rectPart e he c)).apply p).1 0 = _ ∧
      ∀ i : Fin d, ((consRect σ (rectPart e he c)).apply p).1 i.succ = _
  rw [hp]
  exact ⟨h₁, rfl, fun _ => rfl⟩

/-- The product carries the paths of diagonal matrices of its maps: they end at the matrix with
the first entry the scale of `σ` and the others those of `ρ`. -/
theorem prodPiece_path_one (σ : RectMap 1) (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l))
    (he : e.IsRect) (c : Fin k) (c' : Fin l) (ρ : RectMap d)
    (h : ∀ y : Cube d, e.map (c, y) = (c', ρ.apply y)) (p : Cube (d + 1))
    (v : Fin (d + 1) → ℝ) :
    ((prodPiece σ e he).path ((c, p), 1) : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ) v =
      fun i => (Fin.cons (σ.scale 0) ρ.scale : Fin (d + 1) → ℝ) i * v i := by
  obtain ⟨h₁, h₂⟩ := rectCoeffs_eq e he h
  have hp : rectPart e he c = ρ := Subtype.ext h₂
  have hm : ∀ y, (prodPiece σ e he).map (c, y) =
      (rectTarget e c, (consRect σ ρ).apply y) := fun y => by
    rw [show (prodPiece σ e he).map (c, y) = _ from consEmb_map_apply σ e he (c, y), hp]
  exact funext fun i => (congrArg
    (fun u : GLn (d + 1) => (u : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ) v i)
    ((isRect_consEmb σ e he).2 c _ _ hm p 1)).trans (RectMap.twist_apply_one _ v i)

/-- The product is rectilinear, preserves identities and preserves composites. -/
theorem prodPiece_laws (σ σ' : RectMap 1) {k l m : ℕ} (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l))
    (e' : Emb1 (Sum.inl l : Piece d) (Sum.inl m)) (he : e.IsRect) (he' : e'.IsRect) :
    (prodPiece σ e he).IsRect ∧
      prodPiece RectMap.one (Emb1.id (Sum.inl k : Piece d)) (IsRectPair.id k) = Emb1.id _ ∧
      prodPiece (σ'.comp σ) (e'.comp e) (IsRectPair.comp he he') =
        (prodPiece σ' e' he').comp (prodPiece σ e he) :=
  ⟨isRect_prodPiece σ e he, prodPiece_id _, prodPiece_comp σ σ' e e' he he' _⟩

variable {g g' g'' : CubeGrid.{w} 1} {X Y Z : FrFam.{w} d}

/-- The pair `(i, a)` is the member `i m + a` of the product with a family of `m` members, and
it has as many cubes as the member `a`. -/
theorem prodFam_piece_pair (N : ℕ) {m : ℕ} (k : Fin m → ℕ) (i : Fin N) (a : Fin m)
    (z : Fin (N * m)) (hz : (z : ℕ) = a + m * i) :
    (prodFam.{w} N (FrFam.of fun b => (Sum.inl (k b) : Piece d))).piece z = Sum.inl (k a) := by
  obtain rfl : z = finProdFinEquiv (i, a) := Fin.ext hz
  change (Sum.inl (k (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2) : Piece (d + 1)) = _
  rw [Equiv.symm_apply_apply]

/-- Outside the domain of unions of cubes: a pair with a member that is a manifold has no
cube. -/
theorem prodFam_piece_manifold (N : ℕ) (M : FramedManifold d) (z : Fin (N * 1)) :
    (prodFam.{w} N (FrFam.of fun _ : Fin 1 => (Sum.inr M : Piece d))).piece z = Sum.inl 0 :=
  rfl

/-- On the families of the source, whose identities are rectilinear, the product forgets
nothing: each member is the union of as many cubes as the pairs with it get. -/
theorem prodFam_piece_of_isRectilinear (N : ℕ) (X : FrFam.{w} d)
    (hX : FrFam.Hom.IsRectilinear (𝟙 X)) (i : Fin N) (a : Fin X.card) :
    ∃ k : ℕ, X.piece a = Sum.inl k ∧
      (prodFam.{w} N X).piece (finProdFinEquiv (i, a)) = Sum.inl k := by
  obtain ⟨k, hk⟩ := (isRectilinear_id_iff X).1 hX a
  refine ⟨k, hk, ?_⟩
  change (Sum.inl (cubeCount (X.piece (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2)) :
    Piece (d + 1)) = _
  rw [Equiv.symm_apply_apply, hk]
  rfl

/-- A product morphism sends the pair `(i, a)` to the pair of the images, and to the base point
where one of them is sent there. -/
theorem index_prodHom_pair (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f)
    (i : Fin (DeltaN.numCells g.shape)) (a : Fin X.card) :
    FrFam.Hom.index (prodHom γ f hf) (finProdFinEquiv (i, a)) =
      ((Grid.cells.map γ : Fin _ → Option (Fin (DeltaN.numCells g'.shape))) i).bind fun i' =>
        (FrFam.Hom.index f a).map fun a' => finProdFinEquiv (i', a') := by
  refine (congrFun (index_prodHom γ f hf) _).trans ?_
  unfold prodIndex
  change ((Grid.cells.map γ : Fin _ → Option _) (finProdFinEquiv.symm _).1).bind _ = _
  erw [Equiv.symm_apply_apply]
  rfl

/-- On a pair a product morphism is the product of the map that describes the interval of the
source inside that of the target with the embedding of the morphism. -/
theorem prodHom_apply (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f)
    (z : Fin (DeltaN.numCells g.shape * X.card)) (z' : Fin (DeltaN.numCells g'.shape * Y.card))
    (hγ : Grid.cells.map γ (finProdFinEquiv.symm z).1 = some (finProdFinEquiv.symm z').1)
    (e : Emb1 (X.piece (finProdFinEquiv.symm z).2) (Y.piece (finProdFinEquiv.symm z').2))
    (he : f.1 (finProdFinEquiv.symm z).2 = Sum.inr ⟨_, e⟩) (hr : e.IsRect) :
    (prodHom γ f hf).1 z = Sum.inr ⟨z', prodPiece
      (RectMap.rel (g.cellLo (finProdFinEquiv.symm z).1) (g.cellHi (finProdFinEquiv.symm z).1)
        (g'.cellLo (finProdFinEquiv.symm z').1) (g'.cellHi (finProdFinEquiv.symm z').1)) e hr⟩ := by
  have hb : (f.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2 := by
    rw [he]
    rfl
  have hz : prodIndex γ f z = some z' := by
    unfold prodIndex
    change ((Grid.cells.map γ : Fin _ → Option _) (finProdFinEquiv.symm z).1).bind _ = _
    rw [hγ]
    change ((f.1 (finProdFinEquiv.symm z).2).index).map _ = _
    rw [hb]
    exact congrArg some (Equiv.apply_symm_apply _ z')
  change FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y) (prodIndex γ f z) _ = _
  rw [hz]
  refine FrFam.Slot.ofOption_some_of_eq_some ((prodData_eq g g' hf hb).trans (congrArg some ?_))
  simp only [slotEmb_eq hb he]
  rfl

/-- The formula of the source: where the rectilinear embeddings of intervals that a morphism of
grids gives send `i` into `i'` and the other morphism sends `a` into `a'`, the pair `(i, a)` goes
into `(i', a')`, moving the first coordinate as the embedding of intervals does and the others as
the embedding of cubes does. -/
theorem prodHom_map_eq_product {m l : ℕ} {A : Fin m → ℕ} {B : Fin l → ℕ}
    (γ : g ⟶ g')
    (f : (FrFam.of.{w} fun a => (Sum.inl (A a) : Piece d)) ⟶
      FrFam.of.{w} fun a => (Sum.inl (B a) : Piece d))
    (hf : FrFam.Hom.IsRectilinear f)
    (z : Fin (DeltaN.numCells g.shape * m)) (z' : Fin (DeltaN.numCells g'.shape * l))
    (e₁ : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1))
    (h₁ : ((CubeGrid.toCubes 1).map γ).1 (finProdFinEquiv.symm z).1 =
      Sum.inr ⟨(finProdFinEquiv.symm z').1, e₁⟩)
    (e₂ : Emb1 (Sum.inl (A (finProdFinEquiv.symm z).2) : Piece d)
      (Sum.inl (B (finProdFinEquiv.symm z').2)))
    (h₂ : f.1 (finProdFinEquiv.symm z).2 = Sum.inr ⟨(finProdFinEquiv.symm z').2, e₂⟩)
    (hr : e₂.IsRect) :
    ∃ e, (prodHom γ f hf).1 z = Sum.inr ⟨z', e⟩ ∧
      ∀ (c : Fin (A (finProdFinEquiv.symm z).2)) (p : Cube (d + 1)),
        (e.map (c, p)).1 = (e₂.map (c, tailPt p)).1 ∧
          headPt (e.map (c, p)).2 = (e₁.map (0, headPt p)).2 ∧
            tailPt (e.map (c, p)).2 = (e₂.map (c, tailPt p)).2 := by
  have hγ : Grid.cells.map γ (finProdFinEquiv.symm z).1 = some (finProdFinEquiv.symm z').1 := by
    have h := congrArg FrFam.Slot.index h₁
    change FrFam.Slot.index (FrFam.Slot.ofOption (Y := CubeGrid.cubes g')
      (Grid.cells.map γ _) _) = _ at h
    exact (FrFam.Slot.index_ofOption (Y := CubeGrid.cubes g') _ _
      (fun _ _ => Option.some_ne_none _)).symm.trans h
  have he₁ : e₁ = CubeGrid.boxEmb g g' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z').1 := by
    change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map γ _) _ = _ at h₁
    rw [hγ, FrFam.Slot.ofOption_some_of_eq_some (Y := CubeGrid.cubes g') rfl] at h₁
    exact (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h₁)).2).symm
  refine ⟨_, prodHom_apply γ f hf z z' hγ e₂ h₂ hr, fun c p => ?_⟩
  have h := map_eq_rectPart e₂ hr c (tailPt p)
  refine ⟨(congrArg Prod.fst h).symm, ?_, (tailPt_consRect _ _ p).trans (congrArg Prod.snd h).symm⟩
  rw [he₁]
  exact headPt_consRect _ _ p

/-- On the objects of the source, one cube in each member, the product has one cube in each
member: the `N` intervals and the `m` cubes give the `N m` cubes. -/
theorem prodFam_singles (N m : ℕ) :
    prodFam.{w} N (FrFam.of fun _ : Fin m => (Sum.inl 1 : Piece d)) =
      FrFam.of fun _ : Fin (N * m) => Sum.inl 1 :=
  rfl

/-- Products of identities of families of unions of cubes are identities and products of
composites are composites. -/
theorem prodHom_laws (γ : g ⟶ g') (γ' : g' ⟶ g'') (f : X ⟶ Y) (f' : Y ⟶ Z)
    (hf : FrFam.Hom.IsRectilinear f) (hf' : FrFam.Hom.IsRectilinear f')
    (hX : ∀ a, ∃ k : ℕ, X.piece a = Sum.inl k) :
    prodHom (𝟙 g) (𝟙 X) ((isRectilinear_id_iff X).2 hX) = 𝟙 _ ∧
      prodHom (γ ≫ γ') (f ≫ f') (hf.comp hf') = prodHom γ f hf ≫ prodHom γ' f' hf' :=
  ⟨prodHom_id g X _, prodHom_comp γ γ' f f' hf hf' _⟩

/-- A product morphism is rectilinear. -/
theorem prodHom_isRectilinear (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) :
    FrFam.Hom.IsRectilinear (prodHom γ f hf) :=
  isRectilinear_prodHom γ f hf

/-- The product with a translated interval is not the identity: it moves the first coordinate
of the centre. -/
theorem prodPiece_shrinks (σ : RectMap 1) (hσ : σ.shift 0 ≠ 0) :
    prodPiece σ (Emb1.id (Sum.inl 1 : Piece d)) (IsRectPair.id 1) ≠ Emb1.id _ := fun h => by
  have h' := (prodPiece_map_apply σ (Emb1.id (Sum.inl 1 : Piece d)) (IsRectPair.id 1) 0 0 RectMap.one (fun y => by
    rw [RectMap.apply_one]; rfl) (Cube.const 0 (by norm_num))).2.1
  rw [h] at h'
  refine hσ ?_
  change (0 : ℝ) = σ.scale 0 * 0 + σ.shift 0 at h'
  simpa using h'.symm

/-! ### Which families of intervals grids give -/

/-- Every family of subintervals of one interval that are in increasing order and have no end in
common is given by a morphism of grids: for rectilinear maps `σ i` of the interval with the
images in this order there is a morphism into one box whose embeddings are the `σ i`. -/
theorem exists_grid_of_intervals {k : ℕ} (σ : Fin k → RectMap 1)
    (h : ∀ i j, i < j → (σ i).shift 0 + (σ i).scale 0 < (σ j).shift 0 - (σ j).scale 0) :
    ∃ (g : CubeGrid.{1} 1) (γ : g ⟶ CubeGrid.mainBox 1)
      (e : Fin k ≃ Fin (DeltaN.numCells g.shape)),
      ∀ i, Grid.cells.map γ (e i) = some (CubeGrid.mainCell 1) ∧
        gridRel g (CubeGrid.mainBox 1) (e i) (CubeGrid.mainCell 1) = σ i := by
  let I : Fin 1 → SimplexCategory := fun _ => SimplexCategory.mk k
  let lo : ∀ c : Fin 1, Fin (I c).len → ℝ := fun _ (l : Fin k) =>
    3 / 4 * ((σ l).shift 0 - (σ l).scale 0)
  let hi : ∀ c : Fin 1, Fin (I c).len → ℝ := fun _ (l : Fin k) =>
    3 / 4 * ((σ l).shift 0 + (σ l).scale 0)
  have hb : ∀ l : Fin k, -1 ≤ (σ l).shift 0 - (σ l).scale 0 ∧
      (σ l).shift 0 + (σ l).scale 0 ≤ 1 ∧ 0 < (σ l).scale 0 := fun l => by
    have h1 := ((σ l).2 0).1
    have h2 : |(σ l).shift 0| + (σ l).scale 0 ≤ 1 := ((σ l).2 0).2
    have h3 := le_abs_self ((σ l).shift 0)
    have h4 := neg_abs_le ((σ l).shift 0)
    exact ⟨by linarith, by linarith, h1⟩
  let g : CubeGrid.{1} 1 :=
    ⟨⟨Over.mk (show DeltaN.of.{1} I ⟶ DeltaN.of (fun _ => SimplexCategory.mk 0) from
      fun c => SimplexCategory.const (I c) (SimplexCategory.mk 0) 0), (lo, hi)⟩,
      fun _ (l : Fin k) => by
        obtain ⟨h1, h2, h3⟩ := hb l
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lo, hi] <;> linarith,
      fun _ (l l' : Fin k) hl => by
        simp only [lo, hi]
        linarith [h l l' hl]⟩
  let γ : g ⟶ CubeGrid.mainBox 1 :=
    (⟨Over.homMk (show DeltaN.of.{1} (fun _ => SimplexCategory.mk 1) ⟶ DeltaN.of I from fun _ =>
        SimplexCategory.Hom.mk ⟨fun i : Fin 2 => if i = 0 then (0 : Fin (k + 1)) else Fin.last k,
          fun i i' hi => by fin_cases i <;> fin_cases i' <;> simp_all⟩)
      (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))),
      fun _ (l : Fin k) _ _ => by
        obtain ⟨h1, h2, -⟩ := hb l
        change (-3 / 4 : ℝ) ≤ 3 / 4 * _ ∧ 3 / 4 * _ ≤ (3 / 4 : ℝ)
        exact ⟨by linarith, by linarith⟩⟩ : Grid.Hom g (CubeGrid.mainBox 1))
  have hk : DeltaN.numCells g.shape = k := Fintype.prod_unique _
  have hv : ∀ i : Fin k, (DeltaN.cellEquiv g.shape).symm (Fin.cast hk.symm i) 0 = i := fun i => by
    refine Fin.ext ?_
    have := cellEquiv_val g.shape ((DeltaN.cellEquiv g.shape).symm (Fin.cast hk.symm i))
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨g, γ, finCongr hk.symm, fun i => ?_⟩
  have hm : Grid.cells.map γ (Fin.cast hk.symm i) = some (CubeGrid.mainCell 1) := by
    have : Subsingleton (Fin (DeltaN.numCells (CubeGrid.mainBox 1).shape)) :=
      (finCongr (CubeGrid.numCells_mainBox 1)).injective.subsingleton
    rw [show CubeGrid.mainCell 1 =
      DeltaN.cellEquiv (CubeGrid.mainBox 1).shape fun _ => (0 : Fin 1) from Subsingleton.elim _ _]
    have hc := (Equiv.apply_symm_apply (DeltaN.cellEquiv g.shape) (Fin.cast hk.symm i)).symm
    refine (congrArg _ hc).trans ((DeltaN.cut_map_eq_some_iff _ _ _).2 fun _ => ?_)
    exact ⟨Fin.zero_le _, Fin.le_last _⟩
  refine ⟨hm, ?_⟩
  change gridRel g _ (Fin.cast hk.symm i) _ = σ i
  have hlo : g.cellLo (Fin.cast hk.symm i) 0 = 3 / 4 * ((σ i).shift 0 - (σ i).scale 0) :=
    congrArg (lo 0) (hv i)
  have hhi : g.cellHi (Fin.cast hk.symm i) 0 = 3 / 4 * ((σ i).shift 0 + (σ i).scale 0) :=
    congrArg (hi 0) (hv i)
  refine RectMap.ext (funext fun c => ?_) (funext fun c => ?_) <;>
    obtain rfl : c = 0 := Subsingleton.elim _ _
  · refine (RectMap.rel_scale (CubeGrid.rel_cond γ hm) 0).trans ?_
    erw [hlo, hhi]
    change _ / ((3 / 4 : ℝ) - -3 / 4) = _
    ring
  · refine (RectMap.rel_shift (CubeGrid.rel_cond γ hm) 0).trans ?_
    erw [hlo, hhi]
    change (_ + _ - (-3 / 4 : ℝ) - 3 / 4) / ((3 / 4 : ℝ) - -3 / 4) = _
    ring

/-! ### Four quarters of a square -/

/-- The lower half of the interval for `0` and the upper one for `1`. -/
def halfMap (a : Fin 2) : RectMap 1 :=
  ⟨(fun _ => 1 / 2, fun _ => (a : ℕ) - 1 / 2), fun _ => by
    fin_cases a <;> exact ⟨by norm_num, by norm_num⟩⟩

/-- Two intervals side by side in one interval, as a morphism of families. -/
def halves : (FrFam.of.{1} fun _ : Fin 2 => (Sum.inl 1 : Piece 1)) ⟶
    FrFam.of fun _ : Fin 1 => Sum.inl 1 :=
  (⟨fun a => Sum.inr ⟨0, Emb1.ofRect (halfMap a)⟩, by
    intro a a' j e e' hne he he'
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he')).2
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg (fun x : Fin 1 × Cube 1 => x.2.1 0) hq
    clear hq
    change (halfMap a').scale 0 * q.2.1 0 + (halfMap a').shift 0 =
      (halfMap a).scale 0 * p.2.1 0 + (halfMap a).shift 0 at h
    have hp := abs_lt.1 (p.2.2 0)
    have hq := abs_lt.1 (q.2.2 0)
    fin_cases a <;> fin_cases a' <;> first
      | exact hne rfl
      | (simp [halfMap, RectMap.scale, RectMap.shift] at h; linarith [hp.1, hp.2, hq.1, hq.2])⟩ :
    FrFam.Hom _ _)

/-- The two halves are rectilinear. -/
theorem isRectilinear_halves : FrFam.Hom.IsRectilinear halves := fun a =>
  isRectPair_iff.2 ⟨(Emb1.ofRect (halfMap a)).injective_map,
    fun c => ⟨c, halfMap a, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩

/-- Two intervals in one, times two intervals in one: the pair of the interval `c` and the
member `a` goes into the one pair of the target, onto the quarter of the square with the centre
`(c - 2/3, a - 1/2)`, so it is `c` that places the first coordinate and `a` the second. -/
theorem prodHom_twoBoxes_halves (c : DeltaN.Cell (CubeGrid.twoBoxes 1).shape) (a : Fin 2) :
    ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
      (prodHom (CubeGrid.twoBoxesHom 1) halves isRectilinear_halves).1
          (finProdFinEquiv (DeltaN.cellEquiv _ c, a)) =
        Sum.inr ⟨finProdFinEquiv (CubeGrid.mainCell 1, (0 : Fin 1)), e⟩ ∧
      ∀ p : Fin 1 × Cube 2,
        (e.map p).2.1 0 = p.2.1 0 / 3 - 2 / 3 + ((c 0 : Fin _) : ℕ) ∧
          (e.map p).2.1 1 = p.2.1 1 / 2 + ((a : ℕ) - 1 / 2) := by
  have hs : ∀ {N M : ℕ} (x : Fin N × Fin M),
      finProdFinEquiv.symm (finProdFinEquiv x) = x := fun x => Equiv.symm_apply_apply _ x
  have hb := congrArg Prod.snd (hs (DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape c, a))
  have hj : ∀ (b : Fin 2) (j : Fin 1), halves.1 b = Sum.inr ⟨j, Emb1.ofRect (halfMap b)⟩ :=
    fun b j => congrArg (fun j : Fin 1 => (Sum.inr ⟨j, Emb1.ofRect (halfMap b)⟩ :
      FrFam.Slot (Sum.inl 1 : Piece 1) (FrFam.of.{1} fun _ : Fin 1 => Sum.inl 1)))
      (Subsingleton.elim 0 j)
  refine ⟨_, prodHom_apply (CubeGrid.twoBoxesHom 1) halves isRectilinear_halves _
    (finProdFinEquiv (CubeGrid.mainCell 1, (0 : Fin 1))) ?_ (Emb1.ofRect (halfMap _)) (hj _ _)
    (isRectilinear_halves _), ?_⟩
  · rw [hs, hs]
    exact CubeGrid.cells_map_twoBoxesHom _
  · rintro ⟨x, p⟩
    obtain ⟨-, h₀, h₁⟩ := prodPiece_map_apply _ (Emb1.ofRect (halfMap _))
      (isRectilinear_halves _) x x (halfMap _) (fun _ => rfl) p
    refine ⟨h₀.trans ?_, (h₁ 0).trans ?_⟩
    · rw [hs, hs]
      have hc := CubeGrid.rel_cond (CubeGrid.twoBoxesHom 1)
        (CubeGrid.cells_map_twoBoxesHom (DeltaN.cellEquiv _ c))
      rw [RectMap.rel_scale hc, RectMap.rel_shift hc]
      simp only [Grid.cellLo, Grid.cellHi, Equiv.symm_apply_apply]
      change (-1 / 4 + 3 / 4 * _ - (-3 / 4 + 3 / 4 * _)) / ((3 / 4 : ℝ) - -3 / 4) * _ +
        (-3 / 4 + 3 / 4 * _ + (-1 / 4 + 3 / 4 * _) - -3 / 4 - 3 / 4) /
          ((3 / 4 : ℝ) - -3 / 4) = _
      ring
    · change (1 / 2 : ℝ) * p.1 1 + (((Fin.val _ : ℕ) : ℝ) - 1 / 2) = _
      rw [hb]
      ring

end

end ChainFactorization
