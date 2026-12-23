/-
The monodromy of a loop of closed cells after a map of functors depends on its cells only.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellPaths
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PathArrows
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.LoopingCellIso
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Monodromy through the cells under closed cells

Let the unit part of a functor `F` out of `Γ` contract and the simplices with empty boundary
contain every simplex with a vertex in them, as for bordisms, where a family of manifolds with
an empty member is empty.  Then the closed cells over that part have weakly contractible faces,
so the morphism that a map into a functor with Kan levels gives a path of closed cells depends
on the path of cells under it only.

## Main results

* `BraidedDualizability.FFT.map_homOfPath_eq_of_toCell_eq`: the invariance.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.FFT

/-- The cell under the image of a closed cell is the image of its cell. -/
theorem relLoopingMap_app_comp_toCell :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X} {u' : U' ⟶ X'}
      (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (K : Fin n → SimplexCategory),
      (relLoopingMap k a b h).app (op K) ≫ relLooping.toCell k u' K =
        relLooping.toCell k u K ≫ b.app (op (loopIndex k K))
  | 0, _, _, _, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, _, _, _, _, _, _, a, b, h, K => by
      have hfst : (relHomMap a b h).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ ≫ b.app (op (loopIndex (k + 1) K)) := by
        dsimp only [relHomMap, hoPullbackFunctor.map]
        exact hoPullback.map_fst _ _ _ _ _
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _)
        (relLoopingMap_app_comp_toCell k ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
          (relUnit_comp_relHomMap a b h) K))).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (relLooping.toCell k _ K ≫ ·) hfst).trans (Category.assoc _ _ _).symm)

/-- The cell under a closed cell is natural in the level. -/
theorem relLooping_toCell_naturality :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      {K K' : Fin n → SimplexCategory} (f : K ⟶ K'),
      (relLooping k u).map f.op ≫ relLooping.toCell k u K =
        relLooping.toCell k u K' ≫ X.map (loopIndexMap k f).op
  | 0, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, _, X, u, K, K', f => by
      have hfst : (relHom u).map (loopIndexMap k f).op ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ ≫ (X.curry _⦋1⦌).map (loopIndexMap k f).op :=
        hoPullback.map_fst _ _ _ (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (relLooping_toCell_naturality k (relUnit u) f)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) hfst).trans (Category.assoc _ _ _).symm

/-- If the source contracts and the levels of the target with an entry `⦋0⦌` in one of the first
`k` directions are weakly contractible, a closed cell is its cell up to weak homotopy. -/
theorem isWeakEquivalence_relLooping_toCell (k : ℕ) {n : ℕ}
    {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) (e : U.Obj)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : ∀ (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (X.obj (op L)))) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (relLooping.toCell k u K) :=
  IsWeakEquivalence.of_comp_left (isWeakEquivalence_loopToRel_app k u e kU kX cU (op K))
    (by
      rw [loopToRel_app_toCell]
      exact isWeakEquivalence_toCell k X _ kX (fun L i hi hL _ => hX L i hi hL) K)

/-- A natural transformation from the identity commutes with the maps of closed cells. -/
theorem relLoopingMap_whisker_comm (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)}
    (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 SSet.{u} ⟶ R) {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U')
    (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    (hu : u ≫ Functor.whiskerLeft X η = Functor.whiskerLeft U η ≫ Functor.whiskerRight u R)
    (hu' : u' ≫ Functor.whiskerLeft X' η = Functor.whiskerLeft U' η ≫ Functor.whiskerRight u' R)
    (hR : Functor.whiskerRight u R ≫ Functor.whiskerRight b R =
      Functor.whiskerRight a R ≫ Functor.whiskerRight u' R) :
    relLoopingMap k (Functor.whiskerLeft U η) (Functor.whiskerLeft X η) hu ≫
        relLoopingMap k (Functor.whiskerRight a R) (Functor.whiskerRight b R) hR =
      relLoopingMap k a b h ≫
        relLoopingMap k (Functor.whiskerLeft U' η) (Functor.whiskerLeft X' η) hu' := by
  have ha : Functor.whiskerLeft U η ≫ Functor.whiskerRight a R =
      a ≫ Functor.whiskerLeft U' η :=
    NatTrans.ext (funext fun M => (η.naturality (a.app M)).symm)
  have hb : Functor.whiskerLeft X η ≫ Functor.whiskerRight b R =
      b ≫ Functor.whiskerLeft X' η :=
    NatTrans.ext (funext fun M => (η.naturality (b.app M)).symm)
  have h₂ : u ≫ b ≫ Functor.whiskerLeft X' η =
      (a ≫ Functor.whiskerLeft U' η) ≫ Functor.whiskerRight u' R := by
    rw [← Category.assoc, h, Category.assoc, hu', ← Category.assoc]
  refine (relLoopingMap_comp k _ _ hu _ _ hR ?_).symm.trans
    ((relLoopingMap_congr k _ ha hb).trans (relLoopingMap_comp k a b h _ _ hu' h₂))
  exact ((congrArg (u ≫ ·) hb).trans h₂).trans (congrArg (· ≫ _) ha.symm)

section Arrow

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map of the simplicial spaces of levels `X_{m, 0, …, 0}` sends the point of an object to
that of its image. -/
theorem app_objZero (f : X ⟶ Y) (x : X.Obj) :
    (((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) (X.objZero x) =
      Y.objZero (objMap f x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- An end of the image of a path is the image of the end. -/
theorem intervalVertex_comp_app (f : X ⟶ Y) {x : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (i : Fin 2)
    (h : intervalVertex i ≫ q = SSet.const (X.objZero x)) :
    intervalVertex i ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
      SSet.const (Y.objZero (objMap f x)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (app_objZero f x))

/-- A map carries the arrow of a path to that of the image path. -/
theorem objMap_homSpaceMap_pathArrow (f : X ⟶ Y) {x y : X.Obj}
    (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    objMap (homSpaceMap f x y) (pathArrow q h₀ h₁) =
      pathArrow (x := objMap f x) (y := objMap f y)
        (q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)))
        (intervalVertex_comp_app f q 0 h₀) (intervalVertex_comp_app f q 1 h₁) := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ SSet.{u}).obj (op (zeroIndex n)))
  obtain ⟨_, _, h⟩ := pathPoint_comp_map φ (app_objZero f x) (app_objZero f y)
    q h₀ h₁
  exact (SSet.yonedaEquiv_comp _ ((homSpaceMap f x y).app (op (zeroIndex n)))).symm.trans
    (congrArg SSet.yonedaEquiv (h (by ext : 1 <;> simp)
      (by
        rw [lift_map, SSet.const_comp, SSet.const_comp]
        exact (congrArg₂ (fun a b => lift (SSet.const a) (SSet.const b)) (app_objZero f x)
          (app_objZero f y)).trans (Category.id_comp _).symm)))

/-- A path read at equal objects gives equivalent arrows, in either reading. -/
theorem isEquivalentObj_pathArrow_congr {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    {q q' r r' : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (hq : q = r) (hq' : q' = r')
    {h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x)}
    {h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)}
    {h₀' : intervalVertex 0 ≫ q' = SSet.const (X.objZero x)}
    {h₁' : intervalVertex 1 ≫ q' = SSet.const (X.objZero y)}
    (h : IsEquivalentObj (X.homSpace x y) (pathArrow q h₀ h₁) (pathArrow q' h₀' h₁'))
    (g₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero x'))
    (g₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero y'))
    (g₀' : intervalVertex 0 ≫ r' = SSet.const (X.objZero x'))
    (g₁' : intervalVertex 1 ≫ r' = SSet.const (X.objZero y')) :
    IsEquivalentObj (X.homSpace x' y') (pathArrow r g₀ g₁) (pathArrow r' g₀' g₁') := by
  subst hx hy hq hq'
  exact h

end Arrow

/-- A levelwise weak equivalence of spaces with Kan levels detects equivalence of arrows. -/
theorem isEquivalentObj_of_objMap {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (hf : ∀ M, IsWeakEquivalence (f.app M)) {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (h : IsEquivalentObj _ (objMap (homSpaceMap f x y) a) (objMap (homSpaceMap f x y) b)) :
    IsEquivalentObj _ a b := by
  refine (isWeakEquivalence_homSpaceMapOfEq_app f (x := x) (x' := y) rfl rfl kX kY hf
    (op (zeroIndex 0))).bijective_mapπ₀.1 ?_
  exact (SSet.mapπ₀_mk _ a).trans (h.trans (SSet.mapπ₀_mk _ b).symm)

section Replacement

variable (k : ℕ) {U E U' X' : NUpleSimplicialSpace.{u} (1 + k)} {uE : U ⟶ E} {u' : U' ⟶ X'}

/-- Let the source contract and let the levels of the target with an entry `⦋0⦌` in the first `k`
directions be weakly contractible. Two paths of closed cells with the same ends and the same
cells have equivalent arrows after every map into closed cells of spaces with Kan levels. -/
theorem isEquivalentObj_pathArrow_relLoopingMap (a : U ⟶ U') (b : E ⟶ X')
    (h : uE ≫ b = a ≫ u') (e : U.Obj) (kU' : ∀ M, SSet.KanComplex (U'.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (cE : ∀ (L : Fin (1 + k) → SimplexCategory) (i : Fin (1 + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (E.obj (op L))))
    {x y : (relLooping k uE).Obj} {r r' : Δ[1] ⟶ (relLooping k uE).zeroSlice _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ r = SSet.const ((relLooping k uE).objZero x))
    (h₁ : intervalVertex 1 ≫ r = SSet.const ((relLooping k uE).objZero y))
    (h₀' : intervalVertex 0 ≫ r' = SSet.const ((relLooping k uE).objZero x))
    (h₁' : intervalVertex 1 ≫ r' = SSet.const ((relLooping k uE).objZero y))
    (hcell : r ≫ relLooping.toCell k uE ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) =
      r' ≫ relLooping.toCell k uE ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :
    IsEquivalentObj ((relLooping k u').homSpace (objMap (relLoopingMap k a b h) x)
        (objMap (relLoopingMap k a b h) y))
      (pathArrow (r ≫ ((curryMap (relLoopingMap k a b h)).app (op ⦋0⦌)).app (op (zeroIndex 0)))
        (intervalVertex_comp_app _ r 0 h₀) (intervalVertex_comp_app _ r 1 h₁))
      (pathArrow (r' ≫ ((curryMap (relLoopingMap k a b h)).app (op ⦋0⦌)).app (op (zeroIndex 0)))
        (intervalVertex_comp_app _ r' 0 h₀') (intervalVertex_comp_app _ r' 1 h₁')) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have hu : uE ≫ Functor.whiskerLeft E η =
      Functor.whiskerLeft U η ≫ Functor.whiskerRight uE R :=
    NatTrans.ext (funext fun M => η.naturality (uE.app M))
  have hu' : u' ≫ Functor.whiskerLeft X' η =
      Functor.whiskerLeft U' η ≫ Functor.whiskerRight u' R :=
    NatTrans.ext (funext fun M => η.naturality (u'.app M))
  have hRb : Functor.whiskerRight uE R ≫ Functor.whiskerRight b R =
      Functor.whiskerRight a R ≫ Functor.whiskerRight u' R := by
    rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp]
  let ηE := relLoopingMap k (Functor.whiskerLeft U η) (Functor.whiskerLeft E η) hu
  let ηX := relLoopingMap k (Functor.whiskerLeft U' η) (Functor.whiskerLeft X' η) hu'
  let wR := relLoopingMap k (Functor.whiskerRight a R) (Functor.whiskerRight b R) hRb
  have hsq : ηE ≫ wR = relLoopingMap k a b h ≫ ηX :=
    relLoopingMap_whisker_comm k R η a b h hu hu' hRb
  have cR : ∀ {Z : SSet.{u}}, IsWeakEquivalence (toUnit Z) →
      IsWeakEquivalence (toUnit (R.obj Z)) := fun {Z} hZ =>
    IsWeakEquivalence.of_comp_left (hη Z) (by rwa [toUnit_unique (η.app Z ≫ toUnit _) (toUnit _)])
  have cR₀ : ∀ M, IsWeakEquivalence (toUnit ((U ⋙ R).obj M)) := fun M => cR (Z := U.obj M) (cU M)
  have cR₁ : ∀ (L : Fin (1 + k) → SimplexCategory) (i : Fin (1 + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit ((E ⋙ R).obj (op L))) :=
    fun L i hi hL => cR (Z := E.obj (op L)) (cE L i hi hL)
  let K₀ : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  have hT : IsWeakEquivalence (relLooping.toCell k (Functor.whiskerRight uE R) K₀) :=
    isWeakEquivalence_relLooping_toCell k _
      (((Functor.whiskerLeft U η).app (op (zeroIndex (1 + k)))).app (op ⦋0⦌) e) (fun _ => hR _)
      (fun _ => hR _) cR₀ cR₁ K₀
  have : SSet.KanComplex ((relLooping k (Functor.whiskerRight uE R)).zeroSlice _⦋0⦌) :=
    kanComplex_relLooping_obj k _ (fun _ => hR _) (fun _ => hR _) _
  have : SSet.KanComplex ((E ⋙ R).obj (op (loopIndex k K₀))) := hR _
  have hη' : ηE.app (op K₀) ≫ relLooping.toCell k (Functor.whiskerRight uE R) K₀ =
      relLooping.toCell k uE K₀ ≫ (Functor.whiskerLeft E η).app (op (loopIndex k K₀)) :=
    relLoopingMap_app_comp_toCell k _ _ hu K₀
  have key := isEquivalentObj_pathArrow_of_comp_eq
    (relLooping.toCell k (Functor.whiskerRight uE R) K₀) hT
    (intervalVertex_comp_app ηE r 0 h₀) (intervalVertex_comp_app ηE r 1 h₁)
    (intervalVertex_comp_app ηE r' 0 h₀') (intervalVertex_comp_app ηE r' 1 h₁')
    ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hη').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcell).trans
        ((Category.assoc _ _ _).trans ((congrArg (r' ≫ ·) hη'.symm).trans
          (Category.assoc _ _ _).symm))))))
  have key' := isEquivalentObj_objMap (homSpaceMap wR _ _) key
  replace key' := (congrArg₂ (IsEquivalentObj _)
    (objMap_homSpaceMap_pathArrow wR _ (intervalVertex_comp_app ηE r 0 h₀)
      (intervalVertex_comp_app ηE r 1 h₁))
    (objMap_homSpaceMap_pathArrow wR _ (intervalVertex_comp_app ηE r' 0 h₀')
      (intervalVertex_comp_app ηE r' 1 h₁'))).mp key'
  refine isEquivalentObj_of_objMap ηX (kanComplex_relLooping_obj k _ kU' kX')
    (kanComplex_relLooping_obj k _ (fun _ => hR _) (fun _ => hR _))
    (fun M => isWeakEquivalence_relLoopingMap_app k _ _ _ kU' kX' (fun _ => hR _)
      (fun _ => hR _) (fun _ => hη _) (fun _ => hη _) M) ?_
  refine (congrArg₂ (IsEquivalentObj _)
    (objMap_homSpaceMap_pathArrow ηX _ (intervalVertex_comp_app _ r 0 h₀)
      (intervalVertex_comp_app _ r 1 h₁))
    (objMap_homSpaceMap_pathArrow ηX _ (intervalVertex_comp_app _ r' 0 h₀')
      (intervalVertex_comp_app _ r' 1 h₁'))).mpr ?_
  have hpath : ∀ s : Δ[1] ⟶ (relLooping k uE).zeroSlice _⦋0⦌,
      (s ≫ ((curryMap ηE).app (op ⦋0⦌)).app (op (zeroIndex 0))) ≫
          ((curryMap wR).app (op ⦋0⦌)).app (op (zeroIndex 0)) =
        (s ≫ ((curryMap (relLoopingMap k a b h)).app (op ⦋0⦌)).app (op (zeroIndex 0))) ≫
          ((curryMap ηX).app (op ⦋0⦌)).app (op (zeroIndex 0)) := fun s =>
    (Category.assoc _ _ _).trans ((congrArg (fun t => s ≫ NatTrans.app t (op K₀)) hsq).trans
      (Category.assoc _ _ _).symm)
  exact isEquivalentObj_pathArrow_congr (congrArg (fun t => objMap t x) hsq)
    (congrArg (fun t => objMap t y) hsq) (hpath r) (hpath r') key' _ _ _ _

end Replacement

section Invariance

variable (k : ℕ) {F B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- A path of cells that starts at one with empty boundary has empty boundary. -/
theorem exists_comp_emptyBoundaryIncl
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    (K : Fin 1 → SimplexCategory) (g : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k K)))
    {v : ((F.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (hv : v ∈ Set.range ((((emptyBoundaryIncl k F).app (1 : ℕ)).app _).app (op ⦋0⦌)))
    (h₀ : intervalVertex 0 ≫ g = SSet.const v) :
    ∃ a, a ≫ ((emptyBoundaryIncl k F).app (1 : ℕ)).app (op (loopIndex k K)) = g := by
  refine (hmono _).exists_lift _ fun w => ?_
  have hstart : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = v := by
    have e := congrArg SSet.yonedaEquiv h₀
    rw [SSet.yonedaEquiv_comp] at e
    simpa only [intervalVertex, SSet.yonedaEquiv_const] using e
  have hvert : ∀ b : Fin 2, g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm b) =
      ((F.obj (1 : ℕ)).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op
        (g.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun b => by
    rw [← NatTrans.naturality_apply g]
    refine congrArg (g.app (op ⦋0⦌)) ?_
    apply SSet.stdSimplex.ext
    intro c
    fin_cases c
    rfl
  obtain ⟨t, ht⟩ : g.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ∈
      Set.range ((((emptyBoundaryIncl k F).app (1 : ℕ)).app _).app (op ⦋1⦌)) := by
    refine (hmono _).2 _ _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ?_
    rwa [← hvert 0, hstart]
  obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective w
  refine ⟨(((emptyBoundary k F).obj (1 : ℕ)).obj _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op t, ?_⟩
  rw [NatTrans.naturality_apply, ht, hvert b]

/-- An end of a path in a smaller space is the end of its image, when it is over an object. -/
theorem exists_objZero_of_comp {W X : NUpleSimplicialSpace.{u} 1} (I : W ⟶ X) (b : Fin 2)
    {z : X.Obj} (t : Δ[1] ⟶ W.zeroSlice _⦋0⦌)
    (h : intervalVertex b ≫ t ≫ I.app (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) =
      SSet.const (X.objZero z)) :
    ∃ w : W.Obj, intervalVertex b ≫ t = SSet.const (W.objZero w) ∧ objMap I w = z := by
  let K₀ : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  let g : zeroIndex 1 ⟶ K₀ := fun a => Fin.cases (𝟙 _) (fun _ => 𝟙 _) a
  have hg : toZero K₀ ≫ g = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  have hg' : g ≫ toZero K₀ = 𝟙 _ := hom_zeroIndex_ext _ _
  let v := SSet.yonedaEquiv (intervalVertex b ≫ t)
  have hsurj : W.map g.op ≫ W.map (toZero K₀).op = 𝟙 _ := by
    rw [← W.map_comp, ← op_comp, hg, op_id, W.map_id]
  have hinj : X.map (toZero K₀).op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hg', op_id, X.map_id]
  have e : (I.app (op K₀)).app (op ⦋0⦌) v = X.objZero z :=
    ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans h)).trans (SSet.yonedaEquiv_const _)))
  refine ⟨(W.map g.op).app (op ⦋0⦌) v, (eq_const_yonedaEquiv _).trans
    (congrArg SSet.const (congrArg (fun φ => φ.app (op ⦋0⦌) v) hsurj).symm), ?_⟩
  refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) z) hinj)
  refine Eq.trans ?_ (congrArg ((X.map g.op).app (op ⦋0⦌)) e)
  exact congrArg (fun φ => φ.app (op ⦋0⦌) v) (I.naturality g.op)

/-- Paths of closed cells with the same ends over one path of cells with empty boundary give one
morphism after every map into a functor with Kan levels. -/
theorem map_homOfPath_eq_of_toCell_eq (α : F ⟶ B)
    (kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M))
    {e : (F.obj (0 : ℕ)).Obj} (P : Contraction (F.obj (0 : ℕ)) e)
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    {x y : (closedCells k F).Obj}
    (hx : (closedCells.toCell k F _).app (op ⦋0⦌) ((closedCells k F).objZero x) ∈
      Set.range ((((emptyBoundaryIncl k F).app (1 : ℕ)).app _).app (op ⦋0⦌)))
    {q q' : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((closedCells k F).objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((closedCells k F).objZero y))
    (h₀' : intervalVertex 0 ≫ q' = SSet.const ((closedCells k F).objZero x))
    (h₁' : intervalVertex 1 ≫ q' = SSet.const ((closedCells k F).objZero y))
    (h : q ≫ closedCells.toCell k F _ = q' ≫ closedCells.toCell k F _) :
    (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q h₀ h₁) =
      (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q' h₀' h₁') := by
  refine (hoCat.map_map_homMk _ _).trans (Eq.trans ?_ (hoCat.map_map_homMk _ _).symm)
  refine hoCat.homMk_eq_of_isEquivalentObj ?_
  -- lift to the closed cells over the simplices with empty boundary
  let uE := emptyBoundaryUnit k F (1 : ℕ)
  let i := (emptyBoundaryIncl k F).app (1 : ℕ)
  have hi : uE ≫ i = 𝟙 _ ≫ F.map (SegalGamma.unitHom (1 : ℕ)) := rfl
  let I : relLooping k uE ⟶ closedCells k F := relLoopingMap k (𝟙 _) i hi
  let K₀ : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  obtain ⟨hI, hlift⟩ := isComponentwiseMono_relLoopingMap k i hi hmono K₀
  obtain ⟨a, ha⟩ := exists_comp_emptyBoundaryIncl k hmono K₀
    (q ≫ closedCells.toCell k F K₀) hx
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _)))
  obtain ⟨r, hr⟩ := hlift q a ha.symm
  obtain ⟨r', hr'⟩ := hlift q' a (h.symm.trans ha.symm)
  have hcell : r ≫ relLooping.toCell k uE K₀ = r' ≫ relLooping.toCell k uE K₀ := by
    refine (hmono (op (loopIndex k K₀))).eq_of_comp ?_
    have e := relLoopingMap_app_comp_toCell k (𝟙 _) i hi K₀
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) e.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans (h.trans
        ((congrArg (· ≫ _) hr'.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (r' ≫ ·) e).trans (Category.assoc _ _ _).symm)))))))
  obtain ⟨x₀, hr₀, hx₀⟩ := exists_objZero_of_comp I 0 r ((congrArg (_ ≫ ·) hr).trans h₀)
  obtain ⟨y₀, hr₁, hy₀⟩ := exists_objZero_of_comp I 1 r ((congrArg (_ ≫ ·) hr).trans h₁)
  have hsame : ∀ b : Fin 2, intervalVertex b ≫ q = intervalVertex b ≫ q' →
      intervalVertex b ≫ r = intervalVertex b ≫ r' := fun b e => by
    refine hI.eq_of_comp ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans (e.trans
      ((congrArg (_ ≫ ·) hr'.symm).trans (Category.assoc _ _ _).symm)))
  have key := isEquivalentObj_pathArrow_relLoopingMap k (α.app (0 : ℕ)) (i ≫ α.app (1 : ℕ))
    (u' := B.map (SegalGamma.unitHom (1 : ℕ)))
    (by rw [← Category.assoc, hi, Category.id_comp]; exact α.naturality _) e (kB _) (kB _)
    (fun M => isWeakEquivalence_toUnit_of_homotopy (P.homotopy M) _ (P.incl_zero M)
      (P.incl_one M))
    (fun L j hj hL => isWeakEquivalence_toUnit_emptyBoundary F P (1 : ℕ) L j hj hL) hr₀ hr₁
    ((hsame 0 (h₀.trans h₀'.symm)).symm.trans hr₀)
    ((hsame 1 (h₁.trans h₁'.symm)).symm.trans hr₁) hcell
  refine (congrArg₂ (IsEquivalentObj _) (objMap_homSpaceMap_pathArrow (closedCellsMap k α) q h₀ h₁)
    (objMap_homSpaceMap_pathArrow (closedCellsMap k α) q' h₀' h₁')).mpr ?_
  have hall : I ≫ closedCellsMap k α = relLoopingMap k (α.app (0 : ℕ)) (i ≫ α.app (1 : ℕ))
      (by rw [← Category.assoc, hi, Category.id_comp]; exact α.naturality _) := by
    refine (relLoopingMap_comp k _ _ _ _ _ _ ?_).symm.trans
      (relLoopingMap_congr k _ (Category.id_comp _) rfl)
    rw [← Category.assoc, hi, Category.id_comp, Category.id_comp]
    exact α.naturality _
  have hpath : ∀ (s : Δ[1] ⟶ (relLooping k uE).zeroSlice _⦋0⦌)
      (s' : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌), s ≫ I.app (op K₀) = s' →
      s ≫ ((curryMap (relLoopingMap k (α.app (0 : ℕ)) (i ≫ α.app (1 : ℕ))
          (by rw [← Category.assoc, hi, Category.id_comp]; exact α.naturality _))).app
            (op ⦋0⦌)).app (op (zeroIndex 0)) =
        s' ≫ ((curryMap (closedCellsMap k α)).app (op ⦋0⦌)).app (op (zeroIndex 0)) := by
    rintro s _ rfl
    exact (congrArg (fun t => s ≫ NatTrans.app t (op K₀)) hall.symm).trans
      (Category.assoc _ _ _).symm
  exact isEquivalentObj_pathArrow_congr
    ((congrArg (fun t => objMap t x₀) hall.symm).trans (congrArg (objMap (closedCellsMap k α)) hx₀))
    ((congrArg (fun t => objMap t y₀) hall.symm).trans (congrArg (objMap (closedCellsMap k α)) hy₀))
    (hpath r q hr) (hpath r' q' hr') key _ _ _ _

end Invariance

end BraidedDualizability.FFT
