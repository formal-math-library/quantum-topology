import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Curve
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Datum

/-!
# A curve in one direction, the others riding along

A curve in the direction `y` takes a map `g` into `k` to the maps whose component in the direction
`y` is the line over `g y` and whose other components are those of `g`. Its fold in the direction
`y` and the identity in the others form a natural map of the cells.

## Main definitions and results

* `Canon.Planar.rideOver`, `Canon.Planar.rideFold`
* `Canon.Planar.ride_inert`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.Planar

variable {m : ℕ} {k k₀ : MultiSimplex m}

/-- The functor on maps into a multi-simplex of a family of functors, one in each direction. -/
def piOver (Φ : ∀ i, Over (k i) ⥤ Over (k₀ i)) : Over k ⥤ Over k₀ where
  obj g := Over.mk (Y := fun i ↦ ((Φ i).obj (Over.mk (g.hom i))).left)
    fun i ↦ ((Φ i).obj (Over.mk (g.hom i))).hom
  map {g g'} f := Over.homMk (fun i ↦ ((Φ i).map (X := Over.mk (g.hom i))
      (Y := Over.mk (g'.hom i)) (Over.homMk (f.left i) (congrFun (Over.w f) i))).left)
    (funext fun i ↦ Over.w ((Φ i).map _))
  map_id g := Over.OverMorphism.ext (funext fun i ↦
    (congrArg (fun h ↦ ((Φ i).map h).left) (Over.OverMorphism.ext rfl :
      _ = 𝟙 (Over.mk (g.hom i)))).trans
        (congrArg (fun h : (Φ i).obj (Over.mk (g.hom i)) ⟶ (Φ i).obj (Over.mk (g.hom i)) ↦ h.left)
          ((Φ i).map_id (Over.mk (g.hom i)))))
  map_comp {g g' g''} f f' := Over.OverMorphism.ext (funext fun i ↦ by
    refine Eq.trans ?_ (congrArg (fun h ↦ h.left) ((Φ i).map_comp
      (X := Over.mk (g.hom i)) (Y := Over.mk (g'.hom i)) (Z := Over.mk (g''.hom i))
      (Over.homMk (f.left i) (congrFun (Over.w f) i))
      (Over.homMk (f'.left i) (congrFun (Over.w f') i))))
    exact congrArg (fun h ↦ ((Φ i).map h).left) (Over.OverMorphism.ext rfl))

namespace Curve

variable {p p' : SegalGamma} {A : SimplexCategory} (C : Curve p p' A)

/-- The lines over a simplex over `[a]`, at a vertex. -/
def lineFunctor {K K₀ : SimplexCategory} (a : K ⟶ A) : Over K ⥤ Over K₀ where
  obj g := Over.mk (SimplexCategory.const (C.lineObj (g.hom ≫ a)) K₀ 0)
  map {g g'} f := Over.homMk (C.lineMap f.left (by rw [← Category.assoc, Over.w f])) rfl
  map_id g := Over.OverMorphism.ext (C.lineMap_id _)
  map_comp f f' := Over.OverMorphism.ext (C.lineMap_comp _ _ _ _)

end Curve

variable {p p' : SegalGamma} {A : SimplexCategory} (C : Curve p p' A) (r : k ⟶ k₀) (y : Fin m)
  (a : k y ⟶ A)

/-- The curve in the direction `y`, the maps of `r` in the others. -/
def rideFamily : ∀ i, Over (k i) ⥤ Over (k₀ i) :=
  Function.update (fun i ↦ Over.map (r i)) y (C.lineFunctor a)

theorem rideFamily_self : rideFamily C r y a y = C.lineFunctor a :=
  Function.update_self _ _ _

theorem rideFamily_of_ne {i : Fin m} (h : i ≠ y) : rideFamily C r y a i = Over.map (r i) :=
  Function.update_of_ne h _ _

/-- The functor of chains of a curve in one direction, the others riding along. -/
def rideOver : (Over k)ᵒᵖ ⥤ (Over k₀)ᵒᵖ := (piOver (rideFamily C r y a)).op

/-- A cell over a line with others goes to a cell as the fold does in the direction `y`, and as
the identity in the others. -/
def Folds (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g).left)
    (v : Fin p'.card × MultiSimplex.Cell g.left) : Prop :=
  C.afterValue (g.hom y ≫ a) (j y) c = some (v.1, v.2 y) ∧ ∀ i, i ≠ y → (v.2 i : ℕ) = j i

variable {C r y a}

theorem Folds.unique {g : Over k} {c : Fin p.card}
    {j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g).left}
    {v v' : Fin p'.card × MultiSimplex.Cell g.left} (h : Folds C r y a g c j v)
    (h' : Folds C r y a g c j v') : v = v' := by
  have e := Prod.ext_iff.1 (Option.some.inj (h.1.symm.trans h'.1))
  refine Prod.ext e.1 (funext fun i ↦ ?_)
  rcases eq_or_ne i y with rfl | hi
  · exact e.2
  · exact Fin.ext ((h.2 i hi).trans (h'.2 i hi).symm)

variable (C r y a)

open Classical in
/-- The value of the fold at a cell. -/
def foldValue (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g).left) :
    Option (Fin p'.card × MultiSimplex.Cell g.left) :=
  if h : ∃ v, Folds C r y a g c j v then some h.choose else none

theorem foldValue_eq_some_iff (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g).left)
    (v : Fin p'.card × MultiSimplex.Cell g.left) :
    foldValue C r y a g c j = some v ↔ Folds C r y a g c j v := by
  unfold foldValue
  split_ifs with h
  · exact ⟨fun e ↦ Option.some.inj e ▸ h.choose_spec, fun hv ↦ by rw [h.choose_spec.unique hv]⟩
  · exact iff_of_false nofun fun hv ↦ h ⟨v, hv⟩

/-- The fold of the cells of a line with others. -/
def rideFoldMap (g : Over k) :
    (levelIndex p m).obj (op ((piOver (rideFamily C r y a)).obj g).left) ⟶
      (levelIndex p' m).obj (op g.left) :=
  ⟨fun x ↦ (foldValue C r y a g (finProdFinEquiv.symm x).1
    (finPiFinEquiv.symm (finProdFinEquiv.symm x).2)).map fun v ↦
      finProdFinEquiv (v.1, finPiFinEquiv v.2)⟩

theorem rideFoldMap_eq_some_iff (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g).left)
    (v : Fin p'.card × MultiSimplex.Cell g.left) :
    (rideFoldMap C r y a g).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (v.1, finPiFinEquiv v.2)) ↔ Folds C r y a g c j v := by
  have key : ∀ c' j', c' = c → j' = j → ((foldValue C r y a g c' j').map (fun v ↦
      finProdFinEquiv (v.1, finPiFinEquiv v.2)) =
        some (finProdFinEquiv (v.1, finPiFinEquiv v.2)) ↔ Folds C r y a g c j v) := by
    rintro _ _ rfl rfl
    refine (Option.map_eq_some_iff.trans ⟨?_, fun h ↦ ⟨v, h, rfl⟩⟩).trans
      (foldValue_eq_some_iff C r y a g _ _ v)
    rintro ⟨⟨d, t⟩, h, e⟩
    have e' := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    rw [h]
    exact congrArg some (Prod.ext e'.1 (finPiFinEquiv.injective e'.2))
  exact key _ _ (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (c, finPiFinEquiv j)))
    ((congrArg (fun z ↦ finPiFinEquiv.symm z.2)
      (finProdFinEquiv.symm_apply_apply (c, finPiFinEquiv j))).trans
        (finPiFinEquiv.symm_apply_apply j))

/-- A cell of a smash product goes to the cell covering it. -/
theorem levelIndex_map_eq_some_iff {q : SegalGamma} {b b' : MultiSimplex m} (f : b' ⟶ b)
    (c c' : Fin q.card) (j : MultiSimplex.Cell b) (j' : MultiSimplex.Cell b') :
    ((levelIndex q m).map f.op).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (c', finPiFinEquiv j')) ↔
      c' = c ∧ ∀ i, SegalGamma.Covers (f i) (j' i) (j i) := by
  have key : ∀ z : Fin q.card × Fin (∏ i, (b i).len), z = (c, finPiFinEquiv j) →
      ((Option.some z.1).bind (fun a ↦ ((SegalGamma.ofSimplicesHom f).toFun z.2).map
        fun e ↦ finProdFinEquiv (a, e)) = some (finProdFinEquiv (c', finPiFinEquiv j')) ↔
          c' = c ∧ ∀ i, SegalGamma.Covers (f i) (j' i) (j i)) := by
    rintro _ rfl
    rw [Option.bind_some, Option.map_eq_some_iff]
    constructor
    · rintro ⟨e, he, h⟩
      have h' := Prod.ext_iff.1 (finProdFinEquiv.injective h)
      have he' : (SegalGamma.ofSimplicesHom f).toFun (finPiFinEquiv j) = some (finPiFinEquiv j') :=
        he.trans (congrArg some h'.2)
      rw [SegalGamma.ofSimplicesHom_eq_some_iff] at he'
      exact ⟨h'.1.symm, fun i ↦ by simpa using he' i⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by simpa using h i, rfl⟩
  exact key _ (finProdFinEquiv.symm_apply_apply _)

variable {C} {K K₀ : SimplexCategory}

/-- The fold along one map of lines, for a functor which is that of lines. -/
theorem exists_covers_line_iff (hC : C.IsValid) {a' : K ⟶ A} {Φ : Over K ⥤ Over K₀}
    (hΦ : Φ = C.lineFunctor a') {g' g : Over K} (f : g' ⟶ g) (c : Fin p.card) (d : Fin p'.card)
    (j : Fin (Φ.obj g).left.len) (t' : Fin g'.left.len) :
    (∃ j' : Fin (Φ.obj g').left.len, SegalGamma.Covers (Φ.map f).left j' j ∧
        C.afterValue (g'.hom ≫ a') j' c = some (d, t')) ↔
      ∃ t, C.afterValue (g.hom ≫ a') j c = some (d, t) ∧ SegalGamma.Covers f.left t' t := by
  subst hΦ
  have hf : f.left ≫ g.hom ≫ a' = g'.hom ≫ a' := by rw [← Category.assoc, Over.w f]
  have h := Curve.cellFold_naturality hC f.left hf c j
  constructor
  · rintro ⟨j', hj', hv⟩
    obtain ⟨⟨d', t⟩, ht, hd⟩ := Option.bind_eq_some_iff.1 (h.symm.trans
      (Option.bind_eq_some_iff.2 ⟨j', (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).2 hj', hv⟩))
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨t, ht, (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).1 hi⟩
  · rintro ⟨t, ht, hi⟩
    obtain ⟨j', hj', hv⟩ := Option.bind_eq_some_iff.1 (h.trans (Option.bind_eq_some_iff.2
      ⟨(d, t), ht, Option.map_eq_some_iff.2
        ⟨t', (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).2 hi, rfl⟩⟩))
    exact ⟨j', (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).1 hj', hv⟩

/-- Riding directions keep their cells. -/
theorem covers_map_iff {Φ : Over K ⥤ Over K₀} {r' : K ⟶ K₀} (hΦ : Φ = Over.map r') {g' g : Over K}
    (f : g' ⟶ g) {j' : Fin (Φ.obj g').left.len} {j : Fin (Φ.obj g).left.len}
    {t' : Fin g'.left.len} {t : Fin g.left.len} (h' : (t' : ℕ) = j') (h : (t : ℕ) = j) :
    SegalGamma.Covers (Φ.map f).left j' j ↔ SegalGamma.Covers f.left t' t := by
  subst hΦ
  obtain rfl : t' = j' := Fin.ext h'
  obtain rfl : t = j := Fin.ext h
  rfl

theorem len_obj_of_map {Φ : Over K ⥤ Over K₀} {r' : K ⟶ K₀} (hΦ : Φ = Over.map r') (g : Over K) :
    (Φ.obj g).left.len = g.left.len := by
  subst hΦ
  rfl

variable (C)

theorem rideFoldMap_naturality (hC : C.IsValid) {g' g : Over k} (f : g' ⟶ g) :
    (levelIndex p m).map ((piOver (rideFamily C r y a)).map f).left.op ≫
        rideFoldMap C r y a g' =
      rideFoldMap C r y a g ≫ (levelIndex p' m).map f.left.op := by
  refine SegalGamma.Hom.ext (funext fun x ↦ Option.ext fun z ↦ ?_)
  obtain ⟨⟨c, w⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨⟨d, w'⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨t', rfl⟩ := finPiFinEquiv.surjective w'
  let fi (i : Fin m) : Over.mk (g'.hom i) ⟶ Over.mk (g.hom i) :=
    Over.homMk (f.left i) (congrFun (Over.w f) i)
  change (((levelIndex p m).map _).toFun _).bind (rideFoldMap C r y a g').toFun = _ ↔
    ((rideFoldMap C r y a g).toFun _).bind ((levelIndex p' m).map _).toFun = _
  refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
  constructor
  · rintro ⟨z', h₁, h₂⟩
    obtain ⟨⟨c', w''⟩, rfl⟩ := finProdFinEquiv.surjective z'
    obtain ⟨j', rfl⟩ := finPiFinEquiv.surjective w''
    obtain ⟨rfl, hcov⟩ := (levelIndex_map_eq_some_iff _ _ _ _ _).1 h₁
    obtain ⟨hy, hne⟩ := (rideFoldMap_eq_some_iff C r y a g' c' j' (d, t')).1 h₂
    obtain ⟨ty, hty, hcy⟩ := (exists_covers_line_iff hC (rideFamily_self C r y a) (fi y) c' d
      (j y) (t' y)).1 ⟨j' y, hcov y, hy⟩
    have hex : ∀ i, ∃ ti : Fin (g.left i).len, SegalGamma.Covers (f.left i) (t' i) ti ∧
        (i = y → (ti : ℕ) = ty) ∧
        (i ≠ y → (ti : ℕ) = j i) := fun i ↦ by
      rcases eq_or_ne i y with rfl | hi
      · exact ⟨ty, hcy, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
      · have hΦ := rideFamily_of_ne C r y a hi
        let ti : Fin (g.left i).len := ⟨j i, (j i).isLt.trans_eq (len_obj_of_map hΦ (.mk (g.hom i)))⟩
        exact ⟨ti, (covers_map_iff hΦ (fi i) (t' := t' i) (t := ti) (hne i hi) rfl).1 (hcov i),
          fun h ↦ absurd h hi, fun _ ↦ rfl⟩
    choose t ht hty' htne using hex
    refine ⟨_, (rideFoldMap_eq_some_iff C r y a g c' j (d, t)).2 ⟨?_, htne⟩,
      (levelIndex_map_eq_some_iff _ _ _ _ _).2 ⟨rfl, ht⟩⟩
    exact hty.trans (congrArg (fun z ↦ some (d, z)) (Fin.ext (hty' y rfl).symm))
  · rintro ⟨z', h₁, h₂⟩
    obtain ⟨⟨d', w''⟩, rfl⟩ := finProdFinEquiv.surjective z'
    obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w''
    obtain ⟨hd, hcov⟩ := (levelIndex_map_eq_some_iff _ _ _ _ _).1 h₂
    subst hd
    obtain ⟨hy, hne⟩ := (rideFoldMap_eq_some_iff C r y a g c j (d, t)).1 h₁
    obtain ⟨jy, hcy, hjy⟩ := (exists_covers_line_iff hC (rideFamily_self C r y a) (fi y) c d
      (j y) (t' y)).2 ⟨t y, hy, hcov y⟩
    have hex : ∀ i, ∃ ji : Fin (((piOver (rideFamily C r y a)).obj g').left i).len,
        SegalGamma.Covers (((piOver (rideFamily C r y a)).map f).left i) ji (j i) ∧
        (i = y → (ji : ℕ) = jy) ∧ (i ≠ y → (t' i : ℕ) = ji) := fun i ↦ by
      rcases eq_or_ne i y with rfl | hi
      · exact ⟨jy, hcy, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
      · have hΦ := rideFamily_of_ne C r y a hi
        let ji : Fin (((piOver (rideFamily C r y a)).obj g').left i).len :=
          ⟨t' i, (t' i).isLt.trans_eq (len_obj_of_map hΦ (.mk (g'.hom i))).symm⟩
        exact ⟨ji, (covers_map_iff hΦ (fi i) (t' := t' i) (t := t i) rfl (hne i hi)).2 (hcov i),
          fun h ↦ absurd h hi, fun _ ↦ rfl⟩
    choose j' hj hjy' hjne using hex
    refine ⟨_, (levelIndex_map_eq_some_iff _ _ _ _ _).2 ⟨rfl, hj⟩,
      (rideFoldMap_eq_some_iff C r y a g' c j' (d, t')).2 ⟨?_, hjne⟩⟩
    rw [hjy' y rfl]
    exact hjy

/-- The fold as a natural map of the cells. -/
def rideFold (hC : C.IsValid) :
    rideOver C r y a ⋙ (Over.forget k₀).op ⋙ levelIndex p m ⟶
      (Over.forget k).op ⋙ levelIndex p' m where
  app g := rideFoldMap C r y a g.unop
  naturality _ _ f := rideFoldMap_naturality C r y a hC f.unop

/-- Along an inert map the cells which are kept go onto single cells. -/
theorem ride_inert (hC : C.IsValid) {g' g : Over k} (f : g' ⟶ g)
    (hf : MultiSimplex.IsInert f.left) {c : Fin p.card}
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj g').left)
    (h : (rideFoldMap C r y a g').toFun (finProdFinEquiv (c, finPiFinEquiv j)) ≠ none)
    (i : Fin m) :
    ((((piOver (rideFamily C r y a)).map f).left i).toOrderHom (j i).succ : ℕ) =
      (((piOver (rideFamily C r y a)).map f).left i).toOrderHom (j i).castSucc + 1 := by
  let fi : Over.mk (g'.hom i) ⟶ Over.mk (g.hom i) :=
    Over.homMk (f.left i) (congrFun (Over.w f) i)
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨⟨d, w⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨hy, hne⟩ := (rideFoldMap_eq_some_iff C r y a g' c j (d, t)).1 hz
  have hin : ∀ u : Fin ((g'.left i).len + 1),
      ((f.left i).toOrderHom u : ℕ) = ((f.left i).toOrderHom 0 : ℕ) + u := fun u ↦ by
    induction u using Fin.induction with
    | zero => rfl
    | succ u ih =>
      have h₁ := hf i u
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  rcases eq_or_ne i y with rfl | hi
  · have key : ∀ {Φ : Over (k i) ⥤ Over (k₀ i)}, Φ = C.lineFunctor a →
        ∀ (ji : Fin (Φ.obj (Over.mk (g'.hom i))).left.len),
          C.afterValue (g'.hom i ≫ a) ji c = some (d, t i) →
            ((Φ.map fi).left.toOrderHom ji.succ : ℕ) = (Φ.map fi).left.toOrderHom ji.castSucc + 1 := by
      rintro _ rfl ji hji
      exact Curve.lineMap_inert hC fi.left _ hin hji
    exact key (rideFamily_self C r i a) (j i) hy
  · have key : ∀ {Φ : Over (k i) ⥤ Over (k₀ i)}, Φ = Over.map (r i) →
        ∀ (ji : Fin (Φ.obj (Over.mk (g'.hom i))).left.len),
          ((Φ.map fi).left.toOrderHom ji.succ : ℕ) = (Φ.map fi).left.toOrderHom ji.castSucc + 1 := by
      rintro _ rfl ji
      exact hf i ji
    exact key (rideFamily_of_ne C r y a hi) (j i)

end Canon.Planar
