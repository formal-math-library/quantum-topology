import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.ReversedNatural

/-!
# The homotopy from the straight curve to the identity is natural

At indices which vanish in the direction of the curve, a map of finite pointed sets with a map of
indices carries the homotopy between the map of the straight curve and the identity to the same
homotopy.

## Main results

* `Canon.Planar.straightHomotopy_natural`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ}

section Cells

variable {p : SegalGamma} {k k₀ : MultiSimplex m} (y : Fin m) (a : k y ⟶ ⦋0⦌) (r : k ⟶ k₀)

/-- The cells of the straight lines, one further down. -/
theorem rideFold_straight_eq_some_iff (z : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily (Curve.straight (𝟙 p)) r y a)).obj z).left)
    (d : Fin p.card) (t : MultiSimplex.Cell z.left) :
    (rideFoldMap (Curve.straight (𝟙 p)) r y a z).toFun
        (finProdFinEquiv (c, finPiFinEquiv j)) = some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      c = d ∧ (if h : 1 ≤ (j y : ℕ) ∧ (j y : ℕ) ≤ (z.left y).len then
          some (⟨j y - 1, by omega⟩ : Fin (z.left y).len) else none) = some (t y) ∧
        ∀ i, i ≠ y → (t i : ℕ) = j i := by
  refine (rideFoldMap_eq_some_iff _ _ y a z c j (d, t)).trans ?_
  unfold Folds
  rw [Curve.straight_afterValue]
  split_ifs with h
  · show (some c).map _ = _ ∧ _ ↔ _
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_assoc]
  · simp

/-- The cells of the identities, in their places. -/
theorem pushFold_id_eq_some_iff {F : ∀ i, Over (k i) ⥤ Over (k₀ i)}
    (hF : F = fun i ↦ Over.map (r i)) (z : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver F).obj z).left) (d : Fin p.card)
    (t : MultiSimplex.Cell z.left) :
    (pushFold r (𝟙 p) hF z).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      c = d ∧ (if h : (j y : ℕ) < (z.left y).len then
          some (⟨j y, h⟩ : Fin (z.left y).len) else none) = some (t y) ∧
        ∀ i, i ≠ y → (t i : ℕ) = j i := by
  refine (pushFold_eq_some_iff r (𝟙 p) hF y z c j d t).trans ?_
  split_ifs with h
  · show (some c).map _ = _ ∧ _ ↔ _
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_assoc]
  · simp

end Cells

section Lines

variable {p p' : SegalGamma} {k k' : MultiSimplex m} (φ : p ⟶ p') (h : k' ⟶ k) (y : Fin m)
  (hy : (k y).len = 0) {r : k ⟶ k} (hr : r = 𝟙 k) {r' : k' ⟶ k'} (hr' : r' = 𝟙 k')
  (a : k y ⟶ ⦋0⦌) (a' : k' y ⟶ ⦋0⦌)

/-- The straight curve with any tag restricts that with the tag of an identity. -/
def Curve.Restricts.straightTag :
    Curve.Restricts (Curve.straight φ) (Curve.straight (𝟙 p)) (𝟙 (⦋0⦌ : SimplexCategory))
      (𝟙 p) φ where
  under t := t
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
  order _ _ h := Or.inl h
  cover s _ _ := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The straight curve with any tag restricts that with the tag of the identity of its target. -/
def Curve.Restricts.straightTag' :
    Curve.Restricts (Curve.straight φ) (Curve.straight (𝟙 p')) (𝟙 (⦋0⦌ : SimplexCategory))
      φ (𝟙 p') where
  under t := t
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := ((congrArg (φ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl h
  cover s _ _ := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

include φ hy hr hr' in
/-- The straight lines of identities commute with a map of indices. -/
theorem rideOver_straight_map :
    rideOver (Curve.straight (𝟙 p')) r' y a' ⋙ (Over.map h).op =
      (Over.map h).op ⋙ rideOver (Curve.straight (𝟙 p)) r y a := by
  subst hr hr'
  have e : (fun i ↦ rideFamily (Curve.straight (𝟙 p')) (𝟙 k') y a' i ⋙ Over.map (h i)) =
      fun i ↦ Over.map (h i) ⋙ rideFamily (Curve.straight (𝟙 p)) (𝟙 k) y a i := by
    funext i
    rcases eq_or_ne i y with rfl | hi
    · rw [rideFamily_self, rideFamily_self]
      have e₁ := lineFunctor_restricts (Curve.Restricts.straightTag φ) (a := a) (a' := a')
        (h := h i) (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) (𝟙 (k i)) rfl
      have e₂ := lineFunctor_restricts (Curve.Restricts.straightTag' φ) (a := a') (a' := a')
        (h := 𝟙 (k' i)) (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) (h i) (by
          have := ((h i).toOrderHom 0).isLt
          exact Fin.ext (show ((h i).toOrderHom 0 : ℕ) = 0 by omega))
      rw [Over.mapId_eq, Functor.comp_id] at e₁
      rw [Over.mapId_eq, Functor.id_comp] at e₂
      exact e₂.symm.trans e₁
    · rw [rideFamily_of_ne _ _ y a' hi, rideFamily_of_ne _ _ y a hi]
      show Over.map (𝟙 _) ⋙ Over.map (h i) = Over.map (h i) ⋙ Over.map (𝟙 _)
      rw [Over.mapId_eq, Over.mapId_eq, Functor.id_comp, Functor.comp_id]
  exact congrArg (fun Φ ↦ (piOver Φ).op) e

include hr hr' in
/-- The identities riding commute with a map of indices. -/
theorem piOver_map_map :
    (piOver (otherFamily r' y (Over.map (r' y)))).op ⋙ (Over.map h).op =
      (Over.map h).op ⋙ (piOver (otherFamily r y (Over.map (r y)))).op := by
  subst hr hr'
  have e : (fun i ↦ otherFamily (𝟙 k') y (Over.map ((𝟙 k' : k' ⟶ k') y)) i ⋙ Over.map (h i)) =
      fun i ↦ Over.map (h i) ⋙ otherFamily (𝟙 k) y (Over.map ((𝟙 k : k ⟶ k) y)) i := by
    funext i
    rw [show otherFamily (𝟙 k') y (Over.map ((𝟙 k' : k' ⟶ k') y)) = fun i ↦ Over.map (𝟙 (k' i))
        from Function.update_eq_self y _,
      show otherFamily (𝟙 k) y (Over.map ((𝟙 k : k ⟶ k) y)) = fun i ↦ Over.map (𝟙 (k i))
        from Function.update_eq_self y _]
    show Over.map (𝟙 _) ⋙ Over.map (h i) = Over.map (h i) ⋙ Over.map (𝟙 _)
    rw [Over.mapId_eq, Over.mapId_eq, Functor.id_comp, Functor.comp_id]
  exact congrArg (fun Φ ↦ (piOver Φ).op) e

/-- The inclusions into the straight lines commute with a map of indices. -/
theorem straightTransform_map (hu : ∀ u, (r y).toOrderHom u = 0)
    (hu' : ∀ u, (r' y).toOrderHom u = 0) (z : (Over k')ᵒᵖ) :
    (Over.map h).op.map ((NatTrans.op (piOverMap (rideNat (Curve.straight (𝟙 p')) r' y a'
        (Curve.straightNat (𝟙 p') a' (r' y) hu')))).app z) =
      eqToHom (Functor.congr_obj (rideOver_straight_map φ h y hy hr hr' a a') z) ≫
        (NatTrans.op (piOverMap (rideNat (Curve.straight (𝟙 p)) r y a
          (Curve.straightNat (𝟙 p) a (r y) hu)))).app ((Over.map h).op.obj z) ≫
          eqToHom (Functor.congr_obj (piOver_map_map h y hr hr') z).symm := by
  refine Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun u ↦ Fin.ext ?_))))
  have hlen := congrArg (fun F : _ ⥤ (Over k)ᵒᵖ ↦ ((F.obj z).unop.left i).len)
    (piOver_map_map h y hr hr')
  refine Eq.trans ?_ (unop_left_val_conj
    (Functor.congr_obj (rideOver_straight_map φ h y hy hr hr' a a') z)
    ((NatTrans.op (piOverMap (rideNat (Curve.straight (𝟙 p)) r y a
      (Curve.straightNat (𝟙 p) a (r y) hu)))).app ((Over.map h).op.obj z))
    (Functor.congr_obj (piOver_map_map h y hr hr') z).symm i u
    ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) hlen)⟩ rfl).symm
  let zi : Over (k' i) := Over.mk (z.unop.hom i)
  rcases eq_or_ne i y with rfl | hi
  · let u' : Fin (((Over.map (r' i)).obj zi).left.len + 1) :=
      ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) (len_other_self r' i zi))⟩
    refine (rideNat_val_self (Curve.straight (𝟙 p')) r' i a'
      (Curve.straightNat (𝟙 p') a' (r' i) hu') zi u u' rfl).trans ?_
    exact (rideNat_val_self (Curve.straight (𝟙 p)) r i a (Curve.straightNat (𝟙 p) a (r i) hu)
      ((Over.map (h i)).obj zi) _ u' rfl).symm
  · refine (rideNat_val_of_ne (Curve.straight (𝟙 p')) r' y a'
      (Curve.straightNat (𝟙 p') a' (r' y) hu') hi zi u).trans ?_
    exact (rideNat_val_of_ne (Curve.straight (𝟙 p)) r y a (Curve.straightNat (𝟙 p) a (r y) hu) hi
      ((Over.map (h i)).obj zi) ⟨u, _⟩).symm

/-- The fold of the straight curve commutes with pushes and restrictions. -/
theorem rideFold_straight_map {k₀ k₀' : MultiSimplex m} (r : k ⟶ k₀) (r' : k' ⟶ k₀')
    (z : Over k')
    (e : ((piOver (rideFamily (Curve.straight (𝟙 p)) r y a)).obj ((Over.map h).obj z)).left =
      ((piOver (rideFamily (Curve.straight (𝟙 p')) r' y a')).obj z).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex p m).obj (op l)) e) ≫
        levelPush φ ((piOver (rideFamily (Curve.straight (𝟙 p')) r' y a')).obj z).left ≫
        rideFoldMap (Curve.straight (𝟙 p')) r' y a' z =
      rideFoldMap (Curve.straight (𝟙 p)) r y a ((Over.map h).obj z) ≫ levelPush φ z.left :=
  fold_levelPush_comm φ y e _ _
    (fun J ↦ if h : 1 ≤ J ∧ J ≤ (z.left y).len then
      some (⟨J - 1, by omega⟩ : Fin (z.left y).len) else none)
    (rideFold_straight_eq_some_iff (p := p) y a r ((Over.map h).obj z))
    (rideFold_straight_eq_some_iff (p := p') y a' r' z)

include y in
/-- The maps of cells of identities commute with pushes and restrictions. -/
theorem pushFold_id_map {k₀ k₀' : MultiSimplex m} (r : k ⟶ k₀) (r' : k' ⟶ k₀')
    {F : ∀ i, Over (k i) ⥤ Over (k₀ i)} (hF : F = fun i ↦ Over.map (r i))
    {F' : ∀ i, Over (k' i) ⥤ Over (k₀' i)} (hF' : F' = fun i ↦ Over.map (r' i)) (z : Over k')
    (e : ((piOver F).obj ((Over.map h).obj z)).left = ((piOver F').obj z).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex p m).obj (op l)) e) ≫
        levelPush φ ((piOver F').obj z).left ≫ pushFold r' (𝟙 p') hF' z =
      pushFold r (𝟙 p) hF ((Over.map h).obj z) ≫ levelPush φ z.left :=
  fold_levelPush_comm φ y e _ _
    (fun J ↦ if h : J < (z.left y).len then some (⟨J, h⟩ : Fin (z.left y).len) else none)
    (pushFold_id_eq_some_iff (p := p) y r hF ((Over.map h).obj z))
    (pushFold_id_eq_some_iff (p := p') y r' hF' z)

end Lines

variable {p p' : SegalGamma} {v v' : MultiSimplex (m + 1)} (φ : p ⟶ p') (g : v' ⟶ v) (y : Fin m)
  (hy : (v y.castSucc).len = 0) (a : v y.castSucc ⟶ ⦋0⦌) (a' : v' y.castSucc ⟶ ⦋0⦌)
  (hu : ∀ u, ((𝟙 v : v ⟶ v) y.castSucc).toOrderHom u = 0)
  (hu' : ∀ u, ((𝟙 v' : v' ⟶ v') y.castSucc).toOrderHom u = 0)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v i.castSucc).len ≤ 1) (hv' : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)

include hy in
/-- **The homotopy from the straight curve to the identity is natural.** -/
theorem straightHomotopy_natural :
    (S.moritaGamma m).map (Prod.mkHom φ g.op : (p, op v) ⟶ (p', op v')) ▷
        SSet.stdSimplex.obj ⦋1⦌ ≫ (straightHomotopy (𝟙 p') (𝟙 v') y hgood hv' a' hu').h =
      (straightHomotopy (𝟙 p) (𝟙 v) y hgood hv a hu).h ≫
        (S.moritaGamma m).map (Prod.mkHom φ g.op : (p, op v) ⟶ (p', op v')) := by
  let F := MultiSimplex.firstIndices m
  have e₀ := rideOver_straight_map φ (F.map g) y hy (F.map_id v) (F.map_id v') a a'
  have e₁ := piOver_map_map (F.map g) y (F.map_id v) (F.map_id v')
  ext d ⟨x, t⟩
  exact Subtype.ext (homotopyFamily_transport_comm (φ := φ) (ψ := φ)
    (θ₀ := rideFold (Curve.straight (𝟙 p)) (F.map (𝟙 v)) y a (Curve.isValid_straight (𝟙 p)))
    (θ₀' := rideFold (Curve.straight (𝟙 p')) (F.map (𝟙 v')) y a' (Curve.isValid_straight (𝟙 p')))
    (θ₁ := pushFoldNat (F.map (𝟙 v)) (𝟙 p)
      (F := otherFamily (F.map (𝟙 v)) y (Over.map (F.map (𝟙 v) y))) (Function.update_eq_self y _))
    (θ₁' := pushFoldNat (F.map (𝟙 v')) (𝟙 p')
      (F := otherFamily (F.map (𝟙 v')) y (Over.map (F.map (𝟙 v') y))) (Function.update_eq_self y _))
    g g e₀ e₁ ((Category.id_comp _).trans (Category.comp_id _).symm)
    (straightTransform_map φ (F.map g) y hy (F.map_id v) (F.map_id v') a a' hu hu')
    (fun z ↦ rideFold_straight_map φ (F.map g) y a a' (F.map (𝟙 v)) (F.map (𝟙 v')) z.unop
      (congrArg (fun F : _ ⥤ (Over _)ᵒᵖ ↦ (F.obj z).unop.left) e₀.symm))
    (fun z ↦ pushFold_id_map φ (F.map g) y (F.map (𝟙 v)) (F.map (𝟙 v'))
      (Function.update_eq_self y _) (Function.update_eq_self y _) z.unop
      (congrArg (fun F : _ ⥤ (Over _)ᵒᵖ ↦ (F.obj z).unop.left) e₁.symm)) _ x.1)

end Canon.Planar
