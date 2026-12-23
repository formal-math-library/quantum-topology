/-
Arrows and squares of chains of intervals.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.IntervalChains
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SquaresExtension

/-!
# Arrows of intervals

For a simplex `z` of arrows out of values of `F` the intervals of its vertices give arrows: the
interval `[l, r]` goes to the arrow from the start of `l` to the target of `r`.  The trivial
intervals give back `z`, and a separated chain of intervals is the diagonal of a square.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Interval.arrows`, with `Interval.map_arrows` and
  `Interval.diagonal_arrows`.
* `FieldTheoryResults.DefectTriple.Interval.squares`, with `Interval.squares_diag`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Interval

variable {C D : SSet.{u}} {F : C ⟶ D} {l m n : ℕ}

/-- The intervals map along monotone maps of their ends. -/
def mapFunctor (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) : Interval.{u} m ⥤ Interval.{u} n :=
  Monotone.functor (f := fun x => ⟨θ.toOrderHom x.left, θ.toOrderHom x.right,
      θ.toOrderHom.monotone x.left_le_right⟩)
    fun _ _ h => le_iff.2 ⟨θ.toOrderHom.monotone h.1, θ.toOrderHom.monotone h.2⟩

/-- The intervals map along monotone maps of their ends, on nerves. -/
abbrev mapNerve (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    nerve (Interval.{u} m) ⟶ nerve (Interval.{u} n) :=
  nerveMap (mapFunctor θ)

theorem mapNerve_comp (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) (η : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    mapNerve.{u} θ ≫ mapNerve η = mapNerve (θ ≫ η) :=
  rfl

/-- The trivial intervals. -/
def diagonal (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ nerve (Interval.{u} n) where
  app _ := ↾fun a => Monotone.functor
    (f := fun i => ⟨stdSimplex.asOrderHom a i, stdSimplex.asOrderHom a i, le_rfl⟩)
    fun _ _ h => le_iff.2 ⟨(stdSimplex.asOrderHom a).monotone h,
      (stdSimplex.asOrderHom a).monotone h⟩

/-- The left ends. -/
def lefts (n : ℕ) : nerve (Interval.{u} n) ⟶ Δ[n] where
  app _ := ↾fun x => stdSimplex.objMk ⟨fun i => (x.obj i).left,
    fun _ _ h => (le_iff.1 (x.map (homOfLE h)).le).1⟩

/-- The right ends. -/
def rights (n : ℕ) : nerve (Interval.{u} n) ⟶ Δ[n] where
  app _ := ↾fun x => stdSimplex.objMk ⟨fun i => (x.obj i).right,
    fun _ _ h => (le_iff.1 (x.map (homOfLE h)).le).2⟩

/-- The left ends at the start and the right ends at the end of the arrow. -/
def ends (n : ℕ) : nerve (Interval.{u} n) ⊗ Δ[1] ⟶ Δ[n] where
  app _ := ↾fun x => stdSimplex.objMk ⟨fun i =>
      if stdSimplex.asOrderHom x.2 i = 0 then (x.1.obj i).left else
      (x.1.obj i).right, fun i j h => by
    have hx := le_iff.1 (x.1.map (homOfLE h)).le
    have ht := (stdSimplex.asOrderHom x.2).monotone h
    dsimp
    split_ifs with hi hj hj
    · exact hx.1
    · exact (x.1.obj i).left_le_right.trans hx.2
    · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
    · exact hx.2⟩

theorem ι₀_ends : (ι₀ : nerve (Interval.{u} n) ⟶ _) ≫ ends n = lefts n := by
  refine SSet.hom_ext fun ⟨⟨j⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  show (if (0 : Fin 2) = 0 then (x.obj i).left else (x.obj i).right) = (x.obj i).left
  exact if_pos rfl

theorem diagonal_lefts : diagonal.{u} n ≫ lefts n = 𝟙 _ :=
  SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun _ => by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    rfl

/-- The arrows of the intervals of a simplex of arrows. -/
def arrows (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) : nerve (Interval.{u} n) ⟶ arrowsFrom F :=
  arrowsFrom.mk (lefts n ≫ z ≫ arrowsFrom.base F)
    (lift (ends n) (snd _ _) ≫ arrowsFrom.homotopy z) (by
      rw [comp_lift_assoc, ι₀_ends,
        show lift (lefts.{u} n) (ι₀ ≫ snd _ _) = lefts n ≫ ι₀ from
          SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,
        Category.assoc, arrowsFrom.ι₀_homotopy]
      simp only [Category.assoc])

theorem arrows_base (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) :
    arrows z ≫ arrowsFrom.base F = lefts n ≫ z ≫ arrowsFrom.base F :=
  arrowsFrom.mk_base _ _ _

/-- The arrows of intervals commute with maps of the simplices. -/
theorem map_arrows (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) :
    mapNerve θ ≫ arrows z = arrows (SSet.stdSimplex.map θ ≫ z) := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, arrows_base, arrows_base]
    rfl
  · rw [arrowsFrom.homotopy_comp, arrows, arrows, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_mk,
      arrowsFrom.homotopy_comp]
    ext d ⟨x, t⟩
    refine congrArg (fun a => (arrowsFrom.homotopy z).app d (a, t)) ?_
    obtain ⟨⟨k⟩⟩ := d
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change (if t i = 0 then θ.toOrderHom (x.obj i).left else θ.toOrderHom (x.obj i).right) =
      θ.toOrderHom (if t i = 0 then (x.obj i).left else (x.obj i).right)
    exact (apply_ite θ.toOrderHom _ _ _).symm

/-- The trivial intervals give back the simplex. -/
theorem diagonal_arrows (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) : diagonal n ≫ arrows z = z := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, arrows_base, ← Category.assoc (diagonal n), diagonal_lefts,
      Category.id_comp]
  · rw [arrowsFrom.homotopy_comp, arrows, arrowsFrom.homotopy_mk]
    refine Eq.trans ?_ (Category.id_comp _)
    rw [← Category.assoc]
    refine congrArg (· ≫ arrowsFrom.homotopy z) ?_
    refine SSet.hom_ext fun ⟨⟨j⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨a, t⟩ => ?_
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) ?_
    · show (if stdSimplex.asOrderHom t i = 0 then stdSimplex.asOrderHom a i else
          stdSimplex.asOrderHom a i) = stdSimplex.asOrderHom a i
      exact ite_self _
    · rfl

/-! ### Separated chains -/

/-- The separated chains. -/
abbrev separated (n : ℕ) : (nerve (Interval.{u} n)).Subcomplex :=
  chainsWith IsSeparated fun _ _ h hB a ha b hb => hB a (h ha) b (h hb)

/-- The left ends in the first and the right ends in the second variable of a separated chain. -/
def squareEnds {d : SimplexCategoryᵒᵖ} (x : (separated.{u} n : SSet.{u}).obj d) :
    (SSet.stdSimplex.obj d.unop ⊗ SSet.stdSimplex.obj d.unop) ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app _ := ↾fun y => stdSimplex.objMk ⟨fun i => if stdSimplex.asOrderHom y.2 i = 0 then
      (x.1.obj (stdSimplex.asOrderHom y.1.1 i)).left else
      (x.1.obj (stdSimplex.asOrderHom y.1.2 i)).right, fun i j h => by
    have ha := le_iff.1 (x.1.map (homOfLE ((stdSimplex.asOrderHom y.1.1).monotone h))).le
    have hb := le_iff.1 (x.1.map (homOfLE ((stdSimplex.asOrderHom y.1.2).monotone h))).le
    have ht := (stdSimplex.asOrderHom y.2).monotone h
    dsimp
    split_ifs with hi hj hj
    · exact ha.1
    · exact x.2 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
    · exact hb.2⟩

theorem ι₀_squareEnds {d : SimplexCategoryᵒᵖ} (x : (separated.{u} n : SSet.{u}).obj d) :
    ι₀ ≫ lift (squareEnds x) (snd _ _) =
      (fst _ _ ≫ SSet.yonedaEquiv.symm ((lefts n).app d x.1)) ≫ ι₀ := by
  refine SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun y => ?_
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) ?_
  · show (if (0 : Fin 2) = 0 then (x.1.obj (stdSimplex.asOrderHom y.1 i)).left else
      (x.1.obj (stdSimplex.asOrderHom y.2 i)).right) =
        (x.1.obj (stdSimplex.asOrderHom y.1 i)).left
    exact if_pos rfl
  · rfl

theorem ι₁_squareEnds {d : SimplexCategoryᵒᵖ} (x : (separated.{u} n : SSet.{u}).obj d) :
    ι₁ ≫ lift (squareEnds x) (snd _ _) =
      (snd _ _ ≫ SSet.yonedaEquiv.symm ((rights n).app d x.1)) ≫ ι₁ := by
  refine SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun y => ?_
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) ?_
  · show (if (1 : Fin 2) = 0 then (x.1.obj (stdSimplex.asOrderHom y.1 i)).left else
      (x.1.obj (stdSimplex.asOrderHom y.2 i)).right) =
        (x.1.obj (stdSimplex.asOrderHom y.2 i)).right
    exact if_neg (by decide)
  · rfl

/-- The squares of separated chains. -/
def squares (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) :
    (separated.{u} n : SSet.{u}) ⟶ Squares.squares F where
  app d := ↾fun x =>
    { start := SSet.yonedaEquiv.symm ((lefts n).app d x.1) ≫ z ≫ arrowsFrom.base F
      cylinder := lift (squareEnds x) (snd _ _) ≫ arrowsFrom.homotopy z
      target := SSet.yonedaEquiv.symm ((rights n).app d x.1) ≫ z ≫ arrowsFrom.π F
      ι₀_cylinder := by
        rw [← Category.assoc, ι₀_squareEnds, Category.assoc, arrowsFrom.ι₀_homotopy]
        simp only [Category.assoc]
      ι₁_cylinder := by
        rw [← Category.assoc, ι₁_squareEnds, Category.assoc, arrowsFrom.ι₁_homotopy]
        simp only [Category.assoc] }

/-- The squares of separated chains lie over their arrows. -/
theorem squares_diag (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F) :
    squares z ≫ Squares.diag F = (separated.{u} n).ι ≫ arrows z := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg SSet.yonedaEquiv (?_ : ((squares z).app d x).arrow =
    SSet.yonedaEquiv.symm x.1 ≫ arrows z)).trans ?_
  · refine arrowsFrom.hom_ext ?_ ?_
    · refine (arrowsFrom.mk_base _ _ _).trans ?_
      rw [Category.assoc, arrows_base, ← Category.assoc (SSet.yonedaEquiv.symm x.1)]
      exact congrArg (· ≫ z ≫ arrowsFrom.base F) (SSet.yonedaEquiv_symm_comp _ _).symm
    · refine (arrowsFrom.homotopy_mk _ _ _).trans ?_
      rw [arrowsFrom.homotopy_comp, arrows, arrowsFrom.homotopy_mk]
      change lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ lift (squareEnds x) (snd _ _) ≫ arrowsFrom.homotopy z = _
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ arrowsFrom.homotopy z) ?_
      refine SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun y => ?_
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) ?_
      · rfl
      · rfl
  · exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

/-- The squares of separated chains commute with maps of the simplices. -/
theorem map_squares (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (z : (Δ[n] : SSet.{u}) ⟶ arrowsFrom F)
    (g : (separated.{u} m : SSet.{u}) ⟶ separated n)
    (hg : g ≫ (separated n).ι = (separated m).ι ≫ mapNerve θ) :
    g ≫ squares z = squares (SSet.stdSimplex.map θ ≫ z) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have hx : (g.app d x).1 = (mapNerve θ).app d x.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg d) x :)
  refine Squares.Square.ext ?_ ?_ ?_
  · change SSet.yonedaEquiv.symm ((lefts n).app d (g.app d x).1) ≫ z ≫ _ =
      SSet.yonedaEquiv.symm ((lefts m).app d x.1) ≫ (_ ≫ z) ≫ _
    rw [hx, Category.assoc, ← Category.assoc (SSet.yonedaEquiv.symm _) (SSet.stdSimplex.map θ)]
    refine congrArg (· ≫ z ≫ arrowsFrom.base F) ?_
    refine SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    rfl
  · change lift (squareEnds (g.app d x)) (snd _ _) ≫ arrowsFrom.homotopy z =
      lift (squareEnds x) (snd _ _) ≫ arrowsFrom.homotopy (SSet.stdSimplex.map θ ≫ z)
    rw [arrowsFrom.homotopy_comp, ← Category.assoc]
    refine congrArg (· ≫ arrowsFrom.homotopy z) ?_
    refine SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) ?_
    rotate_left
    · rfl
    change (if stdSimplex.asOrderHom y.2 i = 0 then ((g.app d x).1.obj _).left else
        ((g.app d x).1.obj _).right) =
      θ.toOrderHom (if stdSimplex.asOrderHom y.2 i = 0 then (x.1.obj _).left else (x.1.obj _).right)
    rw [hx, apply_ite θ.toOrderHom]
    rfl
  · change SSet.yonedaEquiv.symm ((rights n).app d (g.app d x).1) ≫ z ≫ _ =
      SSet.yonedaEquiv.symm ((rights m).app d x.1) ≫ (_ ≫ z) ≫ _
    rw [hx, Category.assoc, ← Category.assoc (SSet.yonedaEquiv.symm _) (SSet.stdSimplex.map θ)]
    refine congrArg (· ≫ z ≫ arrowsFrom.π F) ?_
    refine SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    rfl

end FieldTheoryResults.DefectTriple.Interval

end
