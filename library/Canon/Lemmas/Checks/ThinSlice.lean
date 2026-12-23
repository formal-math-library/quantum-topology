import Canon.AlgebraicTopology.Quasicategory.RightFibration
import Canon.Lemmas.InfinityCat.LocalObjects.Cells
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction

/-!
# The slice over an object inside the fat slice

The simplices of the slice `SSet.vertexSlice W y` over an object `y` are the simplices of `W` of one
dimension more that end at `y`.  It is contracted onto the degenerate edge at `y`, along the edges
of `W` that its objects are.  So every family of objects of the slice is a family of edges that end
at `y`, and the slice is a simplicial subset of the fat slice.  The fat slice deforms into it, so
the inclusion is orthogonal to every map that lifts homotopies from the end `1`.

## Main definitions and results

* `Checks.ThinSlice.contraction`: the contraction of the slice.
* `Checks.ThinSlice.exists_inclusion`: the inclusion in the fat slice.
* `Checks.ThinSlice.isOrth_inclusion`: the inclusion is orthogonal.
-/

universe u

open CategoryTheory SSet SSet.vertexSlice Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat

namespace Checks.ThinSlice

variable {W : SSet.{u}} {y : W _⦋0⦌} {m n : SimplexCategory}

/-- The operator on `[m + 1]` that moves the points of `[m]` where `t` is `1` to the last point. -/
def collapseHom (t : m ⟶ ⦋1⦌) : ⦋m.len + 1⦌ ⟶ ⦋m.len + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.lastCases (Fin.last _) fun i =>
    if t.toOrderHom i = 0 then i.castSucc else Fin.last _, fun i j hij => by
    induction j using Fin.lastCases with
    | last => simpa using Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        have hij' := Fin.castSucc_le_castSucc_iff.1 hij
        simp only [Fin.lastCases_castSucc]
        split_ifs with hi hj hj
        · exact hij
        · exact Fin.le_last _
        · exact absurd (le_antisymm (hj ▸ t.toOrderHom.monotone hij') (Fin.zero_le _)) hi
        · exact le_rfl⟩

theorem collapseHom_last (t : m ⟶ ⦋1⦌) :
    (collapseHom t).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ => Fin (m.len + 2))

theorem collapseHom_castSucc (t : m ⟶ ⦋1⦌) (i : Fin (m.len + 1)) :
    (collapseHom t).toOrderHom i.castSucc =
      if t.toOrderHom i = 0 then i.castSucc else Fin.last _ :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (m.len + 2)) i

theorem coneHom_comp_collapseHom (f : n ⟶ m) (t : m ⟶ ⦋1⦌) :
    coneHom f ≫ collapseHom t = collapseHom (f ≫ t) ≫ coneHom f := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change (collapseHom t).toOrderHom (coneFun f i) = coneFun f ((collapseHom (f ≫ t)).toOrderHom i)
  induction i using Fin.lastCases with
  | last => exact (congrArg _ (coneFun_last f)).trans ((collapseHom_last t).trans
      ((congrArg _ (collapseHom_last _)).trans (coneFun_last f)).symm)
  | cast i =>
    refine (congrArg _ (coneFun_castSucc f i)).trans ((collapseHom_castSucc t _).trans ?_)
    refine Eq.trans ?_ (congrArg _ (collapseHom_castSucc (f ≫ t) i)).symm
    rw [apply_ite (coneFun f), coneFun_castSucc, coneFun_last]
    rfl

theorem collapseHom_comp {s t r : m ⟶ ⦋1⦌}
    (hr : ∀ i, r.toOrderHom i = max (t.toOrderHom i) (s.toOrderHom i)) :
    collapseHom s ≫ collapseHom t = collapseHom r := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change (collapseHom t).toOrderHom ((collapseHom s).toOrderHom i) = (collapseHom r).toOrderHom i
  induction i using Fin.lastCases with
  | last => rw [collapseHom_last, collapseHom_last, collapseHom_last]
  | cast i =>
    rw [collapseHom_castSucc, collapseHom_castSucc, hr]
    by_cases hs : s.toOrderHom i = 0
    · rw [if_pos hs, collapseHom_castSucc, hs, max_eq_left (Fin.zero_le _)]
    · rw [if_neg hs, collapseHom_last, if_neg]
      exact fun h => hs (le_antisymm ((le_max_right _ _).trans h.le) (Fin.zero_le _))

/-- The contraction of the slice over an object onto the degenerate edge at the object. -/
def contraction (y : W _⦋0⦌) : vertexSlice W y ⊗ Δ[1] ⟶ vertexSlice W y where
  app m := ↾fun p => ⟨W.map (collapseHom (stdSimplex.objEquiv p.2)).op p.1.1, by
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp, collapseHom_last]
    exact p.1.2⟩
  naturality m n f := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    change W.map _ (W.map _ p.1.1) = W.map _ (W.map _ p.1.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      coneHom_comp_collapseHom]
    rfl)

/-- The degenerate edge at an object, as an object of the slice over it. -/
def idVertex (y : W _⦋0⦌) : (vertexSlice W y) _⦋0⦌ :=
  ⟨W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y, by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ => W.map k.op y) (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply W _ y)⟩

theorem π_idVertex : (vertexSlice.π W y).app _ (idVertex y) = y := by
  change W.map _ (W.map _ y) = y
  rw [← Functor.map_comp_apply, ← op_comp]
  exact (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ => W.map k.op y) (Subsingleton.elim _ (𝟙 _))).trans
    (Functor.map_id_apply W _ y)

theorem const_idVertex_app (m : SimplexCategoryᵒᵖ) {Z : SSet.{u}} (z : Z.obj m) :
    ((SSet.const (idVertex y) : Z ⟶ vertexSlice W y).app m z).1 =
      W.map (SimplexCategory.const _ ⦋0⦌ 0).op y := by
  change W.map _ (W.map _ y) = _
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun k => W.map (Quiver.Hom.op k) y)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

theorem ι₀_contraction : ι₀ ≫ contraction y = 𝟙 _ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
  change W.map (collapseHom _).op w.1 = w.1
  refine (congrArg (fun k => W.map (Quiver.Hom.op k) w.1) ?_).trans (Functor.map_id_apply W _ _)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  induction i using Fin.lastCases with
  | last => exact collapseHom_last _
  | cast i => exact (collapseHom_castSucc _ i).trans (if_pos rfl)

theorem ι₁_contraction : ι₁ ≫ contraction y = SSet.const (idVertex y) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
  refine Eq.trans ?_ (const_idVertex_app m w).symm
  change W.map (collapseHom _).op w.1 = _
  conv_rhs => rw [← w.2, ← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun k => W.map (Quiver.Hom.op k) w.1)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
  induction i using Fin.lastCases with
  | last => exact collapseHom_last _
  | cast i => exact (collapseHom_castSucc _ i).trans (if_neg (show ¬(1 : Fin 2) = 0 by decide))

/-- The contraction is stationary at the degenerate edge. -/
theorem whiskerRight_const_contraction (Z : SSet.{u}) :
    (SSet.const (idVertex y) : Z ⟶ _) ▷ Δ[1] ≫ contraction y = SSet.const (idVertex y) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
  refine Eq.trans ?_ (const_idVertex_app m t).symm
  change W.map _ ((SSet.const (idVertex y) : Z ⟶ vertexSlice W y).app m t.1).1 = _
  rw [const_idVertex_app, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun k => W.map (Quiver.Hom.op k) y)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- At an object of the slice the contraction runs along the edge that the object is. -/
theorem whiskerRight_contraction (s : (vertexSlice W y) _⦋0⦌) :
    SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ contraction y ≫ vertexSlice.π W y =
      snd _ _ ≫ SSet.yonedaEquiv.symm s.1 := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_
  change W.map _ (W.map _ (W.map _ s.1)) = W.map (stdSimplex.objEquiv p.2).op s.1
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  refine congrArg (fun k => W.map (Quiver.Hom.op k) s.1)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
  change coneFun _ ((collapseHom (stdSimplex.objEquiv p.2)).toOrderHom i.castSucc) = _
  rw [collapseHom_castSucc]
  split_ifs with h
  · rw [coneFun_castSucc, h]
    exact congrArg Fin.castSucc (Subsingleton.elim (α := Fin 1) _ 0)
  · rw [coneFun_last]
    exact (Fin.eq_one_of_ne_zero _ h).symm

/-- The operator `[n + 1] ⟶ [1]` that is `1` at the last point only. -/
def atLast (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun i : Fin (n + 2) => if i = Fin.last _ then 1 else 0, fun i j hij => by
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact absurd (Fin.last_le_iff.1 (hi ▸ hij)) hj
    · exact Fin.zero_le _
    · exact le_rfl⟩

/-- A simplex of the slice is recovered from the contraction. -/
theorem π_contraction {n : ℕ} (w : (vertexSlice W y) _⦋n⦌) :
    (contraction y ≫ vertexSlice.π W y).app (op ⦋n + 1⦌)
      ((vertexSlice W y).σ (Fin.last n) w, stdSimplex.objEquiv.symm (atLast n)) = w.1 := by
  change W.map _ (W.map (collapseHom (atLast n)).op
    (W.map (coneHom (SimplexCategory.σ _)).op w.1)) = w.1
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  refine (congrArg (fun k => W.map (Quiver.Hom.op k) w.1) ?_).trans (Functor.map_id_apply W _ _)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change coneFun _ ((collapseHom (atLast n)).toOrderHom i.castSucc) = i
  rw [collapseHom_castSucc]
  change coneFun _ (if (if i = Fin.last _ then (1 : Fin 2) else 0) = 0 then _ else _) = i
  induction i using Fin.lastCases with
  | last =>
    rw [if_pos rfl, if_neg (by decide)]
    exact coneFun_last _
  | cast i =>
    rw [if_neg (Fin.castSucc_lt_last i).ne, if_pos rfl]
    refine (coneFun_castSucc _ _).trans (congrArg Fin.castSucc ?_)
    exact Fin.predAbove_last_castSucc

/-- The slice over an object is a simplicial subset of the fat slice, over the base: a simplex of
the slice is the family of edges along which the contraction moves it. -/
theorem exists_inclusion (y : W _⦋0⦌) :
    ∃ φ : vertexSlice W y ⟶ altSliceOver (SSet.yonedaEquiv.symm y),
      φ ▷ Δ[1] ≫ altSliceOver.cocone y = contraction y ≫ vertexSlice.π W y ∧
        φ ≫ altSliceOver.forget _ = vertexSlice.π W y ∧ Mono φ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_lift_of_cocone (z := y) (vertexSlice.π W y)
    (contraction y ≫ vertexSlice.π W y) (by rw [← Category.assoc, ι₀_contraction, Category.id_comp])
    (by rw [← Category.assoc, ι₁_contraction, const_comp, π_idVertex])
  refine ⟨φ, hφ, hφ', ?_⟩
  have : ∀ m, Mono (φ.app m) := fun ⟨⟨n⟩⟩ => (mono_iff_injective _).2 fun a b hab => Subtype.ext (by
    rw [← π_contraction a, ← π_contraction b, ← hφ]
    refine congrArg (fun v => (altSliceOver.cocone y).app (op ⦋n + 1⦌)
      (v, stdSimplex.objEquiv.symm (atLast n))) ?_
    exact (NatTrans.naturality_apply φ _ a).trans ((congrArg _ hab).trans
      (NatTrans.naturality_apply φ _ b).symm))
  exact NatTrans.mono_of_mono_app _

/-- The inclusion of the slice over an object in the fat slice is orthogonal to every map that lifts
homotopies from the end `1`: the contraction of the fat slice keeps the slice and ends in it. -/
theorem isOrth_inclusion {φ : vertexSlice W y ⟶ altSliceOver (SSet.yonedaEquiv.symm y)} [Mono φ]
    (hφ : φ ▷ Δ[1] ≫ altSliceOver.cocone y = contraction y ≫ vertexSlice.π W y)
    {R B : SSet.{u}} {π : R ⟶ B} (hπ : LiftsHomotopiesFromOne π)
    (p : altSliceOver (SSet.yonedaEquiv.symm y : Δ[0] ⟶ W) ⟶ B) : IsOrth π p φ := by
  let K := altSliceOver (SSet.yonedaEquiv.symm y : Δ[0] ⟶ W)
  let m (Z : SSet.{u}) : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z ⊗ Δ[1] := lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ altSliceOver.intervalJoin)
  have hm₀ : (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ m K = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _)
  have hm₁ : (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ m K = fst K Δ[1] ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.le_last _)
  have hm₁' : ι₁ ≫ m K = fst K Δ[1] ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
  obtain ⟨Φ, hΦ, -⟩ := exists_lift_of_cocone (z := y) (ι₀ ≫ m K ≫ altSliceOver.cocone y)
    (m K ≫ altSliceOver.cocone y) rfl
    (by rw [← Category.assoc, hm₁', Category.assoc, altSliceOver.ι₁_cocone, comp_const])
  have h₀ : ι₀ ≫ Φ = 𝟙 K := altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, hΦ, reassoc_of% hm₀, id_whiskerRight, Category.id_comp])
  have h₁ : ι₁ ≫ Φ = SSet.const (idVertex y) ≫ φ := altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, hΦ, reassoc_of% hm₁, altSliceOver.ι₁_cocone, comp_const,
      comp_whiskerRight_assoc, hφ, reassoc_of% whiskerRight_const_contraction, const_comp,
      π_idVertex])
  have hc : contraction y ▷ Δ[1] ≫ contraction y = m _ ≫ contraction y := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
    change W.map _ (W.map _ p.1.1.1) = W.map _ p.1.1.1
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun k => W.map (Quiver.Hom.op k) p.1.1.1) (collapseHom_comp fun i => rfl)
  have hV : φ ▷ Δ[1] ≫ Φ = contraction y ≫ φ := altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, hΦ, comp_whiskerRight_assoc, hφ, reassoc_of% hc, ← hφ]
    rfl)
  have h : IsOrth π p (Subcomplex.range φ).ι := hπ.isOrth_of_deformation _ p Φ h₀
    (by
      rintro d _ t ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun f => f.app d (x, t)) hV).symm⟩)
    fun d x => ⟨_, (congrArg (fun f => f.app d x) h₁).symm⟩
  exact (Subcomplex.toRange_ι φ) ▸ h.iso_comp (asIso (Subcomplex.toRange φ))

end Checks.ThinSlice
