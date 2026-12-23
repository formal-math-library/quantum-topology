import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Shift

/-!
# The path object is contractible and splits in each degree

When the value of a Γ-space at `⟨0⟩` is a point, the contraction joins the identity of the diagonal
of the path object to the constant map at the base point. When it is grouplike special, each
degree of the path object is the product of the one of the bar construction and of `G⟨1⟩`,
through the projection and any vertex: a vertex adds to the last coordinate the sum of the
coordinates after it.

## Main definitions

* `CobordismProgram.Segal.barBase`, `CobordismProgram.Segal.pathBase`: the base points.

## Main results

* `CobordismProgram.Segal.ι₀_contraction`, `CobordismProgram.Segal.ι₁_contraction`: the ends.
* `CobordismProgram.Segal.isWeakEquivalence_toPoint_pathObject`
* `CobordismProgram.Segal.IsGrouplikeSpecial.isWeakEquivalence_lift_proj`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.SegalGamma

noncomputable section

namespace CobordismProgram.Segal

variable {G : SegalGamma ⥤ SSet.{0}}

/-- The base point of the bar construction in a degree. -/
def barPoint (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) (a k : SimplexCategoryᵒᵖ) :
    ((bar G).obj a).obj k :=
  ((bar G).map (SimplexCategory.isTerminalZero.from a.unop).op).app k
    ((G.obj ((0 : ℕ) : SegalGamma)).map (SimplexCategory.isTerminalZero.from k.unop).op z₀)

/-- Base points are preserved. -/
theorem bar_map_barPoint (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (k : SimplexCategoryᵒᵖ) :
    ((bar G).map f).app k (barPoint z₀ a k) = barPoint z₀ b k :=
  bar_map_comp (G := G) (a := op ⦋0⦌)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) _

/-- Base points are natural in the degree. -/
theorem map_barPoint (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) (a : SimplexCategoryᵒᵖ)
    {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    ((bar G).obj a).map θ (barPoint z₀ a k) = barPoint z₀ a l := by
  have e : (SimplexCategory.isTerminalZero.from k.unop).op ≫ θ =
      (SimplexCategory.isTerminalZero.from l.unop).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine (NatTrans.naturality_apply _ θ _).symm.trans (congrArg _ ?_)
  exact (ConcreteCategory.congr_hom ((G.obj ((0 : ℕ) : SegalGamma)).map_comp _ θ) z₀).symm.trans
    (congrArg (fun g => (G.obj ((0 : ℕ) : SegalGamma)).map g z₀) e)

/-- The base point of the diagonal of the bar construction. -/
def barBase (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) :
    Δ[0] ⟶ Bisimplicial.diag.obj (bar G) where
  app k := ↾fun _ => barPoint z₀ k k
  naturality k l θ := by
    ext t
    exact ((congrArg _ (bar_map_barPoint z₀ θ k)).trans (map_barPoint z₀ l θ)).symm

/-- The base point of the diagonal of the path object. -/
def pathBase (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) :
    Δ[0] ⟶ Bisimplicial.diag.obj (pathObject G) where
  app k := ↾fun _ => barPoint z₀ (shift.op.obj k) k
  naturality k l θ := by
    ext t
    exact ((congrArg _ (bar_map_barPoint z₀ (shift.op.map θ) k)).trans
      (map_barPoint z₀ (shift.op.obj l) θ)).symm

/-- The base point of the path object lies over the base point. -/
theorem pathBase_proj (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) :
    pathBase z₀ ≫ Bisimplicial.diag.map (proj G) = barBase z₀ := by
  ext k t
  exact bar_map_barPoint z₀ _ k

/-- Where the interval is at `0` nothing is pushed. -/
theorem pushLast_eq_id {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (h : ∀ i, SSet.stdSimplex.asOrderHom e i = 0) : pushLast e = 𝟙 _ :=
  shift_hom_ext (fun i => (pushLast_castSucc e i).trans (if_pos (h i))) (pushLast_last e)

/-- Where the interval is at `1` everything is pushed to the last vertex. -/
theorem pushLast_eq_const {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (h : ∀ i, SSet.stdSimplex.asOrderHom e i ≠ 0) :
    pushLast e = SimplexCategory.isTerminalZero.from _ ≫
      SimplexCategory.const ⦋0⦌ (SimplexCategory.mk (k.unop.len + 1)) (Fin.last _) :=
  shift_hom_ext (fun i => (pushLast_castSucc e i).trans (if_neg (h i))) (pushLast_last e)

/-- The contraction starts at the identity. -/
theorem ι₀_contraction : SSet.ι₀ ≫ contraction G = 𝟙 _ := by
  ext k z
  change ((bar G).map (pushLast ((SSet.ι₀.app k z).2)).op).app k z = z
  rw [pushLast_eq_id _ fun i => rfl]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((bar G).map_id _) k) z

variable (hG : ∀ k, Subsingleton ((G.obj ((0 : ℕ) : SegalGamma)).obj k))
  (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌)

include hG in
/-- The contraction ends at the base point. -/
theorem ι₁_contraction :
    SSet.ι₁ ≫ contraction G = SSet.stdSimplex.isTerminalObj₀.from _ ≫ pathBase z₀ := by
  ext k z
  change ((bar G).map (pushLast ((SSet.ι₁.app k z).2)).op).app k z =
    barPoint z₀ (op (shift.obj k.unop)) k
  rw [pushLast_eq_const ((SSet.ι₁.app k z).2) fun i => show (1 : Fin 2) ≠ 0 by decide]
  exact (bar_map_comp (G := G) rfl z).symm.trans
    (congrArg (((bar G).map (SimplexCategory.isTerminalZero.from _).op).app k)
      (@Subsingleton.elim _ (hG k) _ _))

include hG z₀ in
/-- The diagonal of the path object is contractible. -/
theorem isWeakEquivalence_toPoint_pathObject :
    IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (Bisimplicial.diag.obj (pathObject G))) :=
  isWeakEquivalence_of_homotopyInverse _ (pathBase z₀)
    (HomotopyClass.mk_eq_of_homotopy
      { h := contraction G
        h₀ := ι₀_contraction
        h₁ := ι₁_contraction hG z₀
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
    (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-! ### The splitting of a degree -/

/-- The projection of a degree forgets the last coordinate. -/
theorem ofSimplex_map_forgetLast (a : ℕ) :
    SegalGamma.ofSimplex.map (forgetLast.app ⦋a⦌).op = dropLast a := by
  refine SegalGamma.hom_ext (m := a + 1) (m' := a) fun j => ?_
  change cutIndex (n := a) (m := a + 1) (forgetLast.app ⦋a⦌).toOrderHom j =
    (dropLast a).hom.toFun j
  induction j using Fin.cases with
  | zero => exact cutIndex_zero _
  | succ i =>
    refine (cutIndex_eq _ _ (i.succ : ℕ) (by omega) fun l => ?_).trans ?_
    · exact Fin.lt_def
    · induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (Fin.snoc_last (α := fun _ => Fin (a + 1)) (p := Fin.succ) (x := 0)).symm
        exact Fin.ext (by simp)
      | cast i =>
        refine Eq.trans ?_
          (Fin.snoc_castSucc (α := fun _ => Fin (a + 1)) (p := Fin.succ) (x := 0) (i := i)).symm
        exact Fin.ext (by simp [Nat.mod_eq_of_lt])

/-- The pair of the sum of the coordinates after the vertex `v` and the last coordinate. -/
def sumsAfter (a : ℕ) (v : Fin (a + 1)) : @Quiver.Hom SegalGamma _ (a + 1 : ℕ) (2 : ℕ) :=
  ofFun (Fin.snoc (α := fun _ => Fin 3) (fun i => if (v : ℕ) ≤ i then 1 else 0) 2)

/-- The base point is not a coordinate, and is kept. -/
theorem sumsAfter_zero (a : ℕ) (v : Fin (a + 1)) : (sumsAfter a v).hom.toFun 0 = 0 :=
  rfl

/-- The coordinate of the edge from the vertex `i` to the next one enters the sum exactly when the
edge lies after the vertex `v`, that is when `v ≤ i`. -/
theorem sumsAfter_castSucc (a : ℕ) (v : Fin (a + 1)) (i : Fin a) :
    (sumsAfter a v).hom.toFun i.castSucc.succ = if v ≤ i.castSucc then 1 else 0 :=
  Fin.snoc_castSucc (α := fun _ => Fin 3) (p := fun i : Fin a => if (v : ℕ) ≤ i then 1 else 0)
    (x := 2) (i := i)

/-- The last coordinate stays apart from the sum. -/
theorem sumsAfter_last (a : ℕ) (v : Fin (a + 1)) :
    (sumsAfter a v).hom.toFun (Fin.last a).succ = 2 :=
  Fin.snoc_last (α := fun _ => Fin 3) (p := fun i : Fin a => if (v : ℕ) ≤ i then 1 else 0) (x := 2)

/-- A vertex adds up the coordinates after it. -/
theorem ofSimplex_map_shift_const (a : ℕ) (v : Fin (a + 1)) :
    SegalGamma.ofSimplex.map (shift.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)).op =
      sumsAfter a v ≫ TensorCat.foldMorphism := by
  refine SegalGamma.hom_ext (m := a + 1) (m' := 1) fun j => ?_
  change cutIndex (n := 1) (m := a + 1) (shiftHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)).toOrderHom j =
    TensorCat.foldMorphism.hom.toFun ((sumsAfter a v).hom.toFun j)
  induction j using Fin.cases with
  | zero => exact cutIndex_zero _
  | succ i =>
    refine (cutIndex_eq _ _ (if (v : ℕ) ≤ i then 1 else 0) (by split_ifs <;> omega)
      fun l => ?_).trans ?_
    · have hl : l = (0 : Fin 1).castSucc ∨ l = Fin.last 1 := by
        revert l; decide
      rcases hl with rfl | rfl
      · change (shiftHom _).toOrderHom (Fin.castSucc 0) < i.succ ↔ _
        rw [shiftHom_castSucc]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        change (v : ℕ) < (i : ℕ) + 1 ↔ (0 : ℕ) < _
        split_ifs <;> omega
      · change (shiftHom _).toOrderHom (Fin.last 1) < i.succ ↔ _
        rw [shiftHom_last]
        simp only [Fin.lt_def, Fin.val_last, Fin.val_succ]
        have := i.isLt
        change a + 1 < (i : ℕ) + 1 ↔ (1 : ℕ) < _
        split_ifs <;> omega
    · induction i using Fin.lastCases with
      | last =>
        rw [sumsAfter_last, if_pos (show (v : ℕ) ≤ ((Fin.last a : Fin (a + 1)) : ℕ) by
          simp [Fin.is_le])]
        rfl
      | cast i =>
        rw [sumsAfter_castSucc]
        simp only [Fin.le_def, Fin.val_castSucc]
        split_ifs <;> rfl

/-- **Each degree of the path object splits** as the one of the bar construction times `G⟨1⟩`,
through the projection and any vertex. -/
theorem IsGrouplikeSpecial.isWeakEquivalence_lift_proj (hG : IsGrouplikeSpecial G)
    {a : SimplexCategoryᵒᵖ} (θ : a ⟶ op ⦋0⦌) :
    IsWeakEquivalence (lift ((proj G).app a) ((pathObject G).map θ)) := by
  obtain ⟨a⟩ := a
  induction a using SimplexCategory.rec with | _ a
  obtain ⟨v, hv⟩ : ∃ v, θ.unop = SimplexCategory.const ⦋0⦌ ⦋a⦌ v :=
    ⟨_, SimplexCategory.eq_const_of_zero θ.unop⟩
  have : ∀ m, SSet.KanComplex ((G ⋙ kanReplacement).obj m) := fun m =>
    kanComplex_kanReplacement_obj _
  let F := G ⋙ kanReplacement
  let c : @Quiver.Hom SegalGamma _ a (1 : ℕ) := ofFun fun i => if (v : ℕ) ≤ i then 1 else 0
  let t : Fin (a + 1) → Fin 3 :=
    Fin.snoc (α := fun _ => Fin 3) (fun i => if (v : ℕ) ≤ i then 1 else 0) 2
  have e₀ : sumsAfter a v ≫ segalMorphism 2 0 = dropLast a ≫ c := by
    refine SegalGamma.hom_ext (m := a + 1) (m' := 1) fun j => ?_
    induction j using Fin.cases with
    | zero => rfl
    | succ i =>
      change (segalMorphism 2 0).hom.toFun (t i) =
        c.hom.toFun (Fin.snoc (α := fun _ => Fin (a + 1)) Fin.succ 0 i)
      induction i using Fin.lastCases with
      | last =>
        simp only [t, Fin.snoc_last]
        rfl
      | cast i =>
        simp only [t, Fin.snoc_castSucc]
        change (segalMorphism 2 0).hom.toFun _ = if (v : ℕ) ≤ i then (1 : Fin 2) else 0
        split_ifs <;> rfl
  have e₁ : sumsAfter a v ≫ segalMorphism 2 1 = segalMorphism (a + 1) (Fin.last a) := by
    refine SegalGamma.hom_ext (m := a + 1) (m' := 1) fun j => ?_
    induction j using Fin.cases with
    | zero => rfl
    | succ i =>
      change (segalMorphism 2 1).hom.toFun (t i) =
        if (i.succ : ℕ) = (Fin.last a).succ.val then (1 : Fin 2) else 0
      induction i using Fin.lastCases with
      | last =>
        simp only [t, Fin.snoc_last]
        exact (if_pos trivial).symm
      | cast i =>
        simp only [t, Fin.snoc_castSucc]
        rw [if_neg (show ¬ (i.castSucc.succ : ℕ) = (Fin.last a).succ.val by
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)]
        split_ifs <;> rfl
  have h := hG.kanModel.isWeakEquivalence_lift_fold (F.map (dropLast a))
    (F.map (segalMorphism (a + 1) (Fin.last a))) (F.map c) (F.map (sumsAfter a v))
    (isWeakEquivalence_split hG.kanModel.segal a) (by rw [← F.map_comp, e₀, F.map_comp])
    (by rw [← F.map_comp, e₁])
  rw [← F.map_comp] at h
  have hθ : (shift.op.map θ) = (shift.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)).op :=
    congrArg (fun g => (shift.map g).op) hv
  let η := toKanModel G
  have hη : ∀ m, IsWeakEquivalence (η.app m) := fun m =>
    isWeakEquivalence_kanReplacementUnit_app _
  have hηη : IsWeakEquivalence (η.app (a : ℕ) ⊗ₘ η.app (1 : ℕ)) := by
    rw [tensorHom_def]
    exact ((hη _).tensor_right _).comp ((hη _).tensor_left _)
  refine hηη.of_comp_right ?_
  refine Eq.mpr (congrArg IsWeakEquivalence ?_) ((hη ((a + 1 : ℕ) : SegalGamma)).comp h)
  refine (lift_map _ _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
  change lift (G.map (SegalGamma.ofSimplex.map (forgetLast.app ⦋a⦌).op) ≫ η.app _)
    (G.map (SegalGamma.ofSimplex.map (shift.op.map θ)) ≫ η.app _) = _
  rw [hθ, ofSimplex_map_forgetLast, ofSimplex_map_shift_const]
  exact congrArg₂ (fun f g => lift f g) (η.naturality _) (η.naturality _)

end CobordismProgram.Segal
