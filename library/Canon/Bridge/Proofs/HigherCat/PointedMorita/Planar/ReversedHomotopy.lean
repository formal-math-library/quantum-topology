import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ThinRow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveHomotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Faces

/-!
# The reversed curve is the reversal

At indices which vanish in a direction the map of the reversed curve in that direction is
homotopic to the reversal of the direction: the reversed line is the reversed simplex between two
further end points, and the reversed simplex includes into it, every cell onto a single cell.

## Main definitions and results

* `Canon.Planar.Curve.reversed_afterValue`, `Canon.Planar.Curve.reversedNat`
* `Canon.Planar.reversedPlace`, `Canon.Planar.reversedHomotopy`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

namespace Curve

variable {p p' : SegalGamma} {l l' : SimplexCategory}

theorem reversed_card (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) : (reversed φ).card ξ = l.len + 1 :=
  (Fintype.card_congr
    { toFun := fun x ↦ x.vtx
      invFun := fun i ↦ (⟨(0 : Fin 1), i, Subsingleton.elim (α := Fin 1) _ _⟩ :
        (reversed φ).Point ξ)
      left_inv := fun _ ↦ Point.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin _)

/-- The lifts of the reversed curve come from the top. -/
theorem reversed_enum (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) (i : Fin ((reversed φ).card ξ)) :
    (((reversed φ).enum ξ i).vtx : ℕ) = l.len - i := by
  let e : Fin ((reversed φ).card ξ) ≃o Fin (l.len + 1) :=
    ((reversed φ).enum ξ).trans
      { toFun := fun x ↦ x.vtx.rev
        invFun := fun i ↦ ⟨(0 : Fin 1), i.rev, Subsingleton.elim (α := Fin 1) _ _⟩
        left_inv := fun _ ↦ Point.ext (Subsingleton.elim (α := Fin 1) _ _) (Fin.rev_rev _)
        right_inv := fun _ ↦ Fin.rev_rev _
        map_rel_iff' := fun {x y} ↦ by
          rw [Point.le_iff]
          show x.vtx.rev ≤ y.vtx.rev ↔ _
          have e : x.idx = y.idx := Subsingleton.elim (α := Fin 1) _ _
          simp [reversed, e] }
  have h : (((reversed φ).enum ξ i).vtx.rev : ℕ) = i := Fin.coe_orderIso_apply e i
  have := ((reversed φ).enum ξ i).vtx.isLt
  simp only [Fin.val_rev] at h
  omega

/-- The cells of the reversed line, from the top. -/
theorem reversed_afterValue (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) (J : ℕ) (c : Fin p.card) :
    (reversed φ).afterValue ξ J c =
      if h : 1 ≤ J ∧ J ≤ l.len then (φ.toFun c).map fun d ↦ (d, ⟨l.len - J, by omega⟩)
      else none := by
  unfold afterValue
  by_cases h : 1 ≤ J ∧ J ≤ (reversed φ).card ξ
  · have hv := reversed_enum φ ξ ⟨J - 1, by omega⟩
    simp only [dif_pos h]
    show (cellBelow l (((reversed φ).enum ξ ⟨J - 1, by omega⟩).vtx : ℕ)).bind _ = _
    rw [hv, cellBelow]
    rw [reversed_card] at h
    by_cases h' : 1 ≤ J ∧ J ≤ l.len
    · rw [dif_pos (show 1 ≤ l.len - (J - 1) ∧ l.len - (J - 1) ≤ l.len by omega), dif_pos h']
      exact congrArg (fun t ↦ (φ.toFun c).map fun d ↦ (d, t))
        (Fin.ext (show l.len - (J - 1) - 1 = l.len - J by omega))
    · rw [dif_neg (show ¬(1 ≤ l.len - (J - 1) ∧ l.len - (J - 1) ≤ l.len) by omega), dif_neg h']
      rfl
  · rw [reversed_card] at h
    rw [dif_neg (by rw [reversed_card]; exact h), dif_neg (by omega)]

/-- The inclusion of the reversed simplex into its reversed line. -/
def reversedIncl (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) : l ⟶ (reversed φ).lineObj ξ :=
  SimplexCategory.Hom.mk
    { toFun := fun u ↦ ⟨(u : ℕ) + 1, by
        show (u : ℕ) + 1 < (reversed φ).card ξ + 1 + 1
        rw [reversed_card]
        omega⟩
      monotone' := fun _ _ h ↦ Fin.le_def.2 (Nat.succ_le_succ (Fin.le_def.1 h)) }

theorem reversedIncl_naturality (φ : p ⟶ p') {ξ' : l' ⟶ ⦋0⦌} {ξ : l ⟶ ⦋0⦌} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ') :
    reversedIncl φ ξ' ≫ (reversed φ).lineMap f hf =
      SimplexCategory.rev.map f ≫ reversedIncl φ ξ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦ Fin.ext ?_))
  show (reversed φ).linePos f hf ((u : ℕ) + 1) =
    ((SimplexCategory.rev.map f).toOrderHom u : ℕ) + 1
  have hu : 1 ≤ (u : ℕ) + 1 ∧ (u : ℕ) + 1 ≤ (reversed φ).card ξ' := by
    rw [reversed_card]; omega
  unfold linePos
  rw [dif_pos hu, MultiSimplex.rev_map_val]
  refine congrArg (· + 1) ?_
  let w := ((reversed φ).enum ξ' ⟨(u : ℕ) + 1 - 1, by omega⟩).vtx
  have hw : w = u.rev := Fin.ext (by
    refine (reversed_enum φ ξ' _).trans ?_
    simp only [Fin.val_rev, Nat.add_sub_cancel]
    omega)
  let i := ((reversed φ).enum ξ).symm (Point.map f hf
    ((reversed φ).enum ξ' ⟨(u : ℕ) + 1 - 1, by omega⟩))
  have h₁ : (((reversed φ).enum ξ i).vtx : ℕ) = f.toOrderHom w := by
    simp only [i, OrderIso.apply_symm_apply]
    rfl
  rw [reversed_enum, hw] at h₁
  have hi : (i : ℕ) < l.len + 1 := lt_of_lt_of_eq i.isLt (reversed_card φ ξ)
  have := (f.toOrderHom u.rev).isLt
  show (i : ℕ) = l.len - (f.toOrderHom u.rev : ℕ)
  omega

/-- The inclusions into the reversed lines over a vertex. -/
def reversedNat (φ : p ⟶ p') {K : SimplexCategory} (hK : K.len = 0) (a : K ⟶ ⦋0⦌) :
    (Over.post (X := K) SimplexCategory.rev : Over K ⥤ Over K) ⟶
      ((reversed φ).lineFunctor a : Over K ⥤ Over K) where
  app g := Over.homMk (reversedIncl φ (g.hom ≫ a))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦
      (Fin.subsingleton_iff_le_one.2 (show K.len + 1 ≤ 1 by omega)).elim _ _)))
  naturality g g' f := Over.OverMorphism.ext
    (reversedIncl_naturality φ f.left (by rw [← Category.assoc, Over.w f])).symm

/-- The reversed line covers a cell exactly by the cell seen from the top. -/
theorem exists_covers_reversedIncl_iff {K : SimplexCategory} (hK : K.len = 0) (φ : p ⟶ p')
    (a : K ⟶ ⦋0⦌) (z : Over K) (c : Fin p.card)
    (J : Fin ((reversed φ).lineObj (z.hom ≫ a)).len) (w : Fin p'.card × Fin z.left.len) :
    (∃ i : Fin ((Over.post (X := K) SimplexCategory.rev).obj z).left.len,
        SegalGamma.Covers ((reversedNat φ hK a).app z).left i J ∧
          (if h : (i : ℕ) < z.left.len then
            (φ.toFun c).map fun d ↦ (d, (⟨i, h⟩ : Fin z.left.len).rev) else none) = some w) ↔
      (reversed φ).afterValue (z.hom ≫ a) J c = some w := by
  rw [reversed_afterValue]
  constructor
  · rintro ⟨i, ⟨h₁, h₂⟩, hi⟩
    have e₁ : (((reversedNat φ hK a).app z).left.toOrderHom i.castSucc : ℕ) = (i : ℕ) + 1 := rfl
    have e₂ : (((reversedNat φ hK a).app z).left.toOrderHom i.succ : ℕ) = (i : ℕ) + 1 + 1 := rfl
    have hlt : (i : ℕ) < z.left.len := i.isLt
    rw [dif_pos hlt] at hi
    rw [dif_pos ⟨by omega, by omega⟩, ← hi]
    refine congrArg (fun t ↦ (φ.toFun c).map fun d ↦ (d, t)) (Fin.ext ?_)
    simp only [Fin.val_rev]
    omega
  · intro h
    split_ifs at h with hJ
    refine ⟨⟨(J : ℕ) - 1, show _ < z.left.len by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · show (J : ℕ) - 1 + 1 ≤ J
      omega
    · show (J : ℕ) < (J : ℕ) - 1 + 1 + 1
      omega
    · rw [dif_pos (show (J : ℕ) - 1 < z.left.len by omega), ← h]
      refine congrArg (fun t ↦ (φ.toFun c).map fun d ↦ (d, t)) (Fin.ext ?_)
      simp only [Fin.val_rev]
      omega

end Curve

variable {m : ℕ} {p : SegalGamma}

/-- Maps into a multi-simplex are equal when their lengths and values are. -/
theorem over_ext_values {k₀ : MultiSimplex m} {X X' : Over k₀} (hl : ∀ i, (X.left i).len = (X'.left i).len)
    (hh : ∀ i (x : Fin ((X.left i).len + 1)) (x' : Fin ((X'.left i).len + 1)), (x : ℕ) = x' →
      ((X.hom i).toOrderHom x : ℕ) = (X'.hom i).toOrderHom x') : X = X' := by
  obtain ⟨L, ⟨⟨⟩⟩, h⟩ := X
  obtain ⟨L', ⟨⟨⟩⟩, h'⟩ := X'
  obtain rfl : L = L' := funext fun i ↦ SimplexCategory.ext (hl i)
  obtain rfl : h = h' := MultiSimplex.hom_ext_values fun i x ↦ hh i x x rfl
  rfl

/-- Maps over a multi-simplex between equal objects are equal when their values are. -/
theorem op_over_heq {k₀ : MultiSimplex m} {X Y X' Y' : (Over k₀)ᵒᵖ} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : ∀ i (x : Fin ((Y.unop.left i).len + 1)) (x' : Fin ((Y'.unop.left i).len + 1)),
      (x : ℕ) = x' →
      ((f.unop.left i).toOrderHom x : ℕ) = (g.unop.left i).toOrderHom x') : f ≍ g := by
  subst hX hY
  exact heq_of_eq
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext (MultiSimplex.hom_ext_values fun i x ↦ h i x x rfl)))

section Fold

variable (y : Fin m)

/-- The choice of the direction `y` alone among the first `m`. -/
def reversedPlace : Fin (m + 1) → Bool := fun i ↦ decide (i = y.castSucc)

theorem reversedPlace_last : reversedPlace y (Fin.last m) = false :=
  decide_eq_false (Fin.castSucc_lt_last y).ne'

theorem reversedPlace_castSucc_self : (reversedPlace y ∘ Fin.castSucc) y = true :=
  decide_eq_true rfl

theorem reversedPlace_castSucc_of_ne {i : Fin m} (h : i ≠ y) :
    ¬(reversedPlace y ∘ Fin.castSucc) i = true := fun e ↦
  h (Fin.castSucc_injective m (of_decide_eq_true e))

variable {k : MultiSimplex m} (r : k ⟶ k) (hr : r = 𝟙 k)

include hr in
/-- Reversing in the direction `y`, the others riding, is reversal of that direction. -/
theorem piOver_otherFamily_rev :
    (piOver (otherFamily r y (Over.post (X := k y) SimplexCategory.rev))).op =
      (MultiSimplex.revOver (reversedPlace y ∘ Fin.castSucc) k).op := by
  subst hr
  have hobj : ∀ g : (Over k)ᵒᵖ,
      (piOver (otherFamily (𝟙 k) y (Over.post (X := k y) SimplexCategory.rev))).op.obj g =
        (MultiSimplex.revOver (reversedPlace y ∘ Fin.castSucc) k).op.obj g := fun g ↦
    congrArg op (over_ext_values (fun i ↦ by
      rcases eq_or_ne i y with rfl | hi
      · exact len_other_self (𝟙 k) i _
      · exact len_other_of_ne (𝟙 k) y hi _) fun i x x' hx ↦ by
      rcases eq_or_ne i y with rfl | hi
      · have key : ∀ {Φ : Over (k i) ⥤ Over (k i)}, Φ = Over.post (X := k i) SimplexCategory.rev →
            ∀ (x : Fin ((Φ.obj (Over.mk (g.unop.hom i))).left.len + 1))
              (x' : Fin ((g.unop.left i).len + 1)), (x : ℕ) = x' →
            (((Φ.obj (Over.mk (g.unop.hom i))).hom).toOrderHom x : ℕ) =
              (SimplexCategory.rev.map (g.unop.hom i)).toOrderHom x' := by
          rintro _ rfl x x' h
          obtain rfl : x = x' := Fin.ext h
          rfl
        refine (key (Φ := otherFamily (𝟙 k) i (Over.post (X := k i) SimplexCategory.rev) i)
          (Function.update_self _ _ _) x x' hx).trans ?_
        show _ = ((MultiSimplex.revHom _ g.unop.hom i).toOrderHom x' : ℕ)
        rw [MultiSimplex.revHom_pos _ _ (reversedPlace_castSucc_self i)]
      · have key : ∀ {Φ : Over (k i) ⥤ Over (k i)}, Φ = Over.map (𝟙 (k i)) →
            ∀ (x : Fin ((Φ.obj (Over.mk (g.unop.hom i))).left.len + 1))
              (x' : Fin ((g.unop.left i).len + 1)), (x : ℕ) = x' →
            (((Φ.obj (Over.mk (g.unop.hom i))).hom).toOrderHom x : ℕ) =
              (g.unop.hom i).toOrderHom x' := by
          rintro _ rfl x x' h
          obtain rfl : x = x' := Fin.ext h
          rfl
        refine (key (Function.update_of_ne hi _ _) x x' hx).trans ?_
        show _ = ((MultiSimplex.revHom _ g.unop.hom i).toOrderHom x' : ℕ)
        rw [MultiSimplex.revHom_neg _ _ (reversedPlace_castSucc_of_ne y hi)])
  refine CategoryTheory.Functor.hext hobj fun g g' f ↦
    op_over_heq (hobj g) (hobj g') _ _ fun i x x' hx ↦ ?_
  let fi : Over.mk (g'.unop.hom i) ⟶ Over.mk (g.unop.hom i) :=
    Over.homMk (f.unop.left i) (congrFun (Over.w f.unop) i)
  rcases eq_or_ne i y with rfl | hi
  · have key : ∀ {Φ : Over (k i) ⥤ Over (k i)}, Φ = Over.post (X := k i) SimplexCategory.rev →
        ∀ (x : Fin ((Φ.obj (Over.mk (g'.unop.hom i))).left.len + 1))
          (x' : Fin ((g'.unop.left i).len + 1)), (x : ℕ) = x' →
        ((Φ.map fi).left.toOrderHom x : ℕ) =
          (SimplexCategory.rev.map (f.unop.left i)).toOrderHom x' := by
      rintro _ rfl x x' h
      obtain rfl : x = x' := Fin.ext h
      rfl
    refine (key (Φ := otherFamily (𝟙 k) i (Over.post (X := k i) SimplexCategory.rev) i)
      (Function.update_self _ _ _) x x' hx).trans ?_
    show _ = ((MultiSimplex.revHom _ f.unop.left i).toOrderHom x' : ℕ)
    rw [MultiSimplex.revHom_pos _ _ (reversedPlace_castSucc_self i)]
  · have key : ∀ {Φ : Over (k i) ⥤ Over (k i)}, Φ = Over.map (𝟙 (k i)) →
        ∀ (x : Fin ((Φ.obj (Over.mk (g'.unop.hom i))).left.len + 1))
          (x' : Fin ((g'.unop.left i).len + 1)), (x : ℕ) = x' →
        ((Φ.map fi).left.toOrderHom x : ℕ) = (f.unop.left i).toOrderHom x' := by
      rintro _ rfl x x' h
      obtain rfl : x = x' := Fin.ext h
      rfl
    refine (key (Function.update_of_ne hi _ _) x x' hx).trans ?_
    show _ = ((MultiSimplex.revHom _ f.unop.left i).toOrderHom x' : ℕ)
    rw [MultiSimplex.revHom_neg _ _ (reversedPlace_castSucc_of_ne y hi)]

variable (σ : Fin m → Bool) (p)

/-- The renumbering of the cells on the reversed maps. -/
def revFold {G : (Over k)ᵒᵖ ⥤ (Over k)ᵒᵖ} (hG : G = (MultiSimplex.revOver σ k).op)
    (g : (Over k)ᵒᵖ) : (levelIndex p m).obj (op (G.obj g).unop.left) ⟶
      (levelIndex p m).obj (op g.unop.left) :=
  eqToHom (congrArg (fun G : (Over k)ᵒᵖ ⥤ (Over k)ᵒᵖ ↦
      (levelIndex p m).obj (op (G.obj g).unop.left)) hG) ≫
    SegalGamma.smash.map (X := (p, _)) (Y := (p, _))
      (𝟙 p, (SegalGamma.revCells σ).app (op g.unop.left))

/-- The renumberings, natural. -/
def revFoldNat {G : (Over k)ᵒᵖ ⥤ (Over k)ᵒᵖ} (hG : G = (MultiSimplex.revOver σ k).op) :
    G ⋙ (Over.forget k).op ⋙ levelIndex p m ⟶ (Over.forget k).op ⋙ levelIndex p m where
  app := revFold p σ hG
  naturality g g' f := by
    subst hG
    show (levelIndex p m).map _ ≫ 𝟙 _ ≫ _ = (𝟙 _ ≫ _) ≫ (levelIndex p m).map _
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (Category.id_comp _)).symm)
    refine (SegalGamma.smash.map_comp _ _).symm.trans
      ((congrArg SegalGamma.smash.map ?_).trans (SegalGamma.smash.map_comp _ _))
    exact Prod.ext rfl ((SegalGamma.revCells σ).naturality f.unop.left.op)

theorem revFold_eq_some_iff (h₁ : σ y = true) (h₂ : ∀ i, i ≠ y → ¬σ i = true)
    {G : (Over k)ᵒᵖ ⥤ (Over k)ᵒᵖ} (hG : G = (MultiSimplex.revOver σ k).op) (g : Over k)
    (c : Fin p.card) (j : MultiSimplex.Cell (G.obj (op g)).unop.left) (d : Fin p.card)
    (t : MultiSimplex.Cell g.left) :
    (revFold p σ hG (op g)).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      (if h : (j y : ℕ) < (g.left y).len then
          ((𝟙 p : p ⟶ p).toFun c).map fun d ↦ (d, (⟨j y, h⟩ : Fin (g.left y).len).rev)
        else none) = some (d, t y) ∧ ∀ i, i ≠ y → (t i : ℕ) = j i := by
  subst hG
  let j₀ : ∀ i, Fin (g.left i).len := j
  have key : ∀ z : Fin p.card × Fin (∏ i, (g.left i).len), z = (c, finPiFinEquiv j₀) →
      ((some z.1).bind (fun e ↦ (some (SegalGamma.revCell σ g.left z.2)).map
        fun w ↦ finProdFinEquiv (e, w)) = some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
        c = d ∧ SegalGamma.revCell σ g.left (finPiFinEquiv j₀) = finPiFinEquiv t) := by
    rintro _ rfl
    simp only [Option.bind_some, Option.map_some, Option.some.injEq,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  refine (key _ (finProdFinEquiv.symm_apply_apply _)).trans ?_
  have hlt : (j y : ℕ) < (g.left y).len := (j y).isLt
  rw [dif_pos hlt]
  show _ ↔ (some c).map _ = _ ∧ _
  rw [Option.map_some, Option.some.injEq, Prod.mk.injEq, ← Equiv.symm_apply_eq, funext_iff,
    and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨hy, hne⟩ i ↦ ?_⟩
  · refine Eq.trans ?_ (h y)
    rw [SegalGamma.symm_revCell, if_pos h₁, Equiv.symm_apply_apply]
    rfl
  · refine congrArg Fin.val ((h i).symm.trans ?_)
    rw [SegalGamma.symm_revCell, if_neg (h₂ i hi), Equiv.symm_apply_apply]
  · rw [SegalGamma.symm_revCell, Equiv.symm_apply_apply]
    rcases eq_or_ne i y with rfl | hi
    · rw [if_pos h₁]
      exact hy
    · rw [if_neg (h₂ i hi)]
      exact Fin.ext (hne i hi).symm

end Fold

variable {S : SymmetricMonoidalQuasicategory.{u}} {v : MultiSimplex (m + 1)} {q : SimplexCategory}
  (σ : Fin (m + 1) → Bool)

/-- The system of the reversed maps gives the reversed family. -/
theorem systemFamily_revFoldNat
    {G : (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ⥤
      (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ}
    (hG : G = (MultiSimplex.revOver (σ ∘ Fin.castSucc) ((MultiSimplex.firstIndices m).obj v)).op)
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    systemFamily (revFoldNat p (σ ∘ Fin.castSucc) hG) ((𝟙 v : v ⟶ v) (Fin.last m)) s =
      S.revFamily σ s := by
  subst hG
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨τ, w, w₀⟩ ↦ ?_)
  refine congrArg₂ (fun f z ↦ (S.diagram.map f).app d z) (Category.id_comp _) ?_
  refine eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (Prod.ext ?_ rfl)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id _) d) w

variable (p) (y : Fin m) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v i.castSucc).len ≤ 1) (hy : (v y.castSucc).len = 0)
  (a : v y.castSucc ⟶ ⦋0⦌)

/-- The transformation of the reversed maps into the reversed lines. -/
def reversedTransform :
    rideOver (Curve.reversed (𝟙 p)) ((MultiSimplex.firstIndices m).map (𝟙 v)) y a ⟶
      (piOver (otherFamily ((MultiSimplex.firstIndices m).map (𝟙 v)) y
        (Over.post (X := (MultiSimplex.firstIndices m).obj v y) SimplexCategory.rev))).op :=
  NatTrans.op (piOverMap (rideNat (Curve.reversed (𝟙 p)) ((MultiSimplex.firstIndices m).map (𝟙 v))
    y a (Curve.reversedNat (K := (MultiSimplex.firstIndices m).obj v y) (𝟙 p) hy a)))

/-- The renumbering on the reversed maps of the indices. -/
def reversedFold :=
  revFoldNat p (reversedPlace y ∘ Fin.castSucc)
    (piOver_otherFamily_rev y ((MultiSimplex.firstIndices m).map (𝟙 v))
      ((MultiSimplex.firstIndices m).map_id v))

theorem reversedFold_eq_some_iff (g : Over ((MultiSimplex.firstIndices m).obj v)) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (otherFamily ((MultiSimplex.firstIndices m).map (𝟙 v)) y
      (Over.post (X := (MultiSimplex.firstIndices m).obj v y) SimplexCategory.rev))).obj g).left)
    (d : Fin p.card) (t : MultiSimplex.Cell g.left) :
    ((reversedFold p (v := v) y).app (op g)).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      (if h : (j y : ℕ) < (Over.mk (g.hom y)).left.len then
          ((𝟙 p : p ⟶ p).toFun c).map fun d ↦
            (d, (⟨j y, h⟩ : Fin (Over.mk (g.hom y)).left.len).rev)
        else none) = some (d, t y) ∧ ∀ i, i ≠ y → (t i : ℕ) = j i :=
  revFold_eq_some_iff p y (reversedPlace y ∘ Fin.castSucc) (reversedPlace_castSucc_self y)
    (fun _ h ↦ reversedPlace_castSucc_of_ne y h)
    (piOver_otherFamily_rev y ((MultiSimplex.firstIndices m).map (𝟙 v))
      ((MultiSimplex.firstIndices m).map_id v)) g c j d t

/-- It carries the renumbering to the fold of the reversed curve. -/
theorem whiskerRight_reversedTransform :
    Functor.whiskerRight (reversedTransform p y hy a) ((Over.forget _).op ⋙ levelIndex p m) ≫
        reversedFold p (v := v) y =
      rideFold (Curve.reversed (𝟙 p)) ((MultiSimplex.firstIndices m).map (𝟙 v)) y a
        (Curve.isValid_reversed (𝟙 p)) :=
  NatTrans.ext (funext fun g ↦ rideNat_fold
    (C := Curve.reversed (𝟙 p)) (r := (MultiSimplex.firstIndices m).map (𝟙 v)) (y := y) (a := a)
    (Curve.reversedNat (K := (MultiSimplex.firstIndices m).obj v y) (𝟙 p) hy a)
    (fun (z : Over ((MultiSimplex.firstIndices m).obj v y)) j c ↦
      if h : j < z.left.len then
        ((𝟙 p : p ⟶ p).toFun c).map fun d ↦ (d, (⟨j, h⟩ : Fin z.left.len).rev) else none)
    (fun g ↦ (reversedFold p (v := v) y).app (op g)) (reversedFold_eq_some_iff p y)
    (fun z c J w ↦ Curve.exists_covers_reversedIncl_iff
      (K := (MultiSimplex.firstIndices m).obj v y) hy (𝟙 p) a z c J w) g.unop)

/-- It carries every kept cell onto a single cell. -/
theorem keepsCells_reversedTransform :
    KeepsCells (reversedFold p (v := v) y) (reversedTransform p y hy a) :=
  fun g c j hj i ↦ rideNat_single
    (C := Curve.reversed (𝟙 p)) (r := (MultiSimplex.firstIndices m).map (𝟙 v)) (y := y) (a := a)
    (Curve.reversedNat (K := (MultiSimplex.firstIndices m).obj v y) (𝟙 p) hy a)
    (fun (z : Over ((MultiSimplex.firstIndices m).obj v y)) j c ↦
      if h : j < z.left.len then
        ((𝟙 p : p ⟶ p).toFun c).map fun d ↦ (d, (⟨j, h⟩ : Fin z.left.len).rev) else none)
    (fun g ↦ (reversedFold p (v := v) y).app (op g)) (reversedFold_eq_some_iff p y)
    (fun _ _ _ _ _ ↦ rfl) g.unop c j hj i

/-- The system of reversed maps gives the reversed family. -/
theorem systemFamily_reversedFold
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    systemFamily (reversedFold p (v := v) y) ((𝟙 v : v ⟶ v) (Fin.last m)) s =
      S.revFamily (reversedPlace y) s :=
  systemFamily_revFoldNat (reversedPlace y) _ s

/-- **The map of the reversed curve is homotopic to the reversal of its direction.** -/
def reversedHomotopy :
    SSet.Homotopy (curveMap (Curve.isValid_reversed (𝟙 p)) (𝟙 v) y a hgood hv)
      (S.revLevel (reversedPlace y) (reversedPlace_last y) p v) :=
  let H := systemHomotopy (θ₁ := reversedFold p (v := v) y)
    (carriesCells_rideFold (Curve.isValid_reversed (𝟙 p)) (𝟙 v) y a hgood hv)
    (fun x ↦ by
      rw [systemFamily_reversedFold]
      exact S.isMoritaFamily_revFamily _ (reversedPlace_last y) x.2)
    (reversedTransform p y hy a) (whiskerRight_reversedTransform p y hy a)
    (keepsCells_reversedTransform p y hy a)
  { h := H.h
    h₀ := H.h₀
    h₁ := H.h₁.trans (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (systemFamily_reversedFold p y x.1))
    rel := H.rel }

end Canon.Planar
