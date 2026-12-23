import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ThinRow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Ride
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeFillings
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Factor
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Rows of the lines over two steps

Let a curve in `[2]` ride along in the direction `y`, and let `φ` cross the two steps there and
at most one elsewhere. Its lines carry the thin objects of the bar index to the active maps out
of the line over `φ`, a category with a terminal object. This is final: the objects under an
active map `e` retract onto those with one vertex over each end, which are the chains of
fillings with values in the target of `e`.

## Main results

* `Canon.Planar.rideActive`, `Canon.Planar.rideRows`
* `Canon.Planar.isWeakEquivalence_structuredArrow_rideRows`
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace Canon.Planar

open MultiSimplex SplitRow

variable {m : ℕ} {k k₀ : MultiSimplex m} {p p' : SegalGamma}

section

variable {A : SimplexCategory} (C : Curve p p' A) (r : k ⟶ k₀) (y : Fin m) (a : k y ⟶ A)

theorem len_rideFamily_self (z : Over (k y)) :
    ((rideFamily C r y a y).obj z).left.len = C.card (z.hom ≫ a) + 1 := by
  rw [rideFamily_self]
  rfl

theorem len_rideFamily_of_ne {i : Fin m} (h : i ≠ y) (z : Over (k i)) :
    ((rideFamily C r y a i).obj z).left.len = z.left.len := by
  rw [rideFamily_of_ne C r y a h]
  rfl

theorem hom_rideFamily_self (z : Over (k y))
    (u : Fin (((rideFamily C r y a y).obj z).left.len + 1)) :
    (((rideFamily C r y a y).obj z).hom.toOrderHom u : ℕ) = 0 := by
  have key : ∀ {Φ : Over (k y) ⥤ Over (k₀ y)}, Φ = C.lineFunctor a →
      ∀ u : Fin ((Φ.obj z).left.len + 1), ((Φ.obj z).hom.toOrderHom u : ℕ) = 0 := by
    rintro _ rfl _
    rfl
  exact key (rideFamily_self C r y a) u

theorem hom_rideFamily_of_ne {i : Fin m} (h : i ≠ y) (z : Over (k i))
    (u : Fin (((rideFamily C r y a i).obj z).left.len + 1)) (u' : Fin (z.left.len + 1))
    (hu : (u : ℕ) = u') :
    (((rideFamily C r y a i).obj z).hom.toOrderHom u : ℕ) =
      (r i).toOrderHom (z.hom.toOrderHom u') := by
  have key : ∀ {Φ : Over (k i) ⥤ Over (k₀ i)}, Φ = Over.map (r i) →
      ∀ u : Fin ((Φ.obj z).left.len + 1), (u : ℕ) = u' →
        ((Φ.obj z).hom.toOrderHom u : ℕ) = (r i).toOrderHom (z.hom.toOrderHom u') := by
    rintro _ rfl u hu
    obtain rfl : u = u' := Fin.ext hu
    rfl
  exact key (rideFamily_of_ne C r y a h) u hu

/-- A map of lines keeps the ends. -/
theorem lineMap_ends {l l' : SimplexCategory} {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ') : (C.lineMap f hf).toOrderHom 0 = 0 ∧
      (C.lineMap f hf).toOrderHom (Fin.last _) = Fin.last _ := by
  have hl : ∀ {l : SimplexCategory} (ξ : l ⟶ A), (C.lineObj ξ).len = C.card ξ + 1 := fun _ ↦ rfl
  refine ⟨Fin.ext ((C.lineMap_apply _ _ _).trans ?_), Fin.ext ((C.lineMap_apply _ _ _).trans ?_)⟩
  · unfold Curve.linePos
    rw [dif_neg (fun h ↦ absurd h.1 (by simp)), if_pos (by simp)]
    rfl
  · unfold Curve.linePos
    simp only [Fin.val_last, hl]
    rw [dif_neg (by omega), if_neg (by omega)]

/-- A map of lines on the position of a lift. -/
theorem lineMap_lift {l l' : SimplexCategory} {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ') (x : C.Point ξ') (u : Fin ((C.lineObj ξ').len + 1))
    (hu : (u : ℕ) = ((C.enum ξ').symm x : ℕ) + 1) :
    ((C.lineMap f hf).toOrderHom u : ℕ) =
      ((C.enum ξ).symm (Curve.Point.map f hf x) : ℕ) + 1 := by
  refine (C.lineMap_apply _ _ _).trans ?_
  have h : 1 ≤ (u : ℕ) ∧ (u : ℕ) ≤ C.card ξ' := by
    have := ((C.enum ξ').symm x).isLt
    omega
  have hx : C.enum ξ' ⟨(u : ℕ) - 1, by omega⟩ = x :=
    (congrArg (C.enum ξ') (Fin.ext (by simp only; omega))).trans ((C.enum ξ').apply_symm_apply x)
  unfold Curve.linePos
  rw [dif_pos h, hx]

/-- Active maps go to active maps. -/
theorem isActive_piOver_map {f' f : Over k} (g : f' ⟶ f) (hg : IsActive g.left) :
    IsActive ((piOver (rideFamily C r y a)).map g).left := fun i ↦ by
  let gi : Over.mk (f'.hom i) ⟶ Over.mk (f.hom i) :=
    Over.homMk (g.left i) (congrFun (Over.w g) i)
  rcases eq_or_ne i y with rfl | hi
  · have key : ∀ {Φ : Over (k i) ⥤ Over (k₀ i)}, Φ = C.lineFunctor a →
        (Φ.map gi).left.toOrderHom 0 = 0 ∧
          (Φ.map gi).left.toOrderHom (Fin.last _) = Fin.last _ := by
      rintro _ rfl
      exact lineMap_ends C _ _
    exact key (rideFamily_self C r i a)
  · have key : ∀ {Φ : Over (k i) ⥤ Over (k₀ i)}, Φ = Over.map (r i) →
        (Φ.map gi).left.toOrderHom 0 = 0 ∧
          (Φ.map gi).left.toOrderHom (Fin.last _) = Fin.last _ := by
      rintro _ rfl
      exact hg i
    exact key (rideFamily_of_ne C r y a hi)

/-- The lines with others, on active maps. -/
def rideActive : ActiveOver k ⥤ ActiveOver k₀ where
  obj ψ := ⟨(piOver (rideFamily C r y a)).obj ψ.obj⟩
  map f := ⟨(piOver (rideFamily C r y a)).map f.1, isActive_piOver_map C r y a f.1 f.2⟩
  map_id ψ := InducedWideCategory.Hom.ext ((piOver (rideFamily C r y a)).map_id ψ.obj)
  map_comp f g := InducedWideCategory.Hom.ext ((piOver (rideFamily C r y a)).map_comp f.1 g.1)

/-- The position of a lift on the line. -/
def ridePos (z : Over (k y)) (x : C.Point (z.hom ≫ a)) :
    Fin (((rideFamily C r y a y).obj z).left.len + 1) :=
  ⟨((C.enum _).symm x : ℕ) + 1, by
    rw [len_rideFamily_self]
    omega⟩

theorem ridePos_mono (z : Over (k y)) : Monotone (ridePos C r y a z) := fun _ _ h ↦
  Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 ((C.enum _).symm.monotone h)) 1)

/-- A position on a line is an end or that of a lift. -/
theorem eq_ridePos (z : Over (k y)) (j : Fin (((rideFamily C r y a y).obj z).left.len + 1)) :
    (j : ℕ) = 0 ∨ (j : ℕ) = C.card (z.hom ≫ a) + 1 ∨ ∃ x, j = ridePos C r y a z x := by
  have hj := (Fin.is_le j).trans_eq (len_rideFamily_self C r y a z)
  by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ C.card (z.hom ≫ a)
  · refine Or.inr (Or.inr ⟨C.enum _ ⟨(j : ℕ) - 1, by omega⟩, Fin.ext ?_⟩)
    show (j : ℕ) = ((C.enum _).symm (C.enum _ _) : ℕ) + 1
    rw [OrderIso.symm_apply_apply]
    exact (Nat.sub_add_cancel h.1).symm
  · omega

/-- The map of lines carries the position of a lift to that of its image. -/
theorem map_ridePos {f' f : Over k} (g : f' ⟶ f) (x : C.Point (f'.hom y ≫ a)) :
    (((piOver (rideFamily C r y a)).map g).left y).toOrderHom
        (ridePos C r y a (Over.mk (f'.hom y)) x) =
      ridePos C r y a (Over.mk (f.hom y)) (Curve.Point.map (g.left y)
        (show g.left y ≫ f.hom y ≫ a = f'.hom y ≫ a by
          rw [← Category.assoc]
          exact congrArg (· ≫ a) (congrFun (Over.w g) y)) x) := by
  let gy : Over.mk (f'.hom y) ⟶ Over.mk (f.hom y) :=
    Over.homMk (g.left y) (congrFun (Over.w g) y)
  have key : ∀ {Φ : Over (k y) ⥤ Over (k₀ y)}, Φ = C.lineFunctor a →
      ∀ (u : Fin ((Φ.obj (Over.mk (f'.hom y))).left.len + 1)),
        (u : ℕ) = ((C.enum _).symm x : ℕ) + 1 →
          ((Φ.map gy).left.toOrderHom u : ℕ) = ((C.enum _).symm (Curve.Point.map (g.left y)
            (show g.left y ≫ f.hom y ≫ a = f'.hom y ≫ a by
              rw [← Category.assoc]
              exact congrArg (· ≫ a) (congrFun (Over.w g) y)) x) : ℕ) + 1 := by
    rintro _ rfl u hu
    exact lineMap_lift C _ _ x u hu
  exact Fin.ext (key (rideFamily_self C r y a) _ rfl)

end

/-- The objects of a bar index under its map from the unit cell. -/
def barUnderCone (φ : one m ⟶ k) : BarIndex φ ⥤ Under (⟨Over.mk φ⟩ : ActiveOver k) where
  obj X := Under.mk (barHom X)
  map {X Y} f := Under.homMk f.hom
    (((barTransform φ).naturality f).symm.trans (Category.id_comp _))

section Shapes

/-- The shape with `q + 1` vertices over the middle one. -/
def midShape (y : Fin m) (q : ℕ) : MultiSimplex m := fun i ↦ ⦋if i = y then q + 2 else 1⦌

/-- Its map into `k`. -/
def midHom (y : Fin m) (φ : one m ⟶ k) (hk : 2 ≤ (k y).len) (q : ℕ) : midShape y q ⟶ k :=
  ofValues
    (fun i x ↦ if i = y then (if x = 0 then 0 else if x ≤ q + 1 then 1 else 2)
      else if x = 0 then ((φ i).toOrderHom 0 : ℕ) else (φ i).toOrderHom 1)
    (fun i x _ ↦ by
      by_cases hi : i = y
      · subst hi
        rw [if_pos rfl]
        split_ifs <;> omega
      · rw [if_neg hi]
        split_ifs <;> exact Fin.is_le _)
    (fun i x z hxz _ ↦ by
      have := Fin.le_def.1 ((φ i).toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))
      split_ifs <;> omega)

theorem len_midShape {y : Fin m} (q : ℕ) : (midShape y q y).len = q + 2 := by
  simp [midShape]

theorem len_midShape_of_ne {y i : Fin m} (h : i ≠ y) (q : ℕ) : (midShape y q i).len = 1 := by
  simp [midShape, h]

/-- The map of shapes of a map of middle parts. -/
def midShapeMap {y : Fin m} {q q' : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) :
    midShape y q ⟶ midShape y q' :=
  ofValues
    (fun i x ↦ if i = y then (if x = 0 then 0 else if h : x - 1 < q + 1 then
      (θ.toOrderHom ⟨x - 1, h⟩ : ℕ) + 1 else q' + 2) else x)
    (fun i x hx ↦ by
      by_cases hi : i = y
      · subst hi
        rw [len_midShape, if_pos rfl]
        split_ifs with h₁ h₂
        · omega
        · have : ((θ.toOrderHom ⟨x - 1, h₂⟩ : Fin _) : ℕ) ≤ q' := Fin.is_le _
          omega
        · omega
      · rw [if_neg hi, len_midShape_of_ne hi]
        exact hx.trans (len_midShape_of_ne hi q).le)
    (fun i x z hxz _ ↦ by
      split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> first
        | omega
        | exact Nat.add_le_add_right (Fin.le_def.1 (θ.toOrderHom.monotone
            (Fin.le_def.2 (show x - 1 ≤ z - 1 by omega)))) 1
        | exact (Nat.add_le_add_right (Fin.is_le (θ.toOrderHom _)) 1).trans (Nat.le_succ _))

theorem isActive_midShapeMap {y : Fin m} {q q' : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) :
    IsActive (midShapeMap (y := y) θ) := fun i ↦ by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> rw [midShapeMap, ofValues_apply]
  · simp
  · simp only [Fin.val_last]
    by_cases hi : i = y
    · subst hi
      rw [len_midShape, len_midShape, if_pos rfl, if_neg (by omega), dif_neg (by omega)]
    · rw [if_neg hi, len_midShape_of_ne hi, len_midShape_of_ne hi]

theorem midShapeMap_id {y : Fin m} (q : ℕ) :
    midShapeMap (y := y) (𝟙 (⦋q⦌ : SimplexCategory)) = 𝟙 (midShape y q) :=
  hom_ext_values fun i x ↦ by
    have hx := Fin.is_le x
    rw [midShapeMap, ofValues_apply]
    show _ = (x : ℕ)
    by_cases hi : i = y
    · subst hi
      have hl := len_midShape (y := i) q
      rw [if_pos rfl]
      split_ifs with h₁ h₂
      · exact h₁.symm
      · show (x : ℕ) - 1 + 1 = x
        omega
      · omega
    · rw [if_neg hi]

theorem midShapeMap_comp {y : Fin m} {q q' q'' : ℕ} (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌)
    (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q''⦌) :
    midShapeMap (y := y) (g ≫ f) = midShapeMap g ≫ midShapeMap f :=
  hom_ext_values fun i x ↦ by
    show _ = ((midShapeMap f i).toOrderHom ((midShapeMap g i).toOrderHom x) : ℕ)
    have hg : (((midShapeMap g i).toOrderHom x : Fin _) : ℕ) = _ := ofValues_apply _ _
    have hf : (((midShapeMap f i).toOrderHom ((midShapeMap g i).toOrderHom x) : Fin _) : ℕ) = _ :=
      ofValues_apply _ _
    rw [hf]
    refine (ofValues_apply _ _).trans ?_
    by_cases hi : i = y
    · rw [if_pos hi] at hg ⊢
      rw [if_pos hi]
      by_cases h₁ : (x : ℕ) = 0
      · rw [if_pos h₁] at hg ⊢
        rw [if_pos hg]
      · rw [if_neg h₁] at hg ⊢
        by_cases h₂ : (x : ℕ) - 1 < q + 1
        · rw [dif_pos h₂] at hg ⊢
          have hb : ((g.toOrderHom ⟨(x : ℕ) - 1, h₂⟩ : Fin _) : ℕ) ≤ q' := Fin.is_le _
          rw [if_neg (by omega), dif_pos (by omega)]
          refine congrArg (· + 1) (congrArg
            (fun j ↦ ((f.toOrderHom j : Fin _) : ℕ)) (Fin.ext ?_))
          show ((g.toOrderHom ⟨(x : ℕ) - 1, h₂⟩ : Fin _) : ℕ) = _ - 1
          omega
        · rw [dif_neg h₂] at hg ⊢
          rw [if_neg (by omega), dif_neg (by omega)]
    · rw [if_neg hi] at hg ⊢
      rw [if_neg hi]
      exact hg.symm

end Shapes

variable (C : Curve p p' ⦋2⦌) (r : k ⟶ k₀) (y : Fin m) (a : k y ⟶ ⦋2⦌) (φ : one m ⟶ k)

/-- The active maps out of the line over `φ`, reversed: the target of the rows of lines. -/
abbrev RowTarget : Type :=
  (Under ((rideActive C r y a).obj (⟨Over.mk φ⟩ : ActiveOver k)))ᵒᵖ

/-- The rows of lines over the thin objects. -/
def rideRows : (IsThin φ y).FullSubcategory ⥤ RowTarget C r y a φ :=
  thinInclusion φ y ⋙ (barUnderCone φ ⋙ Under.post (rideActive C r y a)).op

section

variable {C r y a φ} (e : RowTarget C r y a φ)

/-- The lift over `φ` at a visit outside the middle vertex. -/
def cornerPoint (hφ0 : ((a.toOrderHom ((φ y).toOrderHom 0) : Fin _) : ℕ) = 0)
    (hφ1 : ((a.toOrderHom ((φ y).toOrderHom 1) : Fin _) : ℕ) = 2) (t : Fin C.length)
    (h : ¬C.IsMiddle t) : C.Point (φ y ≫ a) where
  idx := t
  vtx := if ((C.visit t).vertex : ℕ) = 0 then (0 : Fin 2) else (1 : Fin 2)
  over := by
    have := Fin.is_le (C.visit t).vertex
    have h2 : (⦋2⦌ : SimplexCategory).len = 2 := rfl
    unfold Curve.IsMiddle at h
    refine Fin.ext ?_
    by_cases h0 : ((C.visit t).vertex : ℕ) = 0
    · rw [if_pos h0]
      exact hφ0.trans h0.symm
    · rw [if_neg h0]
      exact hφ1.trans (by omega)

variable (hφ0 : ((a.toOrderHom ((φ y).toOrderHom 0) : Fin _) : ℕ) = 0)
  (hφ1 : ((a.toOrderHom ((φ y).toOrderHom 1) : Fin _) : ℕ) = 2)

open Classical in
/-- The places prescribed by a map out of the line over `φ`. -/
def cornerValue (t : Fin C.length) : Fin ((e.unop.right.obj.left y).len + 1) :=
  if h : C.IsMiddle t then 0
  else (e.unop.hom.1.left y).toOrderHom
    (ridePos C r y a (Over.mk (φ y)) (cornerPoint hφ0 hφ1 t h))

/-- Some filling has these places. -/
def cornerFilling : C.Filling (cornerValue e hφ0 hφ1) :=
  Curve.Filling.ofFixed fun t u htu ht hu ↦ by
    unfold cornerValue
    rw [dif_neg ht, dif_neg hu]
    refine (e.unop.hom.1.left y).toOrderHom.monotone (ridePos_mono C r y a _ ?_)
    rw [Curve.Point.le_iff]
    rcases (Fin.le_def.1 htu).lt_or_eq with h | h
    · exact Or.inl h
    · obtain rfl : t = u := Fin.ext h
      exact Or.inr ⟨rfl, by split_ifs <;> exact le_rfl⟩

end

section Middle

variable {C r y a φ} (hφ0 : ((a.toOrderHom ((φ y).toOrderHom 0) : Fin _) : ℕ) = 0)
  (hφ1 : ((a.toOrderHom ((φ y).toOrderHom 1) : Fin _) : ℕ) = 2)
  (ha : ∀ x, (a.toOrderHom x : ℕ) = x)

/-- An object of the bar index in the direction `y`, over `[2]`. -/
abbrev rowShape (X : BarIndex φ) : X.obj.obj.left y ⟶ ⦋2⦌ := X.obj.obj.hom y ≫ a

/-- The number of vertices over the source. -/
def midStart (X : BarIndex φ) : ℕ := countBelow (rowShape (y := y) (a := a) X) 1

/-- The number of vertices over the middle vertex, less one. -/
def midLen (X : BarIndex φ) : ℕ :=
  countBelow (rowShape (y := y) (a := a) X) 2 - midStart (y := y) (a := a) X - 1

include hφ0 in
theorem rowShape_zero (X : BarIndex φ) :
    ((rowShape (y := y) (a := a) X).toOrderHom 0 : ℕ) = 0 :=
  (congrArg (fun h : one m ⟶ k ↦ ((a.toOrderHom ((h y).toOrderHom 0) : Fin _) : ℕ))
    X.property.2).trans hφ0

include hφ1 in
theorem rowShape_last (X : BarIndex φ) :
    ((rowShape (y := y) (a := a) X).toOrderHom (Fin.last _) : ℕ) = 2 :=
  (congrArg (fun h : one m ⟶ k ↦ ((a.toOrderHom ((h y).toOrderHom 1) : Fin _) : ℕ))
    X.property.2).trans hφ1

include hφ0 hφ1 ha in
/-- The vertices over the middle vertex form a nonempty interval. -/
theorem mid_bounds (X : BarIndex φ) :
    1 ≤ midStart (y := y) (a := a) X ∧
      midStart (y := y) (a := a) X + midLen (y := y) (a := a) X < (X.obj.obj.left y).len ∧
      ∀ x, ((rowShape (y := y) (a := a) X).toOrderHom x : ℕ) = 1 ↔
        midStart (y := y) (a := a) X ≤ (x : ℕ) ∧
          (x : ℕ) ≤ midStart (y := y) (a := a) X + midLen (y := y) (a := a) X := by
  set ξ := rowShape (y := y) (a := a) X with hξ
  have h0 : (ξ.toOrderHom 0 : ℕ) = 0 := rowShape_zero hφ0 X
  have hl : (ξ.toOrderHom (Fin.last _) : ℕ) = 2 := rowShape_last hφ1 X
  have h₁ := lt_countBelow_iff ξ 1
  have h₂ := lt_countBelow_iff ξ 2
  have hle : countBelow ξ 2 ≤ (X.obj.obj.left y).len := by
    have h := h₂ (Fin.last _)
    simp only [Fin.val_last] at h
    omega
  have hpos : 1 ≤ countBelow ξ 1 := (h₁ 0).2 (by omega)
  have hlt : countBelow ξ 1 < countBelow ξ 2 := by
    by_contra hn
    have hs : countBelow ξ 1 ≤ (X.obj.obj.left y).len := by
      have h := h₁ (Fin.last _)
      simp only [Fin.val_last] at h
      omega
    let j : Fin (X.obj.obj.left y).len := ⟨countBelow ξ 1 - 1, by omega⟩
    have hj : (ξ.toOrderHom j.castSucc : ℕ) < 1 :=
      (h₁ j.castSucc).1 (by simp only [Fin.val_castSucc, j]; omega)
    have hc : ∀ x, ((ξ.toOrderHom x : Fin _) : ℕ) = (X.obj.obj.hom y).toOrderHom x :=
      fun x ↦ ha _
    have hj' := X.property.1 y j
    rw [← hc, ← hc] at hj'
    have := (h₂ j.succ).2 (by omega)
    simp only [Fin.val_succ, j] at this
    omega
  have hn : midStart (y := y) (a := a) X + midLen (y := y) (a := a) X + 1 = countBelow ξ 2 := by
    unfold midLen midStart
    rw [← hξ]
    omega
  refine ⟨hpos, by omega, fun x ↦ ?_⟩
  have hx₁ := h₁ x
  have hx₂ := h₂ x
  show _ ↔ countBelow ξ 1 ≤ (x : ℕ) ∧ _
  omega

/-- The chosen lift at a visit: at an end of the row, or over the middle vertex at the given
place. -/
def midPoint (X : BarIndex φ) (i : Fin (midLen (y := y) (a := a) X + 1)) (t : Fin C.length) :
    C.Point (rowShape (y := y) (a := a) X) where
  idx := t
  vtx := ⟨if ((C.visit t).vertex : ℕ) = 0 then 0 else if ((C.visit t).vertex : ℕ) = 1 then
      midStart (y := y) (a := a) X + i else (X.obj.obj.left y).len, by
    have := mid_bounds hφ0 hφ1 ha X
    split_ifs <;> omega⟩
  over := by
    obtain ⟨-, h, hmid⟩ := mid_bounds hφ0 hφ1 ha X
    have hv := Fin.is_le (C.visit t).vertex
    have h2 : (⦋2⦌ : SimplexCategory).len = 2 := rfl
    refine Fin.ext ?_
    by_cases e₀ : ((C.visit t).vertex : ℕ) = 0
    · simp only [if_pos e₀]
      exact (rowShape_zero hφ0 X).trans e₀.symm
    · by_cases e₁ : ((C.visit t).vertex : ℕ) = 1
      · simp only [if_neg e₀, if_pos e₁]
        exact ((hmid _).2 ⟨Nat.le_add_right _ _, by simp only; omega⟩).trans e₁.symm
      · simp only [if_neg e₀, if_neg e₁]
        exact (rowShape_last hφ1 X).trans (by omega)

include hφ0 hφ1 ha in
/-- A map of the bar index carries the middle vertices into middle vertices. -/
theorem mid_map_bounds {X' X : BarIndex φ} (u : X' ⟶ X)
    (i : Fin (midLen (y := y) (a := a) X' + 1))
    (h : midStart (y := y) (a := a) X' + i < (X'.obj.obj.left y).len + 1) :
    midStart (y := y) (a := a) X ≤ ((u.hom.1.left y).toOrderHom ⟨_, h⟩ : ℕ) ∧
      ((u.hom.1.left y).toOrderHom ⟨_, h⟩ : ℕ) ≤
        midStart (y := y) (a := a) X + midLen (y := y) (a := a) X := by
  refine ((mid_bounds hφ0 hφ1 ha X).2.2 _).1 ?_
  refine Eq.trans ?_ (((mid_bounds hφ0 hφ1 ha X').2.2 ⟨_, h⟩).2
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Fin.is_le i) _⟩)
  exact congrArg (fun g : X'.obj.obj.left ⟶ k ↦
    ((a.toOrderHom ((g y).toOrderHom ⟨_, h⟩) : Fin _) : ℕ)) (Over.w u.hom.1)

theorem mid_lt (X : BarIndex φ) (i : Fin (midLen (y := y) (a := a) X + 1))
    (hX : midStart (y := y) (a := a) X + midLen (y := y) (a := a) X < (X.obj.obj.left y).len) :
    midStart (y := y) (a := a) X + i < (X.obj.obj.left y).len + 1 := by
  omega

/-- The map of middle parts of a map of the bar index. -/
def midMap {X' X : BarIndex φ} (u : X' ⟶ X) :
    (⦋midLen (y := y) (a := a) X'⦌ : SimplexCategory) ⟶ ⦋midLen (y := y) (a := a) X⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨((u.hom.1.left y).toOrderHom
        ⟨_, mid_lt X' i (mid_bounds hφ0 hφ1 ha X').2.1⟩ : ℕ) - midStart (y := y) (a := a) X,
      by
        have := mid_map_bounds hφ0 hφ1 ha u i (mid_lt X' i (mid_bounds hφ0 hφ1 ha X').2.1)
        show _ < midLen (y := y) (a := a) X + 1
        omega⟩,
      fun i j h ↦ Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1
        ((u.hom.1.left y).toOrderHom.monotone (Fin.le_def.2 (Nat.add_le_add_left h _)))) _)⟩

theorem midMap_val {X' X : BarIndex φ} (u : X' ⟶ X) (i : Fin (midLen (y := y) (a := a) X' + 1))
    (h : midStart (y := y) (a := a) X' + i < (X'.obj.obj.left y).len + 1) :
    ((u.hom.1.left y).toOrderHom ⟨_, h⟩ : ℕ) =
      midStart (y := y) (a := a) X + ((midMap hφ0 hφ1 ha u).toOrderHom i : ℕ) := by
  have := mid_map_bounds hφ0 hφ1 ha u i h
  show _ = _ + ((u.hom.1.left y).toOrderHom ⟨_, h⟩ - midStart (y := y) (a := a) X : ℕ)
  omega

/-- A map of the bar index carries chosen lifts to chosen lifts. -/
theorem map_midPoint {X' X : BarIndex φ} (u : X' ⟶ X)
    (hu : u.hom.1.left y ≫ rowShape (y := y) (a := a) X = rowShape (y := y) (a := a) X')
    (i : Fin (midLen (y := y) (a := a) X' + 1)) (t : Fin C.length) :
    Curve.Point.map (u.hom.1.left y) hu (midPoint hφ0 hφ1 ha X' i t) =
      midPoint hφ0 hφ1 ha X ((midMap hφ0 hφ1 ha u).toOrderHom i) t := by
  refine Curve.Point.ext rfl (Fin.ext ?_)
  show ((u.hom.1.left y).toOrderHom _ : ℕ) = if _ then 0 else if _ then _ else _
  have hu' := u.hom.2 y
  by_cases e₀ : ((C.visit t).vertex : ℕ) = 0
  · rw [if_pos e₀, show (midPoint (C := C) hφ0 hφ1 ha X' i t).vtx = 0 from
      Fin.ext (if_pos e₀), hu'.1]
    rfl
  · rw [if_neg e₀]
    by_cases e₁ : ((C.visit t).vertex : ℕ) = 1
    · rw [if_pos e₁, ← midMap_val hφ0 hφ1 ha u i (mid_lt X' i (mid_bounds hφ0 hφ1 ha X').2.1)]
      exact congrArg (fun x ↦ ((u.hom.1.left y).toOrderHom x : ℕ))
        (Fin.ext ((if_neg e₀).trans (if_pos e₁)))
    · rw [if_neg e₁, show (midPoint (C := C) hφ0 hφ1 ha X' i t).vtx = Fin.last _ from
        Fin.ext ((if_neg e₀).trans (if_neg e₁)), hu'.2]
      rfl

variable (e : RowTarget C r y a φ)

/-- The map out of a line of a thin object under `e`. -/
abbrev rowHom (Z : StructuredArrow e (rideRows C r y a φ)) :=
  Z.hom.unop.right.1.left

theorem rowHom_cone (Z : StructuredArrow e (rideRows C r y a φ)) :
    ((piOver (rideFamily C r y a)).map (barHom Z.right.obj.unop).1).left ≫ rowHom e Z =
      e.unop.hom.1.left :=
  congrArg (fun f ↦ f.1.left) (Under.w Z.hom.unop)

/-- The filling at a vertex over the middle one. -/
def rowFilling (Z : StructuredArrow e (rideRows C r y a φ))
    (i : Fin (midLen (y := y) (a := a) Z.right.obj.unop + 1)) :
    C.Filling (cornerValue e hφ0 hφ1) where
  val :=
    { toFun := fun t ↦ (rowHom e Z y).toOrderHom
        (ridePos C r y a (Over.mk (Z.right.obj.unop.obj.obj.hom y))
          (midPoint hφ0 hφ1 ha Z.right.obj.unop i t))
      monotone' := fun t u h ↦ (rowHom e Z y).toOrderHom.monotone (ridePos_mono C r y a _ (by
        rw [Curve.Point.le_iff]
        rcases (Fin.le_def.1 h).lt_or_eq with h' | h'
        · exact Or.inl h'
        · obtain rfl : t = u := Fin.ext h'
          exact Or.inr ⟨rfl, by split_ifs <;> exact le_rfl⟩)) }
  fixed t ht := by
    have h := congrArg (fun g ↦ (g y).toOrderHom
      (ridePos C r y a (Over.mk (φ y)) (cornerPoint hφ0 hφ1 t ht))) (rowHom_cone e Z)
    unfold cornerValue
    rw [dif_neg ht]
    refine Eq.trans ?_ h
    refine congrArg (rowHom e Z y).toOrderHom (Eq.trans ?_
      (map_ridePos C r y a (barHom Z.right.obj.unop).1 (cornerPoint hφ0 hφ1 t ht)).symm)
    refine congrArg (ridePos C r y a _) (Curve.Point.ext rfl (Fin.ext ?_))
    have hv := Fin.is_le (C.visit t).vertex
    have h2 : (⦋2⦌ : SimplexCategory).len = 2 := rfl
    unfold Curve.IsMiddle at ht
    show (if _ then 0 else if _ then _ else _) =
      ((endsMap _ y).toOrderHom (if _ then (0 : Fin 2) else 1) : ℕ)
    split_ifs <;> rfl

theorem rowFilling_mono (Z : StructuredArrow e (rideRows C r y a φ)) :
    Monotone (rowFilling hφ0 hφ1 ha e Z) := fun i j h t ↦ by
  have hp : ∀ i j : Fin (midLen (y := y) (a := a) Z.right.obj.unop + 1), i ≤ j →
      (midPoint (C := C) hφ0 hφ1 ha Z.right.obj.unop i t).vtx ≤
        (midPoint hφ0 hφ1 ha Z.right.obj.unop j t).vtx := fun i' j' h' ↦ by
    refine Fin.le_def.2 ?_
    have := Fin.le_def.1 h'
    show (if _ then 0 else if _ then _ else _) ≤ if _ then 0 else if _ then _ else _
    split_ifs <;> first | (exact le_rfl) | exact Nat.add_le_add_left this _
  by_cases hu : (C.visit t).up
  · rw [if_pos hu]
    refine (rowHom e Z y).toOrderHom.monotone (ridePos_mono C r y a _
      ((Curve.Point.le_iff _ _).2 (Or.inr ⟨rfl, ?_⟩)))
    show if (C.visit t).up = true then _ else _
    rw [if_pos hu]
    exact hp i j h
  · rw [if_neg hu]
    refine (rowHom e Z y).toOrderHom.monotone (ridePos_mono C r y a _
      ((Curve.Point.le_iff _ _).2 (Or.inr ⟨rfl, ?_⟩)))
    show if (C.visit t).up = true then _ else _
    rw [if_neg hu]
    exact hp i j h

theorem rowHom_map {Z Z' : StructuredArrow e (rideRows C r y a φ)} (g : Z ⟶ Z') :
    ((piOver (rideFamily C r y a)).map g.right.hom.unop.hom.1).left ≫ rowHom e Z =
      rowHom e Z' :=
  congrArg (fun f ↦ f.unop.right.1.left) (StructuredArrow.w g)

/-- The chain of fillings of an object under `e`. -/
def rowChain (Z : StructuredArrow e (rideRows C r y a φ)) :
    PreorderChain (C.Filling (cornerValue e hφ0 hφ1)) :=
  ⟨⦋midLen (y := y) (a := a) Z.right.obj.unop⦌,
    ⟨rowFilling hφ0 hφ1 ha e Z, rowFilling_mono hφ0 hφ1 ha e Z⟩⟩

/-- The objects under `e` give chains of fillings. -/
def toChains :
    StructuredArrow e (rideRows C r y a φ) ⥤ (PreorderChain (C.Filling (cornerValue e hφ0 hφ1)))ᵒᵖ
    where
  obj Z := op (rowChain hφ0 hφ1 ha e Z)
  map {Z Z'} g := Quiver.Hom.op ⟨midMap hφ0 hφ1 ha g.right.hom.unop, fun i ↦
    Curve.Filling.ext (OrderHom.ext _ _ (funext fun t ↦ by
      show (rowHom e Z y).toOrderHom _ = (rowHom e Z' y).toOrderHom _
      rw [← rowHom_map e g]
      refine congrArg (rowHom e Z y).toOrderHom (Eq.trans ?_
        (map_ridePos C r y a g.right.hom.unop.hom.1 _).symm)
      exact congrArg (ridePos C r y a _)
        (map_midPoint hφ0 hφ1 ha g.right.hom.unop _ i t).symm))⟩
  map_id Z := Quiver.Hom.unop_inj (PreorderChain.hom_ext (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (Nat.add_sub_cancel_left _ _)))))
  map_comp {Z Z' Z''} g g' := Quiver.Hom.unop_inj (PreorderChain.hom_ext
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (by
      have h := mid_lt Z''.right.obj.unop i (mid_bounds hφ0 hφ1 ha Z''.right.obj.unop).2.1
      let j := (midMap hφ0 hφ1 ha g'.right.hom.unop).toOrderHom i
      have h₁ := midMap_val hφ0 hφ1 ha g'.right.hom.unop i h
      have h₂ := midMap_val hφ0 hφ1 ha g.right.hom.unop j
        (mid_lt Z'.right.obj.unop j (mid_bounds hφ0 hφ1 ha Z'.right.obj.unop).2.1)
      have hx : (g'.right.hom.unop.hom.1.left y).toOrderHom ⟨_, h⟩ =
          ⟨_, mid_lt Z'.right.obj.unop j (mid_bounds hφ0 hφ1 ha Z'.right.obj.unop).2.1⟩ :=
        Fin.ext h₁
      show ((g.right.hom.unop.hom.1.left y).toOrderHom
        ((g'.right.hom.unop.hom.1.left y).toOrderHom ⟨_, h⟩) : ℕ) - _ =
          ((midMap hφ0 hφ1 ha g.right.hom.unop).toOrderHom j : ℕ)
      rw [hx, h₂, Nat.add_sub_cancel_left])))))

end Middle

section Back

variable {C r y a φ}

variable (hC : C.IsValid)
  (hφ0 : ((a.toOrderHom ((φ y).toOrderHom 0) : Fin _) : ℕ) = 0)
  (hφ1 : ((a.toOrderHom ((φ y).toOrderHom 1) : Fin _) : ℕ) = 2)
  (ha : ∀ x, (a.toOrderHom x : ℕ) = x)
  (hφ : ∀ i, i ≠ y → ((φ i).toOrderHom 1 : ℕ) ≤ ((φ i).toOrderHom 0 : ℕ) + 1)

include hφ1 ha in
theorem two_le_len : 2 ≤ (k y).len := by
  have := ha ((φ y).toOrderHom 1)
  have := Fin.is_le ((φ y).toOrderHom 1)
  omega

include hφ0 hφ1 ha in
theorem endsMap_midHom (q : ℕ) :
    endsMap (midShape y q) ≫ midHom y φ (two_le_len hφ1 ha) q = φ :=
  hom_ext_values fun i x ↦ by
    show ((midHom y φ (two_le_len hφ1 ha) q i).toOrderHom ((endsMap (midShape y q) i).toOrderHom x) :
      ℕ) = _
    rw [midHom, ofValues_apply]
    match x with
    | 0 =>
      rw [show (((endsMap (midShape y q) i).toOrderHom 0 : Fin _) : ℕ) = 0 from rfl]
      by_cases hi : i = y
      · subst hi
        rw [if_pos rfl, if_pos rfl]
        exact hφ0.symm.trans (ha _)
      · rw [if_neg hi, if_pos rfl]
    | 1 =>
      rw [show (((endsMap (midShape y q) i).toOrderHom 1 : Fin _) : ℕ) = (midShape y q i).len
        from rfl]
      by_cases hi : i = y
      · subst hi
        rw [len_midShape, if_pos rfl, if_neg (by omega), if_neg (by omega)]
        exact hφ1.symm.trans (ha _)
      · rw [if_neg hi, len_midShape_of_ne hi, if_neg (by omega)]

include hφ in
theorem isCellular_midHom (hk : 2 ≤ (k y).len) (q : ℕ) : IsCellular (midHom y φ hk q) := by
  intro i j
  have hj : (j : ℕ) < (midShape y q i).len := j.isLt
  have hly := len_midShape (y := y) q
  rw [midHom, ofValues_apply, ofValues_apply]
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hi : i = y
  · subst hi
    simp only [if_true]
    split_ifs <;> omega
  · have hl := len_midShape_of_ne hi q
    have := hφ i hi
    have hj0 : (j : ℕ) = 0 := by omega
    simp only [hj0, hi, if_false, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    omega

/-- The thin object with `q + 1` vertices over the middle one. -/
def midObj (q : ℕ) : (IsThin φ y).FullSubcategory :=
  ⟨op ⟨⟨Over.mk (midHom y φ (two_le_len hφ1 ha) q)⟩, isCellular_midHom hφ (two_le_len hφ1 ha) q,
    endsMap_midHom hφ0 hφ1 ha q⟩, fun _ hi ↦ len_midShape_of_ne hi q⟩

include hφ1 ha in
theorem midShapeMap_comp_midHom {q q' : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) :
    midShapeMap θ ≫ midHom y φ (two_le_len hφ1 ha) q' = midHom y φ (two_le_len hφ1 ha) q :=
  hom_ext_values fun i x ↦ by
    show ((midHom y φ (two_le_len hφ1 ha) q' i).toOrderHom ((midShapeMap θ i).toOrderHom x) : ℕ) = _
    rw [midHom, midHom, ofValues_apply, ofValues_apply, midShapeMap, ofValues_apply]
    have hx := Fin.is_le x
    by_cases hi : i = y
    · subst hi
      have hl := len_midShape (y := i) q
      simp only [if_true]
      by_cases h0 : (x : ℕ) = 0
      · simp [h0]
      · by_cases h1 : (x : ℕ) - 1 < q + 1
        · have : ((θ.toOrderHom ⟨(x : ℕ) - 1, h1⟩ : Fin _) : ℕ) ≤ q' := Fin.is_le _
          rw [if_neg h0, dif_pos h1]
          split_ifs <;> omega
        · rw [if_neg h0, dif_neg h1]
          split_ifs <;> omega
    · simp only [hi, if_false]

variable {N : ℕ} {cv : Fin C.length → Fin (N + 1)}

/-- The place of a lift over a shape with a chain of fillings over the middle vertex. -/
def chainPlace {l : SimplexCategory} (c : PreorderChain (C.Filling cv)) {ξ : l ⟶ ⦋2⦌}
    (x : C.Point ξ) : Fin (N + 1) :=
  (c.val ⟨min ((x.vtx : ℕ) - 1) c.index.len, Nat.lt_succ_of_le (min_le_right _ _)⟩).val x.idx

include hC in
theorem chainPlace_mono {l : SimplexCategory} (c : PreorderChain (C.Filling cv))
    {ξ : l ⟶ ⦋2⦌} : Monotone (chainPlace (ξ := ξ) c) := fun x z h ↦ by
  rcases (Curve.Point.le_iff _ _).1 h with h' | ⟨h', h''⟩
  · exact Curve.Filling.le_of_idx_lt hC c.val (Fin.lt_def.2 h') _ _
  · unfold chainPlace
    rw [← h']
    by_cases hu : (C.visit x.idx).up
    · rw [if_pos hu] at h''
      have := c.val.monotone (show (⟨min ((x.vtx : ℕ) - 1) c.index.len,
        Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (c.index.len + 1)) ≤
          ⟨min ((z.vtx : ℕ) - 1) c.index.len, Nat.lt_succ_of_le (min_le_right _ _)⟩ from
        Fin.le_def.2 (min_le_min (Nat.sub_le_sub_right (Fin.le_def.1 h'') 1) le_rfl)) x.idx
      rwa [if_pos hu] at this
    · rw [if_neg hu] at h''
      have := c.val.monotone (show (⟨min ((z.vtx : ℕ) - 1) c.index.len,
        Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (c.index.len + 1)) ≤
          ⟨min ((x.vtx : ℕ) - 1) c.index.len, Nat.lt_succ_of_le (min_le_right _ _)⟩ from
        Fin.le_def.2 (min_le_min (Nat.sub_le_sub_right (Fin.le_def.1 h'') 1) le_rfl)) x.idx
      rwa [if_neg hu] at this

variable (e : RowTarget C r y a φ)
  (c : PreorderChain (C.Filling (cornerValue e hφ0 hφ1)))

/-- The line of the thin object of a chain of fillings. -/
abbrev chainLine : MultiSimplex m :=
  ((piOver (rideFamily C r y a)).obj
    (Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len))).left

/-- The values of the map out of the line of a chain of fillings. -/
def chainValue (i : Fin m) (j : ℕ) : ℕ :=
  if i = y then
    if h : 1 ≤ j ∧ j ≤ C.card (midHom y φ (two_le_len hφ1 ha) c.index.len y ≫ a) then
      chainPlace c (C.enum (midHom y φ (two_le_len hφ1 ha) c.index.len y ≫ a) ⟨j - 1, by omega⟩)
    else if j = 0 then 0 else (e.unop.right.obj.left y).len
  else if j = 0 then 0 else (e.unop.right.obj.left i).len

theorem chainValue_le (i : Fin m) (x : ℕ) :
    chainValue hφ0 hφ1 ha e c i x ≤ (e.unop.right.obj.left i).len := by
  unfold chainValue
  by_cases hi : i = y
  · subst hi
    rw [if_pos rfl]
    split_ifs <;> omega
  · rw [if_neg hi]
    split_ifs <;> omega

include hC in
theorem chainValue_mono (i : Fin m) {x z : ℕ} (hxz : x ≤ z) :
    chainValue hφ0 hφ1 ha e c i x ≤ chainValue hφ0 hφ1 ha e c i z := by
  unfold chainValue
  by_cases hi : i = y
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    split_ifs <;> first
      | omega
      | exact Fin.is_le _
      | exact Fin.le_def.1 (chainPlace_mono hC c ((C.enum _).monotone
          (Fin.le_def.2 (Nat.sub_le_sub_right hxz 1))))
  · rw [if_neg hi, if_neg hi]
    split_ifs <;> omega

/-- The map out of the line of a chain of fillings. -/
def chainMap : chainLine hφ0 hφ1 ha e c ⟶ e.unop.right.obj.left :=
  ofValues (chainValue hφ0 hφ1 ha e c) (fun i x _ ↦ chainValue_le hφ0 hφ1 ha e c i x)
    (fun i _ _ h _ ↦ chainValue_mono hC hφ0 hφ1 ha e c i h)

theorem chainMap_ridePos
    (x : C.Point (midHom y φ (two_le_len hφ1 ha) c.index.len y ≫ a)) :
    (chainMap hC hφ0 hφ1 ha e c y).toOrderHom
        (ridePos C r y a (Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len y)) x) =
      chainPlace c x := by
  refine Fin.ext ((ofValues_apply _ _).trans ?_)
  show chainValue hφ0 hφ1 ha e c y (((C.enum _).symm x : ℕ) + 1) = _
  unfold chainValue
  rw [if_pos rfl, dif_pos ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt ((C.enum _).symm x).isLt⟩]
  refine congrArg (fun z ↦ ((chainPlace c z : Fin _) : ℕ)) ?_
  exact (congrArg (C.enum _) (Fin.ext (Nat.add_sub_cancel _ _))).trans
    ((C.enum _).apply_symm_apply x)

theorem isActive_chainMap : IsActive (chainMap hC hφ0 hφ1 ha e c) := fun i ↦ by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> refine (ofValues_apply _ _).trans ?_ <;> unfold chainValue
  · by_cases hi : i = y
    · subst hi
      rw [if_pos rfl, dif_neg (fun h ↦ absurd h.1 (by simp)), if_pos (by simp)]
      rfl
    · rw [if_neg hi, if_pos (by simp)]
      rfl
  · simp only [Fin.val_last]
    by_cases hi : i = y
    · subst hi
      have hl := len_rideFamily_self C r i a
        (Over.mk (midHom i φ (two_le_len hφ1 ha) c.index.len i))
      have hl' : (chainLine hφ0 hφ1 ha e c i).len =
          C.card (midHom i φ (two_le_len hφ1 ha) c.index.len i ≫ a) + 1 := hl
      rw [if_pos rfl, hl', dif_neg (by omega), if_neg (by omega)]
    · have hl : (chainLine hφ0 hφ1 ha e c i).len = 1 :=
        (len_rideFamily_of_ne C r y a hi
          (Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len i))).trans
            (len_midShape_of_ne hi _)
      rw [if_neg hi, hl, if_neg (by omega)]

/-- The line over `φ` lands in the base vertex in the direction `y`. -/
theorem target_hom_self (u : Fin ((e.unop.right.obj.left y).len + 1)) :
    ((e.unop.right.obj.hom y).toOrderHom u : ℕ) = 0 := by
  refine Nat.le_zero.1 ((Fin.le_def.1 ((e.unop.right.obj.hom y).toOrderHom.monotone
    (Fin.le_last u))).trans (le_of_eq ?_))
  rw [← (e.unop.hom.2 y).2]
  exact (congrArg (fun g ↦ ((g y).toOrderHom (Fin.last _) : ℕ)) (Over.w e.unop.hom.1)).trans
    (hom_rideFamily_self C r y a (Over.mk (φ y)) _)

theorem chainMap_over :
    chainMap hC hφ0 hφ1 ha e c ≫ e.unop.right.obj.hom =
      ((piOver (rideFamily C r y a)).obj
        (Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len))).hom :=
  hom_ext_values fun i x ↦ by
    show ((e.unop.right.obj.hom i).toOrderHom ((chainMap hC hφ0 hφ1 ha e c i).toOrderHom x) : ℕ) = _
    by_cases hi : i = y
    · subst hi
      exact (target_hom_self e _).trans (hom_rideFamily_self C r i a
        (Over.mk (midHom i φ (two_le_len hφ1 ha) c.index.len i)) x).symm
    · let z : Over (k i) := Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len i)
      have hl : z.left.len = 1 := len_midShape_of_ne hi _
      have hx : (x : ℕ) ≤ 1 :=
        (Fin.is_le x).trans_eq ((len_rideFamily_of_ne C r y a hi z).trans hl)
      have hl₀ := len_rideFamily_of_ne C r y a hi (Over.mk (φ i))
      refine Eq.trans ?_ (hom_rideFamily_of_ne C r y a hi z x
        ⟨x, by rw [hl]; omega⟩ rfl).symm
      have hu : ∀ w : Fin (((rideFamily C r y a i).obj (Over.mk (φ i))).left.len + 1),
          ((e.unop.right.obj.hom i).toOrderHom ((e.unop.hom.1.left i).toOrderHom w) : ℕ) =
            (r i).toOrderHom ((φ i).toOrderHom ⟨w, by
              exact Nat.lt_succ_of_le ((Fin.is_le w).trans_eq hl₀)⟩) := fun w ↦
        (congrArg (fun g ↦ ((g i).toOrderHom w : ℕ)) (Over.w e.unop.hom.1)).trans
          (hom_rideFamily_of_ne C r y a hi (Over.mk (φ i)) w _ rfl)
      have hv : (chainMap hC hφ0 hφ1 ha e c i).toOrderHom x =
          (e.unop.hom.1.left i).toOrderHom (if (x : ℕ) = 0 then 0 else Fin.last _) := by
        refine Fin.ext ((ofValues_apply _ _).trans ?_)
        unfold chainValue
        rw [if_neg hi]
        split_ifs with h
        · exact (congrArg Fin.val (e.unop.hom.2 i).1).symm
        · exact (congrArg Fin.val (e.unop.hom.2 i).2).symm
      refine (congrArg (fun w ↦ (((e.unop.right.obj.hom i).toOrderHom w : Fin _) : ℕ)) hv).trans
        ((hu _).trans ?_)
      refine congrArg (fun w ↦ (((r i).toOrderHom w : Fin _) : ℕ)) (Fin.ext ?_)
      show _ = ((midHom y φ (two_le_len hφ1 ha) c.index.len i).toOrderHom
        ⟨x, (Nat.lt_succ_of_le hx).trans_eq (congrArg (· + 1) hl).symm⟩ : ℕ)
      refine Eq.trans ?_ (ofValues_apply _ _).symm
      rw [if_neg hi]
      split_ifs with h
      · exact congrArg (fun w ↦ ((φ i).toOrderHom w : ℕ)) (Fin.ext rfl)
      · exact congrArg (fun w ↦ ((φ i).toOrderHom w : ℕ))
          (Fin.ext (hl₀.trans rfl))

/-- The map out of a line of a chain of fillings, actively. -/
def chainArrow :
    (rideActive C r y a).obj (⟨Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len)⟩ :
      ActiveOver k) ⟶ e.unop.right :=
  ⟨Over.homMk (chainMap hC hφ0 hφ1 ha e c) (chainMap_over hC hφ0 hφ1 ha e c),
    isActive_chainMap hC hφ0 hφ1 ha e c⟩

theorem rowArrow_ext {X : Over k} {U : MultiSimplex m} {i : Fin m}
    (hX : i ≠ y → (X.left i).len = 1)
    {f g : ((piOver (rideFamily C r y a)).obj X).left ⟶ U}
    (hf : IsActive f) (hg : IsActive g)
    (h : i = y → ∀ x : C.Point (X.hom y ≫ a),
      (f y).toOrderHom (ridePos C r y a (Over.mk (X.hom y)) x) =
        (g y).toOrderHom (ridePos C r y a (Over.mk (X.hom y)) x)) : f i = g i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  have h0 : ∀ j : Fin ((((piOver (rideFamily C r y a)).obj X).left i).len + 1), (j : ℕ) = 0 →
      (f i).toOrderHom j = (g i).toOrderHom j := fun j hj ↦ by
    rw [show j = 0 from Fin.ext hj, (hf i).1, (hg i).1]
  have h1 : ∀ j : Fin ((((piOver (rideFamily C r y a)).obj X).left i).len + 1),
      (j : ℕ) = (((piOver (rideFamily C r y a)).obj X).left i).len →
      (f i).toOrderHom j = (g i).toOrderHom j := fun j hj ↦ by
    rw [show j = Fin.last _ from Fin.ext hj, (hf i).2, (hg i).2]
  by_cases hi : i = y
  · subst hi
    rcases eq_ridePos C r i a (Over.mk (X.hom i)) j with e₀ | e₁ | ⟨x, rfl⟩
    · exact h0 j e₀
    · exact h1 j (e₁.trans (len_rideFamily_self C r i a (Over.mk (X.hom i))).symm)
    · exact h rfl x
  · have hl : (((piOver (rideFamily C r y a)).obj X).left i).len = 1 :=
      (len_rideFamily_of_ne C r y a hi (Over.mk (X.hom i))).trans (hX hi)
    have hj := Fin.is_le j
    rcases Nat.eq_zero_or_pos (j : ℕ) with e₀ | e₀
    · exact h0 j e₀
    · exact h1 j (by omega)

theorem chainArrow_cone :
    (rideActive C r y a).map (barHom (midObj hφ0 hφ1 ha hφ c.index.len).obj.unop) ≫
      chainArrow hC hφ0 hφ1 ha e c = e.unop.hom := by
  refine InducedWideCategory.Hom.ext (Over.OverMorphism.ext (funext fun i ↦ ?_))
  refine rowArrow_ext (X := Over.mk φ) (fun _ ↦ rfl)
    ((rideActive C r y a).map (barHom (midObj hφ0 hφ1 ha hφ c.index.len).obj.unop) ≫
      chainArrow hC hφ0 hφ1 ha e c).2 e.unop.hom.2 fun hi x ↦ ?_
  show (chainMap hC hφ0 hφ1 ha e c y).toOrderHom
    ((((piOver (rideFamily C r y a)).map
      (barHom (midObj hφ0 hφ1 ha hφ c.index.len).obj.unop).1).left y).toOrderHom
        (ridePos C r y a (Over.mk (φ y)) x)) = _
  refine (congrArg (chainMap hC hφ0 hφ1 ha e c y).toOrderHom (map_ridePos C r y a
    (barHom (midObj hφ0 hφ1 ha hφ c.index.len).obj.unop).1 x)).trans ?_
  refine (chainMap_ridePos hC hφ0 hφ1 ha e c _).trans ?_
  have hne : ¬C.IsMiddle x.idx := fun hm ↦ by
    unfold Curve.IsMiddle at hm
    have := congrArg Fin.val x.over
    rw [hm] at this
    have hx : x.vtx = (0 : Fin 2) ∨ x.vtx = (1 : Fin 2) := by
      have : (x.vtx : ℕ) < 2 := x.vtx.isLt
      rcases Nat.eq_zero_or_pos (x.vtx : ℕ) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by simp only [Fin.val_one]; omega))
    change ((a.toOrderHom ((φ y).toOrderHom x.vtx) : Fin _) : ℕ) = 1 at this
    rcases hx with e | e <;> rw [e] at this <;> omega
  refine ((c.val _).fixed _ hne).trans ?_
  unfold cornerValue
  rw [dif_neg (show ¬C.IsMiddle _ from hne)]
  refine congrArg (fun z ↦ (e.unop.hom.1.left y).toOrderHom (ridePos C r y a _ z))
    (Curve.Point.ext rfl (Fin.ext ?_))
  have hv := congrArg Fin.val x.over
  change ((a.toOrderHom ((φ y).toOrderHom x.vtx) : Fin _) : ℕ) = _ at hv
  show ((if _ then (0 : Fin 2) else 1 : Fin 2) : ℕ) = (x.vtx : ℕ)
  have hx : (x.vtx : ℕ) < 2 := x.vtx.isLt
  rcases Nat.eq_zero_or_pos (x.vtx : ℕ) with h | h
  · rw [show x.vtx = (0 : Fin 2) from Fin.ext h, hφ0] at hv
    rw [if_pos hv.symm, h]
    rfl
  · rw [show x.vtx = (1 : Fin 2) from Fin.ext (by simp only [Fin.val_one]; omega), hφ1] at hv
    rw [if_neg (show ¬((C.visit x.idx).vertex : ℕ) = 0 by omega)]
    simp only [Fin.val_one]
    omega

include hφ1 ha in
/-- A vertex of a shape with middle part over an end is an end. -/
theorem midHom_vtx (q : ℕ) (x : C.Point (midHom y φ (two_le_len hφ1 ha) q y ≫ a))
    (h : C.IsMiddle x.idx) : 1 ≤ (x.vtx : ℕ) ∧ (x.vtx : ℕ) ≤ q + 1 := by
  have hv : ((a.toOrderHom ((midHom y φ (two_le_len hφ1 ha) q y).toOrderHom x.vtx) : Fin _) : ℕ) =
      1 := (congrArg Fin.val x.over).trans h
  rw [ha] at hv
  replace hv := (ofValues_apply _ _).symm.trans hv
  rw [if_pos rfl] at hv
  split_ifs at hv <;> omega

/-- The active map of shapes of a map of chains. -/
def midArrow {c' c : PreorderChain (C.Filling (cornerValue e hφ0 hφ1))} (f : c' ⟶ c) :
    (⟨Over.mk (midHom y φ (two_le_len hφ1 ha) c'.index.len)⟩ : ActiveOver k) ⟶
      ⟨Over.mk (midHom y φ (two_le_len hφ1 ha) c.index.len)⟩ :=
  ⟨Over.homMk (midShapeMap f.map) (midShapeMap_comp_midHom hφ1 ha f.map),
    isActive_midShapeMap f.map⟩

/-- The maps out of the lines of chains of fillings are natural. -/
theorem midArrow_chainArrow {c' c : PreorderChain (C.Filling (cornerValue e hφ0 hφ1))}
    (f : c' ⟶ c) :
    (rideActive C r y a).map (midArrow hφ0 hφ1 ha e f) ≫ chainArrow hC hφ0 hφ1 ha e c =
      chainArrow hC hφ0 hφ1 ha e c' := by
  refine InducedWideCategory.Hom.ext (Over.OverMorphism.ext (funext fun i ↦ ?_))
  refine rowArrow_ext (X := Over.mk (midHom y φ (two_le_len hφ1 ha) c'.index.len))
    (fun hi ↦ len_midShape_of_ne hi _)
    ((rideActive C r y a).map (midArrow hφ0 hφ1 ha e f) ≫ chainArrow hC hφ0 hφ1 ha e c).2
    (isActive_chainMap hC hφ0 hφ1 ha e c') fun hi x ↦ ?_
  refine Eq.trans ?_ (chainMap_ridePos hC hφ0 hφ1 ha e c' x).symm
  refine (congrArg (chainMap hC hφ0 hφ1 ha e c y).toOrderHom (map_ridePos C r y a
    (midArrow hφ0 hφ1 ha e f).1 x)).trans ((chainMap_ridePos hC hφ0 hφ1 ha e c _).trans ?_)
  unfold chainPlace
  by_cases hm : C.IsMiddle x.idx
  · obtain ⟨h₁, h₂⟩ := midHom_vtx hφ1 ha _ x hm
    refine Eq.trans ?_ (congrArg (fun w : C.Filling _ ↦ w.val x.idx) (f.val_map _))
    refine congrArg (fun j ↦ (c.val j).val x.idx) (Fin.ext ?_)
    show min (((midShapeMap f.map y).toOrderHom x.vtx : ℕ) - 1) _ = _
    rw [show (((midShapeMap f.map y).toOrderHom x.vtx : Fin _) : ℕ) = _ from ofValues_apply _ _,
      if_pos rfl, if_neg (by omega),
      dif_pos (show (x.vtx : ℕ) - 1 < c'.index.len + 1 by omega),
      Nat.add_sub_cancel, min_eq_left (Fin.is_le _)]
    exact congrArg (fun j ↦ ((f.map.toOrderHom j : Fin _) : ℕ))
      (Fin.ext (min_eq_left (show (x.vtx : ℕ) - 1 ≤ c'.index.len by omega)).symm)
  · exact ((c.val _).fixed _ hm).trans ((c'.val _).fixed _ hm).symm

/-- The objects under `e` of chains of fillings. -/
def ofChains : (PreorderChain (C.Filling (cornerValue e hφ0 hφ1)))ᵒᵖ ⥤
    StructuredArrow e (rideRows C r y a φ) where
  obj c := StructuredArrow.mk (Y := midObj hφ0 hφ1 ha hφ c.unop.index.len)
    (Quiver.Hom.op (Under.homMk (U := ((rideRows C r y a φ).obj
      (midObj hφ0 hφ1 ha hφ c.unop.index.len)).unop) (V := e.unop)
      (chainArrow hC hφ0 hφ1 ha e c.unop) (chainArrow_cone hC hφ0 hφ1 ha hφ e c.unop)))
  map {_ _} f := StructuredArrow.homMk
    (ObjectProperty.homMk (Quiver.Hom.op (ObjectProperty.homMk (midArrow hφ0 hφ1 ha e f.unop))))
    (Quiver.Hom.unop_inj (Under.UnderMorphism.ext
      (midArrow_chainArrow hC hφ0 hφ1 ha e f.unop)))
  map_id c := StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
    (barHom_ext fun i x ↦ congrArg
      (fun g : midShape y c.unop.index.len ⟶ midShape y c.unop.index.len ↦
        (((g i).toOrderHom x : Fin _) : ℕ)) (midShapeMap_id c.unop.index.len))))
  map_comp {c _ c''} f g := StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (Quiver.Hom.unop_inj (barHom_ext fun i x ↦ congrArg
      (fun h : midShape y c''.unop.index.len ⟶ midShape y c.unop.index.len ↦
        (((h i).toOrderHom x : Fin _) : ℕ)) (midShapeMap_comp g.unop.map f.unop.map))))

section Retraction

variable (X : BarIndex φ)

/-- The values of the collapse of the vertices over the ends. -/
def collapseValue (i : Fin m) (x : ℕ) : ℕ :=
  if i = y then (if x = 0 then 0
    else if x ≤ midLen (y := y) (a := a) X + 1 then midStart (y := y) (a := a) X + (x - 1)
    else (X.obj.obj.left y).len) else if x = 0 then 0 else (X.obj.obj.left i).len

include hφ0 hφ1 ha in
theorem collapseValue_bounds (i : Fin m) :
    (∀ x, collapseValue (y := y) (a := a) X i x ≤ (X.obj.obj.left i).len) ∧
      Monotone (collapseValue (y := y) (a := a) X i) := by
  have := mid_bounds hφ0 hφ1 ha X
  refine ⟨fun x ↦ ?_, fun x z hxz ↦ ?_⟩ <;> unfold collapseValue <;> by_cases hi : i = y
  · subst hi
    rw [if_pos rfl]
    split_ifs <;> omega
  · rw [if_neg hi]
    split_ifs <;> omega
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    split_ifs <;> omega
  · rw [if_neg hi, if_neg hi]
    split_ifs <;> omega

/-- The collapse of the vertices over the ends. -/
def midCollapse : midShape y (midLen (y := y) (a := a) X) ⟶ X.obj.obj.left :=
  ofValues (collapseValue (y := y) (a := a) X)
    (fun i x _ ↦ (collapseValue_bounds hφ0 hφ1 ha X i).1 x)
    (fun i _ _ h _ ↦ (collapseValue_bounds hφ0 hφ1 ha X i).2 h)

theorem midCollapse_comp :
    midCollapse hφ0 hφ1 ha X ≫ X.obj.obj.hom =
      midHom y φ (two_le_len hφ1 ha) (midLen (y := y) (a := a) X) :=
  hom_ext_values fun i x ↦ by
    show ((X.obj.obj.hom i).toOrderHom ((midCollapse hφ0 hφ1 ha X i).toOrderHom x) : ℕ) = _
    refine Eq.trans ?_ (ofValues_apply _ _).symm
    have hv : ((midCollapse hφ0 hφ1 ha X i).toOrderHom x : ℕ) = _ := ofValues_apply _ _
    unfold collapseValue at hv
    obtain ⟨h₁, h₂, h₃⟩ := mid_bounds hφ0 hφ1 ha X
    have hx := Fin.is_le x
    have e0 : ∀ (i : Fin m) (z : Fin ((X.obj.obj.left i).len + 1)), (z : ℕ) = 0 →
        ((X.obj.obj.hom i).toOrderHom z : ℕ) = (φ i).toOrderHom 0 := fun i z hz ↦ by
      rw [show z = 0 from Fin.ext hz, value_zero]
    have e1 : ∀ (i : Fin m) (z : Fin ((X.obj.obj.left i).len + 1)),
        (z : ℕ) = (X.obj.obj.left i).len →
          ((X.obj.obj.hom i).toOrderHom z : ℕ) = (φ i).toOrderHom 1 := fun i z hz ↦ by
      rw [show z = Fin.last _ from Fin.ext hz, value_last]
    by_cases hi : i = y
    · subst hi
      have hl := len_midShape (y := i) (midLen (y := i) (a := a) X)
      rw [if_pos rfl] at hv ⊢
      by_cases h0 : (x : ℕ) = 0
      · rw [if_pos h0] at hv ⊢
        exact (e0 i _ hv).trans ((ha _).symm.trans hφ0)
      · rw [if_neg h0] at hv ⊢
        by_cases h1 : (x : ℕ) ≤ midLen (y := i) (a := a) X + 1
        · rw [if_pos h1] at hv ⊢
          exact (ha _).symm.trans ((h₃ _).2 (by omega))
        · rw [if_neg h1] at hv ⊢
          exact (e1 i _ hv).trans ((ha _).symm.trans hφ1)
    · rw [if_neg hi] at hv ⊢
      by_cases h0 : (x : ℕ) = 0
      · rw [if_pos h0] at hv ⊢
        exact e0 i _ hv
      · rw [if_neg h0] at hv ⊢
        exact e1 i _ hv

theorem isActive_midCollapse : IsActive (midCollapse hφ0 hφ1 ha X) := fun i ↦ by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> refine (ofValues_apply _ _).trans ?_ <;>
    unfold collapseValue
  · simp
  · simp only [Fin.val_last]
    by_cases hi : i = y
    · subst hi
      rw [len_midShape, if_pos rfl, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hi, len_midShape_of_ne hi, if_neg (by omega)]

end Retraction

/-- The active map collapsing the vertices over the ends. -/
def collapseArrow (X : BarIndex φ) :
    (⟨Over.mk (midHom y φ (two_le_len hφ1 ha) (midLen (y := y) (a := a) X))⟩ : ActiveOver k) ⟶
      X.obj :=
  ⟨Over.homMk (midCollapse hφ0 hφ1 ha X) (midCollapse_comp hφ0 hφ1 ha X),
    isActive_midCollapse hφ0 hφ1 ha X⟩

/-- Collapses are natural. -/
theorem midCollapse_natural {X' X : BarIndex φ} (u : X' ⟶ X) :
    midShapeMap (midMap hφ0 hφ1 ha u) ≫ midCollapse hφ0 hφ1 ha X =
      midCollapse hφ0 hφ1 ha X' ≫ u.hom.1.left :=
  hom_ext_values fun i x ↦ by
    symm
    show ((u.hom.1.left i).toOrderHom
        ((midCollapse hφ0 hφ1 ha X' i).toOrderHom x) : ℕ) =
      (midCollapse hφ0 hφ1 ha X i).toOrderHom
        ((midShapeMap (midMap hφ0 hφ1 ha u) i).toOrderHom x)
    refine Eq.trans ?_ (ofValues_apply _ _).symm
    simp only [collapseValue, midShapeMap, ofValues_apply]
    have hv : ((midCollapse hφ0 hφ1 ha X' i).toOrderHom x : ℕ) = _ :=
      ofValues_apply _ _
    unfold collapseValue at hv
    have ha' := u.hom.2 i
    have e0 : ∀ z : Fin ((X'.obj.obj.left i).len + 1), (z : ℕ) = 0 →
        ((u.hom.1.left i).toOrderHom z : ℕ) = 0 := fun z hz ↦ by
      rw [show z = 0 from Fin.ext hz, ha'.1]
      rfl
    have e1 : ∀ z : Fin ((X'.obj.obj.left i).len + 1),
        (z : ℕ) = (X'.obj.obj.left i).len →
        ((u.hom.1.left i).toOrderHom z : ℕ) =
          (X.obj.obj.left i).len := fun z hz ↦ by
      rw [show z = Fin.last _ from Fin.ext hz, ha'.2]
      rfl
    by_cases hi : i = y
    · subst hi
      rw [if_pos rfl] at hv
      simp only [if_true]
      by_cases h0 : (x : ℕ) = 0
      · rw [if_pos h0] at hv
        simp only [h0, if_true]
        exact e0 _ hv
      · rw [if_neg h0] at hv
        by_cases h1 : (x : ℕ) ≤ midLen (y := i) (a := a) X' + 1
        · rw [if_pos h1] at hv
          rw [if_neg h0, dif_pos (by omega), if_neg (Nat.succ_ne_zero _)]
          have hlt : (x : ℕ) - 1 < midLen (y := i) (a := a) X' + 1 := by omega
          let j : Fin (midLen (y := i) (a := a) X' + 1) := ⟨(x : ℕ) - 1, hlt⟩
          have hj : (((midMap hφ0 hφ1 ha u).toOrderHom j : Fin _) : ℕ) ≤
              midLen (y := i) (a := a) X := Fin.is_le _
          rw [if_pos (Nat.add_le_add_right hj 1), Nat.add_sub_cancel]
          refine Eq.trans ?_ (midMap_val hφ0 hφ1 ha u j
            (mid_lt _ j (mid_bounds hφ0 hφ1 ha X').2.1))
          exact congrArg (fun z ↦ ((u.hom.1.left i).toOrderHom z : ℕ))
            (Fin.ext hv)
        · rw [if_neg h1] at hv
          rw [if_neg h0, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact e1 _ hv
    · rw [if_neg hi] at hv
      simp only [if_neg hi]
      by_cases h0 : (x : ℕ) = 0
      · rw [if_pos h0] at hv ⊢
        exact e0 _ hv
      · rw [if_neg h0] at hv ⊢
        exact e1 _ hv

/-- An object under `e` collapses to the one of its chain of fillings. -/
theorem collapseArrow_rowHom (Z : StructuredArrow e (rideRows C r y a φ)) :
    (rideActive C r y a).map (collapseArrow hφ0 hφ1 ha Z.right.obj.unop) ≫ Z.hom.unop.right =
      chainArrow hC hφ0 hφ1 ha e (rowChain hφ0 hφ1 ha e Z) := by
  refine InducedWideCategory.Hom.ext (Over.OverMorphism.ext (funext fun i ↦ ?_))
  refine rowArrow_ext (X := Over.mk (midHom y φ (two_le_len hφ1 ha)
      (midLen (y := y) (a := a) Z.right.obj.unop))) (fun hi ↦ len_midShape_of_ne hi _)
    ((rideActive C r y a).map (collapseArrow hφ0 hφ1 ha Z.right.obj.unop) ≫
      Z.hom.unop.right).2
    (isActive_chainMap hC hφ0 hφ1 ha e _) fun hi x ↦ ?_
  refine Eq.trans ?_ (chainMap_ridePos hC hφ0 hφ1 ha e (rowChain hφ0 hφ1 ha e Z) x).symm
  refine (congrArg (rowHom e Z y).toOrderHom (map_ridePos C r y a
    (collapseArrow hφ0 hφ1 ha Z.right.obj.unop).1 x)).trans ?_
  refine congrArg (fun z ↦ (rowHom e Z y).toOrderHom (ridePos C r y a _ z))
    (Curve.Point.ext rfl (Fin.ext ?_))
  show ((midCollapse hφ0 hφ1 ha Z.right.obj.unop y).toOrderHom x.vtx : ℕ) =
    if _ then 0 else if _ then _ + min ((x.vtx : ℕ) - 1) _ else _
  refine (ofValues_apply _ _).trans ?_
  unfold collapseValue
  have hv : ((a.toOrderHom ((midHom y φ (two_le_len hφ1 ha)
      (midLen (y := y) (a := a) Z.right.obj.unop) y).toOrderHom x.vtx) : Fin _) : ℕ) =
      ((C.visit x.idx).vertex : ℕ) := congrArg Fin.val x.over
  rw [ha] at hv
  replace hv := (ofValues_apply _ _).symm.trans hv
  rw [if_pos rfl] at hv
  rw [if_pos rfl]
  show _ = if ((C.visit x.idx).vertex : ℕ) = 0 then _ else _
  by_cases h0 : (x.vtx : ℕ) = 0
  · rw [if_pos h0] at hv ⊢
    rw [if_pos hv.symm]
  · rw [if_neg h0] at hv ⊢
    by_cases h1 : (x.vtx : ℕ) ≤ midLen (y := y) (a := a) Z.right.obj.unop + 1
    · rw [if_pos h1] at hv ⊢
      rw [if_neg (by omega), if_pos hv.symm]
      exact congrArg (_ + ·) (min_eq_left (show (x.vtx : ℕ) - 1 ≤
        midLen (y := y) (a := a) Z.right.obj.unop by omega)).symm
    · rw [if_neg h1] at hv ⊢
      rw [if_neg (by omega), if_neg (by omega)]

/-- Collapsing the vertices over the ends, from an object under `e`. -/
def retraction :
    𝟭 (StructuredArrow e (rideRows C r y a φ)) ⟶
      toChains hφ0 hφ1 ha e ⋙ ofChains hC hφ0 hφ1 ha hφ e where
  app Z := StructuredArrow.homMk
    (ObjectProperty.homMk (Quiver.Hom.op (ObjectProperty.homMk
      (collapseArrow hφ0 hφ1 ha Z.right.obj.unop))))
    (Quiver.Hom.unop_inj (Under.UnderMorphism.ext (collapseArrow_rowHom hC hφ0 hφ1 ha e Z)))
  naturality Z Z' g := StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (Quiver.Hom.unop_inj (barHom_ext fun i x ↦ congrArg
      (fun h : midShape y (midLen (y := y) (a := a) Z'.right.obj.unop) ⟶
        Z.right.obj.unop.obj.obj.left ↦ (((h i).toOrderHom x : Fin _) : ℕ))
      (midCollapse_natural hφ0 hφ1 ha g.right.hom.unop).symm)))

include hC hφ0 hφ1 ha hφ in
/-- **The rows of lines are final.** -/
theorem isWeakEquivalence_structuredArrow_rideRows (e : RowTarget C r y a φ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow e (rideRows C r y a φ)))) :=
  isWeakEquivalence_terminalFrom_nerve_of_factor (𝟭 _) (𝟭 _)
    (isWeakEquivalence_nerveMap_of_eqvGen (𝟭 _) (𝟭 _) (.refl _) (.refl _))
    (toChains hφ0 hφ1 ha e) (ofChains hC hφ0 hφ1 ha hφ e)
    (PreorderChain.isWeakEquivalence_terminalFrom_nerve
      (Curve.Filling.isWeakEquivalence_terminalFrom_nerve (cornerFilling e hφ0 hφ1)))
    (𝟙 _) (retraction hC hφ0 hφ1 ha hφ e)

end Back

end Canon.Planar
