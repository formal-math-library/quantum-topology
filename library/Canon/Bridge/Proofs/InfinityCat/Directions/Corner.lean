import Canon.Bridge.Proofs.InfinityCat.Directions.Boxes
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarDirection

/-!
# The corner between two directions

For a set `J` of directions and `m` the corner is the multi-simplex `[m + 2]` in the directions
in `J`.  Its cross is the sieve of the maps inner in one of these directions, and in the cross
those maps lie apart whose values in one of the directions are below those in another.  The
cross modulo the maps lying apart is functorial in `m` and receives the line through each
direction in `J`, its other coordinates there going to the end points.

## Main results

* `Canon.MultiSimplex.cornerSet`
* `Canon.MultiSimplex.armSet`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k k' k'' : MultiSimplex n}

/-- A map of multi-simplices given by its values on vertices. -/
def valueMap (φ : Fin n → ℕ → ℕ) (hφ : ∀ l, Monotone (φ l))
    (hb : ∀ l, φ l (k l).len ≤ (k' l).len) : k ⟶ k' :=
  fun l ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨φ l v, Nat.lt_succ_of_le ((hφ l (Nat.le_of_lt_succ v.2)).trans (hb l))⟩,
      fun _ _ h ↦ hφ l h⟩

theorem valueMap_apply (φ : Fin n → ℕ → ℕ) (hφ : ∀ l, Monotone (φ l))
    (hb : ∀ l, φ l (k l).len ≤ (k' l).len) (l : Fin n) (v : Fin ((k l).len + 1)) :
    ((valueMap φ hφ hb l).toOrderHom v : ℕ) = φ l v :=
  rfl

/-- Maps of multi-simplices agree when they agree on every vertex. -/
theorem hom_ext_val {f g : k ⟶ k'}
    (h : ∀ l v, ((f l).toOrderHom v : ℕ) = ((g l).toOrderHom v : ℕ)) : f = g :=
  funext fun l ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext (h l v)))

theorem comp_apply_val (f : k ⟶ k') (g : k' ⟶ k'') (l : Fin n) (v : Fin ((k l).len + 1)) :
    (((f ≫ g) l).toOrderHom v : ℕ) = ((g l).toOrderHom ((f l).toOrderHom v) : ℕ) :=
  rfl

theorem id_apply_val (k : MultiSimplex n) (l : Fin n) (v : Fin ((k l).len + 1)) :
    (((𝟙 k : k ⟶ k) l).toOrderHom v : ℕ) = v :=
  rfl

/-! ### Maps of quotients -/

section Push

variable {S T : Sieve k} {S' T' : Sieve k'} (h : k ⟶ k')

theorem collapse_bind (hS : ∀ {Y} (f : Y ⟶ k), S f → S' (f ≫ h))
    (hT : ∀ {Y} (f : Y ⟶ k), T f → T' (f ≫ h)) {Y : MultiSimplex n} (f : Y ⟶ k) (hf : S f) :
    ((collapse S T f hf).bind fun g ↦ collapse S' T' (g.1 ≫ h) (hS g.1 g.2.1)) =
      collapse S' T' (f ≫ h) (hS f hf) := by
  by_cases hTf : T f
  · rw [collapse_eq_none S T _ hTf, collapse_eq_none S' T' _ (hT f hTf)]
    rfl
  · rw [collapse_eq_some S T _ hTf]
    rfl

theorem collapse_congr {Y : MultiSimplex n} {f g : Y ⟶ k} (e : f = g) (hf : S f) (hg : S g) :
    collapse S T f hf = collapse S T g hg := by
  subst e
  rfl

/-- The map of quotients along a map which carries the sieves into the other ones. -/
noncomputable def quotientPush (hS : ∀ {Y} (f : Y ⟶ k), S f → S' (f ≫ h))
    (hT : ∀ {Y} (f : Y ⟶ k), T f → T' (f ≫ h)) :
    quotientSet.{u} S T ⟶ quotientSet.{u} S' T' where
  app a := TypeCat.ofHom (X := (quotientSet.{u} S T).obj a) (Y := (quotientSet.{u} S' T').obj a)
    fun z ↦ ULift.up (z.down.bind fun g ↦ collapse S' T' (g.1 ≫ h) (hS g.1 g.2.1))
  naturality a a' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    obtain ⟨_ | ⟨f, hf⟩⟩ := z
    · rfl
    · refine ULift.ext _ _ ?_
      show (collapse S T (g.unop ≫ f) (S.downward_closed hf.1 _)).bind _ =
        (collapse S' T' (f ≫ h) (hS f hf.1)).bind _
      rw [collapse_bind h hS hT]
      by_cases hTf : T' (f ≫ h)
      · rw [collapse_eq_none S' T' _ hTf, collapse_eq_none S' T' _ (by
          rw [Category.assoc]; exact T'.downward_closed hTf _)]
        rfl
      · rw [collapse_eq_some S' T' _ hTf]
        exact collapse_congr (Category.assoc _ _ _) _ (S'.downward_closed (hS f hf.1) _)

theorem quotientPush_app (hS : ∀ {Y} (f : Y ⟶ k), S f → S' (f ≫ h))
    (hT : ∀ {Y} (f : Y ⟶ k), T f → T' (f ≫ h)) {a : (MultiSimplex n)ᵒᵖ} (f : a.unop ⟶ k)
    (hf : S f) :
    (quotientPush.{u} h hS hT).app a (ULift.up (collapse S T f hf)) =
      ULift.up (collapse S' T' (f ≫ h) (hS f hf)) :=
  ULift.ext _ _ (collapse_bind h hS hT f hf)

end Push

/-! ### The corner -/

/-- A monotone map shifted to the inner vertices, keeping the two end points. -/
def shiftVal {a b : SimplexCategory} (f : a ⟶ b) (x : ℕ) : ℕ :=
  if x = 0 then 0
  else if h : x ≤ a.len + 1 then (f.toOrderHom ⟨x - 1, by omega⟩ : ℕ) + 1 else b.len + 2

theorem shiftVal_zero {a b : SimplexCategory} (f : a ⟶ b) : shiftVal f 0 = 0 :=
  if_pos rfl

theorem shiftVal_succ {a b : SimplexCategory} (f : a ⟶ b) (v : Fin (a.len + 1)) :
    shiftVal f (v + 1) = (f.toOrderHom v : ℕ) + 1 := by
  have := v.2
  rw [shiftVal, if_neg (Nat.succ_ne_zero _), dif_pos (by omega)]
  rfl

theorem shiftVal_last {a b : SimplexCategory} (f : a ⟶ b) :
    shiftVal f (a.len + 2) = b.len + 2 := by
  rw [shiftVal, if_neg (by omega), dif_neg (by omega)]

theorem shiftVal_le {a b : SimplexCategory} (f : a ⟶ b) (x : ℕ) : shiftVal f x ≤ b.len + 2 := by
  unfold shiftVal
  split_ifs with h₁ h₂
  · omega
  · have := (f.toOrderHom ⟨x - 1, by omega⟩).2
    omega
  · exact le_rfl

theorem monotone_shiftVal {a b : SimplexCategory} (f : a ⟶ b) : Monotone (shiftVal f) := by
  intro x y hxy
  by_cases hx : x = 0
  · subst hx
    rw [shiftVal_zero]
    exact Nat.zero_le _
  by_cases hy : y ≤ a.len + 1
  · rw [shiftVal, if_neg hx, dif_pos (hxy.trans hy), shiftVal, if_neg (by omega), dif_pos hy]
    exact Nat.succ_le_succ (f.toOrderHom.monotone (show x - 1 ≤ y - 1 by omega))
  · refine (shiftVal_le f x).trans_eq ?_
    rw [shiftVal, if_neg (by omega), dif_neg hy]

theorem shiftVal_id {a : SimplexCategory} {x : ℕ} (hx : x ≤ a.len + 2) :
    shiftVal (𝟙 a) x = x := by
  unfold shiftVal
  split_ifs with h₁ h₂
  · exact h₁.symm
  · show x - 1 + 1 = x
    omega
  · omega

theorem shiftVal_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) {x : ℕ}
    (hx : x ≤ a.len + 2) : shiftVal (f ≫ g) x = shiftVal g (shiftVal f x) := by
  rcases Nat.lt_or_ge x 1 with h | h
  · obtain rfl : x = 0 := by omega
    rw [shiftVal_zero, shiftVal_zero, shiftVal_zero]
  rcases Nat.lt_or_ge x (a.len + 2) with h' | h'
  · obtain ⟨v, rfl⟩ : ∃ v : Fin (a.len + 1), (v : ℕ) + 1 = x :=
      ⟨⟨x - 1, by omega⟩, Nat.sub_add_cancel h⟩
    rw [shiftVal_succ, shiftVal_succ, shiftVal_succ]
    rfl
  · obtain rfl : x = a.len + 2 := by omega
    rw [shiftVal_last, shiftVal_last, shiftVal_last]

variable (J : Finset (Fin n))

/-- The number of cells of the corner in each direction. -/
def cornerLen (m : ℕ) (l : Fin n) : ℕ :=
  if l ∈ J then m + 2 else 1

/-- The corner, functorially in the ordinal. -/
def corner : SimplexCategory ⥤ MultiSimplex n where
  obj m := box (cornerLen J m.len)
  map {a b} f := valueMap (fun l ↦ if l ∈ J then shiftVal f else id)
    (fun l ↦ by split_ifs; exacts [monotone_shiftVal f, monotone_id])
    (fun l ↦ by
      by_cases hl : l ∈ J
      · simp [cornerLen, hl, shiftVal_le]
      · simp [cornerLen, hl])
  map_id a := hom_ext_val fun l v ↦ by
    have hv := v.2
    rw [id_apply_val, valueMap_apply]
    by_cases hl : l ∈ J
    · simp only [cornerLen, hl, if_true, SimplexCategory.len_mk] at hv ⊢
      exact shiftVal_id (by omega)
    · simp [hl]
  map_comp f g := hom_ext_val fun l v ↦ by
    have hv := v.2
    rw [comp_apply_val, valueMap_apply, valueMap_apply, valueMap_apply]
    by_cases hl : l ∈ J
    · simp only [cornerLen, hl, if_true, SimplexCategory.len_mk] at hv ⊢
      exact shiftVal_comp f g (by omega)
    · simp [hl]

theorem corner_map_apply {a b : SimplexCategory} (f : a ⟶ b) {l : Fin n} (hl : l ∈ J)
    (v : Fin ((((corner J).obj a) l).len + 1)) :
    ((((corner J).map f) l).toOrderHom v : ℕ) = shiftVal f v := by
  show (if l ∈ J then shiftVal f else id) (v : ℕ) = _
  rw [if_pos hl]

variable {J}

/-- The maps into the corner inner in one of the directions. -/
def cross (J : Finset (Fin n)) (m : SimplexCategory) : Sieve ((corner J).obj m) where
  arrows _ f := ∃ a ∈ J, ∀ v, 1 ≤ ((f a).toOrderHom v : ℕ) ∧
    ((f a).toOrderHom v : ℕ) ≤ m.len + 1
  downward_closed {_ _ _} hf g :=
    let ⟨a, ha, h⟩ := hf
    ⟨a, ha, fun v ↦ h ((g a).toOrderHom v)⟩

/-- The maps of the cross whose values in one of the directions lie below those in another. -/
def apart (J : Finset (Fin n)) (m : SimplexCategory) : Sieve ((corner J).obj m) where
  arrows _ f := cross J m f ∧ ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧
    ∀ v w, ((f a).toOrderHom v : ℕ) ≤ ((f b).toOrderHom w : ℕ)
  downward_closed {_ _ _} hf g :=
    let ⟨hc, a, ha, b, hb, hab, h⟩ := hf
    ⟨(cross J m).downward_closed hc g, a, ha, b, hb, hab,
      fun v w ↦ h ((g a).toOrderHom v) ((g b).toOrderHom w)⟩

theorem apart_le_cross (m : SimplexCategory) : apart J m ≤ cross J m :=
  fun _ _ hf ↦ hf.1

theorem cross_comp_corner_map {a b : SimplexCategory} (φ : a ⟶ b) {Y : MultiSimplex n}
    (f : Y ⟶ (corner J).obj a) (hf : cross J a f) : cross J b (f ≫ (corner J).map φ) := by
  obtain ⟨l, hl, h⟩ := hf
  refine ⟨l, hl, fun v ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h v
  have e : (((f ≫ (corner J).map φ) l).toOrderHom v : ℕ) =
      shiftVal φ ((f l).toOrderHom v : ℕ) := corner_map_apply J φ hl _
  rw [e]
  obtain ⟨w, hw⟩ : ∃ w : Fin (a.len + 1), (w : ℕ) + 1 = ((f l).toOrderHom v : ℕ) :=
    ⟨⟨((f l).toOrderHom v : ℕ) - 1, by omega⟩, Nat.sub_add_cancel h₁⟩
  rw [← hw, shiftVal_succ]
  have := (φ.toOrderHom w).2
  omega

theorem apart_comp_corner_map {a b : SimplexCategory} (φ : a ⟶ b) {Y : MultiSimplex n}
    (f : Y ⟶ (corner J).obj a) (hf : apart J a f) : apart J b (f ≫ (corner J).map φ) := by
  obtain ⟨hc, l, hl, l', hl', hne, h⟩ := hf
  refine ⟨cross_comp_corner_map φ f hc, l, hl, l', hl', hne, fun v w ↦ ?_⟩
  rw [comp_apply_val, comp_apply_val, corner_map_apply J φ hl, corner_map_apply J φ hl']
  exact monotone_shiftVal φ (h v w)

/-- The cross modulo the maps lying apart, functorially in a simplex of the line. -/
noncomputable def cornerSet (J : Finset (Fin n)) :
    MultiSimplex 1 ⥤ (MultiSimplex n)ᵒᵖ ⥤ Type u where
  obj x := quotientSet.{u} (cross J (x 0)) (apart J (x 0))
  map φ := quotientPush ((corner J).map (φ 0)) (cross_comp_corner_map (φ 0))
    (apart_comp_corner_map (φ 0))
  map_id x := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    obtain ⟨_ | ⟨f, hf⟩⟩ := z
    · rfl
    · refine ULift.ext _ _ ?_
      show collapse _ _ (f ≫ (corner J).map (𝟙 (x 0))) (cross_comp_corner_map _ f hf.1) = _
      exact (collapse_congr (by rw [CategoryTheory.Functor.map_id, Category.comp_id]) _ hf.1).trans
        (collapse_eq_some _ _ hf.1 hf.2)
  map_comp {x y z} φ ψ := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    obtain ⟨_ | ⟨f, hf⟩⟩ := w
    · rfl
    · refine ULift.ext _ _ ?_
      show collapse _ _ (f ≫ (corner J).map (φ 0 ≫ ψ 0)) (cross_comp_corner_map _ f hf.1) =
        (collapse _ _ (f ≫ (corner J).map (φ 0)) (cross_comp_corner_map _ f hf.1)).bind _
      rw [collapse_bind _ (cross_comp_corner_map (ψ 0)) (apart_comp_corner_map (ψ 0))]
      exact collapse_congr (by rw [Functor.map_comp, Category.assoc]) _ _

/-! ### The arms -/

theorem len_lineThrough_obj (i : Fin n) (x : MultiSimplex 1) (l : Fin n) :
    (((lineThrough i).obj x) l).len = if l = i then (x 0).len else 1 := by
  rw [lineThrough_obj]
  simp [Function.update_apply]

/-- The values of an arm. -/
def armVal (J : Finset (Fin n)) (i : Fin n) (m : ℕ) (l : Fin n) (v : ℕ) : ℕ :=
  if l = i then v + 1 else if l ∈ J then v * (m + 2) else v

theorem monotone_armVal (J : Finset (Fin n)) (i : Fin n) (m : ℕ) (l : Fin n) :
    Monotone (armVal J i m l) := fun v w h ↦ by
  unfold armVal
  split_ifs
  · omega
  · exact Nat.mul_le_mul_right _ h
  · exact h

variable {i : Fin n}

/-- The line through a direction of the corner, as a map into it. -/
def arm (hi : i ∈ J) (x : MultiSimplex 1) : (lineThrough i).obj x ⟶ (corner J).obj (x 0) :=
  valueMap (armVal J i (x 0).len) (monotone_armVal J i (x 0).len) fun l ↦ by
    rw [len_lineThrough_obj]
    show armVal J i (x 0).len l _ ≤ cornerLen J (x 0).len l
    unfold armVal cornerLen
    by_cases h : l = i
    · subst h
      simp [hi]
    · by_cases h' : l ∈ J <;> simp [h, h']

theorem arm_apply (hi : i ∈ J) (x : MultiSimplex 1) (l : Fin n)
    (v : Fin ((((lineThrough i).obj x) l).len + 1)) :
    (((arm hi x) l).toOrderHom v : ℕ) = armVal J i (x 0).len l v :=
  rfl

theorem arm_naturality (hi : i ∈ J) {x y : MultiSimplex 1} (φ : x ⟶ y) :
    (lineThrough i).map φ ≫ arm hi y = arm hi x ≫ (corner J).map (φ 0) := by
  refine hom_ext_val fun l v ↦ ?_
  rw [comp_apply_val, comp_apply_val, arm_apply, lineThrough_map_apply]
  have hv : (v : ℕ) < (if l = i then (x 0).len else 1) + 1 :=
    v.2.trans_eq (congrArg (· + 1) (len_lineThrough_obj i x l))
  by_cases h : l = i
  · subst h
    rw [dif_pos rfl, corner_map_apply J _ hi, arm_apply]
    simp only [armVal, if_true]
    exact (shiftVal_succ (φ 0) _).symm
  · rw [dif_neg h]
    rw [if_neg h] at hv
    show _ = (if l ∈ J then shiftVal (φ 0) else id) (((arm hi x) l).toOrderHom v : ℕ)
    rw [arm_apply]
    by_cases h' : l ∈ J
    · simp only [armVal, h, h', if_true, if_false]
      rcases (Nat.le_one_iff_eq_zero_or_eq_one).1 (Nat.le_of_lt_succ hv) with e | e <;> rw [e]
      · simp [shiftVal_zero]
      · simp [shiftVal_last]
    · simp [armVal, h, h']

theorem cross_comp_arm (hi : i ∈ J) (x : MultiSimplex 1) {Y : MultiSimplex n}
    (g : Y ⟶ (lineThrough i).obj x) : cross J (x 0) (g ≫ arm hi x) :=
  ⟨i, hi, fun v ↦ by
    rw [comp_apply_val, arm_apply]
    have : (((g i).toOrderHom v : ℕ)) < (x 0).len + 1 := ((g i).toOrderHom v).2.trans_eq
      (congrArg (· + 1) ((len_lineThrough_obj i x i).trans (if_pos rfl)))
    simp only [armVal, if_true]
    omega⟩

/-- The corepresented diagrams of a line. -/
noncomputable abbrev lineSet (i : Fin n) :
    MultiSimplex 1 ⥤ (MultiSimplex n)ᵒᵖ ⥤ Type u where
  obj x := reprAt.{u} (op ((lineThrough i).obj x))
  map φ := Functor.whiskerRight (coyoneda.map ((lineThrough i).map φ).op.op) _
  map_id x := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine ULift.ext _ _ ?_
    show ((lineThrough i).map (𝟙 x)).op ≫ z.down = z.down
    rw [CategoryTheory.Functor.map_id, op_id, Category.id_comp]
  map_comp φ ψ := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine ULift.ext _ _ ?_
    show ((lineThrough i).map (φ ≫ ψ)).op ≫ z.down = _ ≫ _ ≫ z.down
    rw [Functor.map_comp, op_comp, Category.assoc]
    rfl

/-- The line through a direction of the corner, in the cross modulo the maps lying apart. -/
noncomputable def armSet (hi : i ∈ J) : lineSet.{u} i ⟶ cornerSet.{u} J where
  app x :=
    { app := fun a ↦ TypeCat.ofHom (X := (reprAt.{u} (op ((lineThrough i).obj x))).obj a)
        (Y := ((cornerSet.{u} J).obj x).obj a) fun g ↦
          ULift.up (collapse _ _ (g.down.unop ≫ arm hi x) (cross_comp_arm hi x _))
      naturality := fun a b h ↦ ConcreteCategory.hom_ext _ _ fun g ↦ by
        refine ULift.ext _ _ ?_
        show collapse _ _ ((h.unop ≫ g.down.unop) ≫ arm hi x) (cross_comp_arm hi x _) =
          (collapse _ _ (g.down.unop ≫ arm hi x) (cross_comp_arm hi x _)).bind _
        by_cases hT : apart J (x 0) (g.down.unop ≫ arm hi x)
        · rw [collapse_eq_none _ _ _ hT, collapse_eq_none _ _ _ (by
            rw [Category.assoc]; exact (apart J (x 0)).downward_closed hT _)]
          rfl
        · rw [collapse_eq_some _ _ _ hT]
          exact collapse_congr (Category.assoc _ _ _) _
            ((cross J (x 0)).downward_closed (cross_comp_arm hi x _) _) }
  naturality x y φ := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun g ↦ ?_)
    refine ULift.ext _ _ ?_
    show collapse _ _ ((g.down.unop ≫ (lineThrough i).map φ) ≫ arm hi y)
        (cross_comp_arm hi y _) =
      (collapse _ _ (g.down.unop ≫ arm hi x) (cross_comp_arm hi x _)).bind _
    rw [collapse_bind _ (cross_comp_corner_map (φ 0)) (apart_comp_corner_map (φ 0))]
    exact collapse_congr (by rw [Category.assoc, arm_naturality, Category.assoc]) _ _

end MultiSimplex

end Canon
