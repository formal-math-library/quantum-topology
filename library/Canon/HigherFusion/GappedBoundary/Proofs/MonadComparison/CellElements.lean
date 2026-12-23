import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellSteps

/-!
# Composites of elements over steps

For a presheaf over the cells of the walking right module with the product property, the elements
over steps compose along segments and along rows as in a strict 2-category: both compositions are
associative, have units and satisfy the interchange law.

## Main definitions

* `HigherFusion.CellElements.hcomp`, `vcomp`: the two composites of elements over steps.
* `HigherFusion.CellElements.face`: the faces of an element.

## Main results

* `HigherFusion.CellElements.hcomp_assoc`, `vcomp_assoc`, `vcomp_hcomp_interchange`
* `HigherFusion.CellElements.idStep_vcomp`, `vcomp_idStep`, `idStep_hcomp`
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace HigherFusion

namespace CellElements

open Canon (MultiSimplex)

variable {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} (p : D ⟶ rightModuleCells₂)

/-- An element over a step from `1` to `o` between words with `n` and `m` free letters. -/
def Shaped (x : D.obj (op (biIndex 1 1))) (o : Fin 3) (n m : ℕ) : Prop :=
  HasShape (p.app _ x) o n m

/-- The monad's object is not `0`. -/
theorem one_ne : (1 : Fin 3) ≠ 0 :=
  Fin.succ_ne_zero (0 : Fin 2)

/-- The face of an element between two vertices and two rows. -/
abbrev face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) : D.obj (op (biIndex 1 1)) :=
  D.map (cellFaceAt (K := biIndex a b) i j hij r s hrs).op y

/-- The grid of a face. -/
theorem gridOf_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    gridOf (p.app _ (face y i j hij r s hrs)) = MonadModulesCell.restrict (a := ⦋a⦌) (b := ⦋b⦌)
      (a' := ⦋1⦌) (b' := ⦋1⦌) (SimplexCategory.mkOfLe i j hij) (SimplexCategory.mkOfLe r s hrs)
      (gridOf (p.app _ y)) :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (p.naturality _) y)

/-- The first object of a face. -/
theorem face_obj_zero {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    (gridOf (p.app _ (face y i j hij r s hrs))).obj 0 = (gridOf (p.app _ y)).obj i := by
  rw [gridOf_face]
  rfl

/-- The second object of a face. -/
theorem face_obj_one {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    (gridOf (p.app _ (face y i j hij r s hrs))).obj 1 = (gridOf (p.app _ y)).obj j := by
  rw [gridOf_face]
  rfl

/-- The first word of a face. -/
theorem face_len_zero {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    stepLen (gridOf (p.app _ (face y i j hij r s hrs))) 0 =
      (gridOf (p.app _ y)).len r i j hij := by
  rw [gridOf_face]
  rfl

/-- The second word of a face. -/
theorem face_len_one {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    stepLen (gridOf (p.app _ (face y i j hij r s hrs))) 1 =
      (gridOf (p.app _ y)).len s i j hij := by
  rw [gridOf_face]
  rfl

/-- `z` is the composite of `x` and `y` along segments. -/
def IsHComp (x y z : D.obj (op (biIndex 1 1))) : Prop :=
  ∃ w : D.obj (op (biIndex 2 1)), face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x ∧
    face w 1 2 (by decide) 0 1 (Fin.zero_le _) = y ∧
    face w 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _) = z

/-- `z` is the composite of `x` followed by `y` along rows. -/
def IsVComp (x y z : D.obj (op (biIndex 1 1))) : Prop :=
  ∃ w : D.obj (op (biIndex 1 2)), face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x ∧
    face w 0 1 (Fin.zero_le _) 1 2 (by decide) = y ∧
    face w 0 1 (Fin.zero_le _) 0 2 (Fin.zero_le _) = z

/-- A face of a restriction is a face. -/
theorem face_map {a b a' b' : ℕ} (θ : ⦋a⦌ ⟶ ⦋a'⦌) (φ : ⦋b⦌ ⟶ ⦋b'⦌)
    (y : D.obj (op (biIndex a' b'))) (i j : Fin (a + 1)) (hij : i ≤ j) (r s : Fin (b + 1))
    (hrs : r ≤ s) :
    face (D.map (biHom (K := biIndex a' b') θ φ).op y) i j hij r s hrs =
      face y (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone hij) (φ.toOrderHom r)
        (φ.toOrderHom s) (φ.toOrderHom.monotone hrs) := by
  refine ((ConcreteCategory.congr_hom (D.map_comp _ _) y).symm).trans ?_
  refine congrArg (fun f => D.map (Quiver.Hom.op f) y) (funext fun k => ?_)
  fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _

/-- Adjacent faces of an element compose along segments. -/
theorem isHComp_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j k : Fin (a + 1)) (hij : i ≤ j)
    (hjk : j ≤ k) (r s : Fin (b + 1)) (hrs : r ≤ s) :
    IsHComp (face y i j hij r s hrs) (face y j k hjk r s hrs)
      (face y i k (hij.trans hjk) r s hrs) :=
  ⟨D.map (biHom (K := biIndex a b) (SimplexCategory.mkOfLeComp i j k hij hjk)
    (SimplexCategory.mkOfLe r s hrs)).op y, face_map _ _ _ _ _ _ _ _ _, face_map _ _ _ _ _ _ _ _ _,
    face_map _ _ _ _ _ _ _ _ _⟩

/-- Adjacent faces of an element compose along rows. -/
theorem isVComp_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s t : Fin (b + 1)) (hrs : r ≤ s) (hst : s ≤ t) :
    IsVComp (face y i j hij r s hrs) (face y i j hij s t hst)
      (face y i j hij r t (hrs.trans hst)) :=
  ⟨D.map (biHom (K := biIndex a b) (SimplexCategory.mkOfLe i j hij)
    (SimplexCategory.mkOfLeComp r s t hrs hst)).op y, face_map _ _ _ _ _ _ _ _ _,
    face_map _ _ _ _ _ _ _ _ _, face_map _ _ _ _ _ _ _ _ _⟩

variable {p} (hp : IsProductOverSteps p)

include hp

/-- Elements over equal cells with equal steps are equal. -/
theorem eq_of_app_eq {a b : ℕ} {y y' : D.obj (op (biIndex a b))} (e : p.app _ y = p.app _ y')
    (hs : ∀ (i : Fin a) (r : Fin b), D.map (stepAt (K := biIndex a b) i r).op y =
      D.map (stepAt (K := biIndex a b) i r).op y') : y = y' :=
  (hp (biIndex a b) (p.app _ y) (fun i r => D.map (stepAt (K := biIndex a b) i r).op y)
    fun _ _ => ConcreteCategory.congr_hom (p.naturality _) y).unique
      ⟨rfl, fun _ _ => rfl⟩ ⟨e.symm, fun i r => (hs i r).symm⟩

/-- **An element with a segment and a step is determined by its steps.** -/
theorem eq_of_steps {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y y' : D.obj (op (biIndex a b))}
    (hs : ∀ (i : Fin a) (r : Fin b), D.map (stepAt (K := biIndex a b) i r).op y =
      D.map (stepAt (K := biIndex a b) i r).op y') : y = y' :=
  eq_of_app_eq hp (eq_of_stepAt_eq ha hb fun i r =>
    ((ConcreteCategory.congr_hom (p.naturality _) y).symm.trans
      ((congrArg (p.app _) (hs i r)).trans
        (ConcreteCategory.congr_hom (p.naturality _) y')))) hs

/-- **Elements over steps that fit together form an element.** -/
theorem exists_of_steps {a b : ℕ} (hb : 0 < b) (x : Fin a → Fin b → D.obj (op (biIndex 1 1)))
    (o : Fin (a + 1) → Fin 3) (ho : ∀ i, o i ≠ 0)
    (h₀ : ∀ i r, (gridOf (p.app _ (x i r))).obj 0 = o i.castSucc)
    (h₁ : ∀ i r, (gridOf (p.app _ (x i r))).obj 1 = o i.succ)
    (hrow : ∀ i (r s : Fin b), (r : ℕ) + 1 = s →
      stepLen (gridOf (p.app _ (x i r))) 1 = stepLen (gridOf (p.app _ (x i s))) 0) :
    ∃ y : D.obj (op (biIndex a b)), (gridOf (p.app _ y)).obj = o ∧
      ∀ (i : Fin a) (r : Fin b), D.map (stepAt (K := biIndex a b) i r).op y = x i r := by
  obtain ⟨w, hw, hs⟩ := exists_cell_of_steps hb (fun i r => p.app _ (x i r)) o ho h₀ h₁ hrow
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := hp (biIndex a b) w x fun i r => (hs i r).symm
  exact ⟨y, (congrArg (fun v => (gridOf v).obj) hy).trans hw, hy'⟩

omit hp in
/-- A shaped step starts at `1`. -/
theorem Shaped.obj_zero {x : D.obj (op (biIndex 1 1))} {o n m} (h : Shaped p x o n m) :
    (gridOf (p.app _ x)).obj 0 = 1 :=
  h.1

omit hp in
/-- A shaped step ends at its object. -/
theorem Shaped.obj_one {x : D.obj (op (biIndex 1 1))} {o n m} (h : Shaped p x o n m) :
    (gridOf (p.app _ x)).obj 1 = o :=
  h.2.1

omit hp in
/-- The length of the first word of a shaped step. -/
theorem Shaped.len_zero {x : D.obj (op (biIndex 1 1))} {o n m} (h : Shaped p x o n m) :
    stepLen (gridOf (p.app _ x)) 0 = n + if o = 2 then 1 else 0 := by
  have e : stepLen (gridOf (p.app _ x)) 0 -
    (if (gridOf (p.app _ x)).obj 1 = 2 then 1 else 0) = n := h.2.2.1
  rw [h.obj_one] at e
  split_ifs at e ⊢ with ho
  · have := stepLen_pos h.obj_zero (h.obj_one.trans ho) 0
    omega
  · omega

omit hp in
/-- The length of the second word of a shaped step. -/
theorem Shaped.len_one {x : D.obj (op (biIndex 1 1))} {o n m} (h : Shaped p x o n m) :
    stepLen (gridOf (p.app _ x)) 1 = m + if o = 2 then 1 else 0 := by
  have e : stepLen (gridOf (p.app _ x)) 1 -
    (if (gridOf (p.app _ x)).obj 1 = 2 then 1 else 0) = m := h.2.2.2
  rw [h.obj_one] at e
  split_ifs at e ⊢ with ho
  · have := stepLen_pos h.obj_zero (h.obj_one.trans ho) 1
    omega
  · omega

omit hp in
/-- A shape from the objects and the lengths of the rows. -/
theorem shaped_mk {x : D.obj (op (biIndex 1 1))} {o n m}
    (h₀ : (gridOf (p.app _ x)).obj 0 = 1) (h₁ : (gridOf (p.app _ x)).obj 1 = o)
    (hn : stepLen (gridOf (p.app _ x)) 0 = n + if o = 2 then 1 else 0)
    (hm : stepLen (gridOf (p.app _ x)) 1 = m + if o = 2 then 1 else 0) : Shaped p x o n m := by
  refine ⟨h₀, h₁, ?_, ?_⟩
  · change stepLen (gridOf (p.app _ x)) 0 -
      (if (gridOf (p.app _ x)).obj 1 = 2 then 1 else 0) = n
    rw [h₁, hn, Nat.add_sub_cancel]
  · change stepLen (gridOf (p.app _ x)) 1 -
      (if (gridOf (p.app _ x)).obj 1 = 2 then 1 else 0) = m
    rw [h₁, hm, Nat.add_sub_cancel]

/-- Composites along segments are unique. -/
theorem IsHComp.unique {x y z z' : D.obj (op (biIndex 1 1))} (h : IsHComp x y z)
    (h' : IsHComp x y z') : z = z' := by
  obtain ⟨w, h₀, h₁, rfl⟩ := h
  obtain ⟨w', h₀', h₁', rfl⟩ := h'
  rw [eq_of_steps hp (by decide) (by decide) (y := w) (y' := w') fun i r => by
    obtain rfl : r = 0 := Subsingleton.elim _ _
    fin_cases i
    exacts [h₀.trans h₀'.symm, h₁.trans h₁'.symm]]

/-- Composites along rows are unique. -/
theorem IsVComp.unique {x y z z' : D.obj (op (biIndex 1 1))} (h : IsVComp x y z)
    (h' : IsVComp x y z') : z = z' := by
  obtain ⟨w, h₀, h₁, rfl⟩ := h
  obtain ⟨w', h₀', h₁', rfl⟩ := h'
  rw [eq_of_steps hp (by decide) (by decide) (y := w) (y' := w') fun i r => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases r
    exacts [h₀.trans h₀'.symm, h₁.trans h₁'.symm]]

open Classical in
omit hp in
/-- The composite along segments, and the first argument if there is none. -/
def hcomp (x y : D.obj (op (biIndex 1 1))) : D.obj (op (biIndex 1 1)) :=
  if h : ∃ z, IsHComp x y z then h.choose else x

open Classical in
omit hp in
/-- The composite along rows, and the first argument if there is none. -/
def vcomp (x y : D.obj (op (biIndex 1 1))) : D.obj (op (biIndex 1 1)) :=
  if h : ∃ z, IsVComp x y z then h.choose else x

/-- The chosen composite along segments is any composite. -/
theorem IsHComp.hcomp_eq {x y z : D.obj (op (biIndex 1 1))} (h : IsHComp x y z) :
    hcomp x y = z := by
  have hex : ∃ z, IsHComp x y z := ⟨z, h⟩
  rw [hcomp, dif_pos hex]
  exact IsHComp.unique hp hex.choose_spec h

/-- The chosen composite along rows is any composite. -/
theorem IsVComp.vcomp_eq {x y z : D.obj (op (biIndex 1 1))} (h : IsVComp x y z) :
    vcomp x y = z := by
  have hex : ∃ z, IsVComp x y z := ⟨z, h⟩
  rw [vcomp, dif_pos hex]
  exact IsVComp.unique hp hex.choose_spec h

/-- The composite of two faces along segments is the face. -/
theorem hcomp_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j k : Fin (a + 1)) (hij : i ≤ j)
    (hjk : j ≤ k) (r s : Fin (b + 1)) (hrs : r ≤ s) :
    hcomp (face y i j hij r s hrs) (face y j k hjk r s hrs) =
      face y i k (hij.trans hjk) r s hrs :=
  (isHComp_face y i j k hij hjk r s hrs).hcomp_eq hp

/-- The composite of two faces along rows is the face. -/
theorem vcomp_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s t : Fin (b + 1)) (hrs : r ≤ s) (hst : s ≤ t) :
    vcomp (face y i j hij r s hrs) (face y i j hij s t hst) =
      face y i j hij r t (hrs.trans hst) :=
  (isVComp_face y i j hij r s t hrs hst).vcomp_eq hp

/-- Composable elements have a composite along segments. -/
theorem exists_hcomp {x y : D.obj (op (biIndex 1 1))} {o n m n' m'} (hx : Shaped p x 1 n m)
    (hy : Shaped p y o n' m') :
    ∃ w : D.obj (op (biIndex 2 1)), face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x ∧
      face w 1 2 (by decide) 0 1 (Fin.zero_le _) = y := by
  obtain ⟨w, -, hw⟩ := exists_of_steps hp Nat.one_pos (a := 2) (fun i _ => ![x, y] i) ![1, 1, o]
    (fun i => by
      fin_cases i
      exacts [one_ne, one_ne, hy.obj_one ▸ gridOf_obj_ne_zero _ _])
    (fun i _ => by fin_cases i; exacts [hx.obj_zero, hy.obj_zero])
    (fun i _ => by fin_cases i; exacts [hx.obj_one, hy.obj_one])
    (fun i r s h => by omega)
  exact ⟨w, hw 0 0, hw 1 0⟩

/-- The shape of a composite along segments. -/
theorem Shaped.hcomp {x y : D.obj (op (biIndex 1 1))} {o n m n' m'} (hx : Shaped p x 1 n m)
    (hy : Shaped p y o n' m') : Shaped p (hcomp x y) o (n + n') (m + m') := by
  obtain ⟨w, rfl, rfl⟩ := exists_hcomp hp hx hy
  rw [hcomp_face hp]
  have l₀ := (gridOf (p.app _ w)).len_add 0 0 1 2
    (Fin.zero_le _) (by decide)
  have l₁ := (gridOf (p.app _ w)).len_add 1 0 1 2
    (Fin.zero_le _) (by decide)
  have a₀ := hx.len_zero
  have a₁ := hx.len_one
  have b₀ := hy.len_zero
  have b₁ := hy.len_one
  simp only [face_len_zero, face_len_one, show ((1 : Fin 3) = 2) = False by decide, if_false,
    Nat.add_zero] at a₀ a₁ b₀ b₁
  refine shaped_mk ?_ ?_ ?_ ?_
  · exact (face_obj_zero _ _ _ _ _ _ _ _).trans ((face_obj_zero _ _ _ _ _ _ _ _).symm.trans
      hx.obj_zero)
  · exact (face_obj_one _ _ _ _ _ _ _ _).trans ((face_obj_one _ _ _ _ _ _ _ _).symm.trans
      hy.obj_one)
  · rw [face_len_zero]
    omega
  · rw [face_len_one]
    omega

/-- Composable elements have a composite along rows. -/
theorem exists_vcomp {x y : D.obj (op (biIndex 1 1))} {o n m q} (hx : Shaped p x o n m)
    (hy : Shaped p y o m q) :
    ∃ w : D.obj (op (biIndex 1 2)), face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x ∧
      face w 0 1 (Fin.zero_le _) 1 2 (by decide) = y := by
  obtain ⟨w, -, hw⟩ := exists_of_steps hp Nat.two_pos (a := 1) (fun _ r => ![x, y] r) ![1, o]
    (fun i => by
      fin_cases i
      exacts [one_ne, hy.obj_one ▸ gridOf_obj_ne_zero _ _])
    (fun i r => by fin_cases i; fin_cases r; exacts [hx.obj_zero, hy.obj_zero])
    (fun i r => by fin_cases i; fin_cases r; exacts [hx.obj_one, hy.obj_one])
    (fun i r s h => by
      obtain rfl : r = 0 := Fin.ext (by omega)
      obtain rfl : s = 1 := Fin.ext (by omega)
      exact hx.len_one.trans hy.len_zero.symm)
  exact ⟨w, hw 0 0, hw 0 1⟩

/-- The shape of a composite along rows. -/
theorem Shaped.vcomp {x y : D.obj (op (biIndex 1 1))} {o n m q} (hx : Shaped p x o n m)
    (hy : Shaped p y o m q) : Shaped p (vcomp x y) o n q := by
  obtain ⟨w, rfl, rfl⟩ := exists_vcomp hp hx hy
  rw [vcomp_face hp]
  exact shaped_mk
    ((face_obj_zero _ _ _ _ _ _ _ _).trans ((face_obj_zero _ _ _ _ _ _ _ _).symm.trans hx.obj_zero))
    ((face_obj_one _ _ _ _ _ _ _ _).trans ((face_obj_one _ _ _ _ _ _ _ _).symm.trans hx.obj_one))
    ((face_len_zero _ _ _ _ _ _ _ _).trans
      ((face_len_zero _ _ _ _ _ _ _ _).symm.trans hx.len_zero))
    ((face_len_one _ _ _ _ _ _ _ _).trans
      ((face_len_one _ _ _ _ _ _ _ _).symm.trans hy.len_one))

/-- Composition along segments is associative. -/
theorem hcomp_assoc {x y z : D.obj (op (biIndex 1 1))} {o n m n' m' n'' m''}
    (hx : Shaped p x 1 n m) (hy : Shaped p y 1 n' m') (hz : Shaped p z o n'' m'') :
    hcomp (hcomp x y) z = hcomp x (hcomp y z) := by
  obtain ⟨w, -, hw⟩ := exists_of_steps hp Nat.one_pos (a := 3) (fun i _ => ![x, y, z] i)
    ![1, 1, 1, o]
    (fun i => by
      fin_cases i
      exacts [one_ne, one_ne, one_ne, hz.obj_one ▸ gridOf_obj_ne_zero _ _])
    (fun i _ => by fin_cases i; exacts [hx.obj_zero, hy.obj_zero, hz.obj_zero])
    (fun i _ => by fin_cases i; exacts [hx.obj_one, hy.obj_one, hz.obj_one])
    (fun i r s h => by omega)
  have e₀ : face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x := hw 0 0
  have e₁ : face w 1 2 (by decide) 0 1 (Fin.zero_le _) = y := hw 1 0
  have e₂ : face w 2 3 (by decide) 0 1 (Fin.zero_le _) = z := hw 2 0
  rw [← e₀, ← e₁, ← e₂, hcomp_face hp, hcomp_face hp, hcomp_face hp, hcomp_face hp]

/-- Composition along rows is associative. -/
theorem vcomp_assoc {x y z : D.obj (op (biIndex 1 1))} {o n m q t} (hx : Shaped p x o n m)
    (hy : Shaped p y o m q) (hz : Shaped p z o q t) :
    vcomp (vcomp x y) z = vcomp x (vcomp y z) := by
  obtain ⟨w, -, hw⟩ := exists_of_steps hp (by decide : 0 < 3) (a := 1) (fun _ r => ![x, y, z] r)
    ![1, o]
    (fun i => by
      fin_cases i
      exacts [one_ne, hz.obj_one ▸ gridOf_obj_ne_zero _ _])
    (fun i r => by fin_cases i; fin_cases r; exacts [hx.obj_zero, hy.obj_zero, hz.obj_zero])
    (fun i r => by fin_cases i; fin_cases r; exacts [hx.obj_one, hy.obj_one, hz.obj_one])
    (fun i r s h => by
      fin_cases r
      · obtain rfl : s = 1 := Fin.ext (by simp at h ⊢; omega)
        exact hx.len_one.trans hy.len_zero.symm
      · obtain rfl : s = 2 := Fin.ext (by simp at h ⊢; omega)
        exact hy.len_one.trans hz.len_zero.symm
      · exact absurd h (by simp; omega))
  have e₀ : face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x := hw 0 0
  have e₁ : face w 0 1 (Fin.zero_le _) 1 2 (by decide) = y := hw 0 1
  have e₂ : face w 0 1 (Fin.zero_le _) 2 3 (by decide) = z := hw 0 2
  rw [← e₀, ← e₁, ← e₂, vcomp_face hp, vcomp_face hp, vcomp_face hp, vcomp_face hp]

/-- **The interchange law.** -/
theorem vcomp_hcomp_interchange {x x' y y' : D.obj (op (biIndex 1 1))} {o n m q n' m' q'}
    (hx : Shaped p x 1 n m) (hx' : Shaped p x' 1 m q) (hy : Shaped p y o n' m')
    (hy' : Shaped p y' o m' q') :
    vcomp (hcomp x y) (hcomp x' y') = hcomp (vcomp x x') (vcomp y y') := by
  obtain ⟨w, -, hw⟩ := exists_of_steps hp Nat.two_pos (a := 2)
    (fun i r => ![![x, x'], ![y, y']] i r) ![1, 1, o]
    (fun i => by
      fin_cases i
      exacts [one_ne, one_ne, hy.obj_one ▸ gridOf_obj_ne_zero _ _])
    (fun i r => by
      fin_cases i <;> fin_cases r
      exacts [hx.obj_zero, hx'.obj_zero, hy.obj_zero, hy'.obj_zero])
    (fun i r => by
      fin_cases i <;> fin_cases r
      exacts [hx.obj_one, hx'.obj_one, hy.obj_one, hy'.obj_one])
    (fun i r s h => by
      obtain rfl : r = 0 := Fin.ext (by omega)
      obtain rfl : s = 1 := Fin.ext (by omega)
      fin_cases i
      exacts [hx.len_one.trans hx'.len_zero.symm, hy.len_one.trans hy'.len_zero.symm])
  have e₀ : face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x := hw 0 0
  have e₁ : face w 0 1 (Fin.zero_le _) 1 2 (by decide) = x' := hw 0 1
  have e₂ : face w 1 2 (by decide) 0 1 (Fin.zero_le _) = y := hw 1 0
  have e₃ : face w 1 2 (by decide) 1 2 (by decide) = y' := hw 1 1
  rw [← e₀, ← e₁, ← e₂, ← e₃, hcomp_face hp, hcomp_face hp, vcomp_face hp, vcomp_face hp,
    vcomp_face hp, hcomp_face hp]

omit hp in
/-- The whole of an element over a step is the element. -/
theorem face_self (x : D.obj (op (biIndex 1 1))) :
    face x 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x := by
  have e : cellFaceAt (K := biIndex 1 1) (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) (0 : Fin 2)
      (1 : Fin 2) (Fin.zero_le _) = 𝟙 (biIndex 1 1) := funext fun k => by
    fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _
  change D.map (Quiver.Hom.op (cellFaceAt (K := biIndex 1 1) _ _ _ _ _ _)) x = x
  rw [e, op_id, D.map_id]
  rfl

omit hp in
/-- A face between a row and itself is an identity. -/
theorem isIdentityStep_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1))
    (hij : i ≤ j) (r : Fin (b + 1)) : IsIdentityStep (face y i j hij r r le_rfl) := by
  refine ⟨D.map (biHom (K := biIndex a b) (SimplexCategory.mkOfLe i j hij)
    (SimplexCategory.const ⦋0⦌ ⦋b⦌ r)).op y, ?_⟩
  refine ((ConcreteCategory.congr_hom (D.map_comp _ _) y).symm).trans ?_
  refine congrArg (fun f => D.map (Quiver.Hom.op f) y) (funext fun k => ?_)
  fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _

omit hp in
/-- The row of an identity. -/
theorem exists_row_of_isIdentityStep {e : D.obj (op (biIndex 1 1))} (he : IsIdentityStep e) :
    ∃ x : D.obj (op (biIndex 1 0)),
      D.map (biHom (K := biIndex 1 0) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op x = e ∧
        (gridOf (p.app _ x)).obj = (gridOf (p.app _ e)).obj ∧
        ∀ r, stepLen (gridOf (p.app _ e)) r = (gridOf (p.app _ x)).len 0 0 1 (Fin.zero_le _) := by
  obtain ⟨x, rfl⟩ := he
  have h := congrArg gridOf (ConcreteCategory.congr_hom
    (p.naturality (biHom (K := biIndex 1 0) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) x)
  exact ⟨x, rfl, (congrArg MonadModulesCell.obj h).symm, fun r => congrArg (fun v => stepLen v r) h⟩

/-- An identity is determined by its objects and its word. -/
theorem isIdentityStep_ext {e e' : D.obj (op (biIndex 1 1))} (he : IsIdentityStep e)
    (he' : IsIdentityStep e') (ho : (gridOf (p.app _ e)).obj = (gridOf (p.app _ e')).obj)
    (hl : stepLen (gridOf (p.app _ e)) 0 = stepLen (gridOf (p.app _ e')) 0) : e = e' := by
  obtain ⟨x, rfl, hx, hxl⟩ := exists_row_of_isIdentityStep (p := p) he
  obtain ⟨x', rfl, hx', hxl'⟩ := exists_row_of_isIdentityStep (p := p) he'
  rw [eq_of_app_eq hp (a := 1) (b := 0) (y := x) (y' := x') (Subtype.ext
    (grid_eq_of_successive (a := 1) (b := 0) ((hx.trans ho).trans hx'.symm)
      (fun (r : Fin 1) (i : Fin 1) => by
        obtain rfl : r = 0 := Subsingleton.elim _ _
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact (hxl 0).symm.trans (hl.trans (hxl' 0))) fun _ (r : Fin 0) => r.elim0))
        fun _ r => r.elim0]

/-- Identities of the same shape are equal. -/
theorem eq_of_isIdentityStep {e e' : D.obj (op (biIndex 1 1))} {o n} (he : IsIdentityStep e)
    (he' : IsIdentityStep e') (h : Shaped p e o n n) (h' : Shaped p e' o n n) : e = e' :=
  isIdentityStep_ext hp he he'
    (funext fun k => by
      fin_cases k
      exacts [h.obj_zero.trans h'.obj_zero.symm, h.obj_one.trans h'.obj_one.symm])
    (h.len_zero.trans h'.len_zero.symm)

/-- **Every word has an identity.** -/
theorem exists_identity {o : Fin 3} (ho : o ≠ 0) (n : ℕ) :
    ∃ e : D.obj (op (biIndex 1 1)), IsIdentityStep e ∧ Shaped p e o n n := by
  let S : StepData 1 0 :=
    { obj := fun i => if i = 0 then 1 else o
      obj_ne_zero := fun i _ => by
        split_ifs
        exacts [Fin.succ_ne_zero (0 : Fin 2), ho]
      obj_le := fun i hi => by
        obtain rfl : i = 0 := by omega
        simp only [if_true, Nat.zero_add, Nat.one_ne_zero, if_false]
        revert ho
        revert o
        decide
      len := fun _ _ => n + if o = 2 then 1 else 0
      map := fun _ _ => id
      map_lt := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      map_mono := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      len_pos := fun i hi r _ _ h => by
        obtain rfl : i = 0 := by omega
        rw [if_pos (by simpa using h)]
        omega
      map_last := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      len_idle := fun i hi _ _ h => by
        obtain rfl : i = 0 := by omega
        exact absurd (h : (if (0 : ℕ) = 0 then (1 : Fin 3) else o) = 2) (by simp) }
  let w : rightModuleCells₂.obj (op (biIndex 1 0)) :=
    ⟨S.cell, fun i => S.obj_ne_zero i (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨x, ⟨hx, -⟩, -⟩ := hp (biIndex 1 0) w (fun _ r => r.elim0) fun _ r => r.elim0
  let e := D.map (biHom (K := biIndex 1 0) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op x
  have he : IsIdentityStep e := ⟨x, rfl⟩
  have g := congrArg gridOf (ConcreteCategory.congr_hom
    (p.naturality (biHom (K := biIndex 1 0) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) x)
  have hl : ∀ r, stepLen (gridOf (p.app _ e)) r = n + if o = 2 then 1 else 0 := fun r => by
    refine (congrArg (fun v => stepLen v r) g).trans ?_
    refine (congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) =>
      (gridOf v).len 0 0 1 (Fin.zero_le _)) hx).trans ?_
    exact S.cell_len 0 0 (Fin.zero_le _)
  refine ⟨e, he, shaped_mk ?_ ?_ (hl 0) (hl 1)⟩
  · exact (congrArg (fun v => v.obj 0) g).trans
      (congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).obj 0) hx)
  · exact (congrArg (fun v => v.obj 1) g).trans
      (congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).obj 1) hx)

/-- An identity is a left unit for composition along rows. -/
theorem idStep_vcomp {e x : D.obj (op (biIndex 1 1))} {o n m} (he : IsIdentityStep e)
    (hs : Shaped p e o n n) (hx : Shaped p x o n m) : vcomp e x = x := by
  have h := vcomp_face hp x 0 1 (Fin.zero_le _) 0 0 1 le_rfl (Fin.zero_le _)
  have e' : face x 0 1 (Fin.zero_le _) 0 0 le_rfl = e :=
    eq_of_isIdentityStep hp (isIdentityStep_face _ _ _ _ _) he (shaped_mk
      ((face_obj_zero _ _ _ _ _ _ _ _).trans hx.obj_zero)
      ((face_obj_one _ _ _ _ _ _ _ _).trans hx.obj_one)
      ((face_len_zero _ _ _ _ _ _ _ _).trans hx.len_zero)
      ((face_len_one _ _ _ _ _ _ _ _).trans hx.len_zero)) hs
  rwa [e', face_self] at h

/-- An identity is a right unit for composition along rows. -/
theorem vcomp_idStep {e x : D.obj (op (biIndex 1 1))} {o n m} (he : IsIdentityStep e)
    (hs : Shaped p e o m m) (hx : Shaped p x o n m) : vcomp x e = x := by
  have h := vcomp_face hp x 0 1 (Fin.zero_le _) 0 1 1 (Fin.zero_le _) le_rfl
  have e' : face x 0 1 (Fin.zero_le _) 1 1 le_rfl = e :=
    eq_of_isIdentityStep hp (isIdentityStep_face _ _ _ _ _) he (shaped_mk
      ((face_obj_zero _ _ _ _ _ _ _ _).trans hx.obj_zero)
      ((face_obj_one _ _ _ _ _ _ _ _).trans hx.obj_one)
      ((face_len_zero _ _ _ _ _ _ _ _).trans hx.len_one)
      ((face_len_one _ _ _ _ _ _ _ _).trans hx.len_one)) hs
  rwa [e', face_self] at h

/-- Over the identity of the monad's object the face is the identity of the empty word. -/
theorem face_segments_refl {a b : ℕ} {y : D.obj (op (biIndex a b))} {i : Fin (a + 1)}
    (hi : (gridOf (p.app _ y)).obj i = 1) (r s : Fin (b + 1)) (hrs : r ≤ s)
    {e : D.obj (op (biIndex 1 1))} (he : IsIdentityStep e) (hs : Shaped p e 1 0 0) :
    face y i i le_rfl r s hrs = e := by
  have hle : ∀ {x : D.obj (op (biIndex 0 1))}
      {x' : D.obj (op (biIndex 0 1))}, (gridOf (p.app _ x)).obj 0 = (gridOf (p.app _ x')).obj 0 →
      x = x' := fun h => eq_of_app_eq hp (Subtype.ext (grid_eq_of_successive (a := 0) (b := 1)
        (funext fun (k : Fin 1) => by
          obtain rfl : k = 0 := Subsingleton.elim _ _
          exact h) (fun _ (k : Fin 0) => k.elim0) fun (k : Fin 0) _ => k.elim0)) fun k _ => k.elim0
  -- the identity of the empty word is degenerate in both directions
  have key : face (face e 0 0 le_rfl 0 1 (Fin.zero_le _)) 0 1 (Fin.zero_le _) 0 0 le_rfl = e :=
    eq_of_isIdentityStep hp (isIdentityStep_face _ _ _ _ _) he (shaped_mk
      ((face_obj_zero _ _ _ _ _ _ _ _).trans ((face_obj_zero _ _ _ _ _ _ _ _).trans hs.obj_zero))
      ((face_obj_one _ _ _ _ _ _ _ _).trans ((face_obj_one _ _ _ _ _ _ _ _).trans hs.obj_zero))
      ((face_len_zero _ _ _ _ _ _ _ _).trans ((face_len_zero _ _ _ _ _ _ _ _).trans
        ((MonadModulesCell.len_self _ _ _).trans (by simp))))
      ((face_len_one _ _ _ _ _ _ _ _).trans ((face_len_zero _ _ _ _ _ _ _ _).trans
        ((MonadModulesCell.len_self _ _ _).trans (by simp))))) hs
  let ι : biIndex 1 1 ⟶ biIndex 0 1 :=
    biHom (K := biIndex 0 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)
  let zy : D.obj (op (biIndex 0 1)) := D.map (biHom (K := biIndex a b)
    (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) (SimplexCategory.mkOfLe r s hrs)).op y
  let ze : D.obj (op (biIndex 0 1)) := D.map (biHom (K := biIndex 1 1)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.mkOfLe 0 0 le_rfl)).op e
  have hy : D.map ι.op zy = face y i i le_rfl r s hrs := by
    refine ((ConcreteCategory.congr_hom (D.map_comp _ _) y).symm).trans ?_
    refine congrArg (fun f => D.map (Quiver.Hom.op f) y) (funext fun k => ?_)
    fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _
  have he' : D.map ι.op ze = e := by
    refine Eq.trans ?_ key
    refine ((ConcreteCategory.congr_hom (D.map_comp _ _) e).symm).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (D.map_comp _ _) e)
    refine congrArg (fun f => D.map (Quiver.Hom.op f) e) (funext fun k => ?_)
    fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _
  rw [← hy, ← he', hle (x := zy) (x' := ze)]
  have gy := congrArg gridOf (ConcreteCategory.congr_hom (p.naturality (biHom (K := biIndex a b)
    (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) (SimplexCategory.mkOfLe r s hrs)).op) y)
  have ge := congrArg gridOf (ConcreteCategory.congr_hom (p.naturality (biHom (K := biIndex 1 1)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.mkOfLe 0 0 le_rfl)).op) e)
  exact ((congrArg (fun v => MonadModulesCell.obj v 0) gy).trans (hi.trans hs.obj_zero.symm)).trans
    (congrArg (fun v => MonadModulesCell.obj v 0) ge).symm

/-- The identity of the empty word is a left unit for composition along segments. -/
theorem idStep_hcomp {e x : D.obj (op (biIndex 1 1))} {o n m} (he : IsIdentityStep e)
    (hs : Shaped p e 1 0 0) (hx : Shaped p x o n m) : hcomp e x = x := by
  have h := hcomp_face hp x 0 0 1 le_rfl (Fin.zero_le _) 0 1 (Fin.zero_le _)
  rwa [face_segments_refl hp hx.obj_zero 0 1 (Fin.zero_le _) he hs, face_self] at h

/-- A composite of identities along segments is an identity. -/
theorem isIdentityStep_hcomp {e e' : D.obj (op (biIndex 1 1))} {o n n'} (he : IsIdentityStep e)
    (hs : Shaped p e 1 n n) (he' : IsIdentityStep e') (hs' : Shaped p e' o n' n') :
    IsIdentityStep (hcomp e e') := by
  obtain ⟨w, rfl, rfl⟩ := exists_hcomp hp hs hs'
  rw [hcomp_face hp]
  let w' : D.obj (op (biIndex 2 1)) :=
    D.map (biHom (K := biIndex 2 1) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)).op w
  have h₀ : face w' 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
      face w 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) := by
    rw [face_map]
    exact isIdentityStep_ext hp (isIdentityStep_face _ _ _ _ _) he
      (funext fun k => by
        fin_cases k
        · exact (face_obj_zero _ _ _ _ _ _ _ _).trans (face_obj_zero _ _ _ _ _ _ _ _).symm
        · exact (face_obj_one _ _ _ _ _ _ _ _).trans (face_obj_one _ _ _ _ _ _ _ _).symm)
      ((face_len_zero _ _ _ _ _ _ _ _).trans (face_len_zero _ _ _ _ _ _ _ _).symm)
  have h₁ : face w' 1 2 (by decide) 0 1 (Fin.zero_le _) =
      face w 1 2 (by decide) 0 1 (Fin.zero_le _) := by
    rw [face_map]
    exact isIdentityStep_ext hp (isIdentityStep_face _ _ _ _ _) he'
      (funext fun k => by
        fin_cases k
        · exact (face_obj_zero _ _ _ _ _ _ _ _).trans (face_obj_zero _ _ _ _ _ _ _ _).symm
        · exact (face_obj_one _ _ _ _ _ _ _ _).trans (face_obj_one _ _ _ _ _ _ _ _).symm)
      ((face_len_zero _ _ _ _ _ _ _ _).trans (face_len_zero _ _ _ _ _ _ _ _).symm)
  have e : w' = w := eq_of_steps hp (by decide) (by decide) fun i r => by
    obtain rfl : r = 0 := Subsingleton.elim _ _
    fin_cases i
    exacts [h₀, h₁]
  rw [← e, face_map]
  exact isIdentityStep_face _ _ _ _ _

end CellElements

end HigherFusion
