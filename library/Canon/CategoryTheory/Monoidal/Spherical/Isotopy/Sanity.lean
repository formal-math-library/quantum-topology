import Canon.CategoryTheory.Monoidal.Spherical.Isotopy

noncomputable section

namespace CategoryTheory.PivotalIsotopySanity

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm
open CategoryTheory.PivotalIsotopy

/-- One object, one box with one leg in (label `0`) and none out. -/
abbrev S1 : AutonomousSignature.{0} := ⟨Unit, Unit, fun _ => .of (), fun _ => .unit⟩

/-- Three objects `0, 1, 2`; box `false : 0 ⊗ 1* → 2` (mixed legs: labels `0, 1` in, `0` out),
box `true : 𝟙 → 0 ⊗ 1 ⊗ 2` (no leg in, three out). -/
abbrev S3 : AutonomousSignature.{0} :=
  ⟨Fin 3, Bool, fun b => if b then .unit else .tensor (.of 0) (.rightDual (.of 1)),
    fun b => if b then .tensor (.of 0) (.tensor (.of 1) (.of 2)) else .of 2⟩

/-- Killer row of `refute/NoRotation`: the full turn of the mixed-legs box is a move. -/
theorem killer_rotation : Move (fullRot (S := S3) false) (box (S := S3) false) :=
  Move.rotation (S := S3) false

/-- Killer row of `refute/NoZigzag`: the first zigzag at label `0` is a move. -/
theorem killer_zigzag : Move (zig (S := S3) (0 : Fin 3) 0) .nil := Move.zigzag (S := S3) 0 0

/-- Killer row of `refute/ZagOneLabel` (a CHANGED move, not a dropped one: there `zigzag'` is
kept only at the label `0`): the second zigzag at the label `1` is a move. -/
theorem killer_zigzag' : Move (zag (S := S3) (0 : Fin 3) 1) .nil := Move.zigzag' (S := S3) 0 1

/-- Killer row of `refute/NoInterchange`: the two boxes of `S3` side by side interchange. -/
theorem killer_interchange :
    Move (ichL (S := S3) (.box false) (.box true) [])
      (ichR (S := S3) (.box false) (.box true) []) :=
  .interchange _ _ _

/-- The first zigzag is an isotopy, bare. -/
theorem isotopic_zig {S : AutonomousSignature.{0}} (x : S.Obj) (n : ZMod 2) :
    Isotopic (zig x n) .nil := .of_move (.zigzag x n)

/-- The second zigzag is an isotopy, bare. -/
theorem isotopic_zag {S : AutonomousSignature.{0}} (x : S.Obj) (n : ZMod 2) :
    Isotopic (zag x n) .nil := .of_move (.zigzag' x n)

/-- The full turn of a box is an isotopy, bare. -/
theorem isotopic_fullRot {S : AutonomousSignature.{0}} (f : S.Hom) :
    Isotopic (fullRot f) (box f) := .of_move (.rotation f)

section Rows

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]

/-- H5 at a box with one leg: the full turn of the box evaluates to the box. -/
theorem rotation_one_leg (c : S1.Obj → C)
    (β : ∀ h : S1.Hom, wordObj c (S1.dom h).pivotalLabels ⟶ wordObj c (S1.cod h).pivotalLabels) :
    evalPath c β (fullRot ()) = evalPath c β (box ()) :=
  evalPath_sound c β (isotopic_fullRot (S := S1) ())

/-- H5 at the box with mixed legs `0 ⊗ 1* → 2`. -/
theorem rotation_mixed_legs (c : S3.Obj → C)
    (β : ∀ h : S3.Hom, wordObj c (S3.dom h).pivotalLabels ⟶ wordObj c (S3.cod h).pivotalLabels) :
    evalPath c β (fullRot false) = evalPath c β (box false) :=
  evalPath_sound c β (isotopic_fullRot (S := S3) false)

/-- H5 at the box `𝟙 → 0 ⊗ 1 ⊗ 2` (no leg in: the empty word, where U enters). -/
theorem rotation_no_leg_in (c : S3.Obj → C)
    (β : ∀ h : S3.Hom, wordObj c (S3.dom h).pivotalLabels ⟶ wordObj c (S3.cod h).pivotalLabels) :
    evalPath c β (fullRot true) = evalPath c β (box true) :=
  evalPath_sound c β (isotopic_fullRot (S := S3) true)

/-- The first zigzag evaluates to the identity, at each label. -/
theorem zig_eval {S : AutonomousSignature.{0}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x : S.Obj) (n : ZMod 2) : evalPath c β (zig x n) = 𝟙 _ :=
  evalPath_sound c β (isotopic_zig x n)

/-- The second zigzag evaluates to the identity, at each label. -/
theorem zag_eval {S : AutonomousSignature.{0}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x : S.Obj) (n : ZMod 2) : evalPath c β (zag x n) = 𝟙 _ :=
  evalPath_sound c β (isotopic_zag x n)

/-- The interchange of the two boxes of `S3`, evaluated. -/
theorem interchange_eval (c : S3.Obj → C)
    (β : ∀ h : S3.Hom, wordObj c (S3.dom h).pivotalLabels ⟶ wordObj c (S3.cod h).pivotalLabels) :
    evalPath c β (ichL (.box false) (.box true) []) =
      evalPath c β (ichR (.box false) (.box true) []) :=
  evalPath_sound c β (.of_move killer_interchange)

/-- `evalClass` at the class of a zigzag is `evalClass` at the class of the empty diagram, and
that is the identity (the empty case). A weak row: the first half is `congrArg` on `Quot.sound`,
the second is `rfl`. -/
theorem evalClass_zig {S : AutonomousSignature.{0}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x : S.Obj) (n : ZMod 2) :
    evalClass c β (Quot.mk _ (zig x n) : IsotopyClass _ _) =
      evalClass c β (Quot.mk _ .nil : IsotopyClass _ _) ∧
    evalClass c β (Quot.mk _ .nil : IsotopyClass (⟨[(x, n)]⟩ : B S) ⟨[(x, n)]⟩) = 𝟙 _ :=
  ⟨congrArg (evalClass c β) (Quot.sound (isotopic_zig x n)), rfl⟩

end Rows

variable {S : AutonomousSignature.{0}}

/-- The scalar of a cap at `a`: `1` at label `0`, `(j x)⁻¹` at label `1`. -/
def capV (j : S.Obj → ℚ) (a : S.Obj × ZMod 2) : ℚ := if a.2 = 0 then 1 else (j a.1)⁻¹

/-- The scalar of a cup at `a`: `1` at label `0`, `j x` at label `1`. -/
def cupV (j : S.Obj → ℚ) (a : S.Obj × ZMod 2) : ℚ := if a.2 = 0 then 1 else j a.1

/-- The scalar of a generator: `b` on a box, `capV` on a cap, `cupV` on a cup. -/
def gsc (j : S.Obj → ℚ) (b : S.Hom → ℚ) : S.Generator (ZMod 2) → ℚ
  | .box h => b h
  | .cap x n => capV j (x, n)
  | .cup x n => cupV j (x, n)

/-- The scalar of a path: the product of the scalars of its layers (`i_x` acting as `j x`). -/
def sc (j : S.Obj → ℚ) (b : S.Hom → ℚ) {x : B S} : {y : B S} → Quiver.Path x y → ℚ
  | _, .nil => 1
  | _, .cons p ℓ => sc j b p * gsc j b (LabelledLayer.gen ℓ)

/-- `sc` is multiplicative under composition of paths. -/
theorem sc_comp (j : S.Obj → ℚ) (b : S.Hom → ℚ) {x y z : B S} (p : Quiver.Path x y)
    (q : Quiver.Path y z) : sc j b (p.comp q) = sc j b p * sc j b q := by
  induction q with
  | nil => simp only [Quiver.Path.comp_nil, sc, mul_one]
  | cons q e ih => simp only [Quiver.Path.comp_cons, sc, ih, mul_assoc]

/-- A one-layer path has the scalar of its generator. -/
theorem sc_lay (j : S.Obj → ℚ) (b : S.Hom → ℚ) (x y : B S) (p : Word S)
    (g : S.Generator (ZMod 2)) (q : Word S) (hx : x.word = p ++ g.dom pivotalLabels ++ q)
    (hy : y.word = p ++ g.cod pivotalLabels ++ q) : sc j b (lay x y p g q hx hy) = gsc j b g := by
  simp only [lay, Quiver.Hom.toPath, sc, one_mul]

/-- Whiskering does not change `sc`. -/
theorem sc_whisker (j : S.Obj → ℚ) (b : S.Hom → ℚ) (p q : Word S) {u z : B S}
    (P : Quiver.Path u z) : sc j b ((whisker p q).mapPath P) = sc j b P := by
  induction P with
  | nil => rfl
  | cons P e ih => simp only [Prefunctor.mapPath_cons, sc, ih]; rfl

/-- A transported `nil` has scalar `1`. -/
theorem sc_nilOf (j : S.Obj → ℚ) (b : S.Hom → ℚ) (x y : B S) (h : x.word = y.word) :
    sc j b (nilOf x y h) = 1 := by
  cases x; cases y; cases h; rfl

/-- Nested caps of `w` have the product of the cap scalars of `w`. -/
theorem sc_capW (j : S.Obj → ℚ) (b : S.Hom → ℚ) : ∀ (w p q : Word S) (x y : B S)
    (hx : x.word = p ++ q) (hy : y.word = p ++ bar w ++ w ++ q),
    sc j b (capW w p q x y hx hy) = (w.map (capV j)).prod := by
  intro w
  induction w with
  | nil => intro p q x y hx hy; simp only [capW, sc_nilOf, List.map_nil, List.prod_nil]
  | cons a w ih =>
    intro p q x y hx hy
    simp only [capW, sc_comp, sc_lay, ih, gsc, List.map_cons, List.prod_cons, mul_comm]

/-- Nested cups of `w` have the product of the cup scalars of `w`. -/
theorem sc_cupW (j : S.Obj → ℚ) (b : S.Hom → ℚ) : ∀ (w p q : Word S) (x y : B S)
    (hx : x.word = p ++ w ++ bar w ++ q) (hy : y.word = p ++ q),
    sc j b (cupW w p q x y hx hy) = (w.map (cupV j)).prod := by
  intro w
  induction w with
  | nil => intro p q x y hx hy; simp only [cupW, sc_nilOf, List.map_nil, List.prod_nil]
  | cons a w ih =>
    intro p q x y hx hy
    simp only [cupW, sc_comp, sc_lay, ih, gsc, List.map_cons, List.prod_cons, mul_comm]

/-- The full turn of a box: its scalar times the caps and cups of both half turns. -/
theorem sc_fullRot (j : S.Obj → ℚ) (b : S.Hom → ℚ) (f : S.Hom) :
    sc j b (fullRot f) =
      ((bar (S.cod f).pivotalLabels).map (capV j)).prod *
        (((S.dom f).pivotalLabels.map (capV j)).prod *
          (b f * ((S.cod f).pivotalLabels.map (cupV j)).prod) *
          ((bar (S.dom f).pivotalLabels).map (cupV j)).prod) := by
  simp only [fullRot, rot, sc_comp, sc_capW, sc_whisker, sc_cupW, box, sc_lay, gsc, mul_assoc]

/-- With `j = 1`, every cap and every cup has scalar `1`. -/
theorem capV_cupV_one (a : S.Obj × ZMod 2) :
    capV (fun _ => 1) a = 1 ∧ cupV (fun _ => 1) a = 1 := by
  simp only [capV, cupV, inv_one, ite_self, and_self]

/-- With `j = 1`, a word of caps or cups has scalar `1`. -/
theorem prod_one (w : Word S) :
    (w.map (capV (fun _ => 1))).prod = 1 ∧ (w.map (cupV (fun _ => 1))).prod = 1 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih.1, ih.2, (capV_cupV_one a).1,
      (capV_cupV_one a).2, mul_one, and_self]

/-- With `j = 1`, every generating move keeps `sc`. -/
theorem sc_one_move (b : S.Hom → ℚ) {u z : B S} {M M' : Quiver.Path u z} (h : Move M M') :
    sc (fun _ => 1) b M = sc (fun _ => 1) b M' := by
  cases h with
  | interchange g h m => simp only [ichL, ichR, sc_comp, sc_lay, mul_comm]
  | zigzag x n =>
    simp only [zig, lay, Quiver.Hom.toPath, sc_comp, sc, gsc, (capV_cupV_one _).1,
      (capV_cupV_one _).2, mul_one]
  | zigzag' x n =>
    simp only [zag, lay, Quiver.Hom.toPath, sc_comp, sc, gsc, (capV_cupV_one _).1,
      (capV_cupV_one _).2, mul_one]
  | rotation f =>
    simp only [sc_fullRot, box, sc_lay, gsc, (prod_one _).1, (prod_one _).2, one_mul, mul_one]

/-- With `j = 1`, `sc` is constant on `Isotopic` classes (unconditional). -/
theorem sc_one_isotopic (b : S.Hom → ℚ) {x y : B S} {P Q : Quiver.Path x y}
    (h : Isotopic P Q) : sc (fun _ => 1) b P = sc (fun _ => 1) b Q := by
  induction h with
  | rel P Q hs =>
    obtain ⟨p, q, hm, a, c⟩ := hs
    simp only [sc_comp, sc_whisker, sc_one_move b hm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The one-object signature with one legless box (a scalar). -/
abbrev S0 : AutonomousSignature.{0} := ⟨Unit, Unit, fun _ => .unit, fun _ => .unit⟩

/-- R6: the legless box is not isotopic to the empty diagram (unconditional: no soundness). -/
theorem not_isotopic_box_nil :
    ¬ Isotopic (box (S := S0) ()) (Quiver.Path.nil : Quiver.Path (⟨[]⟩ : B S0) ⟨[]⟩) := by
  intro h
  have e := sc_one_isotopic (fun _ => 2) h
  simp only [box, sc_lay, gsc, sc] at e
  exact absurd e (by norm_num)

/-- The scalars of `−i` at the labels `2, 3, 2/3` of the objects `0, 1, 2` of `S3`. -/
def jNeg : Fin 3 → ℚ
  | 0 => -2
  | 1 => -3
  | 2 => -2 / 3

/-- The words of the mixed-legs box. -/
theorem dom_false : (S3.dom false).pivotalLabels = [(0, 0), (1, 1)] := rfl

/-- The word of the codomain of the mixed-legs box. -/
theorem cod_false : (S3.cod false).pivotalLabels = [(2, 0)] := rfl

/-- negPivot on the scalar shadow: with `j = jNeg` (read as `i_x` acting as `−χ(x)`), the full
turn of the 2-in 1-out box has scalar `−f`: the rotation move FAILS on this shadow. Arithmetic on
`sc` only; its link to a natural non-monoidal `i` is not proved here. Not proved here:
H5 needs `pivot_tensor`, not naturality and H6 alone. -/
theorem negPivot_rotation_fails (b : S3.Hom → ℚ) (hb : b false ≠ 0) :
    sc jNeg b (fullRot false) = - sc jNeg b (box false) ∧
      sc jNeg b (fullRot false) ≠ sc jNeg b (box false) := by
  have e : sc jNeg b (fullRot false) = - sc jNeg b (box false) := by
    rw [sc_fullRot, box, sc_lay, dom_false, cod_false]
    simp only [bar, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, capV, cupV, gsc, jNeg,
      show ((1 : ZMod 2) = 0) ↔ False from by decide,
      show ((0 : ZMod 2) + 1 = 0) ↔ False from by decide,
      show ((1 : ZMod 2) + 1 = 0) ↔ True from by decide, if_true, if_false]
    ring
  refine ⟨e, fun h => hb ?_⟩
  rw [h, box, sc_lay] at e
  simp only [gsc] at e
  linarith

end CategoryTheory.PivotalIsotopySanity
