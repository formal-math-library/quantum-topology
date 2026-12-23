/-
A symmetric monoidal bicategory in which every naturality cell of the structure is visible.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A symmetric monoidal bicategory with an interchange cocycle

The objects are integers; any two are joined by one 1-cell for each degree in `ℤ × ℤ`; a 2-cell
between 1-cells of equal degree is an integer, its value. Degrees add under composition and
tensor product, values under vertical composition and tensor product. The structure cells are
not trivial:

* the tensorator at `(f ⊗ g) ≫ (f' ⊗ g')` has the value `det g f'`, the determinant of the two
  degrees;
* the naturality cell of the associator at `(f, g, h)` has the value `lead f - lead h`, with
  `lead` the first coordinate of the degree, and those of both unitors at `f` the value `lead f`;
* the naturality cell of the braiding at `(f, g)` has the value `± det f g`.

So a 1-cell contributes with a sign and a position to the naturality laws of the pentagonator,
the 2-unitors, the hexagonators and the syllepsis: an exchanged factor or an inverted square
changes the value of one side. The components of the modifications have the value `0`.

## Main definitions

* `CategoryTheory.Bicategory.InterchangeModel.monoidal`, `symmetric`: the monoidal and the
  symmetric monoidal structure.

## Main results

* `pentagonatorNat_val`, `middleUnitNat_val`, `hexagonNat_val`, `syllepsisNat_val`: the values of
  the two sides of the four kinds of naturality law at arbitrary 1-cells;
* `exists_naturality_distinguishes`: explicit 1-cells at which an exchanged or inverted square
  has another value.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.InterchangeModel

/-- An object: an integer. -/
structure Obj : Type where
  /-- The integer. -/
  n : ℤ

/-- A 1-cell between any two objects: its degree. -/
structure Cell₁ (a b : Obj) : Type where
  /-- The degree. -/
  k : ℤ × ℤ

/-- A 2-cell between 1-cells of equal degree: its value. -/
@[ext] structure Cell₂ {a b : Obj} (f g : Cell₁ a b) : Type where
  /-- The degrees agree. -/
  eq : f.k = g.k
  /-- The value. -/
  v : ℤ

/-- The category of 1-cells: values add. -/
instance (a b : Obj) : Category.{0} (Cell₁ a b) where
  Hom f g := Cell₂ f g
  id _ := ⟨rfl, 0⟩
  comp x y := ⟨x.eq.trans y.eq, x.v + y.v⟩
  id_comp x := Cell₂.ext (zero_add x.v)
  comp_id x := Cell₂.ext (add_zero x.v)
  assoc x y z := Cell₂.ext (add_assoc x.v y.v z.v)

/-- The invertible 2-cell of value `n`. -/
def isoOf {a b : Obj} {f g : Cell₁ a b} (h : f.k = g.k) (n : ℤ) : f ≅ g :=
  ⟨⟨h, n⟩, ⟨h.symm, -n⟩, Cell₂.ext (add_neg_cancel n), Cell₂.ext (neg_add_cancel n)⟩

/-- The bicategory: degrees add, whiskering keeps the value. -/
instance : Bicategory.{0, 0} Obj where
  Hom a b := Cell₁ a b
  id _ := ⟨0⟩
  comp f g := ⟨f.k + g.k⟩
  whiskerLeft f _ _ η := Cell₂.mk (congrArg (f.k + ·) (Cell₂.eq η)) (Cell₂.v η)
  whiskerRight η g := Cell₂.mk (congrArg (· + g.k) (Cell₂.eq η)) (Cell₂.v η)
  associator f g h := isoOf (add_assoc f.k g.k h.k) 0
  leftUnitor f := isoOf (zero_add f.k) 0
  rightUnitor f := isoOf (add_zero f.k) 0
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell₂.ext ((zero_add (Cell₂.v η + 0)).trans (add_zero _)).symm
  comp_whiskerLeft _ _ _ _ η := Cell₂.ext ((zero_add (Cell₂.v η + 0)).trans (add_zero _)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell₂.ext ((zero_add (Cell₂.v η + 0)).trans (add_zero _)).symm
  whiskerRight_comp η _ _ := Cell₂.ext ((zero_add (Cell₂.v η + 0)).trans (add_zero _)).symm
  whisker_assoc _ _ _ η _ := Cell₂.ext ((zero_add (Cell₂.v η + 0)).trans (add_zero _)).symm
  whisker_exchange η θ := Cell₂.ext (add_comm (Cell₂.v θ) (Cell₂.v η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The value of a 2-cell. -/
def val {a b : Obj} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := Cell₂.v x

/-- A 2-cell is determined by its value. -/
theorem hom₂_ext {a b : Obj} {f g : a ⟶ b} {x y : f ⟶ g} (h : val x = val y) : x = y :=
  Cell₂.ext h

/-- The degree of a 1-cell. -/
def deg {a b : Obj} (f : a ⟶ b) : ℤ × ℤ := Cell₁.k (show Cell₁ a b from f)

/-- Two 1-cells joined by a 2-cell have the same degree. -/
theorem deg_eq {a b : Obj} {f g : a ⟶ b} (x : f ⟶ g) : deg f = deg g :=
  Cell₂.eq x

/-- The 1-cell of a given degree between two objects. -/
def oneCell (a b : Obj) (k : ℤ × ℤ) : a ⟶ b := Cell₁.mk k

/-- The determinant of two degrees. -/
def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The tensor product: sums, with the tensorator of value `det g f'`. -/
def tensor : Obj × Obj ⥤ᵖ Obj where
  obj x := ⟨x.1.n + x.2.n⟩
  map f := Cell₁.mk (Cell₁.k f.1 + Cell₁.k f.2)
  map₂ η := Cell₂.mk (congrArg₂ (· + ·) (Cell₂.eq η.1) (Cell₂.eq η.2))
    (Cell₂.v η.1 + Cell₂.v η.2)
  mapId _ := isoOf rfl 0
  mapComp f g := isoOf (add_add_add_comm _ _ _ _) (-det (deg f.2) (deg g.1))
  map₂_id _ := rfl
  map₂_comp η θ := Cell₂.ext (add_add_add_comm _ _ _ _)
  map₂_whisker_left := by
    intros _ _ _ f g h η
    apply hom₂_ext
    show Cell₂.v η.1 + Cell₂.v η.2 = -det (deg f.2) (deg g.1) +
      ((Cell₂.v η.1 + Cell₂.v η.2) + - -det (deg f.2) (deg h.1))
    rw [deg_eq η.1]
    ring
  map₂_whisker_right := by
    intros _ _ _ f g η h
    apply hom₂_ext
    show Cell₂.v η.1 + Cell₂.v η.2 = -det (deg f.2) (deg h.1) +
      ((Cell₂.v η.1 + Cell₂.v η.2) + - -det (deg g.2) (deg h.1))
    rw [deg_eq η.2]
    ring
  map₂_associator := by
    intros _ _ _ _ f g h
    apply hom₂_ext
    show (0 : ℤ) + 0 = -det (deg f.2 + deg g.2) (deg h.1) + (-det (deg f.2) (deg g.1) +
      (0 + (- -det (deg g.2) (deg h.1) + - -det (deg f.2) (deg g.1 + deg h.1))))
    simp only [det, Prod.fst_add, Prod.snd_add]
    ring
  map₂_left_unitor := by
    intros _ _ f
    apply hom₂_ext
    show (0 : ℤ) + 0 = -det 0 (deg f.1) + (0 + 0)
    simp [det]
  map₂_right_unitor := by
    intros _ _ f
    apply hom₂_ext
    show (0 : ℤ) + 0 = -det (deg f.2) 0 + (0 + 0)
    simp [det]

/-- Strong transformations into the model with components of degree `0` and naturality cells of
value `φ`. -/
def trans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Obj) (φ : ∀ {a b : B}, (a ⟶ b) → ℤ)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      val (F.map₂ η) + φ g = φ f + val (G.map₂ η))
    (hid : ∀ x : B, φ (𝟙 x) + val (G.mapId x).hom = val (F.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      φ (f ≫ g) + val (G.mapComp f g).hom = val (F.mapComp f g).hom + φ f + φ g) :
    F ⟶ G where
  app _ := Cell₁.mk 0
  naturality f := isoOf (show deg (F.map f) + 0 = 0 + deg (G.map f) by simp [hk f]) (φ f)
  naturality_naturality η := by
    apply hom₂_ext
    exact hv η
  naturality_id x := by
    apply hom₂_ext
    show φ (𝟙 x) + val (G.mapId x).hom = val (F.mapId x).hom + (0 + 0)
    rw [hid x]
    ring
  naturality_comp f g := by
    apply hom₂_ext
    show φ (f ≫ g) + val (G.mapComp f g).hom =
      val (F.mapComp f g).hom + (0 + (φ g + (0 + (φ f + 0))))
    rw [hcomp f g]
    ring

/-- Invertible modifications with components of value `0`. -/
def modIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Obj} (η θ : F ⟶ G)
    (hk : ∀ x, deg (η.app x) = deg (θ.app x))
    (hv : ∀ {a b : B} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => isoOf (hk x) 0) (fun f => by
    apply hom₂_ext
    show 0 + val (θ.naturality f).hom = val (η.naturality f).hom + 0
    simp [hv f])

/-- Equivalences with naturality cells of value `φ`, and `-φ` for the inverse. -/
def equiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Obj) (φ : ∀ {a b : B}, (a ⟶ b) → ℤ)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      val (F.map₂ η) + φ g = φ f + val (G.map₂ η))
    (hid : ∀ x : B, φ (𝟙 x) + val (G.mapId x).hom = val (F.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      φ (f ≫ g) + val (G.mapComp f g).hom = val (F.mapComp f g).hom + φ f + φ g) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := trans F G φ hk hv hid hcomp)
    (g := trans G F (fun f => -φ f) (fun f => (hk f).symm)
      (fun η => by linarith [hv η]) (fun x => by linarith [hid x])
      (fun f g => by linarith [hcomp f g]))
    (modIso _ _ (fun _ => rfl) (fun f => by
      show (0 : ℤ) = 0 + (φ f + (0 + (-φ f + 0)))
      ring))
    (modIso _ _ (fun _ => rfl) (fun f => by
      show 0 + (-φ f + (0 + (φ f + 0))) = (0 : ℤ)
      ring))

/-- The first coordinate of the degree of a 1-cell. -/
def lead {a b : Obj} (f : a ⟶ b) : ℤ := (deg f).1

/-- The associator, with naturality cells of value `lead f - lead h`. -/
def assoc : TensorAssociator Obj :=
  ⟨tensor, equiv _ _ (fun f => lead f.1.1 - lead f.2)
    (fun _ => add_assoc _ _ _)
    (fun η => by
      show (val η.1.1 + val η.1.2 + val η.2) + _ = _ + (val η.1.1 + (val η.1.2 + val η.2))
      simp only [lead, deg_eq η.1.1, deg_eq η.2]
      ring)
    (fun _ => rfl)
    (fun f g => by
      show ((deg f.1.1 + deg g.1.1).1 - (deg f.2 + deg g.2).1) +
          ((0 + (0 + 0)) + ((0 + -det (deg f.2) (deg g.1.2)) +
            -det (deg f.1.2 + deg f.2) (deg g.1.1))) =
        ((-det (deg f.1.2) (deg g.1.1) + 0) + -det (deg f.2) (deg g.1.1 + deg g.1.2)) +
          (lead f.1.1 - lead f.2) + (lead g.1.1 - lead g.2)
      simp only [lead, det, Prod.fst_add, Prod.snd_add]
      ring)⟩

/-- The naturality cell of the associator at `(f, g, h)` has the value `lead f - lead h`. -/
theorem assocNat_val {X Y Z X' Y' Z' : Obj} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val (assoc.assocNat f g h).hom = lead f - lead h :=
  rfl

/-- The value of a vertical composite is the sum of the values. -/
theorem val_comp {a b : Obj} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    val (x ≫ y) = val x + val y :=
  rfl

/-- Whiskering on the left keeps the value. -/
theorem val_whiskerLeft {a b c : Obj} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    val (f ◁ x) = val x :=
  rfl

/-- Whiskering on the right keeps the value. -/
theorem val_whiskerRight {a b c : Obj} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    val (x ▷ h) = val x :=
  rfl

/-- The invertible 2-cell of value `0` between 1-cells of equal degree. -/
def zeroIso {a b : Obj} {f g : a ⟶ b} (h : deg f = deg g) : f ≅ g :=
  isoOf h 0

/-- The law of a modification whose components have the value `0`: the two naturality cells
have equal values. -/
theorem modification_law {a a' b b' : Obj} {u : a ⟶ a'} {w : b ⟶ b'} {x' y' : a' ⟶ b'}
    {x y : a ⟶ b} {z' : x' ⟶ y'} {z : x ⟶ y} {m : u ≫ x' ⟶ x ≫ w} {n : u ≫ y' ⟶ y ≫ w}
    (hz' : val z' = 0) (hz : val z = 0) (h : val n = val m) :
    u ◁ z' ≫ n = m ≫ z ▷ w := by
  apply hom₂_ext
  rw [val_comp, val_comp, val_whiskerLeft, val_whiskerRight, hz', hz, h]
  ring

/-- Pasting two naturality squares adds their values. -/
theorem val_pasteNat {a b c a' b' c' : Obj} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) : val (pasteNat n₁ n₂).hom = val n₁.hom + val n₂.hom := by
  show 0 + (val n₁.hom + (0 + (val n₂.hom + 0))) = _
  ring

/-- The naturality square of an identity has the value `0`. -/
theorem val_idNat {a b : Obj} (f : a ⟶ b) : val (idNat f).hom = 0 :=
  rfl

/-- The tensor of two naturality squares: their values and two determinants. -/
theorem val_tensorNat {a b a' b' c d c' d' : Obj} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u')
    (τ : v ≫ y' ≅ y ≫ v') :
    val (assoc.tensorNat σ τ).hom =
      val σ.hom + val τ.hom + det (deg v) (deg x') - det (deg y) (deg u') := by
  show - -det (deg v) (deg x') + ((val σ.hom + val τ.hom) + -det (deg y) (deg u')) = _
  ring

/-- The degree of a tensor product of 1-cells. -/
theorem deg_tensorHom {a b c d : Obj} (f : a ⟶ b) (g : c ⟶ d) :
    deg (assoc.tensorHom f g) = deg f + deg g :=
  rfl

/-- The components of the associator have degree `0`. -/
theorem deg_assocApp (a b c : Obj) : deg (assoc.assocApp a b c) = 0 :=
  rfl

/-- Identity 1-cells have degree `0`. -/
theorem deg_id (a : Obj) : deg (𝟙 a) = 0 :=
  rfl

/-- The unit object `0`, with unitors whose naturality cells have the value `lead f`. -/
def unit : TensorUnit assoc :=
  ⟨⟨0⟩,
    equiv _ _ (fun f => lead f) (fun _ => zero_add _)
      (fun η => by
        show (0 + val η) + _ = _ + val η
        simp only [lead, deg_eq η]
        ring)
      (fun _ => rfl)
      (fun f g => by
        show (deg f + deg g).1 + 0 = ((0 + 0) + -det (deg f) 0) + lead f + lead g
        simp only [lead, det, Prod.fst_add, Prod.fst_zero, Prod.snd_zero]
        ring),
    equiv _ _ (fun f => lead f) (fun _ => add_zero _)
      (fun η => by
        show (val η + 0) + _ = _ + val η
        simp only [lead, deg_eq η]
        ring)
      (fun _ => rfl)
      (fun f g => by
        show (deg f + deg g).1 + 0 = ((0 + 0) + -det 0 (deg g)) + lead f + lead g
        simp only [lead, det, Prod.fst_add, Prod.fst_zero, Prod.snd_zero]
        ring)⟩

/-- The pentagonator. -/
def pentagonator : Pentagonator assoc :=
  ⟨fun _ _ _ _ => zeroIso rfl, fun f g h k => modification_law rfl rfl (by
    simp only [TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat, val_pasteNat,
      val_tensorNat, val_idNat, assocNat_val, lead, deg_tensorHom, deg_assocApp, deg_id, det,
      Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring)⟩

/-- The naturality cell of the left unitor at `f` has the value `lead f`. -/
theorem lNat_val {X X' : Obj} (f : X ⟶ X') : val (unit.lNat f).hom = lead f :=
  rfl

/-- The naturality cell of the right unitor at `f` has the value `lead f`. -/
theorem rNat_val {X X' : Obj} (f : X ⟶ X') : val (unit.rNat f).hom = lead f :=
  rfl

/-- The components of the unitors have degree `0`. -/
theorem deg_unitApp (X : Obj) : deg (unit.lApp X) = 0 ∧ deg (unit.rApp X) = 0 :=
  ⟨rfl, rfl⟩

/-- The 2-unitors. -/
def twoUnitors : TwoUnitors unit :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => zeroIso rfl)
    (left_naturality := fun f g => modification_law rfl rfl (by
      simp only [val_pasteNat,
        val_tensorNat, val_idNat, assocNat_val, lNat_val, lead, deg_tensorHom, deg_unitApp, deg_id,
        det, Prod.fst_add, Prod.fst_zero, Prod.snd_zero]
      ring))
    (middleApp := fun _ _ => zeroIso rfl)
    (middle_naturality := fun f g => modification_law rfl rfl (by
      simp only [val_pasteNat,
        val_tensorNat, val_idNat, assocNat_val, lNat_val, rNat_val, lead, deg_unitApp, deg_id,
        det, Prod.fst_zero, Prod.snd_zero]
      ring))
    (rightApp := fun _ _ => zeroIso rfl)
    (right_naturality := fun f g => modification_law rfl rfl (by
      simp only [val_pasteNat,
        val_tensorNat, val_idNat, assocNat_val, rNat_val, lead, deg_tensorHom, deg_unitApp, deg_id,
        det, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
      ring))


/-- The braiding, with naturality cells of value `det f g`. -/
def braiding : Braiding assoc :=
  equiv _ _ (fun f => det (deg f.1) (deg f.2)) (fun _ => add_comm _ _)
    (fun η => by
      show (val η.1 + val η.2) + _ = _ + (val η.2 + val η.1)
      simp only [deg_eq η.1, deg_eq η.2]
      ring)
    (fun _ => rfl)
    (fun f g => by
      show det (deg f.1 + deg g.1) (deg f.2 + deg g.2) + (0 + -det (deg f.1) (deg g.2)) =
        -det (deg f.2) (deg g.1) + det (deg f.1) (deg f.2) + det (deg g.1) (deg g.2)
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring)


/-- The naturality cell of the braiding at `(f, g)` has the value `det f g`. -/
theorem bNat_val {A B A' B' : Obj} (f : A ⟶ A') (g : B ⟶ B') :
    val (braiding.bNat f g).hom = det (deg f) (deg g) :=
  rfl

/-- The naturality cell of the inverse braiding at `(f, g)` has the value `-det f g`. -/
theorem bInvNat_val {A B A' B' : Obj} (f : A ⟶ A') (g : B ⟶ B') :
    val (braiding.bInvNat f g).hom = -det (deg f) (deg g) :=
  rfl

/-- The naturality cell of the inverse associator has the value `lead h - lead f`. -/
theorem assocInvNat_val {X Y Z X' Y' Z' : Obj} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val (assoc.assocInvNat f g h).hom = -(lead f - lead h) :=
  rfl

/-- The components of the braiding have degree `0`. -/
theorem deg_bApp (a b : Obj) : deg (braiding.bApp a b) = 0 :=
  rfl

/-- The hexagonators. -/
def hexagonators : Hexagonators braiding where
  hexR _ _ _ := zeroIso rfl
  hexR_naturality f g h := modification_law rfl rfl (by
    simp only [val_pasteNat,
      val_tensorNat, val_idNat, assocNat_val, bNat_val, lead, deg_tensorHom, deg_bApp, deg_id,
      det, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring)
  hexS _ _ _ := zeroIso rfl
  hexS_naturality f g h := modification_law rfl rfl (by
    simp only [val_pasteNat,
      val_tensorNat, val_idNat, assocInvNat_val, bNat_val, lead, deg_tensorHom, deg_bApp, deg_id,
      det, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring)

/-- The syllepsis. -/
def syllepsis : Syllepsis braiding where
  app _ _ := zeroIso rfl
  naturality f g := modification_law rfl rfl (by
    simp only [bNat_val, bInvNat_val,
      det]
    ring)

/-- The monoidal bicategory. -/
def monoidal : MonoidalBicategory Obj where
  toTensorAssociator := assoc
  pentagonator := pentagonator
  associahedron := fun _ _ _ _ _ => rfl
  tensorUnit := unit
  twoUnitors := twoUnitors
  unitPrism₂ := fun _ _ _ => rfl
  unitPrism₃ := fun _ _ _ => rfl

/-- The symmetric structure. -/
def symmetric : SymmetricMonoidalBicategory assoc pentagonator monoidal.associahedron unit
    twoUnitors where
  braiding := braiding
  hexagonators := hexagonators
  shuffleOneThree := fun _ _ _ _ => rfl
  shuffleThreeOne := fun _ _ _ _ => rfl
  shuffleTwoTwo := fun _ _ _ _ => rfl
  breenPolytope := fun _ _ _ => rfl
  syllepsis := syllepsis
  compatR := fun _ _ _ => rfl
  compatS := fun _ _ _ => rfl
  symmetric := fun _ _ => rfl


/-- Both sides of the naturality law of the pentagonator paste the same non-zero value: the
first factor counts twice positively and the last twice negatively. -/
theorem pentagonatorNat_val {A B C D A' B' C' D' : Obj} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (k : D ⟶ D') :
    val (assoc.pentagonSourceNat f g h k).hom = 2 * lead f + lead g - lead h - 2 * lead k ∧
      val (assoc.pentagonTargetNat f g h k).hom = 2 * lead f + lead g - lead h - 2 * lead k := by
  constructor <;>
    simp only [TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat,
      val_pasteNat, val_tensorNat, val_idNat, assocNat_val, lead, deg_tensorHom, deg_assocApp,
      deg_id, det, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;>
    ring

/-- Both sides of the naturality law of the middle 2-unitor have the value `lead f` of the first
factor. -/
theorem middleUnitNat_val {A B A' B' : Obj} (f : A ⟶ A') (g : B ⟶ B') :
    val (pasteNat (assoc.assocNat f (𝟙 unit.unit) g) (assoc.tensorNat (idNat f)
        (unit.lNat g))).hom = lead f ∧
      val (assoc.tensorNat (unit.rNat f) (idNat g)).hom = lead f := by
  constructor <;>
    simp only [val_pasteNat, val_tensorNat, val_idNat, assocNat_val, lNat_val, rNat_val, lead,
      deg_unitApp, deg_id, det, Prod.fst_zero, Prod.snd_zero] <;>
    ring

/-- The short side of the naturality law of the hexagonator `R` has the value
`det f g + det f h + lead g - lead h`. -/
theorem hexagonNat_val {A B C A' B' C' : Obj} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    val (pasteNat (assoc.tensorNat (braiding.bNat f g) (idNat h))
        (pasteNat (assoc.assocNat g f h) (assoc.tensorNat (idNat g) (braiding.bNat f h)))).hom =
      det (deg f) (deg g) + det (deg f) (deg h) + lead g - lead h := by
  simp only [val_pasteNat, val_tensorNat, val_idNat, assocNat_val, bNat_val, lead, deg_bApp,
    deg_id, det, Prod.fst_zero, Prod.snd_zero]
  ring

/-- The two squares of the naturality law of the syllepsis: the braiding at `(f, g)` and the
inverse braiding at `(g, f)` have the same value `det f g`. -/
theorem syllepsisNat_val {A B A' B' : Obj} (f : A ⟶ A') (g : B ⟶ B') :
    val (braiding.bNat f g).hom = det (deg f) (deg g) ∧
      val (braiding.bInvNat g f).hom = det (deg f) (deg g) := by
  refine ⟨rfl, ?_⟩
  simp only [bInvNat_val, det]
  ring

/-- The laws of naturality are not vacuous here: at suitable 1-cells between different objects
the braiding square differs from the square of the exchanged pair and from its own inverse, the
associator square from that of the reversed triple, and the middle 2-unitor square from that of
the exchanged pair. -/
theorem exists_naturality_distinguishes :
    ∃ (a b : Obj) (f g : a ⟶ b), a ≠ b ∧
      val (braiding.bNat f g).hom ≠ val (braiding.bNat g f).hom ∧
      val (braiding.bNat f g).hom ≠ val (braiding.bNat f g).inv ∧
      val (assoc.assocNat f f g).hom ≠ val (assoc.assocNat g f f).hom ∧
      val (assoc.tensorNat (unit.rNat f) (idNat g)).hom ≠
        val (assoc.tensorNat (unit.rNat g) (idNat f)).hom := by
  refine ⟨⟨0⟩, ⟨1⟩, oneCell _ _ (1, 0), oneCell _ _ (0, 1), fun h => ?_, ?_, ?_, ?_, ?_⟩
  · exact absurd (congrArg Obj.n h) (by decide)
  all_goals decide


end CategoryTheory.Bicategory.InterchangeModel
