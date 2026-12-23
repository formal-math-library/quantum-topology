/-
The symmetric monoidal bicategory of integers, a model of the definitions of symmetric monoidal
bicategories in which every equation between 2-cells is an equation between integers.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism

/-!
# The symmetric monoidal bicategory of integers

The objects of the model are integers, with a 1-cell `a → b` only when `a = b`, carrying an
integer degree; a 2-cell between 1-cells of equal degree is an integer, its value.  Composition
of 1-cells and the tensor product add degrees; vertical composition and the tensor product of
2-cells add values, and whiskering keeps the value.  All structure cells have value `0`, so the
axioms of a symmetric monoidal bicategory hold, and an equation between composite 2-cells holds
exactly when the values on both sides have the same sum.

* `IntegerModel.intSym`: the model, bundled as a symmetric monoidal bicategory.
* `IntegerModel.val`: the value of a 2-cell; `IntegerModel.hom₂_ext`: 2-cells with equal values
  are equal.
* `IntegerModel.isoOfInt`: the invertible 2-cell of a given value.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.IntegerModel

/-- The objects: an integer. -/
structure GModel : Type u where
  /-- The integer. -/
  n : ℤ

/-- The 1-cells `a → b`: only when `a = b`, carrying an integer degree. -/
structure GCell₁ (a b : GModel.{u}) : Type u where
  /-- The source and target agree. -/
  eq : a.n = b.n
  /-- The degree. -/
  k : ℤ

/-- The 2-cells `f ⟶ g`: only when `f`, `g` have the same degree, carrying an integer value. -/
@[ext] structure GCell₂ {a b : GModel.{u}} (f g : GCell₁ a b) : Type u where
  /-- The degrees agree. -/
  eq : f.k = g.k
  /-- The value. -/
  v : ℤ

/-- The hom-categories: values add under vertical composition. -/
instance (a b : GModel.{u}) : Category.{u} (GCell₁ a b) where
  Hom f g := GCell₂ f g
  id _ := ⟨rfl, 0⟩
  comp x y := ⟨x.eq.trans y.eq, x.v + y.v⟩
  id_comp x := GCell₂.ext (zero_add x.v)
  comp_id x := GCell₂.ext (add_zero x.v)
  assoc x y z := GCell₂.ext (add_assoc x.v y.v z.v)

/-- The 2-cell of value `v` between 1-cells of equal degree. -/
def cell {a b : GModel.{u}} {f g : GCell₁ a b} (h : f.k = g.k) (v : ℤ) : f ⟶ g := ⟨h, v⟩

/-- The invertible 2-cell of value `0` between 1-cells of equal degree. -/
def iso₀ {a b : GModel.{u}} {f g : GCell₁ a b} (h : f.k = g.k) : f ≅ g :=
  ⟨⟨h, 0⟩, ⟨h.symm, 0⟩, rfl, rfl⟩

/-- The bicategory of the model: degrees add under composition of 1-cells; whiskering keeps the
value. -/
instance : Bicategory.{u, u} GModel.{u} where
  Hom a b := GCell₁ a b
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.k + g.k⟩
  whiskerLeft f _ _ η := GCell₂.mk (congrArg (f.k + ·) (GCell₂.eq η)) (GCell₂.v η)
  whiskerRight η g := GCell₂.mk (congrArg (· + g.k) (GCell₂.eq η)) (GCell₂.v η)
  associator f g h := iso₀ (add_assoc f.k g.k h.k)
  leftUnitor f := iso₀ (zero_add f.k)
  rightUnitor f := iso₀ (add_zero f.k)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := GCell₂.ext ((zero_add (GCell₂.v η + 0)).trans (add_zero _)).symm
  comp_whiskerLeft _ _ _ _ η := GCell₂.ext ((zero_add (GCell₂.v η + 0)).trans (add_zero _)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := GCell₂.ext ((zero_add (GCell₂.v η + 0)).trans (add_zero _)).symm
  whiskerRight_comp η _ _ := GCell₂.ext ((zero_add (GCell₂.v η + 0)).trans (add_zero _)).symm
  whisker_assoc _ _ _ η _ := GCell₂.ext ((zero_add (GCell₂.v η + 0)).trans (add_zero _)).symm
  whisker_exchange η θ := GCell₂.ext (add_comm (GCell₂.v θ) (GCell₂.v η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The value of a 2-cell of the model. -/
def val {a b : GModel.{u}} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := GCell₂.v x

/-- 2-cells of the model are determined by their value. -/
theorem hom₂_ext {a b : GModel.{u}} {f g : a ⟶ b} {x y : f ⟶ g} (h : val x = val y) :
    x = y := GCell₂.ext h

/-- The value of a vertical composite is the sum of the values. -/
theorem val_comp {a b : GModel.{u}} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    val (show f ⟶ h from x ≫ y) = val x + val y := rfl

/-- The identity 2-cell has value `0`. -/
theorem val_id {a b : GModel.{u}} (f : a ⟶ b) : val (show f ⟶ f from 𝟙 f) = 0 := rfl

/-- Whiskering on the left keeps the value. -/
theorem val_whiskerLeft {a b c : GModel.{u}} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    val (f ◁ x) = val x := rfl

/-- Whiskering on the right keeps the value. -/
theorem val_whiskerRight {a b c : GModel.{u}} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    val (x ▷ h) = val x := rfl

/-- The associators of the model have value `0`. -/
theorem val_associator {a b c d : GModel.{u}} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (α_ f g h).hom = 0 ∧ val (α_ f g h).inv = 0 := ⟨rfl, rfl⟩

/-- The left unitors of the model have value `0`. -/
theorem val_leftUnitor {a b : GModel.{u}} (f : a ⟶ b) :
    val (λ_ f).hom = 0 ∧ val (λ_ f).inv = 0 := ⟨rfl, rfl⟩

/-- The right unitors of the model have value `0`. -/
theorem val_rightUnitor {a b : GModel.{u}} (f : a ⟶ b) :
    val (ρ_ f).hom = 0 ∧ val (ρ_ f).inv = 0 := ⟨rfl, rfl⟩

/-- The two directions of an invertible 2-cell have opposite values. -/
theorem val_inv {a b : GModel.{u}} {f g : a ⟶ b} (e : f ≅ g) : val e.inv = -val e.hom :=
  eq_neg_of_add_eq_zero_right (congrArg val e.hom_inv_id)

/-- The degree of a 1-cell of the model. -/
def deg {a b : GModel.{u}} (f : a ⟶ b) : ℤ := GCell₁.k (show GCell₁ a b from f)

/-- The 1-cell of degree `k` on an object. -/
def oneCell (a : GModel.{u}) (k : ℤ) : a ⟶ a := GCell₁.mk rfl k

/-- Strong transformations into the model between pseudofunctors with equal values on objects,
equal degrees on 1-cells, equal values on 2-cells and on the structure cells. -/
def gTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ GModel.{u})
    (hobj : ∀ x, (F.obj x).n = (G.obj x).n)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    F ⟶ G where
  app x := GCell₁.mk (hobj x) 0
  naturality f := iso₀ (show deg (F.map f) + 0 = 0 + deg (G.map f) by simp [hk f])
  naturality_naturality η := by
    apply hom₂_ext; show val (F.map₂ η) + 0 = 0 + val (G.map₂ η); simp [hv η]
  naturality_id x := by
    apply hom₂_ext; show 0 + val (G.mapId x).hom = val (F.mapId x).hom + (0 + 0); simp [hid x]
  naturality_comp f g := by
    apply hom₂_ext
    show 0 + val (G.mapComp f g).hom = val (F.mapComp f g).hom + (0 + (0 + (0 + (0 + 0))))
    simp [hcomp f g]

/-- Invertible modifications into the model between strong transformations with components of
equal degree and naturality cells of equal value. -/
def gModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ GModel.{u}} (η θ : F ⟶ G)
    (hk : ∀ x, deg (η.app x) = deg (θ.app x))
    (hv : ∀ {a b : B} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => iso₀ (hk x)) (fun f => by
    apply hom₂_ext
    show 0 + val (θ.naturality f).hom = val (η.naturality f).hom + 0
    simp [hv f])

/-- Equivalences of pseudofunctors into the model under the hypotheses of `gTrans`. -/
def gEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ GModel.{u})
    (hobj : ∀ x, (F.obj x).n = (G.obj x).n)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := gTrans F G hobj hk hv hid hcomp)
    (g := gTrans G F (fun x => (hobj x).symm) (fun f => (hk f).symm) (fun η => (hv η).symm)
      (fun x => (hid x).symm) (fun f g => (hcomp f g).symm))
    (gModIso _ _ (fun _ => rfl) (fun _ => rfl)) (gModIso _ _ (fun _ => rfl) (fun _ => rfl))

/-- The tensor of the model: `+` on objects, degrees and values. -/
def gTensor : GModel.{u} × GModel.{u} ⥤ᵖ GModel.{u} where
  obj x := ⟨x.1.n + x.2.n⟩
  map f := GCell₁.mk (congrArg₂ (· + ·) (GCell₁.eq f.1) (GCell₁.eq f.2))
    (GCell₁.k f.1 + GCell₁.k f.2)
  map₂ η := GCell₂.mk (congrArg₂ (· + ·) (GCell₂.eq η.1) (GCell₂.eq η.2))
    (GCell₂.v η.1 + GCell₂.v η.2)
  mapId _ := iso₀ rfl
  mapComp f g := iso₀ (add_add_add_comm _ _ _ _)
  map₂_id _ := rfl
  map₂_comp η θ := GCell₂.ext (add_add_add_comm _ _ _ _)
  map₂_whisker_left := by
    intros _ _ _ _ _ _ η
    apply hom₂_ext
    show GCell₂.v η.1 + GCell₂.v η.2 = 0 + ((GCell₂.v η.1 + GCell₂.v η.2) + 0)
    simp
  map₂_whisker_right := by
    intros _ _ _ _ _ η _
    apply hom₂_ext
    show GCell₂.v η.1 + GCell₂.v η.2 = 0 + ((GCell₂.v η.1 + GCell₂.v η.2) + 0)
    simp
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The associator of the model (`(a + b) + c = a + (b + c)` on objects, degrees, values). -/
def gS : TensorAssociator GModel.{u} :=
  ⟨gTensor, gEquiv _ _ (fun _ => add_assoc _ _ _) (fun _ => add_assoc _ _ _)
    (fun _ => add_assoc _ _ _) (fun _ => rfl) (fun _ _ => rfl)⟩

/-- The pentagonator of the model, of value `0`. -/
def gπ : Pentagonator gS.{u} := ⟨fun _ _ _ _ => iso₀ rfl, fun _ _ _ _ => rfl⟩

/-- The associahedron condition (SM1) holds in the model. -/
theorem gπ_associahedron : gπ.{u}.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit `0` and the unitors of the model. -/
def gU : TensorUnit gS.{u} :=
  ⟨⟨0⟩, gEquiv _ _ (fun _ => zero_add _) (fun _ => zero_add _) (fun _ => zero_add _)
      (fun _ => rfl) (fun _ _ => rfl),
    gEquiv _ _ (fun _ => add_zero _) (fun _ => add_zero _) (fun _ => add_zero _)
      (fun _ => rfl) (fun _ _ => rfl)⟩

/-- The 2-unitors of the model, of value `0`. -/
def gν : TwoUnitors gU.{u} :=
  ⟨fun _ _ => iso₀ rfl, fun _ _ => rfl, fun _ _ => iso₀ rfl, fun _ _ => rfl,
    fun _ _ => iso₀ rfl, fun _ _ => rfl⟩

/-- The braiding of the model (`a + b = b + a` on objects, degrees, values). -/
def gβ : Braiding gS.{u} :=
  gEquiv _ _ (fun _ => add_comm _ _) (fun _ => add_comm _ _) (fun _ => add_comm _ _)
    (fun _ => rfl) (fun _ _ => rfl)

/-- The hexagonators of the model, of value `0`. -/
def gH : Hexagonators gβ.{u} :=
  ⟨fun _ _ _ => iso₀ rfl, fun _ _ _ => rfl, fun _ _ _ => iso₀ rfl, fun _ _ _ => rfl⟩

/-- (SM3.i) in the model. -/
theorem gH_shuffleOneThree : gH.{u}.ShuffleOneThree gπ := fun _ _ _ _ => rfl

/-- (SM3.ii) in the model. -/
theorem gH_shuffleThreeOne : gH.{u}.ShuffleThreeOne gπ := fun _ _ _ _ => rfl

/-- (SM4) in the model. -/
theorem gH_shuffleTwoTwo : gH.{u}.ShuffleTwoTwo gπ := fun _ _ _ _ => rfl

/-- (SM5) in the model. -/
theorem gH_breenPolytope : gH.{u}.BreenPolytope := fun _ _ _ => rfl

/-- The syllepsis of the model, of value `0`. -/
def gσ : Syllepsis gβ.{u} := ⟨fun _ _ => iso₀ rfl, fun _ _ => rfl⟩

/-- (SM6.i) in the model. -/
theorem gσ_compatR : gσ.{u}.CompatR gH := fun _ _ _ => rfl

/-- (SM6.ii) in the model. -/
theorem gσ_compatS : gσ.{u}.CompatS gH := fun _ _ _ => rfl

/-- (SM7) in the model. -/
theorem gσ_symmetric : gσ.{u}.Symmetric := fun _ _ => rfl

/-- The symmetric monoidal structure of the model. -/
def gSm : SymmetricMonoidalBicategory gS.{u} gπ gπ_associahedron gU gν where
  braiding := gβ
  hexagonators := gH
  shuffleOneThree := gH_shuffleOneThree
  shuffleThreeOne := gH_shuffleThreeOne
  shuffleTwoTwo := gH_shuffleTwoTwo
  breenPolytope := gH_breenPolytope
  syllepsis := gσ
  compatR := gσ_compatR
  compatS := gσ_compatS
  symmetric := gσ_symmetric

/-- The unit condition (SM2.i) holds in the model. -/
theorem gν_unitPrism₂ : gν.{u}.UnitPrism₂ gπ := fun _ _ _ => rfl

/-- The unit condition (SM2.ii) holds in the model. -/
theorem gν_unitPrism₃ : gν.{u}.UnitPrism₃ gπ := fun _ _ _ => rfl

/-- The symmetric monoidal bicategory of integers, bundled. -/
abbrev intSym : SymMonBicat.{u, u, u} where
  carrier := GModel.{u}
  monoidal :=
    { toTensorAssociator := gS
      pentagonator := gπ
      associahedron := gπ_associahedron
      tensorUnit := gU
      twoUnitors := gν
      unitPrism₂ := gν_unitPrism₂
      unitPrism₃ := gν_unitPrism₃ }
  sylleptic := gSm.toSyllepticMonoidalBicategory
  isSymmetric := gSm.symmetric

/-- The invertible 2-cell of value `n` between 1-cells of equal degree; its inverse has value
`-n`. -/
def isoOfInt {a b : GModel.{u}} {f g : a ⟶ b} (h : deg f = deg g) (n : ℤ) : f ≅ g :=
  ⟨cell h n, cell h.symm (-n), hom₂_ext (add_neg_cancel n), hom₂_ext (neg_add_cancel n)⟩

end CategoryTheory.Bicategory.IntegerModel
