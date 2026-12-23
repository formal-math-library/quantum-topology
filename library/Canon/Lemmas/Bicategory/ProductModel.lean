/-
A symmetric monoidal bicategory of integers whose 2-cells multiply: a model with 2-cells that
are not invertible.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat

/-!
# The symmetric monoidal bicategory of integers with multiplied values

The objects of the model are integers, with a 1-cell `a → b` only when `a = b`, carrying an
integer degree; a 2-cell between 1-cells of equal degree is an integer, its value.  Composition
of 1-cells and the tensor product add objects and degrees; vertical composition and the tensor
product of 2-cells multiply values, and whiskering keeps the value.  All structure cells have
value `1`, so the axioms of a symmetric monoidal bicategory hold, and an equation between
composite 2-cells holds exactly when the values on both sides have the same product.  The
2-cells of value `0` are not invertible, and they are idempotent.

* `ProductModel.prodSym`: the model, bundled as a symmetric monoidal bicategory.
* `ProductModel.val`: the value of a 2-cell; `ProductModel.hom₂_ext`: 2-cells with equal
  values are equal.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ProductModel

/-- The objects: an integer. -/
structure PModel : Type where
  /-- The integer. -/
  n : ℤ

/-- The 1-cells `a → b`: only when `a = b`, carrying an integer degree. -/
structure PCell₁ (a b : PModel) : Type where
  /-- The source and target agree. -/
  eq : a.n = b.n
  /-- The degree. -/
  k : ℤ

/-- The 2-cells `f ⟶ g`: only when `f`, `g` have the same degree, carrying an integer value. -/
@[ext] structure PCell₂ {a b : PModel} (f g : PCell₁ a b) : Type where
  /-- The degrees agree. -/
  eq : f.k = g.k
  /-- The value. -/
  v : ℤ

/-- The hom-categories: values multiply under vertical composition. -/
instance (a b : PModel) : Category.{0} (PCell₁ a b) where
  Hom f g := PCell₂ f g
  id _ := ⟨rfl, 1⟩
  comp x y := ⟨x.eq.trans y.eq, x.v * y.v⟩
  id_comp x := PCell₂.ext (one_mul x.v)
  comp_id x := PCell₂.ext (mul_one x.v)
  assoc x y z := PCell₂.ext (mul_assoc x.v y.v z.v)

/-- The 2-cell of value `v` between 1-cells of equal degree. -/
def cell {a b : PModel} {f g : PCell₁ a b} (h : f.k = g.k) (v : ℤ) : f ⟶ g := ⟨h, v⟩

/-- The invertible 2-cell of value `1` between 1-cells of equal degree. -/
def iso₁ {a b : PModel} {f g : PCell₁ a b} (h : f.k = g.k) : f ≅ g :=
  ⟨⟨h, 1⟩, ⟨h.symm, 1⟩, rfl, rfl⟩

/-- The bicategory of the model: degrees add under composition of 1-cells; whiskering keeps the
value. -/
instance : Bicategory.{0, 0} PModel where
  Hom a b := PCell₁ a b
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.k + g.k⟩
  whiskerLeft f _ _ η := PCell₂.mk (congrArg (f.k + ·) (PCell₂.eq η)) (PCell₂.v η)
  whiskerRight η g := PCell₂.mk (congrArg (· + g.k) (PCell₂.eq η)) (PCell₂.v η)
  associator f g h := iso₁ (add_assoc f.k g.k h.k)
  leftUnitor f := iso₁ (zero_add f.k)
  rightUnitor f := iso₁ (add_zero f.k)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := PCell₂.ext ((one_mul (PCell₂.v η * 1)).trans (mul_one _)).symm
  comp_whiskerLeft _ _ _ _ η := PCell₂.ext ((one_mul (PCell₂.v η * 1)).trans (mul_one _)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := PCell₂.ext ((one_mul (PCell₂.v η * 1)).trans (mul_one _)).symm
  whiskerRight_comp η _ _ := PCell₂.ext ((one_mul (PCell₂.v η * 1)).trans (mul_one _)).symm
  whisker_assoc _ _ _ η _ := PCell₂.ext ((one_mul (PCell₂.v η * 1)).trans (mul_one _)).symm
  whisker_exchange η θ := PCell₂.ext (mul_comm (PCell₂.v θ) (PCell₂.v η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The value of a 2-cell of the model. -/
def val {a b : PModel} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := PCell₂.v x

/-- 2-cells of the model are determined by their value. -/
theorem hom₂_ext {a b : PModel} {f g : a ⟶ b} {x y : f ⟶ g} (h : val x = val y) :
    x = y := PCell₂.ext h

/-- The value of a vertical composite is the sum of the values. -/
theorem val_comp {a b : PModel} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    val (show f ⟶ h from x ≫ y) = val x * val y := rfl

/-- The identity 2-cell has value `1`. -/
theorem val_id {a b : PModel} (f : a ⟶ b) : val (show f ⟶ f from 𝟙 f) = 1 := rfl

/-- Whiskering on the left keeps the value. -/
theorem val_whiskerLeft {a b c : PModel} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    val (f ◁ x) = val x := rfl

/-- Whiskering on the right keeps the value. -/
theorem val_whiskerRight {a b c : PModel} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    val (x ▷ h) = val x := rfl

/-- The associators of the model have value `1`. -/
theorem val_associator {a b c d : PModel} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (α_ f g h).hom = 1 ∧ val (α_ f g h).inv = 1 := ⟨rfl, rfl⟩

/-- The left unitors of the model have value `1`. -/
theorem val_leftUnitor {a b : PModel} (f : a ⟶ b) :
    val (λ_ f).hom = 1 ∧ val (λ_ f).inv = 1 := ⟨rfl, rfl⟩

/-- The right unitors of the model have value `1`. -/
theorem val_rightUnitor {a b : PModel} (f : a ⟶ b) :
    val (ρ_ f).hom = 1 ∧ val (ρ_ f).inv = 1 := ⟨rfl, rfl⟩

/-- The values of the two directions of an invertible 2-cell multiply to `1`. -/
theorem val_hom_mul_val_inv {a b : PModel} {f g : a ⟶ b} (e : f ≅ g) :
    val e.hom * val e.inv = 1 :=
  congrArg val e.hom_inv_id

/-- The degree of a 1-cell of the model. -/
def deg {a b : PModel} (f : a ⟶ b) : ℤ := PCell₁.k (show PCell₁ a b from f)

/-- The 1-cell of degree `k` on an object. -/
def oneCell (a : PModel) (k : ℤ) : a ⟶ a := PCell₁.mk rfl k

/-- Strong transformations into the model between pseudofunctors with equal values on objects,
equal degrees on 1-cells, equal values on 2-cells and on the structure cells. -/
def pTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PModel)
    (hobj : ∀ x, (F.obj x).n = (G.obj x).n)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    F ⟶ G where
  app x := PCell₁.mk (hobj x) 0
  naturality f := iso₁ (show deg (F.map f) + 0 = 0 + deg (G.map f) by simp [hk f])
  naturality_naturality η := by
    apply hom₂_ext; show val (F.map₂ η) * 1 = 1 * val (G.map₂ η); simp [hv η]
  naturality_id x := by
    apply hom₂_ext; show 1 * val (G.mapId x).hom = val (F.mapId x).hom * (1 * 1); simp [hid x]
  naturality_comp f g := by
    apply hom₂_ext
    show 1 * val (G.mapComp f g).hom = val (F.mapComp f g).hom * (1 * (1 * (1 * (1 * 1))))
    simp [hcomp f g]

/-- Invertible modifications into the model between strong transformations with components of
equal degree and naturality cells of equal value. -/
def pModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ PModel} (η θ : F ⟶ G)
    (hk : ∀ x, deg (η.app x) = deg (θ.app x))
    (hv : ∀ {a b : B} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => iso₁ (hk x)) (fun f => by
    apply hom₂_ext
    show 1 * val (θ.naturality f).hom = val (η.naturality f).hom * 1
    simp [hv f])

/-- Equivalences of pseudofunctors into the model under the hypotheses of `pTrans`. -/
def pEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PModel)
    (hobj : ∀ x, (F.obj x).n = (G.obj x).n)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := pTrans F G hobj hk hv hid hcomp)
    (g := pTrans G F (fun x => (hobj x).symm) (fun f => (hk f).symm) (fun η => (hv η).symm)
      (fun x => (hid x).symm) (fun f g => (hcomp f g).symm))
    (pModIso _ _ (fun _ => rfl) (fun _ => rfl)) (pModIso _ _ (fun _ => rfl) (fun _ => rfl))

/-- The tensor of the model: `+` on objects and degrees, `*` on values. -/
def pTensor : PModel × PModel ⥤ᵖ PModel where
  obj x := ⟨x.1.n + x.2.n⟩
  map f := PCell₁.mk (congrArg₂ (· + ·) (PCell₁.eq f.1) (PCell₁.eq f.2))
    (PCell₁.k f.1 + PCell₁.k f.2)
  map₂ η := PCell₂.mk (congrArg₂ (· + ·) (PCell₂.eq η.1) (PCell₂.eq η.2))
    (PCell₂.v η.1 * PCell₂.v η.2)
  mapId _ := iso₁ rfl
  mapComp f g := iso₁ (add_add_add_comm _ _ _ _)
  map₂_id _ := rfl
  map₂_comp η θ := PCell₂.ext (mul_mul_mul_comm _ _ _ _)
  map₂_whisker_left := by
    intros _ _ _ _ _ _ η
    apply hom₂_ext
    show PCell₂.v η.1 * PCell₂.v η.2 = 1 * ((PCell₂.v η.1 * PCell₂.v η.2) * 1)
    simp
  map₂_whisker_right := by
    intros _ _ _ _ _ η _
    apply hom₂_ext
    show PCell₂.v η.1 * PCell₂.v η.2 = 1 * ((PCell₂.v η.1 * PCell₂.v η.2) * 1)
    simp
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The associator of the model (`(a + b) + c = a + (b + c)` on objects and degrees). -/
def pS : TensorAssociator PModel :=
  ⟨pTensor, pEquiv _ _ (fun _ => add_assoc _ _ _) (fun _ => add_assoc _ _ _)
    (fun _ => mul_assoc _ _ _) (fun _ => rfl) (fun _ _ => rfl)⟩

/-- The pentagonator of the model, of value `1`. -/
def pπ : Pentagonator pS := ⟨fun _ _ _ _ => iso₁ rfl, fun _ _ _ _ => rfl⟩

/-- The associahedron condition (SM1) holds in the model. -/
theorem gπ_associahedron : pπ.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit `0` and the unitors of the model. -/
def pU : TensorUnit pS :=
  ⟨⟨0⟩, pEquiv _ _ (fun _ => zero_add _) (fun _ => zero_add _) (fun _ => one_mul _)
      (fun _ => rfl) (fun _ _ => rfl),
    pEquiv _ _ (fun _ => add_zero _) (fun _ => add_zero _) (fun _ => mul_one _)
      (fun _ => rfl) (fun _ _ => rfl)⟩

/-- The 2-unitors of the model, of value `1`. -/
def pν : TwoUnitors pU :=
  ⟨fun _ _ => iso₁ rfl, fun _ _ => rfl, fun _ _ => iso₁ rfl, fun _ _ => rfl,
    fun _ _ => iso₁ rfl, fun _ _ => rfl⟩

/-- The braiding of the model (`a + b = b + a` on objects and degrees). -/
def pβ : Braiding pS :=
  pEquiv _ _ (fun _ => add_comm _ _) (fun _ => add_comm _ _) (fun _ => mul_comm _ _)
    (fun _ => rfl) (fun _ _ => rfl)

/-- The hexagonators of the model, of value `1`. -/
def pH : Hexagonators pβ :=
  ⟨fun _ _ _ => iso₁ rfl, fun _ _ _ => rfl, fun _ _ _ => iso₁ rfl, fun _ _ _ => rfl⟩

/-- (SM3.i) in the model. -/
theorem gH_shuffleOneThree : pH.ShuffleOneThree pπ := fun _ _ _ _ => rfl

/-- (SM3.ii) in the model. -/
theorem gH_shuffleThreeOne : pH.ShuffleThreeOne pπ := fun _ _ _ _ => rfl

/-- (SM4) in the model. -/
theorem gH_shuffleTwoTwo : pH.ShuffleTwoTwo pπ := fun _ _ _ _ => rfl

/-- (SM5) in the model. -/
theorem gH_breenPolytope : pH.BreenPolytope := fun _ _ _ => rfl

/-- The syllepsis of the model, of value `1`. -/
def pσ : Syllepsis pβ := ⟨fun _ _ => iso₁ rfl, fun _ _ => rfl⟩

/-- (SM6.i) in the model. -/
theorem gσ_compatR : pσ.CompatR pH := fun _ _ _ => rfl

/-- (SM6.ii) in the model. -/
theorem gσ_compatS : pσ.CompatS pH := fun _ _ _ => rfl

/-- (SM7) in the model. -/
theorem gσ_symmetric : pσ.Symmetric := fun _ _ => rfl

/-- The symmetric monoidal structure of the model. -/
def pSm : SymmetricMonoidalBicategory pS pπ gπ_associahedron pU pν where
  braiding := pβ
  hexagonators := pH
  shuffleOneThree := gH_shuffleOneThree
  shuffleThreeOne := gH_shuffleThreeOne
  shuffleTwoTwo := gH_shuffleTwoTwo
  breenPolytope := gH_breenPolytope
  syllepsis := pσ
  compatR := gσ_compatR
  compatS := gσ_compatS
  symmetric := gσ_symmetric

/-- The unit condition (SM2.i) holds in the model. -/
theorem gν_unitPrism₂ : pν.UnitPrism₂ pπ := fun _ _ _ => rfl

/-- The unit condition (SM2.ii) holds in the model. -/
theorem gν_unitPrism₃ : pν.UnitPrism₃ pπ := fun _ _ _ => rfl

/-- The symmetric monoidal bicategory of integers, bundled. -/
abbrev prodSym : SymMonBicat.{0, 0, 0} where
  carrier := PModel
  monoidal :=
    { toTensorAssociator := pS
      pentagonator := pπ
      associahedron := gπ_associahedron
      tensorUnit := pU
      twoUnitors := pν
      unitPrism₂ := gν_unitPrism₂
      unitPrism₃ := gν_unitPrism₃ }
  sylleptic := pSm.toSyllepticMonoidalBicategory
  isSymmetric := pSm.symmetric

end CategoryTheory.Bicategory.ProductModel
