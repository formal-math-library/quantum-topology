/-
A monoidal bicategory of integers in which the objects have a component, and 1-cells join the
objects of one component.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# A monoidal bicategory of integers with many components

The objects of the model are pairs of integers, a component and a position. Between two objects of
the same component there is one 1-cell of each integer degree, and there is none between objects of
different components; a 2-cell between 1-cells of equal degree is an integer, its value.
Composition of 1-cells and the tensor product add degrees (and the tensor product adds components
and positions); vertical composition and the tensor product of 2-cells add values, and whiskering
keeps the value. All structure cells have value `0`.

In the model of `Canon.Lemmas.Bicategory.ConnectedIntegerModel` all objects are joined by 1-cells,
and the associativity cells of a monoidal homomorphism are natural in all three objects as soon as
they are natural in one. Here their value can depend on the component of one object and on the
positions of the others.

* `GradedIntegerModel.val`: the value of a 2-cell; `GradedIntegerModel.hom₂_ext`: 2-cells with
  equal values are equal.
* `GradedIntegerModel.isoOfInt`: the invertible 2-cell of a given value.
* `GradedIntegerModel.kM`: the monoidal structure.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.GradedIntegerModel

/-- The objects: a component and a position. -/
structure GObj : Type where
  /-- The component. -/
  c : ℤ
  /-- The position. -/
  n : ℤ

/-- The 1-cells `a → b`: an integer degree, if `a` and `b` lie in the same component. -/
structure GCell₁ (a b : GObj) : Type where
  /-- The components agree. -/
  same : a.c = b.c
  /-- The degree. -/
  k : ℤ

/-- The 2-cells `f ⟶ g`: only when `f`, `g` have the same degree, carrying an integer value. -/
@[ext] structure GCell₂ {a b : GObj} (f g : GCell₁ a b) : Type where
  /-- The degrees agree. -/
  eq : f.k = g.k
  /-- The value. -/
  v : ℤ

/-- The hom-categories: values add under vertical composition. -/
instance (a b : GObj) : Category.{0} (GCell₁ a b) where
  Hom f g := GCell₂ f g
  id _ := ⟨rfl, 0⟩
  comp x y := ⟨x.eq.trans y.eq, x.v + y.v⟩
  id_comp x := GCell₂.ext (zero_add x.v)
  comp_id x := GCell₂.ext (add_zero x.v)
  assoc x y z := GCell₂.ext (add_assoc x.v y.v z.v)

/-- The invertible 2-cell of value `0` between 1-cells of equal degree. -/
def iso₀ {a b : GObj} {f g : GCell₁ a b} (h : f.k = g.k) : f ≅ g :=
  ⟨⟨h, 0⟩, ⟨h.symm, 0⟩, rfl, rfl⟩

/-- The bicategory of the model: degrees add under composition of 1-cells; whiskering keeps the
value. -/
instance : Bicategory.{0, 0} GObj where
  Hom a b := GCell₁ a b
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.same.trans g.same, f.k + g.k⟩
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
def val {a b : GObj} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := GCell₂.v x

/-- 2-cells of the model are determined by their value. -/
theorem hom₂_ext {a b : GObj} {f g : a ⟶ b} {x y : f ⟶ g} (h : val x = val y) : x = y :=
  GCell₂.ext h

/-- The value of a vertical composite is the sum of the values. -/
@[simp] theorem val_comp {a b : GObj} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    val (x ≫ y) = val x + val y := rfl

/-- The identity 2-cell has value `0`. -/
@[simp] theorem val_id {a b : GObj} (f : a ⟶ b) : val (𝟙 f) = 0 := rfl

/-- Whiskering on the left keeps the value. -/
@[simp] theorem val_whiskerLeft {a b c : GObj} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    val (f ◁ x) = val x := rfl

/-- Whiskering on the right keeps the value. -/
@[simp] theorem val_whiskerRight {a b c : GObj} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    val (x ▷ h) = val x := rfl

/-- Value rule: composing with a 2-cell of value `0` on the right keeps the value. -/
theorem val_comp_left_eq {a b : GObj} {f g h : a ⟶ b} {x : f ⟶ g} {y : g ⟶ h} {p : ℤ}
    (hx : val x = p) (hy : val y = 0) : val (x ≫ y) = p :=
  (congrArg₂ (· + ·) hx hy).trans (add_zero p)

/-- Value rule: composing with a 2-cell of value `0` on the left keeps the value. -/
theorem val_comp_right_eq {a b : GObj} {f g h : a ⟶ b} {x : f ⟶ g} {y : g ⟶ h} {q : ℤ}
    (hx : val x = 0) (hy : val y = q) : val (x ≫ y) = q :=
  (congrArg₂ (· + ·) hx hy).trans (zero_add q)

/-- Value rule: whiskering on the left keeps the value. -/
theorem val_whiskerLeft_eq {a b c : GObj} (f : a ⟶ b) {g h : b ⟶ c} {x : g ⟶ h} {p : ℤ}
    (hx : val x = p) : val (f ◁ x) = p := hx

/-- Value rule: whiskering on the right keeps the value. -/
theorem val_whiskerRight_eq {a b c : GObj} {f g : a ⟶ b} {x : f ⟶ g} {p : ℤ} (hx : val x = p)
    (h : b ⟶ c) : val (x ▷ h) = p := hx

/-- Value rule: the pasting of naturality squares of value `0` has value `0`. -/
theorem val_pasteNat_zero {a b c a' b' c' : GObj} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {n₁ : u ≫ x₁' ≅ x₁ ≫ v}
    {n₂ : v ≫ x₂' ≅ x₂ ≫ w} (h₁ : val n₁.hom = 0) (h₂ : val n₂.hom = 0) :
    val (pasteNat n₁ n₂).hom = 0 := by
  show 0 + (val n₁.hom + (0 + (val n₂.hom + 0))) = 0
  omega

/-- The naturality square of an identity transformation has value `0`. -/
theorem val_idNat {a b : GObj} (f : a ⟶ b) : val (idNat f).hom = 0 := rfl

/-- Value rule: the identity homomorphism sends a naturality square of value `0` to one of value
`0` (its image conjugated by the composition constraints, which are identities). -/
theorem val_mapSquare_id_zero {a b c d : GObj} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    {n : p ≫ x' ≅ x ≫ q} (h : val n.hom = 0) :
    val (((Pseudofunctor.id GObj).mapComp p x').symm ≪≫ (Pseudofunctor.id GObj).map₂Iso n ≪≫
      (Pseudofunctor.id GObj).mapComp x q).hom = 0 := by
  show 0 + (val n.hom + 0) = 0
  omega

/-- The degree of a 1-cell of the model. -/
def deg {a b : GObj} (f : a ⟶ b) : ℤ := GCell₁.k (show GCell₁ a b from f)

/-- The 1-cell of degree `k` between two objects of the same component. -/
def oneCell (a b : GObj) (h : a.c = b.c) (k : ℤ) : a ⟶ b := GCell₁.mk h k

/-- The invertible 2-cell of value `n` between 1-cells of equal degree; its inverse has value
`-n`. -/
def isoOfInt {a b : GObj} {f g : a ⟶ b} (h : deg f = deg g) (n : ℤ) : f ≅ g :=
  ⟨⟨h, n⟩, ⟨h.symm, -n⟩, hom₂_ext (add_neg_cancel n), hom₂_ext (neg_add_cancel n)⟩

/-- Strong transformations into the model between pseudofunctors with equal degrees on 1-cells,
equal values on 2-cells and on the structure cells: the components have degree `0` and the
naturality cells value `0`. -/
def kTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ GObj) (hc : ∀ x, (F.obj x).c = (G.obj x).c)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    F ⟶ G where
  app x := GCell₁.mk (hc x) 0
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
def kModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ GObj} (η θ : F ⟶ G)
    (hk : ∀ x, deg (η.app x) = deg (θ.app x))
    (hv : ∀ {a b : B} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => iso₀ (hk x)) (fun f => by
    apply hom₂_ext
    show 0 + val (θ.naturality f).hom = val (η.naturality f).hom + 0
    simp [hv f])

/-- Equivalences of pseudofunctors into the model under the hypotheses of `kTrans`. -/
def kEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ GObj) (hc : ∀ x, (F.obj x).c = (G.obj x).c)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := kTrans F G hc hk hv hid hcomp)
    (g := kTrans G F (fun x => (hc x).symm) (fun f => (hk f).symm) (fun η => (hv η).symm)
      (fun x => (hid x).symm) (fun f g => (hcomp f g).symm))
    (kModIso _ _ (fun _ => rfl) (fun _ => rfl)) (kModIso _ _ (fun _ => rfl) (fun _ => rfl))

/-- The tensor of the model: `+` on objects, degrees and values. -/
def kTensor : GObj × GObj ⥤ᵖ GObj where
  obj x := ⟨x.1.c + x.2.c, x.1.n + x.2.n⟩
  map f := GCell₁.mk (congrArg₂ (· + ·) (GCell₁.same f.1) (GCell₁.same f.2))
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

/-- The associator of the model (`(a + b) + c = a + (b + c)` on degrees and values). -/
def kS : TensorAssociator GObj :=
  ⟨kTensor, kEquiv _ _ (fun _ => add_assoc _ _ _) (fun _ => add_assoc _ _ _)
    (fun _ => add_assoc _ _ _) (fun _ => rfl) (fun _ _ => rfl)⟩

/-- Value rule: the tensor of naturality squares of value `0` has value `0`. -/
theorem val_tensorNat_zero {a b a' b' c d c' d' : GObj} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} {σ : u ≫ x' ≅ x ≫ u'}
    {τ : v ≫ y' ≅ y ≫ v'} (hσ : val σ.hom = 0) (hτ : val τ.hom = 0) :
    val (kS.tensorNat σ τ).hom = 0 := by
  show 0 + ((val σ.hom + val τ.hom) + 0) = 0
  omega

/-- The naturality squares of the associator of the model have value `0`. -/
theorem val_assocNat {X Y Z X' Y' Z' : GObj} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val (kS.assocNat f g h).hom = 0 := rfl

/-- The comparison `A ⊗ B → A ⊗ B` of the identity homomorphism with the tensor of the model:
components of degree `0`, naturality cells of value `0`. -/
def kχ : ((Pseudofunctor.id GObj).prod (Pseudofunctor.id GObj)).comp kS.tensor ≌
    kS.tensor.comp (Pseudofunctor.id GObj) :=
  kEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The naturality cells of `kχ` have value `0`. -/
theorem val_kχ_naturality {X Y : GObj × GObj} (f : X ⟶ Y) : val (kχ.hom.naturality f).hom = 0 :=
  rfl

/-- The pentagonator of the model, of value `0`. -/
def kπ : Pentagonator kS := ⟨fun _ _ _ _ => iso₀ rfl, fun _ _ _ _ => rfl⟩

/-- The associahedron condition (SM1) holds in the model. -/
theorem kπ_associahedron : kπ.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit `0` and the unitors of the model. -/
def kU : TensorUnit kS :=
  ⟨⟨0, 0⟩,
    kEquiv _ _ (fun _ => zero_add _) (fun _ => zero_add _) (fun _ => zero_add _) (fun _ => rfl)
      (fun _ _ => rfl),
    kEquiv _ _ (fun _ => add_zero _) (fun _ => add_zero _) (fun _ => add_zero _) (fun _ => rfl)
      (fun _ _ => rfl)⟩

/-- The 2-unitors of the model, of value `0`. -/
def kν : TwoUnitors kU :=
  ⟨fun _ _ => iso₀ rfl, fun _ _ => rfl, fun _ _ => iso₀ rfl, fun _ _ => rfl,
    fun _ _ => iso₀ rfl, fun _ _ => rfl⟩

/-- The unit condition (SM2.i) holds in the model. -/
theorem kν_unitPrism₂ : kν.UnitPrism₂ kπ := fun _ _ _ => rfl

/-- The unit condition (SM2.ii) holds in the model. -/
theorem kν_unitPrism₃ : kν.UnitPrism₃ kπ := fun _ _ _ => rfl

/-- The monoidal structure of the model. -/
def kM : MonoidalBicategory GObj where
  toTensorAssociator := kS
  pentagonator := kπ
  associahedron := kπ_associahedron
  tensorUnit := kU
  twoUnitors := kν
  unitPrism₂ := kν_unitPrism₂
  unitPrism₃ := kν_unitPrism₃

end CategoryTheory.Bicategory.GradedIntegerModel
