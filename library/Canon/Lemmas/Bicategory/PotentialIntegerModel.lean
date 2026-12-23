/-
A symmetric monoidal bicategory of integers in which the components of the associator and of the
braiding have non-zero potentials.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.Tactic.Ring

/-!
# A symmetric monoidal bicategory of integers with potentials

The objects are integers. A 1-cell, between any two objects, is a pair of a degree and a
potential, both integers, which add under composition and tensor product. A 2-cell `η : f ⟶ g`
exists only between 1-cells of equal degree, is determined by an integer `weight η`, and weights
add under vertical composition and tensor product and are kept by whiskering. The coherence cells
of the bicategory have weight `0`.

The component at `(a, b, c)` of the associator has potential `a² * b * c` and that of the
braiding at `(a, b)` has potential `a² * b`; the unitors have potential `0`. A naturality cell of
such a transformation has the change of potential as its weight, and so the structure 2-cells
between composites of these components have weights which depend on the objects. A 2-cell is
stored as its weight less the difference of the potentials of source and target; with that
coordinate each axiom compares zero with zero.

* `PotentialIntegerModel.weight`: the weight of a 2-cell; `PotentialIntegerModel.hom₂_ext`:
  2-cells with equal weights are equal.
* `PotentialIntegerModel.pM`, `PotentialIntegerModel.pSm`: the monoidal and the symmetric
  monoidal structure.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.PotentialIntegerModel

/-- The objects: an integer. -/
structure PObj : Type where
  /-- The integer. -/
  n : ℤ

/-- The 1-cells `a → b`: a degree and a potential, whatever `a` and `b`. -/
structure PCell₁ (a b : PObj) : Type where
  /-- The degree. -/
  k : ℤ
  /-- The potential. -/
  p : ℤ

/-- The 2-cells `f ⟶ g`: only between 1-cells of equal degree, carrying an integer. -/
@[ext] structure PCell₂ {a b : PObj} (f g : PCell₁ a b) : Type where
  /-- The degrees agree. -/
  eq : f.k = g.k
  /-- The weight less the difference of the potentials. -/
  v : ℤ

/-- The hom-categories. -/
instance (a b : PObj) : Category.{0} (PCell₁ a b) where
  Hom f g := PCell₂ f g
  id _ := ⟨rfl, 0⟩
  comp x y := ⟨x.eq.trans y.eq, x.v + y.v⟩
  id_comp x := PCell₂.ext (zero_add x.v)
  comp_id x := PCell₂.ext (add_zero x.v)
  assoc x y z := PCell₂.ext (add_assoc x.v y.v z.v)

/-- The invertible 2-cell of coordinate `0` between 1-cells of equal degree. -/
def iso₀ {a b : PObj} {f g : PCell₁ a b} (h : f.k = g.k) : f ≅ g :=
  ⟨⟨h, 0⟩, ⟨h.symm, 0⟩, rfl, rfl⟩

/-- The bicategory: degrees and potentials add under composition of 1-cells. -/
instance : Bicategory.{0, 0} PObj where
  Hom a b := PCell₁ a b
  id _ := ⟨0, 0⟩
  comp f g := ⟨f.k + g.k, f.p + g.p⟩
  whiskerLeft f _ _ η := PCell₂.mk (congrArg (f.k + ·) (PCell₂.eq η)) (PCell₂.v η)
  whiskerRight η g := PCell₂.mk (congrArg (· + g.k) (PCell₂.eq η)) (PCell₂.v η)
  associator f g h := iso₀ (add_assoc f.k g.k h.k)
  leftUnitor f := iso₀ (zero_add f.k)
  rightUnitor f := iso₀ (add_zero f.k)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := PCell₂.ext ((zero_add (PCell₂.v η + 0)).trans (add_zero _)).symm
  comp_whiskerLeft _ _ _ _ η := PCell₂.ext ((zero_add (PCell₂.v η + 0)).trans (add_zero _)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := PCell₂.ext ((zero_add (PCell₂.v η + 0)).trans (add_zero _)).symm
  whiskerRight_comp η _ _ := PCell₂.ext ((zero_add (PCell₂.v η + 0)).trans (add_zero _)).symm
  whisker_assoc _ _ _ η _ := PCell₂.ext ((zero_add (PCell₂.v η + 0)).trans (add_zero _)).symm
  whisker_exchange η θ := PCell₂.ext (add_comm (PCell₂.v θ) (PCell₂.v η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The degree of a 1-cell. -/
def deg {a b : PObj} (f : a ⟶ b) : ℤ := PCell₁.k (show PCell₁ a b from f)

/-- The potential of a 1-cell. -/
def pot {a b : PObj} (f : a ⟶ b) : ℤ := PCell₁.p (show PCell₁ a b from f)

/-- The stored coordinate of a 2-cell. -/
def coord {a b : PObj} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := PCell₂.v x

/-- The weight of a 2-cell. -/
def weight {a b : PObj} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := coord x + pot f - pot g

/-- 2-cells of the model are determined by their weight. -/
theorem hom₂_ext {a b : PObj} {f g : a ⟶ b} {x y : f ⟶ g} (h : weight x = weight y) : x = y :=
  PCell₂.ext (by unfold weight coord at h; omega)

/-- The weight of an identity 2-cell is `0`. -/
theorem weight_id {a b : PObj} (f : a ⟶ b) : weight (𝟙 f) = 0 := by
  show 0 + pot f - pot f = 0
  omega

/-- The weight of a vertical composite is the sum of the weights. -/
theorem weight_comp {a b : PObj} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    weight (x ≫ y) = weight x + weight y := by
  show coord x + coord y + pot f - pot h = (coord x + pot f - pot g) + (coord y + pot g - pot h)
  omega

/-- Whiskering on the left keeps the weight. -/
theorem weight_whiskerLeft {a b c : PObj} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    weight (f ◁ x) = weight x := by
  show coord x + (pot f + pot g) - (pot f + pot h) = coord x + pot g - pot h
  omega

/-- Whiskering on the right keeps the weight. -/
theorem weight_whiskerRight {a b c : PObj} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    weight (x ▷ h) = weight x := by
  show coord x + (pot f + pot h) - (pot g + pot h) = coord x + pot f - pot g
  omega

/-- The 1-cell of degree `k` and potential `p` between two objects. -/
def oneCell (a b : PObj) (k p : ℤ) : a ⟶ b := PCell₁.mk k p

/-- The invertible 2-cell of weight `w` between 1-cells of equal degree. -/
def isoOfWeight {a b : PObj} {f g : a ⟶ b} (h : deg f = deg g) (w : ℤ) : f ≅ g where
  hom := PCell₂.mk h (w - pot f + pot g)
  inv := PCell₂.mk h.symm (-(w - pot f + pot g))
  hom_inv_id := PCell₂.ext (add_neg_cancel (w - pot f + pot g))
  inv_hom_id := PCell₂.ext (neg_add_cancel (w - pot f + pot g))

/-- The 2-cell `isoOfWeight h w` has weight `w`. -/
theorem weight_isoOfWeight {a b : PObj} {f g : a ⟶ b} (h : deg f = deg g) (w : ℤ) :
    weight (isoOfWeight h w).hom = w := by
  show w - pot f + pot g + pot f - pot g = w
  omega

/-- Strong transformations into the model between pseudofunctors with equal degrees and
coordinates: the component at `x` has degree `0` and potential `φ x`, and the naturality cells
have coordinate `0`. -/
def pTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PObj) (φ : B → ℤ)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), coord (F.map₂ η) = coord (G.map₂ η))
    (hid : ∀ x, coord (F.mapId x).hom = coord (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      coord (F.mapComp f g).hom = coord (G.mapComp f g).hom) :
    F ⟶ G where
  app x := PCell₁.mk 0 (φ x)
  naturality f := iso₀ (show deg (F.map f) + 0 = 0 + deg (G.map f) by simp [hk f])
  naturality_naturality η := by
    apply PCell₂.ext; show coord (F.map₂ η) + 0 = 0 + coord (G.map₂ η); simp [hv η]
  naturality_id x := by
    apply PCell₂.ext
    show 0 + coord (G.mapId x).hom = coord (F.mapId x).hom + (0 + 0); simp [hid x]
  naturality_comp f g := by
    apply PCell₂.ext
    show 0 + coord (G.mapComp f g).hom = coord (F.mapComp f g).hom + (0 + (0 + (0 + (0 + 0))))
    simp [hcomp f g]

/-- Invertible modifications into the model between strong transformations with components of
equal degree and naturality cells of equal coordinate. -/
def pModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ PObj} (η θ : F ⟶ G)
    (hk : ∀ x, deg (η.app x) = deg (θ.app x))
    (hv : ∀ {a b : B} (f : a ⟶ b), coord (η.naturality f).hom = coord (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => iso₀ (hk x)) (fun f => by
    apply PCell₂.ext
    show 0 + coord (θ.naturality f).hom = coord (η.naturality f).hom + 0
    simp [hv f])

/-- Equivalences of pseudofunctors into the model with component potentials `φ`, the inverse
having the potentials `-φ`. -/
def pEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PObj) (φ : B → ℤ)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), coord (F.map₂ η) = coord (G.map₂ η))
    (hid : ∀ x, coord (F.mapId x).hom = coord (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      coord (F.mapComp f g).hom = coord (G.mapComp f g).hom) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := pTrans F G φ hk hv hid hcomp)
    (g := pTrans G F (fun x => -φ x) (fun f => (hk f).symm) (fun η => (hv η).symm)
      (fun x => (hid x).symm) (fun f g => (hcomp f g).symm))
    (pModIso _ _ (fun _ => rfl) (fun _ => rfl)) (pModIso _ _ (fun _ => rfl) (fun _ => rfl))

/-- The tensor of the model: `+` on objects, degrees, potentials and coordinates. -/
def pTensor : PObj × PObj ⥤ᵖ PObj where
  obj x := ⟨x.1.n + x.2.n⟩
  map f := PCell₁.mk (PCell₁.k f.1 + PCell₁.k f.2) (PCell₁.p f.1 + PCell₁.p f.2)
  map₂ η := PCell₂.mk (congrArg₂ (· + ·) (PCell₂.eq η.1) (PCell₂.eq η.2))
    (PCell₂.v η.1 + PCell₂.v η.2)
  mapId _ := iso₀ rfl
  mapComp f g := iso₀ (add_add_add_comm _ _ _ _)
  map₂_id _ := rfl
  map₂_comp η θ := PCell₂.ext (add_add_add_comm _ _ _ _)
  map₂_whisker_left := by
    intros _ _ _ _ _ _ η
    apply PCell₂.ext
    show PCell₂.v η.1 + PCell₂.v η.2 = 0 + ((PCell₂.v η.1 + PCell₂.v η.2) + 0)
    simp
  map₂_whisker_right := by
    intros _ _ _ _ _ η _
    apply PCell₂.ext
    show PCell₂.v η.1 + PCell₂.v η.2 = 0 + ((PCell₂.v η.1 + PCell₂.v η.2) + 0)
    simp
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The associator, with potential `a² * b * c` at `(a, b, c)`. -/
def pS : TensorAssociator PObj :=
  ⟨pTensor, pEquiv _ _ (fun x => x.1.1.n ^ 2 * x.1.2.n * x.2.n) (fun _ => add_assoc _ _ _)
    (fun _ => add_assoc _ _ _) (fun _ => rfl) (fun _ _ => rfl)⟩

/-- The pentagonator. -/
def pπ : Pentagonator pS := ⟨fun _ _ _ _ => iso₀ rfl, fun _ _ _ _ => rfl⟩

/-- The associahedron condition (SM1) holds in the model. -/
theorem pπ_associahedron : pπ.Associahedron := fun _ _ _ _ _ => rfl

/-- The unit `0` and the unitors, of potential `0`. -/
def pU : TensorUnit pS :=
  ⟨⟨0⟩, pEquiv _ _ (fun _ => 0) (fun _ => zero_add _) (fun _ => zero_add _) (fun _ => rfl)
      (fun _ _ => rfl),
    pEquiv _ _ (fun _ => 0) (fun _ => add_zero _) (fun _ => add_zero _) (fun _ => rfl)
      (fun _ _ => rfl)⟩

/-- The 2-unitors. -/
def pν : TwoUnitors pU :=
  ⟨fun _ _ => iso₀ rfl, fun _ _ => rfl, fun _ _ => iso₀ rfl, fun _ _ => rfl,
    fun _ _ => iso₀ rfl, fun _ _ => rfl⟩

/-- The monoidal structure of the model. -/
def pM : MonoidalBicategory PObj where
  toTensorAssociator := pS
  pentagonator := pπ
  associahedron := pπ_associahedron
  tensorUnit := pU
  twoUnitors := pν
  unitPrism₂ := fun _ _ _ => rfl
  unitPrism₃ := fun _ _ _ => rfl

/-- The braiding, with potential `a² * b` at `(a, b)`. -/
def pβ : Braiding pS :=
  pEquiv _ _ (fun x => x.1.n ^ 2 * x.2.n) (fun _ => add_comm _ _) (fun _ => add_comm _ _)
    (fun _ => rfl) (fun _ _ => rfl)

/-- The hexagonators. -/
def pH : Hexagonators pβ :=
  ⟨fun _ _ _ => iso₀ rfl, fun _ _ _ => rfl, fun _ _ _ => iso₀ rfl, fun _ _ _ => rfl⟩

/-- The syllepsis. -/
def pσ : Syllepsis pβ := ⟨fun _ _ => iso₀ rfl, fun _ _ => rfl⟩

/-- The symmetric monoidal structure of the model. -/
def pSm : SymmetricMonoidalBicategory pS pπ pπ_associahedron pU pν where
  braiding := pβ
  hexagonators := pH
  shuffleOneThree := fun _ _ _ _ => rfl
  shuffleThreeOne := fun _ _ _ _ => rfl
  shuffleTwoTwo := fun _ _ _ _ => rfl
  breenPolytope := fun _ _ _ => rfl
  syllepsis := pσ
  compatR := fun _ _ _ => rfl
  compatS := fun _ _ _ => rfl
  symmetric := fun _ _ => rfl

end CategoryTheory.Bicategory.PotentialIntegerModel
