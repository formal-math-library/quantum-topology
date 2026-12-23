/-
Tests of central homomorphisms and of Drinfeld centres on discrete deloopings: the homomorphism
of a map of commutative monoids lifts to the centre exactly by the expected cochains, it is the
centre in some cases and not in others, and each law of a central homomorphism fails somewhere.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.HigherFusion.FusionTwo.HalfBraiding.Sanity
import Canon.Lemmas.Bicategory.ConnectedIntegerData
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.Presemisimple.LinearisationDim
import Canon.Lemmas.HigherFusion.FusionTwo.CentreOfSuspension
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentreHom
import Canon.Lemmas.HigherFusion.FusionTwo.LinearCentre
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.LocallyDiscreteCentre
import Canon.Lemmas.HigherFusion.FusionTwo.RestrictScalars
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.UniqueCentre
import Canon.Lemmas.TensorCat.PointedSymmetric
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidUnique
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift.Unique
import Canon.Lemmas.Checks.HigherFusion.MonoidGraded
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Supplements.FreeLinear.Laws
import Mathlib.CategoryTheory.Monoidal.Center
import Canon.Lemmas.HigherFusion.FusionTwo.CentreComparison

namespace HigherFusion.DrinfeldCentreSanity

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

open DiscDeloop TensorAssociator HalfBraidingSanity

/-- The 2-cells of the models are the elements of `ℤ/3`. -/
abbrev A := ZMod 3

variable {G H : Type u} [AddCommMonoid G] [AddCommMonoid H]

/-- The homomorphism of bicategories of a map on objects. -/
def mapFunctor (φ : G →+ H) : DiscDeloop G A ⥤ᵖ DiscDeloop H A where
  obj p := ⟨φ p.pt⟩
  map f := ⟨by rw [f.eq]⟩
  map₂ θ := cell (val A θ)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0
  map₂_whisker_left := by intros; exact val_injective (by simp)
  map₂_whisker_right := by intros; exact val_injective (by simp)
  map₂_associator := by intros; exact val_injective (by simp)
  map₂_left_unitor := by intros; exact val_injective (by simp)
  map₂_right_unitor := by intros; exact val_injective (by simp)

set_option maxHeartbeats 1000000 in
-- the coherence axioms are evaluated by reduction
/-- The monoidal homomorphism of a map of monoids, with zero cells. -/
def mapHom (φ : G →+ H) : MonoidalHomomorphism (strictMonoidal G A) (strictMonoidal H A) where
  toPseudofunctor := mapFunctor φ
  χ := equivOfEq _ _ (fun p => DiscDeloop.ext (map_add φ p.1.pt p.2.pt).symm)
    (fun _ => rfl) (fun _ => by
      show ((0 : A) + 0) + 0 = 0 + 0
      rfl) fun _ _ => by
      show ((0 : A) + 0) + 0 = 0 + 0
      rfl
  ι := Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨DiscDeloop.ext (map_zero φ).symm⟩)
    (g := ⟨DiscDeloop.ext (map_zero φ)⟩) (isoOf 0) (isoOf 0)
  ω _ _ _ := isoOf 0
  ω_naturality _ _ _ := DiscDeloop.val_injective rfl
  γ _ := isoOf 0
  γ_naturality _ := DiscDeloop.val_injective rfl
  δ _ := isoOf 0
  δ_naturality _ := DiscDeloop.val_injective rfl
  hta1 _ _ _ _ := DiscDeloop.val_injective rfl
  hta2 _ _ := DiscDeloop.val_injective rfl

/-- Cells of the values `s` over a 1-cell out of a tensor product. -/
abbrev cellsOver {a b c : DiscDeloop H A} (e : (tensorAssociator H A).tensorObj a b ⟶ c)
    (s : H → A) : CellOver (tensorAssociator H A) (tensorFamily (pass a) (pass b)) (pass c) e :=
  fun x => isoOf (s x.pt)

/-- The 1-cell `φ b + φ b' = φ (b + b')` with cells of the values `σ`. -/
abbrev lifts (φ : G →+ H) (σ : G → G → H → A) (b b' : DiscDeloop G A) :
    CellOver (tensorAssociator H A)
      (tensorFamily (pass (⟨φ b.pt⟩ : DiscDeloop H A)) (pass ⟨φ b'.pt⟩))
      (pass (⟨φ (b.pt + b'.pt)⟩ : DiscDeloop H A))
      ⟨DiscDeloop.ext (map_add φ b.pt b'.pt).symm⟩ :=
  cellsOver _ (σ b.pt b'.pt)

/-- The conditions on cochains `r`, `σ`, `u` for a lift of `φ` to the centre. -/
structure Conditions (φ : G →+ H) (r : G → H → H → A) (σ : G → G → H → A) (u : G → G → A) :
    Prop where
  /-- `r` is a 2-cocycle. -/
  cocycle : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y
  /-- `σ` compares `r` at a sum with the sum. -/
  tensor : ∀ b b' x y, r (b + b') x y + (σ b b' x + σ b b' y) =
    σ b b' (x + y) + (r b x y + r b' x y)
  /-- `σ` is a 2-cocycle. -/
  assoc : ∀ a b d x, σ a b x + σ (a + b) d x = σ b d x + σ a (b + d) x
  /-- The braiding compares `σ` with its transpose. -/
  comm : ∀ b c x, r b x (φ c) - r b (φ c) x + σ c b x = σ b c x
  /-- The first hexagon. -/
  hexagon₁ : ∀ a b d, u a (b + d) = u a b + u a d + r a (φ b) (φ d)
  /-- The second hexagon. -/
  hexagon₂ : ∀ a b d, u (a + b) d = u a d + u b d + σ a b (φ d)

variable {φ : G →+ H} {r : G → H → H → A} {σ : G → G → H → A} {u : G → G → A}

/-- The half-braidings of the cochain `r`. -/
abbrev braidings (φ : G →+ H) {r : G → H → H → A}
    (h : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y) (b : DiscDeloop G A) :
    TwoHalfBraiding (strictMonoidal H A) ((mapHom φ).obj b) :=
  halfBraidingOf (r b.pt) (h b.pt) ⟨φ b.pt⟩

/-- The composite squares of two passes are zero. -/
theorem val_tensorSquares (a b : DiscDeloop H A) {x x' : DiscDeloop H A} (g : x ⟶ x') :
    val A (tensorFamilySquares (squaresOf 0 a) (squaresOf 0 b) g).hom = 0 := by
  simp [tensorFamilySquares, squaresOf]

/-- Pasting cells over composites adds values. -/
theorem val_compCell {a b c : DiscDeloop H A} {h : BraidFamily (tensorAssociator H A) a}
    {h' : BraidFamily (tensorAssociator H A) b} {h'' : BraidFamily (tensorAssociator H A) c}
    {f : a ⟶ b} {g : b ⟶ c} (γ : CellOver _ h h' f) (δ : CellOver _ h' h'' g)
    (x : DiscDeloop H A) :
    val A (compCell γ δ x).hom = val A (γ x).hom + val A (δ x).hom := by
  simp [compCell, val_rightComp, val_leftComp, add_comm]

/-- The cells over a tensor product of 1-cells add values. -/
theorem val_tensorCell {a b a' b' : DiscDeloop H A} {h : BraidFamily (tensorAssociator H A) a}
    {k : BraidFamily (tensorAssociator H A) b} {h' : BraidFamily (tensorAssociator H A) a'}
    {k' : BraidFamily (tensorAssociator H A) b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (γ : CellOver _ h h' f) (δ : CellOver _ k k' g) (x : DiscDeloop H A) :
    val A (tensorCell γ δ x).hom = val A (γ x).hom + val A (δ x).hom := by
  simp [tensorCell, add_comm]

/-- The cells over an identity are zero. -/
theorem val_idCell {a : DiscDeloop H A} (h : BraidFamily (tensorAssociator H A) a)
    (x : DiscDeloop H A) : val A (idCell h x).hom = 0 := by
  simp [idCell]

/-- A square of 2-cells has a value on each side. -/
theorem val_compatible {a b : DiscDeloop H A} {h : BraidFamily (tensorAssociator H A) a}
    {k : BraidFamily (tensorAssociator H A) b} {f g : a ⟶ b} (γ : CellOver _ h k f)
    (δ : CellOver _ h k g) (η : f ⟶ g) :
    CellCompatible γ δ η ↔ ∀ x, val A (δ x).hom = val A (γ x).hom := by
  constructor
  · intro e x
    have e' := congrArg (val A) (e x)
    simp [rightMap₂, leftMap₂, val_map₂] at e'
    rw [add_comm] at e'
    exact add_right_cancel e'
  · intro e x
    apply val_injective
    simp [rightMap₂, leftMap₂, val_map₂, e x, add_comm]

/-- Cells over a 1-cell out of a tensor product are natural. -/
theorem cellsOver_natural {a b c : DiscDeloop H A}
    (e : (tensorAssociator H A).tensorObj a b ⟶ c) (s : H → A) :
    CellNatural (tensorFamilySquares (squaresOf 0 a) (squaresOf 0 b)) (squaresOf 0 c)
      (cellsOver e s) := by
  intro x x' g
  obtain ⟨rfl⟩ := g
  apply val_injective
  simp [squaresOf, tensorFamilySquares, add_comm]

/-- Cells over a 1-cell out of a tensor product are monoidal exactly when they compare the
monoidality of the target with the sum of the monoidalities of the factors. -/
theorem cellsOver_monoidal_iff {a b c : DiscDeloop H A}
    (e : (tensorAssociator H A).tensorObj a b ⟶ c) (s : H → A) (ra rb rc : H → H → A) :
    CellMonoidal (tensorMonoidality (pentagonator A fun _ _ _ _ => 0) (cellsOf ra a) (cellsOf rb b))
        (cellsOf rc c) (cellsOver e s) ↔
      ∀ x y, rc x y + (s x + s y) = s (x + y) + (ra x y + rb x y) := by
  constructor
  · intro h x y
    have h' := congrArg (val A) (h ⟨x⟩ ⟨y⟩)
    simp [cellsOf, cellAtTensor, val_tensorMonoidality] at h'
    exact h'
  · intro h x y
    apply val_injective
    simpa [cellsOf, cellAtTensor, val_tensorMonoidality] using h x.pt y.pt

/-- Cells over a 1-cell are monoidal exactly when they compare the monoidalities. -/
theorem cells_monoidal_iff {a b : DiscDeloop H A} (e : a ⟶ b) (r s : H → H → A)
    (γ : CellOver (tensorAssociator H A) (pass a) (pass b) e) :
    CellMonoidal (cellsOf r a) (cellsOf s b) γ ↔
      ∀ x y : H, s x y + (val A (γ ⟨x⟩).hom + val A (γ ⟨y⟩).hom) =
        val A (γ ⟨x + y⟩).hom + r x y := by
  constructor
  · intro h x y
    have h' := congrArg (val A) (h ⟨x⟩ ⟨y⟩)
    simp [cellsOf, cellAtTensor] at h'
    exact h'
  · intro h x y
    apply val_injective
    simp [cellsOf, cellAtTensor]
    exact h x.pt y.pt

/-- Between half-braidings of one monoidality the cells of the value zero are natural and
monoidal. -/
theorem zeroCells_natural_monoidal {a b : DiscDeloop H A} (e : a ⟶ b) (r : H → H → A) :
    CellNatural (squaresOf 0 a) (squaresOf 0 b)
        (fun x => (isoOf 0 : (tensorAssociator H A).tensorHom e (𝟙 x) ≫ pass b x ≅
          pass a x ≫ (tensorAssociator H A).tensorHom (𝟙 x) e)) ∧
      CellMonoidal (cellsOf r a) (cellsOf r b)
        (fun x => (isoOf 0 : (tensorAssociator H A).tensorHom e (𝟙 x) ≫ pass b x ≅
          pass a x ≫ (tensorAssociator H A).tensorHom (𝟙 x) e)) := by
  obtain ⟨rfl⟩ := e
  exact ⟨(cellNatural_iff 0 0 0 _).2 fun _ => rfl, (cellMonoidal_iff r r 0 _).2 fun _ _ => by simp⟩

/-- The naturality of the comparisons is compatible with their cells. -/
theorem lifts_square (φ : G →+ H) (σ : G → G → H → A) (b b' : DiscDeloop G A)
    (x : DiscDeloop H A) :
    val A (compCell (lifts φ σ b b')
        (fun x => (isoOf 0 : (tensorAssociator H A).tensorHom _ (𝟙 x) ≫ pass _ x ≅
          pass _ x ≫ (tensorAssociator H A).tensorHom (𝟙 x) (𝟙 _))) x).hom =
      val A (compCell (tensorCell (h := pass _) (k := pass _) (h' := pass _) (k' := pass _)
          (f := 𝟙 _) (g := 𝟙 _) (fun _ => isoOf 0) (fun _ => isoOf 0))
        (lifts φ σ b b') x).hom := by
  simp [val_compCell, val_tensorCell, add_comm]

/-- The hexagonator of the centre is made of coherence cells only. -/
theorem val_hexagonCell {a b : DiscDeloop H A} (h : BraidFamily (tensorAssociator H A) a)
    (k : BraidFamily (tensorAssociator H A) b) (x : DiscDeloop H A) :
    val A (hexagonCell h k x).hom = 0 := by
  simp [hexagonCell, bicategoricalIsoComp, BicategoricalCoherence.iso]

/-- The comparisons of the homomorphism of a map have zero squares and zero associativity
cells. -/
theorem val_mapHom_χ (φ : G →+ H) :
    (∀ {p q : DiscDeloop G A × DiscDeloop G A} (g : p ⟶ q),
      val A ((mapHom φ).χ.hom.naturality g).hom = 0) ∧
    (∀ a b c, val A ((mapHom φ).ω a b c).hom = 0) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The constraints of the homomorphism of a map are zero. -/
theorem val_mapHom (φ : G →+ H) :
    (∀ {p q : DiscDeloop G A} {g g' : p ⟶ q} (θ : g ⟶ g'),
      val A ((mapHom φ).map₂ θ) = val A θ) ∧
    (∀ p : DiscDeloop G A, val A ((mapHom φ).mapId p).hom = 0) ∧
    (∀ {p q t : DiscDeloop G A} (g : p ⟶ q) (g' : q ⟶ t),
      val A ((mapHom φ).mapComp g g').hom = 0) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The half-braidings of `r` have zero squares and monoidality `r`. -/
theorem val_braidings (φ : G →+ H) (r : G → H → H → A)
    (hr : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y) (b : DiscDeloop G A) :
    (∀ {x x' : DiscDeloop H A} (g : x ⟶ x'), val A ((braidings φ hr b).squares g).hom = 0) ∧
    (∀ x y, val A ((braidings φ hr b).monoidality x y).hom = r b.pt x.pt y.pt) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- The associativity cells lie in the centre exactly when `σ` is a 2-cocycle. -/
theorem lifts_assoc_iff (φ : G →+ H) (σ : G → G → H → A) (a b d : DiscDeloop G A) (η) :
    (∀ x, σ a.pt b.pt x + σ (a.pt + b.pt) d.pt x = σ b.pt d.pt x + σ a.pt (b.pt + d.pt) x) ↔
      CellCompatible
        (compCell (tensorCell (lifts φ σ a b) (idCell (pass (⟨φ d.pt⟩ : DiscDeloop H A))))
          (compCell (lifts φ σ ((strictMonoidal G A).tensorObj a b) d)
            (fun x => (isoOf 0 : (tensorAssociator H A).tensorHom
              ((mapHom φ).map ((strictMonoidal G A).assocApp a b d)) (𝟙 x) ≫ pass _ x ≅
                pass _ x ≫ (tensorAssociator H A).tensorHom (𝟙 x) _))))
        (compCell (associatorCell (pentagonator A fun _ _ _ _ => 0) (pass _) (pass _) (pass _))
          (compCell (tensorCell (idCell (pass _)) (lifts φ σ b d))
            (lifts φ σ a ((strictMonoidal G A).tensorObj b d)))) η := by
  rw [val_compatible]
  simp only [val_compCell, val_tensorCell, val_idCell, val_associatorCell]
  constructor
  · intro e x
    simp [lifts, strictMonoidal]
    exact (e x.pt).symm
  · intro e x
    have e' := e ⟨x⟩
    simp [lifts, strictMonoidal] at e'
    exact e'.symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- The comparison with the braiding lies in the centre exactly when `σ` and its transpose
differ by the antisymmetrisation of `r`. -/
theorem lifts_comm_iff (φ : G →+ H) (r : G → H → H → A) (σ : G → G → H → A)
    (b c : DiscDeloop G A) (η) :
    (∀ x, r b.pt x (φ c.pt) - r b.pt (φ c.pt) x + σ c.pt b.pt x = σ b.pt c.pt x) ↔
      CellCompatible
        (compCell (braidingCell (squaresOf 0 _) (cellsOf (r b.pt) _) (pass _)) (lifts φ σ c b))
        (compCell (lifts φ σ b c) (fun x => (isoOf 0 : (tensorAssociator H A).tensorHom
          ((mapHom φ).map ((braided G A).braiding.bApp b c)) (𝟙 x) ≫ pass _ x ≅
            pass _ x ≫ (tensorAssociator H A).tensorHom (𝟙 x) _))) η := by
  rw [val_compatible]
  simp only [val_compCell, val_braidingCell]
  constructor
  · intro e x
    simp [lifts]
    exact (e x.pt).symm
  · intro e x
    have e' := e ⟨x⟩
    simp [lifts] at e'
    exact e'.symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- The first hexagon is the additivity of `u` in the second argument up to `r`. -/
theorem respectsFirst_iff (φ : G →+ H) (r : G → H → H → A)
    (hr : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y) (u : G → G → A) :
    RespectsFirstHexagon (MZ := strictMonoidal G A) (braided G A) (mapHom φ) (braidings φ hr)
        (fun b b' => isoOf (u b.pt b'.pt)) ↔
      ∀ a b d, u a (b + d) = u a b + u a d + r a (φ b) (φ d) := by
  constructor
  · intro e a b d
    have e' := congrArg (val A) (e ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp [centralHexagonA, centralHexagonB, tensorComparisonNat,
      strictMonoidal, braided, val_mapHom, val_mapHom_χ, val_braidings,
      Pseudofunctor.mapComp₃] at e'
    have e₂ : -u a (b + d) = -u a b + (-u a d + -r a (φ b) (φ d)) := e'
    linear_combination -e₂
  · intro e a b d
    apply val_injective
    simp [centralHexagonA, centralHexagonB, tensorComparisonNat,
      strictMonoidal, braided, val_mapHom, val_mapHom_χ, val_braidings,
      Pseudofunctor.mapComp₃]
    show -u a.pt (b.pt + d.pt) =
      -u a.pt b.pt + (-u a.pt d.pt + -r a.pt (φ b.pt) (φ d.pt))
    linear_combination -(e a.pt b.pt d.pt)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- The second hexagon is the additivity of `u` in the first argument up to `σ`. -/
theorem respectsSecond_iff (φ : G →+ H) (r : G → H → H → A)
    (hr : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y) (σ : G → G → H → A)
    (u : G → G → A) :
    RespectsSecondHexagon (MZ := strictMonoidal G A) (braided G A) (mapHom φ) (braidings φ hr)
        (fun b b' => isoOf (u b.pt b'.pt)) (fun b b' => lifts φ σ b b') ↔
      ∀ a b d, u (a + b) d = u a d + u b d + σ a b (φ d) := by
  constructor
  · intro e a b d
    have e' := congrArg (val A) (e ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp [centralHexagonC, centralHexagonD, tensorComparisonNat, TensorComparison.ωStar,
      val_hexagonCell, strictMonoidal, braided, val_mapHom, val_mapHom_χ,
      Pseudofunctor.mapComp₃] at e'
    have e₂ : -u (a + b) d + σ a b (φ d) = -u b d + -u a d := e'
    linear_combination -e₂
  · intro e a b d
    apply val_injective
    simp [centralHexagonC, centralHexagonD, tensorComparisonNat, TensorComparison.ωStar,
      val_hexagonCell, strictMonoidal, braided, val_mapHom, val_mapHom_χ, Pseudofunctor.mapComp₃]
    show -u (a.pt + b.pt) d.pt + σ a.pt b.pt (φ d.pt) = -u b.pt d.pt + -u a.pt d.pt
    linear_combination -(e a.pt b.pt d.pt)

/-- Half-braidings in the strict model are determined by their monoidality. -/
theorem halfBraiding_ext {a : DiscDeloop H A} (h h' : TwoHalfBraiding (strictMonoidal H A) a)
    (e : ∀ x y, val A (h.monoidality x y).hom = val A (h'.monoidality x y).hom) : h = h' := by
  have hs : ∀ {x x' : DiscDeloop H A} (g : x ⟶ x'),
      val A (h.squares g).hom = val A (h'.squares g).hom := fun g =>
    (val_squares h g).trans (val_squares h' g).symm
  obtain ⟨⟨ap, n, _, _, _⟩, _, R, _, _⟩ := h
  obtain ⟨⟨ap', n', _, _, _⟩, _, R', _, _⟩ := h'
  obtain rfl : ap = ap' := funext fun x => by
    obtain ⟨_⟩ := ap x
    obtain ⟨_⟩ := ap' x
    rfl
  obtain rfl : @n = @n' := by
    funext x x' g
    exact Iso.ext (val_injective (hs g))
  obtain rfl : R = R' := by
    funext x y
    exact Iso.ext (val_injective (e x y))
  rfl

section Unit

variable {K : Type u} {b c d p p₁ p₂ p₃ p₄ p₅ : DiscDeloop K A}

/-- The comparison of two threefold composites from cells of the value zero has the value zero. -/
theorem val_unitPaste {l₁ : b ⟶ c} {a₁ : b ⟶ p₁} {l : p₁ ⟶ c} {i : c ⟶ p₂} {r : p₂ ⟶ c}
    {a₂ : p₂ ⟶ p₃} {r₂ : p₃ ⟶ c} {i₂ : c ⟶ p₃} {i₁ : c ⟶ p₄} {r₁ : p₄ ⟶ c} {a₃ : p₄ ⟶ p₅}
    {l₂ : p₅ ⟶ c} {h₁ : b ⟶ p₄} {h₂ : p₅ ⟶ p₃} {eL : l₁ ≅ a₁ ≫ l} {eR : r ≅ a₂ ≫ r₂}
    {eM : r₁ ≅ a₃ ≫ l₂} {ε : i ≫ r ≅ 𝟙 c} {u₂ : 𝟙 p₃ ≅ r₂ ≫ i₂} {u₁ : 𝟙 c ≅ i₁ ≫ r₁}
    {s₁ : h₁ ≅ l₁ ≫ i₁} {s₂ : h₂ ≅ l₂ ≫ i₂} (hL : val A eL.hom = 0) (hR : val A eR.hom = 0)
    (hM : val A eM.hom = 0) (hε : val A ε.hom = 0) (hu₂ : val A u₂.hom = 0)
    (hu₁ : val A u₁.hom = 0) (hs₁ : val A s₁.hom = 0) (hs₂ : val A s₂.hom = 0) :
    val A (unitPaste eL eR eM ε u₂ u₁ s₁ s₂).hom = 0 := by
  simp [unitPaste, bicategoricalIsoComp, *]

/-- A 1-morphism passes a unitor by cells of the value zero with the value zero. -/
theorem val_unitorPass {R : b ⟶ c} {P : b ⟶ p₁} {r : p₁ ⟶ c} {g : c ⟶ d} {G : p₁ ⟶ p₂}
    {q : p₂ ⟶ d} {O : p₂ ⟶ p₃} {L : p₃ ⟶ d} {F : b ⟶ p₃} {τ : R ≅ P ≫ r} {n : G ≫ q ≅ r ≫ g}
    {e : q ≅ O ≫ L} {κ : F ≅ P ≫ G ≫ O} (hτ : val A τ.hom = 0) (hn : val A n.hom = 0)
    (he : val A e.hom = 0) (hκ : val A κ.hom = 0) : val A (unitorPass τ n e κ).hom = 0 := by
  simp [unitorPass, bicategoricalIsoComp, *]

/-- A unitor is changed to another one by cells of the value zero with the value zero. -/
theorem val_changeUnitor {R : b ⟶ c} {A₁ : b ⟶ p₁} {L₁ : p₁ ⟶ c} {J : c ⟶ p₂} {R₁ : p₂ ⟶ c}
    {H : p₁ ⟶ p₂} {A₂ : p₂ ⟶ p₃} {r : p₃ ⟶ c} {eL : R ≅ A₁ ≫ L₁} {s : H ≅ L₁ ≫ J}
    {u : 𝟙 c ≅ J ≫ R₁} {eR : R₁ ≅ A₂ ≫ r} (hL : val A eL.hom = 0) (hs : val A s.hom = 0)
    (hu : val A u.hom = 0) (hR : val A eR.hom = 0) : val A (changeUnitor eL s u eR).hom = 0 := by
  simp [changeUnitor, bicategoricalIsoComp, *]

/-- A factor is isolated by cells of the value zero with the value zero. -/
theorem val_afterInverse {A₁ : b ⟶ p} {B : p ⟶ b} {R : b ⟶ c} {L : p ⟶ c} {c₀ : B ≫ A₁ ≅ 𝟙 p}
    {e : R ≅ A₁ ≫ L} (hc : val A c₀.hom = 0) (he : val A e.hom = 0) :
    val A (afterInverse c₀ e).hom = 0 := by
  simp [afterInverse, *]

set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- The cells that cancel the right unitor and its inverse have the value zero. -/
theorem val_rInvHomId (x : DiscDeloop H A) :
    val A ((strictMonoidal H A).rInvHomId x).hom = 0 ∧
      val A ((strictMonoidal H A).rHomInvId x).symm.hom = 0 := by
  constructor <;>
    simp [MonoidalBicategory.rInvHomId, MonoidalBicategory.rHomInvId, MonoidalBicategory.modIso,
      strictMonoidal, tensorUnit, equivOfEq, Bicategory.Equivalence.mkOfAdjointifyCounit,
      adjointifyCounit, bicategoricalIsoComp]

/-- The image of a unit of the value zero under a tensor product has the value zero. -/
theorem val_mapUnitIso (x : DiscDeloop H A) {a b : DiscDeloop H A} {l : a ⟶ b} {r : b ⟶ a}
    {η : 𝟙 a ≅ l ≫ r} (h : val A η.hom = 0) :
    val A ((tensorLeftBy (tensorAssociator H A) x).mapUnitIso η).hom = 0 ∧
      val A ((tensorRightBy (tensorAssociator H A) x).mapUnitIso η).hom = 0 := by
  constructor
  · show (-(0 + 0) + ((0 + val A η.hom) + ((0 + 0) + 0)) : A) = 0
    simp [h]
  · show (-(0 + 0) + ((val A η.hom + 0) + ((0 + 0) + 0)) : A) = 0
    simp [h]

/-- **The unit of the centre has the trivial half-braiding** in these models. -/
theorem unitMonoidality_eq :
    unitMonoidality (strictMonoidal H A) = cellsOf (fun _ _ => (0 : A)) (⟨0⟩ : DiscDeloop H A) :=
  funext fun x => funext fun y => Iso.ext (val_injective
    (val_unitPaste neg_zero neg_zero neg_zero (val_rInvHomId _).1
      (val_mapUnitIso x (val_rInvHomId y).2).1 (val_mapUnitIso y (by simp [val_rInvHomId])).2
      (val_rightComp _ _ _) (val_leftComp _ _ _)))

/-- The cells over the unitors have the value zero. -/
theorem val_unitorCells {a : DiscDeloop H A} (g : BraidFamily (tensorAssociator H A) a)
    (x : DiscDeloop H A) : val A (leftUnitorCell (strictMonoidal H A) g x).hom = 0 ∧
      val A (rightUnitorCell (strictMonoidal H A) g x).hom = 0 :=
  ⟨val_unitorPass neg_zero rfl (val_changeUnitor
      (val_afterInverse (val_assocCounitIso_hom _ _ _) neg_zero) (val_rightComp _ _ _)
      (val_mapUnitIso _ (by simp [val_rInvHomId])).2 neg_zero) rfl,
    val_unitorPass (val_changeUnitor neg_zero (val_leftComp _ _ _)
      (val_mapUnitIso _ (by simp [val_rInvHomId])).1
      (val_afterInverse (val_assocCounitIso_hom _ _ _) neg_zero)) rfl neg_zero (by simp)⟩

/-- The half-braiding of the unit has squares of the value zero. -/
theorem val_unitBraid_naturality {x x' : DiscDeloop H A} (g : x ⟶ x') :
    val A ((unitBraid (strictMonoidal H A)).naturality g).hom = 0 :=
  (val_comp_naturality_hom _ _ _).trans (add_zero (0 : A))

end Unit

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- **The unitors are respected** exactly when the cell over the unit comparison cancels the cells
over `0 + b` and over `b + 0`. -/
theorem respectsUnitors_iff (hr : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y)
    (t) : RespectsUnitors (MZ := strictMonoidal G A) (mapHom φ) (braidings φ hr)
        (fun _ _ => isoOf 0) (fun b b' => lifts φ σ b b') t ↔
      ∀ b x, val A (t ⟨x⟩).hom + σ 0 b x = 0 ∧ val A (t ⟨x⟩).hom + σ b 0 x = 0 := by
  constructor
  · intro h b x
    have e := (val_compatible _ _ _).1 (h ⟨b⟩).1 ⟨x⟩
    have e' := (val_compatible _ _ _).1 (h ⟨b⟩).2 ⟨x⟩
    rw [val_compCell, val_tensorCell, val_idCell, val_compCell, (val_unitorCells _ _).1] at e
    rw [val_compCell, val_tensorCell, val_idCell, val_compCell, (val_unitorCells _ _).2] at e'
    change val A (t ⟨x⟩).hom + 0 + (σ 0 b x + 0) = 0 at e
    change 0 = 0 + val A (t ⟨x⟩).hom + (σ b 0 x + 0) at e'
    exact ⟨by linear_combination e, by linear_combination -e'⟩
  · intro h b
    refine ⟨(val_compatible _ _ _).2 fun x => ?_, (val_compatible _ _ _).2 fun x => ?_⟩
    · rw [val_compCell, val_tensorCell, val_idCell, val_compCell, (val_unitorCells _ _).1]
      show val A (t x).hom + 0 + (σ 0 b.pt x.pt + 0) = 0
      linear_combination (h b.pt x.pt).1
    · rw [val_compCell, val_tensorCell, val_idCell, val_compCell, (val_unitorCells _ _).2]
      show 0 = 0 + val A (t x).hom + (σ b.pt 0 x.pt + 0)
      linear_combination -(h b.pt x.pt).2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- **The unit lifts** exactly when the cells over the comparisons with zero, on either side, are
those over `0 + 0`, and these turn the half-braiding of zero into the trivial one. -/
theorem liftsUnit_iff (hr : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y) :
    LiftsUnit (MZ := strictMonoidal G A) (mapHom φ) (braidings φ hr) (fun _ _ => isoOf 0)
        (fun b b' => lifts φ σ b b') ↔
      (∀ b x, σ 0 b x = σ 0 0 x ∧ σ b 0 x = σ 0 0 x) ∧
        ∀ x y, σ 0 0 x + σ 0 0 y = σ 0 0 (x + y) + r 0 x y := by
  rw [LiftsUnit, unitMonoidality_eq]
  constructor
  · rintro ⟨t, -, ht, h⟩
    have h := (respectsUnitors_iff hr t).1 h
    have ht (x y : H) : r 0 x y + (val A (t ⟨x⟩).hom + val A (t ⟨y⟩).hom) =
        val A (t ⟨x + y⟩).hom + 0 := (cells_monoidal_iff _ _ _ t).1 ht x y
    refine ⟨fun b x => ⟨?_, ?_⟩, fun x y => ?_⟩
    · linear_combination (h b x).1 - (h 0 x).1
    · linear_combination (h b x).2 - (h 0 x).1
    · linear_combination (h 0 x).1 + (h 0 y).1 - (h 0 (x + y)).1 - ht x y
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x => isoOf (-σ 0 0 x.pt), fun {x x'} g => ?_,
      (cells_monoidal_iff _ _ _ _).2 fun x y => ?_,
      (respectsUnitors_iff hr _).2 fun b x => ⟨?_, ?_⟩⟩
    · obtain ⟨rfl⟩ := g
      apply val_injective
      simp [val_unitBraid_naturality]
      show -σ 0 0 x.pt + 0 = -0 + 0 + -σ 0 0 x.pt
      simp
    · show r 0 x y + (-σ 0 0 x + -σ 0 0 y) = -σ 0 0 (x + y) + 0
      linear_combination -h₂ x y
    · show -σ 0 0 x + σ 0 b x = 0
      linear_combination (h₁ b x).1
    · show -σ 0 0 x + σ b 0 x = 0
      linear_combination (h₁ b x).2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the composite cells are evaluated through the bundled structures
/-- Cochains that satisfy the conditions give a central homomorphism. -/
def centralOf (h : Conditions φ r σ u) :
    CentralHomomorphism (MZ := strictMonoidal G A) (braided G A) (strictMonoidal H A) :=
  CentralHomomorphism.mk (toMonoidalHomomorphism := mapHom φ)
    (halfBraiding := braidings φ h.cocycle)
    (cell := fun {b b'} _ x => isoOf 0)
    (cell_natural := fun {b b'} f => by
      obtain ⟨rfl⟩ := f
      exact (cellNatural_iff 0 0 0 _).2 fun _ => rfl)
    (cell_monoidal := fun {b b'} f => by
      obtain ⟨rfl⟩ := f
      exact (cellMonoidal_iff _ _ 0 _).2 fun _ _ => by simp)
    (cell_map₂ := fun η => (val_compatible _ _ _).2 fun _ => rfl)
    (cell_id := fun b => (val_compatible _ _ _).2 fun x => (val_idCell (pass _) x).trans rfl)
    (cell_comp := fun f g => (val_compatible _ _ _).2 fun x =>
      (val_compCell (h := pass _) (h' := pass _) (h'' := pass _) _ _ x).trans rfl)
    (tensorLift := fun b b' => lifts φ σ b b')
    (tensorLift_natural := fun _ _ => cellsOver_natural _ _)
    (tensorLift_monoidal := fun b b' =>
      (cellsOver_monoidal_iff _ _ _ _ _).2 (h.tensor b.pt b'.pt))
    (tensorLift_square := fun f g => by
      obtain ⟨rfl⟩ := f
      obtain ⟨rfl⟩ := g
      exact (val_compatible _ _ _).2 fun x => lifts_square φ σ _ _ x)
    (tensorLift_assoc := fun a b d => (lifts_assoc_iff φ σ a b d _).1 (h.assoc a.pt b.pt d.pt))
    (liftsUnit := (liftsUnit_iff h.cocycle).2 ⟨fun b x => by
      have h₁ := h.assoc 0 0 b x
      have h₂ := h.assoc b 0 0 x
      simp only [zero_add, add_zero] at h₁ h₂
      exact ⟨by linear_combination -h₁, by linear_combination h₂⟩, fun x y => by
      have h₀ := h.tensor 0 0 x y
      rw [add_zero] at h₀
      linear_combination h₀⟩)
    (u := fun b b' => isoOf (u b.pt b'.pt))
    (u_naturality := fun {b b' d d'} f g => by
      obtain ⟨rfl⟩ := f
      obtain ⟨rfl⟩ := g
      exact val_injective (by
        simp [crossSquare, tensorComparisonNat, Pseudofunctor.mapSquare, val_mapHom, val_mapHom_χ,
          val_braidings, strictMonoidal, braided]))
    (u_comm := fun b b' => (lifts_comm_iff φ r σ b b' _).1 (h.comm b.pt b'.pt))
    (hexagon₁ := (respectsFirst_iff φ r h.cocycle u).2 h.hexagon₁)
    (hexagon₂ := (respectsSecond_iff φ r h.cocycle σ u).2 h.hexagon₂)

/-- The values of a family of cells over an identity. -/
def γ' {a : DiscDeloop H A} (γ : CellOver (tensorAssociator H A) (pass a) (pass a) (𝟙 a)) (x : H) :
    A :=
  val A (γ ⟨x⟩).hom

/-- A family of cells is determined by its values. -/
theorem cochain_γ' {a : DiscDeloop H A}
    (γ : CellOver (tensorAssociator H A) (pass a) (pass a) (𝟙 a)) : cochain (γ' γ) a = γ :=
  funext fun _ => Iso.ext rfl

/-- The values of the half-braidings, of the cells over the comparisons and of the comparisons
with the braiding of a central homomorphism. -/
def HasValues (φ : G →+ H) (r : G → H → H → A) (σ : G → G → H → A) (u : G → G → A) : Prop :=
  ∃ K : CentralHomomorphism (MZ := strictMonoidal G A) (braided G A) (strictMonoidal H A),
    K.toMonoidalHomomorphism = mapHom φ ∧
    (∀ b x y, val A ((K.halfBraiding b).monoidality x y).hom = r b.pt x.pt y.pt) ∧
    (∀ b b' x, val A (K.tensorLift b b' x).hom = σ b.pt b'.pt x.pt) ∧
    ∀ b b', val A (K.u b b').hom = u b.pt b'.pt

set_option maxHeartbeats 1000000 in
-- each law is compared with its value
/-- The cochains of the central homomorphisms over `φ` are exactly those that satisfy the
conditions. -/
theorem hasValues_iff : HasValues φ r σ u ↔ Conditions φ r σ u := by
  refine ⟨?_, fun h => ⟨centralOf h, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
  rintro ⟨⟨U, hb, cl, cln, clm, cl2, clid, clc, tl, tln, tlm, tls, tla, tlu, v, vn, vc, h1, h2⟩, hU,
    hR, hT, hu⟩
  subst hU
  have hcoc : ∀ b x y z, r b x (y + z) + r b y z = r b (x + y) z + r b x y := fun b x y z => by
    have e := monoidality_isCocycle (hb ⟨b⟩) ⟨x⟩ ⟨y⟩ ⟨z⟩
    rw [hR, hR, hR, hR] at e
    exact e
  obtain rfl : hb = braidings φ hcoc := funext fun b =>
    halfBraiding_ext _ _ fun x y => hR b x y
  obtain rfl : tl = fun b b' => lifts φ σ b b' :=
    funext fun b => funext fun b' => funext fun x => Iso.ext (val_injective (hT b b' x))
  obtain rfl : v = fun b b' => isoOf (u b.pt b'.pt) :=
    funext fun b => funext fun b' => Iso.ext (val_injective (hu b b'))
  obtain rfl : @cl = fun {b b'} f x => isoOf 0 := by
    funext b b' f x
    obtain ⟨rfl⟩ := f
    exact Iso.ext (val_injective
      (((val_compatible _ _ _).1 (clid b) x).symm.trans (val_idCell (pass _) x)))
  exact ⟨hcoc, fun b b' => (cellsOver_monoidal_iff _ _ _ _ _).1 (tlm ⟨b⟩ ⟨b'⟩),
    fun a b d => (lifts_assoc_iff φ σ ⟨a⟩ ⟨b⟩ ⟨d⟩ _).2 (tla ⟨a⟩ ⟨b⟩ ⟨d⟩),
    fun b c => (lifts_comm_iff φ r σ ⟨b⟩ ⟨c⟩ _).2 (vc ⟨b⟩ ⟨c⟩),
    (respectsFirst_iff φ r hcoc u).1 h1, (respectsSecond_iff φ r hcoc σ u).1 h2⟩

section Examples

/-- The identity with zero cells is a central homomorphism, over every map of monoids. -/
theorem hasValues_zero (φ : G →+ H) : HasValues φ (fun _ => 0) (fun _ _ => 0) (fun _ => 0) :=
  hasValues_iff.2 ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- The bilinear half-braidings `r_b(x, y) = b x y` of the integers, compared with the braiding by
`u = a b (b - 1)/2`, that is `2 a (b² - b)` in `ℤ/3`, form a central homomorphism. -/
theorem hasValues_bilinear : HasValues (AddMonoidHom.id ℤ) (fun b x y => b * x * y)
    (fun _ _ => 0) (fun a b => 2 * a * (b * b - b)) := by
  refine hasValues_iff.2 ⟨fun b x y z => ?_, fun b b' x y => ?_, by simp, fun b c x => ?_,
    fun a b d => ?_, fun a b d => ?_⟩
  · simp; ring
  · simp; ring
  · simp; ring
  · simp
    have three : (3 : A) = 0 := rfl
    linear_combination (a * b * d : A) * three
  · simp; ring

/-- The inclusion of the integers as the first coordinate axis. -/
abbrev incl : ℤ →+ ℤ × ℤ := AddMonoidHom.inl ℤ ℤ

/-- The braiding must be a 1-cell of the centre: asymmetric half-braidings satisfy everything
else and give no central homomorphism. -/
theorem not_hasValues_asymmetric :
    ¬ HasValues incl (fun b x y => b * x.2 * y.1) (fun _ _ => 0) (fun _ => 0) := fun h => by
  simpa using (hasValues_iff.1 h).comm 1 1 (0, 1)

/-- The half-braiding of a tensor product is the composite one: quadratic half-braidings satisfy
everything else and give no central homomorphism. -/
theorem not_hasValues_quadratic :
    ¬ HasValues incl (fun b x y => b * b * x.2 * y.2) (fun _ _ => 0) (fun _ => 0) := fun h => by
  have := (hasValues_iff.1 h).tensor 1 1 (0, 1) (0, 1)
  simp at this
  exact absurd this (by decide)

/-- The associativity cells must lie in the centre. -/
theorem not_hasValues_nonassociative :
    ¬ HasValues incl (fun _ => 0) (fun a b x => a * a * b * b * x.2) (fun _ => 0) := fun h => by
  have := (hasValues_iff.1 h).assoc 1 1 2 (0, 1)
  simp at this
  exact absurd this (by decide)

/-- The first hexagon must hold: a comparison that is linear in the first argument alone gives no
central homomorphism. -/
theorem not_hasValues_first :
    ¬ HasValues (AddMonoidHom.id ℤ) (fun _ => 0) (fun _ _ => 0) (fun a b => a * b * b) :=
  fun h => by
    have := (hasValues_iff.1 h).hexagon₁ 1 1 1
    simp at this
    exact absurd this (by decide)

/-- The second hexagon must hold: a comparison that is linear in the second argument alone gives
no central homomorphism. -/
theorem not_hasValues_second :
    ¬ HasValues (AddMonoidHom.id ℤ) (fun _ => 0) (fun _ _ => 0) (fun a b => a * a * b) :=
  fun h => by
    have := (hasValues_iff.1 h).hexagon₂ 1 1 1
    simp at this
    exact absurd this (by decide)

/-- A comparison that is linear in the first argument alone does not respect the first hexagon. -/
theorem not_respectsFirst_int :
    ¬ RespectsFirstHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl)
      (fun a b => isoOf ((a.pt : A) * b.pt * b.pt)) := fun h => by
  have := (respectsFirst_iff _ _ _ (fun a b : ℤ => (a : A) * b * b)).1 h 1 1 1
  simp at this
  exact absurd this (by decide)

/-- A comparison that is linear in the second argument alone does not respect the second
hexagon. -/
theorem not_respectsSecond_int :
    ¬ RespectsSecondHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl)
      (fun a b => isoOf ((a.pt : A) * a.pt * b.pt))
      (fun b b' => lifts (AddMonoidHom.id ℤ) (fun _ _ _ => 0) b b') := fun h => by
  have := (respectsSecond_iff _ _ _ (fun _ _ _ => 0) (fun a b : ℤ => (a : A) * a * b)).1 h 1 1 1
  simp at this
  exact absurd this (by decide)

/-- The three objects of the first hexagon are independent: a comparison that satisfies it whenever
the first two are equal need not respect it. -/
theorem not_respectsFirst_repeated :
    ¬ RespectsFirstHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl)
      (fun a b => isoOf (if a.pt = 0 then (b.pt : A) * b.pt else 0)) := fun h => by
  have := (respectsFirst_iff _ _ _ (fun a b : ℤ => if a = 0 then (b : A) * b else 0)).1 h 0 1 1
  simp at this
  exact absurd this (by decide)

/-- The three objects of the second hexagon are independent: a comparison that satisfies it whenever
the last two are equal need not respect it. -/
theorem not_respectsSecond_repeated :
    ¬ RespectsSecondHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl)
      (fun a b => isoOf (if b.pt = 0 then (a.pt : A) * a.pt else 0))
      (fun b b' => lifts (AddMonoidHom.id ℤ) (fun _ _ _ => 0) b b') := fun h => by
  have := (respectsSecond_iff _ _ _ (fun _ _ _ => 0)
    (fun a b : ℤ => if b = 0 then (a : A) * a else 0)).1 h 1 1 0
  simp at this
  exact absurd this (by decide)

/-- The first hexagon sees the monoidality of the half-braidings with its sign: the quadratic
comparison of a bilinear monoidality respects it, its negative does not. -/
theorem respectsFirst_quadratic :
    RespectsFirstHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
        (braidings _ (r := fun b x y => (b : A) * x * y) fun _ _ _ _ => by push_cast; ring)
        (fun a b => isoOf (2 * (a.pt : A) * ((b.pt : A) * b.pt - b.pt))) ∧
      ¬ RespectsFirstHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
        (braidings _ (r := fun b x y => (b : A) * x * y) fun _ _ _ _ => by push_cast; ring)
        (fun a b => isoOf (-(2 * (a.pt : A) * ((b.pt : A) * b.pt - b.pt)))) := by
  refine ⟨(respectsFirst_iff (AddMonoidHom.id ℤ) (fun b x y => (b : A) * x * y) _
    (fun a b : ℤ => 2 * (a : A) * ((b : A) * b - b))).2 fun a b d => ?_, fun h => ?_⟩
  · simp only [AddMonoidHom.id_apply]
    push_cast
    have h3 : (3 : A) = 0 := rfl
    linear_combination (a : A) * b * d * h3
  · have := (respectsFirst_iff (AddMonoidHom.id ℤ) (fun b x y => (b : A) * x * y) _
      (fun a b : ℤ => -(2 * (a : A) * ((b : A) * b - b)))).1 h 1 1 1
    simp at this
    exact absurd this (by decide)

/-- The second hexagon sees the cells over the tensor comparisons with their sign: the quadratic
comparison of bilinear cells respects it, its negative does not. -/
theorem respectsSecond_quadratic :
    RespectsSecondHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
        (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl)
        (fun a b => isoOf (2 * ((a.pt : A) * a.pt - a.pt) * (b.pt : A)))
        (fun b b' => lifts (AddMonoidHom.id ℤ) (fun a b x => (a : A) * b * x) b b') ∧
      ¬ RespectsSecondHexagon (MZ := strictMonoidal ℤ A) (braided ℤ A) (mapHom (AddMonoidHom.id ℤ))
        (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl)
        (fun a b => isoOf (-(2 * ((a.pt : A) * a.pt - a.pt) * (b.pt : A))))
        (fun b b' => lifts (AddMonoidHom.id ℤ) (fun a b x => (a : A) * b * x) b b') := by
  refine ⟨(respectsSecond_iff (AddMonoidHom.id ℤ) (fun _ _ _ => 0) _
    (fun a b x => (a : A) * b * x) (fun a b : ℤ => 2 * ((a : A) * a - a) * (b : A))).2
      fun a b d => ?_, fun h => ?_⟩
  · simp only [AddMonoidHom.id_apply]
    push_cast
    have h3 : (3 : A) = 0 := rfl
    linear_combination (a : A) * b * d * h3
  · have := (respectsSecond_iff (AddMonoidHom.id ℤ) (fun _ _ _ => 0) _
      (fun a b x => (a : A) * b * x) (fun a b : ℤ => -(2 * ((a : A) * a - a) * (b : A)))).1 h 1 1 1
    simp at this
    exact absurd this (by decide)

/-- The unit cells `γ` must lie in the centre: the cells `b x` over `a + b` vanish over `b + 0`, but
not over `0 + b`. -/
theorem not_respectsUnitors_left :
    ¬ RespectsUnitors (MZ := strictMonoidal ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl) (fun _ _ => isoOf 0)
      (fun b b' => lifts (AddMonoidHom.id ℤ) (fun _ b x => (b : A) * x) b b')
      (fun _ => isoOf 0) := fun h => by
  have := ((respectsUnitors_iff _ _).1 h 1 1).1
  simp at this

/-- The unit cells `δ` must lie in the centre: the cells `a x` over `a + b` vanish over `0 + b`, but
not over `b + 0`. -/
theorem not_respectsUnitors_right :
    ¬ RespectsUnitors (MZ := strictMonoidal ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl) (fun _ _ => isoOf 0)
      (fun b b' => lifts (AddMonoidHom.id ℤ) (fun a _ x => (a : A) * x) b b')
      (fun _ => isoOf 0) := fun h => by
  have := ((respectsUnitors_iff _ _).1 h 1 1).2
  simp at this

/-- The cell over the unit comparison must respect the unitors: over trivial half-braidings the
cells `b x` over `a + b`, although monoidal, do not lift the unit. -/
theorem not_liftsUnit_bilinear :
    ¬ LiftsUnit (MZ := strictMonoidal ℤ A) (mapHom (AddMonoidHom.id ℤ))
      (braidings _ (r := fun _ _ _ => 0) fun _ _ _ _ => rfl) (fun _ _ => isoOf 0)
      (fun b b' => lifts (AddMonoidHom.id ℤ) (fun _ b x => (b : A) * x) b b') := fun h => by
  have := (((liftsUnit_iff _).1 h).1 1 1).1
  simp at this

/-- The half-braiding of the image of the unit counts with its sign: when it is `x y`, the cells
`x²` over every `a + b` lift the unit, their negatives do not. -/
theorem liftsUnit_quadratic :
    LiftsUnit (MZ := strictMonoidal ℤ A) (mapHom (AddMonoidHom.id ℤ))
        (braidings _ (r := fun _ x y => (x : A) * y) fun _ _ _ _ => by push_cast; ring)
        (fun _ _ => isoOf 0)
        (fun b b' => lifts (AddMonoidHom.id ℤ) (fun _ _ x => (x : A) * x) b b') ∧
      ¬ LiftsUnit (MZ := strictMonoidal ℤ A) (mapHom (AddMonoidHom.id ℤ))
        (braidings _ (r := fun _ x y => (x : A) * y) fun _ _ _ _ => by push_cast; ring)
        (fun _ _ => isoOf 0)
        (fun b b' => lifts (AddMonoidHom.id ℤ) (fun _ _ x => -((x : A) * x)) b b') := by
  refine ⟨(liftsUnit_iff _).2 ⟨fun _ _ => ⟨rfl, rfl⟩, fun x y => ?_⟩, fun h => ?_⟩
  · push_cast
    have h3 : (3 : A) = 0 := rfl
    linear_combination -(x : A) * y * h3
  · have := ((liftsUnit_iff _).1 h).2 1 1
    simp at this
    exact absurd this (by decide)

end Examples

section Centres

/-- The identity with zero cells. -/
def idCentral (G : Type) [AddCommMonoid G] :
    CentralHomomorphism (MZ := strictMonoidal G A) (braided G A) (strictMonoidal G A) :=
  centralOf (φ := AddMonoidHom.id G) (r := fun _ => 0) (σ := fun _ _ => 0) (u := fun _ => 0)
    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- When no additive map is nonzero, the lift of the identity is an equivalence on every category
of 1-morphisms. -/
theorem isEquivalence_lift_idCentral (G : Type) [AddCommMonoid G]
    (h₁ : ∀ γ : G → A, (∀ x y, γ (x + y) = γ x + γ y) → ∀ x, γ x = 0)
    (b b' : DiscDeloop G A) : ((idCentral G).lift b b').IsEquivalence :=
  { faithful := ⟨fun e => congrArg Subtype.val e⟩
    full := ⟨fun η => ⟨cell (val A η.1), Subtype.ext rfl⟩⟩
    essSurj := ⟨fun g => by
      obtain ⟨⟨e⟩, γ, hn, hm⟩ := g
      obtain rfl : b = b' := DiscDeloop.ext (congrArg DiscDeloop.pt e :)
      have hγ : ∀ x y, γ' γ (x + y) = γ' γ x + γ' γ y := fun x y => by
        have e := (cellMonoidal_iff (fun _ _ => (0 : A)) (fun _ _ => 0) (γ' γ) b).1
          ((cochain_γ' γ).symm ▸ hm) x y
        simpa using e.symm
      refine ⟨⟨rfl⟩, ⟨⟨⟨cell 0, ?_⟩, ⟨cell 0, ?_⟩, Subtype.ext (val_injective (add_zero 0)),
        Subtype.ext (val_injective (add_zero 0))⟩⟩⟩
      · exact (val_compatible _ _ _).2 fun x => h₁ _ hγ x.pt
      · exact (val_compatible _ _ _).2 fun x => (h₁ _ hγ x.pt).symm⟩ }

/-- When all 2-cocycles are coboundaries and no additive map is nonzero, the bicategory of `G`
is the centre of itself. -/
theorem isDrinfeldCentre_idCentral (G : Type) [AddCommMonoid G]
    (h₂ : ∀ r : G → G → A, (∀ x y z, r x (y + z) + r y z = r (x + y) z + r x y) →
      ∃ γ : G → A, ∀ x y, r x y + (γ x + γ y) = γ (x + y))
    (h₁ : ∀ γ : G → A, (∀ x y, γ (x + y) = γ x + γ y) → ∀ x, γ x = 0) :
    (idCentral G).IsDrinfeldCentre where
  exists_equivalence a h := by
    let r : G → G → A := fun x y => val A (h.monoidality ⟨x⟩ ⟨y⟩).hom
    have hr : ∀ x y z, r x (y + z) + r y z = r (x + y) z + r x y := fun x y z =>
      monoidality_isCocycle h ⟨x⟩ ⟨y⟩ ⟨z⟩
    obtain ⟨γ, hγ⟩ := h₂ r hr
    rw [halfBraiding_ext h (halfBraidingOf r hr a) fun _ _ => rfl]
    refine ⟨a, homOf (hr := fun _ _ _ => rfl) (hs := hr) γ (fun x y => ?_),
      Bicategory.Equivalence.id a, rfl⟩
    show r x y + (γ x + γ y) = γ (x + y) + 0
    rw [add_zero, hγ]
  isEquivalence_lift := isEquivalence_lift_idCentral G h₁

/-- The bicategory of `ℤ/2` with 2-cells in `ℤ/3` is the centre of itself. -/
theorem isDrinfeldCentre_two : (idCentral (ZMod 2)).IsDrinfeldCentre :=
  isDrinfeldCentre_idCentral (ZMod 2) (by decide) (by decide)

/-- The bicategory of `ℤ` is not the centre of itself in this way: the additive map to `ℤ/3` is a
1-cell of the centre outside the image. -/
theorem not_isDrinfeldCentre_int : ¬ (idCentral ℤ).IsDrinfeldCentre := fun h => by
  have := h.isEquivalence_lift ⟨0⟩ ⟨0⟩
  let g : TwoHalfBraiding.Hom ((idCentral ℤ).halfBraiding ⟨0⟩) ((idCentral ℤ).halfBraiding ⟨0⟩) :=
    homOf (hr := fun _ _ _ => rfl) (hs := fun _ _ _ => rfl) (fun x => (x : A))
      (fun x y => by simp)
  obtain ⟨f, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (idCentral ℤ).lift ⟨0⟩ ⟨0⟩) g
  have e' := (val_compatible _ _ _).1 e.hom.2 ⟨1⟩
  exact absurd (show (1 : A) = 0 from e') (by decide)

/-- The carry of `ℤ/3`, a 2-cocycle that is no coboundary. -/
def carry (x y : ZMod 3) : A := if x.val + y.val < 3 then 0 else 1

/-- The bicategory of `ℤ/3` is not the centre of itself in this way: the half-braiding of the
carry is not equivalent to a lifted one. -/
theorem not_isDrinfeldCentre_three : ¬ (idCentral (ZMod 3)).IsDrinfeldCentre := fun h => by
  have hc : ∀ x y z, carry x (y + z) + carry y z = carry (x + y) z + carry x y := by decide
  obtain ⟨⟨b⟩, ⟨⟨e⟩, γ, hn, hm⟩, -, -⟩ :=
    h.exists_equivalence ⟨0⟩ (halfBraidingOf carry hc ⟨0⟩)
  obtain rfl : b = 0 := (congrArg DiscDeloop.pt e :)
  have key : ¬ ∃ γ : ZMod 3 → A, ∀ x y, carry x y + (γ x + γ y) = γ (x + y) + 0 := by decide
  exact key ⟨γ' γ, (cellMonoidal_iff (fun _ _ => (0 : A)) carry (γ' γ) _).1
    ((cochain_γ' γ).symm ▸ hm)⟩

/-- The rationals modulo the integers, a divisible group. -/
abbrev RatModInt := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- Over `ℚ/ℤ` the lift of the identity is an equivalence on every category of 1-morphisms, as no
additive map to `ℤ/3` is nonzero, and every object of `C` underlies a lift. -/
theorem isEquivalence_lift_ratModInt :
    (∀ b b', ((idCentral RatModInt).lift b b').IsEquivalence) ∧
      Function.Surjective (idCentral RatModInt).obj := by
  refine ⟨isEquivalence_lift_idCentral _ fun γ hγ x => ?_, fun a => ⟨a, rfl⟩⟩
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : ((q : ℚ) : RatModInt) = (q / 3 : ℚ) + ((q / 3 : ℚ) + (q / 3 : ℚ)) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
    congr 1
    ring
  rw [e, hγ, hγ]
  generalize γ _ = c
  revert c
  decide

/-- The carry of chosen representatives in `ℚ`, reduced modulo `3`. -/
noncomputable def ratCarry (x y : RatModInt) : A := ((x.out + y.out - (x + y).out).num : A)

/-- The carry is the integer by which the representatives differ. -/
theorem ratCarry_spec (x y : RatModInt) :
    ∃ n : ℤ, x.out + y.out = (x + y).out + n ∧ ratCarry x y = n := by
  have h : ((x.out + y.out - (x + y).out : ℚ) : RatModInt) = 0 := by
    simp
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  simp only [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, by linarith, by rw [ratCarry, ← hn, Rat.num_intCast]⟩

/-- With an equivalence on every category of 1-morphisms and every underlying object hit the
lift can still miss a half-braided object: the carry over `ℚ/ℤ` is no coboundary. -/
theorem not_isDrinfeldCentre_ratModInt : ¬ (idCentral RatModInt).IsDrinfeldCentre := fun h => by
  have hc : ∀ x y z : RatModInt, ratCarry x (y + z) + ratCarry y z =
      ratCarry (x + y) z + ratCarry x y := fun x y z => by
    obtain ⟨a, ha, ea⟩ := ratCarry_spec x (y + z)
    obtain ⟨b, hb, eb⟩ := ratCarry_spec y z
    obtain ⟨c, hc, ec⟩ := ratCarry_spec (x + y) z
    obtain ⟨d, hd, ed⟩ := ratCarry_spec x y
    rw [add_assoc] at hc
    rw [ea, eb, ec, ed, ← Int.cast_add, ← Int.cast_add]
    congr 1
    exact_mod_cast (show (a : ℚ) + b = c + d by linarith)
  obtain ⟨⟨b⟩, ⟨⟨e⟩, γ, hn, hm⟩, -, -⟩ :=
    h.exists_equivalence ⟨0⟩ (halfBraidingOf ratCarry hc ⟨0⟩)
  obtain rfl : b = 0 := (congrArg DiscDeloop.pt e :)
  have key : ∀ x y, ratCarry x y + (γ' γ x + γ' γ y) = γ' γ (x + y) + 0 :=
    (cellMonoidal_iff (fun _ _ => (0 : A)) ratCarry (γ' γ) _).1 ((cochain_γ' γ).symm ▸ hm)
  -- adding the carries and `γ` along `1/3, 2/3, 0` gives three times a representative of `1/3`
  let t : RatModInt := ((1 / 3 : ℚ) : RatModInt)
  have h3 : t + (t + t) = 0 := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1, by norm_num⟩
  obtain ⟨n₁, hn₁, en₁⟩ := ratCarry_spec t t
  obtain ⟨n₂, hn₂, en₂⟩ := ratCarry_spec t (t + t)
  obtain ⟨n₀, hn₀, en₀⟩ := ratCarry_spec 0 0
  rw [add_zero] at hn₀
  have k₁ := key t t
  have k₂ := key t (t + t)
  have k₀ := key 0 0
  rw [en₁] at k₁
  rw [en₂, h3] at k₂
  rw [en₀] at k₀
  simp only [add_zero] at k₀
  have hsum : ((n₁ + n₂ + n₀ : ℤ) : A) = 0 := by
    push_cast
    have three : ∀ g : A, g + g + g = 0 := by decide
    linear_combination k₁ + k₂ + k₀ - three (γ' γ t)
  obtain ⟨m, hm'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hsum
  obtain ⟨q, hq⟩ : ∃ q : ℤ, t.out = 1 / 3 + q := by
    have h : ((t.out - 1 / 3 : ℚ) : RatModInt) = 0 := by simp [t]
    obtain ⟨q, hq⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    simp only [zsmul_eq_mul, mul_one] at hq
    exact ⟨q, by linarith⟩
  rw [h3] at hn₂
  have : (3 * (t.out) : ℚ) = n₁ + n₂ + n₀ := by linarith
  rw [hq] at this
  have h1 : (1 : ℤ) + 3 * q = n₁ + n₂ + n₀ := by exact_mod_cast
    (by linarith : (1 : ℚ) + 3 * q = n₁ + n₂ + n₀)
  omega

/-- The lift of an inclusion is not a centre: `(0, 1)` with the trivial half-braiding is not in
the image. -/
theorem not_isDrinfeldCentre_inclusion (h : Conditions incl (fun _ => 0) (fun _ _ => 0)
    (fun _ => 0)) : ¬ (centralOf h).IsDrinfeldCentre := fun hc => by
  obtain ⟨b, f, -, -⟩ := hc.exists_equivalence ⟨(0, 1)⟩
    (halfBraidingOf 0 (fun _ _ _ => rfl) ⟨(0, 1)⟩)
  have := congrArg (fun p : DiscDeloop (ℤ × ℤ) A => p.pt.2) f.hom.eq
  exact absurd (show (0 : ℤ) = 1 from this) (by decide)

/-- A single object is not the centre of `ℤ/2` along the inclusion of zero. -/
theorem not_isDrinfeldCentre_zero
    (h : Conditions (0 : PUnit.{1} →+ ZMod 2) (fun _ => 0) (fun _ _ => 0) (fun _ => 0)) :
    ¬ (centralOf h).IsDrinfeldCentre := fun hc => by
  obtain ⟨b, f, -, -⟩ := hc.exists_equivalence ⟨1⟩ (halfBraidingOf 0 (fun _ _ _ => rfl) ⟨1⟩)
  exact absurd (show (0 : ZMod 2) = 1 from congrArg DiscDeloop.pt f.hom.eq) (by decide)

/-- The bicategory of `ℕ` is not the centre of itself in this way: every half-braided object comes
from an object, and some 1-cells of the centre do not. -/
theorem not_isDrinfeldCentre_nat : ¬ (idCentral ℕ).IsDrinfeldCentre := fun h => by
  have := h.isEquivalence_lift ⟨0⟩ ⟨0⟩
  let g : TwoHalfBraiding.Hom ((idCentral ℕ).halfBraiding ⟨0⟩) ((idCentral ℕ).halfBraiding ⟨0⟩) :=
    homOf (hr := fun _ _ _ => rfl) (hs := fun _ _ _ => rfl) (fun x => (x : A))
      (fun x y => by simp)
  obtain ⟨f, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (idCentral ℕ).lift ⟨0⟩ ⟨0⟩) g
  have e' := (val_compatible _ _ _).1 e.hom.2 ⟨1⟩
  exact absurd (show (1 : A) = 0 from e') (by decide)

end Centres

section Lines

open MonoidalCategory LocallyDiscrete CentralHomomorphism

universe v u₁ v₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Between monoidal categories**, as bicategories with identity 2-cells, a central homomorphism
is a braided functor to Mathlib's centre, and a Drinfeld centre is an equivalence. -/
theorem isDrinfeldCentre_iff_center {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    [BraidedCategory B] (K : CentralHomomorphism (MZ := monoidalBicategory B)
      (braidedLocallyDiscrete B) (monoidalBicategory C)) :
    Nonempty K.toCenter.Braided ∧ (K.IsDrinfeldCentre ↔ K.toCenter.IsEquivalence) :=
  ⟨⟨K.braidedToCenter⟩, K.isDrinfeldCentre_iff⟩

variable (C) in
/-- **Mathlib's centre of a monoidal category is its Drinfeld centre.** -/
theorem isDrinfeldCentre_center : (ofCenter (𝟭 (Center C))).IsDrinfeldCentre :=
  (isDrinfeldCentre_ofCenter_iff _).2 inferInstance

/-- Every morphism is one of the centre between the half-braidings by a braiding. -/
theorem isEquivalence_lift_ofBraided [BraidedCategory C] (a b : LocallyDiscrete C) :
    ((ofBraided C).lift a b).IsEquivalence :=
  { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    full := ⟨fun η => ⟨η.1, Subtype.ext (Subsingleton.elim _ _)⟩⟩
    essSurj := ⟨fun g => ⟨⟨g.hom.as⟩,
      ⟨⟨⟨𝟙 _, fun _ => Subsingleton.elim _ _⟩, ⟨𝟙 _, fun _ => Subsingleton.elim _ _⟩,
        Subtype.ext (Subsingleton.elim _ _), Subtype.ext (Subsingleton.elim _ _)⟩⟩⟩⟩ }

end Lines

section Sign

open MonoidalCategory LocallyDiscrete CentralHomomorphism TensorCat TensorCat.Pointed

/-- The half-braiding of the even line by the parity: it is `-1` at the odd line. -/
def signBraiding : HalfBraiding (⟨0⟩ : Pointed trivialTwo) where
  β x := isoOfUnit ((-1) ^ x.deg.val) (add_comm _ _)
  naturality {x y} f := Pointed.hom_ext (by
      by_cases h : x.deg = y.deg
      · simp [h, mul_comm]
      · simp [scalar_eq_zero f h])
  monoidal x y := Pointed.hom_ext (by
      have h : ∀ x y : ZMod 2, (-1 : ℤ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by decide
      simpa using mod_cast h x.deg y.deg)

/-- **The 1-morphism to a half-braided object must lie over an equivalence.** For even and odd
lines, half-braided by the symmetry, the lift is an equivalence on 1-morphisms, and every
half-braided line has a 1-morphism from a lift of the same line: zero. But the half-braiding of the
even line by the parity is equivalent to no lift. -/
theorem exists_equivalence_not_isDrinfeldCentre :
    ∃ (Z M : Type) (_ : Bicategory.{0, 0} Z) (_ : Bicategory.{0, 0} M) (MZ : MonoidalBicategory Z)
      (C : MonoidalBicategory M) (Br : BraidedMonoidalBicategory MZ.toTensorAssociator
        MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors)
      (K : CentralHomomorphism Br C),
      (∀ b b', (K.lift b b').IsEquivalence) ∧
      (∀ (a) (h : TwoHalfBraiding C a), ∃ b, Nonempty (TwoHalfBraiding.Hom (K.halfBraiding b) h) ∧
        Nonempty (Bicategory.Equivalence (K.obj b) a)) ∧ ¬ K.IsDrinfeldCentre := by
  let s := symmetricOfSymm trivialTwo_symm
  refine ⟨LocallyDiscrete (Pointed trivialTwo), LocallyDiscrete (Pointed trivialTwo), _, _,
    monoidalBicategory (Pointed trivialTwo), monoidalBicategory (Pointed trivialTwo), _,
    ofBraided (Pointed trivialTwo),
    isEquivalence_lift_ofBraided, fun a h => ⟨a, ⟨⟨⟨⟨0, fun _ => rfl⟩⟩, fun x => isoOfEq ?_,
      fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩,
      ⟨Bicategory.Equivalence.id a⟩⟩, fun h => ?_⟩
  · try refine Pointed.hom_ext ?_
    show (0 * 1) * scalar (h.app x).as = _ * (1 * 0)
    simp
  · obtain ⟨b, f, e, he⟩ := h.exists_equivalence _ (.ofHalfBraiding signBraiding)
    have key {a b : LocallyDiscrete (Pointed trivialTwo)} {f g : a ⟶ b} (η : f ⟶ g) :
        scalar f.as = scalar g.as := by rw [eq_of_hom η]
    have h₁ : scalar f.hom.as * 1 * ((-1 : ℚˣ) ^ 1 : ℚˣ) = (1 : ℚˣ) * (1 * scalar f.hom.as) :=
      key (f.cell ⟨⟨1⟩⟩).hom
    have h₂ : 1 = scalar e.hom.as * scalar e.inv.as := key e.unit.hom
    rw [he, show scalar f.hom.as = 0 by simp at h₁; linarith, zero_mul] at h₂
    exact one_ne_zero h₂

end Sign

section Unit

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- **The unit lifts with the rest**, in every monoidal bicategory: cells over a monoidal
homomorphism that obey the other laws of a central homomorphism lift its unit. -/
theorem liftsUnit_of_liftLaws {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂}
    [Bicategory.{w₂, v₂} M] {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
    {U : MonoidalHomomorphism MZ C} {h : ∀ b, TwoHalfBraiding C (U.obj b)}
    {c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f)}
    {s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))}
    (L : LiftLaws U.toMonoidalHomomorphismData (fun b => h b) (fun f => c f)
      (fun b b' => s b b')) : LiftsUnit U h c s :=
  L.liftsUnit

end Unit

section TwoVect

open GradedTwoVect

/-- The 2-vector spaces, whose 1-morphisms are matrices of vector spaces, are the Drinfeld centre
of themselves. -/
theorem isLinearDrinfeldCentre_twoVect :
    IsLinearDrinfeldCentre (GradedTwoVect.braided ℚ PUnit.{1}) ℚ (untwisted ℚ PUnit.{1}) :=
  isLinearDrinfeldCentre_self ℚ PUnit.{1}

/-- Over every matrix of vector spaces the naturality squares of the exchange are the only cells
that are natural and monoidal, and the central homomorphism carries these. -/
theorem cell_unique_twoVect {a b : GradedTwoVect ℚ PUnit.{1}} (f : a ⟶ b)
    (γ : CellOver (GradedTwoVect.tensorAssociator ℚ PUnit.{1})
      ((swapCentral ℚ PUnit.{1}).halfBraiding a).app
      ((swapCentral ℚ PUnit.{1}).halfBraiding b).app f)
    (hn : CellNatural ((swapCentral ℚ PUnit.{1}).halfBraiding a).squares
      ((swapCentral ℚ PUnit.{1}).halfBraiding b).squares γ)
    (hm : CellMonoidal ((swapCentral ℚ PUnit.{1}).halfBraiding a).monoidality
      ((swapCentral ℚ PUnit.{1}).halfBraiding b).monoidality γ) :
    γ = (swapCentral ℚ PUnit.{1}).cell f :=
  funext (cell_eq_swapCell hn hm)

end TwoVect

section Scalars

open GradedTwoVect

open Polynomial IntermediateField in
/-- The field `ℚ(√2)` embeds into `ℚ(⁴√2)` in two ways: in one `√2` is a square, in the other it is
none. -/
theorem exists_two_embeddings : ∃ (k R : Type) (_ : Field k) (_ : Field R) (σ τ : k →+* R),
    @Module.Finite k R _ _ (Module.compHom R σ) ∧ @Module.Finite k R _ _ (Module.compHom R τ) ∧
      ∃ (r : k) (t : R), σ r = t * t ∧ ∀ x : R, τ r ≠ x * x := by
  let t : ℝ := √√2
  have ht : t * t = √2 := Real.mul_self_sqrt (Real.sqrt_nonneg 2)
  have hti : IsIntegral ℚ t := .of_pow (n := 4) (by norm_num) (by
    rw [show t ^ 4 = (t * t) * (t * t) by ring, ht, Real.mul_self_sqrt zero_le_two]
    exact isIntegral_algebraMap (R := ℚ) (x := 2))
  have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hti
  have : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => irrational_sqrt_two ⟨|b|, by
      have h2 : (b : ℝ) ^ 2 = 2 := by exact_mod_cast hb
      rw [Rat.cast_abs, ← h2, Real.sqrt_sq_eq_abs]⟩⟩
  let u : ℚ⟮t⟯ := ⟨t, mem_adjoin_simple_self ℚ t⟩
  have hu : (u * u) ^ 2 = 2 := Subtype.ext (by
    change (t * t) ^ 2 = 2
    rw [ht, Real.sq_sqrt zero_le_two])
  let σ : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]) →ₐ[ℚ] ℚ⟮t⟯ :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (u * u) (by simp [hu])
  let τ : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]) →ₐ[ℚ] ℚ⟮t⟯ :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (-(u * u)) (by simp [hu])
  have hfin (σ : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]) →ₐ[ℚ] ℚ⟮t⟯) :
      @Module.Finite _ ℚ⟮t⟯ _ _ (Module.compHom _ σ.toRingHom) := by
    let _ := Module.compHom ℚ⟮t⟯ σ.toRingHom
    have : IsScalarTower ℚ (AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) ℚ⟮t⟯ := ⟨fun q x y =>
      (congrArg (· * y) (σ.toLinearMap.map_smul q x)).trans (smul_mul_assoc q (σ x) y)⟩
    exact Module.Finite.of_restrictScalars_finite ℚ _ _
  refine ⟨_, _, inferInstance, inferInstance, σ.toRingHom, τ.toRingHom, hfin σ, hfin τ,
    AdjoinRoot.root _, u, by simp [σ], fun x hx => ?_⟩
  have h : -(u * u) = x * x := by simpa [τ] using hx
  have h' : -(t * t) = (x : ℝ) * x := congrArg Subtype.val h
  have h₀ : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  nlinarith [mul_self_nonneg (x : ℝ)]

/-- **The central homomorphism must be linear**: on the 2-vector spaces over `ℚ(⁴√2)` the scalars
`ℚ(√2)` act in two ways, and one of these linear monoidal bicategories is a Drinfeld centre of the
other, but not the linear one. -/
theorem exists_isDrinfeldCentre_not_isLinearDrinfeldCentre :
    ∃ (k R : Type) (_ : Field k) (_ : Field R)
      (l l' : ∀ a b : GradedTwoVect R PUnit.{1}, Linear k (a ⟶ b)),
      ((letI := l; (untwisted R PUnit.{1}).IsLinear k) ∧
        letI := l'; (untwisted R PUnit.{1}).IsLinear k) ∧
      (∃ K : CentralHomomorphism (GradedTwoVect.braided R PUnit.{1}) (untwisted R PUnit.{1}),
        K.IsDrinfeldCentre) ∧
      ¬ @IsLinearDrinfeldCentre _ _ _ _ _ (GradedTwoVect.braided R PUnit.{1}) k _ _ l _ l'
        (untwisted R PUnit.{1}) := by
  obtain ⟨k, R, _, _, σ, τ, hσ, hτ, r, t, ht, hr⟩ := exists_two_embeddings
  have hl : (untwisted R PUnit.{1}).IsLinear R := monoidal_isLinear _ _
  obtain ⟨-, -, K₀, hK₀, -⟩ := isLinearDrinfeldCentre_self R PUnit.{1}
  refine ⟨k, R, _, _, restrictLinear fun _ _ => σ, restrictLinear fun _ _ => τ,
    ⟨isLinear_restrict hl hσ, isLinear_restrict hl hτ⟩, ⟨K₀, hK₀⟩, ?_⟩
  rintro ⟨-, -, K, hK, hl⟩
  let X := unitObj R PUnit.{1}
  let η : 𝟙 X ⟶ 𝟙 X := t • 𝟙 _
  let θ := (K.mapId X).inv ≫ K.map₂ η ≫ (K.mapId X).hom
  have hη : η ≫ η = σ r • 𝟙 (𝟙 X) := by
    simp only [η, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ht]
  have h₁ : K.map₂ (σ r • 𝟙 (𝟙 X)) = τ r • K.map₂ (𝟙 (𝟙 X)) := (hl.linear X X).map_smul _ r
  have hθ : θ ≫ θ = τ r • 𝟙 _ := by
    simp only [θ, Category.assoc, Iso.hom_inv_id_assoc, ← K.map₂_comp_assoc, hη, h₁, K.map₂_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  obtain ⟨y⟩ : Nonempty (K.obj X).ι := by
    by_contra h
    have : IsEmpty (K.obj X).ι := not_nonempty_iff.1 h
    have : IsEmpty (K.map (𝟙 X)).basis := Function.isEmpty (K.map (𝟙 X)).src
    have h₀ : 𝟙 (𝟙 X) = 0 := hK.map₂_injective (hom₂_ext fun b => isEmptyElim b)
    exact one_ne_zero (α := R) ((if_pos rfl).symm.trans (congrArg (fun m => m.mat () ()) h₀))
  refine hr (θ.mat y y) (Eq.trans ?_ ((congrArg (fun m => m.mat y y) hθ).symm.trans
    ((comp_mat θ θ y y).trans (Finset.sum_eq_single y (fun c _ hc => ?_) fun h => ?_))))
  · exact ((congrArg (τ r * ·) (if_pos rfl)).trans (mul_one _)).symm
  · rw [θ.mat_eq_zero y c fun e => hc e.1.symm, zero_mul]
  · exact absurd (Finset.mem_univ y) h

/-- **The 2-morphisms must compose linearly**: when the scalars of `ℂ` act through conjugation
between some 2-vector spaces only, the exchange is a central homomorphism that is linear on
2-morphisms and exhibits a Drinfeld centre, but not a linear one. -/
theorem exists_isLinear_not_isLinearDrinfeldCentre :
    ∃ l : ∀ a b : GradedTwoVect ℂ PUnit.{1}, Linear ℂ (a ⟶ b),
      (letI := l
        ∃ K : CentralHomomorphism (GradedTwoVect.braided ℂ PUnit.{1}) (untwisted ℂ PUnit.{1}),
          K.IsDrinfeldCentre ∧ K.toPseudofunctor.IsLinear ℂ) ∧
      ¬ @IsLinearDrinfeldCentre _ _ _ _ _ (GradedTwoVect.braided ℂ PUnit.{1}) ℂ _ _ l _ l
        (untwisted ℂ PUnit.{1}) := by
  classical
  let σ : GradedTwoVect ℂ PUnit.{1} → GradedTwoVect ℂ PUnit.{1} → ℂ →+* ℂ := fun a _ =>
    if Subsingleton a.ι then RingHom.id ℂ else starRingEnd ℂ
  refine ⟨restrictLinear σ, ?_, ?_⟩
  · let _ := restrictLinear σ
    exact ⟨swapCentral ℂ PUnit.{1}, ⟨fun _ h => exists_equivalence_swap h,
      fun a b => isEquivalence_lift a b⟩, ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩⟩
  · rintro ⟨-, hl, -⟩
    let X := unitObj ℂ PUnit.{1}
    let Y : GradedTwoVect ℂ PUnit.{1} := { ι := Bool, deg := fun _ => PUnit.unit }
    let f : Y ⟶ X := ⟨Bool, id, fun _ => (), fun _ => rfl⟩
    have hX : σ X X = RingHom.id ℂ := if_pos (inferInstanceAs (Subsingleton Unit))
    have hY : σ Y X = starRingEnd ℂ := if_neg fun h : Subsingleton Bool =>
      Bool.false_ne_true (Subsingleton.elim _ _)
    have h₁ : f ◁ (σ X X Complex.I • 𝟙 (𝟙 X)) = σ Y X Complex.I • f ◁ 𝟙 (𝟙 X) :=
      hl.whiskerLeft_smul f Complex.I (𝟙 (𝟙 X))
    rw [hX, hY, (monoidal_isLinear _ (isNormalizedCocycle_one ℂ PUnit.{1})).whiskerLeft_smul,
      Bicategory.whiskerLeft_id] at h₁
    have h₂ := congrArg (fun m => m.mat (Meet.mk true () rfl) (Meet.mk true () rfl)) h₁
    simp only [smul_mat, id_mat, if_true, mul_one, RingHom.id_apply, Complex.conj_I] at h₂
    exact absurd (congrArg Complex.im h₂) (by norm_num)

end Scalars

section Connected

open ConnectedIntegerModel

/-- The cells over the 1-morphisms are natural: with zero squares, cells of the values
`(b' - b) x`, which are additive and vanish over identities, belong to no central
homomorphism. -/
theorem not_exists_central_connected :
    ¬ ∃ K : CentralHomomorphism (MZ := kM) kSm.toBraidedMonoidalBicategory kM,
      (∀ b {x x' : KObj} (g : x ⟶ x'),
        ConnectedIntegerModel.val ((K.halfBraiding b).squares g).hom = 0) ∧
      ∀ {b b' : KObj} (f : b ⟶ b') x,
        ConnectedIntegerModel.val (K.cell f x).hom = (b'.n - b.n) * x.n := by
  rintro ⟨K, hs, hK⟩
  let g : (⟨0⟩ : KObj) ⟶ ⟨1⟩ := oneCell _ _ 0
  have e : ConnectedIntegerModel.val (K.cell g ⟨1⟩).hom +
      (0 + (ConnectedIntegerModel.val ((K.halfBraiding ⟨0⟩).squares g).hom + (0 + (0 + 0)))) =
      (0 + (0 + (0 + (ConnectedIntegerModel.val ((K.halfBraiding ⟨1⟩).squares g).hom + 0)))) +
        ConnectedIntegerModel.val (K.cell g ⟨0⟩).hom :=
    congrArg ConnectedIntegerModel.val (K.cell_natural g g)
  rw [hK, hK, hs, hs] at e
  simp at e

/-- The identity homomorphism of the connected model. -/
def connectedId : MonoidalHomomorphism kM kM :=
  .ofData (kHom 0 0 0) (fun _ _ _ _ => hom₂_ext rfl) fun _ _ => hom₂_ext rfl

/-- The half-braiding of an object by the symmetry of the connected model. -/
def connectedBraiding (a : KObj) : TwoHalfBraiding kM a where
  braid := kTrans _ _ (fun g => (zero_add (deg g)).trans (add_zero (deg g)).symm)
    (fun η => (zero_add (KCell₂.v η)).trans (add_zero (KCell₂.v η)).symm) (fun _ => rfl)
    fun _ _ => rfl
  isEquivalence _ := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := oneCell _ _ 0) (g := oneCell _ _ 0) (iso₀ rfl) (iso₀ rfl), rfl⟩
  monoidality _ _ := iso₀ rfl
  monoidality_naturality _ _ := hom₂_ext rfl
  cocycle _ _ _ := hom₂_ext rfl

/-- The cells of the value zero over a 1-morphism of the connected model. -/
def connectedCells {a b : KObj} (f : a ⟶ b) :
    CellOver kS (connectedBraiding a).app (connectedBraiding b).app f :=
  fun _ => iso₀ (((add_zero _).trans (add_zero _)).trans ((zero_add _).trans (zero_add _)).symm)

/-- Pasting a tensor product of cells with further cells adds values. -/
theorem val_compCell_tensorCell {a a' b b' c d : KObj} {h : BraidFamily kS a}
    {k : BraidFamily kS b} {h' : BraidFamily kS a'} {k' : BraidFamily kS b'} {l : BraidFamily kS c}
    {m : BraidFamily kS d} {f : a ⟶ a'} {g : b ⟶ b'} {p : kM.tensorObj a' b' ⟶ c} {q : c ⟶ d}
    (γ : CellOver kS h h' f) (δ : CellOver kS k k' g) (σ : CellOver kS (tensorFamily h' k') l p)
    (τ : CellOver kS l m q) (x : KObj) :
    ConnectedIntegerModel.val (compCell (tensorCell γ δ) (compCell σ τ) x).hom =
      ConnectedIntegerModel.val (γ x).hom + ConnectedIntegerModel.val (δ x).hom +
        (ConnectedIntegerModel.val (σ x).hom + ConnectedIntegerModel.val (τ x).hom) := by
  let P (m n : ℤ) := 0 + (m + (0 + (n + 0)))
  let C (m n : ℤ) := 0 + (0 + (n + (0 + (m + (0 + 0)))))
  show C (P 0 (P (0 + (0 + ConnectedIntegerModel.val (δ x).hom + 0))
    (P 0 (P (0 + (ConnectedIntegerModel.val (γ x).hom + 0 + 0)) 0))))
    (C (ConnectedIntegerModel.val (σ x).hom) (ConnectedIntegerModel.val (τ x).hom)) = _
  simp only [P, C]
  ring

/-- The cell of the unit comparison must be natural: with trivial half-braidings and with the cells
`x` over the tensor comparisons, both unit cells ask for the cell `-x`, and this is not natural,
because any two objects are joined by a 1-morphism. -/
theorem not_liftsUnit_unnatural :
    ¬ LiftsUnit connectedId connectedBraiding (fun f => connectedCells f)
      (fun _ _ x => isoOfInt rfl x.n) := by
  rintro ⟨t, hn, -, h⟩
  have key (x : KObj) : ConnectedIntegerModel.val (t x).hom + x.n = 0 := by
    have e := congrArg ConnectedIntegerModel.val ((h ⟨0⟩).1 x)
    change 0 + ConnectedIntegerModel.val (compCell (tensorCell t _) (compCell _ _) x).hom = 0 at e
    have e' := (val_compCell_tensorCell t _ _ _ x).symm.trans ((zero_add _).symm.trans e)
    change ConnectedIntegerModel.val (t x).hom + 0 + (x.n + 0) = 0 at e'
    omega
  have e : ConnectedIntegerModel.val (t ⟨1⟩).hom + (0 + 0 + 0) =
      0 + (0 + 0 + 0) + ConnectedIntegerModel.val (t ⟨0⟩).hom :=
    congrArg ConnectedIntegerModel.val (hn (oneCell ⟨0⟩ ⟨1⟩ 0))
  have k₀ : ConnectedIntegerModel.val (t ⟨0⟩).hom + 0 = 0 := key ⟨0⟩
  have k₁ : ConnectedIntegerModel.val (t ⟨1⟩).hom + 1 = 0 := key ⟨1⟩
  omega

/-- The comparisons of the half-braidings with the braiding are natural: over the identity, with
all squares and cells zero, they have the same value at all pairs of objects, because any two
objects are joined by a 1-morphism. -/
theorem val_u_eq (K : CentralHomomorphism (MZ := kM) kSm.toBraidedMonoidalBicategory kM)
    (hK : K.toMonoidalHomomorphism = connectedId)
    (hs : ∀ b {x x' : KObj} (g : x ⟶ x'),
      ConnectedIntegerModel.val ((K.halfBraiding b).squares g).hom = 0)
    (hc : ∀ {b b' : KObj} (f : b ⟶ b') x, ConnectedIntegerModel.val (K.cell f x).hom = 0)
    (b b' d d' : KObj) :
    ConnectedIntegerModel.val (K.u b b').hom = ConnectedIntegerModel.val (K.u d d').hom := by
  obtain ⟨H, h, c, _, _, _, _, _, s, _, _, _, _, _, u, hu, _, _, _⟩ := K
  obtain rfl : H = connectedId := hK
  have e : ConnectedIntegerModel.val (u d d').hom + 0 =
      0 + (0 + (0 + (ConnectedIntegerModel.val (c (oneCell b d 0) d').hom +
        (0 + (ConnectedIntegerModel.val ((h b).squares (oneCell b' d' 0)).hom + 0)))) + 0) +
      ConnectedIntegerModel.val (u b b').hom :=
    congrArg ConnectedIntegerModel.val (hu (oneCell b d 0) (oneCell b' d' 0))
  have h₁ : ConnectedIntegerModel.val (c (oneCell b d 0) d').hom = 0 := hc _ _
  have h₂ : ConnectedIntegerModel.val ((h b).squares (oneCell b' d' 0)).hom = 0 := hs _ _
  rw [h₁, h₂] at e
  show ConnectedIntegerModel.val (u b b').hom = ConnectedIntegerModel.val (u d d').hom
  omega

/-- The cells over the tensor comparisons are natural: from the discrete integers, with all squares
of the half-braidings zero, they have the same value at all objects, because any two objects are
joined by a 1-morphism. -/
theorem val_tensorLift_eq (K : CentralHomomorphism (MZ := strictMonoidal ℤ A) (braided ℤ A) kM)
    (hs : ∀ b {x x' : KObj} (g : x ⟶ x'),
      ConnectedIntegerModel.val ((K.halfBraiding b).squares g).hom = 0)
    (b b' : DiscDeloop ℤ A) (x x' : KObj) :
    ConnectedIntegerModel.val (K.tensorLift b b' x).hom =
      ConnectedIntegerModel.val (K.tensorLift b b' x').hom := by
  let g := oneCell x x' 0
  have h₁ : ConnectedIntegerModel.val (tensorFamilySquares (K.halfBraiding b).squares
      (K.halfBraiding b').squares g).hom = 0 :=
    val_comp_right_eq rfl (val_comp_left_eq (val_pasteNat_zero rfl (val_pasteNat_zero
      (val_tensorNat_zero (val_idNat _) (hs b' g)) (val_pasteNat_zero rfl (val_pasteNat_zero
        (val_tensorNat_zero (hs b g) (val_idNat _)) rfl)))) rfl)
  exact ((val_comp_left_eq rfl (val_pasteNat_zero h₁ rfl)).symm.trans
    ((congrArg ConnectedIntegerModel.val (K.tensorLift_natural b b' g)).trans
      (val_comp_right_eq (val_pasteNat_zero rfl (hs _ g)) rfl))).symm

end Connected

section Linear

open HigherFusion.Linearisation CategoryTheory.Linearisation

attribute [local instance] LocallyDiscrete.discreteSymmetricCategory
attribute [local instance] Linearisation.isIso_bicategoricalComp

variable (M : Type) [CommMonoid M]

/-- The linearised points of `M`, over two elements. -/
abbrev Points := CategoryTheory.Linearisation (ZMod 2) (Discrete M)

/-- The monoidal bicategory of linearised points. -/
abbrev pointsMonoidal : MonoidalBicategory (Points M) :=
  monoidalBicategory (ZMod 2) (Discrete M)

/-- The symmetric monoidal bicategory of linearised points, as a braided one. -/
abbrev pointsBraided :=
  (symmetricMonoidalBicategory (ZMod 2) (Discrete M)).toBraidedMonoidalBicategory

omit [CommMonoid M] in
/-- In a discrete category parallel 1-cells of the linearisation lie over one morphism. -/
theorem as_eq {p q : Points M} (f g : p ⟶ q) : f.as = g.as := Subsingleton.elim _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
-- the pastings are isomorphisms, found by instance search
/-- The half-braiding of a point by the symmetry. -/
def pointBraiding (a : Points M) : TwoHalfBraiding (pointsMonoidal M) a where
  braid := transOfNat (fun x => (β_ a.as x.as).hom) (fun _ => Subsingleton.elim _ _)
    fun η => mul_comm 1 (scalar η)
  isEquivalence x := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := ⟨(β_ a.as x.as).hom⟩) (g := ⟨(β_ a.as x.as).inv⟩) (cellOfEq (as_eq M _ _))
      (cellOfEq (as_eq M _ _)), rfl⟩
  monoidality x y := cellOfEq (as_eq M _ _)
  monoidality_naturality _ _ := eq_of_isIso _ _
  cocycle x y z := by
    refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;>
      (dsimp only [cocycleA, cocycleB]; infer_instance)

/-- Between parallel 1-cells the cell of scalar `1`, as a family of cells. -/
def pointCells {a b : Points M} {h : BraidFamily (pointsMonoidal M).toTensorAssociator a}
    {k : BraidFamily (pointsMonoidal M).toTensorAssociator b} (f : a ⟶ b) :
    CellOver _ h k f := fun _ => cellOfEq (as_eq M _ _)

/-- Every 2-cell is compatible with families of cells of scalar `1`. -/
theorem pointCompatible {a b : Points M} {h : BraidFamily (pointsMonoidal M).toTensorAssociator a}
    {k : BraidFamily (pointsMonoidal M).toTensorAssociator b} {f g : a ⟶ b}
    (γ : CellOver _ h k f) (δ : CellOver _ h k g) (η : f ⟶ g) : CellCompatible γ δ η := by
  intro x
  apply hom_ext
  show scalar η * 1 * scalar (δ x).hom = scalar (γ x).hom * (1 * scalar η)
  rw [scalar_eq_one_of_isIso (δ x).hom, scalar_eq_one_of_isIso (γ x).hom, mul_one, mul_one,
    one_mul, one_mul]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
-- the pastings are isomorphisms, found by instance search
/-- The identity of the linearised points, as a central homomorphism. -/
def pointsCentral :
    CentralHomomorphism (MZ := pointsMonoidal M) (pointsBraided M) (pointsMonoidal M) :=
  CentralHomomorphism.mk
    (toMonoidalHomomorphism := MonoidalHomomorphism.ofData
      (SymBicatId.monoidalId (pointsMonoidal M).tensorUnit)
      (SymBicatId.monoidalId_hta1 (pointsMonoidal M))
      (SymBicatId.monoidalId_hta2 (pointsMonoidal M)))
    (halfBraiding := pointBraiding M)
    (cell := fun f => pointCells M f)
    (cell_natural := fun _ _ _ _ => eq_of_isIso _ _)
    (cell_monoidal := fun _ _ _ => eq_of_isIso _ _)
    (cell_map₂ := fun _ => pointCompatible M _ _ _)
    (cell_id := fun _ => pointCompatible M _ _ _)
    (cell_comp := fun _ _ => pointCompatible M _ _ _)
    (tensorLift := fun _ _ => pointCells M _)
    (tensorLift_natural := fun _ _ _ _ _ => eq_of_isIso _ _)
    (tensorLift_monoidal := fun _ _ _ _ => eq_of_isIso _ _)
    (tensorLift_square := fun _ _ => pointCompatible M _ _ _)
    (tensorLift_assoc := fun _ _ _ => pointCompatible M _ _ _)
    (liftsUnit := ⟨pointCells M _, fun _ => eq_of_isIso _ _, fun _ _ => eq_of_isIso _ _,
      fun _ => ⟨pointCompatible M _ _ _, pointCompatible M _ _ _⟩⟩)
    (u := fun _ _ => cellOfEq (as_eq M _ _))
    (u_naturality := fun _ _ => eq_of_isIso _ _)
    (u_comm := fun _ _ => pointCompatible M _ _ _)
    (hexagon₁ := fun _ _ _ => eq_of_isIso _ _)
    (hexagon₂ := fun _ _ _ => eq_of_isIso _ _)

/-- The linearised points are a linear monoidal bicategory over the field of two elements. -/
theorem pointsMonoidal_isLinear : (pointsMonoidal M).IsLinear (ZMod 2) where
  toLocallyLinear := locallyLinear (ZMod 2) (Discrete M)
  map₂_add_smul_right η θ θ' c := hom_ext
    (show scalar η * (scalar θ + c * scalar θ') = scalar η * scalar θ + c * (scalar η * scalar θ')
      by ring)
  map₂_add_smul_left η η' θ c := hom_ext
    (show (scalar η + c * scalar η') * scalar θ = scalar η * scalar θ + c * (scalar η' * scalar θ)
      by ring)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
-- the pastings are isomorphisms, found by instance search
/-- The linearised points of a commutative monoid are the Drinfeld centre of themselves. -/
theorem isLinearDrinfeldCentre_points :
    IsLinearDrinfeldCentre (MZ := pointsMonoidal M) (pointsBraided M) (ZMod 2)
      (pointsMonoidal M) := by
  refine ⟨pointsMonoidal_isLinear M, pointsMonoidal_isLinear M, pointsCentral M,
    ⟨fun a h => ?_, fun b b' => ?_⟩, ⟨fun _ _ => { map_add := rfl },
    fun _ _ => { map_smul := fun _ _ => rfl }⟩⟩
  · exact ⟨a, ⟨𝟙 a, pointCells M _, fun g => eq_of_isIso _ _, fun x y => eq_of_isIso _ _⟩,
      Bicategory.Equivalence.id a, rfl⟩
  · exact
      { faithful := ⟨fun e => congrArg Subtype.val e⟩
        full := ⟨fun η => ⟨η.1, Subtype.ext rfl⟩⟩
        essSurj := ⟨fun g => ⟨g.hom, ⟨⟨⟨𝟙 _, pointCompatible M _ _ _⟩,
          ⟨𝟙 _, pointCompatible M _ _ _⟩, Subtype.ext (Category.id_comp _),
          Subtype.ext (Category.id_comp _)⟩⟩⟩⟩ }

/-- A single linearised point is not the Drinfeld centre of two points. -/
theorem not_isLinearDrinfeldCentre_point :
    ¬ IsLinearDrinfeldCentre (MZ := pointsMonoidal PUnit) (pointsBraided PUnit) (ZMod 2)
      (pointsMonoidal (Multiplicative (ZMod 2))) := by
  rintro ⟨-, -, K, hK, -⟩
  have key : ∀ a : Points (Multiplicative (ZMod 2)), K.obj ⟨⟨⟨⟩⟩⟩ = a := fun a => by
    obtain ⟨⟨⟨⟨⟩⟩⟩, f, -, -⟩ := hK.exists_equivalence a (pointBraiding _ a)
    exact congrArg CategoryTheory.Linearisation.mk (Discrete.ext (Discrete.eq_of_hom f.hom.as))
  have := (key ⟨⟨Multiplicative.ofAdd 0⟩⟩).symm.trans (key ⟨⟨Multiplicative.ofAdd 1⟩⟩)
  exact absurd (congrArg (fun p => p.as.as) this) (by decide)

end Linear

section Fusion

universe w v w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Every linear monoidal bicategory has a Drinfeld centre.** -/
theorem exists_isLinearDrinfeldCentre (hD : MD.IsLinear k) :
    ∃ (Z : Type (max u₁ v₁ w₁)) (_ : Bicategory.{w₁, max u₁ v₁ w₁} Z)
      (_ : ∀ a b : Z, Preadditive (a ⟶ b)) (_ : ∀ a b : Z, Linear k (a ⟶ b))
      (MZ : MonoidalBicategory Z) (Br : BraidedMonoidalBicategory MZ.toTensorAssociator
        MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors),
      IsLinearDrinfeldCentre Br k MD := by
  have L := Supplements.centreLaws MD
  exact ⟨_, _, preadditiveHalfBraided hD, linearHalfBraided hD, _, L.braided,
    L.isLinearDrinfeldCentre hD⟩

variable {Z : Type u₂} [Bicategory.{w₂, v₂} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {Z' : Type u₃} [Bicategory.{w₃, v₃} Z'] [∀ a b : Z', Preadditive (a ⟶ b)]
  [∀ a b : Z', Linear k (a ⟶ b)] {MZ' : MonoidalBicategory Z'}
  {Br' : BraidedMonoidalBicategory MZ'.toTensorAssociator MZ'.pentagonator MZ'.associahedron
    MZ'.tensorUnit MZ'.twoUnitors}

/-- **The Drinfeld centre is unique up to braided equivalence**, and only up to that. -/
theorem isLinearDrinfeldCentre_iff_areBraidedEquivalent (hD : IsFusionTwoCategory k MD)
    (h : IsLinearDrinfeldCentre Br k MD) :
    IsLinearDrinfeldCentre Br' k MD ↔ AreBraidedEquivalent k Br' Br :=
  ⟨fun h' => areBraidedEquivalent_of_isLinearDrinfeldCentre hD h' h,
    isLinearDrinfeldCentre_of_areBraidedEquivalent hD h⟩

/-- The half-braided objects of a fusion 2-category as a braided monoidal bicategory. -/
noncomputable abbrev centre (hD : IsFusionTwoCategory k MD) :=
  (centreLaws_of_isFusionTwoCategory hD).braided

/-- In it a tensor product carries the composite half-braiding, and the braiding of `X` with `Y` is
the half-braiding of `X` at `Y`. -/
theorem centre_braiding (hD : IsFusionTwoCategory k MD) (X Y : FarTopology.Fusion.HalfBraided MD) :
    ((centreLaws_of_isFusionTwoCategory hD).monoidal.tensorObj X Y).braiding.app =
        tensorFamily X.braiding.app Y.braiding.app ∧
      TwoHalfBraiding.Hom.hom ((centre hD).braiding.bApp X Y) = X.braiding.app Y.obj :=
  ⟨rfl, rfl⟩

/-- **The Drinfeld centre is the bicategory of half-braided objects**, up to braided equivalence. -/
theorem isLinearDrinfeldCentre_iff_halfBraided (hD : IsFusionTwoCategory k MD) :
    letI := preadditiveHalfBraided hD.isLinear
    letI := linearHalfBraided hD.isLinear
    IsLinearDrinfeldCentre Br k MD ↔ AreBraidedEquivalent k Br (centre hD) :=
  ⟨(centreLaws_of_isFusionTwoCategory hD).areBraidedEquivalent k hD.isLinear,
    (centreLaws_of_isFusionTwoCategory hD).isLinearDrinfeldCentre_of_areBraidedEquivalent k
      hD.isLinear⟩

open MonoidalCategory TensorCat in
attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion in
/-- **The centre of a suspension**: for a braided fusion category `B` the endomorphisms of the unit
of the Drinfeld centre of `ΣB` are the Müger centre of `B`, by a braided full embedding into `B`. -/
theorem exists_unitEnd_mugerCenter [IsAlgClosed k] [CharZero k] {B : Type (max u v)}
    [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalPreadditive B] [MonoidalLinear k B] [IsFusion k B] (hD : IsSuspension k B MD)
    (h : IsLinearDrinfeldCentre Br k MD) :
    ∃ (Φ : EndMonoidal MZ.tensorUnit.unit ⥤ B) (_ : Φ.Monoidal), Φ.Full ∧ Φ.Faithful ∧
      Φ.essImage = mugerCenter B ∧
        ∀ (θ : MZ.tensorUnit.lApp MZ.tensorUnit.unit ≅ MZ.tensorUnit.rApp MZ.tensorUnit.unit)
          (f g : EndMonoidal MZ.tensorUnit.unit),
          Functor.LaxMonoidal.μ Φ f g ≫ Φ.map (MZ.tensorUnit.endSwap θ f g).hom =
            (β_ (Φ.obj f) (Φ.obj g)).hom ≫ Functor.LaxMonoidal.μ Φ g f := by
  obtain ⟨-, -, K, hK, -⟩ := h
  exact exists_unitEnd_centre hD hK

end Fusion

section HalfBraidedObjects

universe w v u' w₁ v₁ u₁

/-- **The Drinfeld centre is the braided monoidal bicategory of half-braided objects.** A braided
monoidal bicategory has a central homomorphism that makes it a Drinfeld centre of `C` exactly when
some braided monoidal homomorphism from it to the half-braided objects of `C` is an equivalence. -/
theorem exists_isDrinfeldCentre_iff {M : Type u'} [Bicategory.{w, v} M] (C : MonoidalBicategory M)
    {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
    (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors) :
    (∃ K : CentralHomomorphism Br C, K.IsDrinfeldCentre) ↔
      ∃ G : BraidedMonoidalHomomorphism Br (Supplements.centreLaws C).braided,
        G.toMonoidalHomomorphism.toPseudofunctor.IsEquivalence :=
  Supplements.exists_isDrinfeldCentre_iff C Br

end HalfBraidedObjects

section NonCommutative

open GradedTwoVect

variable {k : Type*} [Field k] {G : Type*}

/-- A homomorphism that is linear on 2-morphisms remains so when the scalars act in another way on
the functors from objects that are no values. -/
theorem isLinear_restrictLinear {Z : Type*} [Bicategory Z] [∀ a b : Z, Preadditive (a ⟶ b)]
    [∀ a b : Z, Linear k (a ⟶ b)] (F : Pseudofunctor Z (GradedTwoVect k G)) (hF : F.IsLinear k)
    (σ : GradedTwoVect k G → k →+* k) (hσ : ∀ a, σ (F.obj a) = RingHom.id k) :
    letI := restrictLinear fun a (_ : GradedTwoVect k G) => σ a
    F.IsLinear k := by
  let _ := restrictLinear fun a (_ : GradedTwoVect k G) => σ a
  refine ⟨fun a b => hF.additive a b, fun a b => ⟨fun η r => ?_⟩⟩
  exact ((hF.linear a b).map_smul η r).trans
    (congrArg (fun τ : k →+* k => τ r • F.map₂ η) (hσ a).symm)

variable [Group G] {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω}

/-- When the scalars act in another way on the functors from some object than on those from the
unit, the tensor product is no longer linear. -/
theorem not_isLinear_restrictLinear (X : GradedTwoVect k G) (x : X.ι)
    (σ : GradedTwoVect k G → k →+* k) (r : k)
    (hσ : σ ((monoidal ω hω).tensorObj (unitObj k G) X) r ≠ σ (unitObj k G) r) :
    letI := restrictLinear fun a (_ : GradedTwoVect k G) => σ a
    ¬ (monoidal ω hω).IsLinear k := by
  intro h
  have h₁ : (monoidal ω hω).tensorHom₂ (0 + σ (unitObj k G) r • 𝟙 (𝟙 (unitObj k G))) (𝟙 (𝟙 X)) =
      (monoidal ω hω).tensorHom₂ 0 (𝟙 (𝟙 X)) + σ ((monoidal ω hω).tensorObj (unitObj k G) X) r •
        (monoidal ω hω).tensorHom₂ (𝟙 (𝟙 (unitObj k G))) (𝟙 (𝟙 X)) := by
    let _ := restrictLinear fun a (_ : GradedTwoVect k G) => σ a
    exact h.map₂_add_smul_left 0 _ _ r
  rw [(monoidal_isLinear ω hω).map₂_add_smul_left, add_right_inj] at h₁
  refine hσ (mul_right_cancel₀ ?_ (congrArg (fun m => m.mat ((), x) ((), x)) h₁)).symm
  change (𝟙 (𝟙 (unitObj k G)) : _ ⟶ _).mat () () * (𝟙 (𝟙 X) : _ ⟶ _).mat x x ≠ 0
  rw [id_mat, id_mat, if_pos rfl, if_pos rfl, mul_one]
  exact one_ne_zero

/-- A half-braided object all of whose summands have one degree has a central degree. -/
theorem deg_mul_comm {a : GradedTwoVect k G} (h : TwoHalfBraiding (monoidal ω hω) a) {x : a.ι}
    (hx : ∀ y, a.deg y = a.deg x) (g : G) : a.deg x * g = g * a.deg x := by
  obtain ⟨e, -⟩ := h.isEquivalence ⟨Unit, fun _ => g⟩
  obtain ⟨⟨⟨b, _⟩, _⟩, hb, -⟩ := Checks.MonoidGraded.exists_basis_of_iso_id e.unit.symm (x, ())
  change e.hom.src b = (x, ()) at hb
  have hd := e.hom.deg_tgt b
  rw [hb] at hd
  change g * a.deg (e.hom.tgt b).2 = a.deg x * g at hd
  exact hd.symm.trans (congrArg (g * ·) (hx _))

/-- **The monoidal bicategory itself must be linear.** Graded by the permutations of three letters,
the 2-vector spaces have a linear Drinfeld centre. When the scalars of `ℂ` act through conjugation
on the functors from objects without half-braiding, the central homomorphism does not notice, but
the tensor product is no longer linear. -/
theorem exists_isLinear_centre_not_isLinearDrinfeldCentre :
    ∃ (D Z : Type 1) (_ : Bicategory.{0, 1} D) (_ : Bicategory.{0, 1} Z)
      (_ : ∀ a b : D, Preadditive (a ⟶ b)) (_ : ∀ a b : D, Linear ℂ (a ⟶ b))
      (_ : ∀ a b : Z, Preadditive (a ⟶ b)) (_ : ∀ a b : Z, Linear ℂ (a ⟶ b))
      (MD : MonoidalBicategory D) (MZ : MonoidalBicategory Z)
      (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
        MZ.tensorUnit MZ.twoUnitors),
      (MZ.IsLinear ℂ ∧ ∃ K : CentralHomomorphism Br MD,
        K.IsDrinfeldCentre ∧ K.toPseudofunctor.IsLinear ℂ) ∧ ¬ IsLinearDrinfeldCentre Br ℂ MD := by
  classical
  have hω : IsNormalizedCocycle fun _ : Fin 4 → Equiv.Perm (Fin 3) => (1 : ℂˣ) :=
    ⟨fun g => by simp [groupCohomology.mulCoboundaryOf], fun _ _ => rfl⟩
  obtain ⟨Z, iZ, pZ, lZ, MZ, Br, hZ, -, K, hK, hl⟩ :=
    exists_isLinearDrinfeldCentre (monoidal_isLinear _ hω)
  let σ (a : GradedTwoVect ℂ (Equiv.Perm (Fin 3))) : ℂ →+* ℂ :=
    if Nonempty (TwoHalfBraiding (monoidal _ hω) a) ∨ (∀ x, a.deg x = 1) then RingHom.id ℂ
    else starRingEnd ℂ
  refine ⟨GradedTwoVect ℂ (Equiv.Perm (Fin 3)), Z, inferInstance, iZ, fun _ _ => inferInstance,
    restrictLinear fun a _ => σ a, pZ, lZ, monoidal _ hω, MZ, Br, ⟨hZ, K, hK, ?_⟩, fun H => ?_⟩
  · exact isLinear_restrictLinear _ hl σ fun a => if_pos (Or.inl ⟨K.halfBraiding a⟩)
  · refine not_isLinear_restrictLinear ⟨Unit, fun _ => Equiv.swap 0 1⟩ () σ Complex.I ?_ H.2.1
    have h₁ : σ (unitObj ℂ _) = RingHom.id ℂ := if_pos (Or.inr fun _ => rfl)
    have h₂ : σ ((monoidal _ hω).tensorObj (unitObj ℂ _) ⟨Unit, fun _ => Equiv.swap 0 1⟩) =
        starRingEnd ℂ := if_neg (by
      rintro (h | h)
      · obtain ⟨h⟩ := h
        have hc := deg_mul_comm h (x := ((), ())) (fun _ => rfl) (Equiv.swap 1 2)
        revert hc
        change ¬ ((1 * Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 =
          Equiv.swap 1 2 * (1 * Equiv.swap (0 : Fin 3) 1))
        decide
      · have hc := h ((), ())
        revert hc
        change ¬ (1 * Equiv.swap (0 : Fin 3) 1 = 1)
        decide)
    rw [h₁, h₂, Complex.conj_I]
    exact fun h => absurd (congrArg Complex.im h) (by norm_num)

end NonCommutative

end HigherFusion.DrinfeldCentreSanity
