import Canon.CategoryTheory.Bicategory.Monoidal.Shape
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

universe w₃ v₃ w₂ v₂ w₁ v₁ u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ShapeSanity

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The delooping of `Perm Bool`. -/
def Deloop : Type := Unit

/-- Its object. -/
def pt : Deloop := ()

instance : Bicategory.{0, 0} Deloop where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(η, θ) ↦ ηθ`. -/
def T₀ : Deloop × Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the test model. -/
def S₀ : TensorAssociator Deloop :=
  ⟨T₀, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit and unitors of the test model. -/
def U₀ : TensorUnit S₀ :=
  ⟨pt, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory on the delooping of `ℤ/2` with identity structure cells. -/
def deloopMB : MonoidalBicategory Deloop where
  toTensorAssociator := S₀
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := U₀
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The value in `Perm Bool` of a 2-cell of `Deloop`. -/
def v {a b : Deloop} {x y : a ⟶ b} (η : x ⟶ y) : Equiv.Perm Bool := η

/-- The swap, a non-identity 2-cell. -/
abbrev sw : Equiv.Perm Bool := Equiv.swap false true

/-- One generating object, one generating 1-cell `f : x → x`. -/
def loopDatum₁ : MonoidalGeneratingDatum₁.{0} := ⟨⟨Unit⟩, Unit, fun _ => .of (), fun _ => .of ()⟩

/-- The binary sentence `f`. -/
def fS : Σ X Y, loopDatum₁.BinarySentence X Y := ⟨.of (), .of (), .word (.gen ())⟩

/-- `loopDatum₁` with one generating 2-cell `ζ : f ⇒ f`. -/
def loopDatum : MonoidalGeneratingDatum.{0} := ⟨loopDatum₁, Unit, fun _ => fS, fun _ => fS,
  fun _ => rfl, fun _ => rfl⟩

/-- The shape `x ↦ pt`, `f ↦ ⋆`, `ζ ↦ c`. -/
def shOf (c : Equiv.Perm Bool) : loopDatum.Shape deloopMB :=
  ⟨⟨fun _ => pt, fun _ => SingleObj.star _, fun _ => sigmaCellMk (show Equiv.Perm Bool from c)⟩⟩

/-- The class of `ζ` in `F(G)`. -/
def zetaCell : loopDatum.FreeTwoCell fS fS := Quot.mk _ (.single (.word (.gen ())))

/-- The class of `id_f` in `F(G)`. -/
def idCell : loopDatum.FreeTwoCell fS fS :=
  Quot.mk _ (.single (.word (.sym (MonoidalGeneratingDatum₁.ConstraintSymbol.id (G := loopDatum₁)
    fS.2.2))))

/-- The presentation `(G, ζ = id_f)`. -/
def loopPres : MonoidalPresentation.{0} where
  datum := loopDatum
  rel {s t} x y := (⟨s, t, x, y⟩ : Σ s t, loopDatum.FreeTwoCell s t × loopDatum.FreeTwoCell s t) =
    ⟨fS, fS, zetaCell, idCell⟩

/-- Objects `x₀, x₁`, one generating 1-cell `f : x₀ → x₁`, no generating 2-cells. -/
def arrowDatum : MonoidalGeneratingDatum.{0} :=
  ⟨⟨⟨Bool⟩, Unit, fun _ => .of false, fun _ => .of true⟩, PEmpty, PEmpty.elim, PEmpty.elim,
    fun ζ => ζ.elim, fun ζ => ζ.elim⟩

/-- The shape of `arrowDatum` with values `pt`, `⋆`. -/
def arrowShape : arrowDatum.Shape deloopMB :=
  ⟨⟨fun _ => pt, fun _ => SingleObj.star _, fun ζ => (ζ : PEmpty).elim⟩⟩

/-- The identity-valued homomorphism `arrowShape ⟶ arrowShape`. -/
def arrowId : arrowShape.Hom arrowShape :=
  ⟨fun _ => SingleObj.star _, fun _ => Iso.refl _, fun ζ => (ζ : PEmpty).elim⟩

/-- The empty generating datum. -/
def emptyDatum : MonoidalGeneratingDatum.{0} :=
  ⟨⟨⟨PEmpty⟩, PEmpty, PEmpty.elim, PEmpty.elim⟩, PEmpty, PEmpty.elim, PEmpty.elim,
    fun ζ => ζ.elim, fun ζ => ζ.elim⟩

/-- The binary sentence `f ∘ f`. -/
def ffS : Σ X Y, loopDatum₁.BinarySentence X Y :=
  ⟨.of (), .of (), .comp (.word (.gen ())) (.word (.gen ()))⟩

/-- `loopDatum₁` with one generating 2-cell `ζ : f ∘ f ⇒ f ∘ f` (composite boundary). -/
def loop2Datum : MonoidalGeneratingDatum.{0} := ⟨loopDatum₁, Unit, fun _ => ffS, fun _ => ffS,
  fun _ => rfl, fun _ => rfl⟩

/-- The shape of `loop2Datum` with `x ↦ pt`, `f ↦ ⋆`, `ζ ↦ c`. -/
def sh2Of (c : Equiv.Perm Bool) : loop2Datum.Shape deloopMB :=
  ⟨⟨fun _ => pt, fun _ => SingleObj.star _, fun _ => sigmaCellMk (show Equiv.Perm Bool from c)⟩⟩

/-- One generating object, no generating 1- or 2-cells. -/
def pointDatum : MonoidalGeneratingDatum.{0} :=
  ⟨⟨⟨Unit⟩, PEmpty, PEmpty.elim, PEmpty.elim⟩, PEmpty, PEmpty.elim, PEmpty.elim,
    fun ζ => ζ.elim, fun ζ => ζ.elim⟩

/-- The presentation `(∅, ∅)`. -/
def emptyPres : MonoidalPresentation.{0} := ⟨emptyDatum, fun _ _ => False⟩

/-- The presentation `(pointDatum, ∅)`. -/
def pointPres : MonoidalPresentation.{0} := ⟨pointDatum, fun _ _ => False⟩

/-- The presentation `(arrowDatum, ∅)`: one generating 1-cell, so `nat_comp` is not vacuous. -/
def arrowPres : MonoidalPresentation.{0} := ⟨arrowDatum, fun _ _ => False⟩

/-- Every globular triple (interpretation) of `G` in `M` is a G-shape: no further condition. -/
theorem exists_shape_of_interpretation {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (M : MonoidalBicategory B) (G : MonoidalGeneratingDatum.{u})
    (κ : MonoidalGeneratingDatum.Interpretation M G) :
    ∃ P : G.Shape M, P.toInterpretation = κ :=
  ⟨⟨κ⟩, rfl⟩

/-- For the empty generating datum there is exactly one G-shape, in every `M`. -/
theorem shape_emptyDatum_unique {B : Type u₁} [Bicategory.{w₁, v₁} B] (M : MonoidalBicategory B) :
    Nonempty (emptyDatum.Shape M) ∧ Subsingleton (emptyDatum.Shape M) := by
  refine ⟨⟨{ obj := fun x => PEmpty.elim x, hom := fun f => PEmpty.elim f
             hom₂ := fun ζ => PEmpty.elim ζ }⟩, ⟨?_⟩⟩
  rintro ⟨⟨o, h, h₂⟩⟩ ⟨⟨o', h', h₂'⟩⟩
  obtain rfl : o = o' := funext fun x => PEmpty.elim x
  obtain rfl : h = h' := funext fun f => PEmpty.elim f
  obtain rfl : h₂ = h₂' := funext fun ζ => PEmpty.elim ζ
  rfl

/-- A G-shape records its value on generating 2-cells: the shapes of `loopDatum` sending `ζ` to
`1` and to `swap` differ. -/
theorem shOf_one_ne_swap : shOf 1 ≠ shOf sw := fun h => by
  have h' : (1 : Equiv.Perm Bool) = sw :=
    congrArg (fun P : loopDatum.Shape deloopMB => v (P.cell () rfl rfl)) h
  exact absurd h' (by decide)

/-- The value of `shOf c` on the class of `ζ` is `c`. -/
theorem evalFree_zetaCell (c : Equiv.Perm Bool) :
    (shOf c).evalFree zetaCell = sigmaCellMk (show Equiv.Perm Bool from c) := by
  simp only [zetaCell, MonoidalGeneratingDatum.Interpretation.evalFree,
    MonoidalGeneratingDatum.Interpretation.evalSentence,
    MonoidalGeneratingDatum.Interpretation.evalAtom]
  rfl

/-- The value of `shOf c` on the class of `id_f` is the identity. -/
theorem evalFree_idCell (c : Equiv.Perm Bool) : (shOf c).evalFree idCell = 𝟙 _ := by
  simp only [idCell, MonoidalGeneratingDatum.Interpretation.evalFree,
    MonoidalGeneratingDatum.Interpretation.evalSentence,
    MonoidalGeneratingDatum.Interpretation.evalAtom]
  rfl

/-- Where `evalFree` is defined (`M` in the universe of the presentation), the condition on
representatives is the condition on classes: a G-shape is a `(G,R)`-shape iff `evalFree`
identifies every `R`-related pair of 2-cells of `F(G)`. -/
theorem exists_shape_iff_evalFree {B : Type u} [Bicategory.{u, u} B] (M : MonoidalBicategory B)
    (P : MonoidalPresentation.{u}) (S : P.datum.Shape M) :
    (∃ T : P.Shape M, T.toShape = S) ↔
      ∀ {s t : Σ X Y, P.datum.trunc₁.BinarySentence X Y} (x y : P.datum.FreeTwoCell s t),
        P.rel x y → S.evalFree x = S.evalFree y := by
  constructor
  · rintro ⟨T, rfl⟩ s t x y h
    induction x using Quot.ind
    induction y using Quot.ind
    exact T.map_rel _ _ h
  · intro h
    exact ⟨⟨S, fun p q hpq => h _ _ hpq⟩, rfl⟩

/-- A `(G,R)`-shape respects the closure `c(R)` (`MonoidalPresentation.Rel`), not only `R`. -/
theorem shape_map_Rel {B : Type u} [Bicategory.{u, u} B] (M : MonoidalBicategory B)
    {P : MonoidalPresentation.{u}} (S : P.Shape M)
    {s t : Σ X Y, P.datum.trunc₁.BinarySentence X Y} (x y : P.datum.FreeTwoCell s t)
    (h : P.Rel x y) : S.toShape.evalFree x = S.toShape.evalFree y :=
  h B M S.toShape.toInterpretation fun x' y' h' =>
    (exists_shape_iff_evalFree M P S.toShape).1 ⟨S, rfl⟩ x' y' h'

/-- For the total relation, a `(G,R)`-shape identifies all parallel 2-cells of `F(G)`. -/
theorem evalFree_eq_of_rel_top {B : Type u} [Bicategory.{u, u} B] (M : MonoidalBicategory B)
    (G : MonoidalGeneratingDatum.{u}) (P : (⟨G, fun _ _ => True⟩ : MonoidalPresentation).Shape M)
    {s t : Σ X Y, G.trunc₁.BinarySentence X Y} (x y : G.FreeTwoCell s t) :
    P.toShape.toInterpretation.evalFree x = P.toShape.toInterpretation.evalFree y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact P.map_rel _ _ trivial

/-- For the empty relation, every G-shape is a `(G,R)`-shape, in every `M`. -/
theorem exists_shape_of_rel_bot {B : Type u₁} [Bicategory.{w₁, v₁} B] (M : MonoidalBicategory B)
    (G : MonoidalGeneratingDatum.{u}) (P₀ : G.Shape M) :
    ∃ P : (⟨G, fun _ _ => False⟩ : MonoidalPresentation).Shape M, P.toShape = P₀ :=
  ⟨⟨P₀, fun _ _ h => h.elim⟩, rfl⟩

/-- With the relation `ζ = id_f`, the shape `ζ ↦ 1` is a `(G,R)`-shape and `ζ ↦ swap` is not. -/
theorem loopPres_shape_iff :
    (∃ P : loopPres.Shape deloopMB, P.toShape = shOf 1) ∧
      ¬ ∃ P : loopPres.Shape deloopMB, P.toShape = shOf sw := by
  refine ⟨(exists_shape_iff_evalFree deloopMB loopPres (shOf 1)).2 fun x y h => ?_, ?_⟩
  · cases h
    exact (evalFree_zetaCell 1).trans (evalFree_idCell 1).symm
  · rintro ⟨⟨P₀, hrel⟩, rfl⟩
    have h := (exists_shape_iff_evalFree deloopMB loopPres _).1 ⟨⟨_, hrel⟩, rfl⟩ zetaCell idCell
      rfl
    have h₂ := (evalFree_zetaCell sw).symm.trans (h.trans (evalFree_idCell sw))
    have h' : sw = (1 : Equiv.Perm Bool) := congrArg (fun m => v (sigmaCellVal m)) h₂
    exact absurd h' (by decide)

/-- Homomorphisms `(ζ ↦ a) ⟶ (ζ ↦ b)` exist exactly when `a = b`: the squares `w₁(f)` are
invertible and natural in the generating 2-cell `ζ`. -/
theorem nonempty_hom_shOf_iff (a b : Equiv.Perm Bool) :
    Nonempty ((shOf a).Hom (shOf b)) ↔ a = b := by
  refine ⟨fun ⟨w⟩ => ?_, fun h => ?_⟩
  · have h : v (w.nat ()).hom * a = b * v (w.nat ()).hom := w.naturality₂ () rfl rfl
    exact mul_right_cancel ((permBool_mul_comm _ _).trans h)
  · subst h
    refine ⟨⟨fun _ => SingleObj.star _, fun _ => Iso.refl _, fun ζ X Y f g hs ht => ?_⟩⟩
    cases hs
    cases ht
    rfl

/-- Degenerate case: for the empty datum there is exactly one homomorphism between any two
G-shapes, in every `M`. -/
theorem hom_emptyDatum_unique {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
    (P P' : emptyDatum.Shape M) : Nonempty (P.Hom P') ∧ Subsingleton (P.Hom P') := by
  refine ⟨⟨⟨fun x => PEmpty.elim x, fun f => PEmpty.elim f, fun ζ => PEmpty.elim ζ⟩⟩, ⟨?_⟩⟩
  rintro ⟨a, n, _⟩ ⟨a', n', _⟩
  obtain rfl : a = a' := funext fun x => PEmpty.elim x
  obtain rfl : n = n' := funext fun f => PEmpty.elim f
  rfl

/-- Through a generating 2-cell `ζ : f ∘ f ⇒ f ∘ f` with composite boundary (naturality through
the pasted square `sentenceNat (f ∘ f)`), homomorphisms `(ζ ↦ a) ⟶ (ζ ↦ b)` exist exactly when
`a = b`. -/
theorem nonempty_hom_sh2Of_iff (a b : Equiv.Perm Bool) :
    Nonempty ((sh2Of a).Hom (sh2Of b)) ↔ a = b := by
  refine ⟨fun ⟨w⟩ => ?_, fun h => ?_⟩
  · have h : v (loop2Datum.trunc₁.sentenceNat deloopMB w.app w.nat ffS.2.2).hom * a =
        b * v (loop2Datum.trunc₁.sentenceNat deloopMB w.app w.nat ffS.2.2).hom :=
      w.naturality₂ () rfl rfl
    exact mul_right_cancel ((permBool_mul_comm _ _).trans h)
  · subst h
    refine ⟨⟨fun _ => SingleObj.star _, fun _ => Iso.refl _, fun ζ X Y f g hs ht => ?_⟩⟩
    cases hs
    cases ht
    exact permBool_mul_comm _ _

/-- The components of a transformation at the two ends of a generating 1-cell agree here
(naturality `P(f) ◁ ζ(x₁) ≫ v₁(f) = w₁(f) ≫ ζ(x₀) ▷ P'(f)` with identity squares). -/
theorem transformation_app_eq (θ : MonoidalGeneratingDatum.Shape.Transformation arrowId arrowId) :
    v (θ.app true) = v (θ.app false) :=
  θ.naturality ()

/-- Transformations need not have identity components: `ζ(x) = swap` for all `x` is one. -/
theorem exists_transformation_swap :
    ∃ θ : MonoidalGeneratingDatum.Shape.Transformation arrowId arrowId, v (θ.app false) = sw :=
  ⟨⟨fun _ => show Equiv.Perm Bool from sw, fun _ => rfl⟩, rfl⟩

section ShapeBicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
  {P : MonoidalPresentation.{u}} [Bicategory.{w₂, v₂} (P.Shape M)] (S : P.ShapeBicategory M)

/-- In `M(G,R)` the components of `𝟙 ≫ f` are `𝟙 ≫ f₀(x)`: identities of `M(G,R)` have identity
components. -/
theorem app_id_comp {a b : P.Shape M} (f : a ⟶ b) (x : P.datum.trunc₁.gen₀) :
    (S.homEquiv a b (𝟙 a ≫ f)).app x = 𝟙 _ ≫ (S.homEquiv a b f).app x := by
  rw [S.app_comp, S.app_id]

/-- An invertible 2-cell of `M(G,R)` has mutually inverse components in `M`. -/
theorem app₂_hom_inv {a b : P.Shape M} {f g : a ⟶ b} (e : f ≅ g) (x : P.datum.trunc₁.gen₀) :
    (S.hom₂Equiv f g e.hom).app x ≫ (S.hom₂Equiv g f e.inv).app x = 𝟙 _ := by
  rw [← S.app₂_comp, e.hom_inv_id, S.app₂_id]

end ShapeBicategory

/-- For the empty datum, every homomorphism of shapes has a unique transformation to any other. -/
theorem transformation_emptyDatum_unique {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {M : MonoidalBicategory B} {P P' : emptyDatum.Shape M} (w w' : P.Hom P') :
    Nonempty (MonoidalGeneratingDatum.Shape.Transformation w w') ∧
      Subsingleton (MonoidalGeneratingDatum.Shape.Transformation w w') := by
  refine ⟨⟨⟨fun x => PEmpty.elim x, fun f => PEmpty.elim f⟩⟩, ⟨?_⟩⟩
  rintro ⟨a, _⟩ ⟨a', _⟩
  obtain rfl : a = a' := funext fun x => PEmpty.elim x
  rfl

/-- The bicategory on the `(∅, ∅)`-shapes with unique 1- and 2-cells. -/
@[instance_reducible] def emptyBicat : Bicategory.{0, 0} (emptyPres.Shape deloopMB) where
  Hom _ _ := Discrete PUnit
  id _ := ⟨⟨⟩⟩
  comp _ _ := ⟨⟨⟩⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ _ := 𝟙 _
  whiskerRight _ _ := 𝟙 _
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- The bicategory on the `(pointDatum, ∅)`-shapes copying the delooping of `Perm Bool`. -/
@[instance_reducible] def pointBicat : Bicategory.{0, 0} (pointPres.Shape deloopMB) where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- Non-vacuity, degenerate case: `M(∅, ∅)` in `deloopMB` exists (one object, unique 1- and
2-cells). -/
theorem exists_shapeBicategory_emptyPres :
    ∃ inst : Bicategory.{0, 0} (emptyPres.Shape deloopMB),
      Nonempty (@MonoidalPresentation.ShapeBicategory _ _ deloopMB emptyPres inst) := by
  let _ := emptyBicat
  refine ⟨emptyBicat, ⟨{
    homEquiv := fun a b =>
      { toFun := fun _ => (hom_emptyDatum_unique a.toShape b.toShape).1.some
        invFun := fun _ => ⟨⟨⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => (hom_emptyDatum_unique a.toShape b.toShape).2.elim _ _ }
    hom₂Equiv := fun _ _ =>
      { toFun := fun _ => (transformation_emptyDatum_unique _ _).1.some
        invFun := fun _ => ⟨⟨Subsingleton.elim _ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => (transformation_emptyDatum_unique _ _).2.elim _ _ }
    app_id := fun _ x => PEmpty.elim x
    app_comp := fun _ _ x => PEmpty.elim x
    nat_id := fun _ φ => PEmpty.elim φ
    nat_comp := fun _ _ φ => PEmpty.elim φ
    app₂_id := fun _ x => PEmpty.elim x
    app₂_comp := fun _ _ x => PEmpty.elim x
    app₂_whiskerLeft := by intro _ _ _ _ _ _ _ x; exact PEmpty.elim x
    app₂_whiskerRight := fun _ _ x => PEmpty.elim x
    app₂_associator := fun _ _ _ x => PEmpty.elim x
    app₂_leftUnitor := fun _ x => PEmpty.elim x
    app₂_rightUnitor := fun _ x => PEmpty.elim x }⟩⟩

/-- Non-vacuity with non-trivial 2-cells: `M(pointDatum, ∅)` in `deloopMB` exists, with 2-cells the
permutations of `Bool` (it is the delooping again). -/
theorem exists_shapeBicategory_pointPres :
    ∃ inst : Bicategory.{0, 0} (pointPres.Shape deloopMB),
      Nonempty (@MonoidalPresentation.ShapeBicategory _ _ deloopMB pointPres inst) := by
  let _ := pointBicat
  refine ⟨pointBicat, ⟨{
    homEquiv := fun _ _ =>
      { toFun := fun _ =>
          ⟨fun _ => SingleObj.star _, fun f => PEmpty.elim f, fun ζ => PEmpty.elim ζ⟩
        invFun := fun _ => SingleObj.star _
        left_inv := fun _ => rfl
        right_inv := fun ⟨a, n, _⟩ => by
          obtain rfl : n = fun f => PEmpty.elim f := funext fun f => PEmpty.elim f
          rfl }
    hom₂Equiv := fun _ _ =>
      { toFun := fun η => ⟨fun _ => η, fun f => PEmpty.elim f⟩
        invFun := fun θ => θ.app ()
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    app_id := by intros; rfl
    app_comp := by intros; rfl
    nat_id := fun _ φ => PEmpty.elim φ
    nat_comp := fun _ _ φ => PEmpty.elim φ
    app₂_id := by intros; rfl
    app₂_comp := by intros; rfl
    app₂_whiskerLeft := by intros; rfl
    app₂_whiskerRight := by intros; rfl
    app₂_associator := by intros; rfl
    app₂_leftUnitor := by intros; rfl
    app₂_rightUnitor := by intros; rfl }⟩⟩

/-- In every `M(pointDatum, ∅)` in `deloopMB`, whatever its bicategory structure, the pinned
whiskerings and associator fix the values: `f ◁ η` and `η ▷ k` have the value of `η`, and the
associator has trivial value. A wrong whiskering or associator of `M(G,R)` fails this. -/
theorem pointPres_app₂_whisker_associator [Bicategory.{w₂, v₂} (pointPres.Shape deloopMB)]
    (S : pointPres.ShapeBicategory deloopMB) {a b c d : pointPres.Shape deloopMB} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) (k : c ⟶ d) (x : pointPres.datum.trunc₁.gen₀) :
    v ((S.hom₂Equiv _ _ (f ◁ η)).app x) = v ((S.hom₂Equiv _ _ η).app x) ∧
      v ((S.hom₂Equiv _ _ (η ▷ k)).app x) = v ((S.hom₂Equiv _ _ η).app x) ∧
      v ((S.hom₂Equiv _ _ (α_ f g k).hom).app x) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [S.app₂_whiskerLeft]
    rfl
  · rw [S.app₂_whiskerRight]
    rfl
  · rw [S.app₂_associator]
    rfl

/-- `Perm Bool` as a category whose hom-sets are all `Perm Bool`, with `η ≫ θ = θη`. -/
def PermCat : Type := Equiv.Perm Bool

instance : Category.{0} PermCat where
  Hom _ _ := Equiv.Perm Bool
  id _ := 1
  comp η θ := θ * η
  id_comp _ := mul_one _
  comp_id _ := one_mul _
  assoc _ _ _ := (mul_assoc _ _ _).symm

/-- The invertible 2-cell of `Deloop` with value `g`. -/
def permIso {X Y : SingleObj (Equiv.Perm Bool)} (g : Equiv.Perm Bool) : X ≅ Y where
  hom := g
  inv := (g⁻¹ : Equiv.Perm Bool)
  hom_inv_id := inv_mul_cancel g
  inv_hom_id := mul_inv_cancel g

/-- The bicategory on the `(arrowDatum, ∅)`-shapes with 1-cells `Perm Bool` (the square `w₁`),
composed by multiplication, 2-cells `Perm Bool` (the component `ζ₀(x₀)`), identity whiskering and
trivial structure cells. -/
@[instance_reducible] def arrowBicat : Bicategory.{0, 0} (arrowPres.Shape deloopMB) where
  Hom _ _ := PermCat
  id _ := (1 : Equiv.Perm Bool)
  comp f g := (show Equiv.Perm Bool from f) * (show Equiv.Perm Bool from g)
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := ⟨(1 : Equiv.Perm Bool), (1 : Equiv.Perm Bool), rfl, rfl⟩
  leftUnitor _ := ⟨(1 : Equiv.Perm Bool), (1 : Equiv.Perm Bool), rfl, rfl⟩
  rightUnitor _ := ⟨(1 : Equiv.Perm Bool), (1 : Equiv.Perm Bool), rfl, rfl⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The homomorphism of `(arrowDatum, ∅)`-shapes with square `g` on the generating 1-cell. -/
def arrowHom (a b : arrowPres.Shape deloopMB) (g : Equiv.Perm Bool) : a.toShape.Hom b.toShape :=
  ⟨fun _ => SingleObj.star _, fun _ => permIso g, fun ζ => (ζ : PEmpty).elim⟩

/-- The transformation `arrowHom f ⟶ arrowHom g` with `ζ₀(x₀) = t`, hence `ζ₀(x₁) = t f g⁻¹`. -/
def arrowTrans {a b : arrowPres.Shape deloopMB} (f g t : Equiv.Perm Bool) :
    MonoidalGeneratingDatum.Shape.Transformation (arrowHom a b f) (arrowHom a b g) :=
  ⟨fun x => show Equiv.Perm Bool from cond x (t * f * g⁻¹) t, fun _ =>
    (by decide : ∀ t f g : Equiv.Perm Bool, g * (t * f * g⁻¹) = t * f) t f g⟩

attribute [local instance] arrowBicat in
/-- The bicategory `M(arrowDatum, ∅)` of `(arrowDatum, ∅)`-shapes with values in `B²(ℤ/2)`
(Pstrągowski, Def. A.14): one object (the shape `x₀, x₁ ↦ pt`, `f ↦ ⋆`), 1-cells the homomorphisms
`arrowHom g`, i.e. the squares `w₁(f) = g ∈ Perm Bool`, composed by multiplication (`nat_comp`
through `compNat`), 2-cells the transformations `arrowTrans`, i.e. the components
`ζ₀(x₀) ∈ Perm Bool`, with `ζ₀(x₁)` determined by naturality. The smallest `M(G, R)` in which
`nat_comp` is not vacuous; `DualPair(B²(ℤ/2)) = M(G_d, R_d)` is not constructed here.
Catalogue: qt-def-bicategory-m-g-r-of-g-r-shapes-with-values-in-m. -/
def arrowShapeBicat : arrowPres.ShapeBicategory deloopMB :=
  {
    homEquiv := fun a b =>
      { toFun := fun g => arrowHom a b g
        invFun := fun w => (w.nat ()).hom
        left_inv := fun _ => rfl
        right_inv := fun w => by
          obtain ⟨app, n, h⟩ := w
          unfold arrowHom
          dsimp only
          congr 1
          funext u
          exact Iso.ext rfl }
    hom₂Equiv := fun f g =>
      { toFun := fun t => arrowTrans f g t
        invFun := fun θ => θ.app false
        left_inv := fun _ => rfl
        right_inv := fun ⟨c, hc⟩ => by
          change arrowTrans f g (c false) = MonoidalGeneratingDatum.Shape.Transformation.mk c hc
          unfold arrowTrans
          congr 1
          funext x
          cases x
          · rfl
          · exact ((by decide : ∀ a b f g : Equiv.Perm Bool, g * a = b * f → a = b * f * g⁻¹)
              _ _ _ _ (hc ())).symm }
    app_id := by intros; rfl
    nat_id := fun _ _ => Iso.ext rfl
    app_comp := by intros; rfl
    nat_comp := fun f g _ => Iso.ext (by exact permBool_mul_comm f g)
    app₂_id := fun f x => by
      cases x
      · rfl
      · exact (by decide : ∀ f : Equiv.Perm Bool, 1 * f * f⁻¹ = 1) f
    app₂_comp := fun {_ _ f g h} η θ x => by
      cases x
      · rfl
      · exact (by decide : ∀ η θ f g h : Equiv.Perm Bool,
          θ * η * f * h⁻¹ = θ * g * h⁻¹ * (η * f * g⁻¹)) η θ f g h
    app₂_whiskerLeft := fun {_ _ _} f {g h} η x => by
      cases x
      · rfl
      · exact (by decide : ∀ η f g h : Equiv.Perm Bool,
          η * (f * g) * (f * h)⁻¹ = η * g * h⁻¹) η f g h
    app₂_whiskerRight := fun {_ _ _ f g} η h x => by
      cases x
      · rfl
      · exact (by decide : ∀ η f g h : Equiv.Perm Bool,
          η * (f * h) * (g * h)⁻¹ = η * f * g⁻¹) η f g h
    app₂_associator := fun f g h x => by
      cases x
      · rfl
      · exact (by decide : ∀ f g h : Equiv.Perm Bool,
          1 * (f * g * h) * (f * (g * h))⁻¹ = 1) f g h
    app₂_leftUnitor := fun f x => by
      cases x
      · rfl
      · exact (by decide : ∀ f : Equiv.Perm Bool, 1 * (1 * f) * f⁻¹ = 1) f
    app₂_rightUnitor := fun f x => by
      cases x
      · rfl
      · exact (by decide : ∀ f : Equiv.Perm Bool, 1 * (f * 1) * f⁻¹ = 1) f }

/-- Non-vacuity of `nat_comp`: `M(arrowDatum, ∅)` in `deloopMB` exists, with 1-cells the squares
`w₁ ∈ Perm Bool` composed by multiplication and 2-cells the components `ζ₀(x₀) ∈ Perm Bool`. -/
theorem exists_shapeBicategory_arrowPres :
    ∃ inst : Bicategory.{0, 0} (arrowPres.Shape deloopMB),
      Nonempty (@MonoidalPresentation.ShapeBicategory _ _ deloopMB arrowPres inst) :=
  ⟨arrowBicat, ⟨arrowShapeBicat⟩⟩

/-- In every `M(arrowDatum, ∅)` in `deloopMB`, whatever its bicategory structure, the square of a
composite `f ≫ g` has the value of the product of the squares of `f` and `g` (`nat_comp` through
`compNat` / `wordAppComp`). A composite square that drops or misorders a factor fails this. -/
theorem arrowPres_nat_comp [Bicategory.{w₂, v₂} (arrowPres.Shape deloopMB)]
    (S : arrowPres.ShapeBicategory deloopMB) {a b c : arrowPres.Shape deloopMB}
    (f : a ⟶ b) (g : b ⟶ c) (φ : arrowPres.datum.trunc₁.gen₁) :
    v ((S.homEquiv a c (f ≫ g)).nat φ).hom =
      v ((S.homEquiv a b f).nat φ).hom * v ((S.homEquiv b c g).nat φ).hom :=
  (congrArg (fun e => v e.hom) (S.nat_comp f g φ)).trans
    (Eq.trans (by rfl) (permBool_mul_comm _ _))

/-- Degenerate case: on a datum with no generating 2-cells (a 1-truncation), `π₁` is the
identity on shapes. -/
theorem truncate_oneTruncation {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
    {G : MonoidalGeneratingDatum.{u}} (P : G.oneTruncation.Shape M) : P.truncate = P := by
  obtain ⟨⟨o, h, h₂⟩⟩ := P
  obtain rfl : h₂ = fun ζ => (ζ : PEmpty).elim := funext fun ζ => (ζ : PEmpty).elim
  rfl

/-- `π₁` keeps the values on generating objects and 1-cells. -/
theorem truncate_obj_hom {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
    {G : MonoidalGeneratingDatum.{u}} (P : G.Shape M) :
    P.truncate.obj = P.obj ∧ P.truncate.hom = P.hom :=
  ⟨rfl, rfl⟩

/-- `π₁` is strict on 1-cells: it keeps the components `w₀(x)`. -/
theorem truncate_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
    {G : MonoidalGeneratingDatum.{u}} {P P' : G.Shape M} (w : P.Hom P') (x : G.trunc₁.gen₀) :
    w.truncate.app x = w.app x :=
  rfl

/-- `π₁` is strict on 2-cells: it keeps the components `ζ₀(x)`. -/
theorem truncate_transformation_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {M : MonoidalBicategory B} {G : MonoidalGeneratingDatum.{u}} {P P' : G.Shape M}
    {w w' : P.Hom P'} (θ : MonoidalGeneratingDatum.Shape.Transformation w w')
    (x : G.trunc₁.gen₀) : θ.truncate.app x = θ.app x :=
  rfl

section Truncate

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
  {G : MonoidalGeneratingDatum.{u}}
  [Bicategory.{w₂, v₂} ((⟨G, fun _ _ => False⟩ : MonoidalPresentation).Shape M)]
  [Bicategory.{w₃, v₃} ((⟨G.oneTruncation, fun _ _ => False⟩ : MonoidalPresentation).Shape M)]
  (S : (⟨G, fun _ _ => False⟩ : MonoidalPresentation).ShapeBicategory M)
  (S' : (⟨G.oneTruncation, fun _ _ => False⟩ : MonoidalPresentation).ShapeBicategory M)

/-- The strict homomorphism `π₁ : M(G) → M(G')` is `Shape.truncate` on objects. -/
theorem shapeBicategory_truncate_obj (a : (⟨G, fun _ _ => False⟩ : MonoidalPresentation).Shape M) :
    ((S.truncate S').obj a).toShape = a.toShape.truncate :=
  rfl

/-- `π₁` is `Shape.Hom.truncate` on 1-cells: the 1-cell `π₁ f` is the homomorphism with the
components and squares of `f`. -/
theorem homEquiv_shapeBicategory_truncate_map
    {a b : (⟨G, fun _ _ => False⟩ : MonoidalPresentation).Shape M} (f : a ⟶ b) :
    S'.homEquiv _ _ ((S.truncate S').map f) = (S.homEquiv a b f).truncate :=
  Equiv.apply_symm_apply _ _

/-- `π₁` is `Shape.Transformation.truncate` on 2-cells: the components of `π₁ η` are the
components `θ₀(x)` of `η` (up to the transport along `homEquiv`). -/
theorem hom₂Equiv_shapeBicategory_truncate_map₂
    {a b : (⟨G, fun _ _ => False⟩ : MonoidalPresentation).Shape M} {f g : a ⟶ b} (η : f ⟶ g)
    (x : G.trunc₁.gen₀) :
    (S'.hom₂Equiv _ _ ((S.truncate S').map₂ η)).app x ≍ (S.hom₂Equiv f g η).app x := by
  dsimp only [MonoidalPresentation.ShapeBicategory.truncate, StrictPseudofunctor.mk']
  erw [Equiv.apply_symm_apply (S'.hom₂Equiv _ _)]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end Truncate

section Orientation

open MonoidalGeneratingDatum₁

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (M : MonoidalBicategory B)
  (G : MonoidalGeneratingDatum₁.{u}) {o o' : G.gen₀ → B}
  {m : ∀ f : G.gen₁, evalObj M G o (G.src f) ⟶ evalObj M G o (G.tgt f)}
  {m' : ∀ f : G.gen₁, evalObj M G o' (G.src f) ⟶ evalObj M G o' (G.tgt f)}

/-- The print's extension of squares `w₁(f) : w₀(A) ≫ P'(f) ≅ P(f) ≫ w₀(B)` to all binary
sentences: `ρ ≪≫ λ⁻¹` on `id`, the naturality cells `lNat`, `rNat`, `assocNat` and those of the
inverse transformations on symbols, `pasteNat` on `∘`, `tensorNat` on `⊗`. -/
def printedNat (a : ∀ x, o x ⟶ o' x)
    (w : ∀ f : G.gen₁, wordApp M G a (G.src f) ≫ m' f ≅ m f ≫ wordApp M G a (G.tgt f)) :
    {X Y : FreeMonoidalCategory G.gen₀} → (s : G.BinarySentence X Y) →
      (wordApp M G a X ≫ evalSentence M G o' m' s ≅ evalSentence M G o m s ≫ wordApp M G a Y)
  | _, _, .word (.id _) => ρ_ _ ≪≫ (λ_ _).symm
  | _, _, .word (.sym (.leftUnitor X)) => M.tensorUnit.lNat (wordApp M G a X)
  | _, _, .word (.sym (.rightUnitor X)) => M.tensorUnit.rNat (wordApp M G a X)
  | _, _, .word (.sym (.associator X Y Z)) =>
    M.assocNat (wordApp M G a X) (wordApp M G a Y) (wordApp M G a Z)
  | _, _, .word (.symInv (.leftUnitor X)) =>
    M.tensorUnit.leftUnitor.inv.naturality (wordApp M G a X)
  | _, _, .word (.symInv (.rightUnitor X)) =>
    M.tensorUnit.rightUnitor.inv.naturality (wordApp M G a X)
  | _, _, .word (.symInv (.associator X Y Z)) => M.associator.inv.naturality
      ((wordApp M G a X ×ₘ wordApp M G a Y) ×ₘ wordApp M G a Z)
  | _, _, .word (.gen f) => w f
  | _, _, .comp g f => pasteNat (printedNat a w f) (printedNat a w g)
  | _, _, .tensor f g => M.tensorNat (printedNat a w f) (printedNat a w g)

section PrintedNatEq

variable (a : ∀ x, o x ⟶ o' x)
  (w : ∀ f : G.gen₁, wordApp M G a (G.src f) ≫ m' f ≅ m f ≫ wordApp M G a (G.tgt f))

/-- `printedNat` on `id`. -/
theorem printedNat_id (X : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.id X)) = ρ_ _ ≪≫ (λ_ _).symm :=
  rfl

/-- `printedNat` on `l_X`. -/
theorem printedNat_leftUnitor (X : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.sym (.leftUnitor X))) = M.tensorUnit.lNat (wordApp M G a X) :=
  rfl

/-- `printedNat` on `r_X`. -/
theorem printedNat_rightUnitor (X : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.sym (.rightUnitor X))) = M.tensorUnit.rNat (wordApp M G a X) := by
  cases X <;> rfl

/-- `printedNat` on `a_{X,Y,Z}`. -/
theorem printedNat_associator (X Y Z : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.sym (.associator X Y Z))) =
      M.assocNat (wordApp M G a X) (wordApp M G a Y) (wordApp M G a Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

/-- `printedNat` on `l•_X`. -/
theorem printedNat_leftUnitorInv (X : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.symInv (.leftUnitor X))) =
      M.tensorUnit.leftUnitor.inv.naturality (wordApp M G a X) :=
  rfl

/-- `printedNat` on `r•_X`. -/
theorem printedNat_rightUnitorInv (X : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.symInv (.rightUnitor X))) =
      M.tensorUnit.rightUnitor.inv.naturality (wordApp M G a X) := by
  cases X <;> rfl

/-- `printedNat` on `a•_{X,Y,Z}`. -/
theorem printedNat_associatorInv (X Y Z : FreeMonoidalCategory G.gen₀) :
    printedNat M G a w (.word (.symInv (.associator X Y Z))) =
      M.associator.inv.naturality ((wordApp M G a X ×ₘ wordApp M G a Y) ×ₘ wordApp M G a Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

/-- `printedNat` on generators. -/
theorem printedNat_gen (f : G.gen₁) : printedNat M G a w (.word (.gen f)) = w f :=
  rfl

/-- `printedNat` on `∘`. -/
theorem printedNat_comp {X Y Z : FreeMonoidalCategory G.gen₀} (g : G.BinarySentence Y Z)
    (f : G.BinarySentence X Y) :
    printedNat M G a w (.comp g f) = pasteNat (printedNat M G a w f) (printedNat M G a w g) :=
  rfl

/-- `printedNat` on `⊗`. -/
theorem printedNat_tensor {X Y X' Y' : FreeMonoidalCategory G.gen₀} (f : G.BinarySentence X Y)
    (g : G.BinarySentence X' Y') :
    printedNat M G a w (.tensor f g) = M.tensorNat (printedNat M G a w f) (printedNat M G a w g) :=
  rfl

end PrintedNatEq

variable (a : ∀ x, o x ⟶ o' x)
  (n : ∀ f : G.gen₁, m f ≫ wordApp M G a (G.tgt f) ≅ wordApp M G a (G.src f) ≫ m' f)

/-- Inverting the tensor of two squares is tensoring their inverses. -/
theorem tensorNat_symm {a b a' b' c d c' d' : B} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u')
    (τ : v ≫ y' ≅ y ≫ v') : (M.tensorNat σ τ).symm = M.tensorNat σ.symm τ.symm := by
  ext
  simp only [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator, Iso.symm_hom,
    Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc]
  rfl

/-- Dictionary, `id`: the print's `w(id_X)` is `ρ ≪≫ λ⁻¹`. -/
theorem sentenceNat_symm_id (X : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.id X))).symm = ρ_ _ ≪≫ (λ_ _).symm :=
  rfl

/-- Dictionary, `l_X`: the print's `w(l_X)` is the naturality cell `lNat`, un-inverted. -/
theorem sentenceNat_symm_leftUnitor (X : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.sym (.leftUnitor X)))).symm =
      M.tensorUnit.lNat (wordApp M G a X) :=
  rfl

/-- Dictionary, `r_X`: the print's `w(r_X)` is the naturality cell `rNat`, un-inverted. -/
theorem sentenceNat_symm_rightUnitor (X : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.sym (.rightUnitor X)))).symm =
      M.tensorUnit.rNat (wordApp M G a X) := by
  cases X <;> rfl

/-- Dictionary, `a_{X,Y,Z}`: the print's `w(a)` is the naturality cell `assocNat`, un-inverted. -/
theorem sentenceNat_symm_associator (X Y Z : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.sym (.associator X Y Z)))).symm =
      M.assocNat (wordApp M G a X) (wordApp M G a Y) (wordApp M G a Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

/-- Dictionary, `l•_X`: the naturality cell of the inverse transformation, un-inverted. -/
theorem sentenceNat_symm_leftUnitorInv (X : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.symInv (.leftUnitor X)))).symm =
      M.tensorUnit.leftUnitor.inv.naturality (wordApp M G a X) :=
  rfl

/-- Dictionary, `r•_X`: the naturality cell of the inverse transformation, un-inverted. -/
theorem sentenceNat_symm_rightUnitorInv (X : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.symInv (.rightUnitor X)))).symm =
      M.tensorUnit.rightUnitor.inv.naturality (wordApp M G a X) := by
  cases X <;> rfl

/-- Dictionary, `a•_{X,Y,Z}`: the naturality cell of the inverse transformation, un-inverted. -/
theorem sentenceNat_symm_associatorInv (X Y Z : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.symInv (.associator X Y Z)))).symm =
      M.associator.inv.naturality ((wordApp M G a X ×ₘ wordApp M G a Y) ×ₘ wordApp M G a Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

/-- Dictionary, generators: the print's `w₁(f)` is `(n f).inv`. -/
theorem sentenceNat_symm_gen (f : G.gen₁) :
    (sentenceNat M G a n (.word (.gen f))).symm = (n f).symm :=
  rfl

/-- Dictionary, `∘`: the print's `w(g ∘ f)` is the pasting of the print's `w(f)` and `w(g)`. -/
theorem sentenceNat_symm_comp {X Y Z : FreeMonoidalCategory G.gen₀} (g : G.BinarySentence Y Z)
    (f : G.BinarySentence X Y) :
    (sentenceNat M G a n (.comp g f)).symm =
      pasteNat (sentenceNat M G a n f).symm (sentenceNat M G a n g).symm :=
  rfl

/-- Dictionary, `⊗`: the print's `w(f ⊗ g)` is the tensor of the print's `w(f)` and `w(g)`. -/
theorem sentenceNat_symm_tensor {X Y X' Y' : FreeMonoidalCategory G.gen₀}
    (f : G.BinarySentence X Y) (g : G.BinarySentence X' Y') :
    (sentenceNat M G a n (.tensor f g)).symm =
      M.tensorNat (sentenceNat M G a n f).symm (sentenceNat M G a n g).symm :=
  tensorNat_symm M _ _

/-- Inverting commutes with extending: the inverse of `sentenceNat` is the print's extension
`printedNat` of the inverted squares. -/
theorem sentenceNat_symm {X Y : FreeMonoidalCategory G.gen₀} (s : G.BinarySentence X Y) :
    (sentenceNat M G a n s).symm = printedNat M G a (fun f => (n f).symm) s := by
  induction s with
  | word f =>
    cases f with
    | id X => rw [sentenceNat_symm_id, printedNat_id]
    | sym x =>
      cases x with
      | leftUnitor X => rw [sentenceNat_symm_leftUnitor, printedNat_leftUnitor]
      | rightUnitor X => rw [sentenceNat_symm_rightUnitor, printedNat_rightUnitor]
      | associator X Y Z => rw [sentenceNat_symm_associator, printedNat_associator]
    | symInv x =>
      cases x with
      | leftUnitor X => rw [sentenceNat_symm_leftUnitorInv, printedNat_leftUnitorInv]
      | rightUnitor X => rw [sentenceNat_symm_rightUnitorInv, printedNat_rightUnitorInv]
      | associator X Y Z => rw [sentenceNat_symm_associatorInv, printedNat_associatorInv]
    | gen f => rw [sentenceNat_symm_gen, printedNat_gen]
  | comp g f ihg ihf => rw [sentenceNat_symm_comp, printedNat_comp, ihf, ihg]
  | tensor f g ihf ihg => rw [sentenceNat_symm_tensor, printedNat_tensor, ihf, ihg]

/-- Conversely, the inverse of the print's extension is `sentenceNat` of the inverted squares. -/
theorem printedNat_symm
    (w : ∀ f : G.gen₁, wordApp M G a (G.src f) ≫ m' f ≅ m f ≫ wordApp M G a (G.tgt f))
    {X Y : FreeMonoidalCategory G.gen₀} (s : G.BinarySentence X Y) :
    (printedNat M G a w s).symm = sentenceNat M G a (fun f => (w f).symm) s := by
  rw [← Iso.symm_symm_eq (sentenceNat M G a (fun f => (w f).symm) s), sentenceNat_symm]
  rfl

/-- The transformation axiom `naturality_id` (Mathlib's `StrongTrans` form, the homomorphisms
being strict): the square of `id_X` is `λ ≫ ρ⁻¹`. -/
theorem sentenceNat_naturality_id (X : FreeMonoidalCategory G.gen₀) :
    (sentenceNat M G a n (.word (.id X))).hom =
      (λ_ (wordApp M G a X)).hom ≫ (ρ_ (wordApp M G a X)).inv :=
  rfl

/-- The transformation axiom `naturality_comp` (Mathlib's `StrongTrans` form, the homomorphisms
being strict): the square of `g ∘ f` is the pasting of the squares of `f` and `g`. -/
theorem sentenceNat_naturality_comp {X Y Z : FreeMonoidalCategory G.gen₀}
    (g : G.BinarySentence Y Z) (f : G.BinarySentence X Y) :
    (sentenceNat M G a n (.comp g f)).hom =
      (α_ (evalSentence M G o m f) (evalSentence M G o m g) (wordApp M G a Z)).hom ≫
        evalSentence M G o m f ◁ (sentenceNat M G a n g).hom ≫
        (α_ (evalSentence M G o m f) (wordApp M G a Y) (evalSentence M G o' m' g)).inv ≫
        (sentenceNat M G a n f).hom ▷ evalSentence M G o' m' g ≫
        (α_ (wordApp M G a X) (evalSentence M G o' m' f) (evalSentence M G o' m' g)).hom := by
  rw [← Iso.symm_inv, sentenceNat_symm_comp]
  simp only [pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]
  rfl

/-- Uniqueness of the family: a family of squares on all binary sentences that agrees with `n` on
generators and obeys the recursion of `sentenceNat` (unitors and associator on symbols, pasting
on `∘`, tensoring on `⊗`) is `sentenceNat`. -/
theorem sentenceNat_unique
    (F : ∀ {X Y : FreeMonoidalCategory G.gen₀} (s : G.BinarySentence X Y),
      evalSentence M G o m s ≫ wordApp M G a Y ≅ wordApp M G a X ≫ evalSentence M G o' m' s)
    (hid : ∀ X, F (.word (.id X)) = λ_ _ ≪≫ (ρ_ _).symm)
    (hl : ∀ X, F (.word (.sym (.leftUnitor X))) = (M.tensorUnit.lNat (wordApp M G a X)).symm)
    (hr : ∀ X, F (.word (.sym (.rightUnitor X))) = (M.tensorUnit.rNat (wordApp M G a X)).symm)
    (ha : ∀ X Y Z, F (.word (.sym (.associator X Y Z))) =
      (M.assocNat (wordApp M G a X) (wordApp M G a Y) (wordApp M G a Z)).symm)
    (hli : ∀ X, F (.word (.symInv (.leftUnitor X))) =
      (M.tensorUnit.leftUnitor.inv.naturality (wordApp M G a X)).symm)
    (hri : ∀ X, F (.word (.symInv (.rightUnitor X))) =
      (M.tensorUnit.rightUnitor.inv.naturality (wordApp M G a X)).symm)
    (hai : ∀ X Y Z, F (.word (.symInv (.associator X Y Z))) = (M.associator.inv.naturality
      ((wordApp M G a X ×ₘ wordApp M G a Y) ×ₘ wordApp M G a Z)).symm)
    (hgen : ∀ f, F (.word (.gen f)) = n f)
    (hcomp : ∀ {X Y Z : FreeMonoidalCategory G.gen₀} (g : G.BinarySentence Y Z)
      (f : G.BinarySentence X Y), F (.comp g f) = (pasteNat (F f).symm (F g).symm).symm)
    (htensor : ∀ {X Y X' Y' : FreeMonoidalCategory G.gen₀} (f : G.BinarySentence X Y)
      (g : G.BinarySentence X' Y'), F (.tensor f g) = M.tensorNat (F f) (F g))
    {X Y : FreeMonoidalCategory G.gen₀} (s : G.BinarySentence X Y) :
    F s = sentenceNat M G a n s := by
  induction s with
  | word f =>
    cases f with
    | id => exact hid _
    | sym x =>
      cases x with
      | leftUnitor => exact hl _
      | rightUnitor =>
        rename_i X
        rw [hr]
        cases X <;> rfl
      | associator =>
        rename_i X Y Z
        rw [ha]
        cases X <;> cases Y <;> cases Z <;> rfl
    | symInv x =>
      cases x with
      | leftUnitor => exact hli _
      | rightUnitor =>
        rename_i X
        rw [hri]
        cases X <;> rfl
      | associator =>
        rename_i X Y Z
        rw [hai]
        cases X <;> cases Y <;> cases Z <;> rfl
    | gen => exact hgen _
  | comp g f ihg ihf =>
    rw [hcomp, ihf, ihg]
    rfl
  | tensor f g ihf ihg =>
    rw [htensor, ihf, ihg]
    rfl

end Orientation

section PrintedHom

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (M : MonoidalBicategory B)
  {G : MonoidalGeneratingDatum.{u}}

/-- A homomorphism of G-shapes in the print's orientation: components `w₀(x)`, squares
`w₁(f) : w₀(A) ≫ P'(f) ≅ P(f) ≫ w₀(B)`, and naturality
`w(f₁) ≫ (P(ζ) ▷ w(B)) = (w(A) ◁ P'(ζ)) ≫ w(f₂)` for the print's extension `printedNat`. -/
structure PrintedHom (P P' : G.Shape M) where
  /-- The components `w₀(x)` on generating objects. -/
  app (x : G.trunc₁.gen₀) : P.obj x ⟶ P'.obj x
  /-- The squares `w₁(f)` on generating 1-cells, in the print's direction. -/
  cell (f : G.trunc₁.gen₁) : G.trunc₁.wordApp M app (G.trunc₁.src f) ≫ P'.hom f ≅
    P.hom f ≫ G.trunc₁.wordApp M app (G.trunc₁.tgt f)
  /-- Naturality in the generating 2-cells, as drawn. -/
  naturality (ζ : G.gen₂) {X Y : FreeMonoidalCategory G.trunc₁.gen₀}
    {f g : G.trunc₁.BinarySentence X Y} (hs : G.src₂ ζ = ⟨X, Y, f⟩) (ht : G.tgt₂ ζ = ⟨X, Y, g⟩) :
    (printedNat M G.trunc₁ app cell f).hom ≫ P.cell ζ hs ht ▷ G.trunc₁.wordApp M app Y =
      G.trunc₁.wordApp M app X ◁ P'.cell ζ hs ht ≫ (printedNat M G.trunc₁ app cell g).hom

variable {M}

/-- The dictionary: a homomorphism of G-shapes is a homomorphism in the print's orientation, by
`nat ↦ nat.symm`. -/
def homEquivPrinted {P P' : G.Shape M} : P.Hom P' ≃ PrintedHom M P P' where
  toFun w :=
    { app := w.app
      cell f := (w.nat f).symm
      naturality := by
        intro ζ X Y f g hs ht
        rw [← sentenceNat_symm, ← sentenceNat_symm, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq,
          ← Category.assoc, ← w.naturality₂ ζ hs ht, Category.assoc, Iso.hom_inv_id,
          Category.comp_id] }
  invFun v :=
    { app := v.app
      nat f := (v.cell f).symm
      naturality₂ := by
        intro ζ X Y f g hs ht
        rw [← printedNat_symm, ← printedNat_symm, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,
          ← Category.assoc, v.naturality ζ hs ht, Category.assoc, Iso.hom_inv_id,
          Category.comp_id] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `sentenceNat` commutes with the dictionary's inversion: the print's extended squares of
`homEquivPrinted w` are the inverses of the extended squares `sentenceNat` of `w`. -/
theorem printedNat_homEquivPrinted {P P' : G.Shape M} (w : P.Hom P')
    {X Y : FreeMonoidalCategory G.trunc₁.gen₀} (s : G.trunc₁.BinarySentence X Y) :
    printedNat M G.trunc₁ (homEquivPrinted w).app (homEquivPrinted w).cell s =
      (MonoidalGeneratingDatum₁.sentenceNat M G.trunc₁ w.app w.nat s).symm :=
  (sentenceNat_symm M G.trunc₁ w.app w.nat s).symm

end PrintedHom

end CategoryTheory.Bicategory.ShapeSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open CategoryTheory.Bicategory.ShapeSanity

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Shape

/-- The generating objects `L`, `R` of a dual pair. -/
inductive DualObj : Type
  | L
  | R

/-- The generating 1-cells of a dual pair: evaluation `e : L ⊗ R → I` and coevaluation
`c : I → R ⊗ L`. -/
inductive DualHom : Type
  | ev
  | coev

/-- The binary word `L`. -/
abbrev wL : FreeMonoidalCategory DualObj := .of .L

/-- The binary word `R`. -/
abbrev wR : FreeMonoidalCategory DualObj := .of .R

/-- The source of a generating 1-cell: `s(e) = L ⊗ R`, `s(c) = I`. -/
def dualSrc : DualHom → FreeMonoidalCategory DualObj
  | .ev => .tensor wL wR
  | .coev => .unit

/-- The target of a generating 1-cell: `t(e) = I`, `t(c) = R ⊗ L`. -/
def dualTgt : DualHom → FreeMonoidalCategory DualObj
  | .ev => .unit
  | .coev => .tensor wR wL

/-- The 1-truncated generating datum `(G₀, G₁)` of a dual pair: `G₀ = {L, R}`, `G₁ = {e, c}`. -/
def dualTrunc : MonoidalGeneratingDatum₁.{0} where
  gen₀ := DualObj
  gen₁ := DualHom
  src := dualSrc
  tgt := dualTgt

/-- The identity sentence `id_L`. -/
def idL : dualTrunc.BinarySentence wL wL := .word (.id _)

/-- The identity sentence `id_R`. -/
def idR : dualTrunc.BinarySentence wR wR := .word (.id _)

/-- The one-letter sentence `e : L ⊗ R → I`. -/
def evS : dualTrunc.BinarySentence (.tensor wL wR) .unit :=
  .word (MonoidalGeneratingDatum₁.BinaryWord.gen (G := dualTrunc) DualHom.ev)

/-- The one-letter sentence `c : I → R ⊗ L`. -/
def coevS : dualTrunc.BinarySentence .unit (.tensor wR wL) :=
  .word (MonoidalGeneratingDatum₁.BinaryWord.gen (G := dualTrunc) DualHom.coev)

/-- The source of the cusp `α` (Def. 2.3): `l_L ∘ (e ⊗ id_L) ∘ a•_{L,R,L} ∘ (id_L ⊗ c) ∘ r•_L`,
a binary sentence `L → L` in the symbols of Table 3. -/
def zigzagL : dualTrunc.BinarySentence wL wL :=
  .comp (.word (.sym (.leftUnitor wL)))
    (.comp (.tensor evS idL)
      (.comp (.word (.symInv (.associator wL wR wL)))
        (.comp (.tensor idL coevS) (.word (.symInv (.rightUnitor wL))))))

/-- The source of the cusp `β` (Def. 2.3): `r_R ∘ (id_R ⊗ e) ∘ a_{R,L,R} ∘ (c ⊗ id_R) ∘ l•_R`,
a binary sentence `R → R`. -/
def zigzagR : dualTrunc.BinarySentence wR wR :=
  .comp (.word (.sym (.rightUnitor wR)))
    (.comp (.tensor idR evS)
      (.comp (.word (.sym (.associator wR wL wR)))
        (.comp (.tensor coevS idR) (.word (.symInv (.leftUnitor wR))))))

/-- The generating 2-cells of a dual pair: the cusps `α`, `β` and their formal inverses. -/
inductive DualCell : Type
  | cuspL
  | cuspR
  | cuspLInv
  | cuspRInv

/-- The binary sentences `BS(G₁)` of the dual-pair datum, with their endpoints. -/
abbrev DualSentence : Type := Σ X Y : FreeMonoidalCategory DualObj, dualTrunc.BinarySentence X Y

/-- The source of a generating 2-cell: `s(α) = zigzag_L`, `s(β) = zigzag_R`, `s(α⁻¹) = id_L`,
`s(β⁻¹) = id_R`. -/
def dualSrc₂ : DualCell → DualSentence
  | .cuspL => ⟨wL, wL, zigzagL⟩
  | .cuspR => ⟨wR, wR, zigzagR⟩
  | .cuspLInv => ⟨wL, wL, idL⟩
  | .cuspRInv => ⟨wR, wR, idR⟩

/-- The target of a generating 2-cell: `t(α) = id_L`, `t(β) = id_R`, `t(α⁻¹) = zigzag_L`,
`t(β⁻¹) = zigzag_R`. -/
def dualTgt₂ : DualCell → DualSentence
  | .cuspL => ⟨wL, wL, idL⟩
  | .cuspR => ⟨wR, wR, idR⟩
  | .cuspLInv => ⟨wL, wL, zigzagL⟩
  | .cuspRInv => ⟨wR, wR, zigzagR⟩

/-- The free generating datum `G_d` of a dual pair: `G₀ = {L, R}`, `G₁ = {e, c}`,
`G₂ = {α, β, α⁻¹, β⁻¹}` (Pstrągowski, Def. 2.9). -/
def Gd : MonoidalGeneratingDatum.{0} where
  trunc₁ := dualTrunc
  gen₂ := DualCell
  src₂ := dualSrc₂
  tgt₂ := dualTgt₂
  src_src₂ ζ := by cases ζ <;> rfl
  tgt_src₂ ζ := by cases ζ <;> rfl

/-- The one-letter binary sentence in `G₂` of a generating 2-cell `ζ : s(ζ) ⇒ t(ζ)`. -/
def genS (ζ : DualCell) : Gd.BinarySentence (Gd.src₂ ζ) (Gd.tgt₂ ζ) :=
  .single (.word (MonoidalGeneratingDatum.BinaryWord.gen (G := Gd) ζ))

/-- The identity 2-cell sentence `id_f` of a 1-cell sentence `f`. -/
def idTwo {X Y : FreeMonoidalCategory DualObj} (f : dualTrunc.BinarySentence X Y) :
    Gd.BinarySentence ⟨X, Y, f⟩ ⟨X, Y, f⟩ :=
  .single (.word (.sym (MonoidalGeneratingDatum₁.ConstraintSymbol.id (G := dualTrunc) f)))

/-- The class of relations `R_d` on the 2-cells of `F(G_d)`: `α⁻¹ ∘ α ~ id`, `α ∘ α⁻¹ ~ id`,
`β⁻¹ ∘ β ~ id`, `β ∘ β⁻¹ ~ id`, i.e. the relations making the cusp 2-cells `α` and `β`
invertible with the stated inverses (Pstrągowski, Def. 2.9). -/
inductive DualRel : {s t : DualSentence} → Gd.FreeTwoCell s t → Gd.FreeTwoCell s t → Prop
  | cuspL_inv : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspLInv).vcomp (genS DualCell.cuspL)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagL))
  | inv_cuspL : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspL).vcomp (genS DualCell.cuspLInv)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo idL))
  | cuspR_inv : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspRInv).vcomp (genS DualCell.cuspR)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagR))
  | inv_cuspR : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspR).vcomp (genS DualCell.cuspRInv)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo idR))

/-- The presentation `(G_d, R_d)`: `F(G_d, R_d) = F(G_d)/R_d` is the free monoidal bicategory on
a dual pair `F_d` (Pstrągowski, Def. 2.9). -/
def dualPresentation : MonoidalPresentation.{0} where
  datum := Gd
  rel x y := DualRel x y

/-- The 2-cell of the Σ-category of hom-categories of `B²(ℤ/2)` with value `p : Perm Bool`,
between the one 1-cell `⋆`. -/
def cell (p : Equiv.Perm Bool) :=
  sigmaCellMk (a := pt) (b := pt) (f := SingleObj.star _) (g := SingleObj.star _) p

/-- `swap * swap = 1` in `Perm Bool`. -/
theorem sw_mul_sw : sw * sw = 1 := by decide

/-- The `G_d`-shape with values in `B²(ℤ/2)`: `L, R ↦ pt`, `e, c ↦ ⋆`, `α, α⁻¹ ↦ swap`,
`β, β⁻¹ ↦ 1`. It is a dual pair in `B²(ℤ/2)` (Pstrągowski, Def. 2.10): it satisfies `R_d`
(`dualRel_eval`), and it records a non-identity value on `α` (`cell_dualPairShape_cuspL`).
Catalogue: qt-def-g-shape-with-values-in-m. -/
def dualPairShape : Gd.Shape deloopMB where
  obj _ := pt
  hom _ := SingleObj.star _
  hom₂ ζ := match ζ with
    | DualCell.cuspL => cell sw
    | DualCell.cuspR => cell 1
    | DualCell.cuspLInv => cell sw
    | DualCell.cuspRInv => cell 1

/-- The shape `dualPairShape` has the non-identity value `swap` on the cusp `α`. -/
theorem cell_dualPairShape_cuspL : v (dualPairShape.cell DualCell.cuspL rfl rfl) = sw := rfl

/-- The shape `dualPairShape` satisfies the relations `R_d`: the values of `α⁻¹ ∘ α` and `id` agree
(`swap ∘ swap = 1`), and so on. -/
theorem dualRel_eval {s t : DualSentence} (x y : Gd.FreeTwoCell s t) (h : DualRel x y) :
    dualPairShape.toInterpretation.evalFree x = dualPairShape.toInterpretation.evalFree y := by
  cases h with
  | cuspL_inv => exact congrArg cell sw_mul_sw
  | inv_cuspL => exact congrArg cell sw_mul_sw
  | cuspR_inv => exact congrArg cell (one_mul (1 : Equiv.Perm Bool))
  | inv_cuspR => exact congrArg cell (one_mul (1 : Equiv.Perm Bool))

/-- The dual pair `dualPairShape` as a `(G_d, R_d)`-shape with values in `B²(ℤ/2)`: an object of
`DualPair(B²(ℤ/2)) = M(G_d, R_d)` (Pstrągowski, Def. 2.10).
Catalogue: qt-def-g-r-shape. -/
def dualPairPresShape : dualPresentation.Shape deloopMB where
  toShape := dualPairShape
  map_rel := by
    intro s t p q h
    exact dualRel_eval _ _ h

/-- The underlying `G_d`-shape of `dualPairPresShape` is `dualPairShape`. -/
theorem dualPairPresShape_toShape : dualPairPresShape.toShape = dualPairShape := rfl

/-- The morphism of dual pairs `(s, t, γ, δ) = (⋆, ⋆, swap, swap) : dualPairShape ⟶ dualPairShape`:
components `⋆` on `L`, `R`, the non-identity squares `swap` on `e` and `c`. Compatibility with the
cusps `α`, `β` holds because the pasted square of each zigzag is `γ · δ = swap · swap = 1`, the
square of the identity sentence.
Catalogue: qt-def-homomorphism-of-g-shapes-semi-strict-transformation. -/
def dualPairHomSwap : dualPairShape.Hom dualPairShape where
  app _ := SingleObj.star _
  nat _ := permIso sw
  naturality₂ := by
    intro ζ X Y f g hs ht
    cases ζ <;> cases hs <;> cases ht <;> change (_ : Equiv.Perm Bool) = _ <;> decide

/-- The morphism of dual pairs `(⋆, ⋆, 1, 1) : dualPairShape ⟶ dualPairShape` with identity
squares. -/
def dualPairHomOne : dualPairShape.Hom dualPairShape where
  app _ := SingleObj.star _
  nat _ := permIso 1
  naturality₂ := by
    intro ζ X Y f g hs ht
    cases ζ <;> cases hs <;> cases ht <;> change (_ : Equiv.Perm Bool) = _ <;> decide

/-- The square of `dualPairHomSwap` on the evaluation `e` has value `swap`. -/
theorem v_dualPairHomSwap_nat_ev : v (dualPairHomSwap.nat DualHom.ev).hom = sw := rfl

/-- The two morphisms of dual pairs differ (in their squares). -/
theorem dualPairHomSwap_ne_dualPairHomOne : dualPairHomSwap ≠ dualPairHomOne := by
  intro h
  have h' : sw = (1 : Equiv.Perm Bool) :=
    congrArg (fun w : dualPairShape.Hom dualPairShape => v (w.nat DualHom.ev).hom) h
  exact absurd h' (by decide)

/-- The 2-cell `Γ : (⋆, ⋆, swap, swap) ⟶ (⋆, ⋆, 1, 1)` of dual pairs with components
`Γ_L = swap`, `Γ_R = 1`: naturality on `e : L ⊗ R → I` reads `Γ_L · Γ_R = γ' · γ⁻¹ = swap` and
on `c : I → R ⊗ L` reads `Γ_R · Γ_L = δ · δ'⁻¹ = swap`.
Catalogue: qt-def-transformation-of-homomorphisms-of-g-shapes. -/
def dualPairTrans :
    MonoidalGeneratingDatum.Shape.Transformation dualPairHomSwap dualPairHomOne where
  app x := match x with
    | DualObj.L => show Equiv.Perm Bool from sw
    | DualObj.R => show Equiv.Perm Bool from 1
  naturality := by
    intro f
    cases f <;> change (_ : Equiv.Perm Bool) = _ <;> decide

/-- The component of `dualPairTrans` on `L` is `swap`, a non-identity 2-cell. -/
theorem v_dualPairTrans_app_L : v (dualPairTrans.app DualObj.L) = sw := rfl

/-- A 2-cell `dualPairHomSwap ⟶ dualPairHomOne` must have `Γ_L · Γ_R = swap`: the components are
not both identities. -/
theorem transformation_app_mul {θ : MonoidalGeneratingDatum.Shape.Transformation dualPairHomSwap
    dualPairHomOne} : v (θ.app DualObj.L) * v (θ.app DualObj.R) = sw := by
  have h := θ.naturality DualHom.ev
  change (1 : Equiv.Perm Bool) * 1 = v (θ.app DualObj.L) * v (θ.app DualObj.R) * sw at h
  have h₂ : (v (θ.app DualObj.L) * v (θ.app DualObj.R) * sw) * sw = 1 * 1 * sw := by rw [h]
  rw [mul_assoc, sw_mul_sw, mul_one, one_mul, one_mul] at h₂
  exact h₂

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Shape
