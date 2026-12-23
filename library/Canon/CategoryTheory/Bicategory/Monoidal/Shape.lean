import Canon.CategoryTheory.Bicategory.Monoidal.Free

universe w₃ v₃ w₂ v₂ w₁ v₁ u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

local notation "BW" => FreeMonoidalCategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

namespace MonoidalGeneratingDatum₁

variable (M : MonoidalBicategory B) (G : MonoidalGeneratingDatum₁.{u}) {o o' : G.gen₀ → B}

/-- The components `w₀(X) : P(X) ⟶ P'(X)` of a homomorphism of shapes on binary words, extended
from generating objects by `w₀(I) = 𝟙_I` and `w₀(X ⊗ Y) = w₀(X) ⊗ w₀(Y)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.12.
Catalogue: qt-def-homomorphism-of-g-shapes-semi-strict-transformation. -/
def wordApp (a : ∀ x, o x ⟶ o' x) : (X : BW G.gen₀) → evalObj M G o X ⟶ evalObj M G o' X
  | .of x => a x
  | .unit => 𝟙 _
  | .tensor X Y => M.tensorHom (wordApp a X) (wordApp a Y)

/-- The components `ζ₀(X) : w₀(X) ⟶ v₀(X)` of a transformation of homomorphisms on binary words,
extended trivially: `ζ₀(I) = 𝟙`, `ζ₀(X ⊗ Y) = ζ₀(X) ⊗ ζ₀(Y)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.13.
Catalogue: qt-def-transformation-of-homomorphisms-of-g-shapes. -/
def wordApp₂ {a b : ∀ x, o x ⟶ o' x} (c : ∀ x, a x ⟶ b x) :
    (X : BW G.gen₀) → wordApp M G a X ⟶ wordApp M G b X
  | .of x => c x
  | .unit => 𝟙 _
  | .tensor X Y => M.tensor.map₂ (wordApp₂ c X ×ₘ wordApp₂ c Y)

variable {m : ∀ f : G.gen₁, evalObj M G o (G.src f) ⟶ evalObj M G o (G.tgt f)}
  {m' : ∀ f : G.gen₁, evalObj M G o' (G.src f) ⟶ evalObj M G o' (G.tgt f)}

/-- The unique extension of the squares `w₁(f)` on generating 1-cells to all binary sentences
making them the constraint cells of a transformation: `λ ≪≫ ρ⁻¹` on `id`, the naturality cells
of `l`, `r`, `a` and of their adjoint inverses on symbols, pasting on `∘`, tensoring on `⊗`.
Orientation: Mathlib's `StrongTrans` one, against the print's drawn arrow: the print's cell
`w(s) : w₀(X) ≫ P'(s) ⟶ P(s) ≫ w₀(Y)` is `(sentenceNat a n s).inv`, and its `w₁(f)` is
`(n f).inv`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.12.
Catalogue: qt-def-homomorphism-of-g-shapes-semi-strict-transformation. -/
def sentenceNat (a : ∀ x, o x ⟶ o' x)
    (n : ∀ f : G.gen₁, m f ≫ wordApp M G a (G.tgt f) ≅ wordApp M G a (G.src f) ≫ m' f) :
    {X Y : BW G.gen₀} → (s : G.BinarySentence X Y) →
      (evalSentence M G o m s ≫ wordApp M G a Y ≅ wordApp M G a X ≫ evalSentence M G o' m' s)
  | _, _, .word (.id _) => λ_ _ ≪≫ (ρ_ _).symm
  | _, _, .word (.sym (.leftUnitor X)) => (M.tensorUnit.lNat (wordApp M G a X)).symm
  | _, _, .word (.sym (.rightUnitor X)) => (M.tensorUnit.rNat (wordApp M G a X)).symm
  | _, _, .word (.sym (.associator X Y Z)) =>
    (M.assocNat (wordApp M G a X) (wordApp M G a Y) (wordApp M G a Z)).symm
  | _, _, .word (.symInv (.leftUnitor X)) =>
    (M.tensorUnit.leftUnitor.inv.naturality (wordApp M G a X)).symm
  | _, _, .word (.symInv (.rightUnitor X)) =>
    (M.tensorUnit.rightUnitor.inv.naturality (wordApp M G a X)).symm
  | _, _, .word (.symInv (.associator X Y Z)) => (M.associator.inv.naturality
      ((wordApp M G a X ×ₘ wordApp M G a Y) ×ₘ wordApp M G a Z)).symm
  | _, _, .word (.gen f) => n f
  | _, _, .comp g f => (pasteNat (sentenceNat a n f).symm (sentenceNat a n g).symm).symm
  | _, _, .tensor f g => M.tensorNat (sentenceNat a n f) (sentenceNat a n g)

variable {o'' : G.gen₀ → B}

/-- The comparison `(w ≫ v)₀(X) ≅ w₀(X) ≫ v₀(X)` on binary words for componentwise composite
components: the identity on generators, `λ⁻¹` on `I`, and on `X ⊗ Y` the tensor of the
comparisons followed by `M.tensor.mapComp` (the inverse tensorator).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.14.
Catalogue: qt-def-bicategory-m-g-r-of-g-r-shapes-with-values-in-m. -/
def wordAppComp (a : ∀ x, o x ⟶ o' x) (b : ∀ x, o' x ⟶ o'' x) :
    (X : BW G.gen₀) → (wordApp M G (fun x => a x ≫ b x) X ≅ wordApp M G a X ≫ wordApp M G b X)
  | .of _ => Iso.refl _
  | .unit => (λ_ _).symm
  | .tensor X Y => M.tensorHomIso (wordAppComp a b X) (wordAppComp a b Y) ≪≫
    M.tensor.mapComp (wordApp M G a X ×ₘ wordApp M G a Y) (wordApp M G b X ×ₘ wordApp M G b Y)

/-- The squares `(w ≫ v)₁(f)` of the composite of two homomorphisms on a generating 1-cell `f`:
the pasting of `w₁(f)` and `v₁(f)`, conjugated by the comparison `wordAppComp`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.14.
Catalogue: qt-def-bicategory-m-g-r-of-g-r-shapes-with-values-in-m. -/
def compNat {m'' : ∀ f : G.gen₁, evalObj M G o'' (G.src f) ⟶ evalObj M G o'' (G.tgt f)}
    (a : ∀ x, o x ⟶ o' x) (b : ∀ x, o' x ⟶ o'' x)
    (n : ∀ f : G.gen₁, m f ≫ wordApp M G a (G.tgt f) ≅ wordApp M G a (G.src f) ≫ m' f)
    (n' : ∀ f : G.gen₁, m' f ≫ wordApp M G b (G.tgt f) ≅ wordApp M G b (G.src f) ≫ m'' f)
    (f : G.gen₁) :
    m f ≫ wordApp M G (fun x => a x ≫ b x) (G.tgt f) ≅
      wordApp M G (fun x => a x ≫ b x) (G.src f) ≫ m'' f :=
  whiskerLeftIso _ (wordAppComp M G a b _) ≪≫ pasteNat (n f) (n' f) ≪≫
    whiskerRightIso (wordAppComp M G a b _).symm _

/-- The comparison `(𝟙)₀(X) ≅ 𝟙` on binary words for identity components: the identity on
generators and on `I`, and on `X ⊗ Y` the tensor of the comparisons followed by `tensorIdIso`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.14.
Catalogue: qt-def-bicategory-m-g-r-of-g-r-shapes-with-values-in-m. -/
def wordAppId (o : G.gen₀ → B) :
    (X : BW G.gen₀) → (wordApp M G (fun x => 𝟙 (o x)) X ≅ 𝟙 (evalObj M G o X))
  | .of _ => Iso.refl _
  | .unit => Iso.refl _
  | .tensor X Y => M.tensorHomIso (wordAppId o X) (wordAppId o Y) ≪≫
    M.tensorIdIso (evalObj M G o X) (evalObj M G o Y)

/-- The squares `𝟙₁(f)` of the identity homomorphism on a generating 1-cell `f`: the identity
square `idNat` (`ρ ≪≫ λ⁻¹`), conjugated by the comparison `wordAppId`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.14.
Catalogue: qt-def-bicategory-m-g-r-of-g-r-shapes-with-values-in-m. -/
def identityNat (m : ∀ f : G.gen₁, evalObj M G o (G.src f) ⟶ evalObj M G o (G.tgt f))
    (f : G.gen₁) :
    m f ≫ wordApp M G (fun x => 𝟙 (o x)) (G.tgt f) ≅
      wordApp M G (fun x => 𝟙 (o x)) (G.src f) ≫ m f :=
  whiskerLeftIso _ (wordAppId M G o _) ≪≫ idNat (m f) ≪≫
    whiskerRightIso (wordAppId M G o _).symm _

end MonoidalGeneratingDatum₁

namespace MonoidalGeneratingDatum

variable (M : MonoidalBicategory B) (G : MonoidalGeneratingDatum.{u})

/-- A G-shape with values in `M`: maps `P₀ : G₀ → M₀`, `P₁ : G₁ → M₁`, `P₂ : G₂ → M₂` satisfying
globularity after extending `P₀`, `P₁` to binary words and sentences using the structure of `M`
(an interpretation of `G`; its associated strict homomorphism `F(G) → M` is `evalFree`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.10.
Catalogue: qt-def-g-shape-with-values-in-m. -/
structure Shape extends Interpretation M G

variable {M G}

/-- The 2-cell `P₂(ζ) : P(f) ⟶ P(g)` of `M`, read off a presentation `s(ζ) = f`, `t(ζ) = g` of
the boundary of the generating 2-cell `ζ` by binary sentences `f g : X → Y`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.10.
Catalogue: qt-def-g-shape-with-values-in-m. -/
def Shape.cell (P : G.Shape M) (ζ : G.gen₂) {X Y : BW G.trunc₁.gen₀}
    {f g : G.trunc₁.BinarySentence X Y} (hs : G.src₂ ζ = ⟨X, Y, f⟩) (ht : G.tgt₂ ζ = ⟨X, Y, g⟩) :
    G.trunc₁.evalSentence M P.obj P.hom f ⟶ G.trunc₁.evalSentence M P.obj P.hom g :=
  sigmaCellVal (eqToHom (congrArg (G.trunc₁.evalCell M P.obj P.hom) hs.symm) ≫ P.hom₂ ζ ≫
    eqToHom (congrArg (G.trunc₁.evalCell M P.obj P.hom) ht))

/-- A homomorphism `w : P → P'` of G-shapes (semi-strict transformation): 1-cells
`w₀(x) : P(x) ⟶ P'(x)`, stored squares `nat f : P(f) ≫ w₀(B) ≅ w₀(A) ≫ P'(f)` (the inverse
of the print's `w₁(f)`) for `f : A → B` in `G₁`, natural in every generating 2-cell `ζ : f ⇒ g`
for the extended squares.
The Lean follows Mathlib's `StrongTrans` orientation, not the drawn arrow: the print's
`w₁(f) : w₀(A) ≫ P'(f) ⟶ P(f) ≫ w₀(B)` is `(nat f).inv`, and its naturality
`w(f₁) ≫ (P(ζ) ▷ w(B)) = (w(A) ◁ P'(ζ)) ≫ w(f₂)` is `naturality₂` inverted.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.12.
Catalogue: qt-def-homomorphism-of-g-shapes-semi-strict-transformation. -/
structure Shape.Hom (P P' : G.Shape M) where
  /-- The components `w₀(x)` on generating objects. -/
  app (x : G.trunc₁.gen₀) : P.obj x ⟶ P'.obj x
  /-- The invertible squares `w₁(f)` on generating 1-cells. -/
  nat (f : G.trunc₁.gen₁) : P.hom f ≫ G.trunc₁.wordApp M app (G.trunc₁.tgt f) ≅
    G.trunc₁.wordApp M app (G.trunc₁.src f) ≫ P'.hom f
  /-- Naturality in the generating 2-cells. -/
  naturality₂ (ζ : G.gen₂) {X Y : BW G.trunc₁.gen₀} {f g : G.trunc₁.BinarySentence X Y}
    (hs : G.src₂ ζ = ⟨X, Y, f⟩) (ht : G.tgt₂ ζ = ⟨X, Y, g⟩) :
    P.cell ζ hs ht ▷ G.trunc₁.wordApp M app Y ≫ (G.trunc₁.sentenceNat M app nat g).hom =
      (G.trunc₁.sentenceNat M app nat f).hom ≫ G.trunc₁.wordApp M app X ◁ P'.cell ζ hs ht

/-- A transformation `ζ : w ⟶ v` of homomorphisms of G-shapes: 2-cells `ζ₀(x) : w₀(x) ⟶ v₀(x)`,
natural in every `f : A → B` of `G₁`: `P(f) ◁ ζ₀(B) ≫ v₁(f) = w₁(f) ≫ ζ₀(A) ▷ P'(f)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.13.
Catalogue: qt-def-transformation-of-homomorphisms-of-g-shapes. -/
structure Shape.Transformation {P P' : G.Shape M} (w v : P.Hom P') where
  /-- The components `ζ₀(x)` on generating objects. -/
  app (x : G.trunc₁.gen₀) : w.app x ⟶ v.app x
  /-- Naturality in the generating 1-cells. -/
  naturality (f : G.trunc₁.gen₁) :
    P.hom f ◁ G.trunc₁.wordApp₂ M app (G.trunc₁.tgt f) ≫ (v.nat f).hom =
      (w.nat f).hom ≫ G.trunc₁.wordApp₂ M app (G.trunc₁.src f) ▷ P'.hom f

/-- `π₁` on objects: the G'-shape of a G-shape, forgetting its values on generating 2-cells.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-con-forgetful-homomorphism-pi1-m-g-m-g. -/
def Shape.truncate (P : G.Shape M) : G.oneTruncation.Shape M :=
  { obj := P.obj, hom := P.hom, hom₂ := fun ζ => (ζ : PEmpty).elim }

/-- `π₁` on 1-cells: the same components and squares, as a homomorphism of G'-shapes.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-con-forgetful-homomorphism-pi1-m-g-m-g. -/
def Shape.Hom.truncate {P P' : G.Shape M} (w : P.Hom P') : P.truncate.Hom P'.truncate :=
  ⟨w.app, w.nat, fun ζ => (ζ : PEmpty).elim⟩

/-- `π₁` on 2-cells: the same components, as a transformation of homomorphisms of G'-shapes.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-con-forgetful-homomorphism-pi1-m-g-m-g. -/
def Shape.Transformation.truncate {P P' : G.Shape M} {w v : P.Hom P'}
    (θ : Shape.Transformation w v) : Shape.Transformation w.truncate v.truncate :=
  ⟨θ.app, θ.naturality⟩

/-- A transformation `w' ⟶ v'` copied from `θ : w ⟶ v` along `w = w'`, `v = v'`, with components
conjugated by `eqToHom` (used to transport `π₁` on 2-cells along `homEquiv`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-con-forgetful-homomorphism-pi1-m-g-m-g. -/
def Shape.Transformation.copy {P P' : G.Shape M} {w w' v v' : P.Hom P'}
    (θ : Shape.Transformation w v) (hw : w = w') (hv : v = v') : Shape.Transformation w' v' where
  app x := eqToHom (by rw [hw]) ≫ θ.app x ≫ eqToHom (by rw [hv])
  naturality f := by
    subst hw hv
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using θ.naturality f

end MonoidalGeneratingDatum

namespace MonoidalPresentation

variable (M : MonoidalBicategory B) (P : MonoidalPresentation.{u})

/-- A `(G,R)`-shape: a G-shape whose associated strict homomorphism `F(G) → M` factors through
`F(G)/R`, i.e. identifies the values of every pair of 2-cells of `F(G)` related by `R`. The
condition is stated on representatives (binary sentences in `G₂`) with `evalSentence`, so that
`M` may live in any universes; where `evalFree` is defined it is the condition on classes.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.11.
Catalogue: qt-def-g-r-shape. -/
structure Shape extends P.datum.Shape M where
  /-- The values of representatives of `R`-related 2-cells agree. -/
  map_rel {s t : Σ X Y, P.datum.trunc₁.BinarySentence X Y} (p q : P.datum.BinarySentence s t) :
    P.rel (Quot.mk _ p) (Quot.mk _ q) →
      toShape.toInterpretation.evalSentence p = toShape.toInterpretation.evalSentence q

/-- The bicategory `M(G,R)`: a bicategory structure on `(G,R)`-shapes whose 1-cells are the
homomorphisms of shapes and 2-cells the transformations, with the structure inherited from
`MonBicat(F(G,R), M)` computed in `M`: identities, composites and whiskerings componentwise, the
squares of an identity `idNat` conjugated by `wordAppId`, the squares of a composite the pasted
squares conjugated by `wordAppComp`, and associator and unitor
components the `α`, `λ`, `ρ` of `M` (the strict inclusion into `MonBicat(F(G,R), M)`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.14.
Catalogue: qt-def-bicategory-m-g-r-of-g-r-shapes-with-values-in-m. -/
structure ShapeBicategory [Bicategory.{w₂, v₂} (P.Shape M)] where
  /-- The 1-cells `a ⟶ b` are the homomorphisms of shapes. -/
  homEquiv (a b : P.Shape M) : (a ⟶ b) ≃ a.toShape.Hom b.toShape
  /-- The 2-cells `f ⟶ g` are the transformations. -/
  hom₂Equiv {a b : P.Shape M} (f g : a ⟶ b) :
    (f ⟶ g) ≃ MonoidalGeneratingDatum.Shape.Transformation (homEquiv a b f) (homEquiv a b g)
  /-- The identity 1-cell has identity components. -/
  app_id (a : P.Shape M) (x : P.datum.trunc₁.gen₀) : (homEquiv a a (𝟙 a)).app x = 𝟙 _
  /-- The identity 1-cell has the identity squares `idNat`, conjugated by `wordAppId`. -/
  nat_id (a : P.Shape M) (φ : P.datum.trunc₁.gen₁) :
    (homEquiv a a (𝟙 a)).nat φ =
      whiskerLeftIso _ (eqToIso (congrArg (fun e => P.datum.trunc₁.wordApp M e _)
          (funext (app_id a)))) ≪≫
        P.datum.trunc₁.identityNat M a.hom φ ≪≫
        whiskerRightIso (eqToIso (congrArg (fun e => P.datum.trunc₁.wordApp M e _)
          (funext (app_id a)))).symm _
  /-- A composite 1-cell has the composite components. -/
  app_comp {a b c : P.Shape M} (f : a ⟶ b) (g : b ⟶ c) (x : P.datum.trunc₁.gen₀) :
    (homEquiv a c (f ≫ g)).app x = (homEquiv a b f).app x ≫ (homEquiv b c g).app x
  /-- A composite 1-cell has the pasted squares, conjugated by `wordAppComp`. -/
  nat_comp {a b c : P.Shape M} (f : a ⟶ b) (g : b ⟶ c) (φ : P.datum.trunc₁.gen₁) :
    (homEquiv a c (f ≫ g)).nat φ =
      whiskerLeftIso _ (eqToIso (congrArg (fun e => P.datum.trunc₁.wordApp M e _)
          (funext (app_comp f g)))) ≪≫
        P.datum.trunc₁.compNat M _ _ (homEquiv a b f).nat (homEquiv b c g).nat φ ≪≫
        whiskerRightIso (eqToIso (congrArg (fun e => P.datum.trunc₁.wordApp M e _)
          (funext (app_comp f g)))).symm _
  /-- The identity 2-cell has identity components. -/
  app₂_id {a b : P.Shape M} (f : a ⟶ b) (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv f f (𝟙 f)).app x = 𝟙 _
  /-- A vertical composite of 2-cells has the composite components. -/
  app₂_comp {a b : P.Shape M} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h)
    (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv f h (η ≫ θ)).app x = (hom₂Equiv f g η).app x ≫ (hom₂Equiv g h θ).app x
  /-- Left whiskering is componentwise: `(f ◁ η)₀(x) = f₀(x) ◁ η₀(x)`. -/
  app₂_whiskerLeft {a b c : P.Shape M} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h)
    (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv (f ≫ g) (f ≫ h) (f ◁ η)).app x = eqToHom (app_comp f g x) ≫
      (homEquiv a b f).app x ◁ (hom₂Equiv g h η).app x ≫ eqToHom (app_comp f h x).symm
  /-- Right whiskering is componentwise: `(η ▷ h)₀(x) = η₀(x) ▷ h₀(x)`. -/
  app₂_whiskerRight {a b c : P.Shape M} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c)
    (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv (f ≫ h) (g ≫ h) (η ▷ h)).app x = eqToHom (app_comp f h x) ≫
      (hom₂Equiv f g η).app x ▷ (homEquiv b c h).app x ≫ eqToHom (app_comp g h x).symm
  /-- The associator has the components `α` of `M`. -/
  app₂_associator {a b c d : P.Shape M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv ((f ≫ g) ≫ h) (f ≫ g ≫ h) (α_ f g h).hom).app x =
      eqToHom ((app_comp (f ≫ g) h x).trans
          (congrArg (fun t => t ≫ (homEquiv c d h).app x) (app_comp f g x))) ≫
        (α_ ((homEquiv a b f).app x) ((homEquiv b c g).app x) ((homEquiv c d h).app x)).hom ≫
        eqToHom ((app_comp f (g ≫ h) x).trans
          (congrArg (fun t => (homEquiv a b f).app x ≫ t) (app_comp g h x))).symm
  /-- The left unitor has the components `λ` of `M`. -/
  app₂_leftUnitor {a b : P.Shape M} (f : a ⟶ b) (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv (𝟙 a ≫ f) f (λ_ f).hom).app x =
      eqToHom ((app_comp (𝟙 a) f x).trans
          (congrArg (fun t => t ≫ (homEquiv a b f).app x) (app_id a x))) ≫
        (λ_ ((homEquiv a b f).app x)).hom
  /-- The right unitor has the components `ρ` of `M`. -/
  app₂_rightUnitor {a b : P.Shape M} (f : a ⟶ b) (x : P.datum.trunc₁.gen₀) :
    (hom₂Equiv (f ≫ 𝟙 b) f (ρ_ f).hom).app x =
      eqToHom ((app_comp f (𝟙 b) x).trans
          (congrArg (fun t => (homEquiv a b f).app x ≫ t) (app_id b x))) ≫
        (ρ_ ((homEquiv a b f).app x)).hom

end MonoidalPresentation

/-- The presentation `(G, ∅)` with no relations. -/
local notation "FP(" G ")" => MonoidalPresentation.mk G (fun _ _ => False)

/-- A G-shape as a `(G, ∅)`-shape, an object of `M(G)` (the relation condition is vacuous).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-con-forgetful-homomorphism-pi1-m-g-m-g. -/
def MonoidalGeneratingDatum.Shape.toPresentationShape {M : MonoidalBicategory B}
    {G : MonoidalGeneratingDatum.{u}} (P : G.Shape M) : FP(G).Shape M :=
  ⟨P, fun _ _ h => h.elim⟩

/-- The `(G', ∅)`-shape underlying the truncation of a `(G, ∅)`-shape. -/
local notation "TR(" a ")" => MonoidalGeneratingDatum.Shape.toPresentationShape
  (MonoidalGeneratingDatum.Shape.truncate (MonoidalPresentation.Shape.toShape a))

namespace MonoidalPresentation.ShapeBicategory

open MonoidalGeneratingDatum

variable {M : MonoidalBicategory B} {G : MonoidalGeneratingDatum.{u}}
  [Bicategory.{w₂, v₂} (FP(G).Shape M)] [Bicategory.{w₃, v₃} (FP(G.oneTruncation).Shape M)]

/-- The strict forgetful homomorphism `π₁ : M(G) → M(G')`, between bicategories of shapes `S` over
`(G, ∅)` and `S'` over `(G', ∅)`: levelwise `Shape.truncate`, `Shape.Hom.truncate` and
`Shape.Transformation.truncate`, transported along `homEquiv` and `hom₂Equiv`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-con-forgetful-homomorphism-pi1-m-g-m-g. -/
def truncate (S : FP(G).ShapeBicategory M) (S' : FP(G.oneTruncation).ShapeBicategory M) :
    StrictPseudofunctor (FP(G).Shape M) (FP(G.oneTruncation).Shape M) :=
  have text {P P' : G.oneTruncation.Shape M} {w v : P.Hom P'} (θ₁ θ₂ : Shape.Transformation w v)
      (h : ∀ x, θ₁.app x = θ₂.app x) : θ₁ = θ₂ := by
    obtain ⟨a₁, _⟩ := θ₁
    obtain ⟨a₂, _⟩ := θ₂
    obtain rfl : a₁ = a₂ := funext h
    rfl
  have hext {P P' : G.oneTruncation.Shape M} (h₁ h₂ : P.Hom P') (a : ∀ x, P.obj x ⟶ P'.obj x)
      (n : ∀ φ, P.hom φ ≫ G.oneTruncation.trunc₁.wordApp M a (G.oneTruncation.trunc₁.tgt φ) ≅
        G.oneTruncation.trunc₁.wordApp M a (G.oneTruncation.trunc₁.src φ) ≫ P'.hom φ)
      (e₁ : h₁.app = a) (e₂ : h₂.app = a)
      (n₁ : ∀ φ, h₁.nat φ = whiskerLeftIso _ (eqToIso (congrArg
          (fun e => G.oneTruncation.trunc₁.wordApp M e _) e₁)) ≪≫ n φ ≪≫
        whiskerRightIso (eqToIso (congrArg (fun e => G.oneTruncation.trunc₁.wordApp M e _)
          e₁)).symm _)
      (n₂ : ∀ φ, h₂.nat φ = whiskerLeftIso _ (eqToIso (congrArg
          (fun e => G.oneTruncation.trunc₁.wordApp M e _) e₂)) ≪≫ n φ ≪≫
        whiskerRightIso (eqToIso (congrArg (fun e => G.oneTruncation.trunc₁.wordApp M e _)
          e₂)).symm _) : h₁ = h₂ := by
    subst e₁
    obtain ⟨a₁, m₁, _⟩ := h₁
    obtain ⟨a₂, m₂, _⟩ := h₂
    obtain rfl : a₂ = a₁ := e₂
    obtain rfl : m₁ = m₂ := funext fun φ => (n₁ φ).trans (n₂ φ).symm
    rfl
  have hcomp {P P' P'' : G.oneTruncation.Shape M} (w₁ w₁' : P.Hom P') (w₂ w₂' : P'.Hom P'')
      (c c' : P.Hom P'') (h₁ : w₁ = w₁') (h₂ : w₂ = w₂')
      (e : c.app = fun x => w₁.app x ≫ w₂.app x) (e' : c'.app = fun x => w₁'.app x ≫ w₂'.app x)
      (n : ∀ φ, c.nat φ = whiskerLeftIso _ (eqToIso (congrArg
          (fun e => G.oneTruncation.trunc₁.wordApp M e _) e)) ≪≫
        G.oneTruncation.trunc₁.compNat M _ _ w₁.nat w₂.nat φ ≪≫
        whiskerRightIso (eqToIso (congrArg (fun e => G.oneTruncation.trunc₁.wordApp M e _)
          e)).symm _)
      (n' : ∀ φ, c'.nat φ = whiskerLeftIso _ (eqToIso (congrArg
          (fun e => G.oneTruncation.trunc₁.wordApp M e _) e')) ≪≫
        G.oneTruncation.trunc₁.compNat M _ _ w₁'.nat w₂'.nat φ ≪≫
        whiskerRightIso (eqToIso (congrArg (fun e => G.oneTruncation.trunc₁.wordApp M e _)
          e')).symm _) : c = c' := by
    subst h₁ h₂
    exact hext c c' _ _ e e' n n'
  have hA {a b : FP(G).Shape M} (w : a.toShape.Hom b.toShape)
      (x : G.oneTruncation.trunc₁.gen₀) :
      (S'.homEquiv TR(a) TR(b) ((S'.homEquiv TR(a) TR(b)).symm w.truncate)).app x = w.app x :=
    congrFun (congrArg Shape.Hom.app (Equiv.apply_symm_apply _ _)) x
  have hB {a b : FP(G).Shape M} {w v : a.toShape.Hom b.toShape} (θ : Shape.Transformation w v)
      (x : G.oneTruncation.trunc₁.gen₀) :
      (S'.hom₂Equiv _ _ ((S'.hom₂Equiv ((S'.homEquiv TR(a) TR(b)).symm w.truncate)
        ((S'.homEquiv TR(a) TR(b)).symm v.truncate)).symm (θ.truncate.copy
          (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm))).app x ≍
        θ.app x :=
    (heq_of_eq (congrArg (fun t => Shape.Transformation.app t x)
      (Equiv.apply_symm_apply _ _))).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have hE {c d : FP(G.oneTruncation).Shape M} {f₁ f₂ : c ⟶ d} (h : f₁ = f₂)
      (x : G.oneTruncation.trunc₁.gen₀) :
      (S'.hom₂Equiv f₁ f₂ (eqToHom h)).app x =
        eqToHom (congrArg (fun k => (S'.homEquiv c d k).app x) h) := by
    subst h
    rw [eqToHom_refl, S'.app₂_id]
    rfl
  have hid {p q : B} {u u' : p ⟶ q} (h : u = u') : 𝟙 u ≍ 𝟙 u' := by subst h; rfl
  have hWL {p q r : B} {u u' : p ⟶ q} {g h g' h' : q ⟶ r} {θ : g ⟶ h} {θ' : g' ⟶ h'}
      (hu : u = u') (hg : g = g') (hh : h = h') (hθ : θ ≍ θ') : u ◁ θ ≍ u' ◁ θ' := by
    subst hu hg hh
    rw [eq_of_heq hθ]
  have hWR {p q r : B} {u u' : q ⟶ r} {g h g' h' : p ⟶ q} {θ : g ⟶ h} {θ' : g' ⟶ h'}
      (hu : u = u') (hg : g = g') (hh : h = h') (hθ : θ ≍ θ') : θ ▷ u ≍ θ' ▷ u' := by
    subst hu hg hh
    rw [eq_of_heq hθ]
  have hL {p q : B} {u u' : p ⟶ q} (h : u = u') : (λ_ u).hom ≍ (λ_ u').hom := by subst h; rfl
  have hR {p q : B} {u u' : p ⟶ q} (h : u = u') : (ρ_ u).hom ≍ (ρ_ u').hom := by subst h; rfl
  have hAs {p q r s : B} {u u' : p ⟶ q} {v v' : q ⟶ r} {t t' : r ⟶ s} (hu : u = u')
      (hv : v = v') (ht : t = t') : (α_ u v t).hom ≍ (α_ u' v' t').hom := by
    subst hu hv ht
    rfl
  have hs3 {p q : B} {u u' v v' : p ⟶ q} (X : u' ⟶ v) (h₁ : u = u') (h₂ : v = v') :
      eqToHom h₁ ≫ X ≫ eqToHom h₂ ≍ X :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have hs2 {p q : B} {u u' u'' v : p ⟶ q} (X : u'' ⟶ v) (h₁ : u = u') (h₂ : u' = u'') :
      eqToHom h₁ ≫ eqToHom h₂ ≫ X ≍ X :=
    (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)
  have hs4 {p q : B} {u u' u'' v v' v'' : p ⟶ q} (X : u'' ⟶ v) (h₁ : u = u') (h₂ : u' = u'')
      (h₃ : v = v') (h₄ : v' = v'') :
      eqToHom h₁ ≫ (eqToHom h₂ ≫ X ≫ eqToHom h₃) ≫ eqToHom h₄ ≍ X :=
    (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (hs3 _ _ _))
  StrictPseudofunctor.mk'
  { obj a := TR(a)
    map {a b} f := (S'.homEquiv _ _).symm (S.homEquiv a b f).truncate
    map₂ {a b f g} η := (S'.hom₂Equiv _ _).symm <|
      (S.hom₂Equiv f g η).truncate.copy (Equiv.apply_symm_apply _ _).symm
        (Equiv.apply_symm_apply _ _).symm
    map₂_id {a b} f := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_id, S'.app₂_id]
      exact hid (hA _ x).symm
    map₂_comp {a b} f g h η θ := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_comp, S'.app₂_comp]
      exact heq_comp (hA _ x).symm (hA _ x).symm (hA _ x).symm (hB _ x).symm (hB _ x).symm
    map_id a := (S'.homEquiv _ _).injective <| (Equiv.apply_symm_apply _ _).trans <|
      hext _ _ _ _ (funext (S.app_id a)) (funext (S'.app_id _)) (S.nat_id a) (S'.nat_id _)
    map_comp {a b c} f g := (S'.homEquiv _ _).injective <| (Equiv.apply_symm_apply _ _).trans <|
      hcomp (S.homEquiv a b f).truncate _ (S.homEquiv b c g).truncate _
        (S.homEquiv a c (f ≫ g)).truncate _
        (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm
        (funext (S.app_comp f g)) (funext (S'.app_comp _ _)) (S.nat_comp f g) (S'.nat_comp _ _)
    map₂_whisker_left {a b c} f g g' η := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_whiskerLeft, S'.app₂_comp, S'.app₂_comp, hE, hE, S'.app₂_whiskerLeft]
      exact (hs3 _ _ _).trans ((hWL (hA _ x).symm (hA _ x).symm (hA _ x).symm
        (hB _ x).symm).trans (hs4 _ _ _ _ _).symm)
    map₂_whisker_right {a b c} f f' η g := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_whiskerRight, S'.app₂_comp, S'.app₂_comp, hE, hE, S'.app₂_whiskerRight]
      exact (hs3 _ _ _).trans ((hWR (hA _ x).symm (hA _ x).symm (hA _ x).symm
        (hB _ x).symm).trans (hs4 _ _ _ _ _).symm)
    map₂_left_unitor {a b} f := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_leftUnitor, S'.app₂_comp, hE, S'.app₂_leftUnitor]
      exact (eqToHom_comp_heq _ _).trans ((hL (hA _ x).symm).trans (hs2 _ _ _).symm)
    map₂_right_unitor {a b} f := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_rightUnitor, S'.app₂_comp, hE, S'.app₂_rightUnitor]
      exact (eqToHom_comp_heq _ _).trans ((hR (hA _ x).symm).trans (hs2 _ _ _).symm)
    map₂_associator {a b c d} f g h := by
      dsimp only
      refine (S'.hom₂Equiv _ _).injective (text _ _ fun x => eq_of_heq ?_)
      refine (hB _ x).trans ?_
      erw [S.app₂_associator, S'.app₂_comp, S'.app₂_comp, hE, hE, S'.app₂_associator]
      exact (hs3 _ _ _).trans ((hAs (hA _ x).symm (hA _ x).symm (hA _ x).symm).trans
        (hs4 _ _ _ _ _).symm) }

end MonoidalPresentation.ShapeBicategory

end CategoryTheory.Bicategory
