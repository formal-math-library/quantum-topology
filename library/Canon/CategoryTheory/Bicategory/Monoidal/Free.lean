import Canon.CategoryTheory.Bicategory.Monoidal.GeneratingDatum
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Mathlib.CategoryTheory.Sigma.Basic

universe w₁ v₁ u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

local notation "BW" => FreeMonoidalCategory
local notation "𝕊[" B "]" => Σ p : B × B, _root_.Prod.fst p ⟶ _root_.Prod.snd p
local notation "BS(" G ")" => Σ X Y : BW (MonoidalGeneratingDatum₀.gen₀
  (MonoidalGeneratingDatum₁.toMonoidalGeneratingDatum₀ G)),
  MonoidalGeneratingDatum₁.BinarySentence G X Y
local notation "⌜" f "⌝" => Sigma.mk _ (Sigma.mk _ f)

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A 2-cell `θ : f ⟶ g` as a morphism of the Σ-category of hom-categories.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def sigmaCellMk {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) : (⟨(a, b), f⟩ : 𝕊[B]) ⟶ ⟨(a, b), g⟩ :=
  Sigma.SigmaHom.mk θ

/-- A 2-isomorphism `f ≅ g` as an isomorphism of the Σ-category of hom-categories.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def sigmaCellIso {a b : B} {f g : a ⟶ b} (e : f ≅ g) : (⟨(a, b), f⟩ : 𝕊[B]) ≅ ⟨(a, b), g⟩ :=
  (Sigma.incl (C := fun p : B × B => _root_.Prod.fst p ⟶ _root_.Prod.snd p) (a, b)).mapIso e

/-- The 2-cell `f ⟶ g` underlying a morphism of the Σ-category.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def sigmaCellVal {a b : B} {f g : a ⟶ b} : ((⟨(a, b), f⟩ : 𝕊[B]) ⟶ ⟨(a, b), g⟩) → (f ⟶ g)
  | Sigma.SigmaHom.mk θ => θ

/-- The horizontal composite `β ∗ α = (α ▷ g) ≫ (f' ◁ β)` of morphisms of the Σ-category.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def sigmaCellHComp {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (β : (⟨(b, c), g⟩ : 𝕊[B]) ⟶ ⟨(b, c), g'⟩) (α : (⟨(a, b), f⟩ : 𝕊[B]) ⟶ ⟨(a, b), f'⟩) :
    (⟨(a, c), f ≫ g⟩ : 𝕊[B]) ⟶ ⟨(a, c), f' ≫ g'⟩ :=
  sigmaCellMk (sigmaCellVal α ▷ g ≫ f' ◁ sigmaCellVal β)

/-- The tensor `u ⊗ v` of morphisms of the Σ-category in a monoidal bicategory `M`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def sigmaCellTensor (M : MonoidalBicategory B) {a b a' b' : B} {f f' : a ⟶ b} {g g' : a' ⟶ b'}
    (u : (⟨(a, b), f⟩ : 𝕊[B]) ⟶ ⟨(a, b), f'⟩) (v : (⟨(a', b'), g⟩ : 𝕊[B]) ⟶ ⟨(a', b'), g'⟩) :
    (⟨(M.tensorObj a a', M.tensorObj b b'), M.tensorHom f g⟩ : 𝕊[B]) ⟶
      ⟨(M.tensorObj a a', M.tensorObj b b'), M.tensorHom f' g'⟩ :=
  sigmaCellMk (M.tensor.map₂ (show f ×ₘ g ⟶ f' ×ₘ g' from (sigmaCellVal u, sigmaCellVal v)))

namespace MonoidalGeneratingDatum₁

variable (M : MonoidalBicategory B) (G : MonoidalGeneratingDatum₁.{u}) (o : G.gen₀ → B)

/-- The value of a binary word in `G₀` under `o : G₀ → M`: `I ↦ I`, `X ⊗ Y ↦ ⟦X⟧ ⊗ ⟦Y⟧`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def evalObj : BW G.gen₀ → B
  | .of x => o x
  | .unit => M.tensorUnit.unit
  | .tensor X Y => M.tensorObj (evalObj X) (evalObj Y)

local notation "𝔬[" X "]" => evalObj M G o X

/-- The adjoint equivalence named by a Table 3 symbol: the unitors `l`, `r`, the associator `a`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def evalSymbol : {X Y : BW G.gen₀} → G.Symbol X Y → Bicategory.Equivalence 𝔬[X] 𝔬[Y]
  | _, _, .leftUnitor X => M.tensorUnit.leftUnitor.appEquivalence 𝔬[X]
  | _, _, .rightUnitor X => M.tensorUnit.rightUnitor.appEquivalence 𝔬[X]
  | _, _, .associator X Y Z => M.associator.appEquivalence ((𝔬[X], 𝔬[Y]), 𝔬[Z])

variable (m : ∀ f : G.gen₁, evalObj M G o (G.src f) ⟶ evalObj M G o (G.tgt f))

/-- The value of a binary sentence in `G₁`: `id ↦ 𝟙`, `x ↦ x`, `x• ↦` the adjoint inverse,
generators by `m`, `(g) ∘ (f) ↦ ⟦f⟧ ≫ ⟦g⟧`, `f ⊗ g ↦ ⟦f⟧ ⊗ ⟦g⟧`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def evalSentence : {X Y : BW G.gen₀} → G.BinarySentence X Y → (𝔬[X] ⟶ 𝔬[Y])
  | _, _, .word (.id _) => 𝟙 _
  | _, _, .word (.sym x) => (evalSymbol M G o x).hom
  | _, _, .word (.symInv x) => (evalSymbol M G o x).inv
  | _, _, .word (.gen f) => m f
  | _, _, .comp g f => evalSentence f ≫ evalSentence g
  | _, _, .tensor f g => M.tensorHom (evalSentence f) (evalSentence g)

/-- The value of a binary sentence in `G₁` with its endpoints, an object of the Σ-category.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
abbrev evalCell (s : BS(G)) : 𝕊[B] := ⟨(𝔬[s.1], 𝔬[s.2.1]), evalSentence M G o m s.2.2⟩

local notation "𝔢[" f "]" => evalSentence M G o m f
local notation "𝔯" X => Equivalence.appEquivalence (TensorUnit.rightUnitor
  (MonoidalBicategory.tensorUnit M)) X

/-- The invertible 2-cell named by a constraint symbol of Tables 4–6 (`μ`, `ρ` through `r•`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def evalConstraint : {s t : BS(G)} → G.ConstraintSymbol s t →
    (evalCell M G o m s ≅ evalCell M G o m t)
  | _, _, .id _ => Iso.refl _
  | _, _, .assoc f f' f'' => sigmaCellIso (α_ 𝔢[f''] 𝔢[f'] 𝔢[f]).symm
  | _, _, .rightUnit f => sigmaCellIso (λ_ 𝔢[f])
  | _, _, .leftUnit f => sigmaCellIso (ρ_ 𝔢[f])
  | _, _, .tensorator f f' g g' => sigmaCellIso (tensorator M.tensor 𝔢[f'] 𝔢[f] 𝔢[g'] 𝔢[g])
  | _, _, .assocNat f g h => sigmaCellIso (M.assocNat 𝔢[f] 𝔢[g] 𝔢[h])
  | _, _, .leftUnitorNat f => sigmaCellIso (M.tensorUnit.lNat 𝔢[f])
  | _, _, .rightUnitorNat f => sigmaCellIso (M.tensorUnit.rNat 𝔢[f])
  | _, _, .tensorUnit X Y => sigmaCellIso (M.tensorIdIso 𝔬[X] 𝔬[Y]).symm
  | _, _, .pentagonator X Y Z W => sigmaCellIso (M.pentagonator.app 𝔬[X] 𝔬[Y] 𝔬[Z] 𝔬[W])
  | _, _, .middleUnitor X Y => sigmaCellIso <|
    whiskerLeftIso _ (M.twoUnitors.middleApp 𝔬[X] 𝔬[Y]) ≪≫
      tensorator M.tensor (𝔯 𝔬[X]).inv (𝔯 𝔬[X]).hom (𝟙 _) (𝟙 𝔬[Y]) ≪≫
      M.tensorHomIso (𝔯 𝔬[X]).counit (λ_ _) ≪≫ M.tensorIdIso 𝔬[X] 𝔬[Y]
  | _, _, .leftUnitor₂ X Y => sigmaCellIso (M.twoUnitors.leftApp 𝔬[X] 𝔬[Y]).symm
  | _, _, .rightUnitor₂ X Y => sigmaCellIso <|
    (whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _
        ((M.tensorIdIso 𝔬[X] (M.tensorObj 𝔬[Y] M.tensorUnit.unit)).symm ≪≫
          M.tensorHomIso (λ_ _).symm (𝔯 𝔬[Y]).unit ≪≫
          (tensorator M.tensor (𝟙 _) (𝟙 𝔬[X]) (M.tensorUnit.rApp 𝔬[Y]) (𝔯 𝔬[Y]).inv).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (M.twoUnitors.rightApp 𝔬[X] 𝔬[Y]) _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (𝔯 (M.tensorObj 𝔬[X] 𝔬[Y])).counit _ ≪≫ λ_ _).symm

end MonoidalGeneratingDatum₁

namespace MonoidalGeneratingDatum

variable (M : MonoidalBicategory B) (G : MonoidalGeneratingDatum.{u})

/-- An interpretation of `G` in `M`: an object, 1-cell, 2-cell for each generator, between the
values of its source and target.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
structure Interpretation where
  /-- The generating objects. -/
  obj : G.trunc₁.gen₀ → B
  /-- The generating 1-cells. -/
  hom (f : G.trunc₁.gen₁) :
    G.trunc₁.evalObj M obj (G.trunc₁.src f) ⟶ G.trunc₁.evalObj M obj (G.trunc₁.tgt f)
  /-- The generating 2-cells. -/
  hom₂ (ζ : G.gen₂) :
    G.trunc₁.evalCell M obj hom (G.src₂ ζ) ⟶ G.trunc₁.evalCell M obj hom (G.tgt₂ ζ)

variable {M G}

local notation "𝔠[" κ "," s "]" => MonoidalGeneratingDatum₁.evalCell M
  (MonoidalGeneratingDatum.trunc₁ G) (Interpretation.obj κ) (Interpretation.hom κ) s
/-- The value of a binary word in `G₂`: `μ_x, ε_x ↦` the unit and counit of `x`, and their formal
inverses `↦` the inverse 2-cells; a constraint symbol and its formal inverse by `evalConstraint`;
a generator by `hom₂`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def Interpretation.evalWord (κ : Interpretation M G) :
    {s t : BS(G.trunc₁)} → G.BinaryWord s t → (𝔠[κ, s] ⟶ 𝔠[κ, t])
  | _, _, .unit x => sigmaCellMk (G.trunc₁.evalSymbol M κ.obj x).unit.hom
  | _, _, .unitInv x => sigmaCellMk (G.trunc₁.evalSymbol M κ.obj x).unit.inv
  | _, _, .counit x => sigmaCellMk (G.trunc₁.evalSymbol M κ.obj x).counit.hom
  | _, _, .counitInv x => sigmaCellMk (G.trunc₁.evalSymbol M κ.obj x).counit.inv
  | _, _, .sym x => (G.trunc₁.evalConstraint M κ.obj κ.hom x).hom
  | _, _, .symInv x => (G.trunc₁.evalConstraint M κ.obj κ.hom x).inv
  | _, _, .gen ζ => κ.hom₂ ζ

mutual
/-- The value of a binary sentence in `G₂`; a concatenation `p q` has value `⟦q⟧ ≫ ⟦p⟧`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def Interpretation.evalSentence (κ : Interpretation M G) :
    {s t : BS(G.trunc₁)} → G.BinarySentence s t → (𝔠[κ, s] ⟶ 𝔠[κ, t])
  | _, _, .single p => κ.evalAtom p
  | _, _, .cons p q => κ.evalSentence q ≫ κ.evalAtom p

/-- The value of a non-composite sentence: words by `evalWord`, `β ∗ α ↦ (α ▷ g) ≫ (f' ◁ β)`,
`u ⊗ v ↦ u ⊗ v` (`sigmaCellHComp`, `sigmaCellTensor`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def Interpretation.evalAtom (κ : Interpretation M G) :
    {s t : BS(G.trunc₁)} → BinarySentence.Atom G s t → (𝔠[κ, s] ⟶ 𝔠[κ, t])
  | _, _, .word w => κ.evalWord w
  | _, _, .hcomp β α => sigmaCellHComp (κ.evalSentence β) (κ.evalSentence α)
  | _, _, .tensor u v => sigmaCellTensor M (κ.evalSentence u) (κ.evalSentence v)
end

/-- The value of a concatenation `p q` is the composite `⟦q⟧ ≫ ⟦p⟧`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
theorem _root_.ComplementaryLemmas.evalSentence_vcomp (κ : Interpretation M G) {r s t : BS(G.trunc₁)} :
    ∀ (p : G.BinarySentence s t) (q : G.BinarySentence r s),
      κ.evalSentence (p.vcomp q) = κ.evalSentence q ≫ κ.evalSentence p
  | .single _, _ => rfl
  | .cons _ p, q => by
    rw [BinarySentence.vcomp, Interpretation.evalSentence, Interpretation.evalSentence,
      ComplementaryLemmas.evalSentence_vcomp κ p q, Category.assoc]

variable (G) in
/-- See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def FreeRel {s t : BS(G.trunc₁)} (p q : G.BinarySentence s t) : Prop :=
  ∀ (B : Type u) [Bicategory.{u, u} B] (M : MonoidalBicategory B) (κ : Interpretation M G),
    κ.evalSentence p = κ.evalSentence q

variable (G) in
/-- The 2-cells `s ⇒ t` of `F(G)` (objects `BW(G₀)`, 1-cells `BS(G₁)`): classes of `BS(G₂)` under
`FreeRel`. The unit `μ_x` and the counit `ε_x` of a unitor or associator `x` have their inverses
`μ_x⁻¹`, `ε_x⁻¹` among them (`BinaryWord`, which adds these two to the printed list), so `x` is an
equivalence of `F(G)` with inverse `x•`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def FreeTwoCell (s t : BS(G.trunc₁)) : Type u :=
  Quot fun p q : G.BinarySentence s t => G.FreeRel p q

/-- The value of a 2-cell of `F(G)` under an interpretation.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def Interpretation.evalFree {B : Type u} [Bicategory.{u, u} B] {M : MonoidalBicategory B}
    (κ : Interpretation M G) {s t : BS(G.trunc₁)} (x : G.FreeTwoCell s t) :
    G.trunc₁.evalCell M κ.obj κ.hom s ⟶ G.trunc₁.evalCell M κ.obj κ.hom t :=
  Quot.lift κ.evalSentence (fun _ _ h => h B M κ) x

variable (G) in
/-- The 1-truncation `G'` of `G`: `G'₀ = G₀`, `G'₁ = G₁`, `G'₂ = ∅`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 135.
Catalogue: qt-def-1-truncation-of-a-free-generating-datum. -/
def oneTruncation : MonoidalGeneratingDatum.{u} where
  trunc₁ := G.trunc₁
  gen₂ := PEmpty
  src₂ := PEmpty.elim
  tgt₂ := PEmpty.elim
  src_src₂ ζ := ζ.elim
  tgt_src₂ ζ := ζ.elim

namespace FreeTwoCell

/-- The 2-cell of `F(G)` represented by a binary sentence in `G₂`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def mk {s t : BS(G.trunc₁)} (p : G.BinarySentence s t) : G.FreeTwoCell s t := Quot.mk _ p

/-- The identity 2-cell of a 1-cell `f` of `F(G)`: the class of the constraint symbol `id_f`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def id {X Y : BW G.trunc₁.gen₀} (f : G.trunc₁.BinarySentence X Y) : G.FreeTwoCell ⌜f⌝ ⌜f⌝ :=
  mk (.single (.word (.sym (.id f))))

/-- The vertical composite `x ∘ y` of 2-cells of `F(G)`, by concatenation of representatives.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def vcomp {r s t : BS(G.trunc₁)} (x : G.FreeTwoCell s t) (y : G.FreeTwoCell r s) :
    G.FreeTwoCell r t :=
  Quot.lift₂ (fun p q => mk (p.vcomp q))
    (fun p _ _ h => Quot.sound fun B _ M κ => by
      rw [ComplementaryLemmas.evalSentence_vcomp, ComplementaryLemmas.evalSentence_vcomp, h B M κ])
    (fun _ _ q h => Quot.sound fun B _ M κ => by
      rw [ComplementaryLemmas.evalSentence_vcomp, ComplementaryLemmas.evalSentence_vcomp, h B M κ]) x y

/-- The horizontal composite `β ∗ α : g ∘ f ⇒ g' ∘ f'` of 2-cells of `F(G)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def hcomp {X Y Z : BW G.trunc₁.gen₀} {f f' : G.trunc₁.BinarySentence X Y}
    {g g' : G.trunc₁.BinarySentence Y Z} (β : G.FreeTwoCell ⌜g⌝ ⌜g'⌝)
    (α : G.FreeTwoCell ⌜f⌝ ⌜f'⌝) : G.FreeTwoCell ⌜g.comp f⌝ ⌜g'.comp f'⌝ :=
  Quot.lift₂ (fun b a => mk (.single (.hcomp b a)))
    (fun _ _ _ h => Quot.sound fun B _ M κ => by
      simp only [Interpretation.evalSentence, Interpretation.evalAtom, h B M κ]; rfl)
    (fun _ _ _ h => Quot.sound fun B _ M κ => by
      simp only [Interpretation.evalSentence, Interpretation.evalAtom, h B M κ]; rfl) β α

/-- The tensor `u ⊗ v : f ⊗ g ⇒ f' ⊗ g'` of 2-cells of `F(G)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def tensor {X Y X' Y' : BW G.trunc₁.gen₀} {f f' : G.trunc₁.BinarySentence X Y}
    {g g' : G.trunc₁.BinarySentence X' Y'} (u : G.FreeTwoCell ⌜f⌝ ⌜f'⌝)
    (v : G.FreeTwoCell ⌜g⌝ ⌜g'⌝) : G.FreeTwoCell ⌜f.tensor g⌝ ⌜f'.tensor g'⌝ :=
  Quot.lift₂ (fun u v => mk (.single (.tensor u v)))
    (fun _ _ _ h => Quot.sound fun B _ M κ => by
      simp only [Interpretation.evalSentence, Interpretation.evalAtom, h B M κ]; rfl)
    (fun _ _ _ h => Quot.sound fun B _ M κ => by
      simp only [Interpretation.evalSentence, Interpretation.evalAtom, h B M κ]; rfl) u v

end FreeTwoCell

section Values

variable {C : Type u} [Bicategory.{u, u} C] {N : MonoidalBicategory C} (κ : Interpretation N G)

local notation "𝔢[" f "]" => MonoidalGeneratingDatum₁.evalSentence N (trunc₁ G)
  (Interpretation.obj κ) (Interpretation.hom κ) f

/-- The value `⟦θ⟧ : ⟦f⟧ ⟶ ⟦g⟧` in `N` of a 2-cell `θ : f ⇒ g` of `F(G)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def Interpretation.map₂ {X Y : BW G.trunc₁.gen₀} {f g : G.trunc₁.BinarySentence X Y}
    (θ : G.FreeTwoCell ⌜f⌝ ⌜g⌝) : 𝔢[f] ⟶ 𝔢[g] :=
  sigmaCellVal (κ.evalFree θ)

/-- `⟦id_f⟧ = 𝟙 ⟦f⟧`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
@[simp]
theorem FreeTwoCell.map₂_id {X Y : BW G.trunc₁.gen₀} (f : G.trunc₁.BinarySentence X Y) :
    κ.map₂ (FreeTwoCell.id f) = 𝟙 _ := rfl

/-- The value of a vertical composite is the composite of the values.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
theorem _root_.ComplementaryLemmas.map₂_vcomp {X Y : BW G.trunc₁.gen₀}
    {f g h : G.trunc₁.BinarySentence X Y}
    (η : G.FreeTwoCell ⌜g⌝ ⌜h⌝) (θ : G.FreeTwoCell ⌜f⌝ ⌜g⌝) :
    κ.map₂ (FreeTwoCell.vcomp η θ) = κ.map₂ θ ≫ κ.map₂ η := by
  have hcomp {a b : C} {f g h : a ⟶ b} (u : (⟨(a, b), f⟩ : 𝕊[C]) ⟶ ⟨(a, b), g⟩)
      (v : (⟨(a, b), g⟩ : 𝕊[C]) ⟶ ⟨(a, b), h⟩) :
      sigmaCellVal (u ≫ v) = sigmaCellVal u ≫ sigmaCellVal v := by
    cases u; cases v; rfl
  obtain ⟨p, rfl⟩ := Quot.exists_rep η
  obtain ⟨q, rfl⟩ := Quot.exists_rep θ
  exact (congrArg sigmaCellVal (ComplementaryLemmas.evalSentence_vcomp κ p q)).trans (hcomp _ _)

/-- The value of a horizontal composite `β ∗ α` is `(⟦α⟧ ▷ ⟦g⟧) ≫ (⟦f'⟧ ◁ ⟦β⟧)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
theorem _root_.ComplementaryLemmas.map₂_hcomp {X Y Z : BW G.trunc₁.gen₀}
    {f f' : G.trunc₁.BinarySentence X Y} {g g' : G.trunc₁.BinarySentence Y Z}
    (β : G.FreeTwoCell ⌜g⌝ ⌜g'⌝) (α : G.FreeTwoCell ⌜f⌝ ⌜f'⌝) :
    κ.map₂ (FreeTwoCell.hcomp β α) = κ.map₂ α ▷ 𝔢[g] ≫ 𝔢[f'] ◁ κ.map₂ β := by
  induction β using Quot.ind
  induction α using Quot.ind
  rfl

/-- Two 2-cells of `F(G)` with the same value under every interpretation are equal.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
theorem _root_.ComplementaryLemmas.freeTwoCell_ext {X Y : BW G.trunc₁.gen₀}
    {f g : G.trunc₁.BinarySentence X Y} {θ η : G.FreeTwoCell ⌜f⌝ ⌜g⌝}
    (h : ∀ (B : Type u) [Bicategory.{u, u} B] (M : MonoidalBicategory B) (κ : Interpretation M G),
      κ.map₂ θ = κ.map₂ η) : θ = η := by
  have hinj {B : Type u} [Bicategory.{u, u} B] {a b : B} {f g : a ⟶ b}
      (u v : (⟨(a, b), f⟩ : 𝕊[B]) ⟶ ⟨(a, b), g⟩) (h : sigmaCellVal u = sigmaCellVal v) : u = v := by
    cases u; cases v
    exact congrArg _ h
  induction θ using Quot.ind
  induction η using Quot.ind
  exact Quot.sound fun B _ M κ => hinj _ _ (h B M κ)

end Values

variable (G) in
/-- The objects of `F(G)`: each wraps a binary word in `G₀`.
This declaration is only the type of objects of F(G) (Def. A.4, first bullet). The 1-cells come
from categoryStruct, the 2-cells from homCategory, and the bicategory laws from bicategory. The
monoidal structure that Def. A.4 prints (⊗, I, a, l, r, π, μ, λ, ρ) is not defined in this
module.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
structure FreeBicategory where
  /-- The binary word in `G₀` underlying an object of `F(G)`. -/
  as : BW G.trunc₁.gen₀

namespace FreeBicategory

/-- 1-cells of `F(G)` are binary sentences in `G₁`; `𝟙 = id_X`, `f ≫ g = (g) ∘ (f)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
instance categoryStruct : CategoryStruct G.FreeBicategory where
  Hom X Y := G.trunc₁.BinarySentence X.as Y.as
  id X := .word (.id X.as)
  comp f g := .comp g f

/-- The hom-categories of `F(G)`: identities `id_f` and composition by concatenation.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
instance homCategory (X Y : G.FreeBicategory) : Category (X ⟶ Y) where
  Hom f g := G.FreeTwoCell ⌜f⌝ ⌜g⌝
  id f := FreeTwoCell.id f
  comp θ η := FreeTwoCell.vcomp η θ
  id_comp θ := Quot.inductionOn θ fun _ => Quot.sound fun _ _ _ κ =>
    (ComplementaryLemmas.evalSentence_vcomp κ _ _).trans (Category.id_comp _)
  comp_id θ := Quot.inductionOn θ fun _ => Quot.sound fun _ _ _ κ =>
    (ComplementaryLemmas.evalSentence_vcomp κ _ _).trans (Category.comp_id _)
  assoc θ η ζ := Quot.inductionOn θ fun _ => Quot.inductionOn η fun _ => Quot.inductionOn ζ fun _ =>
    Quot.sound fun _ _ _ κ => by simp only [ComplementaryLemmas.evalSentence_vcomp, Category.assoc]

/-- The invertible 2-cell of `F(G)` named by a constraint symbol `x`, with inverse `x⁻¹`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def constraintIso {X Y : G.FreeBicategory} {f g : X ⟶ Y}
    (x : G.trunc₁.ConstraintSymbol ⌜f⌝ ⌜g⌝) : f ≅ g where
  hom := FreeTwoCell.mk (.single (.word (.sym x)))
  inv := FreeTwoCell.mk (.single (.word (.symInv x)))
  hom_inv_id := Quot.sound fun _ _ M κ => (G.trunc₁.evalConstraint M κ.obj κ.hom x).hom_inv_id
  inv_hom_id := Quot.sound fun _ _ M κ => (G.trunc₁.evalConstraint M κ.obj κ.hom x).inv_hom_id

/-- The identity 2-cell of `F(G)` is `id_f`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
@[simp]
theorem id_def {X Y : G.FreeBicategory} (f : X ⟶ Y) : 𝟙 f = FreeTwoCell.id f := rfl

/-- Vertical composition in `F(G)` is concatenation.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
@[simp]
theorem comp_def {X Y : G.FreeBicategory} {f g h : X ⟶ Y} (θ : f ⟶ g) (η : g ⟶ h) :
    θ ≫ η = FreeTwoCell.vcomp η θ := rfl

/-- The forward 2-cell of `constraintIso x` is `x`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
@[simp]
theorem constraintIso_hom {X Y : G.FreeBicategory} {f g : X ⟶ Y}
    (x : G.trunc₁.ConstraintSymbol ⌜f⌝ ⌜g⌝) :
    (constraintIso x).hom = FreeTwoCell.mk (.single (.word (.sym x))) := rfl

/-- The inverse 2-cell of `constraintIso x` is `x⁻¹`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
@[simp]
theorem constraintIso_inv {X Y : G.FreeBicategory} {f g : X ⟶ Y}
    (x : G.trunc₁.ConstraintSymbol ⌜f⌝ ⌜g⌝) :
    (constraintIso x).inv = FreeTwoCell.mk (.single (.word (.symInv x))) := rfl

/-- `F(G)` is a bicategory: whiskering `f ∗ -`, `- ∗ h` by `id`, associator `ac⁻¹`, unitors `rᶜ`,
`lᶜ` (Table 4); each law holds because it holds among the values in every model.
Only the underlying bicategory of F(G). Def. A.4 defines F(G) as a monoidal bicategory, and no
MonoidalBicategory G.FreeBicategory is defined in this module. Dictionary: f ≫ g = g ∘ f;
α_ f g h = (aᶜ_{h,g,f})⁻¹; λ_ f = rᶜ_f; ρ_ f = lᶜ_f; f ◁ η = η ∗ id_f; η ▷ h = id_h ∗ η.
The 2-cells are classes under FreeRel (equal values in every model in universe u), not under the
printed smallest relation ∼. Printed ∼ implies FreeRel (not proved here; each printed clause holds in
every model). The converse is NOT proved; FreeRel also makes the added words μ_x⁻¹, ε_x⁻¹ inverse to
μ_x, ε_x and identifies whatever their invertibility forces in models.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.4.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
instance bicategory : Bicategory G.FreeBicategory := by
  refine
    { homCategory := homCategory
      whiskerLeft := fun f _ _ η => FreeTwoCell.hcomp η (FreeTwoCell.id f)
      whiskerRight := fun η h => FreeTwoCell.hcomp (FreeTwoCell.id h) η
      associator := fun f g h => (constraintIso (.assoc h g f)).symm
      leftUnitor := fun f => constraintIso (.rightUnit f)
      rightUnitor := fun f => constraintIso (.leftUnit f)
      whiskerLeft_id := ?_
      whiskerLeft_comp := ?_
      id_whiskerLeft := ?_
      comp_whiskerLeft := ?_
      id_whiskerRight := ?_
      comp_whiskerRight := ?_
      whiskerRight_id := ?_
      whiskerRight_comp := ?_
      whisker_assoc := ?_
      whisker_exchange := ?_
      pentagon := ?_
      triangle := ?_ } <;>
    intros <;> refine ComplementaryLemmas.freeTwoCell_ext fun _ _ _ _ => ?_ <;>
    simp only [id_def, comp_def, constraintIso_hom, constraintIso_inv, Iso.symm_hom, Iso.symm_inv,
      ComplementaryLemmas.map₂_vcomp, FreeTwoCell.map₂_id, ComplementaryLemmas.map₂_hcomp, id_whiskerRight,
      whiskerLeft_id, Category.id_comp, Category.comp_id]
  · rfl
  · exact Bicategory.whiskerLeft_comp _ _ _
  · exact Bicategory.id_whiskerLeft _
  · exact Bicategory.comp_whiskerLeft _ _ _
  · rfl
  · exact Bicategory.comp_whiskerRight _ _ _
  · exact Bicategory.whiskerRight_id _
  · exact Bicategory.whiskerRight_comp _ _ _
  · exact Bicategory.whisker_assoc _ _ _
  · exact Bicategory.whisker_exchange _ _
  · exact Bicategory.pentagon _ _ _ _
  · exact Bicategory.triangle _ _

end FreeBicategory

end MonoidalGeneratingDatum

variable (B) in
/-- A class of relations on the 2-cells of `B`: a relation on each set of parallel 2-cells.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.5.
Catalogue: qt-def-congruence-on-the-2-cells-of-a-monoidal-bicategory. -/
abbrev TwoCellRel := ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop

namespace MonoidalBicategory

/-- The closure `c(R)`: the smallest equivalence relation containing `R` and closed under
vertical composition, whiskering `f ∗ -`, `- ∗ g` and tensoring `f ⊗ -`, `- ⊗ f`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.5.
Catalogue: qt-def-congruence-on-the-2-cells-of-a-monoidal-bicategory. -/
inductive TwoCellCongr (M : MonoidalBicategory B) (R : TwoCellRel B) : TwoCellRel B
  | of {a b : B} {f g : a ⟶ b} {θ θ' : f ⟶ g} : R θ θ' → TwoCellCongr M R θ θ'
  | refl {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) : TwoCellCongr M R θ θ
  | symm {a b : B} {f g : a ⟶ b} {θ θ' : f ⟶ g} : TwoCellCongr M R θ θ' → TwoCellCongr M R θ' θ
  | trans {a b : B} {f g : a ⟶ b} {θ θ' θ'' : f ⟶ g} :
      TwoCellCongr M R θ θ' → TwoCellCongr M R θ' θ'' → TwoCellCongr M R θ θ''
  | comp {a b : B} {f g h : a ⟶ b} {θ θ' : f ⟶ g} {η η' : g ⟶ h} :
      TwoCellCongr M R θ θ' → TwoCellCongr M R η η' → TwoCellCongr M R (θ ≫ η) (θ' ≫ η')
  | whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {θ θ' : g ⟶ h} :
      TwoCellCongr M R θ θ' → TwoCellCongr M R (f ◁ θ) (f ◁ θ')
  | whiskerRight {a b c : B} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : b ⟶ c) :
      TwoCellCongr M R θ θ' → TwoCellCongr M R (θ ▷ h) (θ' ▷ h)
  | tensorLeft {a b a' b' : B} (f : a ⟶ b) {g h : a' ⟶ b'} {θ θ' : g ⟶ h} :
      TwoCellCongr M R θ θ' →
        TwoCellCongr M R (M.tensor.map₂ (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f, h) from (𝟙 f, θ)))
          (M.tensor.map₂ (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f, h) from (𝟙 f, θ')))
  | tensorRight {a b a' b' : B} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : a' ⟶ b') :
      TwoCellCongr M R θ θ' →
        TwoCellCongr M R (M.tensor.map₂ (show ((f, h) : (a, a') ⟶ (b, b')) ⟶ (g, h) from (θ, 𝟙 h)))
          (M.tensor.map₂ (show ((f, h) : (a, a') ⟶ (b, b')) ⟶ (g, h) from (θ', 𝟙 h)))

/-- The quotient `M/R`, characterised: a monoidal bicategory with a strict homomorphism
`π_R : M → M/R`, bijective on objects and 1-cells, surjective on 2-cells with kernel `c(R)`,
carrying `⊗`, `I`, the adjoint equivalences `a`, `l`, `r` (components, naturality cells, adjoint
inverses with their naturality cells, units and counits) and `π`, `λ`, `μ`, `ρ` of `M` to those of
`M/R`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.6.
Catalogue: qt-def-quotient-bicategory-by-a-congruence. -/
structure QuotientBy (M : MonoidalBicategory B) (R : TwoCellRel B) where
  /-- The objects of `M/R`. -/
  carrier : Type u₁
  /-- The bicategory `M/R`. -/
  [bicategory : Bicategory.{w₁, v₁} carrier]
  /-- The monoidal structure of `M/R`. -/
  monoidal : MonoidalBicategory carrier
  /-- The quotient homomorphism `π_R`. -/
  proj : StrictPseudofunctor B carrier
  /-- `π_R` is bijective on objects. -/
  obj_bijective : Function.Bijective proj.obj
  /-- `π_R` is bijective on each set of 1-cells. -/
  map_bijective (a b : B) : Function.Bijective fun f : a ⟶ b => proj.map f
  /-- `π_R` is surjective on each set of 2-cells. -/
  map₂_surjective {a b : B} (f g : a ⟶ b) : Function.Surjective fun θ : f ⟶ g => proj.map₂ θ
  /-- `π_R` identifies two 2-cells exactly when `c(R)` relates them. -/
  map₂_eq_iff {a b : B} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    proj.map₂ θ = proj.map₂ θ' ↔ M.TwoCellCongr R θ θ'
  /-- `π_R` carries `⊗` of `M` to `⊗` of `M/R`: `(π_R × π_R) ⋙ ⊗ = ⊗ ⋙ π_R`. -/
  tensor_comp : (proj.toPseudofunctor.prod proj.toPseudofunctor).comp monoidal.tensor =
    M.tensor.comp proj.toPseudofunctor
  /-- `π_R` carries the unit `I` of `M` to that of `M/R`. -/
  unit_obj : proj.obj M.tensorUnit.unit = monoidal.tensorUnit.unit
  /-- `π_R` carries the components `a_{X,Y,Z}` of `M` to those of `M/R`. -/
  assocApp_map (X Y Z : B) :
    proj.map (M.assocApp X Y Z) ≍ monoidal.assocApp (proj.obj X) (proj.obj Y) (proj.obj Z)
  /-- `π_R` carries the naturality cells `a_{f,g,h}` of `M` to those of `M/R`. -/
  assocNat_map {X Y Z X' Y' Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    proj.map₂ (M.assocNat f g h).hom ≍
      (monoidal.assocNat (proj.map f) (proj.map g) (proj.map h)).hom
  /-- `π_R` carries the components of the adjoint inverse `a•` of `M` to those of `M/R`. -/
  assocInvApp_map (X Y Z : B) :
    proj.map (M.associator.inv.app ((X, Y), Z)) ≍
      monoidal.associator.inv.app ((proj.obj X, proj.obj Y), proj.obj Z)
  /-- `π_R` carries the naturality cells of `a•` of `M` to those of `M/R`. -/
  assocInvNat_map {X Y Z X' Y' Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    proj.map₂ (M.associator.inv.naturality ((f ×ₘ g) ×ₘ h)).hom ≍
      (monoidal.associator.inv.naturality ((proj.map f ×ₘ proj.map g) ×ₘ proj.map h)).hom
  /-- `π_R` carries the unit `𝟙 ⟶ a ≫ a•` of `M` to that of `M/R`. -/
  assocUnit_map (X Y Z : B) :
    proj.map₂ (M.associator.unit.hom.as.app ((X, Y), Z)) ≍
      monoidal.associator.unit.hom.as.app ((proj.obj X, proj.obj Y), proj.obj Z)
  /-- `π_R` carries the counit `a• ≫ a ⟶ 𝟙` of `M` to that of `M/R`. -/
  assocCounit_map (X Y Z : B) :
    proj.map₂ (M.associator.counit.hom.as.app ((X, Y), Z)) ≍
      monoidal.associator.counit.hom.as.app ((proj.obj X, proj.obj Y), proj.obj Z)
  /-- `π_R` carries the components `l_X` of `M` to those of `M/R`. -/
  lApp_map (X : B) : proj.map (M.tensorUnit.lApp X) ≍ monoidal.tensorUnit.lApp (proj.obj X)
  /-- `π_R` carries the naturality cells `l_f` of `M` to those of `M/R`. -/
  lNat_map {X X' : B} (f : X ⟶ X') :
    proj.map₂ (M.tensorUnit.lNat f).hom ≍ (monoidal.tensorUnit.lNat (proj.map f)).hom
  /-- `π_R` carries the components of the adjoint inverse `l•` of `M` to those of `M/R`. -/
  lInvApp_map (X : B) :
    proj.map (M.tensorUnit.leftUnitor.inv.app X) ≍
      monoidal.tensorUnit.leftUnitor.inv.app (proj.obj X)
  /-- `π_R` carries the naturality cells of `l•` of `M` to those of `M/R`. -/
  lInvNat_map {X X' : B} (f : X ⟶ X') :
    proj.map₂ (M.tensorUnit.leftUnitor.inv.naturality f).hom ≍
      (monoidal.tensorUnit.leftUnitor.inv.naturality (proj.map f)).hom
  /-- `π_R` carries the unit `𝟙 ⟶ l ≫ l•` of `M` to that of `M/R`. -/
  lUnit_map (X : B) :
    proj.map₂ (M.tensorUnit.leftUnitor.unit.hom.as.app X) ≍
      monoidal.tensorUnit.leftUnitor.unit.hom.as.app (proj.obj X)
  /-- `π_R` carries the counit `l• ≫ l ⟶ 𝟙` of `M` to that of `M/R`. -/
  lCounit_map (X : B) :
    proj.map₂ (M.tensorUnit.leftUnitor.counit.hom.as.app X) ≍
      monoidal.tensorUnit.leftUnitor.counit.hom.as.app (proj.obj X)
  /-- `π_R` carries the components `r_X` of `M` to those of `M/R`. -/
  rApp_map (X : B) : proj.map (M.tensorUnit.rApp X) ≍ monoidal.tensorUnit.rApp (proj.obj X)
  /-- `π_R` carries the naturality cells `r_f` of `M` to those of `M/R`. -/
  rNat_map {X X' : B} (f : X ⟶ X') :
    proj.map₂ (M.tensorUnit.rNat f).hom ≍ (monoidal.tensorUnit.rNat (proj.map f)).hom
  /-- `π_R` carries the components of the adjoint inverse `r•` of `M` to those of `M/R`. -/
  rInvApp_map (X : B) :
    proj.map (M.tensorUnit.rightUnitor.inv.app X) ≍
      monoidal.tensorUnit.rightUnitor.inv.app (proj.obj X)
  /-- `π_R` carries the naturality cells of `r•` of `M` to those of `M/R`. -/
  rInvNat_map {X X' : B} (f : X ⟶ X') :
    proj.map₂ (M.tensorUnit.rightUnitor.inv.naturality f).hom ≍
      (monoidal.tensorUnit.rightUnitor.inv.naturality (proj.map f)).hom
  /-- `π_R` carries the unit `𝟙 ⟶ r ≫ r•` of `M` to that of `M/R`. -/
  rUnit_map (X : B) :
    proj.map₂ (M.tensorUnit.rightUnitor.unit.hom.as.app X) ≍
      monoidal.tensorUnit.rightUnitor.unit.hom.as.app (proj.obj X)
  /-- `π_R` carries the counit `r• ≫ r ⟶ 𝟙` of `M` to that of `M/R`. -/
  rCounit_map (X : B) :
    proj.map₂ (M.tensorUnit.rightUnitor.counit.hom.as.app X) ≍
      monoidal.tensorUnit.rightUnitor.counit.hom.as.app (proj.obj X)
  /-- `π_R` carries the pentagonator `π` of `M` to that of `M/R`. -/
  pentagonator_map (X Y Z W : B) : proj.map₂ (M.pentagonator.app X Y Z W).hom ≍
    (monoidal.pentagonator.app (proj.obj X) (proj.obj Y) (proj.obj Z) (proj.obj W)).hom
  /-- `π_R` carries the 2-unitor `λ` of `M` to that of `M/R`. -/
  leftApp_map (X Y : B) : proj.map₂ (M.twoUnitors.leftApp X Y).hom ≍
    (monoidal.twoUnitors.leftApp (proj.obj X) (proj.obj Y)).hom
  /-- `π_R` carries the 2-unitor `μ` of `M` to that of `M/R`. -/
  middleApp_map (X Y : B) : proj.map₂ (M.twoUnitors.middleApp X Y).hom ≍
    (monoidal.twoUnitors.middleApp (proj.obj X) (proj.obj Y)).hom
  /-- `π_R` carries the 2-unitor `ρ` of `M` to that of `M/R`. -/
  rightApp_map (X Y : B) : proj.map₂ (M.twoUnitors.rightApp X Y).hom ≍
    (monoidal.twoUnitors.rightApp (proj.obj X) (proj.obj Y)).hom

attribute [instance] QuotientBy.bicategory

end MonoidalBicategory

/-- A presentation `(G, R)`: a free generating datum `G` and a class of relations `R` on `F(G)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.8.
Catalogue: qt-def-presentation-of-a-monoidal-bicategory-by-generators-and-rela. -/
structure MonoidalPresentation where
  /-- The free generating datum `G`. -/
  datum : MonoidalGeneratingDatum.{u}
  /-- The class of relations `R` on the 2-cells of `F(G)`. -/
  rel {s t : BS(datum.trunc₁)} : datum.FreeTwoCell s t → datum.FreeTwoCell s t → Prop

namespace MonoidalPresentation

/-- The relation of `F(G, R) = F(G)/R` on 2-cells of `F(G)`: equal values under every
interpretation, in every monoidal bicategory, that identifies the pairs of `R`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.8.
Catalogue: qt-def-presentation-of-a-monoidal-bicategory-by-generators-and-rela. -/
def Rel (P : MonoidalPresentation.{u}) {s t : BS(P.datum.trunc₁)}
    (x y : P.datum.FreeTwoCell s t) : Prop :=
  ∀ (B : Type u) [Bicategory.{u, u} B] (M : MonoidalBicategory B)
    (κ : MonoidalGeneratingDatum.Interpretation M P.datum),
    (∀ {s' t' : BS(P.datum.trunc₁)} (x' y' : P.datum.FreeTwoCell s' t'),
      P.rel x' y' → κ.evalFree x' = κ.evalFree y') → κ.evalFree x = κ.evalFree y

/-- The 2-cells `s ⇒ t` of `F(G, R) = F(G)/R`: classes of those of `F(G)` under `Rel`. Whatever `R`
is, the units and counits of the unitors and associators are invertible here, as they are in `F(G)`
(`MonoidalGeneratingDatum.FreeTwoCell`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.8.
Catalogue: qt-def-presentation-of-a-monoidal-bicategory-by-generators-and-rela. -/
def FreeTwoCell (P : MonoidalPresentation.{u}) (s t : BS(P.datum.trunc₁)) : Type u :=
  Quot fun x y : P.datum.FreeTwoCell s t => P.Rel x y

end MonoidalPresentation

end CategoryTheory.Bicategory
