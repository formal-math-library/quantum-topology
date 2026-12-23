/-
Squares of standard handles of index one in a pair of models.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Head
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions

/-!
# Values of standard cells in a pair of models

A class with a value is determined by it, the inverse of a diffeomorphism has the inverse value,
and a handle between diffeomorphisms is one with the belt moved.

## Main definitions

* `BordismPresentation.StandardPiece.ofClosed`: cells of closed composites between standard values.
* `BordismPresentation.StandardPiece.IsModelValue`: a value of a class.

## Main results

* `IsModelValue.eq`: a class is determined by its value.
* `mapValue_symm_eq`: the inverse of a diffeomorphism has the inverse value.
* `BordismPresentation.Surgery.IsBelt.exists_isTranslate_conj`: a conjugated handle.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.Surgery

variable {L M L' M' : ClosedOrientedManifold 2}

/-- A handle of index one between diffeomorphisms is one, with the belt moved. -/
theorem IsBelt.exists_isTranslate_conj {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ)
    (f : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hf : L'.orientation.Preserves L.orientation f)
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g)
    {y : L' ⟶ M'}
    (hy : y = (Hom.ofDiffeo f hf : L' ⟶ L) ≫ x ≫ (Hom.ofDiffeo g hg : M ⟶ M')) :
    ∃ h : IsBelt y ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp γ),
      (Piece.one γ hx).IsTranslate f.symm (preserves_symm f hf) g hg (Piece.one _ h) := by
  have hc : x ≫ (Hom.ofDiffeo g hg : M ⟶ M') =
      (Hom.ofDiffeo f.symm (preserves_symm f hf) : L ⟶ L') ≫ y :=
    (ClosedOrientedManifold.isoOfDiffeo f hf).eq_inv_comp.2 hy.symm
  have hd : y ≫ (Hom.ofDiffeo g.symm (preserves_symm g hg) : M' ⟶ M) =
      (Hom.ofDiffeo f hf : L' ⟶ L) ≫ x := by
    refine ((ClosedOrientedManifold.isoOfDiffeo g hg).comp_inv_eq).2 ?_
    exact hy.trans (Category.assoc _ _ _).symm
  refine ⟨?_, ⟨hc, rfl, .none, .some (SameCircle.refl _)⟩⟩
  exact hx.of_comm hd

end BordismPresentation.Surgery

namespace BordismPresentation.StandardPiece

open Generation MappingClass StandardAction Surgery
open TwoBordism (Class)
open Componentwise (Move)
open StandardHandle (closed)

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

/-- A cell between closed composites of the data, read between the values of standard
sentences. -/
abbrev ofClosed {hs hs' : List ℕ}
    (z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs') :
    φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs') :=
  eqToHom (sentence_closedStandard_model φ hs) ≫ z ≫
    eqToHom (sentence_closedStandard_model φ hs').symm

variable {φ} in
/-- It is the same cell. -/
theorem eq_ofClosed_of_heq {hs hs' : List ℕ}
    {y : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')}
    {z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'} (h : HEq y z) :
    y = ofClosed φ z := by
  have key : ∀ {A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (hA : A = A') (hB : B = B') {y : A ⟶ B} {z : A' ⟶ B'},
      HEq y z → y = eqToHom hA ≫ z ≫ eqToHom hB.symm := by
    rintro _ _ _ _ rfl rfl y z h
    simpa using eq_of_heq h
  exact key (sentence_closedStandard_model φ hs) (sentence_closedStandard_model φ hs') h

/-- Cells read between values of standard sentences compose. -/
theorem ofClosed_comp {hs hs' hs'' : List ℕ}
    (z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs')
    (z' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs'') :
    ofClosed φ (z ≫ z') = ofClosed φ z ≫ ofClosed φ z' := by
  have key : ∀ {A A' B B' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (hA : A = A') (hB : B = B') (hC : C = C') (z : A' ⟶ B') (z' : B' ⟶ C'),
      eqToHom hA ≫ (z ≫ z') ≫ eqToHom hC.symm =
        (eqToHom hA ≫ z ≫ eqToHom hB.symm) ≫ eqToHom hB ≫ z' ≫ eqToHom hC.symm := by
    rintro _ _ _ _ _ _ rfl rfl rfl z z'
    simp
  exact key (sentence_closedStandard_model φ hs) (sentence_closedStandard_model φ hs')
    (sentence_closedStandard_model φ hs'') z z'

/-- The identity of a closed composite is read as the identity. -/
theorem ofClosed_id (hs : List ℕ) :
    ofClosed φ (𝟙 (closed (dataOfModel φ) hs)) = 𝟙 (φ.sentence (closedStandard hs)) := by
  have key : ∀ {A A' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit} (hA : A = A'),
      eqToHom hA ≫ 𝟙 A' ≫ eqToHom hA.symm = 𝟙 A := by
    rintro _ _ rfl
    simp
  exact key (sentence_closedStandard_model φ hs)

/-- The class `x` is that of a paragraph with value `v`. -/
def IsModelValue {A B : List ℕ} (x : standardSurface φ₀ A ⟶ standardSurface φ₀ B)
    (v : φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B)) : Prop :=
  ∃ p, toClass x = φ₀.paragraph p ∧ φ.paragraph p = v

variable {φ₀ φ} {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  {A B C : List ℕ}

/-- Values of composites. -/
theorem IsModelValue.comp {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    {y : standardSurface φ₀ B ⟶ standardSurface φ₀ C} {v v'} (hx : IsModelValue φ₀ φ x v)
    (hy : IsModelValue φ₀ φ y v') : IsModelValue φ₀ φ (x ≫ y) (v ≫ v') := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨q.append p, (toClass_comp x y).trans ((congrArg₂ Class.vcomp hp hq).trans
    ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ q p).symm),
    N.evalParagraph_append φ.obj φ.hom φ.hom₂ q p⟩

/-- The value of a standard piece. -/
theorem isModelValue_cls (c : Cell) : IsModelValue φ₀ φ (c.cls φ₀) (φ.paragraph c.para) :=
  ⟨_, c.toClass_cls φ₀, rfl⟩

variable (H : IsComponentAction φ₀ φ ρ)

/-- The value of a diffeomorphism. -/
theorem isModelValue_ofDiffeo
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f) :
    IsModelValue φ₀ φ (Hom.ofDiffeo f hf) (mapValue H f hf) := by
  obtain ⟨p, hp, hp₀⟩ := StandardAction.isLifted_map_ofDiffeo H f hf
  exact ⟨p, (toClass_ofDiffeo f hf).trans hp₀.symm, hp⟩

include H in
/-- **A class is determined by its value.** -/
theorem IsModelValue.eq {x x' : standardSurface φ₀ A ⟶ standardSurface φ₀ B} {v}
    (hx : IsModelValue φ₀ φ x v) (hx' : IsModelValue φ₀ φ x' v) : x = x' := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨p', hp', e⟩ := hx'
  exact toClass_injective (hp.trans ((H.le p p' e.symm).trans hp'.symm))

include H in
/-- The inverse of a diffeomorphism has the inverse value. -/
theorem mapValue_symm_eq {hs hs' : List ℕ}
    {z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'}
    {z' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs}
    {f : (standardSurface φ₀ hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ hs').carrier}
    {hf : (standardSurface φ₀ hs).orientation.Preserves (standardSurface φ₀ hs').orientation f}
    (ef : mapValue H f hf = ofClosed φ z) (e : z ≫ z' = 𝟙 _) :
    mapValue H f.symm (preserves_symm f hf) = ofClosed φ z' := by
  have h₁ : mapValue H f.symm (preserves_symm f hf) ≫ mapValue H f hf = 𝟙 _ := by
    refine ((StandardAction.map_comp H _ _).symm.trans ?_).trans (StandardAction.map_id H hs')
    congr 1
    exact (ClosedOrientedManifold.isoOfDiffeo f hf).inv_hom_id
  rw [← Category.comp_id (mapValue H f.symm _), ← ofClosed_id φ hs, ← e, ofClosed_comp,
    ← Category.assoc, ← ef, h₁, Category.id_comp]

end BordismPresentation.StandardPiece
