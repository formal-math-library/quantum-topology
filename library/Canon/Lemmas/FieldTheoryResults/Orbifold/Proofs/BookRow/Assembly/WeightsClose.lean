/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentPipeWeight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid

/-!
# Weights in the order of the sweep, closed

In the order of the sweep the weights of the binding are at the two corners, at the first and last
gap and at the halves of chosen slits.  The closed row carries those of the corners and gaps to
the lines at its ends and those of a slit to the weight of its pipe.

## Main definitions

* `FieldTheoryResults.Orbifold.tailLines`, `gapsWeights`, `sweepLines`: the weights in the order of the sweep.
* `FieldTheoryResults.Orbifold.pipeBead`, `endsWeight`: the weights on the pipes and on the lines at the ends.

## Main results

* `FieldTheoryResults.Orbifold.sweepLines_close`: the weights closed.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairProj_tensorHom)
open DefectTQFT.BookCells (couponFront)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

section Front

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Endomorphisms of the first two of several objects pass a map of them. -/
theorem tensorHom_couponFront {A B A' B' R : C} {g : A ⊗ B ⟶ A' ⊗ B'} {u : A ⟶ A} {v : B ⟶ B}
    {u' : A' ⟶ A'} {v' : B' ⟶ B'} (h : (u ⊗ₘ v) ≫ g = g ≫ (u' ⊗ₘ v')) (f : R ⟶ R) :
    (u ⊗ₘ v ⊗ₘ f) ≫ couponFront g R = couponFront g R ≫ (u' ⊗ₘ v' ⊗ₘ f) := by
  simp only [couponFront, Category.assoc]
  rw [associator_inv_naturality_assoc, ← tensorHom_id g, tensorHom_comp_tensorHom_assoc, h,
    ← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]

end Front

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight at the lower line of a gap followed by `m` slots: only the last gap has one. -/
def endLine : ℕ → (D.T ⟶ D.T)
  | 0 => D.weightAt 1
  | _ + 1 => 𝟙 _

/-- The weight at an outer line of the ends. -/
abbrev cornerWeights : D.T ⟶ D.T :=
  D.weightAt 1 ≫ D.weightAt 0

/-- **The weights after the first gap** of a sweep: at the chosen slits, the last gap and the
right corner. -/
def tailLines : ∀ {n : ℕ} (sl : Fin n → C) (_b : Fin n → Bool),
    listObj sweepObj (gapsTail D.T sl) ⟶ listObj sweepObj (gapsTail D.T sl)
  | 0, _, _ => cornerWeights D ⊗ₘ 𝟙 (𝟙_ C)
  | n + 1, sl, b =>
    (bif b 0 then D.weightAt 1 else 𝟙 _) ⊗ₘ 𝟙 ((sl 0)ᘁ : C) ⊗ₘ
      (bif b 0 then (D.weightAt 0)ᘁ else 𝟙 _) ⊗ₘ endLine D n ⊗ₘ 𝟙 (D.Tᘁ : C) ⊗ₘ
        tailLines (fun s => sl s.succ) fun s => b s.succ

/-- **The weights behind the left corner.** -/
def gapsWeights {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool) :
    listObj sweepObj (gapsWord D.T sl) ⟶ listObj sweepObj (gapsWord D.T sl) :=
  endLine D n ⊗ₘ (D.weightAt 0)ᘁ ⊗ₘ tailLines D sl b

/-- **The weights of the binding in the order of the sweep.** -/
def sweepLines {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool) :
    listObj sweepObj (sweepWord D.T sl) ⟶ listObj sweepObj (sweepWord D.T sl) :=
  (cornerWeights D)ᘁ ⊗ₘ gapsWeights D sl b

/-- A weight at the lower line of a gap goes to the line behind the flip. -/
theorem endLine_gapFlip (m : ℕ) :
    (endLine D m ⊗ₘ 𝟙 (D.Tᘁ : C)) ≫ leftTurn θ D.T (sideVertex D) =
      leftTurn θ D.T (sideVertex D) ≫ (𝟙 (D.Tᘁ : C) ⊗ₘ endLine D m) := by
  have gen : ∀ {A B A' B' : C} {t : A ⊗ B ⟶ A' ⊗ B'} {u : A ⟶ A} {u' : B' ⟶ B'},
      u ▷ B ≫ t = t ≫ A' ◁ u' → (u ⊗ₘ 𝟙 B) ≫ t = t ≫ (𝟙 A' ⊗ₘ u') := fun h => by
    simpa only [tensorHom_id, id_tensorHom] using h
  cases m with
  | zero => exact gen (weightAt_leftTurn_sideVertex D).1
  | succ m =>
    have triv : ∀ {A B A' B' : C} (t : A ⊗ B ⟶ A' ⊗ B'),
        (𝟙 A ⊗ₘ 𝟙 B) ≫ t = t ≫ (𝟙 A' ⊗ₘ 𝟙 B') := fun t => by simp
    exact triv _

/-- The weights at the first gap pass its flip. -/
theorem firstGap_gapFlip (m : ℕ) :
    (endLine D m ⊗ₘ (D.weightAt 0)ᘁ) ≫ leftTurn θ D.T (sideVertex D) =
      leftTurn θ D.T (sideVertex D) ≫ ((D.weightAt 0)ᘁ ⊗ₘ endLine D m) := by
  have gen : ∀ {A B A' B' : C} {t : A ⊗ B ⟶ A' ⊗ B'} {u : A ⟶ A} {v : B ⟶ B} {v' : A' ⟶ A'}
      {u' : B' ⟶ B'}, (u ⊗ₘ 𝟙 B) ≫ t = t ≫ (𝟙 A' ⊗ₘ u') → A ◁ v ≫ t = t ≫ v' ▷ B' →
      (u ⊗ₘ v) ≫ t = t ≫ (v' ⊗ₘ u') := fun e₁ e₂ => by
    simp only [tensorHom_id, id_tensorHom] at e₁
    rw [MonoidalCategory.tensorHom_def, Category.assoc, e₂, reassoc_of% e₁,
      MonoidalCategory.tensorHom_def']
  exact gen (endLine_gapFlip D m) (weightAt_leftTurn_sideVertex D).2

variable [IsIdempotentComplete C]

/-- **The weights on the pipes** of the chosen slots. -/
def pipeBead {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool) (s : Fin n) :
    pipeObject D ((sl s)ᘁ : C) ⟶ pipeObject D ((sl s)ᘁ : C) :=
  bif b s then weightEndo (pipeHomEquiv D ((sl s)ᘁ : C)) else 𝟙 _

/-- **The weights on two dual lines, an object and two lines.** -/
def endsWeight {X : C} (f : X ⟶ X) :
    (D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) ⟶
      (D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) :=
  (cornerWeights D)ᘁ ⊗ₘ (D.weightAt 0)ᘁ ⊗ₘ f ⊗ₘ D.weightAt 1 ⊗ₘ cornerWeights D ⊗ₘ 𝟙 (𝟙_ C)

/-- The strands of a segment glued carry endomorphisms of the maps. -/
theorem glueStrands_natural {S R W : C} {P Z : D.CrossingObject} {π : pipeStrands D S ⟶ P.X}
    {q : R ⟶ Z.X ⊗ W} {a e : D.T ⟶ D.T} {s : S ⟶ S} {c d : (D.Tᘁ : C) ⟶ (D.Tᘁ : C)}
    {E : P ⟶ P} {F : Z ⟶ Z} {t : R ⟶ R} {w : W ⟶ W}
    (hπ : ((a ⊗ₘ ((e ⊗ₘ s) ⊗ₘ c)) ⊗ₘ d) ≫ π = π ≫ E.1) (hq : t ≫ q = q ≫ (F.1 ⊗ₘ w)) :
    (a ⊗ₘ e ⊗ₘ s ⊗ₘ c ⊗ₘ d ⊗ₘ t) ≫ glueStrands D π q =
      glueStrands D π q ≫ ((E ⊗ₘ F).1 ⊗ₘ w) := by
  have h : (a ⊗ₘ e ⊗ₘ s ⊗ₘ c ⊗ₘ d ⊗ₘ t) ≫ (strandsIso D S R).hom =
      (strandsIso D S R).hom ≫ (((a ⊗ₘ ((e ⊗ₘ s) ⊗ₘ c)) ⊗ₘ d) ⊗ₘ t) := by
    simp only [strandsIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, ← id_tensorHom,
      Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, ← associator_inv_naturality,
      ← associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Category.id_comp]
    simp only [Category.assoc, associator_inv_naturality_assoc, associator_inv_naturality]
  have hp : ((E.1 ⊗ₘ F.1) ⊗ₘ w) ≫ pairProj P Z ▷ W = pairProj P Z ▷ W ≫ ((E ⊗ₘ F).1 ⊗ₘ w) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, pairProj_tensorHom,
      Category.comp_id, Category.id_comp]
  simp only [glueStrands, Category.assoc]
  rw [reassoc_of% h, tensorHom_comp_tensorHom_assoc, hπ, hq, ← tensorHom_comp_tensorHom_assoc,
    associator_inv_naturality_assoc, hp]

/-- The weights of a slot are those of its segment. -/
theorem segmentMap_bead (S : C) (x : Bool) :
    ((𝟙 D.T ⊗ₘ (((bif x then D.weightAt 1 else 𝟙 _) ⊗ₘ 𝟙 S) ⊗ₘ
      (bif x then (D.weightAt 0)ᘁ else 𝟙 _))) ⊗ₘ 𝟙 (D.Tᘁ : C)) ≫ segmentMap D S =
      segmentMap D S ≫ (bif x then weightEndo (pipeHomEquiv D S) else 𝟙 (pipeObject D S)).1 := by
  cases x with
  | false =>
    simp only [cond_false, id_tensorHom_id, Category.id_comp]
    exact (Category.comp_id _).symm
  | true =>
    refine Eq.trans ?_ (segmentMap_slitWeights D S)
    simp only [cond_true, slitWeights, tensorHom_id, id_tensorHom]
    rw [MonoidalCategory.tensorHom_def]

/-- **The weights closed on the segments.** -/
theorem tailLines_close : ∀ {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool),
    (endLine D n ⊗ₘ tailLines D sl b) ≫ segmentsClose D sl =
      segmentsClose D sl ≫
        ((slotsMap (pipeBead D sl b)).1 ⊗ₘ D.weightAt 1 ⊗ₘ cornerWeights D ⊗ₘ 𝟙 (𝟙_ C))
  | 0, _, _ => by
    let a : D.T ⊗ (D.T ⊗ 𝟙_ C) ⟶ D.T ⊗ (D.T ⊗ 𝟙_ C) :=
      D.weightAt 1 ⊗ₘ cornerWeights D ⊗ₘ 𝟙 (𝟙_ C)
    let l := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)
    have ha : D.A ◁ a ≫ l = l ≫ a := by
      simp only [a, l, MonoidalCategory.tensorHom_def (D.weightAt 1),
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [actFirstLeft_natural_snd, reassoc_of% actFirstLeft_natural_fst (weightAt_linear D 1).1]
    change a ≫ coLeft l = coLeft l ≫ (𝟙 D.A ⊗ₘ a)
    rw [id_tensorHom, coLeft_natural ha]
  | n + 1, sl, b => by
    let t : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T := leftTurn θ D.T (sideVertex D)
    let S : C := (sl 0)ᘁ
    let cT : D.T ⟶ D.T := bif b 0 then D.weightAt 1 else 𝟙 _
    let cB : (D.Tᘁ : C) ⟶ (D.Tᘁ : C) := bif b 0 then (D.weightAt 0)ᘁ else 𝟙 _
    let L := tailLines D (fun s => sl s.succ) fun s => b s.succ
    let X := listObj sweepObj (gapsTail D.T fun s => sl s.succ)
    have hgap : (endLine D n ⊗ₘ 𝟙 (D.Tᘁ : C) ⊗ₘ L) ≫ couponFront t X =
        couponFront t X ≫ (𝟙 (D.Tᘁ : C) ⊗ₘ endLine D n ⊗ₘ L) :=
      tensorHom_couponFront (endLine_gapFlip D n) L
    have hglue := glueStrands_natural D (a := 𝟙 D.T) (d := 𝟙 (D.Tᘁ : C))
      (t := endLine D n ⊗ₘ L) (segmentMap_bead D S (b 0))
      (tailLines_close (fun s => sl s.succ) fun s => b s.succ)
    change (𝟙 D.T ⊗ₘ cT ⊗ₘ 𝟙 S ⊗ₘ cB ⊗ₘ endLine D n ⊗ₘ 𝟙 (D.Tᘁ : C) ⊗ₘ L) ≫
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront t X ≫
          glueStrands D (segmentMap D S) (segmentsClose D fun s => sl s.succ) =
      (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront t X ≫
        glueStrands D (segmentMap D S) (segmentsClose D fun s => sl s.succ)) ≫ _
    have pass : ∀ {A B B' E R R' W : C} {a : A ⟶ A} {c : B ⟶ B} {u : B' ⟶ B'} {d : E ⟶ E}
        {f : R ⟶ R} {g : R' ⟶ R'} {q : R ⟶ R'} (G : A ⊗ (B ⊗ (B' ⊗ (E ⊗ R'))) ⟶ W),
        f ≫ q = q ≫ g → (a ⊗ₘ c ⊗ₘ u ⊗ₘ d ⊗ₘ f) ≫ A ◁ B ◁ B' ◁ E ◁ q ≫ G =
          A ◁ B ◁ B' ◁ E ◁ q ≫ (a ⊗ₘ c ⊗ₘ u ⊗ₘ d ⊗ₘ g) ≫ G := fun G h => by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, h]
    exact (pass _ hgap).trans ((congrArg (_ ≫ ·) hglue).trans (Category.assoc _ _ _).symm)

/-- **The weights of the binding closed**: the weights on the pipes and at the ends. -/
theorem sweepLines_close {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool) :
    sweepLines D sl b ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ endsWeight D (slotsMap (pipeBead D sl b)).1 := by
  have h : gapsWeights D sl b ≫ gapsClose D sl = gapsClose D sl ≫ ((D.weightAt 0)ᘁ ⊗ₘ
      (slotsMap (pipeBead D sl b)).1 ⊗ₘ D.weightAt 1 ⊗ₘ cornerWeights D ⊗ₘ 𝟙 (𝟙_ C)) := by
    have gen : ∀ {U W R R' : C} {a : U ⟶ U} {c : U ⟶ W ⊗ R} {w : W ⟶ W} {a' : R ⟶ R}
        {s : R ⟶ R'} {z : R' ⟶ R'}, a ≫ c = c ≫ (w ⊗ₘ a') → a' ≫ s = s ≫ z →
        a ≫ c ≫ W ◁ s = (c ≫ W ◁ s) ≫ (w ⊗ₘ z) := fun h₁ h₂ => by
      simp only [reassoc_of% h₁, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom, h₂,
        Category.id_comp, Category.comp_id]
    exact gen (tensorHom_couponFront (firstGap_gapFlip D n) (tailLines D sl b))
      (tailLines_close D sl b)
  have gen : ∀ {U R R' : C} {c : U ⟶ U} {a : R ⟶ R} {g : R ⟶ R'} {z : R' ⟶ R'},
      a ≫ g = g ≫ z → (c ⊗ₘ a) ≫ U ◁ g = U ◁ g ≫ (c ⊗ₘ z) := fun h' => by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, h', Category.id_comp, Category.comp_id]
  exact gen h

end FieldTheoryResults.Orbifold

end
