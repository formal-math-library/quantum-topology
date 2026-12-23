/-
Full rotations of the circles of fully dual data.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Rotations
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.WordRotations
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Moves

/-!
# Full rotations are identities

The circle of degree `q` is the loop of a word of `|q - 1|` twists of one kind. Passing the whole
word around the loop rotates the circle by `q - 1` steps, and is the value of a pasting of cusps
from a circle of distinct colours to itself. Where such pastings have identities as values, full
rotations are therefore identities.

## Main results

* `CobordismLow.FreeFramed.nonempty_twist_chart`: the value of the twist of a colour is a power.
* `CobordismLow.FullyDualData.rotate_circlePowers_full`: full rotations are identities.
* `CobordismLow.FreeFramed.rotate_universalData_full`: in the free pair they are, if pastings of
  sentences without coevaluations and with distinct colours act on plain circles by shuffles.
-/

noncomputable section

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : FullyDualData M)

namespace FreeFramed

variable {ι : Type} (kind : ι → Bool)

/-- The value of the twist of a colour is the power one or minus one of the twists. -/
theorem nonempty_twist_chart {g : plusPoint ι ⟶ plusPoint ι} {x : ι}
    (hg : cls g = twistClass x) :
    Nonempty ((colourModel kind D).evalHom g ≅
      D.strandPowers.pow (IntPowers.sign (kind x))) := by
  obtain ⟨i⟩ := nonempty_iso (B := ColouredFree ι)
    (f := (colouredClassModel (ι := ι)).hom (ColouredElbow.ins x))
    (g := (colouredClassModel (ι := ι)).hom ColouredElbow.coev ≫
      tensorHom g (𝟙 (minusPoint ι)))
    ((colourClass_eq x).trans (congrArg
      (fun t ↦ colouredCoevClass ι ≫ MonoidalCategoryStruct.whiskerRight t _) hg.symm))
  let v : D.plus ⟶ D.plus := (colourModel kind D).evalHom g
  let y : (unit : M) ⟶ tensorObj D.plus D.minus :=
    (colourData kind D).hom (ColouredElbow.ins x)
  have i' : y ≅ D.coev ≫ tensorHom v (𝟙 D.minus) :=
    (evalPseudofunctor (colourModel kind D)).map₂Iso i
  have hw : Nonempty (y ≅
      D.coev ≫ tensorHom (D.strandPowers.pow (IntPowers.sign (kind x))) (𝟙 D.minus)) := by
    dsimp only [y]
    simp only [colourHom, ColouredElbow.forget]
    cases kind x
    · exact ⟨D.evLeftPower ≪≫
        whiskerLeftIso D.coev (tensorIso (Iso.refl _) D.partnerPowers.zero)⟩
    · exact ⟨D.evRightPower ≪≫
        whiskerLeftIso D.coev (tensorIso (Iso.refl _) D.partnerPowers.zero)⟩
  obtain ⟨j⟩ := hw
  have hz : MonoidalElbows.IsZigzag (C := ClassCategory M) (cls D.ev) (cls D.coev) :=
    isZigzag_cls ⟨D.cuspPlus⟩ ⟨D.cuspMinus⟩
  have h : cls D.coev ≫ MonoidalCategoryStruct.whiskerRight (cls v) (⟨D.minus⟩ : ClassCategory M) =
      cls D.coev ≫ MonoidalCategoryStruct.whiskerRight
        (cls (D.strandPowers.pow (IntPowers.sign (kind x)))) (⟨D.minus⟩ : ClassCategory M) :=
    cls_eq (i'.symm ≪≫ j)
  refine nonempty_iso ((zigzag_twist hz (cls v)).symm.trans ?_)
  refine Eq.trans ?_ (zigzag_twist hz _)
  exact congrArg (fun t ↦ _ ≫ MonoidalCategoryStruct.whiskerLeft _ (t ≫ _) ≫ _) h

end FreeFramed

open FreeFramed in
/-- Full rotations of the circles of fully dual data are identities, if pastings of cusps from a
circle of distinct colours to itself have identities as values. -/
theorem FullyDualData.rotate_circlePowers_full
    (hL : ∀ (ι : Type) [Fintype ι] (kind : ι → Bool) (w : List ι), w ≠ [] → w.Nodup →
      ∀ π : (colouredCusps ι).Paragraph (.comp (chain w) (.of .ev)) (.comp (chain w) (.of .ev)),
        (colourData kind D).eval₂ π = 𝟙 _) (q : ℤ) :
    D.circlePowers.rotate D.adjLeft (q - 1) q = 𝟙 _ := by
  obtain rfl | hq := eq_or_ne q 1
  · exact D.circlePowers.rotate_zero D.adjLeft 1
  let ι := Fin (q - 1).natAbs ⊕ Bool
  let kind : ι → Bool := Sum.elim (fun _ ↦ decide (1 < q)) fun _ ↦ false
  let w : List ι := (List.finRange (q - 1).natAbs).map Sum.inl
  have hw : w ≠ [] := fun e ↦ by
    have h := congrArg List.length e
    simp [w] at h
    omega
  have hn : w.Nodup := (List.nodup_finRange _).map Sum.inl_injective
  have hdeg : IntPowers.degree (w.map kind) = q - 1 := by
    have e : w.map kind = List.replicate (q - 1).natAbs (decide (1 < q)) := by
      simp [w, kind, List.eq_replicate_iff, List.map_map]
    rw [e, IntPowers.degree_replicate]
    rcases lt_or_gt_of_ne hq with hq' | hq'
    · rw [show decide (1 < q) = false by simp; omega]
      simp only [IntPowers.sign]
      omega
    · rw [show decide (1 < q) = true by simp; omega]
      simp only [IntPowers.sign]
      omega
  choose g hg using fun x ↦ Quotient.exists_rep (twistClass (ι := ι) x)
  let χ := fun x ↦ (nonempty_twist_chart D kind (hg x)).some
  have hkind : ∀ x, kind x = true → ∃ y z : ι, y ≠ z ∧ kind y = false ∧ kind z = false :=
    fun _ _ ↦ ⟨.inr false, .inr true, (fun e ↦ nomatch e), rfl, rfl⟩
  have h : -1 + q = IntPowers.degree (w.map kind) := by rw [hdeg]; ring
  obtain ⟨η, hη⟩ := exists_rotation kind D hg (hL ι kind) D.strandPowers D.partnerPowers χ
    D.partnerSlide_add hkind D.evLeftPower w [] (q := q) h (by rwa [List.append_nil])
  have key : ∀ {w' : List ι} (e : w' = w) (η : colourLoop (endWord g w) ⟶
      colourLoop (endWord g w')) (h' : -1 + q = IntPowers.degree (w'.map kind)),
      evalCell (colourModel kind D) η ≫
          (wordCircle kind D D.strandPowers D.partnerPowers χ D.partnerSlide_add D.evLeftPower w'
            h').hom =
        (wordCircle kind D D.strandPowers D.partnerPowers χ D.partnerSlide_add D.evLeftPower w
          h).hom := by
    intro w' e η h'
    subst e
    erw [evalCell_colourLoop kind D hg (hL ι kind) hw hn η, Category.id_comp]
  refine (cancel_epi (wordCircle kind D D.strandPowers D.partnerPowers χ D.partnerSlide_add
    D.evLeftPower w h).hom).1 ?_
  refine Eq.trans ?_ ((hη.symm.trans (key (List.append_nil w) η.hom _)).trans
    (Category.comp_id _).symm)
  exact congrArg (fun k ↦ _ ≫ D.circlePowers.rotate D.adjLeft k q) hdeg.symm

namespace FreeFramed

open Canon.SymmetricMonoidalBicategory

/-- In the free pair full rotations are identities, if pastings from sentences without
coevaluations, with distinct colours, to themselves act on plain circles by shuffles. -/
theorem rotate_universalData_full
    (hC : ∀ (ι : Type) [Fintype ι] (kind : ι → Bool) (g : Sentence (ColouredElbow ι) .unit .unit),
      IsCoevFree g → (sentenceColours g).Nodup → ∀ (k : ℕ) (θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k))),
        ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k ≅
            endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k,
          IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
            ((colourModel kind universalData).evalHom g ◁ σ.hom)) (q : ℤ) :
    universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _ :=
  universalData.rotate_circlePowers_full (fun ι _ kind ↦
    eval₂_chainCircle kind universalData fun g hg hn ↦ hC ι kind g hg hn 0) q

end FreeFramed

end CobordismLow
