import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.EvidentValues
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.GeneratedCharts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.PowerWords

/-!
# Plain circles as composites of circle operations

When the circles of chains are compared with circles of a framed Frobenius structure, shuffles of
plain circles are composites of circle operations in the charts. Products of circles of arbitrary
chains have isomorphisms to products of circles of nonempty chains followed by plain circles which
are such composites both ways.

## Main definitions

* `CobordismLow.FreeFramed.plainChart`, `productChartOf`: the charts.

## Main results

* `CobordismLow.FreeFramed.isGeneratedIn_of_isShuffle`.
* `CobordismLow.FreeFramed.exists_plain_circles_last`.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory MonoidalCategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
open FramedFrobenius (IsGeneratedIn)

universe w v u

variable {ι : Type}

universe v' u' in
/-- An endomorphism read through two isomorphisms one after the other. -/
theorem conj_reverse {C : Type u'} [Category.{v'} C] {X Y Z : C} (r : X ≅ Y) (t : Y ≅ Z)
    {g : X ⟶ X} {h : Y ⟶ Y} (hg : g ≫ r.hom = r.hom ≫ h) :
    (r ≪≫ t).inv ≫ g ≫ (r ≪≫ t).hom = t.inv ≫ h ≫ t.hom := by
  simp [reassoc_of% hg]

universe v' u' in
/-- An endomorphism with one more factor behind, read with that factor in front. -/
theorem conj_behind {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    {P L x A : C} (a : x ≅ A) (r : P ≅ L) (g : P ⟶ P) :
    (β_ P x ≪≫ (a ⊗ᵢ r)).inv ≫ g ▷ x ≫ (β_ P x ≪≫ (a ⊗ᵢ r)).hom =
      A ◁ (r.inv ≫ g ≫ r.hom) := by
  simp only [Iso.trans_inv, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
    MonoidalCategory.tensorIso_inv, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, Iso.inv_hom_id_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Iso.inv_hom_id, id_tensorHom]

universe v' u' in
/-- An automorphism read as an involution has its inverse read as the involution. -/
theorem inv_read_involution {C : Type u'} [Category.{v'} C] {X Y : C} (r : X ≅ Y) (g : X ≅ X)
    {h : Y ⟶ Y} (hg : g.hom ≫ r.hom = r.hom ≫ h) (hh : h ≫ h = 𝟙 Y) :
    g.inv ≫ r.hom = r.hom ≫ h := by
  rw [Iso.inv_comp_eq, reassoc_of% hg, hh, Category.comp_id]

/-- The circle of a chain as a sentence. -/
abbrev circleSentence (l : List ι) : Sentence (ColouredElbow ι) .unit .unit :=
  .comp (chain l) (.of .ev)

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {J : (colouredPresentation ι).Model M} {F : FramedFrobenius ((unit : M) ⟶ unit)}
  {d : List ι → ℤ} (c : ∀ l : List ι, J.evalHom (circleSentence l) ≅ F.X (d l))

/-- The chart of a tensor power of the plain circle. -/
def tensorPowerChart : ∀ k, tensorPow (J.evalHom (plainCircle (ι := ι))) k ≅
    F.legsObj (List.replicate k (d []))
  | 0 => Iso.refl _
  | k + 1 => c [] ⊗ᵢ tensorPowerChart k

/-- The chart of a power of the plain circle, read backwards. -/
def plainChart (k : ℕ) : endoPow (J.evalHom (plainCircle (ι := ι))) k ≅
    F.legsObj (List.replicate k (d [])) :=
  powReverse _ k ≪≫ tensorPowerChart c k

/-- The chart of the value of a power of the plain circle. -/
def plainValueChart (k : ℕ) :
    J.evalHom (powSentence (plainCircle (ι := ι)) k) ≅ F.legsObj (List.replicate k (d [])) :=
  eqToIso (eval_powSentence _ _ k) ≪≫ plainChart c k

/-- The chart of a product of chains followed by plain circles. -/
def productChartOf (ls : List (List ι)) (k : ℕ) :
    J.evalHom (chainsProduct ls k) ≅ F.legsObj (ls.map d ++ List.replicate k (d [])) :=
  (circlesChart c ls ⊗ᵢ plainValueChart c k) ≪≫ F.legsAppend _ _

/-- A power of the plain circle with one more factor. -/
theorem plainChart_succ (k : ℕ) :
    (plainChart c (k + 1)).hom = (β_ _ _).hom ≫ ((c []).hom ⊗ₘ (plainChart c k).hom) := by
  change ((powReverse _ k).hom ▷ _ ≫ (β_ _ _).hom) ≫ ((c []).hom ⊗ₘ (tensorPowerChart c k).hom) =
    (β_ _ _).hom ≫ ((c []).hom ⊗ₘ (powReverse _ k).hom ≫ (tensorPowerChart c k).hom)
  rw [BraidedCategory.braiding_naturality_left, Category.assoc, whiskerLeft_comp_tensorHom]

/-- The value of a power of the plain circle with one more factor. -/
theorem plainValueChart_succ (k : ℕ) :
    (plainValueChart c (k + 1)).hom =
      (β_ _ _).hom ≫ ((c []).hom ⊗ₘ (plainValueChart c k).hom) := by
  have key : ∀ {P Q x : (unit : M) ⟶ unit} (h : P = Q) {A B : (unit : M) ⟶ unit} (a : x ⟶ A)
      (b : Q ⟶ B), eqToHom (congrArg (· ≫ x) h) ≫ (β_ Q x).hom ≫ (a ⊗ₘ b) =
        (β_ P x).hom ≫ (a ⊗ₘ eqToHom h ≫ b) := by
    intro P Q x h A B a b
    subst h
    simp
  refine (congrArg (eqToHom (eval_powSentence (fun {a b} => J.hom) plainCircle (k + 1)) ≫ ·)
    (plainChart_succ c k)).trans ?_
  exact key (eval_powSentence _ _ k) _ _

/-- Shuffles of plain circles are composites of exchanges in the charts. -/
theorem isGeneratedIn_of_isShuffle {k : ℕ}
    {σ : endoPow (J.evalHom (plainCircle (ι := ι))) k ≅
      endoPow (J.evalHom (plainCircle (ι := ι))) k}
    (h : IsShuffle _ σ) :
    IsGeneratedIn F (plainChart c k) (plainChart c k) σ.hom ∧
      IsGeneratedIn F (plainChart c k) (plainChart c k) σ.inv := by
  induction h with
  | refl n => exact ⟨.of_hom_eq (Category.id_comp _), .of_hom_eq (Category.id_comp _)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih ih' => exact ⟨ih.1.comp ih'.1, ih'.2.comp ih.2⟩
  | braid n =>
    have hb : ∀ g, g ≫ (powReverse _ (n + 2)).hom = (powReverse _ (n + 2)).hom ≫
        tensorCrossing (J.evalHom (plainCircle (ι := ι))) (J.evalHom plainCircle)
          (tensorPow (J.evalHom plainCircle) n) →
        IsGeneratedIn F (plainChart c (n + 2)) (plainChart c (n + 2)) g := by
      intro g hg
      have h := IsGeneratedIn.head (F := F) (c []) (c []) (tensorPowerChart c n)
      change F.Generated _ _ _
      rw [show plainChart c (n + 2) = powReverse _ (n + 2) ≪≫ tensorPowerChart c (n + 2) from rfl,
        conj_reverse _ _ hg]
      exact h
    exact ⟨hb _ (powBraiding_powReverse _ n), hb _ (inv_read_involution _ (powBraiding _ n)
      (powBraiding_powReverse _ n) (tensorCrossing_tensorCrossing _ _ _))⟩
  | @succ n θ _ ih =>
    have key : ∀ g, IsGeneratedIn F (plainChart c n) (plainChart c n) g →
        IsGeneratedIn F (plainChart c (n + 1)) (plainChart c (n + 1))
          (g ▷ J.evalHom (plainCircle (ι := ι))) := by
      intro g hg
      have hchart : (β_ _ _ ≪≫ (c [] ⊗ᵢ plainChart c n)) = plainChart c (n + 1) :=
        Iso.ext (plainChart_succ c n).symm
      rw [← hchart]
      change F.Generated _ _ _
      exact (conj_behind (c []) (plainChart c n) g).symm ▸ FramedFrobenius.Generated.lift _ hg
    exact ⟨key _ ih.1, key _ ih.2⟩

/-- The value of an inverse braiding is the braiding the other way. -/
theorem evalCell_endUnitBraiding_inv (J : (colouredPresentation ι).Model M)
    (f g : (unit : ColouredFree ι) ⟶ unit) :
    evalCell J (endUnitBraiding f g).inv =
      (endUnitBraiding (B := M) (J.evalHom g) (J.evalHom f)).hom := by
  have h : (endUnitBraiding f g).inv = (endUnitBraiding g f).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding f g).symm
  rw [h]
  exact evalCell_endUnitBraiding J g f

/-- Products of circles of chains are, by cells which are composites of circle operations both
ways, products of circles of nonempty chains followed by plain circles. -/
theorem exists_plain_circles_last : ∀ ls : List (List ι),
    ∃ (L : List (List ι)) (k : ℕ)
      (e : circlesHom ls ≅ (chainsProduct L k : (unit : ColouredFree ι) ⟶ unit)),
      (∀ l ∈ L, l ≠ []) ∧ L.flatten = ls.flatten ∧
        IsGeneratedIn F (circlesChart c ls) (productChartOf c L k) (evalCell J e.hom) ∧
        IsGeneratedIn F (productChartOf c L k) (circlesChart c ls) (evalCell J e.inv)
  | [] => by
    have h := IsGeneratedIn.empty (F := F) (plainValueChart c 0)
      ((Category.id_comp _).trans (Category.id_comp _))
    exact ⟨[], 0, (Bicategory.leftUnitor (circlesHom ([] : List (List ι)))).symm, by simp, rfl,
      h.1, h.2⟩
  | (a :: l) :: ls => by
    obtain ⟨L, k, e, hne, hflat, he, he'⟩ := exists_plain_circles_last ls
    let x : (unit : ColouredFree ι) ⟶ unit := chainCircle (a :: l)
    have h := IsGeneratedIn.assoc (c (a :: l)) (circlesChart c L) (plainValueChart c k)
    refine ⟨(a :: l) :: L, k, Bicategory.whiskerLeftIso x e ≪≫ (Bicategory.associator x
        (circlesHom L) (powSentence plainCircle k)).symm,
      List.forall_mem_cons.2 ⟨List.cons_ne_nil _ _, hne⟩, by simp [hflat], ?_, ?_⟩
    · exact ((he.lift (c (a :: l))).comp h.1).of_eq
        ((evalCell_comp J _ _).trans (congrArg (· ≫ _) (evalCell_whiskerLeft J _ _)))
    · exact (h.2.comp (he'.lift (c (a :: l)))).of_eq
        ((evalCell_comp J _ _).trans (congrArg (_ ≫ ·) (evalCell_whiskerLeft J _ _)))
  | [] :: ls => by
    obtain ⟨L, k, e, hne, hflat, he, he'⟩ := exists_plain_circles_last ls
    let x : (unit : ColouredFree ι) ⟶ unit := chainCircle []
    let C : (unit : ColouredFree ι) ⟶ unit := circlesHom L
    let P : (unit : ColouredFree ι) ⟶ unit := powSentence plainCircle k
    let t := (Bicategory.associator x C P).symm ≪≫
      Bicategory.whiskerRightIso (endUnitBraiding x C) P ≪≫ Bicategory.associator C x P
    have h₁ := IsGeneratedIn.past (c []) (circlesChart c L) (plainValueChart c k)
    have h₂ := IsGeneratedIn.behind (c []) (circlesChart c L) (plainValueChart c (k + 1))
      (plainValueChart_succ c k)
    have v : evalCell J t.hom = tensorCrossing (J.evalHom (circleSentence []))
        (J.evalHom (chainCircles L)) (J.evalHom (powSentence plainCircle k)) :=
      (evalCell_comp J _ _).trans (congrArg (_ ≫ ·) ((evalCell_comp J _ _).trans
        (congrArg (· ≫ _) ((evalCell_whiskerRight J _ _).trans
          (congrArg (Bicategory.whiskerRight · _) (evalCell_endUnitBraiding J _ _))))))
    have v' : evalCell J t.inv = tensorCrossing (J.evalHom (chainCircles L))
        (J.evalHom (circleSentence [])) (J.evalHom (powSentence plainCircle k)) := by
      refine (evalCell_comp J _ _).trans ((congrArg (· ≫ _) (evalCell_comp J _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (· ≫ _)
          ((evalCell_whiskerRight J _ _).trans (congrArg (Bicategory.whiskerRight · _) ?_))))))
      exact evalCell_endUnitBraiding_inv J _ _
    refine ⟨L, k + 1, Bicategory.whiskerLeftIso x e ≪≫ t ≪≫
      Bicategory.whiskerLeftIso C (endUnitBraiding x P), hne, by simp [hflat], ?_, ?_⟩
    · exact ((he.lift (c [])).comp (h₁.1.comp h₂.1)).of_eq ((evalCell_comp J _ _).trans
        (congrArg₂ (· ≫ ·) (evalCell_whiskerLeft J _ _) ((evalCell_comp J _ _).trans
          (congrArg₂ (· ≫ ·) v ((evalCell_whiskerLeft J _ _).trans
            (congrArg (Bicategory.whiskerLeft _ ·) (evalCell_endUnitBraiding J _ _)))))))
    · exact ((h₂.2.comp h₁.2).comp (he'.lift (c []))).of_eq ((evalCell_comp J _ _).trans
        (congrArg₂ (· ≫ ·) ((evalCell_comp J _ _).trans (congrArg₂ (· ≫ ·)
          ((evalCell_whiskerLeft J _ _).trans (congrArg (Bicategory.whiskerLeft _ ·)
            (evalCell_endUnitBraiding_inv J _ _))) v')) (evalCell_whiskerLeft J _ _)))

end CobordismLow.FreeFramed
