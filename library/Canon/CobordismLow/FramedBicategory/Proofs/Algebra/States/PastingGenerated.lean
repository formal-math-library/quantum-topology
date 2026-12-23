import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.CircleShuffles
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ColourCells

/-!
# Pastings of chains as composites of circle operations

A pasting of cusps between chains lifts to a pasting between products of coloured loops of words of
distinct colours. If the automorphisms of coloured sentences without coevaluations act on plain
circles alone by shuffles and rotations of chains are rotations of circles, it is a composite of
circle operations in the charts of the chains.

## Main definitions

* `CobordismLow.FreeFramed.coloursChart`: charts of products of coloured loops.

## Main results

* `CobordismLow.FreeFramed.generated_of_colouring`: pastings from a chain with a colouring by
  distinct colours are composites of circle operations.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory MonoidalCategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
open FramedFrobenius (IsGeneratedIn)

universe v u in
/-- Charts and morphisms which are the same up to the names of their objects. -/
theorem isGeneratedIn_of_heq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] {F : FramedFrobenius C} {X X' Y Y' : C} {ps ps' qs qs' : List ℤ}
    (hX : X = X') (hY : Y = Y') (hp : ps = ps') (hq : qs = qs') {i : X ≅ F.legsObj ps}
    {i' : X' ≅ F.legsObj ps'} {j : Y ≅ F.legsObj qs} {j' : Y' ≅ F.legsObj qs'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hi : HEq i.hom i'.hom) (hj : HEq j.hom j'.hom) (hf : HEq f f')
    (h : IsGeneratedIn F i j f) : IsGeneratedIn F i' j' f' := by
  subst hX hY hp hq
  obtain rfl := Iso.ext (eq_of_heq hi)
  obtain rfl := Iso.ext (eq_of_heq hj)
  obtain rfl := eq_of_heq hf
  exact h

universe v u in
/-- Tensor products of charts which are the same up to the names of their objects. -/
theorem tensorHom_heq {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' Y Y' A A' B B' : C}
    (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : A ⟶ B} {g' : A' ⟶ B'} (hf : HEq f f') (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst hX hY hA hB
  rw [eq_of_heq hf, eq_of_heq hg]

universe v u in
/-- A chart through a change of objects, read after the change. -/
theorem trans_conj {C : Type u} [Category.{v} C] {X X' Y Y' A B : C} (μ : X ≅ Y) (μ' : X' ≅ Y')
    (i : Y ≅ A) (j : Y' ≅ B) (η : Y ⟶ Y') :
    (μ ≪≫ i).inv ≫ (μ.hom ≫ η ≫ μ'.inv) ≫ (μ' ≪≫ j).hom = i.inv ≫ η ≫ j.hom := by
  simp

variable {ι : Type} {kind : ι → Bool} {F : FramedFrobenius ((unit : presentation.Free) ⟶ unit)}
  {W : IntPowers posPt} {r : rightTwist ≅ W.pow 1} {s : leftTwist ≅ W.pow (-1)}
  {γ : ∀ q : ℤ, loopHom (W.pow q) ≅ F.X (q + 1)}
  {loops : List ι → Sentence (ColouredElbow ι) .unit .unit}

/-- The degree of the circle of a list of colours. -/
abbrev colourDegree (kind : ι → Bool) (l : List ι) : ℤ :=
  IntPowers.degree (l.map kind) + 1

variable (hloop : ∀ l, forgetColours kind (loops l) = wordLoop (l.map kind))

include hloop in
/-- The value of a coloured loop is the loop of its word. -/
theorem evalHom_loops (l : List ι) :
    (colourData kind universalData).evalHom (loops l) = wordLoop (l.map kind) :=
  (evalHom_colourData (by rw [hloop]; exact normalise_wordLoop _)).trans (hloop l)

variable (F W r s γ)

/-- The chart of the value of a coloured loop. -/
def loopValueChart (l : List ι) :
    (colourModel kind universalData).evalHom (loops l) ≅ F.X (colourDegree kind l) :=
  eqToIso (evalHom_loops hloop l) ≪≫ loopChart F W r s γ (l.map kind)

/-- The chart of the value of a product of coloured loops. -/
def coloursChart : ∀ ls : List (List ι),
    (colourModel kind universalData).evalHom (coloursProduct loops ls) ≅
      F.legsObj (ls.map (colourDegree kind))
  | [] => Iso.refl _
  | l :: ls => MonoidalCategory.tensorIso (loopValueChart F W r s γ hloop l) (coloursChart ls)

variable (m : ∀ l : List ι, chainCircle l ≅ (loops l : (unit : ColouredFree ι) ⟶ unit))

/-- The chart of the value of the circle of a chain, through its coloured loop. -/
def chainValueChart (l : List ι) :
    (colourModel kind universalData).evalHom (circleSentence l) ≅ F.X (colourDegree kind l) :=
  (evalPseudofunctor (colourModel kind universalData)).map₂Iso (m l) ≪≫
    loopValueChart F W r s γ hloop l

/-- A product of circles of chains is one of coloured loops. -/
def coloursIso : ∀ ls : List (List ι),
    circlesHom ls ≅ (coloursProduct loops ls : (unit : ColouredFree ι) ⟶ unit)
  | [] => Iso.refl _
  | l :: ls => Bicategory.whiskerRightIso (m l) (circlesHom ls) ≪≫
      Bicategory.whiskerLeftIso (loops l : (unit : ColouredFree ι) ⟶ unit) (coloursIso ls)

variable {F W r s γ}

/-- The chart of circles of chains is that of coloured loops after the comparison. -/
theorem circlesChart_eq : ∀ ls : List (List ι),
    circlesChart (chainValueChart F W r s γ hloop m) ls =
      (evalPseudofunctor (colourModel kind universalData)).map₂Iso (coloursIso m ls) ≪≫
        coloursChart F W r s γ hloop ls
  | [] => by
    ext
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (evalCell_id _ _).symm)
  | l :: ls => by
    ext
    let J := colourModel kind universalData
    let E := (evalPseudofunctor J).map₂Iso (coloursIso m ls)
    let M := (evalPseudofunctor J).map₂Iso (m l)
    have h : (evalPseudofunctor J).map₂ (coloursIso m (l :: ls)).hom = M.hom ⊗ₘ E.hom :=
      ((evalCell_comp J _ _).trans (congrArg₂ (· ≫ ·) (evalCell_whiskerRight J _ _)
        (evalCell_whiskerLeft J _ _))).trans (MonoidalCategory.tensorHom_def _ _).symm
    refine (congrArg (fun e => (chainValueChart F W r s γ hloop m l).hom ⊗ₘ Iso.hom e)
      (circlesChart_eq ls)).trans ?_
    exact (tensorHom_comp_tensorHom _ _ _ _).symm.trans (congrArg (· ≫ _) h.symm)

/-- The chart of coloured loops is the chart of the chain under them. -/
theorem coloursChart_heq : ∀ ls : List (List ι),
    HEq (coloursChart F W r s γ hloop ls).hom
      (chainChart F W r s γ (ls.map (List.map kind))).hom
  | [] => HEq.rfl
  | l :: ls => by
    refine tensorHom_heq ?_ ?_ ?_ ?_ ?_ (coloursChart_heq ls)
    · exact evalHom_loops hloop l
    · rfl
    · exact (evalHom_colourData (normalise_coloursProduct hloop ls)).trans
        (forgetColours_coloursProduct hloop ls)
    · exact congrArg F.legsObj (List.map_map (l := ls) (f := List.map kind)
        (g := fun w => IntPowers.degree w + 1)).symm
    · exact eqToHom_comp_heq _ (evalHom_loops hloop l)

include hloop in
/-- A pasting of cusps from a chain coloured by distinct colours is a composite of circle
operations in the charts, if pastings of such coloured sentences are shuffles of plain circles and
rotations of chains are rotations of circles. -/
theorem generated_of_colouring [Fintype ι] (hcol : ∀ l, sentenceColours (loops l) = l)
    (hC : ∀ (k : ℕ) (g : Sentence (ColouredElbow ι) .unit .unit), IsCoevFree g →
      (sentenceColours g).Nodup → ∀ θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k)),
        ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k ≅
            endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k,
          IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
            (Bicategory.whiskerLeft ((colourModel kind universalData).evalHom g) σ.hom))
    (hR : ∀ a b : List ι, ∃ (R : chainCircle (a ++ b) ≅ chainCircle (b ++ a)) (n : ℤ)
      (h : colourDegree kind (a ++ b) = colourDegree kind (b ++ a)),
      (chainValueChart F W r s γ hloop m (a ++ b)).inv ≫
          evalCell (colourModel kind universalData) R.hom ≫
            (chainValueChart F W r s γ hloop m (b ++ a)).hom =
        F.spin (colourDegree kind (a ++ b)) n ≫ eqToHom (congrArg F.X h))
    {ls : List (List ι)} (hls : ls.flatten.Nodup) {ws' : List (List Bool)}
    (π : chainHom (ls.map (List.map kind)) ≅ chainHom ws') (hπ : IsPastingIso cusps π) :
    F.Generated (chainDegrees (ls.map (List.map kind))) (chainDegrees ws')
      ((chainChart F W r s γ (ls.map (List.map kind))).inv ≫ π.hom ≫
        (chainChart F W r s γ ws').hom) := by
  classical
  choose R hR using hR
  let J := colourModel kind universalData
  let c := chainValueChart F W r s γ hloop m
  obtain ⟨ls', π', rfl, hperm, hval⟩ := exists_coloured_pasting hloop hcol ls hπ.hom
  obtain ⟨L, k, e, hne, hflat, he, -⟩ := exists_plain_circles_last c ls
  obtain ⟨L', k', e', hne', hflat', -, he'⟩ := exists_plain_circles_last c ls'
  let η : Quiver.Hom (V := (unit : ColouredFree ι) ⟶ unit) (coloursProduct loops ls)
      (coloursProduct loops ls') :=
    Free.cellMk (P := colouredPresentation ι) π'
  let q := (coloursIso m ls).hom ≫ η ≫ (coloursIso m ls').inv
  obtain ⟨θ, hθ⟩ := Quotient.exists_rep (e.inv ≫ q ≫ e'.hom)
  have hnd : L.flatten.Nodup := hflat ▸ hls
  obtain rfl := (eq_and_rotations_of_paragraph hnd hne hne' θ).1
  obtain ⟨σ, ev, hσ, hev, hθ'⟩ := exists_shuffle_comp_evident (R := R) J (hC k) hnd hne hne' θ
  have hgen : IsGeneratedIn F (circlesChart c L) (circlesChart c L') (evalCell J ev.hom) :=
    hev.generated c hR
  have hmid : IsGeneratedIn F ((circlesChart c L ⊗ᵢ plainChart c k) ≪≫ F.legsAppend _ _)
      ((circlesChart c L' ⊗ᵢ plainChart c k) ≪≫ F.legsAppend _ _)
      (Bicategory.whiskerLeft (J.evalHom (chainCircles L)) σ.hom ≫
        Bicategory.whiskerRight (evalCell J ev.hom) (endoPow (J.evalHom plainCircle) k)) :=
    (((IsGeneratedIn.of_hom_eq (Category.id_comp _)).tensor
      (isGeneratedIn_of_isShuffle c hσ).1).of_eq (MonoidalCategory.id_tensorHom
        (C := (unit : presentation.Free) ⟶ unit) _ _).symm).comp
      ((IsGeneratedIn.tensor (C := (unit : presentation.Free) ⟶ unit) hgen
          (IsGeneratedIn.of_hom_eq (Category.id_comp _))).of_eq
        (MonoidalCategory.tensorHom_id (C := (unit : presentation.Free) ⟶ unit) (evalCell J ev.hom)
          (endoPow (J.evalHom (plainCircle (ι := ι))) k)).symm)
  have hpow : J.evalHom (powSentence (plainCircle (ι := ι)) k) =
      endoPow (J.evalHom (plainCircle (ι := ι))) k := eval_powSentence _ _ k
  have hchart : ∀ L : List (List ι), HEq ((circlesChart c L ⊗ᵢ plainChart c k) ≪≫
      F.legsAppend _ _).hom (productChartOf c L k).hom := by
    intro L
    have key : ∀ {X P Q A B Z : (unit : presentation.Free) ⟶ unit} (h : P = Q) (i : X ≅ A)
        (j : Q ≅ B) (t : A ⊗ B ≅ Z),
        HEq ((i ⊗ᵢ j) ≪≫ t).hom ((i ⊗ᵢ (eqToIso h ≪≫ j)) ≪≫ t).hom := by
      intro X P Q A B Z h i j t
      subst h
      simp
    exact key hpow _ _ _
  have hobj : ∀ L : List (List ι), J.evalHom (chainCircles L) ⊗
      endoPow (J.evalHom (plainCircle (ι := ι))) k = J.evalHom (chainsProduct L k) :=
    fun L => congrArg (J.evalHom (chainCircles L) ≫ ·) hpow.symm
  have hM : IsGeneratedIn F (productChartOf c L k) (productChartOf c L' k)
      (evalCell J (e.inv ≫ q ≫ e'.hom)) :=
    isGeneratedIn_of_heq (hobj L) (hobj L') rfl rfl (hchart L) (hchart L')
      ((heq_of_eq (congrArg (evalCell J) hθ).symm).trans hθ').symm hmid
  have hq : IsGeneratedIn F (circlesChart c ls) (circlesChart c ls') (evalCell J q) := by
    refine ((he.comp hM).comp he').of_eq ?_
    rw [← evalCell_comp, ← evalCell_comp]
    exact congrArg (evalCell J) (by simp)
  have hcolours : IsGeneratedIn F (coloursChart F W r s γ hloop ls)
      (coloursChart F W r s γ hloop ls') (J.eval₂ π') := by
    have h := hq
    rw [circlesChart_eq hloop m ls, circlesChart_eq hloop m ls'] at h
    have hqe : evalCell J q = ((evalPseudofunctor J).map₂Iso (coloursIso m ls)).hom ≫ J.eval₂ π' ≫
        ((evalPseudofunctor J).map₂Iso (coloursIso m ls')).inv :=
      (evalCell_comp J _ _).trans (congrArg (_ ≫ ·) (evalCell_comp J _ _))
    rw [hqe] at h
    exact Eq.mp (congrArg (F.Generated _ _) (trans_conj _ _ _ _ _)) h
  exact isGeneratedIn_of_heq
    ((evalHom_colourData (normalise_coloursProduct hloop ls)).trans
      (forgetColours_coloursProduct hloop ls))
    ((evalHom_colourData (normalise_coloursProduct hloop ls')).trans
      (forgetColours_coloursProduct hloop ls'))
    (List.map_map (l := ls) (f := List.map kind) (g := fun w => IntPowers.degree w + 1)).symm
    (List.map_map (l := ls') (f := List.map kind) (g := fun w => IntPowers.degree w + 1)).symm
    (coloursChart_heq hloop ls) (coloursChart_heq hloop ls')
    hval hcolours

end CobordismLow.FreeFramed
