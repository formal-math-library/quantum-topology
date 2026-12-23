/-
The models of the layers on the varieties of Cautis and Kamnitzer.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Heights
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerInstance
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerObjects

/-!
# The models of the layers on the varieties of Cautis and Kamnitzer

The models are made by caps from the shifts and twists of the point.  They are bounded coherent
and closed under shifts and twists; exchanges of heights and zigzags are isomorphisms at them, the
resolutions of a crossing keep them, and the values of those without strands are lines.

## Main results

* `CautisKamnitzer.layerStepFunctor_additive`
* `CautisKamnitzer.isBoundedCoherent_of_isModel`
* `CautisKamnitzer.layerFunctors_hasMoves`, `CautisKamnitzer.exists_span_rowValue`
* `CautisKamnitzer.isModel_still`, `CautisKamnitzer.isModel_turn`
* `CautisKamnitzer.good_layerStep`: layers keep objects with bounded coherent components.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open Diagram.FlatWord (afterStep)
open Diagram.FlatWord.FlatFunctors (IsDegenerate)

open ZeroObject

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

theorem guardedFunctor_additive {A B : Type*} [Category* A] [Category* B] [HasZeroObject B]
    [Preadditive A] [Preadditive B] {p : Prop} [Decidable p] (F : p → A ⥤ B)
    (hF : ∀ h, (F h).Additive) : (guardedFunctor p F).Additive := by
  unfold guardedFunctor
  split
  · exact hF _
  · exact ⟨fun {_ _ _ _} => (isZero_zero B).eq_of_src _ _⟩

instance rowTransform_additive (n m : ℕ) (K : ∀ (hn : n ≤ N) (hm : m ≤ N),
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules) :
    (rowTransform w N n m K).Additive where
  map_add {X Y f g} := funext fun h' => by
    have := guardedFunctor_additive
      (fun h : n < N => rowEval w N n h ⋙ kernelTransform w (K h.le h'.down.le)) fun h => by
        have : (rowEval w N n h).Additive := ⟨fun {_ _ _ _} => rfl⟩
        exact inferInstanceAs (_ ⋙ _).Additive
    exact (guardedFunctor (n < N)
      fun h : n < N => rowEval w N n h ⋙ kernelTransform w (K h.le h'.down.le)).map_add

/-- The functors of the layers are additive. -/
instance layerStepFunctor_additive (s : LayerStep) (n : ℕ) :
    (layerStepFunctor w N s n).Additive :=
  rowTransform_additive w _ _ _

/-- The rows that do not fit are degenerate. -/
theorem isDegenerate_rowCategory {n : ℕ} (h : N ≤ n) : IsDegenerate (RowCategory w N) n :=
  fun _ _ => ⟨Pi.isoMk fun h' => absurd h'.down (not_lt.2 h)⟩

/-- An isomorphism of the objects of a row that fits. -/
def rowIso {n : ℕ} (h : n < N) {X Y : RowCategory w N n} (e : X ⟨h⟩ ≅ Y ⟨h⟩) : X ≅ Y :=
  Pi.isoMk fun _ => e

theorem layerKernel_cap {n i : ℕ} (hi : i ≤ n) (hn : n ≤ N) (hn₂ : n + 2 ≤ N) :
    layerKernel w N (.inl (false, i)) n hn hn₂ = capKernel w hn hn₂ ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dif_pos (Nat.lt_succ_of_le hi)

theorem layerKernel_cup {n i : ℕ} (hi : i ≤ n) (hn₂ : n + 2 ≤ N) (hn : n ≤ N) :
    layerKernel w N (.inl (true, i)) (n + 2) hn₂ hn =
      cupKernel w hn₂ hn ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dif_pos (Nat.lt_succ_of_le hi)

theorem layerKernel_resolution {n i : ℕ} (t e : Bool) (hi : i ≤ n) (hn₂ : n + 2 ≤ N) :
    layerKernel w N (.inr ((t, e), i)) (n + 2) hn₂ hn₂ =
      resolutionKernel w hn₂ t e ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dif_pos (Nat.lt_succ_of_le hi)

/-- A layer at an object of a row that fits. -/
def layerStepObjIso (s : LayerStep) {n : ℕ} (hn : n < N) (hm : afterLayer s n < N)
    {K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (hK : layerKernel w N s n hn.le hm.le = K) (X : RowCategory w N n) :
    (layerStepFunctor w N s n).obj X ⟨hm⟩ ≅ (kernelTransform w K).obj (X ⟨hn⟩) :=
  (layerStepEvalIso w N s hn hm).app X ≪≫ eqToIso (by rw [hK]; rfl)

variable (hN : 0 < N)

/-- A maximum puts a cap under an object of a row. -/
def pairUpObjIso {n i : ℕ} (hi : i ≤ n) (hn : n < N) (hn₂ : n + 2 < N) (X : RowCategory w N n) :
    ((layerFunctors w hN).flat.pairUp i n).obj X ⟨hn₂⟩ ≅
      (capTransform w hn.le hn₂.le ⟨i, Nat.lt_succ_of_le hi⟩).obj (X ⟨hn⟩) :=
  layerStepObjIso w (.inl (false, i)) hn hn₂ (layerKernel_cap w hi hn.le hn₂.le) X

/-- A minimum puts a cup under an object of a row. -/
def pairDownObjIso {n i : ℕ} (hi : i ≤ n) (hn₂ : n + 2 < N) (hn : n < N)
    (X : RowCategory w N (n + 2)) :
    ((layerFunctors w hN).flat.pairDown i n).obj X ⟨hn⟩ ≅
      (cupTransform w hn₂.le hn.le ⟨i, Nat.lt_succ_of_le hi⟩).obj (X ⟨hn₂⟩) :=
  layerStepObjIso w (.inl (true, i)) hn₂ hn (layerKernel_cup w hi hn₂.le hn.le) X

/-- **Models are bounded coherent.** -/
theorem isBoundedCoherent_of_isModel {n : ℕ} {X : RowCategory w N n}
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) :
    ∀ hn : n < N, isBoundedCoherent _ (X ⟨hn⟩) := by
  induction hX with
  | @base X Y hX hY =>
    intro hn
    obtain ⟨s, t, ⟨e⟩⟩ := hX
    obtain ⟨f⟩ := hY
    exact (isBoundedCoherent _).prop_of_iso
      ((Pi.eval (rowModules w N 0) ⟨hn⟩).mapIso f ≪≫ e).symm
      (isBoundedCoherent_shiftTwist_unit w s t)
  | @pairUp n i X Y _ hi hY ih =>
    intro hn
    obtain ⟨f⟩ := hY
    exact (isBoundedCoherent _).prop_of_iso
      ((Pi.eval (rowModules w N (n + 2)) ⟨hn⟩).mapIso f ≪≫
        pairUpObjIso w hN hi (by omega) hn X).symm
      (isBoundedCoherent_capTransform w _ _ _ (ih (by omega)))

/-- The shifts and twists of the rows. -/
abbrev rowShiftTwist (s t : ℤ) (n : ℕ) : RowCategory w N n ⥤ RowCategory w N n :=
  Functor.pi fun h => (chartDiagram h.down.le 2 w).shiftTwist s t

/-- Shifts and twists keep models. -/
theorem isModel_shiftTwist (s t : ℤ) {n : ℕ} {X : RowCategory w N n}
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) :
    (layerFunctors w hN).IsModel (pointBase w hN) n ((rowShiftTwist w s t n).obj X) := by
  refine FlatWord.FlatFunctors.IsModel.map_of_commutes (F := (layerFunctors w hN).flat)
    (Base := pointBase w hN) (rowShiftTwist w s t) ?_ ?_ hX
  · rintro Y ⟨a, b, ⟨e⟩⟩
    exact ⟨a + s, b + t, ⟨(GradedRingDiagram.shiftTwist _ s t).mapIso e ≪≫
      (shiftTwistAddIso _ rfl rfl).app _⟩⟩
  · intro n i Y _ hi
    by_cases hn : n + 2 < N
    · have hn₀ : n < N := by omega
      obtain ⟨e⟩ := nonempty_capTransform_shiftTwist w hn₀.le hn.le
        ⟨i, Nat.lt_succ_of_le hi⟩ s t (Y ⟨hn₀⟩)
      exact ⟨rowIso w hn ((GradedRingDiagram.shiftTwist _ s t).mapIso
          (pairUpObjIso w hN hi hn₀ hn Y) ≪≫ e.symm ≪≫
        (pairUpObjIso w hN hi hn₀ hn ((rowShiftTwist w s t n).obj Y)).symm)⟩
    · exact isDegenerate_rowCategory w (not_lt.1 hn) _ _

/-- **Exchanges of heights and zigzags at models.** -/
theorem layerFunctors_hasMoves : (layerFunctors w hN).flat.HasMoves (pointBase w hN) where
  upUp {n i j X} _ hij hj := by
    by_cases hn : n + 2 + 2 < N
    · have hn₀ : n < N := by omega
      have hn₂ : n + 2 < N := by omega
      obtain ⟨e⟩ := nonempty_capTransform_capTransform w hn₀.le hn₂.le hn.le
        ⟨i, by omega⟩ ⟨j, by omega⟩ hij (X ⟨hn₀⟩)
      exact ⟨rowIso w hn (pairUpObjIso w hN (by omega) hn₂ hn _ ≪≫
        (capTransform w hn₂.le hn.le _).mapIso (pairUpObjIso w hN (by omega) hn₀ hn₂ X) ≪≫ e ≪≫
        ((capTransform w hn₂.le hn.le ⟨i, by omega⟩).mapIso
          (pairUpObjIso w hN hj hn₀ hn₂ X)).symm ≪≫
        (pairUpObjIso w hN (by omega) hn₂ hn _).symm)⟩
    · exact isDegenerate_rowCategory w (not_lt.1 hn) _ _
  downUpLeft {m i j X} _ hij hj hdeg := by
    have hn : m + 2 + 2 < N := not_le.1 fun h => hdeg (isDegenerate_rowCategory w h)
    have hn₀ : m < N := by omega
    have hn₂ : m + 2 < N := by omega
    obtain ⟨e⟩ := nonempty_cupTransform_capTransform_left w hn₀.le hn₂.le hn.le
      ⟨i, by omega⟩ ⟨j, by omega⟩ hij (X ⟨hn₂⟩)
    exact ⟨rowIso w hn₂ (pairDownObjIso w hN (by omega) hn hn₂ _ ≪≫
      (cupTransform w hn.le hn₂.le _).mapIso (pairUpObjIso w hN (by omega) hn₂ hn X) ≪≫ e ≪≫
      ((capTransform w hn₀.le hn₂.le _).mapIso
        (pairDownObjIso w hN (by omega) hn₂ hn₀ X)).symm ≪≫
      (pairUpObjIso w hN hj hn₀ hn₂ _).symm)⟩
  downUpRight {m i j X} _ hji hi hdeg := by
    have hn : m + 2 + 2 < N := not_le.1 fun h => hdeg (isDegenerate_rowCategory w h)
    have hn₀ : m < N := by omega
    have hn₂ : m + 2 < N := by omega
    obtain ⟨e⟩ := nonempty_cupTransform_capTransform_right w hn₀.le hn₂.le hn.le
      ⟨i, by omega⟩ ⟨j, by omega⟩ hji (X ⟨hn₂⟩)
    exact ⟨rowIso w hn₂ (pairDownObjIso w hN (by omega) hn hn₂ _ ≪≫
      (cupTransform w hn.le hn₂.le _).mapIso (pairUpObjIso w hN (by omega) hn₂ hn X) ≪≫ e ≪≫
      ((capTransform w hn₀.le hn₂.le _).mapIso
        (pairDownObjIso w hN hi hn₂ hn₀ X)).symm ≪≫
      (pairUpObjIso w hN (by omega) hn₀ hn₂ _).symm)⟩
  zigzag {n j X} hX hj hdeg := by
    have hn₂ : n + 2 < N := not_le.1 fun h => hdeg (isDegenerate_rowCategory w h)
    have hn : n < N := by omega
    obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_cupTransform_capTransform_zigzag w hn.le hn₂.le
      (j := j) (by omega) (X ⟨hn⟩) (isBoundedCoherent_of_isModel w hN hX hn)
    exact ⟨⟨rowIso w hn (pairDownObjIso w hN (by omega) hn₂ hn _ ≪≫
        (cupTransform w hn₂.le hn.le _).mapIso (pairUpObjIso w hN (by omega) hn hn₂ X) ≪≫ e₁)⟩,
      ⟨rowIso w hn (pairDownObjIso w hN (by omega) hn₂ hn _ ≪≫
        (cupTransform w hn₂.le hn.le _).mapIso (pairUpObjIso w hN (by omega) hn hn₂ X) ≪≫ e₂)⟩⟩

/-- **The values of models without strands are lines.** -/
theorem exists_span_rowValue (X : RowCategory w N 0)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) 0 X) :
    ∃ g : ((layerFunctors w hN).value 0).obj X, Submodule.span ℂ {g} = ⊤ := by
  cases hX with
  | base hX hY =>
    obtain ⟨s, t, ⟨e⟩⟩ := hX
    obtain ⟨f⟩ := hY
    obtain ⟨g, hg⟩ := exists_span_totalValue_unit w (N := N) s t
    show ∃ g : (totalValue w N).obj (X ⟨hN⟩), Submodule.span ℂ {g} = ⊤
    let u := ((totalValue w N).mapIso
      ((Pi.eval (rowModules w N 0) ⟨hN⟩).mapIso f ≪≫ e)).symm.toLinearEquiv
    refine ⟨u g, top_unique fun v _ => ?_⟩
    obtain ⟨x, rfl⟩ := u.surjective v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (hg ▸ Submodule.mem_top : x ∈ Submodule.span ℂ {g})
    exact Submodule.mem_span_singleton.2 ⟨c, (map_smul u c g).symm⟩

/-- A resolution at height one of a crossing gives models where that at height zero does. -/
theorem isModel_resolution_height {m i : ℕ} {t : Bool} {X : RowCategory w N (m + 2)} (hi : i ≤ m)
    (hn : m + 2 < N) (h : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
      ((layerStepFunctor w N (.inr ((t, false), i)) (m + 2)).obj X)) :
    (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
      ((layerStepFunctor w N (.inr ((t, true), i)) (m + 2)).obj X) := by
  let _ := wordOrder (m + 2)
  refine (isModel_shiftTwist w hN 1 (-1) h).of_iso (rowIso w hn ?_)
  exact layerStepObjIso w (.inr ((t, true), i)) hn hn
      ((layerKernel_resolution w t true hi hn.le).trans
        (resolutionKernel_height w hn.le t ⟨i, Nat.lt_succ_of_le hi⟩)) X ≪≫
    fourierMukaiShiftTwistAppIso _ _ _ 1 (-1) _ ≪≫
    (GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso (layerStepObjIso w (.inr ((t, false), i)) hn hn
      (layerKernel_resolution w t false hi hn.le) X).symm

/-- **The vertical resolution keeps models.** -/
theorem isModel_still {n i : ℕ} {e : Bool} {X : RowCategory w N n} (hi : i + 2 ≤ n)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) :
    (layerFunctors w hN).IsModel (pointBase w hN) n
      ((layerStepFunctor w N (.inr ((false, e), i)) n).obj X) := by
  by_cases hn : n < N
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h₀ : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
        ((layerStepFunctor w N (.inr ((false, false), i)) (m + 2)).obj X) := by
      obtain ⟨f⟩ := nonempty_stillTransform_obj w hn.le (isBoundedCoherent_of_isModel w hN hX hn)
      exact hX.of_iso (rowIso w hn (layerStepObjIso w (.inr ((false, false), i)) hn hn
        (layerKernel_resolution w false false (Nat.le_of_add_le_add_right hi) hn.le) X ≪≫ f))
    cases e
    · exact h₀
    · exact isModel_resolution_height w hN (Nat.le_of_add_le_add_right hi) hn h₀
  · obtain ⟨f⟩ := isDegenerate_rowCategory w (not_lt.1 hn)
      ((layerStepFunctor w N (.inr ((false, e), i)) n).obj X) X
    exact hX.of_iso f

/-- **The turn back keeps models whose joined pair leaves models.** -/
theorem isModel_turn {m i : ℕ} {e : Bool} {X : RowCategory w N (m + 2)} (hi : i ≤ m)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2) X)
    (hdown : (layerFunctors w hN).IsModel (pointBase w hN) m
      (((layerFunctors w hN).flat.pairDown i m).obj X)) :
    (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
      ((layerStepFunctor w N (.inr ((true, e), i)) (m + 2)).obj X) := by
  by_cases hn : m + 2 < N
  · have hm : m < N := by omega
    have h₀ : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
        ((layerStepFunctor w N (.inr ((true, false), i)) (m + 2)).obj X) := by
      let _ := wordOrder (m + 2)
      let u : resolutionKernel w hn.le true false ⟨i, Nat.lt_succ_of_le hi⟩ ≅
          (GradedRingDiagram.shiftTwist _ 0 1).obj
            (inDegreeZero hn.le 2 w (capComponentSheaf hn.le 2 w ⟨i, Nat.lt_succ_of_le hi⟩)) :=
        (GradedRingDiagram.derivedTwist _ 1).mapIso ((shiftFunctorZero _ ℤ).app _).symm
      obtain ⟨f⟩ := nonempty_turnTransform_obj w hm.le hn.le ⟨i, Nat.lt_succ_of_le hi⟩ (s := 0)
        (t := 1) (u := 0) rfl (X ⟨hn⟩)
      refine (FlatWord.FlatFunctors.IsModel.pairUp hdown hi ⟨rowIso w hn ?_⟩)
      exact layerStepObjIso w (.inr ((true, false), i)) hn hn
          (layerKernel_resolution w true false hi hn.le) X ≪≫
        ((fourierMukai _ _).mapIso u).app _ ≪≫ f ≪≫
        (shiftTwistZeroIso _).app _ ≪≫
        (capTransform w hm.le hn.le _).mapIso (pairDownObjIso w hN hi hn hm X).symm ≪≫
        (pairUpObjIso w hN hi hm hn _).symm
    cases e
    · exact h₀
    · exact isModel_resolution_height w hN hi hn h₀
  · obtain ⟨f⟩ := isDegenerate_rowCategory w (not_lt.1 hn)
      ((layerStepFunctor w N (.inr ((true, e), i)) (m + 2)).obj X) X
    exact hX.of_iso f

/-- **The kernels of the resolutions are bounded coherent.** -/
theorem isBoundedCoherent_resolutionKernel {a : ℕ} (ha₂ : a + 2 ≤ N) (t e : Bool)
    (i : Fin (a + 1)) : isBoundedCoherent _ (resolutionKernel w ha₂ t e i) := by
  have ha : a ≤ N := by omega
  have h₀ : isBoundedCoherent _ (resolutionKernel w ha₂ t false i) := by
    cases t
    · exact isBoundedCoherent_singleFunctor (isCoherent_diagonalSheaf ha₂ 2 w) 0
    · obtain ⟨q⟩ := nonempty_capKernel_cupKernel_iso w ha ha₂ i
      let _ := wordOrder a
      exact (isBoundedCoherent _).prop_of_iso (q ≪≫ (GradedRingDiagram.derivedTwist _ 1).mapIso
          ((shiftFunctorZero _ ℤ).app _))
        (isBoundedCoherent_convolution ha 2 w (isPolynomialLocalization_chartDiagram ha₂ 2 w)
          (isPolynomialLocalization_chartDiagram ha₂ 2 w) (isBoundedCoherent_capKernel w ha ha₂ i)
          (isBoundedCoherent_cupKernel w ha₂ ha i))
  cases e
  · exact h₀
  · exact isBoundedCoherent_derivedTwist (isBoundedCoherent_shift h₀ 1) (-1)

/-- The kernels of the layers are bounded coherent. -/
theorem isBoundedCoherent_layerKernel (s : LayerStep) (n : ℕ) (hn : n ≤ N)
    (hm : afterLayer s n ≤ N) : isBoundedCoherent _ (layerKernel w N s n hn hm) := by
  have hdite : ∀ {P : Type} [Preorder P] {D : GradedRingDiagram P} {p : Prop} [Decidable p]
      (K : p → DerivedCategory D.Modules), (∀ h, isBoundedCoherent D (K h)) →
        isBoundedCoherent D (if h : p then K h else 0) := fun {P _ D p _} K hK => by
    split
    · exact hK _
    · exact ObjectProperty.prop_zero _
  rcases s with ⟨_ | _, i⟩ | ⟨⟨t, e⟩, i⟩
  · exact hdite _ fun _ => isBoundedCoherent_capKernel w _ _ _
  · rcases n with _ | _ | n
    · exact ObjectProperty.prop_zero _
    · exact ObjectProperty.prop_zero _
    · exact hdite _ fun _ => isBoundedCoherent_cupKernel w _ _ _
  · rcases n with _ | _ | n
    · exact ObjectProperty.prop_zero _
    · exact ObjectProperty.prop_zero _
    · exact hdite _ fun _ => isBoundedCoherent_resolutionKernel w _ _ _ _

/-- **The layers keep objects with bounded coherent components.** -/
theorem good_layerStep (s : LayerStep) (n : ℕ) (Y : RowCategory w N n)
    (hY : ∀ h : PLift (n < N), isBoundedCoherent _ (Y h)) (h' : PLift (afterLayer s n < N)) :
    isBoundedCoherent _ ((layerStepFunctor w N s n).obj Y h') := by
  by_cases hn : n < N
  · let _ := wordOrder n
    exact (isBoundedCoherent _).prop_of_iso ((layerStepEvalIso w N s hn h'.down).app Y).symm
      (isBoundedCoherent_fourierMukai hn.le 2 w
        (isPolynomialLocalization_chartDiagram h'.down.le 2 w)
        (isBoundedCoherent_layerKernel w s n hn.le h'.down.le) (hY ⟨hn⟩))
  · show isBoundedCoherent _ ((guardedFunctor (n < N) fun h =>
      rowEval w N n h ⋙ kernelTransform w (layerKernel w N s n h.le h'.down.le)).obj Y)
    unfold guardedFunctor
    rw [dif_neg hn]
    exact ObjectProperty.prop_zero _

end CautisKamnitzer

end
