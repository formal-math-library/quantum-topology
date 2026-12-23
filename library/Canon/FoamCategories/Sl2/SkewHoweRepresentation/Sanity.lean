/-
Tests for skew Howe 2-representations on `sl_2` foams.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.Bicategory.PresentedStateTrace
import Canon.Lemmas.FurtherTheory.FoamCategories.SkewHoweUniqueness
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.DotPowers
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FiniteRank
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ScalarMatrix
import Canon.Lemmas.FurtherTheory.KacMoody.BubbleSlides
import Canon.Lemmas.FurtherTheory.Sl2Foam.Faithful
import Canon.Lemmas.FoamCategories.Invariance.DivPowOperator
import Canon.Lemmas.FoamCategories.Sl2.IdempotentComplete
import Canon.Lemmas.FoamCategories.Sl2.SaddleNonzero
import Canon.Lemmas.FoamCategories.Sl2.SortingLadders
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.WebDecompositions
import Canon.Lemmas.FoamCategories.Sl2.WebNonzero
import Canon.Lemmas.FurtherNotions.Foamation.DiagramClasses
import Canon.Lemmas.FurtherNotions.Foamation.DiagramImages
import Canon.Lemmas.FurtherNotions.Foamation.GeneratorFoams
import Canon.Lemmas.FurtherNotions.Foamation.ValuesSuffice
import Canon.Models.FurtherTheory.FoamCategories.LaudaQueffelecRoseComparison
import Mathlib.Tactic
import Canon.Lemmas.FurtherNotions.Foamation.SingleNode

/-!
# Tests for skew Howe 2-representations

**Labels and ladders.** Weights of `sl_2` and `sl_3` with and without labels. Ladders stack, a dot
is a morphism from `1{2}` to `1{0}` and there is none the other way; the ladder of `E F` over `1, 1`
is that of `F E`, over `2, 0` the sum of two shifted identities. Sequences with different sums have
no 1-morphisms between them.

**Words and diagrams.** Words compose, shift and carry the divided powers. The class of a
combination of diagrams is zero exactly if it follows from the relations of the source. Dots and
crossings satisfy the nilHecke relations, cups and caps straighten, mixed, double and triple
crossings have their values, bubbles of degree zero are signs, bubbles slide through strands, powers
of a dot are independent.

**Classes of foams.** Values of bubbles, tubes, necks, saddles, thetas and handles; dots slide over
rungs and two dots are the parameter. Linear maps that respect the relations read the class of a
combination off the combination. Two combinations have the same class exactly if they evaluate
alike on all colourings, and between closed ladders exactly if all closed foams that they complete
to agree. The classes of one degree between two ladders have finite rank.

**Foams of diagrams.** The foams of dots and crossings satisfy the nilHecke relations, those of cups
and caps are dualities, bubbles of degree zero go to identities and double crossings to differences
of dots; the signs are those that the source prints. Relations, composites and degrees of diagrams
go to those of their foams.

**2-representations.** They exist for both numberings, and any two with one sum of the labels are
isomorphic on 1-morphisms. Each diagram goes to its foam, a dot to one that is not zero, divided
powers to rungs and shifts to shifts. The isomorphisms of the words with their ladders determine
those of the divided powers and of the shifts. One for the sum `2` is none for the sum `0`.
-/

namespace FoamCat.Sl2.SkewHoweRepresentationSanity

open CategoryTheory Bicategory Limits PresentedBicategory SaddleNonzero FurtherNotions.Foamation

noncomputable section

variable {m : ℕ}

section Ladders

/-! ### Labels and ladders -/

/-- The weight `z` of `sl_2`. -/
abbrev wt (z : ℤ) : Fin (2 - 1) → ℤ := fun _ => z

/-- The step of `E`. -/
abbrev up : Step 2 := (1, 0)

/-- The step of `F`. -/
abbrev down : Step 2 := (-1, 0)

/-- The labels of the weights with the sum `2`. -/
theorem ofWeight_values :
    ofWeight 2 (wt 0) = some oneOne ∧ ofWeight 2 (wt 2) = some twoZero ∧
      ofWeight 2 (wt (-2)) = some ![0, 2] := by
  refine ⟨ofWeight_eq_some_iff.2 ?_, ofWeight_eq_some_iff.2 ?_, ofWeight_eq_some_iff.2 ?_⟩ <;>
    exact ⟨by decide, by decide⟩

/-- Weights without labels. -/
theorem ofWeight_none : ofWeight 2 (wt 1) = none ∧ ofWeight 2 (wt 4) = none := by
  constructor <;>
  · refine Option.eq_none_iff_forall_ne_some.2 fun ℓ h => ?_
    obtain ⟨h₁, h₂⟩ := ofWeight_eq_some_iff.1 h
    clear h
    revert h₁ h₂
    revert ℓ
    decide

/-- For three uprights the differences are read from left to right. -/
theorem ofWeight_three : ofWeight 3 (m := 3) ![2, -1] = some ![2, 0, 1] :=
  ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩

/-- The labels of the weights `1` and `-1` with the sums `1` and `3`. -/
theorem ofWeight_one_three :
    ofWeight 1 (wt 1) = some ![1, 0] ∧ ofWeight 1 (wt (-1)) = some ![0, 1] ∧
      ofWeight 3 (wt 1) = some ![2, 1] := by
  refine ⟨ofWeight_eq_some_iff.2 ?_, ofWeight_eq_some_iff.2 ?_, ofWeight_eq_some_iff.2 ?_⟩ <;>
    exact ⟨by decide, by decide⟩

/-- The labels of an object of `FoamZero m`. -/
abbrev labelsOf (a : FoamZero m) : Option (Labels m) :=
  (FormalSums.as (C := Shifted (FoamZeroDiagrams m)) a).as.as

/-- The labels of an object of `Foam m`. -/
abbrev labelsOfFree (a : Foam m) : Option (Labels m) :=
  (FormalSums.as (C := Shifted (FoamDiagrams m)) a).as.as

/-- The objects are the sequences of labels and the zero object. -/
theorem obj_bijective : Function.Bijective (FoamZero.obj m) :=
  ⟨fun _ _ h => congrArg labelsOf h, fun a => ⟨labelsOf a, rfl⟩⟩

/-- The objects of the labels with the sum `N` are those of the weights. -/
theorem obj_eq_iff {N : ℕ} {lam : Fin (m - 1) → ℤ} {ℓ : Labels m} :
    FoamZero.obj m (ofWeight N lam) = FoamZero.obj m (some ℓ) ↔
      ∑ j, (ℓ j : ℕ) = N ∧ ∀ i : Fin (m - 1), Step.gap ((1, i) : Step m) ℓ = lam i :=
  obj_bijective.1.eq_iff.trans ofWeight_eq_some_iff

/-- Every 1-morphism to `none` is zero. -/
theorem isZero_to_none (x : Option (Labels m)) (X : FoamZero.obj m x ⟶ FoamZero.obj m none) :
    IsZero X :=
  isZero_formalSum_of_act_eq_none (R := relationsZero) (fun _ _ _ _ h => Or.inl h) X rfl

/-- The identity of `1, 1` does not vanish with the parameter. -/
theorem one_notMem_oneOne : (1 : Cell 2) ∉ zeroIdeal (some oneOne) [] [] := fun h =>
  dots_notMem <| by
    have h' := mul_mem_ideal_of_mem_cells' (R := relationsZero)
      (show _ ∈ foamCells (some oneOne) [] [] from
        sub_mem (foamCell_mem_cells [] (.dot 1) []) (foamCell_mem_cells [] (.dot 0) [])) h
    rwa [mul_one] at h'

/-- The shifted empty ladders on `1, 1` are not zero. -/
theorem web_not_isZero (t : ℤ) :
    ¬IsZero (FoamZero.web [] t rfl : FoamZero.obj 2 (some oneOne) ⟶ FoamZero.obj 2 (some oneOne)) :=
  not_isZero_web one_notMem_oneOne

/-- A dot is a morphism from `1{2}` to `1{0}`, and there is no morphism the other way. -/
theorem web_degree :
    (∃ η : (FoamZero.web [] 2 rfl : FoamZero.obj 2 (some oneOne) ⟶ FoamZero.obj 2 (some oneOne)) ⟶
      FoamZero.web [] 0 rfl, η ≠ 0) ∧
    ∀ η : (FoamZero.web [] 0 rfl : FoamZero.obj 2 (some oneOne) ⟶ FoamZero.obj 2 (some oneOne)) ⟶
      FoamZero.web [] 2 rfl, η = 0 := by
  refine ⟨⟨webHom (c := foamCell (some oneOne) [] (.dot 1) [] -
      foamCell (some oneOne) [] (.dot 0) [])
      ⟨sub_mem (foamCell_mem_cells [] (.dot 1) []) (foamCell_mem_cells [] (.dot 0) []),
        sub_mem dot_mem dot_mem⟩, fun h => dots_notMem ?_⟩, fun η => ?_⟩
  · have := webHom_eq_iff.1 (h.trans webHom_zero.symm)
    rwa [sub_zero] at this
  · obtain ⟨c, hc, rfl⟩ := exists_webHom η
    refine (webHom_eq_iff.2 ?_).trans webHom_zero
    rw [sub_zero]
    exact foamIdeal_le_zeroIdeal (mem_foamIdeal_of_degree_neg (by norm_num) hc.1 hc.2)

/-- Ladders compose by stacking, the second on top, and the shifts add. -/
theorem web_comp {x y z : Option (Labels m)} (w w' : List (Rung m)) (s t : ℤ)
    (h : wordAct Rung.act w x = y) (h' : wordAct Rung.act w' y = z) :
    Nonempty (FoamZero.web w s h ≫ FoamZero.web w' t h' ≅
      FoamZero.web (w' ++ w) (s + t) (wordAct_append_eq h h')) :=
  ⟨webCompIso h s h' t⟩

/-- The unshifted empty ladder is the identity. -/
theorem web_id (x : Option (Labels m)) :
    Nonempty (FoamZero.web [] 0 rfl ≅ 𝟙 (FoamZero.obj m x)) :=
  ⟨Iso.refl _⟩

/-- Over `2, 0` the ladder of `E F` is the sum of the identity shifted by `1` and by `-1`. -/
theorem web_circle
    (h : wordAct Rung.act [.single up, .single down] (some twoZero) = some twoZero) :
    haveI := hasBinaryBiproducts_of_finite_biproducts
      (FoamZero.obj 2 (some twoZero) ⟶ FoamZero.obj 2 (some twoZero))
    Nonempty (FoamZero.web [.single up, .single down] 0 h ≅
      FoamZero.web [] (-1) rfl ⊞ FoamZero.web [] 1 rfl) := by
  simpa using (splitsTwo_circle (a := up) (ℓ := twoZero) rfl rfl).nonempty_webIso
    (hu := h) (hv := rfl) 0

/-- Over `2, 1` and over `1, 0` the ladder of `E F` is the identity. -/
theorem web_tube (ℓ : Labels 2) (hℓ : ℓ = ![2, 1] ∨ ℓ = ![1, 0])
    (h : wordAct Rung.act [.single up, .single down] (some ℓ) = some ℓ) :
    Nonempty (FoamZero.web [.single up, .single down] 0 h ≅ FoamZero.web [] 0 rfl) :=
  (ladderIso_tube (a := up) (ℓ := ℓ) (by rcases hℓ with rfl | rfl <;> rfl)).nonempty_webIso 0

/-- The hypotheses of the two decompositions hold. -/
theorem web_digon_hyps :
    wordAct Rung.act [.single up, .single down] (some twoZero) = some twoZero ∧
      ∀ ℓ : Labels 2, ℓ = ![2, 1] ∨ ℓ = ![1, 0] →
        wordAct Rung.act [.single up, .single down] (some ℓ) = some ℓ :=
  ⟨by decide, fun ℓ hℓ => by rcases hℓ with rfl | rfl <;> decide⟩

/-- Over `1, 1` the ladders of `E F` and of `F E` are isotopic. -/
theorem web_square
    (h : wordAct Rung.act [.single up, .single down] (some oneOne) = some oneOne)
    (h' : wordAct Rung.act [.single down, .single up] (some oneOne) = some oneOne) :
    Nonempty (FoamZero.web [.single up, .single down] 0 h ≅
      FoamZero.web [.single down, .single up] 0 h') :=
  (ladderIso_square up (ℓ := oneOne) (by decide) (by decide)).nonempty_webIso 0

/-- Both ladders lead back to `1, 1`. -/
theorem web_square_hyps :
    wordAct Rung.act [.single up, .single down] (some oneOne) = some oneOne ∧
      wordAct Rung.act [.single down, .single up] (some oneOne) = some oneOne := by
  decide

/-- Ladders keep the sum of the labels. -/
theorem sum_wordAct : ∀ (w : List (Rung m)) {ℓ ℓ' : Labels m},
    wordAct Rung.act w (some ℓ) = some ℓ' → ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ)
  | [], _, _, h => by rw [Option.some.inj h]
  | l :: w, ℓ, ℓ', h => by
    rw [wordAct_cons] at h
    rcases hw : wordAct Rung.act w (some ℓ) with _ | μ
    · simp [hw, Rung.act] at h
    · rw [hw] at h
      exact (HasWeight.rung (lam := fun i => Step.gap ((1, i) : Step m) μ) ⟨rfl, fun _ => rfl⟩
        h).1.trans (sum_wordAct w hw)

/-- Between labels with different sums every 1-morphism is zero, so the labels with the sum `N`
and the zero object form a 2-category of their own. -/
theorem isZero_of_sum_ne {ℓ ℓ' : Labels m} (h : ∑ j, (ℓ j : ℕ) ≠ ∑ j, (ℓ' j : ℕ))
    (X : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) : IsZero X := by
  have hne : ∀ i : X.ι, False := fun i => h (sum_wordAct (X.X i).hom.1 (X.X i).hom.2).symm
  exact ⟨fun Y => ⟨⟨⟨fun i => (hne i).elim⟩, fun f => funext fun i => (hne i).elim⟩⟩,
    fun Y => ⟨⟨⟨fun _ i => (hne i).elim⟩, fun f => funext fun _ => funext fun i => (hne i).elim⟩⟩⟩

/-- A sequence of labels is equivalent to its canonical sequence, the one with the same labels
`1` and the same sum that decreases to the right, by ladders inverse to each other. -/
theorem obj_equiv_canonical (ℓ : Labels m) :
    ∃ s : Labels m, Antitone s ∧ ∑ j, (s j : ℕ) = ∑ j, (ℓ j : ℕ) ∧
      (Finset.univ.filter fun j => s j = 1).card = (Finset.univ.filter fun j => ℓ j = 1).card ∧
      ∃ (f : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some s))
        (g : FoamZero.obj m (some s) ⟶ FoamZero.obj m (some ℓ)),
        Nonempty (f ≫ g ≅ 𝟙 _) ∧ Nonempty (g ≫ f ≅ 𝟙 _) := by
  obtain ⟨s, Q, hQ⟩ := exists_sorting ℓ
  have hP := hQ.inversePair
  refine ⟨s, ?_, sum_wordAct Q hP.act, hQ.ones_eq,
    FoamZero.web Q 0 hP.act, FoamZero.web (revWord Q) 0 hP.act', ?_, ?_⟩
  · cases m with
    | zero => exact fun a => a.elim0
    | succ n =>
      refine Fin.antitone_iff_succ_le.2 fun i => ?_
      have h := hQ.isSorted i
      simp [IsDescent, Step.target, Step.source, Step.left, Step.right] at h
      exact h
  · obtain ⟨e⟩ := hP.iso.nonempty_webIso (hu := wordAct_append_eq hP.act hP.act') (hv := rfl) 0
    exact ⟨webCompIso hP.act 0 hP.act' 0 ≪≫ e⟩
  · obtain ⟨e⟩ := hP.iso'.nonempty_webIso (hu := wordAct_append_eq hP.act' hP.act) (hv := rfl) 0
    exact ⟨webCompIso hP.act' 0 hP.act 0 ≪≫ e⟩

/-- Setting the parameter to zero keeps the objects. -/
theorem toZero_obj (x : Option (Labels m)) :
    (Foam.toZero m).obj (Foam.obj m x) = FoamZero.obj m x :=
  rfl

/-- The quotient keeps the ladders. -/
theorem toZero_web {x y : Option (Labels m)} (w : List (Rung m)) (t : ℤ)
    (h : wordAct Rung.act w x = y) :
    Nonempty ((Foam.toZero m).map (Foam.web w t h) ≅ FoamZero.web w t h) :=
  ⟨Iso.refl _⟩

/-- The empty ladder on `1, 1`. -/
abbrev emptyLadder :
    (PresentedBicategory.mk (some oneOne) : FoamDiagrams 2) ⟶
      PresentedBicategory.mk (some oneOne) :=
  homMk [] rfl

/-- The difference of the two dots. -/
def dots : Cell 2 :=
  foamCell (some oneOne) [] (.dot 1) [] - foamCell (some oneOne) [] (.dot 0) []

/-- It is a foam of degree `2` on the empty ladder. -/
theorem dots_mem : dots ∈ cellsDeg (some oneOne) [] [] (2 - 0) :=
  ⟨sub_mem (foamCell_mem_cells [] (.dot 1) []) (foamCell_mem_cells [] (.dot 0) []),
    sub_mem dot_mem dot_mem⟩

/-- With the parameter free a dot is a morphism from `1{2}` to `1{0}` too. -/
theorem foamWeb_degree :
    ∃ η : (Foam.web [] 2 rfl : Foam.obj 2 (some oneOne) ⟶ Foam.obj 2 (some oneOne)) ⟶
      Foam.web [] 0 rfl, η ≠ 0 := by
  refine ⟨fun _ _ => ⟨cell emptyLadder emptyLadder dots dots_mem.1, mk_mem_grading_deg
    (R := relations) Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h)
      (f := emptyLadder) (g := emptyLadder) dots_mem.1 dots_mem.2⟩,
    fun h => dots_notMem (foamIdeal_le_zeroIdeal ?_)⟩
  have e : cell emptyLadder emptyLadder dots dots_mem.1 = 0 :=
    congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit)
  exact (cell_eq_zero_iff (R := relations) (f := emptyLadder) (g := emptyLadder)
    (hm := dots_mem.1)).1 e

/-- The translation by `s` adds `s` to the shift of a ladder. -/
theorem shift_web {x y : Option (Labels m)} (w : List (Rung m)) (t s : ℤ)
    (h : wordAct Rung.act w x = y) :
    Nonempty ((Foam.shift _ _ s).obj (Foam.web w t h) ≅ Foam.web w (t + s) h) :=
  ⟨Iso.refl _⟩

/-- A shifted ladder is not zero if its identity survives setting the parameter to zero. -/
theorem not_isZero_foamWeb {x y : Option (Labels m)} {w : List (Rung m)} {t : ℤ}
    {h : wordAct Rung.act w x = y} (hne : (1 : Cell m) ∉ zeroIdeal x w w) :
    ¬IsZero (Foam.web w t h) := fun hz => hne <| foamIdeal_le_zeroIdeal <| by
  have hid : 𝟙 (Shifted.shift (homMk w h : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y) t)
      = 0 :=
    (Mat_.embedding _).map_injective (hz.eq_of_src _ _)
  exact (cell_eq_zero_iff (R := relations)
    (f := (homMk w h : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y))
    (g := homMk w h) (hm := one_mem_cells x w)).1 (congrArg Subtype.val hid)

/-- No multiple of the identity of `2, 0` but the zeroth is zero. -/
theorem zsmul_id_eq_zero {x : Option (Labels 2)} (hx : x = some twoZero) {k : ℤ}
    (h : k • 𝟙 (𝟙 (Foam.obj 2 x)) = 0) : k = 0 := by
  subst hx
  by_contra hk
  refine Colouring.smul_one_notMem_relationsZero (ℓ := twoZero)
    (fun j => by fin_cases j <;> decide) (fun c hc => bottom_of_mem_foamCells hc) hk
    (foamIdeal_le_zeroIdeal ?_)
  have hid : k • 𝟙 (Shifted.shift (homMk [] rfl :
      (PresentedBicategory.mk (some twoZero) : FoamDiagrams 2) ⟶ .mk (some twoZero)) 0) = 0 :=
    (Mat_.embedding _).map_injective (by rw [Functor.map_zsmul, CategoryTheory.Functor.map_id,
                                           Functor.map_zero]
                                         exact h)
  exact (cell_eq_zero_iff (R := relations)
    (f := (homMk [] rfl :
      (PresentedBicategory.mk (some twoZero) : FoamDiagrams 2) ⟶ .mk (some twoZero)))
    (g := homMk [] rfl) (hm := Submodule.smul_mem _ k (one_mem_cells _ []))).1
      ((cell_smul k _).trans (congrArg Subtype.val hid))

/-- The identity of the rung of `E` on `1, 1` does not vanish with the parameter. -/
theorem one_notMem_up : (1 : Cell 2) ∉ zeroIdeal (some oneOne) [.single up] [.single up] := by
  intro h
  have h' := whisk_mem_ideal (R := relationsZero) (a := some oneOne) [Rung.single down] [] h
  simp only [map_one, List.append_nil, List.singleton_append] at h'
  exact one_notMem h'

/-- Transport along equalities of objects keeps the identity. -/
theorem homCongr_id {B : Type*} [Bicategory B] {a a' : B} (ha : a = a') :
    (homCongr ha ha).obj (𝟙 a) = 𝟙 a' := by
  subst ha
  rfl

end Ladders

section Diagrams

/-! ### Words and diagrams of quantum `sl_m` -/

/-- A one-letter word is `E_i` with the shift asked for, and the empty word unshifted is the
identity. -/
theorem word_values (i : Fin (m - 1)) (lam mu : Fin (m - 1) → ℤ) (h : lam + slRoot m i = mu)
    (t : ℤ) :
    ((UdotSl.word [(1, i)] lam mu (by simpa [KacMoody.act] using h) t).X.X ⟨⟩).1 =
        KacMoody.U.E ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam mu h ∧
      ((UdotSl.word [(1, i)] lam mu (by simpa [KacMoody.act] using h) t).X.X ⟨⟩).2 = t ∧
      Nonempty (UdotSl.word [] lam lam rfl 0 ≅ 𝟙 (UdotSl.obj m lam)) :=
  ⟨rfl, rfl, ⟨Iso.refl _⟩⟩

/-- Words compose by concatenation, the second on the left, and their shifts add. -/
theorem word_comp (w v : List (KacMoody.Letter (Fin (m - 1)))) (lam mu nu : Fin (m - 1) → ℤ)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
    (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ) :
    Nonempty (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t ≅
      UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)) :=
  nonempty_wordObj_comp lam mu nu w v hw hv s t

/-- The shift of a word by `t` is the word with `t` added to its shift. -/
theorem word_shift (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (s t : ℤ) :
    Nonempty ((UdotSl.shift lam mu t).obj (UdotSl.word w lam mu hw s) ≅
      UdotSl.word w lam mu hw (s + t)) :=
  ⟨eqToIso (Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
    ((((Shifted.translation (UdotSl.obj m lam : Shifted (SlDiagrams ℤ m))
      (UdotSl.obj m mu) t).mapMat_).map_id _).trans (Category.id_comp _).symm)))⟩

/-- The first divided power is the unshifted letter, and the divided square is a direct summand
of the word of two letters with shift `-1`, the source's `{1}`. -/
theorem word_dividedPower (e : ℤˣ) (i : Fin (m - 1)) (lam mu nu : Fin (m - 1) → ℤ)
    (h₁ : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, 1)] = mu)
    (p₁ : wordAct (KacMoody.act (slRoot m)) [(e, i)] lam = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, 2)] = nu)
    (p₂ : wordAct (KacMoody.act (slRoot m)) [(e, i), (e, i)] lam = nu) :
    Nonempty (UdotSl.dividedPower [(e, i, 1)] lam mu h₁ ≅ UdotSl.word [(e, i)] lam mu p₁ 0) ∧
      ∃ (ι : UdotSl.dividedPower [(e, i, 2)] lam nu h₂ ⟶
          UdotSl.word [(e, i), (e, i)] lam nu p₂ (-1))
        (π : UdotSl.word [(e, i), (e, i)] lam nu p₂ (-1) ⟶
          UdotSl.dividedPower [(e, i, 2)] lam nu h₂), ι ≫ π = 𝟙 _ := by
  refine ⟨dividedPower_single lam mu e i h₁ p₁, ?_⟩
  have hp : KacMoody.plainWord [(e, i, 2)] = [(e, i), (e, i)] := plainWord_letter e i 2
  have hX : (UdotSl.dividedPower [(e, i, 2)] lam nu h₂).X =
      (UdotSl.word [(e, i), (e, i)] lam nu p₂ (-1)).X := by
    have h' : (KacMoody.U.word ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) [(e, i, 2)] lam nu
        h₂) = homMk [(e, i), (e, i)] p₂ := Subtype.ext hp
    have hd : divShift [(e, i, 2)] = -1 := by simp [divShift, glCartan_d]
    exact congrArg
      (fun f => Shifted.oneSum (a := sumsObj lam) (b := sumsObj nu) f) (Prod.ext h' hd)
  have hw : (Idempotents.toKaroubi _).obj (UdotSl.dividedPower [(e, i, 2)] lam nu h₂).X =
      UdotSl.word [(e, i), (e, i)] lam nu p₂ (-1) :=
    congrArg (Idempotents.toKaroubi _).obj hX
  refine ⟨Idempotents.Karoubi.decompId_i _ ≫ eqToHom hw,
    eqToHom hw.symm ≫ Idempotents.Karoubi.decompId_p _, ?_⟩
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (Idempotents.Karoubi.decompId _).symm

/-- The combinations of diagrams between two words over the weight `λ`. -/
abbrev slCells (lam : Fin (m - 1) → ℤ) (x y : List (KacMoody.Letter (Fin (m - 1)))) :
    Submodule ℤ (SlCell m) :=
  cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
    (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam x y

/-- The empty diagram is the identity. -/
theorem diagram_one {a b : SlDiagrams ℤ m} (f : a ⟶ b) : SlDiagrams.diagram f f 1 = 𝟙 f :=
  (dif_pos (one_mem_cells _ _)).trans (id_eq_cell f).symm

/-- Products of diagrams are vertical composites. -/
theorem diagram_comp {a b : SlDiagrams ℤ m} {f g h : a ⟶ b} {γ δ : SlCell m}
    (hγ : γ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1)
    (hδ : δ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) a.as g.1 h.1) :
    SlDiagrams.diagram f g γ ≫ SlDiagrams.diagram g h δ = SlDiagrams.diagram f h (γ * δ) := by
  refine Eq.trans (congrArg₂ (· ≫ ·) (dif_pos hγ) (dif_pos hδ)) ?_
  exact (cell_comp_cell hγ hδ).trans (dif_pos (mul_mem_cells hγ hδ)).symm

/-- Words beside a diagram are 1-morphisms composed with its class. -/
theorem diagram_whisker {a b c : SlDiagrams ℤ m} {f g : a ⟶ b} {γ : SlCell m}
    (hγ : γ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1)
    (p : b ⟶ c) (q : c ⟶ a) :
    SlDiagrams.diagram f g γ ▷ p = SlDiagrams.diagram (f ≫ p) (g ≫ p) (whisk ℤ p.1 [] γ) ∧
      q ◁ SlDiagrams.diagram f g γ = SlDiagrams.diagram (q ≫ f) (q ≫ g) (whisk ℤ [] q.1 γ) := by
  have e : SlDiagrams.diagram f g γ = cell f g γ hγ := KacMoody.Presented.cellOf_eq_cell hγ
  constructor
  · refine (congrArg (· ▷ p) e).trans ((cell_whiskerRight p hγ).trans ?_)
    exact (KacMoody.Presented.cellOf_eq_cell _).symm
  · refine (congrArg (q ◁ ·) e).trans ((whiskerLeft_cell q hγ).trans ?_)
    exact (KacMoody.Presented.cellOf_eq_cell _).symm

/-- The class of a dot is the dot of `U`. -/
theorem diagram_dot (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    SlDiagrams.diagram
        (KacMoody.U.E ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam (lam + slRoot m i)
          rfl)
        (KacMoody.U.E ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam (lam + slRoot m i)
          rfl)
        (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) []) =
      KacMoody.U.dot ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam :=
  rfl

/-- The class of a crossing is the crossing of `U`. -/
theorem diagram_cross (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    SlDiagrams.diagram _ _ (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross i j) []) =
      KacMoody.U.cross ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i j lam :=
  rfl

/-- The classes of the cup into `F_i E_i` and of the cap on `E_i F_i` are those of `U`. -/
theorem diagram_unit (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    SlDiagrams.diagram _ _ (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.unit i) []) =
        KacMoody.U.unit ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam ∧
      SlDiagrams.diagram _ _ (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.counit i) []) =
        KacMoody.U.counit ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam :=
  ⟨rfl, rfl⟩

/-- The classes of the cup into `E_i F_i` and of the cap on `F_i E_i` are those of `U`. -/
theorem diagram_lunit (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    SlDiagrams.diagram _ _ (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.lunit i) []) =
        KacMoody.U.lunit ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam ∧
      SlDiagrams.diagram _ _ (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.lcounit i) []) =
        KacMoody.U.lcounit ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) i lam :=
  ⟨rfl, rfl⟩

open FurtherTheory FurtherTheory.LaudaQueffelecRose in
/-- **The class of a diagram is its class modulo the relations of the source.** A combination `ρ` of
the generating diagrams of the source, drawn in `SlDiagrams`, has the class zero exactly if it
follows from the relations that the source lists: biadjointness, cyclicity, the quiver Hecke
relations, the mixed relations, the values of bubbles and the extended `sl_2` relations. -/
theorem diagram_eq_zero_iff {a b : SlDiagrams ℤ m} (f g : a ⟶ b) {ρ : Diagrams ℤ m}
    (hρ : ρ ∈ cells ℤ (KacMoody.act (slRoot m)) Generator.weight Generator.bottom Generator.top
      a.as f.1 g.1) :
    SlDiagrams.diagram f g (subst (ofDiagrams ℤ) ρ) = 0 ↔
      ρ ∈ PresentedBicategory.ideal ℤ (KacMoody.act (slRoot m)) Generator.weight Generator.bottom
        Generator.top (fun lam x y => {σ | Relation scalar lam x y σ}) a.as f.1 g.1 := by
  have hc := subst_mem_cells ofDiagrams_mem_cells hρ
  have e : SlDiagrams.diagram f g (subst (ofDiagrams ℤ) ρ) = cell f g _ hc :=
    KacMoody.Presented.cellOf_eq_cell hc
  refine (iff_of_eq (congrArg (· = 0) e)).trans
    ((cell_eq_zero_iff (f := f) (g := g) (hm := hc)).trans ⟨fun h => ?_, fun h =>
      subst_mem_ideal ofDiagrams_mem_cells subst_ofDiagrams_mem_ideal h⟩)
  have h1 := subst_mem_ideal toDiagrams_mem_cells subst_toDiagrams_mem_ideal h
  have h2 := subst_subst_sub_mem_ideal ofDiagrams_mem_cells toDiagrams_mem_cells
    subst_toDiagrams_ofDiagrams_sub_mem_ideal hρ
  have h3 := sub_mem h1 h2
  rwa [sub_sub_cancel] at h3

open FurtherTheory.LaudaQueffelecRose in
/-- Every 2-morphism is the class of a combination of the generating diagrams of the source. -/
theorem exists_diagram_eq {a b : SlDiagrams ℤ m} {f g : a ⟶ b} (φ : f ⟶ g) :
    ∃ ρ ∈ cells ℤ (KacMoody.act (slRoot m)) Generator.weight Generator.bottom Generator.top
      a.as f.1 g.1, SlDiagrams.diagram f g (subst (ofDiagrams ℤ) ρ) = φ := by
  obtain ⟨γ, hγ, rfl⟩ := exists_cell (f := f) (g := g) φ
  have hc := subst_mem_cells toDiagrams_mem_cells hγ
  have hc' := subst_mem_cells ofDiagrams_mem_cells hc
  refine ⟨_, hc, (KacMoody.Presented.cellOf_eq_cell hc').trans
    ((cell_eq_cell_iff (f := f) (g := g) (hm := hc') (hn := hγ)).2 ?_)⟩
  exact subst_subst_sub_mem_ideal toDiagrams_mem_cells ofDiagrams_mem_cells (fun g => by
    rw [subst_ofDiagrams_toDiagrams, sub_self]
    exact zero_mem _) hγ

/-- Two combinations of diagrams have the same class exactly if they differ by a consequence of the
relations. -/
theorem diagram_eq_iff {a b : SlDiagrams ℤ m} {f g : a ⟶ b} {γ δ : SlCell m}
    (hγ : γ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1)
    (hδ : δ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1) :
    SlDiagrams.diagram f g γ = SlDiagrams.diagram f g δ ↔
      γ - δ ∈ KacMoody.U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) a.as f.1 g.1 :=
  (iff_of_eq (congrArg₂ (· = ·) (KacMoody.Presented.cellOf_eq_cell hγ)
    (KacMoody.Presented.cellOf_eq_cell hδ))).trans
      (cell_eq_cell_iff (f := f) (g := g) (hm := hγ) (hn := hδ))

/-- The weight `λ` as an object. -/
abbrev slObj (lam : Fin (m - 1) → ℤ) : SlDiagrams ℤ m :=
  KacMoody.U.obj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) lam

/-- The strand `E_j` over the weight `λ`. -/
abbrev strand (lam : Fin (m - 1) → ℤ) (j : Fin (m - 1)) : slObj lam ⟶ slObj (lam + slRoot m j) :=
  KacMoody.U.E ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) j lam (lam + slRoot m j) rfl

/-- The dot on the strand `E_j`. -/
abbrev strandDot (lam : Fin (m - 1) → ℤ) (j : Fin (m - 1)) : SlCell m :=
  KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot j) []

/-- Combinations of diagrams on `E_j` that differ by a relation have equal classes. -/
theorem diagram_strand_eq {lam : Fin (m - 1) → ℤ} {j : Fin (m - 1)} {γ δ : SlCell m}
    (hδ : δ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam [(1, j)] [(1, j)])
    (h : γ - δ ∈ KacMoody.U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) lam
      [(1, j)] [(1, j)]) :
    SlDiagrams.diagram (strand lam j) (strand lam j) γ =
      SlDiagrams.diagram (strand lam j) (strand lam j) δ := by
  have hγ := add_mem (ideal_le_cells _ _ _ h) hδ
  rw [sub_add_cancel] at hγ
  exact (diagram_eq_iff (f := strand lam j) (g := strand lam j) hγ hδ).2 h

/-- Cup and cap beside the strand `E_i` straighten, on either side: `F_i` is its left and its right
dual. -/
theorem diagram_zigzag (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) :
    SlDiagrams.diagram (strand lam i) (strand lam i)
        (KacMoody.gen ℤ (slRoot m) lam [(1, i)] (KacMoody.Gen.unit i) [] *
          KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.counit i) [(1, i)]) = 𝟙 _ ∧
      SlDiagrams.diagram (strand lam i) (strand lam i)
        (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.lunit i) [(1, i)] *
          KacMoody.gen ℤ (slRoot m) lam [(1, i)] (KacMoody.Gen.lcounit i) []) = 𝟙 _ := by
  have h1 : (1 : SlCell m) ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam
      [(1, i)] [(1, i)] := one_mem_cells _ _
  have hu := mul_mem_cells
    (KacMoody.gen_unit_mem_cells (k := ℤ) (α := slRoot m) (regEx := KacMoody.leftReg)
      (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [(1, i)] i [])
    (KacMoody.gen_counit_mem_cells lam [] i [(1, i)])
  have hl := mul_mem_cells
    (KacMoody.gen_lunit_mem_cells (k := ℤ) (α := slRoot m) lam [] i [(1, i)])
    (KacMoody.gen_lcounit_mem_cells lam [(1, i)] i [])
  exact ⟨(diagram_strand_eq h1 (mem_ideal_of_mem
      (Or.inl (by simp [KacMoody.coreRel])) (sub_mem hu h1))).trans (diagram_one _),
    (diagram_strand_eq h1 (mem_ideal_of_mem
      (Or.inr (by simp [KacMoody.extendedRel])) (sub_mem hl h1))).trans (diagram_one _)⟩

/-- Cup and cap beside the strand `F_i` straighten too, on either side. -/
theorem diagram_zigzag_down (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) :
    let f : slObj lam ⟶ slObj _ := homMk [(-1, i)] rfl
    SlDiagrams.diagram f f (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.unit i) [(-1, i)] *
        KacMoody.gen ℤ (slRoot m) lam [(-1, i)] (KacMoody.Gen.counit i) []) = 𝟙 f ∧
      SlDiagrams.diagram f f (KacMoody.gen ℤ (slRoot m) lam [(-1, i)] (KacMoody.Gen.lunit i) [] *
        KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.lcounit i) [(-1, i)]) = 𝟙 f := by
  intro f
  exact ⟨(diagram_congr (f := f) (g := f)
      (mul_mem_cells (KacMoody.gen_unit_mem_cells lam [] i [(-1, i)])
        (KacMoody.gen_counit_mem_cells lam [(-1, i)] i [])) (one_mem_cells _ _)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, rfl, rfl, rfl⟩)))))))))).trans (diagram_one f),
    (diagram_congr (f := f) (g := f)
      (mul_mem_cells (KacMoody.gen_lunit_mem_cells lam [(-1, i)] i [])
        (KacMoody.gen_lcounit_mem_cells lam [] i [(-1, i)])) (one_mem_cells _ _)
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))).trans (diagram_one f)⟩

/-- Dots and the crossing on `E_i E_i 1_λ` satisfy the relations of the nilHecke algebra: a dot
slides through the crossing up to the identity, and the square of the crossing vanishes. -/
theorem diagram_nilHecke (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) :
    let f := strand lam i ≫ strand (lam + slRoot m i) i
    let x : SlCell m := KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) [(1, i)]
    let y : SlCell m := KacMoody.gen ℤ (slRoot m) lam [(1, i)] (KacMoody.Gen.dot i) []
    let t : SlCell m := KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross i i) []
    SlDiagrams.diagram f f (x * t - t * y) = 𝟙 f ∧ SlDiagrams.diagram f f (t * x - y * t) = 𝟙 f ∧
      SlDiagrams.diagram f f (t * t) = 0 := by
  intro f x y t
  have hx : x ∈ _ := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m)
    (regEx := KacMoody.leftReg) (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] i
      [(1, i)]
  have hy : y ∈ _ := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m)
    (regEx := KacMoody.leftReg) (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [(1, i)]
      i []
  have ht : t ∈ _ := KacMoody.gen_cross_mem_cells (k := ℤ) (α := slRoot m)
    (regEx := KacMoody.leftReg) (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] i i
      []
  have h1 : (1 : SlCell m) ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam f.1 f.1 :=
    one_mem_cells _ _
  have h2 := sub_mem (mul_mem_cells hx ht) (mul_mem_cells ht hy)
  have h3 := sub_mem (mul_mem_cells ht hx) (mul_mem_cells hy ht)
  refine ⟨((diagram_eq_iff (f := f) (g := f) h2 h1).2 (mem_ideal_of_mem (Or.inl ?_)
    (sub_mem h2 h1))).trans (diagram_one f), ((diagram_eq_iff (f := f) (g := f) h3 h1).2 ?_).trans
      (diagram_one f), ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
  · have e := neg_mem (mem_ideal_of_mem (R := fun lam x y =>
      KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
        KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (Or.inl (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))) (add_mem (sub_mem
          (mul_mem_cells hy ht) (mul_mem_cells ht hx)) h1))
    rwa [show -(y * t - t * x + 1) = t * x - y * t - 1 by abel] at e
  · have h4 := mul_mem_cells ht ht
    refine ((diagram_eq_iff (f := f) (g := f) h4 (zero_mem _)).2 (mem_ideal_of_mem
      (Or.inl (Or.inl ⟨i, i, rfl, rfl, ?_⟩)) (sub_mem h4 (zero_mem _)))).trans ?_
    · rw [sub_zero, slQ, if_pos rfl, KLRAlgebra.evalTwo_zero, sub_zero]; rfl
    · exact (KacMoody.Presented.cellOf_eq_cell (f := f) (g := f) (zero_mem _)).trans
        (cell_eq_zero_iff (f := f) (g := f).2 (zero_mem _))

/-- **The mixed relations.** For different colours the sideways crossing from `E_i F_j` to `F_j E_i`
and the one back are inverse to each other. -/
theorem diagram_mixed (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)} (hij : i ≠ j) :
    let f : slObj lam ⟶ slObj _ := homMk [(1, i), (-1, j)] rfl
    let g : slObj lam ⟶ slObj _ := homMk [(-1, j), (1, i)] rfl
    SlDiagrams.diagram f f
        (KacMoody.sigma ℤ (slRoot m) lam i j * KacMoody.sigma' ℤ (slRoot m) lam i j) =
        𝟙 f ∧
      SlDiagrams.diagram g g
        (KacMoody.sigma' ℤ (slRoot m) lam i j * KacMoody.sigma ℤ (slRoot m) lam i j) = 𝟙 g :=
  ⟨FurtherNotions.Foamation.diagram_mixed hij rfl, diagram_mixed' hij rfl⟩

/-- **The braid relation.** The two ways of crossing the strands `E_i E_j E_l`, first the left two
or first the right two, agree if the outer colours differ. For `i = l` they differ by the identity
if `j` is the next colour, by minus the identity if it is the one before, and agree otherwise. -/
theorem diagram_braid (lam : Fin (m - 1) → ℤ) (i j l : Fin (m - 1)) :
    let f : slObj lam ⟶ slObj _ := homMk [(1, i), (1, j), (1, l)] rfl
    let x : SlCell m := KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross i j) [(1, l)] *
      KacMoody.gen ℤ (slRoot m) lam [(1, j)] (KacMoody.Gen.cross i l) [] *
      KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross j l) [(1, i)]
    let y : SlCell m := KacMoody.gen ℤ (slRoot m) lam [(1, i)] (KacMoody.Gen.cross j l) [] *
      KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross i l) [(1, j)] *
      KacMoody.gen ℤ (slRoot m) lam [(1, l)] (KacMoody.Gen.cross i j) []
    (i ≠ l → ∀ g : slObj lam ⟶ slObj _, g.1 = [(1, l), (1, j), (1, i)] →
      SlDiagrams.diagram f g x = SlDiagrams.diagram f g y) ∧
    (i = l → SlDiagrams.diagram f f x = SlDiagrams.diagram f f
      (y + (if (j : ℕ) = i + 1 then 1 else if (i : ℕ) = j + 1 then -1 else 0 : ℤ) • 1)) := by
  refine ⟨fun hil g hg => FurtherNotions.Foamation.diagram_braid hil rfl hg, ?_⟩
  rintro rfl
  exact diagram_braid_self rfl

/-- **The powers of the dot on `E_i 1_λ` are independent.** If `λ` has labels with a rung `E_i`,
different polynomials in the dot have different classes. -/
theorem diagram_dot_powers {N : ℕ} {lam : Fin (m - 1) → ℤ} {ℓ ℓ' : Labels m} {i : Fin (m - 1)}
    (hℓ : ofWeight N lam = some ℓ) (h : (Rung.single (1, i)).act (some ℓ) = some ℓ')
    (p q : Polynomial ℤ) :
    SlDiagrams.diagram (strand lam i) (strand lam i) (Polynomial.aeval (strandDot lam i) p) =
      SlDiagrams.diagram (strand lam i) (strand lam i) (Polynomial.aeval (strandDot lam i) q) ↔
      p = q := by
  obtain ⟨h1, h2⟩ := act_single_data h
  have hd := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := KacMoody.leftReg)
    (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] i []
  have hc : ∀ p : Polynomial ℤ, Polynomial.aeval (strandDot lam i) p ∈
      cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom)
      (KacMoody.Gen.cod KacMoody.leftCod) lam (strand lam i).1 (strand lam i).1 := fun p => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun n _ => Submodule.smul_mem _ _ (pow_mem_cells hd n)
  rw [← sub_eq_zero (a := p), ← FurtherTheory.DotPowers.aeval_dot_mem_ideal_iff
    (lam := lam) (i := i) (fun ℓ₁ e => by
      obtain rfl := Option.some.inj e
      exact (ofWeight_eq_some_iff.1 hℓ).2) (fun e => by rw [e] at h1; simp at h1)
    (fun e => by rw [e] at h2; simp at h2; omega), map_sub]
  exact diagram_eq_iff (f := strand lam i) (g := strand lam i) (hc p) (hc q)

/-- At one node of `sl_3` the sign takes both values, along the root of the neighbour. -/
theorem slBubble_values :
    slBubble ℤ 3 ![0, 0] 1 = 1 ∧ slBubble ℤ 3 (![0, 0] + slRoot 3 0) 1 = -1 := by
  refine ⟨?_, ?_⟩
  · decide
  · rw [slBubble_add_slRoot]
    decide

/-- **Bubbles of degree zero.** The clockwise bubble with `λ_i - 1` dots and the counterclockwise
one with `-λ_i - 1` dots are the identity up to the sign `slBubble`. -/
theorem diagram_bubbles (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (n : ℕ) :
    let f : slObj lam ⟶ slObj lam := homMk [] rfl
    (lam i = n + 1 → SlDiagrams.diagram f f
      ((slBubble ℤ m lam i : ℤ) • KacMoody.bubbleCW ℤ (slRoot m) lam i n) = 𝟙 f) ∧
    (lam i = -(n + 1) → SlDiagrams.diagram f f
      ((slBubble ℤ m lam i : ℤ) • KacMoody.bubbleCCW ℤ (slRoot m) lam i n) = 𝟙 f) := by
  intro f
  have key {γ : SlCell m} (hγ : γ ∈ slCells lam [] [])
      (h : γ - algebraMap ℤ (SlCell m) (slBubble ℤ m lam i : ℤ) ∈
        KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam [] []) :
      SlDiagrams.diagram f f ((slBubble ℤ m lam i : ℤ) • γ) = 𝟙 f := by
    have hc : algebraMap ℤ (SlCell m) (slBubble ℤ m lam i : ℤ) ∈ slCells lam [] [] := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (one_mem_cells _ _)
    have k := zsmul_mem (mem_ideal_of_mem (R := fun lam x y => KacMoody.coreRel ℤ (slRoot m)
      (slQ ℤ m) lam x y ∪ KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y)
        (Or.inr h) (sub_mem hγ hc)) (slBubble ℤ m lam i : ℤ)
    rw [smul_sub, eq_intCast, ← zsmul_one, smul_smul, Int.units_coe_mul_self, one_smul] at k
    exact ((diagram_eq_iff (f := f) (g := f) (zsmul_mem hγ _) (one_mem_cells _ _)).2 k).trans
      (diagram_one f)
  exact ⟨fun h => key (KacMoody.bubbleCW_mem_cells lam i n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, n, by simp [slCoroot, h], rfl, rfl, rfl⟩)))))),
    fun h => key (KacMoody.bubbleCCW_mem_cells lam i n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨i, n, by simp [slCoroot, h], rfl, rfl,
        by rw [Int.units_inv_eq_self]⟩))))))))⟩

/-- **Double crossings** of strands of different colours. On neighbours they are the difference of
the dots on the two strands, the dot on `E_i` less that on `E_{i+1}`, and the identity otherwise. -/
theorem diagram_doubleCrossings (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)} (hij : i ≠ j) :
    let f : slObj lam ⟶ slObj _ := homMk [(1, i), (1, j)] rfl
    let γ : SlCell m := KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross i j) [] *
      KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.cross j i) []
    let x : SlCell m := KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) [(1, j)]
    let y : SlCell m := KacMoody.gen ℤ (slRoot m) lam [(1, i)] (KacMoody.Gen.dot j) []
    SlDiagrams.diagram f f γ = if (j : ℕ) = i + 1 then SlDiagrams.diagram f f (x - y) else
      if (i : ℕ) = j + 1 then SlDiagrams.diagram f f (y - x) else 𝟙 f := by
  intro f γ x y
  have hx : x ∈ slCells lam f.1 f.1 := KacMoody.gen_dot_mem_cells lam [] i [(1, j)]
  have hy : y ∈ slCells lam f.1 f.1 := KacMoody.gen_dot_mem_cells lam [(1, i)] j []
  have hγ : γ ∈ slCells lam f.1 f.1 := mul_mem_cells (KacMoody.gen_cross_mem_cells lam [] i j [])
    (KacMoody.gen_cross_mem_cells lam [] j i [])
  have key {δ : SlCell m} (hδ : δ ∈ slCells lam f.1 f.1)
      (h : KLRAlgebra.evalTwo (slQ ℤ m j i) 1 y x = δ) :
      SlDiagrams.diagram f f γ = SlDiagrams.diagram f f δ :=
    diagram_congr (f := f) (g := f) hγ hδ (Or.inl (Or.inl ⟨i, j, rfl, rfl, by rw [← h]; rfl⟩))
  split_ifs with h₁ h₂
  · refine key (sub_mem hx hy) ?_
    rw [FurtherTheory.evalTwo_slQ_of_adjacent (.inr h₁), slScalar, slScalar, if_pos h₁,
      if_neg (by omega)]
    simp [Algebra.smul_def, sub_eq_neg_add]
  · refine key (sub_mem hy hx) ?_
    rw [FurtherTheory.evalTwo_slQ_of_adjacent (.inl h₂), slScalar, slScalar, if_pos h₂,
      if_neg (by omega)]
    simp [Algebra.smul_def, sub_eq_add_neg]
  · refine (key (one_mem_cells _ _) ?_).trans (diagram_one f)
    rw [FurtherTheory.evalTwo_slQ_of_not_adjacent hij.symm (by omega), slScalar, if_neg h₁]
    simp [Algebra.smul_def]

/-- The clockwise bubble of colour `i` with `n` dots on the left of the strand `E_j`. -/
abbrev cwLeft (lam : Fin (m - 1) → ℤ) (j i : Fin (m - 1)) (n : ℕ) : SlCell m :=
  whisk ℤ [] [(1, j)] (KacMoody.bubbleCW ℤ (slRoot m) (lam + slRoot m j) i n)

/-- The clockwise bubble of colour `i` with `n` dots on the right of the strand `E_j`. -/
abbrev cwRight (lam : Fin (m - 1) → ℤ) (j i : Fin (m - 1)) (n : ℕ) : SlCell m :=
  whisk ℤ [(1, j)] [] (KacMoody.bubbleCW ℤ (slRoot m) lam i n)

/-- The counterclockwise bubble of colour `i` with `n` dots on the left of the strand `E_j`. -/
abbrev ccwLeft (lam : Fin (m - 1) → ℤ) (j i : Fin (m - 1)) (n : ℕ) : SlCell m :=
  whisk ℤ [] [(1, j)] (KacMoody.bubbleCCW ℤ (slRoot m) (lam + slRoot m j) i n)

/-- The counterclockwise bubble of colour `i` with `n` dots on the right of the strand `E_j`. -/
abbrev ccwRight (lam : Fin (m - 1) → ℤ) (j i : Fin (m - 1)) (n : ℕ) : SlCell m :=
  whisk ℤ [(1, j)] [] (KacMoody.bubbleCCW ℤ (slRoot m) lam i n)

open FurtherTheory.BubbleSlides in
/-- **Bubble slides** through a strand of the same colour (KL, Propositions 3.3 and 3.4, `i = j`).
With `λ_i = d + 1` the clockwise bubble of degree `a` on the left of `E_i` is the sum of the
`a + 1 - f` multiples of the bubble of degree `f` on its right with `a - f` dots on the strand; the
other way it takes three terms. -/
theorem diagram_bubbleSlide_self (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (d a n : ℕ) :
    (lam i = d + 1 → SlDiagrams.diagram (strand lam i) (strand lam i) (cwLeft lam i i (d + 2 + a)) =
      SlDiagrams.diagram (strand lam i) (strand lam i) (∑ f ∈ Finset.range (a + 1),
        (a + 1 - f) • (strandDot lam i ^ (a - f) * cwRight lam i i (d + f)))) ∧
    SlDiagrams.diagram (strand lam i) (strand lam i) (cwRight lam i i n) =
      SlDiagrams.diagram (strand lam i) (strand lam i) (cwLeft lam i i (n + 2) -
        2 • (strandDot lam i * cwLeft lam i i (n + 1)) +
          strandDot lam i ^ 2 * cwLeft lam i i n) := by
  have hd := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := KacMoody.leftReg)
    (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] i []
  have hl : ∀ n, cwLeft lam i i n ∈ _ := fun n =>
    whisk_left_mem_cells (KacMoody.bubbleCW_mem_cells (k := ℤ) (α := slRoot m) (lam + slRoot m i) i
      n)
  have hr : ∀ n, cwRight lam i i n ∈ _ := fun n =>
    whisk_right_mem_cells (j := i) (KacMoody.bubbleCW_mem_cells (k := ℤ) (α := slRoot m) lam i n)
  refine ⟨fun h => diagram_strand_eq (sum_mem fun f _ => nsmul_mem
    (mul_mem_cells (pow_mem_cells hd _) (hr _)) _) ?_, diagram_strand_eq
      (add_mem (sub_mem (hl _) (nsmul_mem (mul_mem_cells hd (hl _)) _))
        (mul_mem_cells (pow_mem_cells hd _) (hl _))) (cw_slide_self_right (by simp [slQ]))⟩
  have e := cw_slide_self (α := slRoot m) (R := fun lam x y =>
    KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (lam := lam) (i := i)
    (n := d + 2 + a) (K := a + 1) (by simp [slQ]) (by simp [slCoroot, h]; omega)
  have hb : ∀ f : ℕ, KacMoody.cwBubble ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam i f =
      KacMoody.bubbleCW ℤ (slRoot m) lam i (d + f) := fun f => by
    have h1 : slCoroot m i lam - 1 + f = ((d + f : ℕ) : ℤ) := by
      change lam i - 1 + f = _
      rw [h]
      push_cast
      ring
    rw [KacMoody.cwBubble, h1, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  simpa only [hb, Nat.add_sub_cancel] using e

open FurtherTheory.BubbleSlides in
/-- The slides of counterclockwise bubbles through a strand of the same colour. -/
theorem diagram_bubbleSlide_self_ccw (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (d a n : ℕ) :
    ((lam + slRoot m i) i = -(d + 1) →
      SlDiagrams.diagram (strand lam i) (strand lam i) (ccwRight lam i i (d + 2 + a)) =
        SlDiagrams.diagram (strand lam i) (strand lam i) (∑ f ∈ Finset.range (a + 1),
          (a + 1 - f) • (strandDot lam i ^ (a - f) * ccwLeft lam i i (d + f)))) ∧
    SlDiagrams.diagram (strand lam i) (strand lam i) (ccwLeft lam i i n) =
      SlDiagrams.diagram (strand lam i) (strand lam i) (ccwRight lam i i (n + 2) -
        2 • (strandDot lam i * ccwRight lam i i (n + 1)) +
          strandDot lam i ^ 2 * ccwRight lam i i n) := by
  have hd := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := KacMoody.leftReg)
    (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] i []
  have hl : ∀ n, ccwLeft lam i i n ∈ _ := fun n =>
    whisk_left_mem_cells (KacMoody.bubbleCCW_mem_cells (k := ℤ) (α := slRoot m) (lam + slRoot m i) i
      n)
  have hr : ∀ n, ccwRight lam i i n ∈ _ := fun n =>
    whisk_right_mem_cells (j := i) (KacMoody.bubbleCCW_mem_cells (k := ℤ) (α := slRoot m) lam i n)
  refine ⟨fun h => diagram_strand_eq (sum_mem fun f _ => nsmul_mem
    (mul_mem_cells (pow_mem_cells hd _) (hl _)) _) ?_, diagram_strand_eq
      (add_mem (sub_mem (hr _) (nsmul_mem (mul_mem_cells hd (hr _)) _))
        (mul_mem_cells (pow_mem_cells hd _) (hr _))) (ccw_slide_self_left (by simp [slQ]))⟩
  have e := ccw_slide_self (α := slRoot m) (R := fun lam x y =>
    KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (lam := lam) (i := i)
    (n := d + 2 + a) (K := a + 1) (by simp [slQ]) (by
      rw [show slCoroot m i (lam + slRoot m i) = _ from h]
      omega)
  have hb : ∀ f : ℕ,
      KacMoody.ccwBubble ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) (lam + slRoot m i) i f =
        KacMoody.bubbleCCW ℤ (slRoot m) (lam + slRoot m i) i (d + f) := fun f => by
    have h1 : -slCoroot m i (lam + slRoot m i) - 1 + f = ((d + f : ℕ) : ℤ) := by
      rw [show slCoroot m i (lam + slRoot m i) = _ from h]
      push_cast
      ring
    rw [KacMoody.ccwBubble, h1, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  simpa only [hb, Nat.add_sub_cancel] using e

open FurtherTheory.BubbleSlides in
/-- **Bubble slides** through a strand of a neighbouring colour, with the scalars `t_ij` of the
source (KL, Propositions 3.3 and 3.4, `i · j = -1`, where the scalars are `1`). -/
theorem diagram_bubbleSlide_neighbour (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)}
    (hij : (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1) (n : ℕ) :
    SlDiagrams.diagram (strand lam j) (strand lam j) (cwLeft lam j i n) =
      SlDiagrams.diagram (strand lam j) (strand lam j)
        ((slScalar ℤ m j i : ℤ) • (strandDot lam j * cwRight lam j i n) +
          (slScalar ℤ m i j : ℤ) • cwRight lam j i (n + 1)) ∧
    SlDiagrams.diagram (strand lam j) (strand lam j) (ccwRight lam j i n) =
      SlDiagrams.diagram (strand lam j) (strand lam j)
        ((slScalar ℤ m i j : ℤ) • ccwLeft lam j i (n + 1) +
          (slScalar ℤ m j i : ℤ) • (ccwLeft lam j i n * strandDot lam j)) := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  have hd := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := KacMoody.leftReg)
    (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] j []
  have hr : ∀ n, cwRight lam j i n ∈ _ := fun n =>
    whisk_right_mem_cells (j := j) (KacMoody.bubbleCW_mem_cells (k := ℤ) (α := slRoot m) lam i n)
  have hl' : ∀ n, ccwLeft lam j i n ∈ _ := fun n =>
    whisk_left_mem_cells (KacMoody.bubbleCCW_mem_cells (k := ℤ) (α := slRoot m) (lam + slRoot m j) i
      n)
  have hQ : slQ ℤ m j i = MvPolynomial.C (slScalar ℤ m j i : ℤ) * MvPolynomial.X 0 +
      MvPolynomial.C (slScalar ℤ m i j : ℤ) * MvPolynomial.X 1 := by
    rw [slQ, if_neg hne.symm, if_pos hij]
  have hQ' : slQ ℤ m i j = MvPolynomial.C (slScalar ℤ m i j : ℤ) * MvPolynomial.X 0 +
      MvPolynomial.C (slScalar ℤ m j i : ℤ) * MvPolynomial.X 1 := by
    rw [slQ, if_neg hne, if_pos hij.symm]
  exact ⟨diagram_strand_eq (add_mem (Submodule.smul_mem _ _ (mul_mem_cells hd (hr _)))
      (Submodule.smul_mem _ _ (hr _))) (cw_slide_linear slQ_symm hne hQ),
    diagram_strand_eq (add_mem (Submodule.smul_mem _ _ (hl' _))
      (Submodule.smul_mem _ _ (mul_mem_cells (hl' _) hd))) (ccw_slide_linear slQ_symm hne hQ')⟩

open FurtherTheory.BubbleSlides in
/-- The slide of a clockwise bubble solved for the bubble on the right of the strand. -/
theorem diagram_bubbleSlide_neighbour_right (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)}
    (hij : (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1) {d : ℕ} (h : lam i = d + 2) (a : ℕ) :
    SlDiagrams.diagram (strand lam j) (strand lam j) (cwRight lam j i (d + 1 + a)) =
      SlDiagrams.diagram (strand lam j) (strand lam j) (∑ f ∈ Finset.range (a + 1),
        (slScalar ℤ m i j : ℤ) • (strandDot lam j ^ f * cwLeft lam j i (d + a - f))) := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  have hd := KacMoody.gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := KacMoody.leftReg)
    (domEx := KacMoody.leftDom) (codEx := KacMoody.leftCod) lam [] j []
  have hl : ∀ n, cwLeft lam j i n ∈ _ := fun n =>
    whisk_left_mem_cells (KacMoody.bubbleCW_mem_cells (k := ℤ) (α := slRoot m) (lam + slRoot m j) i
      n)
  have hQ : slQ ℤ m j i = MvPolynomial.C (slScalar ℤ m j i : ℤ) * MvPolynomial.X 0 +
      MvPolynomial.C (slScalar ℤ m i j : ℤ) * MvPolynomial.X 1 := by
    rw [slQ, if_neg hne.symm, if_pos hij]
  refine diagram_strand_eq (sum_mem fun f _ => Submodule.smul_mem _ _
    (mul_mem_cells (pow_mem_cells hd _) (hl _))) ?_
  have e := cw_slide_linear_right (α := slRoot m) (R := fun lam x y =>
    KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (lam := lam)
    slQ_symm hne hQ (d := d) (by rw [show slCoroot m i lam = _ from h]; omega) a
  have hs : -(slScalar ℤ m i j : ℤ) * (slScalar ℤ m j i : ℤ) = 1 := by
    rcases hij with h | h <;> simp [slScalar, h] <;> omega
  simp only [Int.units_inv_eq_self, hs, one_pow, mul_one] at e
  exact e

open FurtherTheory.BubbleSlides in
/-- Bubbles slide freely through strands of distant colours. -/
theorem diagram_bubbleSlide_far (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)} (hne : i ≠ j)
    (hij : ¬((i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1)) (n : ℕ) :
    SlDiagrams.diagram (strand lam j) (strand lam j) (cwLeft lam j i n) =
      SlDiagrams.diagram (strand lam j) (strand lam j) (cwRight lam j i n) ∧
    SlDiagrams.diagram (strand lam j) (strand lam j) (ccwRight lam j i n) =
      SlDiagrams.diagram (strand lam j) (strand lam j) (ccwLeft lam j i n) := by
  have hr := whisk_right_mem_cells (j := j)
    (KacMoody.bubbleCW_mem_cells (k := ℤ) (α := slRoot m) lam i n)
  have hl := whisk_left_mem_cells
    (KacMoody.bubbleCCW_mem_cells (k := ℤ) (α := slRoot m) (lam + slRoot m j) i n)
  have hQ : slQ ℤ m j i = MvPolynomial.C 1 := by
    rw [slQ, if_neg hne.symm, if_neg hij, slScalar, if_neg fun h => hij (Or.inr h), Units.val_one]
  have hQ' : slQ ℤ m i j = MvPolynomial.C 1 := by
    rw [slQ, if_neg hne, if_neg fun h => hij h.symm, slScalar, if_neg fun h => hij (Or.inl h),
      Units.val_one]
  have e := cw_slide_constant (α := slRoot m) (R := fun lam x y =>
    KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (lam := lam) (n := n)
    slQ_symm hne hQ
  have e' := ccw_slide_constant (α := slRoot m) (R := fun lam x y =>
    KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (lam := lam) (n := n)
    slQ_symm hne hQ'
  erw [one_smul] at e e'
  exact ⟨diagram_strand_eq hr e, diagram_strand_eq hl e'⟩

end Diagrams

section Foams

/-! ### Classes of foams -/

/-- The foam without pieces is the identity. -/
theorem foam_one {a b : FoamDiagrams m} (f : a ⟶ b) : FoamDiagrams.foam f f 1 = 𝟙 f :=
  (dif_pos (one_mem_cells _ _)).trans (id_eq_cell f).symm

/-- Products of foams are composites, and the difference of the dots on `1, 1` is not zero. -/
theorem foam_values {a b : FoamDiagrams m} {f g h : a ⟶ b} {ρ σ : Cell m}
    (hρ : ρ ∈ foamCells a.as f.1 g.1) (hσ : σ ∈ foamCells a.as g.1 h.1) :
    FoamDiagrams.foam f g ρ ≫ FoamDiagrams.foam g h σ = FoamDiagrams.foam f h (ρ * σ) ∧
      FoamDiagrams.foam emptyLadder emptyLadder dots ≠ 0 := by
  constructor
  · refine Eq.trans (congrArg₂ (· ≫ ·) (dif_pos hρ) (dif_pos hσ)) ?_
    exact (cell_comp_cell hρ hσ).trans (dif_pos (mul_mem_cells hρ hσ)).symm
  · intro e
    have e' : cell emptyLadder emptyLadder dots dots_mem.1 = 0 := by
      unfold FoamDiagrams.foam at e
      split_ifs at e with hh
      · exact e
      · exact absurd dots_mem.1 hh
    exact dots_notMem (foamIdeal_le_zeroIdeal
      ((cell_eq_zero_iff (R := relations) (f := emptyLadder) (g := emptyLadder)
        (hm := dots_mem.1)).1 e'))

/-- Combinations that differ from `1`, `-1` or `0` by relations have these classes. -/
theorem foam_eq {x y : Option (Labels m)}
    {f : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ PresentedBicategory.mk y} {ρ : Cell m}
    (hρ : ρ ∈ foamCells x f.1 f.1) :
    (ρ ∈ foamIdeal x f.1 f.1 → FoamDiagrams.foam f f ρ = 0) ∧
    (ρ - 1 ∈ foamIdeal x f.1 f.1 → FoamDiagrams.foam f f ρ = 𝟙 f) ∧
    (ρ + 1 ∈ foamIdeal x f.1 f.1 → FoamDiagrams.foam f f ρ = -𝟙 f) := by
  have e : FoamDiagrams.foam f f ρ = cell (R := relations) f f ρ hρ := dif_pos hρ
  have h1 : (1 : Cell m) ∈ foamCells x f.1 f.1 := one_mem_cells x f.1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e]
    exact (cell_eq_zero_iff (R := relations) (f := f) (g := f) (hm := hρ)).2 h
  · rw [e, id_eq_cell f]
    exact (cell_eq_cell_iff (R := relations) (f := f) (g := f) (hm := hρ) (hn := h1)).2 h
  refine eq_neg_of_add_eq_zero_left ?_
  rw [e, id_eq_cell f]
  have hs := cell_add (R := relations) (f := f) (g := f) hρ h1
  rw [← hs]
  exact (cell_eq_zero_iff (R := relations) (f := f) (g := f) (hm := add_mem hρ h1)).2 h

/-- The empty ladder over `ℓ`. -/
abbrev idLadder (ℓ : Labels 2) :
    (PresentedBicategory.mk (some ℓ) : FoamDiagrams 2) ⟶ PresentedBicategory.mk (some ℓ) :=
  homMk [] rfl

/-- The bubble `create a`, `annihilate a` as a foam on the empty ladder over `ℓ`. -/
abbrev bubbleFoam (ℓ : Labels 2) (a : Step 2) : Cell 2 :=
  foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.annihilate a) []

/-- The bubble with a dot. -/
abbrev dottedBubbleFoam (ℓ : Labels 2) (a : Step 2) : Cell 2 :=
  foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] *
    foamCell (some ℓ) [] (.annihilate a) []

/-- A bubble lies between empty ladders. -/
theorem bubbleFoam_mem (ℓ : Labels 2) (a : Step 2) : bubbleFoam ℓ a ∈ foamCells (some ℓ) [] [] :=
  mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse]) rfl rfl)
    (foamCell_mem_of_eq rfl rfl)

/-- Subtracting a multiple of the identity keeps a foam between empty ladders. -/
theorem sub_smul_one_mem {ℓ : Labels 2} {n : ℤ} {ρ : Cell 2} (h : ρ ∈ foamCells (some ℓ) [] []) :
    ρ - n • 1 ∈ foamCells (some ℓ) [] [] :=
  sub_mem h (Submodule.smul_mem _ _ (one_mem_cells _ _))

/-- The values of closed foams in a sheet labelled `2`: the sphere bounding a digon is `0` without a
dot and `1`, turned over `-1`, with one dot. -/
theorem foam_bubbles :
    FoamDiagrams.foam (idLadder twoZero) (idLadder twoZero) (bubbleFoam twoZero up) = 0 ∧
    FoamDiagrams.foam (idLadder twoZero) (idLadder twoZero) (dottedBubbleFoam twoZero up) =
      𝟙 (idLadder twoZero) ∧
    FoamDiagrams.foam (idLadder ![0, 2]) (idLadder ![0, 2]) (dottedBubbleFoam ![0, 2] down) =
      -𝟙 (idLadder ![0, 2]) := by
  have hd : ∀ ℓ a, dottedBubbleFoam ℓ a ∈ foamCells (some ℓ) [] [] := fun ℓ a =>
    mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq
      (t := [.single a, .single a.reverse]) rfl rfl)) (foamCell_mem_of_eq rfl rfl)
  refine ⟨?_, ?_, ?_⟩
  · refine (foam_eq (f := idLadder _) (bubbleFoam_mem _ _)).1 ?_
    exact mem_foamIdeal (Or.inr (Or.inl (.bubble_two up twoZero rfl rfl rfl))) (bubbleFoam_mem _ _)
  · refine (foam_eq (f := idLadder _) (hd _ _)).2.1 ?_
    have := mem_foamIdeal (x := some twoZero)
      (Or.inr (Or.inl (.bubble_two_dot up twoZero rfl rfl rfl))) (sub_smul_one_mem (hd _ _))
    rwa [show digonSign up twoZero = 1 by decide, one_smul] at this
  · refine (foam_eq (f := idLadder _) (hd _ _)).2.2 ?_
    have := mem_foamIdeal (x := some (![0, 2] : Labels 2))
      (Or.inr (Or.inl (.bubble_two_dot down ![0, 2] rfl rfl rfl))) (sub_smul_one_mem (hd _ _))
    rwa [show digonSign down ![0, 2] = -1 by decide, neg_one_smul, sub_neg_eq_add] at this

/-- In the sheets `1, 0` and `2, 1` the sphere bounding a digon is `1` and `-1`. -/
theorem foam_bubbles_one :
    FoamDiagrams.foam (idLadder ![1, 0]) (idLadder ![1, 0]) (bubbleFoam ![1, 0] up) =
      𝟙 (idLadder ![1, 0]) ∧
    FoamDiagrams.foam (idLadder ![2, 1]) (idLadder ![2, 1]) (bubbleFoam ![2, 1] up) =
      -𝟙 (idLadder ![2, 1]) := by
  constructor
  · refine (foam_eq (f := idLadder _) (bubbleFoam_mem _ _)).2.1 ?_
    have := mem_foamIdeal (x := some (![1, 0] : Labels 2))
      (Or.inr (Or.inl (.bubble up ![1, 0] rfl rfl))) (sub_smul_one_mem (bubbleFoam_mem _ _))
    rwa [show digonSign up ![1, 0] = 1 by decide, one_smul] at this
  · refine (foam_eq (f := idLadder _) (bubbleFoam_mem _ _)).2.2 ?_
    have := mem_foamIdeal (x := some (![2, 1] : Labels 2))
      (Or.inr (Or.inl (.bubble up ![2, 1] rfl rfl))) (sub_smul_one_mem (bubbleFoam_mem _ _))
    rwa [show digonSign up ![2, 1] = -1 by decide, neg_one_smul, sub_neg_eq_add] at this

/-- The identity of `2, 0` and its negative differ, so the values `1` and `-1` differ. -/
theorem foam_values_distinct : 𝟙 (idLadder twoZero) ≠ -𝟙 (idLadder twoZero) := by
  intro h
  have h2 : (2 : ℤ) • 𝟙 (idLadder twoZero) = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  rw [id_eq_cell] at h2
  exact Colouring.smul_one_notMem_relationsZero (ℓ := twoZero)
    (fun j => by fin_cases j <;> decide) (fun c hc => bottom_of_mem_foamCells hc) (by norm_num)
    (foamIdeal_le_zeroIdeal ((cell_eq_zero_iff (R := relations) (f := idLadder twoZero)
      (g := idLadder twoZero) (hm := Submodule.smul_mem _ (2 : ℤ) (one_mem_cells _ _))).1
        ((cell_smul 2 _).trans h2)))

/-- The ladder `E F` over the labels `ℓ`. -/
abbrev circleLadder (ℓ : Labels 2)
    (h : wordAct Rung.act [.single up, .single down] (some ℓ) = some ℓ) :
    (PresentedBicategory.mk (some ℓ) : FoamDiagrams 2) ⟶ PresentedBicategory.mk (some ℓ) :=
  homMk [.single up, .single down] h

/-- The cut tube: annihilation followed by creation. -/
abbrev cutFoam (ℓ : Labels 2) : Cell 2 :=
  foamCell (some ℓ) [] (.annihilate up) [] * foamCell (some ℓ) [] (.create up) []

/-- A cut tube lies between the ladders of a circle. -/
theorem cutFoam_mem (ℓ : Labels 2) :
    cutFoam ℓ ∈ foamCells (some ℓ) [.single up, .single down] [.single up, .single down] :=
  mul_mem_cells (foamCell_mem_of_eq (t := []) rfl rfl) (foamCell_mem_of_eq rfl rfl)

/-- In the sheet `1, 0` a tube is the cut tube and in `2, 1` minus it. -/
theorem foam_tubes
    (h10 : wordAct Rung.act [.single up, .single down] (some ![1, 0]) = some ![1, 0])
    (h21 : wordAct Rung.act [.single up, .single down] (some ![2, 1]) = some ![2, 1]) :
    FoamDiagrams.foam (circleLadder _ h10) (circleLadder _ h10) (cutFoam ![1, 0]) =
      𝟙 (circleLadder _ h10) ∧
    FoamDiagrams.foam (circleLadder _ h21) (circleLadder _ h21) (cutFoam ![2, 1]) =
      -𝟙 (circleLadder _ h21) := by
  have hI : ∀ {ℓ : Labels 2} (n : ℤ), cutFoam ℓ - n • 1 ∈
      foamCells (some ℓ) [.single up, .single down] [.single up, .single down] := fun {ℓ} n =>
    sub_mem (cutFoam_mem ℓ) (Submodule.smul_mem _ _ (one_mem_cells _ _))
  constructor
  · refine (foam_eq (f := circleLadder _ h10) (cutFoam_mem _)).2.1 ?_
    have := mem_foamIdeal (x := some (![1, 0] : Labels 2))
      (Or.inr (Or.inl (.tube up ![1, 0] rfl rfl))) (hI _)
    rwa [show digonSign up ![1, 0] = 1 by decide, one_smul] at this
  · refine (foam_eq (f := circleLadder _ h21) (cutFoam_mem _)).2.2 ?_
    have := mem_foamIdeal (x := some (![2, 1] : Labels 2))
      (Or.inr (Or.inl (.tube up ![2, 1] rfl rfl))) (hI _)
    rwa [show digonSign up ![2, 1] = -1 by decide, neg_one_smul, sub_neg_eq_add] at this

/-- **Cutting a neck.** Over `2, 0` the identity is the cut neck with a dot below plus that with a
dot above. -/
theorem foam_necks
    (h20 : wordAct Rung.act [.single up, .single down] (some twoZero) = some twoZero) :
    FoamDiagrams.foam (circleLadder _ h20) (circleLadder _ h20)
        (cutFoam twoZero * foamCell (some twoZero) [.single up] (.rungDot down) [] +
          foamCell (some twoZero) [] (.rungDot up) [.single down] * cutFoam twoZero) =
      𝟙 (circleLadder _ h20) := by
  have hr : (up.reverse : Step 2) = down := by decide
  have hN : cutFoam twoZero * foamCell (some twoZero) [.single up] (.rungDot down) [] +
      foamCell (some twoZero) [] (.rungDot up) [.single down] * cutFoam twoZero ∈
      foamCells (some twoZero) [.single up, .single down] [.single up, .single down] :=
    add_mem (mul_mem_cells (cutFoam_mem _) (foamCell_mem_of_eq rfl rfl))
      (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (cutFoam_mem _))
  refine (foam_eq (f := circleLadder _ h20) hN).2.1 ?_
  have hN' := sub_mem hN (Submodule.smul_mem _ (digonSign up twoZero) (one_mem_cells _ _))
  have := mem_foamIdeal (x := some twoZero)
    (Or.inr (Or.inl (.neck up twoZero rfl rfl rfl))) (by
      simpa [cutFoam, hr, foamCell_rungDot_congr hr, mul_assoc] using hN')
  rw [show digonSign up twoZero = 1 by decide, one_smul] at this
  simpa [cutFoam, hr, foamCell_rungDot_congr hr, mul_assoc] using this

/-- Over `1, 1` two saddles are the dot on the right less that on the left. -/
theorem foam_saddles :
    FoamDiagrams.foam emptyLadder emptyLadder (bubbleFoam oneOne up) =
      FoamDiagrams.foam emptyLadder emptyLadder dots := by
  have hS := bubbleFoam_mem oneOne up
  refine Eq.trans (dif_pos hS) (Eq.trans ?_ (dif_pos dots_mem.1).symm)
  exact (cell_eq_cell_iff (R := relations) (f := emptyLadder) (g := emptyLadder)
    (hm := hS) (hn := dots_mem.1)).2 (mem_foamIdeal
      (Or.inr (Or.inl (.saddle up oneOne rfl rfl rfl))) (sub_mem hS dots_mem.1))

/-- The ladders of the cuts exist. -/
theorem foam_necks_hyps :
    wordAct Rung.act [.single up, .single down] (some ![1, 0]) = some ![1, 0] ∧
      wordAct Rung.act [.single up, .single down] (some ![2, 1]) = some ![2, 1] ∧
      wordAct Rung.act [.single up, .single down] (some twoZero) = some twoZero := by decide

/-- The degrees: two dots differ in degree `2`, the birth of a circle in a sheet labelled `2` has
degree `-1`, two saddles have degree `2` and the dotted bubble degree `0`. -/
theorem foam_degrees :
    FoamDiagrams.foam emptyLadder emptyLadder dots ∈ Grading.deg emptyLadder emptyLadder 2 ∧
    FoamDiagrams.foam (idLadder twoZero) (circleLadder twoZero foam_necks_hyps.2.2)
        (foamCell (some twoZero) [] (.create up) []) ∈
      Grading.deg (idLadder twoZero) (circleLadder twoZero foam_necks_hyps.2.2) (-1) ∧
    FoamDiagrams.foam emptyLadder emptyLadder (bubbleFoam oneOne up) ∈
      Grading.deg emptyLadder emptyLadder 2 ∧
    FoamDiagrams.foam (idLadder twoZero) (idLadder twoZero) (dottedBubbleFoam twoZero up) ∈
      Grading.deg (idLadder twoZero) (idLadder twoZero) 0 := by
  have key : ∀ {ℓ : Labels 2} {f g : (PresentedBicategory.mk (some ℓ) : FoamDiagrams 2) ⟶
      PresentedBicategory.mk (some ℓ)} {ρ : Cell 2} {d : ℤ},
      ρ ∈ cellsDeg (some ℓ) f.1 g.1 d → FoamDiagrams.foam f g ρ ∈ Grading.deg f g d :=
    fun {ℓ f g ρ d} h => by
      have e : FoamDiagrams.foam f g ρ = cell (R := relations) f g ρ h.1 := dif_pos h.1
      rw [e]
      exact Hom₂.mk_mem_degree h.1 h.2
  have hc : ∀ (ℓ : Labels 2) {d : ℤ}, 1 - ((ℓ 0 : ℤ) - ℓ 1) = d →
      foamCell (some ℓ) [] (.create up) [] ∈ cellsDeg (some ℓ) [] [.single up, .single down] d :=
    fun ℓ d h => create_mem_cellsDeg (a := up) h
  have ha : ∀ (ℓ : Labels 2) {d : ℤ}, 1 - ((ℓ 0 : ℤ) - ℓ 1) = d →
      foamCell (some ℓ) [] (.annihilate up) [] ∈
        cellsDeg (some ℓ) [.single up, .single down] [] d :=
    fun ℓ d h => annihilate_mem_cellsDeg (a := up) h
  refine ⟨key dots_mem, key (hc twoZero (by decide)), key (cellsDeg_of_eq (mul_mem_cellsDeg
    (hc oneOne (d := 1) (by decide)) (ha oneOne (d := 1) (by decide))) (by norm_num)), ?_⟩
  refine key (cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg (hc twoZero (d := -1) (by decide))
    ?_) (ha twoZero (d := -1) (by decide))) (d := -1 + 2 + -1) (by norm_num))
  exact foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl

/-- Two combinations of foams have the same class exactly if they differ by a consequence of the
relations. -/
theorem foam_eq_iff {a b : FoamDiagrams m} {f g : a ⟶ b} {ρ σ : Cell m}
    (hρ : ρ ∈ foamCells a.as f.1 g.1) (hσ : σ ∈ foamCells a.as f.1 g.1) :
    FoamDiagrams.foam f g ρ = FoamDiagrams.foam f g σ ↔ ρ - σ ∈ foamIdeal a.as f.1 g.1 :=
  (iff_of_eq (congrArg₂ (· = ·) (dif_pos hρ) (dif_pos hσ))).trans
    (cell_eq_cell_iff (R := relations) (f := f) (g := g) (hm := hρ) (hn := hσ))

/-- **The class itself.** A linear map on the combinations of foams between two ladders that vanishes
on the relations has at the class of a combination its value at the combination: no sign enters
between different ladders. -/
theorem liftTo_foam {N : Type*} [AddCommGroup N] {a b : FoamDiagrams m} {f g : a ⟶ b}
    (φ : Cell m →ₗ[ℤ] N) (hφ : ∀ ρ ∈ foamIdeal a.as f.1 g.1, φ ρ = 0) {ρ : Cell m}
    (hρ : ρ ∈ foamCells a.as f.1 g.1) :
    Hom₂.liftTo φ hφ (FoamDiagrams.foam f g ρ) = φ ρ :=
  congrArg (Hom₂.liftTo φ hφ) (dif_pos hρ)

/-- **Classes are evaluations.** Two combinations of foams between the same ladders have the same
class exactly if they evaluate alike on every colouring of the ladder below them, the two pigments
being opposite values with a transcendental square. -/
theorem foam_eq_iff_evaluation {K : Type*} [Field K] {v : Bool → K} (hne : v false ≠ v true)
    (hadd : v false + v true = 0)
    (hval : ∀ f : Polynomial ℤ, f.eval₂ (Int.castRingHom K) (v false ^ 2) = 0 → f = 0)
    {a b : FoamDiagrams m} {f g : a ⟶ b} {ρ σ : Cell m} (hρ : ρ ∈ foamCells a.as f.1 g.1)
    (hσ : σ ∈ foamCells a.as f.1 g.1) :
    FoamDiagrams.foam f g ρ = FoamDiagrams.foam f g σ ↔
      ∀ s, IsPath Colouring.fits Colouring.rungMove a.as f.1 s →
        pathOp ℤ (Colouring.genOp v) ρ (Finsupp.single s 1) =
          pathOp ℤ (Colouring.genOp v) σ (Finsupp.single s 1) := by
  refine (foam_eq_iff hρ hσ).trans ((FurtherTheory.Sl2Foam.mem_foamIdeal_iff_invisible hne hadd hval
    (sub_mem hρ hσ)).trans (forall₂_congr fun s _ => ?_))
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]

/-- **The universal construction.** On ladders from labels `0` and `2` to themselves two
combinations have the same class exactly if all closed foams that they complete to agree. -/
theorem foam_eq_iff_closed {a : FoamDiagrams m} {ℓ : Labels m} (ha : a.as = some ℓ)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {f g : a ⟶ a} {ρ σ : Cell m} (hρ : ρ ∈ foamCells a.as f.1 g.1)
    (hσ : σ ∈ foamCells a.as f.1 g.1) :
    FoamDiagrams.foam f g ρ = FoamDiagrams.foam f g σ ↔
      ∀ α ∈ foamCells a.as [] f.1, ∀ β ∈ foamCells a.as g.1 [],
        FoamDiagrams.foam (𝟙 a) (𝟙 a) (α * ρ * β) = FoamDiagrams.foam (𝟙 a) (𝟙 a) (α * σ * β) := by
  have key : ∀ α ∈ foamCells a.as [] f.1, ∀ β ∈ foamCells a.as g.1 [],
      (FoamDiagrams.foam (𝟙 a) (𝟙 a) (α * ρ * β) = FoamDiagrams.foam (𝟙 a) (𝟙 a) (α * σ * β) ↔
        α * (ρ - σ) * β ∈ foamIdeal a.as [] []) := fun α hα β hβ => by
    rw [mul_sub, sub_mul]
    exact foam_eq_iff (f := 𝟙 a) (g := 𝟙 a) (mul_mem_cells (mul_mem_cells hα hρ) hβ)
      (mul_mem_cells (mul_mem_cells hα hσ) hβ)
  rw [foam_eq_iff hρ hσ]
  refine ⟨fun h α hα β hβ => (key α hα β hβ).2 (mul_mem_ideal_of_mem_cells
    (mul_mem_ideal_of_mem_cells' hα h) hβ), fun h => ?_⟩
  have hf := f.2
  have hg := g.2
  have hc := sub_mem hρ hσ
  have h' := fun α β hα hβ => (key α hα β hβ).1 (h α hα β hβ)
  generalize f.1 = u at hf hc h' ⊢
  generalize g.1 = w at hg hc h' ⊢
  rw [ha] at hf hg hc h' ⊢
  exact FurtherTheory.FreeFoam.mem_foamIdeal_of_closed_off h02 hf hg hc h'

/-- Ladders beside a foam are 1-morphisms composed with its class. -/
theorem foam_whisker {a b c : FoamDiagrams m} {f g : a ⟶ b} {ρ : Cell m}
    (hρ : ρ ∈ foamCells a.as f.1 g.1) (p : b ⟶ c) (q : c ⟶ a) :
    FoamDiagrams.foam f g ρ ▷ p = FoamDiagrams.foam (f ≫ p) (g ≫ p) (whisk ℤ p.1 [] ρ) ∧
      q ◁ FoamDiagrams.foam f g ρ = FoamDiagrams.foam (q ≫ f) (q ≫ g) (whisk ℤ [] q.1 ρ) := by
  have e : FoamDiagrams.foam f g ρ = cell f g ρ hρ := dif_pos hρ
  constructor
  · refine (congrArg (· ▷ p) e).trans ((cell_whiskerRight p hρ).trans ?_)
    exact (dif_pos _).symm
  · refine (congrArg (q ◁ ·) e).trans ((whiskerLeft_cell q hρ).trans ?_)
    exact (dif_pos _).symm

/-- The ladder with one rung `r` over the labels `ℓ`. -/
abbrev rungLadder {ℓ ℓ' : Labels m} (r : Rung m) (h : wordAct Rung.act [r] (some ℓ) = some ℓ') :
    (PresentedBicategory.mk (some ℓ) : FoamDiagrams m) ⟶ PresentedBicategory.mk (some ℓ') :=
  homMk [r] h

/-- **The powers of a dot are independent**: on a rung labelled `1` different polynomials in the dot
have different classes, so the parameter, which is the square of a dot, is free. -/
theorem foam_dot_powers {ℓ ℓ' : Labels m} {a : Step m}
    (h : wordAct Rung.act [.single a] (some ℓ) = some ℓ') (p q : Polynomial ℤ) :
    FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (Polynomial.aeval (foamCell (some ℓ) [] (.rungDot a) []) p) =
      FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (Polynomial.aeval (foamCell (some ℓ) [] (.rungDot a) []) q) ↔ p = q := by
  obtain ⟨h1, h2⟩ := act_single_data h
  have hd : foamCell (some ℓ) [] (.rungDot a) [] ∈ foamCells (some ℓ) [.single a] [.single a] :=
    foamCell_mem_of_eq rfl rfl
  have hc : ∀ p : Polynomial ℤ, Polynomial.aeval (foamCell (some ℓ) [] (.rungDot a) []) p ∈
      foamCells (some ℓ) [.single a] [.single a] := fun p => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun n _ => Submodule.smul_mem _ _ (pow_mem_cells hd n)
  refine (foam_eq_iff (f := rungLadder _ h) (g := rungLadder _ h) (hc p) (hc q)).trans ?_
  rw [← map_sub, ← sub_eq_zero (a := p)]
  exact FurtherTheory.DotPowers.aeval_rungDot_mem_foamIdeal_iff
    (fun e => by rw [e] at h1; simp at h1) (fun e => by rw [e] at h2; simp at h2; omega)

/-- Two dots on an upright labelled `1` are the parameter. -/
theorem foam_two_dots {a : FoamDiagrams m} {ℓ : Labels m} (ha : a.as = some ℓ) {j : Fin m}
    (h : ℓ j = 1) :
    FoamDiagrams.foam (𝟙 a) (𝟙 a) (foamCell a.as [] (.dot j) [] * foamCell a.as [] (.dot j) []) =
      FoamDiagrams.foam (𝟙 a) (𝟙 a) (foamCell a.as [] .param []) := by
  have hd : foamCell a.as [] (.dot j) [] ∈ foamCells a.as [] [] := foamCell_mem_of_eq rfl rfl
  have hp : foamCell a.as [] .param [] ∈ foamCells a.as [] [] := foamCell_mem_of_eq rfl rfl
  exact (foam_eq_iff (f := 𝟙 a) (g := 𝟙 a) (mul_mem_cells hd hd) hp).2 (mem_foamIdeal
    (Or.inr (Or.inl (.two_dots j ℓ ha h))) (sub_mem (mul_mem_cells hd hd) hp))

/-- **Parameter zero.** In the quotient in which the three-dotted sphere is `0` the class of a
combination of foams vanishes exactly if the combination follows from the relations and the
vanishing of that sphere. -/
theorem foam_toZero_eq_zero_iff {a b : FoamDiagrams m} {f g : a ⟶ b} {ρ : Cell m}
    (hρ : ρ ∈ foamCells a.as f.1 g.1) :
    (FoamDiagrams.toZero m).map₂ (FoamDiagrams.foam f g ρ) = 0 ↔ ρ ∈ zeroIdeal a.as f.1 g.1 := by
  have e : FoamDiagrams.foam f g ρ = cell f g ρ hρ := dif_pos hρ
  rw [e]
  refine (cell_eq_zero_iff (R := relationsZero) (f := (FoamDiagrams.toZero m).map f)
    (g := (FoamDiagrams.toZero m).map g)
    (hm := subst_mem_cells (Gen.toCell_mem_cells m) hρ)).trans ?_
  rw [show subst (Gen.toCell m) ρ = ρ from subst_ι_self ρ]
  exact Iff.rfl

/-- At parameter zero the three-dotted sphere and two dots on an upright labelled `1` are `0`, as in
Khovanov homology, and over `1, 1` the two dots differ. -/
theorem foam_toZero_values {a : FoamDiagrams m} {ℓ : Labels m} (ha : a.as = some ℓ) {j : Fin m}
    (h : ℓ j = 1) :
    (FoamDiagrams.toZero m).map₂ (FoamDiagrams.foam (𝟙 a) (𝟙 a) (foamCell a.as [] .param [])) = 0 ∧
      (FoamDiagrams.toZero m).map₂ (FoamDiagrams.foam (𝟙 a) (𝟙 a)
        (foamCell a.as [] (.dot j) [] * foamCell a.as [] (.dot j) [])) = 0 ∧
      (FoamDiagrams.toZero 2).map₂ (FoamDiagrams.foam emptyLadder emptyLadder dots) ≠ 0 := by
  have hp : foamCell a.as [] .param [] ∈ foamCells a.as [] [] := foamCell_mem_of_eq rfl rfl
  have h0 : (FoamDiagrams.toZero m).map₂
      (FoamDiagrams.foam (𝟙 a) (𝟙 a) (foamCell a.as [] .param [])) = 0 :=
    (foam_toZero_eq_zero_iff (f := 𝟙 a) (g := 𝟙 a) hp).2 param_mem_zeroIdeal
  exact ⟨h0, (congrArg _ (foam_two_dots ha h)).trans h0, fun hd =>
    dots_notMem ((foam_toZero_eq_zero_iff (f := emptyLadder) (g := emptyLadder) dots_mem.1).1 hd)⟩

/-- Cup and cap beside a rung straighten, on either side. -/
theorem foam_zigzag {ℓ ℓ' : Labels m} {a : Step m}
    (h : wordAct Rung.act [.single a] (some ℓ) = some ℓ') :
    FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (foamCell (some ℓ) [] (.create a) [.single a] *
          foamCell (some ℓ) [.single a] (.annihilate a.reverse) []) = 𝟙 _ ∧
      FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (foamCell (some ℓ) [.single a] (.create a.reverse) [] *
          foamCell (some ℓ) [] (.annihilate a) [.single a]) = 𝟙 _ := by
  let w : List (Rung m) := [.single a, .single a.reverse, .single a]
  have hl : foamCell (some ℓ) [] (.create a) [.single a] ∈ foamCells (some ℓ) [.single a] w :=
    foamCell_mem_of_eq rfl rfl
  have hl' : foamCell (some ℓ) [.single a] (.annihilate a.reverse) [] ∈
      foamCells (some ℓ) w [.single a] := foamCell_mem_of_eq (by simp [Piece.dom, w]) rfl
  have hr : foamCell (some ℓ) [.single a] (.create a.reverse) [] ∈
      foamCells (some ℓ) [.single a] w := foamCell_mem_of_eq rfl (by simp [Piece.cod, w])
  have hr' : foamCell (some ℓ) [] (.annihilate a) [.single a] ∈ foamCells (some ℓ) w [.single a] :=
    foamCell_mem_of_eq rfl rfl
  have h1 := mul_mem_cells hl hl'
  have h2 := mul_mem_cells hr hr'
  exact ⟨(foam_eq (f := rungLadder _ h) h1).2.1 (mem_of_isotopy (.zigzag_left a ·)
      (sub_mem h1 (one_mem_cells _ _))),
    (foam_eq (f := rungLadder _ h) h2).2.1 (mem_of_isotopy (.zigzag_right a ·)
      (sub_mem h2 (one_mem_cells _ _)))⟩

/-- **Theta foams**: a bubble in a rung labelled `2` is `0` without a dot and the direction of the
rung with a dot on its upper facet. -/
theorem foam_theta {ℓ ℓ' : Labels m} {a : Step m}
    (h : wordAct Rung.act [.double a] (some ℓ) = some ℓ') :
    FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (foamCell (some ℓ) [] (.split a) [] * foamCell (some ℓ) [] (.merge a) []) = 0 ∧
      FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (foamCell (some ℓ) [] (.split a) [] * foamCell (some ℓ) [.single a] (.rungDot a) [] *
          foamCell (some ℓ) [] (.merge a) []) = (a.1 : ℤ) • 𝟙 _ := by
  have hs : foamCell (some ℓ) [] (.split a) [] ∈
      foamCells (some ℓ) [.double a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  have hm : foamCell (some ℓ) [] (.merge a) [] ∈
      foamCells (some ℓ) [.single a, .single a] [.double a] := foamCell_mem_of_eq rfl rfl
  have hd : foamCell (some ℓ) [.single a] (.rungDot a) [] ∈
      foamCells (some ℓ) [.single a, .single a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  refine ⟨(foam_eq (f := rungLadder _ h) (mul_mem_cells hs hm)).1 (mem_foamIdeal
    (Or.inr (Or.inl (.split_merge a))) (mul_mem_cells hs hm)), ?_⟩
  have h1 := mul_mem_cells (mul_mem_cells hs hd) hm
  have h2 : (a.1 : ℤ) • (1 : Cell m) ∈ foamCells (some ℓ) [.double a] [.double a] :=
    Submodule.smul_mem _ _ (one_mem_cells _ _)
  refine ((foam_eq_iff (f := rungLadder _ h) (g := rungLadder _ h) h1 h2).2 (mem_foamIdeal
    (Or.inr (Or.inl (.split_dot_merge a))) (sub_mem h1 h2))).trans ((dif_pos h2).trans ?_)
  rw [id_eq_cell]
  exact cell_smul _ _

/-- **Dots slide across seams with a sign.** The dot on a rung is minus the dot on the upright
labelled `1` that it joins to give `2`, and minus the dot on the upright labelled `1` that stays
where it leaves `2`. -/
theorem foam_dot_slide {ℓ ℓ' : Labels m} {a : Step m}
    (h : wordAct Rung.act [.single a] (some ℓ) = some ℓ') :
    (ℓ a.target = 1 →
      FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h) (foamCell (some ℓ) [] (.rungDot a) []) =
        -FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
          (foamCell (some ℓ) [.single a] (.dot a.target) [])) ∧
    (ℓ a.source = 2 →
      FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h) (foamCell (some ℓ) [] (.rungDot a) []) =
        -FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
          (foamCell (some ℓ) [] (.dot a.source) [.single a])) :=
  ⟨fun h' => foam_dot_slide_target (f := rungLadder _ h) rfl rfl h',
    fun h' => foam_dot_slide_source (f := rungLadder _ h) rfl rfl h'⟩

/-- **Rungs moved past each other and back.** For two rungs with the same direction between
neighbouring uprights this is the difference of the dots on the rungs, and otherwise the identity.
-/
theorem foam_exchange {ℓ ℓ' : Labels m} {a b : Step m} (hab : a.2 ≠ b.2)
    (h : wordAct Rung.act [.single a, .single b] (some ℓ) = some ℓ') :
    let f : (PresentedBicategory.mk (some ℓ) : FoamDiagrams m) ⟶ PresentedBicategory.mk (some ℓ') :=
      homMk [.single a, .single b] h
    let ρ : Cell m :=
      foamCell (some ℓ) [] (.exchange a b) [] * foamCell (some ℓ) [] (.exchange b a) []
    let x : Cell m := foamCell (some ℓ) [] (.rungDot a) [.single b]
    let y : Cell m := foamCell (some ℓ) [.single a] (.rungDot b) []
    (a.1 = b.1 → (b.2 : ℕ) = a.2 + 1 → FoamDiagrams.foam f f ρ = FoamDiagrams.foam f f (y - x)) ∧
      (a.1 = b.1 → (a.2 : ℕ) = b.2 + 1 → FoamDiagrams.foam f f ρ = FoamDiagrams.foam f f (x - y)) ∧
      (¬Adjacent a b → FoamDiagrams.foam f f ρ = 𝟙 f) := by
  intro f ρ x y
  have hx : x ∈ foamCells (some ℓ) f.1 f.1 := foamCell_mem_of_eq rfl rfl
  have hy : y ∈ foamCells (some ℓ) f.1 f.1 := foamCell_mem_of_eq rfl rfl
  have hρ : ρ ∈ foamCells (some ℓ) f.1 f.1 :=
    mul_mem_cells (foamCell_mem_of_eq (t := [.single b, .single a]) rfl rfl)
      (foamCell_mem_of_eq rfl rfl)
  exact ⟨fun h₁ h₂ => (foam_eq_iff (f := f) (g := f) hρ (sub_mem hy hx)).2 (mem_foamIdeal
      (Or.inr (Or.inl (.saddle_rungs a b h₁ h₂))) (sub_mem hρ (sub_mem hy hx))),
    fun h₁ h₂ => (foam_eq_iff (f := f) (g := f) hρ (sub_mem hx hy)).2 (mem_foamIdeal
      (Or.inr (Or.inl (.saddle_rungs' a b h₁ h₂))) (sub_mem hρ (sub_mem hx hy))),
    fun h₁ => (foam_eq (f := f) hρ).2.1 (mem_of_isotopy (.exchange_inverse a b hab h₁ ·)
      (sub_mem hρ (one_mem_cells _ _)))⟩

/-- **The handle relation.** A rung from an upright labelled `2` to one labelled `0` and the two
uprights above it are one facet, so the two saddles above it attach a handle to this facet. It is
twice a dot up to sign. -/
theorem foam_handle {ℓ ℓ' : Labels m} {a b : Step m}
    (h : wordAct Rung.act [.single a] (some ℓ) = some ℓ') (hs : ℓ a.source = 2)
    (ht : ℓ a.target = 0) (hb : b.2 = a.2) :
    FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
        (foamCell (some ℓ) [] (.create b) [.single a] *
          foamCell (some ℓ) [] (.annihilate b) [.single a]) =
      (-2 * (a.1 : ℤ)) •
        FoamDiagrams.foam (rungLadder _ h) (rungLadder _ h)
          (foamCell (some ℓ) [] (.rungDot a) []) :=
  FurtherNotions.Foamation.foam_handle rfl rfl hs ht hb

/-- **Foams between two ladders have finite rank.** Those of one degree are a free abelian group of
finite rank, and at parameter zero so are all of them. -/
theorem foam_finite_rank {a b : FoamDiagrams m} (f g : a ⟶ b) (d : ℤ) :
    (∃ n : ℕ, Nonempty (Grading.deg f g d ≃+ (Fin n → ℤ))) ∧
      ∃ n : ℕ, Nonempty (((FoamDiagrams.toZero m).map f ⟶ (FoamDiagrams.toZero m).map g) ≃+
        (Fin n → ℤ)) :=
  ⟨FurtherTheory.FreeFoam.exists_equiv_deg f g d, FurtherTheory.FreeFoam.exists_equiv_zero _ _⟩

end Foams

section Generators

/-! ### The foams of generating diagrams -/

/-- **Relations between diagrams are relations between their foams.** -/
theorem eq_of_diagram {N : ℕ} {lam mu : Fin (m - 1) → ℤ} {F G : frontObj N lam ⟶ frontObj N mu}
    {u v : List (KacMoody.Letter (Fin (m - 1)))} {s t : ℤ} [hF : IsLadder F u s]
    [hG : IsLadder G v t] {η θ : F ⟶ G} {γ δ : SlCell m} (hη : IsFoamOf η γ) (hθ : IsFoamOf θ δ)
    (h : SlDiagrams.diagram (homMk u hF.act : slObj lam ⟶ slObj mu) (homMk v hG.act) γ =
      SlDiagrams.diagram (homMk u hF.act : slObj lam ⟶ slObj mu) (homMk v hG.act) δ) : η = θ :=
  hη.eq hθ ((diagram_eq_iff (f := (homMk u hF.act : slObj lam ⟶ slObj mu))
    (g := homMk v hG.act) hη.mem hθ.mem).1 h)

/-- The rung of `E_i` over the weight `λ`, shifted by `t`. -/
abbrev rungE (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (t : ℤ) :
    frontObj N lam ⟶ frontObj N (lam + slRoot m i) :=
  Foam.ladderSum _ _ [.single (1, i.rev)] t

/-- The rung of `F_i` back to the weight `λ`, shifted by `t`. -/
abbrev rungF (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (t : ℤ) :
    frontObj N (lam + slRoot m i) ⟶ frontObj N lam :=
  Foam.ladderSum _ _ [.single (-1, i.rev)] t

instance (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (t : ℤ) :
    IsLadder (rungE N lam i t) [(1, i)] t :=
  isLadder_ladderSum (w := [(1, i)]) (by simp [KacMoody.act, wordAct_cons, wordAct_nil]) t

instance (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (t : ℤ) :
    IsLadder (rungF N lam i t) [(-1, i)] t :=
  isLadder_ladderSum (w := [(-1, i)]) (by simp [KacMoody.act, wordAct_cons, wordAct_nil]) t

/-- The foam of the dot of `E_i` over the weight `λ`, from the shift `s` to the shift `t`. -/
abbrev dotFoam (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (s t : ℤ) :
    rungE N lam i s ⟶ rungE N lam i t :=
  generatorFoam true N (KacMoody.Gen.dot i lam) _ _

/-- The foam of the crossing of `E_i` with itself over the weight `λ`. -/
abbrev crossFoam (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (s t s' t' : ℤ) :
    rungE N lam i s ≫ rungE N (lam + slRoot m i) i t ⟶
      rungE N lam i s' ≫ rungE N (lam + slRoot m i) i t' :=
  generatorFoam true N (KacMoody.Gen.cross i i lam) _ _

/-- **The foams of dots and crossings satisfy the nilHecke relations**: a dot slides through the
crossing up to the identity, and the square of the crossing is zero. -/
theorem generatorFoam_nilHecke (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (s t : ℤ) :
    rungE N lam i s ◁ dotFoam N (lam + slRoot m i) i t (t - 2) ≫ crossFoam N lam i s (t - 2) s t -
        crossFoam N lam i s t (s + 2) t ≫ dotFoam N lam i (s + 2) s ▷ rungE N _ i t = 𝟙 _ ∧
    crossFoam N lam i s t s (t + 2) ≫ rungE N lam i s ◁ dotFoam N (lam + slRoot m i) i (t + 2) t -
        dotFoam N lam i s (s - 2) ▷ rungE N _ i t ≫ crossFoam N lam i (s - 2) t s t = 𝟙 _ ∧
    crossFoam N lam i s t (s + 2) t ≫ crossFoam N lam i (s + 2) t (s + 2) (t + 2) = 0 := by
  have hc : (QuantumGroup.glCartan m).cartan i i = 2 := (QuantumGroup.glCartan m).cartan_diag i
  have ht {s t s' t' : ℤ} (h : s + t + 2 = s' + t') : IsFoamOf (crossFoam N lam i s t s' t') _ :=
    isFoamOf_cross (by rw [hc]; omega)
  have hl {s t : ℤ} (h : s - t = 2) (r : ℤ) := whisk_gen_left (rungE N lam i r) [] [] _ ▸
    (isFoamOf_dot (F := rungE N (lam + slRoot m i) i s) (G := rungE N _ i t) h).whiskerLeft
      (rungE N lam i r)
  have hr {s t : ℤ} (h : s - t = 2) (r : ℤ) := whisk_gen_right [(1, i)] [] _ [] ▸
    (isFoamOf_dot (F := rungE N lam i s) (G := rungE N lam i t) h).whiskerRight (rungE N _ i r)
  obtain ⟨h₁, h₂, h₃⟩ := diagram_nilHecke lam i
  exact ⟨eq_of_diagram (((hl (by ring) s).comp (ht (by ring))).sub
      ((ht (by ring)).comp (hr (by ring) t))) (isFoamOf_id _) (h₁.trans (diagram_one _).symm),
    eq_of_diagram (((ht (by ring)).comp (hl (by ring) s)).sub
      ((hr (by ring) t).comp (ht (by ring)))) (isFoamOf_id _) (h₂.trans (diagram_one _).symm),
    eq_of_diagram ((ht (by ring)).comp (ht (by ring))) isFoamOf_zero
      (h₃.trans ((KacMoody.Presented.cellOf_eq_cell (zero_mem _)).trans
        (cell_eq_zero_iff.2 (zero_mem _))).symm)⟩

/-- Two 2-morphisms that straighten both ways make an adjunction. -/
theorem exists_adjunction {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h₁ : η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (h₂ : g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g = (ρ_ g).hom ≫ (λ_ g).inv) :
    ∃ adj : Adjunction f g, adj.unit = η ∧ adj.counit = ε :=
  ⟨⟨η, ε, by simpa [bicategoricalComp] using h₁, by simpa [bicategoricalComp] using h₂⟩, rfl, rfl⟩

/-- **The foams of cups and caps are dualities.** Up to a shift the rung of `F_i` is right adjoint
to that of `E_i` by the cup into `F_i E_i` and the cap on `E_i F_i`, and left adjoint to it by the
cup into `E_i F_i` and the cap on `F_i E_i`. -/
theorem generatorFoam_adjunction (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (s t : ℤ) :
    (s + t = -(lam i + 1) → ∃ adj : Adjunction (rungE N lam i s) (rungF N lam i t),
      adj.unit = generatorFoam true N (KacMoody.Gen.unit i lam) _ _ ∧
        adj.counit = generatorFoam true N (KacMoody.Gen.counit i (lam + slRoot m i)) _ _) ∧
    (s + t = lam i + 1 → ∃ adj : Adjunction (rungF N lam i t) (rungE N lam i s),
      adj.unit = generatorFoam true N (KacMoody.Gen.lunit i (lam + slRoot m i)) _ _ ∧
        adj.counit = generatorFoam true N (KacMoody.Gen.lcounit i lam) _ _) := by
  have hi : (lam + slRoot m i) i = lam i + 2 :=
    congrArg (lam i + ·) ((QuantumGroup.glCartan m).cartan_diag i)
  have hE : SlDiagrams.diagram (strand lam i) (strand lam i) (1 * 1) = 𝟙 _ := by
    rw [one_mul]
    exact diagram_one _
  have hF : SlDiagrams.diagram (homMk [(-1, i)] rfl : slObj (lam + slRoot m i) ⟶ slObj _)
      (homMk [(-1, i)] rfl) (1 * 1) = 𝟙 _ := by
    rw [one_mul]
    exact diagram_one _
  constructor
  · intro h
    have hu : IsFoamOf (generatorFoam true N (KacMoody.Gen.unit i lam) (𝟙 _)
      (rungE N lam i s ≫ rungF N lam i t)) _ := isFoamOf_unit h
    have hc : IsFoamOf (generatorFoam true N (KacMoody.Gen.counit i (lam + slRoot m i))
      (rungF N lam i t ≫ rungE N lam i s) (𝟙 _)) _ := isFoamOf_counit (by rw [hi]; omega)
    refine exists_adjunction
      (eq_of_diagram ((hu.whiskerRight _).comp ((isFoamOf_associator _ _ _).comp
        (hc.whiskerLeft _))) ((isFoamOf_leftUnitor _).comp
          ((isFoamOf_rightUnitor _).inv rfl (add_zero _))) (Eq.trans ?_ hE.symm))
      (eq_of_diagram ((hu.whiskerLeft _).comp (((isFoamOf_associator _ _ _).inv rfl
        (add_assoc _ _ _)).comp (hc.whiskerRight _))) ((isFoamOf_rightUnitor _).comp
          ((isFoamOf_leftUnitor _).inv rfl (zero_add _))) (Eq.trans ?_ hF.symm))
    · rw [one_mul, whisk_gen_right, whisk_gen_left (rungE N lam i s)]
      exact (diagram_zigzag lam i).1
    · rw [one_mul, whisk_gen_right, whisk_gen_left (rungF N lam i t)]
      exact (diagram_zigzag_down (lam + slRoot m i) i).1
  · intro h
    have hb : slBubble ℤ m (lam + slRoot m i) i = slBubble ℤ m lam i := by
      rw [slBubble_add_slRoot, slScalar, if_neg (by omega), one_mul]
    have hu : IsFoamOf (generatorFoam true N (KacMoody.Gen.lunit i (lam + slRoot m i)) (𝟙 _)
      (rungF N lam i t ≫ rungE N lam i s)) _ := isFoamOf_lunit (by rw [hi]; omega)
    have hc : IsFoamOf (generatorFoam true N (KacMoody.Gen.lcounit i lam)
      (rungE N lam i s ≫ rungF N lam i t) (𝟙 _)) _ := isFoamOf_lcounit (by omega)
    rw [hb] at hu
    refine exists_adjunction
      (eq_of_diagram ((hu.whiskerRight _).comp ((isFoamOf_associator _ _ _).comp
        (hc.whiskerLeft _))) ((isFoamOf_leftUnitor _).comp
          ((isFoamOf_rightUnitor _).inv rfl (add_zero _))) (Eq.trans ?_ hF.symm))
      (eq_of_diagram ((hu.whiskerLeft _).comp (((isFoamOf_associator _ _ _).inv rfl
        (add_assoc _ _ _)).comp (hc.whiskerRight _))) ((isFoamOf_rightUnitor _).comp
          ((isFoamOf_leftUnitor _).inv rfl (zero_add _))) (Eq.trans ?_ hE.symm))
    · rw [one_mul, map_smul, map_smul, smul_mul_smul_comm, Int.units_coe_mul_self, one_smul,
        whisk_gen_right, whisk_gen_left (rungF N lam i t)]
      exact (diagram_zigzag_down (lam + slRoot m i) i).2
    · rw [one_mul, map_smul, map_smul, smul_mul_smul_comm, Int.units_coe_mul_self, one_smul,
        whisk_gen_right, whisk_gen_left (rungE N lam i s)]
      exact (diagram_zigzag lam i).2

/-- **Bubbles of degree zero go to identities**, those without dots: the clockwise one, over
`λ_i = 1`, and the counterclockwise one, over `λ_i = -1`. -/
theorem generatorFoam_bubbles (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (s t : ℤ)
    (h : lam i = -1) (hst : s + t = 0) :
    generatorFoam true N (KacMoody.Gen.lunit i (lam + slRoot m i)) (𝟙 _)
          (rungF N lam i t ≫ rungE N lam i s) ≫
        generatorFoam true N (KacMoody.Gen.counit i (lam + slRoot m i)) _ (𝟙 _) = 𝟙 _ ∧
      generatorFoam true N (KacMoody.Gen.unit i lam) (𝟙 _) (rungE N lam i s ≫ rungF N lam i t) ≫
        generatorFoam true N (KacMoody.Gen.lcounit i lam) _ (𝟙 _) = 𝟙 _ := by
  have hi : (lam + slRoot m i) i = lam i + 2 :=
    congrArg (lam i + ·) ((QuantumGroup.glCartan m).cartan_diag i)
  constructor
  · refine eq_of_diagram ((isFoamOf_lunit (F := rungF N lam i t ≫ rungE N lam i s)
      (by rw [hi]; omega)).comp (isFoamOf_counit (by rw [hi]; omega))) (isFoamOf_id _)
        (Eq.trans ?_ (diagram_one _).symm)
    have k := (diagram_bubbles (lam + slRoot m i) i 0).1 (by rw [hi]; simp [h])
    rwa [KacMoody.bubbleCW, pow_zero, mul_one, ← smul_mul_assoc] at k
  · refine eq_of_diagram ((isFoamOf_unit (F := rungE N lam i s ≫ rungF N lam i t)
      (by omega)).comp (isFoamOf_lcounit (by omega))) (isFoamOf_id _)
        (Eq.trans ?_ (diagram_one _).symm)
    have k := (diagram_bubbles lam i 0).2 (by simp [h])
    rwa [KacMoody.bubbleCCW, pow_zero, mul_one, ← mul_smul_comm] at k

/-- **The clockwise bubble with one dot goes to the identity** over `λ_i = 2`. -/
theorem generatorFoam_clockwise_dot (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (s t : ℤ)
    (h : lam i = 0) (hst : s + t = 1) :
    generatorFoam true N (KacMoody.Gen.lunit i (lam + slRoot m i)) (𝟙 _)
          (rungF N lam i t ≫ rungE N lam i s) ≫ rungF N lam i t ◁ dotFoam N lam i s (s - 2) ≫
        generatorFoam true N (KacMoody.Gen.counit i (lam + slRoot m i)) _ (𝟙 _) = 𝟙 _ := by
  have hi : (lam + slRoot m i) i = lam i + 2 :=
    congrArg (lam i + ·) ((QuantumGroup.glCartan m).cartan_diag i)
  have hd := (isFoamOf_dot (F := rungE N lam i s) (G := rungE N lam i (s - 2))
    (by ring)).whiskerLeft (rungF N lam i t)
  rw [whisk_gen_left (rungF N lam i t)] at hd
  refine eq_of_diagram ((isFoamOf_lunit (F := rungF N lam i t ≫ rungE N lam i s)
    (by rw [hi]; omega)).comp (hd.comp (isFoamOf_counit (by rw [hi]; omega)))) (isFoamOf_id _)
      (Eq.trans ?_ (diagram_one _).symm)
  have k := (diagram_bubbles (lam + slRoot m i) i 1).1 (by rw [hi]; simp [h])
  rwa [KacMoody.bubbleCW, pow_one, mul_assoc, ← smul_mul_assoc] at k

/-- **The counterclockwise bubble with one dot goes to the identity** over `λ_i = -2`. -/
theorem generatorFoam_counterclockwise_dot (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1))
    (s t : ℤ) (h : lam i = -2) (hst : s + t = 1) :
    generatorFoam true N (KacMoody.Gen.unit i lam) (𝟙 _) (rungE N lam i s ≫ rungF N lam i t) ≫
          dotFoam N lam i s (s - 2) ▷ rungF N lam i t ≫
        generatorFoam true N (KacMoody.Gen.lcounit i lam) _ (𝟙 _) = 𝟙 _ := by
  have hd := (isFoamOf_dot (F := rungE N lam i s) (G := rungE N lam i (s - 2))
    (by ring)).whiskerRight (rungF N lam i t)
  rw [whisk_gen_right] at hd
  refine eq_of_diagram ((isFoamOf_unit (F := rungE N lam i s ≫ rungF N lam i t)
    (by omega)).comp (hd.comp (isFoamOf_lcounit (by omega)))) (isFoamOf_id _)
      (Eq.trans ?_ (diagram_one _).symm)
  have k := (diagram_bubbles lam i 1).2 (by simp [h])
  rwa [KacMoody.bubbleCCW, pow_one, mul_assoc, ← mul_smul_comm, ← mul_smul_comm] at k

/-- **Double crossings of foams** of different colours. On neighbours they are the difference of the
dots on the two rungs and otherwise the identity. -/
theorem generatorFoam_doubleCrossing (N : ℕ) (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)}
    (hij : i ≠ j) (s : ℤ) :
    let F (t : ℤ) : frontObj N lam ⟶ frontObj N (lam + slRoot m j + slRoot m i) :=
      Foam.ladderSum _ _ [.single (1, i.rev), .single (1, j.rev)] t
    let G (t : ℤ) : frontObj N lam ⟶ frontObj N (lam + slRoot m j + slRoot m i) :=
      Foam.ladderSum _ _ [.single (1, j.rev), .single (1, i.rev)] t
    let x : Cell m := foamCell (ofWeight N (lam ∘ Fin.rev)) [] (.rungDot (1, i.rev))
      [.single (1, j.rev)]
    let y : Cell m := foamCell (ofWeight N (lam ∘ Fin.rev)) [.single (1, i.rev)]
      (.rungDot (1, j.rev)) []
    ((j : ℕ) = i + 1 → generatorFoam true N (KacMoody.Gen.cross i j lam) (F s) (G (s - 1)) ≫
        generatorFoam true N (KacMoody.Gen.cross j i lam) (G (s - 1)) (F (s - 2)) =
      Foam.matrix (x - y) (F s) (F (s - 2))) ∧
    ((i : ℕ) = j + 1 → generatorFoam true N (KacMoody.Gen.cross i j lam) (F s) (G (s - 1)) ≫
        generatorFoam true N (KacMoody.Gen.cross j i lam) (G (s - 1)) (F (s - 2)) =
      Foam.matrix (y - x) (F s) (F (s - 2))) ∧
    ((j : ℕ) ≠ i + 1 → (i : ℕ) ≠ j + 1 →
      generatorFoam true N (KacMoody.Gen.cross i j lam) (F s) (G s) ≫
        generatorFoam true N (KacMoody.Gen.cross j i lam) (G s) (F s) = 𝟙 (F s)) := by
  intro F G x y
  have hF (t : ℤ) : IsLadder (F t) [(1, i), (1, j)] t :=
    isLadder_ladderSum (w := [(1, i), (1, j)]) (by simp [KacMoody.act, wordAct_cons, wordAct_nil]) t
  have hG (t : ℤ) : IsLadder (G t) [(1, j), (1, i)] t :=
    isLadder_ladderSum (w := [(1, j), (1, i)]) (by
      simp [KacMoody.act, wordAct_cons, wordAct_nil, add_right_comm]) t
  have hc (i j : Fin (m - 1)) : (QuantumGroup.glCartan m).cartan i j =
      if i = j then 2 else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then -1 else 0 := by
    simp only [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have hd (u v : List (KacMoody.Letter (Fin (m - 1)))) (i : Fin (m - 1)) :
      KacMoody.gen ℤ (slRoot m) lam u (KacMoody.Gen.dot i) v ∈
        PreCell.homogeneousPart ℤ FurtherTheory.NodeReversal.uDegree (s - (s - 2)) := by
    rw [sub_sub_cancel]
    exact ι_mem_homogeneousPart (k := ℤ) (gdeg := FurtherTheory.NodeReversal.uDegree)
      (u, KacMoody.Gen.dot i (wordAct (KacMoody.act (slRoot m)) v lam), v)
  have hx : KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) [(1, j)] ∈
    slCells lam [(1, i), (1, j)] [(1, i), (1, j)] := KacMoody.gen_dot_mem_cells lam [] i [(1, j)]
  have hy : KacMoody.gen ℤ (slRoot m) lam [(1, i)] (KacMoody.Gen.dot j) [] ∈
    slCells lam [(1, i), (1, j)] [(1, i), (1, j)] := KacMoody.gen_dot_mem_cells lam [(1, i)] j []
  have h := diagram_doubleCrossings lam hij
  refine ⟨fun h₁ => ?_, fun h₁ => ?_, fun h₁ h₂ => ?_⟩
  · have k := isFoamOf_matrix (F := F s) (G := F (s - 2)) (sub_mem hx hy)
      (sub_mem (hd _ _ _) (hd _ _ _))
    rw [map_sub, diagramFoam_dot, diagramFoam_dot] at k
    exact eq_of_diagram ((isFoamOf_cross (by rw [hc, if_neg hij, if_pos (.inl h₁)]; ring)).comp
      (isFoamOf_cross (by rw [hc, if_neg hij.symm, if_pos (.inr h₁)]; ring))) k
        (h.trans (if_pos h₁))
  · have k := isFoamOf_matrix (F := F s) (G := F (s - 2)) (sub_mem hy hx)
      (sub_mem (hd _ _ _) (hd _ _ _))
    rw [map_sub, diagramFoam_dot, diagramFoam_dot] at k
    exact eq_of_diagram ((isFoamOf_cross (by rw [hc, if_neg hij, if_pos (.inr h₁)]; ring)).comp
      (isFoamOf_cross (by rw [hc, if_neg hij.symm, if_pos (.inl h₁)]; ring))) k
        (h.trans ((if_neg (by omega)).trans (if_pos h₁)))
  · exact eq_of_diagram ((isFoamOf_cross (by rw [hc, if_neg hij, if_neg (by omega)]; ring)).comp
      (isFoamOf_cross (by rw [hc, if_neg hij.symm, if_neg (by omega)]; ring))) (isFoamOf_id _)
        ((h.trans ((if_neg h₁).trans (if_neg h₂))).trans (diagram_one _).symm)

/-- **A crossing of different colours is the exchange of the two rungs**, without a sign: followed
by the exchange back it is the difference of the dots on neighbours and otherwise the identity. -/
theorem generatorFoam_exchange (N : ℕ) (lam : Fin (m - 1) → ℤ) {i j : Fin (m - 1)} (hij : i ≠ j)
    (s : ℤ) :
    let e (k : Fin (m - 1)) : Step m := (1, k.rev)
    let F (a b : Step m) (t : ℤ) : frontObj N lam ⟶ frontObj N (lam + slRoot m j + slRoot m i) :=
      Foam.ladderSum _ _ [.single a, .single b] t
    let γ (u) {s t} (p : Piece m s t) (v) := foamCell (ofWeight N (lam ∘ Fin.rev)) u p v
    let δ := γ [] (.rungDot (e i)) [.single (e j)] - γ [.single (e i)] (.rungDot (e j)) []
    let c : ℤ := if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then 1 else 0
    generatorFoam true N (KacMoody.Gen.cross i j lam) (F (e i) (e j) s) (F (e j) (e i) (s - c)) ≫
        Foam.matrix (γ [] (.exchange (e j) (e i)) []) _ _ =
      Foam.matrix (if (j : ℕ) = i + 1 then δ else if (i : ℕ) = j + 1 then -δ else 1) _
        (F (e i) (e j) (s - c - c)) := by
  intro e F γ δ c
  have key (t u : ℤ) :
      generatorFoam true N (KacMoody.Gen.cross j i lam) (F (e j) (e i) t) (F (e i) (e j) u) =
        Foam.matrix (γ [] (.exchange (e j) (e i)) []) _ _ :=
    congrArg (Foam.matrix · _ _) (((congrArg (· • _) (if_neg hij.symm)).trans
      (one_smul ℤ _)).trans (if_neg fun h => hij.symm (Fin.rev_injective (congrArg Prod.snd h))))
  obtain ⟨h₁, h₂, h₃⟩ := generatorFoam_doubleCrossing N lam hij s
  rw [← key]
  rw [show s - 2 = s - 1 - 1 by ring] at h₁ h₂
  by_cases h : (j : ℕ) = i + 1
  · rw [show c = 1 from if_pos (.inl h), if_pos h]
    exact h₁ h
  by_cases h' : (i : ℕ) = j + 1
  · rw [show c = 1 from if_pos (.inr h'), if_neg h, if_pos h', neg_sub]
    exact h₂ h'
  · rw [show c = 0 from if_neg (not_or.2 ⟨h, h'⟩), if_neg h, if_neg h', sub_zero, sub_zero]
    have hF : IsLadder (F (e i) (e j) s) [(1, i), (1, j)] s :=
      isLadder_ladderSum (w := [(1, i), (1, j)])
        (by simp [KacMoody.act, wordAct_cons, wordAct_nil]) s
    exact (h₃ h h').trans ((isFoamOf_id _).eq (isFoamOf_matrix_one _ _ rfl rfl) (by simp))

/-- **The images that the source prints.** With `a_i` the label of the `i`-th upright from the
front, the cup into `F_i E_i` goes to `(-1)^(a_i + 1)` times the creation of the two rungs, the cap
on `E_i F_i` to `(-1)^(a_i)` times their annihilation, and the other cup and cap go to creation and
annihilation. -/
theorem generatorFoam_printed (N : ℕ) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) {ℓ : Labels m}
    (h : ofWeight N (lam ∘ Fin.rev) = some ℓ) {j : Fin m} (hj : (j : ℕ) = i) {a b : Foam m}
    (F G : a ⟶ b) :
    generatorFoam true N (KacMoody.Gen.unit i lam) F G = Foam.matrix
        ((-1 : ℤ) ^ ((ℓ j.rev : ℕ) + 1) • foamCell (some ℓ) [] (.create (-1, i.rev)) []) F G ∧
      generatorFoam true N (KacMoody.Gen.counit i lam) F G = Foam.matrix
        ((-1 : ℤ) ^ (ℓ j.rev : ℕ) • foamCell (some ℓ) [] (.annihilate (1, i.rev)) []) F G ∧
      generatorFoam true N (KacMoody.Gen.lunit i lam) F G =
        Foam.matrix (foamCell (some ℓ) [] (.create (1, i.rev)) []) F G ∧
      generatorFoam true N (KacMoody.Gen.lcounit i lam) F G =
        Foam.matrix (foamCell (some ℓ) [] (.annihilate (-1, i.rev)) []) F G := by
  have hr : (Step.right ((1, i.rev) : Step m)) = j.rev := Fin.ext (by
    simp only [Step.right, Fin.val_rev]
    omega)
  have key (g : SlGen m) (hg : g.reg KacMoody.leftReg = lam) {ρ : Cell m}
      (hρ : drawnFoam true g (some ℓ) = ρ) : generatorFoam true N g F G = Foam.matrix ρ F G := by
    rw [generatorFoam, hg, weightFrom, h, hρ]
  exact ⟨key _ rfl (congrArg (fun k => (-1 : ℤ) ^ ((ℓ k : ℕ) + 1) •
      foamCell (some ℓ) [] (.create (-1, i.rev)) []) hr),
    key _ rfl (congrArg (fun k => (-1 : ℤ) ^ (ℓ k : ℕ) •
      foamCell (some ℓ) [] (.annihilate (1, i.rev)) []) hr), key _ rfl rfl, key _ rfl rfl⟩

/-- **Numbered from the back** the values are those from the front for the same diagram with its
nodes and its weight read from the other end. -/
theorem generatorFoam_back (N : ℕ) (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1)) {a b : Foam m}
    (F G : a ⟶ b) :
    (generatorFoam false N (KacMoody.Gen.dot i lam) F G =
        generatorFoam true N (KacMoody.Gen.dot i.rev (lam ∘ Fin.rev)) F G ∧
      generatorFoam false N (KacMoody.Gen.cross i j lam) F G =
        generatorFoam true N (KacMoody.Gen.cross i.rev j.rev (lam ∘ Fin.rev)) F G) ∧
    (generatorFoam false N (KacMoody.Gen.unit i lam) F G =
        generatorFoam true N (KacMoody.Gen.unit i.rev (lam ∘ Fin.rev)) F G ∧
      generatorFoam false N (KacMoody.Gen.counit i lam) F G =
        generatorFoam true N (KacMoody.Gen.counit i.rev (lam ∘ Fin.rev)) F G) ∧
    generatorFoam false N (KacMoody.Gen.lunit i lam) F G =
        generatorFoam true N (KacMoody.Gen.lunit i.rev (lam ∘ Fin.rev)) F G ∧
      generatorFoam false N (KacMoody.Gen.lcounit i lam) F G =
        generatorFoam true N (KacMoody.Gen.lcounit i.rev (lam ∘ Fin.rev)) F G := by
  have hl : (lam ∘ Fin.rev) ∘ Fin.rev = lam := funext fun i => congrArg lam (Fin.rev_rev i)
  have key (g g' : SlGen m) (hg : g'.reg KacMoody.leftReg = g.reg KacMoody.leftReg ∘ Fin.rev)
      (hl : (g.reg KacMoody.leftReg ∘ Fin.rev) ∘ Fin.rev = g.reg KacMoody.leftReg)
      (h : ∀ y, drawnFoam false g y = drawnFoam true g' y) :
      generatorFoam false N g F G = generatorFoam true N g' F G := by
    rw [generatorFoam, generatorFoam, hg, h, weightFrom, weightFrom, hl]
  have hn (i : Fin (m - 1)) : nodeFrom true i.rev = nodeFrom false i := Fin.rev_rev i
  refine ⟨⟨key _ _ rfl hl fun y => ?_, key _ _ rfl hl fun y => ?_⟩,
    ⟨key _ _ rfl hl fun y => ?_, key _ _ rfl hl fun y => ?_⟩, key _ _ rfl hl fun y => ?_,
    key _ _ rfl hl fun y => ?_⟩ <;>
  simp [drawnFoam, hn, KacMoody.Gen.dot, KacMoody.Gen.cross, KacMoody.Gen.unit,
    KacMoody.Gen.counit, KacMoody.Gen.lunit, KacMoody.Gen.lcounit, KacMoody.Gen.extra] <;>
  rw [hn]

/-- The dot on a rung labelled `1` is not zero. -/
theorem rungDot_notMem_of_rung {ℓ ℓ' : Labels m} {a : Step m}
    (h : wordAct Rung.act [.single a] (some ℓ) = some ℓ') :
    foamCell (some ℓ) [] (.rungDot a) [] ∉ foamIdeal (some ℓ) [.single a] [.single a] := by
  obtain ⟨h1, h2⟩ := act_single_data h
  have hs : ℓ a.source ≠ 0 := fun e => by rw [e] at h1; simp at h1
  have ht : ℓ a.target ≠ 2 := fun e => by rw [e] at h2; simp at h2; omega
  rw [← Polynomial.aeval_X (R := ℤ) (foamCell (some ℓ) [] (.rungDot a) [])]
  exact fun hm => Polynomial.X_ne_zero
    ((FurtherTheory.DotPowers.aeval_rungDot_mem_foamIdeal_iff hs ht).1 hm)

/-- **Degrees and non-vanishing.** Where `E_i` goes to a rung, the foam of its dot is not zero
between shifts that differ by the degree `2`, and it is zero between all others. -/
theorem generatorFoam_dot_ne_zero_iff {N : ℕ} {lam : Fin (m - 1) → ℤ} {i : Fin (m - 1)}
    {ℓ ℓ' : Labels m} (h : ofWeight N (lam ∘ Fin.rev) = some ℓ)
    (hr : wordAct Rung.act [.single (1, i.rev)] (some ℓ) = some ℓ') (s t : ℤ) :
    dotFoam N lam i s t ≠ 0 ↔ s - t = 2 := by
  have hF (r : ℤ) : Nonempty (rungE N lam i r).ι :=
    IsLadder.nonempty (w := [(1, i)]) (t := r) (by
      rw [show region true N lam = some ℓ from h]
      exact fun e => Option.some_ne_none ℓ' (hr.symm.trans e))
  refine ⟨fun hne => by_contra fun hst => hne ?_, fun hst h₀ => ?_⟩
  · funext p q
    have e (r : ℤ) (p : (rungE N lam i r).ι) := IsLadder.spec (w := [(1, i)]) (t := r) p
    change sumMatrix (B := FoamDiagrams m) FoamDiagrams.foam _ _ _ p q = 0
    unfold sumMatrix
    split_ifs with hd
    · have hc : foamCell (ofWeight N (lam ∘ Fin.rev)) [] (.rungDot (1, i.rev)) [] ∈
          cellsDeg (ofWeight N (lam ∘ Fin.rev)) ((rungE N lam i s).X p).1.1
            ((rungE N lam i t).X q).1.1 2 := by
        rw [(e s p).1, (e t q).1]
        exact foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
      refine Subtype.ext (Grading.eq_zero_of_mem_of_mem (n := 2) ?_ hd ?_)
      · rw [(e s p).2, (e t q).2]
        exact hst
      · exact (congrArg (· ∈ Grading.deg _ _ 2) (dif_pos hc.1)).mpr (Hom₂.mk_mem_degree hc.1 hc.2)
    · rfl
  · obtain ⟨p⟩ := hF s
    obtain ⟨q⟩ := hF t
    obtain ⟨hm, e⟩ := (isFoamOf_dot (F := rungE N lam i s) (G := rungE N lam i t) hst).rep p q
    change generatorFoam true N (KacMoody.Gen.dot i lam) _ _ = 0 at h₀
    rw [h₀] at e
    have k := (cell_eq_zero_iff (R := relations) (hm := hm)).1 e.symm
    rw [diagramFoam_dot, (IsLadder.spec (w := [(1, i)]) (t := s) p).1,
      (IsLadder.spec (w := [(1, i)]) (t := t) q).1] at k
    change foamCell (region true N lam) _ _ _ ∈ foamIdeal (region true N lam) _ _ at k
    rw [show region true N lam = some ℓ from h] at k
    exact rungDot_notMem_of_rung hr k

end Generators

section DiagramFoams

/-! ### Weights and the foams of diagrams -/

variable (front : Bool) {N : ℕ} {lam mu : Fin (m - 1) → ℤ}

/-- The objects of `U_Q(sl_m)` are its weights. -/
theorem weightOf_bijective : Function.Bijective (weightOf (m := m)) :=
  ⟨fun _ _ h => congrArg (fun lam => FormalSums.of (SlDiagrams.weightObj m lam)) h,
    fun lam => ⟨FormalSums.of (SlDiagrams.weightObj m lam), rfl⟩⟩

/-- The object made of a weight has this weight. -/
theorem weightOf_obj (lam : Fin (m - 1) → ℤ) :
    weightOf (FormalSums.of (SlDiagrams.weightObj m lam)) = lam :=
  rfl

/-- **A strand adds its root.** If a summand of a 1-morphism is one strand `E_i`, the weight of its
target is that of its source with the root of `i` added. -/
theorem weightOf_strand {a b : CategorifiedSl ℤ m} (F : a ⟶ b) (p : F.ι) {i : Fin (m - 1)}
    (h : (F.X p).1.1 = [(1, i)]) : weightOf b = weightOf a + slRoot m i := by
  have k := (F.X p).1.2
  rw [h] at k
  exact k.symm.trans (congrArg (weightOf a + ·) (one_smul ℤ _))

/-- **Relations between diagrams are relations between foams.** If two combinations of diagrams have
the same class, so have their foams, the right region having the labels of its weight. -/
theorem foam_diagramFoam_congr {f g : slObj lam ⟶ slObj mu} {γ δ : SlCell m}
    (hγ : γ ∈ slCells lam f.1 g.1) (hδ : δ ∈ slCells lam f.1 g.1)
    (h : SlDiagrams.diagram f g γ = SlDiagrams.diagram f g δ) {y : Option (Labels m)}
    {F G : (PresentedBicategory.mk (ofWeight N (weightFrom front lam)) : FoamDiagrams m) ⟶ .mk y}
    (hF : F.1 = ladderOf front f.1) (hG : G.1 = ladderOf front g.1) :
    FoamDiagrams.foam F G (diagramFoam front (ofWeight N (weightFrom front lam)) γ) =
      FoamDiagrams.foam F G (diagramFoam front (ofWeight N (weightFrom front lam)) δ) := by
  have h' : γ - δ ∈ FurtherTheory.NodeReversal.uRel lam f.1 g.1 :=
    (diagram_eq_iff (f := f) (g := g) hγ hδ).1 h
  have k := diagramFoam_mem_foamIdeal (front := front) (N := N) (.inr rfl) h'
  rw [map_sub] at k
  refine foam_congr ?_ ?_ ?_ <;> rw [hF, hG]
  · exact diagramFoam_mem_cells hγ
  · exact diagramFoam_mem_cells hδ
  · exact k

/-- A composite of diagrams goes to the composite of their foams. -/
theorem foam_diagramFoam_mul {f g h : slObj lam ⟶ slObj mu} {γ δ : SlCell m}
    (hγ : γ ∈ slCells lam f.1 g.1) (hδ : δ ∈ slCells lam g.1 h.1) {x y : Option (Labels m)}
    {F G H : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y}
    (hF : F.1 = ladderOf front f.1) (hG : G.1 = ladderOf front g.1)
    (hH : H.1 = ladderOf front h.1) :
    FoamDiagrams.foam F H (diagramFoam front x (γ * δ)) =
      FoamDiagrams.foam F G (diagramFoam front x γ) ≫
        FoamDiagrams.foam G H (diagramFoam front x δ) := by
  rw [map_mul]
  exact (foam_values (hF ▸ hG ▸ diagramFoam_mem_cells hγ)
    (hG ▸ hH ▸ diagramFoam_mem_cells hδ)).1.symm

/-- Diagrams of degree `d` go to foams of degree `d`. -/
theorem foam_diagramFoam_mem_deg {a b : SlDiagrams ℤ m} {f g : a ⟶ b} {γ : SlCell m} {d : ℤ}
    (hγ : γ ∈ slCells a.as f.1 g.1) (hd : SlDiagrams.diagram f g γ ∈ Grading.deg f g d)
    {y : Option (Labels m)}
    {F G : (PresentedBicategory.mk (ofWeight N (weightFrom front a.as)) : FoamDiagrams m) ⟶ .mk y}
    (hF : F.1 = ladderOf front f.1) (hG : G.1 = ladderOf front g.1) :
    FoamDiagrams.foam F G (diagramFoam front (ofWeight N (weightFrom front a.as)) γ) ∈
      Grading.deg F G d := by
  have e : SlDiagrams.diagram f g γ = cell f g γ hγ := KacMoody.Presented.cellOf_eq_cell hγ
  rw [e] at hd
  obtain ⟨_, hF'⟩ := F
  obtain ⟨_, hG'⟩ := G
  subst hF hG
  have k := diagramFoam_mem_deg (front := front) (N := N) (f := f) (g := g) hγ hd (.inr rfl) hF' hG'
  exact (congrArg (· ∈ Grading.deg _ _ d) (dif_pos (diagramFoam_mem_cells hγ))).mpr k

/-- **Dots beside words.** Numbered from the front a dot goes to the dot on its rung, between the
ladders of the words, and numbered from the back to minus it. -/
theorem diagramFoam_dots (y : Option (Labels m)) (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1))
    (u v : List (KacMoody.Letter (Fin (m - 1)))) :
    diagramFoam true y (KacMoody.gen ℤ (slRoot m) lam u (KacMoody.Gen.dot i) v) =
        foamCell y (ladderOf true u) (.rungDot (1, i.rev)) (ladderOf true v) ∧
      diagramFoam false y (KacMoody.gen ℤ (slRoot m) lam u (KacMoody.Gen.dot i) v) =
        -foamCell y (ladderOf false u) (.rungDot (1, i)) (ladderOf false v) := by
  refine ⟨diagramFoam_dot y lam u i v, (FreeAlgebra.lift_ι_apply _ _).trans ?_⟩
  change (-1 : ℤ) • whisk ℤ _ _ (foamCell _ [] (.rungDot (1, i)) []) = _
  rw [whisk_foamCell, List.append_nil, List.nil_append, neg_one_smul]

/-- The foam drawn for a diagram has the labels of the region on its right: a cup into `F E` over
`0, 2` has the sign of the front label `2`, and beside the strand `E`, over `1, 1`, that of `1`. -/
theorem diagramFoam_units :
    diagramFoam true (some ![0, 2])
        (KacMoody.gen ℤ (slRoot 2) (wt (-2)) [(1, 0)] (KacMoody.Gen.unit 0) []) =
      -foamCell (some ![0, 2]) [.single up] (.create down) [] ∧
    diagramFoam true (some ![0, 2])
        (KacMoody.gen ℤ (slRoot 2) (wt (-2)) [] (KacMoody.Gen.unit 0) [(1, 0)]) =
      foamCell (some ![0, 2]) [] (.create down) [.single up] := by
  have hw : whisk ℤ [.single up] [] (foamCell (some ![0, 2]) [] (.create down) []) =
      foamCell (some ![0, 2]) [.single up] (.create down) [] :=
    whisk_foamCell (x := some ![0, 2]) [.single up] [] [] (.create down) []
  have hv : whisk ℤ [] [.single up] (foamCell (some oneOne) [] (.create down) []) =
      foamCell (some ![0, 2]) [] (.create down) [.single up] := by
    rw [← show wordAct Rung.act [.single up] (some ![0, 2]) = some oneOne by decide]
    exact whisk_foamCell (x := some ![0, 2]) [] [.single up] [] (.create down) []
  constructor
  · refine (FreeAlgebra.lift_ι_apply _ _).trans ((one_smul ℤ _).trans ?_)
    change whisk ℤ [.single up] [] ((-1 : ℤ) ^ (2 + 1) •
      foamCell (some ![0, 2]) [] (.create down) []) = _
    rw [map_zsmul, hw, show (-1 : ℤ) ^ (2 + 1) = -1 by decide, neg_one_zsmul]
  · refine (FreeAlgebra.lift_ι_apply _ _).trans ((one_smul ℤ _).trans ?_)
    change whisk ℤ [] [.single up] (drawnFoam true (KacMoody.Gen.unit 0 _)
      (wordAct Rung.act [.single up] (some ![0, 2]))) = _
    rw [show wordAct Rung.act [.single up] (some ![0, 2]) = some oneOne by decide, ← hv]
    refine congrArg _ ?_
    change (-1 : ℤ) ^ (1 + 1) • foamCell (some oneOne) [] (.create down) [] = _
    rw [neg_one_sq, one_smul]

/-- The value on a generating diagram is the foam of that diagram, up to the sign that turns it into
the one of the source. -/
theorem generatorFoam_eq_diagramFoam (front : Bool) (N : ℕ) (g : SlGen m) {a b : Foam m}
    (F G : a ⟶ b) :
    generatorFoam front N g F G = Foam.matrix (diagramFoam front
      (ofWeight N (weightFrom front (g.reg KacMoody.leftReg)))
        ((sourceSign front g : ℤ) • FreeAlgebra.ι ℤ ([], g, []))) F G := by
  rw [diagramFoam_smul_gen, generatorFoam]

end DiagramFoams

section Representations

/-! ### 2-representations -/

/-- A 2-representation of skew Howe type exists for all `m` and `N` and both numberings. -/
theorem exists_representation (m N : ℕ) (front : Bool) :
    ∃ Φ : Pseudofunctor (UdotSl ℤ m) (Foam m), IsSkewHowe front N Φ :=
  FurtherNotions.Foamation.exists_isSkewHowe m N front

/-- The values on words and generating diagrams imply the others: the 2-functor commutes with the
shifts and sends divided powers to rungs. -/
theorem representation_iff {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)} :
    IsSkewHowe front N Φ ↔ HasFoamationValues front N Φ :=
  ⟨fun h => h.toHasFoamationValues, FurtherNotions.Foamation.isSkewHowe⟩

/-- **The values determine the 2-representation**: any two with one sum of the labels and one
numbering are isomorphic on the 1-morphisms between two weights. -/
theorem representation_unique {front : Bool} {N : ℕ} {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : IsSkewHowe front N Φ) (hΨ : IsSkewHowe front N Ψ) (lam mu : Fin (m - 1) → ℤ) :
    Nonempty (homImage Φ hΦ.obj_eq lam mu ≅ homImage Ψ hΨ.obj_eq lam mu) :=
  FurtherTheory.SkewHowe.nonempty_homImage_iso_of_values hΦ.toHasFoamationValues
    hΨ.toHasFoamationValues lam mu

/-- **The numbering is a matter of names.** The 2-functor `R` that counts the nodes from the other
end exchanges 2-representations numbered from the back and from the front. -/
theorem representation_other_end (m : ℕ) :
    ∃ R : Pseudofunctor (UdotSl ℤ m) (UdotSl ℤ m),
      (∀ lam, R.obj (UdotSl.obj m lam) = UdotSl.obj m (lam ∘ Fin.rev)) ∧
      ∀ (N : ℕ) (front : Bool) (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)),
        IsSkewHowe front N Φ → IsSkewHowe (!front) N (R.comp Φ) :=
  ⟨(FurtherTheory.NodeReversal.onUdot m).toPseudofunctor, fun _ => rfl,
    fun _ _ _ h => FurtherNotions.Foamation.isSkewHowe
      (FurtherTheory.NodeReversal.hasFoamationValues h.toHasFoamationValues)⟩

/-- **But the signs differ.** On two uprights both numberings give the same labels and ladders, and
the same foams up to signs. A 2-representation numbered from the back is still none numbered from
the front: no isomorphisms of the images of words that respect composition hide the signs. -/
theorem exists_numbered_from_back :
    ∃ Φ : Pseudofunctor (UdotSl ℤ 2) (Foam 2),
      HasFoamationValues false 2 Φ ∧ ¬HasFoamationValues true 2 Φ :=
  (exists_representation 2 2 false).imp fun _ h =>
    ⟨h.toHasFoamationValues, not_hasFoamationValues h.toHasFoamationValues⟩

/-- Numbered from the front, as in the source, the weight `(2, -1)` of `sl_3` goes to the labels
`0, 2, 1`, which grow by `2` and by `-1`; numbered from the back it goes to `2, 0, 1`, which fall by
`2` and by `-1`. -/
theorem representation_three :
    (∃ Φ : Pseudofunctor (UdotSl ℤ 3) (Foam 3), IsSkewHowe true 3 Φ ∧
      Φ.obj (UdotSl.obj 3 ![2, -1]) = Foam.obj 3 (some (![0, 2, 1] ∘ Fin.rev))) ∧
    ∃ Φ : Pseudofunctor (UdotSl ℤ 3) (Foam 3), IsSkewHowe false 3 Φ ∧
      Φ.obj (UdotSl.obj 3 ![2, -1]) = Foam.obj 3 (some ![2, 0, 1]) := by
  obtain ⟨Φ, hΦ⟩ := exists_representation 3 3 true
  obtain ⟨Ψ, hΨ⟩ := exists_representation 3 3 false
  exact ⟨⟨Φ, hΦ, (hΦ.obj_eq _).trans (congrArg _ (ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩))⟩,
    Ψ, hΨ, (hΨ.obj_eq _).trans (congrArg _ ofWeight_three)⟩

/-- A 2-representation is a `ℤ`-linear 2-functor. -/
theorem representation_isLinear {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : IsSkewHowe front N Φ) : Φ.IsLinear ℤ :=
  isLinear_of_map₂_add hΦ.map₂_add

/-- A 2-representation is `ℤ`-linear on 2-morphisms: multiples go to multiples. -/
theorem map₂_zsmul {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : HasFoamationValues front N Φ) {a b : UdotSl ℤ m} {f g : a ⟶ b} (n : ℤ) (η : f ⟶ g) :
    Φ.map₂ (n • η) = n • Φ.map₂ η :=
  map_zsmul (AddMonoidHom.mk' (fun θ : f ⟶ g => Φ.map₂ θ) hΦ.map₂_add) n η

/-- **Every diagram goes to its foam.** Through isomorphisms of the images of words with their
ladders a 2-representation sends each combination of diagrams to the foam of this combination. -/
theorem image_diagram {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : HasFoamationValues front N Φ) :
    ∃ ι : ∀ (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
        (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
        Φ.map (UdotSl.word w lam mu hw t) ≅ imageLadder front Φ w lam mu t,
      ∀ (x y : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
        (hx : wordAct (KacMoody.act (slRoot m)) x lam = mu)
        (hy : wordAct (KacMoody.act (slRoot m)) y lam = mu) (s t : ℤ), ∀ γ ∈ slCells lam x y,
        SlDiagrams.diagram (homMk x hx : slObj lam ⟶ slObj mu) (homMk y hy) γ ∈
            Grading.deg (homMk x hx : slObj lam ⟶ slObj mu) (homMk y hy) (s - t) →
          (ι x lam mu hx s).inv ≫ Φ.map₂ (UdotSl.diagram γ (UdotSl.word x lam mu hx s)
              (UdotSl.word y lam mu hy t)) ≫ (ι y lam mu hy t).hom =
            Foam.matrix (diagramFoam front (ofWeight N (weightFrom front lam)) γ)
              (imageLadder front Φ x lam mu s) (imageLadder front Φ y lam mu t) :=
  exists_diagramImages hΦ

/-- The class of a combination of diagrams of degree `d` has degree `d`. -/
theorem diagram_mem_deg {a b : SlDiagrams ℤ m} {f g : a ⟶ b} {γ : SlCell m} {d : ℤ}
    (hc : γ ∈ slCells a.as f.1 g.1)
    (hd : γ ∈ PreCell.homogeneousPart ℤ FurtherTheory.NodeReversal.uDegree d) :
    SlDiagrams.diagram f g γ ∈ Grading.deg f g d := by
  have e : SlDiagrams.diagram f g γ = cell f g γ hc := KacMoody.Presented.cellOf_eq_cell hc
  rw [e]
  exact Hom₂.mk_mem_degree hc hd

/-- The 2-morphism of the dot on a rung labelled `1` is not zero, nor is minus it. -/
theorem matrix_rungDot_ne_zero {a b : Foam m} {i : Step m} {ℓ ℓ' : Labels m}
    (ha : Foam.labelsOf a = some ℓ) (hb : Foam.labelsOf b = some ℓ')
    (hr : wordAct Rung.act [.single i] (some ℓ) = some ℓ') (n : ℤˣ) :
    Foam.matrix ((n : ℤ) • foamCell (some ℓ) [] (.rungDot i) [])
      (Foam.ladderSum a b [.single i] 2) (Foam.ladderSum a b [.single i] 0) ≠ 0 := by
  intro hz
  have hne : wordAct Rung.act [.single i] (Foam.labelsOf a) = Foam.labelsOf b ∧
      Foam.labelsOf b ≠ none := by
    rw [ha, hb]
    exact ⟨hr, by simp⟩
  obtain ⟨-, hF, hp⟩ := ladderSum_spec (a := a) (b := b) [.single i] 2
  obtain ⟨-, hG, hq⟩ := ladderSum_spec (a := a) (b := b) [.single i] 0
  obtain ⟨p⟩ := hp hne
  obtain ⟨q⟩ := hq hne
  have hc : (n : ℤ) • foamCell (some ℓ) [] (.rungDot i) [] ∈
      cellsDeg (some ℓ) [.single i] [.single i] 2 :=
    Submodule.smul_mem _ _ (foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl)
  obtain ⟨hm, e⟩ := rep_matrix (a := a) (b := b)
    (ρ := (n : ℤ) • foamCell (some ℓ) [] (.rungDot i) [])
    (F := Foam.ladderSum a b [.single i] 2) (G := Foam.ladderSum a b [.single i] 0)
    (fun p' q' => by
      refine ⟨?_, ?_⟩
      · rw [(hF p').1, (hG q').1, ha]
        exact hc.1
      · refine mk_mem_grading_deg Gen.degree
          (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ ?_
        rw [(hF p').2.1, (hG q').2.1]
        exact hc.2) p q
  rw [hz] at e
  have h0 := (cell_eq_zero_iff (R := relations) (hm := hm)).1 e.symm
  rw [(hF p).1, (hG q).1] at h0
  change _ ∈ foamIdeal (Foam.labelsOf a) _ _ at h0
  rw [ha] at h0
  have k := Submodule.smul_mem _ (n : ℤ) h0
  rw [smul_smul, Int.units_coe_mul_self, one_smul] at k
  exact rungDot_notMem_of_rung hr k

/-- With any number of uprights a 2-representation sends the dot of `E_i` to a foam that is not
zero wherever `E_i` goes to a rung. -/
theorem image_dot_ne_zero_of_rung {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : HasFoamationValues front N Φ) {i : Fin (m - 1)} {lam mu : Fin (m - 1) → ℤ}
    (hd : wordAct (KacMoody.act (slRoot m)) [((1 : ℤˣ), i)] lam = mu) {ℓ ℓ' : Labels m}
    (hl : ofWeight N (weightFrom front lam) = some ℓ)
    (hl' : ofWeight N (weightFrom front mu) = some ℓ')
    (hr : wordAct Rung.act [.single (1, nodeFrom front i)] (some ℓ) = some ℓ') :
    Φ.map₂ (UdotSl.diagram (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) [])
      (UdotSl.word [((1 : ℤˣ), i)] lam mu hd 2) (UdotSl.word [((1 : ℤˣ), i)] lam mu hd 0)) ≠ 0 := by
  intro h
  obtain ⟨ι, hι⟩ := image_diagram hΦ
  have e := hι [(1, i)] [(1, i)] lam mu hd hd 2 0 _ (KacMoody.gen_dot_mem_cells lam [] i []) ?_
  · rw [h, hl] at e
    have hs : diagramFoam front (some ℓ)
        (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) []) =
        ((bif front then 1 else -1 : ℤˣ) : ℤ) •
          foamCell (some ℓ) [] (.rungDot (1, nodeFrom front i)) [] := by
      cases front
      · exact (diagramFoam_dots _ _ _ _ _).2.trans (neg_one_smul ℤ _).symm
      · exact (diagramFoam_dots _ _ _ _ _).1.trans (one_smul ℤ _).symm
    rw [hs] at e
    refine matrix_rungDot_ne_zero (a := Φ.obj (UdotSl.obj m lam)) (b := Φ.obj (UdotSl.obj m mu))
      (by rw [hΦ.obj_eq]; exact hl) (by rw [hΦ.obj_eq]; exact hl') hr _ (e.symm.trans ?_)
    erw [zero_comp, comp_zero]
  · exact diagram_mem_deg (KacMoody.gen_dot_mem_cells lam [] i [])
      (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) rfl)

/-- The dot of `E` at the weight `0` as a combination of diagrams. -/
abbrev dotE : SlCell 2 :=
  KacMoody.gen ℤ (slRoot 2) (wt 0) [] (KacMoody.Gen.dot 0) []

/-- One 2-representation for the sum `2` sends the dot of `E` on `1, 1` to a foam that is not zero,
and it has not the values of the foamation for the sum `0`. -/
theorem exists_values_two :
    ∃ (Φ : Pseudofunctor (UdotSl ℤ 2) (Foam 2))
      (hd : wordAct (KacMoody.act (slRoot 2)) [((1 : ℤˣ), (0 : Fin (2 - 1)))] (wt 0) = wt 2),
      IsSkewHowe true 2 Φ ∧ ¬HasFoamationValues true 0 Φ ∧
      Φ.map₂ (UdotSl.diagram dotE (UdotSl.word [(1, 0)] (wt 0) (wt 2) hd 2)
        (UdotSl.word [(1, 0)] (wt 0) (wt 2) hd 0)) ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_representation 2 2 true
  refine ⟨Φ, funext fun i => by fin_cases i; decide, hΦ, fun h₀ => ?_,
    image_dot_ne_zero_of_rung hΦ.toHasFoamationValues _ (ofWeight_values.1) ofWeight_values.2.1
      (by decide)⟩
  have e : ofWeight 2 (wt 0) = ofWeight 0 (wt 0) :=
    congrArg labelsOfFree ((hΦ.obj_eq (wt 0)).symm.trans (h₀.obj_eq (wt 0)))
  exact absurd (ofWeight_eq_some_iff.1 (e.symm.trans ofWeight_values.1)).1 (by decide)

/-- The weight `x, y` of `sl_3`. -/
abbrev wt3 (x y : ℤ) : Fin (3 - 1) → ℤ := ![x, y]

/-- The step of `E_1` of `sl_3`. -/
abbrev up1 : Step 3 := (1, 1)

/-- **Both numberings on three uprights.** The weight `-1, 1` has the labels `0, 1, 0` from the back
for the sum `1`, and `1, 0, 1` from the front for the sum `2`, but none from the other end for
either sum. A 2-representation with either numbering sends the dot of `E_0` there to a foam that is
not zero. -/
theorem exists_values_three (front : Bool) :
    ∃ (Φ : Pseudofunctor (UdotSl ℤ 3) (Foam 3))
      (hd : wordAct (KacMoody.act (slRoot 3)) [((1 : ℤˣ), (0 : Fin (3 - 1)))] (wt3 (-1) 1) =
        wt3 1 0),
      IsSkewHowe front (bif front then 2 else 1) Φ ∧
      Φ.map₂ (UdotSl.diagram
        (KacMoody.gen ℤ (slRoot 3) (wt3 (-1) 1) [] (KacMoody.Gen.dot 0) [])
        (UdotSl.word [((1 : ℤˣ), (0 : Fin (3 - 1)))] (wt3 (-1) 1) (wt3 1 0) hd 2)
        (UdotSl.word [((1 : ℤˣ), (0 : Fin (3 - 1)))] (wt3 (-1) 1) (wt3 1 0) hd 0)) ≠ 0 := by
  have hd : wordAct (KacMoody.act (slRoot 3)) [((1 : ℤˣ), (0 : Fin (3 - 1)))] (wt3 (-1) 1) =
      wt3 1 0 := funext fun i => by fin_cases i <;> decide
  cases front
  · obtain ⟨Φ, hΦ⟩ := exists_representation 3 1 false
    exact ⟨Φ, hd, hΦ, image_dot_ne_zero_of_rung hΦ.toHasFoamationValues hd
      (ℓ := ![0, 1, 0]) (ℓ' := ![1, 0, 0]) (ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩)
      (ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩) (by decide)⟩
  · obtain ⟨Φ, hΦ⟩ := exists_representation 3 2 true
    exact ⟨Φ, hd, hΦ, image_dot_ne_zero_of_rung hΦ.toHasFoamationValues hd
      (ℓ := ![1, 0, 1]) (ℓ' := ![1, 1, 0]) (ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩)
      (ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩) (by decide)⟩

/-- A diagram of degree `d` gives no 2-morphism between sums whose shifts differ by another
number. -/
theorem slMatrix_eq_zero {a b : FormalSums (Shifted (SlDiagrams ℤ m))} {F G : a ⟶ b}
    {γ : SlCell m} (d : ℤ)
    (hd : γ ∈ PreCell.homogeneousPart ℤ FurtherTheory.NodeReversal.uDegree d)
    (hc : ∀ p q, γ ∈ slCells a.as.as.as (F.X p).1.1 (G.X q).1.1)
    (hne : ∀ p q, (F.X p).2 - (G.X q).2 ≠ d) : SlDiagrams.matrix γ F G = 0 := by
  funext p q
  unfold SlDiagrams.matrix sumMatrix
  split_ifs with h
  · exact Subtype.ext (Grading.eq_zero_of_mem_of_mem (hne p q) h (diagram_mem_deg (hc p q) hd))
  · rfl

/-- A diagram between shifted words has the degree that the first shift exceeds the second by:
the dot of `E` is a 2-morphism from `E{2}` to `E{0}` that is not zero, and gives none from `E{0}`
to `E{2}` or to `E{0}`. -/
theorem word_degree :
    ∃ h : wordAct (KacMoody.act (slRoot 2)) [((1 : ℤˣ), (0 : Fin (2 - 1)))] (wt 0) = wt 2,
      UdotSl.diagram dotE (UdotSl.word [(1, 0)] (wt 0) (wt 2) h 2)
          (UdotSl.word [(1, 0)] (wt 0) (wt 2) h 0) ≠ 0 ∧
        ∀ s : ℤ, s ≠ 2 → UdotSl.diagram dotE (UdotSl.word [(1, 0)] (wt 0) (wt 2) h s)
          (UdotSl.word [(1, 0)] (wt 0) (wt 2) h 0) = 0 := by
  obtain ⟨Φ, hd, hΦ, -, hne⟩ := exists_values_two
  have hne' : UdotSl.diagram dotE (UdotSl.word [(1, 0)] (wt 0) (wt 2) hd 2)
      (UdotSl.word [(1, 0)] (wt 0) (wt 2) hd 0) ≠ 0 := fun h => hne <| by
    rw [h]
    exact map_zero (AddMonoidHom.mk' (fun θ => Φ.map₂ θ) hΦ.toHasFoamationValues.map₂_add)
  refine ⟨hd, hne', fun s hs => ?_⟩
  apply Idempotents.Karoubi.hom_ext
  rw [diagram_f dotE rfl rfl]
  exact slMatrix_eq_zero 2 (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (by decide))
    (fun _ _ => KacMoody.gen_dot_mem_cells (wt 0) [] 0 []) fun _ _ => by
      change s - 0 ≠ 2
      omega

/-- The categories of 1-morphisms of foams split idempotents, so a 2-functor on the words extends
to the Karoubi envelope. -/
theorem foam_hom_split (a b : Foam m) : IsIdempotentComplete (a ⟶ b) :=
  isIdempotentComplete_foam a b

/-- Between the objects of two sequences of labels the sum of a ladder is the ladder. -/
theorem nonempty_ladderSum_iso {a b : Foam m} {x y : Option (Labels m)} (ha : a = Foam.obj m x)
    (hb : b = Foam.obj m y) {w : List (Rung m)} (t : ℤ) (h : wordAct Rung.act w x = y) :
    Nonempty ((homCongr ha hb).obj (Foam.ladderSum a b w t) ≅ Foam.web w t h) := by
  subst ha hb
  rcases eq_or_ne y none with hy | hy
  · exact ⟨(isZero_formalSum_of_act_eq_none (fun _ _ _ => Set.Subset.rfl) _ hy).iso
      (isZero_formalSum_of_act_eq_none (fun _ _ _ => Set.Subset.rfl) _ hy)⟩
  · exact ⟨eqToIso (dif_pos ⟨h, hy⟩)⟩

/-- **Divided powers go to ladders with one rung**, each shift to the same shift. -/
theorem image_dividedPower {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : IsSkewHowe front N Φ) {e : ℤˣ} {i : Fin (m - 1)} {l : Rung m}
    (hl : l.step = (e, nodeFrom front i)) {lam mu : Fin (m - 1) → ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, l.label)] = mu)
    (h : wordAct Rung.act [l] (ofWeight N (weightFrom front lam)) =
      ofWeight N (weightFrom front mu)) (t : ℤ) :
    Nonempty ((homImage Φ hΦ.obj_eq lam mu).obj ((UdotSl.shift lam mu t).obj
      (UdotSl.dividedPower [(e, i, l.label)] lam mu hw)) ≅ Foam.web [l] t h) := by
  obtain ⟨-, κ, -⟩ := hΦ.dividedPower e i l hl lam mu hw t
  obtain ⟨α⟩ := nonempty_ladderSum_iso (hΦ.obj_eq lam) (hΦ.obj_eq mu) t h
  exact ⟨(homCongr (hΦ.obj_eq lam) (hΦ.obj_eq mu)).mapIso κ ≪≫ α⟩

/-- The matrix of the empty diagram on a single summand is the identity. -/
theorem slMatrix_one {a b : CategorifiedSl ℤ m} (X : a ⟶ b) [hs : Subsingleton X.ι] :
    SlDiagrams.matrix 1 X X = 𝟙 X := by
  funext p q
  obtain rfl : p = q := hs.elim p q
  have h : SlDiagrams.diagram (X.X p).1 (X.X p).1 1 = 𝟙 _ :=
    (dif_pos (one_mem_cells _ _)).trans (id_eq_cell _).symm
  have hd : SlDiagrams.diagram (X.X p).1 (X.X p).1 1 ∈
      Grading.deg (X.X p).1 (X.X p).1 ((X.X p).2 - (X.X p).2) :=
    h ▸ Grading.mem_of_eq (sub_self _).symm (Grading.id_mem _)
  exact ((dif_pos hd).trans (Subtype.ext h)).trans (Mat_.id_apply_self X p).symm

/-- A 1-morphism is a direct summand of the word that its idempotent acts on: the empty diagrams
include it and project to it. -/
theorem diagram_one_comp {a b : UdotSl ℤ m} {F G : a ⟶ b} (h : F.X = G.X)
    (hs : Subsingleton F.X.ι) (hG : G.p = 𝟙 G.X) :
    UdotSl.diagram 1 F G ≫ UdotSl.diagram 1 G F = 𝟙 F := by
  obtain ⟨X, p, hp⟩ := F
  obtain ⟨Y, q, hq⟩ := G
  dsimp only at h hG hs
  subst h hG
  refine Idempotents.Karoubi.Hom.ext ?_
  change (p ≫ SlDiagrams.matrix 1 X X ≫ 𝟙 X) ≫ 𝟙 X ≫ SlDiagrams.matrix 1 X X ≫ p = p
  rw [slMatrix_one]
  simpa using hp

/-- **A divided power is a direct summand of the power** of `E_i` or `F_i` with the shift
`r (1 - r) / 2`. -/
theorem dividedPower_summand (e : ℤˣ) (i : Fin (m - 1)) (r : ℕ) (lam mu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, r)] = mu) (t : ℤ) :
    let F := (UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, r)] lam mu hw)
    let G := UdotSl.word (KacMoody.plainWord [(e, i, r)]) lam mu
      ((KacMoody.wordAct_plainWord _ _ lam).trans hw) (t + r * (1 - r) / 2)
    UdotSl.diagram 1 F G ≫ UdotSl.diagram 1 G F = 𝟙 F := by
  refine diagram_one_comp ?_ (inferInstanceAs (Subsingleton PUnit)) rfl
  have hd : ((QuantumGroup.glCartan m).d i : ℤ) = 1 := rfl
  have hs : ([(e, i, r)].map fun x => ((QuantumGroup.glCartan m).d x.2.1 : ℤ) *
      ((x.2.2 : ℤ) * (1 - (x.2.2 : ℤ)) / 2)).sum + t = t + r * (1 - r) / 2 := by
    simp [hd, add_comm]
  exact congrArg (fun s => Shifted.oneSum (a := FormalSums.of (SlDiagrams.weightObj m lam))
    (b := FormalSums.of (SlDiagrams.weightObj m mu)) (Shifted.Hom.mk
      (homMk (KacMoody.plainWord [(e, i, r)]) ((KacMoody.wordAct_plainWord _ _ lam).trans hw)) s))
        hs

/-- The image of a divided power has only one isomorphism with its ladder that sends the projection
from the word to the foam that joins the rungs. -/
theorem dividedPower_iso_unique (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)) (e : ℤˣ)
    (i : Fin (m - 1)) (r : ℕ) {lam mu : Fin (m - 1) → ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, r)] = mu) (t : ℤ)
    {X Y : Φ.obj (UdotSl.obj m lam) ⟶ Φ.obj (UdotSl.obj m mu)}
    (ι : Φ.map (UdotSl.word (KacMoody.plainWord [(e, i, r)]) lam mu
      ((KacMoody.wordAct_plainWord _ _ lam).trans hw) (t + r * (1 - r) / 2)) ≅ Y) {θ : Y ⟶ X}
    {κ κ' : Φ.map ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, r)] lam mu hw)) ≅ X}
    (h : ι.inv ≫ Φ.map₂ (UdotSl.diagram 1 _ _) ≫ κ.hom = θ)
    (h' : ι.inv ≫ Φ.map₂ (UdotSl.diagram 1 _ _) ≫ κ'.hom = θ) : κ = κ' := by
  have hc := (cancel_epi _).1 (h.trans h'.symm)
  have hs := congrArg Φ.map₂ (dividedPower_summand e i r lam mu hw t)
  rw [Φ.map₂_comp, Φ.map₂_id] at hs
  refine Iso.ext ?_
  rw [← Category.id_comp κ.hom, ← Category.id_comp κ'.hom, ← hs, Category.assoc, Category.assoc, hc]

open Idempotents FurtherTheory.SkewHowe in
/-- Natural isomorphisms of additive functors on summands of formal sums agree when they agree on
single objects. -/
theorem iso_ext_of_summands {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    {F G : Karoubi (Mat_ C) ⥤ D} [F.Additive] {σ τ : F ≅ G}
    (h : ∀ X, σ.hom.app ((toKaroubi _).obj ((Mat_.embedding C).obj X)) =
      τ.hom.app ((toKaroubi _).obj ((Mat_.embedding C).obj X))) : σ = τ := by
  have h₁ (M : Mat_ C) : σ.hom.app ((toKaroubi _).obj M) = τ.hom.app ((toKaroubi _).obj M) := by
    have key (ρ : F ≅ G) : ρ.hom.app ((toKaroubi _).obj M) =
        ∑ i, F.map ((toKaroubi _).map (matProj M i)) ≫ ρ.hom.app _ ≫
          G.map ((toKaroubi _).map (matIncl M i)) := by
      simp only [← ρ.hom.naturality, ← Preadditive.sum_comp, ← F.map_comp_assoc,
        ← Functor.map_comp, ← Functor.map_sum, matProj_total]
      simp
    rw [key σ, key τ]
    exact Finset.sum_congr rfl fun i _ => by rw [h]
  refine Iso.ext (NatTrans.ext (funext fun P => ?_))
  have key (ρ : F ≅ G) : ρ.hom.app P =
      F.map (Karoubi.decompId_i P) ≫ ρ.hom.app _ ≫ G.map (Karoubi.decompId_p P) := by
    rw [← ρ.hom.naturality, ← F.map_comp_assoc, ← Karoubi.decompId, F.map_id, Category.id_comp]
  exact (key σ).trans ((congrArg (fun η => F.map (Karoubi.decompId_i P) ≫ η ≫
    G.map (Karoubi.decompId_p P)) (h₁ P.X)).trans (key τ).symm)

/-- A morphism between a split epimorphism and a monomorphism can be cancelled free. -/
theorem eq_of_comp_eq {C : Type*} [Category C] {W X Y Z : C} {D : W ⟶ X} {D' : X ⟶ W}
    (d : D' ≫ D = 𝟙 X) {a b : X ⟶ Y} (S : Y ≅ Z) (e : D ≫ a ≫ S.hom = D ≫ b ≫ S.hom) : a = b :=
  (cancel_mono S.hom).1 (by simpa [reassoc_of% d] using congrArg (D' ≫ ·) e)

/-- **The isomorphisms of words with their ladders determine those with the shifts**: only one is
the identity of its ladder at every word. -/
theorem existsUnique_shiftIso {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : IsSkewHowe front N Φ) {ι : WordImages front Φ} (hι : ι.IsCoherent N)
    (lam mu : Fin (m - 1) → ℤ) (t : ℤ) :
    ∃! σ : UdotSl.shift lam mu t ⋙ Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ≅
        Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ⋙ Foam.shift _ _ t,
      ∀ w hw s, (ι w lam mu hw (s + t)).inv ≫ Φ.map₂ (UdotSl.diagram 1 _ _) ≫
          σ.hom.app (UdotSl.word w lam mu hw s) ≫ (Foam.shift _ _ t).map (ι w lam mu hw s).hom =
        Foam.matrix 1 _ _ := by
  obtain ⟨σ', h'⟩ := FurtherTheory.SkewHowe.exists_shiftIso hι lam mu t
  refine ⟨σ', h', fun σ h => ?_⟩
  let T := Shifted.translation (SlDiagrams.weightObj m lam) (SlDiagrams.weightObj m mu) t
  let F : Idempotents.Karoubi (Mat_ (SlDiagrams.weightObj m lam ⟶ SlDiagrams.weightObj m mu)) ⥤
      (Φ.obj (UdotSl.obj m lam) ⟶ Φ.obj (UdotSl.obj m mu)) :=
    UdotSl.shift lam mu t ⋙ Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)
  have : (UdotSl.shift lam mu t).Additive := additive_extend_mapMat T
  have : (Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive := ⟨hΦ.map₂_add _ _⟩
  have : F.Additive := inferInstanceAs (UdotSl.shift lam mu t ⋙
    Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive
  refine iso_ext_of_summands (F := F) (σ := σ) (τ := σ') fun X => ?_
  have d := congrArg Φ.map₂ (diagram_one_comp
    (F := (UdotSl.shift lam mu t).obj (UdotSl.word X.1.1 lam mu X.1.2 X.2))
    (G := UdotSl.word X.1.1 lam mu X.1.2 (X.2 + t))
    (rfl : T.mapMat_.obj ((Mat_.embedding _).obj X) = (Mat_.embedding _).obj (T.obj X))
    (inferInstanceAs (Subsingleton PUnit)) rfl)
  rw [Φ.map₂_comp, Φ.map₂_id] at d
  exact eq_of_comp_eq d ((Foam.shift _ _ t).mapIso (ι _ _ _ _ _))
    ((cancel_epi _).1 ((h X.1.1 X.1.2 X.2).trans (h' X.1.1 X.1.2 X.2).symm))

/-- **They determine those of divided powers with their rungs**: only one sends the projection from
the power to the foam that joins the rungs. -/
theorem existsUnique_rungIso {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : IsSkewHowe front N Φ) {ι : WordImages front Φ} (hι : ι.IsCoherent N) {e : ℤˣ}
    {i : Fin (m - 1)} {l : Rung m} (hl : l.step = (e, nodeFrom front i)) {lam mu : Fin (m - 1) → ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, l.label)] = mu) (t : ℤ) :
    ∃! κ : Φ.map ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, l.label)] lam mu hw)) ≅
        Foam.ladderSum _ _ [l] t,
      (ι (KacMoody.plainWord [(e, i, l.label)]) lam mu
          ((KacMoody.wordAct_plainWord _ _ lam).trans hw)
          (t + l.label * (1 - l.label) / 2)).inv ≫ Φ.map₂ (UdotSl.diagram 1 _ _) ≫ κ.hom =
        Foam.matrix (joinFoam (ofWeight N (weightFrom front lam)) l) _ _ :=
  let ⟨κ, h⟩ := exists_rungIso hΦ.toHasFoamationValues hι hl hw t
  ⟨κ, h, fun _ h' => dividedPower_iso_unique Φ e i _ hw t _ h' h⟩

/-- Numbered from the front, `E_1` goes on the uprights `1, 0, 2` to the rung from the first upright
to the second. -/
theorem image_front {Φ : Pseudofunctor (UdotSl ℤ 3) (Foam 3)} (hΦ : IsSkewHowe true 3 Φ)
    (hw : wt3 (-1) 2 + QuantumGroup.Udot.wtDiv (slRoot 3) [(1, 0, 1)] = wt3 1 1) (t : ℤ) :
    Φ.obj (UdotSl.obj 3 (wt3 (-1) 2)) = Foam.obj 3 (some (![1, 0, 2] ∘ Fin.rev)) ∧
      ∃ h : wordAct Rung.act [.single up1] (ofWeight 3 (weightFrom true (wt3 (-1) 2))) =
          ofWeight 3 (weightFrom true (wt3 1 1)),
        Nonempty ((homImage Φ hΦ.obj_eq (wt3 (-1) 2) (wt3 1 1)).obj ((UdotSl.shift _ _ t).obj
          (UdotSl.dividedPower (m := 3) [(1, 0, 1)] (wt3 (-1) 2) (wt3 1 1) hw)) ≅
            Foam.web [.single up1] t h) := by
  have h₁ : ofWeight 3 (weightFrom true (wt3 (-1) 2)) = some (![1, 0, 2] ∘ Fin.rev : Labels 3) :=
    ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩
  have h₂ : ofWeight 3 (weightFrom true (wt3 1 1)) = some (![0, 1, 2] ∘ Fin.rev : Labels 3) :=
    ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩
  exact ⟨by rw [hΦ.obj_eq, h₁], by rw [h₁, h₂]; decide,
    image_dividedPower hΦ (l := .single up1) rfl hw _ t⟩

section Two

variable {Φ : Pseudofunctor (UdotSl ℤ 2) (Foam 2)} (hΦ : IsSkewHowe true 2 Φ)

include hΦ

/-- `E` on `1, 1` goes to the rung to `2, 0`, which is not zero, each shift to the same shift. -/
theorem image_up (hw : wt 0 + QuantumGroup.Udot.wtDiv (slRoot 2) [(1, 0, 1)] = wt 2)
    (h : wordAct Rung.act [.single up] (ofWeight 2 (wt 0)) = ofWeight 2 (wt 2)) (t : ℤ) :
    Nonempty ((homImage Φ hΦ.obj_eq (wt 0) (wt 2)).obj ((UdotSl.shift (wt 0) (wt 2) t).obj
        (UdotSl.dividedPower [(1, 0, 1)] (wt 0) (wt 2) hw)) ≅ Foam.web [.single up] t h) ∧
      ¬IsZero ((homImage Φ hΦ.obj_eq (wt 0) (wt 2)).obj ((UdotSl.shift (wt 0) (wt 2) t).obj
        (UdotSl.dividedPower [(1, 0, 1)] (wt 0) (wt 2) hw))) := by
  obtain ⟨e⟩ := image_dividedPower hΦ (l := .single up) rfl hw h t
  refine ⟨⟨e⟩, fun hz => not_isZero_foamWeb (h := h) ?_ (hz.of_iso e.symm)⟩
  rw [ofWeight_values.1]
  exact one_notMem_up

omit hΦ in
/-- The hypotheses above hold. -/
theorem image_up_hyps :
    wt 0 + QuantumGroup.Udot.wtDiv (slRoot 2) [(1, 0, 1)] = wt 2 ∧
      wordAct Rung.act [.single up] (ofWeight 2 (wt 0)) = ofWeight 2 (wt 2) := by
  refine ⟨funext fun i => ?_, ?_⟩
  · fin_cases i
    decide
  · rw [ofWeight_values.1, ofWeight_values.2.1]
    decide

/-- `F` on `1, 1` goes to the rung to `0, 2`, each shift to the same shift. -/
theorem image_down (hw : wt 0 + QuantumGroup.Udot.wtDiv (slRoot 2) [(-1, 0, 1)] = wt (-2)) (t : ℤ) :
    ∃ h : wordAct Rung.act [.single down] (ofWeight 2 (wt 0)) = ofWeight 2 (wt (-2)),
      Nonempty ((homImage Φ hΦ.obj_eq (wt 0) (wt (-2))).obj ((UdotSl.shift (wt 0) (wt (-2)) t).obj
        (UdotSl.dividedPower [(-1, 0, 1)] (wt 0) (wt (-2)) hw)) ≅ Foam.web [.single down] t h) :=
  ⟨by rw [ofWeight_values.1, ofWeight_values.2.2]; decide,
    image_dividedPower hΦ (l := .single down) rfl hw _ t⟩

/-- The divided square of `E` on `0, 2` goes to the rung labelled `2`, each shift to the same
shift. -/
theorem image_square (hw : wt (-2) + QuantumGroup.Udot.wtDiv (slRoot 2) [(1, 0, 2)] = wt 2)
    (t : ℤ) :
    ∃ h : wordAct Rung.act [.double up] (ofWeight 2 (wt (-2))) = ofWeight 2 (wt 2),
      Nonempty ((homImage Φ hΦ.obj_eq (wt (-2)) (wt 2)).obj ((UdotSl.shift (wt (-2)) (wt 2) t).obj
        (UdotSl.dividedPower [(1, 0, 2)] (wt (-2)) (wt 2) hw)) ≅ Foam.web [.double up] t h) :=
  ⟨by rw [ofWeight_values.2.2, ofWeight_values.2.1]; decide,
    image_dividedPower hΦ (l := .double up) rfl hw _ t⟩

/-- A third divided power goes to zero. -/
theorem image_cube (hw : wt (-2) + QuantumGroup.Udot.wtDiv (slRoot 2) [(1, 0, 3)] = wt 4) :
    IsZero (Φ.map (UdotSl.dividedPower [(1, 0, 3)] (wt (-2)) (wt 4) hw)) :=
  hΦ.dividedPower_zero 1 0 3 _ _ hw le_rfl

/-- A shift of the identity goes to the shifted empty ladder. -/
theorem image_id_shift (z t : ℤ) :
    Nonempty ((homImage Φ hΦ.obj_eq (wt z) (wt z)).obj
        ((UdotSl.shift (wt z) (wt z) t).obj (𝟙 (UdotSl.obj 2 (wt z)))) ≅
      Foam.web [] t rfl) := by
  obtain ⟨s⟩ := hΦ.shift_comm (wt z) (wt z) t
  obtain ⟨e'⟩ := shift_web [] 0 t (rfl : wordAct Rung.act [] (ofWeight 2 (wt z)) = _)
  exact ⟨s.app _ ≪≫ (Foam.shift _ _ t).mapIso ((homCongr (hΦ.obj_eq _) (hΦ.obj_eq _)).mapIso
    (Φ.mapId _) ≪≫ eqToIso (homCongr_id (hΦ.obj_eq _))) ≪≫ e' ≪≫ eqToIso (by rw [zero_add]; rfl)⟩

/-- By linearity different multiples of the identity of `2, 0` go to different 2-morphisms. -/
theorem map₂_multiples :
    Function.Injective fun n : ℤ => Φ.map₂ (n • 𝟙 (𝟙 (UdotSl.obj 2 (wt 2)))) := by
  intro n n' h
  simp only [map₂_zsmul hΦ.toHasFoamationValues, Φ.map₂_id] at h
  have h₁ : (n - n') • 𝟙 (Φ.map (𝟙 (UdotSl.obj 2 (wt 2)))) = 0 := by
    rw [sub_zsmul, h, add_neg_cancel]
  have h₂ : (n - n') • 𝟙 (𝟙 (Φ.obj (UdotSl.obj 2 (wt 2)))) = 0 := by
    have e := congrArg (fun η => (Φ.mapId _).inv ≫ η ≫ (Φ.mapId _).hom) h₁
    simpa using e
  rw [hΦ.obj_eq] at h₂
  exact sub_eq_zero.1 (zsmul_id_eq_zero ofWeight_values.2.1 h₂)

omit hΦ in
/-- One 2-representation sends a shift by `t` of the identity at the weight `0` to the empty ladder
shifted by `t`. -/
theorem representation_shift :
    ∃ (Φ : Pseudofunctor (UdotSl ℤ 2) (Foam 2)) (hΦ : IsSkewHowe true 2 Φ), ∀ t : ℤ,
      Nonempty ((homImage Φ hΦ.obj_eq (wt 0) (wt 0)).obj
        ((UdotSl.shift (wt 0) (wt 0) t).obj (𝟙 (UdotSl.obj 2 (wt 0)))) ≅ Foam.web [] t rfl) := by
  obtain ⟨Φ, hΦ⟩ := exists_representation 2 2 true
  exact ⟨Φ, hΦ, image_id_shift hΦ 0⟩

omit hΦ in
/-- One 2-representation sends each shift of the divided square of `F` at the weight `2` to the rung
labelled `2` with the same shift. -/
theorem representation_values :
    ∃ (Φ : Pseudofunctor (UdotSl ℤ 2) (Foam 2)) (hΦ : IsSkewHowe true 2 Φ)
      (hw : (fun _ => 2) + QuantumGroup.Udot.wtDiv (slRoot 2) [(-1, 0, 2)] = fun _ => -2)
      (h : wordAct Rung.act [.double (-1, 0)] (ofWeight 2 fun _ => 2) = ofWeight 2 fun _ => -2),
      ∀ t : ℤ, Nonempty ((homImage Φ hΦ.obj_eq (fun _ => 2) fun _ => -2).obj
        ((UdotSl.shift (fun _ => 2) (fun _ => -2) t).obj (UdotSl.dividedPower [(-1, 0, 2)]
          (fun _ => 2) (fun _ => -2) hw)) ≅ Foam.web [.double (-1, 0)] t h) := by
  obtain ⟨Φ, hΦ⟩ := exists_representation 2 2 true
  have hw : wt 2 + QuantumGroup.Udot.wtDiv (slRoot 2) [(-1, 0, 2)] = wt (-2) :=
    funext fun i => by fin_cases i; decide
  exact ⟨Φ, hΦ, hw, by rw [ofWeight_values.2.1, ofWeight_values.2.2]; decide,
    image_dividedPower hΦ (l := .double down) rfl hw _⟩

end Two

end Representations

end

end FoamCat.Sl2.SkewHoweRepresentationSanity
