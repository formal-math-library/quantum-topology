/-
The action of the mapping class group of a standard component of the model of an input.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.JunctionCurve
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Lifted
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.LoopTwist

/-!
# The action on a standard component

The paragraphs of the twists along the row of a standard component have in the model of an input
of the circle the classes of Dehn twists about the meridians, the longitudes and the curves of the
junctions, all of one handedness.  So in a model which identifies only what that one identifies,
and whose row of tori satisfies the relations of handle twists, the mapping class group of the
component acts, lifting every mapping cylinder.

## Main definitions

* `BordismPresentation.IsJunctionCurves`: the curves between neighbouring handles.

## Main results

* `BordismPresentation.sentence_closedComponent_model`: the value of a standard component.
* `BordismPresentation.exists_standardAction`, `exists_standardActions`: the actions.
-/

universe w v u₁

open CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff
open CategoryTheory.Bicategory.RibbonGen₁ (A one)
open Lyubashenko.MappingClass

noncomputable section

namespace BordismPresentation

open Generation MappingClass
open BordismPresentation.Model
open TwoBordism (Class)

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

/-- The value of the standard component in a model is the closed surface of its data. -/
theorem sentence_closedComponent_model (g : ℕ) :
    surface (dataOfModel φ) g = φ.sentence (closedComponentSentence g) := by
  refine (sentence_closedComponent (dataOfModel φ) g).symm.trans ?_
  have e : @φ.hom = @dataHom _ (dataOfModel φ) := by
    funext a b x
    cases x <;> rfl
  show _ = N.evalSentence φ.obj φ.hom (closedComponentSentence g)
  rw [e]
  rfl

variable {φ} {I : BuildInput}

/-- Handle twists in the automorphisms of the surface of the data are handle twists in those of
the value of the sentence, with the same paragraphs. -/
theorem exists_handleData_sentence (g : ℕ) {T : HandleData (Aut (surface (dataOfModel φ) g))}
    (hT : T.IsClosedHandleTwists g) :
    ∃ T' : HandleData (Aut (φ.sentence (closedComponentSentence g))), T'.IsClosedHandleTwists g ∧
      (∀ i, HEq (T.chainTwist i).hom (T'.chainTwist i).hom) ∧
      ∀ i (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedComponentSentence g)
          (closedComponentSentence g)),
        HEq (dataValue (dataOfModel φ) p) (T.chainTwist i).hom →
          φ.paragraph p = (T'.chainTwist i).hom := by
  have key : ∀ {X : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (_ : surface (dataOfModel φ) g = X), ∃ T' : HandleData (Aut X),
        T'.IsClosedHandleTwists g ∧ ∀ i, HEq (T.chainTwist i).hom (T'.chainTwist i).hom := by
    intro X e
    subst e
    exact ⟨T, hT, fun _ => HEq.rfl⟩
  obtain ⟨T', hT', h⟩ := key (sentence_closedComponent_model φ g)
  exact ⟨T', hT', h, fun i p hp =>
    eq_of_heq ((paragraph_heq_dataValue φ p).trans (hp.trans (h i)))⟩

/-- A twist or its inverse as one of the two handedness. -/
theorem mk_toMember_ite {M M' : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty M'.carrier] {S : BordismB M M'} (s : Bool) (q : CollarDiffeo S S) :
    (QuotientGroup.mk (toMember (if s then q else q.symm)) :
        Surface.Mod S.orientation (∅ : Set S.carrier)) =
      if s then QuotientGroup.mk (toMember q) else (QuotientGroup.mk (toMember q))⁻¹ := by
  cases s
  · exact mk_toMember_symm q
  · rfl

/-- The junction curves `V` of the component with `g` handles are the copies of the junction
curve in the middle pairs of the row. -/
def IsJunctionCurves (ι : I.mul.carrier → ℂ) (g : ℕ)
    (V : ℕ → Set (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} g)).carrier) : Prop :=
  ∀ i j : Fin g, (i : ℕ) + 1 = j → ∃ f,
    IsInteriorPiece (glue I.mul (BordismB.reverse I.mul))
      (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence g)) f ∧
    (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
      componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p)) ∧
    (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
      componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) ∧
    V i = f '' junctionCurve I.mul ι

/-- **The action on a standard component.**  For a planar model of the pants whose junction
curve is the middle seam, a model `φ` which identifies only what the model of the input identifies
and whose row of tori satisfies the relations of handle twists has curves of the junctions, twists
of one handedness about the curves of the handles and an action of the mapping class group of the
component which lifts every mapping cylinder and takes those twists to the twists along the row. -/
theorem exists_standardAction (hI : I.IsCircleInput)
    (hle : ∀ {f g : BinarySentence RibbonGen₁.{0} .unit .unit}
      (p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      φ.paragraph p = φ.paragraph p' →
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p')
    (hsurj : ∀ k : BinarySentence RibbonGen₁.{0} .unit .unit, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
    {ι : I.mul.carrier → ℂ} (hι : IsStandardPants I.mul ι)
    {p : CollarDiffeo ((splitPiece I.mul).glue (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p)
    (hiso : IsotopicFixingEnds (glue I.mul (BordismB.reverse I.mul))
      (p.toDiffeomorph '' middleSeam I.mul (collarWidth / 2)) (junctionCurve I.mul ι))
    {g : ℕ} (hg : 1 ≤ g) {b : Aut (torus (dataOfModel φ))}
    (hb : b.hom = (dataOfModel φ).dehnTwistA)
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g) :
    ∃ (V : ℕ → Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).obj
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
          (closedComponentSentence g)).carrier)
      (ρ : Surface.Mod (valueBordism (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).obj
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
          (closedComponentSentence g)).orientation
        (∅ : Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).obj
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
          (closedComponentSentence g)).carrier) →* Aut (φ.sentence (closedComponentSentence g))),
      IsJunctionCurves ι g V ∧
        IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) V ∧
        (∀ q, IsLift (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) φ
          (ρ (QuotientGroup.mk (toMember q))) q) ∧
        (∀ i ∈ Surface.humphriesIndices g, ∃ q,
          Surface.IsDehnTwist (valueBordism (modelOfData.{1, 1, 1, 0} I.data
              hI.isAnomalyFree_data).obj (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
              (closedComponentSentence g)).orientation ∅
            (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
              (componentLongitude (I := I) ι g) V i)
            (if Action.twistSign then QuotientGroup.mk (toMember q)
              else (QuotientGroup.mk (toMember q))⁻¹)) ∧
        ∀ i ∈ Surface.humphriesIndices g, ∀ q,
          Surface.IsDehnTwist (valueBordism (modelOfData.{1, 1, 1, 0} I.data
              hI.isAnomalyFree_data).obj (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
              (closedComponentSentence g)).orientation ∅
            (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
              (componentLongitude (I := I) ι g) V i)
            (if Action.twistSign then QuotientGroup.mk (toMember q)
              else (QuotientGroup.mk (toMember q))⁻¹) →
          HEq (ρ (QuotientGroup.mk (toMember q))).hom
            ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
              g).toHandleData.chainTwist i).hom := by
  set φ₀ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
  have : IsEmpty (φ₀.word .unit).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  have hD := (isAnomalyFree_dataOfModel φ).1.1
  obtain ⟨T', hT', hrow, hval⟩ := exists_handleData_sentence g hT
  obtain ⟨V, hV, hc⟩ := exists_isHandleCurves_axis (I := I) (g := g) hι
    (half_pos collarWidth_mem.1)
    (isSimpleClosedCurve_junctionCurve hι) (isInteriorPoint_junctionCurve hι)
    (crossOnce_glueL_junctionCurve hι) (crossOnce_junctionCurve_glueR hι)
    (disjoint_junctionCurve_legLevel hι _)
  have hS : Surface.IsOfType (valueBordism φ₀.obj φ₀.hom (closedComponentSentence g)).carrier
      g 0 0 := isOfType_closedComponentValue hI g
  have : ConnectedSpace (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} g)).carrier :=
    connectedSpace_closedComponentSentence hI g
  have hH : Surface.IsHumphriesSystem g (humphriesChain
      (componentMeridian (I := I) (collarWidth / 2) g) (componentLongitude (I := I) ι g) V) :=
    hc.isHumphriesSystem (exists_openPartialHomeomorph_complex _)
  have main : ∀ i ∈ Surface.humphriesIndices g, ∃ (P : Paragraph
      anomalyFreeModularPresentation.{0}.gen₂ (closedComponentSentence g)
      (closedComponentSentence g)) (q : CollarDiffeo _ _),
      φ₀.paragraph P = Class.ofDiffeo q ∧
      HEq (dataValue (dataOfModel φ) P)
        ((torusRow (dataOfModel φ) hD b middle g).toHandleData.chainTwist i).hom ∧
      Surface.IsDehnTwist (valueBordism φ₀.obj φ₀.hom (closedComponentSentence g)).orientation ∅
        (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) V i)
        (QuotientGroup.mk (toMember (if Action.twistSign then q else q.symm))) := by
    intro i hi
    rcases IsHandleCurves.label_cases (a := componentMeridian (I := I) (collarWidth / 2) g)
        (b := componentLongitude (I := I) ι g) (v := V) hi with
      ⟨k, hk, hni, e⟩ | ⟨k, hk, rfl, e⟩ | ⟨k, hk, rfl, e⟩
    · obtain ⟨q, hq, hqt⟩ := Action.exists_isDehnTwist_leftTubePara hI hk
      refine ⟨_, q, hq, ?_, e ▸ hqt⟩
      have hv := dataValue_surfacePara_heq (dataOfModel φ)
        (dataValue_torusAtPara_heq (dataOfModel φ) (dataValue_tubes (dataOfModel φ)).1 g (k + 1))
      refine hv.trans (heq_of_eq (congrArg Iso.hom ?_))
      rcases hni with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hT.e_one
    · obtain ⟨q, hq, hqt⟩ := Action.exists_isDehnTwist_loopPara hI hι hp hiso hk
      refine ⟨_, q, hq, ?_, e ▸ hqt⟩
      have hv := dataValue_surfacePara_heq (dataOfModel φ)
        (dataValue_torusAtPara_heq (dataOfModel φ)
          ((dataValue_join_loop (dataOfModel φ) hD).2.trans hb.symm) g (k + 1))
      refine hv.trans (heq_of_eq (congrArg Iso.hom ?_))
      rw [show 2 * k + 2 = 2 * (k + 1) from rfl, HandleData.chainTwist_even (Nat.le_add_left 1 k)]
      rfl
    · obtain ⟨f, hf, hl, hr, ev⟩ := hV ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      obtain ⟨q, hq, hqt⟩ :=
        Action.exists_isDehnTwist_joinTubePara_of_isotopic hI hι hp hiso hk hf hl hr
      refine ⟨_, q, hq, ?_, (e.trans ev) ▸ hqt⟩
      have hv := dataValue_surfacePara_heq (dataOfModel φ)
        (dataValue_joinAtPara_heq (dataOfModel φ)
          (dataValue_join_loop (dataOfModel φ) hD).1 g (k + 1))
      refine hv.trans (heq_of_eq (congrArg Iso.hom ?_))
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 from rfl,
        HandleData.chainTwist_odd (Nat.le_add_left 1 k)]
      rfl
  obtain ⟨ρ, hρ, hρ'⟩ := exists_liftedAction (φ₀ := φ₀) (φ := φ) (k := closedComponentSentence g)
    (fun p p' => hle p p') (hsurj _) hS hg hH hT' Action.twistSign fun i hi => by
      obtain ⟨P, q, hq, hv, hqt⟩ := main i hi
      refine ⟨q, ?_, isLift_of_paragraph (fun p p' => hle p p') (hval i P hv) hq⟩
      rwa [mk_toMember_ite] at hqt
  refine ⟨V, ρ, hV, hc, hρ, fun i hi => ?_, fun i hi q hq =>
    (heq_of_eq (congrArg Iso.hom (hρ' i hi q hq))).trans (hrow i).symm⟩
  obtain ⟨-, q, -, -, hqt⟩ := main i hi
  exact ⟨q, by rwa [mk_toMember_ite] at hqt⟩

/-- **The actions on all standard components**, for one planar model of the pants.  In genus
zero there is one mapping class. -/
theorem exists_standardActions (hI : I.IsCircleInput)
    (hle : ∀ {f g : BinarySentence RibbonGen₁.{0} .unit .unit}
      (p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      φ.paragraph p = φ.paragraph p' →
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p')
    (hsurj : ∀ k : BinarySentence RibbonGen₁.{0} .unit .unit, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
    {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g) :
    ∃ ι : I.mul.carrier → ℂ, IsStandardPants I.mul ι ∧ ∀ g,
    ∃ (V : ℕ → Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).obj
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
          (closedComponentSentence g)).carrier)
      (ρ : Surface.Mod (valueBordism (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).obj
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
          (closedComponentSentence g)).orientation
        (∅ : Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).obj
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
          (closedComponentSentence g)).carrier) →* Aut (φ.sentence (closedComponentSentence g))),
      (∀ q, IsLift (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) φ
          (ρ (QuotientGroup.mk (toMember q))) q) ∧
        (1 ≤ g → IsJunctionCurves ι g V ∧
          IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
            (componentLongitude (I := I) ι g) V ∧
          (∀ i ∈ Surface.humphriesIndices g, ∃ q,
            Surface.IsDehnTwist (valueBordism (modelOfData.{1, 1, 1, 0} I.data
                hI.isAnomalyFree_data).obj
                (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
                (closedComponentSentence g)).orientation ∅
              (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
                (componentLongitude (I := I) ι g) V i)
              (if Action.twistSign then QuotientGroup.mk (toMember q)
                else (QuotientGroup.mk (toMember q))⁻¹)) ∧
          ∀ i ∈ Surface.humphriesIndices g, ∀ q,
            Surface.IsDehnTwist (valueBordism (modelOfData.{1, 1, 1, 0} I.data
                hI.isAnomalyFree_data).obj
                (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).hom
                (closedComponentSentence g)).orientation ∅
              (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
                (componentLongitude (I := I) ι g) V i)
              (if Action.twistSign then QuotientGroup.mk (toMember q)
                else (QuotientGroup.mk (toMember q))⁻¹) →
            HEq (ρ (QuotientGroup.mk (toMember q))).hom
              ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
                g).toHandleData.chainTwist i).hom) := by
  obtain ⟨ι, hι, p, hp, hiso⟩ := exists_isotopic_middleSeam hI
    (t := collarWidth / 2) (half_pos collarWidth_mem.1)
  refine ⟨ι, hι, fun g => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · set φ₀ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
    have : IsEmpty (φ₀.word .unit).as.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
    refine ⟨fun _ => ∅, 1, fun q r hr => ?_, fun h => absurd h (by omega)⟩
    have := subsingleton_mod_of_isEmpty (S := valueBordism φ₀.obj φ₀.hom
      (closedComponentSentence 0)) (isOfType_closedComponentValue hI 0)
    exact (IsLift.refl (φ₀ := φ₀) (fun r r' => hle r r') r hr).trans
      (ofDiffeo_eq_of_mk_eq (this.elim _ _))
  · obtain ⟨V, ρ, hV, hc, hρ, hρ'⟩ := exists_standardAction hI hle hsurj hι hp hiso hg hb (hT g hg)
    exact ⟨V, ρ, hρ, fun _ => ⟨hV, hc, hρ'⟩⟩

end BordismPresentation
