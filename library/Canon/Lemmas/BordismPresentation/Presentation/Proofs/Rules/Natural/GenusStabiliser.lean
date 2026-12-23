/-
The stabiliser of the belt of a new handle passes the cell of the handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Standard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.StabiliserTwists
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Moves
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardStabiliserLower

/-!
# The stabiliser of a handle inserted or removed

Let the mapping class groups of the standard components act with the twists along the rows of
tori for values on the twists about the curves of the handles.  An isomorphism of a component
which keeps the longitude of the first handle up to homotopy and reversal passes the cell which
inserts that handle and the cell which removes it, coming out as the value of an isomorphism of
the component with one handle fewer.

## Main results

* `BordismPresentation.StandardHandle.chainTwist_mem`: the generators of the stabiliser.
* `BordismPresentation.exists_passing_genus`: the passages, next to any standard surface.
-/

universe w v u₁

open CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff
open CategoryTheory.Bicategory.RibbonGen₁ (A one)
open Lyubashenko.MappingClass

noncomputable section

namespace BordismPresentation

open MappingClass

namespace StandardHandle

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (b : Aut (torus D))

/-- What moved by the twist of the tube and along the loop passes the handle with the tube as
belt passes the handle. -/
theorem mem_passing_genus (a : ℕ) {R : Subgroup (Aut (surface D a))}
    {x : Aut (surface D (a + 1))}
    (h : surfaceHom D (a + 1) (torusAt D (a + 1) 1 (b * rightTube D)) * x *
        (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (b * rightTube D)))⁻¹ ∈
      passing (tubeHandle D b a) R) : x ∈ passing (genus D a) R := by
  obtain ⟨f, hfR, hf⟩ := h
  refine ⟨f, hfR, ?_⟩
  rw [tubeHandle] at hf
  generalize surfaceHom D (a + 1) (torusAt D (a + 1) 1 (b * rightTube D)) = u at hf
  change _ = _ ≫ u.inv ≫ x.hom ≫ u.hom at hf
  have h₁ : u.hom ≫ u.inv = 𝟙 _ := u.hom_inv_id
  simpa [h₁, reassoc_of% h₁] using hf =≫ u.inv

/-- What moved back by the twist along the loop and of the tube passes the handle removed with
the tube as circle passes the handle removed. -/
theorem mem_passingBack_lower (a : ℕ) {R : Subgroup (Aut (surface D a))}
    {x : Aut (surface D (a + 1))}
    (h : (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D * b)))⁻¹ * x *
        surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D * b)) ∈
      passingBack (lowerTube D b a) R) : x ∈ passingBack (lower D a) R := by
  obtain ⟨f, hfR, hf⟩ := h
  refine ⟨f, hfR, ?_⟩
  rw [lowerTube] at hf
  generalize surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D * b)) = u at hf
  change (u.hom ≫ x.hom ≫ u.inv) ≫ _ = _ at hf
  have h₁ : u.inv ≫ u.hom = 𝟙 _ := u.inv_hom_id
  simpa [h₁, reassoc_of% h₁] using u.inv ≫= hf

/-- Let `R` hold the twists of Humphries' labels along a row of `a` tori.  A subgroup with the
twist of the first tube, that of the first joining tube and the automorphisms of the later tori
coming from `R` has the twists of Humphries' labels of the longer row but the second. -/
theorem chainTwist_mem (h : D.IsRibbon)
    (middle : Aut ((torus D ≫ torus D) ≫ torus D)) {a : ℕ} {R : Subgroup (Aut (surface D a))}
    (hR : 1 ≤ a → ∀ i ∈ Surface.humphriesIndices a,
      (torusRow D h b middle a).toHandleData.chainTwist i ∈ R)
    (he : 1 ≤ a → (torusRow D h b middle a).toHandleData.e 1 =
      (torusRow D h b middle a).toHandleData.d 1)
    (K : Subgroup (Aut (surface D (a + 1))))
    (hr : surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D)) ∈ K)
    (hj : 1 ≤ a → surfaceHom D (a + 1) (joinAt D (a + 1) 1 (joinTube D h)) ∈ K)
    (hB : ∀ z, surfaceHom D a z ∈ R →
      surfaceHom D (a + 1) (beforeHom (torus D) (tower D a) z) ∈ K) :
    (∀ i ∈ Surface.humphriesIndices (a + 1), i ≠ 2 →
      (torusRow D h b middle (a + 1)).toHandleData.chainTwist i ∈ K) ∧
      (3 ≤ a + 1 → (torusRow D h b middle (a + 1)).toHandleData.e 3 ∈ K) := by
  have hidx : ∀ {i}, 1 ≤ i → i ≤ 2 * a → i ∈ Surface.humphriesIndices a := fun {i} _ _ => by
    unfold Surface.humphriesIndices
    split <;> simp <;> omega
  refine ⟨fun i hi hi2 => ?_, fun h3 => ?_⟩
  · have hlt : i ≤ 2 * (a + 1) ∧ (i = 0 → 1 ≤ a) := by
      unfold Surface.humphriesIndices at hi
      split at hi <;> simp at hi <;> omega
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine hB (torusAt D a 1 (leftTube D)) ?_
      have ha := hlt.2 rfl
      have := hR ha 1 (hidx le_rfl (by omega))
      change (torusRow D h b middle a).toHandleData.d 1 ∈ R at this
      rwa [← he ha] at this
    rcases HandleData.label_cases hpos with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hr
    · rw [HandleData.chainTwist_even hk]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      refine hB (torusAt D a (m + 1) b) ?_
      have := hR (by omega) (2 * (m + 1)) (hidx (by omega) (by omega))
      rwa [HandleData.chainTwist_even (by omega)] at this
    · rw [HandleData.chainTwist_odd hk]
      rcases Nat.lt_or_ge 1 k with h2 | h2
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        refine hB (joinAt D a (m + 1) (joinTube D h)) ?_
        have := hR (by omega) (2 * (m + 1) + 1) (hidx (by omega) (by omega))
        rwa [HandleData.chainTwist_odd (by omega)] at this
      · obtain rfl : k = 1 := by omega
        exact hj (by omega)
  · refine hB (torusAt D a 2 (leftTube D)) ?_
    exact hR (by omega) 0 (by simp [Surface.humphriesIndices, show 2 ≤ a by omega])

end StandardHandle

open StandardHandle
open Generation
open BordismPresentation.Model
open BordismPresentation.Surgery (SameCircle)
open TwoBordism (Class)

/-- Squares next to a 1-cell, carried along equalities of 1-cells. -/
theorem whiskered_squares {B : Type*} [Bicategory B] {a b c : B} {X X' Y Y' : a ⟶ b}
    {C C' : b ⟶ c} (hX : X = X') (hY : Y = Y') (hC : C = C') {e : X ⟶ Y}
    {p : X' ≫ C' ⟶ Y' ≫ C'} (hp : HEq p (e ▷ C)) {e' : Y ⟶ X} {p' : Y' ≫ C' ⟶ X' ≫ C'}
    (hp' : HEq p' (e' ▷ C)) {y : Aut Y} {y' : Aut Y'} (hy : HEq y.hom y'.hom) :
    (∀ {f : Aut X} {f' : Aut X'}, HEq f.hom f'.hom → f.hom ≫ e = e ≫ y.hom →
        (f'.hom ▷ C') ≫ p = p ≫ (y'.hom ▷ C')) ∧
      ∀ {f : Aut X} {f' : Aut X'}, HEq f.hom f'.hom → y.hom ≫ e' = e' ≫ f.hom →
        (y'.hom ▷ C') ≫ p' = p' ≫ (f'.hom ▷ C') := by
  subst hX hY hC
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hp'
  obtain rfl : y = y' := Iso.ext (eq_of_heq hy)
  refine ⟨fun hf h => ?_, fun hf h => ?_⟩ <;>
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← eq_of_heq hf, h]

/-- An action on an object, moved along an equality of objects. -/
theorem exists_action_congr {C : Type*} [Category C] {G : Type*} [Monoid G] {X X' : C}
    (e : X = X') (ρ : G →* Aut X') :
    ∃ ρ' : G →* Aut X, ∀ z, HEq (ρ' z).hom (ρ z).hom ∧
      ∀ x : Aut X, HEq x.hom (ρ z).hom → ρ' z = x := by
  subst e
  exact ⟨ρ, fun z => ⟨HEq.rfl, fun x h => (Iso.ext (eq_of_heq h)).symm⟩⟩

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput}

open StandardAction (componentMod)
open StandardPiece (componentValue)

/-- **The stabiliser of the belt passes the handle.**  For actions of the mapping class groups of
the standard components which take twists about the curves of the handles to the twists along
the rows of tori, the value of every isomorphism of a component with `a + 1` handles which keeps
the first longitude up to homotopy and reversal passes the paragraphs which insert and remove
that handle next to any standard surface, coming out as the value of an isomorphism of the
component with `a` handles. -/
theorem exists_passing_genus (hI : I.IsCircleInput)
    {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    {ι : I.mul.carrier → ℂ}
    (V : ∀ g, ℕ → Set (componentValue
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g).carrier)
    (ρ : ∀ g, componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g →*
      Aut (φ.sentence (closedComponentSentence g)))
    (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
      (componentLongitude (I := I) ι g) (V g))
    (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data
          hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹))
    (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
      Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data
          hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹) →
      HEq (ρ g (QuotientGroup.mk (toMember q))).hom
        ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
          g).toHandleData.chainTwist i).hom)
    {a : ℕ}
    (x : CollarDiffeo (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
        (a + 1))
      (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (a + 1)))
    (γ : C(Circle, (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
      (a + 1)).carrier))
    (hγ : Topology.IsEmbedding γ)
    (hγr : Set.range γ = componentLongitude (I := I) ι (a + 1) 0)
    (hx : SameCircle ((x.toDiffeomorph.toHomeomorph : C(_, _)).comp γ) γ) (hs : List ℕ) :
    (∃ y, ((ρ a (QuotientGroup.mk (toMember y))).hom ▷ φ.sentence (closedStandard hs)) ≫
          φ.paragraph (StandardPiece.genusPara a hs) =
        φ.paragraph (StandardPiece.genusPara a hs) ≫
          ((ρ (a + 1) (QuotientGroup.mk (toMember x))).hom ▷ φ.sentence (closedStandard hs))) ∧
      ∃ y, ((ρ (a + 1) (QuotientGroup.mk (toMember x))).hom ▷ φ.sentence (closedStandard hs)) ≫
          φ.paragraph (StandardPiece.lowerPara a hs) =
        φ.paragraph (StandardPiece.lowerPara a hs) ≫
          ((ρ a (QuotientGroup.mk (toMember y))).hom ▷ φ.sentence (closedStandard hs)) := by
  have : IsEmpty ((modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).word .unit).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  have hM := (isAnomalyFree_dataOfModel φ).1
  have hb' : b.inv = dehnTwistAInv (dataOfModel φ) :=
    congrArg Iso.inv (Iso.ext hb : b = Position.loopTwist hM)
  have ha₁ := hT (a + 1) (Nat.le_add_left 1 a)
  -- the group of the values one handle lower
  obtain ⟨ρA, hρA⟩ : ∃ ρA : componentMod (modelOfData.{1, 1, 1, 0} I.data
        hI.isAnomalyFree_data) a →* Aut (surface (dataOfModel φ) a),
      ∀ z, HEq (ρA z).hom (ρ a z).hom ∧
        ∀ y : Aut (surface (dataOfModel φ) a), HEq y.hom (ρ a z).hom → ρA z = y :=
    exists_action_congr (sentence_closedComponent_model φ a) (ρ a)
  have hR : 1 ≤ a → ∀ i ∈ Surface.humphriesIndices a,
      (torusRow (dataOfModel φ) hM.1 b middle a).toHandleData.chainTwist i ∈ ρA.range :=
    fun ha i hi => by
      obtain ⟨q, hq⟩ := htwist a ha i hi
      exact ⟨_, (hρA _).2 _ (hval a ha i hi q hq).symm⟩
  -- the component as a surface over the plane
  have : ConnectedSpace (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} (a + 1))).carrier :=
    connectedSpace_closedComponentSentence hI (a + 1)
  have hH : Surface.IsHumphriesSystem (a + 1) (humphriesChain
      (componentMeridian (I := I) (collarWidth / 2) (a + 1))
      (componentLongitude (I := I) ι (a + 1)) (V (a + 1))) :=
    (hcurves (a + 1) (Nat.le_add_left 1 a)).isHumphriesSystem
      (exists_openPartialHomeomorph_complex _)
  have hS : Surface.IsOfType (componentValue (modelOfData.{1, 1, 1, 0} I.data
      hI.isAnomalyFree_data) (a + 1)).carrier (a + 1) 0 0 :=
    isOfType_closedComponentValue hI (a + 1)
  obtain ⟨X, _, _, _, _, Sg, Φ, hΦ⟩ := exists_closedOriented_model hS
  have : CompactSpace X := Φ.toHomeomorph.compactSpace
  obtain ⟨ρX, hρX'⟩ : ∃ ρX : Surface.Mod Sg.orientation (∅ : Set X) →*
      Aut (surface (dataOfModel φ) (a + 1)),
      ∀ z, HEq (ρX z).hom (ρ (a + 1) ((Surface.modCongr Φ hΦ).symm z)).hom ∧
        ∀ y : Aut (surface (dataOfModel φ) (a + 1)),
          HEq y.hom (ρ (a + 1) ((Surface.modCongr Φ hΦ).symm z)).hom → ρX z = y :=
    exists_action_congr (sentence_closedComponent_model φ (a + 1))
      ((ρ (a + 1)).comp (Surface.modCongr Φ hΦ).symm.toMonoidHom)
  have hρX : ∀ i ∈ Surface.humphriesIndices (a + 1), ∃ t,
      Surface.IsDehnTwist Sg.orientation ∅ (Φ '' humphriesChain
        (componentMeridian (I := I) (collarWidth / 2) (a + 1))
        (componentLongitude (I := I) ι (a + 1)) (V (a + 1)) i) t ∧
      ρX (if Action.twistSign then t else t⁻¹) =
        (torusRow (dataOfModel φ) hM.1 b middle (a + 1)).toHandleData.chainTwist i :=
    fun i hi => by
      obtain ⟨q, hq⟩ := htwist (a + 1) (Nat.le_add_left 1 a) i hi
      refine ⟨_, isDehnTwist_modCongr Φ hΦ hq, (hρX' _).2 _ ?_⟩
      convert (hval (a + 1) (Nat.le_add_left 1 a) i hi q hq).symm using 4
      cases Action.twistSign <;> simp
  -- the generators
  have hflip : (torusRow (dataOfModel φ) hM.1 b middle (a + 1)).toHandleData.b 1 *
      (torusRow (dataOfModel φ) hM.1 b middle (a + 1)).toHandleData.d 1 *
      (torusRow (dataOfModel φ) hM.1 b middle (a + 1)).toHandleData.d 1 *
      (torusRow (dataOfModel φ) hM.1 b middle (a + 1)).toHandleData.b 1 =
      surfaceHom (dataOfModel φ) (a + 1) (torusAt (dataOfModel φ) (a + 1) 1
        (b * rightTube (dataOfModel φ) * rightTube (dataOfModel φ) * b)) := by
    simp only [map_mul]
    rfl
  have hK := chainTwist_mem (dataOfModel φ) b hM.1 middle hR (fun ha => (hT a ha).e_one)
    (passing (tubeHandle (dataOfModel φ) b a) ρA.range)
    (rightTube_mem_passing (dataOfModel φ) b hM hb a _)
    (fun ha => by
      obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
      exact joinTube_mem_passing (dataOfModel φ) b hM hb n
        (hR ha 1 (by unfold Surface.humphriesIndices; split <;> (simp; try omega))))
    (beforeHom_mem_passing (dataOfModel φ) b a)
  have hK' := chainTwist_mem (dataOfModel φ) b hM.1 middle hR (fun ha => (hT a ha).e_one)
    (passingBack (lowerTube (dataOfModel φ) b a) ρA.range)
    (rightTube_mem_passingBack (dataOfModel φ) b hM hb a _)
    (fun ha => by
      obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
      exact joinTube_mem_passingBack (dataOfModel φ) b hM hb n
        (hR ha 1 (by unfold Surface.humphriesIndices; split <;> (simp; try omega))))
    (beforeHom_mem_passingBack (dataOfModel φ) b a)
  -- the circle
  let γX : C(Circle, X) := (⟨Φ, Φ.continuous⟩ : C(_, X)).comp γ
  let f := Surface.diffeoGroupCongr Φ hΦ (toMember x)
  have hfγ : (((f : X ≃ₜ X) : C(X, X))).comp γX = (⟨Φ, Φ.continuous⟩ : C(_, X)).comp
      ((x.toDiffeomorph.toHomeomorph : C(_, _)).comp γ) := ContinuousMap.ext fun z =>
    congrArg (fun y => Φ (x y)) (Φ.symm_apply_apply (γ z))
  have hfX : SameCircle (((f : X ≃ₜ X) : C(X, X)).comp γX) γX := by
    rw [hfγ]
    rcases hx with h | h
    · exact .inl ((ContinuousMap.Homotopic.refl _).comp h)
    · exact .inr ((ContinuousMap.Homotopic.refl _).comp h)
  have hγXr : Set.range γX = Φ '' componentLongitude (I := I) ι (a + 1) 0 := by
    rw [← hγr]
    exact Set.range_comp Φ γ
  have hγX : Topology.IsEmbedding γX := Φ.toHomeomorph.isEmbedding.comp hγ
  have h₁ := (Nonseparating.conj_mem_of_sameCircle Sg (Nat.le_add_left 1 a)
    (hH.image Φ.toHomeomorph) ha₁ ρX Action.twistSign hρX
    (passing (tubeHandle (dataOfModel φ) b a) ρA.range) hK.1
    (hflip ▸ flip_mem_passing (dataOfModel φ) b hM hb hb' a _) hK.2 hγX hγXr f hfX).1
  have h₂ := (Nonseparating.conj_mem_of_sameCircle Sg (Nat.le_add_left 1 a)
    (hH.image Φ.toHomeomorph) ha₁ ρX Action.twistSign hρX
    (passingBack (lowerTube (dataOfModel φ) b a) ρA.range) hK'.1
    (hflip ▸ flip_mem_passingBack (dataOfModel φ) b hM hb hb' a _) hK'.2 hγX hγXr f hfX).2
  have hy : HEq (ρX (QuotientGroup.mk f)).hom (ρ (a + 1) (QuotientGroup.mk (toMember x))).hom := by
    have e := (hρX' (QuotientGroup.mk f)).1
    rwa [← Surface.modCongr_mk Φ hΦ (toMember x), MulEquiv.symm_apply_apply] at e
  have e₁ : ρX (QuotientGroup.mk f) ∈ passing (genus (dataOfModel φ) a) ρA.range := by
    refine mem_passing_genus (dataOfModel φ) b a ?_
    simp only [map_mul]
    exact h₁
  have e₂ : ρX (QuotientGroup.mk f) ∈ passingBack (lower (dataOfModel φ) a) ρA.range := by
    refine mem_passingBack_lower (dataOfModel φ) b a ?_
    simp only [map_mul]
    exact h₂
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := e₁
  obtain ⟨_, ⟨z', rfl⟩, hz'⟩ := e₂
  obtain ⟨y, rfl⟩ : ∃ y, QuotientGroup.mk (toMember y) = z :=
    let ⟨f, hf⟩ := QuotientGroup.mk_surjective z; ⟨ofMember f, by rw [toMember_ofMember, hf]⟩
  obtain ⟨y', rfl⟩ : ∃ y, QuotientGroup.mk (toMember y) = z' :=
    let ⟨f, hf⟩ := QuotientGroup.mk_surjective z'; ⟨ofMember f, by rw [toMember_ofMember, hf]⟩
  -- next to the other components
  have hC : closed (dataOfModel φ) hs = φ.sentence (closedStandard hs) := by
    induction hs with
    | nil => rfl
    | cons n hs ih =>
      show surface _ n ≫ closed _ hs = _
      rw [sentence_closedComponent_model φ n, ih]
      rfl
  obtain ⟨hg, hl⟩ := StandardPiece.dataValue_genusPara_heq (dataOfModel φ) a hs
  have key := whiskered_squares (sentence_closedComponent_model φ a)
    (sentence_closedComponent_model φ (a + 1)) hC
    ((paragraph_heq_dataValue φ _).trans hg) ((paragraph_heq_dataValue φ _).trans hl) hy
  exact ⟨⟨y, key.1 (hρA _).1 hz⟩, ⟨y', key.2 (hρA _).1 hz'⟩⟩

end BordismPresentation
