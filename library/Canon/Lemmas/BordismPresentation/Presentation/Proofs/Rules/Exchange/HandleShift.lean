/-
The diffeomorphisms which shift and turn the circles of handles.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistRelations
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.GenusPair
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Loops
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Squares
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.JoinStabiliser
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardParallel

/-!
# The circles of handles shifted and turned

By the braid relation products of the twists about curves which cross once carry one curve to
the other, whichever the handedness of the twists.  So the value of the word of twists by which
places of handles differ belongs to a diffeomorphism carrying the longitude of a handle to that
of the next, and the twist of the loop after that of the right tube carries the longitude to the
level of the second leg.  Every curve disjoint from those of the twists stays.

## Main definitions

* `BordismPresentation.CrossingPair.planeClass`: the class of a curve on the closed surface.

## Main results

* `BordismPresentation.StandardPiece.exists_shiftLongitude`: the next handle.
* `BordismPresentation.StandardPiece.exists_turnLongitude`: the level of the second leg.
-/

open scoped Manifold ContDiff
open Set Topology CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation

namespace CrossingPair

open Surface
open BordismPresentation.Generation (toSurface surfaceEquiv homeoClass closedOriented
  isLeftDehnTwist_homeoClass commute_of_isDehnTwist isotopic_image_of_homeoClass)
open BordismPresentation.Surgery (SameCircle)

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S : BordismB M N} {g : ℕ} {a b c d e : Set S.carrier} {s : Bool}
  {t u r p : Mod S.orientation (∅ : Set S.carrier)}

/-- The class of a curve of a bordism without ends on its closed surface. -/
def planeClass (hc : IsSimpleClosedCurve c) : CurveClass (toSurface S).carrier :=
  CurveClass.mk (surfaceEquiv S '' c) (hc.image (surfaceEquiv S).toHomeomorph.isEmbedding)

/-- A twist, or its inverse, fixes the class of a curve disjoint from its own. -/
theorem smul_planeClass_of_disjoint (hS : IsOfType S.carrier g 0 0)
    (ht : IsDehnTwist S.orientation ∅ c (if s then t else t⁻¹)) (he : IsSimpleClosedCurve e)
    (hce : Disjoint c e) : homeoClass S t • planeClass he = planeClass he := by
  have h := (isLeftDehnTwist_homeoClass ht).smul_mk_of_disjoint (Sg := closedOriented hS)
    (he.image (surfaceEquiv S).toHomeomorph.isEmbedding)
    ((disjoint_image_iff (surfaceEquiv S).injective).2 hce)
  cases s
  · rw [if_neg Bool.false_ne_true, inv_inv] at h
    exact h
  · rw [if_pos rfl, map_inv] at h
    exact (inv_smul_eq_iff.1 h).symm

/-- **The twists of one handedness about two curves crossing once carry the first to the
second.** -/
theorem smul_smul_planeClass (hS : IsOfType S.carrier g 0 0)
    (ht : IsDehnTwist S.orientation ∅ c (if s then t else t⁻¹))
    (hu : IsDehnTwist S.orientation ∅ d (if s then u else u⁻¹)) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) :
    homeoClass S t • homeoClass S u • planeClass hc = planeClass hd := by
  have hc' := hc.image (surfaceEquiv S).toHomeomorph.isEmbedding
  have hd' := hd.image (surfaceEquiv S).toHomeomorph.isEmbedding
  have hφ := isLeftDehnTwist_homeoClass ht
  have hψ := isLeftDehnTwist_homeoClass hu
  have hx : CrossOnce (surfaceEquiv S '' c) (surfaceEquiv S '' d) :=
    (crossOnce_image_homeomorph (surfaceEquiv S).toHomeomorph).2 h
  cases s
  · rw [if_neg Bool.false_ne_true, inv_inv] at hφ hψ
    exact hφ.mul_smul_mk_of_crossOnce (Sg := closedOriented hS) hψ hc' hd' hx
  · rw [if_pos rfl, map_inv] at hφ hψ
    have k := hψ.mul_smul_mk_of_crossOnce (Sg := closedOriented hS) hφ hd' hc' hx.symm
    exact (inv_smul_eq_iff.1 (inv_smul_eq_iff.1 k)).symm

/-- **The shift**: four twists about three curves in a row carry the first to the third. -/
theorem shift_smul_planeClass (hS : IsOfType S.carrier g 0 0)
    (ht : IsDehnTwist S.orientation ∅ a (if s then t else t⁻¹))
    (hu : IsDehnTwist S.orientation ∅ b (if s then u else u⁻¹))
    (hr : IsDehnTwist S.orientation ∅ c (if s then r else r⁻¹)) (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (hc : IsSimpleClosedCurve c) (hab : CrossOnce a b)
    (hbc : CrossOnce b c) :
    homeoClass S (u⁻¹ * r⁻¹ * t * u) • planeClass ha = planeClass hc := by
  simp only [map_mul, map_inv, mul_smul]
  rw [smul_smul_planeClass hS ht hu ha hb hab, inv_smul_eq_iff, inv_smul_eq_iff]
  -- the curve in the middle is the twist of the third
  have k := smul_smul_planeClass hS hr hu hc hb hbc.symm
  exact k.symm

/-- The shift fixes the curves away from it. -/
theorem shift_smul_planeClass_of_disjoint (hS : IsOfType S.carrier g 0 0)
    (ht : IsDehnTwist S.orientation ∅ a (if s then t else t⁻¹))
    (hu : IsDehnTwist S.orientation ∅ b (if s then u else u⁻¹))
    (hr : IsDehnTwist S.orientation ∅ c (if s then r else r⁻¹)) (he : IsSimpleClosedCurve e)
    (hae : Disjoint a e) (hbe : Disjoint b e) (hce : Disjoint c e) :
    homeoClass S (u⁻¹ * r⁻¹ * t * u) • planeClass he = planeClass he := by
  have k₁ := smul_planeClass_of_disjoint hS ht he hae
  have k₂ := smul_planeClass_of_disjoint hS hu he hbe
  have k₃ := smul_planeClass_of_disjoint hS hr he hce
  simp only [map_mul, map_inv, mul_smul]
  rw [k₂, k₁, inv_smul_eq_iff.2 k₃.symm, inv_smul_eq_iff.2 k₂.symm]

/-- A class which carries one curve to another carries the loop of the one to that of the
other. -/
theorem sameCircle_comp_of_smul {q : CollarDiffeo S S} {γ δ : C(Circle, S.carrier)}
    (hγ : IsEmbedding γ) (hδ : IsEmbedding δ) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (hγc : range γ = c) (hδd : range δ = d)
    (h : homeoClass S (QuotientGroup.mk (toMember q)) • planeClass hc = planeClass hd) :
    SameCircle ((q.toDiffeomorph.toHomeomorph : C(S.carrier, S.carrier)).comp γ) δ := by
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (homeoClass S (QuotientGroup.mk (toMember q)))
  rw [← hf, planeClass, planeClass, CurveClass.mk_smul_mk, CurveClass.mk_eq_mk_iff] at h
  refine sameCircle_of_isotopic (q.toDiffeomorph.toHomeomorph.isEmbedding.comp hγ) hδ ?_
  rw [ContinuousMap.coe_comp, range_comp, hγc, hδd]
  exact isotopic_image_of_homeoClass hf.symm h

end CrossingPair

namespace StandardPiece

open Generation MappingClass Surgery CrossingPair
open BordismPresentation.Model
open Lyubashenko.MappingClass
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput} (hI : I.IsCircleInput)
  {b : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
  (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
    (componentLongitude (I := I) ι g) (V g))
  (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹))
  (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹) →
    HEq (ρ g (QuotientGroup.mk (toMember q))).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom)
  (σ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (surface (dataOfModel φ) g))
  (hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom)

/-- Homomorphisms which agree on two elements agree on their product. -/
theorem map_product {G K L : Type*} [Group G] [Group K] [Group L] {f : G →* L} {k : K →* L}
    {x y : G} {x' y' : K} (hx : f x = k x') (hy : f y = k y') :
    f (x * y) = k (x' * y') := by
  rw [map_mul, map_mul, hx, hy]

/-- Homomorphisms which agree on two elements agree on the inverse of one. -/
theorem map_inverse {G K L : Type*} [Group G] [Group K] [Group L] {f : G →* L} {k : K →* L}
    {x : G} {x' : K} (hx : f x = k x') : f x⁻¹ = k x'⁻¹ := by
  rw [map_inv, map_inv, hx]

include hσ in
/-- A mapping class of the first component is one of a diffeomorphism of the standard surface
whose value is that of the class beside the rest. -/
theorem exists_firstDiffeo {g : ℕ} (z : componentMod (builtModel hI.isAnomalyFree_data) g)
    {x : Aut (surface (dataOfModel φ) g)} (hzx : σ g z = x) (hs : List ℕ) :
    ∃ q : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) g)
        (componentValue (builtModel hI.isAnomalyFree_data) g),
      QuotientGroup.mk (toMember q) = z ∧
      mapValue H (A := g :: hs) (B := g :: hs)
          (surfaceDiffeo (glueDiffeo q (CollarDiffeo.refl (closedValue _ hs))))
          (preserves_surfaceDiffeo _) =
        ofClosed φ (hs := g :: hs) (hs' := g :: hs) (x.hom ▷ closed (dataOfModel φ) hs) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨ofMember f, by rw [toMember_ofMember], ?_⟩
  rw [mapValue_glue H (ofMember f) (CollarDiffeo.refl _) (collarDiffeo_surfaceDiffeo _),
    mapValue_surfaceDiffeo_refl, Bicategory.whiskerLeft_id, Category.comp_id, toMember_ofMember]
  refine eq_ofClosed_of_heq (hs := g :: hs) (hs' := g :: hs) ?_
  have key : ∀ {X X' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {y : X ⟶ X} {y' : X' ⟶ X'}, X = X' → C = C' → HEq y y' → HEq (y ▷ C) (y' ▷ C') := by
    rintro _ _ _ _ _ _ rfl rfl h
    rw [eq_of_heq h]
  exact key (sentence_closedComponent_model φ g).symm (sentence_closedStandard_model φ hs)
    ((hσ g _).symm.trans (heq_of_eq (congrArg Iso.hom hzx)))

include htwist hval hσ in
/-- The twists of the chain, as values. -/
theorem exists_chainTwist {g i : ℕ} (hg : 1 ≤ g) (hi : i ∈ Surface.humphriesIndices g) :
    ∃ t : componentMod (builtModel hI.isAnomalyFree_data) g,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) (V g) i) (if Action.twistSign then t else t⁻¹) ∧
      σ g t = (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i := by
  obtain ⟨q, hq⟩ := htwist g hg i hi
  exact ⟨_, hq, Iso.ext (eq_of_heq ((hσ g _).trans (hval g hg i hi q hq)))⟩

include H hσ in
/-- A twist which is the class of a paragraph, as a value. -/
theorem exists_paragraphTwist {g : ℕ} {x : Aut (surface (dataOfModel φ) g)}
    (hx : x ∈ (σ g).range)
    {P : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedComponentSentence g)
      (closedComponentSentence g)}
    (hv : HEq (dataValue (dataOfModel φ) P) x.hom)
    {c : Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier} {q}
    (hq : (builtModel hI.isAnomalyFree_data).paragraph P = TwoBordism.Class.ofDiffeo q)
    (hqt : Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      c (QuotientGroup.mk (toMember (if Action.twistSign then q else q.symm)))) :
    ∃ t : componentMod (builtModel hI.isAnomalyFree_data) g,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        c (if Action.twistSign then t else t⁻¹) ∧ σ g t = x := by
  obtain ⟨z₀, rfl⟩ := hx
  refine ⟨QuotientGroup.mk (toMember q), by rwa [mk_toMember_ite] at hqt, ?_⟩
  have hu : φ.paragraph P = (ρ g z₀).hom :=
    eq_of_heq ((paragraph_heq_dataValue φ P).trans (hv.trans (hσ g z₀)))
  have h := eq_of_isLift_of_mem_range (fun p p' => H.le p p') (H.surjective _) (H.isOfType g)
    (H.isLift g) ⟨z₀, rfl⟩ (q := q) (isLift_of_paragraph (fun p p' => H.le p p') hu hq)
  exact Iso.ext (eq_of_heq ((hσ g _).trans
    ((heq_of_eq (congrArg Iso.hom h)).trans (hσ g z₀).symm)))

include htwist hval hσ in
/-- The twists of the chain are values. -/
theorem chainTwist_mem {g : ℕ} (hg : 1 ≤ g) {i : ℕ} (hi : i ∈ Surface.humphriesIndices g) :
    (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i ∈ (σ g).range :=
  let ⟨t, _, ht⟩ := exists_chainTwist hI V htwist hval σ hσ hg hi
  ⟨t, ht⟩

include H hT htwist hval hσ in
/-- **The twists of one handle**: of the loop, of the left tube and of the right one. -/
theorem exists_handleTwists {g i : ℕ} (hi : i < g) :
    ∃ tb tl tr : componentMod (builtModel hI.isAnomalyFree_data) g,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (componentLongitude (I := I) ι g i) (if Action.twistSign then tb else tb⁻¹) ∧
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (componentMeridian (I := I) (collarWidth / 2) g i)
        (if Action.twistSign then tl else tl⁻¹) ∧
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (componentHandle I g ⟨i, hi⟩ '' Separating.rightLevel I.mul (collarWidth / 2))
        (if Action.twistSign then tr else tr⁻¹) ∧
      σ g tb = surfaceHom (dataOfModel φ) g (torusAt (dataOfModel φ) g (i + 1) b) ∧
      σ g tl = surfaceHom (dataOfModel φ) g
        (torusAt (dataOfModel φ) g (i + 1) (leftTube (dataOfModel φ))) ∧
      σ g tr = surfaceHom (dataOfModel φ) g
        (torusAt (dataOfModel φ) g (i + 1) (rightTube (dataOfModel φ))) := by
  have hg : 1 ≤ g := Nat.one_le_of_lt hi
  obtain ⟨-, hl, hr, -⟩ := mem_range_row (hT g hg)
    (fun n hn => chainTwist_mem hI V htwist hval σ hσ hg hn) (Nat.le_add_left 1 i) hi
  obtain ⟨tb, htb, etb⟩ := exists_chainTwist hI V htwist hval σ hσ hg
    (label_mem (i := 2 * i + 2) (by omega) (by omega))
  obtain ⟨q, hq, hqt⟩ := Action.exists_isDehnTwist_leftTubePara hI hi
  obtain ⟨tl, htl, etl⟩ := exists_paragraphTwist hI H σ hσ hl (dataValue_surfacePara_heq _
    (dataValue_torusAtPara_heq _ (dataValue_tubes (dataOfModel φ)).1 _ _)) hq hqt
  obtain ⟨q', hq', hqt'⟩ := Action.exists_isDehnTwist_rightTubePara hI hi
  obtain ⟨tr, htr, etr⟩ := exists_paragraphTwist hI H σ hσ hr (dataValue_surfacePara_heq _
    (dataValue_torusAtPara_heq _ (dataValue_tubes (dataOfModel φ)).2 _ _)) hq' hqt'
  refine ⟨tb, tl, tr, ?_, htl, htr, ?_, etl, etr⟩
  · convert htb using 1
    simp [humphriesChain]
  · rw [etb, show 2 * i + 2 = 2 * (i + 1) from rfl,
      HandleData.chainTwist_even (Nat.le_add_left 1 i)]
    rfl

omit hσ in
/-- A loop carried by an isomorphism of the first component, on the standard surface. -/
theorem sameCircle_comp_inHead {g : ℕ} (hs : List ℕ)
    {q : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) g)
      (componentValue (builtModel hI.isAnomalyFree_data) g)}
    {γ δ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)}
    (h : SameCircle ((q.toDiffeomorph.toHomeomorph :
      C((componentValue (builtModel hI.isAnomalyFree_data) g).carrier,
        (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)).comp γ) δ) :
    SameCircle (((surfaceDiffeo (glueDiffeo q (CollarDiffeo.refl
        (closedValue (builtModel hI.isAnomalyFree_data) hs)))).toHomeomorph :
      C((toSurface (glue (componentValue (builtModel hI.isAnomalyFree_data) g)
          (closedValue (builtModel hI.isAnomalyFree_data) hs))).carrier,
        (toSurface (glue (componentValue (builtModel hI.isAnomalyFree_data) g)
          (closedValue (builtModel hI.isAnomalyFree_data) hs))).carrier)).comp
          (inHead hI.isAnomalyFree_data hs γ)) (inHead hI.isAnomalyFree_data hs δ) :=
  Eq.subst (motive := fun z => SameCircle z _) (comp_inFirst q _ γ).symm (h.map _)

include H hT hcurves htwist hval in
/-- **The shift to the next handle**: a diffeomorphism with the value of the word of twists by
which neighbouring places differ carries the longitude of a handle to that of the next. -/
theorem exists_shiftLongitude {g i : ℕ} (hi : i + 1 < g) (hs : List ℕ) :
    ∃ (f : (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).carrier)
      (hf : (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).orientation f),
      mapValue H f hf = ofClosed φ (hs := g :: hs) (hs' := g :: hs)
        ((surfaceHom (dataOfModel φ) g
          ((joinAt (dataOfModel φ) g (i + 1)
              (joinTube (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1))⁻¹ *
            (torusAt (dataOfModel φ) g (i + 2) b)⁻¹ * torusAt (dataOfModel φ) g (i + 1) b *
            joinAt (dataOfModel φ) g (i + 1)
              (joinTube (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1))).hom ▷
          closed (dataOfModel φ) hs) ∧
      (∀ γ δ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier),
        IsEmbedding γ → IsEmbedding δ → range γ = componentLongitude (I := I) ι g i →
        range δ = componentLongitude (I := I) ι g (i + 1) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp (inHead hI.isAnomalyFree_data hs γ))
          (inHead hI.isAnomalyFree_data hs δ)) ∧
      ∀ γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier),
        IsEmbedding γ → Disjoint (componentLongitude (I := I) ι g i) (range γ) →
        Disjoint (V g i) (range γ) →
        Disjoint (componentLongitude (I := I) ι g (i + 1)) (range γ) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp (inHead hI.isAnomalyFree_data hs γ))
          (inHead hI.isAnomalyFree_data hs γ) := by
  choose σ hσ' using fun g => exists_action_congr (sentence_closedComponent_model φ g) (ρ g)
  have hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom := fun g z => (hσ' g z).1
  have hg : 1 ≤ g := by omega
  have hS : Surface.IsOfType (componentValue (builtModel hI.isAnomalyFree_data) g).carrier g 0 0 :=
    H.isOfType g
  obtain ⟨tb, -, -, hb, -, -, eb, -, -⟩ :=
    exists_handleTwists hI V H hT htwist hval σ hσ (i := i) (by omega : i < g)
  obtain ⟨tb', -, -, hb', -, -, eb', -, -⟩ :=
    exists_handleTwists hI V H hT htwist hval σ hσ hi
  obtain ⟨tv, hv, ev⟩ := exists_chainTwist hI V htwist hval σ hσ hg
    (label_mem (i := 2 * i + 3) (by omega) (by omega))
  replace hv : Surface.IsDehnTwist
      (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅ (V g i)
      (if Action.twistSign then tv else tv⁻¹) := by
    convert hv using 1
    simp [humphriesChain, show (2 * i + 1) / 2 = i by omega, parity_simps]
  rw [show 2 * i + 3 = 2 * (i + 1) + 1 from rfl,
    HandleData.chainTwist_odd (Nat.le_add_left 1 i)] at ev
  obtain ⟨q, hq, hm⟩ := exists_firstDiffeo hI H σ hσ (tv⁻¹ * tb'⁻¹ * tb * tv)
    (x := surfaceHom (dataOfModel φ) g ((joinAt (dataOfModel φ) g (i + 1)
        (joinTube (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1))⁻¹ *
      (torusAt (dataOfModel φ) g (i + 2) b)⁻¹ * torusAt (dataOfModel φ) g (i + 1) b *
      joinAt (dataOfModel φ) g (i + 1)
        (joinTube (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1)))
      (map_product (map_product (map_product (map_inverse ev) (map_inverse eb')) eb) ev) hs
  have hC := hcurves g hg
  refine ⟨_, _, hm, fun γ δ hγ hδ hγc hδd => sameCircle_comp_inHead hI hs ?_,
    fun γ hγ h₁ h₂ h₃ => sameCircle_comp_inHead hI hs ?_⟩
  · refine sameCircle_comp_of_smul hγ hδ (hC.isSimpleClosedCurve_b i (by omega))
      (hC.isSimpleClosedCurve_b (i + 1) hi) hγc hδd ?_
    rw [hq]
    exact shift_smul_planeClass hS hb hv hb' _ (hC.isSimpleClosedCurve_v i hi) _
      (hC.crossOnce_bv i hi) (hC.crossOnce_vb i hi)
  · refine sameCircle_comp_of_smul hγ hγ (Nonseparating.isSimpleClosedCurve_range hγ)
      (Nonseparating.isSimpleClosedCurve_range hγ) rfl rfl ?_
    rw [hq]
    exact shift_smul_planeClass_of_disjoint hS hb hv hb' _ h₁ h₂ h₃

include hι in
/-- The level of the second leg of a handle is a simple closed curve crossing the longitude
once. -/
theorem rightLevel_curves {g : ℕ} (i : Fin g) :
    Surface.IsSimpleClosedCurve
        (componentHandle I g i '' Separating.rightLevel I.mul (collarWidth / 2)) ∧
      Surface.CrossOnce (componentHandle I g i '' Separating.rightLevel I.mul (collarWidth / 2))
        (componentLongitude (I := I) ι g i) ∧
      Disjoint (componentMeridian (I := I) (collarWidth / 2) g i)
        (componentHandle I g i '' Separating.rightLevel I.mul (collarWidth / 2)) := by
  have hE : Function.Injective (componentHandle I g i) :=
    (isInteriorPiece_componentHandle g i).injective
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨γ, hγ, hr⟩ := (Separating.isSimpleClosedCurve_rightLevel
      (W := (I.mul : BordismB (circle.sum circle) circle)) (t := collarWidth / 2))
    exact ⟨componentHandle I g i ∘ γ, ((isInteriorPiece_componentHandle g i).continuous.comp
      hγ.continuous).isClosedEmbedding (hE.comp hγ.injective) |>.isEmbedding,
      (range_comp _ _).trans (congrArg (componentHandle I g i '' ·) hr)⟩
  · rw [Separating.componentLongitude_eq]
    exact (isInteriorPiece_componentHandle g i).crossOnce
      (Separating.crossOnce_rightLevel hι (half_pos collarWidth_mem.1))
      (fun w hw => Separating.isInteriorPoint_rightLevel w hw.1) (hE.preimage_image _)
      (hE.preimage_image _) (inter_subset_left.trans (image_subset_range _ _))
  · rw [Separating.componentMeridian_eq]
    exact disjoint_image_of_injective hE Separating.disjoint_handleMeridian_rightLevel

include hι H hT hcurves htwist hval in
/-- **The longitude turned**: a diffeomorphism with the value of the twist of the loop after that
of the right tube carries the longitude of the handle to the level of the second leg. -/
theorem exists_turnLongitude {g : ℕ} (i : Fin g) (hs : List ℕ) :
    ∃ (f : (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).carrier)
      (hf : (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).orientation f),
      mapValue H f hf = ofClosed φ (hs := g :: hs) (hs' := g :: hs)
        ((surfaceHom (dataOfModel φ) g (torusAt (dataOfModel φ) g ((i : ℕ) + 1)
          (b * rightTube (dataOfModel φ)))).hom ▷ closed (dataOfModel φ) hs) ∧
      (∀ γ δ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier),
        IsEmbedding γ → IsEmbedding δ → range γ = componentLongitude (I := I) ι g i →
        range δ = componentHandle I g i '' Separating.rightLevel I.mul (collarWidth / 2) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp (inHead hI.isAnomalyFree_data hs γ))
          (inHead hI.isAnomalyFree_data hs δ)) ∧
      ∀ γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier),
        IsEmbedding γ → Disjoint (componentLongitude (I := I) ι g i) (range γ) →
        Disjoint (componentHandle I g i '' Separating.rightLevel I.mul (collarWidth / 2))
          (range γ) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp (inHead hI.isAnomalyFree_data hs γ))
          (inHead hI.isAnomalyFree_data hs γ) := by
  choose σ hσ' using fun g => exists_action_congr (sentence_closedComponent_model φ g) (ρ g)
  have hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom := fun g z => (hσ' g z).1
  have hS : Surface.IsOfType (componentValue (builtModel hI.isAnomalyFree_data) g).carrier g 0 0 :=
    H.isOfType g
  obtain ⟨tb, -, tr, hb, -, hr, eb, -, er⟩ :=
    exists_handleTwists hI V H hT htwist hval σ hσ i.2
  obtain ⟨q, hq, hm⟩ := exists_firstDiffeo hI H σ hσ (tb * tr)
    (x := surfaceHom (dataOfModel φ) g (torusAt (dataOfModel φ) g ((i : ℕ) + 1)
      (b * rightTube (dataOfModel φ)))) ((map_product eb er).trans
      (congrArg (surfaceHom (dataOfModel φ) g) (map_mul _ _ _).symm)) hs
  obtain ⟨hrc, hrx, -⟩ := rightLevel_curves hι i
  refine ⟨_, _, hm, fun γ δ hγ hδ hγc hδd => sameCircle_comp_inHead hI hs ?_,
    fun γ hγ h₁ h₂ => sameCircle_comp_inHead hI hs ?_⟩
  · refine sameCircle_comp_of_smul hγ hδ
      ((hcurves g (Nat.one_le_of_lt i.2)).isSimpleClosedCurve_b i i.2) hrc hγc hδd ?_
    rw [hq, map_mul, mul_smul]
    exact smul_smul_planeClass hS hb hr _ hrc hrx.symm
  · refine sameCircle_comp_of_smul hγ hγ (Nonseparating.isSimpleClosedCurve_range hγ)
      (Nonseparating.isSimpleClosedCurve_range hγ) rfl rfl ?_
    rw [hq, map_mul, mul_smul]
    exact (congrArg (homeoClass _ tb • ·) (smul_planeClass_of_disjoint hS hr _ h₂)).trans
      (smul_planeClass_of_disjoint hS hb _ h₁)

end StandardPiece

end BordismPresentation
