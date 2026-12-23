/-
A handle inserted and removed, with a twist between which makes the circles cross once.
-/
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Genus
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions
import Canon.Surface.Wajnryb.Proofs.Stabiliser.ClassMoves
import Canon.Surface.Wajnryb.Proofs.Twists.Generation

/-!
# The standard pair of indices one and two

On the component of a handle the twist of the meridian, or its inverse, carries some circle which
crosses the longitude once to the longitude, up to homotopy and reversal: by the braid relation it
is the image of the meridian under the twist of the longitude or under its inverse.  The value of
that twist is the twist of the tube of the first torus, and with it between them the cells which
insert and remove the handle compose to the identity.

## Main results

* `BordismPresentation.CrossingPair.exists_crossOnce_image`: the curve.
* `BordismPresentation.StandardPiece.exists_genus_lower_pair`: the pair.
-/

open scoped Manifold ContDiff
open Set Topology CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation

namespace CrossingPair

open Surface
open BordismPresentation.Surgery (SameCircle sameCircle_of_range_eq)

/-- An isotopy of homeomorphisms carries an embedded circle onto a curve as the same circle. -/
theorem sameCircle_of_isotopic {X : Type*} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (h : IsotopicWithCompactSupport (range γ) (range δ)) : SameCircle γ δ := by
  obtain ⟨k, hk, h0, -, h1⟩ := h
  refine SameCircle.trans (.inl ⟨{
    toFun := fun p => k p.1 (γ p.2)
    continuous_toFun := hk.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
    map_zero_left := fun u => by simp [h0]
    map_one_left := fun u => rfl }⟩)
    (sameCircle_of_range_eq (γ := ((k 1 : X ≃ₜ X) : C(X, X)).comp γ)
      ((k 1).isEmbedding.comp hγ) hδ ?_)
  exact (range_comp (k 1) γ).trans h1

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- **A twist carries a curve crossing the other once to the other.**  If a diffeomorphism lies in
the class of the twist about `c`, or in that of its inverse, and `c` crosses `d` once, it carries
some curve crossing `d` once to a curve isotopic to `d`. -/
theorem exists_crossOnce_image (Sg : ClosedOriented S g) {c d : Set S}
    (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d) (h : CrossOnce c d)
    {t u : Mod Sg.orientation (∅ : Set S)} (ht : IsDehnTwist Sg.orientation ∅ c t)
    (hu : IsDehnTwist Sg.orientation ∅ d u) {f : diffeoGroup Sg.orientation (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Mod Sg.orientation (∅ : Set S)) = t ∨
      (QuotientGroup.mk f : Mod Sg.orientation (∅ : Set S)) = t⁻¹) :
    ∃ e, IsSimpleClosedCurve e ∧ CrossOnce d e ∧
      IsotopicWithCompactSupport ((f : S ≃ₜ S) '' e) d := by
  have hφ := ht.isLeftDehnTwist
  have hψ := hu.isLeftDehnTwist
  obtain ⟨F, hF, hFd⟩ := hψ.exists_rep_image_eq_self
  -- the curves with their classes
  suffices key : ∀ G : homeoGroup Sg.orientation (∅ : Set S), (G : S ≃ₜ S) '' d = d →
      toHomeoMod Sg.orientation (QuotientGroup.mk f) •
          (QuotientGroup.mk G : HomeoMod Sg.orientation (∅ : Set S)) • CurveClass.mk c hc =
        CurveClass.mk d hd →
      ∃ e, IsSimpleClosedCurve e ∧ CrossOnce d e ∧
        IsotopicWithCompactSupport ((f : S ≃ₜ S) '' e) d by
    rcases hf with hf | hf
    · refine key F⁻¹ ?_ ?_
      · conv_lhs => rw [← hFd, ← image_comp]
        exact (image_congr fun x _ => (F : S ≃ₜ S).symm_apply_apply x).trans (image_id d)
      · rw [hf, QuotientGroup.mk_inv, hF, ← inv_inv (toHomeoMod Sg.orientation t), ← map_inv,
          inv_smul_eq_iff, inv_smul_eq_iff]
        exact (hψ.mul_smul_mk_of_crossOnce hφ hd hc h.symm).symm
    · refine key F hFd ?_
      rw [hf, hF]
      exact hφ.mul_smul_mk_of_crossOnce hψ hc hd h
  intro G hGd e
  refine ⟨(G : S ≃ₜ S) '' c, hc.image (G : S ≃ₜ S).isEmbedding, ?_, ?_⟩
  · conv_lhs => rw [← hGd]
    exact h.symm.image (G : S ≃ₜ S).isOpenEmbedding
  · rw [CurveClass.mk_smul_mk, toHomeoMod_mk, CurveClass.mk_smul_mk] at e
    exact CurveClass.mk_eq_mk_iff.1 e

/-- **A twist carries a curve crossing the longitude once to the longitude.**  On a closed
connected bordism, an isomorphism in the class of the twist about `c`, or in that of its inverse,
carries a circle crossing `d` once to the parametrised `d`, up to homotopy and reversal, if `c`
crosses `d` once. -/
theorem exists_sameCircle_comp {M N : BordismB.ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {T : BordismB M N} {g : ℕ} (hT : Surface.IsOfType T.carrier g 0 0)
    {c d : Set T.carrier} (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d)
    (h : CrossOnce c d) {t u : Mod T.orientation (∅ : Set T.carrier)}
    (ht : IsDehnTwist T.orientation ∅ c t) (hu : IsDehnTwist T.orientation ∅ d u)
    {q : BordismB.CollarDiffeo T T} (hq : (QuotientGroup.mk (toMember q) :
      Mod T.orientation (∅ : Set T.carrier)) = t ∨
      (QuotientGroup.mk (toMember q) : Mod T.orientation (∅ : Set T.carrier)) = t⁻¹)
    {γ : C(Circle, T.carrier)} (hγ : IsEmbedding γ) (hγd : range γ = d) :
    ∃ δ : C(Circle, T.carrier), IsEmbedding δ ∧ CrossOnce (range γ) (range δ) ∧
      SameCircle ((q.toDiffeomorph.toHomeomorph : C(T.carrier, T.carrier)).comp δ) γ := by
  obtain ⟨X, _, _, _, _, Sg, Φ, hΦ⟩ := exists_closedOriented_model hT
  have : CompactSpace X := Sg.isOfType.compactSpace
  obtain ⟨e, ⟨r, hr, rfl⟩, hcross, hiso⟩ := exists_crossOnce_image Sg
    (hc.image Φ.toHomeomorph.isEmbedding) (hd.image Φ.toHomeomorph.isEmbedding)
    (h.image Φ.toHomeomorph.isOpenEmbedding) (isDehnTwist_modCongr Φ hΦ ht)
    (isDehnTwist_modCongr Φ hΦ hu) (f := diffeoGroupCongr Φ hΦ (toMember q)) (by
      rw [← modCongr_mk Φ hΦ (toMember q)]
      rcases hq with hq | hq
      · exact .inl (by rw [hq])
      · exact .inr (by rw [hq, map_inv]))
  have hback : ∀ A : Set T.carrier, Φ.symm.toHomeomorph '' (Φ.toHomeomorph '' A) = A := fun A => by
    rw [← image_comp]
    exact (image_congr fun x _ => Φ.symm_apply_apply x).trans (image_id A)
  refine ⟨(Φ.symm.toHomeomorph : C(X, T.carrier)).comp ⟨r, hr.continuous⟩,
    Φ.symm.toHomeomorph.isEmbedding.comp hr, ?_, ?_⟩
  · have key := hcross.image Φ.symm.toHomeomorph.isOpenEmbedding
    rw [hback] at key
    rw [hγd, ContinuousMap.coe_comp, range_comp]
    exact key
  · have key := (sameCircle_of_isotopic
      (γ := ((diffeoGroupCongr Φ hΦ (toMember q) : X ≃ₜ X) : C(X, X)).comp ⟨r, hr.continuous⟩)
      (δ := (Φ.toHomeomorph : C(T.carrier, X)).comp γ)
      ((diffeoGroupCongr Φ hΦ (toMember q) : X ≃ₜ X).isEmbedding.comp hr)
      (Φ.toHomeomorph.isEmbedding.comp hγ) (by
        rw [ContinuousMap.coe_comp, range_comp, ContinuousMap.coe_comp, range_comp, hγd]
        exact hiso)).map (Φ.symm.toHomeomorph : C(X, T.carrier))
    convert key using 1
    · exact ContinuousMap.ext fun z => (Φ.symm_apply_apply _).symm
    · exact ContinuousMap.ext fun z => (Φ.symm_apply_apply _).symm

end CrossingPair

namespace StandardPiece

open Generation MappingClass Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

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

omit hI in
/-- The value of an identity read as a diffeomorphism is the identity. -/
theorem mapValue_surfaceDiffeo_refl {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
    {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
    (H : IsComponentAction φ₀ φ ρ) (A : List ℕ) :
    mapValue H (surfaceDiffeo (CollarDiffeo.refl (closedValue φ₀ A))) (preserves_surfaceDiffeo _) =
      𝟙 _ := by
  refine (StandardAction.map_eq_of_isLifted H _ (m := Componentwise.Move.id A)
    (q := CollarDiffeo.refl _) ?_
    ((toClass_ofDiffeo _ _).trans (congrArg TwoBordism.Class.ofDiffeo
      (collarDiffeo_surfaceDiffeo _)))).trans (StandardAction.moveValue_id A)
  rw [StandardAction.moveValue_id]
  exact IsLifted.refl _

/-- A cell on the first component followed by a value there and the reversed cell. -/
theorem comp_first_eq_id
    {X X' Y Y' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
    {e : X ⟶ Y} {y : Y ⟶ Y} {l : Y ⟶ X} {p : X' ≫ C' ⟶ Y' ≫ C'} {y' : Y' ⟶ Y'}
    {p' : Y' ≫ C' ⟶ X' ≫ C'} (hX : X = X') (hY : Y = Y') (hC : C = C') (hp : HEq p (e ▷ C))
    (hy : HEq y y') (hp' : HEq p' (l ▷ C)) (h : e ≫ y ≫ l = 𝟙 X) :
    p ≫ (y' ▷ C') ≫ p' = 𝟙 (X' ≫ C') := by
  subst hX hY hC
  rw [eq_of_heq hp, ← eq_of_heq hy, eq_of_heq hp', ← comp_whiskerRight, ← comp_whiskerRight,
    h, id_whiskerRight]

/-- A glued isomorphism acts on the first summand by its first member. -/
theorem comp_inFirst {M P Q : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty P.carrier]
    [IsEmpty Q.carrier] {S T : BordismB M P} {S' T' : BordismB P Q} (q : CollarDiffeo S T)
    (r : CollarDiffeo S' T') (δ : C(Circle, S.carrier)) :
    ((surfaceDiffeo (glueDiffeo q r)).toHomeomorph :
        C((toSurface (glue S S')).carrier, (toSurface (glue T T')).carrier)).comp
      ((inFirst S S').comp δ) =
      (inFirst T T').comp ((q.toDiffeomorph.toHomeomorph : C(S.carrier, T.carrier)).comp δ) :=
  ContinuousMap.ext fun z => by
    show surfaceDiffeo _ (surfaceEquiv _ (glueL S S' (δ z))) =
      surfaceEquiv _ (glueL T T' (q (δ z)))
    simp [surfaceDiffeo, glueDiffeo_glueL]

/-- Curves crossing once cross once beside another bordism. -/
theorem crossOnce_inFirst {M P Q : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty P.carrier]
    [IsEmpty Q.carrier] (S : BordismB M P) (S' : BordismB P Q) {γ δ : C(Circle, S.carrier)}
    (h : Surface.CrossOnce (range γ) (range δ)) :
    Surface.CrossOnce (range ((inFirst S S').comp γ)) (range ((inFirst S S').comp δ)) := by
  rw [ContinuousMap.coe_comp, range_comp, ContinuousMap.coe_comp, range_comp]
  exact h.image ⟨isEmbedding_inFirst S S', (isClopen_range_inFirst S S').isOpen⟩

include hι hcurves htwist hval

/-- **The standard pair of indices one and two**: a diffeomorphism of the standard surface carries
a circle crossing the longitude once to the longitude, and its value between a handle inserted and
that handle removed gives the identity. -/
theorem exists_genus_lower_pair (a : ℕ) (hs : List ℕ) :
    ∃ (w : (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).carrier)
      (hw : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((a + 1) :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).orientation w)
      (γ δ : C(Circle, (standardSurface (builtModel hI.isAnomalyFree_data)
        ((a + 1) :: hs)).carrier)),
      IsEmbedding γ ∧ IsEmbedding δ ∧ Surface.CrossOnce (range γ) (range δ) ∧
        SameCircle (genusBelt hI hI.isAnomalyFree_data hι a hs) γ ∧
        SameCircle ((w.toHomeomorph : C(_, _)).comp δ)
          (genusBelt hI hI.isAnomalyFree_data hι a hs) ∧
        φ.paragraph (genusPara a hs) ≫ mapValue H w hw ≫ φ.paragraph (lowerPara a hs) = 𝟙 _ := by
  have ha : 1 ≤ a + 1 := Nat.le_add_left 1 a
  have m1 : 1 ∈ Surface.humphriesIndices (a + 1) := by
    simp only [Surface.humphriesIndices]
    split
    · simp
    · simp
      omega
  have m2 : 2 ∈ Surface.humphriesIndices (a + 1) := by
    simp only [Surface.humphriesIndices]
    split <;> simp
  obtain ⟨q, hq⟩ := htwist (a + 1) ha 1 m1
  obtain ⟨q₂, hq₂⟩ := htwist (a + 1) ha 2 m2
  obtain ⟨W, d, -, -, -, hemb, -, hr⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs
  obtain ⟨γ₀, hγ, hγe, hγr⟩ := exists_lift_first_of_range _ _ hemb hr
  obtain ⟨δ₀, hδe, hx, hsame⟩ := CrossingPair.exists_sameCircle_comp (H.isOfType (a + 1))
    ((hcurves (a + 1) ha).isSimpleClosedCurve_a 0 (Nat.succ_pos a))
    ((hcurves (a + 1) ha).isSimpleClosedCurve_b 0 (Nat.succ_pos a))
    ((hcurves (a + 1) ha).crossOnce_ab 0 (Nat.succ_pos a)) hq hq₂ (q := q) (by
      cases Action.twistSign
      · exact .inr (inv_inv _).symm
      · exact .inl rfl) hγe hγr
  -- beside the other components
  refine ⟨surfaceDiffeo (glueDiffeo q (CollarDiffeo.refl (closedValue _ hs))),
    preserves_surfaceDiffeo _, (inFirst _ _).comp γ₀, (inFirst _ _).comp δ₀,
    (isEmbedding_inFirst _ _).comp hγe, (isEmbedding_inFirst _ _).comp hδe, ?_, ?_, ?_, ?_⟩
  · exact crossOnce_inFirst _ _ hx
  · rw [← hγ]
    exact SameCircle.refl _
  · rw [hγ]
    exact Eq.subst (motive := fun z => SameCircle z _) (comp_inFirst q _ δ₀).symm
      (hsame.map (inFirst _ _))
  · rw [mapValue_glue H q (CollarDiffeo.refl _) (collarDiffeo_surfaceDiffeo _),
      mapValue_surfaceDiffeo_refl, Bicategory.whiskerLeft_id, Category.comp_id]
    obtain ⟨hg, hl⟩ := dataValue_genusPara_heq (dataOfModel φ) a hs
    exact comp_first_eq_id (sentence_closedComponent_model φ a)
      (sentence_closedComponent_model φ (a + 1))
      (sentence_closedStandard_model φ hs).symm ((paragraph_heq_dataValue φ _).trans hg)
      (hval (a + 1) ha 1 m1 q hq).symm ((paragraph_heq_dataValue φ _).trans hl)
      (StandardHandle.genus_rightTube_lower _ (isAnomalyFree_dataOfModel φ) a)

end StandardPiece

end BordismPresentation
