/-
A handle inserted between two parallel edges: its circles after the turns.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BornPoints
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleShift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.InsertTracks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.PantsNull

/-!
# The circles of an inserted handle turned

A handle inserted keeps the neck before its place and has the new longitude as its belt.  Once
the longitude is turned onto one tube of the handle the neck stays and the belt is null in the
bordism; so the neck becomes the other tube.  The twists of the loop and of a tube give the turns
to the tubes, and the tubes are apart.

## Main results

* `BordismPresentation.StandardPiece.exists_turnMeridian`: the longitude turned onto the meridian.
* `BordismPresentation.StandardPiece.exists_turnRight`, `exists_turnLeft`: the belt and the neck
  of the inserted handle after the turns.
* `BordismPresentation.StandardPiece.apart_meridianLoop_rightLevelLoop`: the tubes are apart.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation

namespace Surgery

variable {L M : ClosedOrientedManifold 2} {x : L ⟶ M} {γ : C(Circle, M.carrier)}

/-- A belt is null-homotopic in a bordism of its class. -/
theorem IsBelt.exists_nullhomotopic (hx : IsBelt x γ) :
    ∃ W : BordismB L M, x = Hom.mk W ∧ (W.outEnd.comp γ).Nullhomotopic := by
  obtain ⟨W, d, c, h, hW, -, -, hh, -, -, -, -, -, hγ⟩ := hx
  refine ⟨W, hW, ?_⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let k : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, W.carrier) :=
    ⟨fun z => h (⟨1 / 2, by norm_num, by norm_num⟩, z),
      hh.comp (continuous_const.prodMk continuous_id)⟩
  let d₀ : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨discBoundary, continuous_discBoundary⟩
  rw [show W.outEnd.comp γ = (k.comp (ContinuousMap.id _)).comp d₀ from ContinuousMap.ext hγ]
  exact ((id_nullhomotopic _).comp_right k).comp_left d₀

/-- **A carried circle past a moved belt**: if a diffeomorphism carries the belt to `P` and the
circle carried to `b'`, and whatever kills `P` makes `b'` the circle `Q`, then the translate
carries to `Q`. -/
theorem IsBelt.carried_comp_diffeo (hx : IsBelt x γ) {f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier}
    {hf : M.orientation.Preserves M.orientation f} {a : C(Circle, L.carrier)}
    {b b' P Q : C(Circle, M.carrier)} (h : Carried x (some a) (some b))
    (hP : SameCircle ((f.toHomeomorph : C(M.carrier, M.carrier)).comp γ) P)
    (hb : SameCircle ((f.toHomeomorph : C(M.carrier, M.carrier)).comp b) b')
    (key : ∀ {X : Type} [TopologicalSpace X] (F : C(M.carrier, X)),
      (F.comp P).Nullhomotopic → SameCircle (F.comp b') (F.comp Q)) :
    Carried (x ≫ (Hom.ofDiffeo f hf : M ⟶ M)) (some a) (some Q) := by
  obtain ⟨W, hW, hn⟩ := hx.exists_nullhomotopic
  let W' : BordismB L M := W.relabelOut f hf
  have e : ∀ c : C(Circle, M.carrier),
      W'.outEnd.comp ((f.toHomeomorph : C(M.carrier, M.carrier)).comp c) = W.outEnd.comp c :=
    fun c => ContinuousMap.ext fun u =>
      congrArg (fun z => W.outCollar (Manifold.halfLineMk 0, z)) (f.symm_apply_apply (c u))
  refine .some ⟨W', ?_, ?_⟩
  · rw [hW]
    exact Hom.mk_comp_ofDiffeo W f hf
  · have h₁ : (W'.outEnd.comp P).Nullhomotopic :=
      (hP.map W'.outEnd).nullhomotopic ((e γ).symm ▸ hn)
    have h₂ : SameCircle (W.inEnd.comp a) (W'.outEnd.comp b') :=
      ((h.sameCircle hW).trans (e b ▸ SameCircle.refl _)).trans (hb.map W'.outEnd)
    exact h₂.trans (key W'.outEnd h₁)

end Surgery

namespace StandardPiece

open Generation MappingClass Surgery CrossingPair
open BordismPresentation.Model
open Lyubashenko.MappingClass
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

section Tubes

variable {J : BuildInput} (hA : J.data.IsAnomalyFree) {g : ℕ} (i : Fin g)

/-- The meridian of a handle of a component is an embedded loop. -/
theorem isEmbedding_meridianLoop (t : ℝ) :
    IsEmbedding ((componentHandleMap hA g i).comp (meridianLoop J.mul t)) :=
  (((componentHandleMap hA g i).comp (meridianLoop J.mul t)).continuous.isClosedEmbedding
    fun _ _ e => Sum.inl_injective (congrArg Prod.snd ((J.mul).injective_inCollar
      ((isGluing_glueL_glueR (BordismB.reverse J.mul) J.mul).injective_left
        ((isInteriorPiece_componentHandle g i).injective e))))).isEmbedding

/-- The second tube of a handle of a component is an embedded loop. -/
theorem isEmbedding_rightLevelLoop (t : ℝ) :
    IsEmbedding ((componentHandleMap hA g i).comp (rightLevelLoop J.mul t)) :=
  (((componentHandleMap hA g i).comp (rightLevelLoop J.mul t)).continuous.isClosedEmbedding
    fun _ _ e => Sum.inr_injective (congrArg Prod.snd ((J.mul).injective_inCollar
      ((isGluing_glueL_glueR (BordismB.reverse J.mul) J.mul).injective_left
        ((isInteriorPiece_componentHandle g i).injective e))))).isEmbedding

/-- The range of the meridian in a component. -/
theorem range_componentMeridianLoop (t : ℝ) :
    range ((componentHandleMap hA g i).comp (meridianLoop J.mul t)) =
      componentMeridian (I := J) t g i :=
  ((range_comp (componentHandle J g i) _).trans
    (congrArg (componentHandle J g i '' ·) (range_meridianLoop J.mul t))).trans
      (Separating.componentMeridian_eq t i).symm

/-- The range of the second tube in a component. -/
theorem range_componentRightLevelLoop (t : ℝ) :
    range ((componentHandleMap hA g i).comp (rightLevelLoop J.mul t)) =
      componentHandle J g i '' Separating.rightLevel J.mul t :=
  range_comp (componentHandle J g i) _

/-- **The two tubes of a handle are apart.** -/
theorem apart_meridianLoop_rightLevelLoop (t : ℝ) (hs : List ℕ) :
    Apart (some (inHead hA hs ((componentHandleMap hA g i).comp (meridianLoop J.mul t))))
      (some (inHead hA hs ((componentHandleMap hA g i).comp (rightLevelLoop J.mul t)))) := by
  rintro _ ⟨rfl⟩ _ ⟨rfl⟩
  refine ⟨_, _, .refl _, .refl _, (isEmbedding_inFirst _ _).comp (isEmbedding_meridianLoop hA i t),
    (isEmbedding_inFirst _ _).comp (isEmbedding_rightLevelLoop hA i t), ?_⟩
  rw [range_inHead, range_inHead, range_componentMeridianLoop, range_componentRightLevelLoop,
    Separating.componentMeridian_eq]
  exact disjoint_image_of_injective (isEmbedding_inFirst _ _).injective
    (disjoint_image_of_injective (isInteriorPiece_componentHandle g i).injective
      Separating.disjoint_handleMeridian_rightLevel)

/-- The neck before a handle is apart from the curves inside it. -/
theorem disjoint_handle_neckLoop_castSucc {s : Set (handleBordism J).carrier}
    (hs : ∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w) :
    Disjoint (componentHandle J g i '' s) (range (neckLoop hA g i.castSucc)) := by
  have e : range (neckLoop hA g i.castSucc) =
      componentHandle J g i '' range (handleBordism J).inEnd :=
    (congrArg (fun c : C(Circle, _) => range c) (neckLoop_castSucc hA g i)).trans
      (range_comp (componentHandle J g i) _)
  refine Eq.subst (motive := fun T => Disjoint (componentHandle J g i '' s) T) e.symm ?_
  exact disjoint_image_of_injective (isInteriorPiece_componentHandle g i).injective
    (disjoint_left.2 fun w hw ⟨u, hu⟩ =>
      ((isInteriorPoint_iff_notMem _ _).1 (hs w hw)).1 u hu.symm)

end Tubes

section Insertion

variable {J : BuildInput} {hA : J.data.IsAnomalyFree} {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
  {g : ℕ} {i : Fin (g + 1)} {hs : List ℕ}
  {x : standardSurface (builtModel hA) (g :: hs) ⟶ standardSurface (builtModel hA) ((g + 1) :: hs)}
  (hx : toClass x = (builtModel hA).paragraph (insertPara g i hs))

include hx in
/-- **A turned insertion**: the belt goes to the loop the longitude is turned to and the neck
before the handle to the loop which the null-homotopy of that one makes it. -/
theorem sameCircle_carried_insert_of_turn
    {f : (standardSurface (builtModel hA) ((g + 1) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hA) ((g + 1) :: hs)).carrier}
    {hf : (standardSurface (builtModel hA) ((g + 1) :: hs)).orientation.Preserves
      (standardSurface (builtModel hA) ((g + 1) :: hs)).orientation f}
    {γ : C(Circle, (standardSurface (builtModel hA) ((g + 1) :: hs)).carrier)} (hb : IsBelt x γ)
    (hγ : SameCircle γ (inHead hA hs (handleLoop hA hι (g + 1) i)))
    {P Q : C(Circle, (componentValue (builtModel hA) (g + 1)).carrier)}
    (hturn : SameCircle ((f.toHomeomorph : C(_, _)).comp
      (inHead hA hs (handleLoop hA hι (g + 1) i))) (inHead hA hs P))
    (hneck : SameCircle ((f.toHomeomorph : C(_, _)).comp
      (inHead hA hs (neckLoop hA (g + 1) i.castSucc)))
        (inHead hA hs (neckLoop hA (g + 1) i.castSucc)))
    (hnull : ∀ {X : Type} [TopologicalSpace X]
      (F : C((componentValue (builtModel hA) (g + 1)).carrier, X)),
      (F.comp P).Nullhomotopic → SameCircle (F.comp (neckLoop hA (g + 1) i.castSucc)) (F.comp Q)) :
    SameCircle ((f.toHomeomorph : C(_, _)).comp γ) (inHead hA hs P) ∧
      Carried (x ≫ Hom.ofDiffeo f hf) (some (inHead hA hs (neckLoop hA g i)))
        (some (inHead hA hs Q)) :=
  ⟨(hγ.map _).trans hturn,
    hb.carried_comp_diffeo (carried_insert_neckLoop_le hx le_rfl) ((hγ.map _).trans hturn) hneck
      fun F hn => hnull (F.comp (inFirst _ _)) hn⟩

end Insertion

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

include H hT hcurves htwist hval in
/-- **The longitude turned the other way**: a diffeomorphism with the value of the twist of the
loop after that of the left tube carries the longitude of the handle to the meridian. -/
theorem exists_turnMeridian {g : ℕ} (i : Fin g) (hs : List ℕ) :
    ∃ (f : (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).carrier)
      (hf : (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs)).orientation f),
      mapValue H f hf = ofClosed φ (hs := g :: hs) (hs' := g :: hs)
        ((surfaceHom (dataOfModel φ) g (torusAt (dataOfModel φ) g ((i : ℕ) + 1)
          (b * leftTube (dataOfModel φ)))).hom ▷ closed (dataOfModel φ) hs) ∧
      (∀ γ δ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier),
        IsEmbedding γ → IsEmbedding δ → range γ = componentLongitude (I := I) ι g i →
        range δ = componentMeridian (I := I) (collarWidth / 2) g i →
        SameCircle ((f.toHomeomorph : C(_, _)).comp (inHead hI.isAnomalyFree_data hs γ))
          (inHead hI.isAnomalyFree_data hs δ)) ∧
      ∀ γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) g).carrier),
        IsEmbedding γ → Disjoint (componentLongitude (I := I) ι g i) (range γ) →
        Disjoint (componentMeridian (I := I) (collarWidth / 2) g i) (range γ) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp (inHead hI.isAnomalyFree_data hs γ))
          (inHead hI.isAnomalyFree_data hs γ) := by
  choose σ hσ' using fun g => exists_action_congr (sentence_closedComponent_model φ g) (ρ g)
  have hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom := fun g z => (hσ' g z).1
  have hS : Surface.IsOfType (componentValue (builtModel hI.isAnomalyFree_data) g).carrier g 0 0 :=
    H.isOfType g
  obtain ⟨tb, tl, -, hb, hl, -, eb, el, -⟩ :=
    exists_handleTwists hI V H hT htwist hval σ hσ i.2
  obtain ⟨q, hq, hm⟩ := exists_firstDiffeo hI H σ hσ (tb * tl)
    (x := surfaceHom (dataOfModel φ) g (torusAt (dataOfModel φ) g ((i : ℕ) + 1)
      (b * leftTube (dataOfModel φ)))) ((map_product eb el).trans
      (congrArg (surfaceHom (dataOfModel φ) g) (map_mul _ _ _).symm)) hs
  have hC := hcurves g (Nat.one_le_of_lt i.2)
  refine ⟨_, _, hm, fun γ δ hγ hδ hγc hδd => sameCircle_comp_inHead hI hs ?_,
    fun γ hγ h₁ h₂ => sameCircle_comp_inHead hI hs ?_⟩
  · refine sameCircle_comp_of_smul hγ hδ (hC.isSimpleClosedCurve_b i i.2)
      (hC.isSimpleClosedCurve_a i i.2) hγc hδd ?_
    rw [hq, map_mul, mul_smul]
    exact smul_smul_planeClass hS hb hl _ _ (hC.crossOnce_ab i i.2).symm
  · refine sameCircle_comp_of_smul hγ hγ (Nonseparating.isSimpleClosedCurve_range hγ)
      (Nonseparating.isSimpleClosedCurve_range hγ) rfl rfl ?_
    rw [hq, map_mul, mul_smul]
    exact (congrArg (homeoClass _ tb • ·) (smul_planeClass_of_disjoint hS hl _ h₂)).trans
      (smul_planeClass_of_disjoint hS hb _ h₁)

include hι H hT hcurves htwist hval in
/-- **A handle inserted and turned to the right**: the belt is the second tube and the neck before
the place is carried to the meridian. -/
theorem exists_turnRight {g : ℕ} (i : Fin (g + 1)) (hs : List ℕ) :
    ∃ (f : (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).carrier)
      (hf : (standardSurface (builtModel hI.isAnomalyFree_data)
          ((g + 1) :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).orientation f),
      mapValue H f hf = ofClosed φ (hs := (g + 1) :: hs) (hs' := (g + 1) :: hs)
        ((surfaceHom (dataOfModel φ) (g + 1) (torusAt (dataOfModel φ) (g + 1) ((i : ℕ) + 1)
          (b * rightTube (dataOfModel φ)))).hom ▷ closed (dataOfModel φ) hs) ∧
      ∀ (x : standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs) ⟶
          standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)),
        toClass x = (builtModel hI.isAnomalyFree_data).paragraph (insertPara g i hs) →
        ∀ γ, IsBelt x γ →
        SameCircle γ
          (inHead hI.isAnomalyFree_data hs (handleLoop hI.isAnomalyFree_data hι (g + 1) i)) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp γ) (inHead hI.isAnomalyFree_data hs
            ((componentHandleMap hI.isAnomalyFree_data (g + 1) i).comp
              (rightLevelLoop I.mul (collarWidth / 2)))) ∧
          Carried (x ≫ Hom.ofDiffeo f hf)
            (some (inHead hI.isAnomalyFree_data hs (neckLoop hI.isAnomalyFree_data g i)))
            (some (inHead hI.isAnomalyFree_data hs
              ((componentHandleMap hI.isAnomalyFree_data (g + 1) i).comp
                (meridianLoop I.mul (collarWidth / 2))))) := by
  obtain ⟨f, hf, hm, hturn, hfix⟩ := exists_turnLongitude hI hι V H hT hcurves htwist hval i hs
  refine ⟨f, hf, hm, fun x hx γ hb hγ => sameCircle_carried_insert_of_turn hι hx hb hγ
    (hturn _ _ (isEmbedding_handleLoop _ hι _ i) (isEmbedding_rightLevelLoop _ i _)
      (range_handleLoop _ hι _ i) (range_componentRightLevelLoop _ i _))
    (hfix _ (isEmbedding_neckLoop _ _ _) ?_
      (disjoint_handle_neckLoop_castSucc _ i Separating.isInteriorPoint_rightLevel))
    fun F hn => sameCircle_neckLoop_of_nullhomotopic _ hι i F hn⟩
  rw [Separating.componentLongitude_eq]
  exact disjoint_handle_neckLoop_castSucc _ i (isInteriorPoint_handleLongitude hι)

include hι H hT hcurves htwist hval in
/-- **A handle inserted and turned to the left**: the belt is the meridian and the neck before
the place is carried to the second tube. -/
theorem exists_turnLeft {g : ℕ} (i : Fin (g + 1)) (hs : List ℕ) :
    ∃ (f : (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).carrier)
      (hf : (standardSurface (builtModel hI.isAnomalyFree_data)
          ((g + 1) :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)).orientation f),
      mapValue H f hf = ofClosed φ (hs := (g + 1) :: hs) (hs' := (g + 1) :: hs)
        ((surfaceHom (dataOfModel φ) (g + 1) (torusAt (dataOfModel φ) (g + 1) ((i : ℕ) + 1)
          (b * leftTube (dataOfModel φ)))).hom ▷ closed (dataOfModel φ) hs) ∧
      ∀ (x : standardSurface (builtModel hI.isAnomalyFree_data) (g :: hs) ⟶
          standardSurface (builtModel hI.isAnomalyFree_data) ((g + 1) :: hs)),
        toClass x = (builtModel hI.isAnomalyFree_data).paragraph (insertPara g i hs) →
        ∀ γ, IsBelt x γ →
        SameCircle γ
          (inHead hI.isAnomalyFree_data hs (handleLoop hI.isAnomalyFree_data hι (g + 1) i)) →
        SameCircle ((f.toHomeomorph : C(_, _)).comp γ) (inHead hI.isAnomalyFree_data hs
            ((componentHandleMap hI.isAnomalyFree_data (g + 1) i).comp
              (meridianLoop I.mul (collarWidth / 2)))) ∧
          Carried (x ≫ Hom.ofDiffeo f hf)
            (some (inHead hI.isAnomalyFree_data hs (neckLoop hI.isAnomalyFree_data g i)))
            (some (inHead hI.isAnomalyFree_data hs
              ((componentHandleMap hI.isAnomalyFree_data (g + 1) i).comp
                (rightLevelLoop I.mul (collarWidth / 2))))) := by
  obtain ⟨f, hf, hm, hturn, hfix⟩ := exists_turnMeridian hI V H hT hcurves htwist hval i hs
  refine ⟨f, hf, hm, fun x hx γ hb hγ => sameCircle_carried_insert_of_turn hι hx hb hγ
    (hturn _ _ (isEmbedding_handleLoop _ hι _ i) (isEmbedding_meridianLoop _ i _)
      (range_handleLoop _ hι _ i) (range_componentMeridianLoop _ i _))
    (hfix _ (isEmbedding_neckLoop _ _ _) ?_ ?_)
    fun F hn => sameCircle_neckLoop_of_nullhomotopic_meridian _ hι i F hn⟩
  · rw [Separating.componentLongitude_eq]
    exact disjoint_handle_neckLoop_castSucc _ i (isInteriorPoint_handleLongitude hι)
  · rw [Separating.componentMeridian_eq]
    exact disjoint_handle_neckLoop_castSucc _ i
      (isInteriorPoint_handleMeridian (half_pos collarWidth_mem.1))

end StandardPiece

end BordismPresentation
