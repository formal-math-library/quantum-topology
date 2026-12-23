import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollageExtension
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MarkedColumns
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedExponential
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents

/-!
# The marked mixed powers of an adjunction over a base

For an adjunction over a base whose columns are complete, the mixed maps on the collage of words
which are marked at every index form a diagram over the base. Restriction to the word of no
letters is a trivial fibration at every index, once restriction of mixed maps of columns over
those of the base is a fibration.

## Main definitions

* `HigherFusion.FibredColumns`
* `HigherFusion.AdjunctionOver.columnAdj`, `HigherFusion.AdjunctionOver.markedPart`

## Main results

* `HigherFusion.AdjunctionOver.rlp_markedPart_restrict`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.Subcomplex (range homOfLE)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation

/-- An injective fibration over the base with complete columns. -/
structure FibredColumns {B : MultiSimplicialSpace.{0} 2} (E : Over B) : Prop where
  fibration : IsInjectiveFibration E.hom
  complete : ∀ a, (innerColumn E.left a).IsCompleteSegalSpace

theorem FibredColumns.isDiscretelyFibrant {B : MultiSimplicialSpace.{0} 2} {E : Over B}
    (h : FibredColumns E) (hB : IsInjectivelyFibrant B) (a : SimplexCategory) :
    (innerColumn E.left a).IsDiscretelyFibrant :=
  isDiscretelyFibrant_innerColumn (h.fibration.isInjectivelyFibrant hB) a

/-- A pullback square into a monomorphism is one before it. -/
theorem isPullback_of_comp_mono {C : Type*} [Category C] {P X Y Z Z' : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X ⟶ Z'} {g' : Y ⟶ Z'} (m : Z ⟶ Z') [Mono m]
    (hf : f ≫ m = f') (hg : g ≫ m = g') (sq : IsPullback fst snd f' g') :
    IsPullback fst snd f g := by
  subst hf hg
  exact ⟨⟨(cancel_mono m).1 (by simp only [Category.assoc, sq.w])⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ sq.lift c.fst c.snd (by rw [reassoc_of% c.condition]))
      (fun c ↦ sq.lift_fst _ _ _) (fun c ↦ sq.lift_snd _ _ _)
      fun c l hl hl' ↦ sq.hom_ext (hl.trans (sq.lift_fst _ _ _).symm)
        (hl'.trans (sq.lift_snd _ _ _).symm)⟩⟩

/-- A map of pullbacks over one object is a base change of the map to the pullback. -/
theorem isPullback_corner {C : Type*} [Category C] [HasPullbacks C] {Z T TB MP MB PT PP : C}
    {qT : PT ⟶ T} {zT : PT ⟶ Z} {gT : T ⟶ TB} {bT : Z ⟶ TB} (sqT : IsPullback qT zT gT bT)
    {qP : PP ⟶ MP} {zP : PP ⟶ Z} {gP : MP ⟶ MB} {bP : Z ⟶ MB} (sqP : IsPullback qP zP gP bP)
    {rT : T ⟶ MP} {rB : TB ⟶ MB} {r : PT ⟶ PP} (hr : rT ≫ gP = gT ≫ rB)
    (hb : bT ≫ rB = bP) (hq : r ≫ qP = qT ≫ rT) (hz : r ≫ zP = zT) :
    IsPullback qT r (pullback.lift rT gT hr : T ⟶ pullback gP rB)
      (pullback.lift qP (zP ≫ bT) (by rw [sqP.w, Category.assoc, hb])) := by
  subst hb
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ sqT.lift c.fst (c.snd ≫ zP) ?_) (fun c ↦ sqT.lift_fst _ _ _)
    (fun c ↦ sqP.hom_ext ?_ ?_) (fun c l hl hl' ↦ sqT.hom_ext ?_ ?_)⟩⟩
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hq]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, reassoc_of% hz,
      sqT.w]
  · simpa only [Category.assoc, pullback.lift_snd] using c.condition =≫ pullback.snd _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans ?_)
    refine (sqT.lift_fst_assoc _ _ _ _).trans ?_
    simpa only [Category.assoc, pullback.lift_fst] using c.condition =≫ pullback.fst _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hz).trans (sqT.lift_snd _ _ _))
  · exact hl.trans (sqT.lift_fst _ _ _).symm
  · exact ((congrArg (l ≫ ·) hz).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ zP) hl'))).trans (sqT.lift_snd _ _ _).symm

/-- All components make up the whole space. -/
theorem isIso_componentsSubcomplex_ι {X : SSet.{0}} {S : Set (SSet.π₀ X)} (h : ∀ c, c ∈ S) :
    IsIso (componentsSubcomplex X S).ι :=
  ⟨componentsLift S (𝟙 X) fun _ ↦ h _,
    (cancel_mono (componentsSubcomplex X S).ι).1 (by rw [Category.assoc, componentsLift_ι,
      Category.comp_id, Category.id_comp]), componentsLift_ι _ _ _⟩

/-- The map to the pullback of two trivial fibrations is one, if it is a fibration followed by a
monomorphism. -/
theorem rlp_corner {T TB MT MBT MP MB : SSet.{0}} (iT : T ⟶ MT) (iB : TB ⟶ MBT) [Mono iB]
    {RT : MT ⟶ MP} {RB : MBT ⟶ MB} {GP : MP ⟶ MB} {GT : MT ⟶ MBT} {gT : T ⟶ TB}
    {hr : (iT ≫ RT) ≫ GP = gT ≫ iB ≫ RB} {hR : RT ≫ GP = GT ≫ RB}
    (hT : (MorphismProperty.monomorphisms SSet.{0}).rlp (iT ≫ RT))
    (hTB : (MorphismProperty.monomorphisms SSet.{0}).rlp (iB ≫ RB))
    (hK : SSet.KanComplex MP) (hiT : Fibration iT) (hg : gT ≫ iB = iT ≫ GT)
    (hfib : Fibration (pullback.lift RT GT hR : MT ⟶ pullback GP RB)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.lift (iT ≫ RT) gT hr : T ⟶ pullback GP (iB ≫ RB)) := by
  let φ : T ⟶ pullback GP (iB ≫ RB) := pullback.lift (iT ≫ RT) gT hr
  let j : pullback GP (iB ≫ RB) ⟶ pullback GP RB :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ iB)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have : Mono j := ⟨fun {W} u v e ↦ pullback.hom_ext
    (by simpa only [j, Category.assoc, pullback.lift_fst] using e =≫ pullback.fst _ _)
    ((cancel_mono iB).1 (by
      simpa only [j, Category.assoc, pullback.lift_snd] using e =≫ pullback.snd _ _))⟩
  have hfst : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.fst GP (iB ≫ RB)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
      (IsPullback.of_hasPullback GP (iB ≫ RB)).flip hTB
  have : Fibration (pullback.fst GP (iB ≫ RB)) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp J_le_monomorphisms _ hfst)
  have : SSet.KanComplex (pullback GP (iB ≫ RB)) := isFibrant_of_fibration (pullback.fst _ _)
  have : Fibration (iT ≫ RT) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp J_le_monomorphisms _ hT)
  have : SSet.KanComplex T := isFibrant_of_fibration (iT ≫ RT)
  have : Fibration φ := by
    refine (SSet.modelCategoryQuillen.fibration_iff _).2 fun U V i hi ↦ ⟨fun {a b} sq ↦ ?_⟩
    have h : φ ≫ j = iT ≫ pullback.lift RT GT hR := pullback.hom_ext
      (by simp only [φ, j, Category.assoc, pullback.lift_fst])
      (by simp only [φ, j, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hg])
    have hf : Fibration (φ ≫ j) := by rw [h]; infer_instance
    have := (SSet.modelCategoryQuillen.fibration_iff _).1 hf i hi
    have sq' : CommSq a i (φ ≫ j) (b ≫ j) := ⟨by rw [sq.w_assoc]⟩
    exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left,
      (cancel_mono j).1 ((Category.assoc _ _ _).trans sq'.fac_right)⟩
  refine ((Canon.IsWeakEquivalence.comp_iff_left (f := φ)
    (Canon.IsWeakEquivalence.of_rlp hfst)).1 ?_).rlp_of_fibration
  · rw [pullback.lift_fst]
    exact Canon.IsWeakEquivalence.of_rlp hT

namespace AdjunctionOver

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)
  (hB : IsInjectivelyFibrant B) (hc : ∀ a, (innerColumn B a).IsCompleteSegalSpace)
  (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁)

/-- The adjunction of the powers of the columns at an index. -/
noncomputable abbrev columnAdj (k : MultiSimplex 2) :
    SegalAdjunction (columnPower E₀.left k) (columnPower E₁.left k) :=
  (A.column (k 0)).power (h₀.complete _) (h₁.complete _) (h₀.isDiscretelyFibrant hB _)
    (h₁.isDiscretelyFibrant hB _) (k 1).len

/-- The adjunctions of powers of columns are natural in the index. -/
noncomputable abbrev columnAdjMap {k' k : MultiSimplex 2} (θ : k' ⟶ k) :
    AdjunctionMap (A.columnAdj hB h₀ h₁ k) (A.columnAdj hB h₀ h₁ k') :=
  (A.columnMap (θ 0)).power _ _ _ _ _ _ _ _ (SSet.stdSimplex.map (θ 1))

/-- The identity adjunction of the power of a column of the base. -/
noncomputable abbrev baseAdj (k : MultiSimplex 2) :
    SegalAdjunction (columnPower B k) (columnPower B k) :=
  (SegalAdjunction.id (innerColumn B (k 0))).power (hc _) (hc _)
    (isDiscretelyFibrant_innerColumn hB _) (isDiscretelyFibrant_innerColumn hB _) (k 1).len

/-- The powers of the columns lie over those of the base. -/
noncomputable abbrev columnBase (k : MultiSimplex 2) :
    AdjunctionMap (A.columnAdj hB h₀ h₁ k) (baseAdj hB hc k) :=
  (A.columnToBase (k 0)).powerSame _ _ _ _ _ _ _ _ _

variable {N : SSet.{0}} (L₀ : N.Subcomplex) (M U : Set (N _⦋1⦌))

/-- The components of the mixed power marked at each index. -/
noncomputable def markedPart (P : N.Subcomplex) :
    ClosedComponents (mixedPower A.left.left E₁.hom (L₀.preimage (𝟙 N)) P) where
  carrier k := SSet.mapπ₀ (mixedPowerValue A.left.left E₁.hom (L₀.preimage (𝟙 N)) k P) ⁻¹'
    markedClasses (A.columnAdj hB h₀ h₁ k) L₀ M U (𝟙 N) P
  map_mem := fun {k' k} θ {c} hmem ↦ by
    let g := A.columnAdjMap hB h₀ h₁ θ
    have e : SSet.mapπ₀ (g.mixedMap (L₀.preimage (𝟙 N)) P)
        (SSet.mapπ₀ (mixedPowerValue A.left.left E₁.hom (L₀.preimage (𝟙 N)) k P) c) =
          SSet.mapπ₀ (mixedPowerValue A.left.left E₁.hom (L₀.preimage (𝟙 N)) k' P)
            (SSet.mapπ₀ ((mixedPower A.left.left E₁.hom (L₀.preimage (𝟙 N)) P).map θ.op) c) :=
      (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((congrArg (fun t ↦ SSet.mapπ₀ t c)
        (mixedPowerValue_naturality A.left.left E₁.hom (L₀.preimage (𝟙 N)) θ
          (g.mixedMap_fst (L₀.preimage (𝟙 N)) P)
          (g.mixedMap_snd (L₀.preimage (𝟙 N)) P)).symm).trans (SSet.mapπ₀_comp_apply _ _ _))
    exact Eq.subst (motive := fun x ↦ x ∈ markedClasses (A.columnAdj hB h₀ h₁ k') L₀ M U (𝟙 N) P)
      e (g.mapsTo_markedClasses L₀ M U P hmem)

theorem baseAdj_left (k : MultiSimplex 2) : (baseAdj hB hc k).left = 𝟙 _ :=
  (ihom (discreteSpace (Δ[(k 1).len] : SSet.{0}))).map_id (innerColumn B (k 0))

instance isIso_baseAdj_snd (k : MultiSimplex 2) (L P : N.Subcomplex) :
    IsIso (pullback.snd (mapSpace.postcomp (discreteSpace ((L ⊓ P : N.Subcomplex) : SSet.{0}))
      (baseAdj hB hc k).left)
      (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ P ≤ P)))
        (columnPower B k))) := by
  have : IsIso (mapSpace.postcomp (discreteSpace ((L ⊓ P : N.Subcomplex) : SSet.{0}))
      (baseAdj hB hc k).left) := by
    rw [baseAdj_left, mapSpace.postcomp_id]
    infer_instance
  infer_instance

/-- The constant maps at an index. -/
noncomputable def baseConst (k : MultiSimplex 2) (L P : N.Subcomplex) :
    B.obj (op k) ⟶ mixedMaps (baseAdj hB hc k).left L P :=
  ((constantSection (innerCylinder (P : SSet.{0})) B).app (op k) ≫
    (expLevelIso B (P : SSet.{0}) k).hom) ≫ inv (pullback.snd _ _)

theorem baseConst_snd (k : MultiSimplex 2) (L P : N.Subcomplex) :
    baseConst hB hc k L P ≫ pullback.snd _ _ =
      (constantSection (innerCylinder (P : SSet.{0})) B).app (op k) ≫
        (expLevelIso B (P : SSet.{0}) k).hom := by
  rw [baseConst, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem constantSection_level {K K' : SSet.{0}} (c : K ⟶ K') (k : MultiSimplex 2) :
    ((constantSection (innerCylinder K') B).app (op k) ≫ (expLevelIso B K' k).hom) ≫
        mapSpace.precomp (discreteSpaceMap c) (columnPower B k) =
      (constantSection (innerCylinder K) B).app (op k) ≫ (expLevelIso B K k).hom :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (expLevelIso_pre c).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (expLevelIso B K k).hom)
      ((NatTrans.comp_app _ _ (op k)).symm.trans
        (NatTrans.congr_app (constantSection_pre (innerCylinderMap c) B) (op k))))))

theorem baseConst_restrict (k : MultiSimplex 2) (L : N.Subcomplex) {P Q : N.Subcomplex}
    (h : P ≤ Q) : baseConst hB hc k L Q ≫ mixedRestrict (baseAdj hB hc k).left L h =
      baseConst hB hc k L P := by
  refine (cancel_mono (pullback.snd _ _)).1 ?_
  rw [Category.assoc, mixedRestrict_snd, ← Category.assoc, baseConst_snd, baseConst_snd]
  exact constantSection_level (homOfLE h) k

/-- The constant maps are marked. -/
theorem baseConst_mem_markedClasses (k : MultiSimplex 2) (P : N.Subcomplex)
    (v : (B.obj (op k)) _⦋0⦌) :
    SSet.π₀.mk ((baseConst hB hc k (L₀.preimage (𝟙 N)) P).app (op ⦋0⦌) v) ∈
      markedClasses (baseAdj hB hc k) L₀ M U (𝟙 N) P := by
  refine mem_markedClasses_of_point (hc (k 0)) (isDiscretelyFibrant_innerColumn hB _) (k 1).len _
    (SSet.π₀.mk (((constantSection (innerCylinder Δ[0]) B).app (op k) ≫
      (expLevelIso B Δ[0] k).hom).app (op ⦋0⦌) v)) ?_
  have e := (baseConst_snd hB hc k (L₀.preimage (𝟙 N)) P).trans
    (constantSection_level (SSet.stdSimplex.isTerminalObj₀.from (P : SSet.{0})) k).symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) v
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h

/-- A mixed power at an index is the mixed maps of the columns over the constant ones. -/
theorem isPullback_mixedPowerValue (k : MultiSimplex 2) (P : N.Subcomplex) :
    IsPullback (mixedPowerValue A.left.left E₁.hom (L₀.preimage (𝟙 N)) k P)
      ((pullback.snd _ _ : mixedPower A.left.left E₁.hom (L₀.preimage (𝟙 N)) P ⟶ _).app (op k))
      ((A.columnBase hB hc h₀ h₁ k).mixedMap (L₀.preimage (𝟙 N)) P)
      (baseConst hB hc k (L₀.preimage (𝟙 N)) P) := by
  let e := mixedExpLevelIso A.left.left (L₀.preimage (𝟙 N)) k P
  refine ((IsPullback.of_hasPullback (mixedExpProj A.left.left E₁.hom (L₀.preimage (𝟙 N)) P)
    (constantSection (innerCylinder (P : SSet.{0})) B)).map ((evaluation _ _).obj (op k))).of_iso
      (Iso.refl _) e (Iso.refl _)
      (expLevelIso B (P : SSet.{0}) k ≪≫ (asIso (pullback.snd
        (mapSpace.postcomp _ (baseAdj hB hc k).left)
        (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right :
          L₀.preimage (𝟙 N) ⊓ P ≤ P))) (columnPower B k)))).symm)
      (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_
  · refine (cancel_mono (pullback.snd _ _)).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    exact ((congrArg (e.hom ≫ ·) ((A.columnBase hB hc h₀ h₁ k).mixedMap_snd _ P)).trans
      (mixedExpLevelIso_proj A.left.left E₁.hom (L₀.preimage (𝟙 N)) k P)).symm
  · refine (cancel_mono (pullback.snd _ _)).1 ?_
    rw [Iso.refl_hom, Category.id_comp, baseConst_snd, Iso.trans_hom, Iso.symm_hom, asIso_inv,
      Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl

/-- The restriction of mixed maps of the columns over those of the base. -/
noncomputable abbrev columnCorner (k : MultiSimplex 2) {P Q : N.Subcomplex} (h : P ≤ Q) :
    mixedMaps (A.columnAdj hB h₀ h₁ k).left (L₀.preimage (𝟙 N)) Q ⟶
      pullback ((A.columnBase hB hc h₀ h₁ k).mixedMap (L₀.preimage (𝟙 N)) P)
        (mixedRestrict (baseAdj hB hc k).left (L₀.preimage (𝟙 N)) h) :=
  pullback.lift (mixedRestrict _ _ h) ((A.columnBase hB hc h₀ h₁ k).mixedMap _ Q)
    ((A.columnBase hB hc h₀ h₁ k).mixedMap_restrict h).symm

include hc in
/-- **Extension over the base.** When no edge of a part is marked and marked mixed maps extend
from it, restriction of the marked mixed power to it is a trivial fibration at each index. -/
theorem rlp_markedPart_restrict {P : N.Subcomplex} (k : MultiSimplex 2)
    (hP : ∀ f : Δ[1] ⟶ N, range f ≤ P → SSet.yonedaEquiv (f ≫ 𝟙 N) ∉ M ∪ U)
    (hext : ∀ {C₀ C₁ : SimplicialSpace.{0}} (α : SegalAdjunction C₀ C₁),
      C₀.IsCompleteSegalSpace → C₁.IsCompleteSegalSpace → C₀.IsDiscretelyFibrant →
        C₁.IsDiscretelyFibrant → (MorphismProperty.monomorphisms SSet.{0}).rlp
          (markedRestrict α L₀ M U (𝟙 N) (le_top : P ≤ ⊤)))
    (hfib : Fibration (A.columnCorner hB hc h₀ h₁ L₀ k (le_top : P ≤ ⊤))) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((A.markedPart hB h₀ h₁ L₀ M U ⊤).ι.app (op k) ≫
        (mixedPowerRestrict A.left.left E₁.hom (L₀.preimage (𝟙 N)) (le_top : P ≤ ⊤)).app
          (op k)) := by
  let L := L₀.preimage (𝟙 N)
  let α := A.columnAdj hB h₀ h₁ k
  let β := baseAdj hB hc k
  let g := A.columnBase hB hc h₀ h₁ k
  have hα₀ := (h₀.isDiscretelyFibrant hB (k 0)).power (Δ[(k 1).len] : SSet.{0})
  have hα₁ := (h₁.isDiscretelyFibrant hB (k 0)).power (Δ[(k 1).len] : SSet.{0})
  have hβ := (isDiscretelyFibrant_innerColumn hB (k 0)).power (Δ[(k 1).len] : SSet.{0})
  have cβ := isCompleteSegalSpace_power (hc (k 0)) (isDiscretelyFibrant_innerColumn hB _)
    (k 1).len
  have huniv : ∀ {C₀ C₁ : SimplicialSpace.{0}} (α' : SegalAdjunction C₀ C₁) c,
      c ∈ markedClasses α' L₀ M U (𝟙 N) P := fun α' c ↦
    ⟨fun f hf hm ↦ (hP f hf (Or.inl hm)).elim, fun f hf _ hm ↦ (hP f hf (Or.inr hm)).elim⟩
  let iT := (componentsSubcomplex _ (markedClasses α L₀ M U (𝟙 N) ⊤)).ι
  let iB := (componentsSubcomplex _ (markedClasses β L₀ M U (𝟙 N) ⊤)).ι
  let gT := componentsRestrict (g.mixedMap L ⊤) (g.mapsTo_markedClasses L₀ M U ⊤)
  let bT := componentsLift _ (baseConst hB hc k L ⊤)
    fun v ↦ baseConst_mem_markedClasses hB hc L₀ M U k ⊤ v
  -- the marked part is the base change of the marked mixed maps
  have sqT : IsPullback
      (componentsRestrict (mixedPowerValue A.left.left E₁.hom L k ⊤)
        (T := (A.markedPart hB h₀ h₁ L₀ M U ⊤).carrier k) (le_refl _))
      ((A.markedPart hB h₀ h₁ L₀ M U ⊤).ι.app (op k) ≫
        (pullback.snd _ _ : mixedPower A.left.left E₁.hom L ⊤ ⟶ _).app (op k)) gT bT :=
    isPullback_of_comp_mono iB ((componentsRestrict_ι _ _)) (componentsLift_ι _ _ _)
      ((isPullback_componentsRestrict (mixedPowerValue A.left.left E₁.hom L k ⊤)
        (T := (A.markedPart hB h₀ h₁ L₀ M U ⊤).carrier k) rfl).paste_vert
          (A.isPullback_mixedPowerValue hB hc h₀ h₁ L₀ k ⊤))
  refine MorphismProperty.of_isPullback
    (isPullback_corner sqT (A.isPullback_mixedPowerValue hB hc h₀ h₁ L₀ k P)
      (rT := iT ≫ mixedRestrict α.left L (le_top : P ≤ ⊤))
      (rB := iB ≫ mixedRestrict β.left L (le_top : P ≤ ⊤))
      (r := (A.markedPart hB h₀ h₁ L₀ M U ⊤).ι.app (op k) ≫
        (mixedPowerRestrict A.left.left E₁.hom L (le_top : P ≤ ⊤)).app (op k))
      ?_ ?_ ?_ ?_) ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine Eq.trans (congrArg (iT ≫ ·) (g.mixedMap_restrict (le_top : P ≤ ⊤)).symm) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (componentsRestrict_ι _ _).symm)
  · rw [← Category.assoc, componentsLift_ι]
    exact baseConst_restrict hB hc k L le_top
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (mixedPowerValue_restrict A.left.left E₁.hom L k (le_top : P ≤ ⊤))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ _) (componentsRestrict_ι _ _).symm
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (NatTrans.congr_app (mixedPowerRestrict_snd A.left.left E₁.hom L (le_top : P ≤ ⊤)) (op k)))
  -- the marked mixed maps extend over those of the base
  have hrlp : ∀ {C₀ C₁ : SimplicialSpace.{0}} (α' : SegalAdjunction C₀ C₁),
      C₀.IsCompleteSegalSpace → C₁.IsCompleteSegalSpace → C₀.IsDiscretelyFibrant →
      C₁.IsDiscretelyFibrant → (MorphismProperty.monomorphisms SSet.{0}).rlp
        ((componentsSubcomplex _ (markedClasses α' L₀ M U (𝟙 N) ⊤)).ι ≫
          mixedRestrict α'.left L (le_top : P ≤ ⊤)) := fun α' c₀ c₁ f₀ f₁ ↦ by
    have := isIso_componentsSubcomplex_ι (huniv α')
    have h := MorphismProperty.RespectsIso.postcomp (MorphismProperty.monomorphisms SSet.{0}).rlp
      (componentsSubcomplex _ (markedClasses α' L₀ M U (𝟙 N) P)).ι _ (hext α' c₀ c₁ f₀ f₁)
    rw [componentsRestrict_ι] at h
    exact h
  exact rlp_corner iT _ (hrlp α
    (isCompleteSegalSpace_power (h₀.complete (k 0)) (h₀.isDiscretelyFibrant hB _) _)
    (isCompleteSegalSpace_power (h₁.complete (k 0)) (h₁.isDiscretelyFibrant hB _) _) hα₀ hα₁)
    (hrlp β cβ cβ hβ hβ) (kanComplex_mixedMaps hα₀ hα₁ P)
    (Canon.fibration_componentsSubcomplex_ι _ _) (componentsRestrict_ι _ _) hfib

end AdjunctionOver

end HigherFusion
