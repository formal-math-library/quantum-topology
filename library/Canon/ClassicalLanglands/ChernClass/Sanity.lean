/-
Tests for the first Chern class of a line bundle.
-/
import Canon.ClassicalLanglands.ChernClass
import Canon.ClassicalLanglands.LogDerivative.Sanity
import Canon.Lemmas.ClassicalLanglands.ChernClass.DoubledDiscBundle
import Canon.Lemmas.ClassicalLanglands.ChernClass.Criterion
import Canon.Lemmas.ClassicalLanglands.ChernClass.CoverConnecting
import Canon.Lemmas.ClassicalLanglands.ChernClass.InverseImage
import Canon.Lemmas.ClassicalLanglands.ChernClass.Product
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.SatakeTheory.CohomologyNotions.ChernClassModel
import Canon.Lemmas.SatakeTheory.CohomologyNotions.TwistMultiples

/-!
# Tests for the first Chern class

* A module has frames exactly when it is invertible.
* A bundle with a global frame, in particular the structure sheaf, has class zero.
* Isomorphic bundles have the same class.
* An isomorphism of bundles carries frames to frames.
* On two opens with frames `e`, `g e` the class is minus the connecting class of the cover times
  the class of `P ↦ P (log g)`: this fixes the sign and the normalisation.
* Every extension that splits over the frames, with splittings that differ by `P ↦ P (log g)`, gives
  the class.
* The class of a tensor product of line bundles is the sum of their classes, that of the dual the
  opposite class.
* On the formal disc with doubled origin the bundle of functions that vanish at one origin, with
  transition function `t`, has non-zero class.
* On a projective scheme the class of `𝒪(m)` is `m` times, and that of `𝒪(-m)` is `-m` times, the
  class of `𝒪(1)`. On the projective line the latter is a basis of the second cohomology.
* Along a map `f` of smooth schemes the class of `f^* L` is the inverse image of the class of `L`.
-/

namespace ClassicalLanglands.ChernClassTests

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

universe w w' u

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {L L' : X.left.Modules}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

section Trivial

variable {e : Γ(L, ⊤)} (he : IsFrame L e)

/-- The unit by which a frame differs from a global one. -/
noncomputable def frameUnit (V : X.left.affineOpens) (v : Γ(L, V.1)) (hv : IsFrame L v) :
    Γ(X.left, V.1)ˣ :=
  (IsFrame.exists_unit (he.map le_top) hv).choose

omit [CharZero k] in
/-- The frame is the global one times that unit. -/
theorem frameUnit_spec (V : X.left.affineOpens) (v : Γ(L, V.1)) (hv : IsFrame L v) :
    v = (frameUnit he V v hv : Γ(X.left, V.1)) • L.presheaf.map (homOfLE le_top).op e :=
  (IsFrame.exists_unit (he.map le_top) hv).choose_spec

/-- An operator that kills `1` lifts to the extension by means of a global frame. -/
noncomputable def globalLiftSection (U : X.left.Opens) (P : augmentationSections X U) :
    logExtensionSections X L U :=
  ⟨(fun c => logDerivative (frameUnit he c.support c.vec c.isFrame)
      (operatorAt P.1 c.support c.le), P.1), P.2, fun c d h g hg => by
    show logDerivative (frameUnit he d.support d.vec d.isFrame) _ = restrictSections X h
      (logDerivative (frameUnit he c.support c.vec c.isFrame) _) + _
    have e1 : frameUnit he d.support d.vec d.isFrame =
        g * Units.map (restrictSections X h : Γ(X.left, c.support.1) →* _)
          (frameUnit he c.support c.vec c.isFrame) := by
      refine Units.ext (((he.map (le_top : d.support.1 ≤ ⊤)) d.support.1 le_rfl).1 ?_)
      show (frameUnit he d.support d.vec d.isFrame : Γ(X.left, d.support.1)) • _ =
        (_ * _ : Γ(X.left, d.support.1)) • _
      rw [map_map_sections le_top le_rfl, ← frameUnit_spec he d.support d.vec d.isFrame, hg,
        mul_smul]
      conv_lhs => rw [frameUnit_spec he c.support c.vec c.isFrame, Scheme.Modules.map_smul,
        map_map_sections le_top h]
      rfl
    rw [e1, logDerivative_mul, add_comm,
      map_logDerivative (restrictSections X h) _ (operatorAt P.1 c.support c.le)
        (operatorAt P.1 d.support d.le) fun s =>
          P.1.2.1 ⟨c.support.1, c.le⟩ ⟨d.support.1, d.le⟩ h s]⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- The lifts are linear in the operator. -/
theorem globalLiftSection_smul (U : X.left.Opens) (Q : differentialOperatorsOn X U)
    (P : augmentationSections X U) :
    globalLiftSection he U (Q • P) = Q • globalLiftSection he U P := by
  refine Subtype.ext (Prod.ext (funext fun c => ?_) rfl)
  show logDerivative (frameUnit he c.support c.vec c.isFrame)
      (operatorAt Q c.support c.le * operatorAt P.1 c.support c.le) =
    Q.1 ⟨c.support.1, c.le⟩ (logDerivative (frameUnit he c.support c.vec c.isFrame)
      (operatorAt P.1 c.support c.le))
  exact logDerivative_mul_of_apply_one_eq_zero _ _ _ (P.2 ⟨c.support.1, c.le⟩)

/-- The lifts are additive in the operator. -/
theorem globalLiftSection_add (U : X.left.Opens) (P Q : augmentationSections X U) :
    globalLiftSection he U (P + Q) = globalLiftSection he U P + globalLiftSection he U Q := by
  refine Subtype.ext (Prod.ext (funext fun c => ?_) rfl)
  show logDerivative (frameUnit he c.support c.vec c.isFrame)
      (operatorAt P.1 c.support c.le + operatorAt Q.1 c.support c.le) =
    logDerivative (frameUnit he c.support c.vec c.isFrame) (operatorAt P.1 c.support c.le) +
      logDerivative (frameUnit he c.support c.vec c.isFrame) (operatorAt Q.1 c.support c.le)
  exact map_add _ _ _

/-- The lifts form a section of `E_L → N`. -/
noncomputable def globalLift : augmentationIdeal X ⟶ logExtension X L :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (augmentationPresheaf X).obj U)
      (Y := (logExtensionPresheaf X L).obj U)
      { toFun := globalLiftSection he U.unop
        map_add' := globalLiftSection_add he U.unop
        map_smul' := fun Q P => globalLiftSection_smul he U.unop Q P }
     naturality := fun _ => rfl }⟩

end Trivial

/-- A line bundle with a global frame has class zero. -/
theorem chernClass_eq_zero_of_isFrame (hL : HasFrames L) {e : Γ(L, ⊤)} (he : IsFrame L e) :
    chernClass X L hL = 0 := by
  let := SheafOfModules.hasExt (differentialOperatorSheaf X)
  obtain ⟨s, hs⟩ : ∃ s : (logSequence X L).X₃ ⟶ (logSequence X L).X₂,
      s ≫ (logSequence X L).g = 𝟙 (logSequence X L).X₃ :=
    ⟨globalLift he, SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))⟩
  have h0 : (logSequence_shortExact X L hL).extClass = 0 := by
    rw [← Abelian.Ext.mk₀_id_comp (logSequence_shortExact X L hL).extClass, ← hs,
      ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_second_deg_zero,
      ShortComplex.ShortExact.comp_extClass, Abelian.Ext.comp_zero]
  show (augmentationSequence_shortExact X).extClass.comp
    (logSequence_shortExact X L hL).extClass rfl = 0
  rw [h0]
  exact (augmentationSequence_shortExact X).extClass.comp_zero _ 1 2 rfl

omit [CharZero k] in
/-- The function `1` is a global frame of the structure sheaf. -/
theorem isFrame_one :
    IsFrame (X := X) (SheafOfModules.unit X.left.ringCatSheaf) (1 : Γ(X.left, ⊤)) := by
  intro W h
  show Function.Bijective fun a : Γ(X.left, W) => a * restrictSections X h 1
  simp only [map_one, mul_one]
  exact Function.bijective_id

omit [CharZero k] in
/-- The structure sheaf is a line bundle. -/
theorem hasFrames_unit : HasFrames (X := X) (SheafOfModules.unit X.left.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, _, isFrame_one⟩

/-- The class of the structure sheaf is zero. -/
theorem chernClass_unit :
    chernClass X (SheafOfModules.unit X.left.ringCatSheaf) hasFrames_unit = 0 :=
  chernClass_eq_zero_of_isFrame hasFrames_unit isFrame_one

section Isomorphism

variable (φ : L ≅ L')

omit [CharZero k] in
/-- An isomorphism carries frames to frames. -/
theorem isFrame_app {V : X.left.Opens} {v : Γ(L, V)} (hv : IsFrame L v) :
    IsFrame L' (φ.hom.app V v) := by
  intro W h
  have hbij : Function.Bijective (φ.hom.app W) :=
    ConcreteCategory.bijective_of_isIso _
  have e1 : (fun a : Γ(X.left, W) => a • L'.presheaf.map (homOfLE h).op (φ.hom.app V v)) =
      φ.hom.app W ∘ fun a : Γ(X.left, W) => a • L.presheaf.map (homOfLE h).op v := by
    funext a
    simp only [Function.comp_apply]
    rw [Scheme.Modules.Hom.app_smul]
    exact congrArg (a • ·) (ConcreteCategory.congr_hom (φ.hom.mapPresheaf.naturality
      (homOfLE h).op) v).symm
  rw [e1]
  exact hbij.comp (hv W h)

/-- The image of a frame under an isomorphism. -/
noncomputable def mapFrame {U : X.left.Opens} (c : Frame L U) : Frame L' U :=
  Frame.mk c.support c.le (φ.hom.app c.support.1 c.vec) (isFrame_app φ c.isFrame)

/-- The transport of a section of the extension along an isomorphism. -/
noncomputable def transportSection (U : X.left.Opens) (p : logExtensionSections X L' U) :
    logExtensionSections X L U :=
  ⟨(fun c => p.1.1 (mapFrame φ c), p.1.2), p.2.1, fun c d h g hg =>
    logExtensionSections_transition p.2 (mapFrame φ c) (mapFrame φ d) h g (by
      show φ.hom.app d.support.1 d.vec = _
      rw [hg, Scheme.Modules.Hom.app_smul]
      exact congrArg ((g : Γ(X.left, d.support.1)) • ·) (ConcreteCategory.congr_hom
        (φ.hom.mapPresheaf.naturality (homOfLE h).op) c.vec))⟩

/-- `E_{L'} → E_L`. -/
noncomputable def transport : logExtension X L' ⟶ logExtension X L :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (logExtensionPresheaf X L').obj U)
      (Y := (logExtensionPresheaf X L).obj U)
      { toFun := transportSection φ U.unop
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
     naturality := fun _ => rfl }⟩

include φ in
/-- Isomorphic bundles have the same class. -/
theorem chernClass_congr (hL : HasFrames L) (hL' : HasFrames L') :
    chernClass X L hL = chernClass X L' hL' := by
  let := SheafOfModules.hasExt (differentialOperatorSheaf X)
  let F : logSequence X L' ⟶ logSequence X L :=
    { τ₁ := 𝟙 (structureModule X)
      τ₂ := transport φ
      τ₃ := 𝟙 (augmentationIdeal X)
      comm₁₂ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      comm₂₃ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) }
  have h := ShortComplex.ShortExact.extClass_naturality (logSequence_shortExact X L' hL')
    (logSequence_shortExact X L hL) F
  have h' : (logSequence_shortExact X L' hL').extClass =
      (logSequence_shortExact X L hL).extClass :=
    ((Abelian.Ext.comp_mk₀_id _).symm.trans h).trans (Abelian.Ext.mk₀_id_comp _)
  exact (congrArg (fun e => (augmentationSequence_shortExact X).extClass.comp e rfl) h').symm

end Isomorphism

section Tensor

omit [CharZero k] in
/-- A module has frames exactly when it is invertible. -/
theorem hasFrames_iff_isInvertible : HasFrames L ↔ L.IsInvertible :=
  ⟨Scheme.Modules.isInvertible_of_isGenerator, fun h => h.exists_isGenerator⟩

/-- The class of a product of line bundles is the sum: any product that takes frames to frames. -/
theorem chernClass_product {L'' : X.left.Modules}
    (β : ∀ V : X.left.Opens, Γ(L, V) → Γ(L', V) → Γ(L'', V))
    (hmap : ∀ {V W : X.left.Opens} (h : W ≤ V) (a : Γ(L, V)) (b : Γ(L', V)),
      L''.presheaf.map (homOfLE h).op (β V a b) =
        β W (L.presheaf.map (homOfLE h).op a) (L'.presheaf.map (homOfLE h).op b))
    (hsmul : ∀ {V : X.left.Opens} (r s : Γ(X.left, V)) (a : Γ(L, V)) (b : Γ(L', V)),
      β V (r • a) (s • b) = (r * s) • β V a b)
    (hframe : ∀ {V : X.left.Opens} (a : Γ(L, V)) (b : Γ(L', V)),
      IsFrame L a → IsFrame L' b → IsFrame L'' (β V a b))
    (hL : HasFrames L) (hL' : HasFrames L') (hL'' : HasFrames L'') :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X L'' hL'' = chernClass X L hL + chernClass X L' hL' :=
  chernClass_eq_add (IsFramePairing.mk hmap hsmul hframe) hL hL' hL''

/-- **The class of a tensor product is the sum of the classes.** -/
theorem chernClass_tensorObj (hL : HasFrames L) (hL' : HasFrames L')
    (h : HasFrames (Scheme.Modules.tensorObj L L')) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X (Scheme.Modules.tensorObj L L') h = chernClass X L hL + chernClass X L' hL' :=
  chernClass_product (fun _ s t => Scheme.Modules.tmul s t)
    (fun h s t => Scheme.Modules.res_tmul h s t)
    (fun _ _ _ _ => by
      rw [Scheme.Modules.smul_tmul_left, Scheme.Modules.tmul_smul_right, smul_smul])
    (fun _ _ hs ht => Scheme.Modules.IsGenerator.tmul hs ht) hL hL' h

/-- **The class of the dual is the opposite class.** -/
theorem chernClass_dual (hL : HasFrames L) (h : HasFrames (Scheme.Modules.dual L)) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X (Scheme.Modules.dual L) h = -chernClass X L hL := by
  have hT : HasFrames (Scheme.Modules.tensorObj L (Scheme.Modules.dual L)) :=
    hasFrames_iff_isInvertible.2 (Scheme.Modules.IsInvertible.tensorObj
      (hasFrames_iff_isInvertible.1 hL) (hasFrames_iff_isInvertible.1 h))
  have := Scheme.Modules.isIso_dualEval (hasFrames_iff_isInvertible.1 hL).exists_frame
  exact eq_neg_of_add_eq_zero_right ((chernClass_tensorObj hL h hT).symm.trans
    ((chernClass_congr (asIso (Scheme.Modules.dualEval L)) hT hasFrames_unit).trans
      chernClass_unit))

end Tensor

section Normalisation

open LanglandsStatement

attribute [local instance] SheafOfModules.hasExt

set_option synthInstance.maxHeartbeats 400000 in
/-- On the union of two opens with frames `e` and `e' = g e` the class is minus the connecting class
of the cover times the augmentation extension pushed out by `P ↦ P (log g)`, with coefficient
one. -/
theorem chernClass_union_eq (hL : HasFrames L) {U V : X.left.Opens} {e : Γ(L, U)} {e' : Γ(L, V)}
    (he : IsFrame L e) (he' : IsFrame L e') :
    ∃ φ : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ structureModule X,
      (∀ (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ),
        L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
            (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e →
          ∀ s : (sectionsSupportedIn (augmentationIdeal X) (U ⊓ V)).val.obj (op W.1),
            φ.val.app (op W.1) s = logDerivative g (operatorAt s.1.1 W le_rfl)) ∧
      (Abelian.Ext.mk₀ (sectionsSupportedInι (structureModule X) (U ⊔ V))).comp
          (chernClass X L hL) (zero_add 2) =
        -((LanglandsStatement.shortExact_mayerVietoris U V (structureModule X)).extClass.comp
          ((((augmentationSequence_shortExact X).map_of_exact
            (sectionsSupportedInFunctor (U ⊓ V))).extClass).comp (Abelian.Ext.mk₀ φ) (add_zero 1))
          rfl) :=
  ⟨frameTransition he hL he', frameTransition_app he hL he', ι_comp_chernClass hL he he'⟩

/-- On `U ∩ V` the map `φ` takes an operator `P` that kills `1` to `P (log g)`, where
`e' = g e`. -/
def IsTransition {U V : X.left.Opens} (e : Γ(L, U)) (e' : Γ(L, V))
    (φ : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ structureModule X) : Prop :=
  ∀ (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ),
    L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
        (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e →
      ∀ s : (sectionsSupportedIn (augmentationIdeal X) (U ⊓ V)).val.obj (op W.1),
        φ.val.app (op W.1) s = logDerivative g (operatorAt s.1.1 W le_rfl)

set_option synthInstance.maxHeartbeats 400000 in
/-- The connecting class of the cover of `U ∪ V` by `U` and `V`, times the augmentation extension
pushed out by `φ`. -/
noncomputable def coverClass {U V : X.left.Opens}
    (φ : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ structureModule X) :
    Abelian.Ext (sectionsSupportedIn (structureModule X) (U ⊔ V)) (structureModule X) 2 :=
  (LanglandsStatement.shortExact_mayerVietoris U V (structureModule X)).extClass.comp
    ((((augmentationSequence_shortExact X).map_of_exact
      (sectionsSupportedInFunctor (U ⊓ V))).extClass).comp (Abelian.Ext.mk₀ φ) (add_zero 1)) rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- On the union of two opens with frames `e` and `e' = g e` the class is minus the class that the
cover gives to `P ↦ P (log g)`. -/
theorem chernClass_union (hL : HasFrames L) {U V : X.left.Opens} {e : Γ(L, U)} {e' : Γ(L, V)}
    (he : IsFrame L e) (he' : IsFrame L e') :
    ∃ φ, IsTransition e e' φ ∧ (Abelian.Ext.mk₀ (sectionsSupportedInι (structureModule X)
      (U ⊔ V))).comp (chernClass X L hL) (zero_add 2) = -coverClass φ :=
  chernClass_union_eq hL he he'

/-- An extension of the operators that kill `1` by `O_X` gives the class of `L` as soon as it splits
over the frames of `L` and two splittings differ by `P ↦ P (log g)`, `g` the change of frame. -/
theorem chernClass_eq_of_splittings {E : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : HasFrames L) {i : structureModule X ⟶ E} {p : E ⟶ augmentationIdeal X} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact)
    {s : ∀ c : Frame L ⊤, (augmentationIdeal X).val.obj (op c.support.1) ⟶
      E.val.obj (op c.support.1)} (hs : IsLogSplitting i p s) :
    chernClass X L hL = (augmentationSequence_shortExact X).extClass.comp hS.extClass rfl :=
  chernClass_eq_of_isLogSplitting hL hS hs

end Normalisation

section DoubledDisc

open DoubledDisc

variable (k)

omit [CharZero k] in
/-- The functions that vanish at one origin form a line bundle. -/
theorem hasFrames_vanishing : HasFrames (vanishing k) := by
  intro x
  rcases eq_origin_or_mem k x with ⟨b, rfl⟩ | hw
  · cases b
    · exact ⟨_, origin_mem k false, _, isFrame_oneSection k⟩
    · exact ⟨_, origin_mem k true, _, isFrame_coordinateSection k⟩
  · exact ⟨_, overlap_le k false hw, _, isFrame_oneSection k⟩

/-- On the disc with doubled origin the bundle with transition function `t` has non-zero class:
`1/t` has a residue. -/
theorem chernClass_vanishing_ne_zero (hL : HasFrames (vanishing k)) :
    chernClass (space k) (vanishing k) hL ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := isUnit_coordinate k
  obtain ⟨a, b, z, e⟩ := exists_of_chernClass_eq_zero (space k) (vanishing k) hL h0
    (Frame.mk (chartOpen k false) le_top (oneSection k) (isFrame_oneSection k))
    (Frame.mk (chartOpen k true) le_top (coordinateSection k) (isFrame_coordinateSection k))
    (origin k false) (origin k true) (origin_mem k false) (origin_mem k true)
    (fun _ h => chartOpen_le k h) (fun _ h => chartOpen_le k h) (overlap k)
    (overlap_le k false) (overlap_le k true) g
    (Subtype.ext (by
      show restrictSections (space k) (overlap_le k true) (coordinate k) =
        (g : Γ((space k).left, (overlap k).1)) * restrictSections (space k) (overlap_le k false) 1
      rw [map_one, mul_one, hg]))
    (ddt k) (ddt_mem k)
  have hop : operatorAt (ddt k) (overlap k) le_top =
      LogDerivativeTests.ofDerivation (ddtOn (k := k) (overlap k).1) := Subtype.ext rfl
  rw [hop, LogDerivativeTests.logDerivative_derivation, Units.inv_mul_eq_iff_eq_mul] at e
  have e' := congrArg (expansion k (overlap k).1 le_rfl) e
  rw [map_mul, map_add, map_sub] at e'
  have h1 : expansion k (overlap k).1 le_rfl (g : Γ((space k).left, (overlap k).1)) =
      algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X := by
    rw [hg, expansion_restrict, expansion_chartOpen, chartFun_coordinate]
  have h2 : expansion k (overlap k).1 le_rfl
      (ddtOn (overlap k).1 (g : Γ((space k).left, (overlap k).1))) = 1 := by
    refine (expansion_ddtSection le_rfl _).trans ?_
    rw [h1, deriv_algebraMap, PowerSeries.derivative_X, map_one]
  have h3 : expansion k (overlap k).1 le_rfl ((ddt k).1 ⟨(overlap k).1, le_top⟩ z) =
      deriv k (expansion k (overlap k).1 le_rfl z) := expansion_ddtSection le_rfl z
  rw [h1, h2, h3] at e'
  refine residue_false k (chartFun k false a) (chartFun k true b)
    (expansion k (overlap k).1 le_rfl z) (e'.trans ?_)
  congr 3
  · exact (expansion_restrict le_rfl (overlap_le k false) a).trans (expansion_chartOpen k false a)
  · exact (expansion_restrict le_rfl (overlap_le k true) b).trans (expansion_chartOpen k true b)

/-- The functions that vanish at one origin form a line bundle whose class is not zero. -/
theorem exists_chernClass_vanishing_ne_zero :
    ∃ hL : HasFrames (vanishing k), chernClass (space k) (vanishing k) hL ≠ 0 :=
  ⟨hasFrames_vanishing k, chernClass_vanishing_ne_zero k _⟩

end DoubledDisc

section Twist

open SatakeTheory

attribute [local instance] SheafOfModules.hasExt

/-- **On a projective scheme the class of `𝒪(m)` is `m` times the class of `𝒪(1)`.** -/
theorem chernClass_twist (D : ProjectiveChartData X.hom) (m : ℕ) :
    chernClass X (D.twist m) (hasFrames_twist D m) =
      m • chernClass X (D.twist 1) (hasFrames_twist D 1) :=
  SatakeTheory.chernClass_twist D m

/-- The class of `𝒪(-m)` is `-m` times the class of `𝒪(1)`. -/
theorem chernClass_negTwist (D : ProjectiveChartData X.hom) (m : ℕ) :
    chernClass X (D.negTwist m) (hasFrames_negTwist D m) =
      -(m • chernClass X (D.twist 1) (hasFrames_twist D 1)) :=
  (SatakeTheory.chernClass_negTwist D m).trans (congrArg Neg.neg (SatakeTheory.chernClass_twist D m))

/-- On the projective line the class of `𝒪(1)` is a basis of the second cohomology. -/
theorem bijective_smul_chernClass_projectiveLine (k : Type u) [Field k] [CharZero k] :
    Function.Bijective fun a : k => a • chernClass (projectiveLine k)
      ((projectiveLineCharts k).twist 1) (hasFrames_twist (projectiveLineCharts k) 1) :=
  bijective_smul_chernClass_twist k one_ne_zero

/-- On the projective line the class of `𝒪(m)` is not zero for `m ≠ 0`. -/
theorem chernClass_projectiveLine_ne_zero (k : Type u) [Field k] [CharZero k] {m : ℕ}
    (hm : m ≠ 0) :
    chernClass (projectiveLine k) ((projectiveLineCharts k).twist m)
      (hasFrames_twist (projectiveLineCharts k) m) ≠ 0 :=
  chernClass_twist_ne_zero k hm

end Twist

section InverseImage

open LanglandsSatake

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] {M : Y.left.Modules}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

attribute [local instance] SheafOfModules.hasExt

/-- Along a map `f` of smooth schemes the class of the inverse image `f^* M` of a line bundle is the
inverse image of the class of `M`, through `Lf^* O_Y ≅ O_X`. -/
theorem chernClass_inverseImage (f : X ⟶ Y) (hM : HasFrames M) :
    ShiftedHom.map (chernClass Y M hM).hom (derivedInverseImage f) ≫
        (derivedInverseImageStructureModuleIso f).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso f).hom ≫
        (chernClass X ((Scheme.Modules.pullback f.left).obj M) (hM.pullback f)).hom :=
  map_chernClass_pullback f hM

end InverseImage

end ClassicalLanglands.ChernClassTests
