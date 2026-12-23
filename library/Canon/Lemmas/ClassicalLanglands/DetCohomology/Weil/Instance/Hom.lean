import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Hom
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Bundle

/-!
# Change of the base of boxes

A map `φ : S' → S` carrying an affine `V'` into an affine `V` changes the base of the charts, the
bundles and the twists of the boxes over `V` to those over `V'`, given maps of the five modules
compatible with restriction, products and wedges.

## Main definitions

* `AlgebraicGeometry.DetCohomology.BoxMap`.
* `AlgebraicGeometry.DetCohomology.boxChartsHom`, `AlgebraicGeometry.DetCohomology.boxBundleHom`,
  `AlgebraicGeometry.DetCohomology.boxTwistedHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {V : S.left.Opens} {V' : S'.left.Opens}
  (h : V' ≤ φ.left ⁻¹ᵁ V)

/-- The map of functions on boxes. -/
abbrev boxFun (U : X.Opens) : Γ(Total f S, box f S U V) →+* Γ(Total f S', box f S' U V') :=
  ((totalMap f φ).appLE (box f S U V) (box f S' U V') (box_le_preimage_totalMap φ U h)).hom

/-- The functions on `V'` as an algebra over those on `V`. -/
abbrev baseAlgebra : Algebra Γ(S.left, V) Γ(S'.left, V') :=
  (φ.left.appLE V V' h).hom.toAlgebra

/-- The functions on a box over `V'` as an algebra over those on `V`. -/
abbrev boxBaseAlgebra (U : X.Opens) : Algebra Γ(S.left, V) Γ(Total f S', box f S' U V') :=
  ((algebraMap Γ(S'.left, V') Γ(Total f S', box f S' U V')).comp
    (φ.left.appLE V V' h).hom).toAlgebra

theorem boxBase_isScalarTower (U : X.Opens) :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h U
    IsScalarTower Γ(S.left, V) Γ(S'.left, V') Γ(Total f S', box f S' U V') :=
  letI := baseAlgebra φ h
  letI := boxBaseAlgebra (f := f) φ h U
  .of_algebraMap_eq' rfl

/-- Maps of functions commute with the functions on the bases. -/
theorem boxFun_algebraMap (U : X.Opens) (a : Γ(S.left, V)) :
    boxFun (f := f) φ h U (algebraMap Γ(S.left, V) Γ(Total f S, box f S U V) a) =
      algebraMap Γ(S'.left, V') Γ(Total f S', box f S' U V') (φ.left.appLE V V' h a) := by
  refine ConcreteCategory.congr_hom (?_ :
    (pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V) ≫
        (totalMap f φ).appLE (box f S U V) (box f S' U V') (box_le_preimage_totalMap φ U h) =
      φ.left.appLE V V' h ≫
        (pullback.snd f S'.hom).appLE V' (box f S' U V') (box_le_preimage U V')) a
  simp only [Scheme.Hom.appLE_comp_appLE, (isPullback_totalMap φ).w]

/-- Maps of functions commute with functions from the curve. -/
theorem boxFun_appLE_fst (U : X.Opens) (a : Γ(X, U)) :
    boxFun φ h U ((pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V) a) =
      (pullback.fst f S'.hom).appLE U (box f S' U V') (box_le_preimage_fst U V') a := by
  refine ConcreteCategory.congr_hom (?_ :
    (pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V) ≫
        (totalMap f φ).appLE (box f S U V) (box f S' U V') (box_le_preimage_totalMap φ U h) =
      (pullback.fst f S'.hom).appLE U (box f S' U V') (box_le_preimage_fst U V')) a
  simp only [Scheme.Hom.appLE_comp_appLE]
  have : totalMap f φ ≫ pullback.fst f S.hom = pullback.fst f S'.hom := pullback.lift_fst _ _ _
  simp only [this]

/-- Maps of functions commute with restriction. -/
theorem boxFun_resFunBox {U U' : X.Opens} (hU : U' ≤ U) (b : Γ(Total f S, box f S U V)) :
    boxFun φ h U' (resFunBox hU b) = resFunBox hU (boxFun φ h U b) := by
  refine ConcreteCategory.congr_hom (?_ :
    (Total f S).presheaf.map (homOfLE (box_mono (f := f) (S := S) (V' := V) hU le_rfl)).op ≫
        (totalMap f φ).appLE (box f S U' V) (box f S' U' V') (box_le_preimage_totalMap φ U' h) =
      (totalMap f φ).appLE (box f S U V) (box f S' U V') (box_le_preimage_totalMap φ U h) ≫
        (Total f S').presheaf.map (homOfLE (box_mono (f := f) (S := S') (V' := V') hU le_rfl)).op) b
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The maps of sections of a module on the boxes over `V` to those of a module on the boxes over
`V'`: semilinear changes of base commuting with restriction. -/
structure BoxMap (M : (Total f S).Modules) (M' : (Total f S').Modules) where
  /-- The maps. -/
  toHom : ∀ U : X.Opens, Γ(M, box f S U V) →+ Γ(M', box f S' U V')
  res : ∀ {U U' : X.Opens} (hU : U' ≤ U) m,
    toHom U' (resSec M (box_mono hU le_rfl) m) = resSec M' (box_mono hU le_rfl) (toHom U m)
  isBaseChange : ∀ U : X.Opens, IsAffineOpen U → (boxFun (f := f) φ h U).IsBaseChangeMap (toHom U)

variable {φ h} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')

/-- The sections on a box change base along the bases. -/
theorem BoxMap.isBaseChange_base {M : (Total f S).Modules} {M' : (Total f S').Modules}
    (j : BoxMap φ h M M') {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') :
    (φ.left.appLE V V' h).hom.IsBaseChangeMap (j.toHom U) :=
  CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_box φ hU hV hV' h).flip
    (j.isBaseChange U hU)

/-- The semilinear map of a box map over the bases. -/
def BoxMap.lin {M : (Total f S).Modules} {M' : (Total f S').Modules}
    (j : BoxMap φ h M M') {U : X.Opens} (hU : IsAffineOpen U) :
    letI := boxBaseAlgebra (f := f) φ h U
    letI : Module Γ(S.left, V) (boxObj M' U V').carrier := Weil.Obj.moduleBase (boxObj M' U V')
    (boxObj M U V).carrier →ₗ[Γ(S.left, V)] (boxObj M' U V').carrier :=
  letI := boxBaseAlgebra (f := f) φ h U
  letI : Module Γ(S.left, V) (boxObj M' U V').carrier := Weil.Obj.moduleBase (boxObj M' U V')
  { toFun := j.toHom U
    map_add' := map_add _
    map_smul' := fun a m => by
      refine ((j.isBaseChange U hU).map_smul
        (algebraMap Γ(S.left, V) Γ(Total f S, box f S U V) a) m).trans ?_
      rw [boxFun_algebraMap]
      rfl }

/-- Sections on a chart map to sections spanning the new ones. -/
theorem BoxMap.spans {M : (Total f S).Modules} {M' : (Total f S').Modules}
    (j : BoxMap φ h M M') {U U' : X.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U')
    (hle : U' ≤ U) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') :
    letI := boxBaseAlgebra (f := f) φ h U'
    Weil.Spans Γ(S'.left, V') (j.lin hU') (chartSections V M hle : Set (boxObj M U' V).carrier)
      (chartSections V' M' hle : Set (boxObj M' U' V').carrier) := by
  let := boxBaseAlgebra (f := f) φ h U'
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨j.toHom U m, (j.res hle m).symm⟩
  · rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span Γ(S'.left, V') (Set.range (j.toHom U)) :=
      (j.isBaseChange_base hU hV hV').span_range.ge Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, ⟨y, rfl⟩, j.res hle y⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c x _ hx =>
      rw [show resSec M' (box_mono hle le_rfl) (c • x) = c • resSec M' (box_mono hle le_rfl) x from
        resSec_box_smul _ c x]
      exact Submodule.smul_mem _ c hx

variable [IsIntegral X] (C : TwoChartCover f)

omit [IsIntegral X] in
/-- The overlap of two charts is affine. -/
theorem isAffineOpen_overlap : IsAffineOpen (C.U₀ ⊓ C.U₁) :=
  C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t

/-- The map of functions on the overlaps, linear over the old base. -/
def boxFunAlgHom (U : X.Opens) :
    letI := boxBaseAlgebra (f := f) φ h U
    Γ(Total f S, box f S U V) →ₐ[Γ(S.left, V)] Γ(Total f S', box f S' U V') :=
  letI := boxBaseAlgebra (f := f) φ h U
  { boxFun φ h U with commutes' := boxFun_algebraMap φ h U }

omit [IsIntegral X] in
/-- Functions on a chart map to functions spanning the new ones. -/
theorem spans_boxFun {U U' : X.Opens} (hU : IsAffineOpen U) (hle : U' ≤ U)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') :
    letI := boxBaseAlgebra (f := f) φ h U'
    Weil.Spans Γ(S'.left, V') (boxFunAlgHom (φ := φ) (h := h) U')
      ((resFunBox (f := f) (V := V) hle).range : Set Γ(Total f S, box f S U' V))
      ((resFunBox (f := f) (V := V') hle).range : Set Γ(Total f S', box f S' U' V')) := by
  let := boxBaseAlgebra (f := f) φ h U'
  have hb : (φ.left.appLE V V' h).hom.IsBaseChangeMap (boxFun (f := f) φ h U).toAddMonoidHom :=
    CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_box φ hU hV hV' h).flip
      (RingHom.isBaseChangeMap_self _)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨boxFun φ h U m, (boxFun_resFunBox φ h hle m).symm⟩
  · rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span Γ(S'.left, V') (Set.range (boxFun (f := f) φ h U)) :=
      hb.span_range.ge Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, ⟨y, rfl⟩, boxFun_resFunBox φ h hle y⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c x _ hx =>
      change resFunBox hle (c • x) ∈ _
      rw [_root_.map_smul]
      exact Submodule.smul_mem _ c hx

/-- The change of base of the charts of boxes. -/
def boxChartsHom :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
    haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
    (boxCharts (S := S) C hV).Hom Γ(S'.left, V') (boxCharts (S := S') C hV') :=
  letI := baseAlgebra φ h
  letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
  haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
  { φ := boxFunAlgHom (C.U₀ ⊓ C.U₁)
    isBaseChange :=
      RingHom.IsBaseChangeMap.isBaseChange rfl _ (fun _ => rfl)
        (CommRingCat.isBaseChangeMap_comp_of_isPushout
          (isPushout_box φ (isAffineOpen_overlap C) hV hV' h).flip
          (RingHom.isBaseChangeMap_self _))
    map_t := boxFun_appLE_fst φ h _ _
    zero := spans_boxFun C.isAffineOpen₀ inf_le_left hV hV'
    infty := spans_boxFun C.isAffineOpen₁ inf_le_right hV hV' }

/-- The map of the sections on the overlaps. -/
def BoxMap.baseMap {M : (Total f S).Modules} {M' : (Total f S').Modules}
    (j : BoxMap φ h M M') {U : X.Opens} (hU : IsAffineOpen U) :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h U
    haveI := boxBase_isScalarTower (f := f) φ h U
    Weil.BaseMap Γ(S'.left, V') (boxFunAlgHom (φ := φ) (h := h) U) (boxObj M U V)
      (boxObj M' U V') :=
  letI := baseAlgebra φ h
  letI := boxBaseAlgebra (f := f) φ h U
  haveI := boxBase_isScalarTower (f := f) φ h U
  letI : Module Γ(S.left, V) (boxObj M' U V').carrier := Weil.Obj.moduleBase (boxObj M' U V')
  haveI : IsScalarTower Γ(S.left, V) Γ(S'.left, V') (boxObj M' U V').carrier :=
    Weil.Obj.isScalarTower_base (boxObj M' U V')
  { toLin := j.lin hU
    map_smul := (j.isBaseChange U hU).map_smul
    isBaseChange :=
      RingHom.IsBaseChangeMap.isBaseChange rfl _ (fun _ => rfl) (j.isBaseChange_base hU hV hV') }

variable {r : ℕ} {E L : (Total f S).Modules} {E' L' : (Total f S').Modules}

/-- The change of base of bundles on boxes. -/
def boxBundleHom (jE : BoxMap φ h E E')
    (jK : BoxMap φ h (Scheme.Modules.det E r) (Scheme.Modules.det E' r))
    (hwedge : ∀ (U : X.Opens) (v : Fin r → Γ(E, box f S U V)),
      jK.toHom U (wedge (exteriorPower.ιMulti _ r v)) =
        wedge (exteriorPower.ιMulti _ r fun i => jE.toHom U (v i))) :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
    haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
    Weil.Bundle.Hom (boxChartsHom (h := h) hV hV' C) (boxBundle C hV E r) (boxBundle C hV' E' r) :=
  letI := baseAlgebra φ h
  letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
  haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
  { mapE := jE.baseMap hV hV' (isAffineOpen_overlap C)
    mapK := jK.baseMap hV hV' (isAffineOpen_overlap C)
    map_α := hwedge _
    zero := jE.spans C.isAffineOpen₀ (isAffineOpen_overlap C) inf_le_left hV hV'
    infty := jE.spans C.isAffineOpen₁ (isAffineOpen_overlap C) inf_le_right hV hV' }

/-- The change of base of twists on boxes. -/
def boxTwistedHom (hE : E.IsLocallyFreeOfRank r) (hL : L.IsInvertible)
    (hE' : E'.IsLocallyFreeOfRank r) (hL' : L'.IsInvertible) (jE : BoxMap φ h E E')
    (jK : BoxMap φ h (Scheme.Modules.det E r) (Scheme.Modules.det E' r))
    (hwedge : ∀ (U : X.Opens) (v : Fin r → Γ(E, box f S U V)),
      jK.toHom U (wedge (exteriorPower.ιMulti _ r v)) =
        wedge (exteriorPower.ιMulti _ r fun i => jE.toHom U (v i)))
    (jL : BoxMap φ h L L') (jX : BoxMap φ h (tensorObj E L) (tensorObj E' L'))
    (jZ : BoxMap φ h (tensorObj (Scheme.Modules.det E r) L)
      (tensorObj (Scheme.Modules.det E' r) L'))
    (hX : ∀ (U : X.Opens) v y, jX.toHom U (tmul v y) = tmul (jE.toHom U v) (jL.toHom U y))
    (hZ : ∀ (U : X.Opens) z y, jZ.toHom U (tmul z y) = tmul (jK.toHom U z) (jL.toHom U y)) :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
    haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
    Weil.Twisted.Hom (boxBundleHom hV hV' C jE jK hwedge) (boxTwisted C hV hE hL)
      (boxTwisted C hV' hE' hL') :=
  letI := baseAlgebra φ h
  letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
  haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
  { mapY := jL.baseMap hV hV' (isAffineOpen_overlap C)
    mapX := jX.baseMap hV hV' (isAffineOpen_overlap C)
    mapZ := jZ.baseMap hV hV' (isAffineOpen_overlap C)
    map_β := hX _
    map_γ := hZ _
    zero := jL.spans C.isAffineOpen₀ (isAffineOpen_overlap C) inf_le_left hV hV'
    infty := jL.spans C.isAffineOpen₁ (isAffineOpen_overlap C) inf_le_right hV hV' }

end AlgebraicGeometry.DetCohomology
