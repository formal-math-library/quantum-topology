import Canon.CobordismProgram.Wall.Proofs.Overlap.Empty
import Canon.CobordismProgram.Wall.Proofs.Overlap.WallPieces
import Canon.CobordismProgram.Wall.Proofs.Sides.Evaluation

/-!
# The tilted products over convex sets of colours that avoid the wall

Colours whose last entry is not zero avoid the wall, so the bordisms over a convex set of them
lie on the two sides of the wall and split into the parts on each.  On a side both ends of the
tilted products are framed bordisms, and the translated point goes to a shear of the translated
point.  So when framed field theories in both dimensions are objects, targets with duals see the
tilted products over such a set as an equivalence.

## Main definitions

* `CobordismProgram.Walls.sideColour U r`, `sideBandColour U r`: the conditions on one side.
* `CobordismProgram.Walls.graphSide`, `dropSide`: framed and sliced bordisms on one side.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_wallBandPart_of_last_ne_zero`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism Matrix
open CobordismLow (Local.IsLocal Local.Sub Local.Sub.homOfLE Local.Sub.inter Local.model
  Opens.value objectIndex)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast suspFrame LastTimes slicedType)
open CobordismGeneral.Values (graphVector readSub shear shearVector)
open CobordismGeneral.Assembly (framesPoint)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ} (U : Set (Fin (k + 1) → ℝ)) (r : ℝ)

/-- A colour in the set, on a side. -/
def sideColour (x : ℝ) (b : Fin (k + 1) → ℝ) : Prop :=
  wallColour x b ∈ U ∧ 0 < r * x

/-- A colour without the height in the set, on a side. -/
def sideBandColour (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Prop :=
  bandColour x b ∈ U ∧ 0 < r * x

/-- Places on a side. -/
def onSidePlace {n : ℕ} (z : Canon.Bordism.Ambient n × (frameType n n).Value) : Prop :=
  0 < r * wallCoord z.1

/-- The framed bordisms on a side cross the wall nowhere. -/
theorem placeSub_onSidePlace (n : ℕ) :
    placeSub (frameType n n) isShapeProperty_isTransverse (onSidePlace r) =
      sideOf (frameType n n) r :=
  Local.Sub.ext fun {d L} z ↦ ⟨fun h p ↦ h.2 p, fun h ↦ ⟨fun p hp h0 ↦ by
    have h' : 0 < r * wallCoord p.1 := h ⟨p, hp⟩
    rw [h0, mul_zero] at h'
    exact absurd h' (lt_irrefl 0), fun p ↦ h p⟩⟩

/-- Sliced bordisms on a side cross the wall nowhere. -/
theorem placeSub_graphPlace_onSidePlace {n : ℕ} (a : Fin (n + 1))
    (K : ℝ → (Fin (n + 1) → ℝ) → Prop) :
    placeSub (slicedType n) isShapeProperty_isTransverse (GraphPlace a (onSidePlace r) K) =
      slicedWallSubOn fun x b ↦ K x b ∧ 0 < r * x := by
  refine Eq.trans ?_ (slicePlaceSub_eq _)
  refine congrArg (placeSub (slicedType n) isShapeProperty_isTransverse)
    (funext fun z ↦ propext ⟨fun h ↦ ⟨fun h0 ↦ ?_, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩)
  have h' : 0 < r * wallCoord z.1 := h.2
  rw [h0, mul_zero] at h'
  exact absurd h' (lt_irrefl 0)

section Graphs

variable {n : ℕ} (a : Fin (n + 1)) (K : ℝ → (Fin (n + 1) → ℝ) → Prop)
  (hK : ∀ x b, K x b → b a ≠ 0)
  (b₀ : C({z : Canon.Bordism.Ambient n × (frameType n n).Value // onSidePlace r z},
    Fin (n + 1) → ℝ))
  (hb₀ : ∀ z, K (wallCoord z.1.1) (b₀ z))

/-- The sliced bordisms on a side of framed ones, over chosen last times. -/
def graphSide : (sideOf (frameType n n) r).toDiagram ⟶
    (slicedWallSubOn fun x b ↦ K x b ∧ 0 < r * x).toDiagram :=
  Local.Sub.homOfLE (placeSub_onSidePlace r n).ge ≫
    graphPlaceMap a (onSidePlace r) K isShapeProperty_isTransverse hK b₀ hb₀ ≫
      Local.Sub.homOfLE (placeSub_graphPlace_onSidePlace r a K).le

/-- The framed bordisms on a side of sliced ones. -/
def dropSide : (slicedWallSubOn fun x b ↦ K x b ∧ 0 < r * x).toDiagram ⟶
    (sideOf (frameType n n) r).toDiagram :=
  Local.Sub.homOfLE (placeSub_graphPlace_onSidePlace r a K).ge ≫
    dropPlaceMap a (onSidePlace r) K isShapeProperty_isTransverse hK ≫
      Local.Sub.homOfLE (placeSub_onSidePlace r n).le

/-- An inclusion of equal subdiagrams is local. -/
theorem isLocal_homOfLE_of_eq {N : ℕ} {F : CobordismLow.Local.Diagram N} {s t : Local.Sub F}
    (hle : s ≤ t) (e : s = t) : Local.IsLocal (Local.Sub.homOfLE hle) := by
  subst e
  exact CobordismLow.Local.isLocal_of_isIso (𝟙 s.toDiagram)

variable (hconv : ∀ x, Convex ℝ {b | K x b})

include hconv in
/-- The graphs are local over a convex condition. -/
theorem isLocal_graphSide : Local.IsLocal (graphSide r a K hK b₀ hb₀) :=
  (isLocal_homOfLE_of_eq _ (placeSub_onSidePlace r n).symm).comp
    ((CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_graphPlaceMap_app a
      (onSidePlace r) K isShapeProperty_isTransverse hK b₀ hb₀ hconv)).comp
        (isLocal_homOfLE_of_eq _ (placeSub_graphPlace_onSidePlace r a K)))

include b₀ hb₀ hconv in
/-- Dropping is local over a convex condition. -/
theorem isLocal_dropSide : Local.IsLocal (dropSide r a K hK) :=
  (isLocal_homOfLE_of_eq _ (placeSub_graphPlace_onSidePlace r a K).symm).comp
    ((isLocal_dropPlaceMap a (onSidePlace r) K isShapeProperty_isTransverse hK b₀ hb₀ hconv).comp
      (isLocal_homOfLE_of_eq _ (placeSub_onSidePlace r n)))

end Graphs

variable (ε : ℝ) (h : ε ≠ 0)

/-- The tilted products keep sides. -/
theorem mapsInto_wallBand_side :
    Local.Sub.MapsInto (wallBand k ε h) (readSub (slicedWallSubOn (sideColour U r)))
      (slicedWallSubOn (sideBandColour U r)) := by
  intro d L z hz
  obtain ⟨h₁, h₂, h₃⟩ := mapsInto_wallBand ε h U z ⟨hz.1, hz.2.1, fun q ↦ (hz.2.2 q).1⟩
  exact ⟨h₁, h₂, fun p ↦ ⟨h₃ p, (hz.2.2 (CobordismGeneral.Slices.suspBase
    (k := fun i : Fin (k + 1) ↦ (d.2.unop i).len)
    (z : StructuredFamily (fieldStructure (slicedType k)) _
      (fun j : Fin k ↦ (d.2.unop j.castSucc).len) L.unop).family p)).2⟩⟩

/-- The tilted products on one side. -/
def wallBandSide : (readSub (slicedWallSubOn (sideColour U r))).toDiagram ⟶
    (slicedWallSubOn (sideBandColour U r)).toDiagram :=
  Local.Sub.restrictMap (wallBand k ε h) _ _ (mapsInto_wallBand_side U r ε h)

/-- The last times over a colour at a place off the wall. -/
def colourLift {n : ℕ} (u : Fin (k + 1) → ℝ) :
    C({z : Canon.Bordism.Ambient n × (frameType n n).Value // onSidePlace r z},
      Fin (k + 1) → ℝ) :=
  ⟨fun z ↦ Fin.snoc (fun i : Fin k ↦ u i.castSucc)
      (u (Fin.last k) / (wallCoord z.1.1 * wallCoord z.1.1)),
    Continuous.finSnoc continuous_const <| by
      have hx : Continuous fun z : {z : Canon.Bordism.Ambient n × (frameType n n).Value //
          onSidePlace r z} ↦ wallCoord z.1.1 :=
        (continuous_apply 0).comp (continuous_fst.comp
          (continuous_fst.comp continuous_subtype_val))
      refine continuous_const.div (hx.mul hx) fun z e ↦ ?_
      have h' : 0 < r * wallCoord z.1.1 := z.2
      rw [mul_self_eq_zero.1 e, mul_zero] at h'
      exact lt_irrefl 0 h'⟩

/-- Their colour is the given one. -/
theorem wallColour_colourLift {n : ℕ} (u : Fin (k + 1) → ℝ)
    (z : {z : Canon.Bordism.Ambient n × (frameType n n).Value // onSidePlace r z}) :
    wallColour (wallCoord z.1.1) (colourLift r u z) = u := by
  have hx : wallCoord z.1.1 ≠ 0 := fun e ↦ by
    have h' : 0 < r * wallCoord z.1.1 := z.2
    rw [e, mul_zero] at h'
    exact lt_irrefl 0 h'
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [wallColour_last, colourLift, ContinuousMap.coe_mk, Fin.snoc_last]
    field_simp
  | cast i => simp [wallColour_castSucc, colourLift]

/-- The last times over a colour, completed by the height zero. -/
def bandLift {n : ℕ} (u : Fin (k + 1) → ℝ) :
    C({z : Canon.Bordism.Ambient n × (frameType n n).Value // onSidePlace r z},
      Fin (k + 1 + 1) → ℝ) :=
  ⟨fun z ↦ Fin.insertNth (α := fun _ ↦ ℝ) (heightIndex k) 0 (colourLift r u z),
    continuous_const.finInsertNth _ (colourLift r u).continuous⟩

/-- Their colour without the height is the given one. -/
theorem bandColour_bandLift {n : ℕ} (u : Fin (k + 1) → ℝ)
    (z : {z : Canon.Bordism.Ambient n × (frameType n n).Value // onSidePlace r z}) :
    bandColour (wallCoord z.1.1) (bandLift r u z) = u := by
  rw [bandColour, show bandLift r u z ∘ (heightIndex k).succAbove = colourLift r u z from
    funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ i]
  exact wallColour_colourLift r u z

variable {U r}

/-- Off the wall the last times have a last entry. -/
theorem last_ne_zero_of_wallColour_mem (hUl : ∀ c ∈ U, c (Fin.last k) ≠ 0) (x : ℝ)
    (b : Fin (k + 1) → ℝ) (hb : wallColour x b ∈ U) : b (Fin.last k) ≠ 0 := fun e ↦
  hUl _ hb (by rw [wallColour_last, e, mul_zero])

/-- Off the wall the last times without the height have a last entry. -/
theorem last_ne_zero_of_bandColour_mem (hUl : ∀ c ∈ U, c (Fin.last k) ≠ 0) (x : ℝ)
    (b : Fin (k + 1 + 1) → ℝ) (hb : bandColour x b ∈ U) : b (Fin.last (k + 1)) ≠ 0 := fun e ↦
  hUl _ hb (by rw [bandColour, wallColour_last, Function.comp_apply,
    heightIndex_succAbove_last, e, mul_zero])

variable (hUl : ∀ c ∈ U, c (Fin.last k) ≠ 0) {u : Fin (k + 1) → ℝ} (hu : u ∈ U)

/-- The framed bordisms on a side into the sliced ones of the set, read in one direction more. -/
def sideSource : forgetLast k ⋙ (sideOf (frameType k k) r).toDiagram ⟶
    (readSub (slicedWallSubOn (sideColour U r))).toDiagram :=
  Functor.whiskerLeft (forgetLast k) (graphSide r (Fin.last k) (fun x b ↦ wallColour x b ∈ U)
    (last_ne_zero_of_wallColour_mem hUl) (colourLift r u) fun z ↦ by
      rw [wallColour_colourLift]; exact hu)

/-- The band of the set on a side into the framed bordisms. -/
def sideTarget : (slicedWallSubOn (sideBandColour U r)).toDiagram ⟶
    CobordismLow.Opens.fieldBord (frameType (k + 1) (k + 1)) :=
  dropSide r (Fin.last (k + 1)) (fun x b ↦ bandColour x b ∈ U)
    (last_ne_zero_of_bandColour_mem hUl) ≫ (sideOf (frameType (k + 1) (k + 1)) r).ι

variable (hr : r ≠ 0)

/-- The last times over the colour at the translated point. -/
def pointTimes (u : Fin (k + 1) → ℝ) (r : ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun i : Fin k ↦ u i.castSucc) (u (Fin.last k) / (r * r))

include hUl hu hr in
/-- They are not zero. -/
theorem pointTimes_last_ne_zero : pointTimes u r (Fin.last k) ≠ 0 := by
  rw [pointTimes, Fin.snoc_last]
  exact div_ne_zero (hUl u hu) (mul_ne_zero hr hr)

/-- **The translated point goes to a shear of the translated point.** -/
theorem app_sidePoint (hc : -ε⁻¹ * (pointTimes u r ⬝ᵥ pointTimes u r) ≠ 0) :
    (((sideSource hUl hu ≫ wallBandSide U r ε h ≫ sideTarget hUl).app
      (objectIndex (k + 1))).app (op ⦋0⦌) (sidePoint k hr)) =
    ((shear (fun i ↦ pointTimes u r i.castSucc) _ hc).app (objectIndex (k + 1))).app (op ⦋0⦌)
      ((((sideOf (frameType (k + 1) (k + 1)) r).ι.app (objectIndex (k + 1))).app (op ⦋0⦌))
        (sidePoint (k + 1) hr)) := by
  refine StructuredFamily.eq_of_value_eq (suspBordism_sidePoint k hr) fun p hp hp' ↦ ?_
  let q : (sidePoint k hr).1.family.total :=
    CobordismGeneral.Slices.suspBase (k := fun _ : Fin (k + 1) ↦ 0)
      (sidePoint k hr).1.family ⟨p, hp⟩
  let v : Fin k → Canon.Bordism.Ambient k := fun i ↦ (0, Pi.single i 1)
  let s : Fin (k + 1) → Canon.Bordism.Ambient (k + 1) := fun i ↦ (0, Pi.single i 1)
  let b₀ : LastTimes k := ⟨pointTimes u r,
    fun e ↦ pointTimes_last_ne_zero hUl hu hr (congrFun e _)⟩
  let g : (slicedType k).Value := (graphVector (Fin.last k) b₀.1 v, b₀)
  let w : Fin (k + 1) → Canon.Bordism.Ambient (k + 1) := suspFrame g
  have hx : wallCoord q.1.1 = r := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
    obtain ⟨e, -⟩ := (mem_part_translate_framesPoint k).1 hβ
    exact (congrFun e 0).trans (Pi.single_eq_same _ _)
  obtain ⟨β, hβ, hval⟩ : ∃ β : LastTimes k, β.1 = pointTimes u r ∧
      (graphAtPlace (Fin.last k) (onSidePlace r) (fun x b ↦ wallColour x b ∈ U)
        (last_ne_zero_of_wallColour_mem hUl) (colourLift r u)
        (fun z ↦ by rw [wallColour_colourLift]; exact hu)
        ⟨(q.1.1, Opens.value (sidePoint k hr).1 q), (sidePoint k hr).2 q⟩) =
          (graphVector (Fin.last k) β.1 v, β) := by
    refine ⟨_, ?_, Prod.ext ?_ rfl⟩
    · change Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin k ↦ u i.castSucc)
        (u (Fin.last k) / (wallCoord q.1.1 * wallCoord q.1.1)) = _
      rw [hx]
      rfl
    · exact congrArg (graphVector (Fin.last k) _) (value_sidePoint k hr q)
  obtain rfl : β = b₀ := Subtype.ext hβ
  refine Eq.trans (b := graphVector (heightIndex k) (tiltedTimes ε w) w ∘
    (Fin.last (k + 1)).succAbove) ?_ ?_
  · exact congrArg (fun x : (slicedType k).Value ↦ graphVector (heightIndex k)
      (tiltedTimes ε (suspFrame x)) (suspFrame x) ∘ (Fin.last (k + 1)).succAbove) hval
  refine Eq.trans ?_ (congrArg (shearVector (fun i ↦ pointTimes u r i.castSucc)
    (-ε⁻¹ * (pointTimes u r ⬝ᵥ pointTimes u r))) (value_sidePoint (k + 1) hr ⟨p, hp'⟩).symm)
  change _ = shearVector (fun i ↦ pointTimes u r i.castSucc) _ s
  have hne := pointTimes_last_ne_zero hUl hu hr
  have hsum : ∑ j, b₀.1 j • w j = (b₀.1 ⬝ᵥ b₀.1) • s (Fin.last k) := by
    have hg : ∑ j, b₀.1 j • graphVector (Fin.last k) b₀.1 v j = 0 := by
      rw [CobordismGeneral.Values.sum_smul_graphVector]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_inv_cancel₀ hne, one_mul, sub_self, zero_smul]
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simpa [w, g, s, suspFrame, CobordismGeneral.Slices.upVec, Prod.fst_sum] using
        congrArg Prod.fst hg
    · induction i using Fin.lastCases with
      | cast i =>
        simpa [w, g, s, suspFrame, CobordismGeneral.Slices.upVec, Prod.snd_sum,
          Fin.castSucc_ne_last] using congrFun (congrArg Prod.snd hg) i
      | last => simp [w, g, s, suspFrame, CobordismGeneral.Slices.upVec, Prod.snd_sum, dotProduct]
  funext i
  induction i using Fin.lastCases with
  | cast i =>
    rw [CobordismGeneral.Values.shearVector_castSucc, Function.comp_apply, Fin.succAbove_last,
      ← heightIndex_succAbove_castSucc, CobordismGeneral.Values.graphVector_succAbove]
    change CobordismGeneral.Slices.upVec (g.1 i.castSucc) (b₀.1 i.castSucc) = _
    have hgi : g.1 i.castSucc = v i := by
      change graphVector (Fin.last k) b₀.1 v i.castSucc = v i
      rw [← Fin.succAbove_last_apply, CobordismGeneral.Values.graphVector_succAbove]
    rw [hgi]
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [v, s, CobordismGeneral.Slices.upVec]
    · induction j using Fin.lastCases with
      | cast j =>
        simp [v, s, CobordismGeneral.Slices.upVec, Pi.single_apply, Fin.castSucc_ne_last,
          Fin.castSucc_inj]
      | last =>
        simp [v, s, CobordismGeneral.Slices.upVec, (Fin.castSucc_ne_last _).symm, b₀]
  | last =>
    have ht : ∀ j, tiltedTimes ε w ((heightIndex k).succAbove j) = b₀.1 j := fun j ↦ by
      simpa [tiltedTimes] using CobordismGeneral.Slices.suspFrame_last g j
    rw [CobordismGeneral.Values.shearVector_last, Function.comp_apply, Fin.succAbove_last,
      CobordismGeneral.Values.graphVector_self, tiltedTimes_height]
    simp only [ht]
    rw [hsum, smul_smul]

variable (hk : 0 < k) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint k D))
  (htop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1) C))
  (hconv : Convex ℝ U)

include hUl hu hr hk hC hd hlow htop hconv in
/-- **On one side** the tilted products over the set are seen as an equivalence. -/
theorem isWeakEquivalence_precomp_wallBandSide :
    Canon.IsWeakEquivalence (mapSpace.precomp (wallBandSide U r ε h) (Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hc : -ε⁻¹ * (pointTimes u r ⬝ᵥ pointTimes u r) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero h)) fun e ↦
      pointTimes_last_ne_zero hUl hu hr (congrFun (dotProduct_self_eq_zero.1 e) _)
  have hG : Canon.IsWeakEquivalence
      (mapSpace.precomp (sideSource (r := r) hUl hu) (Local.model C)) :=
    CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast
      (isLocal_graphSide r (Fin.last k) _ _ _ _ (convex_wallColour_mem hconv)) hC
  have hR : Canon.IsWeakEquivalence
      (mapSpace.precomp (sideTarget (r := r) hUl) (Local.model C)) :=
    ((isLocal_dropSide r (Fin.last (k + 1)) _ _ (bandLift r u)
      (fun z ↦ by rw [bandColour_bandLift]; exact hu) (convex_bandColour_mem hconv)).comp
        (isLocal_sideOf_ι hr)).isWeakEquivalence hT
  have hF : Canon.IsWeakEquivalence (mapSpace.precomp
      (sideSource hUl hu ≫ wallBandSide U r ε h ≫ sideTarget hUl) (Local.model C)) := by
    refine CobordismGeneral.Values.isWeakEquivalence_precomp_of_vertex _
      (d := objectIndex (k + 1)) (sidePoint k hr)
      (isWeakEquivalence_precomp_sidePoint_read k hr hk hC hd hlow) ?_
    rw [app_sidePoint ε h hUl hu hr hc, ← CobordismGeneral.Slices.elementMap_comp,
      Canon.mapSpace.precomp_comp, ← CobordismGeneral.Slices.elementMap_comp,
      Canon.mapSpace.precomp_comp]
    have := CobordismGeneral.Values.isIso_shear (fun i ↦ pointTimes u r i.castSucc) _ hc
    exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence hT).comp
      (((isLocal_sideOf_ι hr).isWeakEquivalence hT).comp
        (isWeakEquivalence_precomp_sidePoint (k + 1) hr C hC htop))
  rw [Canon.mapSpace.precomp_comp] at hF
  exact (Canon.IsWeakEquivalence.comp_iff_right hR).1
    ((congrArg Canon.IsWeakEquivalence (Canon.mapSpace.precomp_comp (wallBandSide U r ε h)
      (sideTarget hUl) (Local.model C))).mp ((Canon.IsWeakEquivalence.comp_iff_left hG).1 hF))

omit hr in
include hUl hu hk hC hd hlow htop hconv in
/-- **The tilted products over a convex set of colours avoiding the wall**: a target with duals
sees them as an equivalence when framed field theories in both dimensions are objects. -/
theorem isWeakEquivalence_precomp_wallBandPart_of_last_ne_zero (hU : IsOpen U) :
    Canon.IsWeakEquivalence (mapSpace.precomp (wallBandPart ε h U) (Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hs : ∀ r : ℝ, IsOpen (Set.ofPred fun z : ℝ × (Fin (k + 1) → ℝ) ↦
      sideColour U r z.1 z.2) := fun r ↦
    (isOpen_wallColour_mem hU).inter (isOpen_lt continuous_const (continuous_const.mul
      continuous_fst))
  have ht : ∀ r : ℝ, IsOpen (Set.ofPred fun z : ℝ × (Fin (k + 1 + 1) → ℝ) ↦
      sideBandColour U r z.1 z.2) := fun r ↦
    (isOpen_bandColour_mem hU).inter (isOpen_lt continuous_const (continuous_const.mul
      continuous_fst))
  have hle : CobordismLow.Local.Sub.union (slicedWallSubOn (sideColour U 1))
      (slicedWallSubOn (sideColour U (-1))) ≤ slicesOver U :=
    fun _ _ _ hz ↦ hz.elim (fun h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩)
      fun h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩
  have hle' : CobordismLow.Local.Sub.union (slicedWallSubOn (sideBandColour U 1))
      (slicedWallSubOn (sideBandColour U (-1))) ≤ bandOver U :=
    fun _ _ _ hz ↦ hz.elim (fun h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩)
      fun h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩
  have hsign : ∀ x : ℝ, x ≠ 0 → 0 < 1 * x ∨ 0 < (-1) * x := fun x hx ↦
    (lt_or_gt_of_ne hx).symm.imp (by simp) (by simp)
  have h₁ : Local.IsLocal (Local.Sub.homOfLE hle) :=
    isLocal_union_slicedWallSubOn (hs 1) (hs (-1)) (isOpen_wallColour_mem hU) hle fun σ p hp ↦ by
      have hx : wallCoord p.1.1 ≠ 0 := fun e ↦ hUl _ hp.2 (by
        rw [wallColour_last]
        change wallCoord p.1.1 * wallCoord p.1.1 * _ = 0
        rw [e]
        ring)
      exact (hsign _ hx).imp (fun h ↦ ⟨hp.2, h⟩) fun h ↦ ⟨hp.2, h⟩
  have h₂ : Local.IsLocal (Local.Sub.homOfLE hle') :=
    isLocal_union_slicedWallSubOn (ht 1) (ht (-1)) (isOpen_bandColour_mem hU) hle' fun σ p hp ↦ by
      have hx : wallCoord p.1.1 ≠ 0 := fun e ↦ hUl _ hp.2 (by
        rw [bandColour, wallColour_last]
        change wallCoord p.1.1 * wallCoord p.1.1 * _ = 0
        rw [e]
        ring)
      exact (hsign _ hx).imp (fun h ↦ ⟨hp.2, h⟩) fun h ↦ ⟨hp.2, h⟩
  have hnot : ∀ x : ℝ, 0 < 1 * x → 0 < (-1) * x → False := fun x a b ↦ by linarith
  have e₁ : readSub (slicesOver (∅ : Set (Fin (k + 1) → ℝ))) =
      Local.Sub.inter (readSub (slicedWallSubOn (sideColour U 1)))
        (readSub (slicedWallSubOn (sideColour U (-1)))) :=
    congrArg readSub (show slicesOver (∅ : Set (Fin (k + 1) → ℝ)) =
      Local.Sub.inter (slicedWallSubOn (sideColour U 1)) (slicedWallSubOn (sideColour U (-1))) from
      Local.Sub.ext fun _ ↦
        ⟨fun h ↦ ⟨⟨h.1, h.2.1, fun q ↦ (h.2.2 q).elim⟩, h.1, h.2.1, fun q ↦ (h.2.2 q).elim⟩,
          fun h ↦ ⟨h.1.1, h.1.2.1, fun q ↦ (hnot _ (h.1.2.2 q).2 (h.2.2.2 q).2).elim⟩⟩)
  have e₂ : bandOver (∅ : Set (Fin (k + 1) → ℝ)) =
      Local.Sub.inter (slicedWallSubOn (sideBandColour U 1))
        (slicedWallSubOn (sideBandColour U (-1))) :=
    Local.Sub.ext fun _ ↦
      ⟨fun h ↦ ⟨⟨h.1, h.2.1, fun q ↦ (h.2.2 q).elim⟩, h.1, h.2.1, fun q ↦ (h.2.2 q).elim⟩,
        fun h ↦ ⟨h.1.1, h.1.2.1, fun q ↦ (hnot _ (h.1.2.2 q).2 (h.2.2.2 q).2).elim⟩⟩
  exact CobordismGeneral.Values.isWeakEquivalence_precomp_restrictMap_union
    (CobordismLow.Local.isInjectivelyFibrant_model hT) (wallBand k ε h) e₁ e₂
    (fun _ _ _ hz ↦ hle _ hz) hle'
    (isWeakEquivalence_precomp_readSub_union_le _ hle hC h₁) (h₂.isWeakEquivalence hT)
    (mapsInto_wallBand_side U 1 ε h) (mapsInto_wallBand_side U (-1) ε h)
    (mapsInto_wallBand ε h ∅) (mapsInto_wallBand ε h U)
    (isWeakEquivalence_precomp_wallBandSide ε h hUl hu one_ne_zero hk hC hd hlow htop hconv)
    (isWeakEquivalence_precomp_wallBandSide ε h hUl hu (neg_ne_zero.2 one_ne_zero) hk hC hd hlow
      htop hconv)
    (isWeakEquivalence_precomp_wallBandPart_empty ε h hC)

end CobordismProgram.Walls
