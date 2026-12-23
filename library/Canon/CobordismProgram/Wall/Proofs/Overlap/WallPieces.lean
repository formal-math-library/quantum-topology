import Canon.CobordismGeneral.Values.Proofs.Overlap.Cone
import Canon.CobordismProgram.Wall.Proofs.Overlap.Band
import Canon.CobordismProgram.Wall.Proofs.Overlap.CrossingRead
import Canon.CobordismProgram.Wall.Proofs.Overlap.Graphs
import Canon.CobordismProgram.Wall.Proofs.Overlap.HeightShear

/-!
# The tilted products over convex sets of colours that meet the wall

Let a convex set of colours keep a coordinate before the last off zero and hold a colour whose
last entry is zero.  Then both sides of the tilted products are framed bordisms with walls, of
dimensions one apart, and the crossing goes to a shear of the crossing.  So when field theories
with a domain wall in both dimensions are their values at the crossing, targets with duals see
the tilted products over such a set as an equivalence.

## Main definitions

* `CobordismProgram.Walls.graphWall`, `dropWall`: framed and sliced bordisms with walls.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_wallBandPart_of_last_eq_zero`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism Matrix
open CobordismLow (Local.IsLocal Local.Sub Local.model Opens.value)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast suspFrame LastTimes slicedType)
open CobordismGeneral.Values (graphVector)
open CobordismProgram.Wall (crossingIndex crossingVec)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {j : ℕ}

section Colours

variable {k : ℕ}

/-- The colour of a combination. -/
theorem wallColour_combination (x s t : ℝ) (b c : Fin (k + 1) → ℝ) :
    wallColour x (s • b + t • c) = s • wallColour x b + t • wallColour x c :=
  funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [wallColour_last]; ring
    | cast i => simp [wallColour_castSucc]

/-- A vector whose last entry is zero is its colour. -/
theorem wallColour_of_last_eq_zero (x : ℝ) {b : Fin (k + 1) → ℝ} (h : b (Fin.last k) = 0) :
    wallColour x b = b :=
  funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [wallColour_last, h]
    | cast i => simp [wallColour_castSucc]

/-- Colours in a convex set form a convex condition. -/
theorem convex_wallColour_mem {U : Set (Fin (k + 1) → ℝ)} (hU : Convex ℝ U) (x : ℝ) :
    Convex ℝ {b | wallColour x b ∈ U} := fun b hb c hc s t hs ht hst ↦ by
  change wallColour x (s • b + t • c) ∈ U
  rw [wallColour_combination]
  exact hU hb hc hs ht hst

/-- Colours without the height in a convex set form a convex condition. -/
theorem convex_bandColour_mem {U : Set (Fin (k + 1) → ℝ)} (hU : Convex ℝ U) (x : ℝ) :
    Convex ℝ (Set.ofPred fun b : Fin (k + 1 + 1) → ℝ ↦ bandColour x b ∈ U) :=
  (convex_wallColour_mem hU x).linear_preimage
    (LinearMap.funLeft ℝ ℝ (heightIndex k).succAbove)

end Colours

section Graphs

variable (a : Fin (j + 1)) (K : ℝ → (Fin (j + 1 + 1) → ℝ) → Prop)

/-- Over an index before the last the transverse part of a sliced value is the last of the
others. -/
theorem placeSub_graphPlace_framePlace :
    placeSub (slicedType (j + 1)) isShapeProperty_isTransverse
        (GraphPlace a.castSucc framePlace K) = slicedWallSubOn K := by
  refine Eq.trans ?_ (slicePlaceSub_eq K)
  refine congrArg (placeSub (slicedType (j + 1)) isShapeProperty_isTransverse)
    (funext fun z ↦ propext ?_)
  have e : a.castSucc.succAbove (Fin.last j) = Fin.last (j + 1) :=
    Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a)
  refine ⟨fun h ↦ ⟨fun h0 ↦ (h.2 h0).trans_eq ?_, h.1⟩,
    fun h ↦ ⟨h.2, fun h0 ↦ (h.1 h0).trans_eq ?_⟩⟩ <;>
  · simp only [wallDiff, Function.comp_apply, e]

variable (hK : ∀ x b, K x b → b a.castSucc ≠ 0)

/-- The framed bordisms with walls of sliced ones. -/
def dropWall : (slicedWallSubOn K).toDiagram ⟶ (wallFrames j).toDiagram :=
  Local.Sub.homOfLE (placeSub_graphPlace_framePlace a K).ge ≫
    dropPlaceMap a.castSucc framePlace K isShapeProperty_isTransverse hK

variable (b : Fin (j + 1 + 1) → ℝ) (hb : ∀ x, K x b)

/-- The sliced bordisms with walls of framed ones, with fixed last times. -/
def graphWall : (wallFrames j).toDiagram ⟶ (slicedWallSubOn K).toDiagram :=
  graphPlaceMap a.castSucc framePlace K isShapeProperty_isTransverse hK
      (ContinuousMap.const _ b) (fun _ ↦ hb _) ≫
    Local.Sub.homOfLE (placeSub_graphPlace_framePlace a K).le

include b hb in
/-- Dropping is local over a convex condition. -/
theorem isLocal_dropWall (hconv : ∀ x, Convex ℝ {b | K x b}) :
    Local.IsLocal (dropWall a K hK) := by
  have : IsIso (Local.Sub.homOfLE (placeSub_graphPlace_framePlace a K).ge) :=
    ⟨Local.Sub.homOfLE (placeSub_graphPlace_framePlace a K).le,
      (Local.Sub.homOfLE_comp _ _).trans rfl, (Local.Sub.homOfLE_comp _ _).trans rfl⟩
  exact (CobordismLow.Local.isLocal_of_isIso _).comp (isLocal_dropPlaceMap a.castSucc framePlace K
    isShapeProperty_isTransverse hK (ContinuousMap.const _ b) (fun _ ↦ hb _) hconv)

/-- The graphs are local over a convex condition. -/
theorem isLocal_graphWall (hconv : ∀ x, Convex ℝ {b | K x b}) :
    Local.IsLocal (graphWall a K hK b hb) := by
  have : IsIso (Local.Sub.homOfLE (placeSub_graphPlace_framePlace a K).le) :=
    ⟨Local.Sub.homOfLE (placeSub_graphPlace_framePlace a K).ge,
      (Local.Sub.homOfLE_comp _ _).trans rfl, (Local.Sub.homOfLE_comp _ _).trans rfl⟩
  exact (CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_graphPlaceMap_app a.castSucc
    framePlace K isShapeProperty_isTransverse hK (ContinuousMap.const _ b) (fun _ ↦ hb _)
      hconv)).comp (CobordismLow.Local.isLocal_of_isIso _)

end Graphs

variable (ε : ℝ) (h : ε ≠ 0) (U : Set (Fin (j + 1 + 1) → ℝ)) (a : Fin (j + 1))

/-- The colours keep the coordinate off zero. -/
theorem ne_zero_of_wallColour_mem (hUa : ∀ b ∈ U, b a.castSucc ≠ 0) (x : ℝ)
    (b : Fin (j + 1 + 1) → ℝ) (hb : wallColour x b ∈ U) : b a.castSucc ≠ 0 := by
  have := hUa _ hb
  rwa [wallColour_castSucc] at this

/-- The colours without the height keep the coordinate off zero. -/
theorem ne_zero_of_bandColour_mem (hUa : ∀ b ∈ U, b a.castSucc ≠ 0) (x : ℝ)
    (b : Fin (j + 1 + 1 + 1) → ℝ) (hb : bandColour x b ∈ U) :
    b a.castSucc.castSucc ≠ 0 := by
  have := hUa _ hb
  rwa [bandColour, wallColour_castSucc, Function.comp_apply,
    heightIndex_succAbove_castSucc] at this

variable {U a} (hUa : ∀ b ∈ U, b a.castSucc ≠ 0) {u : Fin (j + 1 + 1) → ℝ} (hu : u ∈ U)
  (hu0 : u (Fin.last (j + 1)) = 0)

include hu hu0 in
/-- The fixed last times lie over the set. -/
theorem wallColour_mem_of_last_eq_zero (x : ℝ) : wallColour x u ∈ U := by
  rwa [wallColour_of_last_eq_zero x hu0]

include hu hu0 in
/-- Completed by a height they lie over its band. -/
theorem bandColour_insertNth_mem (x : ℝ) :
    bandColour x ((heightIndex (j + 1)).insertNth (0 : ℝ) u) ∈ U := by
  rw [bandColour, show ((heightIndex (j + 1)).insertNth (0 : ℝ) u) ∘
    (heightIndex (j + 1)).succAbove = u from
      funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ i]
  exact wallColour_mem_of_last_eq_zero hu hu0 x

variable (a u) in
/-- The multiples of the height in the image of the crossing. -/
def crossingShear : Fin (j + 1 + 1) → ℝ :=
  Fin.insertNth (α := fun _ ↦ ℝ) (heightIndex j) 0 fun q ↦ u (a.castSucc.succAbove q)

/-- **The crossing goes to a shear of the crossing.** -/
theorem app_crossingRead (hc : -ε⁻¹ * (u ⬝ᵥ u) ≠ 0)
    (hγ : crossingShear a u (Fin.last (j + 1)) = 0) :
    (((Functor.whiskerLeft (forgetLast (j + 1))
          (graphWall a (fun x b ↦ wallColour x b ∈ U) (ne_zero_of_wallColour_mem U a hUa) u
            (wallColour_mem_of_last_eq_zero hu hu0)) ≫
        wallBandPart ε h U ≫
          dropWall a.castSucc (fun x b ↦ bandColour x b ∈ U)
            (ne_zero_of_bandColour_mem U a hUa)).app
      (crossingIndex (j + 1))).app (op ⦋0⦌) (crossingRead j)) =
    ((heightShear (crossingShear a u)
        (-ε⁻¹ * (u ⬝ᵥ u)) hc hγ).app (crossingIndex (j + 1))).app (op ⦋0⦌)
      (crossingFrames (j + 1)) := by
  refine Subtype.ext (StructuredFamily.eq_of_value_eq (suspBordism_crossingRead j)
    fun p hp hp' ↦ ?_)
  let q : (crossingRead j).1.family.total :=
    CobordismGeneral.Slices.suspBase (k := fun i ↦ (arrowIndex (j + 1) i).len)
      (crossingRead j).1.family ⟨p, hp⟩
  let b₀ : LastTimes (j + 1) := ⟨u, fun e ↦ hUa _ hu (congrFun e _)⟩
  let g : (slicedType (j + 1)).Value :=
    (graphVector a.castSucc u (Opens.value (crossingRead j).1 q), b₀)
  let w : Fin (j + 1 + 1) → Ambient (j + 1 + 1) := suspFrame g
  change graphVector (heightIndex (j + 1)) (tiltedTimes ε w) w ∘ a.castSucc.castSucc.succAbove =
    heightShearVec (crossingShear a u)
      (-ε⁻¹ * (u ⬝ᵥ u)) (Opens.value (crossingFrames (j + 1)).1 ⟨p, _⟩)
  refine Eq.trans ?_ (congrArg (heightShearVec (crossingShear a u) (-ε⁻¹ * (u ⬝ᵥ u)))
    (Wall.value_sideCrossing (j + 1) ⟨p, hp'⟩).symm)
  have hg₁ : g.1 = graphVector a.castSucc u (crossingVec j) :=
    congrArg (graphVector a.castSucc u) (value_crossingRead j q)
  have hheight : crossingVec (j + 1) (heightIndex j) =
      ((0, Pi.single (Fin.last (j + 1)) 1) : Ambient (j + 1 + 1)) := by
    rw [Wall.crossingVec_castSucc, Fin.succ_last]
  funext r
  induction r using Fin.succAboveCases (heightIndex j) with
  | x =>
    have e : a.castSucc.castSucc.succAbove (heightIndex j) = heightIndex (j + 1) := by
      rw [Fin.castSucc_succAbove_castSucc,
        Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a)]
    have hsum : ∑ i, u i • w i =
        (u ⬝ᵥ u) • ((0, Pi.single (Fin.last (j + 1)) 1) : Ambient (j + 1 + 1)) := by
      have hg : ∑ i, u i • g.1 i = 0 := by
        rw [hg₁, CobordismGeneral.Values.sum_smul_graphVector]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [mul_inv_cancel₀ (hUa _ hu), one_mul, sub_self, zero_smul]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simpa [w, g, b₀, suspFrame, CobordismGeneral.Slices.upVec, Prod.fst_sum] using
          congrArg Prod.fst hg
      · induction i using Fin.lastCases with
        | cast i =>
          simpa [w, g, b₀, suspFrame, CobordismGeneral.Slices.upVec, Prod.snd_sum,
            Fin.castSucc_ne_last] using congrFun (congrArg Prod.snd hg) i
        | last =>
          simp [w, g, b₀, suspFrame, CobordismGeneral.Slices.upVec, Prod.snd_sum, dotProduct]
    have ht : ∀ i, tiltedTimes ε w ((heightIndex (j + 1)).succAbove i) = u i := fun i ↦ by
      simpa [tiltedTimes] using CobordismGeneral.Slices.suspFrame_last g i
    rw [Function.comp_apply, e, CobordismGeneral.Values.graphVector_self, tiltedTimes_height,
      heightShearVec_height, hheight]
    simp only [ht]
    rw [hsum, smul_smul]
  | p q =>
    rw [Function.comp_apply, heightShearVec_of_ne _ _ _ (Fin.succAbove_ne _ q), crossingShear,
      Fin.insertNth_apply_succAbove, hheight]
    have e : a.castSucc.castSucc.succAbove ((heightIndex j).succAbove q) =
        (heightIndex (j + 1)).succAbove (a.castSucc.succAbove q) := by
      induction q using Fin.lastCases with
      | last =>
        rw [heightIndex_succAbove_last,
          Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a.castSucc),
          Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a), heightIndex_succAbove_last]
      | cast q =>
        rw [heightIndex_succAbove_castSucc, Fin.castSucc_succAbove_castSucc,
          Fin.castSucc_succAbove_castSucc, heightIndex_succAbove_castSucc]
    rw [e, CobordismGeneral.Values.graphVector_succAbove]
    change CobordismGeneral.Slices.upVec (g.1 (a.castSucc.succAbove q))
      (u (a.castSucc.succAbove q)) = _ + u (a.castSucc.succAbove q) • _
    rw [hg₁, CobordismGeneral.Values.graphVector_succAbove]
    induction q using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a), hu0, zero_smul, add_zero,
        heightIndex_succAbove_last, Wall.crossingVec_last, Wall.crossingVec_last]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simp [CobordismGeneral.Slices.upVec]
      · induction i using Fin.lastCases with
        | cast i =>
          simp [CobordismGeneral.Slices.upVec, Pi.single_apply]
        | last => simp [CobordismGeneral.Slices.upVec]
    | cast q =>
      rw [heightIndex_succAbove_castSucc, Wall.crossingVec_castSucc, Wall.crossingVec_castSucc]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simp [CobordismGeneral.Slices.upVec]
      · induction i using Fin.lastCases with
        | cast i =>
          simp [CobordismGeneral.Slices.upVec, Pi.single_apply, Fin.ext_iff, i.isLt.ne]
        | last => simp [CobordismGeneral.Slices.upVec]

include hUa hu hu0 in
/-- **The tilted products over a convex set of colours meeting the wall**: a target with duals
sees them as an equivalence when field theories with a domain wall in both dimensions are their
values at the crossing. -/
theorem isWeakEquivalence_precomp_wallBandPart_of_last_eq_zero
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing j D))
    (htop : HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) C))
    (hconv : Convex ℝ U) :
    Canon.IsWeakEquivalence (mapSpace.precomp (wallBandPart ε h U) (Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hc : -ε⁻¹ * (u ⬝ᵥ u) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero h)) fun e ↦
      hUa _ hu (congrFun (dotProduct_self_eq_zero.1 e) _)
  have hγ : crossingShear a u (Fin.last (j + 1)) = 0 := by
    rw [crossingShear, ← heightIndex_succAbove_last, Fin.insertNth_apply_succAbove,
      Fin.succAbove_ne_last_last (Fin.castSucc_ne_last a), hu0]
  let G := Functor.whiskerLeft (forgetLast (j + 1))
    (graphWall a (fun x b ↦ wallColour x b ∈ U) (ne_zero_of_wallColour_mem U a hUa) u
      (wallColour_mem_of_last_eq_zero hu hu0))
  let R := dropWall a.castSucc (fun x b ↦ bandColour x b ∈ U) (ne_zero_of_bandColour_mem U a hUa)
  have hG : Canon.IsWeakEquivalence (mapSpace.precomp G (Local.model C)) :=
    CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast
      (isLocal_graphWall a _ _ u _ (convex_wallColour_mem hconv)) hC
  have hR : Canon.IsWeakEquivalence (mapSpace.precomp R (Local.model C)) :=
    (isLocal_dropWall a.castSucc _ _ _ (bandColour_insertNth_mem hu hu0)
      (convex_bandColour_mem hconv)).isWeakEquivalence hT
  have hF : Canon.IsWeakEquivalence
      (mapSpace.precomp (G ≫ wallBandPart ε h U ≫ R) (Local.model C)) := by
    refine CobordismGeneral.Values.isWeakEquivalence_precomp_of_vertex _
      (d := crossingIndex (j + 1)) (crossingRead j)
      (isWeakEquivalence_precomp_crossingRead j hC hd hlow) ?_
    rw [app_crossingRead ε h hUa hu hu0 hc hγ, ← CobordismGeneral.Slices.elementMap_comp,
      Canon.mapSpace.precomp_comp]
    have := isIso_heightShear _ _ hc hγ
    exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence hT).comp
      (isWeakEquivalence_precomp_crossingFrames (j + 1) C hC htop)
  rw [Canon.mapSpace.precomp_comp] at hF
  exact (Canon.IsWeakEquivalence.comp_iff_right hR).1
    ((congrArg Canon.IsWeakEquivalence (Canon.mapSpace.precomp_comp (wallBandPart ε h U) R
      (Local.model C))).mp ((Canon.IsWeakEquivalence.comp_iff_left hG).1 hF))

end CobordismProgram.Walls
