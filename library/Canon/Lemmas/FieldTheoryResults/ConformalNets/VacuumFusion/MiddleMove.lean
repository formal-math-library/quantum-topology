/-
Operators of a tensor product moved from the circle to a sector.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCyclic
import Canon.Lemmas.ConformalNet.Dual.CircleIndex
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.ConformalNet.Dual.CircleStandard
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Operators of a tensor product moved along the middle interval

An element of `A₁ ⊗ B[0, 2]` that commutes with `1 ⊗ B[0, 1]` belongs to `A₁ ⊗ B[1, 2]`. A normal
representation of `B` on `[1, 2]` in an algebra `N` carries it to an element of `A₁ ⊗ N` that
all operators intertwining the two actions of the interval intertwine with it.

## Main results

* `FieldTheoryResults.ConformalNets.mem_spatialTensor_half`: the duality.
* `FieldTheoryResults.ConformalNets.exists_carried_tensor`: the move.
-/

open Set Filter VonNeumannAlgebra ConformalNet
open HilbertTensor (leftAmp_eq_map rightAmp_eq_map map_tensorVector star_map)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {B : Net} {V : B.CircleRep} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {A₁ : VonNeumannAlgebra X}

/-- **The part of `A₁ ⊗ B[0, 2]` that commutes with `1 ⊗ B[0, 1]`.** -/
theorem mem_spatialTensor_half (hB : B.IsConformal) (hV : V.IsVacuum) {U Gn M : Interval}
    (hU : U.hi - U.lo < 4) (hn : Gn.hi - Gn.lo < 4) (hM : M.hi - M.lo < 4) (hU₀ : U.lo = 0)
    (hU₁ : U.hi = 2) (hn₀ : Gn.lo = 0) (hn₁ : Gn.hi = 1) (hM₀ : M.lo = 1) (hM₁ : M.hi = 2)
    {m : HilbertTensor X V.space →L[ℂ] HilbertTensor X V.space}
    (hm : m ∈ spatialTensor A₁ (V.algebra U hU))
    (hc : ∀ x, HilbertTensor.map 1 (V.act Gn hn x) * m = m * HilbertTensor.map 1 (V.act Gn hn x)) :
    m ∈ spatialTensor A₁ (V.algebra M hM) := by
  let W : Interval := ⟨2, 5, by norm_num⟩
  have hW : W.hi - W.lo < 4 := by norm_num [W]
  have hU' : U.lo + 4 = 4 := by rw [hU₀, zero_add]
  have h₁ : (W.initial (show W.lo < 4 by norm_num [W])).hi -
      (W.initial (show W.lo < 4 by norm_num [W])).lo < 4 := by norm_num [W, Interval.initial]
  have h₂ : (W.final (show 4 < W.hi by norm_num [W])).hi -
      (W.final (show 4 < W.hi by norm_num [W])).lo < 4 := by norm_num [W, Interval.final]
  rw [← commutant_commutant (spatialTensor A₁ (V.algebra U hU)), commutant_spatialTensor] at hm
  rw [← commutant_commutant (spatialTensor A₁ (V.algebra M hM)), commutant_spatialTensor,
    hV.commutant_algebra hB hM hW (by norm_num [W, hM₁]) (by norm_num [W, hM₀]),
    mem_commutant_spatialTensor_iff]
  rw [mem_commutant_spatialTensor_iff] at hm
  refine ⟨hm.1, fun y hy => ?_⟩
  rw [Net.CircleRep.algebra_eq_generated hB W hW (show W.lo < 4 by norm_num [W])
    (show 4 < W.hi by norm_num [W]) h₁ h₂] at hy
  refine commute_rightAmp_of_generated ?_ (fun z hz => ?_) hy
  · rintro z (hz | hz)
    · exact Or.inl (star_mem hz)
    · exact Or.inr (star_mem hz)
  · rcases hz with hz | hz
    · refine hm.2 z ?_
      rw [hV.commutant_algebra hB hU h₁ (by norm_num [W, Interval.initial, hU₁])
        (by norm_num [W, Interval.initial, hU₀])]
      exact hz
    · rw [SetLike.mem_coe, Net.CircleRep.algebra_translate hn h₂
        (by norm_num [W, Interval.final, hn₀]) (by norm_num [W, Interval.final, hn₁])] at hz
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
      rw [rightAmp_eq_map]
      exact hc x

/-- **The move.** -/
theorem exists_carried_tensor (hB : B.IsConformal) (hV : V.IsVacuum) {M : Interval}
    (hM : M.hi - M.lo < 4) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    [CompleteSpace Hs] {N : VonNeumannAlgebra Hs}
    (π : (B.alg M).Elements →⋆ₐ[ℂ] (Hs →L[ℂ] Hs)) (hπ : IsNormalMap fun x => π x)
    (hπN : ∀ x, π x ∈ N) {m : HilbertTensor X V.space →L[ℂ] HilbertTensor X V.space}
    (hm : m ∈ spatialTensor A₁ (V.algebra M hM)) :
    ∃ n ∈ spatialTensor A₁ N, ∀ ξ : V.space →L[ℂ] Hs,
      (∀ x, π x ∘L ξ = ξ ∘L V.act M hM x) →
        n ∘L HilbertTensor.map 1 ξ = HilbertTensor.map 1 ξ ∘L m ∧
          star n ∘L HilbertTensor.map 1 ξ = HilbertTensor.map 1 ξ ∘L star m := by
  let actM := IsNormalMap.toRange (V.act M hM) (V.act_normal M hM)
  obtain ⟨τ, hτ, hτ'⟩ := actM.exists_inverse
    ⟨fun a b h => hV.act_injective hB M hM (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
  let κ : NormalStarAlgHom (V.algebra M hM) N := (NormalStarAlgHom.ofRep π hπ hπN).comp τ
  obtain ⟨Φ, hl, hr⟩ := (NormalStarAlgHom.id A₁).exists_tensor κ
  refine ⟨Φ ⟨m, hm⟩, (Φ ⟨m, hm⟩).2, fun ξ hξ => ?_⟩
  have hmap : ∀ (a : X →L[ℂ] X) (c : V.space →L[ℂ] V.space) (d : Hs →L[ℂ] Hs),
      d ∘L ξ = ξ ∘L c → HilbertTensor.map (1 : X →L[ℂ] X) ξ ∘L HilbertTensor.map a c =
        HilbertTensor.map a d ∘L HilbertTensor.map (1 : X →L[ℂ] X) ξ := fun a c d h =>
    HilbertTensor.ext fun p q => by
      simp only [ContinuousLinearMap.comp_apply, map_tensorVector, one_apply_eq_self]
      exact congrArg (tensorVector (a p)) (DFunLike.congr_fun h q).symm
  have key : ∀ z : (spatialTensor A₁ (V.algebra M hM)).toStarSubalgebra,
      HilbertTensor.map (1 : X →L[ℂ] X) ξ ∘L
          (z : HilbertTensor X V.space →L[ℂ] HilbertTensor X V.space) =
        Φ.rep z ∘L HilbertTensor.map (1 : X →L[ℂ] X) ξ := by
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := spatialTensor A₁ (V.algebra M hM))
      (G := tensorGenerators A₁ (V.algebra M hM)) le_rfl
      (spatialTensor A₁ (V.algebra M hM)).toStarSubalgebra.subtype Φ.rep
      ⟨fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩ Φ.isNormal _ ?_ z
    rintro _ (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
    · refine ⟨leftFactor (V.algebra M hM) ⟨a, ha⟩, rfl, ?_, ?_⟩
      · show _ = ((Φ (leftFactor (V.algebra M hM) ⟨a, ha⟩) : _) :
          HilbertTensor X Hs →L[ℂ] HilbertTensor X Hs) ∘L _
        rw [hl]
        show _ ∘L leftAmp a = leftAmp a ∘L _
        rw [leftAmp_eq_map, leftAmp_eq_map]
        exact hmap a 1 1 rfl
      · rw [show star (leftFactor (V.algebra M hM) ⟨a, ha⟩) =
          leftFactor (V.algebra M hM) (star ⟨a, ha⟩) from Subtype.ext (by
            show star (leftAmp a) = leftAmp (star a)
            rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one])]
        show _ = ((Φ (leftFactor (V.algebra M hM) (star ⟨a, ha⟩)) : _) :
          HilbertTensor X Hs →L[ℂ] HilbertTensor X Hs) ∘L _
        rw [hl]
        show _ ∘L leftAmp (star a) = leftAmp (star a) ∘L _
        rw [leftAmp_eq_map, leftAmp_eq_map]
        exact hmap _ 1 1 rfl
    · have hgen : ∀ e : (V.algebra M hM).toStarSubalgebra,
          HilbertTensor.map (1 : X →L[ℂ] X) ξ ∘L
            rightAmp (e : V.space →L[ℂ] V.space) =
          ((Φ (rightFactor A₁ e) : _) : HilbertTensor X Hs →L[ℂ] HilbertTensor X Hs) ∘L
            HilbertTensor.map (1 : X →L[ℂ] X) ξ := fun e => by
        rw [hr]
        show _ = rightAmp (π (τ e)) ∘L _
        rw [rightAmp_eq_map, rightAmp_eq_map]
        refine hmap 1 _ _ ((hξ (τ e)).trans (congrArg (ξ ∘L ·) ?_))
        exact congrArg Subtype.val
          (congrArg (fun g : NormalStarAlgHom (V.algebra M hM) (V.algebra M hM) => g e) hτ')
      refine ⟨rightFactor A₁ ⟨c, hc⟩, rfl, hgen ⟨c, hc⟩, ?_⟩
      rw [show star (rightFactor A₁ (⟨c, hc⟩ : (V.algebra M hM).toStarSubalgebra)) =
          rightFactor A₁ (star ⟨c, hc⟩) from Subtype.ext (by
            show star (rightAmp c) = rightAmp (star c)
            rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one])]
      exact hgen (star ⟨c, hc⟩)
  refine ⟨(key ⟨m, hm⟩).symm, ?_⟩
  refine Eq.trans ?_ (key (star ⟨m, hm⟩)).symm
  rw [map_star]
  rfl

end FieldTheoryResults.ConformalNets
