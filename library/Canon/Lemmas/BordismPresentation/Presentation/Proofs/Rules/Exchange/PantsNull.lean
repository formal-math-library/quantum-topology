/-
A handle one of whose tubes is null-homotopic.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Loops
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Cuts
import Canon.Lemmas.Topology.DiscCone

/-!
# A null tube of a handle

A map of a pair of pants which is null-homotopic on one leg extends over the disc in that hole of
the planar model; in the unit disc with the other hole alone the waist shrinks onto the other leg.
So a map of a handle which kills one of its tubes makes the waist the other.

## Main definitions

* `BordismPresentation.levelLoop W t f`: a loop of the incoming manifold at the level `t` of the
  collar.
* `BordismPresentation.StandardPiece.componentHandleMap`: a handle inside its component, as a
  continuous map.

## Main results

* `homotopic_outEnd_of_nullhomotopic_inr`, `_inl`: the waist of pants with a null leg.
* `homotopic_inEnd_of_nullhomotopic_rightLevel`, `_meridian`: the waist of a handle with a null
  tube.
* `StandardPiece.sameCircle_neckLoop_of_nullhomotopic`: the neck before such a handle.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation

open Generation Surgery

section Level

variable {M N : ClosedOrientedManifold 1}

/-- The loop `f` of the incoming manifold at the level `t` of the collar. -/
def levelLoop (W : BordismB M N) (t : ℝ) (f : C(Circle, M.carrier)) : C(Circle, W.carrier) :=
  ⟨fun z => W.inCollar (halfLineMk t, f z),
    W.isOpenEmbedding_inCollar.continuous.comp (continuous_const.prodMk f.continuous)⟩

/-- All levels of a loop are homotopic. -/
theorem homotopic_levelLoop (W : BordismB M N) (t t' : ℝ) (f : C(Circle, M.carrier)) :
    (levelLoop W t f).Homotopic (levelLoop W t' f) :=
  ⟨{ toFun := fun p => W.inCollar (halfLineMk ((1 - p.1) * t + p.1 * t'), f p.2)
     continuous_toFun := W.isOpenEmbedding_inCollar.continuous.comp
       ((Manifold.continuous_halfLineMk.comp (by fun_prop)).prodMk
         (f.continuous.comp continuous_snd))
     map_zero_left := fun z => by simp [levelLoop]
     map_one_left := fun z => by simp [levelLoop] }⟩

end Level

variable {X : Type*} [TopologicalSpace X] {W : BordismB (circle.sum circle) circle}
  {ι : W.carrier → ℂ}

/-- The circle of the first incoming end. -/
abbrev firstCircle : C(Circle, (circle.sum circle).carrier) :=
  ⟨Sum.inl, continuous_inl⟩

/-- The circle of the second incoming end. -/
abbrev secondCircle : C(Circle, (circle.sum circle).carrier) :=
  ⟨Sum.inr, continuous_inr⟩

/-- **The waist of pants with a null hole.**  A map of pants with holes at the opposite places
`±d` which is null-homotopic round the hole at `d` takes the waist to the loop round the other. -/
theorem homotopic_outEnd_of_nullhomotopic_hole (hW : IsStandardPants W ι) (F : C(W.carrier, X))
    {d : ℂ} (hd : ‖d‖ = 1 / 4) {A B : C(Circle, W.carrier)}
    (hA : ∀ u : Circle, ι (A u) = -d + (u : ℂ) / 12) (hB : ∀ u : Circle, ι (B u) = d + (u : ℂ) / 12)
    (hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 12 ≤ ‖z + d‖ → 1 / 12 ≤ ‖z - d‖ → z ∈ range ι)
    (hle : ∀ x, 1 / 12 ≤ ‖ι x - d‖) (hn : (F.comp B).Nullhomotopic) :
    (F.comp W.outEnd).Homotopic (F.comp A) := by
  classical
  have hι : IsClosedEmbedding ι := hW.1.2.1.continuous.isClosedEmbedding hW.1.1
  have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hout : ∀ u : Circle, ι (W.outEnd u) = u := fun u =>
    (hW.2.2.2.2 (halfLineMk 0, u)).trans (by simp [h0])
  obtain ⟨c, hc⟩ := hn
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic (γ := F.comp B) ⟨c, hc⟩
  -- the map extended over the hole
  set E : ℂ → X := extend ι F fun _ => c
  set D : ℂ → X := extend Subtype.val g fun _ => c
  set G : ℂ → X := fun z => if ‖z - d‖ ≤ 1 / 12 then D (12 * (z - d)) else E z
  have hEι : ∀ x, E (ι x) = F x := fun x => hι.injective.extend_apply _ _ x
  have hG : ∀ x, G (ι x) = F x := fun x => by
    show (if _ then _ else _) = _
    split_ifs with h
    · have hx : ‖ι x - d‖ = 1 / 12 := le_antisymm h (hle x)
      let u : Circle := ⟨12 * (ι x - d), mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, hx]; norm_num)⟩
      have hu : x = B u := hι.injective (by rw [hB]; simp [u])
      exact (Subtype.val_injective.extend_apply g (fun _ => c) (Circle.toClosedBall u)).trans
        ((hg u).trans (congrArg F hu.symm))
    · exact hEι x
  have hGr : ContinuousOn G (range ι) := by
    rw [← image_univ]
    exact hι.isEmbedding.isInducing.continuousOn_image_iff.2
      ((F.continuous.congr fun x => (hG x).symm).continuousOn)
  have hD : ContinuousOn D (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    (g.continuous.congr fun z => (Subtype.val_injective.extend_apply g (fun _ => c) z).symm)
  have hGb : ContinuousOn G (closedBall d (1 / 12)) :=
    (hD.comp (by fun_prop : Continuous fun z : ℂ => 12 * (z - d)).continuousOn
      fun z hz => by
        rw [mem_closedBall_zero_iff, norm_mul]
        rw [mem_closedBall, dist_eq_norm] at hz
        norm_num
        linarith).congr fun z hz => if_pos (by rwa [mem_closedBall, dist_eq_norm] at hz)
  have hGc := hGr.union_of_isClosed hGb hι.isClosed_range isClosed_closedBall
  -- the shrinking circle
  let Γ : I × Circle → ℂ := fun p =>
    -((p.1 : ℝ) : ℂ) * d + ((1 - 11 * (p.1 : ℝ) / 12 : ℝ) : ℂ) * (p.2 : ℂ)
  have hΓ : Continuous Γ := by fun_prop
  have hΓm : ∀ p, Γ p ∈ range ι ∪ closedBall d (1 / 12) := by
    rintro ⟨⟨s, hs0, hs1⟩, u⟩
    have hb : ‖((1 - 11 * s / 12 : ℝ) : ℂ) * (u : ℂ)‖ = 1 - 11 * s / 12 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      linarith
    have h1 : ‖Γ (⟨s, hs0, hs1⟩, u)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [hb]
      simp [abs_of_nonneg hs0, hd]
      linarith
    have h2 : 1 / 12 ≤ ‖Γ (⟨s, hs0, hs1⟩, u) + d‖ := by
      have e : Γ (⟨s, hs0, hs1⟩, u) + d =
          ((1 - 11 * s / 12 : ℝ) : ℂ) * (u : ℂ) - ((s - 1 : ℝ) : ℂ) * d := by
        simp only [Γ]; push_cast; ring
      rw [e]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith), hd]
      linarith
    by_cases h3 : ‖Γ (⟨s, hs0, hs1⟩, u) - d‖ ≤ 1 / 12
    · exact .inr (by rwa [mem_closedBall, dist_eq_norm])
    · exact .inl (hmem _ h1 h2 (not_le.1 h3).le)
  exact ⟨{
    toFun := fun p => G (Γ p)
    continuous_toFun := hGc.comp_continuous hΓ hΓm
    map_zero_left := fun (u : Circle) =>
      (congrArg G (Eq.trans (by simp [Γ]) (hout u).symm)).trans (hG _)
    map_one_left := fun (u : Circle) =>
      (congrArg G (Eq.trans (by simp [Γ]; ring) (hA u).symm)).trans (hG _) }⟩

/-- The planar places of the first incoming end. -/
theorem apply_levelLoop_firstCircle (hW : IsStandardPants W ι) (u : Circle) :
    ι (levelLoop W 0 firstCircle u) = -1 / 4 + (u : ℂ) / 12 :=
  (hW.2.2.1 (halfLineMk 0, u)).trans (by
    simp [show (halfLineMk 0).1 0 = (0 : ℝ) from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    ring)

/-- The planar places of the second incoming end. -/
theorem apply_levelLoop_secondCircle (hW : IsStandardPants W ι) (u : Circle) :
    ι (levelLoop W 0 secondCircle u) = 1 / 4 + (u : ℂ) / 12 :=
  (hW.2.2.2.1 (halfLineMk 0, u)).trans (by
    simp [show (halfLineMk 0).1 0 = (0 : ℝ) from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    ring)

/-- **The waist of pants with a null second leg.**  A map of standard pants null-homotopic on a
level of the second leg takes the waist to a loop homotopic to the image of each level of the
first. -/
theorem homotopic_outEnd_of_nullhomotopic_inr (hW : IsStandardPants W ι) (F : C(W.carrier, X))
    {t t' : ℝ} (hn : (F.comp (levelLoop W t secondCircle)).Nullhomotopic) :
    (F.comp W.outEnd).Homotopic (F.comp (levelLoop W t' firstCircle)) := by
  obtain ⟨c, hc⟩ := hn
  refine (homotopic_outEnd_of_nullhomotopic_hole hW F (d := 1 / 4) (by norm_num)
    (fun u => (apply_levelLoop_firstCircle hW u).trans (by ring))
    (apply_levelLoop_secondCircle hW) (fun z h1 h2 h3 => hW.2.1.ge ⟨h1, h2, h3⟩)
    (fun x => (hW.2.1.le (mem_range_self x)).2.2)
    ⟨c, ((ContinuousMap.Homotopic.refl F).comp (homotopic_levelLoop W 0 t _)).trans hc⟩).trans
    ((ContinuousMap.Homotopic.refl F).comp (homotopic_levelLoop W 0 t' firstCircle))

/-- **The waist of pants with a null first leg.**  The same with the legs exchanged. -/
theorem homotopic_outEnd_of_nullhomotopic_inl (hW : IsStandardPants W ι) (F : C(W.carrier, X))
    {t t' : ℝ} (hn : (F.comp (levelLoop W t firstCircle)).Nullhomotopic) :
    (F.comp W.outEnd).Homotopic (F.comp (levelLoop W t' secondCircle)) := by
  obtain ⟨c, hc⟩ := hn
  refine (homotopic_outEnd_of_nullhomotopic_hole hW F (d := -1 / 4) (by norm_num)
    (fun u => (apply_levelLoop_secondCircle hW u).trans (by ring))
    (apply_levelLoop_firstCircle hW) (fun z h1 h2 h3 => hW.2.1.ge ⟨h1, ?_, ?_⟩)
    (fun x => by
      have h := (hW.2.1.le (mem_range_self x)).2.1
      rwa [show ι x - -1 / 4 = ι x + 1 / 4 by ring])
    ⟨c, ((ContinuousMap.Homotopic.refl F).comp (homotopic_levelLoop W 0 t _)).trans hc⟩).trans
    ((ContinuousMap.Homotopic.refl F).comp (homotopic_levelLoop W 0 t' secondCircle))
  · rwa [show z + 1 / 4 = z - -1 / 4 by ring]
  · rwa [show z - 1 / 4 = z + -1 / 4 by ring]

/-- The meridian of a handle as a loop. -/
abbrev meridianLoop (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    C(Circle, (glue W.reverse W).carrier) :=
  (⟨glueL W.reverse W, (isGluing_glueL_glueR _ _).continuous_left⟩ :
    C(W.carrier, (glue W.reverse W).carrier)).comp (levelLoop W t firstCircle)

/-- The second tube of a handle as a loop. -/
abbrev rightLevelLoop (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    C(Circle, (glue W.reverse W).carrier) :=
  (⟨glueL W.reverse W, (isGluing_glueL_glueR _ _).continuous_left⟩ :
    C(W.carrier, (glue W.reverse W).carrier)).comp (levelLoop W t secondCircle)

/-- The loop goes around the meridian. -/
theorem range_meridianLoop (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    range (meridianLoop W t) = handleMeridian W t :=
  range_comp (glueL W.reverse W) _

/-- **The waist of a handle with a null tube.** -/
theorem homotopic_inEnd_of_nullhomotopic_rightLevel (hW : IsStandardPants W ι)
    (F : C((glue W.reverse W).carrier, X)) {t t' : ℝ}
    (hn : (F.comp (rightLevelLoop W t)).Nullhomotopic) :
    (F.comp (glue W.reverse W).inEnd).Homotopic (F.comp (meridianLoop W t')) := by
  let e : C(W.carrier, (glue W.reverse W).carrier) :=
    ⟨glueL W.reverse W, (isGluing_glueL_glueR _ _).continuous_left⟩
  rw [show F.comp (glue W.reverse W).inEnd = (F.comp e).comp W.outEnd from
    ContinuousMap.ext fun u => congrArg F (Separating.glueL_inCollar W.reverse W u).symm]
  exact homotopic_outEnd_of_nullhomotopic_inr hW (F.comp e) (t := t) hn

/-- **The waist of a handle with a null first tube.** -/
theorem homotopic_inEnd_of_nullhomotopic_meridian (hW : IsStandardPants W ι)
    (F : C((glue W.reverse W).carrier, X)) {t t' : ℝ}
    (hn : (F.comp (meridianLoop W t)).Nullhomotopic) :
    (F.comp (glue W.reverse W).inEnd).Homotopic (F.comp (rightLevelLoop W t')) := by
  let e : C(W.carrier, (glue W.reverse W).carrier) :=
    ⟨glueL W.reverse W, (isGluing_glueL_glueR _ _).continuous_left⟩
  rw [show F.comp (glue W.reverse W).inEnd = (F.comp e).comp W.outEnd from
    ContinuousMap.ext fun u => congrArg F (Separating.glueL_inCollar W.reverse W u).symm]
  exact homotopic_outEnd_of_nullhomotopic_inl hW (F.comp e) (t := t) hn

namespace StandardPiece

open Generation Model TwoBordism Oriented.CobBicat

variable {J : BuildInput} (hA : J.data.IsAnomalyFree) {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)

/-- A handle inside its standard component. -/
def componentHandleMap (g : ℕ) (i : Fin g) :
    C((handleBordism J).carrier, (componentValue (builtModel hA) g).carrier) :=
  ⟨componentHandle J g i, (isInteriorPiece_componentHandle g i).continuous⟩

/-- The neck before a handle is its incoming end. -/
theorem neckLoop_castSucc (g : ℕ) (i : Fin g) :
    neckLoop hA g i.castSucc = (componentHandleMap hA g i).comp (handleBordism J).inEnd :=
  ContinuousMap.ext fun u =>
    congrArg (fun v => glueR J.unit _ (glueL (handlesValue J g) (BordismB.reverse J.unit) v))
      (rowNeck_castSucc g i u)

include hι in
/-- **The neck before a handle with a null tube is the meridian.** -/
theorem sameCircle_neckLoop_of_nullhomotopic {g : ℕ} (i : Fin g)
    (F : C((componentValue (builtModel hA) g).carrier, X)) {t t' : ℝ}
    (hn : (F.comp ((componentHandleMap hA g i).comp (rightLevelLoop J.mul t))).Nullhomotopic) :
    SameCircle (F.comp (neckLoop hA g i.castSucc))
      (F.comp ((componentHandleMap hA g i).comp (meridianLoop J.mul t'))) := by
  rw [neckLoop_castSucc]
  exact .inl (homotopic_inEnd_of_nullhomotopic_rightLevel hι
    (F.comp (componentHandleMap hA g i)) hn)

include hι in
/-- **The neck before a handle with a null meridian is the second tube.** -/
theorem sameCircle_neckLoop_of_nullhomotopic_meridian {g : ℕ} (i : Fin g)
    (F : C((componentValue (builtModel hA) g).carrier, X)) {t t' : ℝ}
    (hn : (F.comp ((componentHandleMap hA g i).comp (meridianLoop J.mul t))).Nullhomotopic) :
    SameCircle (F.comp (neckLoop hA g i.castSucc))
      (F.comp ((componentHandleMap hA g i).comp (rightLevelLoop J.mul t'))) := by
  rw [neckLoop_castSucc]
  exact .inl (homotopic_inEnd_of_nullhomotopic_meridian hι
    (F.comp (componentHandleMap hA g i)) hn)

end StandardPiece

end BordismPresentation
