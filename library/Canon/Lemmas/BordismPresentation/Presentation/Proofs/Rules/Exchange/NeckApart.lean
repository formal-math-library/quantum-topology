/-
Any two necks of a standard component are apart.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Loops

/-!
# Necks apart

A neck pushed along its collar is homotopic to it and meets no neck, so any two necks of a
standard component, two copies of one among them, are apart.

## Main results

* `BordismPresentation.StandardPiece.exists_pushedNeck`: the pushed neck of a row.
* `BordismPresentation.StandardPiece.apart_neckLoop`: necks apart.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology BordismB BordismB.TwoBordism
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

/-- A circle at a positive level of a collar misses the boundary. -/
private theorem inCollar_one_ne_inCollar_zero {M N : ClosedOrientedManifold 1}
    (W : BordismB M N) (u v : M.carrier) :
    W.inCollar (halfLineMk 1, u) ≠ W.inCollar (halfLineMk 0, v) := fun e => by
  have h := congrArg (fun p => halfLineCoord (Prod.fst p)) (W.injective_inCollar e)
  simp only [Manifold.halfLineCoord_mk_of_nonneg zero_le_one,
    Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h
  exact one_ne_zero h

variable {J : BuildInput}

/-- **A neck of a row pushed off all the necks.** -/
theorem exists_pushedNeck : ∀ (k : ℕ) (j : Fin (k + 1)),
    ∃ G : circle.carrier × I → (handlesValue J k).carrier, Continuous G ∧
      (∀ w, G (w, 0) = rowNeck J k j w) ∧ Injective (fun w => G (w, 1)) ∧
        ∀ l w v, G (w, 1) ≠ rowNeck J k l v := by
  have path : ∀ {M N : ClosedOrientedManifold 1} (W : BordismB M N),
      Continuous fun p : M.carrier × I => W.inCollar (halfLineMk (p.2 : ℝ), p.1) := fun W =>
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      ((Manifold.continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)
  intro k
  induction k with
  | zero =>
    intro j
    refine ⟨_, path (handlesValue J 0), fun w => rfl, fun u v e => ?_, fun l w v => ?_⟩
    · exact congrArg Prod.snd ((handlesValue J 0).injective_inCollar e)
    · exact inCollar_one_ne_inCollar_zero _ w v
  | succ k ih =>
    intro j
    have hg := isGluing_glueL_glueR (handleBordism J) (handlesValue J k)
    induction j using Fin.cases with
    | zero =>
      refine ⟨_, path (handlesValue J (k + 1)), fun w => (rowNeck_zero (k + 1) w).symm,
        fun u v e => congrArg Prod.snd ((handlesValue J (k + 1)).injective_inCollar e),
        fun l w v => ?_⟩
      induction l using Fin.cases with
      | zero => exact inCollar_one_ne_inCollar_zero _ w v
      | succ l =>
        intro e
        obtain ⟨z, hz, -⟩ := (hg.eq_iff _ _).1
          (e : glueL (handleBordism J) (handlesValue J k)
            ((handleBordism J).inCollar (halfLineMk 1, w)) = glueR _ _ (rowNeck J k l v))
        exact inCollar_ne_outCollar _ _ _ hz
    | succ j =>
      obtain ⟨G, hG, h₀, hi, hd⟩ := ih j
      refine ⟨_, hg.continuous_right.comp hG, fun w => congrArg _ (h₀ w),
        hg.injective_right.comp hi, fun l w v => ?_⟩
      induction l using Fin.cases with
      | zero =>
        intro e
        obtain ⟨z, hz, -⟩ := (hg.eq_iff _ _).1
          ((e.trans (rowNeck_zero (k + 1) v)).symm :
            glueL (handleBordism J) (handlesValue J k)
              ((handleBordism J).inCollar (halfLineMk 0, v)) = glueR _ _ (G (w, 1)))
        exact inCollar_ne_outCollar _ _ _ hz
      | succ l => exact fun e => hd l w v (hg.injective_right e)

variable (hA : J.data.IsAnomalyFree) (hs : List ℕ)

/-- **Two necks are apart.** -/
theorem apart_neckLoop {g : ℕ} (j l : Fin (g + 1)) :
    Apart (some (inHead hA hs (neckLoop hA g j))) (some (inHead hA hs (neckLoop hA g l))) := by
  obtain ⟨G, hG, h₀, hi, hd⟩ := exists_pushedNeck (J := J) g j
  let e : (handlesValue J g).carrier → (componentValue (builtModel hA) g).carrier :=
    glueR J.unit _ ∘ glueL (handlesValue J g) (BordismB.reverse J.unit)
  have he : Continuous e := (isGluing_glueL_glueR _ _).continuous_right.comp
    (isGluing_glueL_glueR _ _).continuous_left
  have he' : Injective e := (isGluing_glueL_glueR _ _).injective_right.comp
    (isGluing_glueL_glueR _ _).injective_left
  let q : C(Circle, (componentValue (builtModel hA) g).carrier) :=
    ⟨fun u => e (G (u, 1)), he.comp (hG.comp (continuous_id.prodMk continuous_const))⟩
  rintro a ⟨⟩ b ⟨⟩
  refine ⟨(inFirst _ _).comp q, _, .inl ?_, .refl _, (isEmbedding_inFirst _ _).comp
    (q.continuous.isClosedEmbedding (he'.comp hi)).isEmbedding,
    (isEmbedding_inFirst _ _).comp (isEmbedding_neckLoop hA _ _), ?_⟩
  · exact (ContinuousMap.Homotopic.refl (inFirst _ _)).comp
      ⟨{ toFun := fun p => e (G (p.2, p.1))
         continuous_toFun := he.comp (hG.comp continuous_swap)
         map_zero_left := fun u => congrArg e (h₀ u)
         map_one_left := fun _ => rfl }⟩
  · rw [range_inHead]
    refine Disjoint.mono_right (range_inHead hA hs _).le ?_
    refine disjoint_image_of_injective (isEmbedding_inFirst _ _).injective ?_
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hd l u v (he' hv.symm)

end BordismPresentation.StandardPiece
