/-
The split property for embeddings of either orientation.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# The split property for embeddings of either orientation

Two embeddings with disjoint ranges and the same orientation give an oriented homomorphism of the
spatial tensor product. For two that reverse the orientation, first reflect the two sources.

## Main results

* `ConformalNet.Net.IsConformal.exists_splitHom`: the homomorphism or antihomomorphism.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Interval

/-- The reflection of an interval about its midpoint. -/
def midReflect (I : Interval) : Emb I I :=
  Emb.reflect (I.lo + I.hi) (by simp) (by simp)

/-- It reverses the orientation. -/
theorem not_isPreserving_midReflect (I : Interval) : ¬ I.midReflect.IsPreserving :=
  Emb.not_isPreserving_reflect _ _ _

/-- It is an involution. -/
theorem midReflect_comp_self (I : Interval) : I.midReflect.comp I.midReflect = Emb.id I :=
  Emb.ext (funext fun x => Subtype.ext (sub_sub_cancel (I.lo + I.hi) (x : ℝ)))

/-- A composite reaches no new points. -/
theorem Emb.range_comp_subset {J K L : Interval} (g : Emb K L) (f : Emb J K) :
    (g.comp f).range ⊆ g.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

end Interval

namespace Net

/-- **The split property for two embeddings of the same orientation.** -/
theorem IsConformal.exists_splitHom {A : Net} (hA : A.IsConformal) {I J K : Interval}
    (f : Interval.Emb I K) (g : Interval.Emb J K) (h : f.IsPreserving ↔ g.IsPreserving)
    (hd : Disjoint f.range g.range) :
    ∃ Φ : (tensorAlg (A.alg I) (A.alg J)).Elements →ₗ[ℂ] (A.alg K).Elements,
      IsOrientedHom f.IsPreserving Φ ∧ (∀ x, Φ (leftFactor (A.alg J).alg x) = A.map f x) ∧
        ∀ y, Φ (rightFactor (A.alg I).alg y) = A.map g y := by
  by_cases hf : f.IsPreserving
  · refine (hA.split f g hf (h.1 hf) hd).elim fun Φ hΦ => ?_
    exact ⟨NormalStarAlgHom.toLinear (M := tensorAlg (A.alg I) (A.alg J)) (N := A.alg K) Φ,
      ⟨_root_.map_one Φ.toStarAlgHom, fun x => StarHomClass.map_star Φ.toStarAlgHom x,
        fun _ x y => _root_.map_mul Φ.toStarAlgHom x y, fun h => absurd hf h, Φ.isNormal⟩,
      hΦ.1, hΦ.2⟩
  · have hI := I.not_isPreserving_midReflect
    have hJ := J.not_isPreserving_midReflect
    have hf' : (f.comp I.midReflect).IsPreserving :=
      (Interval.Emb.isPreserving_comp f I.midReflect).2 (iff_of_false hf hI)
    have hg' : (g.comp J.midReflect).IsPreserving :=
      (Interval.Emb.isPreserving_comp g J.midReflect).2 (iff_of_false (fun hg => hf (h.2 hg)) hJ)
    have hr : IsOrientedHom False (A.map J.midReflect) := by
      have := A.isOrientedHom J.midReflect
      rwa [eq_false hJ] at this
    have hl : IsOrientedHom False (A.map I.midReflect) := by
      have := A.isOrientedHom I.midReflect
      rwa [eq_false hI] at this
    refine (hA.split _ _ hf' hg' (hd.mono (Interval.Emb.range_comp_subset _ _)
      (Interval.Emb.range_comp_subset _ _))).elim fun Φ hΦ => ?_
    refine (hl.exists_tensor hr (A.map_injective _) (A.map_injective _)).elim fun R hR => ?_
    have hΦ' : IsOrientedHom True (NormalStarAlgHom.toLinear
        (M := tensorAlg (A.alg I) (A.alg J)) (N := A.alg K) Φ) :=
      ⟨_root_.map_one Φ.toStarAlgHom, fun x => StarHomClass.map_star Φ.toStarAlgHom x,
        fun _ x y => _root_.map_mul Φ.toStarAlgHom x y, fun h => absurd trivial h, Φ.isNormal⟩
    refine ⟨_, hΦ'.comp hR.1 (by simp [hf]), fun x => ?_, fun y => ?_⟩
    · show Φ (R (leftFactor _ x)) = _
      rw [hR.2.2.1 x, hΦ.1, A.map_comp, ← A.map_comp I.midReflect, I.midReflect_comp_self,
        A.map_id]
    · show Φ (R (rightFactor _ y)) = _
      rw [hR.2.2.2 y, hΦ.2, A.map_comp, ← A.map_comp J.midReflect, J.midReflect_comp_self,
        A.map_id]

end Net

end ConformalNet
