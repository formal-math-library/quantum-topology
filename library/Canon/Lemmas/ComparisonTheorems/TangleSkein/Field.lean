/-
Over a field, the skein algebra of oriented tangles over a ring is the one in the skein category.
-/
import Canon.Lemmas.Homfly.SkeinCategory.RowAlgebra
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Evaluation
import Canon.Lemmas.MixedLemmas.HomflyTangle.UniversalProperty

/-!
# The skein algebra of oriented tangles over a field

Over a field and for `z ≠ 0` the skein algebra of oriented `n`-tangles is the algebra of
endomorphisms of `n` upward points in the framed HOMFLY-PT skein category.

## Main results

* `ComparisonTheorems.TangleSkein.fieldEquiv`: the isomorphism.
* `ComparisonTheorems.TangleSkein.fieldEquiv_ofBraid`: it keeps the classes of braids.
-/

open CategoryTheory MonoidalCategory TangleB BraidRep MixedLemmas.Homfly
open Homfly (SkeinCategory)

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

variable {K : Type w} [Field K] (x v : Kˣ) {z : K} (hz : z ≠ 0) (n : ℕ)

/-- The class of a tangle in the skein category, as a homomorphism. -/
def fieldHom : MixedLemmas.Homfly.TangleAlgebra K x v z n →ₐ[K]
    Published2.MortonTraczyk.TangleAlgebra K x v z n :=
  evaluation (SkeinCategory.tangleFunctor x v z (((↑v⁻¹ : K) - v) / z))
    (SkeinCategory.map_crossing x v z _) (SkeinCategory.map_kink x v z _) (by
      rw [SkeinCategory.map_circle, smul_smul, mul_div_cancel₀ _ hz]) n

/-- The class of a tangle. -/
theorem fieldHom_ofTangle (T : End (upRow n)) :
    fieldHom x v hz n (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T) =
      tangleValue (SkeinCategory.tangleFunctor x v z _) n T :=
  evaluation_ofTangle _ _ _ _ T

/-- The tangles span the endomorphisms of the skein category. -/
theorem fieldHom_surjective : Function.Surjective (fieldHom x v hz n) := by
  let F := SkeinCategory.tangleFunctor x v z (((↑v⁻¹ : K) - v) / z)
  let e := KazhdanWenzl.conjEndAlgEquiv (k := K) (tensorPowIso F up n).symm
  intro a
  obtain ⟨b, rfl⟩ := e.surjective a
  have hb : (b : F.obj (upRow n) ⟶ F.obj (upRow n)) ∈ Submodule.span K
      (Set.range fun T : upRow n ⟶ upRow n => F.map T) := SkeinCategory.mem_span_map x v z _ b
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨T, rfl⟩ := hb
    exact ⟨MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T, fieldHom_ofTangle x v hz n T⟩
  | zero => exact ⟨0, (map_zero _).trans (map_zero e).symm⟩
  | add b c _ _ hb hc =>
    obtain ⟨b', hb⟩ := hb
    obtain ⟨c', hc⟩ := hc
    exact ⟨b' + c', (map_add _ _ _).trans ((congrArg₂ _ hb hc).trans (map_add e b c).symm)⟩
  | smul r b _ hb =>
    obtain ⟨b', hb⟩ := hb
    exact ⟨r • b', (map_smul _ _ _).trans ((congrArg _ hb).trans (map_smul e r b).symm)⟩

/-- The skein category has no other relations between the tangles. -/
theorem fieldHom_injective : Function.Injective (fieldHom x v hz n) := by
  let F := SkeinCategory.tangleFunctor x v z (((↑v⁻¹ : K) - v) / z)
  let e := KazhdanWenzl.conjEndAlgEquiv (k := K) (tensorPowIso F up n).symm
  obtain ⟨L, hL, -⟩ := MixedLemmas.existsUnique_linearMap_skein x v z (((↑v⁻¹ : K) - v) / z)
    (u := upRow n) (w := upRow n) (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z)
    (fun _ f g => MixedLemmas.Homfly.TangleAlgebra.ofTangle_crossing_left x v z f g)
    (fun _ f g => MixedLemmas.Homfly.TangleAlgebra.ofTangle_kink_left x v z f g)
    (fun _ f g => by
      rw [div_eq_inv_mul, mul_smul,
        ← MixedLemmas.Homfly.TangleAlgebra.ofTangle_circle_left x v z f g,
        inv_smul_smul₀ hz])
  let L' : End (F.obj (upRow n)) →ₗ[K] MixedLemmas.Homfly.TangleAlgebra K x v z n := L
  have key : (L' ∘ₗ e.symm.toLinearMap) ∘ₗ (fieldHom x v hz n).toLinearMap = LinearMap.id :=
    LinearMap.ext_on_range MixedLemmas.Homfly.TangleAlgebra.span_range_ofTangle fun T =>
      (congrArg (L' ∘ e.symm) (fieldHom_ofTangle x v hz n T)).trans
        ((congrArg L' (e.symm_apply_apply (F.map T))).trans (hL T))
  exact Function.LeftInverse.injective (g := L' ∘ e.symm) (LinearMap.congr_fun key)

/-- **Over a field the skein algebra of oriented tangles is the one in the skein category.** -/
def fieldEquiv : MixedLemmas.Homfly.TangleAlgebra K x v z n ≃ₐ[K]
    Published2.MortonTraczyk.TangleAlgebra K x v z n :=
  AlgEquiv.ofBijective (fieldHom x v hz n)
    ⟨fieldHom_injective x v hz n, fieldHom_surjective x v hz n⟩

/-- The isomorphism keeps the classes of tangles. -/
theorem fieldEquiv_ofTangle (T : End (upRow n)) :
    fieldEquiv x v hz n (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T) =
      tangleValue (SkeinCategory.tangleFunctor x v z _) n T :=
  fieldHom_ofTangle x v hz n T

/-- The isomorphism keeps the classes of braids. -/
theorem fieldEquiv_ofBraid (b : Braid.BraidGroup n) :
    fieldEquiv x v hz n (MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z b) =
      Published2.MortonTraczyk.TangleAlgebra.ofBraid x v z b :=
  evaluation_ofBraid _ _ _ _ b

end ComparisonTheorems.TangleSkein

end
