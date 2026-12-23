import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Channel
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.ClosedTrace
import Mathlib.LinearAlgebra.Trace

/-!
# Objects with the trace formula

An object whose coevaluation, averaged with its flip, is a combination of products has a finite
dimensional space on which the trace of a morphism is the mean of its two closed values.  These
properties pass to an object that is decomposed, under all closings, into morphisms through such
objects.

## Main definitions

* `Canon.SpinTQFT.IsTraceObject τ fl X`: the space is finite and has the trace formula.
* `Canon.SpinTQFT.IsDecomposed τ P Z`: the identity of `Z` is, under all closings, a combination
  of morphisms through objects with `P`.

## Main results

* `Canon.SpinTQFT.isTraceObject_of_mem_span`, `Canon.SpinTQFT.IsDecomposed.isTraceObject`,
  `Canon.SpinTQFT.IsDecomposed.tensor`, `Canon.SpinTQFT.IsDecomposed.trans`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinTQFT

open Space

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} {fl : Flips 𝒞}

variable (τ fl) in
/-- The space of the object is finite dimensional and the trace of a morphism on it is the mean of
the closed values of the morphism and of its flip. -/
structure IsTraceObject (X : 𝒞) : Prop where
  finite : Module.Finite ℂ (Space τ X)
  trace_map : ∀ (Y : 𝒞) [ExactPairing X Y] (h : X ⟶ X),
    LinearMap.trace ℂ (Space τ X) (Space.map h) =
      2⁻¹ * (τ (closedTrace X Y h) + τ (closedTrace X Y (h ≫ fl.app X)))

/-- An object whose coevaluation averaged with its flip is a combination of products has a finite
space with the trace formula. -/
theorem isTraceObject_of_mem_span (hone : τ (𝟙 _) = 1)
    (hmul : ∀ f g, τ (f ≫ g) = τ f * τ g) (X Y : 𝒞) [ExactPairing X Y]
    (hJ : vector τ (η_ X Y) + Space.map (fl.app X ▷ Y) (vector τ (η_ X Y)) ∈
      Submodule.span ℂ (Set.range fun p : (𝟙_ 𝒞 ⟶ X) × (𝟙_ 𝒞 ⟶ Y) =>
        vector τ (side p.1 p.2))) :
    IsTraceObject τ fl X := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hJ
  have hu : ∀ {W : 𝒞} (f : W ⟶ 𝟙_ 𝒞) (w : Space τ W),
      unitEquiv hmul hone (Space.map f w) = evaluate f w := fun f w =>
    (evaluate_map _ _ _).trans (by rw [Category.comp_id])
  let L : Space τ X →ₗ[ℂ] Space τ (X ⊗ Y) →ₗ[ℂ] Space τ X :=
    (join (τ := τ)).flip.compr₂ (Space.map ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom))
  have hL : ∀ v z, L v z =
      Space.map ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) (join z v) := fun _ _ => rfl
  have snake : ∀ v, L v (vector τ (η_ X Y)) = v := fun v => by
    have h : L.flip (vector τ (η_ X Y)) = LinearMap.id := hom_ext fun x => by
      simp only [LinearMap.flip_apply, hL, join_vector, map_vector, side_eq_left,
        Category.assoc, LinearMap.id_apply]
      rw [ExactPairing.evaluation_coevaluation_assoc]
      simp
    exact LinearMap.congr_fun h v
  have flip_snake : ∀ v, L v (Space.map (fl.app X ▷ Y) (vector τ (η_ X Y))) = v := fun v => by
    rw [hL, ← map_whiskerRight_join, map_map]
    have e : (fl.app X ▷ Y) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom =
        ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫ fl.app X := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
      simp
    rw [e, ← map_map, ← hL, snake, fl.map_app]
  let P : (𝟙_ 𝒞 ⟶ Y) → Space τ X →ₗ[ℂ] ℂ := fun b =>
    evaluate (ε_ X Y) ∘ₗ join (vector τ b)
  have side_snake : ∀ a b v, L v (vector τ (side a b)) = P b v • vector τ a := fun a b v => by
    rw [hL, ← join_vector, ← map_map, map_associator_join, ← map_map, map_whiskerLeft_join,
      map_rightUnitor_join hmul hone, hu]
    rfl
  have expand : ∀ v, v = (2⁻¹ : ℂ) • c.sum fun p r => r • P p.2 v • vector τ p.1 := fun v => by
    have h := congrArg (L v) hc
    simp only [map_finsuppSum, map_smul, side_snake, map_add, snake, flip_snake] at h
    rw [h]
    module
  have hfin : Module.Finite ℂ (Space τ X) := by
    classical
    refine ⟨⟨c.support.image fun p => vector τ p.1, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [expand v]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)
  refine ⟨hfin, fun Y' _ h => ?_⟩
  let T : Space τ (X ⊗ Y) →ₗ[ℂ] ℂ := evaluate (h ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y)
  have hmap : Space.map (τ := τ) h = (2⁻¹ : ℂ) • c.sum fun p r =>
      r • (P p.2).smulRight (Space.map h (vector τ p.1)) := LinearMap.ext fun v => by
    conv_lhs => rw [expand v]
    simp [Finsupp.sum, LinearMap.sum_apply]
  have hT : ∀ a b, P b (Space.map h (vector τ a)) = T (vector τ (side a b)) := fun a b => by
    rw [← join_vector, show T (join (vector τ a) (vector τ b)) =
      evaluate (ε_ X Y) (Space.map (β_ X Y).hom (Space.map (h ▷ Y)
        (join (vector τ a) (vector τ b)))) from by rw [evaluate_map, evaluate_map],
      map_whiskerRight_join, map_braiding_join]
    rfl
  have hTJ := congrArg T hc
  simp only [map_finsuppSum, map_smul, map_add, ← hT] at hTJ
  rw [hmap]
  simp only [map_smul, map_finsuppSum, LinearMap.trace_smulRight, hTJ]
  rw [smul_eq_mul, closedTrace_eq X Y' Y h, closedTrace_eq X Y' Y (h ≫ fl.app X)]
  simp only [T, evaluate_vector, evaluate_map, closedTrace, ← fl.naturality h, comp_whiskerRight,
    Category.assoc]

variable (τ) in
/-- Under all closings the identity of the object is a combination of morphisms through objects
with `P`. -/
def IsDecomposed (P : 𝒞 → Prop) (Z : 𝒞) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → 𝒞) (n : ∀ i, Z ⟶ S i) (m : ∀ i, S i ⟶ Z) (c : ι → ℂ),
    (∀ i, P (S i)) ∧ ∀ (W : 𝒞) (x : 𝟙_ 𝒞 ⟶ Z ⊗ W) (y : Z ⊗ W ⟶ 𝟙_ 𝒞),
      τ (x ≫ y) = ∑ i, c i * τ (x ≫ (n i ≫ m i) ▷ W ≫ y)

/-- An object decomposed into trace objects with duals is a trace object. -/
theorem IsDecomposed.isTraceObject {Z : 𝒞}
    (hZ : IsDecomposed τ (fun S => IsTraceObject τ fl S ∧ ∃ S', Nonempty (ExactPairing S S')) Z) :
    IsTraceObject τ fl Z := by
  obtain ⟨ι, _, S, n, m, c, hS, hid⟩ := hZ
  have hexp : ∀ v : Space τ Z, v = ∑ i, c i • Space.map (n i ≫ m i) v := fun v => by
    have h : (LinearMap.id : Space τ Z →ₗ[ℂ] Space τ Z) = ∑ i, c i • Space.map (n i ≫ m i) :=
      hom_ext fun x => ext_evaluate fun y => by
        simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
          map_smul, map_vector, evaluate_vector, smul_eq_mul]
        have := hid (𝟙_ 𝒞) (x ≫ (ρ_ Z).inv) ((ρ_ Z).hom ≫ y)
        simpa [rightUnitor_naturality_assoc] using this
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun h v
  have hSfin : ∀ i, Module.Finite ℂ (Space τ (S i)) := fun i => (hS i).1.finite
  have hfin : Module.Finite ℂ (Space τ Z) := by
    refine Module.Finite.of_surjective
      (∑ i, c i • (Space.map (m i)).comp (LinearMap.proj i) :
        (∀ i, Space τ (S i)) →ₗ[ℂ] Space τ Z) fun v => ⟨fun i => Space.map (n i) v, ?_⟩
    conv_rhs => rw [hexp v]
    simp [LinearMap.sum_apply, map_map]
  refine ⟨hfin, fun Y _ h => ?_⟩
  have hh : Space.map (τ := τ) h =
      ∑ i, c i • (Space.map (m i)).comp (Space.map (h ≫ n i)) := LinearMap.ext fun v => by
    conv_lhs => rw [hexp (Space.map h v)]
    simp [LinearMap.sum_apply, map_map]
  have key : ∀ g : Z ⟶ Z, τ (closedTrace Z Y g) =
      ∑ i, c i * τ (closedTrace Z Y (g ≫ n i ≫ m i)) := fun g => by
    have := hid Y (η_ Z Y ≫ g ▷ Y) ((β_ Z Y).hom ≫ ε_ Z Y)
    simpa [closedTrace, comp_whiskerRight] using this
  rw [hh, map_sum, key h, key (h ≫ fl.app Z), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨S', ⟨_⟩⟩ := (hS i).2
  rw [map_smul, smul_eq_mul, LinearMap.trace_comp_comm', ← Space.map_comp,
    (hS i).1.trace_map S']
  have e : (m i ≫ h ≫ n i) ≫ fl.app (S i) = m i ≫ (h ≫ fl.app Z) ≫ n i := by
    simp only [Category.assoc, fl.naturality]
  rw [e, closedTrace_comp_comm (X' := S') (Z' := Y) (m i),
    closedTrace_comp_comm (X' := S') (Z' := Y) (m i)]
  simp only [Category.assoc]
  ring

omit [SymmetricCategory 𝒞] in
/-- An object with `P` is decomposed. -/
theorem IsDecomposed.of_prop {P : 𝒞 → Prop} {Z : 𝒞} (h : P Z) : IsDecomposed τ P Z :=
  ⟨Unit, inferInstance, fun _ => Z, fun _ => 𝟙 Z, fun _ => 𝟙 Z, fun _ => 1, fun _ => h,
    fun W x y => by simp⟩

omit [SymmetricCategory 𝒞] in
/-- Decompositions compose. -/
theorem IsDecomposed.trans {P Q : 𝒞 → Prop} {Z : 𝒞} (h : IsDecomposed τ P Z)
    (hPQ : ∀ S, P S → IsDecomposed τ Q S) : IsDecomposed τ Q Z := by
  obtain ⟨ι, _, S, n, m, c, hS, hid⟩ := h
  choose κ fκ T n' m' c' hT hid' using fun i => hPQ (S i) (hS i)
  refine ⟨Σ i, κ i, inferInstance, fun p => T p.1 p.2, fun p => n p.1 ≫ n' p.1 p.2,
    fun p => m' p.1 p.2 ≫ m p.1, fun p => c p.1 * c' p.1 p.2, fun p => hT _ _, fun W x y => ?_⟩
  rw [hid W x y, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hid' i W (x ≫ n i ▷ W) (m i ▷ W ≫ y)
  simp only [comp_whiskerRight, Category.assoc] at h ⊢
  rw [h, Finset.mul_sum]
  simp only [mul_assoc]

/-- A tensor product is decomposed into the tensor products of the parts. -/
theorem IsDecomposed.tensor {P Q : 𝒞 → Prop} {Z Z' : 𝒞} (h : IsDecomposed τ P Z)
    (h' : IsDecomposed τ Q Z') :
    IsDecomposed τ (fun T => ∃ S S', P S ∧ Q S' ∧ T = S ⊗ S') (Z ⊗ Z') := by
  obtain ⟨ι, _, S, n, m, c, hS, hid⟩ := h
  obtain ⟨κ, _, T, n', m', c', hT, hid'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun p => S p.1 ⊗ T p.2, fun p => n p.1 ⊗ₘ n' p.2,
    fun p => m p.1 ⊗ₘ m' p.2, fun p => c p.1 * c' p.2,
    fun p => ⟨_, _, hS p.1, hT p.2, rfl⟩, fun W x y => ?_⟩
  have h₁ := hid (Z' ⊗ W) (x ≫ (α_ Z Z' W).hom) ((α_ Z Z' W).inv ≫ y)
  simp only [Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc] at h₁
  rw [h₁, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₂ := hid' (Z ⊗ W) (x ≫ (n i ≫ m i) ▷ Z' ▷ W ≫ (β_ Z Z').hom ▷ W ≫ (α_ Z' Z W).hom)
    ((α_ Z' Z W).inv ≫ (β_ Z' Z).hom ▷ W ≫ y)
  simp only [Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc _ (β_ Z' Z).hom, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp] at h₂
  rw [h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (β_ Z Z').hom ≫ (n' j ≫ m' j) ▷ Z ≫ (β_ Z' Z).hom = Z ◁ (n' j ≫ m' j) := by
    rw [BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, e]
  simp only [← tensorHom_def, tensorHom_comp_tensorHom, mul_assoc]

omit [SymmetricCategory 𝒞] in
/-- Decompositions pass along isomorphisms. -/
theorem IsDecomposed.of_iso {P : 𝒞 → Prop} {Z Z' : 𝒞} (e : Z ≅ Z') (h : IsDecomposed τ P Z) :
    IsDecomposed τ P Z' := by
  obtain ⟨ι, _, S, n, m, c, hS, hid⟩ := h
  refine ⟨ι, inferInstance, S, fun i => e.inv ≫ n i, fun i => m i ≫ e.hom, c, hS,
    fun W x y => ?_⟩
  have := hid W (x ≫ e.inv ▷ W) (e.hom ▷ W ≫ y)
  simp only [Category.assoc, inv_hom_whiskerRight_assoc] at this
  rw [this]
  simp [comp_whiskerRight]

end Canon.SpinTQFT

end
