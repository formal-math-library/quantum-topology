/-
The dimension of the space of an extended surface as the number of its product with the circle.
-/
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.ExtendedDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of the cylinder in a theory on extended surfaces

Two bent cylinders over a surface glue to the product of the surface and the circle, and with
suitable weights a theory on extended surfaces takes this closed bordism to the trace of the
identity of the space of the surface.

## Main results

* `BordismB.nonempty_homeomorph_prod_circle_of_isGluing_bentCylinder`
* `BordismB.ExtendedTQFTB.exists_closed_prod_circle_eq_finrank`
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The cylinder with both ends outgoing and the one with both ends incoming glue to a space
homeomorphic to the product with the circle. -/
theorem nonempty_homeomorph_prod_circle_of_isGluing_bentCylinder {m : ℕ}
    {M : ClosedOrientedManifold m}
    {X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
    {j₁ : (cylinder M).carrier → X.carrier} {j₂ : (cylinder M).carrier → X.carrier}
    (h : IsGluing (cylinder M).bendIn
      ((cylinder M).bendOut.relabelIn (sumComm M M.reverse) (preserves_sumComm M M.reverse))
      X j₁ j₂) :
    Nonempty (X.carrier ≃ₜ M.carrier × Circle) := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hu, hs⟩, -⟩ := h
  let e := (cylinderDiffeomorph M).toHomeomorph
  let H : ℝ → (cylinder M).carrier → M.carrier × Circle :=
    fun c w => ((e w).2, Circle.exp (Real.pi * (c + (e w).1.1)))
  have hH : ∀ c, Continuous (H c) := fun c => (continuous_snd.comp e.continuous).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add
      (continuous_subtype_val.comp (continuous_fst.comp e.continuous)))))
  have hin : ∀ x : M.carrier, H 0 ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) = (x, 1) ∧
      H 1 ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) = (x, Circle.exp Real.pi) := by
    intro x
    simp [H, e, cylinderDiffeomorph_inCollar_zero]
  have hout : ∀ x : M.carrier,
      H 0 ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) = (x, Circle.exp Real.pi) ∧
      H 1 ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) = (x, 1) := by
    intro x
    simp [H, e, cylinderDiffeomorph_outCollar_zero, show (1 : ℝ) + 1 = 2 by norm_num,
      mul_comm Real.pi]
  have hexp : ∀ c c' (w w' : (cylinder M).carrier), H c w = H c' w' →
      (e w).2 = (e w').2 ∧ ∃ k : ℤ, (c + (e w).1.1) - (c' + (e w').1.1) = 2 * k := by
    intro c c' w w' h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₂
    exact ⟨h₁, k, mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)⟩
  have hinj : ∀ c w w', H c w = H c w' → w = w' := by
    intro c w w' h
    obtain ⟨hx, k, hk⟩ := hexp c c w w' h
    have h1 := (e w).1.2
    have h2 := (e w').1.2
    have hk1 : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < k by linarith [h1.1, h1.2, h2.1, h2.2])
    have hk2 : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
    obtain rfl : k = 0 := by omega
    exact e.injective (Prod.ext (Subtype.ext (by push_cast at hk; linarith)) hx)
  have hseam : ∀ y : (M.sum M.reverse).carrier,
      H 0 ((cylinder M).bendIn.outCollar (Manifold.halfLineMk 0, y)) =
        H 1 (((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)).inCollar (Manifold.halfLineMk 0, y)) := by
    rintro (x | x)
    · exact (hout x).1.trans (hin x).2.symm
    · exact (hin x).1.trans (hout x).2.symm
  -- the two maps out of the two cylinders have the same fibres
  let G : (cylinder M).carrier ⊕ (cylinder M).carrier → X.carrier := Sum.elim j₁ j₂
  let K : (cylinder M).carrier ⊕ (cylinder M).carrier → M.carrier × Circle :=
    Sum.elim (H 0) (H 1)
  have hcross : ∀ w w', j₁ w = j₂ w' ↔ H 0 w = H 1 w' := by
    intro w w'
    refine (hs w w').trans ⟨?_, fun h => ?_⟩
    · rintro ⟨y, rfl, rfl⟩
      exact hseam y
    · obtain ⟨hx, k, hk⟩ := hexp 0 1 w w' h
      have h1 := (e w).1.2
      have h2 := (e w').1.2
      have hk1 : (-2 : ℤ) < k := by
        exact_mod_cast (show (-2 : ℝ) < k by linarith [h1.1, h1.2, h2.1, h2.2])
      have hk2 : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
      have hy : ∃ y : (M.sum M.reverse).carrier,
          w = (cylinder M).bendIn.outCollar (Manifold.halfLineMk 0, y) := by
        rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl <;> push_cast at hk
        · refine ⟨Sum.inl (e w).2, e.injective ?_⟩
          change e w = cylinderDiffeomorph M
            ((cylinder M).outCollar (Manifold.halfLineMk 0, (e w).2))
          rw [cylinderDiffeomorph_outCollar_zero]
          exact Prod.ext (Subtype.ext (show ((e w).1 : ℝ) = 1 by linarith [h1.2, h2.1])) rfl
        · refine ⟨Sum.inr (e w).2, e.injective ?_⟩
          change e w = cylinderDiffeomorph M
            ((cylinder M).inCollar (Manifold.halfLineMk 0, (e w).2))
          rw [cylinderDiffeomorph_inCollar_zero]
          exact Prod.ext (Subtype.ext (show ((e w).1 : ℝ) = 0 by linarith [h1.1, h2.2])) rfl
      obtain ⟨y, rfl⟩ := hy
      exact ⟨y, rfl, hinj 1 _ _ (h.symm.trans (hseam y))⟩
  have hfib : ∀ a b, G a = G b ↔ K a = K b := by
    rintro (w | w) (w' | w')
    · exact hi₁.eq_iff.trans ⟨fun h => by rw [h], hinj 0 w w'⟩
    · exact hcross w w'
    · exact eq_comm.trans ((hcross w' w).trans eq_comm)
    · exact hi₂.eq_iff.trans ⟨fun h => by rw [h], hinj 1 w w'⟩
  have hG : Surjective G := fun z => by
    rcases hu.symm.subset (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Sum.inl w, rfl⟩
    · exact ⟨Sum.inr w, rfl⟩
  have hK : Surjective K := by
    rintro ⟨x, z⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (Real.pi * t) = z :=
      ⟨(z : ℂ).arg / Real.pi, by rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]⟩
    set k : ℤ := ⌊t / 2⌋ with hk
    have h1 : (k : ℝ) ≤ t / 2 := Int.floor_le _
    have h2 : t / 2 < k + 1 := Int.lt_floor_add_one _
    by_cases h : t - 2 * k ≤ 1
    · refine ⟨Sum.inl (e.symm (⟨t - 2 * k, by constructor <;> linarith⟩, x)), ?_⟩
      simp only [K, H, Sum.elim_inl, Homeomorph.apply_symm_apply, Prod.mk.injEq, true_and]
      exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩
    · refine ⟨Sum.inr (e.symm (⟨t - 2 * k - 1, by constructor <;> linarith⟩, x)), ?_⟩
      simp only [K, H, Sum.elim_inr, Homeomorph.apply_symm_apply, Prod.mk.injEq, true_and]
      exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩
  obtain ⟨r, hr⟩ := hG.hasRightInverse
  have hrK : ∀ a, K (r (G a)) = K a := fun a => (hfib _ _).1 (hr (G a))
  have hq : Topology.IsQuotientMap G :=
    Topology.IsQuotientMap.of_surjective_continuous hG (hc₁.sumElim hc₂)
  have hf : Continuous (K ∘ r) := hq.continuous_iff.2 <| by
    simpa [Function.comp_def, hrK] using (hH 0).sumElim (hH 1)
  have hbij : Bijective (K ∘ r) := by
    refine ⟨fun z z' h => ?_, fun p => ?_⟩
    · rw [← hr z, ← hr z']
      exact (hfib _ _).2 h
    · obtain ⟨a, rfl⟩ := hK p
      exact ⟨G a, hrK a⟩
  exact ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij))⟩

namespace ExtendedTQFTB

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) (S : ExtendedSurface)

/-- **The dimension is the number of a product with the circle.**  For every extended surface some
closed extended bordism homeomorphic to its product with the circle has the dimension of the
space of the surface as its number. -/
theorem exists_closed_prod_circle_eq_finrank :
    ∃ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      Nonempty (X.toBordismB.carrier ≃ₜ S.surface.carrier × Circle) ∧
      Z.unit (Z.map X (Z.unit.symm 1)) = (Module.finrank ℂ (V S) : ℂ) := by
  have : FiniteDimensional ℂ (V S) := (Z.finiteDimensional_and_bijective_pairing S).1
  obtain ⟨n, hn⟩ := Z.exists_cylinder_zigzag S
  obtain ⟨m, hm, -⟩ := Z.exists_cylinder_inverse (S := S) n
  let g' := Z.map (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S)
  let cylO := ExtendedBordismB.cylinder S.surface.reverse (opposite S).isLagrangian
    (opposite S).isLagrangian
  let coev : ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S)) :=
    ⟨(cylinder S.surface).bendIn, 0⟩
  let ev : ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty :=
    ⟨(cylinder S.surface).bendOut, 0⟩
  let σ := ExtendedBordismB.mappingCylinder (S := S.sum (opposite S))
    (S' := (opposite S).sum S) (sumComm S.surface S.surface.reverse)
    (preserves_sumComm S.surface S.surface.reverse)
  obtain ⟨X₁, hX₁, h₁⟩ := Z.exists_comp σ ev
  obtain ⟨X₂, hX₂, h₂⟩ := Z.exists_comp
    ((⟨cylinder S.surface, m⟩ : ExtendedBordismB S S).sum cylO) X₁
  obtain ⟨X₃, hX₃, h₃⟩ := Z.exists_comp coev X₂
  obtain ⟨X₀, j₁, j₂, hj⟩ := exists_isGluing (cylinder S.surface).bendIn
    ((cylinder S.surface).bendOut.relabelIn (sumComm S.surface S.surface.reverse)
      (preserves_sumComm S.surface S.surface.reverse))
  have hcl : Hom.mk X₃.toBordismB = Hom.mk X₀ := by
    have eσ : Hom.mk σ.toBordismB = Hom.ofDiffeo (sumComm S.surface S.surface.reverse)
        (preserves_sumComm S.surface S.surface.reverse) := mk_mappingCylinder_toBordismB _
    have hid : Hom.mk ((⟨cylinder S.surface, m⟩ : ExtendedBordismB S S).sum cylO).toBordismB =
        (𝟙 (S.surface ⊗ S.surface.reverse) : S.surface ⊗ S.surface.reverse ⟶ _) :=
      (Hom.mk_tensor_mk _ _).symm.trans (id_tensorHom_id S.surface S.surface.reverse)
    rw [hX₃, hX₂, hX₁, eσ, hid]
    refine Eq.trans ?_ (Hom.mk_comp_mk_eq_of_isGluing hj)
    exact congrArg _ ((Hom.id_comp _).trans (Hom.ofDiffeo_comp_mk _ _ _))
  obtain ⟨ψ, -, -, -⟩ := Hom.mk_eq_mk_iff.1 hcl
  obtain ⟨φ⟩ := nonempty_homeomorph_prod_circle_of_isGluing_bentCylinder hj
  refine ⟨X₃, ⟨ψ.toHomeomorph.trans φ⟩, ?_⟩
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (Z.bentVector S)
  have hid : LinearMap.id = ∑ i ∈ F,
      ((Z.bentPairing S) i.2).smulRight (g' i.1) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    refine (hm x).symm.trans ?_
    rw [hn, hF, _root_.map_sum, _root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul g' _ _
  have hval : Z.unit (Z.map X₃ (Z.unit.symm 1)) = ∑ i ∈ F, Z.bentPairing S i.2 (g' i.1) := by
    rw [h₃, h₂, h₁]
    simp only [LinearMap.comp_apply]
    rw [show Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) (Z.bentVector S) from
      ((Z.tensor S (opposite S)).apply_symm_apply _).symm, hF, _root_.map_sum, _root_.map_sum,
      _root_.map_sum, _root_.map_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Z.map_sum, LinearMap.congr_fun (Z.map_cylinder (opposite S)), LinearMap.id_apply]
    exact congrArg (fun v => Z.unit (Z.map ev v)) (Z.map_braiding S (opposite S) _ _)
  rw [hval, ← LinearMap.trace_id, hid, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => (LinearMap.trace_smulRight _ _).symm

end ExtendedTQFTB

end BordismB
