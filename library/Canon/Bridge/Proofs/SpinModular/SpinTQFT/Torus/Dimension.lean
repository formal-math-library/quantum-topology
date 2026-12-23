/-
The dimension of the space of a surface bounding a standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPairPairing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenusOneTrace
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The dimension of the space of a surface that bounds a standard handlebody

For a connected surface with a collar in the standard handlebody of genus `g` the tests of the
handlebody side identify the state space of the handlebody with the dual of the space of the
surface, so the two have one dimension.  For the torus at a primitive `4 r`-th root of unity it
is `r - 1`.

## Main results

* `Canon.bhmvSpace.finrank_eq_of_collar`
* `Canon.GenusOneSpace.finrank_eq_sub_one`
-/

noncomputable section

open Set Function Module
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

namespace Canon

namespace StandardPair

variable {g : ℕ} {S : ExtendedSurface}
  {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} (hp₀ : p₀ ∉ range c) {p : ℕ} {a : ℂˣ}
  {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
  (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
include hp₀ hp ha hθ

/-- A combination of tests that gives the functional zero has class zero in the state space. -/
theorem vector_eq_zero_of_linearCombination_evaluate_eq_zero
    (x : {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
      ∀ i t, (K.band i t).proj ∈
        (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier} →₀ ℂ)
    (hx : (Finsupp.linearCombination ℂ fun K => bhmvSpace.evaluate θ
      ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)) x = 0) :
    (Finsupp.linearCombination ℂ fun K => bhmvStateSpace.vector ℂ a
      ((K.1 : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space).map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv)) x = 0 := by
  let Test := {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
    ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier}
  let skein : (Test →₀ ℂ) →ₗ[ℂ]
      SkeinModule (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a :=
    Finsupp.linearCombination ℂ fun K =>
      SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a K.1
  let near := SkeinModule.map ℂ a (contMDiff_nearMap hc) (injective_nearMap hc)
    (isOrientationPreserving_nearMap (p₀ := p₀) hc)
  have hstate : ∀ y : Test →₀ ℂ, (Finsupp.linearCombination ℂ fun K => bhmvStateSpace.vector ℂ a
      ((K.1 : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space).map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv)) y =
      Submodule.Quotient.mk (near (skein y)) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, hf, hf', Submodule.Quotient.mk_add]
    | single K r =>
      simp only [skein, near, Finsupp.linearCombination_single, map_smul,
        Submodule.Quotient.mk_smul]
      exact congrArg (r • ·) (congrArg Submodule.Quotient.mk (SkeinModule.map_mk
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap (p₀ := p₀) hc) _)).symm
  rw [hstate, Submodule.Quotient.mk_eq_zero]
  obtain ⟨k, hk⟩ := exists_evaluate_eq_bracket hc hp₀ hp ha hθ
  have hC : LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k ≠ 0 :=
    mul_ne_zero (LinkDiagram.eta_ne_zero ha hp)
      (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))
  refine mem_pairingRadical.2 fun K hK => ?_
  have hK' : Disjoint K.image
      (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))) := by
    rwa [Subtype.range_coe_subtype] at hK
  obtain ⟨L, hL, hL0, hLK⟩ := exists_farLink_support_eq hc hp₀ K hK'
  let U := SkeinModule.unionMap ℂ a (contMDiff_subtype_val (I := 𝓡 3)
    (U := standardHandlebodyUnion [g])) Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation [g]) K hK
  have hlink : ∀ M : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space,
      SkeinModule.unionMap ℂ a (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
        (Subtype.val_injective.comp (injective_nearMap hc))
        (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
        (farLink hc hp₀ L hL hL0) (disjoint_farLink_nearMap hc hp₀ L)
        (SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a M) =
      U (near (SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a
        M)) := fun M => by
    refine (SkeinModule.unionMap_mk _ _ _ _ _ M).trans (Eq.trans ?_ (((congrArg U
      (SkeinModule.map_mk (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap (p₀ := p₀) hc) M))).trans
        (SkeinModule.unionMap_mk _ _ _ K hK _)).symm)
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    refine (FramedLink.support_union _ _ _).trans (Eq.trans ?_ (FramedLink.support_union _ _ _).symm)
    refine congrArg₂ (· ∪ ·) ((FramedLink.support_map ..).trans
      (Eq.trans ?_ ((congrArg _ (FramedLink.support_map ..)).symm.trans
        (FramedLink.support_map ..).symm))) hLK
    exact (image_image_tangentMap (fun v _ => (contMDiff_nearMap hc).mdifferentiable (by simp) _)
      fun v _ => contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _).symm
  have key : ∀ y : Test →₀ ℂ, (Finsupp.linearCombination ℂ fun K => bhmvSpace.evaluate θ
      ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)) y
        (bhmvSpace.vector θ ((fillingPair hc hp₀ 0).withLink L hL)) =
      LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k *
        spaceBracket a (U (near (skein y))) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf', mul_add]
    | single M s =>
      have e := hk L hL hL0 M.1 M.2
      rw [hlink M.1] at e
      simp only [skein, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul, e,
        smul_eq_mul]
      ring
  have h := key x
  rw [hx, LinearMap.zero_apply] at h
  have h' := (mul_eq_zero.1 h.symm).resolve_left hC
  change U (near (skein x)) = 0
  generalize U (near (skein x)) = z at h' ⊢
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, z = t • SkeinModule.mk _ ℂ a (FramedLink.emptyLink _ _) := by
    clear h'
    induction z using SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hadd u v hu hv =>
      obtain ⟨s, rfl⟩ := hu
      obtain ⟨t, rfl⟩ := hv
      exact ⟨s + t, (add_smul _ _ _).symm⟩
    | hmk s U =>
      obtain ⟨t, ht⟩ := BHMVPlanar.spanSpace ℂ a U
      exact ⟨s * t, by rw [ht, smul_smul]⟩
  rw [map_smul, Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one] at h'
  rw [h', zero_smul]

end StandardPair

namespace bhmvSpace

open StandardPair

variable {g p : ℕ} {a : ℂˣ}

/-- **The dimension of the space of a surface.**  A connected surface with a collar in the
standard handlebody of genus `g` has a space of the dimension of the state space of that
handlebody. -/
theorem finrank_eq_of_collar (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {S : ExtendedSurface} [ConnectedSpace S.surface.carrier]
    {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
      (standardHandlebodyOrientation [g]) c) :
    finrank ℂ (bhmvSpace θ S) = finrank ℂ (bhmvStateSpace ℂ a [g]) := by
  have : Nonempty S.surface.reverse.carrier := (inferInstance : Nonempty S.surface.carrier)
  obtain ⟨p₀, hp₀⟩ := exists_notMem_range hc
  have ha' : IsPrimitiveRoot a (2 * p) := IsPrimitiveRoot.coe_units_iff.1 ha
  have : Module.Finite ℂ (bhmvStateSpace ℂ a [g]) :=
    BHMVPlanar.finite_bhmvStateSpace
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, ha'.pow_eq_one⟩)
      (ha'.pow_ne_one_of_pos_of_lt (by omega) (by omega)) [g]
  let Test := {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
    ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier}
  let state : (Test →₀ ℂ) →ₗ[ℂ] bhmvStateSpace ℂ a [g] :=
    Finsupp.linearCombination ℂ fun K => bhmvStateSpace.vector ℂ a
      ((K.1 : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space).map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv)
  let T : (Test →₀ ℂ) →ₗ[ℂ] (bhmvSpace θ S →ₗ[ℂ] ℂ) := Finsupp.linearCombination ℂ fun K =>
    evaluate θ ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)
  have hker : LinearMap.ker state = LinearMap.ker T := le_antisymm
    (fun x hx => linearCombination_evaluate_eq_zero hc hp₀ hp ha hθ x hx)
    fun x hx => vector_eq_zero_of_linearCombination_evaluate_eq_zero hc hp₀ hp ha hθ x hx
  have hsurj : LinearMap.range state = ⊤ := eq_top_iff.2 fun v _ => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    induction y using SkeinModule.induction_on with
    | h0 => exact zero_mem _
    | hadd u v hu hv =>
      rw [Submodule.Quotient.mk_add]
      exact add_mem (hu trivial) (hv trivial)
    | hmk r L =>
      rw [Submodule.Quotient.mk_smul]
      refine Submodule.smul_mem _ r ?_
      obtain ⟨K, hK, hKL⟩ := exists_vector_map_nearMap_eq (A := a) hc p₀ L
      exact ⟨Finsupp.single ⟨K, hK⟩ 1, ((Finsupp.linearCombination_single ℂ 1 _).trans
        (one_smul ℂ _)).trans hKL⟩
  -- the range of the tests is of the dimension of the state space
  let e : LinearMap.range T ≃ₗ[ℂ] bhmvStateSpace ℂ a [g] :=
    T.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ
      state.quotKerEquivRange ≪≫ₗ LinearEquiv.ofEq _ _ hsurj ≪≫ₗ Submodule.topEquiv
  have : Module.Finite ℂ (LinearMap.range T) := Module.Finite.equiv e.symm
  let ev : bhmvSpace θ S →ₗ[ℂ] (LinearMap.range T →ₗ[ℂ] ℂ) := (LinearMap.range T).subtype.flip
  have hev : Injective ev := (injective_iff_map_eq_zero _).2 fun v hv => by
    refine eq_zero_of_forall_evaluate_eq_zero hc hp₀ hp ha hθ fun K hK => ?_
    have h := LinearMap.congr_fun hv ⟨T (Finsupp.single ⟨K, hK⟩ 1), LinearMap.mem_range_self _ _⟩
    simpa [ev, T] using h
  have : Module.Finite ℂ (bhmvSpace θ S) := Module.Finite.of_injective ev hev
  rw [← e.finrank_eq]
  refine le_antisymm ?_ ?_
  · exact (LinearMap.finrank_le_finrank_of_injective hev).trans Subspace.dual_finrank_eq.le
  · exact (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le

end bhmvSpace

namespace GenusOneSpace

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ} (hr : 2 ≤ r)
  (hA : IsPrimitiveRoot (A : K) (4 * r))
include hr hA

omit hr in
/-- The eigenvalues of the meridian on the colours up to `r - 2` differ. -/
theorem meridianEigenvalue_injective {i j : ℕ} (hi : i + 2 ≤ r) (hj : j + 2 ≤ r)
    (h : meridianEigenvalue A i = meridianEigenvalue A j) : i = j := by
  set x : K := ((A ^ (2 * (i : ℤ) + 2) : Kˣ) : K) with hx
  set y : K := ((A ^ (2 * (j : ℤ) + 2) : Kˣ) : K) with hy
  have hx0 : x ≠ 0 := Units.ne_zero _
  have hy0 : y ≠ 0 := Units.ne_zero _
  have e : (x - y) * (x * y - 1) = 0 := by
    rw [meridianEigenvalue, meridianEigenvalue, zpow_neg, zpow_neg, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, ← hx, ← hy] at h
    field_simp at h
    linear_combination -h
  have hu := IsPrimitiveRoot.coe_units_iff.1 hA
  rcases mul_eq_zero.1 e with e | e
  · have h1 : A ^ ((2 * (i : ℤ) + 2) - (2 * (j : ℤ) + 2)) = 1 := by
      rw [zpow_sub, Units.ext (sub_eq_zero.1 e : x = y), mul_inv_cancel]
    have h2 := (hu.zpow_eq_one_iff_dvd _).1 h1
    have h3 := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · have h1 : A ^ ((2 * (i : ℤ) + 2) + (2 * (j : ℤ) + 2)) = 1 := by
      rw [zpow_add]
      exact Units.ext (sub_eq_zero.1 e)
    have h2 := (hu.zpow_eq_one_iff_dvd _).1 h1
    have h3 := Int.le_of_dvd (by omega) h2
    omega

/-- The colours `0, …, r - 2` are a basis of the state space of the torus. -/
theorem linearIndependent_colour_of_four_mul :
    LinearIndependent K fun i : Fin (r - 1) => colour A (i : ℕ) :=
  Module.End.eigenvectors_linearIndependent' (torusOperator A (Skein.Torus.threaded A 0 1))
    (fun i : Fin (r - 1) => meridianEigenvalue A (i : ℕ))
    (fun i j h => Fin.ext (meridianEigenvalue_injective hA (by omega) (by omega) h)) _
    fun i => ⟨Module.End.mem_eigenspace_iff.2 (meridian_colour (sub_ne_zero_of_four_mul hr hA) _),
      colour_ne_zero hr hA (by omega)⟩

/-- The state space of the torus has dimension `r - 1`. -/
theorem finrank_eq_sub_one : finrank K (bhmvStateSpace K A [1]) = r - 1 := by
  rw [← finrank_top, ← span_colour_eq_top_of_four_mul hr hA,
    finrank_span_eq_card (linearIndependent_colour_of_four_mul hr hA), Fintype.card_fin]

end GenusOneSpace

end Canon

end
