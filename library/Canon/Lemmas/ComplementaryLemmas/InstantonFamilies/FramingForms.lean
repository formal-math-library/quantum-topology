/-
Each orientation of a connection of a link with an arc contains a framing with a function that is
not the evaluation at a point.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Cokernel
import Canon.Lemmas.Manifold.SmallImages
import Canon.Lemmas.FurtherNotions.InstantonSigns.EndOrientations
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Framings with a given function

The functions of the framings that orient a connection integrate against smooth sections with
compact support.  A framing stays one, of the same orientation, when one more unknown `p` and the
equation `q u + p = y` are added for such a function `q`.  So each orientation contains framings
with a function that is not the evaluation at a point of the cylinder.

## Main definition

* `ComplementaryLemmas.addForm`: a border with one more unknown and such an equation.

## Main results

* `ComplementaryLemmas.isFraming_addForm`, `ComplementaryLemmas.relSign_addForm`: the framing and its orientation.
* `ComplementaryLemmas.exists_mem_orientation`: framings with a given function.
* `ComplementaryLemmas.nonempty_complement`: a link with an arc does not fill the 3-sphere.
* `ComplementaryLemmas.exists_notMem_evalForms`: **orientations are not made of evaluations at points**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter MeasureTheory Metric SingularInstanton

noncomputable section

namespace ComplementaryLemmas

section Borders

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup T]

/-- The functions of the border `b` and zero, with `q` added to the latter. -/
def snocForm (b : Border U T) (q : U → ℝ) (u : U) : Fin (b.n + 1) → ℝ :=
  b.padQ (b.n + 1) u + Pi.single (Fin.last b.n) (q u)

/-- The border `b` with one more unknown `p` and one more equation `q u + p = y`. -/
def addForm (b : Border U T) (q : U → ℝ) : Border U T :=
  ⟨b.m + 1, b.n + 1, b.padψ (b.m + 1), snocForm b q, b.padM (b.m + 1) (b.n + 1)⟩

omit [AddCommGroup T] in
/-- The last of these functions is `q`. -/
theorem snocForm_last (b : Border U T) (q : U → ℝ) (u : U) :
    snocForm b q u (Fin.last b.n) = q u := by
  have h1 : b.padQ (b.n + 1) u (Fin.last b.n) = 0 := Border.padQ_natAdd b 1 u 0
  rw [snocForm, Pi.add_apply, h1, zero_add, Pi.single_eq_same]

omit [AddCommGroup T] in
/-- The others are the functions of the border. -/
theorem snocForm_castSucc (b : Border U T) (q : U → ℝ) (u : U) (i : Fin b.n) :
    snocForm b q u i.castSucc = b.Q u i := by
  rw [snocForm, Pi.add_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, add_zero]
  exact Border.padQ_castAdd b 1 u i

variable [AddCommGroup U] [Module ℝ U] [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b : Border U T} {q : U → ℝ}

omit [AddCommGroup U] [Module ℝ U] in
/-- The extended map of the larger border is that of the border with an equation that determines the
new unknown, after a change of this unknown. -/
theorem extend_snocForm (D : U → T) (b : Border U T) (q : U → ℝ) (u : U)
    (p : Fin (b.m + 1) → ℝ) :
    Border.extend D (b.padψ (b.m + 1)) (snocForm b q) (b.padM (b.m + 1) (b.n + 1)) (u, p) =
      Border.extend D (b.padψ (b.m + 1)) (b.padQ (b.n + 1))
        (b.padM (b.m + 1) (b.n + 1)) (u, p + Pi.single (Fin.last b.m) (q u)) := by
  have h1 : Border.extend D (b.padψ (b.m + 1)) (snocForm b q) (b.padM (b.m + 1) (b.n + 1)) (u, p) =
      Border.extend D (b.padψ (b.m + 1)) (b.padQ (b.n + 1)) (b.padM (b.m + 1) (b.n + 1)) (u, p) +
        (0, Pi.single (Fin.last b.n) (q u)) :=
    Prod.ext (add_zero _).symm (add_right_comm _ _ _)
  rw [h1, Border.extend_pad, Border.extend_pad]
  have h3 (j : Fin b.m) : Fin.castAdd 1 j ≠ Fin.last b.m := (Fin.castSucc_lt_last j).ne
  refine Prod.ext (by simp [h3]) (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have h2 : Fin.castAdd 1 i ≠ Fin.last b.n := (Fin.castSucc_lt_last i).ne
    simp [h2, h3]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 : Fin.natAdd b.n (0 : Fin 1) = Fin.last b.n := rfl
    have h4 : Fin.natAdd b.m (0 : Fin 1) = Fin.last b.m := rfl
    simp only [Prod.snd_add, Pi.add_apply, Fin.append_right, h4, Pi.single_eq_same]
    rw [h2, Pi.single_eq_same]

/-- Adding such an unknown and equation to a framing gives a framing. -/
theorem isFraming_addForm (hb : b.IsFraming D U0 T0 Q0) (hq : q ∈ Q0)
    (hl : IsLinearMap ℝ fun u : U0 => q u) : (addForm b q).IsFraming D U0 T0 Q0 := by
  have h := hb.isUniquelySolvable_pad 1 rfl rfl
  refine (Border.isFraming_mk_iff _ _ _).2 ⟨h.mem, fun i => ?_, fun u hu w hw => ?_,
    fun c u hu => ?_, fun f hf y => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [snocForm_last] using hq
    · simpa only [snocForm_castSucc] using hb.2.1 i
  · have h1 : b.padQ (b.n + 1) (u + w) = _ := h.isLinearMap.map_add ⟨u, hu⟩ ⟨w, hw⟩
    have h2 : q (u + w) = _ := hl.map_add ⟨u, hu⟩ ⟨w, hw⟩
    rw [snocForm, h1, h2, Pi.single_add]
    exact add_add_add_comm _ _ _ _
  · have h1 : b.padQ (b.n + 1) (c • u) = _ := h.isLinearMap.map_smul c ⟨u, hu⟩
    have h2 : q (c • u) = _ := hl.map_smul c ⟨u, hu⟩
    rw [snocForm, h1, h2, Pi.single_smul, ← smul_add]
    rfl
  · obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, hu'⟩ := h.existsUnique f hf y
    refine ⟨(u, p - Pi.single (Fin.last b.m) (q u)), ⟨hu, ?_⟩, fun x hx' => ?_⟩
    · rw [extend_snocForm, sub_add_cancel, hx]
    · have h1 := hu' (x.1, x.2 + Pi.single (Fin.last b.m) (q x.1))
        ⟨hx'.1, (extend_snocForm D b q x.1 x.2).symm.trans hx'.2⟩
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact Prod.ext h2 (by rw [← h3, h2]; exact (add_sub_cancel_right _ _).symm)

/-- It gives the same orientation. -/
theorem relSign_addForm (hD : IsLinearMap ℝ fun u : U0 => D u) (hb : b.IsFraming D U0 T0 Q0)
    (hq : q ∈ Q0) (hl : IsLinearMap ℝ fun u : U0 => q u) :
    relSign D (U0 : Set U) T0 Q0 (addForm b q) b = 1 := by
  have h := hb.isUniquelySolvable_pad 1 rfl rfl
  have e1 : (addForm b q).padψ (b.m + 1) = b.padψ (b.m + 1) := funext fun j => dif_pos j.2
  have e2 : (addForm b q).padQ (b.n + 1) = snocForm b q :=
    funext fun u => funext fun i => dif_pos i.2
  have e3 : (addForm b q).padM (b.m + 1) (b.n + 1) = b.padM (b.m + 1) (b.n + 1) := by
    ext i j
    exact (dif_pos i.2).trans (dif_pos j.2)
  rw [relSign_eq hD (isFraming_addForm hb hq hl) hb (μ := b.m + 1) (ν := b.n + 1) (a := 0) (b := 1)
    rfl rfl rfl rfl, e1, e2, e3]
  have hD0 : D 0 = 0 := hD.map_zero
  have hq0 : q 0 = 0 := hl.map_zero
  have h0 : Border.solve D (U0 : Set U) (b.padψ (b.m + 1)) (b.padQ (b.n + 1))
      (b.padM (b.m + 1) (b.n + 1)) (0, 0) = 0 :=
    hb.solve_pad_zero 1 U0.zero_mem T0.zero_mem hD0
  let s (i : Fin (b.n + 1)) := Border.solve D (U0 : Set U) (b.padψ (b.m + 1)) (b.padQ (b.n + 1))
    (b.padM (b.m + 1) (b.n + 1)) (0, Pi.single i 1)
  have hs : (s (Fin.last b.n)).1 = 0 := by
    have h1 : s (Fin.last b.n) = (0, Pi.single (Fin.last b.m) 1) := by
      refine Border.solve_eq (h.existsUnique 0 T0.zero_mem _) ⟨U0.zero_mem, ?_⟩
      rw [Border.extend_pad]
      have h3 (j : Fin b.m) : Fin.castAdd 1 j ≠ Fin.last b.m := (Fin.castSucc_lt_last j).ne
      refine Prod.ext (by simp [h3, hD0]) (funext fun i => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have h2 : Fin.castAdd 1 i ≠ Fin.last b.n := (Fin.castSucc_lt_last i).ne
        simp [h2, h3, hb.Q_zero U0.zero_mem, Matrix.mulVec, dotProduct]
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        have h2 : Fin.natAdd b.n (0 : Fin 1) = Fin.last b.n := rfl
        have h4 : Fin.natAdd b.m (0 : Fin 1) = Fin.last b.m := rfl
        simp only [Fin.append_right, h4, Pi.single_eq_same]
        rw [h2, Pi.single_eq_same]
    rw [h1]
  have hm : Border.compMatrix D (U0 : Set U) (b.padψ (b.m + 1)) (b.padψ (b.m + 1)) (snocForm b q)
      (b.padQ (b.n + 1)) (b.padM (b.m + 1) (b.n + 1)) (b.padM (b.m + 1) (b.n + 1)) =
      Matrix.fromBlocks 1 (Matrix.of fun j i => (s i).2 j) 0 (Matrix.of fun k i =>
        (1 : Matrix (Fin (b.n + 1)) (Fin (b.n + 1)) ℝ) k i +
          (Pi.single (Fin.last b.n) (q (s i).1) : Fin (b.n + 1) → ℝ) k) := by
    ext l k
    rcases k with j | i
    · rcases l with j' | i' <;> simp [Border.compMatrix, h0, snocForm, hq0, Matrix.one_apply]
    · rcases l with j' | i' <;> simp [Border.compMatrix, s, snocForm, Matrix.one_apply]
  rw [hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one, sign_one]
    · rfl
    · intro i _
      rcases eq_or_ne i (Fin.last b.n) with rfl | hi
      · simp [hs, hq0]
      · simp [hi]
  · intro k i hki
    have hk : k < i := hki
    simp [hk.ne, (hk.trans_le (Fin.le_last i)).ne]

end Borders

section Classes

variable {S : SobolevData} {D : PairPath → PairPath} {b : Border PairPath PairPath} {φ : PairPath}

/-- Passing to classes commutes with adding the unknown and the equation. -/
theorem classBorder_addForm (b : Border PairPath PairPath) (q : PairPath → ℝ) :
    classBorder (addForm b q) = addForm (classBorder b) fun u => q (ofClass u) := by
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun j => ?_) rfl))))
  show toClass (if h : (j : ℕ) < b.m then b.ψ ⟨j, h⟩ else 0) =
    if h : (j : ℕ) < b.m then toClass (b.ψ ⟨j, h⟩) else 0
  split
  exacts [rfl, toClass_zero]

/-- A framing with one more unknown and the equation of the integral against a smooth section with
compact support is a framing of the same orientation. -/
theorem isFraming_addForm_integralAgainst (hN : S.IsQuadratic S.norm) (hD : S.IsLinear D)
    (hb : S.IsFraming D b) (hφ : φ ∈ S.testSections) :
    S.IsFraming D (addForm b (integralAgainst φ)) ∧
      S.HasRelSign D (addForm b (integralAgainst φ)) b 1 := by
  have hq : (fun u : SectionClass => integralAgainst φ (ofClass u)) ∈ S.forms :=
    ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  have hl (ε : ℝ) (E : Submodule ℝ SectionClass) (hE : (E : Set SectionClass) = S.domain D ε) :
      IsLinearMap ℝ fun u : E => integralAgainst φ (ofClass u.1) := by
    have h0 (u : E) : S.normSq S.norm ε u < ⊤ := by
      have h1 : (u : SectionClass) ∈ S.domain D ε := hE ▸ u.2
      exact h1.choose_spec.1.2
    have h1 (u v : E) (c : ℝ) : integralAgainst φ (ofClass (u.1 + c • v.1)) =
        integralAgainst φ (ofClass u.1) + c * integralAgainst φ (ofClass v.1) :=
      SobolevData.integralAgainst_add_smul hN hφ (h0 u) (h0 v) c
    refine ⟨fun u v => ?_, fun c v => ?_⟩
    · have h2 := h1 u v 1
      rwa [one_smul ℝ v.1, one_mul] at h2
    have h2 := h1 0 v c
    rwa [Submodule.coe_zero, zero_add, SobolevData.integralAgainst_ofClass_zero, zero_add] at h2
  refine ⟨⟨⟨fun j => ?_, fun i => ?_⟩, ?_⟩, ?_⟩
  · exact hb.1.stabilise.1 j
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ⟨φ, hφ, funext fun u => (snocForm_last b _ u).symm⟩
    · have h1 := hb.1.2 i
      rwa [show (fun u => b.Q u i) = fun u => snocForm b (integralAgainst φ) u i.castSucc from
        funext fun u => (snocForm_castSucc b _ u i).symm] at h1
  all_goals
    filter_upwards [hb.2, hD] with ε h ⟨⟨E, hE, hl'⟩, F, hF⟩
    rw [← hE, ← hF] at h ⊢
    rw [classBorder_addForm]
  exacts [isFraming_addForm h hq (hl ε E hE), relSign_addForm hl' h hq (hl ε E hE)]

/-- **Orientations contain a framing with each form** that integrates against a smooth section with
compact support. -/
theorem exists_mem_orientation (hN : S.IsQuadratic S.norm) (hD : S.IsLinear D)
    {o : Set (Border PairPath PairPath)} (ho : o ∈ S.orientations D) (hφ : φ ∈ S.testSections) :
    ∃ b ∈ o, ∃ i, (fun u => b.Q u i) = integralAgainst φ := by
  obtain ⟨b, hb, rfl⟩ := ho
  obtain ⟨h1, h2⟩ := isFraming_addForm_integralAgainst hN hD hb hφ
  exact ⟨_, ⟨h1, h2.symm hD⟩, Fin.last b.n, funext fun u => snocForm_last b _ u⟩

/-- An integral against a section is the evaluation at a point only if it is zero. -/
theorem integralAgainst_notMem_evalForms {V : Set ℍ[ℝ]} (hφ : integralAgainst φ φ ≠ 0) :
    integralAgainst φ ∉ evalForms V := by
  classical
  rintro ⟨⟨t, x⟩, w, -, h⟩
  let u : PairPath := Pi.single t (Pi.single x w.1, fun a => Pi.single x (w.2 a))
  have h1 : integralAgainst φ u = 0 := by
    have h2 : ∀ᵐ p ∂cylinderMeasure, p.1 ≠ t :=
      Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton t))
    refine (integral_congr_ae (h2.mono fun p hp => ?_)).trans (integral_zero _ _)
    simp [valueAt, u, hp]
  have h2 : ⟪w.1, w.1⟫ + ∑ a, ⟪w.2 a, w.2 a⟫ = 0 := by
    rw [← h1, h]
    simp [u]
  have h3 : w = 0 := by
    have h4 : 0 ≤ ∑ a, ⟪w.2 a, w.2 a⟫ := Finset.sum_nonneg fun a _ => real_inner_self_nonneg
    have h5 : ⟪w.1, w.1⟫ = 0 := by linarith [real_inner_self_nonneg (x := w.1)]
    refine Prod.ext (inner_self_eq_zero.1 h5) (funext fun a => inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rw [h5, zero_add] at h2
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg).1 h2 a
      (Finset.mem_univ a)
  exact hφ ((congrFun h φ).trans (by simp [h3]))

end Classes

/-- A link with an arc does not fill the 3-sphere. -/
theorem nonempty_complement {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Γ.complement.Nonempty := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) :
      ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • toQuaternion (γ p.2) := by
    have h3 : ContDiff ℝ ∞ fun s => (γ s : EuclideanSpace ℝ (Fin 4)) :=
      contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hγ)
    have h2 : ContDiff ℝ ∞ fun s => toQuaternion (γ s) :=
      Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp h3
    exact contDiff_fst.smul ((h2.of_le (by simp)).comp contDiff_snd)
  let γ : Option (Fin n) → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    | none => Γ.arc
    | some i => Γ.link i
  have hγ (k) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (γ k) := by
    cases k
    exacts [Γ.contMDiff_arc, Γ.link.contMDiff' _]
  have h3 := Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ × ℝ) (F := ℍ[ℝ])
    (f := fun k p => p.1 • toQuaternion (γ k p.2)) (D := fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun k => (h1 (hγ k)).contDiffOn)
    (by simp [Quaternion.finrank_eq_four])
  obtain ⟨q, hq0, hq⟩ := h3.inter_open_nonempty {0}ᶜ isOpen_compl_singleton ⟨1, one_ne_zero⟩
  have h4 (k s) (h : ‖q‖⁻¹ • q = toQuaternion (γ k s)) : False := by
    refine hq (Set.mem_iUnion.2 ⟨k, (‖q‖, s), Set.mem_univ _, ?_⟩)
    simp only [← h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.2 hq0) q
  refine ⟨‖q‖⁻¹ • q, norm_inv_norm_smul hq0, ?_⟩
  rintro (⟨i, s, h⟩ | ⟨s, -, h⟩)
  exacts [h4 (some i) s h, h4 none s h]


section Locality

variable {V W : Set ℍ[ℝ]} (hW : IsOpen W) (hV : V = W ∩ sphere 0 1)
include hW hV

/-- The derivative along the frame only depends on the values on an open part of the sphere. -/
theorem frameDeriv_congr_of_eqOn (a : Fin 3) {f g : ℍ[ℝ] → ℍ[ℝ]} (h : Set.EqOn f g V) :
    Set.EqOn (frameDeriv a f) (frameDeriv a g) V := fun x hx => by
  have hx' : x ∈ W ∩ sphere 0 1 := hV ▸ hx
  have hc : Continuous fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) := by
    fun_prop
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa using hx'.1))] with s hs
  refine h (hV ▸ ⟨hs, mem_sphere_zero_iff_norm.2 ?_⟩)
  exact (norm_frameCurve a x s).trans (mem_sphere_zero_iff_norm.1 hx'.2)

/-- The extended Hessian only depends on the values on an open part of the sphere. -/
theorem iterate_extendedHessian_congr_of_eqOn (G : Gram) (A : Form) (l : ℕ) {u u' : Pair}
    (h : Set.EqOn u.1 u'.1 V) (h' : ∀ a, Set.EqOn (u.2 a) (u'.2 a) V) :
    Set.EqOn ((extendedHessian G A)^[l] u).1 ((extendedHessian G A)^[l] u').1 V ∧
      ∀ a, Set.EqOn (((extendedHessian G A)^[l] u).2 a) (((extendedHessian G A)^[l] u').2 a) V := by
  induction l generalizing u u' with
  | zero => exact ⟨h, h'⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hs (a) : Set.EqOn (starOne G u.2 a) (starOne G u'.2 a) V := fun y hy => by
      simp only [starOne, h' _ hy]
    refine ih (fun x hx => ?_) fun a x hx => ?_
    · simp only [extendedHessian, covDiv]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frameDeriv_congr_of_eqOn hW hV a (hs a) hx, hs a hx]
    · simp only [extendedHessian, starTwo, covCurl, covDeriv, h hx, h' _ hx,
        frameDeriv_congr_of_eqOn hW hV _ (h' _) hx, frameDeriv_congr_of_eqOn hW hV _ h hx]

/-- A connection that agrees with a point of the configuration space on the complement of the
singular set is one. -/
theorem mem_configurationSpace_of_eqOn {G : Gram} {A₀ B B' : Form}
    (hB : B ∈ configurationSpace V G A₀) (h : ∀ a, Set.EqOn (B' a) (B a) V) :
    B' ∈ configurationSpace V G A₀ := by
  have h' (a) : Set.EqOn ((B' - A₀) a) ((B - A₀) a) V := fun x hx =>
    congrArg (· - A₀ a x) (h a hx)
  refine ⟨hB.1, fun a => (hB.2.1 a).congr fun x hx => h' a hx,
    fun x hx => ⟨(hB.2.2.1 x hx).1, fun a => ?_⟩, fun l => ?_⟩
  · exact (congrArg _ (h' a hx)).trans ((hB.2.2.1 x hx).2 a)
  · obtain ⟨C, hC⟩ := hB.2.2.2 l
    refine ⟨C, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := iterate_extendedHessian_congr_of_eqOn hW hV G A₀ l
      (u := (0, B' - A₀)) (u' := (0, B - A₀)) (fun _ _ => rfl) h'
    simpa only [pairNorm, h1 hx, h2 _ hx] using hC x hx

end Locality

/-- **Orientations are not made of evaluations at points.**  For tame auxiliary data each
orientation of a critical point or of the base point contains a framing with a function that is not
the evaluation at a point of the cylinder. -/
theorem exists_notMem_evalForms {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M β : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link)
    {o : Set (Border PairPath PairPath)} (ho : o ∈ endOrientations a J β) :
    ∃ b ∈ o, ∃ i, (fun u => b.Q u i) ∉ evalForms Γ.complement := by
  have hβ : β ∈ configurationSpace Γ.complement a.metric M := by
    rcases ho.2 with h | h
    · exact h.1
    · exact mem_configurationSpace_of_eqOn Γ.isClosed_singularSet.isOpen_compl
        Γ.complement_eq_inter a.isAdmissible.2.2.2.2.2.2 h
  obtain ⟨x, hx⟩ := nonempty_complement Γ
  obtain ⟨φ, hφ, -, -, h0⟩ := SobolevData.exists_orthogonal (t₀ := 0)
    (isOpenPart_cylinderData (G := a.metric) Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter) hx (ψ := Fin.elim0) fun j => j.elim0
  obtain ⟨b, hb, i, hi⟩ := exists_mem_orientation a.isQuadratic_cylinderData
    (a.hasSigns_endOperator ha J hβ).1.isLinear ho.1 hφ
  exact ⟨b, hb, i, hi ▸ integralAgainst_notMem_evalForms h0⟩

end ComplementaryLemmas
