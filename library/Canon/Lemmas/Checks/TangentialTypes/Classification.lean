/-
Homotopy classes of maps to the infinite Grassmannian are isomorphism classes of bundles.
-/
import Canon.Lemmas.Checks.TangentialTypes.GaussMaps
import Canon.Lemmas.FurtherTheorems.TangentialFibration.JoinedPlanes
import Mathlib.Topology.Connected.Clopen

/-!
# Homotopy of maps to `BO(d)` and isomorphism of their bundles

Two maps of a compact space to `BO(d)` are homotopic exactly when their bundles are isomorphic.
A tangential structure of type `ξ : X → BO(d)` on a compact manifold `M` with tangent map
`τ : M → BO(d)` is a map `f : M → X` with a homotopy from `ξ ∘ f` to `τ`. Such a homotopy exists
exactly when there is a map over `f` from the bundle of `τ` to that of `ξ` that is bijective on
fibres.

## Main results

* `Checks.TangentialTypes.homotopic_iff_isomorphic`
* `Checks.TangentialTypes.exists_classifyingMap`
* `Checks.TangentialTypes.homotopic_comp_iff`
-/

open Bundle Set Topology Filter TopCat CobordismProgram CobordismProgram.Theta unitInterval
open FurtherTheorems.TangentialFibration

noncomputable section

namespace Checks.TangentialTypes

variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-- **Maps with isomorphic bundles are homotopic,** by the planes between those of the two maps. -/
theorem homotopic_of_isomorphic {θ₀ θ₁ : C(X, infiniteGrassmannian d)}
    (h : (ofMap θ₀).Isomorphic (ofMap θ₁)) : θ₀.Homotopic θ₁ := by
  obtain ⟨e, he, -⟩ := h
  obtain ⟨P, l, hl, -⟩ := exists_blend (Y := I × X) (W := fun p => θ₀ p.2) (V := fun p => θ₁ p.2)
    (by fun_prop) (by fun_prop) (fun p => e p.2) (fun m n => by
      have hm : Continuous fun x => (⟨x, ⟨projColumn (θ₀ x) m, (projColumn_spec _ m).1⟩⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ₀)) :=
        continuous_induced_rng.2 (continuous_id.prodMk
          (continuous_pi fun k => (continuous_projColumn m k).comp θ₀.continuous))
      exact ((continuous_apply n).comp ((TangentialFibre.continuous_vec θ₁).comp
        (he.comp hm))).comp continuous_snd)
    (t := fun p => p.1) (s := fun p => p.1 * (1 - p.1)) (by fun_prop) (by fun_prop) fun p => by
      by_cases h : (p.1 * (1 - p.1) : ℝ) = 0
      · exact .inr ⟨h, (mul_eq_zero.1 h).imp_right fun h => .inl (sub_eq_zero.1 h).symm⟩
      · exact .inl h
  have key : ∀ {W V U : infiniteGrassmannian d} (a : W.1 ≃ₗ[ℝ] V.1) (b : W.1 ≃ₗ[ℝ] U.1),
      (∀ w, (a w : ℕ →₀ ℝ) = b w) → V = U := fun a b hab => Subtype.ext (by
    have h : (Submodule.subtype _ ∘ₗ a.toLinearMap) = Submodule.subtype _ ∘ₗ b.toLinearMap :=
      LinearMap.ext hab
    have := congrArg LinearMap.range h
    rwa [LinearEquiv.range_comp, LinearEquiv.range_comp, Submodule.range_subtype,
      Submodule.range_subtype] at this)
  refine ⟨{ P with
    map_zero_left := fun x => key (l (0, x)) (.refl ℝ _) fun w => (hl _ w).trans (by simp [blend])
    map_one_left := fun x => key (l (1, x)) (e x) fun w => (hl _ w).trans (by simp [blend]) }⟩

/-- The orthogonal projection of `ℝ^∞` onto a plane. -/
def projection (W : infiniteGrassmannian d) : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℝ :=
  Finsupp.linearCombination ℝ (projColumn W)

/-- The values of the projection lie in the plane. -/
theorem projection_mem (W : infiniteGrassmannian d) (w : ℕ →₀ ℝ) : projection W w ∈ W.1 :=
  Submodule.sum_mem _ fun m _ => W.1.smul_mem _ (projColumn_spec W m).1

/-- The pairing of the projection of a vector with a vector of the plane. -/
theorem dot_projection (W : infiniteGrassmannian d) (w : ℕ →₀ ℝ) {u : ℕ →₀ ℝ} (hu : u ∈ W.1) :
    dot (projection W w) u = dot w u := by
  have hadd : ∀ a b, dot (a + b) u = dot a u + dot b u := fun a b =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  have hsmul : ∀ (c : ℝ) a, dot (c • a) u = c * dot a u := fun c a => by
    simp only [dot]
    rw [Finsupp.sum_smul_index fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [mul_assoc]
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, hadd, hadd, ha, hb]
  | single m a =>
    rw [projection, Finsupp.linearCombination_single, hsmul, (projColumn_spec W m).2 u hu, dot,
      Finsupp.sum_single_index (zero_mul _)]

/-- The projection fixes the vectors of the plane. -/
theorem projection_eq_self {W : infiniteGrassmannian d} {w : ℕ →₀ ℝ} (hw : w ∈ W.1) :
    projection W w = w :=
  eq_of_dot_eq (projection_mem W w) hw fun _ hu => dot_projection W w hu

/-- The coordinates of the projection of a vector of `ℝ^q`. -/
theorem projection_apply (W : infiniteGrassmannian d) {q : ℕ} {w : ℕ →₀ ℝ}
    (hw : ∀ n, q ≤ n → w n = 0) (n : ℕ) :
    projection W w n = ∑ m ∈ Finset.range q, w m * projColumn W m n := by
  have hs : w.support ⊆ Finset.range q := fun m hm =>
    Finset.mem_range.2 (not_le.1 fun h => Finsupp.mem_support_iff.1 hm (hw m h))
  rw [projection, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset w hs
    (fun m a => a • projColumn W m) fun m _ => zero_smul _ _, Finsupp.finsetSum_apply]
  rfl

/-- A vector of a plane of `ℝ^q` that the projection onto a close plane kills is zero. -/
theorem eq_zero_of_close {W W' : infiniteGrassmannian d} {q : ℕ} {w : ℕ →₀ ℝ}
    (hq : ∀ n, q ≤ n → w n = 0)
    (h : ∀ m < q, ∀ n < q, q * |projColumn W m n - projColumn W' m n| < 1) (hw : w ∈ W.1)
    (h₀ : projection W' w = 0) : w = 0 := by
  have key : ∀ n, w n = ∑ m ∈ Finset.range q, w m * (projColumn W m n - projColumn W' m n) :=
    fun n => by
      have e₀ := projection_apply W hq n
      have e₁ := projection_apply W' hq n
      rw [projection_eq_self hw] at e₀
      rw [h₀, Finsupp.zero_apply] at e₁
      rw [e₀]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← e₁, sub_zero]
  by_contra hne
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hne
  have hkq : k < q := not_le.1 fun hqk => hk (hq k hqk)
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.range q) (fun m => |w m|)
    ⟨k, Finset.mem_range.2 hkq⟩
  have hpos : 0 < |w n| := (abs_pos.2 hk).trans_le (hmax k (Finset.mem_range.2 hkq))
  have hlt : (q : ℝ) * |w n| < q * |w n| := by
    calc (q : ℝ) * |w n| ≤ q * ∑ m ∈ Finset.range q,
          |w m * (projColumn W m n - projColumn W' m n)| := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
          conv_lhs => rw [key n]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.range q, |w m| * (q * |projColumn W m n - projColumn W' m n|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by rw [abs_mul]; ring
      _ ≤ ∑ m ∈ Finset.range q, |w n| * (q * |projColumn W m n - projColumn W' m n|) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hmax m hm) (by positivity)
      _ < ∑ _m ∈ Finset.range q, |w n| :=
          Finset.sum_lt_sum_of_nonempty ⟨n, hn⟩ fun m hm =>
            mul_lt_of_lt_one_right hpos (h m (Finset.mem_range.1 hm) n (Finset.mem_range.1 hn))
      _ = q * |w n| := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact lt_irrefl _ hlt

/-- Planes of `ℝ^q` with close projections have isomorphic bundles. -/
theorem isomorphic_of_close {θ₀ θ₁ : C(X, infiniteGrassmannian d)} {q : ℕ}
    (hq : ∀ x, ∀ w ∈ (θ₀ x).1, ∀ n, q ≤ n → w n = 0)
    (h : ∀ x, ∀ m < q, ∀ n < q,
      q * |projColumn (θ₀ x) m n - projColumn (θ₁ x) m n| < 1) :
    (ofMap θ₀).Isomorphic (ofMap θ₁) := by
  let L : ∀ x, TangentialFibre θ₀ x →ₗ[ℝ] TangentialFibre θ₁ x := fun x =>
    (projection (θ₁ x)).restrict (p := (θ₀ x).1) (q := (θ₁ x).1) fun w _ => projection_mem _ w
  have hL : ∀ x, Function.Injective (L x) := fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    have h₁ : projection (θ₁ x) v.1 = 0 := congrArg Subtype.val hv
    exact eq_zero_of_close (hq x v.1 v.2) (h x) v.2 h₁
  let e : ∀ x, TangentialFibre θ₀ x ≃ₗ[ℝ] TangentialFibre θ₁ x := fun x =>
    LinearMap.linearEquivOfInjective (L x) (hL x)
      ((TangentialFibre.finrank_eq x).trans (TangentialFibre.finrank_eq x).symm)
  have he : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (ofMap θ₀).E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) p.proj (e p.proj p.snd) := by
    refine continuous_induced_rng.2 ((FiberBundle.continuous_proj _ _).prodMk
      (continuous_pi fun n => ?_))
    have hc : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (ofMap θ₀).E =>
        ∑ m ∈ Finset.range q, TangentialFibre.vec p.snd m * projColumn (θ₁ p.proj) m n :=
      continuous_finsetSum _ fun m _ =>
        ((continuous_apply m).comp (TangentialFibre.continuous_vec θ₀)).mul
          ((continuous_projColumn m n).comp (θ₁.continuous.comp (FiberBundle.continuous_proj _ _)))
    exact hc.congr fun p => (projection_apply _ (hq p.proj _ p.snd.2) n).symm
  exact ⟨e, he, FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous e he⟩

/-- **Homotopy invariance.** Homotopic maps of a compact space to `BO(d)` have isomorphic
bundles. -/
theorem isomorphic_of_homotopic [CompactSpace X] {θ₀ θ₁ : C(X, infiniteGrassmannian d)}
    (h : θ₀.Homotopic θ₁) : (ofMap θ₀).Isomorphic (ofMap θ₁) := by
  obtain ⟨H⟩ := h
  obtain ⟨q, hq⟩ := exists_le_finiteCoordinates (isCompact_range H.continuous)
  have hq' : ∀ (t : I) x, ∀ w ∈ (H (t, x)).1, ∀ n, q ≤ n → w n = 0 := fun t x w hw n hn => by
    obtain ⟨u, rfl⟩ := hq _ (mem_range_self (t, x)) hw
    rw [finiteCoordinates_apply, dif_neg (not_lt.2 hn)]
  have key : (ofMap (H.curry 0)).Isomorphic (ofMap (H.curry 1)) := by
    have hsymm : Std.Symm fun s t : I => (ofMap (H.curry s)).Isomorphic (ofMap (H.curry t)) :=
      ⟨fun _ _ => (VectorBundleOfRank.isoSetoid ℝ X d).symm'⟩
    refine PreconnectedSpace.induction₂ (fun s t : I =>
      (ofMap (H.curry s)).Isomorphic (ofMap (H.curry t))) (fun s => ?_)
      ⟨fun _ _ _ => (VectorBundleOfRank.isoSetoid ℝ X d).trans'⟩ 0 1
    have hclose : ∀ᶠ t in 𝓝 s, ∀ x ∈ (univ : Set X), ∀ m < q, ∀ n < q,
        q * |projColumn (H (s, x)) m n - projColumn (H (t, x)) m n| < 1 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      refine (eventually_all_finite (finite_lt_nat q)).2 fun m _ =>
        (eventually_all_finite (finite_lt_nat q)).2 fun n _ => ?_
      have hc : Continuous fun z : I × X =>
          (q : ℝ) * |projColumn (H (s, z.2)) m n - projColumn (H z) m n| :=
        continuous_const.mul ((((continuous_projColumn m n).comp (H.continuous.comp
          (continuous_const.prodMk continuous_snd))).sub
            ((continuous_projColumn m n).comp H.continuous)).abs)
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      rw [sub_self, abs_zero, mul_zero]
      exact one_pos
    exact hclose.mono fun t ht => isomorphic_of_close (fun x => hq' s x) fun x => ht x (mem_univ x)
  have e₀ : H.curry 0 = θ₀ := ContinuousMap.ext H.apply_zero
  have e₁ : H.curry 1 = θ₁ := ContinuousMap.ext H.apply_one
  rwa [e₀, e₁] at key

/-- **Maps to `BO(d)` classify bundles.** Two maps of a compact space to `BO(d)` are homotopic
exactly when their bundles are isomorphic. -/
theorem homotopic_iff_isomorphic [CompactSpace X] (θ₀ θ₁ : C(X, infiniteGrassmannian d)) :
    θ₀.Homotopic θ₁ ↔ (ofMap θ₀).Isomorphic (ofMap θ₁) :=
  ⟨isomorphic_of_homotopic, homotopic_of_isomorphic⟩

/-- **Bundles are pulled back from `BO(d)`.** A bundle over a paracompact Hausdorff space is that of a
map to `BO(d)`, unique up to homotopy. -/
theorem exists_classifyingMap [T2Space X] [ParacompactSpace X] (ξ : VectorBundleOfRank ℝ X d) :
    ∃ θ : C(X, infiniteGrassmannian d), ξ.Isomorphic (ofMap θ) ∧
      ∀ θ' : C(X, infiniteGrassmannian d), ξ.Isomorphic (ofMap θ') → θ.Homotopic θ' := by
  obtain ⟨θ, hθ⟩ := exists_isomorphic ξ
  exact ⟨θ, hθ, fun θ' h => homotopic_of_isomorphic
    ((VectorBundleOfRank.isoSetoid ℝ X d).trans'
      ((VectorBundleOfRank.isoSetoid ℝ X d).symm' hθ) h)⟩

/-- **Structures of a type.** Let `ξ : X → BO(d)` be a type of tangential structure and `M` a
compact manifold with tangent map `τ : M → BO(d)`. A map `f : M → X` underlies a structure, that is
`ξ ∘ f` is homotopic to `τ`, exactly when there is a map over `f` from the bundle of `τ` to that
of `ξ` that is bijective on the fibres. -/
theorem homotopic_comp_iff {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ξ : C(X, infiniteGrassmannian d)) (τ : C(M, infiniteGrassmannian d)) (f : C(M, X)) :
    (ξ.comp f).Homotopic τ ↔ ∃ h : ∀ m, (ofMap τ).E m ≃ₗ[ℝ] (ofMap ξ).E (f m),
      Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (ofMap τ).E =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) (f p.proj) (h p.proj p.snd) := by
  have hsymm : (ξ.comp f).Homotopic τ ↔ τ.Homotopic (ξ.comp f) :=
    ⟨fun h => h.symm, fun h => h.symm⟩
  rw [hsymm, homotopic_iff_isomorphic]
  have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (ofMap τ).E
  constructor
  · rintro ⟨h, hh, -⟩
    exact ⟨h, continuous_induced_rng.2 ((f.continuous.comp hproj).prodMk
      ((TangentialFibre.continuous_vec (ξ.comp f)).comp hh))⟩
  · rintro ⟨h, hh⟩
    have hc : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (ofMap τ).E =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) p.proj (h p.proj p.snd) :
          TotalSpace (EuclideanSpace ℝ (Fin d)) (ofMap (ξ.comp f)).E) :=
      continuous_induced_rng.2 (hproj.prodMk ((TangentialFibre.continuous_vec ξ).comp hh))
    exact ⟨h, hc, FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous
      (E' := (ofMap (ξ.comp f)).E) h hc⟩

end Checks.TangentialTypes
