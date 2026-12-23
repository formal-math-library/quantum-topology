import Canon.Lemmas.Bordism.Torus.StructuredRegular
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Changes of the two functions by maps of the plane

New cells on the manifold of a 1-morphism or of an object are made by following its two functions
`(s, t)` with a map `(x, y) ↦ (S x y, T x y)` of the plane.  Over the box the second function
is submersive, and over the intervals of the first direction both functions are; so whether the
new functions fit new intervals is a condition on the partial derivatives of `S` and `T` only.

## Main definitions

* `HigherBord.planeMap S T`: the map of the plane with the components `S` and `T`.
* `HigherBord.Cuts.Zone`: the first coordinate lies in one of the intervals.
* `HigherBord.Cuts.PlaneFits`: the condition on `S`, `T` and the new intervals.

## Main results

* `HigherBord.StructuredSubset.Fits.comp_planeMap`,
  `HigherBord.StructuredSubset.Fits.restrict_comp_planeMap`: the new functions fit.
* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_planeMap`,
  `HigherBord.StructuredSubset.piZero_mk_cell_restrict_eq_of_planeMap`: homotopies of `S`, `T`.
* `HigherBord.StructuredSubset.exists_cell_narrow`: narrower intervals.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- The map of the plane with the components `S` and `T`. -/
def planeMap (S T : ℝ → ℝ → ℝ) (z : Fin (1 + 1) → ℝ) : Fin (1 + 1) → ℝ :=
  ![S (z 0) (z 1), T (z 0) (z 1)]

/-- A map of the plane is smooth when its components are. -/
theorem contDiff_planeMap {S T : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ ∞ fun z : Fin (1 + 1) → ℝ => S (z 0) (z 1))
    (hT : ContDiff ℝ ∞ fun z : Fin (1 + 1) → ℝ => T (z 0) (z 1)) :
    ContDiff ℝ ∞ (planeMap S T) :=
  contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hS, hT⟩)

/-- The derivative of a component of a map of the plane by the partial derivatives. -/
theorem fderiv_planeMap {S T : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ (planeMap S T))
    (z u : Fin (1 + 1) → ℝ) :
    fderiv ℝ (planeMap S T) z u =
      ![u 0 * deriv (fun x => S x (z 1)) (z 0) + u 1 * deriv (S (z 0)) (z 1),
        u 0 * deriv (fun x => T x (z 1)) (z 0) + u 1 * deriv (T (z 0)) (z 1)] := by
  have key : ∀ j, deriv (fun x => planeMap S T (update z j x)) (z j) =
      fderiv ℝ (planeMap S T) z (Pi.single j 1) := fun j => by
    have h₁ : HasDerivAt (update z j) (Pi.single j 1) (z j) := hasDerivAt_update z j (z j)
    have h₂ := (h.differentiable (by simp) (update z j (z j))).hasFDerivAt.comp_hasDerivAt (z j) h₁
    rw [update_eq_self] at h₂
    exact h₂.deriv
  have comp : ∀ i j, deriv (fun x => planeMap S T (update z j x) i) (z j) =
      fderiv ℝ (planeMap S T) z (Pi.single j 1) i := fun i j => by
    rw [← key]
    exact (hasDerivAt_pi.1 ((h.differentiable (by simp)).comp
      (fun x => (hasDerivAt_update z j x).differentiableAt) (z j)).hasDerivAt i).deriv
  have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hu, map_add, map_smul, map_smul]
  funext i
  fin_cases i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← comp] <;>
    simp [planeMap]

namespace Cuts

variable {k a b : ℕ}

/-- The first coordinate lies in one of the intervals of the first direction. -/
def Zone (I : Cuts k 0) (x : ℝ) : Prop :=
  ∃ j, I.left 0 j ≤ x ∧ x ≤ I.right 0 j

/-- The functions `(S, T)` fit the intervals `J` on the points of `W` that come from a manifold
over the intervals `I`: the preimage of the box lies in the box of `I` and in `R`, and the
partial derivatives give transversality, using all tangent directions in the zones of `I` and
the second one elsewhere. -/
structure PlaneFits (I : Cuts k 0) (W R : Set (Fin (1 + 1) → ℝ)) (S T : ℝ → ℝ → ℝ)
    (J : Cuts a b) : Prop where
  inBox : ∀ x y, ![x, y] ∈ W → J.InBox ![S x y, T x y] → I.InBox ![x, y] ∧ ![x, y] ∈ R
  regular_one : ∀ x y, ![x, y] ∈ W → J.InBox ![S x y, T x y] → ∀ j,
    J.left 1 j ≤ T x y → T x y ≤ J.right 1 j →
      (deriv (fun x' => T x' y) x = 0 ∧ deriv (T x) y ≠ 0) ∨
        (I.Zone x ∧ (deriv (fun x' => T x' y) x ≠ 0 ∨ deriv (T x) y ≠ 0))
  regular_zero : ∀ x y, ![x, y] ∈ W → J.InBox ![S x y, T x y] → ∀ j,
    J.left 0 j ≤ S x y → S x y ≤ J.right 0 j →
      I.Zone x ∧ deriv (fun x' => S x' y) x * deriv (T x) y -
        deriv (S x) y * deriv (fun x' => T x' y) x ≠ 0

end Cuts

namespace StructuredSubset

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n k a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ} {I : Cuts k 0} {J : Cuts a b}
  {S T : ℝ → ℝ → ℝ} {W R : Set (Fin (1 + 1) → ℝ)}

/-- Transversality of the new functions at one point. -/
theorem exists_fderiv_comp_planeMap (h : N.Fits f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ (planeMap S T)) (hp : I.PlaneFits W R S T J) {v : V} (hv : v ∈ N.carrier)
    (hW : f v ∈ W) (hbox : J.InBox (planeMap S T (f v))) (i : Fin (1 + 1))
    (j : Fin ((index a b i).len + 1)) (hl : J.left i j ≤ planeMap S T (f v) i)
    (hr : planeMap S T (f v) i ≤ J.right i j) (w : Fin (1 + 1) → ℝ) :
    ∃ u ∈ tangentSpace N.carrier v, ∀ i', i ≤ i' →
      fderiv ℝ (planeMap S T ∘ f) v u i' = w i' := by
  have e : ![f v 0, f v 1] = f v := funext fun i => by fin_cases i <;> rfl
  have hW' : ![f v 0, f v 1] ∈ W := by rwa [e]
  have hI : I.InBox (f v) := e ▸ (hp.inBox _ _ hW' hbox).1
  have hd : ∀ u, fderiv ℝ (planeMap S T ∘ f) v u =
      ![fderiv ℝ f v u 0 * deriv (fun x => S x (f v 1)) (f v 0) +
          fderiv ℝ f v u 1 * deriv (S (f v 0)) (f v 1),
        fderiv ℝ f v u 0 * deriv (fun x => T x (f v 1)) (f v 0) +
          fderiv ℝ f v u 1 * deriv (T (f v 0)) (f v 1)] := fun u => by
    rw [fderiv_comp v (hφ.differentiable (by simp) _) (hf.differentiable (by simp) v),
      ContinuousLinearMap.comp_apply, fderiv_planeMap hφ]
  have full : I.Zone (f v 0) → ∀ z₀ z₁ : ℝ, ∃ u ∈ tangentSpace N.carrier v,
      fderiv ℝ f v u 0 = z₀ ∧ fderiv ℝ f v u 1 = z₁ := by
    rintro ⟨j', hl', hr'⟩ z₀ z₁
    obtain ⟨u, hu, hui⟩ := h.2 0 j' v hv hI hl' hr' ![z₀, z₁]
    exact ⟨u, hu, hui 0 le_rfl, hui 1 (Fin.zero_le _)⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · obtain ⟨hz, hdet⟩ := hp.regular_zero _ _ hW' hbox j hl hr
    generalize deriv (fun x => S x (f v 1)) (f v 0) = Sx at hdet hd
    generalize deriv (S (f v 0)) (f v 1) = Sy at hdet hd
    generalize deriv (fun x => T x (f v 1)) (f v 0) = Tx at hdet hd
    generalize deriv (T (f v 0)) (f v 1) = Ty at hdet hd
    obtain ⟨u, hu, hu₀, hu₁⟩ := full hz ((w 0 * Ty - w 1 * Sy) / (Sx * Ty - Sy * Tx))
      ((Sx * w 1 - Tx * w 0) / (Sx * Ty - Sy * Tx))
    refine ⟨u, hu, Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;>
      rw [hd, hu₀, hu₁] <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] <;> ring
  · suffices ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ (planeMap S T ∘ f) v u 1 = w 1 by
      obtain ⟨u, hu, hu'⟩ := this
      exact ⟨u, hu, fun i' hi' => by rwa [le_antisymm (Fin.le_last i') hi']⟩
    simp only [hd, Matrix.cons_val_one]
    rcases hp.regular_one _ _ hW' hbox j hl hr with ⟨hx, hy⟩ | ⟨hz, hxy⟩
    · obtain ⟨u, hu, hu'⟩ := h.2 1 0 v hv hI (hI 1).1.le (hI 1).2.le
        fun _ => w 1 / deriv (T (f v 0)) (f v 1)
      exact ⟨u, hu, by simp [hx, hu' 1 le_rfl, hy]⟩
    · rcases hxy with hx | hy
      · obtain ⟨u, hu, hu₀, hu₁⟩ := full hz (w 1 / deriv (fun x => T x (f v 1)) (f v 0)) 0
        exact ⟨u, hu, by simp [hu₀, hu₁, hx]⟩
      · obtain ⟨u, hu, hu₀, hu₁⟩ := full hz 0 (w 1 / deriv (T (f v 0)) (f v 1))
        exact ⟨u, hu, by simp [hu₀, hu₁, hy]⟩

/-- Functions changed by a map of the plane fit new intervals. -/
theorem Fits.comp_planeMap (h : N.Fits f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ (planeMap S T)) (hW : ∀ v ∈ N.carrier, f v ∈ W)
    (hp : I.PlaneFits W R S T J) : N.Fits (planeMap S T ∘ f) J := by
  obtain ⟨C, hCM, hC, hC'⟩ := h.1
  refine ⟨⟨C, hCM, hC, fun v hv hv' => hC' v hv ?_⟩, fun i j v hv hv' hl hr w =>
    exists_fderiv_comp_planeMap h hf hφ hp hv (hW v hv) hv' i j hl hr w⟩
  have e : ![f v 0, f v 1] = f v := funext fun i => by fin_cases i <;> rfl
  exact e ▸ (hp.inBox _ _ (e.symm ▸ hW v hv) hv').1

/-- Functions changed by a map of the plane fit new intervals on the part of the manifold in an
open set, which contains the preimage of the closed set `R`. -/
theorem Fits.restrict_comp_planeMap (h : N.Fits f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ (planeMap S T)) {O : Set V} (hO : IsOpen O) (hR : IsClosed R)
    (hRO : ∀ v ∈ N.carrier, f v ∈ R → v ∈ O) (hW : ∀ v ∈ N.carrier, v ∈ O → f v ∈ W)
    (hp : I.PlaneFits W R S T J) : (N.restrict O hO).Fits (planeMap S T ∘ f) J := by
  obtain ⟨C, hCM, hC, hC'⟩ := h.1
  refine ⟨⟨C ∩ f ⁻¹' R, fun v hv => ⟨hCM hv.1, hRO v (hCM hv.1) hv.2⟩,
    hC.inter_right (hR.preimage hf.continuous), fun v hv hv' => ?_⟩,
    fun i j v hv hv' hl hr w => ?_⟩
  · have e : ![f v 0, f v 1] = f v := funext fun i => by fin_cases i <;> rfl
    have := hp.inBox _ _ (e.symm ▸ hW v hv.1 hv.2) hv'
    rw [e] at this
    exact ⟨hC' v hv.1 this.1, this.2⟩
  · obtain ⟨u, hu, hui⟩ :=
      exists_fderiv_comp_planeMap h hf hφ hp hv.1 (hW v hv.1 hv.2) hv' i j hl hr w
    exact ⟨u, (tangentSpace_inter_of_isOpen hO hv.2).symm ▸ hu, hui⟩

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V] {J₀ J₁ : Cuts a b} {S' T' : ℝ → ℝ → ℝ → ℝ}

/-- Homotopic maps of the plane give cells in one path component. -/
theorem piZero_mk_cell_eq_of_planeMap (h : N.Fits f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => planeMap (S' z.2) (T' z.2) z.1)
    (hW : ∀ v ∈ N.carrier, f v ∈ W)
    (hp : ∀ p : Icc (0 : ℝ) 1, I.PlaneFits W R (S' p) (T' p) (Cuts.lerp J₀ J₁ p))
    {hf₀ : ContDiff ℝ ∞ (planeMap (S' 0) (T' 0) ∘ f)}
    {hf₁ : ContDiff ℝ ∞ (planeMap (S' 1) (T' 1) ∘ f)}
    (h₀ : N.Fits (planeMap (S' 0) (T' 0) ∘ f) J₀)
    (h₁ : N.Fits (planeMap (S' 1) (T' 1) ∘ f) J₁) :
    (N.cell _ hf₀ J₀ h₀).cls = (N.cell _ hf₁ J₁ h₁).cls := by
  have hφp : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (S' p) (T' p)) := fun p =>
    hφ.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨C, hCM, hC, hC'⟩ := h.1
  have hfit : N.FitsHomotopy (fun z => planeMap (S' z.2) (T' z.2) (f z.1)) J₀ J₁ :=
    ⟨⟨C, hCM, hC, fun p v hv hv' => hC' v hv (by
        have e : ![f v 0, f v 1] = f v := funext fun i => by fin_cases i <;> rfl
        exact e ▸ ((hp p).inBox _ _ (e.symm ▸ hW v hv) hv').1)⟩,
      fun p => ((h.comp_planeMap hf (hφp p) hW (hp p))).2⟩
  exact N.piZero_mk_cell_eq_of_homotopy
    (hφ.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)) hfit

/-- Homotopic maps of the plane give cells in one path component, on the part of the manifold in
an open set that contains the preimage of the closed set `R`. -/
theorem piZero_mk_cell_restrict_eq_of_planeMap (h : N.Fits f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => planeMap (S' z.2) (T' z.2) z.1)
    {O : Set V} (hO : IsOpen O) (hR : IsClosed R)
    (hRO : ∀ v ∈ N.carrier, f v ∈ R → v ∈ O) (hW : ∀ v ∈ N.carrier, v ∈ O → f v ∈ W)
    (hp : ∀ p : Icc (0 : ℝ) 1, I.PlaneFits W R (S' p) (T' p) (Cuts.lerp J₀ J₁ p))
    {hf₀ : ContDiff ℝ ∞ (planeMap (S' 0) (T' 0) ∘ f)}
    {hf₁ : ContDiff ℝ ∞ (planeMap (S' 1) (T' 1) ∘ f)}
    (h₀ : (N.restrict O hO).Fits (planeMap (S' 0) (T' 0) ∘ f) J₀)
    (h₁ : (N.restrict O hO).Fits (planeMap (S' 1) (T' 1) ∘ f) J₁) :
    ((N.restrict O hO).cell _ hf₀ J₀ h₀).cls = ((N.restrict O hO).cell _ hf₁ J₁ h₁).cls := by
  have hφp : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (S' p) (T' p)) := fun p =>
    hφ.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨C, hCM, hC, hC'⟩ := h.1
  have hfit : (N.restrict O hO).FitsHomotopy
      (fun z => planeMap (S' z.2) (T' z.2) (f z.1)) J₀ J₁ :=
    ⟨⟨C ∩ f ⁻¹' R, fun v hv => ⟨hCM hv.1, hRO v (hCM hv.1) hv.2⟩,
      hC.inter_right (hR.preimage hf.continuous), fun p v hv hv' => by
        have e : ![f v 0, f v 1] = f v := funext fun i => by fin_cases i <;> rfl
        have := (hp p).inBox _ _ (e.symm ▸ hW v hv.1 hv.2) hv'
        rw [e] at this
        exact ⟨hC' v hv.1 this.1, this.2⟩⟩,
      fun p => (h.restrict_comp_planeMap hf (hφp p) hO hR hRO hW (hp p)).2⟩
  exact (N.restrict O hO).piZero_mk_cell_eq_of_homotopy
    (hφ.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)) hfit

/-- Narrower intervals inside the old ones keep the path component of a cell. -/
theorem exists_cell_narrow (h : N.Fits f I) (hf : ContDiff ℝ ∞ f) (J : Cuts k 0)
    (hl : ∀ i j, I.left i j ≤ J.left i j) (hr : ∀ i j, J.right i j ≤ I.right i j) :
    ∃ h' : N.Fits f J, (N.cell f hf I h).cls = (N.cell f hf J h').cls := by
  have hsub : ∀ (p : Icc (0 : ℝ) 1) i j, I.left i j ≤ (Cuts.lerp I J p).left i j ∧
      (Cuts.lerp I J p).right i j ≤ I.right i j := fun p i j => by
    constructor <;> [show _ ≤ (1 - p.1) * I.left i j + p.1 * J.left i j;
      show (1 - p.1) * I.right i j + p.1 * J.right i j ≤ _] <;>
      nlinarith [p.2.1, hl i j, hr i j]
  have hbox : ∀ (p : Icc (0 : ℝ) 1) y, (Cuts.lerp I J p).InBox y → I.InBox y :=
    fun p y hy i => ⟨(hsub p i 0).1.trans_lt (hy i).1,
      (hy i).2.trans_le (hsub p i (Fin.last _)).2⟩
  have ht : ∀ p, N.Transversal f (Cuts.lerp I J p) := fun p i j v hv hv' hlo hhi =>
    h.2 i j v hv (hbox p _ hv') ((hsub p i j).1.trans hlo) (hhi.trans (hsub p i j).2)
  obtain ⟨C, hCM, hC, hC'⟩ := h.1
  have h' : N.Fits f J := ⟨⟨C, hCM, hC, fun v hv hv' => hC' v hv fun i =>
      ⟨(hl i 0).trans_lt (hv' i).1, (hv' i).2.trans_le (hr i _)⟩⟩,
    fun i j v hv hv' hlo hhi => h.2 i j v hv (fun i' =>
      ⟨(hl i' 0).trans_lt (hv' i').1, (hv' i').2.trans_le (hr i' _)⟩)
      ((hl i j).trans hlo) (hhi.trans (hr i j))⟩
  exact ⟨h', N.piZero_mk_cell_eq_of_cuts hf h h' hbox ht⟩

end StructuredSubset

end HigherBord
