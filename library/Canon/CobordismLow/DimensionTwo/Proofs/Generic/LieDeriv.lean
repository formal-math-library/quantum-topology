import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Iterated derivatives along a family of fields

For a family of fields on a vector space, smooth along fibres on an open set, the iterated
derivatives of a function along the fields are smooth along fibres and linear in the function,
and on integral curves they are the iterated derivatives in time.  Over a compact set on which
the fields do not vanish, finitely many smooth functions have any derivatives of positive order
up to a given one.

## Main definitions

* `CobordismLow.DimensionTwo.lieIter`: the iterated derivatives.

## Main results

* `CobordismLow.DimensionTwo.iteratedDeriv_comp_eq_lieIter`: on integral curves.
* `CobordismLow.DimensionTwo.exists_lieIter_surjective`: the functions with any derivatives.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  {V : E × P → E} {W : Set (E × P)} {f g : E × P → ℝ}

/-- The iterated derivatives of a function along a family of fields. -/
def lieIter (V : E × P → E) (f : E × P → ℝ) : ℕ → E × P → ℝ
  | 0 => f
  | i + 1 => fun q => fibreDeriv (lieIter V f i) q (V q)

/-- Applying a family of linear maps to a family of vectors is smooth along fibres. -/
theorem isSmoothAlongFibres_clm_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E × P → E →L[ℝ] F} (hL : IsSmoothAlongFibres L W) (hV : IsSmoothAlongFibres V W)
    (hW : IsOpen W) : IsSmoothAlongFibres (fun q => L q (V q)) W :=
  (IsSmoothAlongFibres.of_contDiff (P := P) (U := univ)
    (isBoundedBilinearMap_apply.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F) (F := E) (n := ∞))).comp
      (isSmoothAlongFibres_iff_forall.2 fun k =>
        (hL.contDiffAlongFibres k).prodMk (hV.contDiffAlongFibres k))
      hW isOpen_univ fun _ _ => trivial

/-- The iterated derivatives are smooth along fibres. -/
theorem isSmoothAlongFibres_lieIter (hf : IsSmoothAlongFibres f W)
    (hV : IsSmoothAlongFibres V W) (hW : IsOpen W) :
    ∀ i, IsSmoothAlongFibres (lieIter V f i) W
  | 0 => hf
  | i + 1 => isSmoothAlongFibres_clm_apply
      ((isSmoothAlongFibres_lieIter hf hV hW i).fibreDeriv hW) hV hW

omit [TopologicalSpace P] in
/-- The derivatives along fields read through a map of the parameters are those along the fields
at the image. -/
theorem lieIter_comp_param {P' : Type}
    (V : E × P → E) (g : E × P → ℝ) (u : P' → P) :
    ∀ i, lieIter (fun p : E × P' ↦ V (p.1, u p.2)) (fun p ↦ g (p.1, u p.2)) i =
      fun p ↦ lieIter V g i (p.1, u p.2)
  | 0 => rfl
  | i + 1 => by
    funext p
    simp only [lieIter, lieIter_comp_param V g u i]
    rfl

omit [TopologicalSpace P] in
/-- Functions equal near a point of a fibre have the same derivatives along the fields there. -/
theorem lieIter_eventuallyEq {x : E} {s : P}
    (h : (fun e => f (e, s)) =ᶠ[𝓝 x] fun e => g (e, s)) :
    ∀ i, (fun e => lieIter V f i (e, s)) =ᶠ[𝓝 x] fun e => lieIter V g i (e, s)
  | 0 => h
  | i + 1 => (lieIter_eventuallyEq h i).eventuallyEq_nhds.mono fun e he =>
      congrArg (fun L : E →L[ℝ] ℝ => L (V (e, s))) (Filter.EventuallyEq.fderiv_eq he)

/-- The iterated derivatives are linear in the function. -/
theorem lieIter_add_smul (hf : IsSmoothAlongFibres f W) (hg : IsSmoothAlongFibres g W)
    (hV : IsSmoothAlongFibres V W) (hW : IsOpen W) (c : ℝ) :
    ∀ i, ∀ q ∈ W, lieIter V (fun p => f p + c * g p) i q = lieIter V f i q + c * lieIter V g i q
  | 0 => fun _ _ => rfl
  | i + 1 => fun q hq => by
    have he : (fun e => lieIter V (fun p => f p + c * g p) i (e, q.2)) =ᶠ[𝓝 q.1]
        fun e => lieIter V f i (e, q.2) + c * lieIter V g i (e, q.2) :=
      ((hW.preimage (Continuous.prodMk_left q.2)).eventually_mem hq).mono fun e he =>
        lieIter_add_smul hf hg hV hW c i _ he
    change fderiv ℝ _ q.1 (V q) = fderiv ℝ _ q.1 (V q) + c * fderiv ℝ _ q.1 (V q)
    have hd := HasFDerivAt.add ((isSmoothAlongFibres_lieIter hf hV hW i).hasFDerivAt hq)
      (HasFDerivAt.const_mul ((isSmoothAlongFibres_lieIter hg hV hW i).hasFDerivAt hq) c)
    rw [he.fderiv_eq]
    exact congrArg (fun L : E →L[ℝ] ℝ => L (V q)) hd.fderiv

/-- The iterated derivatives of a combination. -/
theorem lieIter_add_sum {ι : Type*} (t : Finset ι) {G : ι → E × P → ℝ} (c : ι → ℝ)
    (hf : IsSmoothAlongFibres f W) (hG : ∀ j, IsSmoothAlongFibres (G j) W)
    (hV : IsSmoothAlongFibres V W) (hW : IsOpen W) (i : ℕ) :
    IsSmoothAlongFibres (fun p => f p + ∑ j ∈ t, c j * G j p) W ∧ ∀ q ∈ W,
      lieIter V (fun p => f p + ∑ j ∈ t, c j * G j p) i q =
        lieIter V f i q + ∑ j ∈ t, c j * lieIter V (G j) i q := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hf
  | insert a t ha ih =>
    have e : (fun p => f p + ∑ j ∈ insert a t, c j * G j p) =
        fun p => (f p + ∑ j ∈ t, c j * G j p) + c a * G a p := funext fun p => by
      rw [Finset.sum_insert ha]; ring
    rw [e]
    refine ⟨ih.1.add ((hG a).comp_left (c a • ContinuousLinearMap.id ℝ ℝ)), fun q hq => ?_⟩
    rw [lieIter_add_smul ih.1 (hG a) hV hW (c a) i q hq, ih.2 q hq, Finset.sum_insert ha]
    ring

omit [TopologicalSpace P] in
/-- On an integral curve the derivatives of a function along the fields are its derivatives in
time. -/
theorem hasDerivAt_lieIter {p : P} {γ : ℝ → E} {s : ℝ} {i : ℕ}
    (hd : DifferentiableAt ℝ (fun e => lieIter V f i (e, p)) (γ s))
    (hγ : HasDerivAt γ (V (γ s, p)) s) :
    HasDerivAt (fun u => lieIter V f i (γ u, p)) (lieIter V f (i + 1) (γ s, p)) s :=
  hd.hasFDerivAt.comp_hasDerivAt s hγ

/-- On an integral curve inside the open set the iterated derivatives in time of the derivative
along the fields are the iterated ones along the fields. -/
theorem iteratedDeriv_comp_eq_lieIter (hf : IsSmoothAlongFibres f W)
    (hV : IsSmoothAlongFibres V W) (hW : IsOpen W) {p : P} {γ : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hγW : ∀ s ∈ I, (γ s, p) ∈ W)
    (hγ : ∀ s ∈ I, HasDerivAt γ (V (γ s, p)) s) (j : ℕ) :
    ∀ i, EqOn (iteratedDeriv i fun u => lieIter V f j (γ u, p))
      (fun u => lieIter V f (j + i) (γ u, p)) I
  | 0 => fun _ _ => by simp
  | i + 1 => fun s hs => by
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq ((hI.eventually_mem hs).mono fun u hu =>
      iteratedDeriv_comp_eq_lieIter hf hV hW hI hγW hγ j i hu)]
    exact (hasDerivAt_lieIter
      (((isSmoothAlongFibres_lieIter hf hV hW (j + i)).hasFDerivAt (hγW s hs)).differentiableAt)
      (hγ s hs)).deriv

/-- Derivatives along fields commute with a map of the fibres that carries the fields to
others. -/
theorem lieIter_comp {G : E × P → E} {V' : E × P → E} {W' : Set (E × P)} (hW : IsOpen W)
    (hG : IsSmoothAlongFibres G W) (hW' : IsOpen W') (hV' : IsSmoothAlongFibres V' W')
    (hf : IsSmoothAlongFibres f W') (hmap : MapsTo (fun q => (G q, q.2)) W W')
    (hVV' : ∀ q ∈ W, V' (G q, q.2) = fibreDeriv G q (V q)) :
    ∀ i, EqOn (lieIter V (fun q => f (G q, q.2)) i) (fun q => lieIter V' f i (G q, q.2)) W
  | 0 => fun _ _ => rfl
  | i + 1 => fun q hq => by
    have he : (fun e => lieIter V (fun p => f (G p, p.2)) i (e, q.2)) =ᶠ[𝓝 q.1]
        fun e => lieIter V' f i (G (e, q.2), q.2) :=
      ((hW.preimage (Continuous.prodMk_left q.2)).eventually_mem hq).mono fun e he =>
        lieIter_comp hW hG hW' hV' hf hmap hVV' i he
    have hd := HasFDerivAt.comp (g := fun e => lieIter V' f i (e, q.2)) q.1
      ((isSmoothAlongFibres_lieIter hf hV' hW' i).hasFDerivAt (hmap hq)) (hG.hasFDerivAt hq)
    change fderiv ℝ _ q.1 (V q) = fderiv ℝ _ (G q) (V' (G q, q.2))
    rw [he.fderiv_eq, hVV' q hq]
    exact congrArg (fun L : E →L[ℝ] ℝ => L (V q)) hd.fderiv

/-- The derivatives along the fields of a power of a function with a zero at a point, of order at
most the exponent: the function to the missing power, times a factor which is not zero at the
point where the derivative of the function is not. -/
theorem exists_lieIter_pow {h : E × P → ℝ} (hh : IsSmoothAlongFibres h W)
    (hV : IsSmoothAlongFibres V W) (hW : IsOpen W) {q₀ : E × P} (h0 : h q₀ = 0)
    (h1 : lieIter V h 1 q₀ ≠ 0) (m : ℕ) :
    ∀ i ≤ m, ∃ G : E × P → ℝ, IsSmoothAlongFibres G W ∧ G q₀ ≠ 0 ∧
      EqOn (lieIter V (fun p => h p ^ m) i) (fun p => h p ^ (m - i) * G p) W := by
  intro i hi
  induction i with
  | zero =>
    exact ⟨fun _ => 1, IsSmoothAlongFibres.of_contDiff contDiff_const, one_ne_zero,
      fun p _ => by simp [lieIter]⟩
  | succ i ih =>
    obtain ⟨G, hG, hG0, hEq⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨d, rfl⟩ : ∃ d, m = i + 1 + d := ⟨m - (i + 1), by omega⟩
    let G' : E × P → ℝ := fun p => ((d + 1 : ℕ) : ℝ) * (lieIter V h 1 p * G p) +
      h p * lieIter V G 1 p
    refine ⟨G', ?_, ?_, fun p hp => ?_⟩
    · have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
          ((d + 1 : ℕ) : ℝ) * (z.1 * z.2.1) + z.2.2.1 * z.2.2.2 := by fun_prop
      exact (IsSmoothAlongFibres.of_contDiff (P := P) (U := univ) hm).comp
        (isSmoothAlongFibres_iff_forall.2 fun k =>
          ((isSmoothAlongFibres_lieIter hh hV hW 1).contDiffAlongFibres k).prodMk
            ((hG.contDiffAlongFibres k).prodMk ((hh.contDiffAlongFibres k).prodMk
              ((isSmoothAlongFibres_lieIter hG hV hW 1).contDiffAlongFibres k))))
        hW isOpen_univ fun _ _ => trivial
    · simp only [G', h0, zero_mul, add_zero]
      exact mul_ne_zero (by positivity) (mul_ne_zero h1 hG0)
    · have he : (fun e => lieIter V (fun p => h p ^ (i + 1 + d)) i (e, p.2)) =ᶠ[𝓝 p.1]
          fun e => h (e, p.2) ^ (d + 1) * G (e, p.2) :=
        ((hW.preimage (Continuous.prodMk_left p.2)).eventually_mem hp).mono fun e he => by
          have := hEq he
          simp only [show i + 1 + d - i = d + 1 by omega] at this
          exact this
      change fderiv ℝ _ p.1 (V p) = _
      rw [he.fderiv_eq, show i + 1 + d - (i + 1) = d by omega]
      have hd := HasFDerivAt.fun_mul (HasFDerivAt.pow (hh.hasFDerivAt hp) (d + 1))
        (hG.hasFDerivAt hp)
      rw [hd.fderiv]
      simp [G', lieIter]
      ring

/-- **Functions with any derivatives along the fields.** Over a compact set on which the fields
do not vanish, finitely many functions of the point have, at every point, any derivatives along
the fields of the orders from one to a given one. -/
theorem exists_lieIter_surjective (hV : IsSmoothAlongFibres V W) (hW : IsOpen W) (r : ℕ)
    {C : Set (E × P)} (hC : IsCompact C) (hCW : C ⊆ W) (hne : ∀ q ∈ C, V q ≠ 0) :
    ∃ (K : ℕ) (φ : Fin K → E → ℝ), (∀ j, ContDiff ℝ ∞ (φ j)) ∧ ∀ q ∈ C,
      Function.Surjective fun (c : Fin K → ℝ) (i : Fin (r + 1)) =>
        ∑ j, c j * lieIter V (fun p => φ j p.1) ((i : ℕ) + 1) q := by
  classical
  let φ₀ : (E →L[ℝ] ℝ) × ℝ → Fin (r + 1) → E → ℝ := fun z j e => (z.1 e - z.2) ^ ((j : ℕ) + 1)
  have hφ₀ : ∀ z j, ContDiff ℝ ∞ (φ₀ z j) := fun z j =>
    (z.1.contDiff.sub contDiff_const).pow _
  have hs : ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → ∀ i,
      IsSmoothAlongFibres (lieIter V (fun p : E × P => ψ p.1) i) W := fun ψ hψ =>
    isSmoothAlongFibres_lieIter (IsSmoothAlongFibres.of_contDiff hψ) hV hW
  let M : (E →L[ℝ] ℝ) × ℝ → E × P → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun z q =>
    Matrix.of fun i j => lieIter V (fun p => φ₀ z j p.1) ((i : ℕ) + 1) q
  have hloc : ∀ q₀ ∈ C, ∃ z, (M z q₀).det ≠ 0 := fun q₀ hq₀ => by
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (V q₀) (norm_ne_zero_iff.2 (hne q₀ hq₀))
    refine ⟨(ℓ, ℓ q₀.1), ?_⟩
    let h : E × P → ℝ := fun p => ℓ p.1 - ℓ q₀.1
    have hh : IsSmoothAlongFibres h W :=
      IsSmoothAlongFibres.of_contDiff (g := fun e => ℓ e - ℓ q₀.1) (ℓ.contDiff.sub contDiff_const)
    have h1 : lieIter V h 1 q₀ ≠ 0 := by
      change fderiv ℝ (fun e => ℓ e - ℓ q₀.1) q₀.1 (V q₀) ≠ 0
      rw [(ℓ.hasFDerivAt.sub_const _).fderiv, hℓ]
      simpa using hne q₀ hq₀
    have hval : ∀ (m i : ℕ), i ≤ m →
        (i < m → lieIter V (fun p => h p ^ m) i q₀ = 0) ∧
        (i = m → lieIter V (fun p => h p ^ m) i q₀ ≠ 0) := fun m i him => by
      obtain ⟨G, -, hG0, hEq⟩ := exists_lieIter_pow hh hV hW (sub_self _) h1 m i him
      refine ⟨fun hlt => ?_, fun he => ?_⟩
      · rw [hEq (hCW hq₀)]
        exact mul_eq_zero_of_left (by rw [show h q₀ = 0 from sub_self _, zero_pow (by omega)]) _
      · subst he
        rw [hEq (hCW hq₀)]
        simpa using hG0
    rw [Matrix.det_of_isLowerTriangular (M (ℓ, ℓ q₀.1) q₀) fun i j hij => by
      have hlt : (i : ℕ) < j := OrderDual.toDual_lt_toDual.1 hij
      exact (hval _ _ (Nat.succ_le_succ hlt.le)).1 (Nat.succ_lt_succ hlt)]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (hval _ _ le_rfl).2 rfl
  choose! z hz using hloc
  have hopen : ∀ q₀ ∈ C, {q | (M (z q₀) q).det ≠ 0} ∈ 𝓝[C] q₀ := fun q₀ hq₀ => by
    have hc : ContinuousOn (fun q => (M (z q₀) q).det) W := by
      refine Continuous.comp_continuousOn (continuous_id.matrix_det) ?_
      exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (hs _ (hφ₀ _ _) _).continuousOn
    exact nhdsWithin_le_nhds ((hc.continuousAt (hW.mem_nhds (hCW hq₀))).eventually_ne (hz q₀ hq₀))
  obtain ⟨t, ht, hcover⟩ := hC.elim_nhdsWithin_subcover _ hopen
  let e := Fintype.equivFin ({x // x ∈ t} × Fin (r + 1))
  refine ⟨_, fun j => φ₀ (z (e.symm j).1) (e.symm j).2, fun j => hφ₀ _ _, fun q hq w => ?_⟩
  obtain ⟨q₀, hq₀, hdet⟩ := mem_iUnion₂.1 (hcover hq)
  obtain ⟨a, ha⟩ := (Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))) w
  let c : {x // x ∈ t} × Fin (r + 1) → ℝ := fun x => if x.1 = ⟨q₀, hq₀⟩ then a x.2 else 0
  refine ⟨fun j => c (e.symm j), ?_⟩
  funext i
  rw [← ha]
  change ∑ j, c (e.symm j) *
    lieIter V (fun p => φ₀ (z (e.symm j).1) (e.symm j).2 p.1) ((i : ℕ) + 1) q = _
  rw [e.symm.sum_comp fun x => c x * lieIter V (fun p => φ₀ (z x.1) x.2 p.1) ((i : ℕ) + 1) q,
    Fintype.sum_prod_type, Finset.sum_eq_single (⟨q₀, hq₀⟩ : {x // x ∈ t})
      (fun b _ hb => by simp [c, hb]) (by simp)]
  simp [c, M, Matrix.mulVec, dotProduct, mul_comm]

end CobordismLow.DimensionTwo
