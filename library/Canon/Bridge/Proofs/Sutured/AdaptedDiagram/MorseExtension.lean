/-
A Morse height and field extending a given pair near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Pair
import Canon.Bridge.Proofs.Sutured.InteriorMorseTransfer
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# Extending a height and a field from a neighbourhood of the boundary

A height with a field along which it increases near the boundary and a closed set, except at some
boundary points and at finitely many zeros of the field, agrees there with a height whose field
agrees there with the given one, has finitely many further zeros, all linear, and increases the
height everywhere else.

## Main results

* `Sutured.exists_morseExtension`: the extension.
* `Sutured.exists_linearChart`: a linear zero in a chart of the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

open EndFlow

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [T2Space M]
  {P : Type u} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {ι : P → M} {g : M → ℝ} {w₀ : M → EuclideanSpace ℝ (Fin n)}
  {U E : Set M}

/-- A height and a field given near the boundary and a closed set extend with finitely many new
zeros in the interior, all linear, and increase elsewhere off the exceptional boundary points.
Only the given height need not be nondegenerate at the given zeros. -/
theorem exists_morseExtension (hι : IsInteriorModel (n := n) ι)
    (hgs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ g)
    (hw₀s : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ n) M))
    (hUo : IsOpen U) (hUb : (𝓡∂ n).boundary M ⊆ U) {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U)
    (hE : E ⊆ (𝓡∂ n).boundary M) (hle : ∀ x, |g x| ≤ 1)
    (hlt : ∀ x ∈ (𝓡∂ n).interior M, |g x| < 1) (hfin₀ : {x | x ∈ U ∧ w₀ x = 0}.Finite)
    (hne : ∀ x ∈ (𝓡∂ n).boundary M, w₀ x ≠ 0)
    (hdg : ∀ x ∈ U, w₀ x ≠ 0 → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hinc : ∀ x ∈ U, w₀ x ≠ 0 → x ∉ E →
      0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g x (w₀ x))) :
    ∃ (f : M → ℝ) (w : M → EuclideanSpace ℝ (Fin n)) (V : Set M),
      IsOpen V ∧ (𝓡∂ n).boundary M ∪ K ⊆ V ∧ (∀ x ∈ V, f x = g x ∧ w x = w₀ x) ∧
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ n) M)) ∧
      (∀ x, |f x| ≤ 1) ∧ (∀ y, |f (ι y)| < 1) ∧ (∀ x ∈ (𝓡∂ n).boundary M, w x ≠ 0) ∧
      {y | pullField ι w y = 0}.Finite ∧
      (∀ y, pullField ι w y = 0 → (ι y ∈ U ∧ ι y ∈ V ∧ w₀ (ι y) = 0) ∨
        ∃ i, Canon.IsLinearZero (pullField ι w) y i) ∧
      ∀ x, w x ≠ 0 → x ∉ E → 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x (w x)) := by
  classical
  have hbdc : IsClosed ((𝓡∂ n).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ n) (M := M) (n := ∞) (by simp)
  have hinto : IsOpen ((𝓡∂ n).interior M) := (𝓡∂ n).isOpen_interior (n := ∞) (by simp)
  set Z : Set M := {x | x ∈ U ∧ w₀ x = 0}
  have hZi : Z ⊆ (𝓡∂ n).interior M := fun x hx => by
    rw [← (𝓡∂ n).compl_boundary]
    exact fun hb => hne x hb hx.2
  obtain ⟨V, hVo, hVb, hVU⟩ := normal_exists_closure_subset
    ((hbdc.union hK).union hfin₀.isClosed) hUo
    (union_subset (union_subset hUb hKU) fun x hx => hx.1)
  obtain ⟨V', hV'o, hV'b, hV'V⟩ :=
    normal_exists_closure_subset ((hbdc.union hK).union hfin₀.isClosed) hVo hVb
  obtain ⟨B₁, hB₁o, hB₁Z, hB₁V⟩ := normal_exists_closure_subset hfin₀.isClosed
    (hV'o.inter hinto) fun x hx => ⟨hV'b (Or.inr hx), hZi hx⟩
  obtain ⟨B, hBo, hBZ, hBB₁⟩ := normal_exists_closure_subset hfin₀.isClosed hB₁o hB₁Z
  set C : Set M := closure V \ B
  have hBi : ∀ x ∈ (𝓡∂ n).boundary M, x ∉ closure B₁ := fun x hx hxB =>
    ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hB₁V hxB).2 hx
  have hCb : (𝓡∂ n).boundary M ⊆ C := fun x hx => ⟨subset_closure (hVb (Or.inl (Or.inl hx))),
    fun h => hBi x hx (subset_closure (hBB₁ (subset_closure h)))⟩
  have hCU : ∀ x ∈ C, x ∈ U ∧ w₀ x ≠ 0 := fun x hx =>
    ⟨hVU hx.1, fun h0 => hx.2 (hBZ ⟨hVU hx.1, h0⟩)⟩
  -- the Morse perturbation
  obtain ⟨f₀, hf₀, hf₀I, hf₀C⟩ := Canon.exists_isMorseFunction_eq_near
    (g := fun q => (g q + 1) / 2)
    ((show ContDiff ℝ ∞ fun t : ℝ => (t + 1) / 2 by fun_prop).contMDiff.comp hgs)
    (isClosed_closure.sdiff hBo : IsClosed C) hCb
    (fun x hx => by
      filter_upwards [(hUo.sdiff hfin₀.isClosed).mem_nhds
        (show x ∈ U \ Z from ⟨(hCU x hx).1, fun h => (hCU x hx).2 h.2⟩)] with y hy hc
      have hc' := isCriticalPoint_two_mul_sub_one_iff.2 hc
      rw [show (fun r => 2 * ((g r + 1) / 2) - 1) = g from funext fun r => by ring] at hc'
      exact absurd hc'.2 (hdg y hy.1 fun h0 => hy.2 ⟨hy.1, h0⟩))
    (fun x hx => by
      obtain ⟨h₁, h₂⟩ := _root_.abs_lt.1 (hlt x hx)
      constructor <;> linarith)
  set f₁ : M → ℝ := fun q => 2 * f₀ q - 1
  have hf₁s : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f₁ :=
    (show ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 by fun_prop).contMDiff.comp hf₀.1
  have hf₁C : ∀ q ∈ C, f₁ =ᶠ[𝓝 q] g := fun q hq => (hf₀C q hq).mono fun r hr => by
    show 2 * f₀ r - 1 = g r
    rw [hr]
    ring
  have hιl := hι.isLocalDiffeomorph
  have hιo := hι.isOpenEmbedding
  have hιd : ∀ x, MDifferentiableAt (𝓡 n) (𝓡∂ n) ι x := hι.contMDiff.mdifferentiable (by simp)
  set h₁ : P → ℝ := f₁ ∘ ι
  have hcrit₁ : ∀ x, Canon.IsCriticalPoint (𝓡 n) h₁ x → Canon.IsCriticalPoint (𝓡∂ n) f₀ (ι x) :=
    fun x hx => isCriticalPoint_two_mul_sub_one_iff.1
      ((isCriticalPoint_comp_iff_of_isLocalDiffeomorph hιl
        (hf₁s.mdifferentiableAt (by simp))).1 hx)
  have hh₁ : Canon.IsMorseFunction (𝓡 n) h₁ := ⟨hf₁s.comp hι.contMDiff, fun x hx =>
    isNondegenerateCriticalPoint_two_mul_sub_one
      ((hf₀.2 _ (hcrit₁ x hx)).comp_isLocalDiffeomorphAt (hιl x))⟩
  have hfin : {x | Canon.IsCriticalPoint (𝓡 n) h₁ x}.Finite :=
    (hf₀.finite_setOf_isCriticalPoint.preimage hιo.injective.injOn).subset hcrit₁
  obtain ⟨h₂, hh₂, hh₂C, -, hiff, hval, hchart⟩ :=
    Canon.exists_isMorseFunction_forall_isMorseChart_of_finite hh₁ hfin
      ((isClosed_closure.sdiff hBo : IsClosed C).preimage hιo.continuous)
  have hnocrit : ∀ x, Canon.IsCriticalPoint (𝓡 n) h₁ x → x ∉ ι ⁻¹' C := fun x hx hxC => by
    have := ((isCriticalPoint_comp_iff_of_isLocalDiffeomorph hιl
      (hf₁s.mdifferentiableAt (by simp))).1 hx).2
    rw [(hf₁C _ hxC).mfderiv_eq] at this
    exact hdg _ (hCU _ hxC).1 (hCU _ hxC).2 this
  -- the height
  set f₂ : M → ℝ := extend ι h₂ f₁
  have hfι : ∀ x, f₂ (ι x) = h₂ x := fun x => hιo.injective.extend_apply _ _ x
  have hfι' : f₂ ∘ ι = h₂ := funext hfι
  have hf₂C : ∀ q ∈ C, f₂ q = g q := fun q hq => by
    rw [← (hf₁C q hq).self_of_nhds]
    by_cases h : q ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      rw [hfι]
      exact hh₂C hq
    · exact extend_apply' _ _ _ h
  have hW : IsOpen (V ∩ (closure B)ᶜ) := hVo.inter isClosed_closure.isOpen_compl
  have hWC : V ∩ (closure B)ᶜ ⊆ C := fun q hq =>
    ⟨subset_closure hq.1, fun h => hq.2 (subset_closure h)⟩
  have hWb : (𝓡∂ n).boundary M ⊆ V ∩ (closure B)ᶜ := fun q hq =>
    ⟨hVb (Or.inl (Or.inl hq)), fun h => hBi q hq (subset_closure (hBB₁ h))⟩
  have hf₂g : ∀ q ∈ V ∩ (closure B)ᶜ, f₂ =ᶠ[𝓝 q] g := fun q hq => by
    filter_upwards [hW.mem_nhds hq] with r hr using hf₂C r (hWC hr)
  have hcov : ∀ q, q ∈ range ι ∨ q ∈ (𝓡∂ n).boundary M := fun q => by
    rw [hι.range_eq, ← mem_union, ModelWithCorners.interior_union_boundary_eq_univ]
    trivial
  have hf₂s : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f₂ := fun q => by
    rcases hcov q with ⟨x, rfl⟩ | hq
    · exact (hh₂.1.contMDiffAt.comp (ι x) (hιl x).localInverse_contMDiffAt).congr_of_eventuallyEq
        (Manifold.extend_eventuallyEq_comp_localInverse hιo.injective h₂ f₁ (hιl x))
    · exact hgs.contMDiffAt.congr_of_eventuallyEq (hf₂g q (hWb hq))
  set f : M → ℝ := fun q => if q ∈ closure V then g q else f₂ q
  have hfV : ∀ q ∈ V, f =ᶠ[𝓝 q] g := fun q hq => by
    filter_upwards [hVo.mem_nhds hq] with r hr using if_pos (subset_closure hr)
  have hfB : ∀ q ∉ closure B, f =ᶠ[𝓝 q] f₂ := fun q hq => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with r hr
    by_cases h : r ∈ closure V
    · exact (if_pos h).trans (hf₂C r ⟨h, fun h' => hr (subset_closure h')⟩).symm
    · exact if_neg h
  have hBV : closure B ⊆ V := fun q hq =>
    hV'V (subset_closure (hB₁V (subset_closure (hBB₁ hq))).1)
  have hfs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f := fun q => by
    by_cases hq : q ∈ closure B
    · exact hgs.contMDiffAt.congr_of_eventuallyEq (hfV q (hBV hq))
    · exact hf₂s.contMDiffAt.congr_of_eventuallyEq (hfB q hq)
  have hextr : ∀ x, IsLocalExtr f₂ (ι x) → |h₂ x| < 1 := fun x hx => by
    have hc : Canon.IsCriticalPoint (𝓡 n) h₂ x := by
      rw [← hfι']
      exact (isCriticalPoint_comp_iff_of_isLocalDiffeomorph hιl
        (hf₂s.mdifferentiableAt (by simp))).2
          (Canon.isCriticalPoint_of_isLocalExtr hf₂s (hι.mem_interior x) hx)
    rw [hval x ((hiff x).1 hc)]
    obtain ⟨h₁', h₂'⟩ := hf₀I _ (hι.mem_interior x)
    show |2 * f₀ (ι x) - 1| < 1
    exact _root_.abs_lt.2 ⟨by linarith, by linarith⟩
  have hfint₂ : ∀ x, |h₂ x| < 1 := fun x => by
    refine not_le.1 fun h => ?_
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨ι x, mem_univ _⟩
      (continuous_abs.comp hf₂s.continuous).continuousOn
    have hmax : ∀ q, |f₂ q| ≤ |f₂ m| := fun q => hm (mem_univ q)
    have key : ∀ y, (∀ q, |f₂ q| ≤ |f₂ (ι y)|) → |f₂ (ι y)| < 1 := fun y hy => by
      rw [hfι]
      refine hextr y ?_
      rcases le_total 0 (f₂ (ι y)) with h0 | h0
      · exact Or.inr (Eventually.of_forall fun q => by
          have := hy q; rw [abs_of_nonneg h0] at this; exact (le_abs_self _).trans this)
      · exact Or.inl (Eventually.of_forall fun q => by
          have := hy q; rw [abs_of_nonpos h0] at this; linarith [neg_abs_le (f₂ q)])
    rcases hcov m with ⟨y, rfl⟩ | hb
    · have := key y hmax
      linarith [hfι x ▸ hmax (ι x)]
    · have hm1 : |f₂ m| ≤ 1 := (hf₂g m (hWb hb)).self_of_nhds ▸ hle m
      have := key x fun q => (hmax q).trans (hm1.trans (by rw [hfι]; exact h))
      rw [hfι] at this
      linarith
  have hfint : ∀ x, |f (ι x)| < 1 := fun x => by
    simp only [f]
    split_ifs
    · exact hlt _ (hι.mem_interior x)
    · exact hfι x ▸ hfint₂ x
  -- the field on the interior
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  have : SecondCountableTopology P := hιo.toIsEmbedding.secondCountableTopology
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P
  have : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  set Q : P → EuclideanSpace ℝ (Fin n) := pullField ι w₀
  have hQs := hι.contMDiff_pullField hw₀s
  set D : Set M := closure V' \ B₁
  have hDc : IsClosed D := isClosed_closure.sdiff hB₁o
  have hDW : D ⊆ V ∩ (closure B)ᶜ := fun q hq => ⟨hV'V hq.1, fun h => hq.2 (hBB₁ h)⟩
  let T : (x : P) → Set (TangentSpace (𝓡 n) x) := fun x => if ι x ∈ D then {Q x} else univ
  have hTc : ∀ x, Convex ℝ (T x) := fun x => by
    simp only [T]
    split_ifs
    exacts [convex_singleton _, convex_univ]
  obtain ⟨Y, ⟨hYs, hYpos, hYchart⟩, hYT⟩ := Canon.exists_isGradientLike_mem_of_finite hh₂
    (hfin.subset fun x hx => (hiff x).1 hx) T hTc
    (fun p hp => by
      obtain ⟨i, φ, hφ⟩ := hchart p ((hiff p).1 hp) (hnocrit p ((hiff p).1 hp))
      refine ⟨i, φ.restr (ι ⁻¹' D)ᶜ, hφ.restr
        (hDc.preimage hιo.continuous).isOpen_compl
        (fun h => hnocrit p ((hiff p).1 hp) (hWC (hDW h))) (fun _ _ => rfl),
        fun x hx v _ => ?_⟩
      rw [φ.restr_source' _ (hDc.preimage hιo.continuous).isOpen_compl] at hx
      simp only [T, if_neg (show ι x ∉ D from hx.2)]
      trivial)
    (fun x₀ hx₀ => by
      by_cases hx : ι x₀ ∈ V ∩ (closure B)ᶜ
      · refine ⟨ι ⁻¹' (V ∩ (closure B)ᶜ), (hW.preimage hιo.continuous).mem_nhds hx, Q,
          hQs.contMDiffOn, fun y hy => ⟨?_, ?_⟩⟩
        · have hnE : ι y ∉ E := fun he =>
            ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hι.mem_interior y) (hE he)
          obtain ⟨hyU, hy0⟩ := hCU _ (hWC hy)
          refine lt_of_lt_of_eq (hinc (ι y) hyU hy0 hnE) ?_
          rw [← hι.mfderiv_pullField w₀ y, ← (hf₂g _ hy).mfderiv_eq]
          exact (mfderiv_comp_apply y (hf₂s.mdifferentiableAt (by simp)) (hιd y) (Q y)).symm.trans
            (by rw [hfι']; rfl)
        · simp only [T]
          split_ifs <;> trivial
      · obtain ⟨W, hW', Z, hZs, hZ⟩ := Canon.exists_local_field_pos hh₂.1 hx₀
        have hO : IsOpen (ι ⁻¹' D)ᶜ := (hDc.preimage hιo.continuous).isOpen_compl
        refine ⟨W ∩ (ι ⁻¹' D)ᶜ, inter_mem hW' (hO.mem_nhds fun h => hx (hDW h)), Z,
          hZs.mono inter_subset_left, fun y hy => ⟨hZ y hy.1, ?_⟩⟩
        simp only [T, if_neg (show ι y ∉ D from hy.2)]
        trivial)
  -- the field on the manifold
  let w₂ : M → EuclideanSpace ℝ (Fin n) := fun q =>
    if q ∈ range ι then
      Manifold.pushFieldZero (I := 𝓡∂ n) ι (show ∀ x : P, TangentSpace (𝓡 n) x from Y) q
    else w₀ q
  let w : M → EuclideanSpace ℝ (Fin n) := fun q => if q ∈ closure V' then w₀ q else w₂ q
  have hwι : ∀ x, w₂ (ι x) = mfderiv (𝓡 n) (𝓡∂ n) ι x (Y x) := fun x =>
    (if_pos (mem_range_self x)).trans (hιo.injective.extend_apply _ _ x)
  have hwY : pullField ι w₂ = Y := funext fun x =>
    hι.injective_mfderiv x (by rw [hι.mfderiv_pullField, hwι])
  have hw₂D : ∀ q ∈ D, w₂ q = w₀ q := fun q hq => by
    by_cases h : q ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      have hx := hYT x
      simp only [T, if_pos hq] at hx
      rw [hwι, hx]
      exact hι.mfderiv_pullField w₀ x
    · exact if_neg h
  have hwV : ∀ q ∈ closure V', w q = w₀ q := fun q hq => if_pos hq
  have hwB : ∀ q ∉ closure B₁, ∀ᶠ r in 𝓝 q, w r = w₂ r := fun q hq => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with r hr
    by_cases h : r ∈ closure V'
    · exact (hwV r h).trans (hw₂D r ⟨h, fun h' => hr (subset_closure h')⟩).symm
    · exact if_neg h
  have hws : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ n) M)) := fun q => by
    by_cases hqV : q ∈ V'
    · refine hw₀s.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hV'o.mem_nhds hqV] with r hr
      rw [hwV r (subset_closure hr)]
    obtain ⟨x, rfl⟩ : q ∈ range ι :=
      (hcov q).resolve_right fun hb => hqV (hV'b (Or.inl (Or.inl hb)))
    refine (contMDiffAt_pushFieldZero hιl hιo.injective hYs x).congr_of_eventuallyEq ?_
    filter_upwards [hwB (ι x) fun h => hqV (hB₁V h).1,
      hιo.isOpen_range.mem_nhds (mem_range_self x)] with r hr hr'
    exact congrArg (fun a => (⟨r, a⟩ : TangentBundle (𝓡∂ n) M)) (hr.trans (if_pos hr'))
  have hwb : ∀ q ∈ (𝓡∂ n).boundary M, w q ≠ 0 := fun q hq => by
    rw [hwV q (subset_closure (hV'b (Or.inl (Or.inl hq))))]
    exact hne q hq
  have hcrit : ∀ x, Y x = 0 → Canon.IsCriticalPoint (𝓡 n) h₂ x := fun x hx => by
    by_contra hc
    have := hYpos x hc
    rw [hx, map_zero] at this
    exact lt_irrefl _ this
  have hfar : ∀ y, ι y ∉ V' → ∀ᶠ z in 𝓝 y, pullField ι w z = Y z := fun y hy => by
    filter_upwards [hι.contMDiff.continuous.continuousAt.eventually
      (hwB (ι y) fun h => hy (hB₁V h).1)] with z hz
    rw [← hwY]
    exact hι.pullField_congr hz
  have hzero : ∀ y, pullField ι w y = 0 →
      (ι y ∈ U ∧ ι y ∈ V' ∧ w₀ (ι y) = 0) ∨ (ι y ∉ V' ∧ Canon.IsCriticalPoint (𝓡 n) h₂ y) :=
    fun y hy => by
      by_cases h : ι y ∈ V'
      · have h0 := (hι.pullField_eq_zero_iff w y).1 hy
        rw [hwV _ (subset_closure h)] at h0
        exact Or.inl ⟨hVU (subset_closure (hV'V (subset_closure h))), h, h0⟩
      · exact Or.inr ⟨h, hcrit y ((hfar y h).self_of_nhds.symm.trans hy)⟩
  refine ⟨f, w, V', hV'o, fun q hq => hV'b (Or.inl hq), fun q hq =>
    ⟨(hfV q (hV'V (subset_closure hq))).self_of_nhds, hwV q (subset_closure hq)⟩, hfs, hws,
    fun q => ?_, hfint, hwb, ?_, fun y hy => ?_, fun q hq hqE => ?_⟩
  · rcases hcov q with ⟨x, rfl⟩ | hq
    · exact (hfint x).le
    · exact (hfV q (hVb (Or.inl (Or.inl hq)))).self_of_nhds ▸ hle q
  · refine ((hfin₀.preimage hιo.injective.injOn).union
      (hfin.subset fun x hx => (hiff x).1 hx)).subset fun y hy => ?_
    exact (hzero y hy).imp (fun h => ⟨h.1, h.2.2⟩) fun h => h.2
  · refine (hzero y hy).imp id fun ⟨hyV, hc⟩ => ?_
    obtain ⟨i, φ, ⟨hφ, hyφ, hφ0, -⟩, hφY⟩ := hYchart y hc
    refine ⟨min i n, Canon.IsLinearZero.congr ?_ (hfar y hyV)⟩
    refine ⟨min_le_right i n, φ, hφ, hyφ, hφ0, fun x hx l => (hφY x hx l).trans ?_⟩
    simp [Canon.morseSign]
  · by_cases hqV : q ∈ V'
    · rw [hwV q (subset_closure hqV), (hfV q (hV'V (subset_closure hqV))).mfderiv_eq]
      exact hinc q (hVU (subset_closure (hV'V (subset_closure hqV))))
        (hwV q (subset_closure hqV) ▸ hq) hqE
    obtain ⟨x, rfl⟩ : q ∈ range ι :=
      (hcov q).resolve_right fun hb => hqV (hV'b (Or.inl (Or.inl hb)))
    rw [(hfB _ fun h => hqV (hB₁V (subset_closure (hBB₁ h))).1).mfderiv_eq,
      (hwB _ fun h => hqV (hB₁V h).1).self_of_nhds] at *
    rw [hwι] at hq ⊢
    refine lt_of_lt_of_eq (hYpos x fun hc => hq ?_) ?_
    · obtain ⟨i, φ, ⟨hφ, hxφ, hφ0, -⟩, hφY⟩ := hYchart x hc
      have hY0 : Canon.differential (𝓡 n) (𝓡 n) φ x (Y x) = 0 :=
        PiLp.ext fun l => (hφY x hxφ l).trans (by simp [hφ0])
      have hbij : Injective (Canon.differential (𝓡 n) (𝓡 n) φ x) :=
        (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
          ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
            (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩ hxφ).1
      exact (congrArg _ (hbij (hY0.trans (map_zero _).symm))).trans (map_zero _)
    · exact (mfderiv_comp_apply x (hf₂s.mdifferentiableAt (by simp)) (hιd x) (Y x)).symm.trans
        (by rw [hfι']; rfl) |>.symm

omit [CompactSpace M] [T2Space M] [T2Space P] [IsManifold (𝓡 n) ∞ P] in
/-- A linear zero on the model of the interior gives a chart of the manifold in which every field
that agrees with the given one near it is linear. -/
theorem exists_linearChart (hι : IsInteriorModel (n := n) ι) {w v : M → EuclideanSpace ℝ (Fin n)}
    {y : P} {k : ℕ} (hy : Canon.IsLinearZero (pullField ι v) y k) (hwv : ∀ᶠ r in 𝓝 (ι y), w r = v r) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M, ι y ∈ e.source ∧
      e.source ⊆ (𝓡∂ n).interior  M ∧ ∀ q ∈ e.source,
        (show EuclideanSpace ℝ (Fin n) from
            mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun r => (e r).1) q (w q)) =
          WithLp.toLp 2 fun i : Fin n =>
            (if (i : ℕ) < k then -1 else 1) * ((e q).1 i - (e (ι y)).1 i) := by
  obtain ⟨W, hWw, hWo, hyW⟩ := eventually_nhds_iff.1 hwv
  obtain ⟨-, φ, hφ, hyφ, hφ0, hφY⟩ := hy
  have : Nonempty P := ⟨y⟩
  have hιo := hι.isOpenEmbedding
  have hιl := hι.isLocalDiffeomorph
  let e' := ((hιo.toOpenPartialHomeomorph ι).symm.trans φ).restr W
  have hsrc : ∀ r ∈ e'.source, r ∈ range ι ∧ (hιo.toOpenPartialHomeomorph ι).symm r ∈ φ.source ∧
      r ∈ W := fun r hr => by
    rw [OpenPartialHomeomorph.restr_source' _ _ hWo] at hr
    exact ⟨by simpa using hr.1.1, hr.1.2, hr.2⟩
  have hsymm : ContMDiffOn (𝓡∂ n) (𝓡 n) ∞ (hιo.toOpenPartialHomeomorph ι).symm (range ι) := by
    rintro _ ⟨z, rfl⟩
    refine ((hιl z).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hιl z).localInverse.open_source.mem_nhds
      (hιl z).localInverse_mem_source] with r hr
    conv_lhs => rw [← (hιl z).localInverse_right_inv hr]
    exact hιo.toOpenPartialHomeomorph_left_inv ι
  have he's : ContMDiffOn (𝓡∂ n) (𝓡 n) ∞ e' e'.source :=
    (contMDiffOn_of_mem_maximalAtlas hφ).comp (hsymm.mono fun r hr => (hsrc r hr).1)
      fun r hr => (hsrc r hr).2.1
  obtain ⟨e, he, b, hye, hee', heb⟩ := exists_halfSpaceChart (e' := e') (p := ι y) he's
    (hι.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono
      fun r hr => hr.1.1))
    (by
      rw [OpenPartialHomeomorph.restr_source' _ _ hWo]
      exact ⟨⟨by simp, by simpa [hιo.toOpenPartialHomeomorph_left_inv] using hyφ⟩, hyW⟩)
  have hes : ∀ r ∈ e.source, ∃ z ∈ φ.source, ι z = r ∧ r ∈ W ∧ (e r).1 = φ z + b := fun r hr => by
    obtain ⟨hr₁, hr₂, hr₃⟩ := hsrc r (hee' hr)
    obtain ⟨z, rfl⟩ := hr₁
    refine ⟨z, by simpa [hιo.toOpenPartialHomeomorph_left_inv] using hr₂, rfl, hr₃, ?_⟩
    rw [heb _ hr]
    simp [e', hιo.toOpenPartialHomeomorph_left_inv]
  refine ⟨e, he, hye, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨z, -, rfl, -⟩ := hes r hr
    exact hι.mem_interior z
  obtain ⟨z, hz, rfl, hzW, hze⟩ := hes r hr
  have hec : (e (ι y)).1 = b := by
    obtain ⟨z', -, hz', -, hze'⟩ := hes _ hye
    rw [hze', hιo.injective hz', hφ0, zero_add]
  have hev : (fun r => (e r).1) ∘ ι =ᶠ[𝓝 z] fun u => φ u + b := by
    filter_upwards [(e.open_source.preimage hιo.continuous).mem_nhds hr] with u hu
    obtain ⟨z', -, hz', -, hze'⟩ := hes _ hu
    rw [comp_apply, hze', hιo.injective hz']
  have hd : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun r => (e r).1) (ι z) :=
    (((𝓡∂ n).contMDiff (n := ∞)).mdifferentiableAt (by simp)).comp (ι z)
      ((contMDiffAt_of_mem_maximalAtlas he hr).mdifferentiableAt (by simp))
  have hφd : MDifferentiableAt (𝓡 n) (𝓡 n) φ z :=
    (contMDiffAt_of_mem_maximalAtlas hφ hz).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply z hd (hι.contMDiff.mdifferentiable (by simp) z) (pullField ι v z)
  rw [hev.mfderiv_eq, hι.mfderiv_pullField, ← hWw _ hzW] at hc
  refine hc.symm.trans ?_
  have hadd : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun u => φ u + b) z =
      mfderiv (𝓡 n) (𝓡 n) φ z := by
    refine (mfderiv_comp (g := fun a : EuclideanSpace ℝ (Fin n) => a + b) z
      ((differentiableAt_id.add_const b).mdifferentiableAt) hφd).trans ?_
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    exact ContinuousLinearMap.id_comp _
  rw [hadd]
  refine PiLp.ext fun l => (hφY z hz l).trans ?_
  simp [hze, hec, Canon.morseSign]

end Sutured
