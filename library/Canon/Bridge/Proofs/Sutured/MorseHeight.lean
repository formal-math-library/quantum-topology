/-
A Morse height with a gradient-like field on a sutured manifold without tori.
-/
import Canon.Bridge.Proofs.Sutured.InteriorMorseTransfer
import Canon.Bridge.Proofs.Sutured.NotTaut.MorseApproximation
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Sutured.Diagram
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Morse height of a sutured manifold

The height near the boundary of `Sutured.SuturedManifold.exists_boundaryHeight` is changed away
from the boundary to a Morse function with Morse charts, and its field is continued to a field
that is linear in those charts and increases the function elsewhere.

## Main results

* `Sutured.SuturedManifold.exists_morseHeight_of_height`: from a given height, keeping it and the
  sign of its values near a given closed set without critical points.
* `Sutured.SuturedManifold.exists_morseHeight`
* `Sutured.HasMorseZero.hasStandardZero`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- In one chart of the interior around `p` the height `f` is a quadratic normal form of index `k`
and the field `w` is the linear field with the same signs. -/
def HasMorseZero (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (p : M) (k : ℕ) : Prop :=
  p ∈ (𝓡∂ 3).interior M ∧ ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, p ∈ e.source ∧
    e.source ⊆ (𝓡∂ 3).interior M ∧
    (∀ q ∈ e.source, f q =
      f p + ∑ i : Fin 3, (if (i : ℕ) < k then -1 else 1) * ((e q).1 i - (e p).1 i) ^ 2) ∧
    ∀ q ∈ e.source,
      (show EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q (w q)) =
        WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * ((e q).1 i - (e p).1 i)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Such a zero is a standard zero of the field. -/
theorem HasMorseZero.hasStandardZero {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {p : M}
    {k : ℕ} (h : HasMorseZero w f p k) : HasStandardZero w p k :=
  ⟨h.1, let ⟨e, he, hp, _, _, hw⟩ := h.2; ⟨e, he, hp, hw⟩⟩

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- A height with the boundary behaviour of a balanced diagram, and a field for it near the
boundary, can be changed to a height and a field with the boundary behaviour of a balanced diagram
such that the field has finitely many zeros, all in Morse form, and increases the height away from
them and from the edges of the annuli.  The field has no zero on a given closed set near which the
height has no critical point, and if that set contains the zero level, every point keeps its
side. -/
theorem exists_morseHeight_of_height {g : M → ℝ} {w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q} {U : Set M}
    (hUo : IsOpen U) (hUb : (𝓡∂ 3).boundary M ⊆ U) (hgs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hw₀s : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ 3) M))
    (hgval : (∀ q ∈ γ.rMinus, g q = -1) ∧ (∀ q ∈ γ.rPlus, g q = 1) ∧
      ∀ i z, g (γ.suture i z) = 0)
    (hgI : ∀ q, g q ∈ Icc (-1 : ℝ) 1) (hgint : ∀ q ∈ (𝓡∂ 3).interior M, g q ∈ Ioo (-1 : ℝ) 1)
    (hbv₀ : ∀ q, γ.IsBoundaryVector q (w₀ q))
    (hU : ∀ q ∈ U, w₀ q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ≠ 0)
    (hUpos : ∀ q ∈ U, q ∉ γ.edges →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w₀ q)))
    {Z : Set M} (hZc : IsClosed Z)
    (hZ : ∀ q ∈ Z, ∀ᶠ r in 𝓝 q, ¬ Canon.IsCriticalPoint (𝓡∂ 3) g r) :
    ∃ (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f q = -1) ∧ (∀ q ∈ γ.rPlus, f q = 1) ∧ ∀ i z, f (γ.suture i z) = 0) ∧
      (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ q, γ.IsBoundaryVector q (w q)) ∧
      {q | w q = 0}.Finite ∧
      (∀ q, w q = 0 → ∃ k ≤ 3, HasMorseZero w f q k) ∧
      IncreasesAlong w f γ.edges ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, f q = g q) ∧
      (∀ q ∈ Z, w q ≠ 0) ∧
      (g ⁻¹' {0} ⊆ Z → ∀ q, (f q < 0 ↔ g q < 0) ∧ (0 < f q ↔ 0 < g q)) := by
  classical
  have hbdc : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨V, hVo, hVb, hVU⟩ := normal_exists_closure_subset hbdc hUo hUb
  obtain ⟨V', hV'o, hV'b, hV'V⟩ := normal_exists_closure_subset hbdc hVo hVb
  set C : Set M := closure V ∪ Z
  have hCc : IsClosed C := isClosed_closure.union hZc
  have hVC : V ⊆ C := subset_closure.trans subset_union_left
  have hCb : (𝓡∂ 3).boundary M ⊆ C := hVb.trans hVC
  have hnc : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ¬ Canon.IsCriticalPoint (𝓡∂ 3) g y := fun x hx => by
    rcases hx with hx | hx
    · filter_upwards [hUo.mem_nhds (hVU hx)] with y hy hc using (hU y hy).2 hc.2
    · exact hZ x hx
  -- the values that keep the sides, in the coordinate of the perturbation
  set O : Set (M × ℝ) :=
    {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ (g ⁻¹' {0} ⊆ Z → 0 < (2 * p.2 - 1) * g p.1)}
  have hO : IsOpen O := by
    refine (isOpen_Ioo.preimage continuous_snd).inter ?_
    by_cases h0 : g ⁻¹' {0} ⊆ Z
    · simp only [h0, true_imp_iff]
      exact isOpen_lt (continuous_const (y := (0 : ℝ)))
        (((continuous_const.mul continuous_snd).sub continuous_const).mul
          (hgs.continuous.comp continuous_fst) : Continuous fun p : M × ℝ =>
            (2 * p.2 - 1) * g p.1)
    · simp only [h0, IsEmpty.forall_iff]
      exact isOpen_univ
  -- the Morse perturbation
  have hg's : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun q => (g q + 1) / 2 :=
    (show ContDiff ℝ ∞ fun t : ℝ => (t + 1) / 2 by fun_prop).contMDiff.comp hgs
  obtain ⟨f₀, hf₀, hf₀O, hf₀C⟩ := Canon.exists_isMorseFunction_eq_near_of_isOpen hg's hCc hCb
    (fun x hx => by
      filter_upwards [hnc x hx] with y hy hc
      have hc' := isCriticalPoint_two_mul_sub_one_iff.2 hc
      rw [show (fun r => 2 * ((g r + 1) / 2) - 1) = g from funext fun r => by ring] at hc'
      exact absurd hc' hy)
    hO fun x hx => by
      have hxi : x ∈ (𝓡∂ 3).interior M := by
        rw [← (𝓡∂ 3).compl_boundary]
        exact fun h => hx (hCb h)
      obtain ⟨h₁, h₂⟩ := hgint x hxi
      refine ⟨⟨by linarith, by linarith⟩, fun h0 => ?_⟩
      rw [show 2 * ((g x + 1) / 2) - 1 = g x by ring]
      exact mul_self_pos.2 fun h => hx (Or.inr (h0 h))
  set f₁ : M → ℝ := fun q => 2 * f₀ q - 1
  have hf₁s : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₁ :=
    (show ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 by fun_prop).contMDiff.comp hf₀.1
  have hf₁C : ∀ q ∈ C, f₁ =ᶠ[𝓝 q] g := fun q hq => (hf₀C q hq).mono fun r hr => by
    show 2 * f₀ r - 1 = g r
    rw [hr]
    ring
  -- the interior as a manifold without boundary
  obtain ⟨X, _, _, _, _, ι, hι, hιo, hιr⟩ := Canon.exists_interiorManifold (𝓡∂ 3) M
  have hιd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡∂ 3) ι x := hι.mdifferentiable (by simp)
  have hint : ∀ x, ι x ∈ (𝓡∂ 3).interior M := fun x => hιr ▸ mem_range_self x
  set h₁ : X → ℝ := f₁ ∘ ι
  have hcrit₁ : ∀ x, Canon.IsCriticalPoint (𝓡 3) h₁ x → Canon.IsCriticalPoint (𝓡∂ 3) f₀ (ι x) :=
    fun x hx => isCriticalPoint_two_mul_sub_one_iff.1
      ((isCriticalPoint_comp_iff_of_isLocalDiffeomorph hι
        (hf₁s.mdifferentiableAt (by simp))).1 hx)
  have hh₁ : Canon.IsMorseFunction (𝓡 3) h₁ := ⟨hf₁s.comp hι.contMDiff, fun x hx =>
    isNondegenerateCriticalPoint_two_mul_sub_one
      ((hf₀.2 _ (hcrit₁ x hx)).comp_isLocalDiffeomorphAt (hι x))⟩
  have hf₀I : ∀ x ∈ (𝓡∂ 3).interior M, f₀ x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    by_cases hxC : x ∈ C
    · rw [(hf₀C x hxC).self_of_nhds]
      obtain ⟨h₁, h₂⟩ := hgint x hx
      constructor <;> linarith
    · exact (hf₀O x hxC).1
  have hfin : {x | Canon.IsCriticalPoint (𝓡 3) h₁ x}.Finite :=
    (hf₀.finite_setOf_isCriticalPoint.preimage hιo.injective.injOn).subset hcrit₁
  have hCX : IsClosed (ι ⁻¹' C) := hCc.preimage hιo.continuous
  obtain ⟨h₂, hh₂, hh₂C, -, hiff, hval, hchart⟩ :=
    Canon.exists_isMorseFunction_forall_isMorseChart_of_finite hh₁ hfin hCX
  have hnocrit : ∀ x, Canon.IsCriticalPoint (𝓡 3) h₁ x → x ∉ ι ⁻¹' C := fun x hx hxC => by
    have := ((isCriticalPoint_comp_iff_of_isLocalDiffeomorph hι
      (hf₁s.mdifferentiableAt (by simp))).1 hx).2
    rw [(hf₁C _ hxC).mfderiv_eq] at this
    exact (hnc _ hxC).self_of_nhds ⟨hgs.mdifferentiableAt (by simp), this⟩
  -- the height
  set f : M → ℝ := extend ι h₂ f₁
  have hfι : ∀ x, f (ι x) = h₂ x := fun x => hιo.injective.extend_apply _ _ x
  have hfV : ∀ q ∈ C, f q = f₁ q := fun q hq => by
    by_cases h : q ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      rw [hfι]
      exact hh₂C hq
    · exact extend_apply' _ _ _ h
  have hfb : ∀ q ∈ (𝓡∂ 3).boundary M, f q = g q := fun q hq =>
    (hfV q (hCb hq)).trans (hf₁C q (hCb hq)).self_of_nhds
  have hfVg : ∀ q ∈ V, f =ᶠ[𝓝 q] g := fun q hq => by
    filter_upwards [hVo.mem_nhds hq] with r hr
    exact (hfV r (hVC hr)).trans (hf₁C r (hVC hr)).self_of_nhds
  have hcov : ∀ q, q ∈ range ι ∨ q ∈ (𝓡∂ 3).boundary M := fun q => by
    rw [hιr, ← mem_union, ModelWithCorners.interior_union_boundary_eq_univ]
    trivial
  have hfs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f := fun q => by
    rcases hcov q with ⟨x, rfl⟩ | hq
    · exact (hh₂.1.contMDiffAt.comp (ι x) (hι x).localInverse_contMDiffAt).congr_of_eventuallyEq
        (Manifold.extend_eventuallyEq_comp_localInverse hιo.injective h₂ f₁ (hι x))
    · exact hgs.contMDiffAt.congr_of_eventuallyEq (hfVg q (hVb hq))
  have hfι' : f ∘ ι = h₂ := funext hfι
  have hextr : ∀ x, IsLocalExtr f (ι x) → h₂ x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
    have hc : Canon.IsCriticalPoint (𝓡 3) h₂ x := by
      rw [← hfι']
      exact (isCriticalPoint_comp_iff_of_isLocalDiffeomorph hι (hfs.mdifferentiableAt (by simp))).2
        (Canon.isCriticalPoint_of_isLocalExtr hfs (hint x) hx)
    rw [hval x ((hiff x).1 hc)]
    obtain ⟨h₁', h₂'⟩ := hf₀I _ (hint x)
    show 2 * f₀ (ι x) - 1 ∈ Ioo (-1 : ℝ) 1
    constructor <;> linarith
  have hfint : ∀ x, h₂ x ∈ Ioo (-1 : ℝ) 1 := fun x => by
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn ⟨ι x, mem_univ _⟩
        hfs.continuous.continuousOn
      have hle : ∀ q, f m ≤ f q := fun q => hm (mem_univ q)
      obtain ⟨y, hy, hy'⟩ : ∃ y, IsLocalExtr f (ι y) ∧ f (ι y) ≤ -1 := by
        rcases hcov m with ⟨y, rfl⟩ | hb
        · exact ⟨y, Or.inl (Eventually.of_forall hle), (hle (ι x)).trans (hfι x ▸ h)⟩
        · have hm1 : -1 ≤ f m := hfb m hb ▸ (hgI m).1
          exact ⟨x, Or.inl (Eventually.of_forall fun q =>
            ((hfι x ▸ h).trans hm1).trans (hle q)), hfι x ▸ h⟩
      exact absurd (hextr y hy).1 (not_lt.2 (hfι y ▸ hy'))
    · obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨ι x, mem_univ _⟩
        hfs.continuous.continuousOn
      have hle : ∀ q, f q ≤ f m := fun q => hm (mem_univ q)
      obtain ⟨y, hy, hy'⟩ : ∃ y, IsLocalExtr f (ι y) ∧ 1 ≤ f (ι y) := by
        rcases hcov m with ⟨y, rfl⟩ | hb
        · exact ⟨y, Or.inr (Eventually.of_forall hle), (hfι x ▸ h).trans (hle (ι x))⟩
        · have hm1 : f m ≤ 1 := hfb m hb ▸ (hgI m).2
          exact ⟨x, Or.inr (Eventually.of_forall fun q =>
            (hle q).trans (hm1.trans (hfι x ▸ h))), hfι x ▸ h⟩
      exact absurd (hextr y hy).2 (not_lt.2 (hfι y ▸ hy'))
  -- the field on the interior
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology X := hιo.toIsEmbedding.secondCountableTopology
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  have : SigmaCompactSpace X := sigmaCompactSpace_of_locallyCompact_secondCountable
  let P : ∀ x : X, TangentSpace (𝓡 3) x := VectorField.mpullback (𝓡 3) (𝓡∂ 3) ι w₀
  have hinv : ∀ x, (mfderiv (𝓡 3) (𝓡∂ 3) ι x).IsInvertible := fun x =>
    ⟨(hι x).mfderivToContinuousLinearEquiv (by simp),
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hι x) (by simp)⟩
  have hPs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, P x⟩ : TangentBundle (𝓡 3) X) :=
    ContMDiff.mpullback_vectorField (m := ∞) hw₀s hι.contMDiff hinv (by simp)
  have hPd : ∀ x, mfderiv (𝓡 3) (𝓡∂ 3) ι x (P x) = w₀ (ι x) := fun x =>
    (hinv x).self_apply_inverse (w₀ (ι x))
  let T : (x : X) → Set (TangentSpace (𝓡 3) x) := fun x =>
    if ι x ∈ closure V' then {P x} else univ
  have hTc : ∀ x, Convex ℝ (T x) := fun x => by
    simp only [T]
    split_ifs
    exacts [convex_singleton _, convex_univ]
  obtain ⟨Y, ⟨hYs, hYpos, hYchart⟩, hYT⟩ := Canon.exists_isGradientLike_mem_of_finite hh₂
    (hfin.subset fun x hx => (hiff x).1 hx) T hTc
    (fun p hp => by
      obtain ⟨i, φ, hφ⟩ := hchart p ((hiff p).1 hp) (hnocrit p ((hiff p).1 hp))
      refine ⟨i, φ.restr (ι ⁻¹' closure V')ᶜ, hφ.restr
        (isClosed_closure.preimage hιo.continuous).isOpen_compl
        (fun h => hnocrit p ((hiff p).1 hp) (hVC (hV'V h))) (fun _ _ => rfl),
        fun x hx v _ => ?_⟩
      rw [φ.restr_source' _ (isClosed_closure.preimage hιo.continuous).isOpen_compl] at hx
      simp only [T, if_neg (show ι x ∉ closure V' from hx.2)]
      trivial)
    (fun x₀ hx₀ => by
      by_cases hx : ι x₀ ∈ V
      · refine ⟨ι ⁻¹' V, (hVo.preimage hιo.continuous).mem_nhds hx, P, hPs.contMDiffOn,
          fun y hy => ⟨?_, ?_⟩⟩
        · have hne : ι y ∉ γ.edges := fun he => by
            have hb : ι y ∈ (𝓡∂ 3).boundary M := by
              obtain ⟨i, z, h | h⟩ := he <;> exact h ▸ γ.collar_subset i (mem_range_self _)
            exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint y) hb
          refine lt_of_lt_of_eq (hUpos (ι y) (hVU (subset_closure hy)) hne) ?_
          rw [← hPd, ← (hfVg _ hy).mfderiv_eq]
          exact (mfderiv_comp_apply y (hfs.mdifferentiableAt (by simp)) (hιd y) (P y)).symm.trans
            (by rw [hfι']; rfl)
        · simp only [T]
          split_ifs <;> trivial
      · obtain ⟨W, hW, Z, hZs, hZ⟩ := Canon.exists_local_field_pos hh₂.1 hx₀
        have hO : IsOpen (ι ⁻¹' closure V')ᶜ :=
          (isClosed_closure.preimage hιo.continuous).isOpen_compl
        refine ⟨W ∩ (ι ⁻¹' closure V')ᶜ, inter_mem hW (hO.mem_nhds fun h => hx (hV'V h)), Z,
          hZs.mono inter_subset_left, fun y hy => ⟨hZ y hy.1, ?_⟩⟩
        simp only [T, if_neg (show ι y ∉ closure V' from hy.2)]
        trivial)
  -- the field on the manifold
  let w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    if q ∈ range ι then Manifold.pushFieldZero ι (show ∀ x : X, TangentSpace (𝓡 3) x from Y) q
    else w₀ q
  have hwι : ∀ x, w (ι x) = mfderiv (𝓡 3) (𝓡∂ 3) ι x (Y x) := fun x => by
    simp only [w, if_pos (mem_range_self x)]
    exact hιo.injective.extend_apply _ _ x
  have hwV : ∀ q ∈ closure V', w q = w₀ q := fun q hq => by
    by_cases h : q ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      have hx := hYT x
      simp only [T, if_pos hq] at hx
      rw [hwι, hx]
      exact hPd x
    · simp only [w, if_neg h]
  have hws : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) := fun q => by
    rcases hcov q with ⟨x, rfl⟩ | hq
    · refine (contMDiffAt_pushFieldZero hι hιo.injective hYs x).congr_of_eventuallyEq ?_
      filter_upwards [hιo.isOpen_range.mem_nhds (mem_range_self x)] with r hr
      simp only [w, if_pos hr]
    · refine hw₀s.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hV'o.mem_nhds (hV'b hq)] with r hr
      rw [hwV r (subset_closure hr)]
  have hwb : ∀ q ∈ (𝓡∂ 3).boundary M, w q ≠ 0 := fun q hq => by
    rw [hwV q (subset_closure (hV'b hq))]
    exact (hU q (hUb hq)).1
  have hcrit : ∀ x, w (ι x) = 0 → Canon.IsCriticalPoint (𝓡 3) h₂ x := fun x hx => by
    by_contra hc
    have := hYpos x hc
    have hY0 : (Y x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      refine ((hι x).mfderivToContinuousLinearEquiv (by simp)).injective
        (((hwι x).symm.trans hx).trans (map_zero _).symm)
    rw [hY0, map_zero] at this
    exact lt_irrefl _ this
  have hZw : ∀ q ∈ Z, w q ≠ 0 := fun q hq hw0 => by
    rcases hcov q with ⟨x, rfl⟩ | hb
    · exact hnocrit x ((hiff x).1 (hcrit x hw0)) (Or.inr hq)
    · exact hwb q hb hw0
  have hsign : g ⁻¹' {0} ⊆ Z → ∀ x, Canon.IsCriticalPoint (𝓡 3) h₂ x →
      0 < f (ι x) * g (ι x) := fun h0 x hx => by
    have hx₁ := (hiff x).1 hx
    rw [hfι, hval x hx₁]
    exact (hf₀O (ι x) (hnocrit x hx₁)).2 h0
  -- on each side the extreme value is at the zero level or at a critical point
  have hpos : ∀ (e : ℝ), (e = 1 ∨ e = -1) → g ⁻¹' {0} ⊆ Z → ∀ q, 0 < e * g q → 0 < e * f q := by
    intro e he h0 q hq
    by_contra hle
    obtain ⟨m, hm, hmin⟩ := (isClosed_le continuous_const
      (continuous_const.mul hgs.continuous)).isCompact.exists_isMinOn
      ⟨q, show (0 : ℝ) ≤ e * g q from hq.le⟩
      (continuous_const.mul hfs.continuous (f := fun _ : M => e)).continuousOn
    have hm0 : e * f m ≤ 0 := (hmin (show (0 : ℝ) ≤ e * g q from hq.le)).trans (not_lt.1 hle)
    obtain ⟨p, hp, hpmin, hp0⟩ : ∃ p, 0 < e * g p ∧
        (∀ r, 0 ≤ e * g r → e * f p ≤ e * f r) ∧ e * f p ≤ 0 := by
      rcases (show (0 : ℝ) ≤ e * g m from hm).lt_or_eq with hlt | heq
      · exact ⟨m, hlt, fun r hr => hmin hr, hm0⟩
      · have hgm : g m = 0 := by rcases he with rfl | rfl <;> linarith
        have hfm : f m = 0 := by
          rw [hfV m (Or.inr (h0 hgm)), (hf₁C m (Or.inr (h0 hgm))).self_of_nhds, hgm]
        refine ⟨q, hq, fun r hr => (not_lt.1 hle).trans ?_, not_lt.1 hle⟩
        have : e * f m ≤ e * f r := hmin hr
        rwa [hfm, mul_zero] at this
    rcases hcov p with ⟨x, rfl⟩ | hb
    · have hev : ∀ᶠ r in 𝓝 (ι x), e * f (ι x) ≤ e * f r :=
        ((isOpen_lt continuous_const (continuous_const.mul hgs.continuous)).eventually_mem
          (show (0 : ℝ) < e * g (ι x) from hp)).mono fun r hr => hpmin r hr.le
      have hext : IsLocalExtr f (ι x) := by
        rcases he with rfl | rfl
        · exact Or.inl (hev.mono fun r hr => by simpa using hr)
        · exact Or.inr (hev.mono fun r hr => by linarith)
      have hc : Canon.IsCriticalPoint (𝓡 3) h₂ x := by
        rw [← hfι']
        exact (isCriticalPoint_comp_iff_of_isLocalDiffeomorph hι
          (hfs.mdifferentiableAt (by simp))).2
          (Canon.isCriticalPoint_of_isLocalExtr hfs (hint x) hext)
      have := hsign h0 x hc
      rcases he with rfl | rfl <;> nlinarith
    · rw [hfb p hb] at hp0
      linarith
  have hsides : g ⁻¹' {0} ⊆ Z → ∀ q, (f q < 0 ↔ g q < 0) ∧ (0 < f q ↔ 0 < g q) := fun h0 q => by
    rcases lt_trichotomy (g q) 0 with hq | hq | hq
    · have := hpos (-1) (Or.inr rfl) h0 q (by linarith)
      exact ⟨iff_of_true (by linarith) hq, iff_of_false (by linarith) hq.not_gt⟩
    · have : f q = 0 := by
        rw [hfV q (Or.inr (h0 hq)), (hf₁C q (Or.inr (h0 hq))).self_of_nhds, hq]
      simp [this, hq]
    · have := hpos 1 (Or.inl rfl) h0 q (by linarith)
      exact ⟨iff_of_false (by linarith) hq.not_gt, iff_of_true (by linarith) hq⟩
  refine ⟨f, w, hfs, hws, ⟨fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, fun q => ?_,
    fun q hq => ?_, fun q => ?_, ?_, fun q hq => ?_, fun q hq hw0 => ?_, hfb, hZw, hsides⟩
  · rw [hfb q (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq))))]
    exact hgval.1 q hq
  · rw [hfb q (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq))))]
    exact hgval.2.1 q hq
  · rw [hfb (γ.suture i z) (γ.collar_subset i (mem_range_self _))]
    exact hgval.2.2 i z
  · rcases hcov q with ⟨x, rfl⟩ | hq
    · exact hfι x ▸ Ioo_subset_Icc_self (hfint x)
    · exact hfb q hq ▸ hgI q
  · obtain ⟨x, rfl⟩ : q ∈ range ι := hιr ▸ hq
    exact hfι x ▸ hfint x
  · by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · rw [hwV q (subset_closure (hV'b hq))]
      exact hbv₀ q
    · refine ⟨fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h.1)))) hq,
        fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h.1)))) hq,
        fun i z t _ h => absurd (h ▸ γ.collar_subset i (mem_range_self (z, t))) hq⟩
  · refine ((hfin.subset fun x hx => (hiff x).1 hx).image ι).subset fun q hq => ?_
    rcases hcov q with ⟨x, rfl⟩ | hb
    · exact ⟨x, hcrit x hq, rfl⟩
    · exact absurd hq (hwb q hb)
  · obtain ⟨x, rfl⟩ : q ∈ range ι := (hcov q).resolve_right fun hb => hwb q hb hq
    obtain ⟨i, φ, ⟨hφ, hxφ, hφ0, hφf⟩, hφY⟩ := hYchart x (hcrit x hq)
    have : Nonempty X := ⟨x⟩
    let e' := (hιo.toOpenPartialHomeomorph ι).symm.trans φ
    have hsymm : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ (hιo.toOpenPartialHomeomorph ι).symm (range ι) := by
      rintro _ ⟨y, rfl⟩
      refine ((hι y).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(hι y).localInverse.open_source.mem_nhds
        (hι y).localInverse_mem_source] with r hr
      conv_lhs => rw [← (hι y).localInverse_right_inv hr]
      exact hιo.toOpenPartialHomeomorph_left_inv ι
    obtain ⟨e, he, b, hqe, hee', heb⟩ := exists_halfSpaceChart (e' := e') (p := ι x)
      ((contMDiffOn_of_mem_maximalAtlas hφ).comp (hsymm.mono fun r hr => by
        simpa [e'] using hr.1) fun r hr => hr.2)
      (hι.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono
        fun r hr => hr.1))
      (by simpa [e', hιo.toOpenPartialHomeomorph_left_inv] using hxφ)
    have hes : ∀ r ∈ e.source, ∃ y ∈ φ.source, ι y = r ∧ (e r).1 = φ y + b := fun r hr => by
      obtain ⟨hr₁, hr₂⟩ := hee' hr
      obtain ⟨y, rfl⟩ : r ∈ range ι := by simpa [e'] using hr₁
      refine ⟨y, by simpa [hιo.toOpenPartialHomeomorph_left_inv] using hr₂, rfl, ?_⟩
      rw [heb _ hr]
      simp [e', hιo.toOpenPartialHomeomorph_left_inv]
    have hec : (e (ι x)).1 = b := by
      obtain ⟨y, -, hy, hye⟩ := hes _ hqe
      rw [hye, hιo.injective hy, hφ0, zero_add]
    refine ⟨min i 3, min_le_right i 3, hint x, e, he, hqe, fun r hr => ?_, fun r hr => ?_,
      fun r hr => ?_⟩
    · obtain ⟨y, -, rfl, -⟩ := hes r hr
      exact hint y
    · obtain ⟨y, hy, rfl, hye⟩ := hes r hr
      rw [hfι, hfι, hφf y hy]
      simp [hye, hec, Canon.morseSign]
    · obtain ⟨y, hy, rfl, hye⟩ := hes r hr
      have hev : (fun r => (e r).1) ∘ ι =ᶠ[𝓝 y] fun z => φ z + b := by
        filter_upwards [(e.open_source.preimage hιo.continuous).mem_nhds hr] with z hz
        obtain ⟨z', -, hz', hze⟩ := hes _ hz
        rw [comp_apply, hze, hιo.injective hz']
      have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun r => (e r).1) (ι y) :=
        (((𝓡∂ 3).contMDiff (n := ∞)).mdifferentiableAt (by simp)).comp (ι y)
          ((contMDiffAt_of_mem_maximalAtlas he hr).mdifferentiableAt (by simp))
      have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) φ y :=
        (contMDiffAt_of_mem_maximalAtlas hφ hy).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply y hd (hιd y) (Y y)
      rw [hev.mfderiv_eq, ← hwι y] at hc
      refine hc.symm.trans ?_
      have hadd : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z => φ z + b) y =
          mfderiv (𝓡 3) (𝓡 3) φ y := by
        refine (mfderiv_comp (g := fun v : EuclideanSpace ℝ (Fin 3) => v + b) y
          ((differentiableAt_id.add_const b).mdifferentiableAt) hφd).trans ?_
        rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
        exact ContinuousLinearMap.id_comp _
      rw [hadd]
      refine PiLp.ext fun l => (hφY y hy l).trans ?_
      simp [hye, hec, Canon.morseSign]
  · rcases hcov q with ⟨x, rfl⟩ | hb
    · rw [hwι]
      refine lt_of_lt_of_eq (hYpos x fun hc => hw0 ?_) ?_
      · obtain ⟨i, φ, ⟨hφ, hxφ, hφ0, -⟩, hφY⟩ := hYchart x hc
        have hY0 : Canon.differential (𝓡 3) (𝓡 3) φ x (Y x) = 0 :=
          PiLp.ext fun l => (hφY x hxφ l).trans (by simp [hφ0])
        have hbij : Injective (Canon.differential (𝓡 3) (𝓡 3) φ x) :=
          (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
            ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
              (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩ hxφ).1
        rw [hwι]
        exact (congrArg _ (hbij (hY0.trans (map_zero _).symm))).trans (map_zero _)
      · exact (mfderiv_comp_apply x (hfs.mdifferentiableAt (by simp)) (hιd x) (Y x)).symm.trans
          (by rw [hfι']; rfl) |>.symm
    · rw [hwV q (subset_closure (hV'b hb)), (hfVg q (hVb hb)).mfderiv_eq]
      exact hUpos q (hUb hb) hq

/-- A sutured manifold without tori has a smooth height and field with the boundary behaviour of a
balanced diagram, such that the field has finitely many zeros, all in Morse form, and increases
the height away from them and from the edges of the annuli. -/
theorem exists_morseHeight (hT : γ.tori = ∅) :
    ∃ (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f q = -1) ∧ (∀ q ∈ γ.rPlus, f q = 1) ∧ ∀ i z, f (γ.suture i z) = 0) ∧
      (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ q, γ.IsBoundaryVector q (w q)) ∧
      {q | w q = 0}.Finite ∧
      (∀ q, w q = 0 → ∃ k ≤ 3, HasMorseZero w f q k) ∧
      IncreasesAlong w f γ.edges := by
  obtain ⟨g, w₀, U, hUo, hUb, hgs, hw₀s, hgval, hgI, hgint, hbv₀, hU, hUpos⟩ :=
    γ.exists_boundaryHeight hT
  obtain ⟨f, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ :=
    γ.exists_morseHeight_of_height hUo hUb hgs hw₀s hgval hgI hgint hbv₀ hU hUpos
      isClosed_empty (by simp)
  exact ⟨f, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

end SuturedManifold

end Sutured
