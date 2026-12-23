import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

namespace Matching

variable {n}

theorem hp_zero : hp 0 = 0 := by
  apply EuclideanHalfSpace.ext
  show EuclideanSpace.single 0 |(0:ℝ)| = 0
  simp

theorem hp_coord (t : ℝ) : (hp t).1 0 = |t| := by simp [hp]

theorem hp_of_coord (q : EuclideanHalfSpace 1) : hp (q.1 0) = q := by
  apply EuclideanHalfSpace.ext
  ext i
  fin_cases i
  simp [hp, abs_of_nonneg q.2]

theorem continuous_hp : Continuous hp :=
  have h : Continuous fun t : ℝ => (Pi.single (0 : Fin 1) |t| : Fin 1 → ℝ) :=
    continuous_pi fun j => by fin_cases j; simpa using continuous_abs
  ((PiLp.continuous_toLp 2 _).comp h).subtype_mk _

/-- near the end, both collars stay inside `c.target` and inside a given neighbourhood `O` -/
theorem exists_tube {Y : ClosedOrientedManifold.{u} n} {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ℍ n) W] {ι : Y → W}
    {c c' : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) (hc' : IsCollar n ι c') {O : Set W} (hO : IsOpen O)
    (hιO : range ι ⊆ O) :
    ∃ δ > (0 : ℝ), ∀ y t, |t| ≤ δ → c' (y, hp t) ∈ c.target ∧ c' (y, hp t) ∈ O ∧
      c (y, hp t) ∈ O := by
  have cc : Continuous c := continuousOn_univ.1 (hc.1 ▸ c.contMDiffOn.continuousOn)
  have cc' : Continuous c' := continuousOn_univ.1 (hc'.1 ▸ c'.contMDiffOn.continuousOn)
  set S : Set (Y × EuclideanHalfSpace 1) := c' ⁻¹' (c.target ∩ O) ∩ c ⁻¹' O with hS
  have hSo : IsOpen S := ((c.open_target.inter hO).preimage cc').inter (hO.preimage cc)
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Y), (y, hp t) ∈ S := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have hcont : Continuous fun z : ℝ × Y => (z.2, hp z.1) := by
      have := continuous_hp
      fun_prop
    refine hcont.continuousAt.preimage_mem_nhds (hSo.mem_nhds ?_)
    simp only [hp_zero, hS, mem_inter_iff, mem_preimage]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hc'.2 y, ← hc.2 y]; exact c.toPartialEquiv.map_source (by rw [hc.1]; trivial)
    · rw [hc'.2 y]; exact hιO (mem_range_self y)
    · rw [hc.2 y]; exact hιO (mem_range_self y)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨r / 2, by positivity, fun y t ht => ?_⟩
  have := hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) y trivial
  exact ⟨this.1.1, this.1.2, this.2⟩

section Extend

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P M : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace M] [ChartedSpace H M]

open scoped Classical in
/-- `c ∘ Φ ∘ c⁻¹` on `c.target`, the identity elsewhere -/
def extend (c : PartialDiffeomorph I I P M ∞) (Φ : P → P) (x : M) : M :=
  if x ∈ c.target then c (Φ (c.toPartialEquiv.symm x)) else x

theorem extend_of_mem (c : PartialDiffeomorph I I P M ∞) (Φ : P → P) {x : M}
    (hx : x ∈ c.target) : extend c Φ x = c (Φ (c.toPartialEquiv.symm x)) := if_pos hx

theorem extend_of_not_mem (c : PartialDiffeomorph I I P M ∞) (Φ : P → P) {x : M}
    (hx : x ∉ c.target) : extend c Φ x = x := if_neg hx

theorem extend_apply (c : PartialDiffeomorph I I P M ∞) (hc : c.source = univ) (Φ : P → P)
    (p : P) : extend c Φ (c p) = c (Φ p) := by
  have hp : p ∈ c.source := hc ▸ trivial
  rw [extend_of_mem c Φ (c.toPartialEquiv.map_source hp), c.toPartialEquiv.left_inv hp]

theorem extend_eq_self (c : PartialDiffeomorph I I P M ∞) {Φ : P → P} {K : Set P}
    (hΦ : ∀ p ∉ K, Φ p = p) {x : M} (hx : x ∉ c '' K) : extend c Φ x = x := by
  by_cases h : x ∈ c.target
  · rw [extend_of_mem c Φ h, hΦ _ (fun hK => hx ⟨_, hK, c.toPartialEquiv.right_inv h⟩),
      c.toPartialEquiv.right_inv h]
  · exact extend_of_not_mem c Φ h

theorem contMDiff_extend [IsManifold I ∞ P] [IsManifold I ∞ M] [T2Space M]
    (c : PartialDiffeomorph I I P M ∞) (hc : c.source = univ)
    {Φ : P → P} (hΦs : ContMDiff I I ∞ Φ) {K : Set P} (hK : IsCompact K)
    (hΦ : ∀ p ∉ K, Φ p = p) : ContMDiff I I ∞ (extend c Φ) := by
  have cc : Continuous c := continuousOn_univ.1 (hc ▸ c.contMDiffOn.continuousOn)
  have hcK : IsClosed (c '' K) := (hK.image cc).isClosed
  intro x
  by_cases hx : x ∈ c '' K
  · have hxt : x ∈ c.target := by
      obtain ⟨p, -, rfl⟩ := hx; exact c.toPartialEquiv.map_source (hc ▸ trivial)
    have h1 : ContMDiffOn I I ∞ (fun x => c (Φ (c.toPartialEquiv.symm x))) c.target := by
      have h2 : ContMDiffOn I I ∞ c univ := hc ▸ c.contMDiffOn
      exact h2.comp (hΦs.comp_contMDiffOn c.contMDiffOn_invFun) (fun _ _ => trivial)
    refine (h1.contMDiffAt (c.open_target.mem_nhds hxt)).congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hxt] with z hz using extend_of_mem c Φ hz
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcK.isOpen_compl.mem_nhds hx] with z hz using extend_eq_self c hΦ hz

theorem extend_comp (c : PartialDiffeomorph I I P M ∞) (hc : c.source = univ) (Φ Ψ : P → P)
    (x : M) : extend c Ψ (extend c Φ x) = extend c (Ψ ∘ Φ) x := by
  by_cases h : x ∈ c.target
  · rw [extend_of_mem c Φ h, extend_apply c hc, extend_of_mem c _ h]; rfl
  · rw [extend_of_not_mem c Φ h, extend_of_not_mem c Ψ h, extend_of_not_mem c _ h]

theorem extend_id (c : PartialDiffeomorph I I P M ∞) (x : M) : extend c id x = x := by
  by_cases h : x ∈ c.target
  · rw [extend_of_mem c _ h]; exact c.toPartialEquiv.right_inv h
  · exact extend_of_not_mem c _ h

/-- a diffeomorphism of `P` which is the identity off a compact set, transported by `c` -/
def extendDiffeo [IsManifold I ∞ P] [IsManifold I ∞ M] [T2Space M]
    (c : PartialDiffeomorph I I P M ∞) (hc : c.source = univ)
    (Φ : P ≃ₘ^∞⟮I, I⟯ P) {K : Set P} (hK : IsCompact K) (hΦ : ∀ p ∉ K, Φ p = p) :
    M ≃ₘ^∞⟮I, I⟯ M where
  toFun := extend c Φ
  invFun := extend c Φ.symm
  left_inv x := by
    rw [extend_comp c hc]
    have : (Φ.symm ∘ Φ : P → P) = id := funext fun p => Φ.symm_apply_apply p
    rw [this, extend_id]
  right_inv x := by
    rw [extend_comp c hc]
    have : (Φ ∘ Φ.symm : P → P) = id := funext fun p => Φ.apply_symm_apply p
    rw [this, extend_id]
  contMDiff_toFun := contMDiff_extend c hc Φ.contMDiff hK hΦ
  contMDiff_invFun := contMDiff_extend c hc Φ.symm.contMDiff hK fun p hp => by
    conv_lhs => rw [← hΦ p hp]
    exact Φ.symm_apply_apply p

theorem extendDiffeo_apply [IsManifold I ∞ P] [IsManifold I ∞ M] [T2Space M]
    (c : PartialDiffeomorph I I P M ∞) (hc : c.source = univ)
    (Φ : P ≃ₘ^∞⟮I, I⟯ P) {K : Set P} (hK : IsCompact K) (hΦ : ∀ p ∉ K, Φ p = p) (p : P) :
    extendDiffeo c hc Φ hK hΦ (c p) = c (Φ p) := extend_apply c hc Φ p

/-- the restriction of a partial diffeomorphism to `F.source ∩ s`, `s` open -/
def restrOpen (F : PartialDiffeomorph I I P M ∞) (s : Set P) (hs : IsOpen s) :
    PartialDiffeomorph I I P M ∞ where
  toPartialEquiv := F.toPartialEquiv.restr s
  open_source := (F.toOpenPartialHomeomorph.restrOpen s hs).open_source
  open_target := (F.toOpenPartialHomeomorph.restrOpen s hs).open_target
  contMDiffOn_toFun := F.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := F.contMDiffOn_invFun.mono inter_subset_left

theorem restrOpen_source (F : PartialDiffeomorph I I P M ∞) (s : Set P) (hs : IsOpen s) :
    (restrOpen F s hs).source = F.source ∩ s := rfl

theorem restrOpen_apply (F : PartialDiffeomorph I I P M ∞) (s : Set P) (hs : IsOpen s) (p : P) :
    restrOpen F s hs p = F p := rfl

end Extend

section Orient

/-- a family of bases of a fixed space, continuous at a point, keeps its orientation nearby -/
theorem eventually_orientation_eq {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ} (B : X → Module.Basis (Fin m) ℝ F)
    {x₀ : X} (h : ∀ i, ContinuousAt (fun z => B z i) x₀) :
    ∀ᶠ z in 𝓝 x₀, (B z).orientation = (B x₀).orientation := by
  have hc : ContinuousAt (fun z => (B x₀).det (B z)) x₀ := by
    simp only [Module.Basis.det_apply]
    have hd : Continuous fun M : Matrix (Fin m) (Fin m) ℝ => M.det := continuous_id.matrix_det
    refine hd.continuousAt.comp (f := fun z => (B x₀).toMatrix (B z)) (continuousAt_pi.2 fun i =>
      continuousAt_pi.2 fun j => ?_)
    simp only [Module.Basis.toMatrix_apply]
    exact (LinearMap.continuous_of_finiteDimensional ((B x₀).coord i)).continuousAt.comp (h j)
  have h1 : (B x₀).det (B x₀) = 1 := (B x₀).det_self
  filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < (B x₀).det (B x₀) by
    rw [h1]; exact one_pos))] with z hz
  exact ((B x₀).orientation_eq_iff_det_pos (B z)).2 hz |>.symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {m : ℕ}

/-- `f` carries `o` to `o'` at the point `x` -/
def PresAt (o : TangentOrientation I M m) (o' : TangentOrientation I N m) (f : M → N) (x : M) :
    Prop :=
  ∀ (e : Module.Basis (Fin m) ℝ (TangentSpace I x))
    (e' : Module.Basis (Fin m) ℝ (TangentSpace I (f x))),
    (∀ j, e' j = mfderiv I I f x (e j)) →
      (e.orientation = o.toFun x ↔ e'.orientation = o'.toFun (f x))

theorem isPreservedBy_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N) : o.IsPreservedBy o' f ↔ ∀ x, PresAt o o' f x := Iff.rfl

theorem presAt_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m) (f : M → N)
    (x : M) (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x))
    (hL : ∀ v, L v = mfderiv I I f x v) :
    PresAt o o' f x ↔ Orientation.map (Fin m) L (o.toFun x) = o'.toFun (f x) := by
  constructor
  · intro H
    obtain ⟨U, hU, v, -, s, h⟩ := o.exists_frame x
    obtain ⟨b, -, -⟩ := h x (mem_of_mem_nhds hU)
    have key := H b (b.map L) (fun i => by simp [hL])
    rw [Module.Basis.orientation_map] at key
    rcases b.orientation_eq_or_eq_neg (o.toFun x) with h1 | h1
    · rw [h1]; exact (key.1 h1.symm)
    · rcases (b.map L).orientation_eq_or_eq_neg (o'.toFun (f x)) with h2 | h2
      · rw [Module.Basis.orientation_map] at h2
        exact absurd (h1.trans (congrArg Neg.neg (key.2 h2.symm))).symm
          (fun h => Module.Ray.ne_neg_self _ h.symm)
      · rw [h2, h1, Orientation.map_neg, Module.Basis.orientation_map]
  · intro H b b' hb
    have hb' : b' = b.map L := by
      ext i; simp [hb, hL]
    rw [hb', Module.Basis.orientation_map, ← H]
    exact (Orientation.map (Fin m) L).injective.eq_iff.symm

/-- the determinant of a family of vectors, continuous at a point, is continuous there -/
theorem continuousAt_det {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : Module.Basis (Fin m) ℝ F) (u : X → Fin m → F)
    {x₀ : X} (h : ∀ i, ContinuousAt (fun z => u z i) x₀) :
    ContinuousAt (fun z => B.det (u z)) x₀ := by
  have := Module.Finite.of_basis B
  simp only [Module.Basis.det_apply]
  have hd : Continuous fun M : Matrix (Fin m) (Fin m) ℝ => M.det := continuous_id.matrix_det
  refine hd.continuousAt.comp (f := fun z => B.toMatrix (u z)) (continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => ?_)
  simp only [Module.Basis.toMatrix_apply]
  exact (LinearMap.continuous_of_finiteDimensional (B.coord i)).continuousAt.comp (h j)

theorem eventually_pos_iff {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x₀ : X}
    (hg : ContinuousAt g x₀) (h0 : g x₀ ≠ 0) : ∀ᶠ z in 𝓝 x₀, (0 < g z ↔ 0 < g x₀) := by
  rcases h0.lt_or_gt with h | h
  · filter_upwards [hg.eventually (gt_mem_nhds h)] with z hz
    exact ⟨fun h' => absurd hz (not_lt.2 h'.le), fun h' => absurd h (not_lt.2 h'.le)⟩
  · filter_upwards [hg.eventually (lt_mem_nhds h)] with z hz
    exact ⟨fun _ => h, fun _ => hz⟩

theorem orientation_eq_iff_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) (ω₁ ω₂ r : Orientation ℝ V (Fin m)) :
    ω₁ = ω₂ ↔ (ω₁ = r ↔ ω₂ = r) := by
  have hn : ∀ x : Orientation ℝ V (Fin m), x ≠ -x := Module.Ray.ne_neg_self
  rcases b.orientation_eq_or_eq_neg ω₁ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg ω₂ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg r with rfl | rfl <;>
  simp [hn, (hn _).symm]

theorem iff_aux (p q : Prop) : p ↔ ((p ↔ q) ↔ q) := by tauto

/-- whether a diffeomorphism preserves orientations at a point is locally constant -/
theorem eventually_presAt_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (φ : M ≃ₘ^∞⟮I, I⟯ N) (x₀ : M) :
    ∀ᶠ z in 𝓝 x₀, (PresAt o o' φ z ↔ PresAt o o' φ x₀) := by
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  obtain ⟨U', hU', v', hv', s', h'⟩ := o'.exists_frame (φ x₀)
  set e' := trivializationAt E (TangentSpace I) (φ x₀) with he'
  have hbase : φ x₀ ∈ e'.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (φ x₀)
  let u : M → Fin m → E := fun z i => (e' (tangentMap I I φ (v i z))).2
  let u' : M → Fin m → E := fun z i => (e' (v' i (φ z))).2
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨b₀, -, -⟩ := h x₀ (mem_of_mem_nhds hU)
  let B0 : Module.Basis (Fin m) ℝ E := b₀
  have key : ∀ z, z ∈ U → φ z ∈ U' → φ z ∈ e'.baseSet →
      ∃ d d' : Module.Basis (Fin m) ℝ E, ⇑d = u z ∧ ⇑d' = u' z ∧
      (PresAt o o' φ z ↔ ((s = true ↔ 0 < B0.det (u z)) ↔ (s' = true ↔ 0 < B0.det (u' z)))) := by
    intro z hz hz' hzb
    obtain ⟨b, hbv, hbs⟩ := h z hz
    obtain ⟨b', hbv', hbs'⟩ := h' (φ z) hz'
    let L := (φ.mfderivToContinuousLinearEquiv hn z).toLinearEquiv
    let T := (e'.continuousLinearEquivAt ℝ (φ z) hzb).toLinearEquiv
    have hd : ⇑((b.map L).map T) = u z := by
      funext i
      simp only [Module.Basis.map_apply, u]
      obtain ⟨hp, hb⟩ := hbv i
      rw [hb]
      generalize v i z = p at hp ⊢
      obtain ⟨q, w⟩ := p
      cases hp
      rfl
    have hd' : ⇑(b'.map T) = u' z := by
      funext i
      simp only [Module.Basis.map_apply, u']
      obtain ⟨hp, hb⟩ := hbv' i
      rw [hb]
      generalize v' i (φ z) = p at hp ⊢
      obtain ⟨q, w⟩ := p
      cases hp
      rfl
    refine ⟨_, _, hd, hd', ?_⟩
    rw [presAt_iff o o' φ z L (fun _ => rfl), ← (Orientation.map (Fin m) T).injective.eq_iff,
      orientation_eq_iff_iff B0 _ _ B0.orientation]
    have e1 := orientation_eq_iff_iff B0 (Orientation.map (Fin m) T
      (Orientation.map (Fin m) L (o.toFun z))) ((b.map L).map T).orientation B0.orientation
    have e2 := orientation_eq_iff_iff B0 (Orientation.map (Fin m) T (o'.toFun (φ z)))
      (b'.map T).orientation B0.orientation
    have g1 : Orientation.map (Fin m) T (Orientation.map (Fin m) L (o.toFun z)) =
        ((b.map L).map T).orientation ↔ s = true := by
      rw [Module.Basis.orientation_map, Module.Basis.orientation_map,
        (Orientation.map (Fin m) T).injective.eq_iff,
        (Orientation.map (Fin m) L).injective.eq_iff, eq_comm, hbs]
    have g2 : Orientation.map (Fin m) T (o'.toFun (φ z)) = (b'.map T).orientation ↔ s' = true := by
      rw [Module.Basis.orientation_map, (Orientation.map (Fin m) T).injective.eq_iff, eq_comm,
        hbs']
    have f1 := B0.orientation_eq_iff_det_pos ((b.map L).map T)
    have f2 := B0.orientation_eq_iff_det_pos (b'.map T)
    rw [hd, eq_comm] at f1
    rw [hd', eq_comm] at f2
    have k1 : Orientation.map (Fin m) T (Orientation.map (Fin m) L (o.toFun z)) = B0.orientation
        ↔ (s = true ↔ 0 < B0.det (u z)) := by
      rw [← g1, ← f1, e1]; exact iff_aux _ _
    have k2 : Orientation.map (Fin m) T (o'.toFun (φ z)) = B0.orientation
        ↔ (s' = true ↔ 0 < B0.det (u' z)) := by
      rw [← g2, ← f2, e2]; exact iff_aux _ _
    rw [k1, k2]
  have hu : ∀ i, ContinuousAt (fun z => u z i) x₀ := fun i => by
    have h1 : ContinuousAt (v i) x₀ := (hv i).continuousAt hU
    have h2 := (φ.contMDiff.continuous_tangentMap (by simp)).continuousAt (x := v i x₀)
    have hp : (v i x₀).proj = x₀ := by
      obtain ⟨b, hbv, -⟩ := h x₀ (mem_of_mem_nhds hU); exact (hbv i).1
    have h3 : ContinuousAt e' (tangentMap I I φ (v i x₀)) :=
      e'.continuousAt (e'.mem_source.2 (by simp [tangentMap, hp, hbase]))
    exact (h3.comp_of_eq (h2.comp h1) rfl).snd
  have hu' : ∀ i, ContinuousAt (fun z => u' z i) x₀ := fun i => by
    have h1 : ContinuousAt (v' i) (φ x₀) := (hv' i).continuousAt hU'
    have hp : (v' i (φ x₀)).proj = φ x₀ := by
      obtain ⟨b, hbv, -⟩ := h' (φ x₀) (mem_of_mem_nhds hU'); exact (hbv i).1
    have h3 : ContinuousAt e' (v' i (φ x₀)) :=
      e'.continuousAt (e'.mem_source.2 (by rw [hp]; exact hbase))
    exact (h3.comp_of_eq (h1.comp φ.continuous.continuousAt) rfl).snd
  have hV : ∀ᶠ z in 𝓝 x₀, z ∈ U ∧ φ z ∈ U' ∧ φ z ∈ e'.baseSet :=
    (Filter.inter_mem hU (Filter.inter_mem (φ.continuous.continuousAt.preimage_mem_nhds hU')
      (φ.continuous.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hbase))))
  obtain ⟨d, d', hd, hd', hx₀⟩ := key x₀ (mem_of_mem_nhds hU) (mem_of_mem_nhds hU') hbase
  have g0 : B0.det (u x₀) ≠ 0 := hd ▸ (B0.isUnit_det d).ne_zero
  have g0' : B0.det (u' x₀) ≠ 0 := hd' ▸ (B0.isUnit_det d').ne_zero
  filter_upwards [hV, eventually_pos_iff (continuousAt_det B0 u hu) g0,
    eventually_pos_iff (continuousAt_det B0 u' hu') g0'] with z hz hg hg'
  obtain ⟨-, -, -, -, hz'⟩ := key z hz.1 hz.2.1 hz.2.2
  rw [hz', hx₀, hg, hg']

theorem presAt_of_eventuallyEq (o : TangentOrientation I M m) (φ : M → M) (x : M)
    (h : φ =ᶠ[𝓝 x] id) : PresAt o o φ x := by
  have hx : φ x = x := h.eq_of_nhds
  have hd : mfderiv I I φ x = mfderiv I I id x := h.mfderiv_eq
  rw [mfderiv_id] at hd
  rw [presAt_iff o o φ x (LinearEquiv.refl ℝ E) (fun v => by rw [hd]; rfl)]
  have : ∀ y, y = x → o.toFun x = o.toFun y := by rintro y rfl; rfl
  refine Eq.trans ?_ (this _ hx)
  exact congrFun (congrArg DFunLike.coe
    (Orientation.map_refl (R := ℝ) (M := E) (ι := Fin m))) _

/-- a diffeomorphism preserves orientations if every point lies in a preconnected set
containing a point where it does -/
theorem isPreservedBy_of_preconnected (o : TangentOrientation I M m) (φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hC : ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ ∃ z ∈ C, PresAt o o φ z) :
    o.IsPreservedBy o φ := by
  have hS : IsClopen {x | PresAt o o φ x} := by
    refine ⟨?_, ?_⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      filter_upwards [eventually_presAt_iff o o φ x] with z hz using fun h => hx (hz.1 h)
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      filter_upwards [eventually_presAt_iff o o φ x] with z hz using hz.2 hx
  intro x
  obtain ⟨C, hCc, hxC, z, hzC, hz⟩ := hC x
  exact hCc.subset_isClopen hS ⟨z, hzC, hz⟩ hxC

end Orient

/-- the transported diffeomorphism preserves any orientation when each fibre `{y} × [0, ∞)`
leaves the support -/
theorem isPreservedBy_extendDiffeo {Y : ClosedOrientedManifold.{u} n} {W : Type u}
    [TopologicalSpace W] [ChartedSpace (ℍ n) W] [IsManifold (𝓑 n) ∞ W] [T2Space W]
    (o : TangentOrientation (𝓑 n) W (n + 1))
    (c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞) (hc : c.source = univ)
    (Φ : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1))
    {K : Set (Y × EuclideanHalfSpace 1)} (hK : IsCompact K) (hΦ : ∀ p ∉ K, Φ p = p)
    (hR : ∀ y, ∃ t, (y, t) ∉ K) : o.IsPreservedBy o (extendDiffeo c hc Φ hK hΦ) := by
  have cc : Continuous c := continuousOn_univ.1 (hc ▸ c.contMDiffOn.continuousOn)
  have hcK : IsClosed (c '' K) := (hK.image cc).isClosed
  have hid : ∀ x ∉ c '' K, PresAt o o (extendDiffeo c hc Φ hK hΦ) x := fun x hx =>
    presAt_of_eventuallyEq o _ x (by
      filter_upwards [hcK.isOpen_compl.mem_nhds hx] with z hz using extend_eq_self c hΦ hz)
  refine isPreservedBy_of_preconnected o _ fun x => ?_
  by_cases hx : x ∈ c '' K
  · obtain ⟨⟨y, t⟩, -, rfl⟩ := hx
    obtain ⟨t', ht'⟩ := hR y
    refine ⟨c '' ({y} ×ˢ univ), (isPreconnected_singleton.prod isPreconnected_univ).image _
      cc.continuousOn, ⟨(y, t), ⟨rfl, trivial⟩, rfl⟩, c (y, t'), ⟨(y, t'), ⟨rfl, trivial⟩, rfl⟩,
      hid _ ?_⟩
    rintro ⟨p, hp, hpe⟩
    have := c.toPartialEquiv.injOn (hc ▸ trivial : p ∈ c.source)
      (hc ▸ trivial : (y, t') ∈ c.source) hpe
    exact ht' (this ▸ hp)
  · exact ⟨{x}, isPreconnected_singleton, rfl, x, rfl, hid x hx⟩

/-- the reparametrisation `σ` of Step 2: `σ t = t` near `0`, `σ t = 0` for `t ≥ a`, values in
`[0, a)` on `[0, ∞)` -/
theorem exists_cutoff {a : ℝ} (ha : 0 < a) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ t ≤ a / 2, σ t = t) ∧ (∀ t, a ≤ t → σ t = 0) ∧ ∀ t, 0 ≤ t → 0 ≤ σ t ∧ σ t < a := by
  refine ⟨fun t => t * Real.smoothTransition ((a - t) / (a / 2)), ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_id.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub contDiff_id).div_const _))
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    rw [le_div_iff₀ (by positivity)]; linarith
  · dsimp only
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · dsimp only
    refine ⟨mul_nonneg ht (Real.smoothTransition.nonneg _), ?_⟩
    rcases lt_or_ge t a with h | h
    · calc t * Real.smoothTransition ((a - t) / (a / 2)) ≤ t * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) ht
        _ < a := by linarith
    · rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
      · exact ha
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- the transition map `g = c⁻¹ ∘ c'` between two collars, a partial diffeomorphism of
`Y × [0, ∞)` defined on `c'⁻¹ (c.target)` and fixing the end `Y × {0}` -/
theorem transition_spec {Y : ClosedOrientedManifold.{u} n} {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ℍ n) W] {ι : Y → W}
    {c c' : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞}
    (hc : IsCollar n ι c) (hc' : IsCollar n ι c') :
    (c'.trans c.symm).source = c' ⁻¹' c.target ∧
    (∀ p ∈ c' ⁻¹' c.target, c'.trans c.symm p = c.toPartialEquiv.symm (c' p)) ∧
    ∀ y, c'.trans c.symm (y, 0) = (y, 0) := by
  refine ⟨?_, fun p _ => rfl, fun y => ?_⟩
  · change c'.source ∩ c' ⁻¹' c.target = _
    rw [hc'.1, univ_inter]
  · change c.toPartialEquiv.symm (c' (y, 0)) = (y, 0)
    rw [hc'.2 y, ← hc.2 y]
    exact c.toPartialEquiv.left_inv (by rw [hc.1]; trivial)

/-- the smooth steps of Step 1: `0` up to `a`, `1` from `b` on, monotone, values in `[0, 1]` -/
theorem exists_step {a b : ℝ} (hab : a < b) : ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧
    (∀ t ≤ a, B t = 0) ∧ (∀ t, b ≤ t → B t = 1) ∧ Monotone B ∧ ∀ t, 0 ≤ B t ∧ B t ≤ 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun t => Real.smoothTransition ((t - a) / (b - a)), ?_, fun t ht => ?_,
    fun t ht => ?_, fun s t hst => ?_, fun t => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩⟩
  · exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hba.le)
  · exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hba]; linarith)
  · exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hba.le)

/-- a self-map of the half-line given in coordinates by a smooth map of `ℝ¹` is smooth -/
theorem contMDiff_halfSpace {φ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hF : ContDiff ℝ ∞ F)
    (hφ : ∀ q, (φ q).1 = F q.1) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ := by
  have he : (fun q => (φ q).1) = F ∘ Subtype.val := funext hφ
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨?_, ?_⟩
  · have : Continuous φ := by
      rw [continuous_induced_rng]
      change Continuous fun q => (φ q).1
      rw [he]
      exact hF.continuous.comp continuous_subtype_val
    exact this.continuousAt
  · rw [extChartAt_self_eq]
    have : ((𝓡∂ 1 : _ → _) ∘ φ) = F ∘ (𝓡∂ 1 : _ → _) := by
      rw [modelWithCornersEuclideanHalfSpace_toFun]; exact he
    rw [this]
    exact (hF.contMDiff.comp (ModelWithCorners.contMDiff (𝓡∂ 1))).contMDiffAt

/-- `q ↦ hp (f q)` is smooth on the half-line when `f` is smooth and keeps `[0, ∞)` -/
theorem contMDiff_hp_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun q : EuclideanHalfSpace 1 => hp (f (q.1 0))) := by
  refine contMDiff_halfSpace (F := fun x => EuclideanSpace.single 0 (f (x 0))) ?_ fun q => ?_
  · refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    simpa [Function.comp_def] using hf.comp (contDiff_piLp_apply 2 (i := 0))
  · simp [hp, abs_of_nonneg (hf0 _ q.2)]

/-- the fibrewise diffeomorphism `(y, t) ↦ (y, f t)` of `Y × [0, ∞)` given by mutually inverse
smooth maps of `ℝ` keeping `[0, ∞)` -/
def fibreDiffeo (Y : ClosedOrientedManifold.{u} n) {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hf0' : ∀ t, 0 ≤ t → 0 ≤ f' t)
    (hl : ∀ t, 0 ≤ t → f' (f t) = t) (hr : ∀ t, 0 ≤ t → f (f' t) = t) :
    (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1) where
  toFun p := (p.1, hp (f (p.2.1 0)))
  invFun p := (p.1, hp (f' (p.2.1 0)))
  left_inv p := by
    obtain ⟨y, q⟩ := p
    simp only [hp_coord, abs_of_nonneg (hf0 _ q.2), hl _ q.2, hp_of_coord]
  right_inv p := by
    obtain ⟨y, q⟩ := p
    simp only [hp_coord, abs_of_nonneg (hf0' _ q.2), hr _ q.2, hp_of_coord]
  contMDiff_toFun := contMDiff_id.prodMap (contMDiff_hp_comp hf hf0)
  contMDiff_invFun := contMDiff_id.prodMap (contMDiff_hp_comp hf' hf0')

/-- Step 2: from a level-preserving `F (y, t) = (r_t y, t)`, the diffeomorphism
`(y, t) ↦ (r_{σ t} y, t)`, with inverse read from `F⁻¹` -/
def levelDiffeo (Y : ClosedOrientedManifold.{u} n)
    (F : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ t, 0 ≤ t → 0 ≤ σ t)
    (hs : ∀ y t, 0 ≤ t → (y, hp (σ t)) ∈ F.source ∧ (y, hp (σ t)) ∈ F.target)
    (hlev : ∀ p ∈ F.source, (F p).2 = p.2) :
    (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1) where
  toFun p := ((F (p.1, hp (σ (p.2.1 0)))).1, p.2)
  invFun p := ((F.toPartialEquiv.symm (p.1, hp (σ (p.2.1 0)))).1, p.2)
  left_inv p := by
    obtain ⟨y, q⟩ := p
    have h1 := (hs y _ q.2).1
    have h2 : F (y, hp (σ (q.1 0))) = ((F (y, hp (σ (q.1 0)))).1, hp (σ (q.1 0))) :=
      Prod.ext rfl (hlev _ h1)
    simp only
    rw [← h2, F.toPartialEquiv.left_inv h1]
  right_inv p := by
    obtain ⟨y, q⟩ := p
    have h1 := (hs y _ q.2).2
    have hl : (F.toPartialEquiv.symm (y, hp (σ (q.1 0)))).2 = hp (σ (q.1 0)) := by
      have := hlev _ (F.toPartialEquiv.map_target h1)
      rw [show F (F.toPartialEquiv.symm (y, hp (σ (q.1 0)))) = (y, hp (σ (q.1 0))) from
        F.toPartialEquiv.right_inv h1] at this
      exact this.symm
    have h2 : F.toPartialEquiv.symm (y, hp (σ (q.1 0))) =
        ((F.toPartialEquiv.symm (y, hp (σ (q.1 0)))).1, hp (σ (q.1 0))) := Prod.ext rfl hl
    simp only
    rw [← h2]
    rw [F.toPartialEquiv.right_inv h1]
  contMDiff_toFun := by
    have ha : ContMDiff (𝓑 n) (𝓑 n) ∞
        (fun p : Y × EuclideanHalfSpace 1 => (p.1, hp (σ (p.2.1 0)))) :=
      contMDiff_id.prodMap (contMDiff_hp_comp hσ hσ0)
    have := F.contMDiffOn.comp_contMDiff ha fun p => (hs p.1 _ p.2.2).1
    exact (contMDiff_fst.comp this).prodMk contMDiff_snd
  contMDiff_invFun := by
    have ha : ContMDiff (𝓑 n) (𝓑 n) ∞
        (fun p : Y × EuclideanHalfSpace 1 => (p.1, hp (σ (p.2.1 0)))) :=
      contMDiff_id.prodMap (contMDiff_hp_comp hσ hσ0)
    have := F.symm.contMDiffOn.comp_contMDiff ha fun p => (hs p.1 _ p.2.2).2
    exact (contMDiff_fst.comp this).prodMk contMDiff_snd

theorem levelDiffeo_apply (Y : ClosedOrientedManifold.{u} n)
    (F : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ t, 0 ≤ t → 0 ≤ σ t)
    (hs : ∀ y t, 0 ≤ t → (y, hp (σ t)) ∈ F.source ∧ (y, hp (σ t)) ∈ F.target)
    (hlev : ∀ p ∈ F.source, (F p).2 = p.2) (y : Y) {t : ℝ} (ht : 0 ≤ t) :
    levelDiffeo Y F hσ hσ0 hs hlev (y, hp t) = ((F (y, hp (σ t))).1, hp t) := by
  show ((F (y, hp (σ ((hp t).1 0)))).1, hp t) = _
  rw [hp_coord, abs_of_nonneg ht]

/-- where `σ t = t`, the Step 2 diffeomorphism is `F` -/
theorem levelDiffeo_eq_of (Y : ClosedOrientedManifold.{u} n)
    (F : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ t, 0 ≤ t → 0 ≤ σ t)
    (hs : ∀ y t, 0 ≤ t → (y, hp (σ t)) ∈ F.source ∧ (y, hp (σ t)) ∈ F.target)
    (hlev : ∀ p ∈ F.source, (F p).2 = p.2) (y : Y) {t : ℝ} (ht : 0 ≤ t) (hσt : σ t = t) :
    levelDiffeo Y F hσ hσ0 hs hlev (y, hp t) = F (y, hp t) := by
  rw [levelDiffeo_apply Y F hσ hσ0 hs hlev y ht, hσt]
  have h1 := (hs y t ht).1
  rw [hσt] at h1
  exact Prod.ext rfl (hlev _ h1).symm

/-- where `σ t = 0`, the Step 2 diffeomorphism is the identity -/
theorem levelDiffeo_eq_self (Y : ClosedOrientedManifold.{u} n)
    (F : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ t, 0 ≤ t → 0 ≤ σ t)
    (hs : ∀ y t, 0 ≤ t → (y, hp (σ t)) ∈ F.source ∧ (y, hp (σ t)) ∈ F.target)
    (hlev : ∀ p ∈ F.source, (F p).2 = p.2) (hF0 : ∀ y, F (y, 0) = (y, 0)) (y : Y) {t : ℝ}
    (ht : 0 ≤ t) (hσt : σ t = 0) :
    levelDiffeo Y F hσ hσ0 hs hlev (y, hp t) = (y, hp t) := by
  rw [levelDiffeo_apply Y F hσ hσ0 hs hlev y ht, hσt, hp_zero, hF0]

/-- `Φ = G ∘ h` is the identity for `t ≥ δ₁` when `h` and `G` are -/
theorem trans_fix {Y : ClosedOrientedManifold.{u} n}
    {Φ₁ Φ₂ : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1)} {δ₁ : ℝ}
    (h1 : ∀ y t, δ₁ ≤ t → Φ₁ (y, hp t) = (y, hp t))
    (h2 : ∀ y t, δ₁ ≤ t → Φ₂ (y, hp t) = (y, hp t)) :
    ∀ y t, δ₁ ≤ t → Φ₁.trans Φ₂ (y, hp t) = (y, hp t) := fun y t ht => by
  rw [Diffeomorph.coe_trans, Function.comp_apply, h1 y t ht, h2 y t ht]

/-- the hypothesis of `levelDiffeo` from a collar of `F.source ∩ F.target` and `σ < η` -/
theorem levelDiffeo_hyp {Y : ClosedOrientedManifold.{u} n}
    {F : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞}
    {σ : ℝ → ℝ} {η : ℝ} (hF : ∀ y t, |t| ≤ η → (y, hp t) ∈ F.source ∧ (y, hp t) ∈ F.target)
    (hσ : ∀ t, 0 ≤ t → 0 ≤ σ t ∧ σ t < η) :
    ∀ y t, 0 ≤ t → (y, hp (σ t)) ∈ F.source ∧ (y, hp (σ t)) ∈ F.target := fun y t ht =>
  hF y _ (by rw [abs_of_nonneg (hσ t ht).1]; exact (hσ t ht).2.le)

variable (n) in
/-- `Match` in the coordinates of the first collar: a compactly supported diffeomorphism of
`Y × [0, ∞)`, supported in `c⁻¹ O` and in `t ≤ R`, turning `c` into `c'` near the end -/
def CoordMatch : Prop := ∀ (Y : ClosedOrientedManifold.{u} n) (W : Type u) [TopologicalSpace W]
  [ChartedSpace (ℍ n) W] [IsManifold (𝓑 n) ∞ W] [T2Space W] (ι : Y → W) c c',
  IsCollar n ι c → IsCollar n ι c' → ∀ O : Set W, IsOpen O → range ι ⊆ O →
  ∃ (Φ : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1))
    (K : Set (Y × EuclideanHalfSpace 1)), IsCompact K ∧ (∀ p ∉ K, Φ p = p) ∧
    (∀ y, ∃ t, (y, t) ∉ K) ∧ c '' K ⊆ O ∧
    ∃ ε > (0 : ℝ), ∀ y t, |t| ≤ ε → c (Φ (y, hp t)) = c' (y, hp t)

variable (n) in
/-- the analytic core (Steps 1–2): for every `δ > 0` a diffeomorphism of `Y × [0, ∞)` which is
the identity for `t ≥ δ₁`, some `δ₁ ≤ δ`, and turns `c` into `c'` near the end -/
def CoordCore : Prop := ∀ (Y : ClosedOrientedManifold.{u} n) (W : Type u) [TopologicalSpace W]
  [ChartedSpace (ℍ n) W] [IsManifold (𝓑 n) ∞ W] [T2Space W] (ι : Y → W) c c',
  IsCollar n ι c → IsCollar n ι c' → ∀ δ > (0 : ℝ),
  ∃ (Φ : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1)) (δ₁ : ℝ),
    0 ≤ δ₁ ∧ δ₁ ≤ δ ∧ (∀ y t, δ₁ ≤ t → Φ (y, hp t) = (y, hp t)) ∧
    ∃ ε > (0 : ℝ), ∀ y t, |t| ≤ ε → c (Φ (y, hp t)) = c' (y, hp t)

theorem coordMatch_of_coordCore (h : CoordCore.{u} n) : CoordMatch.{u} n := by
  intro Y W _ _ _ _ ι c c' hc hc' O hO hιO
  obtain ⟨δ, hδ, hδc⟩ := exists_tube hc hc' hO hιO
  obtain ⟨Φ, δ₁, hδ₁0, hδ₁, hfix, hε⟩ := h Y W ι c c' hc hc' δ hδ
  have hcont : Continuous fun p : Y × ℝ => (p.1, hp p.2) := by
    have := continuous_hp
    fun_prop
  refine ⟨Φ, (fun p : Y × ℝ => (p.1, hp p.2)) '' (univ ×ˢ Icc 0 δ₁),
    (isCompact_univ.prod isCompact_Icc).image hcont, ?_, fun y => ⟨hp (δ₁ + 1), ?_⟩, ?_, hε⟩
  · rintro ⟨y, q⟩ hp'
    have hq : δ₁ ≤ q.1 0 := by
      by_contra hlt
      exact hp' ⟨(y, q.1 0), ⟨trivial, q.2, (not_le.1 hlt).le⟩, by simp [hp_of_coord]⟩
    have := hfix y _ hq
    rwa [hp_of_coord] at this
  · rintro ⟨⟨y', t⟩, ⟨-, ht0, ht1⟩, he⟩
    have := congrArg (fun p : Y × EuclideanHalfSpace 1 => p.2.1 0) he
    simp only [hp_coord] at this
    rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)] at this
    linarith
  · rintro _ ⟨_, ⟨⟨y, t⟩, ⟨-, ht0, ht1⟩, rfl⟩, rfl⟩
    exact (hδc y t (by rw [abs_of_nonneg ht0]; linarith)).2.2

variable (n) in
/-- the analytic core without `W`: a partial diffeomorphism `g` of `Y × [0, ∞)` defined on
`Y × [0, δ₀]` and fixing `Y × {0}` agrees near the end with a diffeomorphism which is the
identity for `t ≥ δ₁`, for some `δ₁ ≤ δ` -/
def TransitionCore : Prop := ∀ (Y : ClosedOrientedManifold.{u} n)
  (g : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
  (δ₀ : ℝ), 0 < δ₀ → (∀ y t, |t| ≤ δ₀ → (y, hp t) ∈ g.source) → (∀ y, g (y, 0) = (y, 0)) →
  ∀ δ > (0 : ℝ),
  ∃ (Φ : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1)) (δ₁ : ℝ),
    0 ≤ δ₁ ∧ δ₁ ≤ δ ∧ (∀ y t, δ₁ ≤ t → Φ (y, hp t) = (y, hp t)) ∧
    ∃ ε > (0 : ℝ), ∀ y t, |t| ≤ ε → Φ (y, hp t) = g (y, hp t)

theorem coordCore_of_transitionCore (h : TransitionCore.{u} n) : CoordCore.{u} n := by
  intro Y W _ _ _ _ ι c c' hc hc' δ hδ
  obtain ⟨δ₀, hδ₀, hδc⟩ := exists_tube hc hc' isOpen_univ (subset_univ _)
  obtain ⟨hs, hg, h0⟩ := transition_spec hc hc'
  obtain ⟨Φ, δ₁, h0', h1, hfix, ε, hε, hΦ⟩ := h Y (c'.trans c.symm) δ₀ hδ₀
    (fun y t ht => hs ▸ (hδc y t ht).1) h0 δ hδ
  refine ⟨Φ, δ₁, h0', h1, hfix, min ε δ₀, lt_min hε hδ₀, fun y t ht => ?_⟩
  have hm : c' (y, hp t) ∈ c.target := (hδc y t (ht.trans (min_le_right _ _))).1
  rw [hΦ y t (ht.trans (min_le_left _ _)), hg _ hm]
  exact c.toPartialEquiv.right_inv hm

theorem match_of_coordMatch (h : CoordMatch.{u} n) : Match.{u} n := by
  intro Y W _ _ _ _ o ι c c' hc hc' O hO hιO
  obtain ⟨Φ, K, hK, hΦ, hR, hKO, ε, hε, hεc⟩ := h Y W ι c c' hc hc' O hO hιO
  refine ⟨extendDiffeo c hc.1 Φ hK hΦ, isPreservedBy_extendDiffeo o c hc.1 Φ hK hΦ hR,
    fun x hx => extend_eq_self c hΦ (fun h => hx (hKO h)), ε, hε, fun y t ht => ?_⟩
  rw [extendDiffeo_apply]
  exact hεc y t ht

theorem match_of_transitionCore (h : TransitionCore.{u} n) : Match.{u} n :=
  match_of_coordMatch (coordMatch_of_coordCore (coordCore_of_transitionCore h))

end Matching

open Matching

variable {n}

/-- an open subset of `Y × [0, ∞)` containing the end contains a tube `Y × [0, η]` -/
theorem step_tube {Y : ClosedOrientedManifold.{u} n} {A : Set (Y × EuclideanHalfSpace 1)}
    (hA : IsOpen A) (h0 : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ A) :
    ∃ η > (0 : ℝ), ∀ y t, |t| ≤ η → (y, hp t) ∈ A := by
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Y), (y, hp t) ∈ A := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have hcont : Continuous fun z : ℝ × Y => (z.2, hp z.1) := by
      have := continuous_hp
      fun_prop
    refine hcont.continuousAt.preimage_mem_nhds (hA.mem_nhds ?_)
    simpa [hp_zero] using h0 y
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨r / 2, by positivity, fun y t ht => ?_⟩
  exact hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) y trivial

theorem step_zero_coord : (0 : EuclideanHalfSpace 1).1 0 = 0 := by
  rw [← hp_zero, hp_coord, abs_zero]

theorem step_continuous_coord {Y : Type*} [TopologicalSpace Y] :
    Continuous fun p : Y × EuclideanHalfSpace 1 => p.2.1 0 := by
  have : Continuous fun q : EuclideanHalfSpace 1 => q.1 0 :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  exact this.comp continuous_snd

theorem step_eq_hp {Y : Type*} (p : Y × EuclideanHalfSpace 1) : p = (p.1, hp (p.2.1 0)) := by
  rw [hp_of_coord]

variable (n) in
/-- Step 1: a diffeomorphism of `Y × [0, ∞)` which is `(y, t) ↦ (y, τ (y, t))` near the end,
`τ` the second component of `g`, and the identity for `t ≥ δ₁` -/
def step_Step1 : Prop := ∀ (Y : ClosedOrientedManifold.{u} n)
  (g : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
  (δ₀ : ℝ), 0 < δ₀ → (∀ y t, |t| ≤ δ₀ → (y, hp t) ∈ g.source) → (∀ y, g (y, 0) = (y, 0)) →
  ∀ δ > (0 : ℝ),
  ∃ (h : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1)) (δ₁ : ℝ),
    0 ≤ δ₁ ∧ δ₁ ≤ δ ∧ (∀ y t, δ₁ ≤ t → h (y, hp t) = (y, hp t)) ∧
    ∃ ε > (0 : ℝ), ∀ y t, |t| ≤ ε → h (y, hp t) = (y, (g (y, hp t)).2)

/-- Step 2: from Step 1, `F = g ∘ h⁻¹` is level-preserving near the end and `levelDiffeo`
turns it into the required diffeomorphism -/
theorem step_transitionCore_of_step1 (H : step_Step1.{u} n) : TransitionCore.{u} n := by
  intro Y g δ₀ hδ₀ hsrc hg0 δ hδ
  obtain ⟨h, δ₁, hδ₁0, hδ₁, hfix, ε, hε, hh⟩ := H Y g δ₀ hδ₀ hsrc hg0 δ hδ
  have hh0 : ∀ y, h (y, 0) = (y, 0) := fun y => by
    have := hh y 0 (by simp [hε.le])
    rwa [hp_zero, hg0] at this
  have hhs0 : ∀ y, h.symm (y, 0) = (y, 0) := fun y => by
    conv_lhs => rw [← hh0 y]
    exact h.symm_apply_apply _
  set V : Set (Y × EuclideanHalfSpace 1) := {q | q.2.1 0 < ε} with hV
  have hVo : IsOpen V := isOpen_lt step_continuous_coord continuous_const
  obtain ⟨ε₁, hε₁, hε₁V⟩ := step_tube (hVo.preimage h.symm.continuous) fun y => by
    simp [hV, hhs0 y, step_zero_coord, hε]
  set S : Set (Y × EuclideanHalfSpace 1) := {q | q.2.1 0 < ε₁} with hS
  have hSo : IsOpen S := isOpen_lt step_continuous_coord continuous_const
  let F := restrOpen (h.symm.toPartialDiffeomorph.trans g) S hSo
  have hFs : F.source = h.symm ⁻¹' g.source ∩ S := by
    show (univ ∩ h.symm ⁻¹' g.source) ∩ S = _
    rw [univ_inter]
  have hFa : ∀ p, F p = g (h.symm p) := fun p => rfl
  have hlev : ∀ p ∈ F.source, (F p).2 = p.2 := by
    intro p hp
    rw [hFs] at hp
    have hpS : (p.2.1 0) < ε₁ := hp.2
    have h1 : h.symm p ∈ V := by
      rw [step_eq_hp p]
      exact hε₁V _ _ (by rw [abs_of_nonneg (p.2.2)]; exact hpS.le)
    have h2 := hh (h.symm p).1 ((h.symm p).2.1 0) (by
      rw [abs_of_nonneg ((h.symm p).2.2)]; exact (le_of_lt h1))
    rw [← step_eq_hp, h.apply_symm_apply] at h2
    rw [hFa]; exact (congrArg Prod.snd h2).symm
  have hF0 : ∀ y, F (y, 0) = (y, 0) := fun y => by rw [hFa, hhs0, hg0]
  have hF0s : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ F.source := fun y => by
    rw [hFs]
    refine ⟨?_, ?_⟩
    · show h.symm (y, 0) ∈ g.source
      rw [hhs0]; simpa [hp_zero] using hsrc y 0 (by simp [hδ₀.le])
    · show ((0 : EuclideanHalfSpace 1).1 0) < ε₁
      rw [step_zero_coord]; exact hε₁
  obtain ⟨η, hη, hηF⟩ := step_tube (F.open_source.inter F.open_target) fun y =>
    ⟨hF0s y, by rw [← hF0 y]; exact F.map_source (hF0s y)⟩
  set a := min η δ with ha
  have ha0 : 0 < a := lt_min hη hδ
  obtain ⟨σ, hσ, hσid, hσ0, hσb⟩ := exists_cutoff ha0
  have hση : ∀ t, 0 ≤ t → 0 ≤ σ t ∧ σ t < η := fun t ht =>
    ⟨(hσb t ht).1, (hσb t ht).2.trans_le (min_le_left _ _)⟩
  have hs := levelDiffeo_hyp (F := F) hηF hση
  let G := levelDiffeo Y F hσ (fun t ht => (hσb t ht).1) hs hlev
  obtain ⟨ε₂, hε₂, hε₂g⟩ := step_tube (g.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_lt step_continuous_coord continuous_const : IsOpen {q : Y × EuclideanHalfSpace 1 |
      q.2.1 0 < a / 2})) fun y => ⟨by simpa [hp_zero] using hsrc y 0 (by simp [hδ₀.le]), by
      show ((g (y, 0)).2.1 0) < a / 2
      rw [hg0, step_zero_coord]; positivity⟩
  refine ⟨h.trans G, max δ₁ a, le_max_of_le_left hδ₁0, max_le hδ₁ (min_le_right _ _),
    fun y t ht => ?_, min ε ε₂, lt_min hε hε₂, fun y t ht => ?_⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hfix y t (le_of_max_le_left ht)]
    exact levelDiffeo_eq_self Y F hσ _ hs hlev hF0 y (ha0.le.trans (le_of_max_le_right ht))
      (hσ0 t (le_of_max_le_right ht))
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hh y t (ht.trans (min_le_left _ _))]
    set s := (g (y, hp t)).2.1 0 with hsd
    have hs0 : 0 ≤ s := (g (y, hp t)).2.2
    have hsa : s < a / 2 := (hε₂g y t (ht.trans (min_le_right _ _))).2
    have e1 : (g (y, hp t)).2 = hp s := (hp_of_coord _).symm
    rw [e1, levelDiffeo_eq_of Y F hσ _ hs hlev y hs0 (hσid s hsa.le), hFa]
    have e2 : h (y, hp t) = (y, hp s) := by
      rw [hh y t (ht.trans (min_le_left _ _)), e1]
    rw [← e2, h.symm_apply_apply]

theorem step_match_of_step1 (H : step_Step1.{u} n) : Match.{u} n :=
  match_of_transitionCore (step_transitionCore_of_step1 H)

theorem step_boundary_half :
    (𝓡∂ 1).boundary (EuclideanHalfSpace 1) = {q | q.1 0 = 0} := by
  ext q
  show extChartAt (𝓡∂ 1) q q ∈ frontier (range (𝓡∂ 1)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_self_eq]
  exact eq_comm

theorem step_boundary (Y : ClosedOrientedManifold.{u} n) :
    (𝓑 n).boundary (Y × EuclideanHalfSpace 1) = {p | p.2.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, step_boundary_half]
  ext p
  simp [Set.prod]

/-- the linear map `w ↦ w₀ • d` of the line `ℝ¹` -/
def step_lin (d : ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)).comp
    (d • EuclideanSpace.proj (0 : Fin 1))

theorem step_lin_apply (d : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    step_lin d w = (d * w 0) • EuclideanSpace.single 0 1 := by
  simp [step_lin, smul_smul]

theorem step_lin_injective {d : ℝ} (hd : d ≠ 0) : Function.Injective (step_lin d) := by
  intro a b hab
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hab
  simp only [step_lin_apply] at h
  simp [hd] at h
  ext i
  fin_cases i
  simpa using h

/-- the derivative of a self-map of the half-line given by a real function `f` -/
theorem step_hasMFDerivAt_half {f : ℝ → ℝ} {d : ℝ} (q : EuclideanHalfSpace 1)
    (hf : HasDerivWithinAt f d (Ici 0) (q.1 0)) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) :
    HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) (fun q : EuclideanHalfSpace 1 => hp (f (q.1 0))) q
      (step_lin d) := by
  have hc : Continuous fun q : EuclideanHalfSpace 1 => q.1 0 :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousWithinAt f (Ici 0) (q.1 0) := hf.continuousWithinAt
    have h2 : ContinuousAt (fun q : EuclideanHalfSpace 1 => f (q.1 0)) q := by
      rw [← continuousWithinAt_univ]
      exact ContinuousWithinAt.comp (f := fun r : EuclideanHalfSpace 1 => r.1 0) h1
        hc.continuousWithinAt fun (r : EuclideanHalfSpace 1) _ => r.2
    exact continuous_hp.continuousAt.comp h2
  · have hp' : HasFDerivWithinAt (fun x : EuclideanSpace ℝ (Fin 1) => f (x 0))
        (d • EuclideanSpace.proj (0 : Fin 1)) {x | 0 ≤ x 0} q.1 :=
      have hproj : HasFDerivWithinAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          {x | 0 ≤ x 0} q.1 :=
        ContinuousLinearMap.hasFDerivWithinAt
          (f := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
      hf.comp_hasFDerivWithinAt q.1 hproj fun x hx => hx
    have h3 := ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).hasFDerivAt).comp_hasFDerivWithinAt
      q.1 hp'
    rw [extChartAt_self_eq, range_modelWithCornersEuclideanHalfSpace]
    refine HasFDerivWithinAt.congr' h3 (fun x hx => ?_) q.2
    have e1 : ((extChartAt (𝓡∂ 1) q).symm x).1 = x := by
      show (𝓡∂ 1) ((𝓡∂ 1).symm x) = x
      exact (𝓡∂ 1).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hx)
    simp only [writtenInExtChartAt, extChartAt_self_eq, Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rw [e1]
    show (hp (f (x 0))).1 = _
    ext i
    fin_cases i
    simp [hp, abs_of_nonneg (hf0 _ hx)]

/-- a fibrewise map `(y, q) ↦ (y, K (y, q))` has injective derivative where the fibre map
has nonzero derivative -/
theorem step_mfderiv_fibre_injective {Y : ClosedOrientedManifold.{u} n}
    {K : Y × EuclideanHalfSpace 1 → EuclideanHalfSpace 1} {p : Y × EuclideanHalfSpace 1} {d : ℝ}
    (hK : MDifferentiableAt (𝓑 n) (𝓡∂ 1) K p)
    (hKy : HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) (fun q => K (p.1, q)) p.2 (step_lin d)) (hd : d ≠ 0) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (fun r => (r.1, K r)) p) := by
  have hfst : MDifferentiableAt (𝓑 n) (𝓡 n) (Prod.fst : Y × EuclideanHalfSpace 1 → Y) p :=
    mdifferentiableAt_fst
  rw [MDifferentiableAt.mfderiv_prod hfst hK, mfderiv_fst]
  have hc : MDifferentiableAt (𝓡∂ 1) (𝓑 n) (fun q : EuclideanHalfSpace 1 => (p.1, q)) p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hcomp := mfderiv_comp p.2 hK hc
  rw [mfderiv_prod_right] at hcomp
  have key : ∀ w : EuclideanSpace ℝ (Fin 1),
      mfderiv (𝓑 n) (𝓡∂ 1) K p ((0 : EuclideanSpace ℝ (Fin n)), w) = step_lin d w := fun w => by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L w)
      (hcomp.symm.trans hKy.mfderiv)
    exact this
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (show ((a.1, mfderiv (𝓑 n) (𝓡∂ 1) K p a) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = (b.1, mfderiv (𝓑 n) (𝓡∂ 1) K p b)
    from hab)
  have h3 : step_lin d (a.2 - b.2) = 0 := by
    rw [← key]
    have : ((0 : EuclideanSpace ℝ (Fin n)), a.2 - b.2) = a - b :=
      Prod.ext (show (0 : EuclideanSpace ℝ (Fin n)) = a.1 - b.1 by rw [h1, sub_self]) rfl
    rw [this, map_sub, h2]
    exact sub_self _
  have h4 : a.2 = b.2 := by
    rw [← sub_eq_zero]
    exact step_lin_injective hd (h3.trans (map_zero _).symm)
  exact Prod.ext h1 h4

/-- a fibrewise map `(y, t) ↦ (y, V y t)` of `Y × [0, ∞)`, smooth, with positive `t`-derivative,
`V y 0 = 0` and `V y t = t` for large `t`, is a diffeomorphism (given the inverse function
theorem) -/
theorem step_exists_fibreDiffeo (hL : LocalDiffeo.{u} n) {Y : ClosedOrientedManifold.{u} n}
    (V V' : Y → ℝ → ℝ)
    (hs : ContMDiff (𝓑 n) (𝓡∂ 1) ∞
      (fun p : Y × EuclideanHalfSpace 1 => hp (V p.1 (p.2.1 0))))
    (hd : ∀ y t, 0 ≤ t → HasDerivWithinAt (V y) (V' y t) (Ici 0) t)
    (hpos : ∀ y t, 0 ≤ t → 0 < V' y t) (h0 : ∀ y, V y 0 = 0)
    (hT : ∀ y, ∃ T, ∀ t, T ≤ t → V y t = t) :
    ∃ h : (Y × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓑 n, 𝓑 n⟯ (Y × EuclideanHalfSpace 1),
      ∀ p, h p = (p.1, hp (V p.1 (p.2.1 0))) := by
  have hcont : ∀ y, ContinuousOn (V y) (Ici 0) := fun y t ht =>
    (hd y t ht).continuousWithinAt
  have hmono : ∀ y, StrictMonoOn (V y) (Ici 0) := fun y =>
    strictMonoOn_of_deriv_pos (convex_Ici 0) (hcont y) fun t ht => by
      rw [interior_Ici] at ht
      rw [((hd y t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact hpos y t (le_of_lt ht)
  have hnn : ∀ y t, 0 ≤ t → 0 ≤ V y t := fun y t ht => by
    rw [← h0 y]; exact (hmono y).monotoneOn self_mem_Ici ht ht
  set f := fun p : Y × EuclideanHalfSpace 1 => (p.1, hp (V p.1 (p.2.1 0))) with hf
  have hfs : ContMDiff (𝓑 n) (𝓑 n) ∞ f := contMDiff_fst.prodMk hs
  have hloc : IsLocalDiffeomorph (𝓑 n) (𝓑 n) ∞ f := by
    intro p
    refine hL _ _ f univ p isOpen_univ trivial hfs.contMDiffOn ?_ ?_
    · refine step_mfderiv_fibre_injective (d := V' p.1 (p.2.1 0))
        ((hs p).mdifferentiableAt (by simp)) ?_ (hpos _ _ p.2.2).ne'
      exact step_hasMFDerivAt_half p.2 (hd _ _ p.2.2) (hnn _)
    · intro z _
      rw [step_boundary]
      simp only [Set.mem_ofPred_eq, hf, hp_coord, abs_eq_zero]
      constructor
      · intro h; rw [h, h0]
      · intro h
        by_contra hne
        have := (hmono z.1) self_mem_Ici (show z.2.1 0 ∈ Ici 0 from z.2.2)
          (lt_of_le_of_ne z.2.2 (Ne.symm hne))
        rw [h0, h] at this
        exact lt_irrefl _ this
  have hbij : Function.Bijective f := by
    refine ⟨fun p p' hpp => ?_, fun p => ?_⟩
    · have h1 : p.1 = p'.1 := by
        simpa [hf] using congrArg (fun r : Y × EuclideanHalfSpace 1 => r.1) hpp
      have h2 := congrArg (fun r : Y × EuclideanHalfSpace 1 => r.2.1 0) hpp
      simp only [hf, hp_coord] at h2
      rw [abs_of_nonneg (hnn _ _ p.2.2), abs_of_nonneg (hnn _ _ p'.2.2), h1] at h2
      have h3 := (hmono p'.1).injOn (show p.2.1 0 ∈ Ici 0 from p.2.2)
        (show p'.2.1 0 ∈ Ici 0 from p'.2.2) h2
      rw [step_eq_hp p, step_eq_hp p', h1, h3]
    · obtain ⟨T, hTy⟩ := hT p.1
      set s := p.2.1 0 with hsd
      have hs0 : 0 ≤ s := p.2.2
      set T' := max T s
      have hT'0 : 0 ≤ T' := hs0.trans (le_max_right _ _)
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hT'0
        ((hcont p.1).mono Icc_subset_Ici_self)
        (show s ∈ Icc (V p.1 0) (V p.1 T') by
          rw [h0, hTy T' (le_max_left _ _)]; exact ⟨hs0, le_max_right _ _⟩)
      refine ⟨(p.1, hp t), ?_⟩
      simp only [hf, hp_coord, abs_of_nonneg ht.1, hts, hsd, hp_of_coord]
  exact ⟨hloc.diffeomorphOfBijective hbij, fun p => rfl⟩

/-- `k = (y, τ)`, `τ` the second component of `g`, has injective derivative on the end when `g`
fixes it pointwise -/
theorem step_mfderiv_level_injective {Y : ClosedOrientedManifold.{u} n}
    (g : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    (hg0 : ∀ y, g (y, 0) = (y, 0)) (y : Y) (hy : (y, (0 : EuclideanHalfSpace 1)) ∈ g.source) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (fun p => (p.1, (g p).2)) (y, 0)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hgd : MDifferentiableAt (𝓑 n) (𝓑 n) g (y, 0) := g.mdifferentiableAt hn hy
  have hsnd : MDifferentiableAt (𝓑 n) (𝓡∂ 1) (fun p => (g p).2) (y, 0) :=
    mdifferentiableAt_snd.comp _ hgd
  have hfst : MDifferentiableAt (𝓑 n) (𝓡 n) (Prod.fst : Y × EuclideanHalfSpace 1 → Y) (y, 0) :=
    mdifferentiableAt_fst
  rw [MDifferentiableAt.mfderiv_prod hfst hsnd, mfderiv_fst]
  have hD : (mfderiv (𝓑 n) (𝓡∂ 1) (fun p => (g p).2) (y, 0)) =
      (ContinuousLinearMap.snd ℝ _ _).comp (mfderiv (𝓑 n) (𝓑 n) g (y, 0)) := by
    have e : (fun p => (g p).2) = Prod.snd ∘ g := rfl
    rw [e, mfderiv_comp (y, 0) mdifferentiableAt_snd hgd, mfderiv_snd]
    rfl
  have hinl : ∀ v : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓑 n) (𝓑 n) g (y, 0) (v, 0) = (v, 0) := fun v => by
    have hc : MDifferentiableAt (𝓡 n) (𝓑 n)
        (fun y' : Y => (y', (0 : EuclideanHalfSpace 1))) y :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hcomp := mfderiv_comp y hgd hc
    have e : (g ∘ fun y' : Y => (y', (0 : EuclideanHalfSpace 1))) =
        fun y' : Y => (y', (0 : EuclideanHalfSpace 1)) := funext hg0
    rw [e, mfderiv_prod_left] at hcomp
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => L v) hcomp
    exact this.symm
  have hinj : Function.Injective (mfderiv (𝓑 n) (𝓑 n) g (y, 0)) :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ g hy).mfderivToContinuousLinearEquiv
      hn).injective
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (show
    ((a.1, mfderiv (𝓑 n) (𝓡∂ 1) (fun p => (g p).2) (y, 0) a) : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1)) = (b.1, mfderiv (𝓑 n) (𝓡∂ 1) (fun p => (g p).2) (y, 0) b) from hab)
  rw [hD] at h2
  set w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    ((0 : EuclideanSpace ℝ (Fin n)), a.2 - b.2) with hw
  have hab' : (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) - b = w :=
    Prod.ext (show a.1 - b.1 = 0 by rw [h1, sub_self]) rfl
  have hDw : (mfderiv (𝓑 n) (𝓑 n) g (y, 0) w).2 = 0 := by
    have : mfderiv (𝓑 n) (𝓑 n) g (y, 0) w = mfderiv (𝓑 n) (𝓑 n) g (y, 0) a -
        mfderiv (𝓑 n) (𝓑 n) g (y, 0) b := by
      rw [← map_sub]; exact congrArg _ hab'.symm
    rw [this]
    show (mfderiv (𝓑 n) (𝓑 n) g (y, 0) a).2 - (mfderiv (𝓑 n) (𝓑 n) g (y, 0) b).2 = 0
    exact sub_eq_zero.2 h2
  set u := (mfderiv (𝓑 n) (𝓑 n) g (y, 0) w).1
  have hu : mfderiv (𝓑 n) (𝓑 n) g (y, 0) w = mfderiv (𝓑 n) (𝓑 n) g (y, 0) (u, 0) := by
    rw [hinl u]; exact Prod.ext rfl hDw
  have hwu := congrArg Prod.snd (hinj hu)
  have h3 : a.2 - b.2 = 0 := hwu
  exact Prod.ext h1 (sub_eq_zero.1 h3)

/-- `k = (y, τ)` is a local diffeomorphism at each point of the end -/
theorem step_level_localDiffeo (hL : LocalDiffeo.{u} n) {Y : ClosedOrientedManifold.{u} n}
    (g : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    (hg0 : ∀ y, g (y, 0) = (y, 0)) (hs0 : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ g.source)
    (y : Y) : IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ (fun p => (p.1, (g p).2)) (y, 0) := by
  refine hL _ _ _ g.source (y, 0) g.open_source (hs0 y)
    (contMDiffOn_fst.prodMk (contMDiff_snd.comp_contMDiffOn g.contMDiffOn))
    (step_mfderiv_level_injective g hg0 y (hs0 y)) fun z hz => ?_
  rw [step_boundary]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have e : z = (z.1, 0) := by
      rw [step_eq_hp z, h, hp_zero]
    rw [e, hg0, step_zero_coord]
  · intro h
    have e : g z = g ((g z).1, 0) := by
      rw [hg0, step_eq_hp (g z), h, hp_zero]
    have := g.injOn hz (hs0 _) e
    rw [this, step_zero_coord]

/-- conversely, an injective derivative of `(y, q) ↦ (y, K (y, q))` forces a nonzero fibre
derivative -/
theorem step_fibre_deriv_ne_zero {Y : ClosedOrientedManifold.{u} n}
    {K : Y × EuclideanHalfSpace 1 → EuclideanHalfSpace 1} {p : Y × EuclideanHalfSpace 1} {d : ℝ}
    (hK : MDifferentiableAt (𝓑 n) (𝓡∂ 1) K p)
    (hKy : HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) (fun q => K (p.1, q)) p.2 (step_lin d))
    (hi : Function.Injective (mfderiv (𝓑 n) (𝓑 n) (fun r => (r.1, K r)) p)) : d ≠ 0 := by
  intro hd0
  have hfst : MDifferentiableAt (𝓑 n) (𝓡 n) (Prod.fst : Y × EuclideanHalfSpace 1 → Y) p :=
    mdifferentiableAt_fst
  rw [MDifferentiableAt.mfderiv_prod hfst hK, mfderiv_fst] at hi
  have hc : MDifferentiableAt (𝓡∂ 1) (𝓑 n) (fun q : EuclideanHalfSpace 1 => (p.1, q)) p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hcomp := mfderiv_comp p.2 hK hc
  rw [mfderiv_prod_right] at hcomp
  have key : ∀ w : EuclideanSpace ℝ (Fin 1),
      mfderiv (𝓑 n) (𝓡∂ 1) K p ((0 : EuclideanSpace ℝ (Fin n)), w) = step_lin d w := fun w => by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L w)
      (hcomp.symm.trans hKy.mfderiv)
    exact this
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp [e] at this
  have h0 : ((ContinuousLinearMap.fst ℝ _ _).prod (mfderiv (𝓑 n) (𝓡∂ 1) K p))
      (((0 : EuclideanSpace ℝ (Fin n)), e) : TangentSpace (𝓑 n) p) =
      ((ContinuousLinearMap.fst ℝ _ _).prod (mfderiv (𝓑 n) (𝓡∂ 1) K p)) 0 := by
    rw [map_zero]
    show ((0 : EuclideanSpace ℝ (Fin n)), mfderiv (𝓑 n) (𝓡∂ 1) K p
      ((0 : EuclideanSpace ℝ (Fin n)), e)) = 0
    rw [key, hd0, step_lin_apply, zero_mul, zero_smul]
    rfl
  exact he (congrArg Prod.snd (hi h0))

theorem step_mdiff_hp {t : ℝ} (ht : 0 ≤ t) :
    MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) hp (Ici 0) t := by
  rw [mdifferentiableWithinAt_iff]
  have hcw : ContinuousWithinAt hp (Ici 0) t := continuous_hp.continuousAt.continuousWithinAt
  refine ⟨hcw, ?_⟩
  have hl : DifferentiableWithinAt ℝ
      (fun s : ℝ => (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) (Ici 0) t :=
    (differentiableAt_id.smul_const _).differentiableWithinAt
  refine (hl.congr (fun s hs => ?_) ?_).mono ?_
  · simp only [extChartAt_self_eq, Function.comp_apply]
    show (hp s).1 = _
    ext i; fin_cases i; simp [hp, abs_of_nonneg (show (0 : ℝ) ≤ s from hs)]
  · simp only [extChartAt_self_eq, Function.comp_apply]
    show (hp t).1 = _
    ext i; fin_cases i; simp [hp, abs_of_nonneg ht]
  · intro s hs
    exact hs.1

theorem step_differentiable_fibre {Y : ClosedOrientedManifold.{u} n}
    {K : Y × EuclideanHalfSpace 1 → EuclideanHalfSpace 1} {y : Y} {t : ℝ} (ht : 0 ≤ t)
    (hK : MDifferentiableAt (𝓑 n) (𝓡∂ 1) K (y, hp t)) :
    DifferentiableWithinAt ℝ (fun s => (K (y, hp s)).1 0) (Ici 0) t := by
  have hc : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) (fun q : EuclideanHalfSpace 1 => q.1 0) := by
    have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (𝓡∂ 1 : _ → _) :=
      ModelWithCorners.contMDiff (𝓡∂ 1)
    have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) ∞
        (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
      (contDiff_piLp_apply 2 (i := 0)).contMDiff
    exact (h2.comp h1).mdifferentiable (by simp)
  have hm : MDifferentiableWithinAt 𝓘(ℝ) (𝓑 n) (fun s : ℝ => (y, hp s)) (Ici 0) t :=
    mdifferentiableWithinAt_const.prodMk (step_mdiff_hp ht)
  have := (hc _).comp_mdifferentiableWithinAt t (hK.comp_mdifferentiableWithinAt t hm)
  exact mdifferentiableWithinAt_iff_differentiableWithinAt.1 this

/-- where `k = (y, τ)` is a local diffeomorphism, the real derivative of `τ (y, ·)` is nonzero -/
theorem step_derivWithin_ne_zero {Y : ClosedOrientedManifold.{u} n}
    (g : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) (Y × EuclideanHalfSpace 1) ∞)
    {y : Y} {t : ℝ} (ht : 0 ≤ t) (hsrc : (y, hp t) ∈ g.source)
    (hk : IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ (fun p => (p.1, (g p).2)) (y, hp t)) :
    HasDerivWithinAt (fun s => (g (y, hp s)).2.1 0)
      (derivWithin (fun s => (g (y, hp s)).2.1 0) (Ici 0) t) (Ici 0) t ∧
    derivWithin (fun s => (g (y, hp s)).2.1 0) (Ici 0) t ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hK : MDifferentiableAt (𝓑 n) (𝓡∂ 1) (fun p => (g p).2) (y, hp t) :=
    mdifferentiableAt_snd.comp _ (g.mdifferentiableAt hn hsrc)
  have hd := (step_differentiable_fibre ht hK).hasDerivWithinAt
  refine ⟨hd, step_fibre_deriv_ne_zero hK ?_ (hk.mfderivToContinuousLinearEquiv hn).injective⟩
  have e : (fun q => (g ((y, hp t).1, q)).2) =
      fun q : EuclideanHalfSpace 1 => hp ((g (y, hp (q.1 0))).2.1 0) := by
    funext q
    rw [hp_of_coord, hp_of_coord]
  rw [e]
  refine step_hasMFDerivAt_half (hp t) ?_ fun s _ => (g (y, hp s)).2.2
  rw [hp_coord, abs_of_nonneg ht]
  exact hd

/-- a function on `[0, ε]` vanishing at `0`, nonnegative, with nowhere vanishing derivative,
has positive derivative (Darboux) -/
theorem step_deriv_pos {f f' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ t ∈ Icc 0 ε, HasDerivWithinAt f (f' t) (Ici 0) t) (hne : ∀ t ∈ Icc 0 ε, f' t ≠ 0)
    (h0 : f 0 = 0) (hnn : ∀ t ∈ Icc 0 ε, 0 ≤ f t) : ∀ t ∈ Icc 0 ε, 0 < f' t := by
  have hmem0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hpos0 : 0 < f' 0 := by
    have hmin : IsLocalMinOn f (Icc 0 ε) 0 :=
      IsMinOn.localize (isMinOn_iff.2 fun t ht => by rw [h0]; exact hnn t ht)
    have hcone : ε - 0 ∈ posTangentConeAt (Icc 0 ε) (0 : ℝ) :=
      mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 ε).segment_subset hmem0
        (by rw [zero_add, sub_zero]; exact ⟨hε.le, le_rfl⟩))
    have := hmin.hasFDerivWithinAt_nonneg ((hd 0 hmem0).mono Icc_subset_Ici_self) hcone
    simp only [ContinuousLinearMap.toSpanSingleton_apply, sub_zero, smul_eq_mul] at this
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hε).1 this) (hne 0 hmem0).symm
  intro t ht
  by_contra hneg
  have hlt : f' t < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hne t ht)
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt ht.1
    (fun x hx => (hd x ⟨hx.1, hx.2.trans ht.2⟩).mono hsub) hpos0 hlt
  exact hne c ⟨hc.1.le, hc.2.le.trans ht.2⟩ hc0

/-- the reparametrisation: `σ t = t` for `t ≤ c / 2`, constant for `t ≥ c`, `σ' ∈ [0, 1]` -/
theorem level_exists_sigma {c : ℝ} (hc : 0 < c) : ∃ σ σ' : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ t, HasDerivAt σ (σ' t) t) ∧ (∀ t, 0 ≤ σ' t ∧ σ' t ≤ 1) ∧
    (∀ t ≤ c / 2, σ t = t) ∧ (∀ t, c ≤ t → σ t = σ c ∧ σ' t = 0) ∧
    ∀ t, 0 ≤ t → 0 ≤ σ t ∧ σ t ≤ c := by
  set ψ : ℝ → ℝ := fun u => 1 - Real.smoothTransition ((u - c / 2) / (c / 2)) with hψ
  have hψc : ContDiff ℝ ∞ ψ := contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _))
  have hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hψ1 : ∀ u ≤ c / 2, ψ u = 1 := fun u hu => by
    simp only [hψ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), sub_zero]
  have hψ0 : ∀ u, c ≤ u → ψ u = 0 := fun u hu => by
    simp only [hψ]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith),
      sub_self]
  have hd : ∀ t, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, ψ u) (ψ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hψc.continuous.intervalIntegrable _ _)
      (hψc.continuous.stronglyMeasurableAtFilter _ _) hψc.continuous.continuousAt
  have hder : deriv (fun t => ∫ u in (0 : ℝ)..t, ψ u) = ψ := funext fun t => (hd t).deriv
  refine ⟨fun t => ∫ u in (0 : ℝ)..t, ψ u, ψ, ?_, hd, hψ01, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [contDiff_infty_iff_deriv, hder]
    exact ⟨fun t => (hd t).differentiableAt, hψc⟩
  · simp only
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu => hψ1 u ?_]
    · simp
    · rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hu; linarith [hu.2]
      · rw [uIcc_of_ge h] at hu; linarith [hu.2]
  · refine ⟨?_, hψ0 t ht⟩
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (hψc.continuous.intervalIntegrable _ _) (hψc.continuous.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := c) (b := t)
      fun u hu => hψ0 u (by rw [uIcc_of_le ht] at hu; exact hu.1)]
    simp
  · constructor
    · exact intervalIntegral.integral_nonneg ht fun u _ => (hψ01 u).1
    · rcases le_total t c with h | h
      · calc ∫ u in (0 : ℝ)..t, ψ u ≤ ∫ u in (0 : ℝ)..t, (1 : ℝ) :=
              intervalIntegral.integral_mono_on ht (hψc.continuous.intervalIntegrable _ _)
                (by simp) fun u _ => (hψ01 u).2
          _ ≤ c := by simp; linarith
      · show ∫ u in (0 : ℝ)..t, ψ u ≤ c
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
          (hψc.continuous.intervalIntegrable _ _) (hψc.continuous.intervalIntegrable _ _)]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := c) (b := t)
          fun u hu => hψ0 u (by rw [uIcc_of_le h] at hu; exact hu.1)]
        calc (∫ u in (0 : ℝ)..c, ψ u) + ∫ u in c..t, (0 : ℝ) ≤ ∫ u in (0 : ℝ)..c, (1 : ℝ) := by
              simp only [intervalIntegral.integral_zero, add_zero]
              exact intervalIntegral.integral_mono_on hc.le
                (hψc.continuous.intervalIntegrable _ _) (by simp) fun u _ => (hψ01 u).2
          _ ≤ c := by simp

/-- a smooth step from `0` (for `t ≤ 0`) to `1` (for `t ≥ 3`) with slope in `[0, 1]` -/
theorem level_exists_beta : ∃ β β' : ℝ → ℝ, ContDiff ℝ ∞ β ∧
    (∀ t, HasDerivAt β (β' t) t) ∧ (∀ t, 0 ≤ β' t ∧ β' t ≤ 1) ∧
    (∀ t ≤ 0, β t = 0 ∧ β' t = 0) ∧ ∀ t, 3 ≤ t → β t = 1 := by
  obtain ⟨σ, σ', hσ, hd, h01, hid, hconst, -⟩ := level_exists_sigma (c := 2) two_pos
  have hmono : Monotone σ := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    fun t => by rw [(hd t).deriv]; exact (h01 t).1
  set κ := σ 2 with hκ
  have hκ1 : 1 ≤ κ := by
    have := hmono (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [hid 1 (by norm_num)] at this
  set g1 : ℝ → ℝ := fun t => κ - σ (2 - t) with hg1
  have hg1d : ∀ t, HasDerivAt g1 (σ' (2 - t)) t := fun t => by
    have := ((hd (2 - t)).comp t ((hasDerivAt_id t).const_sub 2)).const_sub κ
    simpa using this
  refine ⟨fun t => σ (g1 t) / κ, fun t => σ' (g1 t) * σ' (2 - t) / κ, ?_, fun t => ?_,
    fun t => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · exact (hσ.comp (contDiff_const.sub (hσ.comp (contDiff_const.sub contDiff_id)))).div_const _
  · exact ((hd (g1 t)).comp t (hg1d t)).div_const κ
  · exact div_nonneg (mul_nonneg (h01 _).1 (h01 _).1) (by linarith)
  · rw [div_le_one (by linarith)]
    have h1 := h01 (g1 t); have h2 := h01 (2 - t)
    nlinarith
  · have : g1 t = 0 := by simp only [hg1]; rw [(hconst (2 - t) (by linarith)).1, sub_self]
    simp only; rw [this, hid 0 (by norm_num), zero_div]
  · simp only; rw [(hconst (2 - t) (by linarith)).2, mul_zero, zero_div]
  · have : 2 ≤ g1 t := by
      simp only [hg1]; rw [hid (2 - t) (by linarith)]; linarith
    simp only; rw [(hconst (g1 t) this).1, div_self (by linarith)]

/-- the coordinate of the half-line is smooth -/
theorem level_coord_smooth :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun q : EuclideanHalfSpace 1 => q.1 0) := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (𝓡∂ 1 : _ → _) :=
    ModelWithCorners.contMDiff (𝓡∂ 1)
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) ∞
      (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (contDiff_piLp_apply 2 (i := 0)).contMDiff
  exact h2.comp h1

/-- `hp ∘ F` is smooth for a smooth nonnegative `F` -/
theorem level_contMDiff_hp {Y : ClosedOrientedManifold.{u} n}
    {F : Y × EuclideanHalfSpace 1 → ℝ} (hF : ContMDiff (𝓑 n) 𝓘(ℝ) ∞ F) (h0 : ∀ p, 0 ≤ F p) :
    ContMDiff (𝓑 n) (𝓡∂ 1) ∞ (fun p => hp (F p)) := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_hp.comp hF.continuous).continuousAt, ?_⟩
  rw [extChartAt_self_eq]
  have hs : ContDiff ℝ ∞ (fun r : ℝ => (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    simp only [Fin.isValue, PiLp.single_apply]
    exact contDiff_id
  have : ((𝓡∂ 1 : _ → _) ∘ fun p => hp (F p)) =
      fun p => (EuclideanSpace.single 0 (F p) : EuclideanSpace ℝ (Fin 1)) := by
    funext p
    rw [Function.comp_apply, modelWithCornersEuclideanHalfSpace_toFun]
    simp [hp, abs_of_nonneg (h0 p)]
  rw [this]
  exact (hs.contMDiff.comp hF).contMDiffAt

/-- the set of points where a map is a local diffeomorphism is open -/
theorem level_isOpen_localDiffeo {M N : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [TopologicalSpace N] [ChartedSpace (ℍ n) N] (f : M → N) :
    IsOpen {x | IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ f x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨Φ, hx, he⟩
  exact ⟨Φ.source, fun z hz => ⟨Φ, hz, he⟩, Φ.open_source, hx⟩

/-- Step 1 from the inverse function theorem: the fibrewise diffeomorphism
`V (y, t) = τ (y, σ t) + (t - σ t) - β t * (τ (y, s₀) - s₀)` -/
theorem level_step1 (hL : LocalDiffeo.{u} n) : step_Step1.{u} n := by
  intro Y g δ₀ hδ₀ hsrc hg0 δ hδ
  have hs0 : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ g.source := fun y => by
    simpa [hp_zero] using hsrc y 0 (by simp [hδ₀.le])
  obtain ⟨ε₀, hε₀, hk⟩ := step_tube ((level_isOpen_localDiffeo (n := n)
    (fun p : Y × EuclideanHalfSpace 1 => (p.1, (g p).2))).inter g.open_source)
    fun y => ⟨step_level_localDiffeo hL g hg0 hs0 y, hs0 y⟩
  obtain ⟨ε₂, hε₂, hτη⟩ := step_tube (g.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_lt step_continuous_coord continuous_const : IsOpen {q : Y × EuclideanHalfSpace 1 |
      q.2.1 0 < δ / 24})) fun y => ⟨hs0 y, by
      show ((g (y, 0)).2.1 0) < δ / 24
      rw [hg0, step_zero_coord]; positivity⟩
  set c := min (min ε₀ ε₂) (min δ₀ (δ / 24)) with hcdef
  have hc0 : 0 < c := lt_min (lt_min hε₀ hε₂) (lt_min hδ₀ (by positivity))
  have hcε₀ : c ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hcε₂ : c ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hcδ₀ : c ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hcδ : c ≤ δ / 24 := (min_le_right _ _).trans (min_le_right _ _)
  set τ : Y → ℝ → ℝ := fun y s => (g (y, hp s)).2.1 0 with hτ
  have hτ0 : ∀ y, τ y 0 = 0 := fun y => by
    show (g (y, hp 0)).2.1 0 = 0
    rw [hp_zero, hg0, step_zero_coord]
  have hA : ∀ y s, 0 ≤ s → s ≤ ε₀ → HasDerivWithinAt (τ y) (derivWithin (τ y) (Ici 0) s)
      (Ici 0) s ∧ derivWithin (τ y) (Ici 0) s ≠ 0 := fun y s hs hse => by
    have := hk y s (by rw [abs_of_nonneg hs]; exact hse)
    exact step_derivWithin_ne_zero g hs this.2 this.1
  have hτd : ∀ y s, 0 ≤ s → s ≤ c → HasDerivWithinAt (τ y) (derivWithin (τ y) (Ici 0) s)
      (Ici 0) s ∧ 0 < derivWithin (τ y) (Ici 0) s := fun y s hs hsc =>
    ⟨(hA y s hs (hsc.trans hcε₀)).1, step_deriv_pos hε₀ (fun t ht => (hA y t ht.1 ht.2).1)
      (fun t ht => (hA y t ht.1 ht.2).2) (hτ0 y) (fun t _ => (g (y, hp t)).2.2) s
      ⟨hs, hsc.trans hcε₀⟩⟩
  obtain ⟨σ, σ', hσ, hσd, hσ01, hσid, hσc, hσb⟩ := level_exists_sigma hc0
  obtain ⟨β, β', hβ, hβd, hβ01, hβ0, hβ1⟩ := level_exists_beta
  set L := δ / 6 with hL6
  have hL0 : 0 < L := by positivity
  set s₀ := σ c with hs₀
  have hs₀b := hσb c hc0.le
  set m : Y → ℝ := fun y => τ y s₀ - s₀ with hm
  have hmL : ∀ y, |m y| ≤ L / 2 := fun y => by
    have h1 : τ y s₀ < δ / 24 := (hτη y s₀ (by rw [abs_of_nonneg hs₀b.1]; linarith)).2
    have h2 : 0 ≤ τ y s₀ := (g (y, hp s₀)).2.2
    rw [abs_le]; constructor <;> simp only [hm] <;> linarith
  set V : Y → ℝ → ℝ := fun y t => τ y (σ t) + (t - σ t) - β ((t - c) / L) * m y with hV
  set V' : Y → ℝ → ℝ := fun y t => derivWithin (τ y) (Ici 0) (σ t) * σ' t + (1 - σ' t) -
    β' ((t - c) / L) * (1 / L) * m y with hV'
  have hd : ∀ y t, 0 ≤ t → HasDerivWithinAt (V y) (V' y t) (Ici 0) t := fun y t ht => by
    have h1 : HasDerivWithinAt (fun t => τ y (σ t)) (derivWithin (τ y) (Ici 0) (σ t) * σ' t)
        (Ici 0) t := (hτd y (σ t) (hσb t ht).1 (hσb t ht).2).1.comp t
        (hσd t).hasDerivWithinAt (fun s hs => (hσb s hs).1)
    have h2 : HasDerivAt (fun t => t - σ t) (1 - σ' t) t := (hasDerivAt_id' t).sub (hσd t)
    have h3 : HasDerivAt (fun t => β ((t - c) / L)) (β' ((t - c) / L) * (1 / L)) t :=
      (hβd _).comp t (((hasDerivAt_id' t).sub_const c).div_const L)
    exact (h1.add h2.hasDerivWithinAt).sub (h3.mul_const (m y)).hasDerivWithinAt
  have hpos : ∀ y t, 0 ≤ t → 0 < V' y t := fun y t ht => by
    simp only [hV']
    rcases le_or_gt t c with htc | htc
    · rw [(hβ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)).2]
      have hdp := (hτd y (σ t) (hσb t ht).1 (hσb t ht).2).2
      rcases eq_or_lt_of_le (hσ01 t).1 with h | h
      · rw [← h]; simp
      · nlinarith [mul_pos hdp h, (hσ01 t).2]
    · rw [(hσc t htc.le).2]
      have hb := hβ01 ((t - c) / L)
      have : |β' ((t - c) / L) * (1 / L) * m y| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |β' ((t - c) / L) * (1 / L)| * |m y| ≤ (1 / L) * (L / 2) := by
              refine mul_le_mul ?_ (hmL y) (abs_nonneg _) (by positivity)
              rw [abs_of_nonneg (mul_nonneg hb.1 (by positivity))]
              calc β' ((t - c) / L) * (1 / L) ≤ 1 * (1 / L) :=
                    mul_le_mul_of_nonneg_right hb.2 (by positivity)
                _ = 1 / L := one_mul _
          _ = 1 / 2 := by field_simp
      linarith [le_abs_self (β' ((t - c) / L) * (1 / L) * m y)]
  have h0 : ∀ y, V y 0 = 0 := fun y => by
    simp only [hV]
    rw [hσid 0 (by positivity), (hβ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hL0.le)).1, hτ0]
    ring
  have hVt : ∀ y t, c + 3 * L ≤ t → V y t = t := fun y t ht => by
    simp only [hV, hm]
    rw [(hσc t (by linarith)).1, hβ1 _ (by rw [le_div_iff₀ hL0]; linarith)]
    ring
  have hcont : ∀ y, ContinuousOn (V y) (Ici 0) := fun y t ht =>
    (hd y t ht).continuousWithinAt
  have hmono : ∀ y, StrictMonoOn (V y) (Ici 0) := fun y =>
    strictMonoOn_of_deriv_pos (convex_Ici 0) (hcont y) fun t ht => by
      rw [interior_Ici] at ht
      rw [((hd y t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact hpos y t (le_of_lt ht)
  have hnn : ∀ y t, 0 ≤ t → 0 ≤ V y t := fun y t ht => by
    rw [← h0 y]; exact (hmono y).monotoneOn self_mem_Ici ht ht
  have hcoord : ContMDiff (𝓑 n) 𝓘(ℝ) ∞ (fun p : Y × EuclideanHalfSpace 1 => p.2.1 0) :=
    level_coord_smooth.comp contMDiff_snd
  have hT1 : ContMDiff (𝓑 n) 𝓘(ℝ) ∞
      (fun p : Y × EuclideanHalfSpace 1 => τ p.1 (σ (p.2.1 0))) := by
    have ha : ContMDiff (𝓑 n) (𝓑 n) ∞
        (fun p : Y × EuclideanHalfSpace 1 => (p.1, hp (σ (p.2.1 0)))) :=
      contMDiff_id.prodMap (contMDiff_hp_comp hσ fun t ht => (hσb t ht).1)
    have := g.contMDiffOn.comp_contMDiff ha fun p => hsrc p.1 _ (by
      rw [abs_of_nonneg (hσb _ p.2.2).1]; exact (hσb _ p.2.2).2.trans hcδ₀)
    exact (level_coord_smooth.comp contMDiff_snd).comp this
  have hT2 : ContMDiff (𝓑 n) 𝓘(ℝ) ∞ (fun p : Y × EuclideanHalfSpace 1 => τ p.1 s₀) := by
    have ha : ContMDiff (𝓑 n) (𝓑 n) ∞
        (fun p : Y × EuclideanHalfSpace 1 => (p.1, hp s₀)) :=
      contMDiff_fst.prodMk contMDiff_const
    have := g.contMDiffOn.comp_contMDiff ha fun p => hsrc p.1 _ (by
      rw [abs_of_nonneg hs₀b.1]; exact hs₀b.2.trans hcδ₀)
    exact (level_coord_smooth.comp contMDiff_snd).comp this
  have hF : ContMDiff (𝓑 n) 𝓘(ℝ) ∞ (fun p : Y × EuclideanHalfSpace 1 => V p.1 (p.2.1 0)) :=
    (hT1.add (hcoord.sub (hσ.contMDiff.comp hcoord))).sub
      (((hβ.comp ((contDiff_id.sub contDiff_const).div_const L)).contMDiff.comp hcoord).mul
        (hT2.sub contMDiff_const))
  obtain ⟨h, hh⟩ := step_exists_fibreDiffeo hL V V' (level_contMDiff_hp hF fun p => hnn _ _ p.2.2)
    hd hpos h0 fun y => ⟨c + 3 * L, hVt y⟩
  refine ⟨h, c + 3 * L, by positivity, by linarith, fun y t ht => ?_, c / 2, by positivity,
    fun y t ht => ?_⟩
  · rw [hh]
    simp only [hp_coord]
    rw [abs_of_nonneg (by linarith), hVt y t ht]
  · rw [hh]
    simp only [hp_coord]
    have e : V y |t| = (g (y, hp t)).2.1 0 := by
      simp only [hV]
      rw [hσid _ ht, (hβ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)).1]
      have : hp |t| = hp t := by rw [← hp_coord t, hp_of_coord]
      simp only [hτ, this]
      ring
    rw [e, hp_of_coord]

/-- two collars of one end match, given the inverse function theorem -/
theorem level_match (hL : LocalDiffeo.{u} n) : Match.{u} n :=
  step_match_of_step1 (level_step1 hL)

theorem match_ : LocalDiffeo.{u} n → Match.{u} n := level_match

end BordismConstruction
