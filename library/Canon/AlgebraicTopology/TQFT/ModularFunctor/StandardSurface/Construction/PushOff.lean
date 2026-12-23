import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UniformSpace.Uniformizable

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace PushOff

abbrev D : Type := Metric.closedBall (0 : ℂ) 1

/-- the centre of the disc -/
def o : D := ⟨0, by simp⟩

lemma max_pos' (z : ℂ) : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos

/-- radial clamp of ℂ onto the closed unit disc -/
def toD (z : ℂ) : D := ⟨z / ((max 1 ‖z‖ : ℝ) : ℂ), by
  rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (max_pos' z)]
  exact div_le_one_of_le₀ (le_max_right _ _) (max_pos' z).le⟩

lemma continuous_toD : Continuous toD := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    fun z => ?_
  exact_mod_cast (max_pos' z).ne'

lemma toD_coe (x : D) : toD x = x := by
  have : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  ext; simp [toD, max_eq_left this]

lemma toD_ne {z : ℂ} (hz : z ≠ 0) : toD z ≠ o := by
  intro h
  have := congrArg Subtype.val h
  simp only [toD, o] at this
  exact hz (by simpa [div_eq_zero_iff, (max_pos' z).ne'] using this)

lemma norm_toD {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(toD z : ℂ)‖ = ‖z‖ := by
  simp [toD, max_eq_left hz]

variable {X : Type} [TopologicalSpace X]

/-- a left inverse of d -/
def dinv (d : C(D, X)) : X → D := Function.invFun d

lemma d_dinv (d : C(D, X)) {x : X} (hx : x ∈ range d) : d (dinv d x) = x :=
  Function.invFun_eq hx

lemma dinv_d {d : C(D, X)} (hd : Function.Injective d) (y : D) : dinv d (d y) = y :=
  Function.leftInverse_invFun hd y

local instance : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

lemma isClosedEmbedding [T2Space X] {d : C(D, X)} (hd : Function.Injective d) :
    IsClosedEmbedding d :=
  d.continuous.isClosedEmbedding hd

lemma continuousOn_dinv [T2Space X] {d : C(D, X)} (hd : Function.Injective d) :
    ContinuousOn (dinv d) (range d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he := (isClosedEmbedding hd).isEmbedding
  have : (range d).domRestrict (dinv d) = he.toHomeomorph.symm := by
    funext x
    apply hd
    have h1 := he.toHomeomorph.apply_symm_apply x
    rw [Subtype.ext_iff] at h1
    simp only [domRestrict_apply]
    rw [d_dinv d x.2]
    exact h1.symm
  rw [this]; exact he.toHomeomorph.symm.continuous

lemma one_lt_rank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat

/-- a path from a to b avoiding 0 -/
def ell (a b : ℂ) : ℝ → ℂ :=
  if h : a ≠ 0 ∧ b ≠ 0 then
    ((isPathConnected_compl_singleton_of_one_lt_rank one_lt_rank (0 : ℂ)).joinedIn a h.1 b
      h.2).somePath.extend
  else fun _ => a

lemma path_spec {a b : ℂ} (P : Path a b) (hP : ∀ t, P t ∈ ({0}ᶜ : Set ℂ)) :
    Continuous P.extend ∧ P.extend 0 = a ∧ P.extend 1 = b ∧ ∀ s, P.extend s ≠ 0 := by
  refine ⟨P.continuous_extend, P.extend_zero, P.extend_one, fun s => ?_⟩
  have : P.extend s ∈ range P := P.extend_range ▸ mem_range_self s
  obtain ⟨t, ht⟩ := this
  rw [← ht]
  exact hP t

lemma ell_spec {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : Continuous (ell a b) ∧ ell a b 0 = a ∧
    ell a b 1 = b ∧ ∀ s, ell a b s ≠ 0 := by
  have h : a ≠ 0 ∧ b ≠ 0 := ⟨ha, hb⟩
  simp only [ell, dif_pos h]
  exact path_spec _ (JoinedIn.somePath_mem _)

/-- the radial push of the disc part of a loop onto the unit circle -/
def push (d : C(D, X)) (γ : C(Circle, X)) (q : I × Circle) : X :=
  if γ q.2 ∈ range d then
    d (toD ((1 - ((q.1 : ℝ) : ℂ)) * (dinv d (γ q.2) : ℂ) +
      ((q.1 : ℝ) : ℂ) * ((dinv d (γ q.2) : ℂ) / ((‖(dinv d (γ q.2) : ℂ)‖ : ℝ) : ℂ))))
  else γ q.2

lemma step2 [T2Space X] {d : C(D, X)} (hd : Function.Injective d)
    (hU : IsOpen (d '' {z | ‖(z : ℂ)‖ < 1})) (γ : C(Circle, X)) (hγ : ∀ w, γ w ≠ d o) :
    ∃ γ' : C(Circle, X), γ.Homotopic γ' ∧ ∀ w, γ' w ∉ d '' {z | ‖(z : ℂ)‖ < 1} := by
  set U := d '' {z : D | ‖(z : ℂ)‖ < 1} with hUdef
  have hUd : U ⊆ range d := image_subset_range _ _
  have hcl : IsClosed (range d) := (isClosedEmbedding hd).isClosed_range
  set S : Set (I × Circle) := {q | γ q.2 ∈ range d} with hSdef
  have hS : IsClosed S := hcl.preimage (γ.continuous.comp continuous_snd)
  set z : I × Circle → ℂ := fun q => (dinv d (γ q.2) : ℂ) with hzdef
  have hz : ContinuousOn z S := continuous_subtype_val.comp_continuousOn
    ((continuousOn_dinv hd).comp (γ.continuous.comp continuous_snd).continuousOn (fun q hq => hq))
  have hz0 : ∀ q ∈ S, z q ≠ 0 := by
    intro q hq h0
    apply hγ q.2
    rw [← d_dinv d hq]
    congr 1
    exact Subtype.ext h0
  have hz1 : ∀ q, ‖z q‖ ≤ 1 := fun q => mem_closedBall_zero_iff.mp (dinv d (γ q.2)).2
  have hnU : ∀ q ∈ S, γ q.2 ∉ U → ‖z q‖ = 1 := by
    intro q hq hqU
    refine le_antisymm (hz1 q) (not_lt.mp fun hlt => hqU ?_)
    exact ⟨dinv d (γ q.2), hlt, d_dinv d hq⟩
  have hcont : Continuous (push d γ) := by
    apply continuous_if
    · intro q hq
      rw [frontier_eq_closure_inter_closure, hS.closure_eq] at hq
      have hT : IsClosed {q : I × Circle | γ q.2 ∉ U} :=
        hU.isClosed_compl.preimage (γ.continuous.comp continuous_snd)
      have hsub : closure Sᶜ ⊆ {q | γ q.2 ∉ U} :=
        closure_minimal (fun q hq h => hq (hUd h)) hT
      have h1 := hnU q hq.1 (hsub hq.2)
      have he : (1 - ((q.1 : ℝ) : ℂ)) * z q + ((q.1 : ℝ) : ℂ) * (z q / ((‖z q‖ : ℝ) : ℂ)) =
          z q := by
        rw [h1]; push_cast; ring
      change d (toD ((1 - ((q.1 : ℝ) : ℂ)) * z q + ((q.1 : ℝ) : ℂ) *
        (z q / ((‖z q‖ : ℝ) : ℂ)))) = γ q.2
      rw [he, toD_coe, d_dinv d hq.1]
    · rw [hS.closure_eq]
      have hu : Continuous fun q : I × Circle => ((q.1 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hn : ContinuousOn (fun q => z q / ((‖z q‖ : ℝ) : ℂ)) S :=
        hz.div ((Complex.continuous_ofReal.comp continuous_norm).comp_continuousOn hz)
          fun q hq => by simpa using hz0 q hq
      exact d.continuous.comp_continuousOn (continuous_toD.comp_continuousOn
        (((continuous_const.sub hu).continuousOn.mul hz).add (hu.continuousOn.mul hn)))
    · exact (γ.continuous.comp continuous_snd).continuousOn
  let γ' : C(Circle, X) := ⟨fun w => push d γ (1, w),
    hcont.comp (Continuous.prodMk continuous_const continuous_id)⟩
  refine ⟨γ', ⟨⟨⟨push d γ, hcont⟩, fun w => ?_, fun w => rfl⟩⟩, fun w => ?_⟩
  · change push d γ (0, w) = γ w
    unfold push
    split_ifs with h
    · simp only [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [toD_coe, d_dinv d h]
    · rfl
  · change push d γ (1, w) ∉ U
    unfold push
    split_ifs with h
    · simp only [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add]
      rintro ⟨y, hy, hyd⟩
      have h0 : (dinv d (γ w) : ℂ) ≠ 0 := hz0 (0, w) h
      have hy' := hd hyd
      rw [hy'] at hy
      have hle : ‖(dinv d (γ w) : ℂ) / ((‖(dinv d (γ w) : ℂ)‖ : ℝ) : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr h0)]
      rw [mem_ofPred_eq, norm_toD hle.le, hle] at hy
      exact lt_irrefl _ hy
    · exact fun hU' => h (hUd hU')

/-- the interval [k, k + 1] meets the fibre of c over the centre -/
def bad (d : C(D, X)) (c : ℝ → X) (k : ℤ) : Prop := ∃ t ∈ Icc (k : ℝ) (k + 1), c t = d o

/-- vertex values, kept away from 0 -/
def zeta (d : C(D, X)) (c : ℝ → X) (k : ℤ) : ℂ :=
  if c k ∈ range d ∧ c k ≠ d o then (dinv d (c k) : ℂ) else 1

/-- on a bad interval, the straight-line homotopy to a path avoiding 0 -/
def piece (d : C(D, X)) (c : ℝ → X) (k : ℤ) (q : I × ℝ) : X :=
  if bad d c k then d (toD ((1 - ((q.1 : ℝ) : ℂ)) * (dinv d (c q.2) : ℂ) +
    ((q.1 : ℝ) : ℂ) * ell (zeta d c k) (zeta d c (k + 1)) (q.2 - k)))
  else c q.2

/-- the pieces glued along the integers -/
def glue (d : C(D, X)) (c : ℝ → X) (q : I × ℝ) : X := piece d c ⌊q.2⌋ q

lemma zeta_ne (d : C(D, X)) (c : ℝ → X) (k : ℤ) : zeta d c k ≠ 0 := by
  unfold zeta
  split_ifs with h
  · intro h0
    apply h.2
    rw [← d_dinv d h.1]
    congr 1
    exact Subtype.ext h0
  · exact one_ne_zero

lemma zeta_eq (d : C(D, X)) (c : ℝ → X) (k : ℤ) (h1 : c k ∈ range d) (h2 : c k ≠ d o) :
    zeta d c k = dinv d (c k) := if_pos ⟨h1, h2⟩

lemma mix_self (d : C(D, X)) {y : X} (hy : y ∈ range d) (u : ℂ) :
    d (toD ((1 - u) * (dinv d y : ℂ) + u * (dinv d y : ℂ))) = y := by
  rw [show (1 - u) * (dinv d y : ℂ) + u * (dinv d y : ℂ) = (dinv d y : ℂ) by ring, toD_coe,
    d_dinv d hy]

section step1
variable {d : C(D, X)} {c : ℝ → X}
  (hbad : ∀ k, bad d c k → ∀ t ∈ Icc (k : ℝ) (k + 1), c t ∈ range d)
include hbad

lemma piece_succ (k : ℤ) (u : I) :
    piece d c k (u, (k : ℝ) + 1) = piece d c (k + 1) (u, (k : ℝ) + 1) := by
  have hc : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have e1 : (k : ℝ) + 1 - k = 1 := by ring
  have e2 : (k : ℝ) + 1 - ((k + 1 : ℤ) : ℝ) = 0 := by rw [hc]; ring
  unfold piece
  by_cases hk : bad d c k <;> by_cases hk1 : bad d c (k + 1)
  · rw [if_pos hk, if_pos hk1, e1, e2, (ell_spec (zeta_ne d c k) (zeta_ne d c (k + 1))).2.2.1,
      (ell_spec (zeta_ne d c (k + 1)) (zeta_ne d c (k + 1 + 1))).2.1]
  · rw [if_pos hk, if_neg hk1, e1, (ell_spec (zeta_ne d c k) (zeta_ne d c (k + 1))).2.2.1]
    have hr : c ((k : ℝ) + 1) ∈ range d := hbad k hk _ ⟨by linarith, le_rfl⟩
    have hp : c ((k : ℝ) + 1) ≠ d o := fun h => hk1 ⟨(k : ℝ) + 1, by rw [hc]; simp, h⟩
    rw [zeta_eq d c _ (by rwa [hc]) (by rwa [hc]), hc, mix_self d hr]
  · rw [if_neg hk, if_pos hk1, e2, (ell_spec (zeta_ne d c (k + 1)) (zeta_ne d c (k + 1 + 1))).2.1]
    have hr : c ((k : ℝ) + 1) ∈ range d := hbad (k + 1) hk1 _ ⟨by rw [hc], by rw [hc]; linarith⟩
    have hp : c ((k : ℝ) + 1) ≠ d o := fun h => hk ⟨(k : ℝ) + 1, ⟨by linarith, le_rfl⟩, h⟩
    rw [zeta_eq d c _ (by rwa [hc]) (by rwa [hc]), hc, mix_self d hr]
  · rw [if_neg hk, if_neg hk1]

lemma glue_on (k : ℤ) (u : I) {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    glue d c (u, t) = piece d c k (u, t) := by
  unfold glue
  rcases ht.2.lt_or_eq with h | h
  · rw [show ⌊t⌋ = k from Int.floor_eq_iff.mpr ⟨ht.1, h⟩]
  · subst h
    rw [show ⌊(k : ℝ) + 1⌋ = k + 1 by exact_mod_cast Int.floor_intCast (k + 1),
      piece_succ hbad k u]

lemma continuousOn_piece [T2Space X] (hd : Function.Injective d) (hc : Continuous c) (k : ℤ) :
    ContinuousOn (piece d c k) (univ ×ˢ Icc (k : ℝ) (k + 1)) := by
  show ContinuousOn (fun q => piece d c k q) _
  by_cases hk : bad d c k
  · simp only [piece, if_pos hk]
    have hu : Continuous fun q : I × ℝ => ((q.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hz : ContinuousOn (fun q : I × ℝ => (dinv d (c q.2) : ℂ)) (univ ×ˢ Icc (k : ℝ) (k + 1)) :=
      continuous_subtype_val.comp_continuousOn ((continuousOn_dinv hd).comp
        (hc.comp continuous_snd).continuousOn (fun q hq => hbad k hk q.2 hq.2))
    have hl : Continuous fun q : I × ℝ => ell (zeta d c k) (zeta d c (k + 1)) (q.2 - k) :=
      (ell_spec (zeta_ne d c k) (zeta_ne d c (k + 1))).1.comp
        (continuous_snd.sub continuous_const)
    exact d.continuous.comp_continuousOn (continuous_toD.comp_continuousOn
      (((continuous_const.sub hu).continuousOn.mul hz).add (hu.mul hl).continuousOn))
  · simp only [piece, if_neg hk]
    exact (hc.comp continuous_snd).continuousOn

lemma continuous_glue [T2Space X] (hd : Function.Injective d) (hc : Continuous c) :
    Continuous (glue d c) := by
  have hon : ∀ k : ℤ, ContinuousOn (glue d c) (univ ×ˢ Icc (k : ℝ) (k + 1)) := fun k =>
    (continuousOn_piece hbad hd hc k).congr fun q hq => glue_on hbad k q.1 hq.2
  rw [continuous_iff_continuousAt]
  intro q
  have h2 := (hon (⌊q.2⌋ - 1)).union_of_isClosed (hon ⌊q.2⌋) (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  apply h2.continuousAt
  have hl : (⌊q.2⌋ : ℝ) - 1 < q.2 := by linarith [Int.floor_le q.2]
  have hr : q.2 < (⌊q.2⌋ : ℝ) + 1 := Int.lt_floor_add_one q.2
  apply Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds hl hr))
  rintro ⟨u, t⟩ ⟨-, ht⟩
  rcases le_total t ⌊q.2⌋ with h | h
  · left
    exact ⟨trivial, by push_cast; exact ⟨by linarith [ht.1], by linarith⟩⟩
  · right
    exact ⟨trivial, h, ht.2.le⟩

lemma glue_zero (t : ℝ) : glue d c (0, t) = c t := by
  unfold glue piece
  split_ifs with hk
  · simp only [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [toD_coe, d_dinv d (hbad _ hk t ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩)]
  · rfl

omit hbad in
lemma glue_one (hd : Function.Injective d) (t : ℝ) : glue d c (1, t) ≠ d o := by
  unfold glue piece
  split_ifs with hk
  · simp only [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add]
    exact fun h => toD_ne ((ell_spec (zeta_ne d c _) (zeta_ne d c _)).2.2.2 _) (hd h)
  · exact fun h => hk ⟨t, ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩, h⟩

omit hbad in
lemma glue_periodic {N : ℕ} (hper : ∀ t, c (t + N) = c t) (u : I) (t : ℝ) :
    glue d c (u, t + N) = glue d c (u, t) := by
  have hb : ∀ k : ℤ, bad d c (k + N) ↔ bad d c k := by
    intro k
    constructor
    · rintro ⟨s, hs, h⟩
      refine ⟨s - N, ?_, by rw [← hper (s - N), sub_add_cancel]; exact h⟩
      push_cast at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rintro ⟨s, hs, h⟩
      refine ⟨s + N, ?_, by rw [hper]; exact h⟩
      push_cast
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hz : ∀ k : ℤ, zeta d c (k + N) = zeta d c k := by
    intro k
    unfold zeta
    rw [show ((k + N : ℤ) : ℝ) = (k : ℝ) + N by push_cast; ring, hper]
  have hf : ⌊t + N⌋ = ⌊t⌋ + N := Int.floor_add_natCast t N
  unfold glue piece
  simp only [hf, hb, hper]
  rw [show ⌊t⌋ + (N : ℤ) + 1 = ⌊t⌋ + 1 + N by ring, hz, hz,
    show t + (N : ℝ) - ((⌊t⌋ + (N : ℤ) : ℤ) : ℝ) = t - ⌊t⌋ by push_cast; ring]

end step1

lemma descend {N : ℕ} (hN : 0 < N) (G : C(I × ℝ, X)) (hG : ∀ u t, G (u, t + N) = G (u, t)) :
    ∃ H : C(I × Circle, X), ∀ u t, H (u, Circle.exp (2 * π / N * t)) = G (u, t) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hc : (2 * π / N : ℝ) ≠ 0 := by positivity
  set Q : I × ℝ → I × Circle := fun q => (q.1, Circle.exp (2 * π / N * q.2)) with hQdef
  have hQc : Continuous Q :=
    continuous_fst.prodMk (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))
  have hQo : IsOpenMap Q := IsOpenMap.id.prodMap
    (isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ _ hc).isOpenMap)
  have hQs : Function.Surjective Q := by
    rintro ⟨u, w⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective w
    refine ⟨(u, s / (2 * π / N)), ?_⟩
    simp only [hQdef, mul_div_cancel₀ _ hc, hs]
  set Qc : C(I × ℝ, I × Circle) := ⟨Q, hQc⟩
  have hQ : Topology.IsQuotientMap Qc := hQo.isQuotientMap hQc hQs
  have hf : Function.FactorsThrough G Qc := by
    rintro ⟨u, s⟩ ⟨u', s'⟩ h
    simp only [Qc, ContinuousMap.coe_mk, hQdef, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h2
    have hs : s = s' + m * N := by
      apply mul_left_cancel₀ hc
      rw [hm, mul_add]
      field_simp
    have hper : Function.Periodic (fun t => G (u, t)) N := fun t => hG u t
    have := hper.int_mul m s'
    rw [hs]
    exact this
  refine ⟨hQ.lift G hf, fun u t => ?_⟩
  exact congrArg (fun F : C(I × ℝ, X) => F (u, t)) (hQ.lift_comp G hf)

lemma lebesgue [T2Space X] {d : C(D, X)} (hU : IsOpen (d '' {z | ‖(z : ℂ)‖ < 1}))
    (γ : C(Circle, X)) : ∃ N : ℕ, 0 < N ∧ ∀ k : ℤ,
      bad d (fun t => γ (Circle.exp (2 * π / N * t))) k →
      ∀ t ∈ Icc (k : ℝ) (k + 1), γ (Circle.exp (2 * π / N * t)) ∈ range d := by
  set c₀ : ℝ → X := fun s => γ (Circle.exp (2 * π * s)) with hc₀def
  have hc₀ : Continuous c₀ := by fun_prop
  have hper : ∀ s (m : ℤ), c₀ (s + m) = c₀ s := by
    intro s m
    simp only [hc₀def]
    congr 1
    rw [Circle.exp_eq_exp]
    exact ⟨m, by ring⟩
  set O : Bool → Set ℝ := fun b =>
    if b then c₀ ⁻¹' (d '' {z | ‖(z : ℂ)‖ < 1}) else c₀ ⁻¹' {d o}ᶜ with hOdef
  have hO : ∀ b, IsOpen (O b) := by
    intro b
    cases b
    · exact isOpen_compl_singleton.preimage hc₀
    · exact hU.preimage hc₀
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ b, O b := by
    intro s _
    by_cases h : c₀ s = d o
    · refine mem_iUnion.mpr ⟨true, ?_⟩
      simp only [hOdef, if_true, mem_preimage]
      exact ⟨o, by simp [o], h.symm⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hO hcov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, n.succ_pos, fun k hk t ht => ?_⟩
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hn' : 1 / N < δ := by rw [hNdef]; push_cast; exact hn
  set m := ⌊(k : ℝ) / N⌋
  set x := (k : ℝ) / N - m with hxdef
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨b, hb⟩ := hball x hx
  have key : ∀ s ∈ Icc (k : ℝ) (k + 1),
      γ (Circle.exp (2 * π / N * s)) = c₀ (s / N - m) ∧ s / N - m ∈ Metric.ball x δ := by
    intro s hs
    constructor
    · rw [sub_eq_add_neg, ← Int.cast_neg, hper]
      simp only [hc₀def]
      congr 2
      ring
    · rw [Metric.mem_ball, Real.dist_eq]
      have : s / N - m - x = (s - k) / N := by rw [hxdef]; ring
      rw [this, abs_of_nonneg (div_nonneg (by linarith [hs.1]) hNpos.le)]
      calc (s - k) / N ≤ 1 / N := div_le_div_of_nonneg_right (by linarith [hs.2]) hNpos.le
        _ < δ := hn'
  cases b
  · exfalso
    obtain ⟨s, hs, hsp⟩ := hk
    have h1 := hb (key s hs).2
    simp only [hOdef] at h1
    exact h1 ((key s hs).1 ▸ hsp)
  · have h1 := hb (key t ht).2
    simp only [hOdef, if_true, mem_preimage] at h1
    rw [(key t ht).1]
    exact image_subset_range _ _ h1

lemma step1 [T2Space X] {d : C(D, X)} (hd : Function.Injective d)
    (hU : IsOpen (d '' {z | ‖(z : ℂ)‖ < 1})) (γ : C(Circle, X)) :
    ∃ γ₁ : C(Circle, X), γ.Homotopic γ₁ ∧ ∀ w, γ₁ w ≠ d o := by
  obtain ⟨N, hN, hbad⟩ := lebesgue hU γ
  have hc : (2 * π / N : ℝ) ≠ 0 := by positivity
  set c : ℝ → X := fun t => γ (Circle.exp (2 * π / N * t)) with hcdef
  have hcc : Continuous c := by fun_prop
  have hper : ∀ t, c (t + N) = c t := by
    intro t
    simp only [hcdef]
    congr 1
    rw [Circle.exp_eq_exp]
    exact ⟨1, by field_simp; ring⟩
  obtain ⟨H, hH⟩ := descend hN ⟨glue d c, continuous_glue hbad hd hcc⟩
    (fun u t => glue_periodic hper u t)
  have hsurj : ∀ w : Circle, ∃ t, Circle.exp (2 * π / N * t) = w := by
    intro w
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    exact ⟨s / (2 * π / N), by rw [mul_div_cancel₀ _ hc]⟩
  refine ⟨⟨fun w => H (1, w), by fun_prop⟩, ⟨⟨H, fun w => ?_, fun w => rfl⟩⟩, fun w => ?_⟩
  · obtain ⟨t, rfl⟩ := hsurj w
    change H (0, _) = _
    rw [hH]
    exact glue_zero hbad t
  · obtain ⟨t, rfl⟩ := hsurj w
    change H (1, _) ≠ d o
    rw [hH]
    exact glue_one hd t

end PushOff

theorem pushOff : PushOff := by
  intro X _ _ d hd hU γ
  obtain ⟨γ₁, h1, hγ₁⟩ := PushOff.step1 hd hU γ
  obtain ⟨γ', h2, hγ'⟩ := PushOff.step2 hd hU γ₁ hγ₁
  exact ⟨γ', h1.trans h2, hγ'⟩

end StandardSurfaceConstruction

end
