/-
The end of a finite regular covering of a space with a product end.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.ProdMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# The end of a covering

Let `q : B → U` be a regular covering with finite group, and let `U` have a proper height whose
values above one form a product `M × Ioi 1`.  Then `B` has the end `L × ℝ`, `L` the part over
`M × {2}`, by an equivariant open embedding with closed tails and compact cores.

## Main results

* `CassonGordon.coverFibre`, `CassonGordon.exists_coverEnd`.
-/

open Set Topology unitInterval

noncomputable section

namespace CassonGordon

variable {U B M G : Type} [TopologicalSpace U] [TopologicalSpace B] [TopologicalSpace M]
  [Group G] [MulAction G B] {q : C(B, U)} (hq : IsQuotientCoveringMap q G)

/-- The part of a regular covering over the image of a map, with the action of the group. -/
def coverFibre (i : M → U) : SubMulAction G B where
  carrier := q ⁻¹' range i
  smul_mem' g _ h := by
    rwa [mem_preimage, hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩]

/-- The line as the heights above one. -/
def lineHeight : ℝ ≃ₜ ↥(Ioi (1 : ℝ)) where
  toFun t := ⟨1 + Real.exp t, lt_add_of_pos_right 1 (Real.exp_pos t)⟩
  invFun x := Real.log (x - 1)
  left_inv t := by simp
  right_inv x := Subtype.ext (by simp [Real.exp_log (sub_pos.2 x.2)])
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.log (by fun_prop) fun x => (sub_pos.2 x.2).ne'

variable (Φ : C(M × ↥(Ioi (1 : ℝ)), U))

/-- The middle section of the product end. -/
def endSection : C(M, U) :=
  Φ.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M ⟨2, mem_Ioi.2 one_lt_two⟩))

theorem lineHeight_zero : lineHeight 0 = ⟨2, mem_Ioi.2 one_lt_two⟩ :=
  Subtype.ext (by show (1 : ℝ) + Real.exp 0 = 2; rw [Real.exp_zero]; norm_num)

include hq in
/-- **The end of the covering.**  See the module docstring. -/
theorem exists_coverEnd [Finite G] [CompactSpace M] {n : U → ℝ} (hn : Continuous n)
    (hcpt : ∀ r, IsCompact (n ⁻¹' Iic r)) (hΦ : IsOpenEmbedding Φ) (hnΦ : ∀ a, n (Φ a) = a.2)
    (hΦr : range Φ = n ⁻¹' Ioi 1) :
    ∃ (m : C(↥(coverFibre hq (endSection Φ)), M))
      (e : C(↥(coverFibre hq (endSection Φ)) × ℝ, B)),
      IsOpenEmbedding e ∧ IsCoveringMap m ∧ CompactSpace ↥(coverFibre hq (endSection Φ)) ∧
      (∀ x : ↥(coverFibre hq (endSection Φ)), e (x, 0) = (x : B)) ∧
      (∀ x : ↥(coverFibre hq (endSection Φ)), q (x : B) = endSection Φ (m x)) ∧
      (∀ x t, q (e (x, t)) = Φ (m x, lineHeight t)) ∧
      (∀ (g : G) x t, e (g • x, t) = g • e (x, t)) ∧
      range e = q ⁻¹' (n ⁻¹' Ioi 1) ∧ (∀ t, IsClosed (e '' (univ ×ˢ Ici t))) ∧
      ∀ t, IsCompact (e '' (univ ×ˢ Ioi t))ᶜ := by
  have := hq.toContinuousConstSMul
  have hcov := hq.isCoveringMap
  have hi : IsEmbedding (endSection Φ) := hΦ.isEmbedding.comp (isEmbedding_prodMkLeft _)
  let mh : M ≃ₜ ↥(range (endSection Φ)) := hi.toHomeomorph
  have hres : IsCoveringMap ((range (endSection Φ)).restrictPreimage q) :=
    hcov.restrictPreimage _
  let m : C(↥(coverFibre hq (endSection Φ)), M) :=
    ⟨fun x => mh.symm ((range (endSection Φ)).restrictPreimage q ⟨x.1, x.2⟩),
      mh.symm.continuous.comp (hres.continuous.comp (continuous_id.congr fun _ => rfl))⟩
  have hm : IsCoveringMap m := hres.homeomorph_comp mh.symm
  have hmq : ∀ x : ↥(coverFibre hq (endSection Φ)),
      q (x : B) = endSection Φ (m x) := fun x =>
    (congrArg Subtype.val (mh.apply_symm_apply ⟨q x.1, x.2⟩)).symm
  have hqg : ∀ (g : G) (b : B), q (g • b) = q b := fun g b =>
    hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hmg : ∀ (g : G) x, m (g • x) = m x := fun g x => hi.injective (by
    rw [← hmq, ← hmq]
    exact hqg g x.1)
  -- lift the slide along the end
  let H : C(I × (↥(coverFibre hq (endSection Φ)) × ℝ), U) :=
    Φ.comp ⟨fun a => (m a.2.1, lineHeight ((a.1 : ℝ) * a.2.2)), by fun_prop⟩
  let f₀ : C(↥(coverFibre hq (endSection Φ)) × ℝ, B) :=
    ⟨fun a => (a.1 : B), continuous_subtype_val.comp continuous_fst⟩
  have hH0 : ∀ a, H (0, a) = q (f₀ a) := fun a => by
    show Φ (m a.1, lineHeight (((0 : I) : ℝ) * a.2)) = q (a.1 : B)
    rw [Set.Icc.coe_zero, zero_mul, lineHeight_zero, hmq]
    rfl
  let L := hcov.liftHomotopy H f₀ hH0
  have hL : ∀ t a, q (L (t, a)) = H (t, a) := fun t a =>
    congrFun (hcov.liftHomotopy_lifts H f₀ hH0) (t, a)
  have hL0 : ∀ a, L (0, a) = (a.1 : B) := hcov.liftHomotopy_zero H f₀ hH0
  let e : C(↥(coverFibre hq (endSection Φ)) × ℝ, B) :=
    L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hqe : ∀ x t, q (e (x, t)) = Φ (m x, lineHeight t) := fun x t => by
    show q (L (1, (x, t))) = _
    rw [hL]
    show Φ (m x, lineHeight (((1 : I) : ℝ) * t)) = _
    rw [Set.Icc.coe_one, one_mul]
  -- lifts of one slide that agree somewhere agree
  have huniq : ∀ (u : C(I, B)) a, q ∘ u = (fun t => H (t, a)) → ∀ t₀, u t₀ = L (t₀, a) →
      ∀ t, u t = L (t, a) := fun u a hu t₀ h t =>
    congrFun (hcov.eq_of_comp_eq u.continuous
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (hu.trans (funext fun s => (hL s a).symm)) t₀ h) t
  have he0 : ∀ x : ↥(coverFibre hq (endSection Φ)), e (x, 0) = (x : B) := fun x => by
    refine (huniq (ContinuousMap.const I (x : B)) (x, 0) (funext fun s => ?_) 0
      (hL0 (x, 0)).symm 1).symm
    show q (x : B) = Φ (m x, lineHeight ((s : ℝ) * 0))
    rw [mul_zero, lineHeight_zero, hmq]
    rfl
  have heg : ∀ (g : G) x t, e (g • x, t) = g • e (x, t) := fun g x t => by
    refine (huniq ⟨fun s => g • L (s, (x, t)), by fun_prop⟩ (g • x, t) (funext fun s => ?_) 0
      ?_ 1).symm
    · show q (g • L (s, (x, t))) = Φ (m (g • x), lineHeight ((s : ℝ) * t))
      rw [hqg, hL, hmg]
      rfl
    · show g • L (0, (x, t)) = L (0, (g • x, t))
      rw [hL0, hL0]
      rfl
  have hloc : IsLocalHomeomorph e := by
    refine IsLocalHomeomorph.of_comp (g := q) ?_ hcov.isLocalHomeomorph e.continuous
    have h : q ∘ e = Φ ∘ Prod.map m lineHeight := funext fun a => hqe a.1 a.2
    rw [h]
    exact hΦ.isLocalHomeomorph.comp
      (hm.prodMap (IsCoveringMap.id.homeomorph_comp lineHeight)).isLocalHomeomorph
  have hinj : Function.Injective e := by
    intro a a' h
    obtain ⟨x, t⟩ := a
    obtain ⟨x', t'⟩ := a'
    have h1 := hΦ.injective ((hqe x t).symm.trans ((congrArg q h).trans (hqe x' t')))
    obtain ⟨hm', ht⟩ := Prod.mk.inj h1
    obtain rfl := lineHeight.injective ht
    have h2 := huniq ⟨fun s => L (s, (x, t)), L.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ (x', t) (funext fun s => by
          show q (L (s, (x, t))) = Φ (m x', lineHeight ((s : ℝ) * t))
          rw [hL]
          show Φ (m x, _) = _
          rw [hm']) 1 h 0
    exact Prod.ext (Subtype.ext ((hL0 (x, t)).symm.trans (h2.trans (hL0 (x', t))))) rfl
  have hrange : range e = q ⁻¹' (n ⁻¹' Ioi 1) := by
    ext b
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      show 1 < n (q (e (x, t)))
      rw [hqe, hnΦ]
      exact (lineHeight t).2
    · intro hb
      obtain ⟨⟨y, τ⟩, hτ⟩ : q b ∈ range Φ := hΦr ▸ hb
      let t := lineHeight.symm τ
      have htτ : lineHeight t = τ := lineHeight.apply_symm_apply τ
      let γ : C(I, U) := Φ.comp
        ⟨fun s => (y, lineHeight ((unitInterval.symm s : ℝ) * t)), by fun_prop⟩
      have hγ : γ 0 = q b := by
        show Φ (y, lineHeight ((unitInterval.symm 0 : ℝ) * t)) = q b
        rw [unitInterval.symm_zero, Set.Icc.coe_one, one_mul, htτ, hτ]
      let v := hcov.liftPath γ b hγ
      have hv : ∀ s, q (v s) = γ s := congrFun (hcov.liftPath_lifts γ b hγ)
      have hv1 : q (v 1) = endSection Φ y := by
        rw [hv]
        show Φ (y, lineHeight ((unitInterval.symm 1 : ℝ) * t)) = _
        rw [unitInterval.symm_one, Set.Icc.coe_zero, zero_mul, lineHeight_zero]
        rfl
      let x : ↥(coverFibre hq (endSection Φ)) := ⟨v 1, y, hv1.symm⟩
      have hxy : m x = y := hi.injective ((hmq x).symm.trans hv1)
      refine ⟨(x, t), ((huniq (v.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) (x, t)
        (funext fun s => ?_) 0 ?_ 1).symm.trans ?_)⟩
      · show q (v (unitInterval.symm s)) = Φ (m x, lineHeight ((s : ℝ) * t))
        rw [hv, hxy]
        show Φ (y, lineHeight ((unitInterval.symm (unitInterval.symm s) : ℝ) * t)) = _
        rw [unitInterval.symm_symm]
      · show v (unitInterval.symm 0) = L (0, (x, t))
        rw [unitInterval.symm_zero, hL0]
      · show v (unitInterval.symm 1) = b
        rw [unitInterval.symm_one]
        exact hcov.liftPath_zero γ b hγ
  have hemb : IsOpenEmbedding e := IsOpenEmbedding.of_continuous_injective_isOpenMap
    e.continuous hinj hloc.isOpenMap
  have htail : ∀ (S : Set ℝ) (b : B), b ∈ e '' (univ ×ˢ S) ↔
      1 < n (q b) ∧ Real.log (n (q b) - 1) ∈ S := fun S b => by
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [hqe, hnΦ]
      exact ⟨(lineHeight t).2, by rw [show ((lineHeight t : ℝ)) = 1 + Real.exp t from rfl]; simpa⟩
    · rintro ⟨hb, hS⟩
      obtain ⟨⟨x, t⟩, rfl⟩ : b ∈ range e := hrange ▸ hb
      refine ⟨(x, t), ⟨mem_univ _, ?_⟩, rfl⟩
      rw [hqe, hnΦ, show ((lineHeight t : ℝ)) = 1 + Real.exp t from rfl] at hS
      simpa using hS
  have hIci : ∀ t, e '' (univ ×ˢ Ici t) = (n ∘ q) ⁻¹' Ici (1 + Real.exp t) := fun t => by
    ext b
    rw [htail]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
    · have := (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log (sub_pos.2 h1))
      show 1 + Real.exp t ≤ n (q b)
      linarith
    · have h' : 1 + Real.exp t ≤ n (q b) := h
      have h1 : 1 < n (q b) := (lt_add_of_pos_right 1 (Real.exp_pos t)).trans_le h'
      exact ⟨h1, by rw [mem_Ici, Real.le_log_iff_exp_le (sub_pos.2 h1)]; linarith⟩
  have hproper : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨q.continuous, hq.isClosedMap_of_finite, fun y => by
      by_cases hy : (q ⁻¹' {y}).Nonempty
      · obtain ⟨b, hb⟩ := hy
        refine ((finite_range fun g : G => g • b).subset fun b' hb' => ?_).isCompact
        exact hq.apply_eq_iff_mem_orbit.1 ((hb' : q b' = y).trans (hb : q b = y).symm)
      · rw [not_nonempty_iff_eq_empty.1 hy]
        exact isCompact_empty⟩
  refine ⟨m, e, hemb, hm, ?_, he0, hmq, hqe, heg, hrange,
    fun t => hIci t ▸ isClosed_Ici.preimage (hn.comp q.continuous), fun t => ?_⟩
  · exact isCompact_iff_compactSpace.1
      (hproper.isCompact_preimage (isCompact_range (endSection Φ).continuous))
  · have h : (e '' (univ ×ˢ Ioi t))ᶜ = q ⁻¹' (n ⁻¹' Iic (1 + Real.exp t)) := by
      ext b
      rw [mem_compl_iff, htail, not_and, mem_preimage, mem_preimage, mem_Iic, mem_Ioi, not_lt]
      refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h h1 => ?_⟩
      · have h1 : 1 < n (q b) := (lt_add_of_pos_right 1 (Real.exp_pos t)).trans hlt
        have := (Real.log_le_iff_le_exp (sub_pos.2 h1)).1 (h h1)
        linarith
      · rw [Real.log_le_iff_le_exp (sub_pos.2 h1)]
        linarith
    rw [h]
    exact hproper.isCompact_preimage (hcpt _)

end CassonGordon

end
