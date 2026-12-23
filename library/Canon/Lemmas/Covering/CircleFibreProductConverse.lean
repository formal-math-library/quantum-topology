/-
Every infinite cyclic covering of a paracompact Hausdorff space is a fibre product with the line.
-/
import Canon.Lemmas.Covering.CircleFibreProduct
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Infinite cyclic coverings are fibre products with the line

Let `p : E → X` be a covering map onto `X` from a connected space whose fibres are the orbits of
the powers of a homeomorphism `t` of infinite order. Over a paracompact Hausdorff base, `E` is the
fibre product of a continuous map `φ : X → ℝ / ℤ` with the quotient map of the line, by a
homeomorphism over `X` that carries `t` to the up shift `(x, r) ↦ (x, r + 1)`. This is the
converse of the construction of `Canon.Lemmas.Covering.CircleFibreProduct`. No definition of the
library is used.

The proof builds a height function: a continuous `u : E → ℝ` with `u (t e) = u e + 1`. Every
point of `E` has an open neighbourhood `U` that its translates by the powers of `t` do not meet;
over the open set `p '' U` of the base the total space is the disjoint union of the sheets
`t ^ n '' U`, and the sheet index is locally constant there and grows by one along `t`. A
partition of unity on the base subordinate to the sets `p '' U` averages the sheet indices to `u`.
The map `φ` is `u` modulo `1`, which is constant on the fibres of `p`, and the homeomorphism is
`e ↦ (p e, u e)`.

## Main results

* `IsCoveringMap.sheetIndex`: the sheet index, with `IsCoveringMap.sheetIndex_eq`,
  `IsCoveringMap.sheetIndex_apply` and `IsCoveringMap.eventually_sheetIndex_eq`.
* `IsCoveringMap.exists_continuous_apply_eq_add_one`: the height function.
* `IsCoveringMap.exists_pullback_homeomorph`: the covering is a fibre product with the line.
-/

open Topology Function Set

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-! ### Sheets and the sheet index -/

/-- Every point of the total space of a covering map from a connected space, whose fibres are
the orbits of the powers of a homeomorphism `t` of infinite order, has an open neighbourhood
that no power of `t` other than the identity maps to a set meeting it. -/
theorem exists_isOpen_forall_zpow_mem (hp : IsCoveringMap p) [PreconnectedSpace E]
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) (e : E) :
    ∃ U : Set E, IsOpen U ∧ e ∈ U ∧ ∀ n : ℤ, ∀ a ∈ U, (t ^ n) a ∈ U → n = 0 := by
  obtain ⟨U, hU, heU, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective e
  refine ⟨U, hU, heU, fun n a haU hna => ?_⟩
  have hfix : (t ^ n) a = a := hinj hna haU (t.apply_zpow_eq_of_apply_eq_iff hfib n a)
  exact hinf n (hp.eq_one_of_apply_eq (t.apply_zpow_eq_of_apply_eq_iff hfib n) hfix)

/-- The sheet index of a point `e` with respect to a set `U` and a homeomorphism `t`: an integer
`n` such that `e` lies in the translate of `U` by `t ^ n`, that is, `t ^ (-n)` carries `e` into
`U`; it is `0` when there is none. When the translates of `U` are pairwise disjoint, it is the
only such integer (`IsCoveringMap.sheetIndex_eq`). -/
noncomputable def sheetIndex (t : E ≃ₜ E) (U : Set E) (e : E) : ℤ :=
  open Classical in if h : ∃ n : ℤ, (t ^ (-n)) e ∈ U then h.choose else 0

/-- When no power of `t` other than the identity maps `U` to a set meeting `U`, the sheet index
of a point of the translate of `U` by `t ^ n` is `n`. -/
theorem sheetIndex_eq {U : Set E} (hU : ∀ n : ℤ, ∀ a ∈ U, (t ^ n) a ∈ U → n = 0) {e : E} {n : ℤ}
    (hn : (t ^ (-n)) e ∈ U) : sheetIndex t U e = n := by
  have h : ∃ m : ℤ, (t ^ (-m)) e ∈ U := ⟨n, hn⟩
  rw [sheetIndex, dif_pos h]
  have hm := h.choose_spec
  have h1 : (t ^ (n - h.choose)) ((t ^ (-n)) e) = (t ^ (-h.choose)) e := by
    have h0 : n - h.choose + -n = -h.choose := by ring
    rw [← Homeomorph.mul_apply, ← zpow_add, h0]
  have h2 := hU (n - h.choose) _ hn (by rw [h1]; exact hm)
  omega

/-- The sheet index grows by one along `t`, at the points that lie in a translate of `U`. -/
theorem sheetIndex_apply {U : Set E} (hU : ∀ n : ℤ, ∀ a ∈ U, (t ^ n) a ∈ U → n = 0) {e : E}
    (he : ∃ n : ℤ, (t ^ (-n)) e ∈ U) : sheetIndex t U (t e) = sheetIndex t U e + 1 := by
  obtain ⟨n, hn⟩ := he
  rw [sheetIndex_eq hU hn]
  refine sheetIndex_eq hU ?_
  have h1 : (t ^ (-(n + 1))) (t e) = (t ^ (-n)) e := by
    have h2 : t e = (t ^ (1 : ℤ)) e := by rw [zpow_one]
    have h0 : -(n + 1) + 1 = -n := by ring
    rw [h2, ← Homeomorph.mul_apply, ← zpow_add, h0]
  rw [h1]
  exact hn

/-- The sheet index is locally constant on the translates of an open set `U`. -/
theorem eventually_sheetIndex_eq {U : Set E} (hUo : IsOpen U)
    (hU : ∀ n : ℤ, ∀ a ∈ U, (t ^ n) a ∈ U → n = 0) {e : E} {n : ℤ} (hn : (t ^ (-n)) e ∈ U) :
    ∀ᶠ e' in 𝓝 e, sheetIndex t U e' = n := by
  filter_upwards [(hUo.preimage (t ^ (-n)).continuous).mem_nhds hn] with e' he'
  exact sheetIndex_eq hU he'

omit [TopologicalSpace X] in
/-- A point over the image of `U` lies in a translate of `U`, when the fibres of `p` are the
orbits of the powers of `t`. -/
theorem exists_zpow_neg_mem_of_mem_image
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e') {U : Set E} {e : E}
    (he : p e ∈ p '' U) : ∃ n : ℤ, (t ^ (-n)) e ∈ U := by
  obtain ⟨a, haU, hae⟩ := he
  obtain ⟨n, hn⟩ := (hfib a e).1 hae
  refine ⟨n, ?_⟩
  rw [← hn, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  exact haU

/-! ### The height function -/

/-- **The height function of an infinite cyclic covering.** Let `p : E → X` be a covering map
onto a paracompact normal space from a connected space, whose fibres are the orbits of the powers
of a homeomorphism `t` of infinite order. There is a continuous real function `u` on `E` that
grows by one along `t`. -/
theorem exists_continuous_apply_eq_add_one [NormalSpace X] [ParacompactSpace X]
    (hp : IsCoveringMap p) (hs : Function.Surjective p) [PreconnectedSpace E]
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) :
    ∃ u : C(E, ℝ), ∀ e, u (t e) = u e + 1 := by
  choose U hUo hUmem hUd using fun e => exists_isOpen_forall_zpow_mem hp hfib hinf e
  have hW : ∀ i, IsOpen (p '' U i) := fun i => hp.isLocalHomeomorph.isOpenMap _ (hUo i)
  have hcover : (univ : Set X) ⊆ ⋃ i, p '' U i := fun x _ => by
    obtain ⟨e, rfl⟩ := hs x
    exact mem_iUnion.2 ⟨e, e, hUmem e, rfl⟩
  obtain ⟨ρ, hρ⟩ :=
    PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i => p '' U i) hW hcover
  let f : E → E → ℝ := fun i e => ρ i (p e) * (sheetIndex t (U i) e : ℝ)
  have hf : ∀ i e, f i e = ρ i (p e) * (sheetIndex t (U i) e : ℝ) := fun _ _ => rfl
  have hfc : ∀ i, Continuous (f i) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro e
    by_cases he : p e ∈ p '' U i
    · obtain ⟨n, hn⟩ := exists_zpow_neg_mem_of_mem_image hfib he
      have hev : (fun e' => ρ i (p e') * (n : ℝ)) =ᶠ[𝓝 e] f i := by
        filter_upwards [eventually_sheetIndex_eq (hUo i) (hUd i) hn] with e' he'
        rw [hf, he']
      exact ((((ρ i).continuous.comp hp.continuous).mul continuous_const).continuousAt).congr hev
    · have h1 : p e ∉ tsupport (ρ i) := fun h => he (hρ i h)
      have h2 : ∀ᶠ x in 𝓝 (p e), ρ i x = 0 := by
        filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds h1] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      have hev : (fun _ : E => (0 : ℝ)) =ᶠ[𝓝 e] f i := by
        filter_upwards [hp.continuous.continuousAt h2] with e' he'
        rw [hf, he', zero_mul]
      exact continuousAt_const.congr hev
  have hlf : LocallyFinite fun i => support (f i) := by
    refine (ρ.locallyFinite.preimage_continuous hp.continuous).subset fun i e he h0 => he ?_
    rw [hf, h0, zero_mul]
  refine ⟨⟨fun e => ∑ᶠ i, f i e, continuous_finsum hfc hlf⟩, fun e => ?_⟩
  have hpt : p (t e) = p e := by
    have h := t.apply_zpow_eq_of_apply_eq_iff hfib 1 e
    rwa [zpow_one] at h
  have hterm : ∀ i, f i (t e) = f i e + ρ i (p e) := by
    intro i
    rw [hf, hf, hpt]
    by_cases h0 : ρ i (p e) = 0
    · rw [h0, zero_mul, zero_mul, zero_add]
    · have hmem : p e ∈ p '' U i := hρ i (subset_tsupport _ h0)
      rw [sheetIndex_apply (hUd i) (exists_zpow_neg_mem_of_mem_image hfib hmem)]
      push_cast
      ring
  have hfin1 : (support fun i => f i e).Finite := hlf.point_finite e
  have hfin2 : (support fun i => ρ i (p e)).Finite := ρ.locallyFinite.point_finite (p e)
  change ∑ᶠ i, f i (t e) = ∑ᶠ i, f i e + 1
  rw [finsum_congr hterm, finsum_add_distrib hfin1 hfin2, ρ.sum_eq_one (mem_univ _)]

/-! ### The covering as a fibre product -/

/-- **Every infinite cyclic covering is a fibre product with the line.** Let `p : E → X` be a
covering map onto a paracompact Hausdorff space from a path connected space, whose fibres are
the orbits of the powers of a homeomorphism `t` of infinite order. There are a continuous map
`φ` from `X` to the circle `ℝ / ℤ` and a homeomorphism `F` from `E` onto the fibre product
`{(x, r) | φ x = r mod 1}` of `φ` with the quotient map of the line such that `F` followed by
the first projection is `p` and `F` carries `t` to the up shift `(x, r) ↦ (x, r + 1)`. -/
theorem exists_pullback_homeomorph [T2Space X] [ParacompactSpace X] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) [PathConnectedSpace E]
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) :
    ∃ (φ : C(X, AddCircle (1 : ℝ)))
      (F : E ≃ₜ Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ))),
      (∀ e, (F e).fst = p e) ∧ ∀ e, F (t e) = AddCircle.pullbackShift φ (F e) := by
  obtain ⟨u, hu⟩ := exists_continuous_apply_eq_add_one hp hs hfib hinf
  have hun : ∀ (n : ℤ) (e : E), u ((t ^ n) e) = u e + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro e; simp
    | succ k ih =>
      intro e
      rw [zpow_add_one, Homeomorph.mul_apply, ih, hu]
      push_cast
      ring
    | pred k ih =>
      intro e
      have h1 : u (t (t⁻¹ e)) = u (t⁻¹ e) + 1 := hu (t⁻¹ e)
      have h2 : t (t⁻¹ e) = e := t.apply_symm_apply e
      rw [h2] at h1
      rw [zpow_sub_one, Homeomorph.mul_apply, ih]
      push_cast
      linarith
  have hpn : ∀ (n : ℤ) (e : E), p ((t ^ n) e) = p e :=
    fun n e => t.apply_zpow_eq_of_apply_eq_iff hfib n e
  -- the map to the circle
  let pc : C(E, X) := ⟨p, hp.continuous⟩
  have hq : IsQuotientMap pc := hp.isQuotientMap hs
  let g : C(E, AddCircle (1 : ℝ)) :=
    ⟨fun e => ((u e : ℝ) : AddCircle (1 : ℝ)), (AddCircle.continuous_mk' 1).comp u.continuous⟩
  have hfac : Function.FactorsThrough g pc := by
    intro a b hab
    obtain ⟨n, rfl⟩ := (hfib a b).1 hab
    change ((u a : ℝ) : AddCircle (1 : ℝ)) = ((u ((t ^ n) a) : ℝ) : AddCircle (1 : ℝ))
    rw [hun, AddCircle.coe_add]
    have h0 : (((n : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
    rw [h0, add_zero]
  let φ : C(X, AddCircle (1 : ℝ)) := hq.lift g hfac
  have hφ : ∀ e, φ (p e) = ((u e : ℝ) : AddCircle (1 : ℝ)) := fun e =>
    DFunLike.congr_fun (hq.lift_comp g hfac) e
  -- the map to the fibre product
  let F₀ : E → Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)) := fun e => ⟨(p e, u e), hφ e⟩
  have hF₀c : Continuous F₀ := Continuous.subtype_mk (hp.continuous.prodMk u.continuous) hφ
  have hloc : IsLocalHomeomorph F₀ :=
    IsLocalHomeomorph.of_comp (g := Function.Pullback.fst) (f := F₀) hp.isLocalHomeomorph
      (AddCircle.isCoveringMap_pullback_fst φ).isLocalHomeomorph hF₀c
  have hinj : Function.Injective F₀ := by
    intro e e' h
    have h1 : p e = p e' := congrArg (fun z => z.1.1) h
    have h2 : u e = u e' := congrArg (fun z => z.1.2) h
    obtain ⟨n, rfl⟩ := (hfib e e').1 h1
    rw [hun] at h2
    have h3 : (n : ℝ) = 0 := by linarith
    have h4 : n = 0 := by exact_mod_cast h3
    rw [h4, zpow_zero, Homeomorph.one_apply]
  have hsurj : Function.Surjective F₀ := by
    rintro ⟨⟨x, r⟩, hxr⟩
    obtain ⟨e, rfl⟩ := hs x
    have h1 : ((u e : ℝ) : AddCircle (1 : ℝ)) = ((r : ℝ) : AddCircle (1 : ℝ)) :=
      (hφ e).symm.trans hxr
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_coe_iff_exists_zpow_addRight 1 (u e) r).1 h1
    rw [Homeomorph.zpow_addRight_apply, zsmul_eq_mul, mul_one] at hn
    refine ⟨(t ^ n) e, Subtype.ext (Prod.ext (hpn n e) ?_)⟩
    change u ((t ^ n) e) = r
    rw [hun, hn]
  refine ⟨φ, hloc.toHomeomorphOfBijective ⟨hinj, hsurj⟩, fun e => rfl, fun e => ?_⟩
  refine Subtype.ext ?_
  rw [AddCircle.pullbackShift_apply]
  change (p (t e), u (t e)) = (p e, u e + 1)
  rw [hu]
  have h := hpn 1 e
  rw [zpow_one] at h
  rw [h]

end IsCoveringMap
