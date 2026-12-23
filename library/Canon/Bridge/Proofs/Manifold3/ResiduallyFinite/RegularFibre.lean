import Canon.Lemmas.NormalSurfaces.SeifertBase.FibrePower
import Canon.Lemmas.Topology.CircleClass

/-!
# The class of a regular fibre

Next to a fibre that is not exceptional the fibration is a product, and fibres off the core of a
fibred solid torus are dense there.  So a parametrised regular fibre is an orbit class, not just
a root of one, and closed curves that shrink to a regular point below are powers of orbit classes.

## Main results

* `NormalSurfaces.SeifertBase.isOrbitClass_of_notMem_exceptional`
* `NormalSurfaces.SeifertBase.exists_mem_zpowers_of_null`
-/

open Set Topology Bundle Manifold3 NormalSurfaces.TorusFamily
open scoped unitInterval
open FundamentalGroup (RepresentsLoop circleClass fundamentalGroupMulEquivOfPath mapOfEq)

noncomputable section

namespace NormalSurfaces.SeifertBase

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- Injective parametrisations of one circle have equal or inverse classes. -/
theorem mapOfEq_eq_or_inv [T2Space M] {f g : C(Circle, M)} (hf : Function.Injective f)
    (hg : Function.Injective g) (hr : range f ⊆ range g) {y : M} (hfy : f 1 = y) (hgy : g 1 = y) :
    mapOfEq f hfy (Circle.positiveGenerator 1) = mapOfEq g hgy (Circle.positiveGenerator 1) ∨
      mapOfEq f hfy (Circle.positiveGenerator 1) =
        (mapOfEq g hgy (Circle.positiveGenerator 1))⁻¹ := by
  obtain ⟨s, hs⟩ := exists_factor hg hr
  have hsi : Function.Injective s := fun a b e => hf (by rw [← hs, ← hs, e])
  have hs1 : s 1 = 1 := hg (by rw [hs, hfy, hgy])
  have key : mapOfEq f hfy (Circle.positiveGenerator 1) =
      mapOfEq g hgy (mapOfEq s hs1 (Circle.positiveGenerator 1)) :=
    (SeifertClass.mapOfEq_congr (ContinuousMap.ext fun θ => (hs θ).symm) _ _ _).trans
      (SeifertClass.mapOfEq_mapOfEq g s hs1 hgy _).symm
  rcases SeifertClass.mapOfEq_positiveGenerator_of_injective s hsi hs1 with h | h
  · exact .inl (key.trans (by rw [h]))
  · exact .inr (key.trans (by rw [h, map_inv]))

/-- The parametrisation of the fibre through a point of a trivialised part that starts there. -/
theorem exists_fibreParam (e : Trivialization Circle S.fibreMk) {y : M}
    (hy : S.fibreMk y ∈ e.baseSet) :
    ∃ g : C(Circle, M), Function.Injective g ∧ g 1 = y ∧
      range g = {z | S.fibres.r y z} ∧
      ∀ θ, g θ = e.toPartialEquiv.invFun (S.fibreMk y, θ * (e y).2) := by
  have hs : y ∈ e.source := e.mem_source.2 hy
  have ht : ∀ θ : Circle, (S.fibreMk y, θ) ∈ e.target := fun θ => e.mem_target.2 hy
  let g : C(Circle, M) := ⟨fun θ => e.toPartialEquiv.invFun (S.fibreMk y, θ * (e y).2),
    e.continuousOn_invFun.comp_continuous
      (continuous_const.prodMk (continuous_id.mul continuous_const)) fun θ => ht _⟩
  have he : ∀ θ, e (g θ) = (S.fibreMk y, θ * (e y).2) := fun θ => e.apply_symm_apply' hy
  refine ⟨g, fun a b h => ?_, ?_, ?_, fun θ => rfl⟩
  · have := congrArg e h
    rw [he, he] at this
    exact mul_right_cancel (congrArg Prod.snd this)
  · show e.toPartialEquiv.invFun (S.fibreMk y, 1 * (e y).2) = y
    rw [one_mul]
    exact e.symm_apply_mk_proj hs
  · ext z
    refine ⟨?_, fun hz => ⟨(e z).2 * ((e y).2)⁻¹, ?_⟩⟩
    · rintro ⟨θ, rfl⟩
      exact S.fibres.symm (S.fibreMk_eq_iff.1 (e.proj_symm_apply' hy))
    · have hzy : S.fibreMk z = S.fibreMk y := S.fibreMk_eq_iff.2 (S.fibres.symm hz)
      show e.toPartialEquiv.invFun (S.fibreMk y, (e z).2 * ((e y).2)⁻¹ * (e y).2) = z
      rw [inv_mul_cancel_right, ← hzy]
      exact e.symm_apply_mk_proj (e.mem_source.2 (hzy ▸ hy))

variable [T2Space M] [LocallyPathConnectedSpace M]

/-- **A parametrised regular fibre is an orbit class.** -/
theorem isOrbitClass_of_notMem_exceptional {g : C(Circle, M)} (hg : Function.Injective g) {y : M}
    (hy : g 1 = y) (hr : range g ⊆ {z | S.fibres.r y z}) (he : S.fibreMk y ∉ exceptional S) :
    IsOrbitClass S (mapOfEq g hy (Circle.positiveGenerator 1)) := by
  obtain ⟨e, hb⟩ := exists_trivializations S ⟨_, he⟩
  obtain ⟨K, hK⟩ := exists_fibreModel S y
  obtain ⟨U, ⟨hU, hyU, hUc⟩, hUsub⟩ := (isOpen_isPathConnected_basis y).mem_iff.1
    ((e.open_source.inter isOpen_interior).mem_nhds ⟨e.mem_source.2 hb, hK⟩)
  have hUK : U ⊆ K.carrier := fun z hz => interior_subset (hUsub hz).2
  obtain ⟨z, hz, hz0⟩ := K.exists_mem_ne_zero hU hUK ⟨y, hyU⟩
  let Γ : Path y z := (hUc.joinedIn y hyU z hz).somePath
  have hΓ : ∀ t, Γ t ∈ U := (hUc.joinedIn y hyU z hz).somePath_mem
  have hΓb : ∀ t, S.fibreMk (Γ t) ∈ e.baseSet := fun t => e.mem_source.1 (hUsub (hΓ t)).1
  -- the parametrised fibres along the path
  obtain ⟨g₀, hg₀, hg₀y, hg₀r, hg₀e⟩ := exists_fibreParam e hb
  obtain ⟨g₁, hg₁, hg₁z, hg₁r, hg₁e⟩ := exists_fibreParam e (y := z)
    (e.mem_source.1 (hUsub hz).1)
  let F : g₀.Homotopy g₁ :=
    { toFun := fun q => e.toPartialEquiv.invFun (S.fibreMk (Γ q.1), q.2 * (e (Γ q.1)).2)
      continuous_toFun := e.continuousOn_invFun.comp_continuous
        ((S.continuous_fibreMk.comp (Γ.continuous.comp continuous_fst)).prodMk
          (continuous_snd.mul ((e.continuousOn_toFun.comp_continuous
            (Γ.continuous.comp continuous_fst) fun q => (hUsub (hΓ q.1)).1).snd)))
        fun q => e.mem_target.2 (hΓb q.1)
      map_zero_left := fun θ => by rw [hg₀e, Γ.source]
      map_one_left := fun θ => by rw [hg₁e, Γ.target] }
  have hname : ∀ {f : C(Circle, M)} {w : M} (h : f 1 = w),
      IsOrbitClass S (mapOfEq f h (Circle.positiveGenerator 1)) ↔
        IsOrbitClass S (FundamentalGroup.map f 1 (Circle.positiveGenerator 1)) := by
    intro f w h
    subst h
    rw [SeifertClass.mapOfEq_rfl]
  have hinv : ∀ {w : M} {d : FundamentalGroup M w}, IsOrbitClass S d → IsOrbitClass S d⁻¹ := by
    rintro w d ⟨L, hL, h | h⟩
    · exact ⟨L, hL, .inr (by rw [h])⟩
    · exact ⟨L, hL, .inl (by rw [h, inv_inv])⟩
  -- at the end the fibre is off the core
  have h1 : IsOrbitClass S (mapOfEq g₁ hg₁z (Circle.positiveGenerator 1)) := by
    have hd : IsOrbitClass S (mapOfEq (K.loop ⟨z, hUK hz⟩) (K.loop_one _)
        (Circle.positiveGenerator 1)) := ⟨K, (hUsub hz).2, .inl rfl⟩
    rcases mapOfEq_eq_or_inv hg₁ (K.injective_loop hz0)
        (by rw [hg₁r, K.range_loop]) hg₁z (K.loop_one _) with h | h <;> rw [h]
    exacts [hd, hinv hd]
  have h0 : IsOrbitClass S (mapOfEq g₀ hg₀y (Circle.positiveGenerator 1)) := by
    rw [hname] at h1 ⊢
    have := h1.mulEquivOfPath (F.evalAt 1).symm
    rwa [FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply] at this
  rcases mapOfEq_eq_or_inv hg hg₀ (by rw [hg₀r]; exact hr) hy hg₀y with h | h <;> rw [h]
  exacts [h0, hinv h0]

/-- **Closed curves that shrink to a regular point below** are powers of orbit classes. -/
theorem exists_mem_zpowers_of_null (γ : C(Circle, M)) (H : C(Circle × I, Quotient S.fibres))
    (h0 : ∀ s, H (s, 0) = S.fibreMk (γ s)) (hH : ∀ q, H q ∉ exceptional S)
    {c : Quotient S.fibres} (h1 : ∀ s, H (s, 1) = c) {x : M} {g h : FundamentalGroup M x}
    (hg : RepresentsLoop g γ) (hh : IsOrbitClass S h) : g ∈ Subgroup.zpowers h := by
  obtain ⟨γ', hγ, hp⟩ := exists_homotopic_lift γ H h0 (ContinuousMap.const _ 1)
    (fun s hs => absurd rfl hs) fun s _ t => hH (s, t)
  obtain ⟨q, hq⟩ := hg.of_homotopic ⟨hγ.some.toHomotopy⟩
  have hc : ∀ s, S.fibreMk (γ' s) = c := fun s => (hp s).trans (h1 s)
  obtain ⟨e, hb⟩ := exists_trivializations S ⟨c, h1 1 ▸ hH (1, 1)⟩
  obtain ⟨f, hf, hf1, hfr, -⟩ := exists_fibreParam e (y := γ' 1) (hc 1 ▸ hb)
  have hd : IsOrbitClass S (mapOfEq f hf1 (Circle.positiveGenerator 1)) :=
    isOrbitClass_of_notMem_exceptional hf hf1 hfr.subset (hc 1 ▸ h1 1 ▸ hH (1, 1))
  obtain ⟨s, hs⟩ := exists_factor (o := γ') hf (by
    rintro _ ⟨θ, rfl⟩
    rw [hfr]
    exact S.fibreMk_eq_iff.1 ((hc 1).trans (hc θ).symm))
  have hs1 : s 1 = 1 := hf (by rw [hs, hf1])
  have hmem : circleClass γ' ∈
      Subgroup.zpowers (mapOfEq f hf1 (Circle.positiveGenerator 1)) := by
    obtain ⟨n, hn⟩ := Circle.mem_zpowers_positiveGenerator (z := (1 : Circle))
      (mapOfEq s hs1 (Circle.positiveGenerator 1))
    refine ⟨n, ?_⟩
    show _ ^ n = _
    rw [← map_zpow, show Circle.positiveGenerator 1 ^ n = _ from hn,
      SeifertClass.mapOfEq_mapOfEq f s hs1 hf1,
      SeifertClass.mapOfEq_congr (g := γ') (ContinuousMap.ext hs) _ rfl _,
      SeifertClass.mapOfEq_rfl]
    exact congrArg (FundamentalGroup.map γ' 1)
      (Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id).symm
  -- back along the path
  have hback := hmem
  obtain ⟨n, hn⟩ := hback
  have hg' : g = fundamentalGroupMulEquivOfPath q.symm
      (mapOfEq f hf1 (Circle.positiveGenerator 1)) ^ n := by
    rw [← map_zpow, show _ ^ n = circleClass γ' from hn,
      show circleClass γ' = fundamentalGroupMulEquivOfPath q g from hq.symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  obtain ⟨L, hL, e'⟩ := hd.mulEquivOfPath q.symm
  rw [hg']
  refine zpow_mem ?_ n
  rcases hh.eq_or_inv L hL with h' | h' <;> rcases e' with e'' | e'' <;> rw [e'', h'] <;> simp

end NormalSurfaces.SeifertBase

end
