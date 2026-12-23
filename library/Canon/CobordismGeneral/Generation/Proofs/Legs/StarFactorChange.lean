import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScaleFactor
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarShrinkNatural

/-!
# Marked factors do not depend on the chart

A change of coordinates between two charts in one member, blown up across the axis, keeps the
scaled times, so it takes free critical points to free critical points with the same axis
coordinate, rows and values, also at scale zero.  So the marked factors of the two charts are the
same.

## Main results

* `CobordismGeneral.Generation.IsMemberChange.isFreeCritical_blownChange`.
* `CobordismGeneral.Generation.IsStarFactor.of_isMemberChange`.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j N N' : ℕ} {p : Fin (j + 2)} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ}
  {B : MovingGrid P k} {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)}
  {φ' : Coord (j + 2) × P → (Fin N' → ℝ) × Coord (j + 2)}
  {dom dom' : Set (Coord (j + 2) × P)} {F F' : Coord (j + 2) × P → ℝ}
  {s : P} {ψ : Coord (j + 2) → Coord (j + 2)}
  (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F) (h' : IsAxisPatch p B dom' (fun q ↦ (φ' q).2) F')
  (hψ : IsMemberChange p φ φ' dom dom' s ψ)
include h h' hψ

namespace IsMemberChange

variable {u : Coord (j + 2)} {l : ℝ} (hu : (u, s, l) ∈ blowDom p dom)
include hu

omit hu in
/-- The times at a point of the axis agree. -/
theorem time_single_eq {X : ℝ} (hX : (Pi.single p X, s) ∈ dom) :
    (φ' (Pi.single p X, s)).2 = (φ (Pi.single p X, s)).2 ∧
      F' (Pi.single p X, s) = F (Pi.single p X, s) := by
  have e := congrArg Prod.snd (hψ.point_eq _ hX)
  rw [hψ.apply_single _ hX] at e
  refine ⟨e, ?_⟩
  rw [← h'.last _ (hψ.apply_single _ hX ▸ hψ.mapsTo _ hX), ← h.last _ hX]
  exact congrFun e _

/-- The blown change keeps the rows and the values. -/
theorem rowPart_axisZoom_blownChange :
    rowPart p (blownChange p ψ (u, s, l)) = rowPart p u ∧
      axisZoom p F' (blownChange p ψ (u, s, l), s, l) = axisZoom p F (u, s, l) := by
  have e := scaledTimes_blownChange h h' hψ 1 hu
  have hp := hψ.blownChange_self h.isOpen hu
  have hu' := hψ.blownChange_mem h.isOpen hu
  obtain ⟨hT, hF⟩ := time_single_eq h h' hψ (X := u p) hu.1
  refine ⟨funext fun r ↦ ?_, ?_⟩
  · by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · have := congrFun e r
      rw [h'.scaledTimes_row hu' hr.1 hr.2, h.scaledTimes_row hu hr.1 hr.2] at this
      simp only [hp, hT, add_left_inj] at this
      exact this
    · rw [rowPart_of_not p hr, rowPart_of_not p hr]
  · have := congrFun e (Fin.last (j + 1))
    rw [IsAxisPatch.scaledTimes_last, IsAxisPatch.scaledTimes_last] at this
    simpa [hp, hF] using this

/-- The derivatives of the scaled times agree along the blown change. -/
theorem fibreDeriv_scaledTimes_blownChange (v : Coord (j + 2)) :
    fibreDeriv (scaledTimes p (fun q ↦ (φ' q).2) F') (blownChange p ψ (u, s, l), s, l, 1)
        (fibreDeriv (blownChange p ψ) (u, s, l) v) =
      fibreDeriv (scaledTimes p (fun q ↦ (φ q).2) F) (u, s, l, 1) v := by
  have h₁ : HasFDerivAt
      (fun e ↦ scaledTimes p (fun q ↦ (φ' q).2) F' (blownChange p ψ (e, s, l), s, l, 1))
      ((fibreDeriv (scaledTimes p (fun q ↦ (φ' q).2) F')
        (blownChange p ψ (u, s, l), s, l, 1)).comp (fibreDeriv (blownChange p ψ) (u, s, l))) u :=
    HasFDerivAt.comp (g := fun e ↦ scaledTimes p (fun q ↦ (φ' q).2) F' (e, s, l, 1)) u
      (h'.isSmoothAlongFibres_scaledTimes.hasFDerivAt
        (q := (blownChange p ψ (u, s, l), s, l, 1)) (hψ.blownChange_mem h.isOpen hu))
      ((hψ.isSmoothAlongFibres_blownChange h.isOpen).hasFDerivAt (q := (u, s, l))
        (mem_blowDom_slice hu))
  refine DFunLike.congr_fun (h₁.unique
    ((h.isSmoothAlongFibres_scaledTimes.hasFDerivAt (q := (u, s, l, 1)) hu).congr_of_eventuallyEq
      ?_)) v
  filter_upwards [((isOpen_blowDom p h.isOpen).preimage
    (Continuous.prodMk_left (s, l))).mem_nhds hu] with e he
  exact scaledTimes_blownChange h h' hψ 1 he

variable (hφ : IsSmoothAlongFibres φ dom) (hφ' : IsSmoothAlongFibres φ' dom')
  (hinj : ∀ q ∈ dom, Injective (fibreDeriv φ q)) (hfree : IsFreeCritical p F u s l)
include hφ hφ' hinj hfree

/-- **The blown change keeps free critical points**, also at scale zero. -/
theorem isFreeCritical_blownChange :
    IsFreeCritical p F' (blownChange p ψ (u, s, l)) s l := by
  have hne : ∀ (x : Coord (j + 2)) (t : ℝ), t ≠ 0 → (x, s, t) ∈ blowDom p dom →
      IsFreeCritical p F x s t → IsFreeCritical p F' (blownChange p ψ (x, s, t)) s t := by
    intro x t ht hx hfx w hw hw'
    have hS : Injective (axisScale p t) := fun a b e ↦ by
      simpa [axisScale_axisScale, inv_mul_cancel₀ ht] using congrArg (axisScale p t⁻¹) e
    obtain ⟨v₀, hv₀⟩ := hψ.surjective_fibreDeriv h.isOpen hφ hφ' hinj hx.2 (axisScale p t w)
    set v := axisScale p t⁻¹ v₀
    have hSv : axisScale p t v = v₀ := by
      rw [axisScale_axisScale, mul_inv_cancel₀ ht, axisScale_one]
    have hDv : fibreDeriv (blownChange p ψ) (x, s, t) v = w := hS (by
      rw [hψ.axisScale_fibreDeriv_blownChange h.isOpen hx, hSv, hv₀])
    have hvp : v p = 0 := by
      have e : v₀ p = w p := by
        rw [← hψ.fibreDeriv_self h.isOpen hx.2 v₀, hv₀, axisScale_self]
      rw [show v p = v₀ p from axisScale_self p t⁻¹ v₀, e, hw]
    have e := fibreDeriv_scaledTimes_blownChange h h' hψ hx v
    rw [hDv] at e
    have hx' := hψ.blownChange_mem h.isOpen hx
    have hvr : rowPart p v = 0 := funext fun r ↦ by
      by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
      · have := congrFun e r
        rw [h'.fibreDeriv_scaledTimes_row hx' hr.1 hr.2, h.fibreDeriv_scaledTimes_row hx hr.1 hr.2,
          hw', hw, hvp] at this
        simpa using this.symm
      · exact rowPart_of_not p hr v
    have := congrFun e (Fin.last (j + 1))
    rw [h'.fibreDeriv_scaledTimes_last hx', h.fibreDeriv_scaledTimes_last hx, hw, hvp,
      hfx v hvp hvr] at this
    simpa using this
  rcases eq_or_ne l 0 with rfl | hl
  swap
  · exact hne u l hl hu hfree
  intro w hw hw'
  by_contra hc
  have hB := isOpen_blowDom p h.isOpen
  have hB' := isOpen_blowDom p (isOpen_slice (s := s) h.isOpen)
  have hb : ContinuousAt (fun z : Coord (j + 2) × ℝ ↦ blownChange p ψ (z.1, s, z.2)) (u, 0) :=
    ((hψ.isSmoothAlongFibres_blownChange h.isOpen).continuousOn.continuousAt
      (hB'.mem_nhds (mem_blowDom_slice hu))).comp_of_eq
        (by fun_prop : ContinuousAt (fun z : Coord (j + 2) × ℝ ↦ (z.1, s, z.2)) (u, 0)) rfl
  have hcont : ContinuousAt (fun z : Coord (j + 2) × ℝ ↦
      fibreDeriv (axisZoom p F') (blownChange p ψ (z.1, s, z.2), s, z.2) w) (u, 0) :=
    (((continuousOn_univ.1 ((isSmoothAlongFibres_axisZoom p h'.smooth_func).fibreDeriv
      isOpen_univ).continuousOn).continuousAt).comp_of_eq
        (hb.prodMk (continuousAt_const.prodMk continuousAt_snd)) rfl).clm_apply continuousAt_const
  have hmem : ∀ᶠ z : Coord (j + 2) × ℝ in 𝓝 (u, 0), (z.1, s, z.2) ∈ blowDom p dom ∧
      fibreDeriv (axisZoom p F') (blownChange p ψ (z.1, s, z.2), s, z.2) w ≠ 0 :=
    Filter.Eventually.and ((hB.preimage (by fun_prop : Continuous fun z : Coord (j + 2) × ℝ ↦
      (z.1, s, z.2))).mem_nhds (x := (u, 0)) hu) (hcont.eventually_ne hc)
  rw [nhds_prod_eq, eventually_prod_iff] at hmem
  obtain ⟨pX, hpX, pL, hpL, hboth⟩ := hmem
  have hev := hfree.eventually_exists h.smooth_func h.isAxisFunction (e := u) rfl
    (O := {q : Coord (j + 2) × P × ℝ | pX q.1}) (continuous_fst.continuousAt.eventually hpX)
  have hg : Continuous fun t : ℝ ↦ (u p, u, s, t) := by fun_prop
  obtain ⟨t, ⟨⟨x, hxX, -, -, hxf⟩, htL⟩, ht : t ≠ 0⟩ :=
    ((((hg.continuousAt (x := 0)).eventually hev).and hpL).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ))).exists
  obtain ⟨hxd, hxne⟩ := hboth hxX htL
  exact hxne (hne x t ht hxd hxf w hw hw')

end IsMemberChange

/-- **A marked factor of one chart is one of the other.** -/
theorem IsStarFactor.of_isMemberChange {D : MovingGrid P k} {c : ℝ}
    (hφ : IsSmoothAlongFibres φ dom) (hφ' : IsSmoothAlongFibres φ' dom')
    (hinj : ∀ q ∈ dom, Injective (fibreDeriv φ q))
    (haxis : ∀ X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s), (Pi.single p X, s) ∈ dom)
    (hfac : IsStarFactor p D dom (fun q ↦ (φ q).2) F c s) :
    IsStarFactor p D dom' (fun q ↦ (φ' q).2) F' c s := by
  obtain ⟨hc, δ, hδ, hstar⟩ := hfac
  refine ⟨hc, δ, hδ, fun X hX ↦ ?_⟩
  obtain ⟨hgap, hpt⟩ := hstar X hX
  obtain ⟨hT, -⟩ := IsMemberChange.time_single_eq h h' hψ (haxis X hX)
  refine ⟨fun r hr hr' i ↦ ?_, fun e he l hl ↦ ?_⟩
  · simpa only [hT] using hgap r hr hr' i
  · obtain ⟨u, hp, hrow, hfree, hdom, hval⟩ := hpt e he l hl
    have hu : (u, s, l) ∈ blowDom p dom :=
      ⟨show (Pi.single p (u p), s) ∈ dom from hp.symm ▸ haxis X hX, hdom⟩
    obtain ⟨hrow', hZ⟩ := IsMemberChange.rowPart_axisZoom_blownChange h h' hψ hu
    refine ⟨blownChange p ψ (u, s, l), (hψ.blownChange_self h.isOpen hu).trans hp,
      hrow'.trans hrow, IsMemberChange.isFreeCritical_blownChange h h' hψ hu hφ hφ' hinj hfree,
      (hψ.blownChange_mem h.isOpen hu).2, fun hn Y hY ↦ ?_⟩
    rw [(IsMemberChange.time_single_eq h h' hψ (haxis Y hY)).2, hZ]
    exact hval hn Y hY

end CobordismGeneral.Generation
