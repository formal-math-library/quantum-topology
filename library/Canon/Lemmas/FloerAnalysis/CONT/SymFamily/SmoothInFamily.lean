/-
Maps of a symmetric product with a parameter that are smooth for a family of complex structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.BaseHolomorphic

/-!
# Smoothness along a family of complex structures

A map `F` of pairs of a parameter and an unordered tuple is smooth in the family at a pair when
it is smooth in the parameter and the coordinates of every adapted chart there.  One adapted
chart suffices.  Away from the tuples with a repeated point the second projection is smooth in
the family, for the symmetric product of the surface itself.

## Main results

* `FloerAnalysis.SymFamily.IsComplexFamily.IsSmoothAt.of_chart`: one adapted chart suffices.
* `FloerAnalysis.SymFamily.IsComplexFamily.isSmoothAt_snd`: the second projection is smooth where
  the points are distinct.
* `FloerAnalysis.SymFamily.IsComplexFamily.isSmoothAt_localId`: so is, near the base parameter,
  the identification by one adapted chart with the base parameter.
-/

open Set Function Filter SymmetricProductSpace Polynomial
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily.IsComplexFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {κ : Type*} {T : Set ℝ} {U : κ → Set S} {φ : κ → ℝ → S → ℂ} {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]

variable (J) in
/-- The map `F` is smooth in the family at the pair `p`. -/
def IsSmoothAt (hA : IsComplexFamily T U φ) (F : ℝ × SymmetricProductSpace S d → Y)
    (p : ℝ × SymmetricProductSpace S d) : Prop :=
  ∀ (I : Set ℝ) (V : Set S) (ψ : ℝ → S → ℂ) (a : hA.IsAdapted I V ψ), p ∈ a.chart.symSource d →
    ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) J ∞ (fun y => F (y.1, a.chart.point y.1 y.2))
      (p.1, a.chart.coord p.1 p.2)

variable {hA : IsComplexFamily T U φ} {p : ℝ × SymmetricProductSpace S d}

/-- Near coordinates of a pair, a chart followed by its inverse is the identity. -/
theorem eventually_point_mem {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ} (h : IsFamilyChart I V ψ)
    (hp : p ∈ h.symSource d) {W : Set (ℝ × SymmetricProductSpace S d)} (hW : W ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 (p.1, h.coord p.1 p.2),
      y ∈ h.symTarget d ∧ (y.1, h.point y.1 y.2) ∈ W := by
  have hmem := h.coord_mem hp
  have hc : ContinuousAt (fun y : ℝ × (Fin d → ℂ) => (y.1, h.point y.1 y.2))
      (p.1, h.coord p.1 p.2) :=
    continuousAt_fst.prodMk
      (h.continuousOn_point.continuousAt ((h.isOpen_symTarget d).mem_nhds hmem))
  have hval : (p.1, h.point p.1 (h.coord p.1 p.2)) = p := by rw [h.point_coord hp]
  exact Filter.Eventually.and ((h.isOpen_symTarget d).mem_nhds hmem)
    (hc.preimage_mem_nhds (by rw [hval]; exact hW))

/-- One adapted chart suffices to show that a map is smooth in the family. -/
theorem IsSmoothAt.of_chart {F : ℝ × SymmetricProductSpace S d → Y} {I : Set ℝ} {V : Set S}
    {ψ : ℝ → S → ℂ} (a : hA.IsAdapted I V ψ) (hp : p ∈ a.chart.symSource d)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) J ∞ (fun y => F (y.1, a.chart.point y.1 y.2))
      (p.1, a.chart.coord p.1 p.2)) :
    hA.IsSmoothAt J F p := by
  intro I' V' ψ' b hpb
  have hpt : b.chart.point p.1 (b.chart.coord p.1 p.2) = p.2 := b.chart.point_coord hpb
  have ht : ContDiffAt ℝ ∞ (fun y : ℝ × (Fin d → ℂ) => (y.1, a.chart.coord y.1
      (b.chart.point y.1 y.2))) (p.1, b.chart.coord p.1 p.2) :=
    contDiffAt_fst.prodMk (b.chart.contDiffAt_coord_transition a.chart
      (b.isHolomorphicTransition a) (b.chart.coord_mem hpb) (by
        show (p.1, b.chart.point p.1 (b.chart.coord p.1 p.2)) ∈ a.chart.symSource d
        rw [hpt]; exact hp))
  have hval : ((p.1, a.chart.coord p.1 (b.chart.point p.1 (b.chart.coord p.1 p.2))) :
      ℝ × (Fin d → ℂ)) = (p.1, a.chart.coord p.1 p.2) := by rw [hpt]
  have hcomp := ContMDiffAt.comp (p.1, b.chart.coord p.1 p.2) (hval ▸ hF :
    ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) J ∞ (fun y => F (y.1, a.chart.point y.1 y.2))
      (p.1, a.chart.coord p.1 (b.chart.point p.1 (b.chart.coord p.1 p.2)))) ht.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_point_mem b.chart hpb ((a.chart.isOpen_symSource d).mem_nhds hp)]
    with y hy
  simp only [comp_apply]
  rw [a.chart.point_coord (p := (y.1, b.chart.point y.1 y.2)) hy.2]

/-- A smooth map after a map that is smooth in the family is smooth in the family. -/
theorem IsSmoothAt.comp {F : ℝ × SymmetricProductSpace S d → Y} {g : Y → Z}
    (hg : ContMDiffAt J J' ∞ g (F p)) (hF : hA.IsSmoothAt J F p) :
    hA.IsSmoothAt J' (g ∘ F) p := by
  intro I V ψ a hp
  refine ContMDiffAt.comp (I' := J) _ ?_ (hF I V ψ a hp)
  rw [show (p.1, a.chart.point p.1 (a.chart.coord p.1 p.2)) = p by rw [a.chart.point_coord hp]]
  exact hg

/-- Maps that agree near a pair are smooth there together. -/
theorem IsSmoothAt.congr {F G : ℝ × SymmetricProductSpace S d → Y} (hF : hA.IsSmoothAt J F p)
    (h : G =ᶠ[𝓝 p] F) : hA.IsSmoothAt J G p := by
  intro I V ψ a hp
  refine (hF I V ψ a hp).congr_of_eventuallyEq ?_
  filter_upwards [eventually_point_mem a.chart hp h] with y hy using hy.2

/-- The coordinates of an adapted chart are smooth in the family. -/
theorem isSmoothAt_coord {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ} (b : hA.IsAdapted I V ψ)
    (hp : p ∈ b.chart.symSource d) :
    hA.IsSmoothAt 𝓘(ℝ, Fin d → ℂ) (fun q => b.chart.coord q.1 q.2) p := by
  refine IsSmoothAt.of_chart b hp ?_
  refine contDiffAt_snd.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(b.chart.isOpen_symTarget d).mem_nhds (b.chart.coord_mem hp)] with y hy
  exact b.chart.coord_point hy

/-- The identification of the parameter `t` with the base parameter `t₀` by one adapted chart
is smooth in the family. -/
theorem isSmoothAt_localId {t₀ : ℝ} (hb : hA.IsBasedAt t₀) {I : Set ℝ} {V : Set S}
    {ψ : ℝ → S → ℂ} (b : hA.IsAdapted I V ψ) (ht₀ : t₀ ∈ I) (hp : p ∈ b.chart.symSource d)
    (hp₀ : (t₀, b.chart.coord p.1 p.2) ∈ b.chart.symTarget d) :
    hA.IsSmoothAt 𝓘(ℝ, Fin d → ℂ) (fun q => b.chart.point t₀ (b.chart.coord q.1 q.2)) p :=
  IsSmoothAt.comp (g := fun e => b.chart.point t₀ e) (b.contMDiffAt_point_base hb ht₀ hp₀)
    (isSmoothAt_coord b hp)

/-- The coefficients of a product of factors `X - g` depend smoothly on a real parameter when
the numbers `g` do. -/
theorem contDiffAt_coeff_prod_sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
    {ι : Type*} (s : Finset ι) {g : ι → P → ℂ} (hg : ∀ k ∈ s, ContDiffAt ℝ ∞ (g k) x) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun y => (∏ k ∈ s, (X - C (g k y))).coeff m) x := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiffAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, coeff_mul]
    refine ContDiffAt.sum fun j _ =>
      ContDiffAt.mul ?_ (ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)) j.2)
    rcases Nat.eq_zero_or_pos j.1 with hj | hj
    · simpa [hj] using (hg a (Finset.mem_insert_self a s)).neg
    · simpa [coeff_C, hj.ne'] using contDiffAt_const

/-- The coordinates of the unordered tuple of complex numbers have, at distinct numbers, a
smooth local inverse. -/
theorem exists_smooth_roots {w : Fin d → ℂ} (hw : Function.Injective w) :
    ∃ r : (Fin d → ℂ) → Fin d → ℂ, r (coefficients (fun z => z) (SymmetricProductSpace.mk w)) = w ∧
      ContDiffAt ℝ ∞ r (coefficients (fun z => z) (SymmetricProductSpace.mk w)) ∧
      ∀ᶠ e in 𝓝 (coefficients (fun z => z) (SymmetricProductSpace.mk w)),
        ofCoefficients (fun z => z) e = SymmetricProductSpace.mk (r e) := by
  set F : (Fin d → ℂ) → Fin d → ℂ := fun v => coefficients (fun z : ℂ => z)
    (SymmetricProductSpace.mk v) with hFdef
  have hF : ContDiffAt ℝ ∞ F w := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [hFdef, coefficients_mk]
    exact contDiffAt_coeff_prod_sub _ (fun k _ => (contDiff_apply ℝ ℂ k).contDiffAt) _
  have hd : DifferentiableAt ℂ F w := differentiableAt_coefficients_id_mk differentiableAt_id
  let L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (fderiv ℂ F w).restrictScalars ℝ
  have hL : Function.Injective (L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) :=
    injective_fderiv_coefficients_id_mk hw
  let L' : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) hL).toContinuousLinearEquiv
  have hF' : HasFDerivAt F (L' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) w :=
    (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; rfl)
  refine ⟨hF.localInverse hF' (by simp), hF.localInverse_apply_image hF' (by simp),
    hF.to_localInverse hF' (by simp), ?_⟩
  have hright := (hF.toOpenPartialHomeomorph F hF' (by simp)).open_target.mem_nhds
    (hF.image_mem_toOpenPartialHomeomorph_target hF' (by simp))
  filter_upwards [hright] with e he
  have h1 : F (hF.localInverse hF' (by simp) e) = e :=
    (hF.toOpenPartialHomeomorph F hF' (by simp)).right_inv he
  conv_lhs => rw [← h1]
  simp only [F, ofCoefficients_coefficients]
  exact map_id' _

omit [RiemannSurface S] [Nonempty S] in
/-- A chart of the maximal atlas of a Riemann surface is smooth for the real structure. -/
theorem contMDiffAt_real_of_mem_maximalAtlas {θ : OpenPartialHomeomorph S ℂ}
    (hθ : θ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {x : S} (hx : x ∈ θ.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ θ x := by
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω θ x :=
    (contMDiffOn_of_mem_maximalAtlas hθ).contMDiffAt (θ.open_source.mem_nhds hx)
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- Where the points of the tuple are distinct, the second projection is smooth in the family. -/
theorem isSmoothAt_snd (hT : p.1 ∈ T) (hp : (points p.2).Nodup) :
    hA.IsSmoothAt 𝓘(ℝ, Fin d → ℂ) (fun q => q.2) p := by
  classical
  obtain ⟨I, V, ψ, ht, hF, a⟩ := hA.exists_adapted hT (points p.2).toFinset
  have hpa : p ∈ a.chart.symSource d := ⟨ht, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  refine IsSmoothAt.of_chart a hpa ?_
  set e₀ := a.chart.coord p.1 p.2 with he₀
  have hmem : (p.1, e₀) ∈ a.chart.symTarget d := a.chart.coord_mem hpa
  obtain ⟨w, hw⟩ := mk_surjective (ofCoefficients (fun z => z) e₀)
  have hroots : points (SymmetricProductSpace.mk w) = (monicPolynomial e₀).roots := by
    rw [hw, points_ofCoefficients, Multiset.map_id']
  have hwinj : Function.Injective w := by
    rw [← nodup_points_mk, hroots, he₀, IsFamilyChart.coord, roots_monicPolynomial_coefficients]
    exact hp.map_on fun x hx y hy hxy => a.chart.injOn p.1 ht (hpa.2 x hx) (hpa.2 y hy) hxy
  have hcoef : coefficients (fun z => z) (SymmetricProductSpace.mk w) = e₀ := by
    rw [hw, coefficients_ofCoefficients _ _ _ fun _ _ => rfl]
  obtain ⟨r, hr₀, hr, hev⟩ := exists_smooth_roots hwinj
  rw [hcoef] at hr₀ hr hev
  obtain ⟨hθ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source p.2)
  set θ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source p.2) with hθdef
  have hc : chartAt (Fin d → ℂ) p.2 = SymmetricProductSpace.chart θ := rfl
  have hpts : ∀ k, a.chart.inv p.1 (w k) ∈ points p.2 := by
    intro k
    have h1 : w k ∈ (monicPolynomial e₀).roots := hroots ▸ mem_points_mk.2 ⟨k, rfl⟩
    have h2 : a.chart.inv p.1 (w k) ∈ points (a.chart.point p.1 e₀) := by
      rw [IsFamilyChart.point, points_ofCoefficients]
      exact Multiset.mem_map_of_mem _ h1
    rwa [he₀, a.chart.point_coord hpa] at h2
  have hG : ∀ k, ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : ℝ × (Fin d → ℂ) => θ (a.chart.inv y.1 (r y.2 k))) (p.1, e₀) := by
    intro k
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × (Fin d → ℂ) => (y.1, r y.2 k)) (p.1, e₀) :=
      contDiffAt_fst.prodMk ((contDiff_apply ℝ ℂ k).contDiffAt.comp _
        (hr.comp (p.1, e₀) contDiffAt_snd))
    have htgt : (p.1, r e₀ k) ∈ a.chart.toFibred.target := by
      rw [hr₀]
      exact hmem.2 _ (hroots ▸ mem_points_mk.2 ⟨k, rfl⟩)
    have h2 := ((a.chart.contMDiffOn_inv).contMDiffAt
      (a.chart.toFibred.open_target.mem_nhds htgt)).comp (p.1, e₀) h1.contMDiffAt
    refine ContMDiffAt.comp (p.1, e₀) (contMDiffAt_real_of_mem_maximalAtlas hθ ?_) h2
    show a.chart.inv p.1 (r e₀ k) ∈ θ.source
    rw [hr₀]
    exact hsrc _ (hpts k)
  have hK : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun y : ℝ × (Fin d → ℂ) =>
        coefficients θ (SymmetricProductSpace.mk fun k => a.chart.inv y.1 (r y.2 k)))
      (p.1, e₀) := by
    refine (contDiffAt_pi.2 fun i => ?_).contMDiffAt
    simp only [coefficients_mk]
    exact contDiffAt_coeff_prod_sub _ (fun k _ => (hG k).contDiffAt) _
  have hval : coefficients θ (SymmetricProductSpace.mk fun k => a.chart.inv p.1 (r e₀ k)) =
      coefficients θ p.2 := by
    rw [hr₀, show (SymmetricProductSpace.mk fun k => a.chart.inv p.1 (w k)) = p.2 by
      have h := map_mk (a.chart.inv p.1) w
      rw [hw, ← ofCoefficients_eq_map] at h
      exact h.symm.trans (by rw [he₀]; exact a.chart.point_coord hpa)]
  have hsymm : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (chartAt (Fin d → ℂ) p.2).symm (coefficients θ p.2) := by
    have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (x := p.2)).contMDiffAt
      ((chartAt (Fin d → ℂ) p.2).open_target.mem_nhds
        ((chartAt (Fin d → ℂ) p.2).map_source (mem_chart_source _ p.2)))
    rw [hc] at h ⊢
    exact h
  rw [hc, ← hval] at hsymm
  refine (hsymm.comp (p.1, e₀) hK).congr_of_eventuallyEq ?_
  have hev' : ∀ᶠ y : ℝ × (Fin d → ℂ) in 𝓝 (p.1, e₀),
      ofCoefficients (fun z => z) y.2 = SymmetricProductSpace.mk (r y.2) :=
    (continuousAt_snd (p := (p.1, e₀))).eventually hev
  filter_upwards [hev', eventually_point_mem a.chart hpa
    (continuousAt_snd.preimage_mem_nhds
      ((isOpen_setOf_forall_mem θ.open_source).mem_nhds hsrc))] with y hy1 hy2
  have hpt : a.chart.point y.1 y.2 =
      SymmetricProductSpace.mk fun k => a.chart.inv y.1 (r y.2 k) := by
    rw [IsFamilyChart.point, ofCoefficients_eq_map, hy1, map_mk]
    rfl
  show a.chart.point y.1 y.2 = ofCoefficients θ.symm
    (coefficients θ (SymmetricProductSpace.mk fun k => a.chart.inv y.1 (r y.2 k)))
  rw [← hpt, ofCoefficients_coefficients]
  conv_lhs => rw [← map_id' (a.chart.point y.1 y.2)]
  exact (map_congr fun q hq => θ.left_inv (hy2.2 q hq)).symm

end FloerAnalysis.SymFamily.IsComplexFamily
