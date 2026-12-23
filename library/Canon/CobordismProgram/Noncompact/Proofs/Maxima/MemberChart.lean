import Canon.CobordismProgram.Noncompact.Proofs.Maxima.SecondOrder

/-!
# Members read in a chart

A chart of the members of a family near a point is a section of a projection onto a subspace.  In
it a field tangent to the members has as second derivative, where a function is critical on the
member, the Hessian of the function in the chart, which is also what a curve in the member reads.

## Main definitions

* `CobordismProgram.Maxima.MemberChart`: the members as graphs over a subspace.
* `CobordismProgram.Maxima.HasRisingCurve`: a curve in a member along which a function curves
  upwards.

## Main results

* `CobordismProgram.Maxima.exists_memberChart`.
* `CobordismProgram.Maxima.hasRisingCurve_of_secondDeriv_pos`.
* `CobordismProgram.Maxima.hasRisingCurve_of_fibreDeriv_ne`.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

/-- In a member there is a curve through a point along which the function curves upwards. -/
def HasRisingCurve {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (M : Set A) (f : A → ℝ)
    (e : A) : Prop :=
  ∃ γ : ℝ → A, γ 0 = e ∧ (∀ᶠ r in 𝓝 0, γ r ∈ M) ∧ ContDiffAt ℝ ∞ γ 0 ∧
    0 < deriv (deriv fun r ↦ f (γ r)) 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [TopologicalSpace P] {S : Set (E × P)}

/-- The members near a point as the values of a section of a projection onto a subspace. -/
structure MemberChart (S : Set (E × P)) (T : Submodule ℝ E) where
  /-- The projection. -/
  proj : E →L[ℝ] T
  /-- The domain of the section. -/
  domain : Set (T × P)
  /-- Where the members are the values of the section. -/
  window : Set (E × P)
  /-- The section. -/
  sect : T × P → E
  proj_coe : ∀ v : T, proj v = v
  isOpen_domain : IsOpen domain
  isOpen_window : IsOpen window
  smooth : IsSmoothAlongFibres sect domain
  sect_mem : ∀ x ∈ domain, (sect x, x.2) ∈ S ∧ proj (sect x) = x.1
  unique : ∀ q ∈ window, q ∈ S → (proj q.1, q.2) ∈ domain ∧ sect (proj q.1, q.2) = q.1

/-- Every point of a fibrewise submanifold has a chart of the members. -/
theorem exists_memberChart {d : ℕ} (hS : IsFibrewiseSubmanifold d S) {q : E × P} (hq : q ∈ S) :
    ∃ (T : Submodule ℝ E) (C : MemberChart S T), q ∈ C.window ∧
      T = Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) := by
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : E →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ x : T, π x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  obtain ⟨O, W, σ, hO, hW, hqW, hσ, hval, huniq⟩ := hS.exists_graph hq (T := T) rfl π hπ
  exact ⟨T, ⟨π, O, W, σ, hπ, hO, hW, hσ, hval, huniq⟩, hqW, rfl⟩

namespace MemberChart

variable {T : Submodule ℝ E} (C : MemberChart S T)

/-- The coordinates of a point. -/
def coords (q : E × P) : T × P :=
  (C.proj q.1, q.2)

/-- The point of coordinates. -/
def point (x : T × P) : E × P :=
  (C.sect x, x.2)

omit [FiniteDimensional ℝ E] in
/-- The coordinates are continuous. -/
theorem continuous_coords : Continuous C.coords :=
  (C.proj.continuous.comp continuous_fst).prodMk continuous_snd

omit [FiniteDimensional ℝ E] in
/-- The point depends continuously on the coordinates. -/
theorem continuousOn_point : ContinuousOn C.point C.domain :=
  C.smooth.continuousOn.prodMk continuous_snd.continuousOn

omit [FiniteDimensional ℝ E] in
/-- A point of the members in the window is the point of its coordinates. -/
theorem point_coords {q : E × P} (hq : q ∈ C.window) (hqS : q ∈ S) : C.point (C.coords q) = q :=
  Prod.ext (C.unique q hq hqS).2 rfl

omit [FiniteDimensional ℝ E] in
/-- The coordinates of the point of coordinates. -/
theorem coords_point {x : T × P} (hx : x ∈ C.domain) : C.coords (C.point x) = x :=
  Prod.ext (C.sect_mem x hx).2 rfl

omit [FiniteDimensional ℝ E] in
/-- The points of coordinates are points of the members. -/
theorem point_mem {x : T × P} (hx : x ∈ C.domain) : C.point x ∈ S :=
  (C.sect_mem x hx).1

omit [FiniteDimensional ℝ E] in
/-- Near the coordinates of a point of the window the points lie in a given neighbourhood of
it. -/
theorem eventually_point_mem {q : E × P} (hq : q ∈ C.window) (hqS : q ∈ S) {W : Set (E × P)}
    (hW : W ∈ 𝓝 q) : ∀ᶠ x in 𝓝 (C.coords q), x ∈ C.domain ∧ C.point x ∈ W := by
  have hx : C.coords q ∈ C.domain := (C.unique q hq hqS).1
  refine (C.isOpen_domain.eventually_mem hx).and ?_
  exact (C.continuousOn_point.continuousAt (C.isOpen_domain.mem_nhds hx)).eventually
    (by rwa [C.point_coords hq hqS])

/-- The tangent space of a member is the image of the derivative of the section. -/
theorem tangent_eq {q : E × P} (hq : q ∈ C.window) (hqS : q ∈ S) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) =
      (fibreDeriv C.sect (C.coords q)).range :=
  span_tangentConeAt_of_graph C.proj C.proj_coe C.isOpen_domain C.isOpen_window C.smooth
    C.sect_mem C.unique hq hqS

omit [FiniteDimensional ℝ E] in
/-- The derivative of the section is a section of the projection. -/
theorem proj_fibreDeriv {x : T × P} (hx : x ∈ C.domain) (v : T) :
    C.proj (fibreDeriv C.sect x v) = v :=
  C.smooth.fibreDeriv_section C.isOpen_domain C.proj (ι := ContinuousLinearMap.id ℝ T)
    (fun y hy ↦ (C.sect_mem y hy).2) hx v

/-- A tangent vector is the derivative of the section on its projection. -/
theorem fibreDeriv_proj {q : E × P} (hq : q ∈ C.window) (hqS : q ∈ S) {v : E}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) :
    fibreDeriv C.sect (C.coords q) (C.proj v) = v := by
  rw [C.tangent_eq hq hqS] at hv
  obtain ⟨w, rfl⟩ := hv
  exact congrArg _ (C.proj_fibreDeriv (C.unique q hq hqS).1 w)

/-- A function in the chart. -/
def read (f : E × P → ℝ) (x : T × P) : ℝ :=
  f (C.point x)

omit [FiniteDimensional ℝ E] in
/-- A function in the chart is smooth along fibres. -/
theorem isSmoothAlongFibres_read {f : E × P → ℝ} (hf : IsSmoothAlongFibres f univ) :
    IsSmoothAlongFibres (C.read f) C.domain :=
  hf.comp C.smooth C.isOpen_domain isOpen_univ (mapsTo_univ _ _)

omit [FiniteDimensional ℝ E] in
/-- The derivative in the chart. -/
theorem fibreDeriv_read {f : E × P → ℝ} (hf : IsSmoothAlongFibres f univ) {x : T × P}
    (hx : x ∈ C.domain) (v : T) :
    fibreDeriv (C.read f) x v = fibreDeriv f (C.point x) (fibreDeriv C.sect x v) := by
  have h : HasFDerivAt (fun e ↦ C.read f (e, x.2))
      ((fibreDeriv f (C.point x)).comp (fibreDeriv C.sect x)) x.1 :=
    HasFDerivAt.comp (g := fun e ↦ f (e, x.2)) x.1 (hf.hasFDerivAt (q := C.point x) trivial)
      (C.smooth.hasFDerivAt hx)
  rw [show fibreDeriv (C.read f) x = _ from h.fderiv]
  rfl

/-- **The Hessian in the chart.** Where a function is critical on a member, the second derivative
along a tangent field is its Hessian in the chart. -/
theorem fieldDeriv_fieldDeriv_eq {f : E × P → ℝ} (hf : IsSmoothAlongFibres f univ)
    {X : E × P → E} (hX : IsSmoothAlongFibres X univ) (hT : IsTangentField X S) {q : E × P}
    (hq : q ∈ C.window) (hqS : q ∈ S)
    (hcrit : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
      fibreDeriv f q v = 0) :
    fieldDeriv X (fieldDeriv X f) q =
      fibreDeriv (fibreDeriv (C.read f)) (C.coords q) (C.proj (X q)) (C.proj (X q)) := by
  have hx : C.coords q ∈ C.domain := (C.unique q hq hqS).1
  set x₀ := C.coords q with hx₀
  have hq₀ : C.point x₀ = q := C.point_coords hq hqS
  have hXq := hT q hqS
  have hg : IsSmoothAlongFibres (C.read f) C.domain := C.isSmoothAlongFibres_read hf
  have hw : IsSmoothAlongFibres (fun x ↦ C.proj (X (C.point x))) C.domain :=
    (hX.comp C.smooth C.isOpen_domain isOpen_univ (mapsTo_univ _ _)).comp_left C.proj
  have hev : (fun e ↦ C.read (fieldDeriv X f) (e, x₀.2)) =ᶠ[𝓝 x₀.1]
      fun e ↦ fibreDeriv (C.read f) (e, x₀.2) (C.proj (X (C.point (e, x₀.2)))) := by
    filter_upwards [(Continuous.prodMk_left x₀.2).continuousAt.eventually
      (C.eventually_point_mem hq hqS (C.isOpen_window.mem_nhds hq))] with e he
    rw [C.fibreDeriv_read hf he.1]
    show fibreDeriv f (C.point (e, x₀.2)) (X (C.point (e, x₀.2))) = _
    refine congrArg _ ?_
    have := C.fibreDeriv_proj he.2 (C.point_mem he.1) (hT _ (C.point_mem he.1))
    rw [C.coords_point he.1] at this
    exact this.symm
  have hd := ((hg.fibreDeriv C.isOpen_domain).hasFDerivAt hx).clm_apply (hw.hasFDerivAt hx)
  have h₁ : fibreDeriv (C.read (fieldDeriv X f)) x₀ (C.proj (X q)) =
      fieldDeriv X (fieldDeriv X f) q := by
    rw [C.fibreDeriv_read (isSmoothAlongFibres_fieldDeriv isOpen_univ hX hf) hx,
      C.fibreDeriv_proj hq hqS hXq, hq₀]
    rfl
  rw [← h₁, show fibreDeriv (C.read (fieldDeriv X f)) x₀ = _ from hev.fderiv_eq.trans hd.fderiv]
  have h0 : ∀ v, fibreDeriv (C.read f) x₀ v = 0 := fun v ↦ by
    rw [C.fibreDeriv_read hf hx, hq₀]
    exact hcrit _ (C.tangent_eq hq hqS ▸ ⟨v, rfl⟩)
  simp [hq₀, show fibreDeriv (C.read f) x₀ = 0 from ContinuousLinearMap.ext h0]

end MemberChart

/-- The second derivative along a curve of a function critical at its start. -/
theorem deriv_deriv_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : W → ℝ}
    {δ : ℝ → W} (hh : ContDiffAt ℝ 2 h (δ 0)) (hδ : ContDiffAt ℝ 2 δ 0)
    (h0 : fderiv ℝ h (δ 0) = 0) :
    deriv (deriv (h ∘ δ)) 0 = fderiv ℝ (fderiv ℝ h) (δ 0) (deriv δ 0) (deriv δ 0) := by
  have hh1 : ∀ᶠ w in 𝓝 (δ 0), DifferentiableAt ℝ h w :=
    (hh.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hev : deriv (h ∘ δ) =ᶠ[𝓝 0] fun r ↦ fderiv ℝ h (δ r) (deriv δ r) := by
    filter_upwards [hδ.continuousAt.eventually hh1,
      (hδ.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (n := 2) (by simp)]
      with r hr hr'
    exact fderiv_comp_deriv r hr hr'
  have h2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (δ 0)) (δ 0) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hδ1 : HasDerivAt δ (deriv δ 0) 0 := (hδ.differentiableAt (by simp)).hasDerivAt
  have hδ2 : HasDerivAt (deriv δ) (deriv (deriv δ) 0) 0 := by
    have h := ((hδ.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).clm_apply (differentiableAt_const (1 : ℝ))
    exact (show DifferentiableAt ℝ (deriv δ) 0 from h).hasDerivAt
  have hd := ((h2.comp_hasDerivAt 0 hδ1).clm_apply hδ2).deriv
  simp only [Function.comp_apply] at hd
  rw [hev.deriv_eq, hd, h0]
  simp

variable {f : E × P → ℝ} {X : E × P → E} {q : E × P} {d : ℕ}

/-- **A curve from a field.** Where a function is critical on a member and the second derivative
along some tangent field is positive, some curve in the member rises. -/
theorem hasRisingCurve_of_secondDeriv_pos (hS : IsFibrewiseSubmanifold d S)
    (hf : IsSmoothAlongFibres f univ) {ι : Type} [Fintype ι] {V : ι → E × P → E}
    (hV : ∀ i, IsSmoothAlongFibres (V i) univ) (hT : ∀ i, IsTangentField (V i) S) (hqS : q ∈ S)
    (hcrit : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
      fibreDeriv f q v = 0)
    (hpos : 0 < secondDeriv V f q) :
    HasRisingCurve {e | (e, q.2) ∈ S} (fun e ↦ f (e, q.2)) q.1 := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < fieldDeriv (V i) (fieldDeriv (V i) f) q := by
    by_contra hno
    push Not at hno
    exact hpos.not_ge (Finset.sum_nonpos hno)
  obtain ⟨T, C, hq, -⟩ := exists_memberChart hS hqS
  rw [C.fieldDeriv_fieldDeriv_eq hf (hV i) (hT i) hq hqS hcrit] at hi
  obtain ⟨hx, hsec⟩ := C.unique q hq hqS
  set u := C.proj (V i q)
  set x₀ := C.proj q.1
  let δ : ℝ → T := fun r ↦ x₀ + r • u
  have hδ : ContDiff ℝ ∞ δ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hδ0 : δ 0 = x₀ := by simp [δ]
  have hδ' : deriv δ 0 = u := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
    rw [one_smul] at h
    exact h.deriv
  have hg := C.isSmoothAlongFibres_read hf
  have hgat : ContDiffAt ℝ ∞ (fun e ↦ C.read f (e, q.2)) x₀ := hg.1 (x₀, q.2) hx
  have h0 : fderiv ℝ (fun e ↦ C.read f (e, q.2)) x₀ = 0 := ContinuousLinearMap.ext fun v ↦ by
    show fibreDeriv (C.read f) (x₀, q.2) v = 0
    rw [C.fibreDeriv_read hf hx, show C.point (x₀, q.2) = q from C.point_coords hq hqS]
    exact hcrit _ (C.tangent_eq hq hqS ▸ ⟨v, rfl⟩)
  refine ⟨fun r ↦ C.sect (δ r, q.2), by simp [hδ0, hsec, x₀], ?_, ?_, ?_⟩
  · filter_upwards [(hδ.continuous.prodMk continuous_const).continuousAt.eventually
      (C.isOpen_domain.eventually_mem (show (δ 0, q.2) ∈ C.domain by rwa [hδ0]))] with r hr
    exact (C.sect_mem _ hr).1
  · exact ContDiffAt.comp (g := fun e ↦ C.sect (e, q.2)) 0
      (hδ0.symm ▸ C.smooth.1 (x₀, q.2) hx) hδ.contDiffAt
  · have h := deriv_deriv_comp (h := fun e ↦ C.read f (e, q.2)) (δ := δ)
      (hδ0.symm ▸ hgat.of_le (WithTop.coe_le_coe.2 le_top))
      (hδ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hδ0.symm ▸ h0)
    rw [hδ', hδ0] at h
    exact h ▸ hi

/-- Where a function is not critical on a member, some curve in the member rises. -/
theorem hasRisingCurve_of_fibreDeriv_ne (hS : IsFibrewiseSubmanifold d S)
    (hf : IsSmoothAlongFibres f univ) (hqS : q ∈ S) {v : E}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1))
    (hfv : fibreDeriv f q v ≠ 0) :
    HasRisingCurve {e | (e, q.2) ∈ S} (fun e ↦ f (e, q.2)) q.1 := by
  obtain ⟨T, C, hq, -⟩ := exists_memberChart hS hqS
  obtain ⟨hx, hsec⟩ := C.unique q hq hqS
  set u := C.proj v
  set x₀ := C.proj q.1
  let g : ℝ → ℝ := fun r ↦ C.read f (x₀ + r • u, q.2)
  have hl : ContDiff ℝ ∞ fun r : ℝ ↦ x₀ + r • u :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hl0 : x₀ + (0 : ℝ) • u = x₀ := by simp
  have hread := C.isSmoothAlongFibres_read hf
  have hg : ContDiffAt ℝ 2 g 0 := by
    have h : ContDiffAt ℝ ∞ (fun e ↦ C.read f (e, q.2)) (x₀ + (0 : ℝ) • u) :=
      hl0.symm ▸ hread.1 (x₀, q.2) hx
    exact (h.comp 0 hl.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  have hg1 : deriv g 0 = fibreDeriv f q v := by
    have h := (hread.hasFDerivAt (q := (x₀, q.2)) hx).comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀) (by simp)
    simp only [Function.comp_def, one_smul] at h
    refine h.deriv.trans ?_
    rw [C.fibreDeriv_read hf hx, show C.point (x₀, q.2) = q from C.point_coords hq hqS]
    exact congrArg _ (C.fibreDeriv_proj hq hqS hv)
  set a := (1 - deriv (deriv g) 0) / (2 * deriv g 0) with ha
  let w : ℝ → ℝ := fun r ↦ r + a * r ^ 2
  have hw : ContDiff ℝ ∞ w := contDiff_id.add (contDiff_const.mul (contDiff_id.pow 2))
  have hw1 : deriv w = fun r ↦ 1 + a * (2 * r) := funext fun r ↦
    ((hasDerivAt_id r).add (((hasDerivAt_id r).pow 2).const_mul a)).deriv.trans (by simp)
  have hw0 : w 0 = 0 := by simp [w]
  refine ⟨fun r ↦ C.sect (x₀ + w r • u, q.2), by simp [hw0, hsec, x₀], ?_, ?_, ?_⟩
  · filter_upwards [((hl.continuous.comp hw.continuous).prodMk
      continuous_const).continuousAt.eventually (C.isOpen_domain.eventually_mem
        (show (x₀ + w 0 • u, q.2) ∈ C.domain by rwa [hw0, hl0]))] with r hr
    exact (C.sect_mem _ hr).1
  · exact ContDiffAt.comp (g := fun e ↦ C.sect (e, q.2)) 0
      (show ContDiffAt ℝ ∞ _ (x₀ + w 0 • u) by rw [hw0, hl0]; exact C.smooth.1 (x₀, q.2) hx)
      (hl.comp hw).contDiffAt
  · have hev : deriv (g ∘ w) =ᶠ[𝓝 0] fun r ↦ deriv g (w r) * deriv w r := by
      filter_upwards [hw.continuous.continuousAt.eventually
        ((hw0.symm ▸ hg.eventually (by simp) : ∀ᶠ y in 𝓝 (w 0), ContDiffAt ℝ 2 g y))] with r hr
      exact deriv_comp r (hr.differentiableAt (by simp))
        (hw.differentiable (by simp)).differentiableAt
    have hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) (w 0) := by
      rw [hw0]
      have h := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).clm_apply (differentiableAt_const (1 : ℝ))
      exact (show DifferentiableAt ℝ (deriv g) 0 from h).hasDerivAt
    have hwd : HasDerivAt w 1 0 := by
      simpa [hw1] using ((hw.differentiable (by simp)) 0).hasDerivAt
    have hd2 := (hg2.comp 0 hwd).mul (((hasDerivAt_id (0 : ℝ)).const_mul (a * 2)).const_add 1)
    have e : deriv (deriv (g ∘ w)) 0 = deriv (deriv g) 0 + deriv g 0 * (a * 2) := by
      rw [hev.deriv_eq, hw1]
      have hfun : (fun r ↦ deriv g (w r) * (1 + a * (2 * r))) =
          (deriv g ∘ w) * fun r ↦ 1 + a * 2 * id r :=
        funext fun r ↦ by simp [mul_assoc]
      rw [hfun, hd2.deriv]
      simp [hw0]
    show 0 < deriv (deriv (g ∘ w)) 0
    rw [e, ha]
    have hne : deriv g 0 ≠ 0 := hg1 ▸ hfv
    field_simp
    norm_num

end CobordismProgram.Maxima
