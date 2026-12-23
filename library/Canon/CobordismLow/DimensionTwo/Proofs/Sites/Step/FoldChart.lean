import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Reflection

/-!
# Charts of families of saddles

A family of labelled bordisms with a concave fold form and a critical point of the last time in
each member has a chart: the patch, the critical values along the fold and the point where these
are critical, which moves continuously with the parameter.  Each member is then the whole region of
the model over the box, the critical point is its only one, and the frames of the members have
coordinates in the chart, continuous in the point.  Charts pass to pieces which keep the critical
points, and can be reflected in the second coordinate.

## Main definitions

* `CobordismLow.Sites.FoldChart σ`: a chart; `FoldChart.value₀`, `frameCoord`, `frameDet`.
* `CobordismLow.Sites.FoldChart.restrict`, `FoldChart.reflect`: pieces and reflection.

## Main results

* `CobordismLow.Sites.exists_foldChart`: charts exist, also with positively oriented frames at the
  centres.
* `CobordismLow.Sites.FoldChart.mem_dom_iff`, `critical_iff`, `frameCoord_spec`,
  `continuousOn_frameCoord`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- The zeros of a family of strictly decreasing continuous functions move continuously. -/
theorem continuous_zero_of_strictAnti {P : Type*} [TopologicalSpace P] {f : ℝ × P → ℝ}
    (hf : Continuous f) (hanti : ∀ s, StrictAnti fun x ↦ f (x, s)) {x : P → ℝ}
    (hx : ∀ s, f (x s, s) = 0) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun s₀ ↦ tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have h : 0 < f (c, s₀) := hx s₀ ▸ hanti s₀ hc
    filter_upwards [(hf.comp (Continuous.prodMk_right c)).continuousAt.eventually
      (eventually_gt_nhds h)] with s hs
    exact (hanti s).lt_iff_gt.1 (by simpa [hx s] using hs)
  · have h : f (c, s₀) < 0 := hx s₀ ▸ hanti s₀ hc
    filter_upwards [(hf.comp (Continuous.prodMk_right c)).continuousAt.eventually
      (eventually_lt_nhds h)] with s hs
    exact (hanti s).lt_iff_gt.1 (by simpa [hx s] using hs)

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}

/-- A member of a family has a critical point of the last time over each parameter. -/
def HasCriticalEverywhere (σ : StructuredFamily (fieldStructure labelType) m k a) : Prop :=
  ∀ s, ∃ e : Bordism.Ambient 2, (e, s) ∈ σ.family.total ∧
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) 1

/-- A chart of a family of saddles: a patch of the whole family with times `(X, μ X + Y ^ 2)`, with
`μ` strictly concave, and the critical point of `μ`, whose point lies in the patch. -/
structure FoldChart (σ : StructuredFamily (fieldStructure labelType) m k a) where
  /-- The number of coordinates. -/
  size : ℕ
  /-- The domain. -/
  dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)
  /-- The patch. -/
  map : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin size → ℝ) × (Fin 2 → ℝ)
  /-- The critical values along the fold. -/
  profile : ℝ × Canon.TopologicalSimplex a.len → ℝ
  /-- The critical point of the profile. -/
  centre : Canon.TopologicalSimplex a.len → ℝ
  isPatch : IsPatchOf σ.family.total univ dom map
  smooth : IsSmoothAlongFibres profile univ
  concave : ∀ s, IsConcave fun x ↦ profile (x, s)
  times : ∀ q ∈ dom, (map q).2 0 = q.1 0 ∧ (map q).2 1 = profile (q.1 0, q.2) + q.1 1 ^ 2
  deriv_centre : ∀ s, deriv (fun x ↦ profile (x, s)) (centre s) = 0
  centre_mem : ∀ s, (![centre s, 0], s) ∈ dom

variable {σ : StructuredFamily (fieldStructure labelType) m k a}

namespace FoldChart

variable (C : FoldChart σ) {s : Canon.TopologicalSimplex a.len}
  {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}

/-- The point of the ambient space under a point of the chart. -/
def point (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : Point 2 a.len :=
  inclPoint C.size (C.map q, q.2)

/-- The point of a coordinate is in the family. -/
theorem point_mem (hq : q ∈ C.dom) : C.point q ∈ σ.family.total :=
  (C.isPatch.mem_inter hq).2

/-- The parameter of a point of the chart. -/
theorem point_snd (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : (C.point q).2 = q.2 := by
  rw [point, inclPoint_eq]

/-- The times of a point of the chart. -/
theorem point_time (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :
    (C.point q).1.2 = (C.map q).2 := by
  rw [point, inclPoint_eq]
  rfl

/-- The profile is continuous. -/
theorem continuous_profile : Continuous C.profile :=
  continuousOn_univ.1 C.smooth.continuousOn

/-- The profile of a member has a derivative. -/
theorem hasDerivAt_profile (s : Canon.TopologicalSimplex a.len) (x : ℝ) :
    HasDerivAt (fun x ↦ C.profile (x, s)) (fibreDeriv C.profile (x, s) 1) x :=
  (C.smooth.hasFDerivAt (q := (x, s)) trivial).hasDerivAt

/-- The derivative of the profile is continuous in the point and the parameter. -/
theorem continuous_deriv_profile :
    Continuous fun z : ℝ × Canon.TopologicalSimplex a.len ↦
      deriv (fun x ↦ C.profile (x, z.2)) z.1 :=
  ((continuousOn_univ.1 (C.smooth.fibreDeriv isOpen_univ).continuousOn).clm_apply
    continuous_const).congr fun z ↦ (C.hasDerivAt_profile z.2 z.1).deriv.symm

/-- The derivative of the profile decreases. -/
theorem strictAnti_deriv (s : Canon.TopologicalSimplex a.len) :
    StrictAnti (deriv fun x ↦ C.profile (x, s)) :=
  strictAnti_of_deriv_neg fun z ↦ by simpa [iteratedDeriv_succ] using C.concave s z

/-- The centre is the only critical point of the profile. -/
theorem eq_centre {x : ℝ} (h : deriv (fun x ↦ C.profile (x, s)) x = 0) : x = C.centre s :=
  eq_of_fold_critical (C.concave s) h (C.deriv_centre s)

/-- The centre moves continuously. -/
theorem continuous_centre : Continuous C.centre :=
  continuous_zero_of_strictAnti C.continuous_deriv_profile C.strictAnti_deriv C.deriv_centre

/-- The profile rises up to the centre. -/
theorem strictMonoOn_profile (s : Canon.TopologicalSimplex a.len) :
    StrictMonoOn (fun x ↦ C.profile (x, s)) (Iic (C.centre s)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun x _ ↦ (C.hasDerivAt_profile s x).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Iic] at hx
      exact C.deriv_centre s ▸ C.strictAnti_deriv s hx

/-- The profile falls from the centre on. -/
theorem strictAntiOn_profile (s : Canon.TopologicalSimplex a.len) :
    StrictAntiOn (fun x ↦ C.profile (x, s)) (Ici (C.centre s)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x _ ↦ (C.hasDerivAt_profile s x).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ici] at hx
      exact C.deriv_centre s ▸ C.strictAnti_deriv s hx

/-- The centre is the maximum of the profile. -/
theorem profile_le_centre (s : Canon.TopologicalSimplex a.len) (x : ℝ) :
    C.profile (x, s) ≤ C.profile (C.centre s, s) := by
  rcases le_total x (C.centre s) with h | h
  · exact (C.strictMonoOn_profile s).monotoneOn h (mem_Iic.2 le_rfl) h
  · exact (C.strictAntiOn_profile s).antitoneOn (mem_Ici.2 le_rfl) h h

/-- The point of the centre. -/
def centrePoint (s : Canon.TopologicalSimplex a.len) : Point 2 a.len :=
  C.point (![C.centre s, 0], s)

/-- The critical value of a member. -/
def value₀ (s : Canon.TopologicalSimplex a.len) : ℝ := C.profile (C.centre s, s)

/-- The critical value moves continuously. -/
theorem continuous_value₀ : Continuous C.value₀ :=
  C.continuous_profile.comp (C.continuous_centre.prodMk continuous_id)

/-- A point of the chart is critical exactly at the centre. -/
theorem critical_iff (hq : q ∈ C.dom) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total (C.point q)) 1 ↔
      q.1 0 = C.centre q.2 ∧ q.1 1 = 0 := by
  refine (fold_critical_iff one_ne_zero C.isPatch C.smooth
    (fun q hq ↦ by rw [(C.times q hq).2, one_mul]) hq).trans ?_
  rw [and_comm]
  exact and_congr_left' ⟨C.eq_centre, fun h ↦ h ▸ C.deriv_centre q.2⟩

/-- The centre is a critical point. -/
theorem critical_centre (s : Canon.TopologicalSimplex a.len) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total (C.centrePoint s)) 1 :=
  (C.critical_iff (C.centre_mem s)).2 ⟨rfl, rfl⟩

/-- The times of the centre. -/
theorem time_centrePoint (s : Canon.TopologicalSimplex a.len) :
    (C.centrePoint s).1.2 0 = C.centre s ∧ (C.centrePoint s).1.2 1 = C.value₀ s := by
  have h := C.times _ (C.centre_mem s)
  simp only [centrePoint, point_time]
  exact ⟨h.1, by simpa [value₀] using h.2⟩

/-- The centre lies between the intervals of the first time. -/
theorem isBetween_centre (s : Canon.TopologicalSimplex a.len) :
    IsBetween (σ.family.intervals 0) (C.centre s) s := by
  have h := isBetween_of_not_surjects (i := 0) (C.point_mem (C.centre_mem s)) (Fin.zero_le 1)
    (C.critical_centre s)
  rwa [C.point_snd, show (C.point (![C.centre s, 0], s)).1.2 0 = C.centre s from
    (C.time_centrePoint s).1] at h

/-- The critical value lies between the intervals of the last time. -/
theorem isBetween_value₀ (s : Canon.TopologicalSimplex a.len) :
    IsBetween (σ.family.intervals 1) (C.value₀ s) s := by
  have h := isBetween_of_not_surjects (i := 1) (C.point_mem (C.centre_mem s)) le_rfl
    (C.critical_centre s)
  rwa [C.point_snd, show (C.point (![C.centre s, 0], s)).1.2 1 = C.value₀ s from
    (C.time_centrePoint s).2] at h

/-- The times of the centre lie in the box. -/
theorem centre_mem_box (s : Canon.TopologicalSimplex a.len) :
    C.centre s ∈ Ioo ((σ.family.intervals 0).lo 0 s)
        ((σ.family.intervals 0).hi (Fin.last _) s) ∧
      C.value₀ s ∈ Ioo ((σ.family.intervals 1).lo 0 s)
        ((σ.family.intervals 1).hi (Fin.last _) s) := by
  have h := σ.family.isBordismFamily_total.mem_box _ (C.point_mem (C.centre_mem s))
  have h₀ := h 0
  have h₁ := h 1
  simp only [timeParam] at h₀ h₁
  rw [C.point_snd, show (C.point (![C.centre s, 0], s)).1.2 0 = C.centre s from
    (C.time_centrePoint s).1] at h₀
  rw [C.point_snd, show (C.point (![C.centre s, 0], s)).1.2 1 = C.value₀ s from
    (C.time_centrePoint s).2] at h₁
  exact ⟨h₀, h₁⟩

/-- A coordinate has times over the box. -/
theorem mem_foldBox (hq : q ∈ C.dom) : q.1 ∈ foldBox σ.family 1 C.profile q.2 := by
  have h := C.isPatch.mem_box hq
  rwa [show (C.map q).2 = ![q.1 0, C.profile (q.1 0, q.2) + 1 * q.1 1 ^ 2] from funext fun r ↦ by
    fin_cases r
    · exact (C.times q hq).1
    · simpa using (C.times q hq).2] at h

/-- Each member is the whole region of the model over the box. -/
theorem mem_dom_iff : q ∈ C.dom ↔ q.1 ∈ foldBox σ.family 1 C.profile q.2 := by
  refine ⟨C.mem_foldBox, fun h ↦ ?_⟩
  have e := C.isPatch.setOf_eq_foldRegion (Or.inl rfl) C.smooth
    (fun q hq ↦ ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩) (s := q.2)
    (fun x _ hx ↦ (C.eq_centre hx).symm ▸ (C.centre_mem_box q.2).2)
    ⟨C.centre q.2, C.centre_mem_box q.2⟩ ⟨_, C.centre_mem q.2⟩
  exact (Set.ext_iff.1 e q.1).2 h

/-- The points of the family are the points of the chart. -/
theorem exists_point_eq {p : Point 2 a.len} (hp : p ∈ σ.family.total) :
    ∃ u, (u, p.2) ∈ C.dom ∧ C.point (u, p.2) = p := by
  obtain ⟨q, hq, he⟩ : p ∈ (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom := by
    rw [C.isPatch.image_eq]
    exact ⟨trivial, hp⟩
  have hs : q.2 = p.2 := by rw [← he]; simp [inclPoint_eq]
  exact ⟨q.1, hs ▸ hq, by rw [← hs]; exact he⟩

/-! ### Frames -/

/-- The derivative of the chart in the ambient space. -/
def push (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) (v : Fin 2 → ℝ) :
    Bordism.Ambient 2 :=
  inclLinear 2 C.size (fibreDeriv C.map q v)

/-- The pushed vectors determine the vectors. -/
theorem push_injective (hq : q ∈ C.dom) : Injective (C.push q) :=
  (LeftInverse.injective projLinear_inclLinear).comp (C.isPatch.injective_fibreDeriv q hq)

/-- The coordinates of the frame at a point of the chart. -/
def frameCoord (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : Fin 2 → Fin 2 → ℝ :=
  coordinateFrame σ C.map q

/-- The label at a point of the chart. -/
def labelCoord (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : ℝ × ℝ :=
  (coordinateValue σ C.map q).2

/-- The pushed coordinates are the frame. -/
theorem frameCoord_spec (hq : q ∈ C.dom) (j : Fin 2) :
    C.push q (C.frameCoord q j) = (value σ ⟨_, C.point_mem hq⟩).1 j :=
  C.isPatch.fibreDeriv_frame hq j

/-- The label of a point of the chart. -/
theorem labelCoord_spec (hq : q ∈ C.dom) :
    C.labelCoord q = (value σ ⟨_, C.point_mem hq⟩).2 := by
  simp only [labelCoord, C.isPatch.coordinateValue_eq hq]
  rfl

/-- The coordinates of a frame are independent. -/
theorem linearIndependent_frameCoord (hq : q ∈ C.dom) :
    LinearIndependent ℝ (C.frameCoord q) := by
  have h : LinearIndependent ℝ (value σ ⟨_, C.point_mem hq⟩).1 :=
    ((σ.str : TangentField labelType σ.family.total).isAdmissible ⟨_, C.point_mem hq⟩).1
  refine LinearIndependent.of_comp
    ((inclLinear 2 C.size).comp (fibreDeriv C.map q)).toLinearMap ?_
  convert h using 1
  exact funext fun j ↦ C.frameCoord_spec hq j

/-- The labels are continuous on the chart. -/
theorem continuousOn_labelCoord : ContinuousOn C.labelCoord C.dom :=
  C.isPatch.continuousOn_coordinateTag 0

/-- The coordinates of the frame are continuous on the chart. -/
theorem continuousOn_frameCoord : ContinuousOn C.frameCoord C.dom :=
  C.isPatch.continuousOn_frame

/-- The coordinates of the frame at the centre. -/
def centreFrame (s : Canon.TopologicalSimplex a.len) : Fin 2 → Fin 2 → ℝ :=
  C.frameCoord (![C.centre s, 0], s)

/-- The frame at the centre moves continuously. -/
theorem continuous_centreFrame : Continuous C.centreFrame :=
  C.continuousOn_frameCoord.comp_continuous
    ((continuous_pi (Fin.forall_fin_two.2 ⟨C.continuous_centre, continuous_const⟩)).prodMk
      continuous_id) C.centre_mem

/-- The frame at the centre is positively oriented in the chart. -/
def IsPositive : Prop := ∀ s, 0 < frameDet (C.centreFrame s)

end FoldChart

/-- A family with a concave fold form and a critical point in each member has a chart. -/
theorem exists_foldChart (h : IsFoldForm 1 IsConcave σ.family.total univ)
    (hc : HasCriticalEverywhere σ) : Nonempty (FoldChart σ) := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hconc, ht⟩ := h
  have key : ∀ s, ∃ x, deriv (fun x ↦ μ (x, s)) x = 0 ∧ (![x, 0], s) ∈ dom := fun s ↦ by
    obtain ⟨e, he, hns⟩ := hc s
    obtain ⟨⟨u, s'⟩, hq, hqe⟩ : (e, s) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
      rw [hφ.image_eq]
      exact ⟨trivial, he⟩
    have hs : s' = s := by
      have := congrArg Prod.snd hqe
      simpa [inclPoint_eq] using this
    subst hs
    rw [← hqe] at hns
    obtain ⟨h₁, h₀⟩ := (fold_critical_iff one_ne_zero hφ hμ (fun q hq ↦ (ht q hq).2) hq).1 hns
    refine ⟨u 0, h₀, ?_⟩
    rwa [show ![u 0, 0] = u from funext fun i ↦ by fin_cases i <;> simp [← h₁]]
  choose x hx hxd using key
  exact ⟨⟨N, dom, φ, μ, x, hφ, hμ, hconc,
    fun q hq ↦ ⟨(ht q hq).1, by rw [(ht q hq).2, one_mul]⟩, hx, hxd⟩⟩

namespace FoldChart

/-- The chart reflected in the first axis. -/
def reflect (C : FoldChart σ) : FoldChart σ where
  size := C.size
  dom := {q | (reflectEquiv q.1, q.2) ∈ C.dom}
  map q := C.map (reflectEquiv q.1, q.2)
  profile := C.profile
  centre := C.centre
  isPatch := C.isPatch.reflect
  smooth := C.smooth
  concave := C.concave
  times q hq := by
    have h := C.times _ hq
    simp only [reflectEquiv_apply] at h
    simpa [reflectEquiv_apply] using h
  deriv_centre := C.deriv_centre
  centre_mem s := by simpa [reflectEquiv_apply] using C.centre_mem s

/-- The frames in the reflected chart. -/
theorem frameCoord_reflect (C : FoldChart σ) {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ C.reflect.dom) (j : Fin 2) :
    C.reflect.frameCoord q j = reflectEquiv (C.frameCoord (reflectEquiv q.1, q.2) j) := by
  have hq' : (reflectEquiv q.1, q.2) ∈ C.dom := hq
  have h := (C.isPatch.coordinateFrame_eq_of_eventually C.reflect.isPatch reflectEquiv hq'
    (show (reflectEquiv (reflectEquiv (reflectEquiv q.1)), q.2) ∈ C.dom by
      rw [reflectEquiv_reflectEquiv]; exact hq')
    (Eventually.of_forall fun v ↦ by
      show inclPoint C.size (C.map (reflectEquiv (reflectEquiv v), q.2), q.2) = _
      rw [reflectEquiv_reflectEquiv])).1
  rw [reflectEquiv_reflectEquiv] at h
  exact congrFun h j

/-- A chart or its reflection is positive. -/
theorem isPositive_or_reflect (C : FoldChart σ) : C.IsPositive ∨ C.reflect.IsPositive := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hc : Continuous fun s ↦ frameDet (C.centreFrame s) := by
    have := C.continuous_centreFrame
    unfold frameDet
    fun_prop
  have hne : ∀ s, frameDet (C.centreFrame s) ≠ 0 := fun s ↦
    frameDet_ne_zero (C.linearIndependent_frameCoord (C.centre_mem s))
  by_contra h
  simp only [IsPositive, not_or, not_forall, not_lt] at h
  obtain ⟨⟨s₀, h₀⟩, ⟨s₁, h₁⟩⟩ := h
  have hfl : ∀ s, frameDet (C.reflect.centreFrame s) = -frameDet (C.centreFrame s) := fun s ↦ by
    have hmem := C.reflect.centre_mem s
    simp only [centreFrame, frameDet, C.frameCoord_reflect (q := (![C.centre s, 0], s)) hmem,
      show C.reflect.centre = C.centre from rfl, reflectEquiv_apply]
    simp
    ring
  rw [hfl, neg_nonpos] at h₁
  obtain ⟨s, hs⟩ := intermediate_value_univ s₀ s₁ hc ⟨h₀, h₁⟩
  exact hne s hs

/-- A family with a concave fold form and a critical point in each member has a positive chart. -/
theorem exists_isPositive (h : IsFoldForm 1 IsConcave σ.family.total univ)
    (hc : HasCriticalEverywhere σ) : ∃ C : FoldChart σ, C.IsPositive := by
  obtain ⟨C⟩ := exists_foldChart h hc
  exact C.isPositive_or_reflect.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩

/-! ### Pieces -/

variable {τ : StructuredFamily (fieldStructure labelType) m' k' b}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- A chart of a family gives one of a piece which contains the centres. -/
def restrict (C : FoldChart σ) (hτ : Stage.IsPiece 0 σ τ c)
    (hmem : ∀ s, ((C.centrePoint (c s)).1, s) ∈ τ.family.total) : FoldChart τ where
  size := C.size
  dom := {q | (q.1, c q.2) ∈ C.dom ∧ inclPoint C.size (C.map (q.1, c q.2), q.2) ∈ τ.family.total}
  map q := C.map (q.1, c q.2)
  profile q := C.profile (q.1, c q.2)
  centre s := C.centre (c s)
  isPatch := by simpa using C.isPatch.piece hτ
  smooth := (C.smooth.pullback c.continuous).mono fun _ _ ↦ trivial
  concave s := C.concave (c s)
  times q hq := C.times _ hq.1
  deriv_centre s := C.deriv_centre (c s)
  centre_mem s := ⟨C.centre_mem (c s), by
    have h := hmem s
    simp only [centrePoint, point, inclPoint_eq] at h ⊢
    exact h⟩

/-- The frame coordinates of a restricted chart. -/
theorem frameCoord_restrict (C : FoldChart σ) (hτ : Stage.IsPiece 0 σ τ c)
    (hmem : ∀ s, ((C.centrePoint (c s)).1, s) ∈ τ.family.total)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ (C.restrict hτ hmem).dom) :
    (C.restrict hτ hmem).frameCoord q = C.frameCoord (q.1, c q.2) ∧
      (C.restrict hτ hmem).labelCoord q = C.labelCoord (q.1, c q.2) := by
  exact C.isPatch.coordinateFrame_piece hτ hq.1 hq.2

end FoldChart

end CobordismLow.Sites
