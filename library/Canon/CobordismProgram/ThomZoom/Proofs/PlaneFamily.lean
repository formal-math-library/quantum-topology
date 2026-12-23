import Canon.CobordismProgram.ThomZoom.Proofs.Planes
import Canon.Topology.Grassmannian

/-!
# Families of affine planes

A continuous linear plane, a continuous point orthogonal to it and a continuous admissible value,
given on an open set of parameters and running off to infinity at its complement, are the same
thing as a family of affine planes with constant values and empty members.

## Main definitions

* `CobordismProgram.Submanifolds.PlaneValue`: the values admissible at some linear `d`-plane.
* `CobordismProgram.Submanifolds.planeMember`: an affine plane with a constant value.

## Main results

* `CobordismProgram.Submanifolds.planeClass_isMember_planeData`: such data give families.
* `CobordismProgram.Submanifolds.exists_planeData`: families give such data.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ}

/-- Projections onto planes are idempotent. -/
theorem grassmannian_apply_apply (Q : RealGrassmannian d E) (x : E) : Q.1 (Q.1 x) = Q.1 x := by
  change (Q.1 * Q.1) x = Q.1 x
  rw [Q.2.1.isIdempotentElem.eq]

/-- A vector lies in the plane exactly when the projection fixes it. -/
theorem mem_toSubmodule_iff (Q : RealGrassmannian d E) (x : E) :
    x ∈ Q.toSubmodule ↔ Q.1 x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ grassmannian_apply_apply Q y, fun h ↦ ⟨x, h⟩⟩

/-- A point of an affine plane is at least as long as the foot of the plane. -/
theorem norm_le_of_mem_plane (Q : RealGrassmannian d E) {x w : E} (hw : Q.1 w = 0)
    (hx : Q.1 x = x - w) : ‖w‖ ≤ ‖x‖ := by
  have horth : inner ℝ (Q.1 x) w = 0 := by
    have h := congrArg (fun A : E →L[ℝ] E ↦ inner ℝ (A x) w) Q.2.1.isSelfAdjoint.adjoint_eq
    simp only [ContinuousLinearMap.adjoint_inner_left] at h
    rw [← h, hw, inner_zero_right]
  have h2 : ‖x‖ ^ 2 = ‖Q.1 x‖ ^ 2 + ‖w‖ ^ 2 := by
    have hsum : Q.1 x + w = x := by rw [hx, sub_add_cancel]
    conv_lhs => rw [← hsum]
    rw [sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  nlinarith [norm_nonneg x, norm_nonneg w, sq_nonneg ‖Q.1 x‖]

/-- The values admissible at some linear plane of dimension `d`. -/
abbrev PlaneValue (D : FieldKind E) (d : ℕ) : Type :=
  {y : D.Value // ∃ W : Submodule ℝ E, Module.finrank ℝ W = d ∧ D.IsAdmissible W y}

/-- A map assigning to every value the plane at which it is admissible. -/
def IsPlaneMap (D : FieldKind E) (L : C(PlaneValue D d, RealGrassmannian d E)) : Prop :=
  ∀ (y : PlaneValue D d) (W : Submodule ℝ E), Module.finrank ℝ W = d →
    D.IsAdmissible W y.1 → (L y).toSubmodule = W

variable {D : FieldKind E} (L : C(PlaneValue D d, RealGrassmannian d E))

open Classical in
/-- The affine plane through `w` along the plane of `y`, with the value `y`. -/
def planeMember (y : PlaneValue D d) (w : E) : Member D :=
  fun e ↦ if (L y).1 e = e - w then some y.1 else none

/-- The points of a plane member. -/
theorem mem_carrier_planeMember (y : PlaneValue D d) (w e : E) :
    e ∈ carrier (planeMember L y w) ↔ (L y).1 e = e - w := by
  classical
  simp only [carrier, planeMember, mem_ofPred_eq]
  split_ifs with h <;> simp [h]

/-- The value of a plane member at its points. -/
theorem planeMember_of_mem {y : PlaneValue D d} {w e : E}
    (h : e ∈ carrier (planeMember L y w)) : planeMember L y w e = some y.1 :=
  if_pos ((mem_carrier_planeMember L y w e).1 h)

/-- The foot lies in the plane. -/
theorem self_mem_planeMember (y : PlaneValue D d) {w : E} (hw : (L y).1 w = 0) :
    w ∈ carrier (planeMember L y w) :=
  (mem_carrier_planeMember L y w w).2 (by rw [hw, sub_self])

/-- An affine plane in the form of a member is a plane member. -/
theorem isPlaneMember_planeMember (y : PlaneValue D d) {w : E} (hw : (L y).1 w = 0) :
    IsPlaneMember D d (planeMember L y w) := by
  refine .inr ⟨(L y).toSubmodule, w, y.1, (L y).2.2, fun e ↦ ?_,
    fun e he ↦ planeMember_of_mem L he⟩
  rw [mem_carrier_planeMember, mem_toSubmodule_iff, map_sub, hw, sub_zero]

variable {L} {P : Type} [TopologicalSpace P]

omit [FiniteDimensional ℝ E] in
/-- A map affine in the point with coefficients continuous in the parameter is smooth along
fibres. -/
theorem isSmoothAlongFibres_affine {B : Set P} (hB : IsOpen B) {A : P → E →L[ℝ] E} {b : P → E}
    (hA : ContinuousOn A B) (hb : ContinuousOn b B) :
    IsSmoothAlongFibres (fun z : E × P ↦ A z.2 z.1 + b z.2) (Prod.snd ⁻¹' B) := by
  have hU : IsOpen (Prod.snd ⁻¹' B : Set (E × P)) := hB.preimage continuous_snd
  have hd : ∀ z : E × P, HasFDerivAt (fun e ↦ A z.2 e + b z.2) (A z.2) z.1 := fun z ↦
    (A z.2).hasFDerivAt.add_const _
  have hc : ContinuousOn (fun z : E × P ↦ A z.2 z.1 + b z.2) (Prod.snd ⁻¹' B) :=
    ((hA.comp continuous_snd.continuousOn fun _ h ↦ h).clm_apply continuous_fst.continuousOn).add
      (hb.comp continuous_snd.continuousOn fun _ h ↦ h)
  refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_
  cases k with
  | zero => exact (IsContDiffAlongFibres.zero_iff hU).2 hc
  | succ k =>
    refine (IsContDiffAlongFibres.succ_iff hU).2
      ⟨hc, fun z _ ↦ (hd z).differentiableAt, ?_⟩
    refine (IsContDiffAlongFibres.congr (f := fun z : E × P ↦ A z.2) ?_ hU fun z _ ↦ (hd z).fderiv)
    refine ⟨fun z _ ↦ contDiffAt_const (c := A z.2), fun i _ ↦ ?_⟩
    cases i with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] E)).symm.continuous.comp_continuousOn
        (hA.comp continuous_snd.continuousOn fun _ h ↦ h)
    | succ i =>
      simp only [iteratedFDeriv_succ_const]
      exact continuousOn_const

open Classical in
/-- The members given by plane data on a set of parameters. -/
def planeData (L : C(PlaneValue D d, RealGrassmannian d E)) (O : Set P) (y : O → PlaneValue D d)
    (w : O → E) (s : P) : Member D :=
  if h : s ∈ O then planeMember L (y ⟨s, h⟩) (w ⟨s, h⟩) else emptyMember D

omit [TopologicalSpace P] in
/-- The graph of the members given by plane data. -/
theorem mem_familyGraph_planeData {O : Set P} {y : O → PlaneValue D d} {w : O → E} {q : E × P} :
    q ∈ familyGraph (planeData L O y w) ↔
      ∃ h : q.2 ∈ O, (L (y ⟨q.2, h⟩)).1 q.1 = q.1 - w ⟨q.2, h⟩ := by
  show q.1 ∈ carrier (planeData L O y w q.2) ↔ _
  by_cases h : q.2 ∈ O
  · simp [planeData, h, mem_carrier_planeMember]
  · simp [planeData, h, carrier_emptyMember]

/-- Continuous plane data running off to infinity give families of planes. -/
theorem planeClass_isMember_planeData (hL : IsPlaneMap D L) {O : Set P} (hO : IsOpen O)
    {y : O → PlaneValue D d} {w : O → E} (hy : Continuous y) (hw : Continuous w)
    (horth : ∀ s, (L (y s)).1 (w s) = 0)
    (hesc : ∀ s ∉ O, ∀ R : ℝ, ∀ᶠ s' in 𝓝 s, ∀ h : s' ∈ O, R < ‖w ⟨s', h⟩‖) :
    (planeClass D d).IsMember (planeData L O y w) := by
  classical
  refine ⟨⟨fun _ ↦ subset_univ _, fun q₀ hq₀ ↦ ?_, fun q₀ hq₀ _ ↦ ?_, ?_, fun q ↦ ?_⟩, fun s ↦ ?_⟩
  · obtain ⟨h₀, he₀⟩ := mem_familyGraph_planeData.1 hq₀
    set T := (L (y ⟨q₀.2, h₀⟩)).toSubmodule
    let pr : P → E →L[ℝ] E := fun s ↦ if h : s ∈ O then (L (y ⟨s, h⟩)).1 else 0
    let w' : P → E := fun s ↦ if h : s ∈ O then w ⟨s, h⟩ else 0
    have hpr : ContinuousOn pr O := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_subtype_val.comp (L.continuous.comp hy)).congr fun s ↦ by
        simp [pr, domRestrict_apply])
    have hw' : ContinuousOn w' O := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hw.congr fun s ↦ by simp [w', domRestrict_apply]
    set Q₀ := pr q₀.2
    let A : P → E →L[ℝ] E := fun s ↦ Q₀ * pr s + (1 - Q₀) * (1 - pr s)
    have hA : ContinuousOn A O :=
      (continuousOn_const.mul hpr).add (continuousOn_const.mul (continuousOn_const.sub hpr))
    have hQ₀ : ∀ x, Q₀ (Q₀ x) = Q₀ x := fun x ↦ by
      simp only [Q₀, pr, h₀, dite_true]
      exact grassmannian_apply_apply _ x
    have hA₀ : A q₀.2 = 1 := ContinuousLinearMap.ext fun x ↦ by simp [A, Q₀.map_sub, hQ₀, Q₀]
    let B : Set P := O ∩ {s | IsUnit (A s)}
    have hB : IsOpen B := hA.isOpen_inter_preimage hO Units.isOpen
    have hq₀B : q₀.2 ∈ B := ⟨h₀, show IsUnit (A q₀.2) by rw [hA₀]; exact isUnit_one⟩
    let Ainv : P → E →L[ℝ] E := fun s ↦ Ring.inverse (A s)
    have hAB : ContinuousOn A B := hA.mono inter_subset_left
    have hAinv : ContinuousOn Ainv B := fun s hs ↦ by
      obtain ⟨u, hu⟩ := hs.2
      exact (show ContinuousAt Ring.inverse (A s) from hu ▸ NormedRing.inverse_continuousAt u)
        |>.comp_continuousWithinAt (hAB s hs)
    have hinv : ∀ s ∈ B, ∀ x, A s (Ainv s x) = x ∧ Ainv s (A s x) = x := fun s hs x ↦
      ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ hs.2) x,
        DFunLike.congr_fun (Ring.inverse_mul_cancel _ hs.2) x⟩
    let Φ : OpenPartialHomeomorph (E × P) (E × P) :=
      { toFun := fun z ↦ (A z.2 z.1 + -(A z.2 (w' z.2)), z.2)
        invFun := fun z ↦ (Ainv z.2 z.1 + w' z.2, z.2)
        source := Prod.snd ⁻¹' B
        target := Prod.snd ⁻¹' B
        map_source' := fun _ h ↦ h
        map_target' := fun _ h ↦ h
        left_inv' := fun z hz ↦ Prod.ext (by
          simp [map_add, map_neg, (hinv _ hz _).2]) rfl
        right_inv' := fun z hz ↦ Prod.ext (by simp [map_add, (hinv _ hz _).1]) rfl
        open_source := hB.preimage continuous_snd
        open_target := hB.preimage continuous_snd
        continuousOn_toFun := ((isSmoothAlongFibres_affine hB hAB
          (hAB.clm_apply (hw'.mono inter_subset_left)).neg).continuousOn).prodMk
            continuous_snd.continuousOn
        continuousOn_invFun := ((isSmoothAlongFibres_affine hB hAinv
          (hw'.mono inter_subset_left)).continuousOn).prodMk continuous_snd.continuousOn }
    refine ⟨Φ, T, hq₀B, (L (y ⟨q₀.2, h₀⟩)).2.2, fun _ _ ↦ rfl,
      isSmoothAlongFibres_affine hB hAB (hAB.clm_apply (hw'.mono inter_subset_left)).neg,
      isSmoothAlongFibres_affine hB hAinv (hw'.mono inter_subset_left), fun z hz ↦ ?_⟩
    have hzO : z.2 ∈ O := hz.1
    rw [mem_familyGraph_planeData]
    show (∃ h : z.2 ∈ O, (L (y ⟨z.2, h⟩)).1 z.1 = z.1 - w ⟨z.2, h⟩) ↔
      A z.2 z.1 + -(A z.2 (w' z.2)) ∈ T
    have hprz : pr z.2 = (L (y ⟨z.2, hzO⟩)).1 := dif_pos hzO
    have hwz : w' z.2 = w ⟨z.2, hzO⟩ := dif_pos hzO
    set x := z.1 - w ⟨z.2, hzO⟩
    have hidem : pr z.2 (pr z.2 x) = pr z.2 x := by rw [hprz]; exact grassmannian_apply_apply _ _
    have hx : (L (y ⟨z.2, hzO⟩)).1 z.1 = x ↔ pr z.2 x = x := by
      rw [hprz, map_sub, horth, sub_zero]
    rw [show A z.2 z.1 + -(A z.2 (w' z.2)) = A z.2 x by simp [x, hwz, sub_eq_add_neg],
      mem_toSubmodule_iff, show (L (y ⟨q₀.2, h₀⟩)).1 = Q₀ by simp [Q₀, pr, h₀]]
    constructor
    · rintro ⟨h, hh⟩
      have hpx := hx.1 hh
      simp [A, hQ₀, hpx]
    · intro hh
      have hcalc : A z.2 (pr z.2 x) = A z.2 x := by
        have h1 : A z.2 (pr z.2 x) = Q₀ (pr z.2 x) := by simp [A, hidem]
        have h2 : Q₀ (A z.2 x) = Q₀ (pr z.2 x) := by simp [A, Q₀.map_add, Q₀.map_sub, hQ₀]
        rw [h1, ← h2, hh]
      refine ⟨hzO, hx.2 ?_⟩
      rw [← (hinv _ hz (pr z.2 x)).2, hcalc, (hinv _ hz x).2]
  · -- closedness
    by_cases h₀ : q₀.2 ∈ O
    · refine mem_familyGraph_planeData.2 ⟨h₀, ?_⟩
      let g : {q : E × P // q.2 ∈ O} → E := fun q ↦
        (L (y ⟨q.1.2, q.2⟩)).1 q.1.1 - (q.1.1 - w ⟨q.1.2, q.2⟩)
      have hs : Continuous fun q : {q : E × P // q.2 ∈ O} ↦ (⟨q.1.2, q.2⟩ : O) :=
        (continuous_snd.comp continuous_subtype_val).subtype_mk _
      have hx : Continuous fun q : {q : E × P // q.2 ∈ O} ↦ q.1.1 :=
        continuous_fst.comp continuous_subtype_val
      have hg : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage
        (((continuous_subtype_val.comp (L.continuous.comp (hy.comp hs))).clm_apply hx).sub
          (hx.sub (hw.comp hs)))
      have hmem : (⟨q₀, h₀⟩ : {q : E × P // q.2 ∈ O}) ∈ closure (g ⁻¹' {0}) := by
        rw [closure_subtype]
        refine closure_mono ?_ ((hO.preimage continuous_snd).inter_closure ⟨h₀, hq₀⟩)
        rintro q ⟨hqO, hq⟩
        obtain ⟨h', hh⟩ := mem_familyGraph_planeData.1 hq
        exact ⟨⟨q, h'⟩, sub_eq_zero.2 hh, rfl⟩
      exact sub_eq_zero.1 (hg.closure_subset hmem)
    · exfalso
      obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := mem_closure_iff_nhds.1 hq₀ _ (prod_mem_nhds
        (Metric.ball_mem_nhds q₀.1 one_pos) (hesc q₀.2 h₀ (‖q₀.1‖ + 1)))
      obtain ⟨h, hh⟩ := mem_familyGraph_planeData.1 hq
      have := norm_le_of_mem_plane _ (horth _) hh
      have h1 := hq2 h
      have h2 : ‖q.1‖ ≤ ‖q₀.1‖ + dist q.1 q₀.1 := by
        rw [dist_eq_norm]
        exact norm_le_insert' _ _
      linarith [Metric.mem_ball.1 hq1]
  · let f : familyGraph (planeData L O y w) → O := fun q ↦
      ⟨q.1.2, (mem_familyGraph_planeData.1 q.2).choose⟩
    have hf : Continuous f := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    refine (continuous_subtype_val.comp (hy.comp hf)).congr fun q ↦ Option.some_injective _ ?_
    have h := (mem_familyGraph_planeData.1 q.2).choose
    rw [some_fieldValue]
    have hq := q.2
    simp only [planeData, h, dite_true]
    exact (planeMember_of_mem L ((mem_carrier_planeMember L _ _ _).2
      (mem_familyGraph_planeData.1 hq).choose_spec)).symm
  · obtain ⟨h, hh⟩ := mem_familyGraph_planeData.1 q.2
    obtain ⟨W, hW, hadm⟩ := (y ⟨q.1.2, h⟩).2
    have hval : fieldValue (planeData L O y w) q = (y ⟨q.1.2, h⟩).1 := by
      refine Option.some_injective _ ?_
      rw [some_fieldValue]
      simp only [planeData, h, dite_true]
      exact planeMember_of_mem L ((mem_carrier_planeMember L _ _ _).2 hh)
    have hcar : ∀ e, e ∈ carrier (planeData L O y w q.1.2) ↔
        e - w ⟨q.1.2, h⟩ ∈ (L (y ⟨q.1.2, h⟩)).toSubmodule := fun e ↦ by
      simp only [planeData, h, dite_true]
      rw [mem_carrier_planeMember, mem_toSubmodule_iff, map_sub, horth, sub_zero]
    rw [hval]
    show D.IsAdmissible (Submodule.span ℝ _) _
    rw [span_tangentConeAt_plane hcar q.2, hL _ W hW hadm]
    exact hadm
  · by_cases h : s ∈ O
    · simp only [planeData, h, dite_true]
      exact isPlaneMember_planeMember L _ (horth _)
    · simp only [planeData, h, dite_false]
      exact .inl rfl

/-- A family of planes comes from continuous plane data running off to infinity. -/
theorem exists_planeData (hL : IsPlaneMap D L) {v : P → Member D}
    (hv : (planeClass D d).IsMember v) :
    ∃ (O : Set P) (y : O → PlaneValue D d) (w : O → E), IsOpen O ∧ Continuous y ∧ Continuous w ∧
      (∀ s, (L (y s)).1 (w s) = 0) ∧
      (∀ s ∉ O, ∀ R : ℝ, ∀ᶠ s' in 𝓝 s, ∀ h : s' ∈ O, R < ‖w ⟨s', h⟩‖) ∧
      ∀ s, v s = planeData L O y w s := by
  classical
  obtain ⟨hfam, hpl⟩ := hv
  let O : Set P := {s | (carrier (v s)).Nonempty}
  choose e he using fun s : O ↦ s.2
  have hval : ∀ s : O, ∀ x, (hx : x ∈ carrier (v s)) →
      fieldValue v ⟨(x, s.1), hx⟩ = fieldValue v ⟨(e s, s.1), he s⟩ := fun s x hx ↦ by
    rcases hpl s with h | ⟨T, a, c, -, -, hc⟩
    · have hx' := hx
      rw [h, carrier_emptyMember] at hx'
      exact hx'.elim
    · exact Option.some_injective _ (by
        rw [some_fieldValue, some_fieldValue, hc x hx, hc _ (he s)])
  let y : O → PlaneValue D d := fun s ↦ ⟨fieldValue v ⟨(e s, s.1), he s⟩, _,
    hfam.isSubmanifold.finrank_span_tangentConeAt (p := (e s, s.1)) (he s),
    hfam.isAdmissible ⟨(e s, s.1), he s⟩⟩
  let w : O → E := fun s ↦ e s - (L (y s)).1 (e s)
  have hplane : ∀ s : O, ∀ x, x ∈ carrier (v s) ↔ (L (y s)).1 x = x - w s := fun s x ↦ by
    rcases hpl s with h | ⟨T, a, c, hT, hcar, -⟩
    · have := he s
      rw [h, carrier_emptyMember] at this
      exact this.elim
    · have hLT : (L (y s)).toSubmodule = T := by
        rw [hL (y s) _ (hfam.isSubmanifold.finrank_span_tangentConeAt (p := (e s, s.1)) (he s))
          (hfam.isAdmissible ⟨(e s, s.1), he s⟩)]
        exact span_tangentConeAt_plane hcar (he s)
      have hes := (hcar _).1 (he s)
      rw [hcar, ← T.sub_mem_iff_left hes, sub_sub_sub_cancel_right, ← hLT, mem_toSubmodule_iff,
        map_sub]
      simp only [w]
      exact ⟨fun h ↦ by rw [sub_eq_iff_eq_add.1 h]; abel, fun h ↦ by rw [h]; abel⟩
  have hloc : ∀ s₀ : O, ∃ (B : Set P) (g : B → E), IsOpen B ∧ s₀.1 ∈ B ∧ Continuous g ∧
      ∀ s : B, g s ∈ carrier (v s) := fun s₀ ↦ by
    obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
      (Submodule.span ℝ (tangentConeAt ℝ {x | (x, s₀.1) ∈ familyGraph v} (e s₀))).subtype
      (Submodule.ker_subtype _)
    obtain ⟨U, W, σ, hU, -, hW, hσ, hmem, huniq⟩ := hfam.isSubmanifold.exists_graph
      (p := (e s₀, s₀.1)) (he s₀) rfl π₀.toContinuousLinearMap fun z ↦ DFunLike.congr_fun hπ₀ z
    obtain ⟨hzU, -⟩ := huniq _ hW (he s₀)
    set z := π₀.toContinuousLinearMap (e s₀)
    exact ⟨{s | (z, s) ∈ U}, fun s ↦ σ (z, s.1), hU.preimage (Continuous.prodMk_right z), hzU,
      hσ.continuousOn.comp_continuous ((Continuous.prodMk_right z).comp continuous_subtype_val)
        fun s ↦ s.2, fun s ↦ (hmem _ s.2).1⟩
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun s hs ↦ by
    obtain ⟨B, g, hB, hsB, -, hg⟩ := hloc ⟨s, hs⟩
    exact mem_of_superset (hB.mem_nhds hsB) fun s' hs' ↦ ⟨g ⟨s', hs'⟩, hg ⟨s', hs'⟩⟩
  have hcont : ∀ s₀, ContinuousAt y s₀ ∧ ContinuousAt w s₀ := fun s₀ ↦ by
    obtain ⟨B, g, hB, hsB, hg, hgv⟩ := hloc s₀
    let B' : Set O := Subtype.val ⁻¹' B
    let g' : B' → E := fun s ↦ g ⟨s.1.1, s.2⟩
    have hg' : Continuous g' :=
      hg.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hval' : Continuous fun s : B' ↦ fieldValue v ⟨(g' s, s.1.1), hgv ⟨s.1.1, s.2⟩⟩ :=
      hfam.continuous_value.comp ((hg'.prodMk
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    have hy : Continuous fun s : B' ↦ y s.1 :=
      (hval'.congr fun s ↦ hval s.1 _ (hgv ⟨s.1.1, s.2⟩)).subtype_mk _
    have hw : Continuous fun s : B' ↦ w s.1 :=
      ((hg'.sub ((continuous_subtype_val.comp (L.continuous.comp hy)).clm_apply hg'))).congr
        fun s ↦ by
          have h := (hplane s.1 (g' s)).1 (hgv ⟨s.1.1, s.2⟩)
          show g' s - (L (y s.1)).1 (g' s) = w s.1
          rw [h, sub_sub_cancel]
    have hnhds : B' ∈ 𝓝 s₀ := (hB.preimage continuous_subtype_val).mem_nhds hsB
    exact ⟨(continuousOn_iff_continuous_domRestrict.2 hy).continuousAt hnhds,
      (continuousOn_iff_continuous_domRestrict.2 hw).continuousAt hnhds⟩
  have hworth : ∀ s, (L (y s)).1 (w s) = 0 := fun s ↦ by
    simp [w, map_sub, grassmannian_apply_apply]
  refine ⟨O, y, w, hO, continuous_iff_continuousAt.2 fun s ↦ (hcont s).1,
    continuous_iff_continuousAt.2 fun s ↦ (hcont s).2, hworth, fun s hs R ↦ ?_, fun s ↦ ?_⟩
  · have hev := (isCompact_closedBall (0 : E) R).eventually_forall_of_forall_eventually
      (x₀ := s) (P := fun s' x ↦ (x, s') ∉ familyGraph v) fun x _ ↦ by
        have hclosed : IsClosed (familyGraph v) :=
          isClosed_of_closure_subset fun p hp ↦ hfam.isClosed p hp trivial
        exact (hclosed.isOpen_compl.preimage continuous_swap).mem_nhds
          fun h ↦ hs ⟨x, h⟩
    filter_upwards [hev] with s' hs' h
    by_contra hle
    exact hs' (w ⟨s', h⟩) (by simpa using not_lt.1 hle)
      ((hplane ⟨s', h⟩ _).2 (by rw [hworth, sub_self]))
  · by_cases h : s ∈ O
    · simp only [planeData, h, dite_true]
      refine funext fun x ↦ ?_
      by_cases hx : x ∈ carrier (v s)
      · rw [planeMember_of_mem L ((mem_carrier_planeMember L _ _ _).2 ((hplane ⟨s, h⟩ x).1 hx))]
        exact (some_fieldValue v ⟨(x, s), hx⟩).symm.trans (congrArg some (hval ⟨s, h⟩ x hx))
      · rw [eq_none_of_notMem hx, eq_none_of_notMem fun hx' ↦
          hx ((hplane ⟨s, h⟩ x).2 ((mem_carrier_planeMember L _ _ _).1 hx'))]
    · simp only [planeData, h, dite_false]
      exact funext fun x ↦ eq_none_of_notMem fun hx ↦ h ⟨x, hx⟩

end CobordismProgram.Submanifolds
