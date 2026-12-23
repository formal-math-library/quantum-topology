/-
The network of a two-point disc follows the rules.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.DiscGlue
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Faces
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Network

/-!
# The rules at the network of a two-point disc

The depth and the projection of the two-point drawing, read in the coordinates, are a collar.  The
loop with its two coupons is the boundary shifted inwards, the legs lie over the insertions, and
the one face is a plane.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.isCollar_disc`: the collar.
* `DefectTQFT.FRS.TwoPointDisc.isFRS_discNet`: the network is made by the prescription.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR DefectTQFT.TwoPointDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

section Collar

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ')

/-- Every vector of the plane is the image of a tangent vector. -/
theorem rate_surjective (x : T.sheet.carrier) : Function.Surjective (T.rate (x := x)) := by
  intro w
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨u, hu, -⟩ := exists_isPositivePair T.sheet.orientation x (v := v) hv
  set a := T.rate u
  set b := T.rate (x := x) v
  have hD : a.1 * b.2 - a.2 * b.1 < 0 := T.coord_positive x u v hu
  set d := a.1 * b.2 - a.2 * b.1 with hd
  refine ⟨((w.1 * b.2 - w.2 * b.1) / d) • u +
    ((a.1 * w.2 - a.2 * w.1) / d) • (show TangentSpace (𝓡∂ 2) x from v), ?_⟩
  refine ((map_add _ _ _).trans (congrArg₂ (· + ·) (T.rate_smul _ u) (T.rate_smul _ _))).trans ?_
  refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hD.ne]
      rw [hd]
      ring

theorem mfderiv_comp_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {x : T.sheet.carrier} (hf : ContDiffAt ℝ ∞ f (T.coord x))
    (v : TangentSpace (𝓡∂ 2) x) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ T.coord) x v = fderiv ℝ f (T.coord x) (T.rate v) := by
  rw [mfderiv_comp x (hf.contMDiffAt.mdifferentiableAt (by simp))
    (T.coord_smooth.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

theorem isBoundaryDefining_depth : IsBoundaryDefining fun x => depth (T.coord x) where
  contMDiff := contDiff_depth.contMDiff.comp T.coord_smooth
  nonneg x := depth_nonneg (T.coord_mem x)
  eq_zero_iff x := (depth_eq_zero_iff (T.coord_mem x)).trans (T.mem_boundary_iff x).symm
  mfderiv_ne_zero x hx h := by
    have hp : lenSq (T.coord x) = 1 := (T.mem_boundary_iff x).1 hx
    obtain ⟨v, hv⟩ := T.rate_surjective x (T.coord x)
    have h0 : fderiv ℝ depth (T.coord x) (T.coord x) = 0 := by
      have e := T.mfderiv_comp_coord contDiff_depth.contDiffAt v
      rw [hv] at e
      rw [← e, show (depth ∘ T.coord) = fun y => depth (T.coord y) from rfl, h]
      rfl
    set p := T.coord x
    have hc : HasDerivAt (fun t : ℝ => depth (t • p)) 0 1 := by
      have hs : HasDerivAt (fun t : ℝ => t • p) p 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
      have hd : HasFDerivAt depth (fderiv ℝ depth p) ((fun t : ℝ => t • p) 1) := by
        rw [show (fun t : ℝ => t • p) 1 = p from one_smul ℝ p]
        exact ((contDiff_depth.differentiable (by simp)) p).hasFDerivAt
      simpa [h0, Function.comp_def] using hd.comp_hasDerivAt 1 hs
    have hev : (fun t : ℝ => depth (t • p)) =ᶠ[𝓝 1] fun t =>
        (1 - t ^ 2) / (1 - loopSq (sinSq p)) := by
      filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      have hl : lenSq (t • p) = t ^ 2 := by rw [lenSq_smul, hp, _root_.mul_one]
      rw [depth_of_le (by rw [hl]; nlinarith), hl, show sinSq (t • p) = sinSq p from ?_]
      simp only [sinSq, lenSq_smul, Prod.smul_snd, smul_eq_mul, mul_pow]
      exact mul_div_mul_left _ _ (by positivity)
    have hq : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (1 - loopSq (sinSq p)))
        (-2 / (1 - loopSq (sinSq p))) 1 := by
      refine (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).div_const _).congr_deriv ?_
      norm_num
    have := hc.unique (hq.congr_of_eventuallyEq hev)
    have hpos := one_sub_loopSq_pos p
    rw [eq_comm, div_eq_zero_iff] at this
    rcases this with h | h <;> linarith

theorem lenSq_coord_pos {x : T.sheet.carrier} (hx : depth (T.coord x) ≤ 1) :
    0 < lenSq (T.coord x) :=
  lt_of_lt_of_le (by norm_num) (le_lenSq_of_depth hx)

/-- The projection is read by the coordinates. -/
theorem coord_pt_proj {x : T.sheet.carrier} (hx : 0 < lenSq (T.coord x)) :
    T.coord (T.pt (proj (T.coord x))) = proj (T.coord x) :=
  T.coord_pt (le_of_eq (lenSq_proj hx))

/-- The projection is smooth off the centre. -/
theorem contMDiffAt_ptProj {x : T.sheet.carrier} (hx : 0 < lenSq (T.coord x)) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y => T.pt (proj (T.coord y))) x := by
  have hS : {y | 0 < lenSq (T.coord y)} ∈ 𝓝 x :=
    (contDiff_lenSq.continuous.comp T.coord_smooth.continuous).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hx)
  exact ((T.contMDiffOn_pt _ (le_of_eq (lenSq_proj hx))).comp x
    (((contDiffAt_proj hx).contMDiffAt.comp x
      T.coord_smooth.contMDiffAt).contMDiffWithinAt (s := {y | 0 < lenSq (T.coord y)}))
    fun y hy => (lenSq_proj hy).le).contMDiffAt hS

/-- **The collar of a two-point disc.** -/
theorem isCollar_disc :
    IsCollar (fun x => depth (T.coord x)) fun x => T.pt (proj (T.coord x)) := by
  refine ⟨T.isBoundaryDefining_depth, fun x hx => ?_, fun x hx => ?_, fun x hx v h1 h2 => ?_,
    fun x hx => ⟨?_, depth_nonneg (T.coord_mem x), hx⟩, fun x hx y hy e => ?_, ?_⟩
  · exact T.contMDiffAt_ptProj (T.lenSq_coord_pos hx)
  · show T.pt (proj (T.coord x)) = x
    rw [proj_of_lenSq_eq_one ((T.mem_boundary_iff x).1 hx), T.pt_coord]
  · have hpos := T.lenSq_coord_pos hx
    refine T.eq_zero_of_rate (eq_zero_of_fderiv (T.coord_mem x) hx
      ((T.mfderiv_comp_coord contDiff_depth.contDiffAt v).symm.trans h1) ?_)
    have hev : (T.coord ∘ fun y => T.pt (proj (T.coord y))) =ᶠ[𝓝 x] proj ∘ T.coord := by
      filter_upwards [(contDiff_lenSq.continuous.comp
        T.coord_smooth.continuous).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with y hy
      exact T.coord_pt_proj hy
    have hπ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun y => T.pt (proj (T.coord y))) x :=
      (T.contMDiffAt_ptProj hpos).mdifferentiableAt (by simp)
    have e := T.mfderiv_comp_coord (contDiffAt_proj hpos) v
    rw [← hev.mfderiv_eq, mfderiv_comp x (T.coord_smooth.mdifferentiableAt (by simp)) hπ] at e
    rw [← e]
    exact (congrArg (fun w => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord _ w) h2).trans
      (ContinuousLinearMap.map_zero _)
  · refine (T.mem_boundary_iff _).2 ?_
    show lenSq (T.coord (T.pt (proj (T.coord x)))) = 1
    rw [T.coord_pt_proj (T.lenSq_coord_pos hx), lenSq_proj (T.lenSq_coord_pos hx)]
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine T.coord_injective (bijOn_proj_depth.injOn ⟨T.coord_mem x, hx⟩ ⟨T.coord_mem y, hy⟩
      (Prod.ext ?_ e2))
    have := congrArg T.coord e1
    rwa [T.coord_pt_proj (T.lenSq_coord_pos hx), T.coord_pt_proj (T.lenSq_coord_pos hy)] at this
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain ⟨p, hp, e⟩ := bijOn_proj_depth.surjOn
      (show (T.coord y, t) ∈ {e | lenSq e = 1} ×ˢ Icc (0 : ℝ) 1 from
        ⟨(T.mem_boundary_iff y).1 hy, ht⟩)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine ⟨T.pt p, ?_, ?_⟩
    · show depth (T.coord (T.pt p)) ≤ 1
      rw [T.coord_pt hp.1]
      exact hp.2
    · refine Prod.ext ?_ ?_
      · show T.pt (proj (T.coord (T.pt p))) = y
        rw [T.coord_pt hp.1, e1, T.pt_coord]
      · show depth (T.coord (T.pt p)) = t
        rw [T.coord_pt hp.1, e2]

end Collar

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

theorem kind_discNet (c : Fin 2) :
    T.discNet.kind c = .boundaryField (T.bdryEquiv (![true, false] c)) := rfl

theorem kind_discNet_iff (c : Fin 2) (b : Bool) :
    T.discNet.kind c = .boundaryField (T.bdryEquiv b) ↔ c = if b then 0 else 1 := by
  rw [kind_discNet]
  constructor
  · intro h
    have := T.bdryEquiv.injective (CouponKind.boundaryField.inj h)
    rcases fin_two_eq c with rfl | rfl <;> cases b <;> simp at this ⊢
  · rintro rfl
    cases b <;> rfl

theorem endsAsModule_discNet (r : Fin 4) : T.discNet.EndsAsModule r ↔ 2 ≤ r := by
  constructor
  · rintro ⟨c, -, h⟩
    change (discLegs c false)[0]? = some (r, true) at h
    rcases fin_two_eq c with rfl | rfl <;> cases h <;> decide
  · intro hr
    refine ⟨(if r = 3 then 0 else 1 : Fin 2), Or.inr ⟨_, T.kind_discNet _⟩, ?_⟩
    show (discLegs _ false)[0]? = some (r, true)
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> first | rfl | simp at hr

theorem isBoundaryLeg_discNet (b : Bool) (r : Fin 4) :
    T.discNet.IsBoundaryLeg (T.bdryEquiv b) r ↔ r = if b then 0 else 1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    change (discLegs c false)[1]? = some (r, true) at h
    obtain rfl := (T.kind_discNet_iff c b).1 hc
    cases b <;> cases h <;> rfl
  · rintro rfl
    refine ⟨(if b then 0 else 1 : Fin 2), (T.kind_discNet_iff _ b).2 rfl, ?_⟩
    show (discLegs _ false)[1]? = some (_, true)
    cases b <;> rfl

theorem not_isVertical_discNet (p : T.sheet.Bulk) (above : Bool) (r : Fin 4) :
    ¬ T.discNet.IsVertical p above r :=
  T.isEmpty_bulk.elim p

theorem isPlanar_discNet (r : Fin 4) : T.discNet.IsPlanar r :=
  fun p above => T.not_isVertical_discNet p above r

/-- Every curve is an arc or a leg. -/
theorem endsAsModule_or_isBoundaryLeg (r : Fin 4) :
    T.discNet.EndsAsModule r ∨ ∃ b, T.discNet.IsBoundaryLeg b r := by
  rcases fin_four_eq r with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨_, (T.isBoundaryLeg_discNet true 0).2 rfl⟩
  · exact Or.inr ⟨_, (T.isBoundaryLeg_discNet false 1).2 rfl⟩
  all_goals exact Or.inl ((T.endsAsModule_discNet _).2 (by decide))

/-- **The network is assembled by the rules.** -/
theorem isAssembled_discNet : T.discNet.IsAssembled := by
  obtain ⟨hU, hM, hN, hψ⟩ := T.upper_field
  obtain ⟨hU', hN', hM', hψ'⟩ := T.lower_field
  refine ⟨fun c => ?_, fun b => T.isEmpty_bulk.elim b, fun b => T.isEmpty_bulk.elim b,
    fun b => ?_, fun c i r h => ?_, fun r e => ?_⟩
  · refine ⟨([![3, 2] c, ![0, 1] c] : List (Fin 4)), ([![2, 3] c] : List (Fin 4)), ⟨rfl, rfl⟩, ?_⟩
    rcases fin_two_eq c with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · show [M.X, U] = [(T.sheet.bdrySource (T.bdryEquiv true)).X,
          T.sheet.bdryColour (T.bdryEquiv true)]
        rw [hU, hM]
      · show [N.X] = [(T.sheet.bdryTarget (T.bdryEquiv true)).X]
        rw [hN]
      · exact hψ.symm
    · refine ⟨?_, ?_, ?_⟩
      · show [N.X, U'] = [(T.sheet.bdrySource (T.bdryEquiv false)).X,
          T.sheet.bdryColour (T.bdryEquiv false)]
        rw [hU', hN']
      · show [M.X] = [(T.sheet.bdryTarget (T.bdryEquiv false)).X]
        rw [hM']
      · exact hψ'.symm
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    exact ⟨_, (T.kind_discNet_iff _ b).2 rfl, fun c' hc' => (T.kind_discNet_iff c' b).1 hc'⟩
  · change (discLegs c true)[i]? = some (r, false) at h
    rcases i with _ | i
    · have hk := T.kind_discNet c
      unfold Network.HasTarget
      rw [hk]
      refine (T.endsAsModule_discNet r).2 ?_
      rcases fin_two_eq c with rfl | rfl <;> cases h <;> decide
    · simp [discLegs] at h
  · refine (isFree_discGraph r e).trans ⟨fun h => ⟨h.2, Or.inr ?_⟩, ?_⟩
    · exact (T.endsAsModule_or_isBoundaryLeg r).resolve_left fun h' =>
        absurd ((T.endsAsModule_discNet r).1 h') (not_le.2 h.1)
    · rintro ⟨rfl, ⟨p, -⟩ | ⟨b, hb⟩⟩
      · exact T.isEmpty_bulk.elim p
      · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
        obtain rfl := (T.isBoundaryLeg_discNet b r).1 hb
        cases b <;> exact ⟨by decide, rfl⟩

/-- **The network is placed in the region.** -/
theorem isPlacedIn_discNet (h : T.sheet.carrier → ℝ) : T.discNet.IsPlacedIn h := by
  refine ⟨fun r _ => ⟨fun _ _ => rfl, fun s hs => ?_⟩, fun _ _ _ _ _ => rfl,
    fun b r hr => ⟨?_, fun hn => ?_⟩, fun p => T.isEmpty_bulk.elim p,
    fun p => T.isEmpty_bulk.elim p, fun p => T.isEmpty_bulk.elim p,
    fun p => T.isEmpty_bulk.elim p⟩
  · exact T.pt_mem_interior ((stroke_mem ⟨by norm_num, le_rfl⟩ r (Ioc_subset_Icc_self hs)).2
      (Or.inr (Or.inl hs.1.ne')))
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    obtain rfl := (T.isBoundaryLeg_discNet b r).1 hr
    obtain ⟨a0, a1, -, -⟩ := stroke_zero (L := 1) (by norm_num)
    show (T.pt (stroke 1 _ 0), (0 : ℝ)) = _
    rw [← T.pt_coord (T.sheet.bdryPt (T.bdryEquiv b)), (T.bdry_pole b).1]
    cases b
    · rw [show (if false = true then (0 : Fin 4) else 1) = 1 from rfl, a1]
      norm_num [radiusSq, side]
    · rw [show (if true = true then (0 : Fin 4) else 1) = 0 from rfl, a0]
      norm_num [radiusSq, side]
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    exact absurd (T.bdry_pole b).2 hn

/-- The points of the shadow. -/
theorem mem_shadow_discNet {x : T.sheet.carrier} :
    x ∈ T.discNet.shadow ↔ (∃ c, x ∈ T.discNet.plaque c '' unitSquare) ∨
      ∃ r, x ∈ (fun s => T.pt (stroke 1 r s)) '' Icc 0 1 := by
  simp only [Network.shadow, mem_union, mem_iUnion]
  exact or_congr Iff.rfl ⟨fun ⟨r, _, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, T.isPlanar_discNet r, hr⟩⟩

theorem isOnBoundaryLine_plaque {c : Fin 2} {x : T.sheet.carrier}
    (hx : x ∈ T.discNet.plaque c '' unitSquare) : T.discNet.IsOnBoundaryLine x :=
  Or.inr ⟨c, Or.inr ⟨_, T.kind_discNet c⟩, hx⟩

/-- The loop is covered by the boundary line. -/
theorem isOnBoundaryLine_of_depth {x : T.sheet.carrier} (hx : depth (T.coord x) = 1) :
    T.discNet.IsOnBoundaryLine x := by
  rcases exists_of_depth_eq_one hx with ⟨b, s, hs, e⟩ | ⟨c, q, hq, e⟩
  · refine Or.inl ⟨(if b then 2 else 3 : Fin 4), (T.endsAsModule_discNet _).2
      (by cases b <;> decide), s, hs, ?_⟩
    show T.pt (stroke 1 _ s) = x
    rw [← T.pt_coord x, e]
    cases b <;> rfl
  · exact T.isOnBoundaryLine_plaque ⟨q, hq, (congrArg T.pt e).trans (T.pt_coord x)⟩

/-- **The shadow is the boundary shifted inwards in the collar.** -/
theorem isShiftedBoundary_discNet :
    T.discNet.IsShiftedBoundary (fun x => depth (T.coord x))
      fun x => T.pt (proj (T.coord x)) := by
  refine ⟨fun x hx => T.isOnBoundaryLine_of_depth hx, fun r hr s hs => ?_, fun c _ => ?_,
    fun b x hx => ?_, fun x hx => ?_⟩
  · show depth (T.coord (T.pt (stroke 1 r s))) = 1
    rw [T.coord_pt (mapsTo_stroke r hs)]
    have := (T.endsAsModule_discNet r).1 hr
    rcases fin_four_eq r with rfl | rfl | rfl | rfl
    · simp at this
    · simp at this
    · exact stroke_arc true s
    · exact stroke_arc false s
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun q hq => ?_, fun y hy => ?_⟩
    · show (depth (T.coord (T.pt (squarePt c q))) = 1 ↔ _) ∧
        (depth (T.coord (T.pt (squarePt c q))) < 1 ↔ _)
      rw [T.coord_pt (mapsTo_squarePt c hq)]
      exact depth_squarePt c hq
    · cases (T.kind_discNet c).symm.trans hy
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    obtain ⟨hd, hπ⟩ := hx
    have hb : proj (T.coord x) = (0, if b then 1 else -1) := by
      have e := congrArg T.coord hπ
      rw [T.coord_pt_proj (T.lenSq_coord_pos hd), (T.bdry_pole b).1] at e
      rw [e]
      cases b <;> rfl
    rcases exists_of_proj (T.coord_mem x) hd hb with ⟨s, hs, e⟩ | ⟨q, hq, e⟩
    · refine Or.inl ⟨(if b then 0 else 1 : Fin 4), (T.isBoundaryLeg_discNet b _).2 rfl, s, hs,
        ?_⟩
      show T.pt (stroke 1 _ s) = x
      rw [← T.pt_coord x, e]
      cases b <;> rfl
    · exact Or.inr ⟨_, (T.kind_discNet_iff _ b).2 rfl, q, hq,
        (congrArg T.pt e).trans (T.pt_coord x)⟩
  · rcases T.mem_shadow_discNet.1 hx.1 with ⟨c, hc⟩ | ⟨r, hr⟩
    · exact Or.inl (T.isOnBoundaryLine_plaque hc)
    · rcases T.endsAsModule_or_isBoundaryLeg r with h | ⟨b, hb⟩
      · exact Or.inl (Or.inl ⟨r, h, hr⟩)
      · exact Or.inr ⟨b, r, hb, hr⟩

theorem depth_stroke_le (r : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    depth (stroke 1 r s) ≤ 1 := by
  rcases fin_four_eq r with rfl | rfl | rfl | rfl
  · exact (depth_legPt_lt_one ⟨by norm_num, le_rfl⟩ true hs).le
  · exact (depth_legPt_lt_one ⟨by norm_num, le_rfl⟩ false hs).le
  · exact (stroke_arc true s).le
  · exact (stroke_arc false s).le

/-- Inside the loop the shadow is the squares. -/
theorem mem_shadow_iff_of_lt {x : T.sheet.carrier} (hx : 1 < depth (T.coord x)) :
    x ∈ T.discNet.shadow ↔ T.coord x ∈ ⋃ c, squarePt c '' unitSquare := by
  rw [mem_shadow_discNet, mem_iUnion]
  constructor
  · rintro (⟨c, q, hq, rfl⟩ | ⟨r, s, hs, rfl⟩)
    · exact ⟨c, q, hq, (T.coord_pt (mapsTo_squarePt c hq)).symm⟩
    · rw [T.coord_pt (mapsTo_stroke r hs)] at hx
      exact absurd hx (depth_stroke_le r hs).not_gt
  · rintro ⟨c, q, hq, e⟩
    exact Or.inl ⟨c, q, hq, (congrArg T.pt e).trans (T.pt_coord x)⟩

/-- **The face inside is a plane.** -/
theorem hasDiscFaces_discNet :
    HasDiscFaces (fun x => depth (T.coord x)) T.discNet.shadow := by
  intro x hx hd
  set X' := {y | 1 < depth (T.coord y)} \ T.discNet.shadow
  set F := {q : ℝ × ℝ | 1 < depth q} \ ⋃ c, squarePt c '' unitSquare
  have hmem : ∀ q ∈ F, lenSq q ≤ 1 := fun q hq => by
    refine not_lt.1 fun h => not_le.2 hq.1 ((depth_le_one_iff q).2 ?_)
    linarith [loopSq_le (sinSq_mem q).2]
  have hx' : x ∈ X' := ⟨hd, hx⟩
  have heq : connectedComponentIn T.discNet.shadowᶜ x = connectedComponentIn X' x := by
    refine Subset.antisymm ?_ (connectedComponentIn_mono x fun y hy => hy.2)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) fun y hy => ⟨?_, connectedComponentIn_subset _ _ hy⟩
    by_contra hle
    obtain ⟨z, hz, hz1⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
      (mem_connectedComponentIn hx)
      (contDiff_depth.continuous.comp T.coord_smooth.continuous).continuousOn
      (show (1 : ℝ) ∈ Icc (depth (T.coord y)) (depth (T.coord x)) from ⟨not_lt.1 hle, hd.le⟩)
    refine connectedComponentIn_subset _ _ hz ?_
    obtain ⟨r, -, hr⟩ | ⟨c, -, hc⟩ := T.isOnBoundaryLine_of_depth hz1
    · exact T.mem_shadow_discNet.2 (Or.inr ⟨r, hr⟩)
    · exact T.mem_shadow_discNet.2 (Or.inl ⟨c, hc⟩)
  rw [heq]
  have hto : ∀ y ∈ X', T.coord y ∈ F := fun y hy =>
    ⟨hy.1, fun h => hy.2 ((T.mem_shadow_iff_of_lt hy.1).2 h)⟩
  have hof : ∀ q ∈ F, T.pt q ∈ X' := fun q hq => by
    have e : T.coord (T.pt q) = q := T.coord_pt (hmem q hq)
    have h1 : 1 < depth (T.coord (T.pt q)) := by rw [e]; exact hq.1
    exact ⟨h1, fun h => hq.2 (e ▸ (T.mem_shadow_iff_of_lt h1).1 h)⟩
  let e : X' ≃ₜ F :=
    { toFun := fun y => ⟨T.coord y, hto y y.2⟩
      invFun := fun q => ⟨T.pt q, hof q q.2⟩
      left_inv := fun y => Subtype.ext (T.pt_coord y)
      right_inv := fun q => Subtype.ext (T.coord_pt (hmem q q.2))
      continuous_toFun := (T.coord_smooth.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (T.contMDiffOn_pt.continuousOn.comp_continuous
        (f := fun q : F => (q : ℝ × ℝ)) continuous_subtype_val
        fun q => hmem q.1 q.2).subtype_mk _ }
  obtain ⟨e₁⟩ := Net.homeomorph_connectedComponentIn e hx'
  obtain ⟨e₂⟩ := planeFaces_inside (p := T.coord x) hd
    fun c h => (hto x hx').2 (mem_iUnion.2 ⟨c, h⟩)
  exact ⟨e₁.trans e₂⟩

/-- **The network of a two-point disc follows the prescription.** -/
theorem isFRS_discNet (D : Double T.sheet) : T.discNet.IsFRS D :=
  ⟨T.isAssembled_discNet, T.isPlacedIn_discNet D.height, _, _, T.isCollar_disc,
    T.isShiftedBoundary_discNet, T.hasDiscFaces_discNet⟩

end DefectTQFT.FRS.TwoPointDisc

end
