/-
The unfolding of a singular link that lifts one strand in balls around the double points.
-/
import Canon.Lemmas.Checks.DoublePoints.Ball
import Canon.Lemmas.Clasper.TreeSurgery.GlueFamily

/-!
# Lifting a strand at every double point

Let `b p` be disjoint balls around the double points `p` of a singular link `γ`, in each of which
`γ` consists of two coordinate axes.  Lifting the first axis of each ball over the second one, by
amounts that are the coordinates of a point of `ℝ^k`, gives an unfolding with `γ` in its centre.

## Main results

* `Checks.DoublePoints.isUnfolding_lift`: the lifted curves are an unfolding.
* `Checks.DoublePoints.eq_lift_iff`: its members at the points with coordinates `±1` are the links
  with crossings in place of the double points.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Clasper Filter

noncomputable section

namespace Checks.DoublePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}

/-- The points of the first axis. -/
theorem smul_single_zero (s : ℝ) :
    s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = !₂[s, 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- The points of the second axis. -/
theorem smul_single_one (s : ℝ) :
    s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = !₂[0, s, 0] := by
  ext i
  fin_cases i <;> simp

/-- The point in which the axes meet. -/
theorem vec_zero : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [← smul_single_zero, zero_smul]

/-- Positive multiples of the vectors of a positive frame form a positive frame. -/
theorem isPositiveFrame_smul {o : Manifold.Orientation I M} {p : M} {v : Fin 3 → E}
    (h : IsPositiveFrame o p v) {t : Fin 3 → ℝ} (ht : ∀ j, 0 < t j) :
    IsPositiveFrame o p fun j => t j • v j := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  refine ⟨h3, b.unitsSMul fun i => Units.mk0 (t (Fin.cast h3 i)) (ht (Fin.cast h3 i)).ne',
    fun i => ?_, ?_⟩
  · rw [Basis.unitsSMul_apply, hb]
    rfl
  · rw [Basis.orientation_unitsSMul, hbo, Module.Ray.units_smul_of_pos]
    rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
    exact Finset.prod_pos fun i _ => ht (Fin.cast h3 i)

omit [IsManifold I 1 M] in
/-- Two multiples of one vector are dependent. -/
theorem not_linearIndependent_smul {r r' : ℝ} (hr : r' ≠ 0) (v : E) :
    ¬LinearIndependent ℝ ![r • v, r' • v] := fun h =>
  hr (LinearIndependent.pair_iff.1 h r' (-r) (by module)).1

variable {o : Manifold.Orientation I M} {γ : SingularLink I M P c}

namespace CrossingBall

variable {p : M} (B : CrossingBall o γ p)

/-- The map of the ball that lifts the point with the coordinates `v` by `u * h (v 0)`. -/
def shear (h : ℝ → ℝ) (u : ℝ) (y : M) : M :=
  B.coord.symm (B.coord y + (u * h (B.coord y 0)) • EuclideanSpace.single 2 1)

variable (h : ℝ → ℝ) (u : ℝ) {y : M}

/-- Every value of the coordinates occurs. -/
theorem mem_target (v : EuclideanSpace ℝ (Fin 3)) : v ∈ B.coord.target := by
  rw [B.target_eq]
  exact mem_univ v

/-- A ball consists of interior points of the manifold. -/
theorem source_subset : B.coord.source ⊆ I.interior M := by
  intro y hy
  have h1 : MDifferentiableAt I (𝓡 3) B.coord y :=
    (B.contMDiffOn_coord.contMDiffAt (B.coord.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) I B.coord.symm (B.coord y) :=
    B.contMDiff_symm.mdifferentiableAt (by simp)
  have h3 : (B.coord.symm ∘ B.coord) =ᶠ[𝓝 y] id := by
    filter_upwards [B.coord.open_source.mem_nhds hy] with z hz
    exact B.coord.left_inv hz
  have h4 := (mfderiv_comp y h2 h1).symm.trans (h3.mfderiv_eq.trans mfderiv_id)
  have h5 := h2.isInteriorPoint_of_surjective_mfderiv
    (fun v => ⟨mfderiv I (𝓡 3) B.coord y v, DFunLike.congr_fun h4 v⟩)
    BoundarylessManifold.isInteriorPoint
  rwa [B.coord.left_inv hy] at h5

/-- The coordinates of a lifted point. -/
theorem coord_shear : B.coord (B.shear h u y) =
    B.coord y + (u * h (B.coord y 0)) • EuclideanSpace.single 2 1 :=
  B.coord.right_inv (B.mem_target _)

/-- A lifted point is in the ball. -/
theorem shear_mem_source : B.shear h u y ∈ B.coord.source :=
  B.coord.map_target (B.mem_target _)

variable {h u}

/-- A lift by zero does nothing. -/
theorem shear_eq_self (hy : y ∈ B.coord.source) (hu : u * h (B.coord y 0) = 0) :
    B.shear h u y = y := by
  rw [shear, hu, zero_smul, add_zero]
  exact B.coord.left_inv hy

/-- A lift followed by the opposite lift does nothing. -/
theorem shear_neg_shear (hy : y ∈ B.coord.source) : B.shear h (-u) (B.shear h u y) = y := by
  have h0 : B.coord (B.shear h u y) 0 = B.coord y 0 := by
    rw [coord_shear]
    simp
  rw [shear, h0, coord_shear, add_assoc, ← add_smul, neg_mul, add_neg_cancel, zero_smul, add_zero]
  exact B.coord.left_inv hy

/-- A lift depends smoothly on its amount and on the point. -/
theorem contMDiffOn_shear (hh : ContDiff ℝ ∞ h) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => B.shear h q.1 q.2)
      (univ ×ˢ B.coord.source) := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓡 3) ∞ (fun q : ℝ × M => B.coord q.2)
      (univ ×ˢ B.coord.source) :=
    B.contMDiffOn_coord.comp contMDiff_snd.contMDiffOn fun q hq => hq.2
  have h2 : ContDiff ℝ ∞ fun w : ℝ × EuclideanSpace ℝ (Fin 3) =>
      w.2 + (w.1 * h (w.2 0)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    contDiff_snd.add ((contDiff_fst.mul (hh.comp ((contDiff_piLp_apply 2).comp
      contDiff_snd))).smul contDiff_const)
  exact B.contMDiff_symm.comp_contMDiffOn (h2.contMDiff.comp_contMDiffOn
    (contMDiff_fst.contMDiffOn.prodMk_space h1))

/-- A lift in a ball is smooth. -/
theorem contMDiffAt_shear (hh : ContDiff ℝ ∞ h) (hy : y ∈ B.coord.source) :
    ContMDiffAt I I ∞ (B.shear h u) y := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => B.shear h q.1 q.2) (u, y) :=
    (B.contMDiffOn_shear hh).contMDiffAt
      ((isOpen_univ.prod B.coord.open_source).mem_nhds ⟨mem_univ _, hy⟩)
  exact h1.comp y (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The differential of a lift in a ball is injective. -/
theorem injective_mfderiv_shear (hh : ContDiff ℝ ∞ h) (hy : y ∈ B.coord.source) :
    Injective (mfderiv I I (B.shear h u) y) := by
  have h1 := (B.contMDiffAt_shear (u := u) hh hy).mdifferentiableAt (by simp)
  have h2 := (B.contMDiffAt_shear (u := -u) hh (B.shear_mem_source h u (y := y))).mdifferentiableAt
    (by simp)
  have h3 : (B.shear h (-u) ∘ B.shear h u) =ᶠ[𝓝 y] id := by
    filter_upwards [B.coord.open_source.mem_nhds hy] with z hz
    exact B.shear_neg_shear hz
  have h4 := (mfderiv_comp y h2 h1).symm.trans (h3.mfderiv_eq.trans mfderiv_id)
  intro v w hvw
  have h5 : ∀ v : E, mfderiv I I (B.shear h (-u)) (B.shear h u y)
      (mfderiv I I (B.shear h u) y v) = v := fun v => DFunLike.congr_fun h4 v
  exact (h5 v).symm.trans ((congrArg _ hvw).trans (h5 w))

/-- Two points of the first strand with the same image are the same point. -/
theorem sameParam_of_mem_first {x y : CurveParam a c} (hx : x ∈ B.first) (hy : y ∈ B.first)
    (h : γ.curves x = γ.curves y) : SameParam x y := by
  by_contra hs
  have hl := γ.linearIndependent_velocity x y hs h
  obtain ⟨s, r, hs, -, hv⟩ := B.along_first x hx
  obtain ⟨s', r', hs', hr', hv'⟩ := B.along_first y hy
  rw [h, hs'] at hs
  rw [hv, hv', hs] at hl
  exact not_linearIndependent_smul hr'.ne' _ hl

/-- Two points of the second strand with the same image are the same point. -/
theorem sameParam_of_mem_second {x y : CurveParam a c} (hx : x ∈ B.second) (hy : y ∈ B.second)
    (h : γ.curves x = γ.curves y) : SameParam x y := by
  by_contra hs
  have hl := γ.linearIndependent_velocity x y hs h
  obtain ⟨s, r, hs, -, hv⟩ := B.along_second x hx
  obtain ⟨s', r', hs', hr', hv'⟩ := B.along_second y hy
  rw [h, hs'] at hs
  rw [hv, hv', hs] at hl
  exact not_linearIndependent_smul hr'.ne' _ hl

/-- The two strands are different at every point. -/
theorem not_sameParam {x y : CurveParam a c} (hx : x ∈ B.first) (hy : y ∈ B.second) :
    ¬SameParam x y := by
  intro h
  obtain ⟨s, r, hs, hr, hv⟩ := B.along_first x hx
  obtain ⟨s', r', hs', -, hv'⟩ := B.along_second y hy
  have e := hs.symm.trans ((congrArg B.coord (γ.curves_eq_of_sameParam x y h)).trans hs')
  have h0 : s = 0 := by simpa using congrFun (congrArg WithLp.ofLp e) 0
  have h1 : s' = 0 := by simpa using (congrFun (congrArg WithLp.ofLp e) 1).symm
  have hvv := (hv.symm.trans (γ.velocity_eq_of_sameParam h)).trans hv'
  rw [h0, h1, vec_zero] at hvv
  have hl := B.isPositiveFrame.linearIndependent
  rw [Fintype.linearIndependent_iff] at hl
  refine hr.ne' (hl ![r, -r', 0] ?_ 0)
  simp [Fin.sum_univ_three, hvv]

/-- The points of the first strand do not depend on the parameters that stand for them. -/
theorem mem_first_of_sameParam {x y : CurveParam a c} (h : SameParam x y) (hx : x ∈ B.first) :
    y ∈ B.first := by
  have hy : y ∈ B.first ∪ B.second := by
    rw [B.union_eq, mem_preimage, ← γ.curves_eq_of_sameParam x y h, ← mem_preimage, ← B.union_eq]
    exact Or.inl hx
  exact hy.resolve_right fun hy => B.not_sameParam hx hy h

/-- A double point has one preimage on each strand. -/
theorem exists_branches (hp : p ∈ γ.doublePoints) :
    ∃ x ∈ B.first, ∃ y ∈ B.second, γ.curves x = p ∧ γ.curves y = p := by
  obtain ⟨x, y, hs, hx, hy⟩ := (γ.mem_doublePoints p).1 hp
  have hm : ∀ z, γ.curves z = p → z ∈ B.first ∨ z ∈ B.second := fun z hz => by
    rw [← mem_union, B.union_eq, mem_preimage, hz]
    exact B.mem_source
  rcases hm x hx with h | h <;> rcases hm y hy with h' | h'
  · exact absurd (B.sameParam_of_mem_first h h' (hx.trans hy.symm)) hs
  · exact ⟨x, h, y, h', hx, hy⟩
  · exact ⟨y, h', x, h, hy, hx⟩
  · exact absurd (B.sameParam_of_mem_second h h' (hx.trans hy.symm)) hs

/-- The part of the first axis above which `h` does not vanish. -/
theorem isClosed_axis [T2Space M] {h : ℝ → ℝ} (hh : HasCompactSupport h) :
    IsClosed ((fun s : ℝ => B.coord.symm !₂[s, 0, 0]) '' tsupport h) := by
  refine (hh.isCompact.image ?_).isClosed
  exact B.contMDiff_symm.continuous.comp (by fun_prop)

/-- Near a parameter outside the first strand the first strand is not lifted. -/
theorem eventually_shear [T2Space M] {h : ℝ → ℝ} (hh : HasCompactSupport h)
    (hγ : Continuous γ.curves) {x : CurveParam a c} (hx : x ∉ B.first) :
    ∀ᶠ y in 𝓝 x, y ∈ B.first → ∀ u, B.shear h u (γ.curves y) = γ.curves y := by
  by_cases hK : γ.curves x ∈ (fun s : ℝ => B.coord.symm !₂[s, 0, 0]) '' tsupport h
  · have hx' : x ∈ B.second := by
      refine Or.resolve_left (?_ : x ∈ B.first ∪ B.second) hx
      obtain ⟨s, -, hs⟩ := hK
      rw [B.union_eq, mem_preimage, ← hs]
      exact B.coord.map_target (B.mem_target _)
    filter_upwards [B.isOpen_second.mem_nhds hx'] with y hy hy'
    exact absurd hy (disjoint_left.1 B.disjoint hy')
  · filter_upwards [hγ.continuousAt.eventually ((B.isClosed_axis hh).isOpen_compl.mem_nhds hK)]
      with y hy hy' u
    obtain ⟨s, r, hs, -⟩ := B.along_first y hy'
    have hy'' : γ.curves y ∈ B.coord.source := by
      rw [← mem_preimage, ← B.union_eq]
      exact Or.inl hy'
    refine B.shear_eq_self hy'' ?_
    rw [hs]
    show u * h s = 0
    rw [image_eq_zero_of_notMem_tsupport fun hs' => hy ⟨s, hs', ?_⟩, mul_zero]
    exact (congrArg B.coord.symm hs).symm.trans (B.coord.left_inv hy'')

end CrossingBall

/-! ### The lifted curves -/

omit [IsManifold I 1 M] in
/-- The curves of a singular link are continuous. -/
theorem continuous_curves (γ : SingularLink I M P c) : Continuous γ.curves :=
  continuous_curveParam (fun i => (γ.arc_contMDiff i).continuous)
    fun j => (γ.circle_contMDiff j).continuous

section Lift

variable (b : ∀ p : γ.doublePoints, CrossingBall o γ (p : M)) (h : ℝ → ℝ)

open scoped Classical in
/-- The curves of a singular link with the first strand lifted in the ball around every double
point `p`, by `θ p * h`. -/
def lift (θ : γ.doublePoints → ℝ) (x : CurveParam a c) : M :=
  if hx : ∃ p, x ∈ (b p).first then (b hx.choose).shear h (θ hx.choose) (γ.curves x)
  else γ.curves x

variable {b h}

/-- Outside the first strands the curves are unchanged. -/
theorem lift_of_notMem {x : CurveParam a c} (hx : ∀ p, x ∉ (b p).first)
    (θ : γ.doublePoints → ℝ) : lift b h θ x = γ.curves x :=
  dif_neg fun ⟨p, hp⟩ => hx p hp

/-- The first strand of a ball runs in the ball. -/
theorem mem_source {p : γ.doublePoints} {x : CurveParam a c} (hx : x ∈ (b p).first) :
    γ.curves x ∈ (b p).coord.source := by
  rw [← mem_preimage, ← (b p).union_eq]
  exact Or.inl hx

variable (hb : Pairwise fun p q => Disjoint (b p).coord.source (b q).coord.source)

include hb in
/-- On the first strand of a ball the curves are lifted there. -/
theorem lift_of_mem {p : γ.doublePoints} {x : CurveParam a c} (hx : x ∈ (b p).first)
    (θ : γ.doublePoints → ℝ) : lift b h θ x = (b p).shear h (θ p) (γ.curves x) := by
  have he : ∃ p, x ∈ (b p).first := ⟨p, hx⟩
  have : he.choose = p := by
    by_contra hne
    exact disjoint_left.1 (hb hne) (mem_source he.choose_spec) (mem_source hx)
  rw [lift, dif_pos he, this]

include hb in
/-- Near a parameter outside the first strands the curves are not lifted. -/
theorem eventually_lift (hc : HasCompactSupport h) {x : CurveParam a c}
    (hx : ∀ p, x ∉ (b p).first) : ∀ᶠ y in 𝓝 x, ∀ θ, lift b h θ y = γ.curves y := by
  have := γ.t2Space
  filter_upwards [eventually_all.2 fun p => (b p).eventually_shear hc (continuous_curves γ) (hx p)]
    with y hy θ
  by_cases h' : ∃ p, y ∈ (b p).first
  · obtain ⟨p, hp⟩ := h'
    rw [lift_of_mem hb hp, hy p hp]
  · exact lift_of_notMem (not_exists.1 h') θ

include hb in
/-- The lifted curves depend smoothly on the lift and on the parameter. -/
theorem contMDiff_lift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (e : γ.doublePoints → Fin k) {κ : N → CurveParam a c} (hκ : Continuous κ)
    (hγ : ContMDiff J I ∞ fun t => γ.curves (κ t)) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) I ∞ fun q : (Fin k → ℝ) × N =>
      lift b h (fun p => q.1 (e p)) (κ q.2) := by
  intro q
  have hγ' : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) I ∞ fun q : (Fin k → ℝ) × N => γ.curves (κ q.2) :=
    hγ.comp contMDiff_snd
  have hκ' : ContinuousAt (fun q : (Fin k → ℝ) × N => κ q.2) q :=
    (hκ.comp continuous_snd).continuousAt
  by_cases hx : ∃ p, κ q.2 ∈ (b p).first
  · obtain ⟨p, hp⟩ := hx
    have h1 : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) 𝓘(ℝ, ℝ) ∞ fun q : (Fin k → ℝ) × N => q.1 (e p) :=
      (contDiff_apply ℝ ℝ (e p)).contMDiff.comp contMDiff_fst
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (b p).shear h q.1 q.2)
        (q.1 (e p), γ.curves (κ q.2)) :=
      ((b p).contMDiffOn_shear hs).contMDiffAt
        ((isOpen_univ.prod (b p).coord.open_source).mem_nhds ⟨mem_univ _, mem_source hp⟩)
    refine (h2.comp q ((h1 q).prodMk (hγ' q))).congr_of_eventuallyEq ?_
    filter_upwards [hκ'.eventually ((b p).isOpen_first.mem_nhds hp)] with q' hq'
    exact lift_of_mem hb hq' _
  · refine (hγ' q).congr_of_eventuallyEq ?_
    filter_upwards [hκ'.eventually (eventually_lift hb hc (not_exists.1 hx))] with q' hq'
    exact hq' _

include hb in
/-- Near a parameter of a first strand the lifted curves are the curves followed by the lift. -/
theorem eventuallyEq_lift {p : γ.doublePoints} {x : CurveParam a c} (hx : x ∈ (b p).first)
    (θ : γ.doublePoints → ℝ) : lift b h θ =ᶠ[𝓝 x] (b p).shear h (θ p) ∘ γ.curves := by
  filter_upwards [(b p).isOpen_first.mem_nhds hx] with y hy
  exact lift_of_mem hb hy θ

include hb in
/-- The velocity of the lifted curves on a first strand. -/
theorem velocity_lift {p : γ.doublePoints} {x : CurveParam a c} (hs : ContDiff ℝ ∞ h)
    (hx : x ∈ (b p).first) (θ : γ.doublePoints → ℝ) : velocity I (lift b h θ) x =
      mfderiv I I ((b p).shear h (θ p)) (γ.curves x) (velocity I γ.curves x : E) := by
  rw [velocity_congr (eventuallyEq_lift hb hx θ)]
  exact velocity_comp x rfl
    (((b p).contMDiffAt_shear hs (mem_source hx)).mdifferentiableAt (by simp))
    (fun i _ => (γ.arc_contMDiff i).mdifferentiableAt (by simp))
    fun j _ => (γ.circle_contMDiff j).mdifferentiableAt (by simp)

include hb in
/-- The velocity of the lifted curves vanishes nowhere. -/
theorem velocity_lift_ne_zero (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (θ : γ.doublePoints → ℝ) (x : CurveParam a c) : velocity I (lift b h θ) x ≠ 0 := by
  by_cases hx : ∃ p, x ∈ (b p).first
  · obtain ⟨p, hp⟩ := hx
    rw [velocity_lift hb hs hp]
    intro h0
    exact γ.velocity_ne_zero x ((b p).injective_mfderiv_shear hs (mem_source hp)
      (h0.trans (map_zero _).symm))
  · rw [velocity_congr ((eventually_lift hb hc (not_exists.1 hx)).mono fun y hy => hy θ)]
    exact γ.velocity_ne_zero x

/-- A point of a ball with the coordinates zero is its centre. -/
theorem eq_of_coord_eq_zero {p : γ.doublePoints} {y : M} (hy : y ∈ (b p).coord.source)
    (h0 : (b p).coord y = !₂[0, 0, 0]) : y = p :=
  (b p).coord.injOn hy (b p).mem_source (h0.trans (vec_zero.trans (b p).coord_self.symm))

include hb in
/-- A point of a lifted first strand meets another strand only in a double point above which the
lift is zero. -/
theorem eq_of_lift_eq (h0 : 0 < h 0) {θ : γ.doublePoints → ℝ} {p : γ.doublePoints}
    {x y : CurveParam a c} (hx : x ∈ (b p).first) (hy : ∀ q, y ∉ (b q).first)
    (hxy : lift b h θ x = lift b h θ y) :
    θ p = 0 ∧ y ∈ (b p).second ∧ γ.curves x = p ∧ γ.curves y = p := by
  rw [lift_of_mem hb hx, lift_of_notMem hy] at hxy
  have hy' : γ.curves y ∈ (b p).coord.source := hxy ▸ (b p).shear_mem_source h (θ p)
  have hy'' : y ∈ (b p).second := by
    rw [← mem_preimage, ← (b p).union_eq] at hy'
    exact hy'.resolve_left (hy p)
  obtain ⟨s, -, hs, -⟩ := (b p).along_first x hx
  obtain ⟨s', -, hs', -⟩ := (b p).along_second y hy''
  have he := congrArg (b p).coord hxy
  rw [(b p).coord_shear, hs, hs'] at he
  have e0 : s = 0 := by simpa using congrFun (congrArg WithLp.ofLp he) 0
  have e1 : s' = 0 := by simpa using (congrFun (congrArg WithLp.ofLp he) 1).symm
  have e2 : θ p * h s = 0 := by simpa using congrFun (congrArg WithLp.ofLp he) 2
  subst e0 e1
  exact ⟨(mul_eq_zero.1 e2).resolve_right h0.ne', hy'', eq_of_coord_eq_zero (mem_source hx) hs,
    eq_of_coord_eq_zero hy' hs'⟩

include hb in
/-- A parameter of a second strand is in no first strand. -/
theorem notMem_first {p : γ.doublePoints} {x : CurveParam a c} (hx : x ∈ (b p).second)
    (q : γ.doublePoints) : x ∉ (b q).first := by
  intro h'
  by_cases hpq : p = q
  · subst hpq
    exact disjoint_left.1 (b p).disjoint h' hx
  · refine disjoint_left.1 (hb hpq) ?_ (mem_source h')
    rw [← mem_preimage, ← (b p).union_eq]
    exact Or.inr hx

include hb in
/-- Two points of the lifted curves coincide exactly when they are the same point or the two
preimages of a double point above which the lift is zero. -/
theorem lift_eq_iff (h0 : 0 < h 0) (θ : γ.doublePoints → ℝ) {A B : γ.doublePoints → CurveParam a c}
    (hA : ∀ p, A p ∈ (b p).first ∧ γ.curves (A p) = p)
    (hB : ∀ p, B p ∈ (b p).second ∧ γ.curves (B p) = p) (x y : CurveParam a c) :
    lift b h θ x = lift b h θ y ↔ SameParam x y ∨ ∃ p, θ p = 0 ∧
      ((SameParam x (A p) ∧ SameParam y (B p)) ∨ (SameParam x (B p) ∧ SameParam y (A p))) := by
  have hsame : ∀ x y, SameParam x y → lift b h θ x = lift b h θ y := by
    intro x y hxy
    have hγ := γ.curves_eq_of_sameParam x y hxy
    by_cases hx : ∃ p, x ∈ (b p).first
    · obtain ⟨p, hp⟩ := hx
      rw [lift_of_mem hb hp, lift_of_mem hb ((b p).mem_first_of_sameParam hxy hp), hγ]
    · rw [lift_of_notMem (not_exists.1 hx), lift_of_notMem fun p hp =>
        hx ⟨p, (b p).mem_first_of_sameParam hxy.symm hp⟩, hγ]
  have hAB : ∀ p, θ p = 0 → lift b h θ (A p) = lift b h θ (B p) := fun p hp => by
    rw [lift_of_mem hb (hA p).1, lift_of_notMem (notMem_first hb (hB p).1), hp,
      (b p).shear_eq_self (mem_source (hA p).1) (zero_mul _), (hA p).2, (hB p).2]
  constructor
  · intro hxy
    by_cases hx : ∃ p, x ∈ (b p).first <;> by_cases hy : ∃ p, y ∈ (b p).first
    · obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      rw [lift_of_mem hb hp, lift_of_mem hb hq] at hxy
      obtain rfl : p = q := by
        by_contra hpq
        exact disjoint_left.1 (hb hpq) ((b p).shear_mem_source h (θ p) (y := γ.curves x))
          (hxy ▸ (b q).shear_mem_source h (θ q))
      refine Or.inl ((b p).sameParam_of_mem_first hp hq ?_)
      rw [← (b p).shear_neg_shear (h := h) (u := θ p) (mem_source hp), hxy,
        (b p).shear_neg_shear (mem_source hq)]
    · obtain ⟨p, hp⟩ := hx
      obtain ⟨h1, h2, h3, h4⟩ := eq_of_lift_eq hb h0 hp (not_exists.1 hy) hxy
      exact Or.inr ⟨p, h1, Or.inl
        ⟨(b p).sameParam_of_mem_first hp (hA p).1 (h3.trans (hA p).2.symm),
          (b p).sameParam_of_mem_second h2 (hB p).1 (h4.trans (hB p).2.symm)⟩⟩
    · obtain ⟨p, hp⟩ := hy
      obtain ⟨h1, h2, h3, h4⟩ := eq_of_lift_eq hb h0 hp (not_exists.1 hx) hxy.symm
      exact Or.inr ⟨p, h1, Or.inr
        ⟨(b p).sameParam_of_mem_second h2 (hB p).1 (h4.trans (hB p).2.symm),
          (b p).sameParam_of_mem_first hp (hA p).1 (h3.trans (hA p).2.symm)⟩⟩
    · rw [lift_of_notMem (not_exists.1 hx), lift_of_notMem (not_exists.1 hy)] at hxy
      refine Or.inl (by_contra fun hs => ?_)
      let p : γ.doublePoints := ⟨γ.curves x, (γ.mem_doublePoints _).2 ⟨x, y, hs, rfl, hxy.symm⟩⟩
      have hm : ∀ z, γ.curves z = γ.curves x → z ∉ (b p).first → z ∈ (b p).second := fun z hz hz' =>
        Or.resolve_left (by
          rw [← mem_union, (b p).union_eq, mem_preimage, hz]
          exact (b p).mem_source) hz'
      exact hs ((b p).sameParam_of_mem_second (hm x rfl fun h => hx ⟨p, h⟩)
        (hm y hxy.symm fun h => hy ⟨p, h⟩) hxy)
  · rintro (h' | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact hsame x y h'
    · rw [hsame _ _ h1, hsame _ _ h2, hAB p hp]
    · rw [hsame _ _ h1, hsame _ _ h2, hAB p hp]

/-- A parameter whose image is on the boundary is in no first strand. -/
theorem notMem_first_of_mem_boundary {x : CurveParam a c} (hx : γ.curves x ∈ I.boundary M)
    (p : γ.doublePoints) : x ∉ (b p).first := fun h' =>
  disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M))
    ((b p).source_subset (mem_source h')) hx

include hb in
/-- A point of the lifted curves is on the boundary exactly when the point of the curves is. -/
theorem lift_mem_boundary_iff (θ : γ.doublePoints → ℝ) (x : CurveParam a c) :
    lift b h θ x ∈ I.boundary M ↔ γ.curves x ∈ I.boundary M := by
  have hd := disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M))
  by_cases hx : ∃ p, x ∈ (b p).first
  · obtain ⟨p, hp⟩ := hx
    rw [lift_of_mem hb hp]
    exact iff_of_false (hd ((b p).source_subset ((b p).shear_mem_source _ _)))
      (hd ((b p).source_subset (mem_source hp)))
  · rw [lift_of_notMem (not_exists.1 hx)]

include hb in
/-- The lifted curves sit properly in the manifold. -/
theorem isProper_lift (hc : HasCompactSupport h) (θ : γ.doublePoints → ℝ) :
    IsProper I (lift b h θ) := by
  refine ⟨fun i t => (lift_mem_boundary_iff hb θ _).trans (γ.isProper.1 i t), fun i t ht => ?_,
    fun j s => ?_⟩
  · obtain ⟨f, hf, hf0, hfd⟩ := γ.isProper.2.1 i t ht
    refine ⟨f, hf, hf0, ?_⟩
    have hi : Continuous fun s : Icc (0 : ℝ) 1 => (Sum.inl (i, s) : CurveParam a c) := by fun_prop
    have hev : (fun s => f (lift b h θ (Sum.inl (i, s)))) =ᶠ[𝓝 t]
        fun s => f (γ.curves (Sum.inl (i, s))) :=
      (hi.continuousAt.eventually (eventually_lift hb hc
        (notMem_first_of_mem_boundary ((γ.isProper.1 i t).2 ht)))).mono
          fun s hs => congrArg f (hs θ)
    rw [hev.mfderiv_eq]
    exact hfd
  · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, lift_mem_boundary_iff hb, ← mem_compl_iff,
      ModelWithCorners.compl_boundary]
    exact γ.isProper.2.2 j s

include hb in
/-- Above a double point the lift begins in the direction of the third coordinate. -/
theorem drift_lift_first (e : γ.doublePoints ≃ Fin k) {p : γ.doublePoints} {x : CurveParam a c}
    (hx : x ∈ (b p).first) (hxp : γ.curves x = p) {u : Fin k → ℝ} (hu : u (e p) = 0) :
    drift I (fun u => lift b h fun p => u (e p)) u (e p) x =
      h 0 • coordVector I (b p).coord 2 0 := by
  have h1 : (fun s => lift b h (fun q => update u (e p) s (e q)) x) =
      (b p).coord.symm ∘ fun s : ℝ => (s * h 0) • EuclideanSpace.single 2 1 := by
    funext s
    rw [lift_of_mem hb hx, update_self, hxp, CrossingBall.shear, (b p).coord_self, zero_add]
    rfl
  have h2 : HasDerivAt (fun s : ℝ => (s * h 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (h 0 • EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have h3 : (0 * h 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 := by rw [zero_mul, zero_smul]
  have h4 : MDifferentiableAt (𝓡 3) I (b p).coord.symm
      ((fun s : ℝ => (s * h 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0) :=
    (b p).contMDiff_symm.mdifferentiableAt (by simp)
  have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => (s * h 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 (1 : ℝ) =
        h 0 • EuclideanSpace.single 2 1 := by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun s : ℝ => (s * h 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 1 = _
    exact fderiv_apply_one_eq_deriv.trans h2.deriv
  rw [drift, h1, hu]
  refine (mfderiv_comp_apply (0 : ℝ) h4 h2.differentiableAt.mdifferentiableAt (1 : ℝ)).trans ?_
  refine (congrArg (mfderiv (𝓡 3) I (b p).coord.symm _) h5).trans ?_
  refine (map_smul (mfderiv (𝓡 3) I (b p).coord.symm
    ((0 * h 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (h 0) _).trans ?_
  rw [h3]
  rfl

include hb in
/-- The second strand is not lifted. -/
theorem drift_lift_second (e : γ.doublePoints ≃ Fin k) {p : γ.doublePoints} {x : CurveParam a c}
    (hx : x ∈ (b p).second) (u : Fin k → ℝ) (l : Fin k) :
    drift I (fun u => lift b h fun p => u (e p)) u l x = 0 := by
  have h1 : (fun s => lift b h (fun q => update u l s (e q)) x) = fun _ => γ.curves x :=
    funext fun s => lift_of_notMem (notMem_first hb hx) _
  rw [drift, h1, mfderiv_const]
  rfl

include hb in
/-- At a double point above which the lift is zero, the two strands and the direction of the lift
form a positive frame. -/
theorem isPositiveFrame_lift (hc : HasCompactSupport h) (h0 : 0 < h 0) {θ : γ.doublePoints → ℝ}
    {p : γ.doublePoints} {x y : CurveParam a c} (hx : x ∈ (b p).first ∧ γ.curves x = p)
    (hy : y ∈ (b p).second ∧ γ.curves y = p) (hp : θ p = 0) :
    IsPositiveFrame o (lift b h θ x) ![velocity I (lift b h θ) x, velocity I (lift b h θ) y,
      h 0 • coordVector I (b p).coord 2 0] := by
  have hx' : lift b h θ =ᶠ[𝓝 x] γ.curves := by
    filter_upwards [(b p).isOpen_first.mem_nhds hx.1] with z hz
    rw [lift_of_mem hb hz, hp, (b p).shear_eq_self (mem_source hz) (zero_mul _)]
  have hy' : lift b h θ =ᶠ[𝓝 y] γ.curves :=
    (eventually_lift hb hc (notMem_first hb hy.1)).mono fun z hz => hz θ
  obtain ⟨s, r, hs, hr, hv⟩ := (b p).along_first x hx.1
  obtain ⟨s', r', hs', hr', hv'⟩ := (b p).along_second y hy.1
  rw [hx.2, (b p).coord_self] at hs
  rw [hy.2, (b p).coord_self] at hs'
  rw [← hs] at hv
  rw [← hs'] at hv'
  rw [hx'.self_of_nhds, hx.2, velocity_congr hx', velocity_congr hy', hv, hv']
  have := isPositiveFrame_smul (b p).isPositiveFrame (t := ![r, r', h 0]) fun j => by
    fin_cases j <;> simp [hr, hr', h0]
  convert this using 1
  ext j
  fin_cases j <;> rfl

include hb in
/-- **The lifts of the first strands are an unfolding.** -/
theorem isUnfolding_lift (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (h0 : 0 < h 0)
    (e : γ.doublePoints ≃ Fin k) {A B : γ.doublePoints → CurveParam a c}
    (hA : ∀ p, A p ∈ (b p).first ∧ γ.curves (A p) = p)
    (hB : ∀ p, B p ∈ (b p).second ∧ γ.curves (B p) = p) :
    Clasper.Link.vassilievFiltration.IsUnfolding o (fun u => lift b h fun p => u (e p))
      (A ∘ e.symm) (B ∘ e.symm) := by
  refine ⟨fun i => contMDiff_lift hb hs hc e (by fun_prop) (γ.arc_contMDiff i),
    fun j => contMDiff_lift hb hs hc e (by fun_prop) (γ.circle_contMDiff j), fun u =>
    ⟨velocity_lift_ne_zero hb hs hc _, isProper_lift hb hc _, fun i => ⟨?_, ?_⟩, fun x y => ?_,
      fun l hl => ?_⟩⟩
  · have h1 := notMem_first_of_mem_boundary (b := b) ((γ.isProper.1 i 0).2 (Or.inl rfl))
    exact (lift_of_notMem h1 _).trans (lift_of_notMem h1 _).symm
  · have h1 := notMem_first_of_mem_boundary (b := b) ((γ.isProper.1 i 1).2 (Or.inr rfl))
    exact (lift_of_notMem h1 _).trans (lift_of_notMem h1 _).symm
  · refine (lift_eq_iff hb h0 _ hA hB x y).trans (or_congr_right ?_)
    exact ⟨fun ⟨p, hp, hxy⟩ => ⟨e p, hp, by simpa using hxy⟩, fun ⟨l, hl, hxy⟩ =>
      ⟨e.symm l, by simpa using hl, hxy⟩⟩
  · obtain ⟨p, rfl⟩ := e.surjective l
    simp only [comp_apply, e.symm_apply_apply]
    rw [drift_lift_first hb e (hA p).1 (hA p).2 hl, drift_lift_second hb e (hB p).1, sub_zero]
    exact isPositiveFrame_lift hb hc h0 (hA p) (hB p) hl

include hb in
/-- Nothing is lifted by the amount zero. -/
theorem lift_zero : lift b h (fun _ => 0) = γ.curves := by
  funext x
  by_cases hx : ∃ p, x ∈ (b p).first
  · obtain ⟨p, hp⟩ := hx
    rw [lift_of_mem hb hp, (b p).shear_eq_self (mem_source hp) (zero_mul _)]
  · exact lift_of_notMem (not_exists.1 hx) _

include hb in
/-- The links with crossings in place of the double points are the members of the unfolding whose
parameters are the signs. -/
theorem eq_lift_iff {ε : γ.doublePoints → Bool} {S : CurveParam a c → M} :
    (S = lift b h fun p => if ε p then 1 else -1) ↔
      (∀ x, (∀ p, x ∉ (b p).first) → S x = γ.curves x) ∧
      ∀ p, ∀ x ∈ (b p).first, ∀ s, (b p).coord (γ.curves x) = !₂[s, 0, 0] →
        S x = (b p).coord.symm !₂[s, 0, if ε p then h s else -h s] := by
  have key : ∀ p, ∀ x ∈ (b p).first, ∀ s, (b p).coord (γ.curves x) = !₂[s, 0, 0] →
      lift b h (fun p => if ε p then 1 else -1) x =
        (b p).coord.symm !₂[s, 0, if ε p then h s else -h s] := by
    intro p x hx s hs
    rw [lift_of_mem hb hx, CrossingBall.shear, hs]
    congr 1
    ext i
    fin_cases i <;> cases ε p <;> simp
  constructor
  · rintro rfl
    exact ⟨fun x hx => lift_of_notMem hx _, key⟩
  · rintro ⟨h1, h2⟩
    funext x
    by_cases hx : ∃ p, x ∈ (b p).first
    · obtain ⟨p, hp⟩ := hx
      obtain ⟨s, -, hs, -⟩ := (b p).along_first x hp
      rw [h2 p x hp s hs, key p x hp s hs]
    · rw [h1 x (not_exists.1 hx), lift_of_notMem (not_exists.1 hx)]

end Lift

end Checks.DoublePoints
