/-
Twisting a bordered diagram along a band parallel to the loop of the vertical axis.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.TwistedDiagram
import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The twist along a band

In a bordered diagram a band parallel to the loop `l 0`, thickened through the compression body to
the boundary torus, carries a twist of the compression body that is the identity off the band.
It keeps the surface, the discs and the annulus of `l 0`, moves `l 1` to a band sum with a parallel
copy of `l 0`, and moves the parametrisation by a shear of the plane that acts on the lattice as
`(p, q) ↦ (p, p + q)`.  So the moved loops make a diagram of the sheared parametrisation.

## Main definitions

* `BorderedFloer.GeometricTwist.shear`: the shear supported in a strip.
* `BorderedFloer.GeometricTwist.Band`: the thickened bands.
* `BorderedFloer.GeometricTwist.Band.twist`: the twist along a band.

## Main results

* `BorderedFloer.GeometricTwist.isTorusChange_shear`: the shear is a change of parametrisation.
* `BorderedFloer.GeometricTwist.Band.isBorderedDiagram`: the diagram with the moved loop.
-/

open Set Topology

noncomputable section

namespace BorderedFloer.GeometricTwist

/-! ### The shear -/

/-- The step from `0` to `1` over `[a, b]`. -/
def ramp (a b x : ℝ) : ℝ :=
  min 1 (max 0 ((x - a) / (b - a)))

/-- The function that climbs by one over each translate of `[a, b]` and is constant between. -/
def profile (a b x : ℝ) : ℝ :=
  ⌊x⌋ + ramp a b (Int.fract x)

variable {a b : ℝ}

/-- At the ends of the period the step has its ends. -/
theorem ramp_zero_one (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ramp a b 0 = 0 ∧ ramp a b 1 = 1 := by
  constructor
  · have h : (0 - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [ramp, max_eq_left h, min_eq_right zero_le_one]
  · have h : 1 ≤ (1 - a) / (b - a) := (one_le_div₀ (by linarith)).2 (by linarith)
    rw [ramp, max_eq_right (zero_le_one.trans h), min_eq_left h]

/-- The climbing function is continuous. -/
theorem continuous_profile (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Continuous (profile a b) := by
  obtain ⟨h0, h1⟩ := ramp_zero_one ha hab hb
  have hc : Continuous fun x : ℝ => ramp a b (Int.fract x) - Int.fract x :=
    ContinuousOn.comp_fract (f := fun (_ : ℝ) (u : ℝ) => ramp a b u - u) (s := fun x : ℝ => x)
      (by unfold ramp Function.uncurry; fun_prop) continuous_id fun _ => by simp [h0, h1]
  refine (continuous_id.add hc).congr fun x => ?_
  simp only [profile, Pi.add_apply, id_eq]
  linarith [Int.floor_add_fract x]

/-- The climbing function climbs by whole numbers over whole numbers. -/
theorem profile_add_intCast (x : ℝ) (n : ℤ) : profile a b (x + n) = profile a b x + n := by
  simp only [profile, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

/-- The climbing function starts at zero. -/
theorem profile_zero (ha : 0 < a) (hab : a < b) (hb : b < 1) : profile a b 0 = 0 := by
  simp [profile, (ramp_zero_one ha hab hb).1]

/-- The shear of the plane along the vertical axis, supported in the translates of the strip. -/
def shear (ha : 0 < a) (hab : a < b) (hb : b < 1) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun x := (x.1, x.2 + profile a b x.1)
  invFun x := (x.1, x.2 - profile a b x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun :=
    continuous_fst.prodMk (continuous_snd.add ((continuous_profile ha hab hb).comp continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.sub ((continuous_profile ha hab hb).comp continuous_fst))

/-- The shear on the lattice. -/
theorem shear_latticePoint (ha : 0 < a) (hab : a < b) (hb : b < 1) (p : ℤ × ℤ) :
    shear ha hab hb (latticePoint p) = latticePoint (p.1, p.1 + p.2) := by
  have h := profile_add_intCast (a := a) (b := b) 0 p.1
  rw [zero_add, profile_zero ha hab hb, zero_add] at h
  show ((p.1 : ℝ), (p.2 : ℝ) + profile a b p.1) = _
  rw [h]
  simp [latticePoint, add_comm]

/-- The shear is a change of parametrisation. -/
theorem isTorusChange_shear (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IsTorusChange (shear ha hab hb) := by
  refine ⟨?_, 1, 0, 1, 1, by norm_num, fun x i j => ?_⟩
  · show ((0 : ℝ), (0 : ℝ) + profile a b 0) = 0
    rw [profile_zero ha hab hb, add_zero]
    rfl
  · show (x.1 + (i : ℝ), x.2 + (j : ℝ) + profile a b (x.1 + i)) =
      (x.1, x.2 + profile a b x.1) + latticePoint (1 * i + 0 * j, 1 * i + 1 * j)
    rw [profile_add_intCast]
    simp [latticePoint]
    ring

/-! ### Bands -/

/-- The rotation of a thickened band by a full turn across it. -/
def turn : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 where
  toFun p := (p.1 * Circle.exp (2 * Real.pi * p.2.1), p.2)
  invFun p := (p.1 * (Circle.exp (2 * Real.pi * p.2.1))⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- At the two sides of a band the rotation is the identity. -/
theorem turn_eq_self {p : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (h : (p.2.1 : ℝ) = 0 ∨ (p.2.1 : ℝ) = 1) : turn p = p := by
  rcases h with h | h <;> simp [turn, h, Circle.exp_two_pi]

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ}
  {C U : Set M} {α : Fin g → Circle → M} {β : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M}
  {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M}

/-- A band between the verticals at `a` and `b`, thickened from the surface through `C` to the
boundary, off the discs and the annulus `G 0`, and met by the annulus `G 1` in one segment. -/
structure Band (bd : Set M) (φ : ℝ × ℝ → M) (C U : Set M)
    (D : Fin g → Metric.closedBall (0 : ℂ) 1 → M) (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M)
    (a b : ℝ) where
  /-- The thickened band. -/
  toFun : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → M
  isEmbedding : IsEmbedding toFun
  subset : range toFun ⊆ C
  mem_U_iff : ∀ p, toFun p ∈ U ↔ (p.2.2 : ℝ) = 0
  mem_bd_iff : ∀ p, toFun p ∈ bd ↔ (p.2.2 : ℝ) = 1
  apply_one : ∀ (x : Icc (0 : ℝ) 1) (t : ℝ),
    toFun (Circle.exp (2 * Real.pi * t), x, 1) = φ (a + (b - a) * x, t)
  exists_isOpen : ∃ O, IsOpen O ∧ O ∩ C = toFun '' {p | (p.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1}
  disjoint_disc : ∀ i, Disjoint (range toFun) (range (D i))
  disjoint_zero : Disjoint (range toFun) (range (G 0))
  meet_one : ∀ u r p, G 1 (u, r) = toFun p ↔
    p.1 = 1 ∧ p.2.2 = r ∧ u = Circle.exp (2 * Real.pi * (a + (b - a) * p.2.1))

namespace Band

variable (B : Band bd φ C U D G a b)

open scoped Classical in
/-- The twist along a band: the rotation on the band, the identity off it. -/
def twist : M ≃ M :=
  Equiv.Perm.extendDomain turn.toEquiv (Equiv.ofInjective B.toFun B.isEmbedding.injective)

/-- The twist on the band. -/
theorem twist_apply (p : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    B.twist (B.toFun p) = B.toFun (turn p) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image turn.toEquiv
    (Equiv.ofInjective B.toFun B.isEmbedding.injective) p

/-- The twist off the band. -/
theorem twist_of_notMem {y : M} (h : y ∉ range B.toFun) : B.twist y = y := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ h

/-- A set whose trace on the band the rotation keeps is kept by the twist. -/
theorem twist_mem_iff {S : Set M} (hS : ∀ p, B.toFun (turn p) ∈ S ↔ B.toFun p ∈ S) {y : M} :
    B.twist y ∈ S ↔ y ∈ S := by
  by_cases h : y ∈ range B.toFun
  · obtain ⟨p, rfl⟩ := h
    rw [B.twist_apply, hS]
  · rw [B.twist_of_notMem h]

/-- The twist keeps the compression body. -/
theorem twist_mem_C_iff {y : M} : B.twist y ∈ C ↔ y ∈ C :=
  B.twist_mem_iff fun _ => iff_of_true (B.subset ⟨_, rfl⟩) (B.subset ⟨_, rfl⟩)

/-- The twist keeps the handlebody. -/
theorem twist_mem_U_iff {y : M} : B.twist y ∈ U ↔ y ∈ U :=
  B.twist_mem_iff fun p => by rw [B.mem_U_iff, B.mem_U_iff]; rfl

/-- The twist keeps the boundary. -/
theorem twist_mem_bd_iff {y : M} : B.twist y ∈ bd ↔ y ∈ bd :=
  B.twist_mem_iff fun p => by rw [B.mem_bd_iff, B.mem_bd_iff]; rfl

/-- The twist and its inverse are continuous on the compression body. -/
theorem continuousOn_twist [T2Space M] (hC : IsClosed C) :
    ContinuousOn B.twist C ∧ ContinuousOn B.twist.symm C := by
  obtain ⟨O, hO, hOC⟩ := B.exists_isOpen
  have hW : IsClosed (range B.toFun) :=
    (isCompact_range B.isEmbedding.continuous).isClosed
  have hcover : C = range B.toFun ∪ C \ O := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset B.subset sdiff_subset)
    by_cases h : y ∈ O
    · obtain ⟨p, -, rfl⟩ := hOC.subset ⟨h, hy⟩
      exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨hy, h⟩
  have hfix : ∀ y ∈ C \ O, B.twist y = y := fun y hy => by
    by_cases h : y ∈ range B.toFun
    · obtain ⟨p, rfl⟩ := h
      rw [B.twist_apply, turn_eq_self]
      by_contra hc
      rw [not_or] at hc
      exact hy.2 (hOC.superset ⟨p, ⟨p.2.1.2.1.lt_of_ne' hc.1, p.2.1.2.2.lt_of_ne hc.2⟩, rfl⟩).1
    · exact B.twist_of_notMem h
  have key : ∀ (f : M → M) (R : C(Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)), (∀ p, f (B.toFun p) = B.toFun (R p)) →
      (∀ y ∈ C \ O, f y = y) → ContinuousOn f C := by
    intro f R h1 h2
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr h2) hW (hC.sdiff hO)
    rw [continuousOn_iff_continuous_domRestrict]
    have he := B.isEmbedding.toHomeomorph
    refine ((B.isEmbedding.continuous.comp R.continuous).comp
      B.isEmbedding.toHomeomorph.symm.continuous).congr fun y => ?_
    obtain ⟨p, hp⟩ := B.isEmbedding.toHomeomorph.surjective y
    subst hp
    simp [h1]
  refine ⟨key _ ⟨turn, turn.continuous⟩ B.twist_apply hfix,
    key _ ⟨turn.symm, turn.symm.continuous⟩ (fun p => ?_) fun y hy => ?_⟩
  · rw [Equiv.symm_apply_eq, B.twist_apply]
    simp
  · rw [Equiv.symm_apply_eq, hfix y hy]

/-- The twist moves a point of `G 1` on the boundary to the sheared axis. -/
theorem twist_apply_axis (hab : a < b) (h0 : 0 < a) (h1 : b < 1)
    (hφ : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)))
    (hG : ∀ t : ℝ, G 1 (Circle.exp (2 * Real.pi * t), 1) = φ (axisPoint 1 t)) (t : ℝ) :
    B.twist (G 1 (Circle.exp (2 * Real.pi * t), 1)) = φ (shear h0 hab h1 (axisPoint 1 t)) := by
  have haxis : axisPoint 1 t = (t, 0) := by simp [axisPoint]
  have hshear : shear h0 hab h1 (axisPoint 1 t) = (t, profile a b t) := by
    rw [haxis]
    show ((t, (0 : ℝ) + profile a b t)) = _
    rw [zero_add]
  rw [hshear]
  set u := Int.fract t
  have hu : u = t - ⌊t⌋ := rfl
  by_cases hmem : u ∈ Icc a b
  · set x : Icc (0 : ℝ) 1 := ⟨(u - a) / (b - a), div_nonneg (by linarith [hmem.1]) (by linarith),
      (div_le_one₀ (by linarith)).2 (by linarith [hmem.2])⟩
    have hx : a + (b - a) * x = u := by
      show a + (b - a) * ((u - a) / (b - a)) = u
      rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne']
      ring
    have he : G 1 (Circle.exp (2 * Real.pi * t), 1) = B.toFun (1, x, 1) :=
      (B.meet_one _ _ _).2 ⟨rfl, rfl, Circle.exp_eq_exp.2 ⟨⌊t⌋, by
        show 2 * Real.pi * t = 2 * Real.pi * (a + (b - a) * x) + _
        rw [hx, hu]; ring⟩⟩
    have hr : ramp a b u = x := by
      simp only [ramp, x]
      rw [max_eq_right x.2.1, min_eq_right x.2.2]
    rw [he, B.twist_apply,
      show turn (1, x, (1 : Icc (0 : ℝ) 1)) = (Circle.exp (2 * Real.pi * x), x, 1) by simp [turn],
      B.apply_one, hx, hφ]
    refine ⟨-⌊t⌋, -⌊t⌋, Prod.ext ?_ ?_⟩
    · simp [hu, sub_eq_add_neg]
    · simp only [Prod.snd_add, profile, Int.cast_neg]
      show (x : ℝ) = ⌊t⌋ + ramp a b u + -⌊t⌋
      rw [hr]
      ring
  · have hno : G 1 (Circle.exp (2 * Real.pi * t), 1) ∉ range B.toFun := by
      rintro ⟨p, hp⟩
      obtain ⟨-, -, he⟩ := (B.meet_one _ _ p).1 hp.symm
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
      have ht : t = (a + (b - a) * p.2.1) + n := by
        have := Real.pi_pos
        nlinarith
      have hI : a + (b - a) * (p.2.1 : ℝ) ∈ Icc a b :=
        ⟨by nlinarith [p.2.1.2.1], by nlinarith [p.2.1.2.2]⟩
      refine hmem ?_
      show Int.fract t ∈ Icc a b
      rw [ht, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith [hI.1], by linarith [hI.2]⟩]
      exact hI
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ramp a b u = k := by
      rcases not_and_or.1 hmem with h | h
      · refine ⟨0, ?_⟩
        rw [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
        simp
      · refine ⟨1, ?_⟩
        have h2 : 1 ≤ (u - a) / (b - a) := (one_le_div₀ (by linarith)).2 (by linarith)
        rw [ramp, max_eq_right (zero_le_one.trans h2), min_eq_left h2]
        simp
    rw [B.twist_of_notMem hno, hG, haxis, hφ]
    refine ⟨0, -(⌊t⌋ + k), Prod.ext ?_ ?_⟩
    · simp
    · simp only [Prod.snd_add, profile, Int.cast_neg, Int.cast_add]
      show (0 : ℝ) = ⌊t⌋ + ramp a b u + -(⌊t⌋ + (k : ℝ))
      rw [hk]
      ring

/-- The twist keeps `G 0`. -/
theorem twist_apply_zero (x : Circle × Icc (0 : ℝ) 1) : B.twist (G 0 x) = G 0 x :=
  B.twist_of_notMem fun h => disjoint_left.1 B.disjoint_zero h ⟨x, rfl⟩

/-- **The diagram of the sheared parametrisation.**  Twisting along a band of the annuli of a
diagram gives, with the same circles, surface and loop `l 0`, a diagram of the parametrisation after
the shear, as soon as the crossings of the twisted loop `l 1` are transverse. -/
theorem isBorderedDiagram [T2Space M] (hd : IsBorderedDiagramOf bd φ g C U α β l) (h0 : 0 < a)
    (hab : a < b) (h1 : b < 1)
    (hDα : ∀ i (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = α i u)
    (hGl : ∀ u, G 0 (u, 0) = l 0 u)
    (hG : ∀ s (t : ℝ), G s (Circle.exp (2 * Real.pi * t), 1) = φ (axisPoint s t))
    {l' : Fin 2 → Circle → M} (hl0 : l' 0 = l 0) (hl1 : ∀ u, l' 1 u = B.twist (l 1 u))
    (htr : (∃ c, Manifold3.IsCrossingChart (C ∩ U) (range (l' 0)) (range (l' 1)) (l' 0 1) c) ∧
      ∀ y ∈ ((⋃ i, range (α i)) ∪ ⋃ s, range (l' s)) ∩ ⋃ j, range (β j), y ≠ l' 0 1 ∧
        ∃ c, Manifold3.IsCrossingChart (C ∩ U) ((⋃ i, range (α i)) ∪ ⋃ s, range (l' s))
          (⋃ j, range (β j)) y c) :
    IsBorderedDiagramOf bd (φ ∘ shear h0 hab h1) g C U α β l' := by
  obtain ⟨hφc, hφr, hφi⟩ := hd.parametrisation
  refine isBorderedDiagram_of_equiv hd B.twist (fun _ => B.twist_mem_C_iff)
    (B.continuousOn_twist hd.isClosed).1 (B.continuousOn_twist hd.isClosed).2
    (fun _ => B.twist_mem_U_iff) (fun _ => B.twist_mem_bd_iff)
    ⟨hφc.comp (shear h0 hab h1).continuous, ?_, fun x y => ?_⟩ ?_ (fun i u => ?_) ?_ htr
  · rw [range_comp, (shear h0 hab h1).range_coe, image_univ, hφr]
  · rw [Function.comp_apply, Function.comp_apply, hφi]
    constructor <;> rintro ⟨i, j, e⟩
    · have e1 : x.1 = y.1 + i := congrArg Prod.fst e
      have e2 : x.2 + profile a b x.1 = y.2 + profile a b y.1 + j := congrArg Prod.snd e
      rw [e1, profile_add_intCast] at e2
      refine ⟨i, j - i, Prod.ext e1 ?_⟩
      simp only [Prod.snd_add, Int.cast_sub]
      linarith
    · refine ⟨i, i + j, ?_⟩
      rw [e]
      ext <;> simp [shear, profile_add_intCast]
      ring
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, B.twist_apply_axis hab h0 h1 hφi (hG 1) |>
      fun h t => (congrArg B.twist (hG 1 t)).symm.trans (h t)⟩
    rw [← hG 0 t, B.twist_apply_zero, hG 0 t, Function.comp_apply, hφi]
    refine ⟨0, 0, ?_⟩
    simp [shear, axisPoint, profile_zero h0 hab h1]
  · rw [← hDα i ⟨(u : ℂ), by simp [Circle.norm_coe]⟩ u rfl]
    exact (B.twist_of_notMem fun h => disjoint_left.1 (B.disjoint_disc i) h ⟨_, rfl⟩).symm
  · refine Fin.forall_fin_two.2 ⟨fun u => ?_, hl1⟩
    rw [hl0, ← hGl u, B.twist_apply_zero]

end Band

end BorderedFloer.GeometricTwist
