/-
A coupon and its legs shown in an embedded column, and the legs put on another profile there.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Profile
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# A coupon and its legs in an embedded column

An embedded column shows a coupon of a ribbon diagram as the upright square and the ribbons near
it as legs over the height along a profile, each through a window of its parameter next to the
coupon; nothing else of the diagram enters the column.  The legs can then be put on any other
profile: this gives a diagram on the same coloured graph, with the same squares, which agrees with
the first one outside the windows and is shown by the column along the new profile.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.IsColumnMap`: a smooth embedded column of space.
* `FieldTheoryResults.Orbifold.Germs.IsShown`: the coupon and its legs shown in the column along a profile.

## Main results

* `FieldTheoryResults.Orbifold.Germs.IsShown.reshaped`: the legs on another profile.
* `FieldTheoryResults.Orbifold.Germs.IsShown.mem_figure_iff`: the ribbons of the diagram inside the column.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

/-- A smooth map of space that embeds a neighbourhood of the column, keeping the orientation,
and carries the column into the open cube. -/
structure IsColumnMap (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ)) : Prop where
  isOpen : IsOpen U
  column_subset : column ⊆ U
  smooth : ContDiff ℝ ∞ Φ
  injOn : InjOn Φ U
  det_pos : ∀ x ∈ U,
    0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))
  mem_openCube : ∀ x ∈ column, Φ x ∈ openCube

/-- The height at which a leg leaves the column. -/
def exitHeight (top : Bool) : ℝ :=
  if top then 2 else -1

/-- The parameter at the distance `u` before the end `e` of a ribbon. -/
def before (e : Bool) (u : ℝ) : ℝ :=
  fromEnd e (-u)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The column `Φ` shows the coupon `c` of the diagram `D` and its legs along the profile `P` over
the places `y`: the window of a leg at the place `p` is run by `ψ p` from the base to the top or
bottom of the column while the distance before the end grows to `w p`. -/
structure IsShown (D : Diagram A B) (c : Fin D.graph.coupons) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (y : Place D.graph c → ℝ) (P : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
    (ψ : Place D.graph c → ℝ → ℝ) (w : Place D.graph c → ℝ) : Prop where
  plaque : ∀ q ∈ unitSquare, D.plaque c q = Φ (upright q)
  other : ∀ c', c' ≠ c → ∀ q ∈ unitSquare, D.plaque c' q ∉ Φ '' column
  window : ∀ p, w p ∈ Ioo (0 : ℝ) (1 / 2)
  param_smooth : ∀ p, ContDiff ℝ ∞ (ψ p)
  param_zero : ∀ p, ψ p 0 = baseHeight p.1
  param_exit : ∀ p, ψ p (w p) = exitHeight p.1
  param_away : ∀ p, ∀ u ∈ Icc 0 (w p), 0 < outward p.1 * deriv (ψ p) u
  strand_eq : ∀ p, ∀ u ∈ Icc 0 (w p), D.strand (legAt p).1 (before (legAt p).2 u) =
    Φ (profilePoint y P p (ψ p u))
  framing_eq : ∀ p, ∀ u ∈ Icc 0 (w p), ∃ β > (0 : ℝ), ∃ κ : ℝ,
    D.framing (legAt p).1 (before (legAt p).2 u) =
      β • fderiv ℝ Φ (profilePoint y P p (ψ p u)) (profileFront P p (ψ p u)) +
        κ • deriv (D.strand (legAt p).1) (before (legAt p).2 u)
  clean : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ Φ '' column →
    ∃ p : Place D.graph c, (legAt p).1 = r ∧ ∃ u ∈ Icc 0 (w p), s = before (legAt p).2 u

variable {D : Diagram A B} {c : Fin D.graph.coupons} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {U : Set (ℝ × ℝ × ℝ)} {y : Place D.graph c → ℝ} {δ : ℝ}
  {P : Place D.graph c → ℝ → ℝ × ℝ × ℝ} {ψ : Place D.graph c → ℝ → ℝ} {w : Place D.graph c → ℝ}

/-- The distance before an end as a parameter. -/
theorem before_eq (e : Bool) (u : ℝ) : before e u = level e - outward e * u := by
  simp [before, fromEnd, sub_eq_add_neg]

/-- The end itself. -/
theorem before_zero (e : Bool) : before e 0 = level e := by simp [before_eq]

/-- The distance before an end of a parameter. -/
theorem before_toEnd (e : Bool) (s : ℝ) : before e (-toEnd e s) = s := by
  rw [before, neg_neg, fromEnd_toEnd]

/-- The parameters in a window lie in the unit interval. -/
theorem before_mem {e : Bool} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : before e u ∈ Icc (0 : ℝ) 1 :=
  fromEnd_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The parameter runs away from the end at unit speed. -/
theorem hasDerivAt_before (e : Bool) (u : ℝ) : HasDerivAt (before e) (-outward e) u := by
  have h : before e = fun u => level e - outward e * u := funext (before_eq e)
  rw [h]
  simpa using ((hasDerivAt_id u).const_mul (outward e)).const_sub (level e)

/-- Windows shorter than one half at two ends of ribbons are disjoint. -/
theorem eq_of_before_eq {p p' : Place D.graph c} {u u' : ℝ} (hr : (legAt p).1 = (legAt p').1)
    (hu : u ∈ Ico (0 : ℝ) (1 / 2)) (hu' : u' ∈ Ico (0 : ℝ) (1 / 2))
    (h : before (legAt p).2 u = before (legAt p').2 u') : p = p' ∧ u = u' := by
  rw [before_eq, before_eq] at h
  have he : (legAt p).2 = (legAt p').2 := by
    revert h
    cases (legAt p).2 <;> cases (legAt p').2 <;> simp [level, outward] <;> intro h <;>
      linarith [hu.1, hu.2, hu'.1, hu'.2]
  obtain rfl := legAt_injective (Prod.ext hr he)
  refine ⟨rfl, ?_⟩
  revert h
  cases (legAt p).2 <;> simp [outward]

/-- A window parameter of a shown leg as a function of the distance is strictly monotone. -/
theorem IsShown.mapsTo_param (hD : IsShown D c Φ y P ψ w) (p : Place D.graph c) :
    (∀ u ∈ Icc 0 (w p), (p.1 = true → ψ p u ∈ Icc (3 / 4 : ℝ) 2) ∧
      (p.1 = false → ψ p u ∈ Icc (-1 : ℝ) (1 / 4))) ∧
    InjOn (ψ p) (Icc 0 (w p)) := by
  have hw := (hD.window p).1.le
  have hc : ContinuousOn (fun u => outward p.1 * ψ p u) (Icc 0 (w p)) :=
    (continuous_const.mul (hD.param_smooth p).continuous).continuousOn
  have hm : StrictMonoOn (fun u => outward p.1 * ψ p u) (Icc 0 (w p)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun u hu => ?_
    rw [deriv_const_mul _ ((hD.param_smooth p).differentiable (by simp) u)]
    exact hD.param_away p u (interior_subset hu)
  refine ⟨fun u hu => ?_, fun u hu u' hu' h => hm.injOn hu hu' (by simp [h])⟩
  have h0 := hm.monotoneOn (left_mem_Icc.2 hw) hu hu.1
  have h1 := hm.monotoneOn hu (right_mem_Icc.2 hw) hu.2
  simp only [hD.param_zero, hD.param_exit] at h0 h1
  constructor <;> intro ht <;> simp only [ht, outward, baseHeight, exitHeight, Bool.false_eq_true,
    if_false, if_true, one_mul, neg_one_mul, neg_le_neg_iff] at h0 h1 <;> exact ⟨by linarith,
      by linarith⟩

/-- The legs in their windows lie in the column. -/
theorem IsShown.point_mem_column (hD : IsShown D c Φ y P ψ w) (hy : IsSpread y δ)
    {Q : Place D.graph c → ℝ → ℝ × ℝ × ℝ} (hQ : IsProfile δ Q) (p : Place D.graph c) {u : ℝ}
    (hu : u ∈ Icc 0 (w p)) : profilePoint y Q p (ψ p u) ∈ column := by
  refine ⟨Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hQ.point_mem hy p _), ?_⟩
  obtain ⟨h, -⟩ := hD.mapsTo_param p
  show ψ p u ∈ Icc (-1 : ℝ) 2
  rcases ht : p.1 with - | -
  · exact ⟨((h u hu).2 ht).1, by linarith [((h u hu).2 ht).2]⟩
  · exact ⟨by linarith [((h u hu).1 ht).1], ((h u hu).1 ht).2⟩

/-- The velocity at a point of a window of a leg. -/
theorem IsShown.deriv_strand (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hP : IsProfile δ P) (p : Place D.graph c) {u : ℝ} (hu : u ∈ Icc 0 (w p)) :
    deriv (D.strand (legAt p).1) (before (legAt p).2 u) = (-outward (legAt p).2 * deriv (ψ p) u) •
      fderiv ℝ Φ (profilePoint y P p (ψ p u)) (deriv (profilePoint y P p) (ψ p u)) := by
  have h1 : HasDerivAt (fun u => D.strand (legAt p).1 (before (legAt p).2 u))
      (-outward (legAt p).2 • deriv (D.strand (legAt p).1) (before (legAt p).2 u)) u :=
    ((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt.scomp u (hasDerivAt_before _ u)
  have h2 : HasDerivAt (fun u => Φ (profilePoint y P p (ψ p u)))
      (fderiv ℝ Φ (profilePoint y P p (ψ p u))
        (deriv (ψ p) u • deriv (profilePoint y P p) (ψ p u))) u :=
    (hΦ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (((hP.contDiff_point p).differentiable (by simp) _).hasDerivAt.scomp u
        ((hD.param_smooth p).differentiable (by simp) u).hasDerivAt)
  have e := (uniqueDiffOn_Icc (hD.window p).1 u hu).eq_deriv _ h1.hasDerivWithinAt
    (h2.hasDerivWithinAt.congr (fun x hx => hD.strand_eq p x hx) (hD.strand_eq p u hu))
  rw [map_smul] at e
  rw [mul_smul, ← e, smul_smul, neg_mul_neg, outward_mul_self, one_smul]

/-- The senses of a leg in the column and of its ribbon. -/
theorem outward_sense (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) (top : Bool) :
    outward (Γ.dir b.1) * (-outward b.2) * outward top = outward (Γ.upward b (!top)) := by
  unfold upward
  cases Γ.dir b.1 <;> cases b.2 <;> cases top <;> simp [outward]

/-- A point with two vectors moved by a map of space. -/
def moved (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The jets of a curve that is a moved curve. -/
theorem jetSet_eq_image {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν γ₀ ν₀ : ℝ → ℝ × ℝ × ℝ}
    {s z m β κ a₀ ε ε₀ : ℝ} (X : C) (hγ : γ s = f (γ₀ z))
    (hd : deriv γ s = m • fderiv ℝ f (γ₀ z) (deriv γ₀ z)) (hm : m ≠ 0) (ha₀ : 0 < a₀)
    (hε : ε * m = a₀ * ε₀) (hβ : 0 < β)
    (hν : ν s = β • fderiv ℝ f (γ₀ z) (ν₀ z) + κ • deriv γ s) :
    jetSet γ ν ε X s = moved f '' jetSet γ₀ ν₀ ε₀ X z := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, k, rfl⟩
    refine ⟨_, ⟨a * a₀, mul_pos ha ha₀, b * β, mul_pos hb hβ, (b * κ + k) * m, rfl⟩, ?_⟩
    refine Prod.ext hγ.symm (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [moved, map_smul, hd, smul_smul]
      rw [mul_assoc, ← hε, mul_assoc]
    · simp only [moved, map_add, map_smul, hν, hd, smul_smul, smul_add]
      module
  · rintro ⟨_, ⟨a, ha, b, hb, k, rfl⟩, rfl⟩
    refine ⟨a / a₀, div_pos ha ha₀, b / β, div_pos hb hβ, k / m - b / β * κ, ?_⟩
    refine Prod.ext hγ.symm (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [moved, map_smul, hd, smul_smul]
      congr 1
      rw [mul_assoc, hε]
      field_simp
    · simp only [moved, map_add, map_smul, hν, hd, smul_smul, smul_add]
      match_scalars <;> field_simp
      ring

/-- The jets of a leg over a height, directed as the ribbon of the leg. -/
def placeJets {Γ : RibbonGraphB} {c : Fin Γ.coupons} (col : Γ.Colouring C) (y : Place Γ c → ℝ)
    (P : Place Γ c → ℝ → ℝ × ℝ × ℝ) (p : Place Γ c) (z : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  jetSet (profilePoint y P p) (profileFront P p) (outward (Γ.upward (legAt p) (!p.1)))
    (col.ribbon (legAt p).1) z

/-- The jets in a window of a shown leg. -/
theorem IsShown.jetSet_window (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hP : IsProfile δ P) (p : Place D.graph c) {u : ℝ} (hu : u ∈ Icc 0 (w p)) :
    jetSet (D.strand (legAt p).1) (D.framing (legAt p).1) (outward (D.graph.dir (legAt p).1))
        (D.colouring.ribbon (legAt p).1) (before (legAt p).2 u) =
      moved Φ '' placeJets D.colouring y P p (ψ p u) := by
  obtain ⟨β, hβ, κ, hν⟩ := hD.framing_eq p u hu
  have hpos := hD.param_away p u hu
  refine jetSet_eq_image _ (hD.strand_eq p u hu) (hD.deriv_strand hΦ hP p hu) ?_ hpos ?_ hβ hν
  · exact mul_ne_zero (by cases (legAt p).2 <;> simp [outward]) (right_ne_zero_of_mul hpos.ne')
  · rw [← outward_sense]
    have := outward_mul_self p.1
    linear_combination (outward (D.graph.dir (legAt p).1) * outward (legAt p).2 *
      deriv (ψ p) u) * this

/-- **The ribbons of the diagram inside the column** are the moved legs. -/
theorem IsShown.mem_figure_iff (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (z ∈ D.figure.1 ∧ z.1 ∈ Φ '' columnSlab) ↔
      ∃ (p : Place D.graph c) (t : ℝ), t ∈ Ioo (-1 : ℝ) 2 ∧
        ((p.1 = true ∧ 3 / 4 ≤ t) ∨ (p.1 = false ∧ t ≤ 1 / 4)) ∧
        z ∈ moved Φ '' placeJets D.colouring y P p t := by
  constructor
  · rintro ⟨hz, hcol⟩
    obtain ⟨r, s, hs, hz⟩ := D.mem_figure_fst_iff.1 hz
    have hz₁ : z.1 = D.strand r s := by
      obtain ⟨a, -, b, -, k, rfl⟩ := hz
      rfl
    obtain ⟨p, rfl, u, hu, rfl⟩ := hD.clean r s hs
      (hz₁ ▸ image_mono columnSlab_subset_column hcol)
    obtain ⟨x, hx, hxz⟩ := hcol
    have e : x = profilePoint y P p (ψ p u) := hΦ.injOn (hΦ.column_subset
      (columnSlab_subset_column hx)) (hΦ.column_subset (hD.point_mem_column hy hP p hu))
      (hxz.trans (hz₁.trans (hD.strand_eq p u hu)))
    refine ⟨p, ψ p u, ?_, ?_, hD.jetSet_window hΦ hP p hu ▸ hz⟩
    · exact (e ▸ hx).2
    · rcases ht : p.1 with - | -
      · exact Or.inr ⟨rfl, (((hD.mapsTo_param p).1 u hu).2 ht).2⟩
      · exact Or.inl ⟨rfl, (((hD.mapsTo_param p).1 u hu).1 ht).1⟩
  · rintro ⟨p, t, ht, hside, hz⟩
    have hw := (hD.window p).1.le
    have hc := (hD.param_smooth p).continuous.continuousOn (s := Icc 0 (w p))
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc 0 (w p), ψ p u = t := by
      rcases hside with ⟨hp, h⟩ | ⟨hp, h⟩
      · refine intermediate_value_Icc hw hc ?_
        rw [hD.param_zero, hD.param_exit, hp]
        exact ⟨h, ht.2.le⟩
      · refine intermediate_value_Icc' hw hc ?_
        rw [hD.param_zero, hD.param_exit, hp]
        exact ⟨ht.1.le, h⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, (hD.window p).2]⟩
    refine ⟨D.mem_figure_fst_iff.2 ⟨(legAt p).1, _, before_mem hu1,
      (hD.jetSet_window hΦ hP p hu).ge hz⟩, ?_⟩
    obtain ⟨x, ⟨a, -, b, -, k, rfl⟩, rfl⟩ := hz
    exact ⟨_, ⟨(hD.point_mem_column hy hP p hu).1, ht⟩, rfl⟩

/-! ### The new profile -/

/-- The weight that is one over the cube and zero at the ends of the column. -/
def coreWeight (z : ℝ) : ℝ :=
  Real.smoothTransition ((1 - (z - 1 / 2) ^ 2) * (4 / 3))

/-- The weight is smooth. -/
theorem contDiff_coreWeight : ContDiff ℝ ∞ coreWeight :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).mul contDiff_const)

/-- The weight is zero near the ends of the column and beyond. -/
theorem coreWeight_eq_zero {z : ℝ} (h : 1 ≤ |z - 1 / 2|) : coreWeight z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith [abs_le.1 (le_refl |z - 1 / 2|), sq_abs (z - 1 / 2)]

/-- The weight is one over the cube. -/
theorem coreWeight_eq_one {z : ℝ} (h : |z - 1 / 2| ≤ 1 / 2) : coreWeight z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  nlinarith [sq_abs (z - 1 / 2), abs_nonneg (z - 1 / 2)]

variable (D) in
open Classical in
/-- A map changed in the windows of the legs of the coupon. -/
def patched (w : Place D.graph c → ℝ) (g : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
    (f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ p : Place D.graph c, (legAt p).1 = r ∧ -toEnd (legAt p).2 s < w p then
    g h.choose (-toEnd (legAt h.choose).2 s)
  else f r s

/-- Before two different ends one of the distances is at least one half. -/
theorem eq_of_toEnd_lt (hD : IsShown D c Φ y P ψ w) {p p' : Place D.graph c} {s : ℝ}
    (hr : (legAt p).1 = (legAt p').1) (h : -toEnd (legAt p).2 s < w p)
    (h' : -toEnd (legAt p').2 s < w p') : p = p' := by
  refine legAt_injective (Prod.ext hr ?_)
  have := (hD.window p).2
  have := (hD.window p').2
  simp only [toEnd] at h h'
  revert h h'
  cases (legAt p).2 <;> cases (legAt p').2 <;> simp [level, outward] <;> intros <;> linarith

/-- Inside a window the changed map is the new one. -/
theorem IsShown.patched_eq (hD : IsShown D c Φ y P ψ w) (g : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
    (f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) (p : Place D.graph c) {u : ℝ} (hu : u < w p) :
    patched D w g f (legAt p).1 (before (legAt p).2 u) = g p u := by
  have hex : ∃ p' : Place D.graph c, (legAt p').1 = (legAt p).1 ∧
      -toEnd (legAt p').2 (before (legAt p).2 u) < w p' :=
    ⟨p, rfl, by rwa [before, toEnd_fromEnd, neg_neg]⟩
  rw [patched, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [eq_of_toEnd_lt hD h1 h2 (p' := p) (by rwa [before, toEnd_fromEnd, neg_neg]), before,
    toEnd_fromEnd, neg_neg]

/-- Outside the windows the changed map is the old one. -/
theorem patched_of_forall_le (g : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
    (f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) {r : Fin D.graph.ribbons} {s : ℝ}
    (h : ∀ p : Place D.graph c, (legAt p).1 = r → w p ≤ -toEnd (legAt p).2 s) :
    patched D w g f r s = f r s :=
  dif_neg fun ⟨p, hp, hlt⟩ => (h p hp).not_gt hlt

/-- The changed map is smooth when the new one joins the old one at the ends of the windows, and
near a parameter it is one of them. -/
theorem IsShown.patched_cases (hD : IsShown D c Φ y P ψ w)
    {g : Place D.graph c → ℝ → ℝ × ℝ × ℝ} {f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hjoin : ∀ p, ∀ᶠ u in 𝓝 (w p), u < w p → g p u = f (legAt p).1 (before (legAt p).2 u))
    (r : Fin D.graph.ribbons) (s : ℝ) :
    (∃ p : Place D.graph c, (legAt p).1 = r ∧ -toEnd (legAt p).2 s < w p ∧
      patched D w g f r =ᶠ[𝓝 s] fun t => g p (-toEnd (legAt p).2 t)) ∨
    ((∀ p : Place D.graph c, (legAt p).1 = r → w p ≤ -toEnd (legAt p).2 s) ∧
      patched D w g f r =ᶠ[𝓝 s] f r) := by
  by_cases h : ∃ p : Place D.graph c, (legAt p).1 = r ∧ -toEnd (legAt p).2 s < w p
  · obtain ⟨p, rfl, hp⟩ := h
    refine Or.inl ⟨p, rfl, hp, ?_⟩
    filter_upwards [((continuous_toEnd (legAt p).2).neg.continuousAt).eventually_lt
      continuousAt_const hp] with t ht
    simpa [before_toEnd] using hD.patched_eq g f p ht
  · push Not at h
    refine Or.inr ⟨h, ?_⟩
    have key : ∀ p : Place D.graph c, ∀ᶠ t in 𝓝 s, (legAt p).1 = r →
        -toEnd (legAt p).2 t < w p → g p (-toEnd (legAt p).2 t) = f r t := fun p => by
      by_cases hr : (legAt p).1 = r
      · rcases (h p hr).lt_or_eq with hlt | heq
        · filter_upwards [continuousAt_const.eventually_lt
            ((continuous_toEnd (legAt p).2).neg.continuousAt) hlt] with t ht _ ht'
          exact absurd ht' ht.not_gt
        · have ht : Tendsto (fun t => -toEnd (legAt p).2 t) (𝓝 s) (𝓝 (w p)) := by
            rw [heq]
            exact ((continuous_toEnd (legAt p).2).neg.continuousAt (x := s))
          filter_upwards [ht.eventually (hjoin p)] with t ht _ hlt
          rw [ht hlt, before_toEnd, hr]
      · exact Eventually.of_forall fun t h => absurd h hr
    filter_upwards [eventually_all.2 key] with t ht
    by_cases h' : ∃ p : Place D.graph c, (legAt p).1 = r ∧ -toEnd (legAt p).2 t < w p
    · obtain ⟨p, rfl, hp⟩ := h'
      rw [← before_toEnd (legAt p).2 t, hD.patched_eq g f p hp, before_toEnd]
      exact ht p rfl hp
    · push Not at h'
      exact patched_of_forall_le g f h'

/-- A changed smooth map is smooth. -/
theorem IsShown.contDiff_patched (hD : IsShown D c Φ y P ψ w)
    {g : Place D.graph c → ℝ → ℝ × ℝ × ℝ} {f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ p, ContDiff ℝ ∞ (g p)) (hf : ∀ r, ContDiff ℝ ∞ (f r))
    (hjoin : ∀ p, ∀ᶠ u in 𝓝 (w p), u < w p → g p u = f (legAt p).1 (before (legAt p).2 u))
    (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (patched D w g f r) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases hD.patched_cases hjoin r s with ⟨p, -, -, he⟩ | ⟨-, he⟩
  · exact (((hg p).comp (contDiff_toEnd (legAt p).2).neg).contDiffAt).congr_of_eventuallyEq he
  · exact (hf r).contDiffAt.congr_of_eventuallyEq he

/-- Another diagram on the graph of `D` agrees with `D` outside the windows. -/
def AgreesOff (w : Place D.graph c → ℝ) (γ ν : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ p : Place D.graph c, (legAt p).1 = r → w p < -toEnd (legAt p).2 s) →
      γ r =ᶠ[𝓝 s] D.strand r ∧ ν r =ᶠ[𝓝 s] D.framing r

/-- A parameter is in a window or beyond all of them. -/
theorem mem_window_or (w : Place D.graph c → ℝ) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ p : Place D.graph c, (legAt p).1 = r ∧ ∃ u ∈ Icc 0 (w p), s = before (legAt p).2 u) ∨
      ∀ p : Place D.graph c, (legAt p).1 = r → w p < -toEnd (legAt p).2 s := by
  by_cases h : ∀ p : Place D.graph c, (legAt p).1 = r → w p < -toEnd (legAt p).2 s
  · exact Or.inr h
  · push Not at h
    obtain ⟨p, hr, hp⟩ := h
    exact Or.inl ⟨p, hr, _, ⟨by linarith [(toEnd_mem (e := (legAt p).2) hs).2], hp⟩,
      (before_toEnd _ _).symm⟩

/-- The curves with the legs put on a new profile. -/
def newStrand (D : Diagram A B) {c : Fin D.graph.coupons} (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (y : Place D.graph c → ℝ) (Q : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
    (ψ : Place D.graph c → ℝ → ℝ) (w : Place D.graph c → ℝ) :
    Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ :=
  patched D w (fun p u => Φ (profilePoint y Q p (ψ p u))) D.strand

/-- The framings with the legs put on a new profile. -/
def newFraming (D : Diagram A B) {c : Fin D.graph.coupons} (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (y : Place D.graph c → ℝ) (Q : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
    (ψ : Place D.graph c → ℝ → ℝ) (w : Place D.graph c → ℝ) :
    Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ :=
  patched D w (fun p u => coreWeight (ψ p u) •
      fderiv ℝ Φ (profilePoint y Q p (ψ p u)) (profileFront Q p (ψ p u)) +
    (1 - coreWeight (ψ p u)) • D.framing (legAt p).1 (before (legAt p).2 u)) D.framing

/-- Near the end of a window the height is near that of the end of the column. -/
theorem IsShown.eventually_near_exit (hD : IsShown D c Φ y P ψ w) (p : Place D.graph c) :
    ∀ᶠ u in 𝓝 (w p), 1 < |ψ p u - 1 / 2| := by
  have hc : ContinuousAt (fun u => |ψ p u - 1 / 2|) (w p) :=
    ((hD.param_smooth p).continuous.sub continuous_const).abs.continuousAt
  refine continuousAt_const.eventually_lt hc ?_
  rw [hD.param_exit]
  cases p.1 <;> norm_num [exitHeight, abs_of_nonneg, abs_of_neg]

variable {Q : Place D.graph c → ℝ → ℝ × ℝ × ℝ}

/-- The new curves join the old ones. -/
theorem IsShown.join_strand (hD : IsShown D c Φ y P ψ w) (hP : IsProfile δ P)
    (hQ : IsProfile δ Q) (p : Place D.graph c) : ∀ᶠ u in 𝓝 (w p), u < w p →
      Φ (profilePoint y Q p (ψ p u)) = D.strand (legAt p).1 (before (legAt p).2 u) := by
  filter_upwards [hD.eventually_near_exit p, Ioi_mem_nhds (hD.window p).1] with u hu hu0 huw
  rw [hD.strand_eq p u ⟨hu0.le, huw.le⟩, profilePoint, profilePoint,
    hQ.eq_zero p _ (by linarith), hP.eq_zero p _ (by linarith)]

/-- The new framings join the old ones. -/
theorem IsShown.join_framing (hD : IsShown D c Φ y P ψ w) (p : Place D.graph c) :
    ∀ᶠ u in 𝓝 (w p), u < w p → coreWeight (ψ p u) •
      fderiv ℝ Φ (profilePoint y Q p (ψ p u)) (profileFront Q p (ψ p u)) +
      (1 - coreWeight (ψ p u)) • D.framing (legAt p).1 (before (legAt p).2 u) =
      D.framing (legAt p).1 (before (legAt p).2 u) := by
  filter_upwards [hD.eventually_near_exit p] with u hu _
  simp [coreWeight_eq_zero hu.le]

/-- The new curves and framings agree with the old ones outside the windows. -/
theorem IsShown.agreesOff (hD : IsShown D c Φ y P ψ w) (hP : IsProfile δ P)
    (hQ : IsProfile δ Q) : AgreesOff w (newStrand D Φ y Q ψ w) (newFraming D Φ y Q ψ w) := by
  intro r s _ h
  constructor
  · rcases hD.patched_cases (fun p => hD.join_strand hP hQ p) r s with
      ⟨p, hr, hlt, -⟩ | ⟨-, he⟩
    · exact absurd hlt (h p hr).le.not_gt
    · exact he
  · rcases hD.patched_cases (fun p => hD.join_framing p) r s with ⟨p, hr, hlt, -⟩ | ⟨-, he⟩
    · exact absurd hlt (h p hr).le.not_gt
    · exact he

/-- In a window the new curve is the moved new leg. -/
theorem IsShown.newStrand_window (hD : IsShown D c Φ y P ψ w) (hP : IsProfile δ P)
    (hQ : IsProfile δ Q) (p : Place D.graph c) {u : ℝ} (hu : u ∈ Icc 0 (w p)) :
    newStrand D Φ y Q ψ w (legAt p).1 (before (legAt p).2 u) =
      Φ (profilePoint y Q p (ψ p u)) := by
  rcases hu.2.lt_or_eq with h | h
  · exact hD.patched_eq _ _ p h
  · subst h
    have hex : (2 / 5 : ℝ) ≤ |ψ p (w p) - 1 / 2| :=
      le_trans (by norm_num) (hD.eventually_near_exit p).self_of_nhds.le
    rw [newStrand, patched_of_forall_le, hD.strand_eq p _ hu, profilePoint, profilePoint,
      hQ.eq_zero p _ hex, hP.eq_zero p _ hex]
    intro p' hr
    by_contra hlt
    push Not at hlt
    have hpp : -toEnd (legAt p').2 (before (legAt p).2 (w p)) < 1 / 2 :=
      hlt.trans (hD.window p').2
    have he : (legAt p').2 = (legAt p).2 := by
      revert hpp
      simp only [toEnd, before_eq]
      cases (legAt p').2 <;> cases (legAt p).2 <;> simp [level, outward] <;>
        linarith [(hD.window p).1, (hD.window p).2]
    obtain rfl := legAt_injective (Prod.ext hr he)
    rw [before, toEnd_fromEnd, neg_neg] at hlt
    exact lt_irrefl _ hlt

/-- In a window the new framing is the moved front of the new leg, up to a positive factor and
the velocity. -/
theorem IsShown.newFraming_window (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hP : IsProfile δ P) (hQ : IsProfile δ Q) (p : Place D.graph c) {u : ℝ}
    (hu : u ∈ Icc 0 (w p)) : ∃ β > (0 : ℝ), ∃ κ : ℝ,
      newFraming D Φ y Q ψ w (legAt p).1 (before (legAt p).2 u) =
        β • fderiv ℝ Φ (profilePoint y Q p (ψ p u)) (profileFront Q p (ψ p u)) +
          κ • fderiv ℝ Φ (profilePoint y Q p (ψ p u)) (deriv (profilePoint y Q p) (ψ p u)) := by
  set χ := coreWeight (ψ p u) with hχ
  have he : newFraming D Φ y Q ψ w (legAt p).1 (before (legAt p).2 u) =
      χ • fderiv ℝ Φ (profilePoint y Q p (ψ p u)) (profileFront Q p (ψ p u)) +
        (1 - χ) • D.framing (legAt p).1 (before (legAt p).2 u) := by
    rcases hu.2.lt_or_eq with h | h
    · exact hD.patched_eq _ _ p h
    · subst h
      have h0 : χ = 0 := coreWeight_eq_zero (hD.eventually_near_exit p).self_of_nhds.le
      rw [h0, zero_smul, zero_add, sub_zero, one_smul, newFraming, patched_of_forall_le]
      intro p' hr
      by_contra hlt
      push Not at hlt
      have := eq_of_before_eq (p := p') (p' := p) (u := -toEnd (legAt p').2 (before (legAt p).2 (w p)))
        (u' := w p) hr ⟨by linarith [(toEnd_mem (e := (legAt p').2) (before_mem
          (e := (legAt p).2) ⟨hu.1, by linarith [(hD.window p).2]⟩)).2],
          hlt.trans (hD.window p').2⟩ ⟨hu.1, (hD.window p).2⟩ (before_toEnd _ _)
      rw [this.2] at hlt
      rw [this.1] at hlt
      exact lt_irrefl _ hlt
  rcases eq_or_ne χ 1 with h1 | h1
  · exact ⟨1, one_pos, 0, by rw [he, h1]; simp⟩
  have hfar : 1 / 2 < |ψ p u - 1 / 2| := by
    by_contra hle
    exact h1 (coreWeight_eq_one (not_lt.1 hle))
  have hz : P p (ψ p u) = 0 ∧ Q p (ψ p u) = 0 :=
    ⟨hP.eq_zero p _ (by linarith), hQ.eq_zero p _ (by linarith)⟩
  have hev : ∀ᶠ t in 𝓝 (ψ p u), profilePoint y P p t = profilePoint y Q p t := by
    filter_upwards [continuousAt_const.eventually_lt
      ((continuous_id.sub continuous_const).abs.continuousAt) hfar] with t ht
    simp only [Pi.sub_apply, id_eq] at ht
    simp [profilePoint, hP.eq_zero p t (by linarith), hQ.eq_zero p t (by linarith)]
  have hpt : profilePoint y P p (ψ p u) = profilePoint y Q p (ψ p u) := hev.self_of_nhds
  have hfr : profileFront P p (ψ p u) = profileFront Q p (ψ p u) := by
    simp [profileFront, hz.1, hz.2]
  have hdd : deriv (profilePoint y P p) (ψ p u) = deriv (profilePoint y Q p) (ψ p u) :=
    EventuallyEq.deriv_eq hev
  obtain ⟨β, hβ, κ, hν⟩ := hD.framing_eq p u hu
  rw [hD.deriv_strand hΦ hP p hu, hpt, hfr, hdd] at hν
  refine ⟨χ + (1 - χ) * β, ?_, (1 - χ) * κ * (-outward (legAt p).2 * deriv (ψ p) u), ?_⟩
  · have h0 : 0 ≤ χ := Real.smoothTransition.nonneg _
    have h1' : χ ≤ 1 := Real.smoothTransition.le_one _
    rcases h0.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith) hβ.le)
    · rw [← h]
      simpa using hβ
  · rw [he, hν]
    module

/-- The velocity of the new curve in a window. -/
theorem IsShown.deriv_newStrand (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hP : IsProfile δ P) (hQ : IsProfile δ Q) (p : Place D.graph c) {u : ℝ}
    (hu : u ∈ Icc 0 (w p)) :
    deriv (newStrand D Φ y Q ψ w (legAt p).1) (before (legAt p).2 u) =
      (-outward (legAt p).2 * deriv (ψ p) u) •
        fderiv ℝ Φ (profilePoint y Q p (ψ p u)) (deriv (profilePoint y Q p) (ψ p u)) := by
  have hs : ContDiff ℝ ∞ (newStrand D Φ y Q ψ w (legAt p).1) :=
    hD.contDiff_patched (fun p => hΦ.smooth.comp ((hQ.contDiff_point p).comp (hD.param_smooth p)))
      D.strand_contDiff (fun p => hD.join_strand hP hQ p) _
  have h1 : HasDerivAt (fun u => newStrand D Φ y Q ψ w (legAt p).1 (before (legAt p).2 u))
      (-outward (legAt p).2 •
        deriv (newStrand D Φ y Q ψ w (legAt p).1) (before (legAt p).2 u)) u :=
    (hs.differentiable (by simp) _).hasDerivAt.scomp u (hasDerivAt_before _ u)
  have h2 : HasDerivAt (fun u => Φ (profilePoint y Q p (ψ p u)))
      (fderiv ℝ Φ (profilePoint y Q p (ψ p u))
        (deriv (ψ p) u • deriv (profilePoint y Q p) (ψ p u))) u :=
    (hΦ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (((hQ.contDiff_point p).differentiable (by simp) _).hasDerivAt.scomp u
        ((hD.param_smooth p).differentiable (by simp) u).hasDerivAt)
  have e := (uniqueDiffOn_Icc (hD.window p).1 u hu).eq_deriv _ h1.hasDerivWithinAt
    (h2.hasDerivWithinAt.congr (fun x hx => hD.newStrand_window hP hQ p hx)
      (hD.newStrand_window hP hQ p hu))
  rw [map_smul] at e
  rw [mul_smul, ← e, smul_smul, neg_mul_neg, outward_mul_self, one_smul]

/-- The new curves are framed. -/
theorem IsShown.new_independent (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (r : Fin D.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ
      ![deriv (newStrand D Φ y Q ψ w r) s, newFraming D Φ y Q ψ w r s] := by
  rcases mem_window_or w r hs with ⟨p, rfl, u, hu, rfl⟩ | h
  · obtain ⟨β, hβ, κ, hν⟩ := hD.newFraming_window hΦ hP hQ p hu
    rw [hD.deriv_newStrand hΦ hP hQ p hu, hν]
    set x := profilePoint y Q p (ψ p u)
    set m := -outward (legAt p).2 * deriv (ψ p) u
    have hm : m ≠ 0 := mul_ne_zero (by cases (legAt p).2 <;> simp [outward])
      (right_ne_zero_of_mul (hD.param_away p u hu).ne')
    have hinj := injective_of_det3_pos _
      (hΦ.det_pos x (hΦ.column_subset (hD.point_mem_column hy hQ p hu)))
    have h := hQ.independent (y := y) p (ψ p u) hm
    rw [LinearIndependent.pair_iff] at h ⊢
    intro a b hab
    have : fderiv ℝ Φ x ((a + b * κ / m) • (m • deriv (profilePoint y Q p) (ψ p u)) +
        (b * β) • profileFront Q p (ψ p u)) = fderiv ℝ Φ x 0 := by
      rw [map_zero, ← hab, map_add, map_smul, map_smul, map_smul]
      match_scalars <;> field_simp
    obtain ⟨h1, h2⟩ := h _ _ (hinj this)
    obtain rfl : b = 0 := (mul_eq_zero.1 h2).resolve_right hβ.ne'
    exact ⟨by simpa using h1, rfl⟩
  · obtain ⟨h1, h2⟩ := hD.agreesOff hP hQ r s hs h
    rw [h1.deriv_eq, h2.self_of_nhds]
    exact D.framing_independent r s hs

/-- Beyond the windows a ribbon of the diagram is outside the column. -/
theorem IsShown.notMem_column (hD : IsShown D c Φ y P ψ w) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ p : Place D.graph c, (legAt p).1 = r → w p < -toEnd (legAt p).2 s) :
    D.strand r s ∉ Φ '' column := fun hm => by
  obtain ⟨p, hr, u, hu, rfl⟩ := hD.clean r s hs hm
  have := h p hr
  rw [before, toEnd_fromEnd, neg_neg] at this
  linarith [hu.2]

/-- The free ends lie beyond the windows. -/
theorem IsShown.free_end_off (hD : IsShown D c Φ y P ψ w) {b : Fin D.graph.ribbons × Bool}
    (hb : D.graph.IsFree b) (p : Place D.graph c) (hr : (legAt p).1 = b.1) :
    w p < -toEnd (legAt p).2 (level b.2) := by
  have hne : (legAt p).2 ≠ b.2 := fun e =>
    hb.2 c p.1 (by rw [show b = legAt p from (Prod.ext hr e).symm]; exact legAt_mem p)
  have he : (legAt p).2 = !b.2 := by cases h : (legAt p).2 <;> cases h' : b.2 <;> simp_all
  have := (hD.window p).2
  rw [he, toEnd, level_not]
  have := outward_mul_self b.2
  cases b.2 <;> simp [level, outward] at * <;> linarith

/-- The legs of other coupons lie beyond the windows. -/
theorem IsShown.leg_off (hD : IsShown D c Φ y P ψ w) {c' : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c' top) (hc : c' ≠ c)
    (p : Place D.graph c) (hr : (legAt p).1 = b.1) :
    w p < -toEnd (legAt p).2 (level b.2) := by
  have hne : (legAt p).2 ≠ b.2 := fun e =>
    D.graph.legs_disjoint c' top c p.1 (fun h => hc (congrArg Prod.fst h)) hb
      (by rw [show b = legAt p from (Prod.ext hr e).symm]; exact legAt_mem p)
  have := (hD.window p).2
  cases h : (legAt p).2 <;> cases h' : b.2 <;>
    simp [h, h', toEnd, level, outward] at hne ⊢ <;> linarith

/-- A point of a square is not in the windows of the new curves except where it is attached. -/
theorem IsShown.eq_of_window_eq_plaque (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hQ : IsProfile δ Q) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (w p)) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : Φ (profilePoint y Q p (ψ p u)) = Φ (upright q)) : u = 0 ∧ q.2 = level p.1 := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
  have hqc : upright q ∈ column :=
    ⟨⟨⟨by norm_num [upright], by norm_num [upright]⟩, by simp only [upright]; linarith,
      by simp only [upright]; linarith⟩, by simp only [upright]; linarith,
      by simp only [upright]; linarith⟩
  have e : ψ p u = 1 / 4 + q.2 / 2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2)
    (hΦ.injOn (hΦ.column_subset (hD.point_mem_column hy hQ p hu)) (hΦ.column_subset hqc) h)
  obtain ⟨hm, hinj⟩ := hD.mapsTo_param p
  have hz : ψ p u = ψ p 0 ∧ q.2 = level p.1 := by
    rw [hD.param_zero]
    rcases ht : p.1 with - | -
    · have := (hm u hu).2 ht
      exact ⟨by simp [baseHeight]; linarith [this.2], by simp [level]; linarith [this.2]⟩
    · have := (hm u hu).1 ht
      exact ⟨by simp [baseHeight]; linarith [this.1], by simp [level]; linarith [this.1]⟩
  exact ⟨hinj hu (left_mem_Icc.2 (hD.window p).1.le) hz.1, hz.2⟩

/-- The differential of a composite with a shown square, along the square. -/
theorem IsShown.fderiv_plaque (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (z : ℝ × ℝ) :
    fderiv ℝ (D.plaque c) q z = fderiv ℝ Φ (upright q) (0, z.1 / 2, z.2 / 2) := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have h1 : HasFDerivWithinAt (D.plaque c)
      ((fderiv ℝ Φ (upright q)).comp (fderiv ℝ upright q)) unitSquare q :=
    ((hΦ.smooth.differentiable (by simp) _).hasFDerivAt.comp q
      (contDiff_upright.differentiable (by simp) q).hasFDerivAt).hasFDerivWithinAt.congr
      (fun x hx => hD.plaque x hx) (hD.plaque q hq)
  have e := hu.eq ((D.plaque_contDiff c).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
    h1
  rw [e, ContinuousLinearMap.comp_apply, fderiv_upright]

/-- The new curves do not meet themselves or one another. -/
theorem IsShown.new_injective (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (r r' : Fin D.graph.ribbons)
    (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : newStrand D Φ y Q ψ w r s = newStrand D Φ y Q ψ w r' s') :
    r = r' ∧ (s = s' ∨ D.graph.annular r = true ∧ |s - s'| = 1) := by
  rcases mem_window_or w r hs with ⟨p, rfl, u, hu, rfl⟩ | hr <;>
    rcases mem_window_or w r' hs' with ⟨p', rfl, u', hu', rfl⟩ | hr'
  · rw [hD.newStrand_window hP hQ p hu, hD.newStrand_window hP hQ p' hu'] at h
    have e := hΦ.injOn (hΦ.column_subset (hD.point_mem_column hy hQ p hu))
      (hΦ.column_subset (hD.point_mem_column hy hQ p' hu')) h
    have hz : ψ p u = ψ p' u' := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
    have hside : p.1 = p'.1 := by
      have h1 := (hD.mapsTo_param p).1 u hu
      have h2 := (hD.mapsTo_param p').1 u' hu'
      rw [hz] at h1
      cases e1 : p.1 <;> cases e2 : p'.1 <;>
        simp only [e1, e2, mem_Icc, Bool.false_eq_true, false_implies, true_and,
          forall_const] at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨rfl, -⟩ := hQ.eq_of_point_eq hy hside e
    obtain rfl := (hD.mapsTo_param p).2 hu hu' hz
    exact ⟨rfl, Or.inl rfl⟩
  · rw [hD.newStrand_window hP hQ p hu, (hD.agreesOff hP hQ r' s' hs' hr').1.self_of_nhds] at h
    exact absurd (h ▸ mem_image_of_mem Φ (hD.point_mem_column hy hQ p hu))
      (hD.notMem_column hs' hr')
  · rw [hD.newStrand_window hP hQ p' hu', (hD.agreesOff hP hQ r s hs hr).1.self_of_nhds] at h
    exact absurd (h.symm ▸ mem_image_of_mem Φ (hD.point_mem_column hy hQ p' hu'))
      (hD.notMem_column hs hr)
  · rw [(hD.agreesOff hP hQ r s hs hr).1.self_of_nhds,
      (hD.agreesOff hP hQ r' s' hs' hr').1.self_of_nhds] at h
    exact D.strand_injective r r' s s' hs hs' h

/-- The new curves meet the squares only where they are attached. -/
theorem IsShown.new_plaque (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (r : Fin D.graph.ribbons)
    (c' : Fin D.graph.coupons) (s : ℝ) (q : ℝ × ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : newStrand D Φ y Q ψ w r s = D.plaque c' q) :
    ∃ e top, (r, e) ∈ D.graph.legs c' top ∧ s = level e ∧ q.2 = level top := by
  rcases mem_window_or w r hs with ⟨p, rfl, u, hu, rfl⟩ | hr
  · rw [hD.newStrand_window hP hQ p hu] at h
    obtain rfl : c' = c := by
      by_contra hc
      exact hD.other c' hc q hq (h ▸ mem_image_of_mem Φ (hD.point_mem_column hy hQ p hu))
    rw [hD.plaque q hq] at h
    obtain ⟨rfl, hq2⟩ := hD.eq_of_window_eq_plaque hΦ hy hQ hu hq h
    exact ⟨(legAt p).2, p.1, legAt_mem p, before_zero _, hq2⟩
  · rw [(hD.agreesOff hP hQ r s hs hr).1.self_of_nhds] at h
    exact D.strand_plaque r c' s q hs hq h

/-- The new curves are attached as the old ones. -/
theorem IsShown.new_attached (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (c' : Fin D.graph.coupons)
    (top : Bool) : ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (newStrand D Φ y Q ψ w b.1) (newFraming D Φ y Q ψ w b.1)
        (D.plaque c') b.2 top x) (D.graph.legs c' top) xs := by
  by_cases hc : c' = c
  · subst hc
    refine ⟨(List.finRange (D.graph.legs c' top).length).map fun j => 2 * y ⟨top, j⟩ - 1 / 2,
      ?_, ?_, ?_⟩
    · refine List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ?_)
      refine (List.sortedLT_iff_pairwise.1 (List.sortedLT_finRange _)).imp fun {j j'} h => ?_
      linarith [hy.gap top j j' h, hy.pos]
    · intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      have h := hy.room ⟨top, j⟩
      have := hy.pos
      exact ⟨by linarith, by linarith⟩
    conv => arg 2; rw [← List.map_get_finRange (D.graph.legs c' top)]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j _
    set p : Place D.graph c' := ⟨top, j⟩
    have hx : (2 * y p - 1 / 2, level top) ∈ unitSquare := by
      have h := hy.room p
      have := hy.pos
      refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
      cases top <;> simp [level]
    have hu : (0 : ℝ) ∈ Icc 0 (w p) := left_mem_Icc.2 (hD.window p).1.le
    obtain ⟨h1, h2, h3⟩ := hQ.base p
    have hpt : profilePoint y Q p (baseHeight top) = upright (2 * y p - 1 / 2, level top) := by
      rw [upright_baseHeight]
      simp [profilePoint, show baseHeight top = baseHeight p.1 from rfl, h1, h2]
      ring
    have hl := hD.newStrand_window hP hQ p hu
    have hd := hD.deriv_newStrand hΦ hP hQ p hu
    rw [before_zero, hD.param_zero] at hl hd
    obtain ⟨β, hβ, κ, hν⟩ := hD.newFraming_window hΦ hP hQ p hu
    rw [before_zero, hD.param_zero] at hν
    change newStrand D Φ y Q ψ w (legAt p).1 (level (legAt p).2) =
      Φ (profilePoint y Q p (baseHeight top)) at hl
    rw [hpt] at hl
    have hpos := hD.param_away p 0 hu
    change IsLegAt (newStrand D Φ y Q ψ w (legAt p).1) (newFraming D Φ y Q ψ w (legAt p).1)
      (D.plaque c') (legAt p).2 top (2 * y p - 1 / 2)
    refine ⟨by rw [hD.plaque _ hx]; exact hl, ⟨2 * deriv (ψ p) 0 *
      deriv (fun z => (Q p z).2.1) (baseHeight top), 2 * (outward top * deriv (ψ p) 0),
      by positivity, ?_⟩, ?_⟩
    · rw [hd, hD.fderiv_plaque hΦ hx, hD.fderiv_plaque hΦ hx, smul_smul, ← mul_assoc,
        neg_mul_neg, outward_mul_self, one_mul]
      change deriv (ψ p) 0 • fderiv ℝ Φ (profilePoint y Q p (baseHeight top))
        (deriv (profilePoint y Q p) (baseHeight top)) = _
      rw [hpt, (hQ.hasDerivAt_point p _).deriv, show baseHeight top = baseHeight p.1 from rfl,
        h3, ← map_smul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> cases top <;> simp [outward, p] <;> ring
    · rw [hν]
      change 0 < det3 _ _ (β • fderiv ℝ Φ (profilePoint y Q p (baseHeight top))
        (profileFront Q p (baseHeight top)) + κ • fderiv ℝ Φ
        (profilePoint y Q p (baseHeight top)) (deriv (profilePoint y Q p) (baseHeight top)))
      rw [hpt, hD.fderiv_plaque hΦ hx, hD.fderiv_plaque hΦ hx, ← map_smul, ← map_smul, ← map_add,
        det3_map]
      refine mul_pos (hΦ.det_pos _ (hΦ.column_subset ?_)) ?_
      · have := hD.point_mem_column hy hQ p hu
        rw [hD.param_zero] at this
        change profilePoint y Q p (baseHeight top) ∈ column at this
        rwa [hpt] at this
      · rw [(hQ.hasDerivAt_point p _).deriv, show baseHeight top = baseHeight p.1 from rfl, h3]
        simp [profileFront, det3]
        positivity
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c' top
    refine ⟨xs, h1, h2, ?_⟩
    refine List.Forall₂.imp ?_ ((List.forall₂_and_left _ _).2 ⟨fun b hb => hb, h3⟩)
    rintro b x ⟨hb, hl⟩
    obtain ⟨e1, e2⟩ := hD.agreesOff hP hQ b.1 (level b.2)
      (by cases b.2 <;> simp [level]) fun p hr => hD.leg_off hb hc p hr
    unfold IsLegAt at hl ⊢
    rw [e1.self_of_nhds, e1.deriv_eq, e2.self_of_nhds]
    exact hl

/-- The new curves stay in the open cube. -/
theorem IsShown.new_mem_openCube (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (r : Fin D.graph.ribbons)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e) :
    newStrand D Φ y Q ψ w r s ∈ openCube := by
  rcases mem_window_or w r hs with ⟨p, rfl, u, hu, rfl⟩ | hr
  · rw [hD.newStrand_window hP hQ p hu]
    exact hΦ.mem_openCube _ (hD.point_mem_column hy hQ p hu)
  · rw [(hD.agreesOff hP hQ r s hs hr).1.self_of_nhds]
    exact D.strand_mem_openCube r s hs h

/-- **The legs put on another profile**: a diagram on the coloured graph of `D` with its
squares, shown by the column along the new profile, which agrees with `D` outside the windows. -/
@[reducible] def IsShown.reshaped (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U) (hy : IsSpread y δ)
    (hP : IsProfile δ P) (hQ : IsProfile δ Q) : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand := newStrand D Φ y Q ψ w
  framing := newFraming D Φ y Q ψ w
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, ((hD.agreesOff hP hQ b.1 _ (by cases b.2 <;> simp [level])
      (hD.free_end_off hb)).1.self_of_nhds).trans e⟩
  plaque_upward := D.plaque_upward
  strand_contDiff := hD.contDiff_patched
    (fun p => hΦ.smooth.comp ((hQ.contDiff_point p).comp (hD.param_smooth p))) D.strand_contDiff
    fun p => hD.join_strand hP hQ p
  framing_contDiff := hD.contDiff_patched
    (fun p =>
      ((contDiff_coreWeight.comp (hD.param_smooth p)).smul
        (((hΦ.smooth.fderiv_right (m := ∞) le_rfl).comp
          ((hQ.contDiff_point p).comp (hD.param_smooth p))).clm_apply
            ((hQ.contDiff_front p).comp (hD.param_smooth p)))).add
      ((contDiff_const.sub (contDiff_coreWeight.comp (hD.param_smooth p))).smul
        ((D.framing_contDiff _).comp ((contDiff_fromEnd _).comp contDiff_neg))))
    D.framing_contDiff fun p => hD.join_framing p
  framing_independent r _ hs := hD.new_independent hΦ hy hP hQ r hs
  plaque_contDiff := D.plaque_contDiff
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr := by
    have hno : ∀ p : Place D.graph c, (legAt p).1 ≠ r := fun p hp =>
      D.graph.annular_not_leg r (legAt p).2 c p.1 hr (by rw [← hp]; exact legAt_mem p)
    have e : ∀ g f, patched D w g f r = f r := fun g f =>
      funext fun s => patched_of_forall_le g f fun p hp => absurd hp (hno p)
    rw [newStrand, newFraming, e, e]
    exact D.annular_periodic r hr
  strand_injective := hD.new_injective hΦ hy hP hQ
  plaque_injective := D.plaque_injective
  strand_plaque := hD.new_plaque hΦ hy hP hQ
  legs_attached := hD.new_attached hΦ hy hP hQ
  strand_mem_openCube := hD.new_mem_openCube hΦ hy hP hQ
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, hv⟩ := D.free_end b hb
    obtain ⟨e1, e2⟩ := hD.agreesOff hP hQ b.1 _ (by cases b.2 <;> simp [level])
      (hD.free_end_off hb)
    exact ⟨top, a, ha, h1, h2, hv.congr (e1.and e2)⟩

/-- The column shows the new diagram along the new profile. -/
theorem IsShown.isShown_reshaped (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) :
    IsShown (hD.reshaped hΦ hy hP hQ) c Φ y Q ψ w where
  plaque := hD.plaque
  other := hD.other
  window := hD.window
  param_smooth := hD.param_smooth
  param_zero := hD.param_zero
  param_exit := hD.param_exit
  param_away := hD.param_away
  strand_eq p _ hu := hD.newStrand_window hP hQ p hu
  framing_eq p u hu := by
    obtain ⟨β, hβ, κ, hν⟩ := hD.newFraming_window hΦ hP hQ p hu
    refine ⟨β, hβ, κ / (-outward (legAt p).2 * deriv (ψ p) u), hν.trans ?_⟩
    show _ = β • _ + _ • deriv (newStrand D Φ y Q ψ w (legAt p).1) _
    erw [hD.deriv_newStrand hΦ hP hQ p hu]
    rw [smul_smul, div_mul_cancel₀]
    exact mul_ne_zero (by cases (legAt p).2 <;> simp [outward])
      (right_ne_zero_of_mul (hD.param_away p u hu).ne')
  clean r s hs hm := by
    rcases mem_window_or w r hs with h | h
    · exact h
    · exact absurd ((hD.agreesOff hP hQ r s hs h).1.self_of_nhds ▸ hm) (hD.notMem_column hs h)

/-- Outside the short column the ribbons of the two diagrams are the same. -/
theorem IsShown.figure_off (hD : IsShown D c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) (hz : z.1 ∉ Φ '' columnSlab) :
    z ∈ (hD.reshaped hΦ hy hP hQ).figure.1 ↔ z ∈ D.figure.1 := by
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, newStrand D Φ y Q ψ w r s ∉ Φ '' columnSlab →
      jetSet (newStrand D Φ y Q ψ w r) (newFraming D Φ y Q ψ w r) (outward (D.graph.dir r))
          (D.colouring.ribbon r) s =
        jetSet (D.strand r) (D.framing r) (outward (D.graph.dir r)) (D.colouring.ribbon r) s ∧
      D.strand r s ∉ Φ '' columnSlab := by
    intro r s hs hoff
    rcases mem_window_or w r hs with ⟨p, rfl, u, hu, rfl⟩ | h
    · rw [hD.newStrand_window hP hQ p hu] at hoff
      have hfar : 3 / 2 ≤ |ψ p u - 1 / 2| := by
        by_contra hlt
        have := abs_lt.1 (not_le.1 hlt)
        exact hoff (mem_image_of_mem Φ
          ⟨(hD.point_mem_column hy hQ p hu).1, ⟨by simp [profilePoint]; linarith,
            by simp [profilePoint]; linarith⟩⟩)
      have hQ0 := hQ.eq_zero p _ (show (2 / 5 : ℝ) ≤ |ψ p u - 1 / 2| by linarith)
      have hP0 := hP.eq_zero p _ (show (2 / 5 : ℝ) ≤ |ψ p u - 1 / 2| by linarith)
      have hpt : profilePoint y Q p (ψ p u) = profilePoint y P p (ψ p u) := by
        simp [profilePoint, hQ0, hP0]
      refine ⟨?_, by rw [hD.strand_eq p u hu, ← hpt]; exact hoff⟩
      refine ((hD.isShown_reshaped hΦ hy hP hQ).jetSet_window hΦ hQ p hu).trans
        (Eq.trans ?_ (hD.jetSet_window hΦ hP p hu).symm)
      have hev : profilePoint y Q p =ᶠ[𝓝 (ψ p u)] profilePoint y P p := by
        filter_upwards [continuousAt_const.eventually_lt
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (show (1 / 2 : ℝ) < |id (ψ p u) - 1 / 2| by simp only [id_eq]; linarith)] with t ht
        simp only [Pi.sub_apply, id_eq] at ht
        simp [profilePoint, hP.eq_zero p t (by linarith), hQ.eq_zero p t (by linarith)]
      refine congrArg _ ?_
      unfold placeJets jetSet
      erw [hev.deriv_eq, hpt, show profileFront Q p (ψ p u) = profileFront P p (ψ p u) by
        simp [profileFront, hQ0, hP0]]
    · obtain ⟨e1, e2⟩ := hD.agreesOff hP hQ r s hs h
      refine ⟨?_, fun hm => hD.notMem_column hs h (image_mono columnSlab_subset_column hm)⟩
      unfold jetSet
      rw [e1.self_of_nhds, e1.deriv_eq, e2.self_of_nhds]
  constructor
  · intro h
    obtain ⟨r, s, hs, hz'⟩ := (Diagram.mem_figure_fst_iff _).1 h
    have hz₁ : z.1 = newStrand D Φ y Q ψ w r s := by
      obtain ⟨a, -, b, -, k, rfl⟩ := hz'
      rfl
    exact D.mem_figure_fst_iff.2 ⟨r, s, hs, (key r s hs (hz₁ ▸ hz)).1 ▸ hz'⟩
  · intro h
    obtain ⟨r, s, hs, hz'⟩ := D.mem_figure_fst_iff.1 h
    have hz₁ : z.1 = D.strand r s := by
      obtain ⟨a, -, b, -, k, rfl⟩ := hz'
      rfl
    have hoff : newStrand D Φ y Q ψ w r s ∉ Φ '' columnSlab := by
      rcases mem_window_or w r hs with ⟨p, rfl, u, hu, rfl⟩ | hr
      · rw [hD.newStrand_window hP hQ p hu]
        have e := hz₁.trans (hD.strand_eq p u hu)
        have hP0 : (2 / 5 : ℝ) ≤ |ψ p u - 1 / 2| := by
          by_contra hlt
          have := abs_lt.1 (not_le.1 hlt)
          exact hz (e ▸ mem_image_of_mem Φ
            ⟨(hD.point_mem_column hy hP p hu).1, ⟨by simp [profilePoint]; linarith,
              by simp [profilePoint]; linarith⟩⟩)
        have hpt : profilePoint y Q p (ψ p u) = profilePoint y P p (ψ p u) := by
          simp [profilePoint, hQ.eq_zero p _ hP0, hP.eq_zero p _ hP0]
        rw [hpt, ← e]
        exact hz
      · rw [(hD.agreesOff hP hQ r s hs hr).1.self_of_nhds, ← hz₁]
        exact hz
    exact (Diagram.mem_figure_fst_iff _).2 ⟨r, s, hs, (key r s hs hoff).1.symm ▸ hz'⟩

end FieldTheoryResults.Orbifold.Germs

end
