/-
Access paths on one side of the simple knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Side
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Access paths to the points of one side

In the coordinates `(A, ζ)` of one side the access to a pair `c` over the angle `a` runs along the
axis from `(π/p, 0)` to `(a, 0)`, radially to `(a, ζ)` and horizontally to `c`.  When it is off
the knot it gives a path of the complement.  A continuous family of accesses gives homotopic
paths, and a translation by the action changes an access by a power of the core loop.

## Main definitions

* `FarFloer.LensBerge.accessPoint`: the access.
* `FarFloer.LensBerge.Datum.sideClass`: the class in the complement of a path of coordinates.
* `FarFloer.LensBerge.Datum.accessClass`: the class of an access.
* `FarFloer.LensBerge.Datum.coreLoop`: `M` steps along the core as a loop of the complement.

## Main results

* `FarFloer.LensBerge.Datum.accessClass_trans_of_family`: accesses in a continuous family.
* `FarFloer.LensBerge.Datum.accessClass_deck`: accesses of the translates of a pair.
-/

open Set Real unitInterval

noncomputable section

namespace FarFloer.LensBerge

/-- A point of `[0, 1]` made from any real number. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The clamped value lies in `[0, 1]`. -/
theorem clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The clamped value is zero on the negative half line. -/
theorem clampUnit_of_nonpos {x : ℝ} (h : x ≤ 0) : clampUnit x = 0 := by
  simp [clampUnit, min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- The clamped value is one from `1` on. -/
theorem clampUnit_of_one_le {x : ℝ} (h : 1 ≤ x) : clampUnit x = 1 := by
  simp [clampUnit, min_eq_left h]

/-- Clamping is continuous. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The access to `c` over the angle `a` from the point at angle `A₀` of the axis. -/
def accessPoint (A₀ a : ℝ) (c : ℝ × ℂ) (u : ℝ) : ℝ × ℂ :=
  (A₀ + clampUnit (u + 1) * (a - A₀) + clampUnit (u - 1) * (c.1 - a), (clampUnit u : ℂ) * c.2)

/-- The access starts on the axis. -/
theorem accessPoint_neg_one (A₀ a : ℝ) (c : ℝ × ℂ) : accessPoint A₀ a c (-1) = (A₀, 0) := by
  simp [accessPoint, clampUnit_of_nonpos (le_refl (0 : ℝ)),
    clampUnit_of_nonpos (show (-1 : ℝ) - 1 ≤ 0 by norm_num),
    clampUnit_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

/-- The access ends at its pair. -/
theorem accessPoint_two (A₀ a : ℝ) (c : ℝ × ℂ) : accessPoint A₀ a c 2 = c := by
  simp [accessPoint, clampUnit_of_one_le (show (1 : ℝ) ≤ 2 + 1 by norm_num),
    clampUnit_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num),
    clampUnit_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]

/-- A point of an access is on the axis, on the radius or on the horizontal segment. -/
theorem accessPoint_cases (A₀ a : ℝ) (c : ℝ × ℂ) (u : ℝ) :
    (∃ A, accessPoint A₀ a c u = (A, 0)) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, accessPoint A₀ a c u = (a, (s : ℂ) * c.2)) ∨
      ∃ A ∈ uIcc a c.1, accessPoint A₀ a c u = (A, c.2) := by
  rcases le_total u 0 with h | h
  · exact Or.inl ⟨_, by simp [accessPoint, clampUnit_of_nonpos h]; rfl⟩
  rcases le_total u 1 with h' | h'
  · refine Or.inr (Or.inl ⟨clampUnit u, clampUnit_mem u, ?_⟩)
    simp [accessPoint, clampUnit_of_nonpos (show u - 1 ≤ 0 by linarith),
      clampUnit_of_one_le (show (1 : ℝ) ≤ u + 1 by linarith)]
  · refine Or.inr (Or.inr ⟨a + clampUnit (u - 1) * (c.1 - a), ?_, ?_⟩)
    · obtain ⟨h0, h1⟩ := clampUnit_mem (u - 1)
      rw [← segment_eq_uIcc]
      exact ⟨1 - clampUnit (u - 1), clampUnit (u - 1), by linarith, h0, by ring,
        by simp [smul_eq_mul]; ring⟩
    · simp [accessPoint, clampUnit_of_one_le h',
        clampUnit_of_one_le (show (1 : ℝ) ≤ u + 1 by linarith)]

/-- The access depends continuously on everything. -/
theorem continuous_accessPoint {Z : Type*} [TopologicalSpace Z] {A₀ a : Z → ℝ} {c : Z → ℝ × ℂ}
    {u : Z → ℝ} (hA : Continuous A₀) (ha : Continuous a) (hc : Continuous c) (hu : Continuous u) :
    Continuous fun z => accessPoint (A₀ z) (a z) (c z) (u z) := by
  have h := continuous_clampUnit
  refine Continuous.prodMk ?_ ?_ <;> fun_prop

namespace Datum

variable {L : Type} [TopologicalSpace L] (d : Datum) (f : S3 → L)

/-- The complement of the knot. -/
abbrev Exterior : Type := ↥(d.knotSet f)ᶜ

variable {d f} (hf : IsQuotientProjection d.p d.q f)
include hf

/-- The axis is off the knot. -/
theorem axis_notMem (A : ℝ) : (A, (0 : ℂ)) ∉ d.sideKnot f := by
  intro h
  obtain ⟨M, hM, θ, hθ, hζ⟩ := d.eq_lattice_of_mem_knotSet hf h (by simp)
  apply d.zero_notMem hf
  have he : f (sidePoint ((0 : ℝ), (0 : ℂ))) = f (sidePoint (A, (0 : ℂ))) :=
    (hf.side_eq_iff d.p_pos).2 ⟨M, by simpa using hM, by simp⟩
  simpa [sideKnot, he] using h

/-- The base point: the point of the core at the angle `π/p`. -/
def base : d.Exterior f := ⟨f (sidePoint (π / d.p, 0)), d.axis_notMem hf _⟩

/-- The class in the complement of a continuous path of pairs off the knot. -/
def sideClass (γ : C(I, ℝ × ℂ)) (hγ : ∀ t, γ t ∉ d.sideKnot f) {x y : d.Exterior f}
    (hx : (x : L) = f (sidePoint (γ 0))) (hy : (y : L) = f (sidePoint (γ 1))) :
    Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk
    { toFun := fun t => ⟨f (sidePoint (γ t)), hγ t⟩
      continuous_toFun :=
        ((hf.continuous.comp continuous_sidePoint).comp γ.continuous).subtype_mk _
      source' := Subtype.ext hx.symm
      target' := Subtype.ext hy.symm }

/-- Paths of pairs over the same path of the complement have the same class. -/
theorem sideClass_congr {γ γ' : C(I, ℝ × ℂ)} {hγ : ∀ t, γ t ∉ d.sideKnot f}
    {hγ' : ∀ t, γ' t ∉ d.sideKnot f} {x y : d.Exterior f}
    {hx : (x : L) = f (sidePoint (γ 0))} {hy : (y : L) = f (sidePoint (γ 1))}
    {hx' : (x : L) = f (sidePoint (γ' 0))} {hy' : (y : L) = f (sidePoint (γ' 1))}
    (h : ∀ t, f (sidePoint (γ t)) = f (sidePoint (γ' t))) :
    d.sideClass hf γ hγ hx hy = d.sideClass hf γ' hγ' hx' hy' :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (h t)))

/-- A constant path of pairs has the trivial class. -/
theorem sideClass_const {γ : C(I, ℝ × ℂ)} {hγ : ∀ t, γ t ∉ d.sideKnot f} {x : d.Exterior f}
    {hx : (x : L) = f (sidePoint (γ 0))} {hy : (x : L) = f (sidePoint (γ 1))}
    (h : ∀ t, f (sidePoint (γ t)) = x) :
    d.sideClass hf γ hγ hx hy = Path.Homotopic.Quotient.refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (h t)))

/-- A square of pairs off the knot commutes. -/
theorem sideClass_square (F : C(I × I, ℝ × ℂ)) (hF : ∀ z, F z ∉ d.sideKnot f)
    {x₀₀ x₁₀ x₀₁ x₁₁ : d.Exterior f}
    (h₀₀ : (x₀₀ : L) = f (sidePoint (F (0, 0)))) (h₁₀ : (x₁₀ : L) = f (sidePoint (F (1, 0))))
    (h₀₁ : (x₀₁ : L) = f (sidePoint (F (0, 1)))) (h₁₁ : (x₁₁ : L) = f (sidePoint (F (1, 1)))) :
    (d.sideClass hf (F.comp ((ContinuousMap.const I 0).prodMk (ContinuousMap.id I)))
        (fun _ => hF _) h₀₀ h₀₁).trans
        (d.sideClass hf (F.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I 1)))
          (fun _ => hF _) h₀₁ h₁₁) =
      (d.sideClass hf (F.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I 0)))
        (fun _ => hF _) h₀₀ h₁₀).trans
        (d.sideClass hf (F.comp ((ContinuousMap.const I 1).prodMk (ContinuousMap.id I)))
          (fun _ => hF _) h₁₀ h₁₁) := by
  let G : C(I × I, d.Exterior f) := ⟨fun z => ⟨f (sidePoint (F z)), hF z⟩,
    ((hf.continuous.comp continuous_sidePoint).comp F.continuous).subtype_mk _⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) :=
    { toFun := fun t => (0, t), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let top : Path ((0 : I), (1 : I)) (1, 1) :=
    { toFun := fun t => (t, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let bottom : Path ((0 : I), (0 : I)) (1, 0) :=
    { toFun := fun t => (t, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let right : Path ((1 : I), (0 : I)) (1, 1) :=
    { toFun := fun t => (1, t), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  have : ContractibleSpace (I × I) := by
    have hc : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    infer_instance
  have h := (SimplyConnectedSpace.paths_homotopic (left.trans top) (bottom.trans right)).map G
  rw [Path.map_trans, Path.map_trans] at h
  obtain rfl : x₀₀ = G (0, 0) := Subtype.ext h₀₀
  obtain rfl : x₁₀ = G (1, 0) := Subtype.ext h₁₀
  obtain rfl : x₀₁ = G (0, 1) := Subtype.ext h₀₁
  obtain rfl : x₁₁ = G (1, 1) := Subtype.ext h₁₁
  exact (Path.Homotopic.Quotient.mk_trans _ _).symm.trans
    ((Path.Homotopic.Quotient.eq.2 h).trans (Path.Homotopic.Quotient.mk_trans _ _))

omit hf in
/-- An access lies off the knot. -/
def IsAccess (d : Datum) (f : S3 → L) (a : ℝ) (c : ℝ × ℂ) : Prop :=
  ∀ u, accessPoint (π / d.p) a c u ∉ d.sideKnot f

omit hf in
/-- The path of an access. -/
def accessMap (A₀ a : ℝ) (c : ℝ × ℂ) : C(I, ℝ × ℂ) :=
  ⟨fun t => accessPoint A₀ a c (3 * t - 1), continuous_accessPoint continuous_const
    continuous_const continuous_const (by fun_prop)⟩

omit hf [TopologicalSpace L] in
/-- An access ends at its pair. -/
theorem accessMap_one (A₀ a : ℝ) (c : ℝ × ℂ) : accessMap A₀ a c 1 = c := by
  simp only [accessMap, ContinuousMap.coe_mk, Icc.coe_one]
  norm_num [accessPoint_two]

omit hf [TopologicalSpace L] in
/-- An access starts at its point of the axis. -/
theorem accessMap_zero (A₀ a : ℝ) (c : ℝ × ℂ) : accessMap A₀ a c 0 = (A₀, 0) := by
  simp only [accessMap, ContinuousMap.coe_mk, Icc.coe_zero]
  norm_num [accessPoint_neg_one]

/-- An access is off the knot when its radius and its horizontal segment are. -/
theorem isAccess_of (a : ℝ) (c : ℝ × ℂ)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, (a, (s : ℂ) * c.2) ∉ d.sideKnot f)
    (h₂ : ∀ A ∈ uIcc a c.1, (A, c.2) ∉ d.sideKnot f) : d.IsAccess f a c := by
  intro u
  rcases accessPoint_cases (π / d.p) a c u with ⟨A, h⟩ | ⟨s, hs, h⟩ | ⟨A, hA, h⟩ <;> rw [h]
  · exact d.axis_notMem hf A
  · exact h₁ s hs
  · exact h₂ A hA

/-- The class of an access. -/
def accessClass {a : ℝ} {c : ℝ × ℂ} (h : d.IsAccess f a c) {y : d.Exterior f}
    (hy : (y : L) = f (sidePoint c)) : Path.Homotopic.Quotient (d.base hf) y :=
  d.sideClass hf (accessMap (π / d.p) a c) (fun _ => h _)
    (by rw [accessMap_zero]; rfl) (by rw [accessMap_one]; exact hy)

/-- Accesses in a continuous family differ by the class of the path of their ends. -/
theorem accessClass_trans_of_family (a : C(I, ℝ)) (c : C(I, ℝ × ℂ))
    (h : ∀ t, d.IsAccess f (a t) (c t)) (hc : ∀ t, c t ∉ d.sideKnot f) {y y' : d.Exterior f}
    (hy : (y : L) = f (sidePoint (c 0))) (hy' : (y' : L) = f (sidePoint (c 1))) :
    (d.accessClass hf (h 0) hy).trans (d.sideClass hf c hc hy hy') =
      d.accessClass hf (h 1) hy' := by
  let F : C(I × I, ℝ × ℂ) :=
    ⟨fun z => accessPoint (π / d.p) (a z.1) (c z.1) (3 * z.2 - 1),
      continuous_accessPoint continuous_const (a.continuous.comp continuous_fst)
        (c.continuous.comp continuous_fst) (by fun_prop)⟩
  have e0 : ∀ t, F (t, 0) = (π / d.p, 0) := fun t => accessMap_zero _ (a t) (c t)
  have e1 : ∀ t, F (t, 1) = c t := fun t => accessMap_one _ (a t) (c t)
  have hb : ((d.base hf : d.Exterior f) : L) = f (sidePoint (π / d.p, 0)) := rfl
  have hs := d.sideClass_square hf F (fun z => h z.1 _) (x₀₀ := d.base hf) (x₁₀ := d.base hf)
    (x₀₁ := y) (x₁₁ := y') (by rw [e0]; exact hb) (by rw [e0]; exact hb) (by rw [e1]; exact hy)
    (by rw [e1]; exact hy')
  replace hs := hs.trans ((congrArg (fun q => Path.Homotopic.Quotient.trans q _)
    (d.sideClass_const hf fun t => by simp [e0]; rfl)).trans
    (Path.Homotopic.Quotient.refl_trans _))
  rw [accessClass, accessClass]
  refine Eq.trans ?_ hs
  congr 1
  exact d.sideClass_congr hf fun t => by simp [e1]

/-- `M` steps along the core as a loop of the complement. -/
def coreLoop (M : ℤ) : Path.Homotopic.Quotient (d.base hf) (d.base hf) :=
  d.sideClass hf ⟨fun t => (π / d.p + t * (2 * π * M / d.p), 0), by fun_prop⟩
    (fun _ => d.axis_notMem hf _) (by simp [base])
    ((hf.side_eq_iff d.p_pos).2 ⟨M, by simp, by simp⟩)

/-- An access of a translate is a core loop followed by an access. -/
theorem accessClass_deck {a : ℝ} {c c' : ℝ × ℂ} (M : ℤ) (hc₁ : c'.1 = c.1 + 2 * π * M / d.p)
    (hc₂ : c'.2 = deck d.p d.q M * c.2) (h : d.IsAccess f a c)
    (h' : d.IsAccess f (a + 2 * π * M / d.p) c') {y : d.Exterior f}
    (hy : (y : L) = f (sidePoint c)) (hy' : (y : L) = f (sidePoint c')) :
    (d.coreLoop hf M).trans (d.accessClass hf h hy) = d.accessClass hf h' hy' := by
  set δ : ℝ := 2 * π * M / d.p
  let F : C(I × I, ℝ × ℂ) :=
    ⟨fun z => accessPoint (π / d.p + z.1 * δ) (a + δ) c' (3 * z.2 - 1),
      continuous_accessPoint (by fun_prop) continuous_const continuous_const (by fun_prop)⟩
  have heq : ∀ z : ℝ × ℂ, f (sidePoint z) = f (sidePoint (z.1 + δ, deck d.p d.q M * z.2)) :=
    fun z => (hf.side_eq_iff d.p_pos).2 ⟨M, rfl, rfl⟩
  have hfree : ∀ z, F z ∉ d.sideKnot f := by
    intro z
    rcases le_total (3 * (z.2 : ℝ) - 1) 0 with hu | hu
    · have : F z = ((F z).1, 0) := by
        refine Prod.ext rfl ?_
        simp [F, accessPoint, clampUnit_of_nonpos hu]
      rw [this]
      exact d.axis_notMem hf _
    · have : F z = accessPoint (π / d.p) (a + δ) c' (3 * z.2 - 1) := by
        simp only [F, ContinuousMap.coe_mk, accessPoint,
          clampUnit_of_one_le (show (1 : ℝ) ≤ (3 * (z.2 : ℝ) - 1) + 1 by linarith)]
        exact Prod.ext (by simp only [one_mul]; ring) rfl
      rw [this]
      exact h' _
  have e0 : ∀ t : I, F (t, 0) = (π / d.p + t * δ, 0) := fun t => accessMap_zero _ (a + δ) c'
  have e1 : ∀ t : I, F (t, 1) = c' := fun t => accessMap_one _ (a + δ) c'
  have hb : ((d.base hf : d.Exterior f) : L) = f (sidePoint (π / d.p, 0)) := rfl
  have hs := d.sideClass_square hf F hfree (x₀₀ := d.base hf) (x₁₀ := d.base hf)
    (x₀₁ := y) (x₁₁ := y) (by simpa [e0] using hb)
    (by rw [e0]; simpa [hb] using heq (π / d.p, 0)) (by rw [e1]; exact hy') (by rw [e1]; exact hy')
  replace hs := ((congrArg (Path.Homotopic.Quotient.trans _)
    (d.sideClass_const hf fun t => by simp [e1, hy'])).trans
    (Path.Homotopic.Quotient.trans_refl _)).symm.trans hs
  rw [coreLoop, accessClass, accessClass]
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · congr 1
    · exact d.sideClass_congr hf fun t => by simp [e0, δ]
    · refine d.sideClass_congr hf fun t => ?_
      rw [heq]
      congr 2
      simp only [F, accessMap, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
        ContinuousMap.const_apply, ContinuousMap.id_apply, ContinuousMap.coe_mk, accessPoint,
        hc₁, hc₂, Icc.coe_one, one_mul]
      exact Prod.ext (by simp only [δ]; ring) (by ring)
  · exact d.sideClass_congr hf fun t => by simp [F, accessMap, δ]

end Datum

end FarFloer.LensBerge
