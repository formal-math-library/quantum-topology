/-
Lemmas only: disks that avoid some points with one circle in each family.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.AvoidingClasses
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.CircleValues
import Canon.Lemmas.FloerAnalysis.INV.SphereClasses

/-!
# Disks off some points with one circle in each family

With one circle in each family the symmetric product is the surface.  A function on the regions
that vanishes at one of finitely many points is the domain of a class with a disk off all of them
exactly when the value of its boundary in the fundamental group of the surface without them is
one.

## Main results

* `FarFloer.Based.OneCircle.exists_avoiding_of_boundaryValue`: the class of a trivial boundary.
* `FarFloer.Based.OneCircle.exists_boundary_of_avoiding`: the boundary of an avoiding class.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Based.OneCircle

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ConnectedSpace S] {a b : Fin 1 → Circle → S} {x y : SymmetricProductSpace S 1} {o : S}
  {P : Finset S}

/-- Angles from `x` to `y` on `a` and back on `b` across which `f` jumps by their passages. -/
structure IsBoundary (a b : Fin 1 → Circle → S) (x y : SymmetricProductSpace S 1) (f : S → ℤ)
    (s t s' t' : ℝ) : Prop where
  /-- The first angle on `a` is at `x`. -/
  lower_source : SymmetricProductSpace.mk (fun k => a k (Circle.exp s)) = x
  /-- The second angle on `a` is at `y`. -/
  lower_target : SymmetricProductSpace.mk (fun k => a k (Circle.exp t)) = y
  /-- The first angle on `b` is at `y`. -/
  upper_source : SymmetricProductSpace.mk (fun k => b k (Circle.exp s')) = y
  /-- The second angle on `b` is at `x`. -/
  upper_target : SymmetricProductSpace.mk (fun k => b k (Circle.exp t')) = x
  /-- The jumps across `a`. -/
  lower_jump : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
    HasJump f (a k) θ (crossCount θ s t)
  /-- The jumps across `b`. -/
  upper_jump : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
    HasJump f (b k) θ (crossCount θ s' t')

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ConnectedSpace S] in
/-- Points of one entry with one image are equal. -/
theorem apply_zero_eq_of_mk_eq {p q : Fin 1 → S}
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) : p 0 = q 0 := by
  obtain ⟨e, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  exact congrArg p (Subsingleton.elim _ _)

/-- The point of a tuple of one entry. -/
def toPoint (z : SymmetricProductSpace S 1) : S :=
  (SymmetricProductSpace.mk_surjective z).choose 0

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ConnectedSpace S] in
/-- The point of the image of a tuple. -/
theorem toPoint_mk (p : Fin 1 → S) : toPoint (SymmetricProductSpace.mk p) = p 0 :=
  apply_zero_eq_of_mk_eq (SymmetricProductSpace.mk_surjective _).choose_spec

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ConnectedSpace S] in
/-- The point depends continuously on the tuple. -/
theorem continuous_toPoint : Continuous (toPoint (S := S)) :=
  SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2
    ((continuous_apply (0 : Fin 1)).congr fun p => (toPoint_mk p).symm)

/-- A circle that misses the points, in the surface without them. -/
def offPoints (P : Finset S) (c : Circle → S) (h : ∀ z, c z ∉ P) : Circle → ↥((P : Set S)ᶜ) :=
  fun z => ⟨c z, h z⟩

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hP : (P : Set S) ⊆ offCurves (range ∘ a) (range ∘ b))
  [PathConnectedSpace ↥((P : Set S)ᶜ)] (p : ↥((P : Set S)ᶜ))

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ConnectedSpace S]
  [PathConnectedSpace ↥((P : Set S)ᶜ)] in
include hP in
/-- The two circles miss the points. -/
theorem notMem_of_subset_offCurves : (∀ z, a 0 z ∉ P) ∧ ∀ z, b 0 z ∉ P :=
  ⟨fun z h => (ne_of_mem_offCurves (hP h)).1 0 z rfl,
    fun z h => (ne_of_mem_offCurves (hP h)).2 0 z rfl⟩

omit [RiemannSurface S] [Nonempty S] [ConnectedSpace S] [PathConnectedSpace ↥((P : Set S)ᶜ)] in
include ha in
/-- The lower circle off the points is continuous. -/
theorem continuous_lower :
    Continuous (offPoints P (a 0) (notMem_of_subset_offCurves hP).1) :=
  (ha.continuous 0).subtype_mk _

omit [RiemannSurface S] [Nonempty S] [ConnectedSpace S] [PathConnectedSpace ↥((P : Set S)ᶜ)] in
include hb in
/-- The upper circle off the points is continuous. -/
theorem continuous_upper :
    Continuous (offPoints P (b 0) (notMem_of_subset_offCurves hP).2) :=
  (hb.continuous 0).subtype_mk _

/-- The value of a piece of the lower circle off the points. -/
abbrev lowerValue (s t : ℝ) : FundamentalGroup ↥((P : Set S)ᶜ) p :=
  curveValue p (continuous_lower ha hP) s t

/-- The value of a piece of the upper circle off the points. -/
abbrev upperValue (s t : ℝ) : FundamentalGroup ↥((P : Set S)ᶜ) p :=
  curveValue p (continuous_upper hb hP) s t

variable (hab : Crosses a b) {f : S → ℤ}
  (hf : ∀ q ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 q, f z = f q)

omit [RiemannSurface S] [Nonempty S] [ConnectedSpace S] in
/-- Angles on the two circles whose pieces have inverse values bound a disk off the points. -/
theorem exists_disk_of_boundaryValue {s t s' t' : ℝ}
    (hx : SymmetricProductSpace.mk (fun k => a k (Circle.exp s)) = x)
    (hy : SymmetricProductSpace.mk (fun k => a k (Circle.exp t)) = y)
    (hy' : SymmetricProductSpace.mk (fun k => b k (Circle.exp s')) = y)
    (hx' : SymmetricProductSpace.mk (fun k => b k (Circle.exp t')) = x)
    (hv : lowerValue ha hP p s t * upperValue hb hP p s' t' = 1) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S 1),
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u ∧
      (∀ q, ∀ o ∈ P, o ∉ SymmetricProductSpace.points (u q)) ∧
      IsBoundaryLift a u (-(π / 2)) (π / 2) (fun _ τ => s + (τ / π + 1 / 2) * (t - s)) ∧
      IsBoundaryLift b u (π / 2) (3 * π / 2)
        (fun _ τ => s' + (τ / π - 1 / 2) * (t' - s')) := by
  obtain ⟨hao, hbo⟩ := notMem_of_subset_offCurves hP
  set γ := curvePath (offPoints P (a 0) hao) (continuous_lower ha hP) s t
  have hst : offPoints P (a 0) hao (Circle.exp s) = offPoints P (b 0) hbo (Circle.exp t') :=
    Subtype.ext (apply_zero_eq_of_mk_eq (hx.trans hx'.symm))
  have hts : offPoints P (a 0) hao (Circle.exp t) = offPoints P (b 0) hbo (Circle.exp s') :=
    Subtype.ext (apply_zero_eq_of_mk_eq (hy.trans hy'.symm))
  set δ := (curvePath (offPoints P (b 0) hbo) (continuous_upper hb hP) s' t').symm.cast hst hts
  have hQ : pathValue p δ = (upperValue hb hP p s' t')⁻¹ :=
    (pathValue_congr p δ (curvePath (offPoints P (b 0) hbo) (continuous_upper hb hP) s' t').symm
      fun r => by simp [δ]).trans (pathValue_symm p _)
  obtain ⟨H⟩ := (pathValue_injective p (γ := γ) (δ := δ)
    ((eq_inv_of_mul_eq_one_left hv).trans hQ.symm)).symm
  let i : C(↥((P : Set S)ᶜ), SymmetricProductSpace S 1) :=
    ⟨fun z => SymmetricProductSpace.mk fun _ => (z : S),
      SymmetricProductSpace.mk.continuous.comp (continuous_pi fun _ => continuous_subtype_val)⟩
  have hconst : ∀ q : Fin 1 → S, (fun _ => q 0) = q :=
    fun q => funext fun k => congrArg q (Subsingleton.elim _ _)
  have hfx : x = i (offPoints P (a 0) hao (Circle.exp s)) :=
    hx.symm.trans (congrArg SymmetricProductSpace.mk
      (hconst fun k => a k (Circle.exp s)).symm)
  have hfy : y = i (offPoints P (a 0) hao (Circle.exp t)) :=
    hy.symm.trans (congrArg SymmetricProductSpace.mk
      (hconst fun k => a k (Circle.exp t)).symm)
  subst hfx hfy
  obtain ⟨u, hu, hbd, hrange⟩ := exists_isWhitneyDisk_of_homotopic
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b)) (pa := γ.map i.continuous)
    (pb := δ.map i.continuous)
    (fun r => ⟨fun _ => (γ r : S),
      fun k => ⟨_, congrArg (fun j => a j _) (Subsingleton.elim k 0)⟩, rfl⟩)
    (fun r => ⟨fun _ => (δ r : S),
      fun k => ⟨_, congrArg (fun j => b j _) (Subsingleton.elim k 0)⟩, rfl⟩)
    (H.map i)
  have hu0 : ∀ q, ∀ o ∈ P, o ∉ SymmetricProductSpace.points (u q) := fun q o hoP hq => by
    obtain ⟨e, he⟩ := hrange ⟨q, rfl⟩
    rw [← he, show (H.map i) e = i (H e) from rfl] at hq
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 hq
    exact (H e).2 (hj ▸ hoP)
  have hA : ∀ r : I, u (WhitneyPath.strip (r, 1)) =
      SymmetricProductSpace.mk fun k => a k (Circle.exp (s + r * (t - s))) := fun r => by
    rw [(hbd r).1, Path.map_coe, Function.comp_apply]
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    rw [Subsingleton.elim k 0]
    show a 0 (Circle.exp ((1 - (r : ℝ)) * s + r * t)) = _
    rw [show (1 - (r : ℝ)) * s + r * t = s + r * (t - s) by ring]
  have hB : ∀ r : I, u (WhitneyPath.strip (r, 0)) =
      SymmetricProductSpace.mk fun k => b k (Circle.exp (s' + (1 - r) * (t' - s'))) := fun r => by
    rw [(hbd r).2, Path.map_coe, Function.comp_apply]
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    rw [Subsingleton.elim k 0]
    show b 0 (Circle.exp ((1 - (unitInterval.symm r : ℝ)) * s' + (unitInterval.symm r : ℝ) * t'))
      = _
    rw [unitInterval.coe_symm_eq]
    exact congrArg (b 0) (congrArg Circle.exp (by ring))
  refine ⟨u, hu, hu0, INV.isBoundaryLift_right (s := fun _ => s) (t := fun _ => t) hA, ?_⟩
  exact INV.isBoundaryLift_left (s := fun _ => s') (t := fun _ => t') hB

include hab hf in
/-- **The class of a trivial boundary.** -/
theorem exists_avoiding_of_boundaryValue {s t s' t' : ℝ} (h : IsBoundary a b x y f s t s' t')
    (hv : lowerValue ha hP p s t * upperValue hb hP p s' t' = 1) (hoP : o ∈ P) (hfo : f o = 0) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      HasAvoidingRep (P : Set S) φ ∧ IsDomain (range ∘ a) (range ∘ b) φ f := by
  obtain ⟨u, hu, hu0, hva, hvb⟩ := exists_disk_of_boundaryValue ha hb hP p h.lower_source
    h.lower_target h.upper_source h.upper_target hv
  have h1 : -(π / 2) / π + 1 / 2 = 0 := by field_simp; ring
  have h2 : π / 2 / π + 1 / 2 = 1 := by field_simp; ring
  have h3 : π / 2 / π - 1 / 2 = 0 := by field_simp; ring
  have h4 : 3 * π / 2 / π - 1 / 2 = 1 := by field_simp; ring
  have hdom := isDomain_of_hasJump ha hb hab hu (hP hoP)
    (hasMultiplicity_zero_of_avoids fun q => hu0 q o hoP) hva hvb
    hfo hf (fun k θ h' => by rw [h1, h2]; simpa using h.lower_jump k θ h')
    (fun k θ h' => by rw [h3, h4]; simpa using h.upper_jump k θ h')
  exact ⟨Quot.mk _ ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl, hu0⟩, hdom⟩

omit [ConnectedSpace S] in
include ha hb in
/-- **The boundary of an avoiding class.** -/
theorem exists_boundary_of_avoiding {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    (hφ : HasAvoidingRep (P : Set S) φ) (hf' : IsDomain (range ∘ a) (range ∘ b) φ f) :
    ∃ s t s' t' : ℝ, IsBoundary a b x y f s t s' t' ∧
      lowerValue ha hP p s t * upperValue hb hP p s' t' = 1 := by
  obtain ⟨⟨u, hu⟩, rfl, havoid⟩ := hφ
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  obtain ⟨va, hva⟩ := exists_isBoundaryLift (u := u) ha (t₀ := -(π / 2)) (t₁ := π / 2)
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift (u := u) hb (t₀ := π / 2) (t₁ := 3 * π / 2)
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  have hπ' := ModelDisk.pi_div_two_le_three_pi_div_two
  have hI : diskExtension u Complex.I = y := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hmI : diskExtension u (-Complex.I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  have hconst : ∀ (c : Fin 1 → Circle → S) (v : Fin 1 → ℝ → ℝ) (τ : ℝ),
      (fun k => c k (Circle.exp (v 0 τ))) = fun k => c k (Circle.exp (v k τ)) :=
    fun c v τ => funext fun k => by rw [Subsingleton.elim k 0]
  refine ⟨va 0 (-(π / 2)), va 0 (π / 2), vb 0 (π / 2), vb 0 (3 * π / 2), ⟨?_, ?_, ?_, ?_,
    fun k θ h => ?_, fun k θ h => ?_⟩, ?_⟩
  · rw [hconst, hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, hmI]
  · rw [hconst, hva.2 _ (right_mem_Icc.2 hπ), ModelDisk.exp_pi_div_two_mul_I', hI]
  · rw [hconst, hvb.2 _ (left_mem_Icc.2 hπ'), ModelDisk.exp_pi_div_two_mul_I', hI]
  · rw [hconst, hvb.2 _ (right_mem_Icc.2 hπ'), ModelDisk.exp_three_pi_div_two_mul_I, hmI]
  · obtain rfl := Subsingleton.elim k 0
    exact hasJump_lower ha hb hu hva
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hf' hwa hwb) 0 θ h
  · obtain rfl := Subsingleton.elim k 0
    exact hasJump_upper ha hb hu hvb
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hf' hwa hwb) 0 θ h
  -- the two edges of the square are homotopic off the points
  set g : C(I × I, ↥((P : Set S)ᶜ)) := ⟨fun q => ⟨toPoint (u (WhitneyPath.strip q)), fun e => by
      obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective (u (WhitneyPath.strip q))
      rw [← hr, toPoint_mk] at e
      exact havoid (WhitneyPath.strip q) _ e
        (hr ▸ SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)⟩,
    (continuous_toPoint.comp (u.continuous.comp WhitneyPath.strip.continuous)).subtype_mk _⟩
  have hga : ∀ (t : I), (g (t, 1) : S) = a 0 (Circle.exp (va 0 (π * ((t : ℝ) - 1 / 2)))) :=
    fun t => by
      have h := hva.2 _ (WhitneyPath.angle_mem t)
      rw [← coe_strip_right t, diskExtension, dif_pos (Subtype.coe_prop _),
        Subtype.coe_eta] at h
      show toPoint (u (WhitneyPath.strip (t, 1))) = _
      rw [← h, toPoint_mk]
  have hgb : ∀ (t : I), (g (t, 0) : S) = b 0 (Circle.exp (vb 0 (π * (3 / 2 - (t : ℝ))))) :=
    fun t => by
      have h := hvb.2 (π * (3 / 2 - (t : ℝ)))
        ⟨by nlinarith [t.2.2, Real.pi_pos], by nlinarith [t.2.1, Real.pi_pos]⟩
      rw [← coe_strip_left t, diskExtension, dif_pos (Subtype.coe_prop _),
        Subtype.coe_eta] at h
      show toPoint (u (WhitneyPath.strip (t, 0))) = _
      rw [← h, toPoint_mk]
  have hend : ∀ t : I, t = 0 ∨ t = 1 → ∀ s : I, g (t, s) = g (t, 0) := by
    rintro t (rfl | rfl) s
    · refine Subtype.ext (congrArg toPoint ?_)
      rw [hu.1 _ (WhitneyPath.coe_strip_zero s), hu.1 _ (WhitneyPath.coe_strip_zero 0)]
    · refine Subtype.ext (congrArg toPoint ?_)
      rw [hu.2.1 _ (WhitneyPath.coe_strip_one s), hu.2.1 _ (WhitneyPath.coe_strip_one 0)]
  let right : Path (g (0, 0)) (g (1, 0)) :=
    ⟨⟨fun t => g (t, 1), by fun_prop⟩, hend 0 (Or.inl rfl) 1, hend 1 (Or.inr rfl) 1⟩
  let left : Path (g (0, 0)) (g (1, 0)) := ⟨⟨fun t => g (t, 0), by fun_prop⟩, rfl, rfl⟩
  have hhom : left.Homotopic right :=
    ⟨{ toFun := fun q => g (q.2, q.1)
       continuous_toFun := by fun_prop
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := fun s t ht => hend t ht s }⟩
  have hright := pathValue_eq_curveValue p (continuous_lower ha hP) right
    (fun r => va 0 (π * (r - 1 / 2)))
    ((hva.1 0).comp (by fun_prop) fun r hr =>
      ⟨by nlinarith [hr.1, Real.pi_pos], by nlinarith [hr.2, Real.pi_pos]⟩)
    fun r => Subtype.ext (hga r)
  have hleft := pathValue_eq_curveValue p (continuous_upper hb hP) left
    (fun r => vb 0 (π * (3 / 2 - r)))
    ((hvb.1 0).comp (by fun_prop) fun r hr =>
      ⟨by nlinarith [hr.2, Real.pi_pos], by nlinarith [hr.1, Real.pi_pos]⟩)
    fun r => Subtype.ext (hgb r)
  rw [show π * ((0 : ℝ) - 1 / 2) = -(π / 2) by ring, show π * ((1 : ℝ) - 1 / 2) = π / 2 by ring]
    at hright
  rw [show π * (3 / 2 - (0 : ℝ)) = 3 * π / 2 by ring, show π * (3 / 2 - (1 : ℝ)) = π / 2 by ring,
    curveValue_swap] at hleft
  show lowerValue ha hP p _ _ * _ = 1
  rw [lowerValue, ← hright, ← pathValue_homotopic p hhom, hleft, inv_mul_cancel]

end FarFloer.Based.OneCircle

end
