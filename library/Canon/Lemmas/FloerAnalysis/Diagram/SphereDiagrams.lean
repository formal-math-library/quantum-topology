/-
Pointed diagrams of genus zero made of round circles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.Manifold3.SphereHandleslide
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.FloerAnalysis.Diagram.PlaneCircles

/-!
# Pointed diagrams of genus zero made of round circles

Small diagrams on the Riemann sphere for testing notions about pointed diagrams: with two
basepoints one circle in each family, and with three basepoints two circles in each family.  Two
round circles are transverse as soon as the distance of their centres is neither the difference
nor the sum of the radii.

## Main definitions and results

* `FloerAnalysis.SphereDiagrams.velocity_independent`: transversality of two round circles.
* `FloerAnalysis.SphereDiagrams.existsUnique_component`: the condition on basepoints, read in
  the plane.
* `FloerAnalysis.SphereDiagrams.twoPointed`: the diagram with one circle in each family.
* `FloerAnalysis.SphereDiagrams.slideBefore`, `slideAfter`: two diagrams with three basepoints
  whose lower families differ by a handleslide.
-/

open Set Metric Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace SphereDiagrams

open PlaneCircles

/-- At a common point of two round circles whose centres have a distance different from the
difference and from the sum of the radii the velocities are independent. -/
theorem velocity_independent {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h1 : ‖c' - c‖ ≠ |r - r'|) (h2 : ‖c' - c‖ ≠ r + r') (s t : Circle)
    (h : planeCircle c r s = planeCircle c' r' t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (planeCircle c r) s) *
      HeegaardFloer.velocity (planeCircle c' r') t).im ≠ 0 := by
  rw [velocity_planeCircle, velocity_planeCircle]
  intro h0
  have e : (starRingEnd ℂ) ((r : ℂ) * s * Complex.I) * ((r' : ℂ) * t * Complex.I) =
      ((r * r' : ℝ) : ℂ) * ((starRingEnd ℂ) (s : ℂ) * t) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
    linear_combination (-(r : ℂ) * r' * (starRingEnd ℂ) (s : ℂ) * t) * Complex.I_mul_I
  rw [e, Complex.im_ofReal_mul] at h0
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact (mul_pos hr hr').ne' h0
  set q : ℂ := (starRingEnd ℂ) (s : ℂ) * t with hq
  have hqn : ‖q‖ = 1 := by rw [hq, norm_mul, RCLike.norm_conj, Circle.norm_coe,
    Circle.norm_coe, one_mul]
  have hre : q = (q.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have hqt : (t : ℂ) = (s : ℂ) * q := by
    rw [hq, ← mul_assoc, Complex.mul_conj, Circle.normSq_coe]
    simp
  have hz := OnePoint.coe_injective h
  have hcc : c' - c = (s : ℂ) * ((r - r' * q.re : ℝ) : ℂ) := by
    rw [hqt, hre] at hz
    push_cast
    linear_combination -hz
  rw [hre, Complex.norm_real, Real.norm_eq_abs] at hqn
  have hn : ‖c' - c‖ = |r - r' * q.re| := by
    rw [hcc, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases (abs_eq zero_le_one).1 hqn with hq1 | hq1
  · exact h1 (by rw [hn, hq1, mul_one])
  · refine h2 ?_
    rw [hn, hq1, show r - r' * -1 = r + r' by ring, abs_of_pos (add_pos hr hr')]

/-- The point `∞` is adherent to every set of the plane with bounded complement. -/
theorem infty_mem_closure_image {V : Set ℂ} {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → z ∈ V) :
    (OnePoint.infty : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' V) := by
  rw [_root_.mem_closure_iff]
  intro O hO hmem
  have hc : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' O)ᶜ :=
    (OnePoint.isOpen_def.1 hO).1 hmem
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  refine ⟨((((max R M) + 1 : ℝ) : ℂ) : OnePoint ℂ), ?_, mem_image_of_mem _ (hR _ ?_)⟩
  · by_contra hn
    have h := hM _ hn
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith [le_abs_self (max R M + 1), le_max_right R M]
  · rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [le_abs_self (max R M + 1), le_max_left R M]

/-- The basepoint condition read in the plane: if the finite points off the closed set `U` fall
into disjoint connected open sets `V i` of the plane, the last of which contains the outside of a
disc, and the basepoints are one in each of them, then each component of the sphere without `U`
holds exactly one basepoint. -/
theorem existsUnique_component {n : ℕ} {U : Set (OnePoint ℂ)} {w : Fin (n + 1) → ℂ}
    (V : Fin (n + 1) → Set ℂ) {R : ℝ} (hopen : ∀ i, IsOpen (V i))
    (hc : ∀ i, IsPreconnected (V i)) (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hlast : ∀ z : ℂ, R < ‖z‖ → z ∈ V (Fin.last n))
    (hU : ∀ z : ℂ, (z : OnePoint ℂ) ∈ U ↔ ∀ i, z ∉ V i)
    (hinf : (OnePoint.infty : OnePoint ℂ) ∉ U) (hw : ∀ i, w i ∈ V i) :
    ∀ x ∉ U, ∃! m, (w m : OnePoint ℂ) ∈ connectedComponentIn Uᶜ x := by
  let T : Fin (n + 1) → Set (OnePoint ℂ) := fun i =>
    ((↑) : ℂ → OnePoint ℂ) '' V i ∪ {x | i = Fin.last n ∧ x = OnePoint.infty}
  have hmem : ∀ i (z : ℂ), (z : OnePoint ℂ) ∈ T i ↔ z ∈ V i := fun i z => by
    simp [T, OnePoint.coe_ne_infty, OnePoint.coe_injective.mem_set_image]
  have hinfT : ∀ i, (OnePoint.infty : OnePoint ℂ) ∈ T i ↔ i = Fin.last n := fun i => by
    simp [T, OnePoint.coe_ne_infty]
  have hsub : ∀ i, T i ⊆ Uᶜ := by
    intro i x hx
    induction x using OnePoint.rec with
    | infty => exact hinf
    | coe z => exact fun hz => (hU z).1 hz i ((hmem i z).1 hx)
  refine fun x hx => Manifold3.SphereSlide.existsUnique_mem_connectedComponentIn (F := Uᶜ)
    (w := fun m => (w m : OnePoint ℂ)) T T (fun i => ?_) (fun i j hij => ?_) (fun y hy => ?_)
    (fun i => ?_) (fun i => inter_subset_right) hsub (fun i => (hmem i _).2 (hw i))
    (fun i => (hmem i _).2 (hw i)) x hx
  · by_cases hi : i = Fin.last n
    · refine OnePoint.isOpen_def.2 ⟨fun _ => ?_, ?_⟩
      · have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' T i = V i := Set.ext fun z => hmem i z
        rw [hpre]
        refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (hopen i).isClosed_compl
          fun z hz => ?_
        rw [mem_closedBall_zero_iff]
        by_contra hlt
        exact hz (hi ▸ hlast z (not_le.1 hlt))
      · exact (Set.ext fun z => hmem i z : ((↑) : ℂ → OnePoint ℂ) ⁻¹' T i = V i) ▸ hopen i
    · have : T i = ((↑) : ℂ → OnePoint ℂ) '' V i := by simp [T, hi]
      rw [this]
      exact OnePoint.isOpen_image_coe.2 (hopen i)
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    induction y using OnePoint.rec with
    | infty => exact hij.ne (((hinfT i).1 hy.2.1).trans ((hinfT j).1 hy.2.2).symm)
    | coe z => exact disjoint_left.1 (hd hij.ne) ((hmem i z).1 hy.2.1) ((hmem j z).1 hy.2.2)
  · induction y using OnePoint.rec with
    | infty => exact mem_iUnion.2 ⟨Fin.last n, (hinfT _).2 rfl⟩
    | coe z =>
      by_contra hn
      exact hy ((hU z).2 fun i hi => hn (mem_iUnion.2 ⟨i, (hmem i z).2 hi⟩))
  · refine ((hc i).image _ OnePoint.continuous_coe.continuousOn).subset_closure subset_union_left
      (union_subset subset_closure fun y hy => ?_)
    obtain ⟨rfl, rfl⟩ := hy
    exact infty_mem_closure_image hlast

/-- The plane outside a closed disc is connected. -/
theorem isPreconnected_outside (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z - c‖} := by
  have h : {z : ℂ | r < ‖z - c‖} = (fun z => z + c) '' {z : ℂ | ‖z‖ ∈ Ioi r} := by
    ext z
    constructor
    · exact fun hz => ⟨z - c, hz, sub_add_cancel z c⟩
    · rintro ⟨ξ, hξ, rfl⟩
      simpa using hξ
  rw [h]
  exact (Manifold3.SphereSlide.isPreconnected_norm_mem isPreconnected_Ioi fun t ht =>
    (hr.trans_lt ht).le).image _ (continuous_add_const c).continuousOn

/-- The circle `(c, r)` puts one of the two points `w₀`, `w₁` inside and the other outside. -/
def Separates (c : ℂ) (r : ℝ) (w₀ w₁ : ℂ) : Prop :=
  ‖w₀ - c‖ < r ∧ r < ‖w₁ - c‖ ∨ ‖w₁ - c‖ < r ∧ r < ‖w₀ - c‖

/-- The union of the ranges of a one-member family is the one range. -/
theorem iUnion_one {X : Type*} (f : Fin 1 → Set X) : (⋃ i, f i) = f 0 :=
  Set.ext fun _ =>
    mem_iUnion.trans ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩

/-- Two points separated by a round circle lie one in each component of its complement. -/
theorem existsUnique_component_one {c : ℂ} {r : ℝ} (hr : 0 < r) {w₀ w₁ : ℂ}
    (h : Separates c r w₀ w₁) :
    ∀ x ∉ ⋃ i : Fin 1, range ((fun _ => planeCircle c r) i),
      ∃! m, ((![w₀, w₁] m : ℂ) : OnePoint ℂ) ∈
        connectedComponentIn (⋃ i : Fin 1, range ((fun _ => planeCircle c r) i))ᶜ x := by
  have key : ∀ a b : ℂ, ‖a - c‖ < r → r < ‖b - c‖ →
      ∀ x ∉ range (planeCircle c r),
        ∃! m, ((![a, b] m : ℂ) : OnePoint ℂ) ∈
          connectedComponentIn (range (planeCircle c r))ᶜ x := by
    intro a b ha hb
    refine existsUnique_component (n := 1) ![{z | ‖z - c‖ < r}, {z | r < ‖z - c‖}]
      (R := ‖c‖ + r) ?_ ?_ ?_ ?_ ?_ (infty_notMem_range_planeCircle c r) ?_
    · intro i
      fin_cases i
      · exact isOpen_lt (continuous_norm.comp (continuous_sub_right c)) continuous_const
      · exact isOpen_lt continuous_const (continuous_norm.comp (continuous_sub_right c))
    · intro i
      fin_cases i
      · have : {z : ℂ | ‖z - c‖ < r} = ball c r := Set.ext fun z => mem_ball_iff_norm.symm
        change IsPreconnected {z : ℂ | ‖z - c‖ < r}
        rw [this]
        exact (convex_ball c r).isPreconnected
      · exact isPreconnected_outside c hr.le
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_left.2 fun z (h1 : ‖z - c‖ < r) (h2 : r < ‖z - c‖) => lt_asymm h1 h2
      · exact disjoint_left.2 fun z (h1 : r < ‖z - c‖) (h2 : ‖z - c‖ < r) => lt_asymm h1 h2
      · exact absurd rfl hij
    · intro z hz
      change r < ‖z - c‖
      linarith [norm_le_norm_add_norm_sub' z c, norm_sub_rev z c]
    · intro z
      rw [coe_mem_range_planeCircle hr]
      simp [Fin.forall_fin_two, le_antisymm_iff, and_comm]
    · intro i
      fin_cases i
      · exact ha
      · exact hb
  rw [iUnion_one]
  intro x hx
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact key w₀ w₁ ha hb x hx
  · obtain ⟨m, hm, hu⟩ := key w₁ w₀ hb ha x hx
    have hs : ∀ m : Fin 2, ![w₀, w₁] m = ![w₁, w₀] (Equiv.swap 0 1 m) := fun m => by
      fin_cases m <;> rfl
    refine ⟨Equiv.swap 0 1 m, ?_, fun m' hm' => ?_⟩
    · simpa [hs] using hm
    · have hm'' : ((![w₁, w₀] (Equiv.swap 0 1 m') : ℂ) : OnePoint ℂ) ∈
          connectedComponentIn (range (planeCircle c r))ᶜ x := hs m' ▸ hm'
      rw [← hu _ hm'']
      simp

/-- The diagram of genus zero with two basepoints, the lower circle `(c, r)` and the upper circle
`(c', r')`, each of which separates the basepoints `w₀` and `w₁`, and which are not tangent. -/
abbrev twoPointed (c c' : ℂ) (r r' : ℝ) (w₀ w₁ : ℂ) (hr : 0 < r) (hr' : 0 < r')
    (h1 : ‖c' - c‖ ≠ |r - r'|) (h2 : ‖c' - c‖ ≠ r + r') (hs : Separates c r w₀ w₁)
    (hs' : Separates c' r' w₀ w₁) : PointedDiagram where
  genus := 0
  k := 2
  d := 1
  d_add_one := rfl
  d_pos := Nat.one_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower _ := planeCircle c r
  upper _ := planeCircle c' r'
  w m := ((![w₀, w₁] m : ℂ) : OnePoint ℂ)
  lower_isSmoothEmbedding _ := isSmoothEmbedding_planeCircle c hr.ne'
  upper_isSmoothEmbedding _ := isSmoothEmbedding_planeCircle c' hr'.ne'
  lower_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  upper_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  transverse _ _ := velocity_independent hr hr' h1 h2
  w_injective i j h := by
    have hne : w₀ ≠ w₁ := by
      rintro rfl
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> exact lt_asymm a b
    have h' := OnePoint.coe_injective h
    fin_cases i <;> fin_cases j <;> simp_all
  w_notMem m := by
    rw [iUnion_one, iUnion_one, mem_union, coe_mem_range_planeCircle hr,
      coe_mem_range_planeCircle hr']
    fin_cases m <;> rintro (h | h) <;>
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hs' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp at h <;> linarith
  lower_component := existsUnique_component_one hr hs
  upper_component := existsUnique_component_one hr' hs'

/-- The three basepoints `0`, `1` and `5`. -/
def threePoints : Fin 3 → ℂ := ![0, 1, 5]

/-- The union of a two-member family of round circles, read in the plane. -/
theorem coe_mem_iUnion_pair {c₀ c₁ : ℂ} {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁) (z : ℂ) :
    (z : OnePoint ℂ) ∈ ⋃ i : Fin 2, range (![planeCircle c₀ r₀, planeCircle c₁ r₁] i) ↔
      ‖z - c₀‖ = r₀ ∨ ‖z - c₁‖ = r₁ := by
  simp [mem_iUnion, Fin.exists_fin_two, ← coe_mem_range_planeCircle h₀,
    ← coe_mem_range_planeCircle h₁]

/-- Neither of two round circles contains `∞`. -/
theorem infty_notMem_iUnion_pair (c₀ c₁ : ℂ) (r₀ r₁ : ℝ) :
    (OnePoint.infty : OnePoint ℂ) ∉
      ⋃ i : Fin 2, range (![planeCircle c₀ r₀, planeCircle c₁ r₁] i) := by
  simp [mem_iUnion, Fin.exists_fin_two, planeCircle_apply]

/-- Two circles of radius `ρ < 1 / 2` about `0` and `1` separate `0`, `1` and `5`. -/
theorem existsUnique_component_discs {ρ : ℝ} (h : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∀ x ∉ ⋃ i : Fin 2, range (![planeCircle 0 ρ, planeCircle 1 ρ] i),
      ∃! m, (threePoints m : OnePoint ℂ) ∈
        connectedComponentIn (⋃ i : Fin 2, range (![planeCircle 0 ρ, planeCircle 1 ρ] i))ᶜ x := by
  have h01 : ∀ z : ℂ, 1 ≤ ‖z‖ + ‖z - 1‖ := fun z => by
    simpa using norm_sub_le z (z - 1)
  refine existsUnique_component (n := 2) (w := threePoints)
    ![{z | ‖z‖ < ρ}, {z | ‖z - 1‖ < ρ}, {z | ρ < ‖z‖ ∧ ρ < ‖z - 1‖}] (R := 2) ?_ ?_ ?_ ?_ ?_
    (infty_notMem_iUnion_pair _ _ _ _) ?_
  · intro i
    fin_cases i
    · exact isOpen_lt continuous_norm continuous_const
    · exact isOpen_lt (continuous_norm.comp (continuous_sub_right 1)) continuous_const
    · exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_sub_right 1)))
  · intro i
    fin_cases i
    · simpa [ball, dist_zero_right] using (convex_ball (0 : ℂ) ρ).isPreconnected
    · simpa [ball, dist_eq_norm] using (convex_ball (1 : ℂ) ρ).isPreconnected
    · simpa using Manifold3.SphereSlide.isPreconnected_two_holes h.le hρ
  · have d01 : Disjoint {z : ℂ | ‖z‖ < ρ} {z : ℂ | ‖z - 1‖ < ρ} :=
      disjoint_left.2 fun z (a : ‖z‖ < ρ) (b : ‖z - 1‖ < ρ) => by linarith [h01 z]
    have d02 : Disjoint {z : ℂ | ‖z‖ < ρ} {z : ℂ | ρ < ‖z‖ ∧ ρ < ‖z - 1‖} :=
      disjoint_left.2 fun z (a : ‖z‖ < ρ) b => lt_asymm a b.1
    have d12 : Disjoint {z : ℂ | ‖z - 1‖ < ρ} {z : ℂ | ρ < ‖z‖ ∧ ρ < ‖z - 1‖} :=
      disjoint_left.2 fun z (a : ‖z - 1‖ < ρ) b => lt_asymm a b.2
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact d01 | exact d02 | exact d12
      | exact d01.symm | exact d02.symm | exact d12.symm
  · intro z hz
    change ρ < ‖z‖ ∧ ρ < ‖z - 1‖
    have h' : ‖z‖ - ‖(1 : ℂ)‖ ≤ ‖z - 1‖ := norm_sub_norm_le z 1
    rw [norm_one] at h'
    constructor <;> linarith
  · intro z
    rw [coe_mem_iUnion_pair h h]
    simp only [sub_zero, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mem_ofPred_eq, not_lt, not_and]
    constructor
    · rintro (e | e)
      · exact ⟨e.ge, by linarith [h01 z], fun a => absurd e a.ne'⟩
      · exact ⟨by linarith [h01 z], e.ge, fun _ => e.le⟩
    · rintro ⟨a, b, c⟩
      rcases a.eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr (le_antisymm (c e) b)
  · intro i
    fin_cases i <;> simp [threePoints, h] <;> constructor <;> norm_num <;> linarith

/-- Two circles about `0` of radii `r < 1 < R < 5` separate `0`, `1` and `5`. -/
theorem existsUnique_component_concentric {r R : ℝ} (h : 0 < r) (h1 : r < 1) (hR : 1 < R)
    (h5 : R < 5) :
    ∀ x ∉ ⋃ i : Fin 2, range (![planeCircle 0 r, planeCircle 0 R] i),
      ∃! m, (threePoints m : OnePoint ℂ) ∈
        connectedComponentIn (⋃ i : Fin 2, range (![planeCircle 0 r, planeCircle 0 R] i))ᶜ x := by
  refine existsUnique_component (n := 2) (w := threePoints)
    ![{z | ‖z‖ < r}, {z | r < ‖z‖ ∧ ‖z‖ < R}, {z | R < ‖z‖}] (R := R) ?_ ?_ ?_ ?_ ?_
    (infty_notMem_iUnion_pair _ _ _ _) ?_
  · intro i
    fin_cases i
    · exact isOpen_lt continuous_norm continuous_const
    · exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    · exact isOpen_lt continuous_const continuous_norm
  · intro i
    fin_cases i
    · simpa [ball, dist_zero_right] using (convex_ball (0 : ℂ) r).isPreconnected
    · exact Manifold3.SphereSlide.isPreconnected_norm_mem (isPreconnected_Ioo (a := r) (b := R))
        fun t ht => (h.trans ht.1).le
    · simpa using isPreconnected_outside 0 (h.trans (h1.trans hR)).le
  · have d01 : Disjoint {z : ℂ | ‖z‖ < r} {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
      disjoint_left.2 fun z (a : ‖z‖ < r) b => lt_asymm a b.1
    have d02 : Disjoint {z : ℂ | ‖z‖ < r} {z : ℂ | R < ‖z‖} :=
      disjoint_left.2 fun z (a : ‖z‖ < r) (b : R < ‖z‖) => by linarith
    have d12 : Disjoint {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} {z : ℂ | R < ‖z‖} :=
      disjoint_left.2 fun z a (b : R < ‖z‖) => lt_asymm a.2 b
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact d01 | exact d02 | exact d12
      | exact d01.symm | exact d02.symm | exact d12.symm
  · exact fun z hz => hz
  · intro z
    rw [coe_mem_iUnion_pair h (h.trans (h1.trans hR))]
    simp only [sub_zero, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mem_ofPred_eq, not_lt, not_and]
    constructor
    · rintro (e | e) <;> exact ⟨by linarith, fun _ => by linarith, by linarith⟩
    · rintro ⟨a, b, c⟩
      rcases a.eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr (le_antisymm c (b e))
  · intro i
    fin_cases i <;> simp [threePoints] <;> first | constructor <;> linarith | linarith

/-- The upper circles of the two diagrams with three basepoints: the radii `1 / 8` and `2`. -/
def slideUpper : Fin 2 → Circle → OnePoint ℂ := ![planeCircle 0 (1 / 8), planeCircle 0 2]

/-- The lower circles before the slide: radius `1 / 4` about `0` and about `1`. -/
def slideLower : Fin 2 → Circle → OnePoint ℂ := ![planeCircle 0 (1 / 4), planeCircle 1 (1 / 4)]

/-- The lower circles after the slide: the radii `1 / 4` and `3` about `0`. -/
def slideLower' : Fin 2 → Circle → OnePoint ℂ := ![planeCircle 0 (1 / 4), planeCircle 0 3]

/-- A pair of disjoint round circles is a family of disjoint circles. -/
theorem pairwise_disjoint_pair {c₀ c₁ : ℂ} {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (h : ∀ z : ℂ, ‖z - c₀‖ = r₀ → ‖z - c₁‖ ≠ r₁) :
    Pairwise fun i j : Fin 2 => Disjoint (range (![planeCircle c₀ r₀, planeCircle c₁ r₁] i))
      (range (![planeCircle c₀ r₀, planeCircle c₁ r₁] j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact disjoint_range_planeCircle h₀ h₁ h
    | exact (disjoint_range_planeCircle h₀ h₁ h).symm

/-- Round circles of positive radius are smoothly embedded, also in pairs. -/
theorem isSmoothEmbedding_pair {c₀ c₁ : ℂ} {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁) (i : Fin 2) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (![planeCircle c₀ r₀, planeCircle c₁ r₁] i) := by
  fin_cases i
  · exact isSmoothEmbedding_planeCircle c₀ h₀.ne'
  · exact isSmoothEmbedding_planeCircle c₁ h₁.ne'

/-- The basepoints avoid a pair of round circles when their distances differ from the radii. -/
theorem threePoints_notMem {c₀ c₁ d₀ d₁ : ℂ} {r₀ r₁ s₀ s₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (k₀ : 0 < s₀) (k₁ : 0 < s₁)
    (h : ∀ m, ‖threePoints m - c₀‖ ≠ r₀ ∧ ‖threePoints m - c₁‖ ≠ r₁ ∧
      ‖threePoints m - d₀‖ ≠ s₀ ∧ ‖threePoints m - d₁‖ ≠ s₁) (m : Fin 3) :
    (threePoints m : OnePoint ℂ) ∉
      (⋃ i : Fin 2, range (![planeCircle c₀ r₀, planeCircle c₁ r₁] i)) ∪
        ⋃ i : Fin 2, range (![planeCircle d₀ s₀, planeCircle d₁ s₁] i) := by
  rw [mem_union, coe_mem_iUnion_pair h₀ h₁, coe_mem_iUnion_pair k₀ k₁]
  obtain ⟨a, b, c, d⟩ := h m
  tauto

/-- The three basepoints are distinct. -/
theorem injective_threePoints : Function.Injective fun m => (threePoints m : OnePoint ℂ) :=
  fun i j h => by
    have h' := OnePoint.coe_injective h
    fin_cases i <;> fin_cases j <;> simp_all [threePoints]

/-- Genus zero, three basepoints: lower circles of radius `1 / 4` about `0` and `1`. -/
abbrev slideBefore : PointedDiagram where
  genus := 0
  k := 3
  d := 2
  d_add_one := rfl
  d_pos := Nat.two_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower := slideLower
  upper := slideUpper
  w m := (threePoints m : OnePoint ℂ)
  lower_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  upper_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) two_pos
  lower_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    have := norm_sub_le z (z - 1)
    simp only [sub_zero, sub_sub_cancel, norm_one] at this a
    linarith
  upper_disjoint := pairwise_disjoint_pair (by norm_num) two_pos fun z a b => by
    simp only [sub_zero] at a b
    linarith
  transverse i j := by
    fin_cases i <;> fin_cases j <;>
      exact velocity_independent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  w_injective := injective_threePoints
  w_notMem := threePoints_notMem (by norm_num) (by norm_num) (by norm_num) two_pos fun m => by
    fin_cases m <;> simp [threePoints] <;> norm_num
  lower_component := existsUnique_component_discs (by norm_num) (by norm_num)
  upper_component := existsUnique_component_concentric (by norm_num) (by norm_num) one_lt_two
    (by norm_num)

/-- Genus zero, three basepoints: lower circles of radii `1 / 4` and `3` about `0`. -/
abbrev slideAfter : PointedDiagram where
  genus := 0
  k := 3
  d := 2
  d_add_one := rfl
  d_pos := Nat.two_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower := slideLower'
  upper := slideUpper
  w m := (threePoints m : OnePoint ℂ)
  lower_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  upper_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) two_pos
  lower_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    simp only [sub_zero] at a b
    linarith
  upper_disjoint := pairwise_disjoint_pair (by norm_num) two_pos fun z a b => by
    simp only [sub_zero] at a b
    linarith
  transverse i j := by
    fin_cases i <;> fin_cases j <;>
      exact velocity_independent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  w_injective := injective_threePoints
  w_notMem := threePoints_notMem (by norm_num) (by norm_num) (by norm_num) two_pos fun m => by
    fin_cases m <;> simp [threePoints] <;> norm_num
  lower_component := existsUnique_component_concentric (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  upper_component := existsUnique_component_concentric (by norm_num) (by norm_num) one_lt_two
    (by norm_num)

end SphereDiagrams

end FloerAnalysis
