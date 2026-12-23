/-
Tests for the closure and the moves of string links.
-/
import Canon.Knot.DiscStringLink.Markov
import Canon.Knot.DiscStringLink.HomotopyClass.Sanity
import Canon.Knot.LinkHomotopy
import Canon.Lemmas.LinkHomotopy.Insertion.Section
import Canon.Lemmas.LinkHomotopy.Inverse
import Canon.Lemmas.LinkHomotopy.Markov.Invariance
import Canon.Lemmas.LinkHomotopy.Markov.Systems
import Canon.Lemmas.LinkHomotopy.Splitting.Iterated
import Canon.GroupTheory.ReducedFreeGroup.Sanity
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Tests for the closure and the moves of string links

The closure of a string link is a link with one component for each string, respects link homotopy,
and runs positively round the core; the moves fix the unit class and keep the deletions, and a
partial conjugation conjugates the part in the kernel of the deletion alone.  Moves need escape
arcs, and any two choices of these generate the same relation.
-/

noncomputable section

namespace DiscStringLink.MarkovSanity

open Set unitInterval DiscStringLink.ClassSanity

variable {n : ℕ}

/-- The two coordinates of a point of the solid torus in the sphere. -/
theorem coe_toSphere (z : ℂ) (h : ℝ) :
    ((toSphere z h : EuclideanSpace ℂ (Fin 2)) 0 = (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • z) ∧
      (toSphere z h : EuclideanSpace ℂ (Fin 2)) 1 =
        (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • (Circle.exp (2 * Real.pi * h) : ℂ) := by
  simp [toSphere]

/-- The solid torus is mapped continuously. -/
theorem continuous_toSphere : Continuous fun q : ℂ × ℝ => toSphere q.1 q.2 := by
  refine Continuous.subtype_mk (Continuous.smul (M := ℝ) ?_ ?_) _
  · exact ((continuous_fst.norm.pow 2).add (continuous_const (y := (1 : ℝ)))).sqrt.inv₀ fun s =>
      (Real.sqrt_pos.2 (show (0 : ℝ) < ‖s.1‖ ^ 2 + 1 by positivity)).ne'
  · fun_prop

/-- The two faces of the cylinder give the same points. -/
theorem toSphere_periodic (z : ℂ) : toSphere z 0 = toSphere z 1 := by
  refine Subtype.ext ?_
  simp [toSphere]

/-- Property. The solid torus is embedded: the point determines the point of the disc and the
height up to an integer. -/
theorem toSphere_eq {z z' : ℂ} {h h' : ℝ} (e : toSphere z h = toSphere z' h') :
    z = z' ∧ ∃ m : ℤ, h' = h + m := by
  have e0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
    (x : EuclideanSpace ℂ (Fin 2)) 0) e
  have e1 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
    (x : EuclideanSpace ℂ (Fin 2)) 1) e
  simp only [(coe_toSphere _ _).1, (coe_toSphere _ _).2] at e0 e1
  have hpos : ∀ w : ℂ, 0 < (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹ := fun w => by positivity
  have hr : (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ = (Real.sqrt (‖z'‖ ^ 2 + 1))⁻¹ := by
    have := congrArg (‖·‖) e1
    simpa only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (hpos _)]
      using this
  rw [← hr] at e0 e1
  refine ⟨smul_right_injective ℂ (hpos z).ne' e0, ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (Circle.ext (smul_right_injective ℂ (hpos z).ne' e1.symm))
  exact ⟨m, mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) (by rw [hm]; ring)⟩

/-- Property. The closed loops that the strings give are continuous, have period `2π`, and
distinct parameters in one period give distinct points. -/
theorem closure_props {p : Fin n ↪ openDisc} (γ : DiscStringLink p) :
    (∀ i, Continuous (γ.closure i)) ∧ (∀ i θ, γ.closure i (θ + 2 * Real.pi) = γ.closure i θ) ∧
      ∀ i j θ θ', θ ∈ Ico 0 (2 * Real.pi) → θ' ∈ Ico 0 (2 * Real.pi) →
        γ.closure i θ = γ.closure j θ' → i = j ∧ θ = θ' := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun i => ?_, fun i θ => ?_, fun i j θ θ' hθ hθ' e => ?_⟩
  · refine (ContinuousOn.comp_fract'' (continuous_toSphere.comp
      (γ.continuous_curve i)).continuousOn ?_).comp (continuous_id.div_const (2 * Real.pi))
    show toSphere (γ.curve i 0).1 (γ.curve i 0).2 = toSphere (γ.curve i 1).1 (γ.curve i 1).2
    rw [γ.curve_zero, γ.curve_one]
    exact toSphere_periodic _
  · simp only [closure]
    rw [add_div, div_self hπ.ne', Int.fract_add_one]
  · obtain ⟨hz, m, hm⟩ := toSphere_eq e
    have hf : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), Int.fract (t / (2 * Real.pi)) = t / (2 * Real.pi) :=
      fun t ht => Int.fract_eq_self.2 ⟨div_nonneg ht.1 hπ.le, (div_lt_one hπ).2 ht.2⟩
    rw [hf θ hθ, hf θ' hθ'] at hz hm
    have hh : ∀ k, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        0 ≤ (γ.curve k (t / (2 * Real.pi))).2 ∧ (γ.curve k (t / (2 * Real.pi))).2 < 1 := by
      intro k t ht
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0, zero_div, γ.curve_zero]; exact ⟨le_rfl, one_pos⟩
      · have := γ.height_mem_Ioo k (div_pos h0 hπ) ((div_lt_one hπ).2 ht.2)
        exact ⟨this.1.le, this.2⟩
    obtain rfl : m = 0 := by
      have h1 := hh i θ hθ
      have h2 := hh j θ' hθ'
      have h3 : (m : ℝ) < 1 := by linarith
      have h4 : (-1 : ℝ) < m := by linarith
      have h3' : m < 1 := by exact_mod_cast h3
      have h4' : -1 < m := by exact_mod_cast h4
      omega
    have := Sanity.curve_injective γ (a₁ := (i, θ / (2 * Real.pi))) (a₂ := (j, θ' / (2 * Real.pi)))
      (Prod.ext hz (by simpa using hm.symm))
    exact ⟨congrArg Prod.fst this, by
      simpa [div_left_inj' hπ.ne'] using congrArg Prod.snd this⟩

/-- Value. The closure of the trivial string link: over the centre the component is the core,
which at the quarter turn is at `(0, i)`. -/
theorem closure_trivial_quarter :
    ((trivial twistPts).closure 0 (Real.pi / 2) : EuclideanSpace ℂ (Fin 2)) 1 = Complex.I := by
  have h : Int.fract (Real.pi / 2 / (2 * Real.pi)) = 1 / 4 := by
    rw [show Real.pi / 2 / (2 * Real.pi) = 1 / 4 by field_simp; ring]
    exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  rw [closure, h, (coe_toSphere _ _).2, Sanity.curve_trivial, twistPts_zero, Circle.coe_exp,
    show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]
  simp

/-- Value. The first coordinate of the solid torus is the point of the disc, scaled. -/
theorem toSphere_I : (toSphere Complex.I 0 : EuclideanSpace ℂ (Fin 2)) 0 =
    (Real.sqrt 2)⁻¹ • Complex.I := by
  rw [(coe_toSphere _ _).1]
  norm_num

/-- Value. Half way round, the second component of the closed twist is over `-1 / 2`. -/
theorem closure_twist_half :
    (twist.closure 1 Real.pi : EuclideanSpace ℂ (Fin 2)) 0 =
      (Real.sqrt (5 / 4))⁻¹ • (-(1 / 2) : ℂ) := by
  have h : Int.fract (Real.pi / (2 * Real.pi)) = 1 / 2 := by
    rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp]
    exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  rw [closure, h, (coe_toSphere _ _).1, Sanity.curve_twist_half]
  norm_num

/-- Property. Link-homotopic string links have link-homotopic closures. -/
theorem closure_linkHomotopic {p : Fin n ↪ openDisc} {γ γ' : DiscStringLink p}
    (h : LinkHomotopic (centres p) γ.curve γ'.curve) :
    Knot.LinkHomotopic γ.closure γ'.closure := by
  obtain ⟨H, hc, -, he, hs, hd, hst⟩ := h.exists_strict
    (fun k s h => γ.height_mem_Ioo k h.1 h.2) (fun k s h => γ'.height_mem_Ioo k h.1 h.2)
  let cl : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  have hcl : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u => Subtype.coe_prop _
  have hcl' : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have fr : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x => ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  refine ⟨fun i w => toSphere (H i (cl w.1, Int.fract (w.2 / (2 * Real.pi)))).1
    (H i (cl w.1, Int.fract (w.2 / (2 * Real.pi)))).2, fun i => ?_, fun i u t => ?_, fun i t => ?_,
    fun i t => ?_, fun u hu i j hij s t e => ?_⟩
  · have h1 : ContinuousOn (Function.uncurry fun (w : ℝ × ℝ) s => H i (cl w.1, s))
        (univ ×ˢ Icc 0 1) :=
      (hc i).comp ((hcl'.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd).continuousOn fun w hw => ⟨hcl _, hw.2⟩
    refine ContinuousOn.comp_fract (f := fun (w : ℝ × ℝ) s => (fun q : ℂ × ℝ => toSphere q.1 q.2)
      (H i (cl w.1, s))) (continuous_toSphere.comp_continuousOn h1)
      (continuous_snd.div_const (2 * Real.pi)) fun w => ?_
    show toSphere (H i (cl w.1, 0)).1 (H i (cl w.1, 0)).2 =
      toSphere (H i (cl w.1, 1)).1 (H i (cl w.1, 1)).2
    rw [(he i _ (hcl w.1)).1, (he i _ (hcl w.1)).2]
    exact toSphere_periodic _
  · simp only [add_div, div_self (by positivity : (2 : ℝ) * Real.pi ≠ 0), Int.fract_add_one]
  · have e0 : cl 0 = 0 := by simp [cl]
    simp only [e0]
    rw [(hs i _ (Ico_subset_Icc_self (fr _))).1, closure]
  · have e1 : cl 1 = 1 := by simp [cl]
    simp only [e1]
    rw [(hs i _ (Ico_subset_Icc_self (fr _))).2, closure]
  · obtain ⟨hz, m, hm⟩ := toSphere_eq e
    have hh : ∀ k, ∀ x ∈ Ico (0 : ℝ) 1,
        (H k (cl u, x)).2 ∈ Ico (0 : ℝ) 1 := by
      intro k x hx
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · rw [← h0, (he k _ (hcl u)).1]; exact ⟨le_rfl, one_pos⟩
      · exact Ioo_subset_Ico_self (hst k _ (hcl u) x ⟨h0, hx.2⟩)
    have h1 := hh i _ (fr (s / (2 * Real.pi)))
    have h2 := hh j _ (fr (t / (2 * Real.pi)))
    obtain rfl : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : (-1 : ℝ) < m := by linarith [h1.1, h1.2, h2.1, h2.2]
      have h3' : m < 1 := by exact_mod_cast h3
      have h4' : -1 < m := by exact_mod_cast h4
      omega
    exact hd _ (hcl u) i j hij _ (Ico_subset_Icc_self (fr _)) _ (Ico_subset_Icc_self (fr _))
      (Prod.ext hz (by simpa using hm.symm))

variable {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}

/-- Example. Every class is a partial conjugate of itself. -/
theorem isPartialConjugation_self (hα : IsEscapeArc p i α) (x : HomotopyClass p) :
    HomotopyClass.IsPartialConjugation i α x x := by
  obtain ⟨s, hs, hsec⟩ := LinkHomotopy.exists_insertionHom hα
  obtain ⟨u', hu'⟩ := LinkHomotopy.isUnit_homotopyClass
    (s (HomotopyClass.sublinkHom i.succAboveEmb x))
  refine ⟨hα, x * ↑u'⁻¹, _, 1, ?_, map_one _, (hs _ _).2 rfl, ?_, ?_⟩
  · have e : HomotopyClass.sublinkHom i.succAboveEmb (u' : HomotopyClass p) =
        HomotopyClass.sublinkHom i.succAboveEmb x := by rw [hu', hsec]
    rw [map_mul, ← e, ← map_mul, Units.mul_inv, map_one]
  · rw [← hu', mul_assoc, Units.inv_mul, mul_one]
  · rw [Units.val_one, inv_one, Units.val_one, one_mul, mul_one, ← hu', mul_assoc, Units.inv_mul,
      mul_one]

/-- Property. A partial conjugate has the same deletion. -/
theorem sublinkHom_of_isPartialConjugation {x x' : HomotopyClass p}
    (h : HomotopyClass.IsPartialConjugation i α x x') :
    HomotopyClass.sublinkHom i.succAboveEmb x' = HomotopyClass.sublinkHom i.succAboveEmb x := by
  obtain ⟨-, k, u, y, hk, hy, -, rfl, rfl⟩ := h
  have hy' : HomotopyClass.sublinkHom i.succAboveEmb (↑y⁻¹ : HomotopyClass p) = 1 := by
    have := map_mul (HomotopyClass.sublinkHom i.succAboveEmb) (y : HomotopyClass p) ↑y⁻¹
    rw [Units.mul_inv, map_one, hy, one_mul] at this
    exact this.symm
  simp [map_mul, hk, hy, hy']

/-- Property. A partial conjugate has the same closure up to link homotopy. -/
theorem linkHomotopic_of_isPartialConjugation {γ γ' : DiscStringLink p}
    (h : HomotopyClass.IsPartialConjugation i α (.mk γ) (.mk γ')) :
    Knot.LinkHomotopic γ.closure γ'.closure := by
  choose β hβ using LinkHomotopy.exists_isEscapeArc p
  have hα : ∀ j, IsEscapeArc p j (Function.update β i α j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact h.1
    · rw [Function.update_of_ne hj]; exact hβ j
  exact LinkHomotopy.linkHomotopic_closure_of_isMove hα
    ⟨hα, Or.inr ⟨i, by rwa [Function.update_self]⟩⟩

/-- Property. A move keeps the closure up to link homotopy. -/
theorem linkHomotopic_of_isMove {β : Fin (n + 1) → C(I, ℂ)} {γ γ' : DiscStringLink p}
    (h : HomotopyClass.IsMove β (.mk γ) (.mk γ')) : Knot.LinkHomotopic γ.closure γ'.closure :=
  LinkHomotopy.linkHomotopic_closure_of_isMove h.1 h

/-- Non-example. The unit class has no other partial conjugate and no other move: the twist is
neither. -/
theorem not_isMove_one_twist :
    ∀ α : Fin 2 → C(I, ℂ), (∀ i, IsEscapeArc twistPts i (α i)) →
      ¬ HomotopyClass.IsMove α 1 (HomotopyClass.mk twist) := by
  rintro α hα ⟨-, ⟨g, h⟩ | ⟨i, -, k, u, y, hk, hy, hu, h1, h2⟩⟩
  · rw [mul_one, Units.mul_inv] at h
    exact twist_ne_one h
  · obtain ⟨s, hs, -⟩ := LinkHomotopy.exists_insertionHom (hα i)
    rw [map_one, hs, map_one] at hu
    rw [← hu, mul_one] at h1 h2
    rw [← h1, mul_one, Units.mul_inv] at h2
    exact twist_ne_one h2

/-- Example. Conjugates are moves. -/
theorem isMove_conj (α : Fin (n + 1) → C(I, ℂ)) (hα : ∀ i, IsEscapeArc p i (α i))
    (g : (HomotopyClass p)ˣ) (x : HomotopyClass p) :
    HomotopyClass.IsMove α x (g * x * ↑g⁻¹) :=
  ⟨hα, Or.inl ⟨g, rfl⟩⟩

/-- Property. The part in the kernel of the deletion is conjugated, and it alone: for `k` and `y`
in the kernel and `u` a straight insertion, `y k y⁻¹ u` is a partial conjugate of `k u`. -/
theorem isPartialConjugation_mul (k u : HomotopyClass p) (y : (HomotopyClass p)ˣ)
    (hk : HomotopyClass.sublinkHom i.succAboveEmb k = 1)
    (hy : HomotopyClass.sublinkHom i.succAboveEmb (y : HomotopyClass p) = 1)
    (hu : HomotopyClass.IsStraightInsertion i α (HomotopyClass.sublinkHom i.succAboveEmb u) u) :
    HomotopyClass.IsPartialConjugation i α (k * u) (y * k * ↑y⁻¹ * u) :=
  ⟨hu.1, k, u, y, hk, hy, by rwa [map_mul, hk, one_mul], rfl, rfl⟩

/-- Property. A straight insertion is its only partial conjugate. -/
theorem eq_of_isPartialConjugation_insertion (hα : IsEscapeArc p i α) {x x' : HomotopyClass p}
    (hx : HomotopyClass.IsStraightInsertion i α (HomotopyClass.sublinkHom i.succAboveEmb x) x)
    (h : HomotopyClass.IsPartialConjugation i α x x') : x' = x := by
  obtain ⟨-, k, u, y, -, -, hu, hku, rfl⟩ := h
  obtain ⟨s, hs, -⟩ := LinkHomotopy.exists_insertionHom hα
  obtain rfl : x = u := ((hs _ _).1 hx).symm.trans ((hs _ _).1 hu)
  obtain ⟨w, rfl⟩ := LinkHomotopy.isUnit_homotopyClass x
  obtain rfl : k = 1 := (Units.mul_left_inj w).1 (hku.symm.trans (one_mul _).symm)
  rw [mul_one, Units.mul_inv, one_mul]

/-- Non-example. The moves are those of the sections along escape arcs: for arcs resting at the
first point there is no move, not even from a class to itself, and no partial conjugation. -/
theorem not_isMove_const (x : HomotopyClass twistPts) :
    ¬ HomotopyClass.IsMove (fun _ : Fin 2 => ContinuousMap.const I (0 : ℂ)) x x ∧
      ¬ HomotopyClass.IsPartialConjugation (0 : Fin 2) (ContinuousMap.const I (0 : ℂ)) x x :=
  ⟨fun h => by simpa using (h.1 0).2.1, fun h => by simpa using h.1.2.1⟩

/-- Property. The relation that the moves generate does not depend on the escape arcs: for any
two families of them it is the same. -/
theorem moves_iff_moves :
    ∀ {m : ℕ} {q : Fin (m + 1) ↪ openDisc} (α α' : Fin (m + 1) → C(I, ℂ)),
      (∀ j, IsEscapeArc q j (α j)) → (∀ j, IsEscapeArc q j (α' j)) → ∀ x x' : HomotopyClass q,
        Relation.ReflTransGen (HomotopyClass.IsMove α) x x' ↔
          Relation.ReflTransGen (HomotopyClass.IsMove α') x x' := by
  intro m q α α' hα hα'
  have key : ∀ {β β' : Fin (m + 1) → C(I, ℂ)}, (∀ j, IsEscapeArc q j (β j)) →
      (∀ j, IsEscapeArc q j (β' j)) → ∀ {x x' : HomotopyClass q},
        Relation.ReflTransGen (HomotopyClass.IsMove β) x x' →
          Relation.ReflTransGen (HomotopyClass.IsMove β') x x' := by
    intro β β' hβ hβ' x x' h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      obtain ⟨γ, rfl⟩ := y.exists_mk_eq
      obtain ⟨δ, rfl⟩ := z.exists_mk_eq
      have h' : LinkHomotopy.Moves β' (LinkHomotopy.classEquiv q (.mk γ))
          (LinkHomotopy.classEquiv q (.mk δ)) :=
        LinkHomotopy.Star.moves_of_linkHomotopic hβ' (c := LinkHomotopy.Config.ofDisc γ)
          (c' := LinkHomotopy.Config.ofDisc δ) (by
            rw [LinkHomotopy.Config.closure_ofDisc, LinkHomotopy.Config.closure_ofDisc]
            exact LinkHomotopy.linkHomotopic_closure_of_isMove hβ hyz)
      exact ih.trans (by simpa [LinkHomotopy.Moves] using h')
  exact fun x x' => ⟨key hα hα', key hα' hα⟩

/-- Three points of the disc. -/
def threePts : Fin 3 ↪ openDisc where
  toFun := ![discPt 0 (by simp), discPt (1 / 2) (by norm_num), discPt (1 / 3) (by norm_num)]
  inj' := by
    intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [discPt] at h')

/-- Example. Some class of three strings has a partial conjugate other than itself: the kernel of
deleting the last string is not commutative. -/
theorem exists_isPartialConjugation_ne : ∃ (p : Fin 3 ↪ openDisc) (α : C(I, ℂ))
    (x x' : HomotopyClass p),
      HomotopyClass.IsPartialConjugation (Fin.last 2) α x x' ∧ x' ≠ x := by
  let p := threePts
  obtain ⟨a, ha⟩ := LinkHomotopy.Plane.exists_isArcSystem
    (p := fun j : Fin 2 => (p j.castSucc : ℂ)) (b := (p (Fin.last 2) : ℂ))
    (fun j k e => Fin.castSucc_injective 2 (p.injective (Subtype.ext e)))
    (fun j => mem_ball_zero_iff.1 (p j.castSucc).2) (mem_ball_zero_iff.1 (p (Fin.last 2)).2)
    fun j e => Fin.castSucc_ne_last j (p.injective (Subtype.ext e))
  obtain ⟨α, hα⟩ := LinkHomotopy.exists_isEscapeArc p (Fin.last 2)
  let b : puncturedDisc fun j : Fin 2 => (p j.castSucc : ℂ) :=
    ⟨p (Fin.last 2), Metric.ball_subset_closedBall (p (Fin.last 2)).2,
      fun ⟨j, hj⟩ => Fin.castSucc_ne_last j (p.injective (Subtype.ext hj))⟩
  obtain ⟨e, he⟩ := LinkHomotopy.Plane.exists_isMeridianHom (bs := b) ha
  obtain ⟨s, hs, -⟩ := LinkHomotopy.exists_insertionHom hα
  obtain ⟨Φ, -⟩ := LinkHomotopy.exists_kernelIso rfl ha he fun L L' hL hL' w w' hw hw' h =>
    LinkHomotopy.mk_eq_of_reducedFree_eq rfl ha he hL hL' hw hw' h
  let k := Φ.symm (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of 1))
  let y := Φ.symm (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of 0))
  obtain ⟨w, hw⟩ := LinkHomotopy.isUnit_homotopyClass (y : HomotopyClass p)
  refine ⟨p, α, k * 1, w * k * ↑w⁻¹ * 1, isPartialConjugation_mul (k : HomotopyClass p) 1 w k.2
    (by rw [hw]; exact y.2) ((hs _ _).2 (by rw [map_one, map_one])), fun h => ?_⟩
  rw [mul_one, mul_one, Units.mul_inv_eq_iff_eq_mul, hw] at h
  exact ReducedFreeGroupSanity.not_commute_two
    (Φ.symm.injective ((map_mul _ _ _).trans ((Subtype.ext h).trans (map_mul _ _ _).symm)))

end DiscStringLink.MarkovSanity

end
