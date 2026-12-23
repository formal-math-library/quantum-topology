/-
The single crossing of the meridian and the longitude of the flat torus, seen by traces.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.TorusLaurent
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.Goldman.Torus.Curves
import Canon.Lemmas.Goldman.Torus.Orientation
import Canon.FundamentalGroup.FreeLoop

/-!
# Traces at the crossing of the meridian and the longitude

The meridian and the longitude of the flat torus are in general position and cross once, with
sign `1` in this order.  At the diagonal representation that sends both generators to
`diag (2, 1/2)` the traces of the two curves are `5/2` and that of either product at the crossing
is `17/4`.

## Main results

* `CharacterVariety.TorusCrossing.meetsInGeneralPosition`: general position, in either order.
* `CharacterVariety.TorusCrossing.finsum_meridian_longitude`: a sum over the crossings has one
  term; `finsum_longitude_meridian` is the same in the other order.
* `CharacterVariety.TorusCrossing.intersectionSign_meridian_longitude`: the two signs.
* `CharacterVariety.TorusCrossing.trace_product`: the trace of the product at the crossing.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Manifold Goldman Goldman.Torus

namespace CharacterVariety

namespace TorusCrossing

section Based

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The element of the fundamental group of a free loop that passes the base point at `1`. -/
def based (γ : C(Circle, X)) (h : γ 1 = x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((FundamentalGroup.circleLoop γ).cast h.symm h.symm))

/-- It represents the loop. -/
theorem representsLoop_based (γ : C(Circle, X)) (h : γ 1 = x) :
    FundamentalGroup.RepresentsLoop (based γ h) γ := by
  subst h
  exact ⟨Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- The trace function as an element of the invariant ring. -/
abbrev traceElt {G : Type*} [Group G] (g : G) : invariantRing G :=
  ⟨traceFun (Matrix.SpecialLinearGroup.coeMonoidHom) g, traceFun_mem_invariantRing g⟩

end Based

/-- The winding numbers of a based loop are the increments of a lift. -/
theorem windingEquiv_based (γ : C(Circle, FlatTorus 2)) (h : γ 1 = 0)
    (l : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (hl : ∀ u : unitInterval, γ (Circle.exp (2 * π * u)) = FlatTorus.proj (l u)) (m n : ℤ)
    (hmn : l 1 - l 0 = vec m n) (i : Fin 2) :
    FlatTorus.windingEquiv 2 (based γ h) i = Multiplicative.ofAdd (![m, n] i) := by
  refine (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1
    (((FundamentalGroup.circleLoop γ).cast h.symm h.symm).map
      (continuous_apply (A := fun _ : Fin 2 => AddCircle (1 : ℝ)) i))
    ⟨fun u => l u i, by fun_prop⟩ (fun u => ?_) _).2 ?_
  · exact (congrFun (hl u) i).symm
  · have h1 : (l 1 - l 0) i = vec m n i := by rw [hmn]
    show l 1 i = l 0 i + ((![m, n] i : ℤ) : ℝ) * 1
    fin_cases i <;> simp [vec] at h1 ⊢ <;> linarith

/-- The representation sending both generators of the fundamental group of the torus to
`diag(2, 1/2)`. -/
def sumRep : FundamentalGroup (FlatTorus 2) 0 →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  sl2DiagHom.comp ((zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp
    ((Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) 0 *
      Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) 1).comp
        (FlatTorus.windingEquiv 2).toMonoidHom))

/-- The trace of a based loop under that representation. -/
theorem trace_sumRep (γ : C(Circle, FlatTorus 2)) (h : γ 1 = 0)
    (l : C(unitInterval, EuclideanSpace ℝ (Fin 2)))
    (hl : ∀ u : unitInterval, γ (Circle.exp (2 * π * u)) = FlatTorus.proj (l u)) (m n : ℤ)
    (hmn : l 1 - l 0 = vec m n) :
    traceFun (Matrix.SpecialLinearGroup.coeMonoidHom) (based γ h) sumRep =
      (2 : ℂ) ^ (m + n) + ((2 : ℂ) ^ (m + n))⁻¹ := by
  refine (trace_sl2DiagHom _).trans ?_
  simp [windingEquiv_based γ h l hl m n hmn, zpowersHom_apply]

/-- The meridian as a loop. -/
abbrev meridianLoop : C(Circle, FlatTorus 2) := ⟨meridian, meridian.contMDiff.continuous⟩

/-- The longitude as a loop. -/
abbrev longitudeLoop : C(Circle, FlatTorus 2) := ⟨longitude, longitude.contMDiff.continuous⟩

/-- A line through the origin passes the origin at `1`. -/
theorem line_one (m n : ℤ) : (line m n 0).curve 1 = 0 := by
  rw [← Circle.exp_zero, Lift.curve_exp]
  simp [line, FlatTorus.proj_zero]

/-- The element of the meridian. -/
abbrev meridianElt : FundamentalGroup (FlatTorus 2) 0 := based meridianLoop (line_one 1 0)

/-- The element of the longitude. -/
abbrev longitudeElt : FundamentalGroup (FlatTorus 2) 0 := based longitudeLoop (line_one 0 1)

/-- A line through the origin has trace `2 ^ (m + n) + 2 ^ (-(m + n))`. -/
theorem trace_line (m n : ℤ) :
    traceFun (Matrix.SpecialLinearGroup.coeMonoidHom)
        (based ⟨(line m n 0).curve, (line m n 0).curve.contMDiff.continuous⟩ (line_one m n))
        sumRep = (2 : ℂ) ^ (m + n) + ((2 : ℂ) ^ (m + n))⁻¹ := by
  refine trace_sumRep _ _ ⟨fun u => (u : ℝ) • vec m n, by fun_prop⟩ (fun u => ?_) m n (by simp)
  refine ((line m n 0).curve_exp _).trans ?_
  simp [line, pi_ne_zero]

/-- The meridian and the longitude have trace `5/2`. -/
theorem trace_meridian_longitude :
    traceFun (Matrix.SpecialLinearGroup.coeMonoidHom) meridianElt sumRep = 5 / 2 ∧
      traceFun (Matrix.SpecialLinearGroup.coeMonoidHom) longitudeElt sumRep = 5 / 2 := by
  constructor <;> exact (trace_line _ _).trans (by norm_num)

/-- The product of two lines through the origin at the origin passes it at `1`. -/
theorem product_one (m n m' n' : ℤ) (s t : Circle) (hs : s = 1)
    (h : (line m n 0).curve s = (line m' n' 0).curve t) :
    productLoop (line m n 0).curve (line m' n' 0).curve s t h 1 = 0 := by
  have h1 : productLoop (line m n 0).curve (line m' n' 0).curve s t h 1 = (line m n 0).curve s := by
    have h2 := circleMapOfLoop_exp ((loopFrom (line m n 0).curve s).trans
      ((loopFrom (line m' n' 0).curve t).cast h h)) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    rwa [mul_zero, Circle.exp_zero, Path.extend_zero] at h2
  rw [h1, hs, line_one]

/-- The trace of the product of two lines through the origin is that of the sum of their
directions. -/
theorem trace_product_line (m n m' n' : ℤ)
    (h : (line m n 0).curve 1 = (line m' n' 0).curve 1) :
    traceFun (Matrix.SpecialLinearGroup.coeMonoidHom)
        (based (productLoop (line m n 0).curve (line m' n' 0).curve 1 1 h)
          (product_one m n m' n' 1 1 rfl h)) sumRep =
      (2 : ℂ) ^ (m + m' + (n + n')) + ((2 : ℂ) ^ (m + m' + (n + n')))⁻¹ := by
  refine trace_sumRep _ _
    ⟨fun u => min (2 * (u : ℝ)) 1 • vec m n + max (2 * (u : ℝ) - 1) 0 • vec m' n', by fun_prop⟩
    (fun u => ?_) (m + m') (n + n') ?_
  · rw [productLoop, circleMapOfLoop_exp _ u.2, Path.extend_apply _ u.2, Path.trans_apply]
    split_ifs with hu
    · replace hu : (u : ℝ) ≤ 1 / 2 := hu
      show (line m n 0).curve (1 * Circle.exp (2 * π * (2 * (u : ℝ)))) = FlatTorus.proj
        (min (2 * (u : ℝ)) 1 • vec m n + max (2 * (u : ℝ) - 1) 0 • vec m' n')
      rw [one_mul, Lift.curve_exp, min_eq_left (by linarith), max_eq_right (by linarith)]
      simp [line, pi_ne_zero]
    · replace hu : 1 / 2 < (u : ℝ) := not_le.1 hu
      show (line m' n' 0).curve (1 * Circle.exp (2 * π * (2 * (u : ℝ) - 1))) = FlatTorus.proj
        (min (2 * (u : ℝ)) 1 • vec m n + max (2 * (u : ℝ) - 1) 0 • vec m' n')
      rw [one_mul, Lift.curve_exp, min_eq_right (by linarith), max_eq_left (by linarith),
        add_comm ((1 : ℝ) • vec m n), show (1 : ℝ) = ((1 : ℤ) : ℝ) by simp, proj_add_smul_vec]
      simp [line, pi_ne_zero]
  · ext i
    fin_cases i <;> simp [vec] <;> norm_num

/-- The meridian and the longitude meet only at their parameters `1`. -/
theorem eq_one_of_meridian_eq_longitude {s t : Circle} (h : meridian s = longitude t) :
    s = 1 ∧ t = 1 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  obtain ⟨b, rfl⟩ := Circle.exp_surjective t
  rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
  obtain ⟨k, hk⟩ := h 0
  obtain ⟨l, hl⟩ := h 1
  simp [line, vec] at hk hl
  constructor
  · refine Circle.exp_eq_one.2 ⟨-k, ?_⟩
    push_cast
    field_simp at hk
    linarith
  · refine Circle.exp_eq_one.2 ⟨l, ?_⟩
    field_simp at hl
    linarith

/-- They do meet there. -/
theorem meridian_one_eq_longitude_one : meridian 1 = longitude 1 :=
  (line_one 1 0).trans (line_one 0 1).symm

/-- A line along an axis has no self crossing. -/
theorem axis_injective : Function.Injective meridian ∧ Function.Injective longitude := by
  constructor <;>
  · intro s t h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective s
    obtain ⟨b, rfl⟩ := Circle.exp_surjective t
    rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
    obtain ⟨k, hk⟩ := h 0
    obtain ⟨l, hl⟩ := h 1
    simp [line, vec] at hk hl
    first
      | (refine (Circle.exp_eq_exp.2 ⟨k, ?_⟩).symm; field_simp at hk; linarith)
      | (refine (Circle.exp_eq_exp.2 ⟨l, ?_⟩).symm; field_simp at hl; linarith)

/-- The velocities of the meridian and the longitude are independent. -/
theorem linearIndependent_circleVelocity (s t : Circle) :
    LinearIndependent ℝ ![circleVelocity meridian s, circleVelocity longitude t] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [circleVelocity_line, circleVelocity_line] at hab
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
  simp [vec, pi_ne_zero] at h0 h1
  exact ⟨h0, h1⟩

/-- The meridian and the longitude are in general position, in either order. -/
theorem meetsInGeneralPosition :
    MeetsInGeneralPosition meridian longitude ∧ MeetsInGeneralPosition longitude meridian := by
  have hm : ∀ s, circleVelocity meridian s ≠ 0 := fun s => by
    simpa using (linearIndependent_circleVelocity s 1).ne_zero 0
  have hl : ∀ t, circleVelocity longitude t ≠ 0 := fun t => by
    simpa using (linearIndependent_circleVelocity 1 t).ne_zero 1
  refine ⟨⟨hm, hl, ?_, fun s t _ => ⟨linearIndependent_circleVelocity s t,
      fun s' hs => axis_injective.1 hs, fun t' ht => axis_injective.2 ht⟩⟩,
    ⟨hl, hm, ?_, fun t s _ => ⟨LinearIndependent.pair_symm_iff.1 (linearIndependent_circleVelocity s t),
      fun t' ht => axis_injective.2 ht, fun s' hs => axis_injective.1 hs⟩⟩⟩
  · exact (Set.finite_singleton ((1 : Circle), (1 : Circle))).subset fun st hst =>
      Prod.ext (eq_one_of_meridian_eq_longitude hst).1 (eq_one_of_meridian_eq_longitude hst).2
  · exact (Set.finite_singleton ((1 : Circle), (1 : Circle))).subset fun st hst =>
      Prod.ext (eq_one_of_meridian_eq_longitude hst.symm).2
        (eq_one_of_meridian_eq_longitude hst.symm).1

/-- A sum over the crossings of the meridian and the longitude has one term. -/
theorem finsum_meridian_longitude {A : Type*} [AddCommMonoid A]
    (f : {st : Circle × Circle // meridian st.1 = longitude st.2} → A) :
    ∑ᶠ st, f st = f ⟨(1, 1), meridian_one_eq_longitude_one⟩ :=
  finsum_eq_single _ _ fun st hne => absurd (Subtype.ext (Prod.ext
    (eq_one_of_meridian_eq_longitude st.2).1 (eq_one_of_meridian_eq_longitude st.2).2)) hne

/-- A sum over the crossings in the other order has one term. -/
theorem finsum_longitude_meridian {A : Type*} [AddCommMonoid A]
    (f : {st : Circle × Circle // longitude st.1 = meridian st.2} → A) :
    ∑ᶠ st, f st = f ⟨(1, 1), meridian_one_eq_longitude_one.symm⟩ :=
  finsum_eq_single _ _ fun st hne => absurd (Subtype.ext (Prod.ext
    (eq_one_of_meridian_eq_longitude st.2.symm).2
    (eq_one_of_meridian_eq_longitude st.2.symm).1)) hne

/-- The sign of a crossing of two lines is that of the determinant of their directions. -/
theorem intersectionSign_line (m n m' n' : ℤ) (s t : Circle) :
    intersectionSign (FlatTorus.orientation 2) (line m n 0).curve (line m' n' 0).curve s t =
      (SignType.sign ((m : ℝ) * n' - n * m') : ℤ) := by
  have hpair : ∀ (p : FlatTorus 2) (v w : EuclideanSpace ℝ (Fin 2)),
      (Module.Ray.someVector ((FlatTorus.orientation 2).toFun p) (pair v w) : ℝ) =
        (v 0 * w 1 - v 1 * w 0) * Module.Ray.someVector ((FlatTorus.orientation 2).toFun p)
          (pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) :=
    fun p v w => alternatingMap_pair ((FlatTorus.orientation 2).toFun p).someVector v w
  show ((SignType.sign ((Module.Ray.someVector ((FlatTorus.orientation 2).toFun _))
    (pair (circleVelocity (line m n 0).curve s) (circleVelocity (line m' n' 0).curve t)) : ℝ) :
      SignType) : ℤ) = _
  rw [hpair, circleVelocity_line, circleVelocity_line, sign_mul,
    sign_pos (orientation_pos _), mul_one]
  simp only [PiLp.smul_apply, smul_eq_mul, vec_zero, vec_one]
  rw [show 1 / (2 * π) * (m : ℝ) * (1 / (2 * π) * (n' : ℝ)) -
      1 / (2 * π) * (n : ℝ) * (1 / (2 * π) * (m' : ℝ)) =
      (1 / (2 * π)) ^ 2 * ((m : ℝ) * n' - n * m') by ring, sign_mul, sign_pos (by positivity),
    one_mul]

/-- The sign of the meridian followed by the longitude is `1`, in the other order `-1`. -/
theorem intersectionSign_meridian_longitude (s t : Circle) :
    intersectionSign (FlatTorus.orientation 2) meridian longitude s t = 1 ∧
      intersectionSign (FlatTorus.orientation 2) longitude meridian t s = -1 := by
  constructor <;> rw [intersectionSign_line] <;> simp

/-- The elements chosen for the products at the crossings of two lines through the origin. -/
theorem product_one_of_meridian_eq_longitude
    (st : {st : Circle × Circle // meridian st.1 = longitude st.2}) :
    productLoop meridian longitude st.1.1 st.1.2 st.2 1 = 0 :=
  product_one 1 0 0 1 _ _ (eq_one_of_meridian_eq_longitude st.2).1 st.2

/-- The same in the other order. -/
theorem product_one_of_longitude_eq_meridian
    (st : {st : Circle × Circle // longitude st.1 = meridian st.2}) :
    productLoop longitude meridian st.1.1 st.1.2 st.2 1 = 0 :=
  product_one 0 1 1 0 _ _ (eq_one_of_meridian_eq_longitude st.2.symm).2 st.2

/-- Either product at the crossing has trace `17/4`. -/
theorem trace_product :
    traceFun (Matrix.SpecialLinearGroup.coeMonoidHom)
        (based (productLoop meridian longitude 1 1 meridian_one_eq_longitude_one)
          (product_one_of_meridian_eq_longitude ⟨(1, 1), meridian_one_eq_longitude_one⟩))
        sumRep = 17 / 4 ∧
      traceFun (Matrix.SpecialLinearGroup.coeMonoidHom)
        (based (productLoop longitude meridian 1 1 meridian_one_eq_longitude_one.symm)
          (product_one_of_longitude_eq_meridian ⟨(1, 1), meridian_one_eq_longitude_one.symm⟩))
        sumRep = 17 / 4 := by
  constructor
  · exact (trace_product_line 1 0 0 1 meridian_one_eq_longitude_one).trans (by norm_num)
  · exact (trace_product_line 0 1 1 0 meridian_one_eq_longitude_one.symm).trans (by norm_num)

end TorusCrossing

end CharacterVariety

end
