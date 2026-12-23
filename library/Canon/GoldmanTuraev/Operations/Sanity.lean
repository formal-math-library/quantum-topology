/-
Tests for Goldman's bracket and Turaev's cobrackets on a planar surface.
-/
import Canon.GoldmanTuraev.Operations
import Canon.Lemmas.GoldmanTuraev.FigureEightClass
import Canon.Lemmas.GoldmanTuraev.Geometry.CrossingFormulas
import Canon.Lemmas.GoldmanTuraev.Geometry.StandardSystem
import Canon.Lemmas.GoldmanTuraev.Completion.Quotients
import Canon.Lemmas.GoldmanTuraev.RotationNumber
import Canon.Lemmas.GoldmanTuraev.FigureEight

/-!
# Tests for the operations of loops

On a disc with one hole take the figure eight with the hole in its right lobe, which runs
clockwise around it, and a round circle around both.

* The self-crossing of the figure eight gives `|γ| ⊗ 1 - 1 ⊗ |γ|`, where `γ` runs clockwise around
  the hole; this is not zero, and it is zero modulo the pairs with a trivial loop.
* The figure eight has rotation number `0` and the round circle has not: it has `1`, and a half
  turn from a direction to the opposite one has `1/2`.  Turns add over adjoining parameters and
  change sign backwards; they are whole from a direction to itself and half of an odd number from
  one to the opposite one.
* A curve with a monogon of half a turn has rotation number `0` exactly when the rest has `-1/2`.
* So a framed cobracket takes this value on `|γ|`, though the clockwise circle in this class has no
  crossing; a cobracket kills the figure eight; a Goldman bracket kills two disjoint curves; and
  some linear maps fail each of the three.
* On a pair of pants with boundary loops `a`, `b` the bracket of `|a⁻¹b|` and `|ab⁻¹|` is
  `|a⁻¹bab⁻¹| - |a⁻¹b⁻¹ab|`, two different classes: the sign and the factor are fixed.
* There the cobrackets are `|a| ⊗ |b⁻¹| - |b⁻¹| ⊗ |a|` on `|ab⁻¹|`, not zero even modulo the
  pairs with a trivial loop: the sign and the order of the factors are fixed.
* Each of the three operations exists and is unique, and the framed cobracket lifts the other.
* `K|π|` has the classes as a basis and is `Kπ` modulo commutators: `|gh| = |hg|`, also where
  `gh ≠ hg`.  The pairs with a trivial loop are the kernel of `ϖ ⊗ ϖ`.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev.OperationsSanity

open scoped Manifold ContDiff TensorProduct
open Real

open PlanarSurface FigureEight

variable {K : Type*} [Field K]

/-- The class of the loop around the hole, in the span of the classes. -/
def hole (K : Type*) [Field K] : LoopModule K surface :=
  Finsupp.single (surface.holeClass 0) 1

/-- The trivial loop is the class of every constant curve in the interior at the base point. -/
theorem trivialLoop_eq {n : ℕ} (P : PlanarSurface n) :
    trivialLoop K P =
      Finsupp.single (Goldman.FreeLoopClass.mk (ContinuousMap.const Circle P.basePoint)) 1 :=
  congrArg (fun c => Finsupp.single c (1 : K))
    (Goldman.mk_eq_freeClassOf (Path.refl P.basePoint) (ContinuousMap.const Circle P.basePoint)
      fun _ => rfl).symm

/-- The trivial loop is not zero and differs from the loop around the hole. -/
theorem trivialLoop_ne : trivialLoop K surface ≠ 0 ∧ trivialLoop K surface ≠ hole K :=
  ⟨Finsupp.single_ne_zero.2 one_ne_zero,
    fun h => holeClass_ne_classOf_one (Finsupp.single_left_injective one_ne_zero h).symm⟩

/-- The product of two coordinates of an element of the square. -/
def coord (K : Type*) [Field K] (c d : Goldman.FreeLoopClass surface.carrier) :
    LoopModule K surface ⊗[K] LoopModule K surface →ₗ[K] K :=
  TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (Finsupp.lapply c) (Finsupp.lapply d))

/-- Pairs with a trivial loop are in the subspace. -/
theorem tmul_trivialLoop_mem (x : LoopModule K surface) :
    x ⊗ₜ[K] trivialLoop K surface ∈ trivialPairs K surface ∧
      trivialLoop K surface ⊗ₜ[K] x ∈ trivialPairs K surface :=
  ⟨Submodule.subset_span (.inr ⟨x, rfl⟩), Submodule.subset_span (.inl ⟨x, rfl⟩)⟩

/-- The pair of two loops around the hole is not in the subspace. -/
theorem hole_tmul_hole_notMem : hole K ⊗ₜ[K] hole K ∉ trivialPairs K surface := by
  intro h
  have hle : trivialPairs K surface ≤
      LinearMap.ker (coord K (surface.holeClass 0) (surface.holeClass 0)) := by
    refine Submodule.span_le.2 ?_
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;>
      simp only [coord, trivialLoop, SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul,
        LinearMap.compl₁₂_apply, Finsupp.lapply_apply, LinearMap.mul_apply',
        Finsupp.single_eq_of_ne holeClass_ne_classOf_one, mul_zero, zero_mul]
  have h0 := hle h
  simp [coord, hole] at h0

/-- The angle from `1` to `-1` and back is `π`. -/
theorem arcAngle_half : arcAngle 1 (Circle.exp π) = π ∧ arcAngle (Circle.exp π) 1 = π := by
  have hmod : toIcoMod Real.two_pi_pos 0 π = π :=
    (toIcoMod_eq_self Real.two_pi_pos).2 ⟨pi_pos.le, by linarith [pi_pos]⟩
  have h : ((Circle.exp π)⁻¹ : Circle) = Circle.exp π := by
    rw [← Circle.exp_neg, Circle.exp_eq_exp]
    exact ⟨-1, by push_cast; ring⟩
  constructor <;> simp [arcAngle, h, Complex.arg_neg_one, hmod]

/-- The part from `1` to `-1` is the right lobe, clockwise around the hole. -/
theorem interiorClass_rightLobe (h : eight 1 = eight (Circle.exp π)) :
    interiorClass (Goldman.circleMapOfLoop (arcLoop eight 1 (Circle.exp π) h)) =
      surface.holeClass 0 := by
  refine mk_rightLobe _ fun t => ?_
  show ((Goldman.circleMapOfLoop (arcLoop eight 1 (Circle.exp π) h))
    (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 2)) = _
  rw [Goldman.circleMapOfLoop_exp]
  show point (1 * Circle.exp (arcAngle 1 (Circle.exp π) * t)) = _
  rw [arcAngle_half.1, one_mul]

/-- The part from `-1` to `1` is null homotopic. -/
theorem interiorClass_leftLobe (h : eight (Circle.exp π) = eight 1) :
    interiorClass (Goldman.circleMapOfLoop (arcLoop eight (Circle.exp π) 1 h)) =
      surface.classOf 1 := by
  refine mk_leftLobe _ fun t => ?_
  show ((Goldman.circleMapOfLoop (arcLoop eight (Circle.exp π) 1 h))
    (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 2)) = _
  rw [Goldman.circleMapOfLoop_exp]
  show point (Circle.exp π * Circle.exp (arcAngle (Circle.exp π) 1 * t)) = _
  rw [arcAngle_half.2, ← Circle.exp_add]

/-- The crossing counts `+1` from `1` and `-1` back. -/
theorem sign_eight :
    Goldman.intersectionSign surface.orientation eight eight 1 (Circle.exp π) = 1 ∧
      Goldman.intersectionSign surface.orientation eight eight (Circle.exp π) 1 = -1 := by
  rw [intersectionSign_eq, intersectionSign_eq, velocity_one, velocity_neg_one]
  norm_num

/-- **The figure eight.** Its self-crossing gives `|γ| ⊗ 1 - 1 ⊗ |γ|` for the loop `γ` that runs
clockwise around the hole. -/
theorem selfCobracket_eight :
    selfCobracket K eight = hole K ⊗ₜ[K] trivialLoop K surface -
      trivialLoop K surface ⊗ₜ[K] hole K := by
  classical
  let a : {st : Circle × Circle // st.1 ≠ st.2 ∧ eight st.1 = eight st.2} :=
    ⟨(1, Circle.exp π), one_ne_exp_pi, eight_crossing⟩
  let b : {st : Circle × Circle // st.1 ≠ st.2 ∧ eight st.1 = eight st.2} :=
    ⟨(Circle.exp π, 1), one_ne_exp_pi.symm, eight_crossing.symm⟩
  have hab : a ≠ b := fun h => one_ne_exp_pi (congrArg (fun x => x.1.1) h)
  rw [selfCobracket, finsum_eq_finsetSum_of_support_subset _ (s := {a, b}), Finset.sum_pair hab]
  · simp only [a, b, sign_eight.1, sign_eight.2, interiorClass_rightLobe eight_crossing,
      interiorClass_leftLobe eight_crossing.symm, hole, trivialLoop]
    simp [sub_eq_add_neg]
  · intro st _
    rcases eq_or_crossing st.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h st.2.1
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
      exact .inl (Subtype.ext (Prod.ext h1 h2))
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact .inr (Subtype.ext (Prod.ext h1 h2))

/-- The value on the figure eight is not zero. -/
theorem selfCobracket_eight_ne_zero : selfCobracket K eight ≠ 0 := by
  intro h
  have h0 := congrArg (coord K (surface.holeClass 0) (surface.classOf 1)) h
  rw [selfCobracket_eight] at h0
  simp only [coord, hole, trivialLoop, map_sub, map_zero, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, Finsupp.lapply_apply, LinearMap.mul_apply', Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne holeClass_ne_classOf_one, mul_one, LinearMap.zero_apply, sub_zero, one_ne_zero]
    at h0

/-- A curve without double points has cobracket sum zero. -/
theorem selfCobracket_of_injective {n : ℕ} {P : PlanarSurface n}
    (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (hα : Function.Injective α) :
    selfCobracket K α = 0 :=
  haveI : IsEmpty {st : Circle × Circle // st.1 ≠ st.2 ∧ α st.1 = α st.2} :=
    ⟨fun st => st.2.1 (hα st.2.2)⟩
  finsum_of_isEmpty _

/-- The round circle is embedded. -/
theorem round_injective : Function.Injective FigureEight.round := by
  intro z w h
  have h0 := congrArg (fun p : surface.openPart => (p : EuclideanSpace ℝ (Fin 2)) 0) h
  have h1 := congrArg (fun p : surface.openPart => (p : EuclideanSpace ℝ (Fin 2)) 1) h
  simp [FigureEight.round] at h0 h1
  exact Circle.ext (Complex.ext h0 h1)

/-- The round circle has no self-crossing term. -/
theorem selfCobracket_round : selfCobracket K FigureEight.round = 0 :=
  selfCobracket_of_injective FigureEight.round round_injective

/-- The figure eight has rotation number `0`. -/
theorem eight_hasRotationNumberZero : HasRotationNumberZero eight := by
  have hslit : ∀ u : ℝ,
      (⟨sin u ^ 2 - cos u ^ 2, cos u⟩ : ℂ) ∈ Complex.slitPlane := fun u => by
    rcases eq_or_ne (cos u) 0 with h | h
    · left
      show 0 < sin u ^ 2 - cos u ^ 2
      nlinarith [sin_sq_add_cos_sq u]
    · exact .inr h
  refine hasRotationNumberZero_of_angle
    (φ := fun u => Complex.arg ⟨sin u ^ 2 - cos u ^ 2, cos u⟩ - π / 2) ?_ (fun u => ?_) fun u => ?_
  · refine Continuous.sub (continuous_iff_continuousAt.2 fun u =>
      (Complex.continuousAt_arg (hslit u)).comp (f := fun v : ℝ =>
        (⟨sin v ^ 2 - cos v ^ 2, cos v⟩ : ℂ)) ?_) continuous_const
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun v : ℝ => (sin v ^ 2 - cos v ^ 2, cos v))).continuousAt
  · simp
  · set w : ℂ := ⟨sin u ^ 2 - cos u ^ 2, cos u⟩ with hw
    refine ⟨‖w‖, norm_pos_iff.2 (Complex.slitPlane_ne_zero (hslit u)), ?_⟩
    rw [velocity_eight]
    ext i
    fin_cases i
    · simp [cos_sub_pi_div_two]
      rfl
    · simp [sin_sub_pi_div_two]
      rw [hw]
      ring

/-- The velocity of the round circle makes one turn. -/
theorem rotationNumber_round :
    rotationNumber (fun u => Goldman.circleVelocity FigureEight.round (Circle.exp u)) 0 (2 * π) =
      1 := by
  have h : ∀ u : ℝ, Goldman.circleVelocity FigureEight.round (Circle.exp u) =
      (3 / 2 : ℝ) • (!₂[cos (u + π / 2), sin (u + π / 2)] : EuclideanSpace ℝ (Fin 2)) := fun u => by
    rw [velocity_round]
    ext i
    fin_cases i <;> simp [cos_add_pi_div_two, sin_add_pi_div_two]
  have key := fun u => eq_norm_smul_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (h u)
  rw [rotationNumber_eq (φ := fun u => u + π / 2) two_pi_pos.le (fun t _ => (key t).2)
    ⟨by fun_prop, fun t _ => (key t).1⟩]
  field_simp
  ring

/-- A half turn, from a direction to the opposite one, has rotation number `1/2`. -/
theorem rotationNumber_halfTurn :
    rotationNumber (fun u => !₂[cos u, sin u]) 0 π = 1 / 2 := by
  have key := fun u : ℝ => eq_norm_smul_of_pos one_pos
    (x := (!₂[cos u, sin u] : EuclideanSpace ℝ (Fin 2))) (t := u) (one_smul ℝ _).symm
  rw [rotationNumber_eq (φ := fun u => u) pi_pos.le (fun t _ => (key t).2)
    ⟨continuousOn_id, fun t _ => (key t).1⟩]
  field_simp
  ring

/-- The angle chosen does not matter: every continuous angle of `v` gives the rotation number. -/
theorem rotationNumber_of_angle {v : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn φ (Set.Icc a b)) (h : ∀ u ∈ Set.Icc a b, ∃ r : ℝ, 0 < r ∧
      v u = r • (!₂[cos (φ u), sin (φ u)] : EuclideanSpace ℝ (Fin 2))) :
    rotationNumber v a b = (φ b - φ a) / (2 * π) :=
  rotationNumber_eq hab
    (fun t ht => let ⟨_, hr, e⟩ := h t ht; (eq_norm_smul_of_pos hr e).2)
    ⟨hc, fun t ht => let ⟨_, hr, e⟩ := h t ht; (eq_norm_smul_of_pos hr e).1⟩

/-- The turns add over adjoining parameters. -/
theorem rotationNumber_add {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hv : ContinuousOn v (Set.Icc a c)) (hne : ∀ t ∈ Set.Icc a c, v t ≠ 0) :
    rotationNumber v a b + rotationNumber v b c = rotationNumber v a c := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn (hab.trans hbc) hv hne
  have e : ∀ x y, x ≤ y → Set.Icc x y ⊆ Set.Icc a c →
      rotationNumber v x y = (φ y - φ x) / (2 * π) := fun x y hxy hs =>
    rotationNumber_eq hxy (fun t ht => hne t (hs ht))
      ⟨hφ.1.mono hs, fun t ht => hφ.2 t (hs ht)⟩
  rw [e a b hab (Set.Icc_subset_Icc le_rfl hbc), e b c hbc (Set.Icc_subset_Icc hab le_rfl),
    e a c (hab.trans hbc) subset_rfl]
  ring

/-- The velocity of the product of two arcs with the velocities `v` and `w`.  The arcs start in the
direction `ξ = (1, 0)` and end in the direction `-ξ`; between them the product makes a positive half
turn from `-ξ` to `ξ`. -/
def productVelocity (v w : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then v t else if t < 2 then -!₂[cos (π * (t - 1)), sin (π * (t - 1))] else w (t - 2)

/-- The rotation number of a product of arcs is the sum of their rotation numbers and `1 / 2`. -/
theorem rotationNumber_productVelocity {v w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv : ContinuousOn v (Set.Icc 0 1)) (hv₀ : ∀ t ∈ Set.Icc 0 1, v t ≠ 0)
    (hw : ContinuousOn w (Set.Icc 0 1)) (hw₀ : ∀ t ∈ Set.Icc 0 1, w t ≠ 0)
    (hv₁ : v 1 = -!₂[1, 0]) (hw₁ : w 0 = !₂[1, 0]) :
    rotationNumber (productVelocity v w) 0 3 =
      rotationNumber v 0 1 + rotationNumber w 0 1 + 1 / 2 := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn zero_le_one hv hv₀
  obtain ⟨ψ, hψ⟩ := exists_isAngleOn zero_le_one hw hw₀
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [EuclideanSpace.norm_eq]
  -- the angles at the ends of the half turn
  have ea := hφ.2 1 h1
  rw [hv₁, norm_neg, hn, one_smul] at ea
  have eb := hψ.2 0 h0
  rw [hw₁, hn, one_smul] at eb
  have ca : cos (φ 1) = -1 := by simpa using (congrArg (fun x => x 0) ea).symm
  have sa : sin (φ 1) = 0 := by simpa using (congrArg (fun x => x 1) ea).symm
  have cb : cos (ψ 0) = 1 := by simpa using (congrArg (fun x => x 0) eb).symm
  have sb : sin (ψ 0) = 0 := by simpa using (congrArg (fun x => x 1) eb).symm
  let χ : ℝ → ℝ := fun t => if t ≤ 1 then φ t else if t < 2 then φ 1 + π * (t - 1) else
    ψ (t - 2) + (φ 1 + π - ψ 0)
  have hχ : ContinuousOn χ (Set.Icc 0 3) := by
    have e : Set.Icc (0 : ℝ) 3 = Set.Icc 0 1 ∪ Set.Icc 1 2 ∪ Set.Icc 2 3 := by
      rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [e]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc
      isClosed_Icc) ?_ (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    · exact hφ.1.congr fun t ht => if_pos ht.2
    · refine (Continuous.continuousOn (f := fun t => φ 1 + π * (t - 1)) (by fun_prop)).congr
        fun t ht => ?_
      obtain rfl | h := ht.1.eq_or_lt
      · simp [χ]
      · obtain rfl | h' := ht.2.eq_or_lt
        · simp only [χ, if_neg h.not_ge, lt_irrefl, if_false, sub_self]
          ring
        · simp only [χ, if_neg h.not_ge, if_pos h']
    · have hs : ContinuousOn (fun t : ℝ => t - 2) (Set.Icc 2 3) := by fun_prop
      refine ((hψ.1.comp hs fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).add
        (continuousOn_const (c := φ 1 + π - ψ 0))).congr fun t ht => ?_
      simp only [χ, if_neg (show ¬ t ≤ 1 by linarith [ht.1]), if_neg ht.1.not_gt]
      rfl
  rw [rotationNumber_of_angle (φ := χ) (by norm_num) hχ fun t ht => ?_,
    rotationNumber_eq zero_le_one hv₀ hφ, rotationNumber_eq zero_le_one hw₀ hψ]
  · have : χ 3 = ψ 1 + (φ 1 + π - ψ 0) := by norm_num [χ]
    have : χ 0 = φ 0 := by norm_num [χ]
    rw [‹χ 3 = _›, ‹χ 0 = _›]
    field_simp
    ring
  · rcases le_or_gt t 1 with h | h
    · exact ⟨_, norm_pos_iff.2 (hv₀ t ⟨ht.1, h⟩), by
        simpa only [productVelocity, χ, if_pos h] using hφ.2 t ⟨ht.1, h⟩⟩
    · rcases lt_or_ge t 2 with h' | h'
      · refine ⟨1, one_pos, ?_⟩
        simp only [productVelocity, χ, if_neg h.not_ge, if_pos h', one_smul]
        ext i
        fin_cases i <;> simp [cos_add, sin_add, ca, sa]
      · have hm : t - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        refine ⟨_, norm_pos_iff.2 (hw₀ _ hm), ?_⟩
        simp only [productVelocity, χ, if_neg h.not_ge, if_neg h'.not_gt]
        have c : cos (φ 1 + π - ψ 0) = 1 := by simp [cos_sub, cos_add, sin_add, ca, sa, cb, sb]
        have s : sin (φ 1 + π - ψ 0) = 0 := by simp [sin_sub, cos_add, sin_add, ca, sa, cb, sb]
        rw [cos_add, sin_add, c, s]
        simpa using hψ.2 _ hm

/-- From `b` back to `a` a field turns the other way. -/
theorem rotationNumber_reverse (v : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    rotationNumber v b a = -rotationNumber v a b := by
  unfold rotationNumber
  rw [Set.uIcc_comm b a]
  split_ifs
  exacts [by ring, neg_zero.symm]

/-- A field that vanishes somewhere between the parameters has no angle there, so its rotation number
is `0`, even if it rests a while and then points the other way. -/
theorem rotationNumber_of_eq_zero {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b u : ℝ}
    (hu : u ∈ Set.uIcc a b) (h : v u = 0) : rotationNumber v a b = 0 := by
  refine dif_neg fun ⟨φ, _, hφ⟩ => ?_
  obtain ⟨r, hr, e⟩ := hφ u hu
  have h0 : cos (φ u) = 0 := by simpa [h, hr.ne'] using (congrArg (fun w => w 0) e).symm
  have h1 : sin (φ u) = 0 := by simpa [h, hr.ne'] using (congrArg (fun w => w 1) e).symm
  simpa [h0, h1] using sin_sq_add_cos_sq (φ u)

/-- A quarter turn that starts at the upward direction has rotation number `1/4`. -/
theorem rotationNumber_quarterTurn :
    rotationNumber (fun u => !₂[cos u, sin u]) (π / 2) π = 1 / 4 := by
  have key := fun u : ℝ => eq_norm_smul_of_pos one_pos
    (x := (!₂[cos u, sin u] : EuclideanSpace ℝ (Fin 2))) (t := u) (one_smul ℝ _).symm
  rw [rotationNumber_eq (φ := fun u => u) (by linarith [pi_pos]) (fun t _ => (key t).2)
    ⟨continuousOn_id, fun t _ => (key t).1⟩]
  field_simp
  ring

/-- From a direction to a positive multiple of itself the turns are whole, and to a negative
multiple they are in `1/2 + ℤ`: the source's values of the rotation number. -/
theorem rotationNumber_values {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b r : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, v t ≠ 0) (hr : 0 < r) :
    (v b = r • v a → ∃ k : ℤ, rotationNumber v a b = k) ∧
      (v b = -(r • v a) → ∃ k : ℤ, rotationNumber v a b = k + 1 / 2) := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn hab hv hne
  rw [rotationNumber_eq hab hne hφ]
  have ha := hφ.2 a (Set.left_mem_Icc.2 hab)
  have hb := hφ.2 b (Set.right_mem_Icc.2 hab)
  have hpos := norm_pos_iff.2 (hne a (Set.left_mem_Icc.2 hab))
  have hdir : ∀ t, v b = (r * ‖v a‖) • (!₂[cos t, sin t] : EuclideanSpace ℝ (Fin 2)) →
      ∃ k : ℤ, φ b = t + k * (2 * π) := fun t e => by
    have h := (eq_norm_smul_of_pos (mul_pos hr hpos) e).1
    have hd := smul_right_injective (EuclideanSpace ℝ (Fin 2))
      (norm_pos_iff.2 (hne b (Set.right_mem_Icc.2 hab))).ne' (hb.symm.trans h)
    have hc : cos (φ b) = cos t := by simpa using congrArg (fun w => w 0) hd
    have hs : sin (φ b) = sin t := by simpa using congrArg (fun w => w 1) hd
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by linarith⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := hdir (φ a) (by rw [h]; conv_lhs => rw [ha, smul_smul])
    exact ⟨k, by rw [hk]; field_simp; ring⟩
  · obtain ⟨k, hk⟩ := hdir (φ a + π) (by
      rw [h]
      conv_lhs => rw [ha, smul_smul, ← smul_neg]
      congr 1
      ext i
      fin_cases i <;> simp)
    exact ⟨k, by rw [hk]; field_simp; ring⟩

/-- The round circle does not have rotation number `0`. -/
theorem round_not_hasRotationNumberZero : ¬HasRotationNumberZero FigureEight.round := fun h =>
  one_ne_zero (rotationNumber_round.symm.trans h.2)

/-- A constant curve does not have rotation number `0`, as it is not immersed. -/
theorem const_not_hasRotationNumberZero (x : surface.openPart) :
    ¬HasRotationNumberZero (ContMDiffMap.const x : C^∞⟮𝓡 1, Circle; 𝓡 2, surface.openPart⟯) :=
  fun h => h.1 1 (DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)) _)

/-- The source's closing: a curve cut into an arc and a monogon, which makes a half turn, has
rotation number `0` exactly when the arc has rotation number `-1/2`. -/
theorem hasRotationNumberZero_iff_arc {n : ℕ} {P : PlanarSurface n}
    {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯} (hα : ∀ z, Goldman.circleVelocity α z ≠ 0) {m : ℝ}
    (hm : m ∈ Set.Icc 0 (2 * π))
    (hmon : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) m (2 * π) = 1 / 2) :
    HasRotationNumberZero α ↔
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 m = -(1 / 2) := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn two_pi_pos.le (continuous_planeVel α).continuousOn
    fun t _ => hα (Circle.exp t)
  have e : ∀ a b, a ≤ b → Set.Icc a b ⊆ Set.Icc 0 (2 * π) →
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) a b =
        (φ b - φ a) / (2 * π) := fun a b hab hs =>
    rotationNumber_eq hab (fun t _ => hα _) ⟨hφ.1.mono hs, fun t ht => hφ.2 t (hs ht)⟩
  have hsum : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * π) =
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 m +
        rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) m (2 * π) := by
    rw [e _ _ two_pi_pos.le subset_rfl, e _ _ hm.1 (Set.Icc_subset_Icc le_rfl hm.2),
      e _ _ hm.2 (Set.Icc_subset_Icc hm.1 le_rfl)]
    ring
  refine ⟨fun h => ?_, fun h => ⟨hα, ?_⟩⟩
  · linarith [h.2]
  · linarith

/-- A framed cobracket gives `|γ| ⊗ 1 - 1 ⊗ |γ|` on the figure eight. -/
theorem framed_eight (δ : LoopModule K surface →ₗ[K] LoopModule K surface ⊗[K] LoopModule K surface)
    (hδ : IsFramedTuraevCobracket K δ) :
    δ (Finsupp.single (interiorClass ⟨eight, eight.contMDiff.continuous⟩) 1) =
      hole K ⊗ₜ[K] trivialLoop K surface - trivialLoop K surface ⊗ₜ[K] hole K :=
  (hδ eight eight_generic eight_hasRotationNumberZero).trans selfCobracket_eight

/-- The zero map is not a framed cobracket. -/
theorem zero_not_framed :
    ¬IsFramedTuraevCobracket K
      (0 : LoopModule K surface →ₗ[K] LoopModule K surface ⊗[K] LoopModule K surface) :=
  fun h => selfCobracket_eight_ne_zero
    ((h eight eight_generic eight_hasRotationNumberZero).symm.trans (by simp))

/-- A cobracket kills the figure eight, whose left lobe is trivial. -/
theorem turaev_eight (δ : LoopModule K surface →ₗ[K]
      (LoopModule K surface ⊗[K] LoopModule K surface) ⧸ trivialPairs K surface)
    (hδ : IsTuraevCobracket K δ) :
    δ (Finsupp.single (interiorClass ⟨eight, eight.contMDiff.continuous⟩) 1) = 0 := by
  rw [hδ eight eight_generic, selfCobracket_eight, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact sub_mem (tmul_trivialLoop_mem _).1 (tmul_trivialLoop_mem _).2

/-- The map with the value `|γ| ⊗ |γ|` on every class is not a cobracket. -/
theorem const_not_turaev :
    ¬IsTuraevCobracket K (Finsupp.linearCombination K fun _ : Goldman.FreeLoopClass surface.carrier =>
      (trivialPairs K surface).mkQ (hole K ⊗ₜ[K] hole K)) := by
  intro h
  have h0 := turaev_eight _ h
  rw [Finsupp.linearCombination_single, one_smul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h0
  exact hole_tmul_hole_notMem h0

/-- The figure eight and the round circle do not meet. -/
theorem eight_ne_round (s t : Circle) : eight s ≠ FigureEight.round t := by
  intro h
  have hp : point s = (FigureEight.round t : EuclideanSpace ℝ (Fin 2)) := congrArg Subtype.val h
  have h0 : (s : ℂ).im = 3 / 2 * (t : ℂ).re := by
    simpa [point, FigureEight.round] using congrArg (fun p => p 0) hp
  have h1 : (s : ℂ).im * (s : ℂ).re = 3 / 2 * (t : ℂ).im := by
    simpa [point, FigureEight.round] using congrArg (fun p => p 1) hp
  have hs := Circle.normSq_coe s
  have ht := Circle.normSq_coe t
  rw [Complex.normSq_apply] at hs ht
  have e : ((s : ℂ).re * (s : ℂ).re) * ((s : ℂ).re * (s : ℂ).re) = -(5 / 4) := by
    have e0 : (s : ℂ).im * (s : ℂ).im = 9 / 4 * ((t : ℂ).re * (t : ℂ).re) := by rw [h0]; ring
    have e1 : (s : ℂ).im * (s : ℂ).im * ((s : ℂ).re * (s : ℂ).re) =
        9 / 4 * ((t : ℂ).im * (t : ℂ).im) := by
      calc _ = ((s : ℂ).im * (s : ℂ).re) * ((s : ℂ).im * (s : ℂ).re) := by ring
        _ = _ := by rw [h1]; ring
    linear_combination -e0 - e1 - 9 / 4 * ht + (1 + (s : ℂ).re * (s : ℂ).re) * hs
  nlinarith [mul_self_nonneg ((s : ℂ).re * (s : ℂ).re)]

/-- The figure eight and the round circle are a generic pair. -/
theorem eight_round_generic : Goldman.IsGenericPair eight FigureEight.round := by
  refine ⟨fun s => ?_, fun t => ?_, fun p => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective s
    exact velocity_ne_zero a
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective t
    rw [velocity_round]
    intro h
    have h0 : sin a = 0 := by simpa using congrArg (fun q => q 0) h
    have h1 : cos a = 0 := by simpa using congrArg (fun q => q 1) h
    nlinarith [sin_sq_add_cos_sq a]
  · rcases Set.eq_empty_or_nonempty (Sum.elim eight FigureEight.round ⁻¹' {p}) with h | ⟨x, hx⟩
    · simp [h]
    cases x with
    | inl s =>
      refine (Set.encard_le_encard (t := Sum.inl '' (eight ⁻¹' {p})) fun y hy => ?_).trans
        ((Set.encard_image_le _ _).trans (eight_generic.encard_fiber_le p))
      cases y with
      | inl s' => exact ⟨s', hy, rfl⟩
      | inr t => exact absurd (hx.trans (Eq.symm hy)) (eight_ne_round s t)
    | inr t =>
      refine (Set.encard_le_encard (t := {Sum.inr t}) fun y hy => ?_).trans (by simp)
      cases y with
      | inl s => exact absurd (hy.trans (Eq.symm hx)) (eight_ne_round s t)
      | inr t' => exact congrArg Sum.inr (round_injective (hy.trans (Eq.symm hx)))
  · rintro (s | s) (t | t) hne h
    · rcases eq_or_crossing h with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (congrArg Sum.inl e) hne
      all_goals
        rw [LinearIndependent.pair_iff]
        intro a b hab
        simp only [Sum.elim_inl, velocity_one, velocity_neg_one] at hab
        have h0 := congrArg (fun q => q 0) hab
        have h1 := congrArg (fun q => q 1) hab
        simp at h0 h1
        exact ⟨by linarith, by linarith⟩
    · exact absurd h (eight_ne_round s t)
    · exact absurd h.symm (eight_ne_round t s)
    · exact absurd (congrArg Sum.inr (round_injective h)) hne

/-- A Goldman bracket kills two curves that do not meet. -/
theorem goldman_eight_round
    (br : LoopModule K surface →ₗ[K] LoopModule K surface →ₗ[K] LoopModule K surface)
    (hbr : IsGoldmanBracket K br) :
    br (Finsupp.single (interiorClass ⟨eight, eight.contMDiff.continuous⟩) 1)
      (Finsupp.single (interiorClass ⟨FigureEight.round, FigureEight.round.contMDiff.continuous⟩) 1) = 0 := by
  have : IsEmpty {st : Circle × Circle // eight st.1 = FigureEight.round st.2} :=
    ⟨fun st => eight_ne_round _ _ st.2⟩
  rw [hbr eight FigureEight.round eight_round_generic]
  simp [Goldman.loopBracket, finsum_of_isEmpty]

/-- The bracket with the value `|γ|` on every pair is not a Goldman bracket. -/
theorem const_not_goldman :
    ¬IsGoldmanBracket K (Finsupp.linearCombination K fun _ : Goldman.FreeLoopClass surface.carrier =>
      Finsupp.linearCombination K fun _ : Goldman.FreeLoopClass surface.carrier => hole K) := by
  intro h
  have h0 := goldman_eight_round _ h
  simp [hole] at h0

/-- A free class forgets the base point: `|gh| = |hg|`. -/
theorem classOf_mul_swap {n : ℕ} (P : PlanarSurface n) (g h : P.Pi) :
    (Finsupp.single (P.classOf (g * h)) 1 : LoopModule K P) =
      Finsupp.single (P.classOf (h * g)) 1 := by
  rw [classOf_mul_comm]

/-- In a standard system of a pair of pants `ab ≠ ba` in `π`, though `|ab| = |ba|`. -/
theorem mul_ne_swap (P : PlanarSurface 2) (γ : Fin 2 → P.Pi) (hγ : P.IsStandardSystem γ) :
    γ 0 * γ 1 ≠ γ 1 * γ 0 ∧
      (Finsupp.single (P.classOf (γ 0 * γ 1)) 1 : LoopModule K P) =
        Finsupp.single (P.classOf (γ 1 * γ 0)) 1 := by
  refine ⟨fun h => ?_, classOf_mul_swap P _ _⟩
  have h' : FreeGroup.of (0 : Fin 2) * .of 1 = .of 1 * .of 0 := hγ.1.1 <| by
    simpa only [map_mul, FreeGroup.lift_apply_of] using h
  exact absurd h' (by decide)

/-- The span of the classes is everything. -/
theorem span_classes {n : ℕ} (P : PlanarSurface n) :
    Submodule.span K (Set.range fun c => (Finsupp.single c 1 : LoopModule K P)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single c r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- The generators are the free classes: those of the closed
curves drawn in the interior span everything. -/
theorem span_interiorClass {n : ℕ} (P : PlanarSurface n) :
    Submodule.span K (Set.range fun c : C(Circle, P.openPart) =>
      (Finsupp.single (interiorClass c) 1 : LoopModule K P)) = ⊤ := by
  rw [eq_top_iff, ← span_classes (K := K) P, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, rfl⟩ := exists_interiorClass_eq P x
  exact Submodule.subset_span ⟨c, rfl⟩

/-- Two free classes with the same basis element are equal: no more is identified. -/
theorem loopGen_injective {n : ℕ} (P : PlanarSurface n) (x y : Goldman.FreeLoopClass P.carrier)
    (h : loopGen K P x = loopGen K P y) : x = y :=
  Finsupp.single_left_injective one_ne_zero h

/-- On a disc `K|π|` is a line: there is one class, with one coefficient. -/
theorem card_loopModule_disc (P : PlanarSurface 0) : Nat.card (LoopModule K P) = Nat.card K := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  have : Subsingleton P.Pi := hγ.1.2.subsingleton
  have : Subsingleton (Goldman.FreeLoopClass P.carrier) := P.classOf_surjective.subsingleton
  have : Unique (Goldman.FreeLoopClass P.carrier) := uniqueOfSubsingleton (P.classOf 1)
  exact Nat.card_congr (Finsupp.equivFunOnFinite.trans (Equiv.funUnique _ K))

/-- The span of the classes is the group algebra modulo its commutators. -/
theorem exists_quotient_equiv {n : ℕ} (P : PlanarSurface n) :
    ∃ e : (MonoidAlgebra K P.Pi ⧸
        Submodule.span K {z | ∃ a b : MonoidAlgebra K P.Pi, z = a * b - b * a}) ≃ₗ[K]
          LoopModule K P,
      ∀ g, e (Submodule.Quotient.mk (MonoidAlgebra.of K P.Pi g)) =
        Finsupp.single (P.classOf g) 1 :=
  exists_quotient_equiv_loopModule K P

/-- The pairs with a trivial loop are the kernel of `ϖ ⊗ ϖ`, for `ϖ` the projection of `K|π|`
onto `K|π|/K1`. -/
theorem trivialPairs_eq_ker {n : ℕ} (P : PlanarSurface n) :
    trivialPairs K P = LinearMap.ker (TensorProduct.map
      (Submodule.span K {trivialLoop K P}).mkQ (Submodule.span K {trivialLoop K P}).mkQ) :=
  trivialPairs_eq_ker_map_mkQ K P

/-- There is exactly one Goldman bracket. -/
theorem existsUnique_goldman [CharZero K] {n : ℕ} (P : PlanarSurface n) :
    ∃! br, IsGoldmanBracket (P := P) K br := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, -, hbr, hU, -⟩ := exists_operations K hγ
  exact ⟨br, hbr, hU⟩

/-- There is exactly one framed cobracket and exactly one cobracket; the first lifts the second,
`(ϖ ⊗ ϖ) ∘ δ⁺ = δ ∘ ϖ`, and both kill the trivial loop. -/
theorem existsUnique_cobrackets [CharZero K] {n : ℕ} (P : PlanarSurface n) :
    (∃! δ, IsFramedTuraevCobracket (P := P) K δ) ∧ (∃! δ, IsTuraevCobracket (P := P) K δ) ∧
      ∀ δ δ', IsFramedTuraevCobracket (P := P) K δ → IsTuraevCobracket K δ' →
        (trivialPairs K P).mkQ ∘ₗ δ = δ' ∧ δ (trivialLoop K P) = 0 ∧
          δ' (trivialLoop K P) = 0 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, δ₀, -, -, hδ₀, hU, h0, hT, hTU, -⟩ := exists_operations K hγ
  refine ⟨⟨δ₀, hδ₀, hU⟩, ⟨_, hT, hTU⟩, fun δ δ' hδ hδ' => ?_⟩
  rw [hU δ hδ, hTU δ' hδ']
  exact ⟨rfl, h0, by rw [LinearMap.comp_apply, h0, map_zero]⟩

/-- **The framed cobracket of the loop around the hole.** On a disc with one hole the framed
cobracket has the value `|γ| ⊗ 1 - 1 ⊗ |γ|` on the clockwise loop `γ` around the hole.  It is read
on the figure eight, of rotation number `0`; the clockwise circle in the same class has rotation
number `-1` and no crossing. -/
theorem exists_framed_hole [CharZero K] :
    ∃ δ, IsFramedTuraevCobracket (P := surface) K δ ∧
      δ (hole K) = hole K ⊗ₜ[K] trivialLoop K surface - trivialLoop K surface ⊗ₜ[K] hole K := by
  obtain ⟨δ, hδ, -⟩ := (existsUnique_cobrackets (K := K) surface).1
  refine ⟨δ, hδ, (congrArg (fun c => δ (Finsupp.single c 1)) ?_).trans (framed_eight δ hδ)⟩
  exact (mk_eight _ fun _ => rfl).symm

/-- **Cobrackets that are not zero.** On a pair of pants the framed cobracket has the value
`|a| ⊗ |b⁻¹| - |b⁻¹| ⊗ |a|` on `|ab⁻¹|`, some generic curve of rotation number `0` has this sum
of crossings, and the value is not zero modulo the pairs with a trivial loop. -/
theorem exists_cobracket_value [CharZero K] (P : PlanarSurface 2) :
    ∃ γ : Fin 2 → P.Pi, P.IsStandardSystem γ ∧ ∃ v : LoopModule K P ⊗[K] LoopModule K P,
      v = Finsupp.single (P.classOf (γ 0)) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 1)⁻¹) 1 -
        Finsupp.single (P.classOf (γ 1)⁻¹) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 0)) 1 ∧
      v ∉ trivialPairs K P ∧
      (∃ δ, IsFramedTuraevCobracket (P := P) K δ ∧
        δ (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) = v) ∧
      (∃ δ, IsTuraevCobracket (P := P) K δ ∧
        δ (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) = (trivialPairs K P).mkQ v) ∧
      ∃ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α ∧ HasRotationNumberZero α ∧
        interiorClass ⟨α, α.contMDiff.continuous⟩ = P.classOf (γ 0 * (γ 1)⁻¹) ∧
        selfCobracket K α = v := by
  classical
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, δ₀, -, -, hδ₀, -, -, hT, -, -, hval⟩ := exists_operations K hγ
  set A : FreeGroup (Fin 2) := .of 0 with hA
  set B : FreeGroup (Fin 2) := (.of 1)⁻¹ with hB
  set c := classMap (P := P) (FreeGroup.lift γ) with hc
  have hcm : ∀ a, c (ConjClasses.mk a) = P.classOf (FreeGroup.lift γ a) := fun _ => rfl
  have hinj : Function.Injective c := (classMap_bijective hγ.1 P.classOf_surjective).1
  have hv : δ₀ (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) =
      Finsupp.single (P.classOf (γ 0)) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 1)⁻¹) 1 -
        Finsupp.single (P.classOf (γ 1)⁻¹) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 0)) 1 := by
    have h := hval (Gap.wordClass [((0 : Fin 2), true), (1, false)])
    rw [Gap.classCobracket_wordClass] at h
    have hb : Gap.cobracket K [((0 : Fin 2), true), (1, false)] =
        Finsupp.single (ConjClasses.mk A, ConjClasses.mk B) 1 -
          Finsupp.single (ConjClasses.mk B, ConjClasses.mk A) 1 := by
      simp [Gap.cobracket, Gap.exponentSum, Fin.sum_univ_two, Gap.linking, Gap.gapStart,
        Gap.gapEnd, Gap.entry, Gap.exit, Gap.between, Gap.wordClass, sub_eq_add_neg]
      rfl
    rw [hb, map_sub, classPairs, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul, hcm, hcm,
      show Gap.wordClass [((0 : Fin 2), true), (1, false)] = ConjClasses.mk (A * B) from rfl,
      hcm] at h
    simpa [hA, hB, map_mul, map_inv, FreeGroup.lift_apply_of] using h
  refine ⟨γ, hγ, _, rfl, fun hmem => ?_, ⟨δ₀, hδ₀, hv⟩, ⟨_, hT, ?_⟩, ?_⟩
  · let q : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift fun _ => .ofAdd 1
    have hne : ∀ a b, q a ≠ q b → c (ConjClasses.mk a) ≠ c (ConjClasses.mk b) := fun a b h e =>
      h (isConj_iff_eq.1 (q.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 (hinj e))))
    have hA1 : P.classOf (γ 0) ≠ P.classOf 1 := by
      simpa [hcm] using hne (.of 0) 1 (by simp [q])
    have hB1 : P.classOf (γ 1)⁻¹ ≠ P.classOf 1 := by
      simpa [hcm] using hne (.of 1)⁻¹ 1 (by simp [q])
    have hAB : P.classOf (γ 0) ≠ P.classOf (γ 1)⁻¹ := by
      simpa [hcm] using hne (.of 0) (.of 1)⁻¹ (by decide)
    let f : LoopModule K P ⊗[K] LoopModule K P →ₗ[K] K := TensorProduct.lift ((LinearMap.mul K K).compl₁₂
      (Finsupp.lapply (P.classOf (γ 0))) (Finsupp.lapply (P.classOf (γ 1)⁻¹)))
    have hle : trivialPairs K P ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;>
        simp only [f, trivialLoop, SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul,
          LinearMap.compl₁₂_apply, Finsupp.lapply_apply, LinearMap.mul_apply',
          Finsupp.single_eq_of_ne hA1, Finsupp.single_eq_of_ne hB1, mul_zero, zero_mul]
    have h0 := hle hmem
    simp [f, Finsupp.single_eq_of_ne hAB, Finsupp.single_eq_of_ne hAB.symm] at h0
  · rw [LinearMap.comp_apply, hv]
  · obtain ⟨α, hα, hrot, hcl⟩ :=
      exists_isGenericImmersion_hasRotationNumberZero (P := P) (P.classOf (γ 0 * (γ 1)⁻¹))
    exact ⟨α, hα, hrot, hcl, by rw [← hδ₀ α hα hrot, hcl, hv]⟩

/-- The two commutators in the value of the bracket are not conjugate: in a group of
permutations of nine points they go to inverse central elements of order three. -/
theorem not_isConj_commutators :
    ¬IsConj (FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true), (1, false)])
      (FreeGroup.mk [((0 : Fin 2), false), (1, false), (0, true), (1, true)]) := by
  let A : Equiv.Perm (ZMod 3 × ZMod 3) :=
    ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), fun p => by simp, fun p => by simp⟩
  let B : Equiv.Perm (ZMod 3 × ZMod 3) :=
    ⟨fun p => (p.1, p.2 + p.1), fun p => (p.1, p.2 - p.1), fun p => by simp, fun p => by simp⟩
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (ZMod 3 × ZMod 3) := FreeGroup.lift ![A, B]
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  set z := φ (FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true), (1, false)])
  have hz : (MulAut.conj z).toMonoidHom.comp φ = φ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> decide +revert
  have hcz : z * φ c * z⁻¹ = φ c := DFunLike.congr_fun hz c
  have h2 : z = φ (FreeGroup.mk [((0 : Fin 2), false), (1, false), (0, true), (1, true)]) := by
    rw [← hc, map_mul, map_mul, map_inv]
    show z = φ c * z * (φ c)⁻¹
    conv_rhs => enter [1]; rw [show φ c * z = z * φ c by
      calc φ c * z = z * φ c * z⁻¹ * z := by rw [hcz]
        _ = z * φ c := inv_mul_cancel_right _ _]
    rw [mul_inv_cancel_right]
  exact absurd (congrArg (fun e => e (0, 0)) h2) (by decide)

/-- **A value that is not zero.** Every pair of pants has a standard system and a Goldman bracket
with `[|a⁻¹b|, |ab⁻¹|] = |a⁻¹bab⁻¹| - |a⁻¹b⁻¹ab| ≠ 0`, and some generic pair of curves in the
two classes has this signed sum of crossings. -/
theorem exists_goldman_value [CharZero K] (P : PlanarSurface 2) :
    ∃ γ : Fin 2 → P.Pi, P.IsStandardSystem γ ∧
      ∃ br, IsGoldmanBracket K br ∧
        br (Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1)) 1)
            (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) =
          Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1 * γ 0 * (γ 1)⁻¹)) 1 -
            Finsupp.single (P.classOf ((γ 0)⁻¹ * (γ 1)⁻¹ * γ 0 * γ 1)) 1 ∧
        P.classOf ((γ 0)⁻¹ * γ 1 * γ 0 * (γ 1)⁻¹) ≠
          P.classOf ((γ 0)⁻¹ * (γ 1)⁻¹ * γ 0 * γ 1) ∧
        ∃ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, Goldman.IsGenericPair α β ∧
          interiorClass ⟨α, α.contMDiff.continuous⟩ = P.classOf ((γ 0)⁻¹ * γ 1) ∧
          interiorClass ⟨β, β.contMDiff.continuous⟩ = P.classOf (γ 0 * (γ 1)⁻¹) ∧
          ((Goldman.loopBracket P.orientation α β).sum fun c k => (k : K) • Finsupp.single
              (Quotient.map (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
                (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) (1 : K)) =
            Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1 * γ 0 * (γ 1)⁻¹)) 1 -
              Finsupp.single (P.classOf ((γ 0)⁻¹ * (γ 1)⁻¹ * γ 0 * γ 1)) 1 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, -, hbr, -, -, -, -, -, -, hval, -⟩ := exists_operations K hγ
  have hc : ∀ w : List (Gap.Letter 2), classMap (FreeGroup.lift γ) (Gap.wordClass w) =
      P.classOf (FreeGroup.lift γ (FreeGroup.mk w)) := fun _ => rfl
  have e₁ : FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true), (1, false)] =
      (.of 0)⁻¹ * .of 1 * .of 0 * (.of 1)⁻¹ := rfl
  have e₂ : FreeGroup.mk [((0 : Fin 2), false), (1, false), (0, true), (1, true)] =
      (.of 0)⁻¹ * (.of 1)⁻¹ * .of 0 * .of 1 := rfl
  have hvalue : br (Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1)) 1)
      (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) =
      Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1 * γ 0 * (γ 1)⁻¹)) 1 -
        Finsupp.single (P.classOf ((γ 0)⁻¹ * (γ 1)⁻¹ * γ 0 * γ 1)) 1 := by
    have h := hval (Gap.wordClass [((0 : Fin 2), false), (1, true)])
      (Gap.wordClass [((0 : Fin 2), true), (1, false)])
    rw [Gap.classBracket_wordClass] at h
    have hb : Gap.bracket K [((0 : Fin 2), false), (1, true)] [((0 : Fin 2), true), (1, false)] =
        Finsupp.single (Gap.wordClass [((0 : Fin 2), false), (1, true), (0, true), (1, false)]) 1 -
          Finsupp.single
            (Gap.wordClass [((0 : Fin 2), false), (1, false), (0, true), (1, true)]) 1 := by
      have hrot : Gap.wordClass [((1 : Fin 2), true), (0, false), (1, false), (0, true)] =
          Gap.wordClass [((0 : Fin 2), false), (1, false), (0, true), (1, true)] :=
        ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨(FreeGroup.of 1)⁻¹, by decide⟩)
      simp [Gap.bracket, Fin.sum_univ_two, Gap.linking, Gap.gapStart, Gap.gapEnd, Gap.entry,
        Gap.exit, hrot, sub_eq_add_neg]
    rw [hb, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hc, hc,
      hc, hc] at h
    rw [show FreeGroup.mk [((0 : Fin 2), false), (1, true)] = (.of 0)⁻¹ * .of 1 from rfl,
      show FreeGroup.mk [((0 : Fin 2), true), (1, false)] = .of 0 * (.of 1)⁻¹ from rfl,
      e₁, e₂] at h
    simpa only [map_mul, map_inv, FreeGroup.lift_apply_of] using h
  obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_isGenericPair_interiorClass (P := P)
    (P.classOf ((γ 0)⁻¹ * γ 1)) (P.classOf (γ 0 * (γ 1)⁻¹))
  refine ⟨γ, hγ, br, hbr, hvalue, fun h => ?_, α, β, hαβ, hα, hβ, ?_⟩
  · obtain ⟨c, hcj⟩ := exists_eq_conj_of_classOf_eq h
    obtain ⟨d, rfl⟩ := hγ.1.2 c
    refine not_isConj_commutators (isConj_iff.2 ⟨d, hγ.1.1 ?_⟩)
    rw [map_mul, map_mul, map_inv]
    rw [e₁, e₂]
    simpa only [map_mul, map_inv, FreeGroup.lift_apply_of] using hcj.symm
  · refine (hbr α β hαβ).symm.trans ?_
    rw [hα, hβ]
    exact hvalue

end GoldmanTuraev.OperationsSanity

end
