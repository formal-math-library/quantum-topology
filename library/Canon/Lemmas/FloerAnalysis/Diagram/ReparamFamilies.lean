/-
Some of the families of a multi-diagram with their circles rotated or reversed.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Families with other parameters

A circle rotated or reversed is the same circle with its velocity perhaps negated, so some of the
families of a multi-diagram, with their circles so reparametrised, are again a multi-diagram.  Its
multi-periodic domains are those of the whole that do not jump at the other families, so it is
admissible when the whole is.

## Main definitions

* `FloerAnalysis.turnCircle`: a rotated or reversed circle.
* `FloerAnalysis.MultiDiagram.reparam`: the multi-diagram.

## Main results

* `FloerAnalysis.velocity_turnCircle`: the velocity.
* `FloerAnalysis.MultiDiagram.IsAdmissible.reparam`: admissibility.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The turned parameter: `exp a` times `u`, or times its inverse. -/
def turnParam (a : ℝ) (r : Bool) (u : Circle) : Circle :=
  Circle.exp a * cond r u⁻¹ u

/-- The circle `c` rotated by `a`, and reversed if `r`. -/
def turnCircle {S : Type*} (a : ℝ) (r : Bool) (c : Circle → S) : Circle → S :=
  c ∘ turnParam a r

/-- The sign of a turn. -/
def turnSign (r : Bool) : ℝ :=
  cond r (-1) 1

/-- The turned parameter at an angle. -/
theorem turnParam_exp (a : ℝ) (r : Bool) (t : ℝ) :
    turnParam a r (Circle.exp t) = Circle.exp (a + turnSign r * t) := by
  cases r <;> simp [turnParam, turnSign, Circle.exp_add, Circle.exp_neg]

/-- Turning the parameter is a diffeomorphism of the circle. -/
def turnDiffeo (a : ℝ) (r : Bool) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun := turnParam a r
  invFun u := cond r (Circle.exp a * u⁻¹) ((Circle.exp a)⁻¹ * u)
  left_inv u := by cases r <;> simp [turnParam]
  right_inv u := by cases r <;> simp [turnParam]
  contMDiff_toFun := by
    cases r
    exacts [contMDiff_const.mul contMDiff_id, contMDiff_const.mul contMDiff_id.inv]
  contMDiff_invFun := by
    cases r
    exacts [contMDiff_const.mul contMDiff_id, contMDiff_const.mul contMDiff_id.inv]

variable {S : Type*}

/-- A turned circle is the same set of points. -/
theorem range_turnCircle (a : ℝ) (r : Bool) (c : Circle → S) :
    range (turnCircle a r c) = range c :=
  (turnDiffeo a r).toEquiv.surjective.range_comp c

/-- The turned circle at an angle. -/
theorem turnCircle_exp (a : ℝ) (r : Bool) (c : Circle → S) (t : ℝ) :
    turnCircle a r c (Circle.exp t) = c (Circle.exp (a + turnSign r * t)) :=
  congrArg c (turnParam_exp a r t)

/-- **The velocity of a turned circle** is that of the circle, with the sign of the turn. -/
theorem velocity_turnCircle [TopologicalSpace S] [ChartedSpace ℂ S] (a : ℝ) (r : Bool)
    (c : Circle → S) (u : Circle) :
    velocity (turnCircle a r c) u = turnSign r • velocity c (turnParam a r u) := by
  have e : ∀ θ : ℝ, turnParam a r (u * Circle.exp θ) =
      turnParam a r u * Circle.exp (turnSign r * θ) := fun θ => by
    cases r <;> simp [turnParam, turnSign, Circle.exp_neg, mul_assoc, mul_comm, mul_left_comm]
  simp only [velocity, turnCircle, comp_apply, e]
  cases r
  · simp [turnSign]
  · simp only [turnSign, cond_true, neg_one_mul, neg_smul, one_smul]
    exact (deriv_comp_neg (fun θ : ℝ => chartAt ℂ (c (turnParam a true u))
      (c (turnParam a true u * Circle.exp θ))) 0).trans (by simp)

namespace MultiDiagram

variable {n k : ℕ} (D : MultiDiagram n)

/-- The families of `f` with their circles turned by `a` and `r`. -/
abbrev reparam (hk : 2 ≤ k) {f : Fin k → Fin n} (hf : Injective f) (a : Fin k → Fin D.d → ℝ)
    (r : Fin k → Fin D.d → Bool) : MultiDiagram k where
  two_le := hk
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve i m := turnCircle (a i m) (r i m) (D.curve (f i) m)
  w := D.w
  curve_isSmoothEmbedding i m :=
    (D.curve_isSmoothEmbedding (f i) m).comp_diffeomorph (turnDiffeo (a i m) (r i m))
  curve_disjoint i m m' hm := by
    show Disjoint (range (turnCircle (a i m) (r i m) _)) (range (turnCircle (a i m') (r i m') _))
    rw [range_turnCircle, range_turnCircle]
    exact D.curve_disjoint (f i) hm
  transverse i j hij m m' s t h := by
    rw [velocity_turnCircle, velocity_turnCircle]
    have := D.transverse (f i) (f j) (hf.ne hij) m m' _ _ h
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
    exact mul_ne_zero (by cases r i m <;> cases r j m' <;> simp [turnSign]) this
  no_triple_point i j l hij hjl hil m m' m'' := by
    simp only [range_turnCircle]
    exact D.no_triple_point _ _ _ (hf.ne hij) (hf.ne hjl) (hf.ne hil) m m' m''
  w_injective := D.w_injective
  w_notMem m i := by
    simp only [range_turnCircle]
    exact D.w_notMem m (f i)
  component i := by
    simp only [range_turnCircle]
    exact D.component (f i)

variable {D}

/-- **Families of an admissible multi-diagram are admissible.** -/
theorem IsAdmissible.reparam (hD : D.IsAdmissible) (hk : 2 ≤ k) {f : Fin k → Fin n}
    (hf : Injective f) (a : Fin k → Fin D.d → ℝ) (r : Fin k → Fin D.d → Bool) :
    (D.reparam hk hf a r).IsAdmissible := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set T := D.reparam hk hf a r
  set C : Fin n → Set D.Surface := fun m => ⋃ c, range (D.curve m c)
  have hC : ∀ i, (⋃ c, range (T.curve i c)) = C (f i) := fun i =>
    iUnion_congr fun c => range_turnCircle _ _ _
  set X : Set D.Surface := ⋃ i, C i
  set Y : Set D.Surface := ⋃ i, ⋃ c, range (T.curve i c)
  have hXY : Y ⊆ X := iUnion_subset fun i => (hC i).le.trans (subset_iUnion C (f i))
  have hclosed : ∀ i, IsClosed (C i) := isClosed_familySet D.isCurveFamily_curve
  intro P hP ⟨p, hp, hne⟩
  have hsplit : ∀ i, IsSplit (C (f i)) (⋃ l ∈ {l | l ≠ i}, C (f l)) P := fun i => by
    have h := isSplit_of_isPeriodicDomain (isClosed_familySet T.isCurveFamily_curve i)
      ((toFinite _).isClosed_biUnion fun l _ => isClosed_familySet T.isCurveFamily_curve l)
      (fun y hy => T.exists_isCrossingChart i hy) (hP i)
    simpa only [familySet, hC] using h
  -- the domain is one of the whole
  have hDP : D.IsMultiPeriodicDomain P := fun l => by
    refine isPeriodicDomain_of_isSplit (fun x => ?_) (hP ⟨0, by omega⟩).2.1
    set O : Set D.Surface := ⋃ j ∈ {j | j ≠ l}, C j
    by_cases hl : ∃ i, f i = l
    · obtain ⟨i, rfl⟩ := hl
      obtain ⟨U, hU, hxU, g, g', hg, hg', hgg⟩ := hsplit i x
      have hsub : (⋃ j ∈ {j | j ≠ i}, C (f j)) ⊆ O := iUnion₂_subset fun j hj =>
        subset_biUnion_of_mem (u := C) (show f j ∈ {m | m ≠ f i} from fun e => hj (hf e))
      exact ⟨U, hU, hxU, g, g', hg, hg'.mono (sdiff_subset_sdiff_right hsub), fun y hy =>
        hgg y ⟨hy.1, fun e => hy.2 (e.imp id fun e => hsub e)⟩⟩
    · obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      refine ⟨univ, isOpen_univ, trivial, 0, P, continuousOn_const,
        (hsplit i).continuousOn.mono fun y hy e => hy.2 ?_, fun y _ => by simp⟩
      rcases e with e | e
      · exact mem_iUnion₂.2 ⟨f i, fun h => hl ⟨i, h⟩, e⟩
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 e
        exact mem_iUnion₂.2 ⟨f j, fun h => hl ⟨j, h⟩, hj⟩
  -- where it is not zero
  have hYc : IsClosed Y :=
    isClosed_iUnion_of_finite fun i => isClosed_familySet T.isCurveFamily_curve i
  have hcont : ContinuousOn P Yᶜ := by
    obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    refine (hsplit i).continuousOn.mono fun y hy e => hy ?_
    rcases e with e | e
    · exact mem_iUnion.2 ⟨i, (hC i).ge e⟩
    · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 e
      exact mem_iUnion.2 ⟨j, (hC j).ge hj⟩
  obtain ⟨q, hq, hqX⟩ := D.dense_compl_curves.inter_open_nonempty _
    (hYc.isOpen_compl.connectedComponentIn) ⟨p, mem_connectedComponentIn hp⟩
  have hqP : P q = P p := eq_of_continuousOn_of_isPreconnected hcont
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hq
    (mem_connectedComponentIn hp)
  obtain ⟨⟨x, hx, hxP⟩, y, hy, hyP⟩ := hD P hDP ⟨q, hqX, hqP ▸ hne⟩
  exact ⟨⟨x, fun e => hx (hXY e), hxP⟩, y, fun e => hy (hXY e), hyP⟩

end MultiDiagram

end FloerAnalysis

end
