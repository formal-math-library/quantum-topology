/-
Tests for Legendrian links and the Thurston–Bennequin number.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.FurtherTheory.Legendrian.StabilisationNumber
import Canon.Lemmas.FurtherTheory.Legendrian.TiltedPair
import Canon.Lemmas.Knot.DegenerateFronts
import Canon.Lemmas.Knot.FlyingSaucer
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Legendrian.CuspParity
import Canon.Lemmas.Legendrian.FrontLinking
import Canon.Lemmas.Legendrian.GenericFront
import Canon.Lemmas.Legendrian.TrefoilFront

/-!
# Tests for Legendrian links and their Thurston–Bennequin number

The flying saucer `(cos t, -3 sin t cos t, sin³ t)` is a Legendrian unknot with a generic front
with two cusps and no crossing, so its number is `-1`.  With a copy lifted by `1/4` it is a
two-component link whose front has four cusps and two negative crossings, so its number is `-4`.
The number does not depend on the perturbation, and is the linking number with a push-off along
the `z`-axis.  With a copy moved so that a cusp lies on its upper branch the front is not generic.
A generic front has finitely many crossings, all transverse, finitely many cusps and no vertical
tangent.  With a copy moved away the number is `-2`, the sum of the two numbers, so this pair is
not Legendrian isotopic to the lifted pair.  The knot whose front is a figure eight has two cusps
and one negative crossing, so the number `-2`, and is not Legendrian isotopic to the saucer.  A
front with a triple point or with a cusp at which `x'' = 0` is not generic.  The standard front of
the right-handed trefoil, with four cusps and three positive crossings, gives `1`.  A generic
front has an even number of cusps, and every Legendrian link has exactly one number.  The unit
circle of the plane `z = 0` is not Legendrian.

A stabilisation, which inserts a small zigzag into a generic front, keeps the smooth type, adds two
cusps and no crossing, and lowers the number by one; so every integer below `0` is the number of an
unknot.  Reversing the orientation keeps the number.  The saucer with a tilted copy whose cusp
touches it has the number `-2` of the generic fronts nearby, and not the value that its own front
would give.
-/

namespace Knot.Link.LegendrianSanity

open scoped Manifold ContDiff
open Real Set Knot.Link.FlyingSaucer

noncomputable section

/-- A constant family is an isotopy from a link to itself. -/
theorem legendrianIsotopic_refl {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsLegendrian) : L.LegendrianIsotopic L :=
  ⟨Equiv.refl _, fun _ => L, fun i => ((L.contDiff i).contMDiff).comp contMDiff_snd,
    Link.ext fun _ _ => rfl, rfl, fun _ => h⟩

/-- Example. The flying saucer is Legendrian. -/
theorem isLegendrian_saucer : saucer.IsLegendrian := fun i t => by
  obtain ⟨h0, -, h2⟩ := deriv_curve 0 0 0 t
  change deriv (curve 0 0 0) t 2 = curve 0 0 0 t 1 * deriv (curve 0 0 0) t 0
  rw [h0, h2]
  simp [curve]
  ring

/-- Example. The two saucers are Legendrian: lifts and tilts are contact maps. -/
theorem isLegendrian_pairOf (a b c : ℝ) (h) : (pairOf a b c h).IsLegendrian := fun i t => by
  fin_cases i
  · obtain ⟨h0, -, h2⟩ := deriv_curve 0 0 0 t
    change deriv (curve 0 0 0) t 2 = curve 0 0 0 t 1 * deriv (curve 0 0 0) t 0
    rw [h0, h2]; simp [curve]; ring
  · obtain ⟨h0, -, h2⟩ := deriv_curve a b c t
    change deriv (curve a b c) t 2 = curve a b c t 1 * deriv (curve a b c) t 0
    rw [h0, h2]; simp [curve]; ring

/-- Non-example. The unit circle of the plane `z = 0` is not Legendrian. -/
theorem not_isLegendrian_planeCircle
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : L 0 = fun t => !₂[cos t, sin t, 0]) : ¬ L.IsLegendrian := fun h => by
  have hd : DifferentiableAt ℝ (L 0) (π / 2) := (L.contDiff 0).differentiable (by simp) _
  have h' := h 0 (π / 2)
  rw [deriv_euclidean_apply hd, deriv_euclidean_apply hd, hL] at h'
  simp at h'

/-- The flying saucer lifted by `c`. -/
def liftedSaucer (c : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => curve 0 0 c) (fun _ => contDiff_curve _ _ _)
    (fun _ => periodic_curve _ _ _) (fun _ t => deriv_curve_ne_zero _ _ _ t)
    fun i j _ _ h =>
      ⟨Subsingleton.elim i j, angle_eq_of_front (congrArg (· 0) h) (congrArg (· 2) h)⟩

/-- The unit circle of the plane `z = 0`. -/
def planeCircle : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => !₂[cos t, sin t, 0])
    (fun _ => by
      rw [contDiff_euclidean]
      intro k
      fin_cases k <;> simp <;> fun_prop)
    (fun _ t => by simp)
    (fun _ t h => by
      have hd : DifferentiableAt ℝ (fun u => !₂[cos u, sin u, (0 : ℝ)]) t := by
        rw [differentiableAt_euclidean]
        intro k
        fin_cases k <;> simp
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      simp only [deriv_euclidean_apply hd] at h0 h1
      simp at h0 h1
      nlinarith [sin_sq_add_cos_sq t])
    fun i j _ _ h => ⟨Subsingleton.elim i j,
      angle_eq (by simpa using congrArg (· 0) h) (by simpa using congrArg (· 1) h)⟩

/-- Example. Lifts of the flying saucer along the `z`-axis form a Legendrian isotopy. -/
theorem legendrianIsotopic_liftedSaucer (c : ℝ) :
    saucer.LegendrianIsotopic (liftedSaucer c) := by
  refine ⟨Equiv.refl _, fun u => liftedSaucer (u * c), fun i => ?_, ?_, ?_, fun u i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [liftedSaucer, curve] <;> fun_prop
  · exact Link.ext fun i t => by simp [liftedSaucer, saucer, Link.reindex, Link.sublink]
  · simp
  · obtain ⟨h0, -, h2⟩ := deriv_curve 0 0 (u * c) t
    change deriv (curve 0 0 (u * c)) t 2 = curve 0 0 (u * c) t 1 * deriv (curve 0 0 (u * c)) t 0
    rw [h0, h2]
    simp [curve]
    ring

/-- Property. Legendrian isotopic links are Legendrian. -/
theorem isLegendrian_of_legendrianIsotopic {n : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.LegendrianIsotopic L') :
    L.IsLegendrian ∧ L'.IsLegendrian := by
  obtain ⟨σ, F, -, h0, h1, hF⟩ := h
  refine ⟨fun i t => ?_, h1 ▸ hF 1⟩
  have h' := hF 0 (σ.symm i) t
  rw [h0] at h'
  simpa [Link.reindex, Link.sublink] using h'

/-- A renumbering of the components is a Legendrian isotopy. -/
theorem legendrianIsotopic_reindex {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsLegendrian) (σ : Equiv.Perm (Fin n)) : L.LegendrianIsotopic (L.reindex σ) :=
  ⟨σ, fun _ => L.reindex σ, fun i => (((L.reindex σ).contDiff i).contMDiff).comp contMDiff_snd,
    rfl, rfl, fun _ i t => h (σ i) t⟩

/-- Non-example. The unit circle of the plane `z = 0` is Legendrian isotopic neither to itself nor
to the flying saucer. -/
theorem not_legendrianIsotopic_planeCircle :
    ¬ planeCircle.LegendrianIsotopic planeCircle ∧ ¬ planeCircle.LegendrianIsotopic saucer :=
  ⟨fun h => not_isLegendrian_planeCircle _ rfl (isLegendrian_of_legendrianIsotopic h).1,
    fun h => not_isLegendrian_planeCircle _ rfl (isLegendrian_of_legendrianIsotopic h).1⟩

/-- Value. The front of the saucer has two cusps. -/
theorem frontCuspCount_saucer : frontCuspCount saucer = 2 := by
  rw [frontCuspCount, cuspSet_saucer, ncard_pair]
  simp [pi_pos.ne]

/-- Value. The front of the saucer has no crossing. -/
theorem frontWrithe_saucer : frontWrithe saucer = 0 := by
  simp [frontWrithe, show frontCrossings saucer = ∅ from crossingSet_saucer]

/-- Example. The front of the saucer is generic. -/
theorem hasGenericFront_saucer : saucer.HasGenericFront := by
  refine ⟨isLegendrian_saucer, fun i t h => ?_, fun i j s t h0 h2 hne => ?_,
    fun i j k s t u h0 h2 _ _ => ?_⟩
  · have e : (fun u => deriv (saucer i) u 0) = fun u => -sin u :=
      funext fun u => (deriv_curve 0 0 0 u).1
    have h0 : sin t = 0 := by simpa using (congrFun e t).symm.trans h
    rw [e]
    simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
    intro hc
    nlinarith [sin_sq_add_cos_sq t]
  · exact absurd ⟨Subsingleton.elim i j, angle_eq_of_front h0 h2⟩ hne
  · exact Or.inl ⟨Subsingleton.elim i j, angle_eq_of_front h0 h2⟩

/-- Value. The front of the saucer gives `-1`: no crossing, two cusps. -/
theorem isFrontNumber_saucer : saucer.IsFrontNumber (-1) := by
  rw [IsFrontNumber, frontWrithe_saucer, frontCuspCount_saucer]; norm_num

/-- Value. The Thurston–Bennequin number of the flying saucer is `-1`. -/
theorem isThurstonBennequinNumber_saucer : saucer.IsThurstonBennequinNumber (-1) :=
  ⟨isLegendrian_saucer, saucer, legendrianIsotopic_refl isLegendrian_saucer,
    hasGenericFront_saucer, isFrontNumber_saucer⟩

/-- Value. The two crossings of the lifted pair are negative. -/
theorem frontWrithe_lifted : frontWrithe lifted = -2 := by
  obtain ⟨v1, -, v3, -, v5, -⟩ := crossing_values
  rw [frontWrithe, show frontCrossings lifted = _ from crossingSet_lifted,
    finsum_mem_pair (by simp)]
  simp only [deriv_lifted_zero, v1, v3, v5, sin_pi_div_six]
  norm_num

/-- Value. The front of the lifted pair has four cusps. -/
theorem frontCuspCount_lifted : frontCuspCount lifted = 4 := by
  have h : {p : Fin 2 × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (lifted p.1) p.2 0 = 0} =
      (Set.univ : Set (Fin 2)) ×ˢ ({0, π} : Set ℝ) := by
    ext ⟨i, t⟩
    simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff,
      deriv_lifted_zero, neg_eq_zero]
    refine ⟨fun ⟨h1, h2⟩ => (sin_eq_zero_iff_mem h1).1 h2, fun h' => ?_⟩
    have : t ∈ Ico 0 (2 * π) := by
      rcases h' with rfl | rfl <;> exact ⟨by positivity, by linarith [pi_pos]⟩
    exact ⟨this, (sin_eq_zero_iff_mem this).2 h'⟩
  rw [frontCuspCount, h, ncard_prod, ncard_univ, ncard_pair pi_pos.ne]
  simp

/-- Example. The front of the lifted pair is generic. -/
theorem hasGenericFront_lifted : lifted.HasGenericFront := by
  have key : ∀ i j s t, lifted i s 0 = lifted j t 0 → lifted i s 2 = lifted j t 2 →
      i = j → Diagram.SameParam i j s t := by
    rintro i j s t h0 h2 rfl
    refine ⟨rfl, ?_⟩
    fin_cases i <;>
      simp only [lifted, pairOf, Link.ofContDiff_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2 <;>
      exact angle_eq_of_front h0 h2
  refine ⟨isLegendrian_pairOf _ _ _ _, fun i t h => ?_, fun i j s t h0 h2 hne => ?_,
    fun i j k s t u h0 h2 h0' h2' => ?_⟩
  · have e : (fun u => deriv (lifted i) u 0) = fun u => -sin u :=
      funext fun u => deriv_lifted_zero i u
    have h0 : sin t = 0 := by simpa [deriv_lifted_zero] using h
    rw [e]
    simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
    intro hc
    nlinarith [sin_sq_add_cos_sq t]
  · rw [deriv_lifted_zero, neg_ne_zero]
    fin_cases i <;> fin_cases j
    · exact absurd (key _ _ _ _ h0 h2 rfl) hne
    · obtain ⟨-, hss, -⟩ := front_lift (s := s) (t := t) h0 h2
      simp [hss]
    · obtain ⟨-, -, hss⟩ := front_lift (s := t) (t := s) h0.symm h2.symm
      simp [hss]
    · exact absurd (key _ _ _ _ h0 h2 rfl) hne
  · have hp : i = j ∨ j = k ∨ i = k := by omega
    rcases hp with h | h | h
    · exact Or.inl (key _ _ _ _ h0 h2 h)
    · exact Or.inr (Or.inl (key _ _ _ _ h0' h2' h))
    · exact Or.inr (Or.inr (key _ _ _ _ (h0.trans h0') (h2.trans h2') h))

/-- Value. The front of the lifted pair gives `-4`: two negative crossings, four cusps. -/
theorem isFrontNumber_lifted : lifted.IsFrontNumber (-4) := by
  rw [IsFrontNumber, frontWrithe_lifted, frontCuspCount_lifted]; norm_num

/-- Value. The Thurston–Bennequin number of the lifted pair is `-4`: half of the cusps is
subtracted from a writhe of `-2`. -/
theorem isThurstonBennequinNumber_lifted : lifted.IsThurstonBennequinNumber (-4) :=
  ⟨isLegendrian_pairOf _ _ _ _, lifted, legendrianIsotopic_refl (isLegendrian_pairOf _ _ _ _),
    hasGenericFront_lifted, isFrontNumber_lifted⟩

/-- A double point of the front of the pair with disjoint fronts is trivial. -/
theorem stack_sameParam {i j : Fin 2} {s t : ℝ}
    (h0 : pairOf 0 (-2) (-1) curve_ne_stack i s 0 = pairOf 0 (-2) (-1) curve_ne_stack j t 0)
    (h2 : pairOf 0 (-2) (-1) curve_ne_stack i s 2 = pairOf 0 (-2) (-1) curve_ne_stack j t 2)
    (hne : ¬ Diagram.SameParam i j s t) : False := by
  refine hne ?_
  have miss : ∀ s t, curve 0 0 0 s 0 = curve 0 (-2) (-1) t 0 →
      curve 0 0 0 s 2 ≠ curve 0 (-2) (-1) t 2 := fun s t h0 h2 => by
    simp [curve] at h0 h2
    have hs : cos s = -1 := by linarith [cos_le_one t, neg_one_le_cos s]
    have hs' : sin s = 0 := by nlinarith [sin_sq_add_cos_sq s]
    have ht : cos t = 1 := by linarith
    have ht' : sin t = 0 := by nlinarith [sin_sq_add_cos_sq t]
    rw [hs', ht'] at h2
    norm_num at h2
  fin_cases i <;> fin_cases j <;>
    simp only [pairOf, Link.ofContDiff_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2
  · exact ⟨rfl, angle_eq_of_front h0 h2⟩
  · exact absurd h2 (miss s t h0)
  · exact absurd h2.symm (miss t s h0.symm)
  · exact ⟨rfl, angle_eq_of_front h0 h2⟩

/-- Example. Cusps stacked over the same `x` at different heights do not spoil genericity: a
double point must agree in both coordinates of the front. -/
theorem hasGenericFront_stack : (pairOf 0 (-2) (-1) curve_ne_stack).HasGenericFront := by
  have key : ∀ i j s t, pairOf 0 (-2) (-1) curve_ne_stack i s 0 =
      pairOf 0 (-2) (-1) curve_ne_stack j t 0 → pairOf 0 (-2) (-1) curve_ne_stack i s 2 =
      pairOf 0 (-2) (-1) curve_ne_stack j t 2 → Diagram.SameParam i j s t :=
    fun i j s t h0 h2 => by_contra (stack_sameParam h0 h2)
  refine ⟨isLegendrian_pairOf _ _ _ _, fun i t h => ?_,
    fun i j s t h0 h2 hne => absurd (key i j s t h0 h2) hne,
    fun i j k s t u h0 h2 _ _ => Or.inl (key i j s t h0 h2)⟩
  have e : (fun u => deriv (pairOf 0 (-2) (-1) curve_ne_stack i) u 0) = fun u => -sin u :=
    funext fun u => by fin_cases i <;> exact (deriv_curve _ _ _ u).1
  have h0 : sin t = 0 := by simpa using (congrFun e t).symm.trans h
  rw [e]
  simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
  intro hc
  nlinarith [sin_sq_add_cos_sq t]

/-- Non-example. A cusp of the tilted copy lies on the upper branch of the saucer, so the front
is not generic. -/
theorem not_hasGenericFront_tilted : ¬ (pairOf 10 1 1 curve_ne_tilt).HasGenericFront := by
  rintro ⟨-, -, h, -⟩
  have := h 1 0 π (π / 2) (by simp [pairOf, curve]) (by simp [pairOf, curve])
    (fun h' => absurd h'.1 (by decide))
  refine this ?_
  change deriv (curve 10 1 1) π 0 = 0
  rw [(deriv_curve 10 1 1 π).1]
  simp

/-- Non-example. The unit circle of the plane `z = 0` has no generic front: it is not Legendrian,
and its shadow in the `(x, z)`-plane is a segment covered twice. -/
theorem not_hasGenericFront_planeCircle : ¬ planeCircle.HasGenericFront := fun h =>
  not_isLegendrian_planeCircle _ rfl h.1

/-- Property. At a double point of a generic front the two branches have different heights `y`,
and they cross transversely: their velocities in the `(x, z)`-plane are independent. -/
theorem transverse_of_hasGenericFront {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.HasGenericFront) {i j : Fin n} {s t : ℝ} (hx : L i s 0 = L j t 0)
    (hz : L i s 2 = L j t 2) (hne : ¬ Diagram.SameParam i j s t) :
    deriv (L i) s 0 * deriv (L j) t 2 - deriv (L i) s 2 * deriv (L j) t 0 ≠ 0 := by
  have hy : L i s 1 ≠ L j t 1 := apply_one_ne_of_frontDouble hx hz hne
  rw [h.1 i s, h.1 j t]
  have ha := h.2.2.1 i j s t hx hz hne
  have hb := h.2.2.1 j i t s hx.symm hz.symm fun hh => hne hh.symm
  intro e
  have : deriv (L i) s 0 * deriv (L j) t 0 * (L j t 1 - L i s 1) = 0 := by linarith
  exact hy (by linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero ha hb)])

/-- Property. A generic front has no vertical tangent: where `x' = 0` it has a cusp, at which the
velocity in the `(x, z)`-plane vanishes. -/
theorem deriv_two_eq_zero_of_hasGenericFront {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.HasGenericFront) {i : Fin n} {t : ℝ}
    (h0 : deriv (L i) t 0 = 0) : deriv (L i) t 2 = 0 := by
  rw [h.1 i t, h0, mul_zero]

/-- Property. A generic front has finitely many crossings and finitely many cusps in a period. -/
theorem finite_of_hasGenericFront {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.HasGenericFront) : (frontCrossings L).Finite ∧
      {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (L p.1) p.2 0 = 0}.Finite :=
  ⟨finite_frontCrossings h.1 h, finite_frontCusps h⟩

/-- Property. The perturbation does not matter: a link has at most one number. -/
theorem number_unique {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {z z' : ℤ}
    (h : L.IsThurstonBennequinNumber z) (h' : L.IsThurstonBennequinNumber z') : z = z' :=
  h.unique h'

/-- Value. The saucer has the number `-1` and no other, and the lifted pair `-4` and no other. -/
theorem number_saucer_iff (z : ℤ) :
    (saucer.IsThurstonBennequinNumber z ↔ z = -1) ∧
      (lifted.IsThurstonBennequinNumber z ↔ z = -4) :=
  ⟨⟨fun h => h.unique isThurstonBennequinNumber_saucer,
      fun h => h ▸ isThurstonBennequinNumber_saucer⟩,
    ⟨fun h => h.unique isThurstonBennequinNumber_lifted,
      fun h => h ▸ isThurstonBennequinNumber_lifted⟩⟩

/-- Property. Legendrian isotopy is symmetric. -/
theorem legendrianIsotopic_symm {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.LegendrianIsotopic L') : L'.LegendrianIsotopic L := by
  obtain ⟨σ, F, hF, h0, h1, hL⟩ := h
  refine ⟨σ.symm, fun u => (F (1 - u)).reindex σ.symm,
    (IsSmoothFamily.comp hF (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id)).sublink _,
    ?_, ?_, fun u i t => hL (1 - u) (σ.symm i) t⟩
  · simp [h1]
  · exact Link.ext fun i t => by simp [h0, Link.reindex, Link.sublink]

/-- Property. Legendrian isotopy is transitive: two isotopies are run one after the other. -/
theorem legendrianIsotopic_trans {n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.LegendrianIsotopic L') (h' : L'.LegendrianIsotopic L'') :
    L.LegendrianIsotopic L'' := by
  obtain ⟨σ, F, hF, hF0, hF1, hFL⟩ := h
  obtain ⟨τ, G, hG, hG0, hG1, hGL⟩ := h'
  have hF' : IsSmoothFamily fun u => (F (Real.smoothTransition (3 * u))).reindex τ :=
    (IsSmoothFamily.comp hF (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).sublink _
  have hG' : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp hG (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨σ * τ, fun u => if u < 1 / 2 then (F (Real.smoothTransition (3 * u))).reindex τ
      else G (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_, fun u => ?_⟩
  · intro u hu hu'
    simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * u - 2 ≤ 0 by linarith), hF1, hG0]
  · exact Link.ext fun i t => by simp [hF0, Link.reindex, Link.sublink]
  · have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    simp only [h1, if_false, h2, hG1]
  · dsimp only
    split_ifs
    · exact fun i t => hFL _ (τ i) t
    · exact hGL _

/-- Property. The Thurston–Bennequin number is an invariant of Legendrian isotopy. -/
theorem number_invariant {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.LegendrianIsotopic L') (z : ℤ) :
    L.IsThurstonBennequinNumber z ↔ L'.IsThurstonBennequinNumber z := by
  constructor <;> rintro ⟨-, M, hM, hg, hn⟩
  · exact ⟨(isLegendrian_of_legendrianIsotopic h).2, M,
      legendrianIsotopic_trans (legendrianIsotopic_symm h) hM, hg, hn⟩
  · exact ⟨(isLegendrian_of_legendrianIsotopic h).1, M, legendrianIsotopic_trans h hM, hg, hn⟩

/-- Value. A pair of saucers with disjoint fronts has the number `-2`, the sum of their numbers. -/
theorem isThurstonBennequinNumber_stack :
    (pairOf 0 (-2) (-1) curve_ne_stack).IsThurstonBennequinNumber (-2) := by
  have hd : ∀ i t, deriv (pairOf 0 (-2) (-1) curve_ne_stack i) t 0 = -sin t := fun i t => by
    fin_cases i <;> exact (deriv_curve _ _ _ t).1
  refine ⟨isLegendrian_pairOf _ _ _ _, _, legendrianIsotopic_refl (isLegendrian_pairOf _ _ _ _),
    hasGenericFront_stack, ?_⟩
  have hc : frontCrossings (pairOf 0 (-2) (-1) curve_ne_stack) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ⟨⟨i, s⟩, j, t⟩ ⟨_, _, h0, h2, h1⟩ => ?_
    by_cases hp : Diagram.SameParam i j s t
    · obtain ⟨rfl, k, hk⟩ := hp
      obtain rfl : s = t + k * (2 * π) := by linarith
      have e : pairOf 0 (-2) (-1) curve_ne_stack i (t + k * (2 * π)) =
          pairOf 0 (-2) (-1) curve_ne_stack i t :=
        ((pairOf 0 (-2) (-1) curve_ne_stack).periodic i).int_mul k t
      exact lt_irrefl _ (e ▸ h1)
    · exact stack_sameParam h0 h2 hp
  have hk : frontCuspCount (pairOf 0 (-2) (-1) curve_ne_stack) = 4 := by
    rw [← frontCuspCount_lifted]
    simp only [frontCuspCount, hd, deriv_lifted_zero]
  rw [IsFrontNumber, hk, frontWrithe, hc, finsum_mem_empty]
  norm_num

/-- Non-example. The lifted pair is not Legendrian isotopic to the pair with disjoint fronts,
though both consist of Legendrian links. -/
theorem not_legendrianIsotopic_lifted_stack :
    ¬ lifted.LegendrianIsotopic (pairOf 0 (-2) (-1) curve_ne_stack) := fun h =>
  absurd (number_unique ((number_invariant h _).1 isThurstonBennequinNumber_lifted)
    isThurstonBennequinNumber_stack) (by norm_num)

/-- The Legendrian curve `(cos t, sin³ t - 3 sin t cos² t, sin³ t cos t)`, whose front is a
figure eight. -/
def eightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos t, sin t ^ 3 - 3 * (sin t * cos t ^ 2), sin t ^ 3 * cos t]

theorem contDiff_eightCurve : ContDiff ℝ ∞ eightCurve := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp only [eightCurve] <;> simp <;> fun_prop

theorem deriv_eightCurve (t : ℝ) :
    deriv eightCurve t 0 = -sin t ∧
      deriv eightCurve t 1 = 9 * sin t ^ 2 * cos t - 3 * cos t ^ 3 ∧
      deriv eightCurve t 2 = 3 * sin t ^ 2 * cos t ^ 2 - sin t ^ 4 := by
  have hd : DifferentiableAt ℝ eightCurve t :=
    contDiff_eightCurve.differentiable (by simp) t
  refine ⟨?_, ?_, ?_⟩ <;> rw [deriv_euclidean_apply hd]
  · change deriv (fun u => cos u) t = _
    simp
  · change deriv (fun u => sin u ^ 3 - 3 * (sin u * cos u ^ 2)) t = _
    have h := ((hasDerivAt_sin t).pow 3).sub
      (((hasDerivAt_sin t).mul ((hasDerivAt_cos t).pow 2)).const_mul 3)
    exact h.deriv.trans (by simp only [Pi.pow_apply]; push_cast; ring)
  · change deriv (fun u => sin u ^ 3 * cos u) t = _
    have h := ((hasDerivAt_sin t).pow 3).mul (hasDerivAt_cos t)
    exact h.deriv.trans (by simp only [Pi.pow_apply]; push_cast; ring)

theorem eightCurve_front {s t : ℝ} (h0 : eightCurve s 0 = eightCurve t 0)
    (h2 : eightCurve s 2 = eightCurve t 2) (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    cos s = 0 ∧ cos t = 0 ∧ sin s = -sin t ∧ sin s ≠ 0 := by
  simp [eightCurve] at h0 h2
  have e : sin s ^ 2 = sin t ^ 2 := by
    have hs := sin_sq_add_cos_sq s
    have ht := sin_sq_add_cos_sq t
    rw [h0] at hs
    linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e' | e'
  · exact absurd (angle_eq h0 e') hne
  · have hs : sin s ≠ 0 := fun h => hne (angle_eq h0 (by rw [h] at e' ⊢; linarith))
    have h3 : (-sin s) ^ 3 * cos s = -(sin s ^ 3 * cos s) := by ring
    rw [show sin t = -sin s by linarith, ← h0, h3] at h2
    have hc : cos s = 0 :=
      (mul_eq_zero.1 (show sin s ^ 3 * cos s = 0 by linarith)).resolve_left (pow_ne_zero 3 hs)
    exact ⟨hc, h0 ▸ hc, e', hs⟩

/-- The knot with the figure-eight front. -/
def eightKnot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => eightCurve) (fun _ => contDiff_eightCurve)
    (fun _ t => by simp [eightCurve, sin_add_two_pi, cos_add_two_pi])
    (fun _ t h => by
      obtain ⟨h0, h1, -⟩ := deriv_eightCurve t
      rw [h] at h0 h1
      simp only [PiLp.zero_apply] at h0 h1
      have hs : sin t = 0 := by linarith
      rw [hs] at h1
      have hc : cos t ^ 3 = 0 := by linarith
      have := sin_sq_add_cos_sq t
      rw [hs, pow_eq_zero_iff three_ne_zero |>.1 hc] at this
      norm_num at this)
    fun i j s t h => ⟨Subsingleton.elim i j, by
      by_contra hne
      obtain ⟨hc, hc', hs, hs'⟩ := eightCurve_front (congrArg (· 0) h) (congrArg (· 2) h) hne
      have h1 := congrArg (· 1) h
      simp [eightCurve, hc, hc', hs] at h1
      have : sin t ^ 3 = 0 := by linarith [show (-sin t) ^ 3 = -(sin t ^ 3) by ring]
      exact hs' (by rw [hs, pow_eq_zero_iff three_ne_zero |>.1 this, neg_zero])⟩

theorem isLegendrian_eightKnot : eightKnot.IsLegendrian := fun i t => by
  obtain ⟨h0, -, h2⟩ := deriv_eightCurve t
  change deriv eightCurve t 2 = eightCurve t 1 * deriv eightCurve t 0
  rw [h0, h2]
  simp [eightCurve]
  ring

theorem hasGenericFront_eightKnot : eightKnot.HasGenericFront := by
  refine ⟨isLegendrian_eightKnot, fun i t h => ?_, fun i j s t h0 h2 hne hd => ?_,
    fun i j k s t u h0 h2 h0' h2' => ?_⟩
  · have e : (fun u => deriv (eightKnot i) u 0) = fun u => -sin u :=
      funext fun u => (deriv_eightCurve u).1
    have h0 : sin t = 0 := by simpa using (congrFun e t).symm.trans h
    rw [e]
    simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
    intro hc
    nlinarith [sin_sq_add_cos_sq t]
  · obtain ⟨-, -, -, hs⟩ := eightCurve_front h0 h2 fun h => hne ⟨Subsingleton.elim i j, h⟩
    have : -sin s = 0 := (deriv_eightCurve s).1.symm.trans hd
    exact hs (by linarith)
  · by_contra hno
    simp only [not_or] at hno
    obtain ⟨hst, htu, hsu⟩ := hno
    obtain ⟨-, -, a, -⟩ := eightCurve_front h0 h2 fun h => hst ⟨Subsingleton.elim i j, h⟩
    obtain ⟨-, -, b, -⟩ := eightCurve_front h0' h2' fun h => htu ⟨Subsingleton.elim j k, h⟩
    obtain ⟨-, -, c, d⟩ := eightCurve_front (h0.trans h0') (h2.trans h2')
      fun h => hsu ⟨Subsingleton.elim i k, h⟩
    exact d (by linarith)

/-- Value. The figure-eight front has two cusps and one negative crossing, so the number of this
knot is `-2`, one less than that of the saucer. -/
theorem isThurstonBennequinNumber_eightKnot : eightKnot.IsThurstonBennequinNumber (-2) := by
  have hd : ∀ i t, deriv (eightKnot i) t 0 = -sin t := fun _ t => (deriv_eightCurve t).1
  refine ⟨isLegendrian_eightKnot, _, legendrianIsotopic_refl isLegendrian_eightKnot,
    hasGenericFront_eightKnot, ?_⟩
  have hk : frontCuspCount eightKnot = 2 := by
    rw [← frontCuspCount_saucer]
    have hs : ∀ i t, deriv (saucer i) t 0 = -sin t := fun _ t => (deriv_curve 0 0 0 t).1
    simp only [frontCuspCount, hd, hs]
  have m1 : 3 * π / 2 ∈ Ico 0 (2 * π) := ⟨by positivity, by linarith [pi_pos]⟩
  have m2 : π / 2 ∈ Ico 0 (2 * π) := ⟨by positivity, by linarith [pi_pos]⟩
  have v : cos (3 * π / 2) = 0 ∧ sin (3 * π / 2) = -1 ∧ cos (π / 2) = 0 ∧
      sin (π / 2) = 1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring]
    simp
  obtain ⟨v1, v2, v3, v4⟩ := v
  have hc : frontCrossings eightKnot = {(((0 : Fin 1), 3 * π / 2), ((0 : Fin 1), π / 2))} := by
    ext ⟨⟨i, s⟩, j, t⟩
    constructor
    · rintro ⟨hs, ht, h0, h2, h1⟩
      have hne : ¬ ∃ k : ℤ, s - t = k * (2 * π) := by
        rintro ⟨k, hk⟩
        simp only at h1
        rw [Subsingleton.elim i j, show s = t + k * (2 * π) by linarith,
          show eightKnot j (t + k * (2 * π)) = eightKnot j t from
            (eightKnot.periodic j).int_mul k t] at h1
        exact lt_irrefl _ h1
      obtain ⟨hc, hc', hst, -⟩ := eightCurve_front h0 h2 hne
      change eightCurve s 1 < eightCurve t 1 at h1
      simp [eightCurve, hc, hc', hst] at h1
      have hpos : 0 < sin t := by
        by_contra h
        nlinarith [sq_nonneg (sin t), show (-sin t) ^ 3 = -(sin t * sin t ^ 2) by ring,
          show sin t ^ 3 = sin t * sin t ^ 2 by ring]
      have ht1 : sin t = 1 := by
        have := sin_sq_add_cos_sq t
        rw [hc'] at this
        nlinarith
      have es := eq_of_cos_sin hs m1 (hc.trans v1.symm)
        (by rw [hst, ht1, v2])
      have et := eq_of_cos_sin ht m2 (hc'.trans v3.symm)
        (ht1.trans v4.symm)
      simp only [mem_singleton_iff, Prod.mk.injEq]
      exact ⟨⟨Subsingleton.elim _ _, es⟩, Subsingleton.elim _ _, et⟩
    · rintro ⟨⟩
      refine ⟨m1, m2, ?_, ?_, ?_⟩
      · change eightCurve (3 * π / 2) 0 = eightCurve (π / 2) 0
        simp [eightCurve, v1, v3]
      · change eightCurve (3 * π / 2) 2 = eightCurve (π / 2) 2
        simp [eightCurve, v1, v3]
      · change eightCurve (3 * π / 2) 1 < eightCurve (π / 2) 1
        simp [eightCurve, v1, v2, v3, v4]
        norm_num
  rw [IsFrontNumber, hk, frontWrithe, hc, finsum_mem_singleton]
  simp only [hd, v2, v4]
  norm_num

/-- Non-example. The saucer is not Legendrian isotopic to the knot with the figure-eight front. -/
theorem not_legendrianIsotopic_saucer_eightKnot : ¬ saucer.LegendrianIsotopic eightKnot :=
  fun h => absurd (number_unique ((number_invariant h _).1 isThurstonBennequinNumber_saucer)
    isThurstonBennequinNumber_eightKnot) (by norm_num)

open Filter Topology in
/-- Property. The number is the linking number of the link with a small push-off along the
`z`-axis, summed over the pairs of components. -/
theorem number_eq_pushoff {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {z : ℤ}
    (h : L.IsThurstonBennequinNumber z) : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      ∑ i, ∑ j, Knot.linkingIntegral (L i) (fun t => L j t + δ • Diagram.vertical) =
        4 * Real.pi * (z : ℝ) :=
  h.eventually_pushoffLinking_eq

/-- Property. A generic front has an even number of cusps, so it always gives an integer, and
every Legendrian link has exactly one Thurston–Bennequin number. -/
theorem existsUnique_number {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsLegendrian) : (∀ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L'.HasGenericFront → Even (frontCuspCount L')) ∧
        ∃! z : ℤ, L.IsThurstonBennequinNumber z := by
  refine ⟨fun L' hg => even_frontCuspCount L' hg.2.1, ?_⟩
  obtain ⟨F, hF, h0, hFleg, h1, h2, h3⟩ := exists_isLegendrian_family_generic h
  obtain ⟨c, hc⟩ := even_frontCuspCount (F 1) h1
  have hz : L.IsThurstonBennequinNumber ((F 1).frontWrithe - c) := by
    refine ⟨h, F 1, ⟨Equiv.refl _, F, hF, ?_, rfl, hFleg⟩, ⟨hFleg 1, h1, h2, h3⟩, ?_⟩
    · exact h0.trans (Link.ext fun i t => rfl)
    · rw [IsFrontNumber, hc]
      push_cast
      ring
  exact ⟨_, hz, fun z h' => h'.unique hz⟩

/-- The velocity of the trefoil in `x`. -/
theorem deriv_trefoil_zero (i : Fin 1) (t : ℝ) :
    deriv (TrefoilFront.trefoil i) t 0 = -4 * (cos t * sin t) :=
  (TrefoilFront.deriv_curve t).1

/-- Example. The trefoil is Legendrian. -/
theorem isLegendrian_trefoil : TrefoilFront.trefoil.IsLegendrian := fun i t => by
  obtain ⟨h0, -, h2⟩ := TrefoilFront.deriv_curve t
  change deriv TrefoilFront.curve t 2 =
    TrefoilFront.curve t 1 * deriv TrefoilFront.curve t 0
  rw [h0, h2]
  simp [TrefoilFront.curve, TrefoilFront.w]
  ring

/-- A double point of the front of the trefoil: the partner lies half a turn away. -/
theorem trefoil_double {i j : Fin 1} {s t : ℝ}
    (h0 : TrefoilFront.trefoil i s 0 = TrefoilFront.trefoil j t 0)
    (h2 : TrefoilFront.trefoil i s 2 = TrefoilFront.trefoil j t 2)
    (hne : ¬ Diagram.SameParam i j s t) :
    cos s = -cos t ∧ sin s = -sin t ∧ TrefoilFront.curve t 2 = 0 :=
  (TrefoilFront.front_eq h0 h2).resolve_left fun h => hne ⟨Subsingleton.elim i j, h⟩

/-- Example. The front of the trefoil is generic. -/
theorem hasGenericFront_trefoil : TrefoilFront.trefoil.HasGenericFront := by
  refine ⟨isLegendrian_trefoil, fun i t h => ?_, fun i j s t h0 h2 hne hd => ?_,
    fun i j k s t u h0 h2 h0' h2' => ?_⟩
  · have e : (fun u => deriv (TrefoilFront.trefoil i) u 0) = fun u => -4 * TrefoilFront.w u :=
      funext fun u => deriv_trefoil_zero i u
    rw [deriv_trefoil_zero] at h
    rw [e, ((TrefoilFront.hasDerivAt_w t).const_mul (-4)).deriv]
    intro hc
    have hw : cos t * sin t = 0 := by linarith
    have := sin_sq_add_cos_sq t
    rcases mul_eq_zero.1 hw with e' | e' <;> rw [e'] at hc this <;> nlinarith
  · obtain ⟨hc, hs, hz⟩ := trefoil_double h0 h2 hne
    rw [deriv_trefoil_zero, hc, hs, neg_mul_neg] at hd
    rcases TrefoilFront.w_of_apply_two_eq_zero hz with e | e <;>
      simp only [TrefoilFront.w] at e <;> linarith
  · by_contra hno
    simp only [not_or] at hno
    obtain ⟨hst, htu, hsu⟩ := hno
    obtain ⟨a, a', -⟩ := trefoil_double h0 h2 hst
    obtain ⟨b, b', -⟩ := trefoil_double h0' h2' htu
    exact hsu ⟨Subsingleton.elim i k, angle_eq (by linarith) (by linarith)⟩

/-- Value. The front of the trefoil has four cusps. -/
theorem frontCuspCount_trefoil : frontCuspCount TrefoilFront.trefoil = 4 := by
  have hpi := pi_pos
  have h : {p : Fin 1 × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (TrefoilFront.trefoil p.1) p.2 0 = 0} =
      (Set.univ : Set (Fin 1)) ×ˢ ({0, π / 2, π, 3 * π / 2} : Set ℝ) := by
    ext ⟨i, t⟩
    simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff,
      deriv_trefoil_zero]
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 (show sin (2 * t) = 0 by
        rw [sin_two_mul]; linarith)
      have h1 : (-1 : ℝ) < k := by nlinarith [ht.1]
      have h2 : (k : ℝ) < 4 := by nlinarith [ht.2]
      have h1' : -1 < k := by exact_mod_cast h1
      have h2' : k < 4 := by exact_mod_cast h2
      interval_cases k <;> push_cast at hk
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
      · right; right; right; linarith
    · intro h
      rcases h with e | e | e | e <;> rw [e] <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      · simp
      · simp
      · simp
      · rw [show 3 * π / 2 = π / 2 + π by ring]; simp
  rw [frontCuspCount, h, ncard_prod, ncard_univ]
  rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair (by linarith)]
  · simp
  all_goals
    simp only [mem_insert_iff, mem_singleton_iff]
    intro h'
    casesm* _ ∨ _ <;> linarith

/-- Value. The crossings of the front of the trefoil, the over branch first. -/
theorem frontCrossings_trefoil : frontCrossings TrefoilFront.trefoil =
    {(((0 : Fin 1), 7 * π / 12), ((0 : Fin 1), 19 * π / 12)),
      (((0 : Fin 1), 11 * π / 12), ((0 : Fin 1), 23 * π / 12)),
      (((0 : Fin 1), 7 * π / 4), ((0 : Fin 1), 3 * π / 4))} := by
  have hpi := pi_pos
  have hy : ∀ t, TrefoilFront.curve t 1 = (cos t - sin t) *
      (3 - 240 * (cos t * sin t) - 560 * (cos t * sin t) ^ 2) / 4 := fun t => by
    simp [TrefoilFront.curve, TrefoilFront.w]
  have half : ∀ t, TrefoilFront.curve (t + π) 0 = TrefoilFront.curve t 0 ∧
      TrefoilFront.curve (t + π) 2 = -TrefoilFront.curve t 2 ∧
      TrefoilFront.curve (t + π) 1 = -TrefoilFront.curve t 1 := fun t => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [TrefoilFront.curve, TrefoilFront.w] <;> ring
  ext ⟨⟨i, s⟩, j, t⟩
  constructor
  · rintro ⟨hs, ht, h0, h2, h1⟩
    simp only at hs ht h0 h2 h1
    have hne : ¬ Diagram.SameParam i j s t := by
      rintro ⟨rfl, k, hk⟩
      obtain rfl : s = t + k * (2 * π) := by linarith
      rw [show TrefoilFront.trefoil i (t + k * (2 * π)) = TrefoilFront.trefoil i t from
        (TrefoilFront.trefoil.periodic i).int_mul k t] at h1
      exact lt_irrefl _ h1
    obtain ⟨hc, hn, hz⟩ := trefoil_double h0 h2 hne
    change TrefoilFront.curve s 1 < TrefoilFront.curve t 1 at h1
    rw [hy, hy, hc, hn, neg_mul_neg] at h1
    have key : sin (2 * s) = sin (-π / 2) ∧ sin s < cos s ∨
        sin (2 * s) = sin (-π / 6) ∧ cos s < sin s := by
      rw [sin_two_mul, show -π / 2 = -(π / 2) by ring, show -π / 6 = -(π / 6) by ring, sin_neg,
        sin_neg, sin_pi_div_two, sin_pi_div_six, hc, hn]
      rcases TrefoilFront.w_of_apply_two_eq_zero hz with e | e <;>
        simp only [TrefoilFront.w] at e <;> rw [e] at h1
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    have hpartner : ∀ a ∈ Ico 0 π, (s = a → t = a + π) ∧ (s = a + π → t = a) := fun a ha => by
      refine ⟨fun e => eq_of_cos_sin ht ⟨by linarith [ha.1], by linarith [ha.2]⟩ ?_ ?_,
        fun e => eq_of_cos_sin ht ⟨ha.1, by linarith [ha.2]⟩ ?_ ?_⟩ <;>
        simp only [e, cos_add_pi, sin_add_pi] at hc hn ⊢ <;> linarith
    have hpos : ∀ a, 0 < a → a < π → 0 < sin a := fun a h h' => sin_pos_of_pos_of_lt_pi h h'
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Subsingleton.elim i 0,
      Subsingleton.elim j 0, true_and]
    rcases key with ⟨e, hlt⟩ | ⟨e, hlt⟩ <;>
      rcases TrefoilFront.eq_of_sin_two_mul hs (by linarith) (by linarith) e with
        r | r | r | r | r | r | r <;> try (exfalso; linarith [hs.1, hs.2])
    all_goals rcases hs with ⟨hs₁, hs₂⟩
    all_goals first
      | (right; right; exact ⟨by linarith, ((hpartner (3 * π / 4) ⟨by linarith, by linarith⟩).2
          (by linarith)).trans (by ring)⟩)
      | (left; exact ⟨by linarith, ((hpartner (7 * π / 12) ⟨by linarith, by linarith⟩).1
          (by linarith)).trans (by ring)⟩)
      | (right; left; exact ⟨by linarith, ((hpartner (11 * π / 12) ⟨by linarith, by linarith⟩).1
          (by linarith)).trans (by ring)⟩)
      | (exfalso
         have hc0 : cos (s - π) = -cos s := cos_sub_pi s
         have hs0 : sin (s - π) = -sin s := sin_sub_pi s
         rcases le_or_gt s π with hle | hgt
         · linarith [hpos s (by linarith) (by linarith),
             cos_neg_of_pi_div_two_lt_of_lt (show π / 2 < s by linarith) (by linarith)]
         · linarith [hpos (s - π) (by linarith) (by linarith),
             cos_neg_of_pi_div_two_lt_of_lt (show π / 2 < s - π by linarith) (by linarith)])
  · have val : ∀ a, TrefoilFront.curve a 2 = 0 →
        0 < TrefoilFront.curve a 1 → a ∈ Ico 0 π →
        (((0 : Fin 1), a + π), ((0 : Fin 1), a)) ∈ frontCrossings TrefoilFront.trefoil := by
      intro a hz hy' ha
      refine ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨ha.1, by linarith [ha.2]⟩, ?_, ?_, ?_⟩
      · exact (half a).1
      · change TrefoilFront.curve (a + π) 2 = TrefoilFront.curve a 2
        rw [(half a).2.1, hz, neg_zero]
      · change TrefoilFront.curve (a + π) 1 < TrefoilFront.curve a 1
        rw [(half a).2.2]; linarith
    have val' : ∀ a, TrefoilFront.curve a 2 = 0 →
        TrefoilFront.curve a 1 < 0 → a ∈ Ico 0 π →
        (((0 : Fin 1), a), ((0 : Fin 1), a + π)) ∈ frontCrossings TrefoilFront.trefoil := by
      intro a hz hy' ha
      refine ⟨⟨ha.1, by linarith [ha.2]⟩, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_, ?_, ?_⟩
      · exact (half a).1.symm
      · change TrefoilFront.curve a 2 = TrefoilFront.curve (a + π) 2
        rw [(half a).2.1, hz, neg_zero]
      · change TrefoilFront.curve a 1 < TrefoilFront.curve (a + π) 1
        rw [(half a).2.2]; linarith
    have zero : ∀ a, (cos a + sin a = 0 ∨ cos a * sin a = -(1 / 4)) →
        TrefoilFront.curve a 2 = 0 := fun a h => by
      have e : TrefoilFront.curve a 2 = (cos a + sin a) *
          (1 - cos a * sin a + 80 * (cos a * sin a) ^ 3) := by
        simp [TrefoilFront.curve, TrefoilFront.w]
      rw [e]
      rcases h with h | h <;> rw [h] <;> norm_num
    have quarter : ∀ a, π / 2 < a → a < π → 0 < sin a ∧ cos a < 0 := fun a h h' =>
      ⟨sin_pos_of_pos_of_lt_pi (by linarith) h',
        cos_neg_of_pi_div_two_lt_of_lt h (by linarith)⟩
    have w7 : cos (7 * π / 12) * sin (7 * π / 12) = -(1 / 4) := by
      have := sin_two_mul (7 * π / 12)
      rw [show 2 * (7 * π / 12) = π / 6 + π by ring, sin_add_pi, sin_pi_div_six] at this
      linarith
    have w11 : cos (11 * π / 12) * sin (11 * π / 12) = -(1 / 4) := by
      have := sin_two_mul (11 * π / 12)
      rw [show 2 * (11 * π / 12) = 2 * π - π / 6 by ring, sin_two_pi_sub, sin_pi_div_six] at this
      linarith
    have cs : cos (3 * π / 4) + sin (3 * π / 4) = 0 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, sin_pi_sub]; simp
    intro h
    rcases h with e | e | e <;> rw [e]
    · rw [show 19 * π / 12 = 7 * π / 12 + π by ring]
      refine val' _ (zero _ (Or.inr w7)) ?_ ⟨by linarith, by linarith⟩
      obtain ⟨p, q⟩ := quarter (7 * π / 12) (by linarith) (by linarith)
      rw [hy, w7]; linarith
    · rw [show 23 * π / 12 = 11 * π / 12 + π by ring]
      refine val' _ (zero _ (Or.inr w11)) ?_ ⟨by linarith, by linarith⟩
      obtain ⟨p, q⟩ := quarter (11 * π / 12) (by linarith) (by linarith)
      rw [hy, w11]; linarith
    · rw [show 7 * π / 4 = 3 * π / 4 + π by ring]
      refine val _ (zero _ (Or.inl cs)) ?_ ⟨by linarith, by linarith⟩
      obtain ⟨p, q⟩ := quarter (3 * π / 4) (by linarith) (by linarith)
      have w3 : cos (3 * π / 4) * sin (3 * π / 4) = -(1 / 2) := by
        have := sin_two_mul (3 * π / 4)
        rw [show 2 * (3 * π / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two] at this
        linarith
      rw [hy, w3]; linarith

/-- Value. The three crossings of the trefoil are positive. -/
theorem frontWrithe_trefoil : frontWrithe TrefoilFront.trefoil = 3 := by
  have hpi := pi_pos
  rw [frontWrithe, finsum_mem_congr rfl (g := fun _ => 1) fun q hq => ?_, frontCrossings_trefoil,
    finsum_mem_insert _ (by simp; intros; linarith) (by simp),
    finsum_mem_pair (by simp; intros; linarith)]
  · rfl
  · obtain ⟨⟨i, s⟩, j, t⟩ := q
    obtain ⟨-, -, h0, h2, h1⟩ := hq
    simp only at h0 h2 h1
    have hne : ¬ Diagram.SameParam i j s t := by
      rintro ⟨rfl, k, hk⟩
      obtain rfl : s = t + k * (2 * π) := by linarith
      rw [show TrefoilFront.trefoil i (t + k * (2 * π)) = TrefoilFront.trefoil i t from
        (TrefoilFront.trefoil.periodic i).int_mul k t] at h1
      exact lt_irrefl _ h1
    obtain ⟨hc, hn, hz⟩ := trefoil_double h0 h2 hne
    refine if_pos ?_
    simp only [deriv_trefoil_zero, hc, hn, neg_mul_neg]
    rcases TrefoilFront.w_of_apply_two_eq_zero hz with e | e <;>
      simp only [TrefoilFront.w] at e <;> rw [e] <;> norm_num

/-- Value. The Thurston–Bennequin number of the right-handed trefoil with its standard front is
`1`: three positive crossings, four cusps. -/
theorem isThurstonBennequinNumber_trefoil (z : ℤ) :
    TrefoilFront.trefoil.IsThurstonBennequinNumber z ↔ z = 1 := by
  have h1 : TrefoilFront.trefoil.IsThurstonBennequinNumber 1 :=
    ⟨isLegendrian_trefoil, _, legendrianIsotopic_refl isLegendrian_trefoil,
      hasGenericFront_trefoil, by
        rw [IsFrontNumber, frontWrithe_trefoil, frontCuspCount_trefoil]; norm_num⟩
  exact ⟨fun h => h.unique h1, fun h => h ▸ h1⟩

/-- Property. Only Legendrian links have a Thurston–Bennequin number. -/
theorem isLegendrian_of_number {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {z : ℤ}
    (h : L.IsThurstonBennequinNumber z) : L.IsLegendrian :=
  h.1

/-- Non-example. Three tilted saucers through one point: a triple point. -/
theorem not_hasGenericFront_fan : ¬ fan.HasGenericFront := fun h => by
  have hs : ∀ a b : Fin 3, a ≠ b → ¬ Diagram.SameParam a b (π / 2) (π / 2) :=
    fun a b hab e => hab e.1
  rcases h.2.2.2 0 1 2 (π / 2) (π / 2) (π / 2)
    ((fan_pi_div_two 0).1.trans (fan_pi_div_two 1).1.symm)
    ((fan_pi_div_two 0).2.trans (fan_pi_div_two 1).2.symm)
    ((fan_pi_div_two 1).1.trans (fan_pi_div_two 2).1.symm)
    ((fan_pi_div_two 1).2.trans (fan_pi_div_two 2).2.symm) with e | e | e <;>
    exact hs _ _ (by decide) e

/-- Non-example. A cusp with `x' = x'' = 0` is not semicubical. -/
theorem not_hasGenericFront_flatCusp : ¬ flatCusp.HasGenericFront := fun h =>
  h.2.1 0 0 deriv_flatCusp_zero.1 deriv_flatCusp_zero.2

/-- Property. Stabilisation lowers the number by one.  On every component of a generic front a
zigzag can be inserted: outside a short arc the link is unchanged, the smooth type is kept, the
crossings are the same, there are two more cusps, and the number is one less. -/
theorem number_stabilisation {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.HasGenericFront) (i : Fin n) :
    ∃ (S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (t₀ r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ j t, (j ≠ i ∨ ∀ k : ℤ, r < |t - k * (2 * π) - t₀|) → S j t = L j t) ∧
      S.HasGenericFront ∧ L.IsotopicB S ∧ frontCrossings S = frontCrossings L ∧
      frontCuspCount S = frontCuspCount L + 2 ∧
      ∀ z, L.IsThurstonBennequinNumber z ↔ S.IsThurstonBennequinNumber (z - 1) := by
  obtain ⟨t₀, hx, hsimple⟩ := FurtherTheory.Legendrian.exists_clear_point h i
  obtain ⟨r, D, hD, hsite⟩ := FurtherTheory.Legendrian.exists_isSite hx hsimple
  have hs := hsite (D / 2) (half_pos hD).ne' (by rw [abs_of_pos (half_pos hD)]; linarith)
  obtain ⟨c, hc⟩ := even_frontCuspCount L h.2.1
  have hz : L.IsFrontNumber (L.frontWrithe - c) := by
    rw [IsFrontNumber, hc]; push_cast; ring
  have hL : L.IsThurstonBennequinNumber (L.frontWrithe - c) :=
    ⟨h.1, L, legendrianIsotopic_refl h.1, h, hz⟩
  have hS := FurtherTheory.Legendrian.number_stabilised hs h hz
  refine ⟨FurtherTheory.Legendrian.stabilised hs, t₀, r, hs.pos, hs.lt_one, fun j t ho => ?_,
    FurtherTheory.Legendrian.hasGenericFront_stabilised hs h,
    FurtherTheory.Legendrian.isotopicB_stabilised hs,
    FurtherTheory.Legendrian.crossings_stabilised hs,
    FurtherTheory.Legendrian.frontCuspCount_stabilised hs h,
    fun z => ⟨fun hz' => ?_, fun hz' => ?_⟩⟩
  · refine (FurtherTheory.Legendrian.stabilised_of_not_onArc hs ?_).1
    rintro ⟨e, k, hk⟩
    rcases ho with ho | ho
    · exact ho e
    · exact absurd hk (not_le.2 (ho k))
  · rwa [hz'.unique hL]
  · rwa [show z = L.frontWrithe - c by linarith [hz'.unique hS]]

/-- Property. Every Legendrian link has, in its smooth type, a stabilised Legendrian link whose
number is one less and which is not Legendrian isotopic to it. -/
theorem exists_stabilised {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {z : ℤ}
    (h : L.IsThurstonBennequinNumber z) (i : Fin n) :
    ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.Equivalent S ∧
      S.IsThurstonBennequinNumber (z - 1) ∧ ¬ L.LegendrianIsotopic S := by
  obtain ⟨-, L', hiso, hgen, hz⟩ := id h
  obtain ⟨S, -, -, -, -, -, -, hS, -, -, hnum⟩ := number_stabilisation hgen i
  have hSz := (hnum z).1 ((number_invariant hiso z).1 h)
  obtain ⟨σ, F, hF, h0, h1, -⟩ := hiso
  exact ⟨S, ⟨σ, IsotopicB.trans ⟨F, hF, h0, h1⟩ hS⟩, hSz,
    fun hc => absurd (number_unique ((number_invariant hc z).1 h) hSz) (by omega)⟩

/-- The curves which lead from the flying saucer at `u = 0` to the unit circle at `u = 1`. -/
def roundingCurve (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos t, (1 - u) * (-3 * (sin t * cos t)) + u * sin t,
    (1 - u) * sin t ^ 3 + 4 * u * (1 - u) * sin t]

/-- Example. The flying saucer is an unknot: it is smoothly isotopic to the unit circle. -/
theorem saucer_isotopicB_planeCircle : saucer.IsotopicB planeCircle := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => roundingCurve p.1 p.2 := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [roundingCurve] <;> fun_prop
  have hu : ∀ u : ℝ, ContDiff ℝ ∞ (roundingCurve u) := fun u =>
    hsm.comp ((contDiff_const (c := u)).prodMk contDiff_id)
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (roundingCurve u) t ≠ 0 := fun u hu' t h => by
    have hd : DifferentiableAt ℝ (roundingCurve u) t := (hu u).differentiable (by simp) t
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp only [PiLp.zero_apply] at h0 h1 h2
    rw [deriv_euclidean_apply hd] at h0 h1 h2
    have e0 : deriv (fun x => cos x) t = -sin t := by simp
    have e1 : deriv (fun x => (1 - u) * (-3 * (sin x * cos x)) + u * sin x) t =
        (1 - u) * (-3 * (cos t * cos t + sin t * -sin t)) + u * cos t :=
      (((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).const_mul (-3)).const_mul (1 - u)).add
        ((hasDerivAt_sin t).const_mul u)).deriv
    have e2 : deriv (fun x => (1 - u) * sin x ^ 3 + 4 * u * (1 - u) * sin x) t =
        (1 - u) * ((3 : ℕ) * sin t ^ 2 * cos t) + 4 * u * (1 - u) * cos t :=
      ((((hasDerivAt_sin t).pow 3).const_mul (1 - u)).add
        ((hasDerivAt_sin t).const_mul (4 * u * (1 - u)))).deriv
    have hs : sin t = 0 := by
      have : deriv (fun x => cos x) t = 0 := h0
      linarith
    have h1' : (1 - u) * (-3 * (cos t * cos t + sin t * -sin t)) + u * cos t = 0 := e1 ▸ h1
    have h2' : (1 - u) * ((3 : ℕ) * sin t ^ 2 * cos t) + 4 * u * (1 - u) * cos t = 0 := e2 ▸ h2
    rw [hs] at h1' h2'
    have hc : cos t ≠ 0 := fun hc => by simpa [hs, hc] using sin_sq_add_cos_sq t
    have h3 : u * (1 - u) = 0 := by
      have : (4 * (u * (1 - u))) * cos t = 0 := by linear_combination h2'
      linarith [(mul_eq_zero.1 this).resolve_right hc]
    rcases mul_eq_zero.1 h3 with e | e
    · rw [e] at h1'
      exact hc (mul_self_eq_zero.1 (by linarith))
    · rw [show u = 1 by linarith] at h1'
      exact hc (by linarith)
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, roundingCurve u s = roundingCurve u t →
      ∃ k : ℤ, s - t = k * (2 * π) := fun u hu' s t h => by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp [roundingCurve] at h0 h1 h2
    refine angle_eq h0 ?_
    rcases eq_or_eq_neg_of_sq_eq_sq (sin s) (sin t) (by rw [sin_sq, sin_sq, h0]) with e | e
    · exact e
    · rcases eq_or_lt_of_le hu'.2 with rfl | hlt
      · linarith
      · rw [e] at h2
        have hz : sin t * ((1 - u) * (sin t ^ 2 + 4 * u)) = 0 := by
          linear_combination (-(1 : ℝ) / 2) * h2
        rcases mul_eq_zero.1 hz with hz | hz
        · rw [e, hz, neg_zero]
        · have := (mul_eq_zero.1 hz).resolve_left (by linarith)
          have : sin t = 0 := by nlinarith [hu'.1]
          rw [e, this, neg_zero]
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := fun v =>
    Link.ofContDiff (fun _ => roundingCurve (smoothTransition v)) (fun _ => hu _)
      (fun _ t => by simp [roundingCurve, sin_add_two_pi, cos_add_two_pi])
      (fun _ t => himm _ ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩ t)
      fun i j s t h => ⟨Subsingleton.elim i j,
        hinj _ ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩ s t h⟩
  refine ⟨F, fun i => ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hsm.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  · exact Link.ext fun i t => by simp [F, roundingCurve, saucer, curve]
  · exact Link.ext fun i t => by simp [F, roundingCurve, planeCircle]; rfl

/-- Example. Stabilised again and again, the flying saucer gives unknots with every number
`-1 - m`. -/
theorem exists_unknot_with_number (m : ℕ) :
    ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      planeCircle.IsotopicB S ∧ S.IsThurstonBennequinNumber (-1 - m) := by
  induction m with
  | zero =>
    exact ⟨saucer, saucer_isotopicB_planeCircle.symm,
      by simpa using isThurstonBennequinNumber_saucer⟩
  | succ m ih =>
    obtain ⟨S, hS, hz⟩ := ih
    obtain ⟨T, ⟨σ, hT⟩, hz', -⟩ := exists_stabilised hz 0
    rw [Subsingleton.elim σ 1, reindex_one] at hT
    refine ⟨T, hS.trans hT, ?_⟩
    rwa [show (-1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 - m - 1 by push_cast; ring]

/-- Value. A cusp of the tilted copy touches the saucer.  The front is perturbed before it is read:
the number is `-2`, as for the disjoint fronts reached by lifting the copy. -/
theorem isThurstonBennequinNumber_tilted (z : ℤ) :
    (pairOf 10 1 1 curve_ne_tilt).IsThurstonBennequinNumber z ↔ z = -2 := by
  have hiso : (pairOf 10 1 1 curve_ne_tilt).LegendrianIsotopic
      (pairOf 10 1 100 (FurtherTheory.Legendrian.curve_ne_tilt_at 100)) := by
    refine ⟨Equiv.refl _, fun u => pairOf 10 1 (1 + 99 * u)
      (FurtherTheory.Legendrian.curve_ne_tilt_at _), fun i => ?_, ?_, ?_,
      fun u => isLegendrian_pairOf _ _ _ _⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      refine ContDiff.contMDiff ?_
      rw [contDiff_euclidean]
      intro k
      fin_cases i <;> fin_cases k <;> simp [pairOf, curve] <;> fun_prop
    · exact Link.ext fun i t => by simp [pairOf, Link.reindex, Link.sublink]
    · exact Link.ext fun i t => by norm_num [pairOf]
  have hgen : (pairOf 10 1 100
      (FurtherTheory.Legendrian.curve_ne_tilt_at 100)).HasGenericFront := by
    refine ⟨isLegendrian_pairOf _ _ _ _, fun i t h => ?_,
      fun i j s t h0 h2 hne => absurd (FurtherTheory.Legendrian.high_sameParam h0 h2) hne,
      fun i j k s t u h0 h2 _ _ => Or.inl (FurtherTheory.Legendrian.high_sameParam h0 h2)⟩
    rw [funext fun u => FurtherTheory.Legendrian.deriv_pairOf_zero _ _ _ _ i u]
    rw [FurtherTheory.Legendrian.deriv_pairOf_zero, neg_eq_zero] at h
    simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
    intro hc
    nlinarith [sin_sq_add_cos_sq t]
  have hc : frontCrossings (pairOf 10 1 100 (FurtherTheory.Legendrian.curve_ne_tilt_at 100)) = ∅ :=
      by
    refine eq_empty_iff_forall_notMem.2 fun ⟨⟨i, s⟩, j, t⟩ ⟨_, _, h0, h2, h1⟩ => ?_
    obtain ⟨e, k, hk⟩ := FurtherTheory.Legendrian.high_sameParam h0 h2
    simp only at e hk h1
    subst e
    rw [show s = t + k * (2 * π) by linarith,
      ((pairOf 10 1 100 (FurtherTheory.Legendrian.curve_ne_tilt_at 100)).periodic i).int_mul k t]
      at h1
    exact lt_irrefl _ h1
  have h : (pairOf 10 1 1 curve_ne_tilt).IsThurstonBennequinNumber (-2) := by
    refine ⟨isLegendrian_pairOf _ _ _ _, _, hiso, hgen, ?_⟩
    rw [IsFrontNumber, frontWrithe, hc, finsum_mem_empty,
      show frontCuspCount (pairOf 10 1 100 (FurtherTheory.Legendrian.curve_ne_tilt_at 100)) = 4
        from FurtherTheory.Legendrian.ncard_turns_pairOf _ _ _ _]
    norm_num
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Property. Reversing the orientation of all components keeps the number. -/
theorem number_reverse {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {z : ℤ}
    (h : L.IsThurstonBennequinNumber z) : L.reverse.IsThurstonBennequinNumber z := by
  have dd : ∀ (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) i t c,
      deriv (M.reverse i) t c = -deriv (M i) (-t) c := fun M i t c => by
    change deriv (fun x => M i (-x)) t c = _
    rw [deriv_comp_neg]
    rfl
  have leg : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, M.IsLegendrian →
      M.reverse.IsLegendrian := fun M hM i t => by
    rw [dd, dd, hM i (-t), mul_neg]
    rfl
  obtain ⟨hL, M, ⟨σ, F, hF, h0, h1, hFL⟩, hg, hz⟩ := h
  have same : ∀ {i j : Fin n} {s t : ℝ}, Diagram.SameParam i j (-s) (-t) →
      Diagram.SameParam i j s t := fun ⟨e, k, hk⟩ => ⟨e, -k, by push_cast; linarith⟩
  have hg' : M.reverse.HasGenericFront := by
    refine ⟨leg M hg.1, fun i t h => ?_, fun i j s t e0 e2 hne => ?_,
      fun i j k s t u e0 e2 e0' e2' => ?_⟩
    · rw [dd, neg_eq_zero] at h
      rw [funext fun u => dd M i u 0, deriv.fun_neg, deriv_comp_neg (f := fun u => deriv (M i) u 0),
        neg_neg]
      exact hg.2.1 i (-t) h
    · rw [dd, neg_ne_zero]
      exact hg.2.2.1 i j (-s) (-t) e0 e2 fun e => hne (same e)
    · exact (hg.2.2.2 i j k (-s) (-t) (-u) e0 e2 e0' e2').imp same (Or.imp same same)
  refine ⟨leg L hL, M.reverse, ⟨σ, fun u => (F u).reverse,
    IsSmoothFamily.reorient hF _, ?_, ?_, fun u => leg _ (hFL u)⟩, hg', ?_⟩
  · simp only [h0]
    rfl
  · simp only [h1]
  -- the parameter `t` of the reverse is the parameter `-t` of the link
  let m : ℝ → ℝ := fun t => toIcoMod two_pi_pos 0 (-t)
  have mmem : ∀ t, m t ∈ Ico 0 (2 * π) := fun t => by
    simpa [m] using toIcoMod_mem_Ico two_pi_pos 0 (-t)
  have mval : ∀ t, ∃ k : ℤ, m t = -t - k * (2 * π) := fun t =>
    ⟨toIcoDiv two_pi_pos 0 (-t), by simp only [m]; rw [toIcoMod, zsmul_eq_mul]⟩
  have minv : ∀ t ∈ Ico 0 (2 * π), m (m t) = t := fun t ht => by
    obtain ⟨k, hk⟩ := mval t
    simp only [m] at hk ⊢
    rw [hk, show -(-t - k * (2 * π)) = t + k • (2 * π) by rw [zsmul_eq_mul]; ring,
      toIcoMod_add_zsmul, (toIcoMod_eq_self two_pi_pos).2 (by simpa using ht)]
  have mper : ∀ i t, M i (m t) = M.reverse i t ∧
      deriv (M i) (m t) = deriv (M i) (-t) := fun i t => by
    obtain ⟨k, hk⟩ := mval t
    rw [hk]
    exact FurtherTheory.Legendrian.periodic_apply M i (-t) k
  let g : Fin n × ℝ → Fin n × ℝ := fun p => (p.1, m p.2)
  have gg : ∀ p : Fin n × ℝ, p.2 ∈ Ico 0 (2 * π) → g (g p) = p :=
    fun p hp => Prod.ext rfl (minv _ hp)
  have hcusp : frontCuspCount M.reverse = frontCuspCount M := by
    unfold frontCuspCount
    rw [← InjOn.ncard_image (f := g) fun p hp q hq e => by
      rw [← gg p hp.1, ← gg q hq.1, e]]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hd⟩, rfl⟩
      rw [dd, neg_eq_zero] at hd
      exact ⟨mmem _, by simp only [g]; rw [(mper q.1 q.2).2]; exact hd⟩
    · rintro ⟨hp, hd⟩
      refine ⟨g p, ⟨mmem _, ?_⟩, gg p hp⟩
      rw [dd, neg_eq_zero]
      simp only [g]
      rw [← (mper p.1 (m p.2)).2, minv _ hp]
      exact hd
  have hwr : frontWrithe M.reverse = frontWrithe M := by
    unfold frontWrithe
    refine finsum_mem_eq_of_bijOn (fun q => (g q.1, g q.2)) ⟨?_, ?_, ?_⟩ ?_
    · rintro ⟨⟨i, s⟩, j, t⟩ ⟨hs, ht, e0, e2, e1⟩
      refine ⟨mmem _, mmem _, ?_⟩
      simp only [g, (mper _ _).1]
      exact ⟨e0, e2, e1⟩
    · rintro q ⟨hq, hq', -⟩ q' ⟨hr, hr', -⟩ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by rw [← gg _ hq, ← gg _ hr, e.1]) (by rw [← gg _ hq', ← gg _ hr', e.2])
    · rintro ⟨p, p'⟩ ⟨hp, hp', e0, e2, e1⟩
      refine ⟨(g p, g p'), ⟨mmem _, mmem _, ?_⟩, by simp only [gg _ hp, gg _ hp']⟩
      simp only [g, ← (mper _ (m _)).1, minv _ hp, minv _ hp']
      exact ⟨e0, e2, e1⟩
    · rintro ⟨⟨i, s⟩, j, t⟩ _
      simp only [g, dd, (mper _ _).2, neg_mul_neg]
  rw [IsFrontNumber, hwr, hcusp]
  exact hz

end

end Knot.Link.LegendrianSanity
