/-
Families of curve systems with the properties of an unfolding, singular links and Vassiliev
invariants.
-/
import Canon.Clasper.CurveSystem
import Canon.Knot.FiniteType
import Canon.Knot.TripleProduct
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.FigureEight
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Vassiliev.SingularExamples
import Canon.Lemmas.Vassiliev.LinkingInvariant
import Canon.Lemmas.Vassiliev.Perturbation
import Canon.Lemmas.Vassiliev.Pushoff

/-!
# Unfoldings of curve systems and singular links

A family of systems of closed curves that has the smoothness, the velocities, the coincidences
and the positively oriented frames asked of an unfolding is an unfolding, in the sense of
`Knot.MarkedSingularLink.IsUnfolding`, of the singular link in its centre, and conversely.  The
hypotheses are stated clause by clause, so that the file does not depend on the definition of
the Vassiliev–Goussarov filtration.

## Main results

* `Clasper.branchParam_injective`: the marked parameters of the double points of such a family
  are pairwise different points; the frames exclude repeated double points and the coincidences
  exclude triple points.
* `Clasper.singularLinkOfFamily`, `Clasper.isUnfolding_singularLinkOfFamily`,
  `Clasper.isUnsignedResolution_singularLinkOfFamily`: the singular link, its unfolding and its complete
  resolution.
* `Clasper.sum_sign_smul_eq_zero_of_isVassilievOfOrderLE`: a Vassiliev invariant of order at most
  `d` vanishes on the signed sum of the corners when there are more than `d` double points.
* `Clasper.velocity_closedFamily_ne_zero`, `Clasper.closedFamily_eq_iff`,
  `Clasper.isPositiveFrame_closedFamily`: the converse, clause by clause.
* `Clasper.isPositiveFrame_euclidean_iff_tripleProduct`: positive frames of Euclidean `3`-space.
* `Clasper.linkingNumber_crossingResolution_sub`: the linking numbers of the two resolutions of
  two circles meeting in a point differ by one.
* `Clasper.Link.equivalent_of_unfoldings`: for closed curves in a finite-dimensional real normed
  space the resolutions depend only on the singular link.  Two families with the clauses of an
  unfolding, the same centre and the same marked points have equivalent members on the same
  side of every wall: the straight-line family between them stays a family of links close to
  the centre, by the perturbation lemma, and isotopy extension applies.
* `Clasper.exists_isUnfolding_isPositiveFrame`: in dimension three every singular link of closed
  curves has an unfolding with positively oriented frames.
-/

open scoped Manifold ContDiff
open Set Module

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ}

/-- The vectors of a positively oriented frame are linearly independent. -/
theorem IsPositiveFrame.linearIndependent {o : Manifold.Orientation I M} {p : M} {v : Fin 3 → E}
    (h : IsPositiveFrame o p v) : LinearIndependent ℝ v := by
  obtain ⟨h3, b, hb, -⟩ := h
  have hv : v = fun i => b (Fin.cast h3.symm i) := by
    funext i
    rw [hb]
    rfl
  rw [hv]
  exact b.linearIndependent.comp _ (Fin.cast_injective _)

/-! ### The marked parameters of a family with the coincidences and frames of an unfolding -/

/-- The two marked parameters of the `l`-th double point of a family: `A l` for `true` and
`B l` for `false`. -/
def branchParam (A B : Fin k → CurveParam a c) (l : Fin k) (b : Bool) : CurveParam a c :=
  bif b then A l else B l

/-- The coincidences of a member of a family, in terms of the marked parameters. -/
theorem eq_iff_branchParam {X : Type*} {F : (Fin k → ℝ) → CurveParam a c → X}
    {A B : Fin k → CurveParam a c}
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam a c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (u : Fin k → ℝ) (x y : CurveParam a c) :
    F u x = F u y ↔ SameParam x y ∨ ∃ l b, u l = 0 ∧ SameParam x (branchParam A B l b) ∧
      SameParam y (branchParam A B l !b) := by
  rw [hinj]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨l, true, hl, h1, h2⟩
    · exact ⟨l, false, hl, h1, h2⟩
  · rintro ⟨l, b, hl, h1, h2⟩
    cases b
    · exact ⟨l, hl, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨l, hl, Or.inl ⟨h1, h2⟩⟩

section Branch

variable {o : Manifold.Orientation I M} {F : (Fin k → ℝ) → CurveParam a c → M}
  {A B : Fin k → CurveParam a c}

/-- Where a double point is present, the two branches separate at non-zero speed. -/
theorem drift_sub_ne_zero
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    {u : Fin k → ℝ} {l : Fin k} (hl : u l = 0) :
    drift I F u l (A l) - drift I F u l (B l) ≠ 0 := by
  have h := (hframe u l hl).linearIndependent.ne_zero 2
  simpa using h

/-- If two marked parameters have the same image in every member of the family in which the
coordinate `l` vanishes, they cannot be the two parameters of a double point. -/
theorem false_of_forall_apply_eq
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    {l : Fin k} (h : ∀ s : ℝ, F (Function.update (0 : Fin k → ℝ) l s) (A l) =
      F (Function.update (0 : Fin k → ℝ) l s) (B l)) : False := by
  have hd : drift I F 0 l (A l) = drift I F 0 l (B l) := by
    unfold drift
    rw [funext h]
    rfl
  exact drift_sub_ne_zero hframe (u := 0) (l := l) rfl (sub_eq_zero.2 hd)

/-- The two marked parameters of a double point are different points. -/
theorem not_sameParam_of_frame
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam a c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    (l : Fin k) : ¬ SameParam (A l) (B l) := fun h =>
  false_of_forall_apply_eq hframe fun _ => (hinj _ _ _).2 (Or.inl h)

/-- Two different double points do not have the same pair of marked parameters. -/
theorem false_of_sameParam_pair
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam a c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    {l l' : Fin k} (hne : l ≠ l') {b b' : Bool}
    (h1 : SameParam (branchParam A B l b) (branchParam A B l' b'))
    (h2 : SameParam (branchParam A B l !b) (branchParam A B l' !b')) : False := by
  have key : ∀ u : Fin k → ℝ, u l = 0 →
      F u (branchParam A B l' b') = F u (branchParam A B l' !b') := by
    intro u hu
    have e1 : F u (branchParam A B l b) = F u (branchParam A B l !b) :=
      (eq_iff_branchParam hinj u _ _).2
        (Or.inr ⟨l, b, hu, SameParam.refl _, SameParam.refl _⟩)
    have e2 : F u (branchParam A B l b) = F u (branchParam A B l' b') :=
      (hinj u _ _).2 (Or.inl h1)
    have e3 : F u (branchParam A B l !b) = F u (branchParam A B l' !b') :=
      (hinj u _ _).2 (Or.inl h2)
    rw [← e2, ← e3, e1]
  refine false_of_forall_apply_eq hframe (l := l') fun s => ?_
  have hu : Function.update (0 : Fin k → ℝ) l' s l = 0 := by
    rw [Function.update_of_ne hne]
    rfl
  cases b' with
  | false => exact (key _ hu).symm
  | true => exact key _ hu

/-- The marked parameters of the double points are pairwise different points. -/
theorem branchParam_injective
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam a c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    {l l' : Fin k} {b b' : Bool}
    (h : SameParam (branchParam A B l b) (branchParam A B l' b')) : l = l' ∧ b = b' := by
  have hN : ∀ (m : Fin k) (e : Bool),
      ¬ SameParam (branchParam A B m e) (branchParam A B m !e) := by
    intro m e he
    cases e with
    | false => exact not_sameParam_of_frame hinj hframe m he.symm
    | true => exact not_sameParam_of_frame hinj hframe m he
  by_cases hll : l = l'
  · subst hll
    refine ⟨rfl, ?_⟩
    by_contra hb
    have hb' : b' = !b := by
      cases b <;> cases b' <;> simp_all
    subst hb'
    exact hN l b h
  · exfalso
    let u : Fin k → ℝ := fun m => if m = l ∨ m = l' then 0 else 1
    have hul : u l = 0 := by simp [u]
    have hul' : u l' = 0 := by simp [u]
    have hu : ∀ m, u m = 0 → m = l ∨ m = l' := by
      intro m hm
      by_contra hcon
      simp [u, hcon] at hm
    have e1 : F u (branchParam A B l b) = F u (branchParam A B l !b) :=
      (eq_iff_branchParam hinj u _ _).2
        (Or.inr ⟨l, b, hul, SameParam.refl _, SameParam.refl _⟩)
    have e2 : F u (branchParam A B l' b') = F u (branchParam A B l' !b') :=
      (eq_iff_branchParam hinj u _ _).2
        (Or.inr ⟨l', b', hul', SameParam.refl _, SameParam.refl _⟩)
    have e3 : F u (branchParam A B l b) = F u (branchParam A B l' b') :=
      (hinj u _ _).2 (Or.inl h)
    have e4 : F u (branchParam A B l !b) = F u (branchParam A B l' !b') := by
      rw [← e1, e3, e2]
    rcases (eq_iff_branchParam hinj u _ _).1 e4 with h5 | ⟨m, e, hm, h6, h7⟩
    · exact false_of_sameParam_pair hinj hframe hll h h5
    · rcases hu m hm with rfl | rfl
      · by_cases hbe : e = b
        · subst hbe
          exact hN m e h6.symm
        · have he : e = !b := by
            cases b <;> cases e <;> simp_all
          subst he
          rw [Bool.not_not] at h7
          exact hN l' b' (h.symm.trans h7.symm)
      · by_cases hbe : e = b'
        · subst hbe
          exact hN l b (h.trans h6.symm)
        · have he : e = !b' := by
            cases b' <;> cases e <;> simp_all
          subst he
          rw [Bool.not_not] at h7
          exact hN m b' h7.symm

end Branch

/-! ### Families of closed curves and singular links -/

/-- The point of the circles named by a parameter of a curve system without arcs. -/
def closedParam : CurveParam 0 c → Fin c × ℝ :=
  Sum.elim (fun p => p.1.elim0) id

/-- A parameter of a curve system without arcs is the parameter of a circle that `closedParam`
reads off. -/
theorem inr_closedParam (x : CurveParam 0 c) : Sum.inr (closedParam x) = x := by
  rcases x with p | p
  · exact p.1.elim0
  · rfl

/-- Parameters of a curve system without arcs stand for the same point exactly when they name
the same point of the circles. -/
theorem sameParam_iff_closedParam {x y : CurveParam 0 c} :
    SameParam x y ↔ Knot.SameParam (closedParam x) (closedParam y) := by
  conv_lhs => rw [← inr_closedParam x, ← inr_closedParam y]
  exact sameParam_inr_inr

section Closed

variable {o : Manifold.Orientation I M} {F : (Fin k → ℝ) → CurveParam 0 c → M}
  {A B : Fin k → CurveParam 0 c}

omit [IsManifold I 1 M] in
/-- The velocity of a closed curve of a curve system, as the velocity of a curve. -/
theorem velocity_eq_knot_velocity (S : CurveParam 0 c → M) (x : CurveParam 0 c) :
    velocity I S x =
      Knot.velocity I (fun s => S (Sum.inr ((closedParam x).1, s))) (closedParam x).2 := by
  rcases x with p | p
  · exact p.1.elim0
  · rfl

omit [IsManifold I 1 M] in
/-- The drift of a point of a family on a wall, as the velocity of a curve. -/
theorem drift_eq_knot_velocity (F : (Fin k → ℝ) → CurveParam 0 c → M) {u : Fin k → ℝ} {l : Fin k}
    (hl : u l = 0) (x : CurveParam 0 c) :
    drift I F u l x = Knot.velocity I (fun s => F (Function.update u l s)
      (Sum.inr ((closedParam x).1, (closedParam x).2))) 0 := by
  rcases x with p | p
  · exact p.1.elim0
  · unfold drift
    rw [hl]
    rfl

variable [IsManifold I ∞ M] [T2Space M]

/-- The singular link in the centre of a family of systems of closed curves in a Hausdorff smooth
manifold that has the smoothness, the velocities, the coincidences and the frames of an
unfolding: its double points are the points marked by `A` and `B`. -/
def singularLinkOfFamily
    (hsmooth : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ (u : Fin k → ℝ) (x : CurveParam 0 c), velocity I (F u) x ≠ 0)
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam 0 c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    (hproper : ∀ (j : Fin c) (t : ℝ), I.IsInteriorPoint (F 0 (Sum.inr (j, t)))) :
    Knot.MarkedSingularLink I M c k :=
  Knot.MarkedSingularLink.mk
    (toFun := fun i t => F 0 (Sum.inr (i, t)))
    (branch := fun l b => closedParam (branchParam A B l b))
    (contMDiff := fun i => (hsmooth i).comp (contMDiff_const.prodMk contMDiff_id))
    (mfderiv_ne_zero := fun i t h0 => by
      apply hvel 0 (Sum.inr (i, t))
      rw [velocity_inr, h0]
      rfl)
    (isInteriorPoint := hproper)
    (eq_iff := fun p q => by
      rw [eq_iff_branchParam hinj 0 (Sum.inr p) (Sum.inr q), sameParam_iff_closedParam]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨l, b, -, h1, h2⟩
        exact ⟨l, b, sameParam_iff_closedParam.1 h1, sameParam_iff_closedParam.1 h2⟩
      · rintro ⟨l, b, h1, h2⟩
        exact ⟨l, b, rfl, sameParam_iff_closedParam.2 h1, sameParam_iff_closedParam.2 h2⟩)
    (branch_injective := fun j b j' b' h =>
      branchParam_injective hinj hframe (sameParam_iff_closedParam.2 h))
    (transversal := fun j => by
      have h := Knot.linearIndependent_pair_of_three (hframe 0 j rfl).linearIndependent
      rw [velocity_eq_knot_velocity, velocity_eq_knot_velocity] at h
      exact h)

/-- A family of systems of closed curves with the smoothness, the velocities, the coincidences
and the frames of an unfolding unfolds the singular link in its centre. -/
theorem isUnfolding_singularLinkOfFamily
    (hsmooth : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ (u : Fin k → ℝ) (x : CurveParam 0 c), velocity I (F u) x ≠ 0)
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam 0 c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    (hproper : ∀ (j : Fin c) (t : ℝ), I.IsInteriorPoint (F 0 (Sum.inr (j, t)))) :
    (singularLinkOfFamily hsmooth hvel hinj hframe hproper).IsUnfolding
      fun u i t => F u (Sum.inr (i, t)) := by
  refine ⟨hsmooth, fun _ _ => rfl, fun u i t h0 => ?_, fun u p q => ?_, fun u j hu => ?_⟩
  · apply hvel u (Sum.inr (i, t))
    rw [velocity_inr, h0]
    rfl
  · rw [eq_iff_branchParam hinj u (Sum.inr p) (Sum.inr q), sameParam_iff_closedParam]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨l, b, hl, h1, h2⟩
      exact ⟨l, b, hl, sameParam_iff_closedParam.1 h1, sameParam_iff_closedParam.1 h2⟩
    · rintro ⟨l, b, hl, h1, h2⟩
      exact ⟨l, b, hl, sameParam_iff_closedParam.2 h1, sameParam_iff_closedParam.2 h2⟩
  · have h := (hframe u j hu).linearIndependent
    rw [velocity_eq_knot_velocity, velocity_eq_knot_velocity, drift_eq_knot_velocity F hu,
      drift_eq_knot_velocity F hu] at h
    exact h

/-- The sign of a corner: the product of the signs of its coordinates is `-1` to the number of
coordinates named `false`. -/
theorem prod_sign_eq_neg_one_pow (ε : Fin k → Bool) :
    (∏ l, if ε l then (1 : ℤ) else (-1)) =
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext j
  simp

/-- The links at the corners of a family of systems of closed curves with the smoothness, the
velocities, the coincidences and the frames of an unfolding form a complete resolution of the
singular link in its centre. -/
theorem isUnsignedResolution_singularLinkOfFamily
    (hsmooth : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ (u : Fin k → ℝ) (x : CurveParam 0 c), velocity I (F u) x ≠ 0)
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam 0 c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    (hproper : ∀ (j : Fin c) (t : ℝ), I.IsInteriorPoint (F 0 (Sum.inr (j, t))))
    {P : Fin 0 × Bool → M} {R : (Fin k → Bool) → Link I M P c}
    (hR : ∀ ε, (R ε).curves = F fun l => if ε l then 1 else -1) :
    (singularLinkOfFamily hsmooth hvel hinj hframe hproper).IsUnsignedResolution fun ε => (R ε).toLink :=
  ⟨_, isUnfolding_singularLinkOfFamily hsmooth hvel hinj hframe hproper,
    fun ε i t => congrFun (hR ε) (Sum.inr (i, t))⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- A Vassiliev invariant of order at most `d` vanishes on the signed sum of the links at the
corners of a family of systems of closed curves with the smoothness, the velocities, the
coincidences and the frames of an unfolding with more than `d` double points. -/
theorem sum_sign_smul_eq_zero_of_isVassilievOfOrderLE {d : ℕ} (hdk : d < k)
    (hsmooth : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ (u : Fin k → ℝ) (x : CurveParam 0 c), velocity I (F u) x ≠ 0)
    (hinj : ∀ (u : Fin k → ℝ) (x y : CurveParam 0 c), F u x = F u y ↔ SameParam x y ∨ ∃ l,
      u l = 0 ∧ ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)])
    (hproper : ∀ (j : Fin c) (t : ℝ), I.IsInteriorPoint (F 0 (Sum.inr (j, t))))
    {P : Fin 0 × Bool → M} {R : (Fin k → Bool) → Link I M P c}
    (hR : ∀ ε, (R ε).curves = F fun l => if ε l then 1 else -1)
    {G : Type*} [AddCommGroup G] {v : Knot.Link I M c → G}
    (hv : Knot.Link.IsVassilievOfOrderLE d v) :
    ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) • v (R ε).toLink = 0 := by
  have := (R fun _ => true).toLink.isManifold
  have := (R fun _ => true).toLink.t2Space
  have h := hv.2 k _ _ hdk (isUnsignedResolution_singularLinkOfFamily hsmooth hvel hinj hframe hproper hR)
  simp only [prod_sign_eq_neg_one_pow]
  exact h

end Closed

/-! ### From unfoldings of singular links to families of curve systems -/

/-- The family of curve systems without arcs made of a family of closed curves. -/
def closedFamily {X : Type*} (F : (Fin k → ℝ) → Fin c → ℝ → X) (u : Fin k → ℝ) :
    CurveParam 0 c → X :=
  Sum.elim (fun p => p.1.elim0) fun p => F u p.1 p.2

section Converse

variable {K : Knot.MarkedSingularLink I M c k} {F : (Fin k → ℝ) → Fin c → ℝ → M}

omit [IsManifold I 1 M] in
/-- The members of an unfolding of a singular link have nowhere vanishing velocity. -/
theorem velocity_closedFamily_ne_zero (hF : K.IsUnfolding F) (u : Fin k → ℝ)
    (x : CurveParam 0 c) : velocity I (closedFamily F u) x ≠ 0 := by
  rcases x with p | p
  · exact p.1.elim0
  · intro h
    exact hF.mfderiv_ne_zero u p.1 p.2 (mfderiv_real_eq_zero_of_apply_one h)

omit [IsManifold I 1 M] in
/-- The coincidences of the members of an unfolding of a singular link, for parameters of curve
systems. -/
theorem closedFamily_eq_iff (hF : K.IsUnfolding F) (u : Fin k → ℝ) (x y : CurveParam 0 c) :
    closedFamily F u x = closedFamily F u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (Sum.inr (K.branch l true)) ∧ SameParam y (Sum.inr (K.branch l false))) ∨
        (SameParam x (Sum.inr (K.branch l false)) ∧ SameParam y (Sum.inr (K.branch l true)))) := by
  rcases x with p | p
  · exact p.1.elim0
  rcases y with q | q
  · exact q.1.elim0
  change F u p.1 p.2 = F u q.1 q.2 ↔ _
  rw [hF.eq_iff u p q]
  simp only [sameParam_inr_inr]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, b, hl, h1, h2⟩
    cases b
    · exact ⟨l, hl, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨l, hl, Or.inl ⟨h1, h2⟩⟩
  · rintro ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨l, true, hl, h1, h2⟩
    · exact ⟨l, false, hl, h1, h2⟩

/-- The frames of an unfolding of a singular link, in terms of the velocities and drifts of
the family of curve systems. -/
theorem isPositiveFrame_closedFamily {o : Manifold.Orientation I M}
    (hpos : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
      IsPositiveFrame o (F u (K.branch l true).1 (K.branch l true).2)
        ![Knot.velocity I (F u (K.branch l true).1) (K.branch l true).2,
          Knot.velocity I (F u (K.branch l false).1) (K.branch l false).2,
          Knot.velocity I (fun s => F (Function.update u l s) (K.branch l true).1
              (K.branch l true).2) 0 -
            Knot.velocity I (fun s => F (Function.update u l s) (K.branch l false).1
              (K.branch l false).2) 0])
    (u : Fin k → ℝ) (l : Fin k) (hl : u l = 0) :
    IsPositiveFrame o (closedFamily F u (Sum.inr (K.branch l true)))
      ![velocity I (closedFamily F u) (Sum.inr (K.branch l true)),
        velocity I (closedFamily F u) (Sum.inr (K.branch l false)),
        drift I (closedFamily F) u l (Sum.inr (K.branch l true)) -
          drift I (closedFamily F) u l (Sum.inr (K.branch l false))] := by
  have h := hpos u l hl
  unfold drift
  rw [hl]
  exact h

end Converse

/-! ### Euclidean `3`-space -/

/-- In Euclidean `3`-space with its standard orientation, three vectors form a positively
oriented basis exactly when their triple product is positive. -/
theorem isPositiveFrame_euclidean_iff_tripleProduct (p x y z : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame (Manifold.Orientation.euclidean 3) p ![x, y, z] ↔
      0 < Knot.tripleProduct x y z := by
  have h1 : Knot.tripleProduct x y z = x 0 * y 1 * z 2 - x 0 * z 1 * y 2 - y 0 * x 1 * z 2 +
      y 0 * z 1 * x 2 + z 0 * x 1 * y 2 - z 0 * y 1 * x 2 := by
    rw [Knot.tripleProduct, Matrix.det_fin_three]
    simp
    ring
  rw [isPositiveFrame_euclidean_iff, det_basisFun_eq, h1]
  exact Iff.rfl

/-- In a family of systems of closed curves in Euclidean `3`-space with the frames of an
unfolding, the triple product of the velocities of the two branches and the velocity of their
separation is positive on the walls. -/
theorem tripleProduct_pos_of_family {F : (Fin k → ℝ) → CurveParam 0 c → EuclideanSpace ℝ (Fin 3)}
    {A B : Fin k → CurveParam 0 c}
    (hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
      IsPositiveFrame (Manifold.Orientation.euclidean 3) (F u (A l))
        ![velocity (𝓡 3) (F u) (A l), velocity (𝓡 3) (F u) (B l),
          drift (𝓡 3) F u l (A l) - drift (𝓡 3) F u l (B l)])
    (u : Fin k → ℝ) (l : Fin k) (hl : u l = 0) :
    0 < Knot.tripleProduct
      (Knot.velocity (𝓡 3) (fun s => F u (Sum.inr ((closedParam (A l)).1, s)))
        (closedParam (A l)).2)
      (Knot.velocity (𝓡 3) (fun s => F u (Sum.inr ((closedParam (B l)).1, s)))
        (closedParam (B l)).2)
      (Knot.velocity (𝓡 3) (fun s => F (Function.update u l s)
          (Sum.inr ((closedParam (A l)).1, (closedParam (A l)).2))) 0 -
        Knot.velocity (𝓡 3) (fun s => F (Function.update u l s)
          (Sum.inr ((closedParam (B l)).1, (closedParam (B l)).2))) 0) := by
  have h := hframe u l hl
  rw [velocity_eq_knot_velocity, velocity_eq_knot_velocity, drift_eq_knot_velocity F hl,
    drift_eq_knot_velocity F hl] at h
  exact (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).1 h

/-! ### Two circles pushed through each other -/

open Knot Vassiliev in
/-- In the family of two circles pushed through each other, the velocities of the two branches
and the velocity of their separation have positive triple product. -/
theorem tripleProduct_crossingFamilyPi_pos (u : Fin 1 → ℝ) (l : Fin 1) (hl : u l = 0) :
    0 < tripleProduct
      (Knot.velocity (𝓡 3) (crossingFamilyPi u (crossingCircles.branch l true).1)
        (crossingCircles.branch l true).2)
      (Knot.velocity (𝓡 3) (crossingFamilyPi u (crossingCircles.branch l false).1)
        (crossingCircles.branch l false).2)
      (Knot.velocity (𝓡 3) (fun s => crossingFamilyPi (Function.update u l s)
          (crossingCircles.branch l true).1 (crossingCircles.branch l true).2) 0 -
        Knot.velocity (𝓡 3) (fun s => crossingFamilyPi (Function.update u l s)
          (crossingCircles.branch l false).1 (crossingCircles.branch l false).2) 0) := by
  rw [crossingCircles_branch, velocity_crossingFamilyPi_true, velocity_crossingFamilyPi_false,
    velocity_crossingFamilyPi_sub u l hl, tripleProduct, Matrix.det_fin_three]
  simp

open Knot Vassiliev in
/-- The two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (3 + cos t, 0, sin t)`, which lie apart,
have a linking number greater by one than the same circles with the second one centred at
`(1, 0, 0)`, the Hopf link. -/
theorem linkingNumber_crossingResolution_sub :
    (crossingResolution fun _ => true).linkingNumber 0 1 -
      (crossingResolution fun _ => false).linkingNumber 0 1 = 1 :=
  isUnfolding_crossingFamily.linkingNumber_sub_of_mixed
    (tripleProduct_crossingFamilyPi_pos 0 0 rfl) (fun _ _ _ => rfl) (by decide) true rfl rfl

open Knot Vassiliev in
/-- The first component of the positive resolution of the crossing is the unit circle of the
horizontal plane. -/
theorem crossingResolution_true_zero (t : ℝ) :
    crossingResolution (fun _ => true) 0 t = !₂[Real.cos t, Real.sin t, 0] := by
  change xyCircle 0 t = _
  rw [xyCircle, zero_add]

open Knot Vassiliev in
/-- The second component of the positive resolution of the crossing is the unit circle about the
point `(3, 0, 0)` in the vertical plane: it is not linked with the first. -/
theorem crossingResolution_true_one (t : ℝ) :
    crossingResolution (fun _ => true) 1 t = !₂[3 + Real.cos t, 0, Real.sin t] := by
  change xzCircle (crossingCentre 1) t = _
  rw [crossingCentre_one, xzCircle]

open Knot Vassiliev in
/-- The first component of the negative resolution of the crossing is the unit circle of the
horizontal plane. -/
theorem crossingResolution_false_zero (t : ℝ) :
    crossingResolution (fun _ => false) 0 t = !₂[Real.cos t, Real.sin t, 0] := by
  change xyCircle 0 t = _
  rw [xyCircle, zero_add]

open Knot Vassiliev in
/-- The second component of the negative resolution of the crossing is the unit circle about the
point `(1, 0, 0)` in the vertical plane: it is linked with the first. -/
theorem crossingResolution_false_one (t : ℝ) :
    crossingResolution (fun _ => false) 1 t = !₂[1 + Real.cos t, 0, Real.sin t] := by
  change xzCircle (crossingCentre (-1)) t = _
  rw [crossingCentre_neg_one, xzCircle]

/-! ### Frames with the same first two vectors -/

section Convex

/-- Two bases with the same orientation that differ in one vector only: the first basis with
this vector replaced by a combination of the two vectors with non-negative coefficients, not
both zero, is linearly independent. -/
theorem linearIndependent_update_combo {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℝ W] (b b' : Basis ι ℝ W) (ho : b.orientation = b'.orientation)
    (i₂ : ι) (hb' : ∀ i, i ≠ i₂ → b' i = b i) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s + t) :
    LinearIndependent ℝ (Function.update (b : ι → W) i₂ (s • b i₂ + t • b' i₂)) := by
  have hdet : 0 < b.det b' := (Basis.orientation_eq_iff_det_pos b b').1 ho
  have hupd : Function.update (b : ι → W) i₂ (b' i₂) = b' := by
    funext i
    by_cases hi : i = i₂
    · subst hi
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hi, hb' i hi]
  have key : b.det (Function.update (b : ι → W) i₂ (s • b i₂ + t • b' i₂)) =
      s + t * b.det b' := by
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_smul, Function.update_eq_self, hupd, Basis.det_self]
    simp
  have hpos : 0 < b.det (Function.update (b : ι → W) i₂ (s • b i₂ + t • b' i₂)) := by
    rw [key]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst ⊢
      exact mul_pos hst hdet
    · exact add_pos_of_pos_of_nonneg hs' (mul_nonneg ht hdet.le)
  exact (b.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hpos.ne')).1

/-- Two positively oriented frames with the same first two vectors: the first two vectors and a
combination of the third vectors with non-negative coefficients, not both zero, are linearly
independent. -/
theorem IsPositiveFrame.linearIndependent_combo {o : Manifold.Orientation I M} {p : M}
    {v₀ v₁ w w' : E} (h : IsPositiveFrame o p ![v₀, v₁, w])
    (h' : IsPositiveFrame o p ![v₀, v₁, w']) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s + t) : LinearIndependent ℝ ![v₀, v₁, s • w + t • w'] := by
  classical
  obtain ⟨h3, b, hb, hbo⟩ := h
  obtain ⟨h3', b', hb', hbo'⟩ := h'
  have hsurj : ∀ i : Fin (finrank ℝ E), ∃ j : Fin 3, i = Fin.cast h3.symm j := fun i =>
    ⟨Fin.cast h3 i, by simp⟩
  have hagree : ∀ i, i ≠ Fin.cast h3.symm 2 → b' i = b i := by
    intro i hi
    obtain ⟨j, rfl⟩ := hsurj i
    rw [hb, hb']
    fin_cases j
    · rfl
    · rfl
    · exact absurd rfl hi
  have hli := linearIndependent_update_combo b b' (hbo.trans hbo'.symm) (Fin.cast h3.symm 2)
    hagree hs ht hst
  have e : (![v₀, v₁, s • w + t • w'] : Fin 3 → E) =
      Function.update (b : Fin (finrank ℝ E) → TangentSpace I p) (Fin.cast h3.symm 2)
        (s • b (Fin.cast h3.symm 2) + t • b' (Fin.cast h3.symm 2)) ∘ Fin.cast h3.symm := by
    funext j
    fin_cases j
    · show _ = Function.update (b : Fin (finrank ℝ E) → TangentSpace I p) (Fin.cast h3.symm 2) _
        (Fin.cast h3.symm 0)
      rw [Function.update_of_ne (by simp [Fin.ext_iff]), hb]
      rfl
    · show _ = Function.update (b : Fin (finrank ℝ E) → TangentSpace I p) (Fin.cast h3.symm 2) _
        (Fin.cast h3.symm 1)
      rw [Function.update_of_ne (by simp [Fin.ext_iff]), hb]
      rfl
    · show _ = Function.update (b : Fin (finrank ℝ E) → TangentSpace I p) (Fin.cast h3.symm 2) _
        (Fin.cast h3.symm 2)
      rw [Function.update_self, hb, hb']
      rfl
  rw [e]
  exact hli.comp _ (Fin.cast_injective _)

end Convex

/-! ### The resolutions of a singular link of closed curves in a normed space -/

section Resolutions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of closed curves in a vector space that is smooth as a map of manifolds is smooth
in the sense of calculus. -/
theorem contDiff_of_contMDiff_closed {F : (Fin k → ℝ) → CurveParam 0 c → V} (j : Fin c)
    (h : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2))) :
    ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

variable [FiniteDimensional ℝ V]

/-- Members of a family of systems of closed curves at two points on the same side of every
wall are carried to each other by an ambient isotopy. -/
theorem exists_diffeomorph_family_of_segment
    {F : (Fin k → ℝ) → CurveParam 0 c → V} {A B : Fin k → CurveParam 0 c}
    (hsm : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ u x, velocity 𝓘(ℝ, V) (F u) x ≠ 0)
    (hinj : ∀ u x y, F u x = F u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    {u u' : Fin k → ℝ} (huu' : ∀ l, 0 < u l * u' l) :
    ∃ ψ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ContDiff ℝ ∞ (fun p : ℝ × V => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      ∀ j t, ψ 1 (F u (Sum.inr (j, t))) = F u' (Sum.inr (j, t)) := by
  set w : ℝ → Fin k → ℝ := fun s l => (1 - s) * u l + s * u' l with hw
  have hw0 : w 0 = u := by
    funext l
    simp [hw]
  have hw1 : w 1 = u' := by
    funext l
    simp [hw]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l, w s l ≠ 0 := by
    intro s hs l h0
    have hu : u l ≠ 0 := fun h => by
      have := huu' l
      rw [h, zero_mul] at this
      exact lt_irrefl _ this
    have h1 : 0 < (1 - s) * u l ^ 2 + s * (u l * u' l) := by
      have hsq : 0 < u l ^ 2 := by positivity
      rcases le_total (u l ^ 2) (u l * u' l) with hle | hle
      · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hle)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hle), huu' l]
    have h2 : (1 - s) * u l ^ 2 + s * (u l * u' l) = u l * w s l := by
      simp only [hw]
      ring
    rw [h2, h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have hG : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => F (w p.1) (Sum.inr (j, p.2)) := by
    intro j
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (w p.1, p.2) := by
      refine ContDiff.prodMk (contDiff_pi.2 fun l => ?_) contDiff_snd
      simp only [hw]
      fun_prop
    exact (contDiff_of_contMDiff_closed j (hsm j)).comp h1
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := Knot.exists_diffeomorph_family_of_curveFamily_Icc
    (F := fun s j t => F (w s) (Sum.inr (j, t))) hG
    (fun s _ j t => ((hinj (w s) _ _).2 (Or.inl (sameParam_add_two_pi j t))))
    (fun s _ j t h0 => hvel (w s) (Sum.inr (j, t)) ((velocity_inr_eq_deriv _ _ _).trans h0))
    (fun s hs i j x y hxy => by
      rcases (hinj (w s) _ _).1 hxy with h | ⟨l, hl, -⟩
      · exact sameParam_inr_inr.1 h
      · exact absurd hl (hne s hs l))
  refine ⟨ψ, hψ, hψ0, fun j t => ?_⟩
  have h0 := hψ1 j t
  rwa [hw0, hw1] at h0

/-- Two families of systems of closed curves with the clauses of an unfolding, the same
singular link in the centre and the same marked points: their members at a point close to
the centre and off the walls are carried to each other by an ambient isotopy. -/
theorem exists_diffeomorph_family_of_blend {o : Manifold.Orientation 𝓘(ℝ, V) V}
    {F F' : (Fin k → ℝ) → CurveParam 0 c → V} {A B : Fin k → CurveParam 0 c}
    (hsm : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ x, velocity 𝓘(ℝ, V) (F 0) x ≠ 0)
    (hinj : ∀ u x y, F u x = F u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hfr : ∀ l, IsPositiveFrame o (F 0 (A l)) ![velocity 𝓘(ℝ, V) (F 0) (A l),
      velocity 𝓘(ℝ, V) (F 0) (B l), drift 𝓘(ℝ, V) F 0 l (A l) - drift 𝓘(ℝ, V) F 0 l (B l)])
    (hsm' : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      fun p : (Fin k → ℝ) × ℝ => F' p.1 (Sum.inr (j, p.2)))
    (hinj' : ∀ u x y, F' u x = F' u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hfr' : ∀ l, IsPositiveFrame o (F' 0 (A l)) ![velocity 𝓘(ℝ, V) (F' 0) (A l),
      velocity 𝓘(ℝ, V) (F' 0) (B l), drift 𝓘(ℝ, V) F' 0 l (A l) - drift 𝓘(ℝ, V) F' 0 l (B l)])
    (h0 : F 0 = F' 0) (e : Fin k → ℝ) (he : ∀ l, e l ≠ 0) (he1 : ∀ l, |e l| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ψ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V,
      ContDiff ℝ ∞ (fun p : ℝ × V => ψ p.1 p.2) ∧ ψ 0 = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      ∀ j t, ψ 1 (F (δ • e) (Sum.inr (j, t))) = F' (δ • e) (Sum.inr (j, t)) := by
  classical
  have hf := fun j => contDiff_of_contMDiff_closed j (hsm j)
  have hf' := fun j => contDiff_of_contMDiff_closed j (hsm' j)
  let X : ℝ → (Fin k → ℝ) → Fin c → ℝ → V := fun τ v i t =>
    (1 - τ) • F v (Sum.inr (i, t)) + τ • F' v (Sum.inr (i, t))
  let br : Fin k → Bool → Fin c × ℝ := fun j b => closedParam (bif b then A j else B j)
  have hXsm : ∀ i, ContDiff ℝ ∞ fun w : ℝ × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hf i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hf' i).comp contDiff_snd))
  have hX0 : ∀ τ i, X τ 0 i = fun t => F 0 (Sum.inr (i, t)) := by
    intro τ i
    funext t
    show (1 - τ) • F 0 (Sum.inr (i, t)) + τ • F' 0 (Sum.inr (i, t)) = _
    rw [← h0, ← add_smul, sub_add_cancel, one_smul]
  have hper : ∀ τ u i t, X τ u i (t + 2 * Real.pi) = X τ u i t := by
    intro τ u i t
    show (1 - τ) • F u _ + τ • F' u _ = (1 - τ) • F u _ + τ • F' u _
    rw [(hinj u _ _).2 (Or.inl (sameParam_add_two_pi i t)),
      (hinj' u _ _).2 (Or.inl (sameParam_add_two_pi i t))]
  have himm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (X τ 0 i) t ≠ 0 := by
    intro τ _ i t
    rw [hX0]
    have := hvel (Sum.inr (i, t))
    rwa [velocity_inr_eq_deriv] at this
  have hcoin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p q : Fin c × ℝ, X τ 0 p.1 p.2 = X τ 0 q.1 q.2 →
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ j b, (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
          q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi) := by
    intro τ _ p q hpq
    rw [hX0, hX0] at hpq
    rcases (hinj 0 (Sum.inr p) (Sum.inr q)).1 hpq with h | ⟨l, -, h | h⟩
    · exact Or.inl (sameParam_inr_inr.1 h)
    · exact Or.inr ⟨l, true, sameParam_iff_closedParam.1 h.1, sameParam_iff_closedParam.1 h.2⟩
    · exact Or.inr ⟨l, false, sameParam_iff_closedParam.1 h.1, sameParam_iff_closedParam.1 h.2⟩
  have hwall : ∀ᶠ u in nhds (0 : Fin k → ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, u j = 0 →
      X τ u (br j true).1 (br j true).2 = X τ u (br j false).1 (br j false).2 := by
    refine Filter.Eventually.of_forall fun u τ _ j hj => ?_
    have e1 : F u (A j) = F u (B j) :=
      (hinj u _ _).2 (Or.inr ⟨j, hj, Or.inl ⟨SameParam.refl _, SameParam.refl _⟩⟩)
    have e2 : F' u (A j) = F' u (B j) :=
      (hinj' u _ _).2 (Or.inr ⟨j, hj, Or.inl ⟨SameParam.refl _, SameParam.refl _⟩⟩)
    show (1 - τ) • F u (Sum.inr (closedParam (A j))) + τ • F' u (Sum.inr (closedParam (A j))) =
      (1 - τ) • F u (Sum.inr (closedParam (B j))) + τ • F' u (Sum.inr (closedParam (B j)))
    rw [inr_closedParam, inr_closedParam, e1, e2]
  have hd : ∀ (G : (Fin k → ℝ) → CurveParam 0 c → V),
      (∀ i, ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => G p.1 (Sum.inr (i, p.2))) →
      ∀ (j : Fin k) (x : CurveParam 0 c),
        HasDerivAt (fun s => G (Function.update 0 j s) x) (drift 𝓘(ℝ, V) G 0 j x) 0 := by
    intro G hG j x
    rw [drift_eq_deriv]
    refine DifferentiableAt.hasDerivAt ?_
    rw [← inr_closedParam x]
    have h1 : DifferentiableAt ℝ (fun s : ℝ => ((Function.update (0 : Fin k → ℝ) j s,
        (closedParam x).2) : (Fin k → ℝ) × ℝ)) ((0 : Fin k → ℝ) j) :=
      (hasDerivAt_update (0 : Fin k → ℝ) j _).differentiableAt.prodMk (differentiableAt_const _)
    exact ((hG (closedParam x).1).differentiable (by simp) _).comp _ h1
  have hind : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv (X τ 0 (br j true).1) (br j true).2, deriv (X τ 0 (br j false).1) (br j false).2,
        deriv (fun x => X τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
          deriv (fun x => X τ (Function.update 0 j x) (br j false).1 (br j false).2) 0] := by
    intro τ hτ j
    have hA : deriv (X τ 0 (br j true).1) (br j true).2 = velocity 𝓘(ℝ, V) (F 0) (A j) := by
      rw [hX0]
      conv_rhs => rw [← inr_closedParam (A j)]
      exact (velocity_inr_eq_deriv _ _ _).symm
    have hB : deriv (X τ 0 (br j false).1) (br j false).2 = velocity 𝓘(ℝ, V) (F 0) (B j) := by
      rw [hX0]
      conv_rhs => rw [← inr_closedParam (B j)]
      exact (velocity_inr_eq_deriv _ _ _).symm
    have hpar : ∀ x : CurveParam 0 c,
        deriv (fun s => X τ (Function.update 0 j s) (closedParam x).1 (closedParam x).2) 0 =
          (1 - τ) • drift 𝓘(ℝ, V) F 0 j x + τ • drift 𝓘(ℝ, V) F' 0 j x := by
      intro x
      have h1 := ((hd F hf j x).const_smul (1 - τ)).add ((hd F' hf' j x).const_smul τ)
      have h2 : (fun s => X τ (Function.update 0 j s) (closedParam x).1 (closedParam x).2) =
          fun s => (1 - τ) • F (Function.update 0 j s) x + τ • F' (Function.update 0 j s) x := by
        funext s
        show (1 - τ) • F _ (Sum.inr (closedParam x)) + τ • F' _ (Sum.inr (closedParam x)) = _
        rw [inr_closedParam]
      rw [h2]
      exact h1.deriv
    have hfr2 := hfr' j
    rw [← h0] at hfr2
    have hli := (hfr j).linearIndependent_combo hfr2 (sub_nonneg.2 hτ.2) hτ.1
      (by linarith : (0 : ℝ) < 1 - τ + τ)
    have e3 : deriv (fun x => X τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
        deriv (fun x => X τ (Function.update 0 j x) (br j false).1 (br j false).2) 0 =
        (1 - τ) • (drift 𝓘(ℝ, V) F 0 j (A j) - drift 𝓘(ℝ, V) F 0 j (B j)) +
          τ • (drift 𝓘(ℝ, V) F' 0 j (A j) - drift 𝓘(ℝ, V) F' 0 j (B j)) := by
      rw [show deriv (fun x => X τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 = _
        from hpar (A j), show deriv (fun x => X τ (Function.update 0 j x) (br j false).1
          (br j false).2) 0 = _ from hpar (B j)]
      module
    rw [hA, hB, e3]
    exact hli
  obtain ⟨δ, hδ, hgood⟩ := Vassiliev.Perturbation.exists_pos_forall_abs_le (X := X)
    (T := Icc (0 : ℝ) 1) (br := br) (fun i => (hXsm i).of_le (by simp)) hper isCompact_Icc himm
    hcoin hwall hind
  refine ⟨δ, hδ, ?_⟩
  have hcube : ∀ j, |(δ • e) j| ≤ δ := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (he1 j)
  have hne : ∀ j, (δ • e) j ≠ 0 := fun j => mul_ne_zero hδ.ne' (he j)
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := Knot.exists_diffeomorph_family_of_curveFamily_Icc
    (F := fun τ j t => X τ (δ • e) j t)
    (fun i => (hXsm i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    (fun τ _ i t => hper τ _ i t)
    (fun τ hτ i t => (hgood _ hcube τ hτ).1 i t)
    (fun τ hτ i j x y hxy => by
      rcases ((hgood _ hcube τ hτ).2.1 (i, x) (j, y)).1 hxy with h | ⟨l, b, hl, -⟩
      · exact h
      · exact absurd hl (hne l))
  refine ⟨ψ, hψ, hψ0, fun j t => ?_⟩
  have h1 := hψ1 j t
  have e0 : X 0 (δ • e) j t = F (δ • e) (Sum.inr (j, t)) := by
    show (1 - (0 : ℝ)) • F _ _ + (0 : ℝ) • F' _ _ = _
    simp
  have e1 : X 1 (δ • e) j t = F' (δ • e) (Sum.inr (j, t)) := by
    show (1 - (1 : ℝ)) • F _ _ + (1 : ℝ) • F' _ _ = _
    simp
  rwa [e0, e1] at h1

/-- **The resolutions depend only on the singular link.**  Two families of systems of closed
curves in a finite-dimensional real normed space with the clauses of an unfolding, the same
singular link in the centre and the same marked points: links that are their members at two
points on the same side of every wall are equivalent. -/
theorem Link.equivalent_of_unfoldings {o : Manifold.Orientation 𝓘(ℝ, V) V}
    {F F' : (Fin k → ℝ) → CurveParam 0 c → V} {A B : Fin k → CurveParam 0 c}
    (hsm : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2)))
    (hvel : ∀ u x, velocity 𝓘(ℝ, V) (F u) x ≠ 0)
    (hinj : ∀ u x y, F u x = F u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hfr : ∀ u l, u l = 0 → IsPositiveFrame o (F u (A l)) ![velocity 𝓘(ℝ, V) (F u) (A l),
      velocity 𝓘(ℝ, V) (F u) (B l), drift 𝓘(ℝ, V) F u l (A l) - drift 𝓘(ℝ, V) F u l (B l)])
    (hsm' : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞
      fun p : (Fin k → ℝ) × ℝ => F' p.1 (Sum.inr (j, p.2)))
    (hvel' : ∀ u x, velocity 𝓘(ℝ, V) (F' u) x ≠ 0)
    (hinj' : ∀ u x y, F' u x = F' u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l))))
    (hfr' : ∀ u l, u l = 0 → IsPositiveFrame o (F' u (A l)) ![velocity 𝓘(ℝ, V) (F' u) (A l),
      velocity 𝓘(ℝ, V) (F' u) (B l), drift 𝓘(ℝ, V) F' u l (A l) - drift 𝓘(ℝ, V) F' u l (B l)])
    (h0 : F 0 = F' 0) {u u' : Fin k → ℝ} (huu' : ∀ l, 0 < u l * u' l) {P : Fin 0 × Bool → V}
    {γ γ' : Link 𝓘(ℝ, V) V P c} (hγ : γ.curves = F u) (hγ' : γ'.curves = F' u') :
    γ.Equivalent γ' := by
  let e : Fin k → ℝ := fun l => if 0 < u l then 1 else -1
  have he : ∀ l, e l ≠ 0 := fun l => by
    show (if 0 < u l then (1 : ℝ) else -1) ≠ 0
    split_ifs <;> norm_num
  have he1 : ∀ l, |e l| ≤ 1 := fun l => by
    show |if 0 < u l then (1 : ℝ) else -1| ≤ 1
    split_ifs <;> simp
  obtain ⟨δ, hδ, ψ₂, hψ₂, h20, h21⟩ := exists_diffeomorph_family_of_blend hsm (hvel 0) hinj
    (fun l => hfr 0 l rfl) hsm' hinj' (fun l => hfr' 0 l rfl) h0 e he he1
  have hsign : ∀ l, 0 < u l * (δ • e) l ∧ 0 < (δ • e) l * u' l := by
    intro l
    have h := huu' l
    show 0 < u l * (δ * if 0 < u l then (1 : ℝ) else -1) ∧
      0 < (δ * if 0 < u l then (1 : ℝ) else -1) * u' l
    split_ifs with hu
    · have hu' : 0 < u' l := by
        by_contra hcon
        have := mul_nonpos_of_nonneg_of_nonpos hu.le (not_lt.1 hcon)
        linarith
      exact ⟨by positivity, by positivity⟩
    · have hu0 : u l < 0 := lt_of_le_of_ne (not_lt.1 hu) fun h0 => by
        rw [h0, zero_mul] at h
        exact lt_irrefl _ h
      have hu' : u' l < 0 := by
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg hu0.le (not_lt.1 hcon)
        linarith
      exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨ψ₁, hψ₁, h10, h11⟩ := exists_diffeomorph_family_of_segment hsm hvel hinj
    (u := u) (u' := δ • e) fun l => (hsign l).1
  obtain ⟨ψ₃, hψ₃, h30, h31⟩ := exists_diffeomorph_family_of_segment hsm' hvel' hinj'
    (u := δ • e) (u' := u') fun l => (hsign l).2
  refine ⟨fun s => ((ψ₁ s).trans (ψ₂ s)).trans (ψ₃ s), ?_, ?_, fun t e => e.1.elim0,
    fun i => i.elim0, fun j => ⟨Diffeomorph.refl _ _ _, fun s => rfl, fun s => ?_⟩⟩
  · refine Knot.Link.contMDiff_prod_self_iff_contDiff.2 ?_
    exact hψ₃.comp (contDiff_fst.prodMk (hψ₂.comp (contDiff_fst.prodMk hψ₁)))
  · show ((ψ₁ 0).trans (ψ₂ 0)).trans (ψ₃ 0) = _
    rw [h10, h20, h30, Diffeomorph.trans_refl, Diffeomorph.trans_refl]
  · have e1 : γ.toFun j s = F u (Sum.inr (j, s)) := congrFun hγ (Sum.inr (j, s))
    have e2 : γ'.toFun j s = F' u' (Sum.inr (j, s)) := congrFun hγ' (Sum.inr (j, s))
    show γ'.toFun j s = ψ₃ 1 (ψ₂ 1 (ψ₁ 1 (γ.toFun j s)))
    rw [e1, e2, h11, h21, h31]

omit [FiniteDimensional ℝ V] in
/-- In a normed space a frame that is positively oriented at one point is positively oriented
at every point. -/
theorem IsPositiveFrame.of_normedSpace {o : Manifold.Orientation 𝓘(ℝ, V) V} {p : V}
    {v : Fin 3 → V} (h : IsPositiveFrame o p v) (q : V) : IsPositiveFrame o q v := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  exact ⟨h3, b, hb, hbo.trans
    (Manifold.eq_of_eventually_map_tangentCoordChange_modelSpace 𝓘(ℝ, V) o.toFun
      o.locally_const p q)⟩

omit [FiniteDimensional ℝ V] in
/-- **Every singular link has an unfolding with positive frames.**  A singular link of closed
curves in a real normed space of dimension three has an unfolding in which, on every wall, the
velocities of the two branches at the double point and the velocity of their separation form a
positively oriented frame for the given orientation. -/
theorem exists_isUnfolding_isPositiveFrame (hV : finrank ℝ V = 3)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) (K : Knot.MarkedSingularLink 𝓘(ℝ, V) V c k) :
    ∃ F : (Fin k → ℝ) → Fin c → ℝ → V, K.IsUnfolding F ∧
      ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
        IsPositiveFrame o (F u (K.branch l true).1 (K.branch l true).2)
          ![Knot.velocity 𝓘(ℝ, V) (F u (K.branch l true).1) (K.branch l true).2,
            Knot.velocity 𝓘(ℝ, V) (F u (K.branch l false).1) (K.branch l false).2,
            Knot.velocity 𝓘(ℝ, V) (fun s => F (Function.update u l s) (K.branch l true).1
                (K.branch l true).2) 0 -
              Knot.velocity 𝓘(ℝ, V) (fun s => F (Function.update u l s) (K.branch l false).1
                (K.branch l false).2) 0] := by
  have hN : ∀ l, ∃ N : V, IsPositiveFrame o (0 : V)
      ![deriv (K (K.branch l true).1) (K.branch l true).2,
        deriv (K (K.branch l false).1) (K.branch l false).2, N] := by
    intro l
    obtain ⟨N, hN⟩ := exists_linearIndependent_snoc_of_lt_finrank (K.linearIndependent_deriv l)
      (by rw [hV]; norm_num)
    have e : Fin.snoc ![deriv (K (K.branch l true).1) (K.branch l true).2,
        deriv (K (K.branch l false).1) (K.branch l false).2] N =
        ![deriv (K (K.branch l true).1) (K.branch l true).2,
          deriv (K (K.branch l false).1) (K.branch l false).2, N] := by
      ext i
      fin_cases i <;> rfl
    rw [e] at hN
    rcases isPositiveFrame_or_neg o (0 : V) hV hN with h | h
    · exact ⟨N, h⟩
    · exact ⟨-N, h.neg (o' := o) (neg_neg (o.toFun 0)).symm⟩
  choose N hN using hN
  obtain ⟨Γ, hs, h0, himm, heq, hfr⟩ := Vassiliev.Pushoff.exists_unfolding (K := fun i => K i)
    (br := K.branch) (N := N) K.contDiff K.deriv_ne_zero K.eq_iff K.branch_injective
    fun l => (hN l).linearIndependent
  have hframe : ∀ (u : Fin k → ℝ) (l : Fin k),
      ![deriv (Γ u (K.branch l true).1) (K.branch l true).2,
        deriv (Γ u (K.branch l false).1) (K.branch l false).2,
        deriv (fun s => Γ (Function.update u l s) (K.branch l true).1 (K.branch l true).2) 0 -
          deriv (fun s => Γ (Function.update u l s) (K.branch l false).1 (K.branch l false).2)
            0] = ![deriv (K (K.branch l true).1) (K.branch l true).2,
        deriv (K (K.branch l false).1) (K.branch l false).2, N l] := by
    intro u l
    obtain ⟨hv, ht, hf⟩ := hfr u l
    rw [hv true, hv false, ht, hf, sub_zero]
  refine ⟨Γ, Knot.MarkedSingularLink.isUnfolding_of_contDiff K Γ hs h0 himm heq fun u l _ => ?_,
    fun u l _ => ?_⟩
  · rw [hframe]
    exact (hN l).linearIndependent
  · rw [Knot.velocity_eq_deriv, Knot.velocity_eq_deriv, Knot.velocity_eq_deriv,
      Knot.velocity_eq_deriv, hframe]
    exact (hN l).of_normedSpace _

end Resolutions

end Clasper
