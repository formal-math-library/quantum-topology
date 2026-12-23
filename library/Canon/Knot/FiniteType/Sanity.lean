/-
Tests for `Canon.Knot.FiniteType`: singular links, complete resolutions, Vassiliev invariants.
-/
import Canon.Knot.FiniteType
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.CuspedUnfolding
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SingularCurvesLinking
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.NonLinkCurves
import Canon.Lemmas.Vassiliev.Pushoff
import Canon.Lemmas.Knot.WavyCurves
import Canon.Lemmas.Knot.NonSmoothCurve
import Canon.Lemmas.Vassiliev.LinkingOrder
import Canon.Lemmas.Vassiliev.SignedResolution
import Canon.Lemmas.Vassiliev.SingularExamples
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.Vassiliev.ConwayCoeff
import Canon.Lemmas.Knot.SingularKnotOfDoublePoints
import Canon.Lemmas.Knot.BasicSingularKnots
import Canon.Lemmas.Knot.SingularLinkMarking
import Canon.Lemmas.Knot.VassilievSphere
import Canon.Lemmas.Vassiliev.Rose
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.KnotDegreeTwo
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.Manifold.TwoOriginCircle
import Canon.Lemmas.Manifold.KinkedPlane
import Canon.Lemmas.Clasper.SingularLink
import Canon.Diagram.Presents.Sanity
import Canon.LinkPoly.Conway.Sanity
import Canon.RingTheory.PowerSeries.ExpExpansion.Sanity

namespace Knot

namespace MarkedSingularLink

namespace Sanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-! ### Points of the circles -/

/-- Every parameter point is the same point of the circles as itself. -/
theorem sameParam_refl (p : Fin n × ℝ) : SameParam p p := ⟨rfl, 0, by simp⟩

/-- Being the same point of the circles is a symmetric relation. -/
theorem sameParam_symm {p q : Fin n × ℝ} (h : SameParam p q) : SameParam q p := by
  obtain ⟨h1, m, hm⟩ := h
  exact ⟨h1.symm, -m, by push_cast; linarith⟩

/-- Being the same point of the circles is a transitive relation. -/
theorem sameParam_trans {p q r : Fin n × ℝ} (h : SameParam p q) (h' : SameParam q r) :
    SameParam p r := by
  obtain ⟨h1, m, hm⟩ := h
  obtain ⟨h2, m', hm'⟩ := h'
  exact ⟨h1.trans h2, m + m', by push_cast; linarith⟩

/-- Going once around a circle comes back to the same point of that circle. -/
theorem sameParam_add_two_pi (i : Fin n) (t : ℝ) : SameParam (i, t + 2 * Real.pi) (i, t) :=
  ⟨rfl, 1, by push_cast; ring⟩

/-- The points at the parameters `0` and `π` of a circle are distinct points of it. -/
theorem not_sameParam_zero_pi (i j : Fin n) : ¬ SameParam (i, (0 : ℝ)) (j, Real.pi) := by
  rintro ⟨-, m, hm⟩
  exact pi_ne_int_mul_two_pi (-m) (by push_cast; simp only at hm; linarith)

/-! ### First properties of singular links -/

/-- Each component of a singular link has period `2π`: it is a map of the circle. -/
theorem periodic (K : MarkedSingularLink I M n k) (i : Fin n) : Function.Periodic (K i)
    (2 * Real.pi) :=
  fun t => (K.eq_iff (i, t + 2 * Real.pi) (i, t)).2 (Or.inl (sameParam_add_two_pi i t))

/-- The two preimages of a double point have the same image. -/
theorem apply_branch (K : MarkedSingularLink I M n k) (j : Fin k) :
    K (K.branch j true).1 (K.branch j true).2 = K (K.branch j false).1 (K.branch j false).2 :=
  (K.eq_iff _ _).2 (Or.inr ⟨j, true, sameParam_refl _, sameParam_refl _⟩)

/-- The two preimages of a double point are distinct points of the circles. -/
theorem not_sameParam_branch (K : MarkedSingularLink I M n k) (j : Fin k) :
    ¬ SameParam (K.branch j true) (K.branch j false) := fun h => by
  simpa using (K.branch_injective j true j false h).2

/-- Distinct labels name distinct double points: the map sending `j` to the `j`-th double point
is injective. -/
theorem doublePoint_injective (K : MarkedSingularLink I M n k) :
    Function.Injective fun j => K (K.branch j true).1 (K.branch j true).2 := by
  intro j j' h
  rcases (K.eq_iff _ _).1 h with h1 | ⟨l, b, h1, h2⟩
  · exact (K.branch_injective _ _ _ _ h1).1
  · have e1 := K.branch_injective _ _ _ _ h1
    have e2 := K.branch_injective _ _ _ _ h2
    rw [← e1.2] at e2
    simp at e2

/-- No point has three preimages: of three points of the circles with the same image under a
singular link, two are the same point of the circles.  So a curve with a triple point is not a
singular link. -/
theorem sameParam_or_of_apply_eq (K : MarkedSingularLink I M n k) {p q r : Fin n × ℝ}
    (h : K p.1 p.2 = K q.1 q.2) (h' : K p.1 p.2 = K r.1 r.2) :
    SameParam p q ∨ SameParam p r ∨ SameParam q r :=
  K.sameParam_or_of_eq h h'

/-- The double points of a singular link, described without the labels: the points of the ambient
manifold that are the image of two distinct points of the circles. -/
def doublePoints (K : MarkedSingularLink I M n k) : Set M :=
  {x | ∃ p q : Fin n × ℝ, ¬ SameParam p q ∧ K p.1 p.2 = x ∧ K q.1 q.2 = x}

/-- The double points of a singular link are exactly the images of the labelled preimages. -/
theorem doublePoints_eq_range (K : MarkedSingularLink I M n k) :
    doublePoints K = Set.range fun j => K (K.branch j true).1 (K.branch j true).2 := by
  ext x
  constructor
  · rintro ⟨p, q, hpq, hp, hq⟩
    rcases (K.eq_iff p q).1 (hp.trans hq.symm) with h | ⟨j, b, h1, h2⟩
    · exact absurd h hpq
    · refine ⟨j, ?_⟩
      cases b
      · rw [← hq]
        exact ((K.eq_iff _ _).2 (Or.inl h2)).symm
      · rw [← hp]
        exact ((K.eq_iff _ _).2 (Or.inl h1)).symm
  · rintro ⟨j, rfl⟩
    exact ⟨K.branch j true, K.branch j false, not_sameParam_branch K j, rfl, (apply_branch K j).symm⟩

/-- The number `k` in the type of a singular link is the number of its double points: it is
determined by the curves alone, not by the labelling. -/
theorem ncard_doublePoints (K : MarkedSingularLink I M n k) : (doublePoints K).ncard = k := by
  rw [doublePoints_eq_range, ← Set.image_univ, Set.ncard_image_of_injective _ (doublePoint_injective K),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Two singular link structures on the same curves have the same number of double points. -/
theorem eq_of_toFun_eq {k' : ℕ} (K : MarkedSingularLink I M n k) (K' : MarkedSingularLink I M n k')
    (h : ∀ i t, K i t = K' i t) : k = k' := by
  rw [← ncard_doublePoints K, ← ncard_doublePoints K']
  congr 1
  ext x
  simp only [doublePoints, Set.mem_ofPred_eq, h]

/-! ### The ambient manifold -/

/-- Each circle of a singular link has compact image: it is the image of one period. -/
theorem isCompact_range (K : MarkedSingularLink I M n k) (i : Fin n) : IsCompact (Set.range (K i))
    := by
  have h : K i '' Set.Icc 0 (0 + 2 * Real.pi) = Set.range (K i) :=
    (periodic K i).image_Icc (by positivity) 0
  rw [← h]
  exact isCompact_Icc.image (K.contMDiff i).continuous

/-- The image of each circle of a singular link is a closed subset of the ambient manifold, which
is Hausdorff. -/
theorem isClosed_range (K : MarkedSingularLink I M n k) (i : Fin n) : IsClosed (Set.range (K i)) :=
  haveI := K.t2Space
  (isCompact_range K i).isClosed

/-- The set of points of a singular link is a closed subset of the ambient manifold. -/
theorem isClosed_iUnion_range (K : MarkedSingularLink I M n k) : IsClosed (⋃ i, Set.range (K i)) :=
  isClosed_iUnion_of_finite (isClosed_range K)

/-- Smoothness does not depend on the chart: read in any chart of the atlas of the ambient
manifold, a circle of a singular link is a smooth curve of the model space near each of its
points in the domain of the chart. -/
theorem contMDiffAt_chart_comp (K : MarkedSingularLink I M n k) {e : OpenPartialHomeomorph M H}
    (he : e ∈ atlas H M) (i : Fin n) {t : ℝ} (ht : K i t ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s => e (K i s)) t := by
  have := K.isManifold
  exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) ht).comp t
    ((K.contMDiff i) t)

/-- The immersion condition does not depend on the chart: read in any chart of the atlas of the
ambient manifold, a circle of a singular link has nonzero differential. -/
theorem mfderiv_chart_comp_ne_zero (K : MarkedSingularLink I M n k) {e : OpenPartialHomeomorph M H}
    (he : e ∈ atlas H M) (i : Fin n) {t : ℝ} (ht : K i t ∈ e.source) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => e (K i s)) t ≠ 0 := by
  have := K.isManifold
  have hd := mdifferentiable_of_mem_atlas (I := I) he
  exact mfderiv_comp_ne_zero_of_injective (hd.mdifferentiableAt ht)
    ((K.contMDiff i).mdifferentiable (by simp) t) (hd.mfderiv_injective ht) (K.mfderiv_ne_zero i t)

/-- Transversality does not depend on the chart: read in any chart of the atlas of the ambient
manifold around a double point, the two branches through it have linearly independent
velocities. -/
theorem linearIndependent_velocity_chart_comp (K : MarkedSingularLink I M n k)
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (j : Fin k)
    (hj : K (K.branch j true).1 (K.branch j true).2 ∈ e.source) :
    LinearIndependent ℝ
      ![velocity I (fun s => e (K (K.branch j true).1 s)) (K.branch j true).2,
        velocity I (fun s => e (K (K.branch j false).1 s)) (K.branch j false).2] := by
  have := K.isManifold
  have hd := mdifferentiable_of_mem_atlas (I := I) he
  refine linearIndependent_map_mfderiv (hd.mfderiv_injective hj) (K.transversal j) fun l => ?_
  fin_cases l
  · exact velocity_comp_left rfl (hd.mdifferentiableAt hj)
      ((K.contMDiff _).mdifferentiable (by simp) _)
  · exact velocity_comp_left (apply_branch K j).symm (hd.mdifferentiableAt hj)
      ((K.contMDiff _).mdifferentiable (by simp) _)

/-- A charted space whose charts are not smoothly compatible carries no singular link: the plane
with a second chart bent along a line has none.  Read in the bent chart, its unit circle has a
corner. -/
theorem isEmpty_kinkedPlane : IsEmpty (MarkedSingularLink 𝓘(ℝ, ℝ × ℝ) KinkedPlane n k) :=
  ⟨fun K => KinkedPlane.not_isManifold K.isManifold⟩

/-- A smooth manifold short of the Hausdorff axiom carries no singular link: the product of the
line with two origins and the line has none.  The image of its unit circle through one of the two
origins is not closed. -/
theorem isEmpty_twoOriginLine_prod : IsEmpty
    (MarkedSingularLink (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) (TwoOriginLine × ℝ) n k) :=
  ⟨fun K => TwoOriginLine.not_t2Space_prod K.t2Space⟩

/-! ### The numbering of the double points and the order of their preimages -/

/-- The numbering of the double points and the order of the two preimages of each are a mere
marking of the curves: renumbering the double points by a permutation `σ` and exchanging the two
preimages of the double points `j` with `s j` true gives a singular link with the same curves. -/
theorem exists_relabel (K : MarkedSingularLink I M n k) (σ : Equiv.Perm (Fin k))
    (s : Fin k → Bool) :
    ∃ K' : MarkedSingularLink I M n k, (∀ i t, K' i t = K i t) ∧
      ∀ j b, K'.branch j b = K.branch (σ j) (xor b (s j)) := by
  refine ⟨MarkedSingularLink.mk
            (isManifold := K.isManifold)
            (t2Space := K.t2Space)
            (toFun := K.toFun)
            (branch := fun j b => K.branch (σ j) (xor b (s j)))
            (contMDiff := K.contMDiff)
            (isInteriorPoint := K.isInteriorPoint)
            (mfderiv_ne_zero := K.mfderiv_ne_zero)
            (eq_iff := fun p q => ?_)
            (branch_injective := fun j b j' b' h => ?_)
            (transversal := fun j => ?_), fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [K.eq_iff]
    constructor
    · rintro (h | ⟨j, b, h1, h2⟩)
      · exact Or.inl h
      · refine Or.inr ⟨σ.symm j, xor b (s (σ.symm j)), ?_, ?_⟩
        · simpa using h1
        · simpa using h2
    · rintro (h | ⟨j, b, h1, h2⟩)
      · exact Or.inl h
      · refine Or.inr ⟨σ j, xor b (s j), h1, ?_⟩
        simpa using h2
  · obtain ⟨h1, h2⟩ := K.branch_injective _ _ _ _ h
    have h3 := σ.injective h1
    subst h3
    exact ⟨rfl, by simpa using h2⟩
  · have h := K.transversal (σ j)
    cases hs : s j
    · simpa [hs] using h
    · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
      exact LinearIndependent.pair_symm_iff.1 h

/-- Conversely, two singular links with the same curves differ by such a marking only: their
double points correspond by a permutation `σ`, and the two preimages of corresponding double
points are the same points of the circles, in the same order or exchanged. -/
theorem exists_relabel_of_toFun_eq (K K' : MarkedSingularLink I M n k) (h : ∀ i t, K' i t = K i t) :
    ∃ (σ : Equiv.Perm (Fin k)) (s : Fin k → Bool),
      ∀ j b, SameParam (K'.branch j b) (K.branch (σ j) (xor b (s j))) := by
  have key : ∀ j, ∃ l c, SameParam (K'.branch j true) (K.branch l c) ∧
      SameParam (K'.branch j false) (K.branch l !c) := by
    intro j
    have e := apply_branch K' j
    rw [h, h] at e
    rcases (K.eq_iff _ _).1 e with e1 | e1
    · exact absurd e1 (not_sameParam_branch K' j)
    · exact e1
  choose f c hf1 hf2 using key
  have hinj : Function.Injective f := by
    intro j j' hj
    have a1 := hf1 j
    have a2 := hf2 j
    have b1 := hf1 j'
    rw [← hj] at b1
    rcases Bool.eq_or_eq_not (c j') (c j) with hc | hc
    · rw [hc] at b1
      exact (K'.branch_injective _ _ _ _ (sameParam_trans a1 (sameParam_symm b1))).1
    · rw [hc] at b1
      exact (K'.branch_injective _ _ _ _ (sameParam_trans a2 (sameParam_symm b1))).1
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun j => !c j,
    fun j b => ?_⟩
  cases b
  · simpa using hf2 j
  · simpa using hf1 j

/-! ### Singular links without double points are links -/

/-- A family of curves is a singular link without double points exactly when it is a link in the
interior of the manifold. -/
theorem exists_link_iff_exists_singularLink_zero (γ : Fin n → ℝ → M) :
    ((∃ L : Link I M n, ∀ i t, L i t = γ i t) ∧ ∀ i t, I.IsInteriorPoint (γ i t)) ↔
      ∃ K : MarkedSingularLink I M n 0, ∀ i t, K i t = γ i t := by
  constructor
  · rintro ⟨⟨L, hL⟩, hint⟩
    refine ⟨MarkedSingularLink.mk
              (isManifold := L.isManifold)
              (t2Space := L.t2Space)
              (toFun := L.toFun)
              (branch := fun j => j.elim0)
              (contMDiff := L.contMDiff)
              (mfderiv_ne_zero := L.mfderiv_ne_zero)
              (isInteriorPoint := fun i t => hL i t ▸ hint i t)
              (eq_iff := ?_)
              (branch_injective := fun j => j.elim0)
              (transversal := fun j => j.elim0), hL⟩
    intro p q
    constructor
    · intro h
      exact Or.inl (L.injective h)
    · rintro (⟨h1, m, hm⟩ | ⟨j, -⟩)
      · have hp : p.2 = q.2 + m * (2 * Real.pi) := by linarith
        rw [h1, hp]
        exact ((L.periodic q.1).int_mul m) q.2
      · exact j.elim0
  · rintro ⟨K, hK⟩
    refine ⟨?_, fun i t => hK i t ▸ K.isInteriorPoint i t⟩
    refine ⟨{ isManifold := K.isManifold
              t2Space := K.t2Space
              toFun := K.toFun
              contMDiff' := K.contMDiff
              periodic' := periodic K
              mfderiv_ne_zero' := K.mfderiv_ne_zero
              injective' := ?_ }, hK⟩
    intro i j s t h
    rcases (K.eq_iff (i, s) (j, t)).1 h with h1 | ⟨l, -⟩
    · exact h1
    · exact l.elim0

/-- A singular link with at least one double point is not a link. -/
theorem not_exists_link_of_pos (K : MarkedSingularLink I M n (k + 1)) :
    ¬ ∃ L : Link I M n, ∀ i t, L i t = K i t := by
  rintro ⟨L, hL⟩
  have h := apply_branch K 0
  rw [← hL, ← hL] at h
  exact not_sameParam_branch K 0 (L.injective h)

/-! ### Resolutions of a singular link without double points -/

/-- A singular link without double points has exactly one complete resolution: itself. -/
theorem isUnsignedResolution_zero_iff (K : MarkedSingularLink I M n 0)
    (T : (Fin 0 → Bool) → Link I M n) :
    K.IsUnsignedResolution T ↔ ∀ ε i t, T ε i t = K i t := by
  constructor
  · rintro ⟨F, ⟨-, h0, -⟩, hT⟩ ε i t
    rw [hT ε i t, ← h0 i t]
    congr 1
    exact Subsingleton.elim _ _
  · intro h
    refine ⟨fun _ => K.toFun, ⟨fun i => (K.contMDiff i).comp contMDiff_snd, fun i t => rfl,
      fun _ => K.mfderiv_ne_zero, fun _ p q => ?_, fun _ j => j.elim0⟩, h⟩
    rw [show K.toFun p.1 p.2 = K.toFun q.1 q.2 ↔ _ from K.eq_iff p q]
    constructor
    · rintro (h1 | ⟨j, -⟩)
      · exact Or.inl h1
      · exact j.elim0
    · rintro (h1 | ⟨j, -⟩)
      · exact Or.inl h1
      · exact j.elim0

/-! ### The alternating sum -/

/-- The sign of a sequence of truth values is the product of the signs of its entries, `-1` for
false and `1` for true. -/
theorem sign_eq_prod (ε : Fin k → Bool) :
    (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card =
      ∏ j, if ε j = false then (-1 : ℤ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- For `k ≥ 1` there are as many sequences of `k` truth values of sign `1` as of sign `-1`. -/
theorem sum_sign_eq_zero (hk : 0 < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card = 0 := by
  simp only [sign_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = false then (-1 : ℤ) else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp)

/-- The alternating sum over the resolutions of a single double point is the difference of the
two values. -/
theorem sum_fin_one {A : Type*} [AddCommGroup A] (f : (Fin 1 → Bool) → A) :
    ∑ ε : Fin 1 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f ε =
      f (fun _ => true) - f (fun _ => false) := by
  have h1 : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h => by simpa using congrFun h 0
  have e : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
    ext ε
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hε : ε 0 with _ | _
    · right
      funext j
      rw [Subsingleton.elim j 0, hε]
    · left
      funext j
      rw [Subsingleton.elim j 0, hε]
  rw [e, Finset.sum_pair h1]
  simp [sub_eq_add_neg]

/-- The alternating sum over the sequences of `k + 1` truth values is the alternating sum over
those with first entry true minus the alternating sum over those with first entry false. -/
theorem sum_cons {A : Type*} [AddCommGroup A] (f : (Fin (k + 1) → Bool) → A) :
    ∑ ε : Fin (k + 1) → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f ε =
      ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.cons true ε) -
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.cons false ε) := by
  refine ((Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    show _ • f (Fin.cons true ε) = _
    rw [sign_eq_prod, sign_eq_prod, Fin.prod_univ_succ]
    simp
  · refine Finset.sum_congr rfl fun ε _ => ?_
    show _ • f (Fin.cons false ε) = _
    rw [sign_eq_prod, sign_eq_prod, Fin.prod_univ_succ]
    simp

/-! ### Resolving one double point -/

/-- **Resolving one double point**, the Vassiliev skein relation for complete resolutions.  Let
`T` be a complete resolution of a singular link `K` with `k + 1` double points.  The members of
`T` named true at the double point `0` form a complete resolution of a singular link `K₁` with
`k` double points, and those named false one of a singular link `K₂`; the double points of both
are the other `k` double points of `K`, with the same preimages.  For every function `v` on links
the alternating sum of `v` over `T` is its alternating sum over the resolution of `K₁` minus the
one over the resolution of `K₂`: a singular link with `k + 1` double points gives rise to the
difference of two singular links with `k` double points. -/
theorem exists_isUnsignedResolution_cons [BoundarylessManifold I M] (K : MarkedSingularLink I M n (k + 1))
    {T : (Fin (k + 1) → Bool) → Link I M n} (hT : K.IsUnsignedResolution T) {A : Type*} [AddCommGroup A]
    (v : Link I M n → A) :
    ∃ K₁ K₂ : MarkedSingularLink I M n k,
      (∀ j, K₁.branch j = K.branch j.succ) ∧ (∀ j, K₂.branch j = K.branch j.succ) ∧
      (K₁.IsUnsignedResolution fun ε => T (Fin.cons true ε)) ∧
      (K₂.IsUnsignedResolution fun ε => T (Fin.cons false ε)) ∧
      ∑ ε : Fin (k + 1) → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
        ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T (Fin.cons true ε)) -
          ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
              v (T (Fin.cons false ε)) := by
  have e : ∀ (b : Bool) (ε : Fin k → Bool),
      Function.extend Fin.succ ε (fun _ => b) = Fin.cons b ε := by
    intro b ε
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact Fin.succ_ne_zero l hl),
        Fin.cons_zero]
    · rw [(Fin.succ_injective k).extend_apply, Fin.cons_succ]
  obtain ⟨K₁, h₁, hT₁⟩ := hT.exists_face (Fin.succ_injective k) fun _ => true
  obtain ⟨K₂, h₂, hT₂⟩ := hT.exists_face (Fin.succ_injective k) fun _ => false
  simp only [e] at hT₁ hT₂
  exact ⟨K₁, K₂, h₁, h₂, hT₁, hT₂, sum_cons fun ε => v (T ε)⟩

end General

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n k : ℕ}

/-! ### Singular links and unfoldings in a normed space -/

/-- In a normed space the velocity of a curve is its derivative. -/
theorem velocity_eq_deriv (γ : ℝ → F) (t : ℝ) : velocity 𝓘(ℝ, F) γ t = deriv γ t :=
  mfderiv_apply_one_eq_deriv γ t

/-- In a normed space a curve has nonzero differential exactly where its derivative is nonzero. -/
theorem mfderiv_ne_zero_iff (γ : ℝ → F) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t ≠ 0 ↔ deriv γ t ≠ 0 := by
  constructor
  · intro h h0
    apply h
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  · exact mfderiv_ne_zero_of_deriv_ne_zero

/-- Singular links in a normed space, in terms of ordinary derivatives: curves `γ` with labelled
parameter points `br` form a singular link exactly when the curves are smooth with nowhere
vanishing derivative, their only coincidences besides those of equal points of the circles are
the pairs `br j true`, `br j false`, these `2k` points are pairwise distinct, and the derivatives
at the two points of each pair are linearly independent. -/
theorem exists_singularLink_iff (γ : Fin n → ℝ → F) (br : Fin k → Bool → Fin n × ℝ) :
    (∃ K : MarkedSingularLink 𝓘(ℝ, F) F n k, (∀ i t, K i t = γ i t) ∧ ∀ j b, K.branch j b = br j b)
      ↔
      (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i t, deriv (γ i) t ≠ 0) ∧
        (∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 ↔
          SameParam p q ∨ ∃ j b, SameParam p (br j b) ∧ SameParam q (br j !b)) ∧
        (∀ j b j' b', SameParam (br j b) (br j' b') → j = j' ∧ b = b') ∧
        ∀ j, LinearIndependent ℝ
          ![deriv (γ (br j true).1) (br j true).2, deriv (γ (br j false).1) (br j false).2] := by
  constructor
  · rintro ⟨K, hK, hbr⟩
    have e1 : K.toFun = γ := funext fun i => funext fun t => hK i t
    have e2 : K.branch = br := funext fun j => funext fun b => hbr j b
    subst e1 e2
    refine ⟨fun i => contMDiff_iff_contDiff.1 (K.contMDiff i),
      fun i t => (mfderiv_ne_zero_iff _ _).1 (K.mfderiv_ne_zero i t), K.eq_iff, K.branch_injective,
      fun j => ?_⟩
    have h := K.transversal j
    simp only [velocity_eq_deriv] at h
    exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨MarkedSingularLink.mk
              (toFun := γ)
              (branch := br)
              (contMDiff := fun i => (h1 i).contMDiff)
              (mfderiv_ne_zero := fun i t => (mfderiv_ne_zero_iff _ _).2 (h2 i t))
              (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
              (eq_iff := h3)
              (branch_injective := h4)
              (transversal := fun j => ?_), fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [velocity_eq_deriv]
    exact h5 j

/-- Unfoldings in a normed space, in terms of ordinary derivatives. -/
theorem isUnfolding_iff (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (Γ : (Fin k → ℝ) → Fin n → ℝ → F) :
    K.IsUnfolding Γ ↔
      (∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => Γ x.1 i x.2) ∧ (∀ i t, Γ 0 i t = K i t) ∧
        (∀ u i t, deriv (Γ u i) t ≠ 0) ∧
        (∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), Γ u p.1 p.2 = Γ u q.1 q.2 ↔
          SameParam p q ∨
            ∃ j b, u j = 0 ∧ SameParam p (K.branch j b) ∧ SameParam q (K.branch j !b)) ∧
        ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → LinearIndependent ℝ
          ![deriv (Γ u (K.branch j true).1) (K.branch j true).2,
            deriv (Γ u (K.branch j false).1) (K.branch j false).2,
            deriv (fun s => Γ (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
              deriv (fun s => Γ (Function.update u j s) (K.branch j false).1
                (K.branch j false).2) 0] := by
  unfold IsUnfolding
  simp only [velocity_eq_deriv, mfderiv_ne_zero_iff, contMDiff_pi_prod_iff_contDiff]

end NormedSpace

section Source

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n k : ℕ}

/-! ### Embeddings of a chord diagram on one circle -/

/-- The source's notion given back.  Let `a j` and `b j` be the two ends of the `j`-th of `k`
chords on the circle `ℝ / 2πℤ`.  A curve `γ` in a normed space is the singular knot of a structure
with these chords exactly when it is an embedding of the chord diagram: `γ` is smooth with nowhere
vanishing derivative, `γ s = γ t` holds exactly when `s` and `t` are the same point of the circle
or the two ends of one chord, the `2k` ends are different points of the circle, and the
derivatives at the two ends of each chord are linearly independent. -/
theorem exists_singularKnot_iff (γ : ℝ → F) (a b : Fin k → ℝ) :
    (∃ K : MarkedSingularLink 𝓘(ℝ, F) F 1 k, (∀ t, K 0 t = γ t) ∧
        ∀ j, K.branch j true = (0, a j) ∧ K.branch j false = (0, b j)) ↔
      ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧
        (∀ s t : ℝ, γ s = γ t ↔ (∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨
          ∃ j, ((∃ m : ℤ, s - a j = m * (2 * Real.pi)) ∧ ∃ m : ℤ, t - b j = m * (2 * Real.pi)) ∨
            ((∃ m : ℤ, s - b j = m * (2 * Real.pi)) ∧ ∃ m : ℤ, t - a j = m * (2 * Real.pi))) ∧
        (∀ j j', (∃ m : ℤ, a j - a j' = m * (2 * Real.pi)) → j = j') ∧
        (∀ j j', (∃ m : ℤ, b j - b j' = m * (2 * Real.pi)) → j = j') ∧
        (∀ j j', ¬ ∃ m : ℤ, a j - b j' = m * (2 * Real.pi)) ∧
        ∀ j, LinearIndependent ℝ ![deriv γ (a j), deriv γ (b j)] := by
  have hsp : ∀ s t : ℝ, SameParam ((0 : Fin 1), s) ((0 : Fin 1), t) ↔
      ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun s t => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have hp : ∀ p : Fin 1 × ℝ, p = (0, p.2) := fun p => Prod.ext (Subsingleton.elim _ _) rfl
  set br : Fin k → Bool → Fin 1 × ℝ := fun j c => (0, if c then a j else b j) with hbr
  have key := exists_singularLink_iff (F := F) (fun _ : Fin 1 => γ) br
  constructor
  · rintro ⟨K, hK, hb⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := key.1 ⟨K, fun i t => by rw [Subsingleton.elim i 0]; exact hK t,
      fun j c => by cases c <;> simp [hbr, (hb j).1, (hb j).2]⟩
    refine ⟨h1 0, h2 0, fun s t => ?_, fun j j' h => ?_, fun j j' h => ?_, fun j j' h => ?_,
      fun j => ?_⟩
    · rw [h3 (0, s) (0, t), hsp]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, c, hc1, hc2⟩
        refine ⟨j, ?_⟩
        cases c
        · exact Or.inr ⟨by simpa [hbr] using hc1.2, by simpa [hbr] using hc2.2⟩
        · exact Or.inl ⟨by simpa [hbr] using hc1.2, by simpa [hbr] using hc2.2⟩
      · rintro ⟨j, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩
        · exact ⟨j, true, ⟨rfl, by simpa [hbr] using hc1⟩, ⟨rfl, by simpa [hbr] using hc2⟩⟩
        · exact ⟨j, false, ⟨rfl, by simpa [hbr] using hc1⟩, ⟨rfl, by simpa [hbr] using hc2⟩⟩
    · exact (h4 j true j' true ⟨rfl, by simpa [hbr] using h⟩).1
    · exact (h4 j false j' false ⟨rfl, by simpa [hbr] using h⟩).1
    · have := (h4 j true j' false ⟨rfl, by simpa [hbr] using h⟩).2
      exact absurd this (by decide)
    · simpa [hbr] using h5 j
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have h6' : ∀ j j', ¬ ∃ m : ℤ, b j - a j' = m * (2 * Real.pi) := by
      rintro j j' ⟨m, hm⟩
      exact h6 j' j ⟨-m, by push_cast; linarith⟩
    have e3 : ∀ p q : Fin 1 × ℝ, γ p.2 = γ q.2 ↔
        SameParam p q ∨ ∃ j c, SameParam p (br j c) ∧ SameParam q (br j !c) := by
      intro p q
      rw [hp p, hp q]
      simp only
      rw [h3 p.2 q.2, hsp]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩
        · exact ⟨j, true, ⟨rfl, by simpa [hbr] using hc1⟩, ⟨rfl, by simpa [hbr] using hc2⟩⟩
        · exact ⟨j, false, ⟨rfl, by simpa [hbr] using hc1⟩, ⟨rfl, by simpa [hbr] using hc2⟩⟩
      · rintro ⟨j, c, hc1, hc2⟩
        refine ⟨j, ?_⟩
        cases c
        · exact Or.inr ⟨by simpa [hbr] using hc1.2, by simpa [hbr] using hc2.2⟩
        · exact Or.inl ⟨by simpa [hbr] using hc1.2, by simpa [hbr] using hc2.2⟩
    have e4 : ∀ j c j' c', SameParam (br j c) (br j' c') → j = j' ∧ c = c' := by
      intro j c j' c' h
      have h' := h.2
      cases c <;> cases c' <;> simp only [hbr, if_true, Bool.false_eq_true, if_false] at h'
      · exact ⟨h5 j j' h', rfl⟩
      · exact absurd h' (h6' j j')
      · exact absurd h' (h6 j j')
      · exact ⟨h4 j j' h', rfl⟩
    obtain ⟨K, hK, hb⟩ := key.2 ⟨fun _ => h1, fun _ => h2, e3, e4,
      fun j => by simpa [hbr] using h7 j⟩
    exact ⟨K, fun t => hK 0 t, fun j => ⟨by rw [hb]; simp [hbr], by rw [hb]; simp [hbr]⟩⟩

/-- Every chord diagram on one circle has an embedding in `ℝ³`.  Let `a j` and `b j`, for
`j < k`, be `2k` different points of the circle `ℝ / 2πℤ`, the ends of `k` chords.  Then there is
a singular knot in `ℝ³` with `k` double points whose `j`-th double point has the preimages `a j`
and `b j`. -/
theorem exists_singularKnot_of_chords {k : ℕ} (a b : Fin k → ℝ)
    (ha : ∀ j j', (∃ m : ℤ, a j - a j' = m * (2 * Real.pi)) → j = j')
    (hb : ∀ j j', (∃ m : ℤ, b j - b j' = m * (2 * Real.pi)) → j = j')
    (hab : ∀ j j', ¬ ∃ m : ℤ, a j - b j' = m * (2 * Real.pi)) :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      ∀ j, K.branch j true = (0, a j) ∧ K.branch j false = (0, b j) := by
  obtain ⟨κ, hκ⟩ := Vassiliev.exists_isSingCurve (a := a) (b := b) ⟨ha, hb, hab⟩
  exact ⟨hκ.singularLink ⟨ha, hb, hab⟩, fun j => ⟨rfl, rfl⟩⟩

/-! ### Curves whose multiple points are double points -/

/-- Curves with only transversal double points are singular links, and conversely: closed curves
`γ` in a normed space are the components of a singular link, for some number `k` of double points
and some numbering of them, exactly when they are smooth of period `2π` with nowhere vanishing
derivative, and at every coincidence `γ p = γ q` of two different points of the circles the two
derivatives are linearly independent and no third point of the circles has the same image.  No
chord is given here: the chords are found from the curves, and their finiteness is proved. -/
theorem exists_iff_forall_doublePoint (γ : Fin n → ℝ → F) :
    (∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, F) F n k), ∀ i t, K i t = γ i t) ↔
      (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
        (∀ i t, deriv (γ i) t ≠ 0) ∧
        ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 → ¬ SameParam p q →
          LinearIndependent ℝ ![deriv (γ p.1) p.2, deriv (γ q.1) q.2] ∧
            ∀ r : Fin n × ℝ, γ r.1 r.2 = γ p.1 p.2 → SameParam r p ∨ SameParam r q :=
  MarkedSingularLink.exists_iff_forall_doublePoint γ

/-- A singular link is an embedding of the circles exactly when it has no double point. -/
theorem injective_iff_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : MarkedSingularLink I M n k) :
    (∀ p q : Fin n × ℝ, K p.1 p.2 = K q.1 q.2 → SameParam p q) ↔ k = 0 :=
  K.forall_sameParam_iff_eq_zero

/-- The singular knots that are not knots: a closed curve `γ` in a normed space is a singular link
with one component and at least one double point exactly when it is a smooth immersion of the
circle that is not injective and all of whose multiple points are transversal double points. -/
theorem exists_succ_iff_not_injective (γ : ℝ → F) :
    (∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, F) F 1 (k + 1)), ∀ t, K 0 t = γ t) ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
        (∃ s t : ℝ, γ s = γ t ∧ ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∧
        ∀ s t : ℝ, γ s = γ t → (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
          LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
            ∀ r : ℝ, γ r = γ s →
              (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) :=
  MarkedSingularLink.exists_succ_iff_forall_doublePoint_knot γ

/-! ### The two chord diagrams with two chords -/

/-- An embedding of the chord diagram with two chords that do not cross: the plane curve
`t ↦ (sin t, cos 3t, 0)` is a singular knot with two double points, the first with the preimages
`π/6` and `5π/6`, the second with the preimages `7π/6` and `11π/6`; going once around the circle
one meets the ends of the chords in the order `1 1 2 2`. -/
theorem exists_singularKnot_parallel :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2,
      (∀ t, K 0 t = !₂[Real.sin t, Real.cos (3 * t), 0]) ∧
        K.branch 0 true = (0, Real.pi / 6) ∧ K.branch 0 false = (0, 5 * Real.pi / 6) ∧
        K.branch 1 true = (0, 7 * Real.pi / 6) ∧ K.branch 1 false = (0, 11 * Real.pi / 6) ∧
        0 < Real.pi / 6 ∧ Real.pi / 6 < 5 * Real.pi / 6 ∧ 5 * Real.pi / 6 < 7 * Real.pi / 6 ∧
        7 * Real.pi / 6 < 11 * Real.pi / 6 ∧ 11 * Real.pi / 6 < 2 * Real.pi :=
  BasicSingular.exists_singularKnot_parallel

/-- An embedding of the chord diagram with two crossing chords: the space curve
`t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` is a singular knot with two double points,
the first with the preimages `0` and `π`, the second with the preimages `π/2` and `3π/2`; going
once around the circle one meets the ends of the chords in the order `1 2 1 2`. -/
theorem exists_singularKnot_crossed :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2,
      (∀ t, K 0 t = !₂[Real.sin (2 * t) * (Real.cos t + 1),
          Real.sin (2 * t) * (Real.sin t + 1), Real.cos (2 * t)]) ∧
        K.branch 0 true = (0, 0) ∧ K.branch 1 true = (0, Real.pi / 2) ∧
        K.branch 0 false = (0, Real.pi) ∧ K.branch 1 false = (0, 3 * Real.pi / 2) ∧
        0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧ Real.pi < 3 * Real.pi / 2 ∧
        3 * Real.pi / 2 < 2 * Real.pi :=
  BasicSingular.exists_singularKnot_crossed

end Source

section Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-! ### The marking is a free choice without effect on resolutions -/

/-- The real parameters chosen for the preimages of the double points are a mere marking too:
moving each of them by any whole number of turns gives a singular link with the same curves. -/
theorem exists_shift (K : MarkedSingularLink I M n k) (m : Fin k → Bool → ℤ) :
    ∃ K' : MarkedSingularLink I M n k, (∀ i t, K' i t = K i t) ∧
      ∀ j b, K'.branch j b = ((K.branch j b).1, (K.branch j b).2 + m j b * (2 * Real.pi)) := by
  obtain ⟨K', h1, h2⟩ := K.exists_branch_eq (σ := 1) (s := fun _ => false)
    (br := fun j b => ((K.branch j b).1, (K.branch j b).2 + m j b * (2 * Real.pi)))
    fun j b => by simpa using sameParam_add_int_mul (K.branch j b).1 (K.branch j b).2 (m j b)
  exact ⟨K', fun i t => by rw [h1], fun j b => by rw [h2]⟩

/-- All the markings of given curves: a family of `2k` parameter points is the family of the
preimages of the double points of a singular link with the curves of `K` exactly when it arises
from that of `K` by renumbering the double points, exchanging the two preimages of some of them,
and moving the parameters by whole numbers of turns. -/
theorem exists_branch_eq_iff (K : MarkedSingularLink I M n k) (br : Fin k → Bool → Fin n × ℝ) :
    (∃ K' : MarkedSingularLink I M n k, K'.toFun = K.toFun ∧ K'.branch = br) ↔
      ∃ (σ : Equiv.Perm (Fin k)) (s : Fin k → Bool),
        ∀ j b, (br j b).1 = (K.branch (σ j) (xor b (s j))).1 ∧
          ∃ m : ℤ, (br j b).2 = (K.branch (σ j) (xor b (s j))).2 + m * (2 * Real.pi) := by
  rw [K.exists_toFun_eq_and_branch_eq_iff br]
  refine exists₂_congr fun σ s => forall₂_congr fun j b => and_congr Iff.rfl
    (exists_congr fun m => ?_)
  constructor <;> intro h <;> linarith

/-- Unfoldings do not see the marking: two singular links with the same curves have the same
unfoldings, up to the numbering of the coordinates of `ℝ ^ k`. -/
theorem exists_perm_isUnfolding_iff (K K' : MarkedSingularLink I M n k)
    (h : ∀ i t, K' i t = K i t) :
    ∃ σ : Equiv.Perm (Fin k), ∀ F : (Fin k → ℝ) → Fin n → ℝ → M,
      K.IsUnfolding F ↔ K'.IsUnfolding fun w => F fun l => w (σ.symm l) :=
  K.exists_perm_isUnfolding_iff K' h

/-- Complete resolutions do not see the marking: two singular links with the same curves have
the same families of resolutions, up to the numbering of the double points. -/
theorem exists_perm_isUnsignedResolution_iff (K K' : MarkedSingularLink I M n k)
    (h : ∀ i t, K' i t = K i t) :
    ∃ σ : Equiv.Perm (Fin k), ∀ T : (Fin k → Bool) → Link I M n,
      K.IsUnsignedResolution T ↔ K'.IsUnsignedResolution fun ε => T fun l => ε (σ.symm l) := by
  obtain ⟨σ, hσ⟩ := K.exists_perm_isUnfolding_iff K' h
  refine ⟨σ, fun T => ⟨?_, ?_⟩⟩
  · rintro ⟨F, hF, hT⟩
    exact ⟨_, (hσ F).1 hF, fun ε i t => hT _ i t⟩
  · rintro ⟨F', hF', hT⟩
    have e : (fun w : Fin k → ℝ => (fun w' : Fin k → ℝ => F' fun l => w' (σ l))
        fun l => w (σ.symm l)) = F' := by
      funext w
      simp
    refine ⟨fun w => F' fun l => w (σ l), (hσ _).2 (by rw [e]; exact hF'), fun ε i t => ?_⟩
    have h1 := hT (fun l => ε (σ l)) i t
    simp only [Equiv.apply_symm_apply] at h1
    exact h1

/-- The alternating sums over the resolutions of a singular link, the sums that a Vassiliev
invariant of small order has to annihilate, depend on the curves alone: every such sum for one
marking of the curves is such a sum for any other marking. -/
theorem exists_isUnsignedResolution_sum_eq {A : Type*} [AddCommGroup A] (v : Link I M n → A)
    (K K' : MarkedSingularLink I M n k) (h : ∀ i t, K' i t = K i t)
    {T : (Fin k → Bool) → Link I M n} (hT : K.IsUnsignedResolution T) :
    ∃ T' : (Fin k → Bool) → Link I M n, K'.IsUnsignedResolution T' ∧
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T' ε) =
        ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) := by
  obtain ⟨σ, hσ⟩ := exists_perm_isUnsignedResolution_iff K K' h
  exact ⟨_, (hσ T).1 hT, Vassiliev.Cube.sum_comp_perm σ.symm fun ε => v (T ε)⟩

end Marking

section Examples

/-! ### The plane figure-eight curve, a singular knot with one double point -/

/-- The plane figure-eight curve `t ↦ (sin t, sin t cos t, 0)` is a singular knot with one double
point, the origin, whose preimages are the parameters `0` and `π`. -/
theorem exists_singularLink_lemniscate :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1,
      (∀ i t, K i t = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧
        ∀ j b, K.branch j b = (0, bif b then 0 else Real.pi) :=
  (exists_singularLink_iff (fun _ => lemniscateCurve) lemniscateBranch).2
    ⟨fun _ => contDiff_lemniscateCurve, fun _ => deriv_lemniscateCurve_ne_zero,
      lemniscateCurve_eq_iff_branch, lemniscateBranch_injective, lemniscateCurve_transversal⟩

/-- The plane figure-eight curve, as a singular knot with one double point. -/
noncomputable def lemniscate :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1 :=
  exists_singularLink_lemniscate.choose

/-- The curve of the figure-eight singular knot. -/
theorem lemniscate_apply (i : Fin 1) (t : ℝ) :
    lemniscate i t = !₂[Real.sin t, Real.sin t * Real.cos t, 0] :=
  exists_singularLink_lemniscate.choose_spec.1 i t

/-- The two preimages of the double point of the figure-eight singular knot. -/
theorem lemniscate_branch (j : Fin 1) (b : Bool) :
    lemniscate.branch j b = (0, bif b then 0 else Real.pi) :=
  exists_singularLink_lemniscate.choose_spec.2 j b

/-- Every singular link structure on the plane figure-eight curve has exactly one double point. -/
theorem eq_one_of_lemniscate {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    (h : ∀ t, K 0 t = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) : k = 1 :=
  eq_of_toFun_eq K lemniscate fun i t => by
    rw [Subsingleton.elim i 0, h, lemniscate_apply]

/-- Lifting the two branches of the figure-eight curve apart unfolds its double point: the family
`t ↦ (sin t, sin t cos t, u cos t)` is an unfolding. -/
theorem isUnfolding_lemniscate :
    lemniscate.IsUnfolding fun u _ t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, u 0 * Real.cos t] := by
  show lemniscate.IsUnfolding fun u _ t => lemniscateFamily (u 0) t
  have hbr : lemniscate.branch = lemniscateBranch := funext fun j => funext fun b =>
    lemniscate_branch j b
  rw [isUnfolding_iff, hbr]
  refine ⟨fun _ => contDiff_comp_pi_zero contDiff_lemniscateFamily_uncurry, fun i t => ?_,
    fun u _ t => deriv_lemniscateFamily_ne_zero (u 0) t, lemniscateFamily_eq_iff_branch,
    fun u j _ => ?_⟩
  · rw [lemniscate_apply, Pi.zero_apply, lemniscateFamily_zero]
    rfl
  · have e : ∀ t : ℝ, (fun s : ℝ => lemniscateFamily (Function.update u j s 0) t) =
        fun s => lemniscateFamily s t := fun t => funext fun s => by
      rw [Subsingleton.elim j 0, Function.update_self]
    simp only [e]
    exact lemniscateFamily_transversal (u 0) j

/-- The two resolutions of the double point of the figure-eight curve: the knots
`t ↦ (sin t, sin t cos t, ± cos t)`. -/
noncomputable def lemniscateResolution (ε : Fin 1 → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => lemniscateFamily (if ε 0 then 1 else -1))
    (fun _ => contDiff_lemniscateFamily _) (fun _ => periodic_lemniscateFamily _)
    (fun _ => deriv_lemniscateFamily_ne_zero _)
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      lemniscateFamily_injective (by split_ifs <;> norm_num) h⟩)

/-- The curves of the two resolutions: `t ↦ (sin t, sin t cos t, cos t)` for the one named true
and `t ↦ (sin t, sin t cos t, -cos t)` for the one named false. -/
theorem lemniscateResolution_apply (ε : Fin 1 → Bool) (i : Fin 1) (t : ℝ) :
    lemniscateResolution ε i t =
      !₂[Real.sin t, Real.sin t * Real.cos t, (if ε 0 then 1 else -1) * Real.cos t] :=
  rfl

/-- The knots `t ↦ (sin t, sin t cos t, ± cos t)` form a complete resolution of the figure-eight
curve. -/
theorem isUnsignedResolution_lemniscate : lemniscate.IsUnsignedResolution lemniscateResolution :=
  ⟨_, isUnfolding_lemniscate, fun _ _ _ => rfl⟩

/-- The figure-eight curve is a singular knot with a complete resolution, the two knots
`t ↦ (sin t, sin t cos t, ± cos t)`. -/
theorem exists_isUnsignedResolution :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1)
      (T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ t, K 0 t = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧ K.IsUnsignedResolution T ∧
        ∀ ε t, T ε 0 t =
          !₂[Real.sin t, Real.sin t * Real.cos t, (if ε 0 then 1 else -1) * Real.cos t] :=
  ⟨lemniscate, lemniscateResolution, lemniscate_apply 0, isUnsignedResolution_lemniscate, fun _ _ => rfl⟩

/-- A family of curves away from the singular knot is not an unfolding of it, even if it has the
same double point: the translates of the lifted figure-eight curves by a fixed vector. -/
theorem not_isUnfolding_translate :
    ¬ lemniscate.IsUnfolding fun u _ t =>
      (!₂[Real.sin t, Real.sin t * Real.cos t, u 0 * Real.cos t] : EuclideanSpace ℝ (Fin 3)) +
        !₂[0, 0, 1] := by
  rintro ⟨-, h, -⟩
  have h1 := h 0 0
  rw [lemniscate_apply] at h1
  have h2 := congrFun (congrArg WithLp.ofLp h1) 2
  simp at h2

/-- A family that keeps the double point for every value of the parameter is not an unfolding. -/
theorem not_isUnfolding_const :
    ¬ lemniscate.IsUnfolding fun _ _ t => !₂[Real.sin t, Real.sin t * Real.cos t, 0] := by
  rintro ⟨-, -, -, h, -⟩
  have h1 := (h (fun _ => 1) (0, 0) (0, Real.pi)).1 (by simp)
  rcases h1 with h1 | ⟨j, b, h2, -⟩
  · exact not_sameParam_zero_pi 0 0 h1
  · exact one_ne_zero h2

/-- A family in which the two branches touch and separate again on the same side is not an
unfolding: in `t ↦ (sin t, sin t cos t, u² cos t)` the branches do not cross. -/
theorem not_isUnfolding_sq :
    ¬ lemniscate.IsUnfolding fun u _ t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, u 0 ^ 2 * Real.cos t] := by
  show ¬ lemniscate.IsUnfolding fun u _ t => lemniscateFamily (u 0 ^ 2) t
  rw [isUnfolding_iff]
  rintro ⟨-, -, -, -, h⟩
  have h1 := h 0 0 rfl
  have e : ∀ t : ℝ, (fun s : ℝ => lemniscateFamily (Function.update (0 : Fin 1 → ℝ) 0 s 0 ^ 2) t) =
      fun s => lemniscateFamily (s ^ 2) t := fun t => funext fun s => by
    rw [Function.update_self]
  simp only [e, deriv_lemniscateFamily_sq, sub_zero] at h1
  exact h1.ne_zero 2 rfl

/-- A family that does not start at the singular knot is not an unfolding of it. -/
theorem not_isUnfolding_shift :
    ¬ lemniscate.IsUnfolding fun u _ t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, (u 0 + 1) * Real.cos t] := by
  rintro ⟨-, h, -⟩
  have h1 := h 0 0
  rw [lemniscate_apply] at h1
  have h2 := congrFun (congrArg WithLp.ofLp h1) 2
  simp at h2

/-- A smooth family through the figure-eight curve whose member at the parameter `π / 2` has a cusp
is not an unfolding of any singular knot with one double point, although its members pass through
the same points as the lifted figure-eight curves: all members of an unfolding are immersions. -/
theorem not_isUnfolding_cusped :
    ¬ ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1,
      K.IsUnfolding fun u _ t => cuspedLemniscateFamily (u 0) t := by
  rintro ⟨K, hK⟩
  exact ((isUnfolding_iff K _).1 hK).2.2.1 (fun _ => Real.pi / 2) 0 0
    deriv_cuspedLemniscateFamily_pi_div_two

/-! ### Curves that are not singular links -/

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)` is not a singular knot, for any number of double
points: its velocity vanishes at `t = 0`. -/
theorem not_singularLink_astroid :
    ¬ ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, K 0 t = !₂[Real.cos t ^ 3, Real.sin t ^ 3, 0] := by
  rintro ⟨k, K, hK⟩
  have e : K.toFun 0 = astroidCurve := funext hK
  have h := (mfderiv_ne_zero_iff _ _).1 (K.mfderiv_ne_zero 0 0)
  rw [e] at h
  exact h deriv_astroidCurve_zero

/-- The unit circles of the plane `z = 0` centred at the origin and at `(2, 0, 0)`, which touch
in the point `(1, 0, 0)`, are not a singular link, for any number of double points: the two
branches through the point of contact are tangent. -/
theorem not_singularLink_kissing :
    ¬ ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 2 k),
      ∀ i t, K i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
        else !₂[2 + Real.cos t, Real.sin t, 0] := by
  rintro ⟨k, K, hK⟩
  have e : K.toFun = kissingCurve := funext fun i => funext fun t =>
    (hK i t).trans (kissingCurve_apply i t).symm
  have h0 : K.toFun 0 0 = K.toFun 1 Real.pi := by
    rw [e]
    exact kissingCurve_eq_iff.2 (Or.inr (Or.inl ⟨rfl, rfl, ⟨0, by simp⟩, ⟨0, by simp⟩⟩))
  rcases (K.eq_iff (0, 0) (1, Real.pi)).1 h0 with ⟨h1, -⟩ | ⟨j, b, h1, h2⟩
  · exact absurd h1 (by decide)
  · have ht := K.transversal j
    simp only [velocity_eq_deriv, e] at ht
    obtain ⟨h1a, h1b⟩ := sameParam_symm h1
    obtain ⟨h2a, h2b⟩ := sameParam_symm h2
    cases b
    · simp only [Bool.not_false] at h2a h2b
      simp only at h1a h1b h2a h2b
      rw [h1a, h2a] at ht
      apply not_linearIndependent_of_add_eq_zero _ ht
      rw [add_comm]
      exact deriv_kissingCurve_add h1b h2b
    · simp only [Bool.not_true] at h2a h2b
      simp only at h1a h1b h2a h2b
      rw [h1a, h2a] at ht
      exact not_linearIndependent_of_add_eq_zero (deriv_kissingCurve_add h1b h2b) ht

/-- The helix `t ↦ (cos t, sin t, t)` is not a singular knot: it is not a closed curve. -/
theorem not_singularLink_helix :
    ¬ ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, K 0 t = !₂[Real.cos t, Real.sin t, t] := by
  rintro ⟨k, K, hK⟩
  have e : K.toFun 0 = helixCurve := funext hK
  have h := periodic K 0
  rw [show (K : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)) 0 = helixCurve from e] at h
  exact not_periodic_helixCurve h

/-- The closed curve `t ↦ (cos t, sin t, sin t |sin t|)`, which is embedded and continuously
differentiable with nowhere vanishing velocity, is not a singular knot: it is not smooth. -/
theorem not_singularLink_roughCircle :
    ¬ ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, K 0 t = !₂[Real.cos t, Real.sin t, Real.sin t * |Real.sin t|] := by
  rintro ⟨k, K, hK⟩
  have e : K.toFun 0 = roughCircle := funext hK
  have h := contMDiff_iff_contDiff.1 (K.contMDiff 0)
  rw [e] at h
  exact not_contDiff_roughCircle h

/-- Two disjoint circles, the unit circle of the plane `z = 0` and the unit circle of the plane
`y = 0` centred at `(3, 0, 0)`, are not a singular link with one double point. -/
theorem not_singularLink_split :
    ¬ ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 1,
      ∀ i t, K i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
        else !₂[3 + Real.cos t, 0, Real.sin t] := by
  rintro ⟨K, hK⟩
  have hK' : ∀ i t, K i t = crossingFamily 1 i t := fun i t =>
    (hK i t).trans (crossingFamily_at_one i t).symm
  have h := apply_branch K 0
  rw [hK', hK'] at h
  exact not_sameParam_branch K 0 (crossingFamily_injective one_ne_zero h)

/-- The closed curve `t ↦ (sin (3t/2) cos (t/2), sin (3t/2) sin (t/2), sin 3t)`, a three-leaved
rose lifted off its plane, is not a singular knot, for any number of double points: it passes
through the origin at the three parameters `0`, `2π/3` and `4π/3`, a triple point. -/
theorem not_singularLink_rose :
    ¬ ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, K 0 t = !₂[Real.sin (3 * t / 2) * Real.cos (t / 2),
        Real.sin (3 * t / 2) * Real.sin (t / 2), Real.sin (3 * t)] := by
  rintro ⟨k, K, hK⟩
  have h0 : K 0 0 = 0 := by
    rw [hK]
    ext i
    fin_cases i <;> simp
  have h1 : K 0 (2 * Real.pi / 3) = 0 := by
    rw [hK, show 3 * (2 * Real.pi / 3) / 2 = Real.pi by ring,
      show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring]
    ext i
    fin_cases i <;> simp
  have h2 : K 0 (4 * Real.pi / 3) = 0 := by
    rw [hK, show 3 * (4 * Real.pi / 3) / 2 = 2 * Real.pi by ring,
      show 3 * (4 * Real.pi / 3) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    ext i
    fin_cases i <;> simp
  have key : ∀ (a : ℤ) (m : ℤ), (a : ℝ) * Real.pi = 3 * (m * (2 * Real.pi)) → a = 6 * m := by
    intro a m h
    have h3 : ((a : ℝ) - 6 * m) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · have h5 : (a : ℝ) = 6 * m := by linarith
      exact_mod_cast h5
    · exact absurd h4 Real.pi_ne_zero
  rcases K.sameParam_or_of_eq (p := (0, 0)) (q := (0, 2 * Real.pi / 3))
      (r := (0, 4 * Real.pi / 3)) (h0.trans h1.symm) (h0.trans h2.symm) with
    ⟨-, m, hm⟩ | ⟨-, m, hm⟩ | ⟨-, m, hm⟩
  · have := key (-2) m (by push_cast; simp only at hm; linarith)
    omega
  · have := key (-4) m (by push_cast; simp only at hm; linarith)
    omega
  · have := key (-2) m (by push_cast; simp only at hm; linarith)
    omega

/-! ### The plane: no resolutions -/

/-- In the plane no singular link with at least one double point has a complete resolution: two
branches cannot be pushed through each other inside a surface. -/
theorem not_isUnsignedResolution_plane {n k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n (k + 1))
    (T : (Fin (k + 1) → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n) :
    ¬ K.IsUnsignedResolution T := by
  rintro ⟨F, ⟨-, -, -, -, h⟩, -⟩
  exact not_linearIndependent_three_plane _ _ _ (h 0 0 rfl)

end Examples

section Crossing

/-! ### Two circles meeting in a point, a singular link with one double point -/

/-- The plane unit circle and the unit circle of the plane `y = 0` centred at `(2, 0, 0)` form a
singular link with two components and one double point, the point `(1, 0, 0)`, whose preimages
are the parameter `0` of the first circle and the parameter `π` of the second one. -/
theorem exists_singularLink_crossing :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 1,
      (∀ i t, K i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
        else !₂[2 + Real.cos t, 0, Real.sin t]) ∧
        ∀ j b, K.branch j b = bif b then (0, 0) else (1, Real.pi) := by
  obtain ⟨K, hK, hbr⟩ := (exists_singularLink_iff (crossingFamily 0) crossingBranch).2
    ⟨contDiff_crossingFamily 0, deriv_crossingFamily_ne_zero 0, crossingFamily_zero_eq_iff_branch,
      crossingBranch_injective, crossingFamily_zero_transversal⟩
  exact ⟨K, fun i t => (hK i t).trans (crossingFamily_at_zero i t), hbr⟩

/-- The two circles meeting in a point, as a singular link with one double point. -/
noncomputable def crossing :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 1 :=
  exists_singularLink_crossing.choose

/-- The curves of the two circles meeting in a point. -/
theorem crossing_apply (i : Fin 2) (t : ℝ) :
    crossing i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + Real.cos t, 0, Real.sin t] :=
  exists_singularLink_crossing.choose_spec.1 i t

/-- The two preimages of the common point of the two circles. -/
theorem crossing_branch (j : Fin 1) (b : Bool) :
    crossing.branch j b = bif b then (0, 0) else (1, Real.pi) :=
  exists_singularLink_crossing.choose_spec.2 j b

/-- Pushing the second circle through the first one unfolds the double point: in the family with
parameter `u` the second circle is centred at `(2 + 2u / (1 + u²), 0, 0)`. -/
theorem isUnfolding_crossing :
    crossing.IsUnfolding fun u i t =>
      if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + 2 * u 0 / (1 + u 0 ^ 2) + Real.cos t, 0, Real.sin t] := by
  have e : (fun (u : Fin 1 → ℝ) (i : Fin 2) (t : ℝ) =>
      if i = 0 then (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))
      else !₂[2 + 2 * u 0 / (1 + u 0 ^ 2) + Real.cos t, 0, Real.sin t]) =
      fun u i t => crossingFamily (u 0) i t :=
    funext fun u => funext fun i => funext fun t => (crossingFamily_apply (u 0) i t).symm
  rw [e]
  have hbr : crossing.branch = crossingBranch := funext fun j => funext fun b =>
    crossing_branch j b
  rw [isUnfolding_iff, hbr]
  refine ⟨fun i => contDiff_comp_pi_zero (contDiff_crossingFamily_uncurry i), fun i t => ?_,
    fun u i t => deriv_crossingFamily_ne_zero (u 0) i t, crossingFamily_eq_iff_branch,
    fun u j hu => ?_⟩
  · rw [crossing_apply, Pi.zero_apply, crossingFamily_at_zero]
  · have hu0 : u 0 = 0 := by rw [← hu, Subsingleton.elim j 0]
    have e : ∀ (i : Fin 2) (t : ℝ), (fun s : ℝ => crossingFamily (Function.update u j s 0) i t) =
        fun s => crossingFamily s i t := fun i t => funext fun s => by
      rw [Subsingleton.elim j 0, Function.update_self]
    simp only [e, hu0]
    exact crossingFamily_transversal j

/-- The two resolutions of the common point of the two circles: the second circle is centred at
`(3, 0, 0)`, away from the first one, or at `(1, 0, 0)`, passing through the disc of the first
one. -/
noncomputable def crossingResolution (ε : Fin 1 → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (crossingFamily (if ε 0 then 1 else -1)) (contDiff_crossingFamily _)
    (periodic_crossingFamily _) (deriv_crossingFamily_ne_zero _)
    (fun _ _ _ _ h => crossingFamily_injective (by split_ifs <;> norm_num) h)

/-- The curves of the two resolutions: the second circle is centred at `(3, 0, 0)` in the
resolution named true and at `(1, 0, 0)` in the one named false. -/
theorem crossingResolution_apply (ε : Fin 1 → Bool) (i : Fin 2) (t : ℝ) :
    crossingResolution ε i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[(if ε 0 then 3 else 1) + Real.cos t, 0, Real.sin t] :=
  crossingFamily_at_corner (ε 0) i t

/-- The two links form a complete resolution of the two circles meeting in a point. -/
theorem isUnsignedResolution_crossing : crossing.IsUnsignedResolution crossingResolution :=
  ⟨_, isUnfolding_crossing, fun _ i t => crossingFamily_apply _ i t⟩

/-- One of the two resolutions is the Hopf link. -/
theorem crossingResolution_false : crossingResolution (fun _ => false) = hopfLink := by
  refine Link.ext fun i t => ?_
  show crossingFamily (-1) i t = hopfCurve i t
  rw [crossingFamily_neg_one]

/-- The other resolution is isotopic to the trivial link with two components. -/
theorem isotopic_crossingResolution_true : (crossingResolution fun _ => true).IsotopicB (unlink 2) := by
  refine Link.isotopic_of_curveFamily _ _ (fun u i t => splitFamily (u * (Real.pi / 2)) i t)
    (fun i => ?_) (fun u _ i => periodic_splitFamily _ i)
    (fun u _ i t => deriv_splitFamily_ne_zero _ i t) (fun u _ i j s t h => splitFamily_injective h)
    (fun i t => ?_) (fun i t => ?_)
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 * (Real.pi / 2), p.2) :=
      (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
    exact (contDiff_splitFamily_uncurry i).comp h
  · rw [zero_mul, splitFamily_zero]
    rfl
  · rw [one_mul, splitFamily_pi_div_two]
    rfl

/-! ### The Gauss integral across a double point -/

/-- The Gauss linking integral of two closed curves `c₁`, `c₂` of period `2π` in `ℝ³`: the
integral over `[0, 2π]²` of `det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³`. -/
noncomputable def gaussIntegral (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
    Matrix.det !![deriv c₁ s 0, deriv c₁ s 1, deriv c₁ s 2;
      deriv c₂ t 0, deriv c₂ t 1, deriv c₂ t 2;
      (c₁ s - c₂ t) 0, (c₁ s - c₂ t) 1, (c₁ s - c₂ t) 2] / ‖c₁ s - c₂ t‖ ^ 3

/-- On two components of a link this integral is the Gauss linking integral
`Knot.linkingIntegral` of the two curves. -/
theorem gaussIntegral_eq_linkingIntegral {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    gaussIntegral (L i) (L j) = linkingIntegral (L i) (L j) :=
  (linkingIntegral_eq_integral_det
    ((contMDiff_iff_contDiff.1 (L.contMDiff i)).differentiable (by simp))
    ((contMDiff_iff_contDiff.1 (L.contMDiff j)).differentiable (by simp))).symm

/-- The Gauss integral of two different components is an invariant of isotopy of links in `ℝ³`. -/
theorem gaussIntegral_eq_of_isotopic {n : ℕ}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {i j : Fin n} (hij : i ≠ j) :
    gaussIntegral (L i) (L j) = gaussIntegral (L' i) (L' j) := by
  rw [gaussIntegral_eq_linkingIntegral, gaussIntegral_eq_linkingIntegral]
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact linkingIntegral_eq_of_contMDiff_family (F := fun u i t => F u i t) hF
    (fun u i => (F u).periodic i) (fun u i j s t h => ((F u).injective h).1) hij 0 1

/-- The Gauss integrals of the two resolutions of the two circles meeting in a point: `0` for the
resolution named true, where the circles are apart, and `-4π` for the one named false, where the
second circle passes through the disc of the first one. -/
theorem gaussIntegral_crossingResolution (ε : Fin 1 → Bool) :
    gaussIntegral (crossingResolution ε 0) (crossingResolution ε 1) =
      if ε 0 then 0 else -(4 * Real.pi) := by
  rw [gaussIntegral_eq_linkingIntegral]
  show linkingIntegral (crossingFamily (if ε 0 then 1 else -1) 0)
    (crossingFamily (if ε 0 then 1 else -1) 1) = _
  cases ε 0
  · simpa using linkingIntegral_crossingFamily_neg_one_eq
  · simpa using linkingIntegral_crossingFamily_one

/-- In every complete resolution of every singular link of `ℝ³` with one double point at which two
different components meet, the Gauss integrals of these two components in the two links differ by
exactly `4π`: the two resolutions are the two different crossings of the two branches. -/
theorem abs_gaussIntegral_sub_of_isUnsignedResolution {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1)
    (T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hT : K.IsUnsignedResolution T) (hb : (K.branch 0 true).1 ≠ (K.branch 0 false).1) :
    |gaussIntegral (T (fun _ => true) (K.branch 0 true).1) (T (fun _ => true) (K.branch 0 false).1) -
      gaussIntegral (T (fun _ => false) (K.branch 0 true).1)
        (T (fun _ => false) (K.branch 0 false).1)| = 4 * Real.pi := by
  rw [gaussIntegral_eq_linkingIntegral, gaussIntegral_eq_linkingIntegral]
  obtain ⟨F, hF, hT⟩ := hT
  obtain ⟨h1, -, -, h4, h5⟩ := (isUnfolding_iff K F).1 hF
  have e1 : ∀ l, (T (fun _ => true) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => 1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have e2 : ∀ l, (T (fun _ => false) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => -1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have hD := Vassiliev.tripleProduct_ne_zero_of_linearIndependent (h5 0 0 rfl)
  rw [e1, e1, e2, e2, Vassiliev.linkingIntegral_corner_sub_of_mixed h1 h4 hb true rfl rfl hD,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  rcases lt_or_gt_of_ne hD with h | h
  · rw [Real.sign_of_neg h, abs_neg, abs_one, mul_one]
  · rw [Real.sign_of_pos h, abs_one, mul_one]

/-- The two resolutions of a double point at which two different components meet are not
isotopic, in any complete resolution of any singular link of `ℝ³` with one double point. -/
theorem not_isotopic_of_isUnsignedResolution {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1)
    (T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hT : K.IsUnsignedResolution T) (hb : (K.branch 0 true).1 ≠ (K.branch 0 false).1) :
    ¬ (T fun _ => true).IsotopicB (T fun _ => false) := by
  intro h
  have h1 := abs_gaussIntegral_sub_of_isUnsignedResolution K T hT hb
  rw [gaussIntegral_eq_of_isotopic h hb, sub_self, abs_zero] at h1
  have := Real.pi_pos
  linarith

/-- In every complete resolution of a singular link of `ℝ³` with one double point that does not
join the components `i` and `i'`, for instance a self-intersection of one component, the Gauss
integral of these two components is the same in the two links. -/
theorem gaussIntegral_eq_of_isUnsignedResolution {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1)
    (T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hT : K.IsUnsignedResolution T) {i i' : Fin n} (hi : i ≠ i')
    (hb : ∀ c : Bool, ¬ ((K.branch 0 c).1 = i ∧ (K.branch 0 !c).1 = i')) :
    gaussIntegral (T (fun _ => true) i) (T (fun _ => true) i') =
      gaussIntegral (T (fun _ => false) i) (T (fun _ => false) i') := by
  rw [gaussIntegral_eq_linkingIntegral, gaussIntegral_eq_linkingIntegral]
  obtain ⟨F, hF, hT⟩ := hT
  obtain ⟨h1, -, -, h4, -⟩ := (isUnfolding_iff K F).1 hF
  have e1 : ∀ l, (T (fun _ => true) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => 1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have e2 : ∀ l, (T (fun _ => false) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => -1) l :=
    fun l => funext fun t => by rw [hT]; simp
  rw [e1, e1, e2, e2]
  exact Vassiliev.linkingIntegral_corner_eq_of_not_mixed h1 h4 hi hb

/-- The two resolutions of the common point of the two circles are not isotopic: their Gauss
integrals differ. -/
theorem not_isotopic_crossingResolution :
    ¬ (crossingResolution fun _ => true).IsotopicB (crossingResolution fun _ => false) := by
  intro h
  have h1 := gaussIntegral_eq_of_isotopic h Fin.zero_ne_one
  rw [gaussIntegral_crossingResolution, gaussIntegral_crossingResolution] at h1
  have := Real.pi_pos
  simp only [if_true, Bool.false_eq_true, if_false] at h1
  linarith

end Crossing

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n k : ℕ}

/-! ### Existence of unfoldings and of complete resolutions -/

/-- Every unfolding of a singular link gives a complete resolution of it: the members of the
unfolding at the corners `(± 1, …, ± 1)` are links, and they form a complete resolution. -/
theorem exists_isUnsignedResolution_of_isUnfolding (K : MarkedSingularLink I M n k)
    {Γ : (Fin k → ℝ) → Fin n → ℝ → M} (hΓ : K.IsUnfolding Γ) :
    ∃ T : (Fin k → Bool) → Link I M n, K.IsUnsignedResolution T ∧
      ∀ ε i t, T ε i t = Γ (fun j => if ε j then 1 else -1) i t := by
  have hne : ∀ (ε : Fin k → Bool) (j : Fin k), (if ε j then (1 : ℝ) else -1) ≠ 0 := fun ε j => by
    split_ifs <;> norm_num
  refine ⟨fun ε =>
    { isManifold := K.isManifold
      t2Space := K.t2Space
      toFun := Γ fun j => if ε j then 1 else -1
      contMDiff' := fun i => (hΓ.1 i).comp (contMDiff_const.prodMk contMDiff_id)
      periodic' := fun i t => (hΓ.2.2.2.1 _ (i, t + 2 * Real.pi) (i, t)).2
        (Or.inl (sameParam_add_two_pi i t))
      mfderiv_ne_zero' := fun i t => hΓ.2.2.1 _ i t
      injective' := fun i j s t h => by
        rcases (hΓ.2.2.2.1 _ (i, s) (j, t)).1 h with h1 | ⟨l, -, hl, -⟩
        · exact h1
        · exact absurd hl (hne ε l) }, ⟨Γ, hΓ, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- Every singular link in a real normed space of dimension at least three has an unfolding: the
double points can be removed independently of each other. -/
theorem exists_isUnfolding (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (hF : 2 < Module.finrank ℝ F) :
    ∃ Γ : (Fin k → ℝ) → Fin n → ℝ → F, K.IsUnfolding Γ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (exists_singularLink_iff (fun i => K i) K.branch).1
    ⟨K, fun _ _ => rfl, fun _ _ => rfl⟩
  have hN : ∀ j, ∃ N : F, LinearIndependent ℝ ![deriv (K (K.branch j true).1) (K.branch j true).2,
      deriv (K (K.branch j false).1) (K.branch j false).2, N] := by
    intro j
    obtain ⟨N, hN⟩ := exists_linearIndependent_snoc_of_lt_finrank (h5 j) hF
    have e : ![deriv (K (K.branch j true).1) (K.branch j true).2,
        deriv (K (K.branch j false).1) (K.branch j false).2, N] =
        Fin.snoc ![deriv (K (K.branch j true).1) (K.branch j true).2,
          deriv (K (K.branch j false).1) (K.branch j false).2] N := by
      ext i
      fin_cases i <;> rfl
    exact ⟨N, e ▸ hN⟩
  choose N hN using hN
  obtain ⟨Γ, hs, h0, himm, heq, hfr⟩ := Vassiliev.Pushoff.exists_unfolding h1 h2 h3 h4 hN
  refine ⟨Γ, (isUnfolding_iff K Γ).2 ⟨hs, h0, himm, heq, fun u j _ => ?_⟩⟩
  obtain ⟨hv, ht, hf⟩ := hfr u j
  rw [hv true, hv false, ht, hf, sub_zero]
  exact hN j

/-- Every singular link in a real normed space of dimension at least three has a complete
resolution. -/
theorem exists_isUnsignedResolution_of_finrank (K : MarkedSingularLink 𝓘(ℝ, F) F n k)
    (hF : 2 < Module.finrank ℝ F) : ∃ T : (Fin k → Bool) → Link 𝓘(ℝ, F) F n, K.IsUnsignedResolution T := by
  obtain ⟨Γ, hΓ⟩ := exists_isUnfolding K hF
  obtain ⟨T, hT, -⟩ := exists_isUnsignedResolution_of_isUnfolding K hΓ
  exact ⟨T, hT⟩

/-- Every singular link in `ℝ³` has a complete resolution. -/
theorem exists_isUnsignedResolution_euclidean
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k) :
    ∃ T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsUnsignedResolution T :=
  exists_isUnsignedResolution_of_finrank K (by simp)

end Existence

section Wavy

/-! ### A circle and a wavy circle, a singular link with many double points -/

/-- The unit circle and the wavy circle with `k + 1` waves, which crosses it at the `k + 1` angles
`2πj/(k + 1)`: a singular link with two components and `k + 1` double points, whose preimages are
the equal angles of the two curves. -/
noncomputable def wavy (k : ℕ) :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 (k + 1) :=
  MarkedSingularLink.mk
    (toFun := wavyFamily (k + 1) 0)
    (branch := wavyBranch (k + 1))
    (contMDiff := fun i => (contDiff_wavyFamily 0 i).contMDiff)
    (mfderiv_ne_zero := fun i t => (mfderiv_ne_zero_iff _ _).2 (deriv_wavyFamily_ne_zero 0 i t))
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := wavyFamily_zero_eq_iff_branch k.succ_ne_zero)
    (branch_injective := wavyBranch_injective)
    (transversal := fun j => by
      simp only [velocity_eq_deriv]
      exact wavyFamily_pair_transversal 0 j)

/-- The first curve of the circle and the wavy circle is the unit circle of the plane `z = 0`. -/
theorem wavy_apply_zero (k : ℕ) (t : ℝ) : wavy k 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl

/-- The second curve is the wavy circle with `k + 1` waves: at the angle `t` it has the radius
`1 + sin ((k + 1) t) / 2` and the height `(1 - cos ((k + 1) t)) / 2`. -/
theorem wavy_apply_one (k : ℕ) (t : ℝ) :
    wavy k 1 t = !₂[(1 + Real.sin ((k + 1 : ℕ) * t) / 2) * Real.cos t,
      (1 + Real.sin ((k + 1 : ℕ) * t) / 2) * Real.sin t,
      (1 - Real.cos ((k + 1 : ℕ) * t)) / 2] := by
  show wavyCurve (k + 1) 0 t = _
  unfold wavyCurve wavyRadius wavyHeight
  simp

/-- The two preimages of the `j`-th double point of the circle and the wavy circle: the angle
`2πj/(k + 1)` of the circle and the same angle of the wavy circle. -/
theorem wavy_branch (k : ℕ) (j : Fin (k + 1)) (b : Bool) :
    (wavy k).branch j b = (bif b then 0 else 1, 2 * Real.pi * j / (k + 1 : ℕ)) := rfl

/-- For every `k` there is a singular link with two components and exactly `k` double points in
`ℝ³`. -/
theorem nonempty_singularLink (k : ℕ) :
    Nonempty (MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 k) :=
      by
  cases k with
  | zero =>
    exact ⟨((exists_link_iff_exists_singularLink_zero fun i t => hopfLink i t).1
      ⟨⟨hopfLink, fun _ _ => rfl⟩,
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩).choose⟩
  | succ k => exact ⟨wavy k⟩

/-- In the 3-sphere, the unit sphere of `ℝ⁴`, there are singular links with two components and
any number `k` of double points, and they have complete resolutions: the images under the inverse
stereographic projection of a singular link of `ℝ³` and of a complete resolution of it. -/
theorem exists_isUnsignedResolution_sphere (k : ℕ) :
    ∃ (K : MarkedSingularLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 k)
      (T : (Fin k → Bool) → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      K.IsUnsignedResolution T := by
  obtain ⟨K⟩ := nonempty_singularLink k
  obtain ⟨T, hT⟩ := exists_isUnsignedResolution_euclidean K
  exact ⟨K.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective, _,
    hT.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective⟩

/-- Changing the heights at which the wavy circle passes the circle, one parameter for each
common point, unfolds the `k + 1` double points independently. -/
theorem isUnfolding_wavy (k : ℕ) : (wavy k).IsUnfolding (wavyFamily (k + 1)) := by
  rw [isUnfolding_iff]
  exact ⟨contDiff_wavyFamily_uncurry (k + 1), fun i t => rfl, deriv_wavyFamily_ne_zero,
    wavyFamily_eq_iff_branch k.succ_ne_zero, fun u j _ => wavyFamily_transversal u j⟩

/-- The `2 ^ (k + 1)` resolutions of the circle and the wavy circle: at the `j`-th common point
the wavy circle passes above the circle if `ε j` is true and below it if `ε j` is false. -/
noncomputable def wavyResolution (k : ℕ) (ε : Fin (k + 1) → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (wavyFamily (k + 1) fun j => if ε j then 1 else -1) (contDiff_wavyFamily _)
    (periodic_wavyFamily _) (deriv_wavyFamily_ne_zero _)
    (fun _ _ _ _ h => wavyFamily_injective k.succ_ne_zero (fun j => by split_ifs <;> norm_num) h)

/-- These links form a complete resolution of the circle and the wavy circle. -/
theorem isUnsignedResolution_wavy (k : ℕ) : (wavy k).IsUnsignedResolution (wavyResolution k) :=
  ⟨_, isUnfolding_wavy k, fun _ _ _ => rfl⟩

/-- The first component of every resolution of the circle and the wavy circle is the unit circle
of the plane `z = 0`. -/
theorem wavyResolution_apply_zero (k : ℕ) (ε : Fin (k + 1) → Bool) (t : ℝ) :
    wavyResolution k ε 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl

/-- At the angle `2πj/(k + 1)` of the `j`-th double point, the second component of the resolution
`ε` passes through the vertical line of the point of the circle at that angle: above the circle
if `ε j` is true, below it if `ε j` is false. -/
theorem wavyResolution_apply_one_node (k : ℕ) (ε : Fin (k + 1) → Bool) (j : Fin (k + 1)) :
    ∃ h : ℝ, 0 < h ∧ wavyResolution k ε 1 (2 * Real.pi * j / (k + 1 : ℕ)) =
      !₂[Real.cos (2 * Real.pi * j / (k + 1 : ℕ)), Real.sin (2 * Real.pi * j / (k + 1 : ℕ)),
        if ε j then h else -h] := by
  have hnode : ∃ m : ℤ, 2 * Real.pi * j / (k + 1 : ℕ) - wavyNode (k + 1) j = m * (2 * Real.pi) :=
    ⟨0, by simp [wavyNode]⟩
  refine ⟨wavyWeight (k + 1) j (2 * Real.pi * j / (k + 1 : ℕ)), wavyWeight_pos hnode, ?_⟩
  show wavyCurve (k + 1) _ _ = _
  unfold wavyCurve
  rw [wavyRadius_eq_one_of_wavyNode hnode, wavyHeight_eq_of_wavyNode _ hnode]
  by_cases hε : ε j = true <;> simp [hε]

/-- The Gauss integral of the resolution `ε` of the circle and the wavy circle is `-4π` times the
number of entries false of `ε`: each double point resolved the false way adds one to the number
of times the wavy circle winds around the circle. -/
theorem gaussIntegral_wavyResolution (k : ℕ) (ε : Fin (k + 1) → Bool) :
    gaussIntegral (wavyResolution k ε 0) (wavyResolution k ε 1) =
      -(4 * Real.pi * ((Finset.univ.filter fun j => ε j = false).card : ℝ)) := by
  rw [gaussIntegral_eq_linkingIntegral]
  exact linkingIntegral_wavyFamily_corner k.succ_ne_zero ε

/-- Two resolutions of the circle and the wavy circle with different numbers of entries false
are not isotopic: a complete resolution of a singular link with `k + 1` double points can
contain `k + 2` pairwise different link types. -/
theorem not_isotopic_wavyResolution {k : ℕ} {ε ε' : Fin (k + 1) → Bool}
    (h : (Finset.univ.filter fun j => ε j = false).card ≠
      (Finset.univ.filter fun j => ε' j = false).card) :
    ¬ (wavyResolution k ε).IsotopicB (wavyResolution k ε') := by
  intro hiso
  have h1 := gaussIntegral_eq_of_isotopic hiso Fin.zero_ne_one
  rw [gaussIntegral_wavyResolution, gaussIntegral_wavyResolution] at h1
  have hpi := Real.pi_pos
  have h2 : ((Finset.univ.filter fun j => ε j = false).card : ℝ) =
      ((Finset.univ.filter fun j => ε' j = false).card : ℝ) := by
    have h3 : 4 * Real.pi * ((Finset.univ.filter fun j => ε j = false).card : ℝ) =
        4 * Real.pi * ((Finset.univ.filter fun j => ε' j = false).card : ℝ) := neg_injective h1
    exact mul_left_cancel₀ (by positivity) h3
  exact h (by exact_mod_cast h2)

end Wavy

end Sanity

end MarkedSingularLink

namespace SingularLink

namespace Sanity

open scoped Manifold ContDiff
open MarkedSingularLink.Sanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-- A singular link is its curves: nothing else is part of it. -/
theorem ext_of_toFun_eq (K K' : SingularLink I M n k) (h : ∀ i t, K.toFun i t = K'.toFun i t) :
    K = K' := by
  obtain ⟨f, _, _, _⟩ := K
  obtain ⟨f', _, _, _⟩ := K'
  obtain rfl : f = f' := funext fun i => funext fun t => h i t
  rfl

/-- The singular links are the curves of the marked singular links: every singular link can be
marked, and forgetting the marking gives a singular link. -/
theorem exists_iff_exists_marked (γ : Fin n → ℝ → M) :
    (∃ K : SingularLink I M n k, ∀ i t, K.toFun i t = γ i t) ↔
      ∃ K : MarkedSingularLink I M n k, ∀ i t, K i t = γ i t := by
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨br, hbr⟩ := K.exists_marking
    exact ⟨⟨K, br, hbr⟩, hK⟩
  · rintro ⟨K, hK⟩
    exact ⟨K.1, hK⟩

/-- Two markings of the same singular link differ by a renumbering of the double points, exchanges
of the two preimages and whole turns only. -/
theorem exists_relabel_marking (K : SingularLink I M n k) {br br' : Fin k → Bool → Fin n × ℝ}
    (h : IsMarking I K.toFun br) (h' : IsMarking I K.toFun br') :
    ∃ (σ : Equiv.Perm (Fin k)) (s : Fin k → Bool),
      ∀ j b, SameParam (br' j b) (br (σ j) (xor b (s j))) :=
  exists_relabel_of_toFun_eq ⟨K, br, h⟩ ⟨K, br', h'⟩ fun _ _ => rfl

/-- The number of double points is determined by the curves. -/
theorem eq_of_toFun_eq {k' : ℕ} (K : SingularLink I M n k) (K' : SingularLink I M n k')
    (h : ∀ i t, K.toFun i t = K'.toFun i t) : k = k' := by
  obtain ⟨br, hbr⟩ := K.exists_marking
  obtain ⟨br', hbr'⟩ := K'.exists_marking
  exact MarkedSingularLink.Sanity.eq_of_toFun_eq (I := I) (M := M) ⟨K, br, hbr⟩ ⟨K', br', hbr'⟩ h

/-- A family of curves is a singular link without double points exactly when it is a link in the
interior of the manifold. -/
theorem exists_link_iff (γ : Fin n → ℝ → M) :
    ((∃ L : Link I M n, ∀ i t, L i t = γ i t) ∧ ∀ i t, I.IsInteriorPoint (γ i t)) ↔
      ∃ K : SingularLink I M n 0, ∀ i t, K.toFun i t = γ i t :=
  (exists_link_iff_exists_singularLink_zero γ).trans (exists_iff_exists_marked γ).symm

/-- In a manifold without boundary, such as three-space, a family of curves is a singular link
without double points exactly when it is a link. -/
theorem exists_link_iff_of_boundaryless [BoundarylessManifold I M] (γ : Fin n → ℝ → M) :
    (∃ L : Link I M n, ∀ i t, L i t = γ i t) ↔
      ∃ K : SingularLink I M n 0, ∀ i t, K.toFun i t = γ i t :=
  ⟨fun h => (exists_link_iff γ).1 ⟨h, fun _ _ => BoundarylessManifold.isInteriorPoint⟩,
    fun h => ((exists_link_iff γ).2 h).1⟩

end General

/-- The plane figure-eight curve `t ↦ (sin t, sin t cos t, 0)` is a singular knot with exactly one
double point. -/
theorem exists_lemniscate :
    (∃ K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1,
      ∀ i t, K.toFun i t = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧
    ∀ k, k ≠ 1 → ¬ ∃ K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      ∀ i t, K.toFun i t = !₂[Real.sin t, Real.sin t * Real.cos t, 0] :=
  ⟨(exists_iff_exists_marked _).2 ⟨lemniscate, lemniscate_apply⟩, fun _ hk ⟨K, hK⟩ =>
    hk (eq_of_toFun_eq K lemniscate.1 fun i t => (hK i t).trans (lemniscate_apply i t).symm)⟩

/-- The astroid, whose velocity vanishes at its cusps, is no singular link. -/
theorem not_exists_astroid :
    ¬ ∃ (k : ℕ) (K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, K.toFun 0 t = !₂[Real.cos t ^ 3, Real.sin t ^ 3, 0] := by
  rintro ⟨k, K, hK⟩
  obtain ⟨br, hbr⟩ := K.exists_marking
  exact not_singularLink_astroid ⟨k, ⟨K, br, hbr⟩, hK⟩

/-- Two circles touching in a point are no singular link. -/
theorem not_exists_kissing :
    ¬ ∃ (k : ℕ) (K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 k),
      ∀ i t, K.toFun i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
        else !₂[2 + Real.cos t, Real.sin t, 0] := by
  rintro ⟨k, K, hK⟩
  obtain ⟨br, hbr⟩ := K.exists_marking
  exact not_singularLink_kissing ⟨k, ⟨K, br, hbr⟩, hK⟩

/-- The product of the line with two origins and the line, a manifold that is not Hausdorff,
carries no singular link. -/
theorem isEmpty_singularLink_twoOriginLine {n k : ℕ} :
    IsEmpty (SingularLink (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ))
      (TwoOriginLine × ℝ) n k) :=
  ⟨fun K => K.exists_marking.elim fun br hbr =>
    (MarkedSingularLink.Sanity.isEmpty_twoOriginLine_prod (n := n) (k := k)).false ⟨K, br, hbr⟩⟩

/-- The plane with two charts that are not smoothly compatible carries no singular link. -/
theorem isEmpty_singularLink_kinkedPlane {n k : ℕ} :
    IsEmpty (SingularLink 𝓘(ℝ, ℝ × ℝ) KinkedPlane n k) :=
  ⟨fun K => K.exists_marking.elim fun br hbr =>
    (MarkedSingularLink.Sanity.isEmpty_kinkedPlane (n := n) (k := k)).false ⟨K, br, hbr⟩⟩

/-- Whatever singular knot with one double point is taken and however it is marked, the family
`t ↦ (sin t, sin t cos t, u² cos t)` does not unfold it: at `u = 0` the two branches touch and
separate again on the same side, without crossing. -/
theorem not_exists_sq_unfolding :
    ¬ ∃ (K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1)
      (br : Fin 1 → Bool → Fin 1 × ℝ)
      (h : IsMarking 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.toFun br),
      MarkedSingularLink.IsUnfolding ⟨K, br, h⟩ fun u _ t =>
        !₂[Real.sin t, Real.sin t * Real.cos t, u 0 ^ 2 * Real.cos t] := by
  rintro ⟨K, br, hbr, hK⟩
  have h := ((isUnfolding_iff _ _).1 hK).2.2.2.2 0 0 rfl
  have e : ∀ t : ℝ, (fun s : ℝ =>
      lemniscateFamily (Function.update (0 : Fin 1 → ℝ) 0 s 0 ^ 2) t) =
      fun s => lemniscateFamily (s ^ 2) t := fun t => funext fun s => by
    rw [Function.update_self]
  change LinearIndependent ℝ ![_,
    _, deriv (fun s => lemniscateFamily (Function.update (0 : Fin 1 → ℝ) 0 s 0 ^ 2) _) 0 -
      deriv (fun s => lemniscateFamily (Function.update (0 : Fin 1 → ℝ) 0 s 0 ^ 2) _) 0] at h
  simp only [e, deriv_lemniscateFamily_sq, sub_zero] at h
  exact h.ne_zero 2 rfl

/-- A family through the figure-eight curve one of whose members has a cusp unfolds no singular
knot with one double point, although its members pass through the same points as the curves
`t ↦ (sin t, sin t cos t, u cos t)`: all members of an unfolding are immersions. -/
theorem not_exists_cusped_unfolding :
    ¬ ∃ (K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1)
      (br : Fin 1 → Bool → Fin 1 × ℝ)
      (h : IsMarking 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.toFun br),
      MarkedSingularLink.IsUnfolding ⟨K, br, h⟩ fun u _ t =>
        !₂[Real.sin (t - Real.sin (u 0) ^ 2 * Real.sin t),
          Real.sin (t - Real.sin (u 0) ^ 2 * Real.sin t) *
            Real.cos (t - Real.sin (u 0) ^ 2 * Real.sin t),
          u 0 * Real.cos (t - Real.sin (u 0) ^ 2 * Real.sin t)] :=
  fun ⟨K, br, h, hK⟩ => not_isUnfolding_cusped ⟨⟨K, br, h⟩, hK⟩

/-! ### Proper immersions in a manifold with boundary -/

/-- The singular links defined here are those of a pattern without arcs in the sense of
`Clasper.SingularLink`, in every manifold, with or without boundary: the same families of closed
curves, with the same numbers of double points. -/
theorem exists_iff_exists_clasper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n k : ℕ} (P : Fin 0 × Bool → M) (γ : Fin n → ℝ → M) :
    (∃ K : SingularLink I M n k, ∀ i t, K.toFun i t = γ i t) ↔
      ∃ S : Clasper.SingularLink I M P n, S.doublePoints.card = k ∧
        ∀ i t, S.curves (Sum.inr (i, t)) = γ i t := by
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨br, hbr⟩ := K.exists_marking
    exact ⟨Clasper.SingularLink.ofKnot ⟨K, br, hbr⟩,
      Clasper.SingularLink.card_doublePoints_ofKnot ⟨K, br, hbr⟩, hK⟩
  · rintro ⟨S, hk, hS⟩
    obtain ⟨K, hK⟩ := Clasper.SingularLink.exists_knot S
    subst hk
    exact ⟨K.1, fun i t => (hK i t).trans (hS i t)⟩

/-- In the slab `ℝ² × [0, 1]` the unit circle at height `s` is a singular knot, without double
points, exactly when it lies strictly between the two boundary planes. -/
theorem exists_slab_circle_iff (s : Set.Icc (0 : ℝ) 1) :
    (∃ K : SingularLink ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) 1 0,
      ∀ t, K.toFun 0 t = (!₂[Real.cos t, Real.sin t], s)) ↔ (s : ℝ) ≠ 0 ∧ (s : ℝ) ≠ 1 := by
  have hb : ∀ p : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1,
      ((𝓡 2).prod (𝓡∂ 1)).IsBoundaryPoint p ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
    intro p
    show p ∈ ((𝓡 2).prod (𝓡∂ 1)).boundary _ ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    show (True ∧ (p.2 = ⊥ ∨ p.2 = ⊤)) ↔ _
    rw [true_and, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  constructor
  · rintro ⟨K, hK⟩
    have h := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (K.isInteriorPoint 0 0)
    rw [hK, hb, not_or] at h
    exact h
  · intro hs
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[Real.cos t, Real.sin t]
    have hc : ContDiff ℝ ∞ c := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    have hsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) ∞ fun t => (c t, s) :=
      hc.contMDiff.prodMk contMDiff_const
    have hne : ∀ t, deriv c t ≠ 0 := by
      intro t h
      have h' : HasDerivAt c (!₂[-Real.sin t, Real.cos t]) t := by
        refine hasDerivAt_euclidean_iff.2 fun i => ?_
        fin_cases i
        · exact Real.hasDerivAt_cos t
        · exact Real.hasDerivAt_sin t
      rw [h'.deriv] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, neg_eq_zero]
        at h0 h1
      simpa [h0, h1] using Real.sin_sq_add_cos_sq t
    refine ⟨⟨fun _ t => (c t, s), fun _ => hsm, fun _ t h => hne t ?_, fun _ t => ?_,
      fun j => j.elim0, fun p q => ?_, fun j => j.elim0, fun j => j.elim0⟩, fun t => rfl⟩
    · have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Prod.fst ∘ fun t => (c t, s)) t = 0 := by
        rw [mfderiv_comp t mdifferentiableAt_fst ((hsm.mdifferentiable (by simp)) t), h]
        exact ContinuousLinearMap.comp_zero _
      rw [mfderiv_eq_fderiv] at h2
      have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h2
      exact (fderiv_apply_one_eq_deriv (f := c) (x := t)).symm.trans h3
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hb, not_or]
      exact hs
    · obtain ⟨i, u⟩ := p
      obtain ⟨i', v⟩ := q
      refine ⟨fun h => Or.inl ⟨Subsingleton.elim _ _, ?_⟩, ?_⟩
      · have h' : c u = c v := congrArg Prod.fst h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have ha : ((u : ℝ) : Real.Angle) = (v : Real.Angle) := Real.Angle.cos_sin_inj h0 h1
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
        exact ⟨m, by rw [hm]; ring⟩
      · rintro (⟨-, m, hm⟩ | ⟨j, -⟩)
        · have e : u = v + m * (2 * Real.pi) := by simp only at hm; linarith
          show (c u, s) = (c v, s)
          simp only [c, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        · exact j.elim0

end Sanity

end SingularLink

namespace Link

namespace Sanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}
  {A : Type*} [AddCommGroup A]

/-! ### The filtration by the order -/

/-- Constant functions are Vassiliev invariants of order at most `0`, hence of every order. -/
theorem isVassilievOfOrderLE_const (d : ℕ) (a : A) :
    IsVassilievOfOrderLE d fun _ : Link I M n => a := by
  refine ⟨fun _ _ _ => rfl, fun k K T hk _ => ?_⟩
  rw [← Finset.sum_smul, MarkedSingularLink.Sanity.sum_sign_eq_zero
    (lt_of_le_of_lt (Nat.zero_le d) hk),
    zero_smul]

/-- A Vassiliev invariant of order at most `d` is one of order at most `d + 1`. -/
theorem isVassilievOfOrderLE_succ {d : ℕ} {v : Link I M n → A} (h : IsVassilievOfOrderLE d v) :
    IsVassilievOfOrderLE (d + 1) v :=
  ⟨h.1, fun k K T hk hT => h.2 k K T (Nat.lt_of_succ_lt hk) hT⟩

/-- A Vassiliev invariant of order at most `d` is one of order at most `d'` for every `d' ≥ d`. -/
theorem isVassilievOfOrderLE_mono {d d' : ℕ} {v : Link I M n → A} (h : IsVassilievOfOrderLE d v)
    (hd : d ≤ d') : IsVassilievOfOrderLE d' v :=
  ⟨h.1, fun k K T hk hT => h.2 k K T (lt_of_le_of_lt hd hk) hT⟩

/-- A function on links is a Vassiliev invariant of order at most `d` if and only if it is an
isotopy invariant and its alternating sums over the complete resolutions of the singular links
with exactly `d + 1` double points vanish: for more double points the sums then vanish by the
Vassiliev skein relation, a singular link with `k + 1` double points giving the difference of two
with `k` double points. -/
theorem isVassilievOfOrderLE_iff_succ [BoundarylessManifold I M] (d : ℕ) (v : Link I M n → A) :
    IsVassilievOfOrderLE d v ↔ (∀ L L' : Link I M n, L.IsotopicB L' → v L = v L') ∧
      ∀ (K : MarkedSingularLink I M n (d + 1)) (T : (Fin (d + 1) → Bool) → Link I M n),
        K.IsUnsignedResolution T →
          ∑ ε : Fin (d + 1) → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  refine ⟨fun h => ⟨h.1, fun K T hT => h.2 (d + 1) K T (Nat.lt_succ_self d) hT⟩,
    fun h => ⟨h.1, ?_⟩⟩
  intro k K T hk hT
  have hk' : d + 1 ≤ k := hk
  clear hk
  induction k, hk' using Nat.le_induction with
  | base => exact h.2 K T hT
  | succ k _ ih =>
    obtain ⟨K₁, K₂, -, -, hT₁, hT₂, hsum⟩ :=
      MarkedSingularLink.Sanity.exists_isUnsignedResolution_cons K hT v
    rw [hsum, ih K₁ _ hT₁, ih K₂ _ hT₂, sub_zero]

/-- The sum of two Vassiliev invariants of order at most `d` is one. -/
theorem isVassilievOfOrderLE_add {d : ℕ} {v w : Link I M n → A} (hv : IsVassilievOfOrderLE d v)
    (hw : IsVassilievOfOrderLE d w) : IsVassilievOfOrderLE d fun L => v L + w L := by
  refine ⟨fun L L' h => by
    show v L + w L = v L' + w L'
    rw [hv.1 L L' h, hw.1 L L' h], fun k K T hk hT => ?_⟩
  simp only [smul_add, Finset.sum_add_distrib, hv.2 k K T hk hT, hw.2 k K T hk hT, add_zero]

/-- The opposite of a Vassiliev invariant of order at most `d` is one. -/
theorem isVassilievOfOrderLE_neg {d : ℕ} {v : Link I M n → A} (hv : IsVassilievOfOrderLE d v) :
    IsVassilievOfOrderLE d fun L => -v L := by
  refine ⟨fun L L' h => by
    show -v L = -v L'
    rw [hv.1 L L' h], fun k K T hk hT => ?_⟩
  simp only [smul_neg, Finset.sum_neg_distrib, hv.2 k K T hk hT, neg_zero]

/-- A multiple of a real-valued Vassiliev invariant of order at most `d` is one: these invariants
form a vector space. -/
theorem isVassilievOfOrderLE_const_mul {d : ℕ} {v : Link I M n → ℝ}
    (hv : IsVassilievOfOrderLE d v) (c : ℝ) : IsVassilievOfOrderLE d fun L => c * v L := by
  refine ⟨fun L L' h => by
    show c * v L = c * v L'
    rw [hv.1 L L' h], fun k K T hk hT => ?_⟩
  have h := congrArg (fun x => c * x) (hv.2 k K T hk hT)
  simp only [Finset.mul_sum, mul_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [zsmul_eq_mul]
  ring

/-- A multiple `c • v` of a Vassiliev invariant `v` of order at most `d` with values in a module
over a ring is one: with sums and opposites, the invariants of order at most `d` with values in a
module form a submodule of the module of all functions of links. -/
theorem isVassilievOfOrderLE_smul {R : Type*} [Ring R] [Module R A] {d : ℕ}
    {v : Link I M n → A} (hv : IsVassilievOfOrderLE d v) (c : R) :
    IsVassilievOfOrderLE d fun L => c • v L := by
  refine ⟨fun L L' h => by
    show c • v L = c • v L'
    rw [hv.1 L L' h], fun k K T hk hT => ?_⟩
  have h := congrArg (fun x => c • x) (hv.2 k K T hk hT)
  simp only [Finset.smul_sum, smul_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun ε _ => smul_comm _ _ _

/-- An invariant of order at most `d` takes the same value on isotopic links. -/
theorem eq_of_isotopic_of_isVassilievOfOrderLE {d : ℕ} {v : Link I M n → A}
    (h : IsVassilievOfOrderLE d v) {L L' : Link I M n} (hL : L.IsotopicB L') : v L = v L' :=
  h.1 L L' hL

/-- For an invariant of order at most `0`, the two resolutions of a singular link with one double
point have the same value: such an invariant does not see crossing changes. -/
theorem eq_of_isUnsignedResolution_of_isVassilievOfOrderLE_zero {v : Link I M n → A}
    (h : IsVassilievOfOrderLE 0 v) {K : MarkedSingularLink I M n 1}
      {T : (Fin 1 → Bool) → Link I M n}
    (hT : K.IsUnsignedResolution T) : v (T fun _ => true) = v (T fun _ => false) := by
  have h1 := h.2 1 K T Nat.zero_lt_one hT
  rw [MarkedSingularLink.Sanity.sum_fin_one fun ε => v (T ε)] at h1
  exact sub_eq_zero.mp h1

end General

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The velocity of the image of a curve under a differentiable map is the image of its velocity
under the differential of the map. -/
theorem velocity_comp_left {f : M → M'} {γ : ℝ → M} {t : ℝ} {x : M} (hx : γ t = x)
    (hf : MDifferentiableAt I I' f x) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    velocity I' (fun s => f (γ s)) t = mfderiv I I' f x (velocity I γ t : E) := by
  subst hx
  have h : mfderiv 𝓘(ℝ, ℝ) I' (f ∘ γ) t =
      (mfderiv I I' f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) := mfderiv_comp t hf hγ
  show mfderiv 𝓘(ℝ, ℝ) I' (f ∘ γ) t (1 : ℝ) = _
  rw [h]
  rfl

/-- The images of linearly independent tangent vectors at `x` under an injective differential
are linearly independent. -/
theorem linearIndependent_map_mfderiv {f : M → M'} {x : M}
    (hd : Function.Injective (mfderiv I I' f x)) {ι : Type*} {a : ι → E} {b : ι → E'}
    (h : LinearIndependent ℝ a) (hb : ∀ l, b l = mfderiv I I' f x (a l : E)) :
    LinearIndependent ℝ b := by
  have h1 : LinearIndependent ℝ fun l => mfderiv I I' f x (a l : E) :=
    h.map' (mfderiv I I' f x).toLinearMap (LinearMap.ker_eq_bot.2 hd)
  have h2 : b = fun l => mfderiv I I' f x (a l : E) := funext hb
  rw [h2]
  exact h1

/-- **Restriction along an embedding.**  Let `f : M → M'` be a smooth injective immersion into a
Hausdorff smooth manifold, for instance the inclusion of `ℝ³` in the 3-sphere by the inverse
stereographic projection.  If `v` is a Vassiliev invariant of order at most `d` of links in `M'`,
then the function `L ↦ v (f ∘ L)` of links in `M` is a Vassiliev invariant of order at most `d`:
the images under `f` of a singular link and of a complete resolution of it are a singular link
and a complete resolution of it. -/
theorem isVassilievOfOrderLE_comp_map [IsManifold I' ∞ M'] [T2Space M']
    [BoundarylessManifold I' M'] (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) {d : ℕ}
    {v : Link I' M' n → A} (hv : IsVassilievOfOrderLE d v) :
    IsVassilievOfOrderLE d fun L : Link I M n => v (L.map f hf hinj hd) := by
  have hfd : ∀ x, MDifferentiableAt I I' f x := fun x => hf.mdifferentiable (by simp) x
  have hne : ∀ (γ : ℝ → M) (t : ℝ), ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0 →
      mfderiv 𝓘(ℝ, ℝ) I' (fun s => f (γ s)) t ≠ 0 := by
    intro γ t hγ h0 h1
    have h2 : velocity I' (fun s => f (γ s)) t = 0 := by rw [velocity, h1]; rfl
    rw [velocity_comp_left rfl (hfd _) (hγ.mdifferentiable (by simp) t)] at h2
    have h3 : velocity I γ t = 0 := hd (γ t) (h2.trans (map_zero (mfderiv I I' f (γ t))).symm)
    exact h0 ((Knot.velocity_eq_zero_iff γ t).1 h3)
  refine ⟨fun L L' h => hv.1 _ _ (h.map f hf hinj hd), fun k K T hk hT => ?_⟩
  obtain ⟨F, hF, hTF⟩ := hT
  have hbr : ∀ j, K (K.branch j false).1 (K.branch j false).2 =
      K (K.branch j true).1 (K.branch j true).2 := fun j =>
    (MarkedSingularLink.Sanity.apply_branch K j).symm
  let K' : MarkedSingularLink I' M' n k :=
    MarkedSingularLink.mk
      (toFun := fun i t => f (K i t))
      (branch := K.branch)
      (contMDiff := fun i => hf.comp (K.contMDiff i))
      (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
      (mfderiv_ne_zero := fun i t => hne _ t (K.contMDiff i) (K.mfderiv_ne_zero i t))
      (eq_iff := fun p q => hinj.eq_iff.trans (K.eq_iff p q))
      (branch_injective := K.branch_injective)
      (transversal := fun j => linearIndependent_map_mfderiv
          (hd (K (K.branch j true).1 (K.branch j true).2)) (K.transversal j) fun l => by
            fin_cases l
            · exact velocity_comp_left rfl (hfd _) ((K.contMDiff _).mdifferentiable (by simp) _)
            · exact velocity_comp_left (hbr j) (hfd _)
                ((K.contMDiff _).mdifferentiable (by simp) _))
  refine hv.2 k K' (fun ε => (T ε).map f hf hinj hd) hk
    ⟨fun u i t => f (F u i t), ⟨fun i => hf.comp (hF.1 i), fun i t => congrArg f (hF.2.1 i t),
      fun u i t => hne _ t ((hF.1 i).comp (contMDiff_const.prodMk contMDiff_id)) (hF.2.2.1 u i t),
      fun u p q => hinj.eq_iff.trans (hF.2.2.2.1 u p q), fun u j hu => ?_⟩,
      fun ε i t => congrArg f (hTF ε i t)⟩
  have hFu : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (F u i) := fun i =>
    (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id)
  have hFs : ∀ (i : Fin n) (t : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => F (Function.update u j s) i t := fun i t =>
    (hF.1 i).comp ((contDiff_update ∞ u j).contMDiff.prodMk contMDiff_const)
  have hu0 : Function.update u j 0 = u := by rw [← hu, Function.update_eq_self]
  have hx : F u (K.branch j false).1 (K.branch j false).2 =
      F u (K.branch j true).1 (K.branch j true).2 :=
    (hF.2.2.2.1 u _ _).2 (Or.inr ⟨j, false, hu, MarkedSingularLink.Sanity.sameParam_refl _,
      MarkedSingularLink.Sanity.sameParam_refl _⟩)
  have hx1 : F (Function.update u j 0) (K.branch j true).1 (K.branch j true).2 =
      F u (K.branch j true).1 (K.branch j true).2 := by rw [hu0]
  have hx2 : F (Function.update u j 0) (K.branch j false).1 (K.branch j false).2 =
      F u (K.branch j true).1 (K.branch j true).2 := by rw [hu0, hx]
  refine linearIndependent_map_mfderiv (hd (F u (K.branch j true).1 (K.branch j true).2))
    (hF.2.2.2.2 u j hu) fun l => ?_
  fin_cases l
  · exact velocity_comp_left rfl (hfd _) ((hFu _).mdifferentiable (by simp) _)
  · exact velocity_comp_left hx (hfd _) ((hFu _).mdifferentiable (by simp) _)
  · have e1 := velocity_comp_left (f := f) (I' := I')
      (γ := fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) (t := 0)
      hx1 (hfd _) ((hFs _ _).mdifferentiable (by simp) _)
    have e2 := velocity_comp_left (f := f) (I' := I')
      (γ := fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) (t := 0)
      hx2 (hfd _) ((hFs _ _).mdifferentiable (by simp) _)
    show velocity I' (fun s => f (F (Function.update u j s) (K.branch j true).1
          (K.branch j true).2)) 0 -
        velocity I' (fun s => f (F (Function.update u j s) (K.branch j false).1
          (K.branch j false).2)) 0 = _
    rw [e1, e2]
    exact (map_sub (mfderiv I I' f (F u (K.branch j true).1 (K.branch j true).2)) _ _).symm

/-- A Vassiliev invariant of order at most `d` of links in the 3-sphere, the unit sphere of `ℝ⁴`,
restricts to a Vassiliev invariant of order at most `d` of links in `ℝ³`, which are seen in the
sphere through the inverse stereographic projection. -/
theorem isVassilievOfOrderLE_comp_toSphere {d : ℕ}
    {v : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → A}
    (hv : IsVassilievOfOrderLE d v) :
    IsVassilievOfOrderLE d fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n => v L.toSphere :=
  isVassilievOfOrderLE_comp_map stereoInv contMDiff_stereoInv stereoInv_injective
    mfderiv_stereoInv_injective hv

/-- In the 3-sphere the notion is the one of `ℝ³`: a function of links in the 3-sphere that is
invariant under isotopy is a Vassiliev invariant of order at most `d` exactly when its restriction
to the links of `ℝ³`, seen in the sphere through the inverse stereographic projection, is one. -/
theorem isVassilievOfOrderLE_sphere_iff {d : ℕ}
    {v : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → A}
    (hv : ∀ L L', L.IsotopicB L' → v L = v L') :
    IsVassilievOfOrderLE d v ↔
      IsVassilievOfOrderLE d fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n => v L.toSphere :=
  ⟨isVassilievOfOrderLE_comp_toSphere, isVassilievOfOrderLE_of_comp_toSphere hv⟩

end Map

section Examples

/-- An invariant of order at most `0` of links with two components in `ℝ³` does not tell the Hopf
link from the trivial link. -/
theorem hopfLink_eq_unlink_of_isVassilievOfOrderLE_zero {A : Type*} [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 → A}
    (h : IsVassilievOfOrderLE 0 v) : v hopfLink = v (unlink 2) := by
  have h1 := eq_of_isUnsignedResolution_of_isVassilievOfOrderLE_zero h
    MarkedSingularLink.Sanity.isUnsignedResolution_crossing
  rw [MarkedSingularLink.Sanity.crossingResolution_false] at h1
  rw [← h1]
  exact eq_of_isotopic_of_isVassilievOfOrderLE h
    MarkedSingularLink.Sanity.isotopic_crossingResolution_true

/-- The Gauss integral of the two components of links with two components in `ℝ³`, an isotopy
invariant, is not a Vassiliev invariant of order at most `0`: it changes when one circle is pushed
through the other. -/
theorem not_isVassilievOfOrderLE_zero_gaussIntegral :
    ¬ IsVassilievOfOrderLE 0
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        MarkedSingularLink.Sanity.gaussIntegral (L 0) (L 1) := by
  intro h
  have h1 := hopfLink_eq_unlink_of_isVassilievOfOrderLE_zero h
  simp only [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral] at h1
  have h2 : linkingIntegral (hopfCurve 0) (hopfCurve 1) =
      linkingIntegral (unlinkCurve 0) (unlinkCurve 1) := h1
  rw [linkingIntegral_unlinkCurve] at h2
  exact linkingIntegral_hopfCurve_zero_one.ne h2

/-- The Gauss integral of two different components, `4π` times their linking number, is a
Vassiliev invariant of order at most `1` of links with any number of components in `ℝ³`: it is
invariant under isotopy, and its alternating sum over every complete resolution of every singular
link with at least two double points vanishes. -/
theorem isVassilievOfOrderLE_one_gaussIntegral {n : ℕ} {i i' : Fin n} (hi : i ≠ i') :
    IsVassilievOfOrderLE 1
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
        MarkedSingularLink.Sanity.gaussIntegral (L i) (L i') := by
  refine ⟨fun L L' h => MarkedSingularLink.Sanity.gaussIntegral_eq_of_isotopic h hi, ?_⟩
  rintro k K T hk ⟨F, hF, hT⟩
  obtain ⟨h1, -, -, h4, h5⟩ := (MarkedSingularLink.Sanity.isUnfolding_iff K F).1 hF
  have e : ∀ ε, MarkedSingularLink.Sanity.gaussIntegral (T ε i) (T ε i') =
      linkingIntegral (F (fun j => if ε j then 1 else -1) i)
        (F (fun j => if ε j then 1 else -1) i') := fun ε => by
    rw [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral]
    exact congrArg₂ linkingIntegral (funext fun t => hT ε i t) (funext fun t => hT ε i' t)
  simp only [e]
  exact Vassiliev.sum_linkingIntegral_corner_eq_zero h1 h4 h5 hi hk

/-- A Vassiliev invariant of order exactly one: the Gauss integral of the two components of
links with two components in `ℝ³` is of order at most `d` exactly when `1 ≤ d`. -/
theorem isVassilievOfOrderLE_gaussIntegral_iff (d : ℕ) :
    IsVassilievOfOrderLE d
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        MarkedSingularLink.Sanity.gaussIntegral (L 0) (L 1)) ↔ 1 ≤ d := by
  constructor
  · intro h
    by_contra hd
    obtain rfl : d = 0 := by omega
    exact not_isVassilievOfOrderLE_zero_gaussIntegral h
  · intro hd
    exact isVassilievOfOrderLE_mono (isVassilievOfOrderLE_one_gaussIntegral (by decide)) hd

/-- A function on knots that is not an isotopy invariant is not a Vassiliev invariant of any
order: the first coordinate of the point of parameter `0` changes when the unknot is
reparametrised. -/
theorem not_isVassilievOfOrderLE_of_not_invariant (d : ℕ) :
    ¬ IsVassilievOfOrderLE d
      fun K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 => K 0 0 0 := by
  intro h
  have hd : ∀ (i : Fin 1) (t : ℝ), 0 < deriv (fun t : ℝ => t + Real.pi) t := fun i t => by
    have hd : HasDerivAt (fun t : ℝ => t + Real.pi) 1 t := (hasDerivAt_id t).add_const Real.pi
    rw [hd.deriv]
    exact one_pos
  have h1 := eq_of_isotopic_of_isVassilievOfOrderLE h (Link.isotopic_reparam unknot (fun _ t => t + Real.pi)
    (fun _ => contDiff_id.add contDiff_const) hd (fun _ t => by ring))
  have h2 : unknotCurve 0 0 = unknotCurve (0 + Real.pi) 0 := h1
  simp [unknotCurve] at h2
  norm_num at h2

/-- The constant function `1` on links with `n` components in `ℝ³` is a Vassiliev invariant of
order at most `d`, for every `n` and `d`. -/
theorem isVassilievOfOrderLE_one (n d : ℕ) :
    IsVassilievOfOrderLE d
      fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n => (1 : ℤ) :=
  isVassilievOfOrderLE_const d 1

/-- The position of the point of parameter `0` of a closed curve in the plane is not a Vassiliev
invariant, although no singular link in the plane has a resolution: it is not invariant under
isotopy, since it changes when the unit circle is reparametrised. -/
theorem not_isVassilievOfOrderLE_plane :
    ¬ IsVassilievOfOrderLE 0
      fun K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 => K 0 0 := by
  intro h
  have hd : ∀ (i : Fin 1) (t : ℝ), 0 < deriv (fun t : ℝ => t + Real.pi) t := fun i t => by
    have hd : HasDerivAt (fun t : ℝ => t + Real.pi) 1 t := (hasDerivAt_id t).add_const Real.pi
    rw [hd.deriv]
    exact one_pos
  have h1 := eq_of_isotopic_of_isVassilievOfOrderLE h (Link.isotopic_reparam
    (Link.ofContDiff (fun _ : Fin 1 => planeCircleCurve) (fun _ => contDiff_planeCircleCurve)
      (fun _ => periodic_planeCircleCurve) (fun _ => deriv_planeCircleCurve_ne_zero)
      (fun i j _ _ h => ⟨Subsingleton.elim i j, planeCircleCurve_injective h⟩))
    (fun _ t => t + Real.pi) (fun _ => contDiff_id.add contDiff_const) hd (fun _ t => by ring))
  exact planeCircleCurve_zero_ne_pi h1

/-- An isotopy invariant that is not a Vassiliev invariant of any order: the exponential of the
Gauss integral of links with two components in `ℝ³`.  Its alternating sum over the resolutions of
the circle and the wavy circle with `d + 1` double points is `(1 - exp (-4π)) ^ (d + 1)`, which
is not zero. -/
theorem not_isVassilievOfOrderLE_exp_gaussIntegral (d : ℕ) :
    ¬ IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        Real.exp (MarkedSingularLink.Sanity.gaussIntegral (L 0) (L 1)) := by
  intro h
  have h1 := h.2 (d + 1) (MarkedSingularLink.Sanity.wavy d)
    (MarkedSingularLink.Sanity.wavyResolution d)
    (Nat.lt_succ_self d) (MarkedSingularLink.Sanity.isUnsignedResolution_wavy d)
  simp only [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral] at h1
  have h2 := sum_neg_one_pow_card_smul_exp_linkingIntegral_wavyFamily (k := d + 1) d.succ_ne_zero
  exact one_sub_exp_neg_four_pi_pow_ne_zero (d + 1) (h2.symm.trans h1)

/-- There is an isotopy invariant of links with two components in `ℝ³` that is not a Vassiliev
invariant of any order. -/
theorem exists_invariant_not_isVassilievOfOrderLE :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 → ℝ,
      (∀ L L', L.IsotopicB L' → v L = v L') ∧ ∀ d : ℕ, ¬ IsVassilievOfOrderLE d v :=
  ⟨_, fun _ _ h => congrArg Real.exp
      (MarkedSingularLink.Sanity.gaussIntegral_eq_of_isotopic h Fin.zero_ne_one),
    not_isVassilievOfOrderLE_exp_gaussIntegral⟩

/-- Polynomials in the linking number are Vassiliev invariants: for two different components of
links in `ℝ³` and a real polynomial `p` of degree at most `d`, the value of `p` at the Gauss
integral of the two components is a Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_eval_gaussIntegral {n : ℕ} {i i' : Fin n} (hi : i ≠ i') {d : ℕ}
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
        p.eval (MarkedSingularLink.Sanity.gaussIntegral (L i) (L i')) := by
  refine ⟨fun L L' h => congrArg (fun x => p.eval x)
    (MarkedSingularLink.Sanity.gaussIntegral_eq_of_isotopic h hi), ?_⟩
  rintro k K T hk ⟨F, hF, hT⟩
  obtain ⟨h1, -, -, h4, h5⟩ := (MarkedSingularLink.Sanity.isUnfolding_iff K F).1 hF
  have e : ∀ ε, MarkedSingularLink.Sanity.gaussIntegral (T ε i) (T ε i') =
      linkingIntegral (F (fun j => if ε j then 1 else -1) i)
        (F (fun j => if ε j then 1 else -1) i') := fun ε => by
    rw [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral]
    exact congrArg₂ linkingIntegral (funext fun t => hT ε i t) (funext fun t => hT ε i' t)
  simp only [e]
  exact Vassiliev.sum_eval_linkingIntegral_corner_eq_zero h1 h4 h5 hi p (lt_of_le_of_lt hp hk)

/-- The product of the `d + 1` numbers `x + 4πm`, `m ≤ d`, formed with the Gauss integral `x` of
the two components of a link in `ℝ³`, is not a Vassiliev invariant of order at most `d`: its
alternating sum over the resolutions of the circle and the wavy circle with `d + 1` double points
is `(4π) ^ (d + 1) (d + 1)!`, since the product vanishes unless all crossings are negative. -/
theorem not_isVassilievOfOrderLE_prod_gaussIntegral (d : ℕ) :
    ¬ IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        ∏ m ∈ Finset.range (d + 1),
          (MarkedSingularLink.Sanity.gaussIntegral (L 0) (L 1) + 4 * Real.pi * m) := by
  intro h
  have h1 := h.2 (d + 1) (MarkedSingularLink.Sanity.wavy d)
    (MarkedSingularLink.Sanity.wavyResolution d)
    (Nat.lt_succ_self d) (MarkedSingularLink.Sanity.isUnsignedResolution_wavy d)
  simp only [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral] at h1
  have h2 := sum_neg_one_pow_card_smul_prod_linkingIntegral_wavyFamily (k := d + 1) d.succ_ne_zero
  have h3 : (4 * Real.pi) ^ (d + 1) * ((d + 1).factorial : ℝ) ≠ 0 := by positivity
  exact h3 (h2.symm.trans h1)

/-- Vassiliev invariants of every order: for every `d` there is a Vassiliev invariant of order
at most `d + 1` of links with two components in `ℝ³` that is not of order at most `d`, a
polynomial of degree `d + 1` in the linking number. -/
theorem exists_isVassilievOfOrderLE_succ_and_not (d : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 → ℝ,
      IsVassilievOfOrderLE (d + 1) v ∧ ¬ IsVassilievOfOrderLE d v := by
  refine ⟨_, ?_, not_isVassilievOfOrderLE_prod_gaussIntegral d⟩
  have h := isVassilievOfOrderLE_eval_gaussIntegral (n := 2) Fin.zero_ne_one (d := d + 1)
    (∏ m ∈ Finset.range (d + 1), (Polynomial.X + Polynomial.C (4 * Real.pi * m)))
    ((Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun m _ => (Polynomial.natDegree_X_add_C _).le).trans
        (by simp)))
  simpa [Polynomial.eval_prod] using h

end Examples

section Signed

open MarkedSingularLink.Sanity

/-! ### Positive and negative resolutions in `ℝ³` -/

/-- An unfolding `F` of a singular link `K` of `ℝ³` is *positive* if on each wall `u j = 0` three
vectors have positive determinant (`Knot.tripleProduct`): the velocity of the first branch through
the `j`-th double point, the velocity of the second branch, and the velocity at which the first
branch moves away from the second one as `u j` grows.  As `u j` grows through `0` the two branches
then pass through each other from their negative to their positive crossing. -/
def IsPositiveUnfolding {n k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  K.IsUnfolding F ∧ ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
    (deriv (F u (K.branch j true).1) (K.branch j true).2)
    (deriv (F u (K.branch j false).1) (K.branch j false).2)
    (deriv (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
      deriv (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0)

/-- Pushing the second of the two circles meeting in a point through the first one, away from its
centre, is a positive unfolding: the three velocities are `(0, 1, 0)`, `(0, 0, -1)` and
`(-2, 0, 0)`, with determinant `2`. -/
theorem isPositiveUnfolding_crossing :
    IsPositiveUnfolding crossing fun u i t =>
      if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + 2 * u 0 / (1 + u 0 ^ 2) + Real.cos t, 0, Real.sin t] := by
  have e : (fun (u : Fin 1 → ℝ) (i : Fin 2) (t : ℝ) =>
      if i = 0 then (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))
      else !₂[2 + 2 * u 0 / (1 + u 0 ^ 2) + Real.cos t, 0, Real.sin t]) =
      Vassiliev.crossingFamilyPi :=
    funext fun u => funext fun i => funext fun t => (crossingFamily_apply (u 0) i t).symm
  have hU := isUnfolding_crossing
  rw [e] at hU ⊢
  refine ⟨hU, fun u j hu => ?_⟩
  have hbr : crossing.branch = crossingBranch := funext fun j => funext fun b =>
    crossing_branch j b
  have h1 := Vassiliev.velocity_crossingFamilyPi_true u j
  have h2 := Vassiliev.velocity_crossingFamilyPi_false u j
  have h3 := Vassiliev.velocity_crossingFamilyPi_sub u j hu
  simp only [velocity_eq_deriv] at h1 h2 h3
  rw [hbr, h1, h2, h3, tripleProduct, Matrix.det_fin_three]
  simp

/-- **The sign of a resolution.**  In a positive unfolding of a singular link of `ℝ³` with one
double point at which two different components meet, the Gauss integral of these two components
is greater by `4π` at `u = 1` than at `u = -1`: passing from the negative to the positive crossing
raises the linking number by one. -/
theorem gaussIntegral_sub_of_isPositiveUnfolding {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1)
    (F : (Fin 1 → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (hF : IsPositiveUnfolding K F)
    (hb : (K.branch 0 true).1 ≠ (K.branch 0 false).1) :
    gaussIntegral (F (fun _ => 1) (K.branch 0 true).1) (F (fun _ => 1) (K.branch 0 false).1) -
      gaussIntegral (F (fun _ => -1) (K.branch 0 true).1) (F (fun _ => -1) (K.branch 0 false).1) =
        4 * Real.pi := by
  obtain ⟨hF, hpos⟩ := hF
  obtain ⟨h1, -, -, h4, -⟩ := (isUnfolding_iff K F).1 hF
  have hd : ∀ (u : Fin 1 → ℝ) (i : Fin n), Differentiable ℝ (F u i) := fun u i =>
    ((h1 i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hD := hpos 0 0 rfl
  have e := Vassiliev.linkingIntegral_corner_sub_of_mixed h1 h4 hb true rfl rfl hD.ne'
  rw [Real.sign_of_pos hD, mul_one] at e
  unfold gaussIntegral
  rw [← linkingIntegral_eq_integral_det (hd _ _) (hd _ _),
    ← linkingIntegral_eq_integral_det (hd _ _) (hd _ _)]
  exact e

/-- **Every complete resolution is positive after exchanging names.**  For a complete resolution
`T` of a singular link of `ℝ³` there are a set of double points, marked by `σ`, and a positive
unfolding whose corners are the links of `T` with the names true and false exchanged at the
marked double points; the exchange multiplies the alternating sum of any function `v` of links
by the sign `(-1) ^ m`, `m` the number of marked double points. -/
theorem exists_xor_isPositiveUnfolding {A : Type*} [AddCommGroup A] {n k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hT : K.IsUnsignedResolution T)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A) :
    ∃ (σ : Fin k → Bool) (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPositiveUnfolding K F ∧
      (∀ (ε : Fin k → Bool) (i : Fin n) (t : ℝ),
        T (fun j => xor (σ j) (ε j)) i t = F (fun j => if ε j then 1 else -1) i t) ∧
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          v (T fun j => xor (σ j) (ε j)) =
        (-1 : ℤ) ^ (Finset.univ.filter fun j => σ j = true).card •
          ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
            v (T ε) := by
  obtain ⟨σ, F, hF, hpos, hc⟩ := hT.exists_xor_pos
  refine ⟨σ, F, ⟨hF, fun u j hu => ?_⟩, hc, Vassiliev.Cube.sum_xor (fun ε => v (T ε)) σ⟩
  have h := hpos u j hu
  simp only [velocity_eq_deriv] at h
  exact h

/-- **Vassiliev invariants by positive and negative resolutions.**  A function `v` of links in
`ℝ³` is a Vassiliev invariant of order at most `d` exactly when it takes the same value on
isotopic links and, for every singular link `K` with more than `d` double points and every
positive unfolding of `K`, the alternating sum of `v` over the corners vanishes, the corner
`T ε` (with the positive crossing at the double points `j` with `ε j` true and the negative one at
the others) carrying the sign `(-1) ^ m`, `m` the number of negative crossings.  This is the
definition of the sources by the Vassiliev skein relation. -/
theorem isVassilievOfOrderLE_iff_isPositiveUnfolding {A : Type*} [AddCommGroup A] {n : ℕ} (d : ℕ)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A) :
    IsVassilievOfOrderLE d v ↔
      (∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → v L = v L') ∧
      ∀ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n k)
        (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
        (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        d < k → IsPositiveUnfolding K F →
        (∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t) →
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  rw [Knot.Link.isVassilievOfOrderLE_iff_forall_pos]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h k K F T hk hF hT
    refine h k K F T hk hF.1 (fun u j hu => ?_) hT
    simp only [velocity_eq_deriv]
    exact hF.2 u j hu
  · intro h k K F T hk hF hpos hT
    refine h k K F T hk ⟨hF, fun u j hu => ?_⟩ hT
    have h' := hpos u j hu
    simp only [velocity_eq_deriv] at h'
    exact h'

end Signed

section Knots

/-! ### Knots: the coefficients of the Jones polynomial -/

/-- The coefficient of `h ^ d` in the Jones polynomial of a knot at `t = e ^ h` is a Vassiliev
invariant of knots of order at most `d`.  The Jones polynomial of an oriented diagram is a Laurent
polynomial in `t ^ (1 / 2)`, and the coefficient is the same for all diagrams of the knot. -/
theorem exists_isVassilievOfOrderLE_jones (d : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ,
      IsVassilievOfOrderLE d v ∧
        ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K →
          v K =
            PowerSeries.coeff d (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o)) := by
  obtain ⟨S, hS, hV⟩ := Vassiliev.exists_isVassilievOfOrderLE_coeff_jones ℚ
  exact ⟨fun K => PowerSeries.coeff d (S K), hV d, fun K D o h => by rw [hS K D o h]⟩

/-- The values on the unknot and on the two trefoils of the coefficients of `h ^ 2` and of
`h ^ 3` in the Jones polynomial at `t = e ^ h`: a function on knots that is given on every diagram
by the coefficient of `h ^ 2` is `0` on the unknot and `-3` on both trefoils, and one given by
the coefficient of `h ^ 3` is `0` on the unknot, `6` on the left-handed trefoil and `-6` on the
right-handed trefoil. -/
theorem coeff_jones_unknot_trefoil
    {v₂ v₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ}
    (h₂ : ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K →
      v₂ K = PowerSeries.coeff 2 (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o)))
    (h₃ : ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K →
      v₃ K = PowerSeries.coeff 3 (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o))) :
    (v₂ unknot = 0 ∧ v₂ leftTrefoil = -3 ∧ v₂ rightTrefoil = -3) ∧
      v₃ unknot = 0 ∧ v₃ leftTrefoil = 6 ∧ v₃ rightTrefoil = -6 := by
  have hU := Diagram.PD.PresentsSanity.isDiagramOf_unknot
    (Diagram.Example.unlinkOrientation 1 fun _ => true)
  have hL := Diagram.PD.PresentsSanity.isDiagramOf_leftTrefoil
  obtain ⟨D, o, hR⟩ := Diagram.PD.PresentsSanity.exists_isDiagramOf_link rightTrefoil
  rw [h₂ _ _ _ hU, h₂ _ _ _ hL, h₂ _ _ _ hR, h₃ _ _ _ hU, h₃ _ _ _ hL, h₃ _ _ _ hR,
    Diagram.PD.PresentsSanity.jones_eq_one_of_isDiagramOf_unknot _ _ hU,
    (Diagram.PD.PresentsSanity.jones_of_isDiagramOf_trefoil _ _).1 hL,
    (Diagram.PD.PresentsSanity.jones_of_isDiagramOf_trefoil _ _).2 hR]
  simp only [map_one, map_add, map_sub, map_neg, LaurentPolynomial.coeff_expExpansion_T,
    PowerSeries.coeff_one]
  norm_num [Nat.factorial]

/-- A Vassiliev invariant of knots that is not constant: the coefficient of `h ^ 2` in the Jones
polynomial at `t = e ^ h` is an invariant of order at most `2`, which is `0` on the unknot and
`-3` on the left-handed trefoil and on the right-handed trefoil. -/
theorem exists_isVassilievOfOrderLE_two_jones :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ,
      IsVassilievOfOrderLE 2 v ∧
        (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → v K =
            PowerSeries.coeff 2 (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o))) ∧
        v unknot = 0 ∧ v leftTrefoil = -3 ∧ v rightTrefoil = -3 := by
  obtain ⟨v₂, hv₂, h₂⟩ := exists_isVassilievOfOrderLE_jones 2
  obtain ⟨v₃, -, h₃⟩ := exists_isVassilievOfOrderLE_jones 3
  exact ⟨v₂, hv₂, h₂, (coeff_jones_unknot_trefoil h₂ h₃).1⟩

/-- A Vassiliev invariant of knots that tells the left-handed trefoil from its mirror image: the
coefficient of `h ^ 3` in the Jones polynomial at `t = e ^ h` is an invariant of order at most
`3`, which is `0` on the unknot, `6` on the left-handed trefoil and `-6` on the right-handed
trefoil. -/
theorem exists_isVassilievOfOrderLE_three_jones :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ,
      IsVassilievOfOrderLE 3 v ∧
        (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → v K =
            PowerSeries.coeff 3 (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o))) ∧
        v unknot = 0 ∧ v leftTrefoil = 6 ∧ v rightTrefoil = -6 := by
  obtain ⟨v₂, -, h₂⟩ := exists_isVassilievOfOrderLE_jones 2
  obtain ⟨v₃, hv₃, h₃⟩ := exists_isVassilievOfOrderLE_jones 3
  exact ⟨v₃, hv₃, h₃, (coeff_jones_unknot_trefoil h₂ h₃).2⟩

open Polynomial in
/-- The coefficients of the Conway polynomial, the first example of the source (3.1.4).  There is
a function `C` of knots in `ℝ³` whose value on a knot is the Conway polynomial of each of its
oriented diagrams; for every `n` the coefficient of `z ^ n` of `C` is a Vassiliev invariant of
order at most `n`.  It is `1` on the unknot, `1 + z ^ 2` on the left-handed trefoil and
`1 - z ^ 2` on the figure-eight knot, so the coefficient of `z ^ 2`, of order at most `2`, takes
the values `0`, `1` and `-1` on these three knots. -/
theorem exists_isVassilievOfOrderLE_conway :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      (∀ n : ℕ, IsVassilievOfOrderLE n fun K => (C K).coeff n) ∧
      C unknot = 1 ∧ C leftTrefoil = 1 + X ^ 2 ∧ C figureEight = 1 - X ^ 2 := by
  obtain ⟨C, hC, hv⟩ := Vassiliev.exists_isVassilievOfOrderLE_coeff_conway
  refine ⟨C, hC, hv, ?_, ?_, ?_⟩
  · rw [← hC _ _ _ (Diagram.PD.PresentsSanity.isDiagramOf_unknot
      (Diagram.Example.unlinkOrientation 1 fun _ => true))]
    rw [LinkPoly.ConwaySanity.conway_of_numCrossings_eq_zero _ _ rfl]
    rfl
  · rw [← hC _ _ _ Diagram.PD.PresentsSanity.isDiagramOf_leftTrefoil]
    exact LinkPoly.ConwaySanity.conway_knots.1.2
  · rw [← hC _ _ _ Diagram.PD.PresentsSanity.isDiagramOf_figureEight.1]
    exact LinkPoly.ConwaySanity.conway_knots.2.2.2.2.1

/-! ### Knots: low orders and the dependence on the chord diagram -/

/-- The Vassiliev invariants of order at most `0` of knots in `ℝ³` are exactly the constants:
each knot becomes trivial by changing crossings, and such an invariant does not notice a change
of crossing. -/
theorem isVassilievOfOrderLE_zero_iff_const {A : Type*} [AddCommGroup A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A) :
    IsVassilievOfOrderLE 0 v ↔ ∃ a : A, v = fun _ => a :=
  ⟨fun h => ⟨v (unlink 1), funext h.apply_eq_unlink_of_zero⟩,
    fun ⟨a, ha⟩ => ha ▸ isVassilievOfOrderLE_const 0 a⟩

/-- There are no Vassiliev invariants of knots in `ℝ³` of order exactly `1`: order at most `1` is
order at most `0`. -/
theorem isVassilievOfOrderLE_one_iff_zero {A : Type*} [AddCommGroup A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A) :
    IsVassilievOfOrderLE 1 v ↔ IsVassilievOfOrderLE 0 v :=
  ⟨Vassiliev.isVassilievOfOrderLE_zero_of_one, isVassilievOfOrderLE_succ⟩

/-- The first term beyond the constants: order at most `2` is strictly weaker than order at most
`1` on knots, since a constant cannot tell the trefoil from the trivial knot. -/
theorem not_isVassilievOfOrderLE_one_jones_two :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ,
      IsVassilievOfOrderLE 2 v ∧ ¬ IsVassilievOfOrderLE 1 v := by
  obtain ⟨v, hv, -, hU, hL, -⟩ := exists_isVassilievOfOrderLE_two_jones
  refine ⟨v, hv, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (isVassilievOfOrderLE_zero_iff_const v).1
    ((isVassilievOfOrderLE_one_iff_zero v).1 h)
  rw [ha] at hU hL
  norm_num [hU] at hL

/-- Singular knots with `d` double points and the same chord diagram have equal alternating sums
for every invariant of order at most `d`, whatever positive resolutions are taken.  In other
words, modulo singular knots with `d + 1` double points a singular knot is given by its chord
diagram. -/
theorem sum_eq_sum_of_chordDiagram_eq {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : IsVassilievOfOrderLE d v)
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (h : K.chordDiagram = K'.chordDiagram)
    {T T' : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (hT' : K'.IsPositiveResolution T') :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      ∑ ε : Fin d → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T' ε) := by
  have hs := Vassiliev.isSymbol_braidSymbol hv
    ⟨K'.chordDiagram, MarkedSingularLink.order_chordDiagram K'⟩
  rw [hs.2 d K T h hT, hs.2 d K' T' rfl hT']

/-- Each chord diagram on the circle is the chord diagram of a singular knot with a positive
resolution.  Together with the previous test: the chord diagrams of order `d` parametrise a
spanning set of the knots with `d` double points modulo those with `d + 1`. -/
theorem exists_singularKnot_chordDiagram_eq (D : ChordDiagram.OnCircles 1) :
    ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
      (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      K.chordDiagram = D ∧ k = D.order ∧ K.IsPositiveResolution T := by
  obtain ⟨k, K, hK⟩ := Vassiliev.exists_chordDiagram_eq D
  obtain ⟨T, hT⟩ := Vassiliev.exists_isPositiveResolution K
  exact ⟨k, K, T, hK, by rw [← hK, MarkedSingularLink.order_chordDiagram], hT⟩

open Polynomial in
/-- The Casson invariant, the coefficient of `z ^ 2` of the Conway polynomial, on the two kinds
of singular knots with two double points: the alternating sum over a positive resolution is `1`
if the two chords cross and `0` if they are parallel. -/
theorem exists_casson_values :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      IsVassilievOfOrderLE 2 (fun K => (C K).coeff 2) ∧
      ∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2)
        (T : (Fin 2 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsPositiveResolution T →
        (K.chordDiagram = ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide) →
          ∑ ε : Fin 2 → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • (C (T ε)).coeff 2 = 1) ∧
        (K.chordDiagram = ChordDiagram.OnCircles.mk ![[0, 1, 1, 0]] (by decide) →
          ∑ ε : Fin 2 → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • (C (T ε)).coeff 2 = 0) := by
  obtain ⟨C, hC, hv, hU, hL, -⟩ := exists_isVassilievOfOrderLE_conway
  refine ⟨C, hC, hv 2, fun K T hT => ⟨fun hK => ?_, fun hK => ?_⟩⟩
  · have hX := Vassiliev.isSymbol_braidSymbol (hv 2)
      ⟨ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩
    have hval := Vassiliev.apply_leftTrefoil_sub_apply_unknot _ (hv 2).1 (by decide) hX
    simp only [hU, hL, coeff_add, coeff_one, coeff_X_pow] at hval
    rw [hX.2 2 K T hK hT, ← hval]
    norm_num
  · have hP := Vassiliev.isSymbol_braidSymbol (hv 2)
      ⟨ChordDiagram.OnCircles.mk ![[0, 1, 1, 0]] (by decide), by decide⟩
    rw [hP.2 2 K T hK hT, Vassiliev.braidSymbol_eq_zero_of_hasIsolatedChord (hv 2) _ (by decide)]

end Knots

end Sanity

end Link

end Knot
