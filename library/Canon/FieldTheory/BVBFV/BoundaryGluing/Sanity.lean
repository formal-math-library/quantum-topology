import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Models.BVBFV.IntervalGluing
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.FieldTheory.BVBFV.PolarisedManifold.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Bracket
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Canon.Lemmas.FieldTheory.BVBFV.EmptyPiece
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral
import Canon.Lemmas.FurtherNotions.BVBFV.SymplecticProjection
import Canon.Models.FurtherNotions.BVBFV.CircleIdentification
import Canon.Lemmas.FieldTheory.BVBFV.CylinderGluing
import Canon.Models.FurtherNotions.BVBFV.Reduced.Inverse
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Tests for gluing polarised manifolds

Two unit intervals glue to one along a positive point.  An end keeps its polarisation, two
manifolds cannot be glued to a connected one unless the seam has room in the `B`-part of the
first, and the seam ends up in the interior.  The pairing of the two pieces is odd symplectic and
takes the value minus one on the length form and the constant one of either piece.  The
quadratic form of the seam pairs the constant `b` of the second with the constant `a` of the
first with the sign of the seam; in general it is the quadratic part of the glued state.  On annuli
glued along a circle it has the values `1` and `-1` on `dx` and the constant one, and on cylinders
glued along a torus the value `1` on `dx` and `dy`.  Its matrix on the classes that are matched at
the seam is invertible.
A graded symmetric form has a graded self-adjoint differential, which squares to zero exactly when
the form solves the classical master equation; the form of the seam does.
Doubling one kind of classes and halving the other preserves the pairing but not restriction.  When
the second piece has no cohomology, the residual fields of the glued interval are those of the first
piece: constants restrict, and classes relative to both ends can be pushed into the first half.
In general the compatible identifications are the right inverses of the extension of classes to the
glued manifold; it is invertible on a reduced space, and its right inverses differ by vectors exact
for the differential of the seam.  Each is the section of a symplectic fibration of the residual
fields of both pieces over those of the glued manifold.  The circle, glued from two intervals, has
the residual fields of both.
-/

noncomputable section

namespace BVBFV.BoundaryGluingSanity

open scoped Manifold ContDiff
open Module Set Function Manifold IntervalModel EmptyModel PolarisedManifoldSanity

set_option maxSynthPendingDepth 3

/-- The left end. -/
abbrev leftEnd : Set Ends := {Sum.inl 0}

theorem inr_not_mem_leftEnd : (Sum.inr 0 : Ends) ∉ leftEnd :=
  fun h => nomatch h

/-- The `A`-ends of the example: the left end of the first piece and the right end of the
second. -/
theorem gluedPart_left_univ : gluedPart leftEnd univ = univ := by
  refine eq_univ_of_forall ?_
  rintro (u | u)
  · exact Or.inl ⟨Sum.inl u, by rw [Subsingleton.elim u 0]; rfl, rfl⟩
  · exact Or.inr ⟨Sum.inr u, mem_univ _, rfl⟩

/-- **The interval example:** two intervals, with `A`-ends at the left of the first and at both
ends of the second, glue along a positive point to an interval with two `A`-ends. -/
theorem exists_gluing_positive :
    ∃ G : BoundaryGluing (interval leftEnd) (interval univ) (interval univ),
      Nonempty G.S ∧ ∀ x : G.S, (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) from G.seamOrientation.toFun x) =
          (Manifold.Orientation.euclidean 0).toFun 0 := by
  have h : ∀ s : Set Ends, gluedPart leftEnd univ = s →
      ∃ G : BoundaryGluing (interval leftEnd) (interval univ) (interval s),
        Nonempty G.S ∧ ∀ x : G.S, (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) from G.seamOrientation.toFun x) =
            (Manifold.Orientation.euclidean 0).toFun 0 := by
    rintro s rfl
    exact ⟨halves leftEnd univ inr_not_mem_leftEnd (mem_univ _),
      ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩, fun _ => rfl⟩
  exact h univ gluedPart_left_univ

/-- The seam lies in the interior of the glued manifold. -/
theorem incl_ne_seam {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (z : P.N) (s : G.S) : P.incl z ≠ G.seam s := fun h => by
  have hi : (𝓡∂ (n + 1)).IsInteriorPoint (G.seam s) := G.isCutAlong.2.1.2.2.2 ⟨s, rfl⟩
  have hb : P.incl z ∈ (𝓡∂ (n + 1)).boundary P.M := (isBoundaryPoint_iff_mem_range P _).2 ⟨z, rfl⟩
  exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (h ▸ hb)

/-- An end keeps its polarisation: if all ends outside the seam are `A`-ends, so is the whole
boundary of the glued manifold. -/
theorem aPart_eq_univ {P : PolarisedManifold 0}
    (G : BoundaryGluing (interval leftEnd) (interval univ) P) (h : Nonempty G.S) :
    P.aPart = univ := by
  obtain ⟨s⟩ := h
  have hb := G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩
  refine eq_univ_of_forall fun z => ?_
  rw [G.outer_spec.2.2.2.2]
  have hz : G.outer z ∈ range G.outer := ⟨z, rfl⟩
  rw [G.outer_spec.2.2.1] at hz
  rcases hz with ⟨e, he, hze⟩ | ⟨e, -, hze⟩
  · refine Or.inl ⟨e, ?_, hze⟩
    rcases e with u | u
    · rw [Subsingleton.elim u 0]; rfl
    · refine absurd ⟨s, ?_⟩ he
      rcases hs : G.seam₁ s with v | v
      · exact absurd (show (Sum.inl v : Ends) ∈ leftEnd by rw [Subsingleton.elim v 0]; rfl)
          (hs ▸ hb)
      · exact congrArg Sum.inr (Subsingleton.elim v u)
  · exact Or.inr ⟨e, mem_univ _, hze⟩

/-- **A non-example:** without a `B`-part on the first piece there is nothing to glue along, so
two non-empty pieces do not give a connected manifold. -/
theorem isEmpty_gluing {n : ℕ} {P₁ P₂ P : PolarisedManifold n} [Nonempty P₁.M] [Nonempty P₂.M]
    [PreconnectedSpace P.M] (h : P₁.bPart = ∅) : IsEmpty (BoundaryGluing P₁ P₂ P) := by
  refine ⟨fun G => ?_⟩
  have : IsEmpty G.S := ⟨fun s => (h ▸ G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩ : G.seam₁ s ∈ (∅ : Set P₁.N))⟩
  obtain ⟨-, -, -, -, -, ⟨hs, -, hsur, -⟩, ⟨-, -, -, hinj⟩, -⟩ := G.isCutAlong
  rw [range_eq_empty, preimage_empty, compl_empty] at hinj
  let A := range (G.fold ∘ Sum.inl)
  let B := range (G.fold ∘ Sum.inr)
  have hA : IsClosed A := (isCompact_range (hs.continuous.comp continuous_inl)).isClosed
  have hB : IsClosed B := (isCompact_range (hs.continuous.comp continuous_inr)).isClosed
  have hAB : Aᶜ = B := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨p | p, rfl⟩ := hsur x
      exacts [absurd ⟨p, rfl⟩ hx, ⟨p, rfl⟩]
    · rintro ⟨q, rfl⟩ ⟨p, hp⟩
      exact nomatch (hinj (mem_univ (Sum.inl p)) (mem_univ (Sum.inr q)) hp)
  have hc : IsClopen A := ⟨hA, isClosed_compl_iff.1 (hAB ▸ hB)⟩
  rcases isClopen_iff.1 hc with h0 | h1
  · exact (range_nonempty (G.fold ∘ Sum.inl)).ne_empty h0
  · exact (range_nonempty (G.fold ∘ Sum.inr)).ne_empty
      (show B = ∅ by rw [← hAB, h1, compl_univ])

/-- The pairing of the pair takes the value of the interval on the second piece. -/
theorem pairForm_second
    (b₁ b₂ : ∀ g h, ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ)
    (hb : IsResidualPairing free b₂) :
    pairForm b₁ b₂ ((0 : ℕ) - 1 - (1 : ℕ)) (1 - (0 : ℕ))
      ((0, residualB free 1 (free.classB 1 lengthForm)) : PairResidual free free _)
      ((0, residualA free 0 (free.classA 0 constantOne)) : PairResidual free free _) = -1 := by
  refine Eq.trans ?_ (pairing_length_one b₂ hb)
  simp [pairForm]

/-- **The pairing of the pair is odd symplectic**, as the product of odd symplectic spaces. -/
theorem pairForm_isOddSymplectic {n : ℕ} {P₁ P₂ : PolarisedManifold n}
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    (h₁ : IsOddSymplectic b₁) (h₂ : IsOddSymplectic b₂) : IsOddSymplectic (pairForm b₁ b₂) := by
  obtain ⟨f₁, s₁, z₁, c₁, n₁⟩ := h₁
  obtain ⟨f₂, s₂, z₂, c₂, n₂⟩ := h₂
  refine ⟨fun g => ?_, (s₁.union s₂).subset fun g hg => ?_, fun g h hgh => ?_,
    fun g h v w => ?_, fun g v hv => ?_⟩
  · have := f₁ g
    have := f₂ g
    infer_instance
  · by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or, not_nontrivial_iff_subsingleton] at hne
    have := hne.1
    have := hne.2
    exact not_subsingleton_iff_nontrivial.2 hg inferInstance
  · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    simp [pairForm, z₁ g h hgh, z₂ g h hgh]
  · simp [pairForm, c₁ g h v.1 w.1, c₂ g h v.2 w.2]
  · refine Prod.ext (n₁ g v.1 fun h w => ?_) (n₂ g v.2 fun h w => ?_)
    · simpa [pairForm] using hv h (w, 0)
    · simpa [pairForm] using hv h (0, w)

/-- A line in every degree. -/
abbrev line : ℤ → Type := fun _ => ℝ

/-- The lines in two degrees with sum minus one are paired. -/
def linePairing (g h : ℤ) : line g →ₗ[ℝ] line h →ₗ[ℝ] ℝ :=
  if g + h = -1 then LinearMap.mul ℝ ℝ else 0

/-- The square of the coordinate of degree zero, as a quadratic form. -/
def squareForm (g h : ℤ) (v : line g) (w : line h) : ℝ :=
  if g = 0 ∧ h = 0 then v * w else 0

/-- The differential of the square. -/
def squareDifferential (g k : ℤ) : line g →ₗ[ℝ] line k :=
  if g = 0 ∧ k = -1 then LinearMap.id else 0

/-- **Example:** the square of a coordinate of degree zero defines the differential to degree
minus one, and it squares to zero. -/
theorem isFormDifferential_square :
    IsFormDifferential linePairing squareForm squareDifferential := by
  refine ⟨fun g k hk => ?_, fun g h v w => ?_⟩
  · rw [squareDifferential, if_neg]; omega
  · unfold linePairing squareForm squareDifferential
    by_cases hg : g = 0
    · by_cases hh : h = 0
      · rw [if_pos (show g - 1 + h = -1 by omega),
          if_pos (show g = 0 ∧ g - 1 = -1 by omega), if_pos ⟨hg, hh⟩]
        rfl
      · rw [if_neg (show ¬ g - 1 + h = -1 by omega),
          if_neg (show ¬(g = 0 ∧ h = 0) from fun hc => hh hc.2)]
        rfl
    · rw [if_neg (show ¬(g = 0 ∧ g - 1 = -1) by omega),
        if_neg (show ¬(g = 0 ∧ h = 0) from fun hc => hg hc.1)]
      simp

/-- The zero maps are not that differential. -/
theorem not_isFormDifferential_zero :
    ¬ IsFormDifferential linePairing squareForm fun _ _ => 0 := fun h => by
  simpa [linePairing, squareForm] using h.2 0 0 (1 : ℝ) (1 : ℝ)

/-- A nondegenerate form determines the differential. -/
theorem isFormDifferential_unique {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Q : ∀ g h, V g → V h → ℝ}
    {D D' : ∀ g k, V g →ₗ[ℝ] V k} (hb : IsOddSymplectic b) (h : IsFormDifferential b Q D)
    (h' : IsFormDifferential b Q D') : D = D' := by
  funext g k
  by_cases hk : k = g - 1
  · subst hk
    refine LinearMap.ext fun v => sub_eq_zero.1 (hb.2.2.2.2 _ _ fun j w => ?_)
    rw [map_sub, LinearMap.sub_apply, h.2, h'.2, sub_self]
  · rw [h.1 g k hk, h'.1 g k hk]

/-- The unit interval, a manifold of dimension one. -/
local instance : ChartedSpace (EuclideanHalfSpace 1) unitInterval := instIccChartedSpace 0 1
local instance : IsManifold (𝓡∂ 1) ∞ unitInterval := instIsManifoldIcc 0 1

/-- The glued interval of a piece without `A`-ends and one with its `A`-end at the seam has no
`A`-end. -/
theorem gluedPart_empty_leftEnd : gluedPart ∅ leftEnd = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro (u | u) (⟨e, he, h⟩ | ⟨e, he, h⟩)
  · exact he
  · exact nomatch h
  · exact he
  · obtain rfl : e = Sum.inr u := Sum.inr.inj h
    exact nomatch he

/-- The gluing of the example. -/
def freeGluing : BoundaryGluing free (interval leftEnd) (interval (gluedPart ∅ leftEnd)) :=
  halves ∅ leftEnd (notMem_empty _) rfl

/-- A function vanishing at a point of a connected manifold and closed is zero. -/
theorem closed_zero (P : PolarisedManifold 0) [PreconnectedSpace P.M] {S : Set P.N} {y : P.N}
    (hy : y ∈ S)
    (α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (0 + 1)) P.M (𝓡 0) P.incl S 0)) : α = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  ext v
  have hc := eq_of_extDeriv_eq_zero α.1.2.1 (LinearMap.mem_ker.1 α.2) x (P.incl y)
  rw [Subsingleton.elim v ![]]
  exact hc.trans (apply_incl_eq_zero P α.1 hy)

/-- The interval with one `A`-end has no class relative to the other end. -/
theorem classB_leftEnd (q : ℕ) (y : (interval leftEnd).cohomologyB q) : y = 0 := by
  have : PreconnectedSpace (interval leftEnd).M :=
    inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1))
  rcases lt_trichotomy q 1 with hq | rfl | hq
  · obtain rfl : q = 0 := by omega
    obtain ⟨β, rfl⟩ := classB_surjective _ _ y
    rw [closed_zero (interval leftEnd) (S := (interval leftEnd).bPart) (y := Sum.inr 0)
      inr_not_mem_leftEnd β]
    exact map_zero _
  · refine eq_zero_of_classPairing_right _ (p := 0) rfl y fun x => ?_
    obtain ⟨α, rfl⟩ := classA_surjective _ _ x
    rw [closed_zero (interval leftEnd) (S := (interval leftEnd).aPart) (y := Sum.inl 0) rfl α]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  · exact PolarisedManifold.cohomologyB_eq_zero _ (by omega) y

/-- Without `A`-ends only constants are classes of the first kind. -/
theorem classA_free {p : ℕ} (hp : p ≠ 0) (x : free.cohomologyA p) : x = 0 := by
  by_cases h1 : p = 1
  · subst h1
    refine eq_zero_of_classPairing_left free (q := 0) rfl x fun y => ?_
    obtain ⟨β, rfl⟩ := classB_surjective free _ y
    rw [closedB_zero β, map_zero, map_zero, LinearMap.zero_apply]
  · exact free.cohomologyA_eq_zero (by omega) x

/-- A class of the first kind is that of its restriction to the first half. -/
theorem classA_eq_of_restrict (p : ℕ) (α α₁ : free.closedA p) (f : free.M → free.M) (hf : f = lower)
    (hα : α₁.1.1 = pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) f α.1.1) :
    free.classA p α = free.classA p α₁ := by
  subst hf
  by_cases hp : p = 0
  · subst hp
    refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x => ?_)))
    have : PreconnectedSpace free.M := inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1))
    rw [hα]
    ext v
    refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
    rw [Subsingleton.elim v ![]]
    refine (eq_of_extDeriv_eq_zero α.1.2.1 (LinearMap.mem_ker.1 α.2) x (lower x)).trans ?_
    exact congrArg _ (funext fun i => i.elim0)
  · rw [classA_free hp (free.classA p α), classA_free hp (free.classA p α₁)]

/-- A class relative to both ends is fixed by its integral. -/
theorem eq_of_integralClass {x y : free.cohomologyB 1} (h : integralClass x = integralClass y) :
    x = y := by
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right free (p := 0) rfl _ fun z => ?_)
  obtain ⟨α, rfl⟩ := classA_surjective free _ z
  obtain ⟨β, hβ⟩ := classB_surjective free _ (x - y)
  rw [← hβ, classPairing_apply, wedgeIntegral_one_zero, hβ, map_sub, h, sub_self, zero_mul]

/-- The differential of a function of the coordinate, a closed form relative to both ends. -/
def differentialOf (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : free.closedB 1 :=
  have hs : ContMDiff (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) ∞ fun x : free.M => k (x : unitInterval).1 :=
    hk.comp_contMDiff smooth_val
  ⟨⟨extDeriv (𝓡∂ (0 + 1)) fun x : free.M =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (0 + 1)) x) (Fin 0)
        (k (x : unitInterval).1),
    ((isSmoothForm_constOfIsEmpty_iff _).mpr hs).extDeriv, fun y _ => by
      ext v
      rw [pullback_apply]
      refine (_ : TangentSpace (𝓡∂ (0 + 1)) (free.incl y) [⋀^Fin 1]→L[ℝ]
        ℝ).toContinuousMultilinearMap.map_coord_zero (0 : Fin 1) ?_
      have hv : v 0 = 0 := @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance (v 0) 0
      rw [hv]
      exact map_zero _⟩,
    LinearMap.mem_ker.2 (extDeriv_extDeriv ((isSmoothForm_constOfIsEmpty_iff _).mpr hs))⟩

/-- Its value on a vector at a point. -/
theorem differentialOf_apply (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (x : unitInterval)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    (differentialOf k hk).1.1 x v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (k ∘ Subtype.val : unitInterval → ℝ) x (v 0) := by
  have e : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [e]
  exact extDeriv_constOfIsEmpty_apply (I := 𝓡∂ 1) (fun x : unitInterval => k x.1) x
    ((hk.comp_contMDiff contMDiff_subtypeVal_Icc).mdifferentiableAt (by simp)) _

/-- It integrates to the increase of the function. -/
theorem integralClass_differentialOf (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    integralClass (free.classB 1 (differentialOf k hk)) = k 1 - k 0 := by
  show Manifold.integral (𝓡∂ 1) (Manifold.Orientation.icc 0 1) _ = _
  rw [integral_unitInterval (differentialOf k hk).1.2.1.continuousInCharts]
  have h : ∀ t ∈ Ioo (0 : ℝ) 1, (differentialOf k hk).1.1 (projIcc 0 1 zero_le_one t)
      (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = deriv k t := by
    intro t ht
    have hc : ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
    have hd := hasMFDerivAt_subtypeVal_Icc_of_lt (0 : ℝ) 1
      (z := projIcc 0 1 zero_le_one t) (hc.trans_lt ht.2)
    have hk' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k
        ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) (fderiv ℝ k t) := by
      rw [hc]
      exact (hk.differentiable (by simp) t).hasFDerivAt.hasMFDerivAt
    refine (differentialOf_apply k hk _ _).trans ?_
    rw [(hk'.comp _ hd).mfderiv]
    show fderiv ℝ k t (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0) = deriv k t
    rw [show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1 by simp]
    rfl
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h).trans ?_
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_deriv_eq_sub (fun t _ => hk.differentiable (by simp) t)
    ((hk.continuous_deriv (by simp)).intervalIntegrable _ _)

/-- Its pull-back to a half. -/
theorem pullback_differentialOf (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    pullback (M := free.M) (N := free.M) (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) (halfMap a ha)
        (differentialOf k hk).1.1 =
      (differentialOf (fun t => k (a + 1 / 2 * t)) (hk.comp (by fun_prop))).1.1 := by
  funext x
  ext v
  refine (pullback_apply _ _ _ _).trans ?_
  refine (differentialOf_apply k hk _ _).trans (Eq.trans ?_ (differentialOf_apply _ _ x v).symm)
  exact (congrArg (fun L => L (v 0)) (mfderiv_comp x
    ((hk.comp_contMDiff contMDiff_subtypeVal_Icc).mdifferentiableAt (by simp))
    ((contMDiff_halfMap a ha).mdifferentiableAt (by simp)))).symm

/-- A function that is constant on the second half, from zero to `c`. -/
def pushedFunction (c : ℝ) (t : ℝ) : ℝ :=
  c * Real.smoothTransition (2 * t)

/-- Every value of the integral is that of a form that is zero on the second half, and then it is
the integral over the first. -/
theorem exists_supported_representative (c : ℝ) : ∃ β' β₁ : free.closedB 1,
    pullback (M := (interval leftEnd).M) (N := free.M) (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) upper
        β'.1.1 = 0 ∧
      β₁.1.1 = pullback (M := free.M) (N := free.M) (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) lower β'.1.1 ∧
      integralClass (free.classB 1 β₁) = c ∧ integralClass (free.classB 1 β') = c := by
  have hk : ContDiff ℝ ∞ (pushedFunction c) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  refine ⟨differentialOf _ hk, differentialOf (fun t => pushedFunction c (0 + 1 / 2 * t))
    (hk.comp (by fun_prop)), ?_, (pullback_differentialOf _ hk 0 _).symm, ?_, ?_⟩
  · refine (pullback_differentialOf _ hk (1 / 2) _).trans (funext fun x => ?_)
    ext v
    refine (differentialOf_apply _ _ x v).trans ?_
    have e : ((fun t => pushedFunction c (1 / 2 + 1 / 2 * t)) ∘ Subtype.val : unitInterval → ℝ) =
        fun _ => c := funext fun y => by
      show c * Real.smoothTransition (2 * (1 / 2 + 1 / 2 * (y : ℝ))) = c
      rw [Real.smoothTransition.one_of_one_le (by linarith [y.2.1]), mul_one]
    rw [e]
    exact (congrArg (fun L => L (v 0))
      (mfderiv_const (I := 𝓡∂ 1) (I' := 𝓘(ℝ, ℝ)) (M := unitInterval) (c := c) (x := x))).trans rfl
  · rw [integralClass_differentialOf]
    simp [pushedFunction]
  · rw [integralClass_differentialOf]
    simp [pushedFunction, Real.smoothTransition.one_of_one_le]

/-- A class relative to both ends has a representative that is zero on the second half, and then
it is its restriction to the first. -/
theorem exists_representative_zero_on_upper (q : ℕ) (β : free.closedB q) (f : free.M → free.M)
    (g : (interval leftEnd).M → free.M) (hf : f = lower) (hg : g = upper) :
    ∃ β' β₁ : free.closedB q,
      pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) g β'.1.1 = 0 ∧
        β₁.1.1 = pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) f β'.1.1 ∧
        free.classB q β = free.classB q β₁ ∧ free.classB q β' = free.classB q β := by
  subst hf hg
  by_cases hq : q = 1
  · subst hq
    obtain ⟨β', β₁, h₂, h₁, hi₁, hi⟩ :=
      exists_supported_representative (integralClass (free.classB 1 β))
    exact ⟨β', β₁, h₂, h₁, eq_of_integralClass hi₁.symm, eq_of_integralClass hi⟩
  · have h0 : free.classB q β = 0 := by
      rcases Nat.lt_or_gt_of_ne hq with h | h
      · obtain rfl : q = 0 := by omega
        rw [closedB_zero β, map_zero]
      · exact free.cohomologyB_eq_zero (by omega) _
    exact ⟨0, 0, pullback_zero _, (pullback_zero _).symm, h0.trans (map_zero _).symm,
      (map_zero _).trans h0.symm⟩

/-- The residual fields of the glued interval, as those of the first piece. -/
def firstPiece (g : ℤ) : ResidualFields free g →ₗ[ℝ] PairResidual free (interval leftEnd) g :=
  LinearMap.inl ℝ _ _

/-- **Example:** when the second piece has no cohomology, the identification puts the residual
fields of the glued interval into the first piece. -/
theorem exists_isCompatibleIdentification
    (b : ∀ g h, ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
      ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ) :
    ∃ G : BoundaryGluing free (interval leftEnd) free,
      IsCompatibleIdentification G b b₂ b firstPiece := by
  have key : ∀ s : Set Ends, gluedPart ∅ leftEnd = s → s = ∅ →
      ∃ G : BoundaryGluing free (interval leftEnd) free,
        (G.fold ∘ Sum.inl : free.M → free.M) = lower ∧
          (G.fold ∘ Sum.inr : (interval leftEnd).M → free.M) = upper := by
    rintro s rfl hs
    have e : interval (gluedPart ∅ leftEnd) = free := congrArg interval hs
    have h : ∀ P : PolarisedManifold 0, interval (gluedPart ∅ leftEnd) = P →
        ∃ G : BoundaryGluing free (interval leftEnd) P,
          HEq (G.fold ∘ Sum.inl : free.M → P.M) (lower : unitInterval → unitInterval) ∧
            HEq (G.fold ∘ Sum.inr : (interval leftEnd).M → P.M)
              (upper : unitInterval → unitInterval) := by
      rintro P rfl
      exact ⟨freeGluing, HEq.rfl, HEq.rfl⟩
    obtain ⟨G, h₁, h₂⟩ := h free e
    exact ⟨G, eq_of_heq h₁, eq_of_heq h₂⟩
  obtain ⟨G, hl, hu⟩ := key _ rfl gluedPart_empty_leftEnd
  refine ⟨G, fun g h v w => by simp [pairForm, firstPiece], fun g v hv => ⟨hv, rfl⟩,
    fun g v hv => ⟨hv, rfl⟩, fun p α α₁ hα => ?_, fun q β β₂ _ => ⟨?_, fun _ => ?_⟩⟩
  · have hc : free.classA p α = free.classA p α₁ := classA_eq_of_restrict p α α₁ _ hl hα
    refine ⟨(Pi.single_eq_same _ _).trans hc, fun h0 => ⟨0, 0, ?_, ?_, ?_, ?_⟩⟩
    · exact pullback_zero _
    · exact (pullback_zero _).symm
    · exact (map_zero _).symm
    · rw [map_zero, hc, show α₁ = 0 from Subtype.ext (Subtype.ext h0), map_zero]
  · rw [classB_leftEnd q ((interval leftEnd).classB q β₂)]
    exact classB_leftEnd q _
  · have hsum : componentB free q (firstPiece _ (residualB free q (free.classB q β))).1 =
        free.classB q β := Pi.single_eq_same _ _
    obtain ⟨β', β₁, h₂, h₁, hi₁, hi⟩ := exists_representative_zero_on_upper q β _ _ hl hu
    exact ⟨β', β₁, h₂, h₁, hsum.trans hi₁, hi⟩

/-- The zero maps are not an identification: a constant restricts to itself. -/
theorem not_isCompatibleIdentification_zero {G : BoundaryGluing free (interval leftEnd) free}
    (b : ∀ g h, ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
      ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ) (hb : IsResidualPairing free b) :
    ¬ IsCompatibleIdentification G b b₂ b fun _ => 0 := fun h => by
  have h1 := h.1 ((0 : ℕ) - 1 - (1 : ℕ)) (1 - (0 : ℕ))
    (residualB free 1 (free.classB 1 lengthForm)) (residualA free 0 (free.classA 0 constantOne))
  rw [pairing_length_one b hb] at h1
  simp at h1

/-- Doubled classes of the first kind and halved ones of the second, in the first piece. -/
def scaledFirst (g : ℤ) : ResidualFields free g →ₗ[ℝ] PairResidual free (interval leftEnd) g where
  toFun v := (((2 : ℝ) • v.1, (2⁻¹ : ℝ) • v.2), 0)
  map_add' v w := by
    refine Prod.ext (Prod.ext ?_ ?_) (add_zero _).symm
    · exact smul_add (2 : ℝ) v.1 w.1
    · exact smul_add (2⁻¹ : ℝ) v.2 w.2
  map_smul' c v := by
    refine Prod.ext (Prod.ext ?_ ?_) (smul_zero _).symm
    · exact smul_comm (2 : ℝ) c v.1
    · exact smul_comm (2⁻¹ : ℝ) c v.2

/-- The scaled maps preserve the pairing and the two kinds of classes. -/
theorem scaledFirst_preserves
    (b₂ : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
      ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ) (g h : ℤ) (v : ResidualFields free g)
    (w : ResidualFields free h) :
    pairForm (residualPairing free) b₂ g h (scaledFirst g v) (scaledFirst h w) =
      residualPairing free g h v w := by
  have key : ∀ (g h : ℤ) (v : ResidualFields free g) (w : ResidualFields free h),
      orderedPairing free g h (scaledFirst g v).1 (scaledFirst h w).1 =
        orderedPairing free g h v w := by
    intro g h v w
    rw [orderedPairing_apply, orderedPairing_apply]
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    have hA : compA free h p (scaledFirst h w).1 = (2 : ℝ) • compA free h p w := by
      rw [compA]; split
      · rfl
      · simp
    have hB : compB free g (0 + 1 - p) (scaledFirst g v).1 =
        (2⁻¹ : ℝ) • compB free g (0 + 1 - p) v := by
      rw [compB]; split
      · rfl
      · simp
    rw [hA, hB, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    norm_num
  have h2 : (scaledFirst g v).2 = 0 := rfl
  rw [residualPairing_apply free g h v w, ← key g h, ← key h g]
  simp [pairForm, residualPairing_apply, h2]

/-- Preserving the pairing and the kinds is not enough: doubling the classes of the first kind and
halving the others violates restriction, since a constant restricts to itself. -/
theorem not_isCompatibleIdentification_scaled {G : BoundaryGluing free (interval leftEnd) free}
    (b₂ : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
      ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ) :
    ¬ IsCompatibleIdentification G (residualPairing free) b₂ (residualPairing free)
      scaledFirst := by
  intro h
  have hα : constantOne.1.1 =
      pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) (G.fold ∘ Sum.inl) constantOne.1.1 := by
    funext x
    ext v
    refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
    rfl
  have h1 := (h.2.2.2.1 0 constantOne constantOne hα).1
  have h2 : componentA free 0 (scaledFirst _ (residualA free 0 (free.classA 0 constantOne))).1 =
      (2 : ℝ) • free.classA 0 constantOne :=
    congrArg ((2 : ℝ) • ·) (residualA_fst 0 _ _)
  rw [h2, two_smul, add_eq_left] at h1
  have h3 := congrArg valueClass h1
  rw [map_zero] at h3
  exact one_ne_zero ((show valueClass (free.classA 0 constantOne) = 1 from rfl).symm.trans h3)

/-- A compatible identification is injective when the pairing of the glued manifold is
nondegenerate, so the residual fields of the glued manifold sit inside those of the pieces. -/
theorem injective_of_isCompatibleIdentification {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    {G : BoundaryGluing P₁ P₂ P} {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (hb : IsOddSymplectic b) (g : ℤ) :
    Function.Injective (Φ g) :=
  (injective_iff_map_eq_zero _).2 fun v hv => hb.2.2.2.2 g v fun h w => by
    rw [← hΦ.1, hv, map_zero, LinearMap.zero_apply]

/-- Without a part in the `B`-representation on the first piece nothing is glued. -/
theorem isEmpty_seam₁ {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (h : P₁.bPart = ∅) : IsEmpty G.S :=
  ⟨fun s => notMem_empty (G.seam₁ s) (h ▸ G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩)⟩

/-- The seam is glued with opposite orientations: it cannot preserve the second one. -/
theorem seam₂_reverses {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (s : G.S) : ¬ G.seamOrientation.PreservesAt P₂.boundaryOrientation G.seam₂ s := by
  intro h
  obtain ⟨A, hA, h₁⟩ := h
  obtain ⟨B, hB, h₂⟩ := G.seam₂_spec.2.2.1 s
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (h₁.symm.trans h₂)

/-- Without a part in the `A`-representation on the second piece nothing is glued. -/
theorem isEmpty_seam₂ {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (h : P₂.aPart = ∅) : IsEmpty G.S :=
  ⟨fun s => notMem_empty (G.seam₂ s) (h ▸ G.seam₂_spec.2.2.2.2 ⟨s, rfl⟩)⟩

/-- The pieces of the mixed example: constants `a` on the first and `b` on the second. -/
abbrev mixed : BoundaryGluing free (interval univ) (interval (gluedPart ∅ univ)) :=
  halves ∅ univ (notMem_empty _) (mem_univ _)

/-- The sign of the standard orientation of a point. -/
theorem frameSign_point (z : EuclideanSpace ℝ (Fin 0)) :
    frameSign ((Orientation.euclidean 0).toFun z) (chartFrame (𝓡 0) z z) = 1 := by
  rw [chartFrame_self]
  show frameSign (V := EuclideanSpace ℝ (Fin 0)) ((Orientation.euclidean 0).toFun z)
    (fun i => finBasis ℝ (EuclideanSpace ℝ (Fin 0)) i) = 1
  refine if_pos ⟨finBasis ℝ (EuclideanSpace ℝ (Fin 0)), rfl, ?_⟩
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  show (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation =
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 0))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
      (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation
  rw [← Basis.orientation_reindex, Basis.orientation_isEmpty, Basis.orientation_isEmpty]

/-- A closed function relative to a part is determined by its class. -/
theorem closed_eq_of_class_eq (P : PolarisedManifold 0) (t : Set P.N) {ht : IsOpen t}
    {η θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (0 + 1)) P.M (𝓡 0) P.incl t 0)}
    (h : P.dirichletClass ⟨t, ht⟩ 0 η = P.dirichletClass ⟨t, ht⟩ 0 θ) : η = θ := by
  have h0 := (Submodule.Quotient.eq _).1 h
  rw [Submodule.mem_comap] at h0
  exact sub_eq_zero.1 (Subtype.ext (Subtype.ext h0))

/-- On the mixed intervals the quadratic form pairs the constant `b` with the constant `a`. -/
theorem orderedSeamForm_mixed (G₁ : GaugeFixing free)
    (G₂ : GaugeFixing (interval univ)) :
    orderedSeamForm mixed G₁ G₂ (g := (0 : ℕ) - 1 - (0 : ℕ)) (h := 1 - (0 : ℕ))
        (0, residualB _ 0 ((interval univ).classB 0 oneB))
        (residualA _ 0 (free.classA 0 constantOne), 0) = 1 := by
  rw [orderedSeamForm]
  have hk : ∀ k : {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 - (((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))},
      k = ⟨0, by norm_num⟩ := fun k => Subtype.ext (show k.1 = 0 by have := k.2; omega)
  have hk' : ∀ k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))},
      k = ⟨0, by norm_num⟩ := fun k => Subtype.ext (show k.1 = 0 by have := k.2; omega)
  rw [finsum_eq_single _ (⟨0, by norm_num⟩ :
      {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 - (((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))})
      fun k h => absurd (hk k) h,
    finsum_eq_single _ (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))})
      fun k h => absurd (hk' k) h]
  have h₂ : G₂.repB 0 ((interval univ).classB 0 oneB) = oneB :=
    closed_eq_of_class_eq _ _ (G₂.classB_repB 0 _)
  have h₁ : G₁.repA 0 (free.classA 0 constantOne) = constantOne :=
    closed_eq_of_class_eq _ _ (G₁.classA_repA 0 _)
  have e₂ : (residualB (interval univ) 0 ((interval univ).classB 0 oneB)).2
      ⟨0, by norm_num⟩ = (interval univ).classB 0 oneB :=
    residualB_snd _ _ _
  have e₁ : (residualA free 0 (free.classA 0 constantOne)).1
      ⟨0, by norm_num⟩ = free.classA 0 constantOne :=
    residualA_fst _ _ _
  simp only [seamSign, e₁, e₂, h₁, h₂, zero_mul, pow_zero, one_mul]
  let _ : Fintype mixed.S :=
    @Fintype.ofFinite _ (inferInstanceAs (Finite (EuclideanSpace ℝ (Fin 0))))
  rw [integral_eq_sum_of_dim_zero]
  refine (Finset.sum_eq_single_of_mem (show mixed.S from (0 : EuclideanSpace ℝ (Fin 0)))
    (Finset.mem_univ _) fun z _ hz =>
      absurd (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) z 0) hz).trans ?_
  refine (congrArg₂ (· * ·) (frameSign_point 0) ?_).trans (one_mul (1 : ℝ))
  refine (WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
  simp only [Nat.factorial, WedgeAlgebra.altSum]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin (0 + 0))) (Finset.mem_univ _)
    fun σ _ hσ => absurd (Equiv.ext fun i => i.elim0) hσ]
  rw [Equiv.Perm.sign_one]
  show (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))⁻¹ • ((((1 : ℤˣ) : ℤ) : ℝ) * ((1 : ℝ) * (1 : ℝ))) = 1
  norm_num

/-- The other order has the opposite sign: a residual `a` and a residual `b` are odd. -/
theorem seamForm_mixed (G₁ : GaugeFixing free) (G₂ : GaugeFixing (interval univ)) :
    seamForm mixed G₁ G₂ ((0 : ℕ) - 1 - (0 : ℕ)) (1 - (0 : ℕ))
        (0, residualB _ 0 ((interval univ).classB 0 oneB))
        (residualA _ 0 (free.classA 0 constantOne), 0) = 1 ∧
      seamForm mixed G₁ G₂ (1 - (0 : ℕ)) ((0 : ℕ) - 1 - (0 : ℕ))
        (residualA _ 0 (free.classA 0 constantOne), 0)
        (0, residualB _ 0 ((interval univ).classB 0 oneB)) = -1 := by
  have h0 : orderedSeamForm mixed G₁ G₂ (g := 1 - (0 : ℕ)) (h := (0 : ℕ) - 1 - (0 : ℕ))
      (residualA _ 0 (free.classA 0 constantOne), 0)
      (0, residualB _ 0 ((interval univ).classB 0 oneB)) = 0 := by
    rw [orderedSeamForm]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    exact absurd k.2 (by omega)
  rw [seamForm, seamForm, orderedSeamForm_mixed, h0]
  norm_num [koszulSign]

/-- In general the form is the integral over the seam, with a sign, of closed forms of the given
classes.  The sign is `1` for segments and `-1` for surfaces, and a `b` of odd form degree moved
past an odd coefficient changes it. -/
theorem seamForm_classes :
    (seamSign 0 0 0 = 1 ∧ seamSign 1 0 0 = -1 ∧ seamSign 1 0 1 = -1 ∧
      seamSign 0 1 0 = -1 ∧ seamSign 0 1 1 = 1 ∧ seamSign 1 1 0 = 1) ∧
    ∀ {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁)
      (G₂ : GaugeFixing P₂) {p q : ℕ} (α : P₁.closedA p) (β : P₂.closedB q),
      seamForm G G₁ G₂ ((n : ℤ) - 1 - q) (1 - p) (0, residualB P₂ q (P₂.classB q β))
          (residualA P₁ p (P₁.classA p α), 0) =
        seamSign n q p * integral (𝓡 n) G.seamOrientation
          (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
            (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1)) := by
  refine ⟨by norm_num [seamSign], fun {n P₁ P₂ P} G G₁ G₂ {p q} α β => ?_⟩
  rw [G.seamForm_eq, G.seamBilin_apply, G.seamLinear_apply (q := q) (p := p) (by ring) (by ring),
    G.seamLinear_eq_zero (v := (residualA P₁ p (P₁.classA p α), 0))
      fun p' q' _ _ _ => by rw [map_zero, map_zero, LinearMap.zero_apply],
    mul_zero, add_zero, ← G.classSeamPairing_apply]
  exact congrArg₂ (fun y x => seamSign n q p * G.classSeamPairing p q y x)
    ((compB_apply _ _).symm.trans (compB_residualB_self P₂ q _))
    ((compA_apply _ _).symm.trans (compA_residualA_self P₁ p _))

section Cylinders

open CylinderGluing

/-- Two cylinders over `M`, with `𝔹` at both ends of the first and `𝔸` at both ends of the second,
are glued to one along `M`. -/
def cylinders {n : ℕ} [NeZero n] (M : BordismB.ClosedOrientedManifold n) :
    BoundaryGluing (bothB M) (bothA M) (glued M) where
  S := M.carrier
  seamOrientation := M.orientation
  seam₁ := Sum.inr
  seam₁_spec := ⟨ContMDiff.inr, .inr, Orientation.preserves_inr _ _, isClopen_range_inr,
    fun _ _ => notMem_empty _⟩
  seam₂ := Sum.inl
  seam₂_spec := ⟨ContMDiff.inl, .inl, by
    show M.orientation.Preserves (-((-M.orientation).sum M.orientation)) Sum.inl
    rw [Orientation.neg_sum, Orientation.neg_neg]
    exact Orientation.preserves_inl _ _, isClopen_range_inl, subset_univ _⟩
  seam := first M ∘ (BordismB.cylinder M).outEnd
  fold := Sum.elim (first M) (second M)
  isCutAlong := isCutAlong_of_isGluing (isGluing M)
  preserves_fold := (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨(isGluing M).preserves_left, (isGluing M).preserves_right⟩
  outer := freeEnds
  outer_spec := outer_spec M

/-- On glued cylinders the form of the seam is a signed integral over `M`. -/
theorem seamForm_cylinders {n : ℕ} [NeZero n] (M : BordismB.ClosedOrientedManifold n)
    (G₁ : GaugeFixing (bothB M)) (G₂ : GaugeFixing (bothA M)) {p q : ℕ}
    (α : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier p))
    (β : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    seamForm (cylinders M) G₁ G₂ _ _ (0, fieldB M β) (fieldA M α, 0) =
      seamSign n q p * integral (𝓡 n) M.orientation (wedgeForms β.1.1 α.1.1) :=
  sum_integral_cylinders M G₁ G₂ (seamSign n) _ α β

/-- **Example:** two annuli are glued along a circle of length one.  There the term is `-∫ b a`.  It
has the value one on `b = dx` and `a = 1`, whose coefficient is odd and moved past `dx`, and minus
one on `b = 1` and `a = dx`. -/
theorem seamForm_annuli (G₁ : GaugeFixing (bothB (torus 1))) (G₂ : GaugeFixing (bothA (torus 1))) :
    seamForm (cylinders (torus 1)) G₁ G₂ _ _ (0, fieldB _ (dx 0)) (fieldA _ unitForm, 0) = 1 ∧
      seamForm (cylinders (torus 1)) G₁ G₂ _ _ (0, fieldB _ unitForm) (fieldA _ (dx 0), 0) =
        -1 := by
  rw [seamForm_cylinders, seamForm_cylinders, integral_circle.1, integral_circle.2]
  norm_num [seamSign]

/-- **Example:** two cylinders are glued along a torus of area one.  There the term is `∫ b a`, and
the coefficient of `a = dy` is even. -/
theorem seamForm_torus (G₁ : GaugeFixing (bothB (torus 2))) (G₂ : GaugeFixing (bothA (torus 2))) :
    seamForm (cylinders (torus 2)) G₁ G₂ _ _ (0, fieldB _ (dx 0)) (fieldA _ (dx 1), 0) = 1 := by
  rw [seamForm_cylinders, integral_torus]
  norm_num [seamSign]

end Cylinders

/-- Three times the product of a coordinate of degree one and one of degree minus one.  They
anticommute, so the two orders have opposite signs. -/
def oddForm (g h : ℤ) (v : line g) (w : line h) : ℝ :=
  if g = 1 ∧ h = -1 then 3 * v * w else if g = -1 ∧ h = 1 then -(3 * v * w) else 0

/-- The differential of that product. -/
def oddDifferential (g k : ℤ) : line g →ₗ[ℝ] line k :=
  if g = 1 ∧ k = 0 then (3 : ℝ) • LinearMap.id
  else if g = -1 ∧ k = -2 then (-3 : ℝ) • LinearMap.id else 0

/-- The product is graded symmetrical. -/
theorem oddForm_symm (g h : ℤ) (v : line g) (w : line h) :
    oddForm g h v w = koszulSign ℝ g h * oddForm h g w v := by
  unfold oddForm
  by_cases h1 : g = 1 ∧ h = -1
  · obtain ⟨rfl, rfl⟩ := h1
    simp [koszulSign]
    ring
  by_cases h2 : g = -1 ∧ h = 1
  · obtain ⟨rfl, rfl⟩ := h2
    simp [koszulSign]
    ring
  · rw [if_neg h1, if_neg h2, if_neg fun hc => h2 hc.symm, if_neg fun hc => h1 hc.symm, mul_zero]

/-- **Example with odd coordinates:** the two components of the differential have opposite
signs. -/
theorem isFormDifferential_odd : IsFormDifferential linePairing oddForm oddDifferential := by
  refine ⟨fun g k hk => ?_, fun g h v w => ?_⟩
  · rw [oddDifferential, if_neg (by omega), if_neg (by omega)]
  · by_cases hgh : g + h = 0
    · obtain rfl : h = -g := by omega
      rw [linePairing, if_pos (by omega), oddDifferential, oddForm]
      by_cases h1 : g = 1
      · subst h1
        simp
      by_cases h2 : g = -1
      · subst h2
        simp
      rw [if_neg fun hc => h1 hc.1, if_neg fun hc => h2 hc.1, if_neg fun hc => h1 hc.1,
        if_neg fun hc => h2 hc.1]
      simp
    · rw [linePairing, if_neg (by omega), oddForm, if_neg (by omega), if_neg (by omega)]
      rfl

/-- A differential lowers the degree. -/
theorem not_isFormDifferential_of_degree {D : ∀ g k, line g →ₗ[ℝ] line k} (h : D 0 0 ≠ 0) :
    ¬ IsFormDifferential linePairing oddForm D := fun hD => h (hD.1 0 0 (by norm_num))

/-- **Example:** the form of the seam defines a differential on the residual fields of the pieces,
and it squares to zero. -/
theorem exists_seamDifferential {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) :
    ∃ D, IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D ∧
      ∀ g k l, (D k l).comp (D g k) = 0 :=
  (G.exists_unique_seamDifferential hb₁ hb₂ G₁ G₂).exists.imp fun _ hD =>
    ⟨hD, G.seamDifferential_comp_self G₁ G₂ hb₁ hb₂ hD⟩

section FormDifferential

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Q : ∀ g h, V g → V h → ℝ} {D : ∀ g k, V g →ₗ[ℝ] V k}

/-- A form that has a differential is bilinear. -/
theorem exists_bilinear_eq (hD : IsFormDifferential b Q D) :
    ∃ B : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ, ∀ g h v w, Q g h v w = B g h v w :=
  ⟨fun g h => (b (g - 1) h).comp (D g (g - 1)), fun g h v w => (hD.2 g h v w).symm⟩

/-- The differential of a graded symmetrical form is graded self-adjoint for the pairing, as a
Hamiltonian vector field is. -/
theorem pairing_differential_comm (hb : IsOddSymplectic b)
    (hQ : ∀ g h v w, Q g h v w = koszulSign ℝ g h * Q h g w v) (hD : IsFormDifferential b Q D)
    {g h : ℤ} (v : V g) (w : V h) :
    b (g - 1) h (D g (g - 1) v) w = koszulSign ℝ g h * b g (h - 1) v (D h (h - 1) w) := by
  rw [hD.2, hQ, hb.2.2.2.1 g, hD.2]

/-- In degree zero `b (D x, w)` is the derivative of the function `½ Q (x, x)` at `x` along `w`:
the differential is the Hamiltonian vector field of that function. -/
theorem hasDerivAt_half_form (hQ : ∀ v w, Q 0 0 v w = Q 0 0 w v) (hD : IsFormDifferential b Q D)
    (x w : V 0) :
    HasDerivAt (fun t : ℝ => 2⁻¹ * Q 0 0 (x + t • w) (x + t • w))
      (b (0 - 1) 0 (D 0 (0 - 1) x) w) 0 := by
  have h : (fun t : ℝ => 2⁻¹ * Q 0 0 (x + t • w) (x + t • w)) = fun t =>
      2⁻¹ * Q 0 0 x x + t * Q 0 0 x w + t ^ 2 * (2⁻¹ * Q 0 0 w w) := by
    funext t
    have h1 := hQ w x
    simp only [← hD.2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at h1 ⊢
    rw [h1]
    ring
  rw [h, hD.2]
  exact ((((hasDerivAt_id (0 : ℝ)).mul_const (Q 0 0 x w)).const_add (2⁻¹ * Q 0 0 x x)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (2⁻¹ * Q 0 0 w w))).congr_deriv (by simp)

/-- The quadratic function `½ Q (x, x)` in the list form of formal functions: its polarisation on
two vectors. -/
def formFunction (Q : ∀ g h, V g → V h → ℝ) (B : GradedSpace.{0}) :
    List ((GradedSpace.ofDegrees V).prod B).Point → ℂ
  | [⟨Sum.inl g, v⟩, ⟨Sum.inl h, w⟩] => Q g.down h.down v w
  | _ => 0

/-- One degree of the odd bracket of that function with itself. -/
theorem pairBracket_formFunction (hb : IsOddSymplectic b)
    (hQ : ∀ g h v w, Q g h v w = koszulSign ℝ g h * Q h g w v) (hD : IsFormDifferential b Q D)
    (B : GradedSpace.{0}) (k : ℤ) {g h : ℤ} (v : V g) (w : V h) :
    pairBracket b (formFunction Q B) k (leftPoint B v) (leftPoint B w) =
      ((if k = g - 1 then koszulSign ℝ g g * Q (g - 1) h (D g (g - 1) v) w else 0) +
        (if k = h - 1 then koszulSign ℝ h h * Q (h - 1) g (D h (h - 1) w) v else 0) : ℝ) := by
  have := hb.1 k
  have key : ∀ {g h : ℤ} (v : V g) (w : V h),
      ∑ i, Q (-1 - k) g (dualVector b k ((Basis.ofVectorSpace ℝ (V k)).coord i)) v *
        Q k h (Basis.ofVectorSpace ℝ (V k) i) w =
      if k = g - 1 then koszulSign ℝ g g * Q (g - 1) h (D g (g - 1) v) w else 0 := by
    intro g h v w
    by_cases hk : k = g - 1
    · subst hk
      rw [if_pos rfl]
      have h1 : koszulSign ℝ (-1 - (g - 1)) g = koszulSign ℝ g g := by
        rw [koszulSign, koszulSign, show (-1 - (g - 1)) * g = -(g * g) by ring,
          Int.negOnePow_neg]
      conv_rhs => rw [← hb.sum_pairing_smul (Basis.ofVectorSpace ℝ (V (g - 1))) (D g (g - 1) v)]
      rw [← hD.2, map_sum, map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQ, h1, ← hD.2, ← hD.2, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hQ, ← hD.2 g, hb.2.2.1 (g - 1) _ (by omega)]
      simp
  rw [pairBracket, finsum_eq_sum_of_fintype, ← key v w, ← key w v, ← Finset.sum_add_distrib]
  push_cast
  rfl

/-- **The square of the differential and the classical master equation:** the odd bracket of
`½ Q (x, x)` with itself is twice `b (D² ·, ·)` up to sign. -/
theorem bracket_formFunction (hb : IsOddSymplectic b)
    (hQ : ∀ g h v w, Q g h v w = koszulSign ℝ g h * Q h g w v) (hD : IsFormDifferential b Q D)
    (B : GradedSpace.{0}) {g h : ℤ} (v : V g) (w : V h) :
    ∑ᶠ k, pairBracket b (formFunction Q B) k (leftPoint B v) (leftPoint B w) =
      (2 * koszulSign ℝ g g *
        b (g - 1 - 1) h (D (g - 1) (g - 1 - 1) (D g (g - 1) v)) w : ℝ) := by
  have hs : ∀ (j : ℤ) (a : ℝ), ∑ᶠ k : ℤ, (if k = j then a else 0) = a := fun j a =>
    (finsum_eq_single _ j fun k hk => if_neg hk).trans (if_pos rfl)
  have hf : ∀ (j : ℤ) (a : ℝ), (Function.support fun k : ℤ => if k = j then a else 0).Finite :=
    fun j a => (Set.finite_singleton j).subset fun k hk => by
      by_contra h
      exact hk (if_neg h)
  have h0 : koszulSign ℝ h h * Q (h - 1) g (D h (h - 1) w) v =
      koszulSign ℝ g g * Q (g - 1) h (D g (g - 1) v) w := by
    by_cases hgh : g + h = 1
    · obtain rfl : h = 1 - g := by omega
      have e1 : koszulSign ℝ (1 - g - 1) g = koszulSign ℝ g g := by
        rw [koszulSign, koszulSign, show (1 - g - 1) * g = -(g * g) by ring, Int.negOnePow_neg]
      have e2 : koszulSign ℝ (1 - g) (g - 1) = koszulSign ℝ (1 - g) (1 - g) := by
        rw [koszulSign, koszulSign, show (1 - g) * (g - 1) = -((1 - g) * (1 - g)) by ring,
          Int.negOnePow_neg]
      rw [hQ (1 - g - 1), ← hD.2 g, hb.2.2.2.1, hD.2, hQ (1 - g), e1, e2]
      linear_combination (koszulSign ℝ g g * Q (g - 1) (1 - g) (D g (g - 1) v) w) *
        koszulSign_mul_self (R := ℝ) (1 - g) (1 - g)
    · rw [← hD.2, ← hD.2, hb.2.2.1 _ g (by omega), hb.2.2.1 _ h (by omega)]
      simp
  rw [finsum_congr fun k => pairBracket_formFunction hb hQ hD B k v w]
  refine ((Complex.ofRealHom : ℝ →+ ℂ).map_finsum
    (((hf _ _).union (hf _ _)).subset (Function.support_add _ _))).symm.trans
    (congrArg _ ?_)
  rw [finsum_add_distrib (hf _ _) (hf _ _), hs, hs, h0, ← hD.2]
  ring

/-- **The differential squares to zero exactly when `½ Q (x, x)` solves the classical master
equation**, its odd bracket with itself being zero. -/
theorem comp_eq_zero_iff_master (hb : IsOddSymplectic b)
    (hQ : ∀ g h v w, Q g h v w = koszulSign ℝ g h * Q h g w v) (hD : IsFormDifferential b Q D)
    (B : GradedSpace.{0}) :
    (∀ g v, D (g - 1) (g - 1 - 1) (D g (g - 1) v) = 0) ↔
      ∀ (g h : ℤ) (v : V g) (w : V h),
        ∑ᶠ k, pairBracket b (formFunction Q B) k (leftPoint B v) (leftPoint B w) = 0 := by
  refine ⟨fun h g j v w => ?_, fun h g v => hb.2.2.2.2 _ _ fun j w => ?_⟩
  · rw [bracket_formFunction hb hQ hD, h]
    simp
  · have h1 := h g j v w
    rw [bracket_formFunction hb hQ hD, Complex.ofReal_eq_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero fun h0 => ?_)
    simpa [h0] using koszulSign_mul_self (R := ℝ) g g

end FormDifferential

/-- The form of the seam is graded symmetrical. -/
theorem seamForm_symm {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) (g h : ℤ) (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    seamForm G G₁ G₂ g h v w = koszulSign ℝ g h * seamForm G G₁ G₂ h g w v := by
  have hk := koszulSign_mul_self (R := ℝ) g h
  rw [seamForm, seamForm, koszulSign_comm h g]
  linear_combination -(orderedSeamForm G G₁ G₂ v w) * hk

/-- In every dimension and form degree the form of the seam is the residual quadratic part of the
state that the seam pairing makes from the states of the pieces. -/
theorem seamForm_eq_gluedState {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ)
    (e : GradedBasis (PairResidual P₁ P₂)) {g h : ℤ} (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    Ψ e [leftPoint _ v, leftPoint _ w] =
      Ψ e [] * (Complex.I / ħ * (seamForm G G₁ G₂ g h v w : ℂ)) := by
  obtain ⟨c, hc⟩ := G.exists_gluedState_eq_exp G₁ G₂ hħ hΨ
  have h0 := (G.isQuadratic_gluedExponent G₁ G₂ hħ).2.2
  rw [hc, ← G.gluedExponent_residual G₁ G₂ hħ v w]
  simp [exp, pow, mul, one, splits, Finset.sum_range_succ, GradedSpace.listDegree, h0]

/-- A polarised manifold is the gluing of the empty one to itself along nothing. -/
def emptyGluing {n : ℕ} (P : PolarisedManifold n) : BoundaryGluing (emptyPiece n) P P where
  S := (emptyPiece n).N
  topS := (emptyPiece n).topN
  chartedS := (emptyPiece n).chartedN
  smoothS := (emptyPiece n).smoothN
  t2S := (emptyPiece n).t2N
  compactS := (emptyPiece n).compactN
  seamOrientation := noPoints n
  seam₁ := fun s => (s : Empty).elim
  seam₁_spec := ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _
      (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim,
    (eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim : range _ = ∅) ▸ isClopen_empty,
    fun _ hx => (hx.choose : Empty).elim⟩
  seam₂ := fun s => (s : Empty).elim
  seam₂_spec := ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _
      (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim,
    (eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim : range _ = ∅) ▸ isClopen_empty,
    fun _ hx => (hx.choose : Empty).elim⟩
  seam := fun s => (s : Empty).elim
  fold := Sum.elim (fun x => (x : Empty).elim) id
  isCutAlong := isCutAlong_emptyPiece P
  preserves_fold := (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨fun x => (x : Empty).elim, fun x => Orientation.preservesAt_id _ x⟩
  outer := Sum.inr
  outer_spec := ⟨ContMDiff.inr, Sum.inr_injective, by
      ext (x | x)
      · exact (x : Empty).elim
      · exact ⟨fun _ => Or.inr ⟨x, fun h => (h.choose : Empty).elim, rfl⟩, fun _ => ⟨x, rfl⟩⟩,
    fun _ => rfl, by
      ext x
      exact ⟨fun h => Or.inr ⟨x, h, rfl⟩, fun h =>
        h.elim (fun h' => absurd h'.choose_spec.2 Sum.inl_ne_inr)
          fun h' => Sum.inr.inj h'.choose_spec.2 ▸ h'.choose_spec.1⟩⟩

/-- When one piece is empty the inclusion of the residual fields of the other is a compatible
identification, whatever their pairing. -/
theorem isCompatibleIdentification_emptyGluing {n : ℕ} (P : PolarisedManifold n)
    (b₂ : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ) :
    IsCompatibleIdentification (emptyGluing P) 0 b₂ b₂
      fun g => LinearMap.inr ℝ (ResidualFields (emptyPiece n) g) (ResidualFields P g) := by
  refine ⟨fun g h v w => ?_, fun g v h => ⟨rfl, h⟩, fun g v h => ⟨rfl, h⟩,
    fun p α α₁ _ => ⟨?_, fun _ => ⟨α, α, ?_, ?_, ?_, rfl⟩⟩,
    fun q β β₂ hβ => ⟨?_, fun h0 => ⟨0, 0, ?_, ?_, ?_, ?_⟩⟩⟩
  · simp [pairForm]
  · refine Eq.trans ?_ (map_zero ((emptyPiece n).classA p)).symm |>.trans ?_
    · rfl
    · exact congrArg _ (Subtype.ext (Subtype.ext (funext fun x => (x : Empty).elim)))
  · exact funext fun x => (x : Empty).elim
  · exact (Manifold.pullback_id α.1.1).symm
  · exact residualA_fst p _ _
  · refine (residualB_snd q _ _).trans (congrArg _ (Subtype.ext (Subtype.ext ?_)))
    exact (hβ.trans (Manifold.pullback_id β.1.1)).symm
  · exact Manifold.pullback_zero ..
  · exact funext fun x => (x : Empty).elim
  · exact (map_zero _).symm
  · rw [map_zero]
    refine (congrArg _ ?_).trans (map_zero (P.classB q)) |>.symm
    exact Subtype.ext (Subtype.ext ((hβ.trans (Manifold.pullback_id β.1.1)).symm.trans h0))

section ReducedSpace

open FurtherNotions.BVBFV FurtherNotions.ReducedSpace

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

/-- **The reduced space `H̃` and the maps `h₁`, `h₂`:** sections and complements can be chosen on
the seam and classes extended to `M`; whatever is taken, extension is an isomorphism of the reduced
space with the residual fields of `M`, and its inverse is a compatible identification. -/
theorem exists_inverse_of_extension : Nonempty (Choices G) ∧ Nonempty (Extensions G) ∧
    ∀ (C : Choices G) (E : Extensions G),
      (∀ g (x : ResidualFields P g), ∃! v, C.IsReduced v ∧ E.glue g v = x) ∧
      ∃ Φ, (∀ g x, C.IsReduced (Φ g x) ∧ E.glue g (Φ g x) = x) ∧ IsCompatibleIdentification G
        (residualPairing P₁) (residualPairing P₂) (residualPairing P) Φ :=
  ⟨inferInstance, inferInstance, fun C E => ⟨fun _ => existsUnique_glue_eq C E,
    (exists_inverse C E).imp fun _ h => ⟨h, isCompatibleIdentification_of_glue C E
      (isResidualPairing_residualPairing P₁) (isResidualPairing_residualPairing P₂)
      (isResidualPairing_residualPairing P) h⟩⟩⟩

/-- **Conversely** every compatible identification is such an inverse up to vectors that are exact
for the differential of the seam, and it is one if its values lie in the reduced space. -/
theorem exists_inverse_sub_exact (C : Choices G) {G₁ : GaugeFixing P₁} {G₂ : GaugeFixing P₂}
    {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
    (hD : IsFormDifferential (pairForm (residualPairing P₁) (residualPairing P₂))
      (seamForm G G₁ G₂) D)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G (residualPairing P₁) (residualPairing P₂)
      (residualPairing P) Φ) :
    ∃ (E : Extensions G) (Ψ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g),
      (∀ g x, C.IsReduced (Ψ g x) ∧ E.glue g (Ψ g x) = x) ∧
      (∀ g x, Φ g x - Ψ g x ∈ LinearMap.range (D (g + 1) g)) ∧
      ((∀ g x, C.IsReduced (Φ g x)) → Φ = Ψ) := by
  have h₁ := isResidualPairing_residualPairing P₁
  have h₂ := isResidualPairing_residualPairing P₂
  have h := isResidualPairing_residualPairing P
  obtain ⟨E, hE⟩ := exists_extensions h₁ h₂ h hΦ
  obtain ⟨Ψ, hΨ⟩ := exists_inverse C E
  exact ⟨E, Ψ, hΨ, fun g x => sub_mem_range_differential E h₁ h₂ h hD hΦ
    (isCompatibleIdentification_of_glue C E h₁ h₂ h hΨ) ((hE g x).trans (hΨ g x).2.symm),
    fun hC => funext fun g => LinearMap.ext fun x =>
      eq_of_glue_eq C E (hC g x) (hΨ g x).1 ((hE g x).trans (hΨ g x).2.symm)⟩

/-- **The compatible identifications are exactly the right inverses of `(h₁, h₂)`**, taken on all
pairs of classes that extend to `M`: for some extensions, a class on `M` is an extension of its `a₁`
plus its `a₂` extended by zero, and one of its `b₂` plus its `b₁` extended by zero. -/
theorem isCompatibleIdentification_iff_rightInverse
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} :
    IsCompatibleIdentification G (residualPairing P₁) (residualPairing P₂) (residualPairing P) Φ ↔
      ∃ (E : Extensions G) (a₂ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
        (b₁ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q),
        Φ = ofMaps G a₂ b₁ ∧ ∀ g x, E.glue g (Φ g x) = x :=
  isCompatibleIdentification_iff_exists_extensions (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P)

/-- **The fibration `V₁ × V₂ → V_M` of the gluing formula:** a compatible identification is the
section of exactly one linear projection for which the pairing of the pieces is that of `M` on the
projections plus that of the fibre. -/
theorem existsUnique_fibration {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G (residualPairing P₁) (residualPairing P₂)
      (residualPairing P) Φ) :
    ∃! π : ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ResidualFields P g, (∀ g x, π g (Φ g x) = x) ∧
      ∀ g h v w, pairForm (residualPairing P₁) (residualPairing P₂) g h v w =
        residualPairing P g h (π g v) (π h w) +
          pairForm (residualPairing P₁) (residualPairing P₂) g h (v - Φ g (π g v))
            (w - Φ h (π h w)) :=
  existsUnique_symplecticProjection (isOddSymplectic_pairForm
    (isResidualPairing_residualPairing P₁).isOddSymplectic
    (isResidualPairing_residualPairing P₂).isOddSymplectic)
    (isResidualPairing_residualPairing P).isOddSymplectic hΦ.1

/-- **All compatible identifications:** `a₁` and `b₂` are the restrictions to the pieces, and the
other two components are any maps for which the pairings on the pieces add up to that on `M`. -/
theorem isCompatibleIdentification_iff_exists_maps
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} :
    IsCompatibleIdentification G (residualPairing P₁) (residualPairing P₂) (residualPairing P) Φ ↔
      ∃ (a₂ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
        (b₁ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q),
        (∀ p q x y, classPairing P₁ p q (b₁ q y) (restrictA G p x) +
          classPairing P₂ p q (restrictB G q y) (a₂ p x) = classPairing P p q y x) ∧
        Φ = ofMaps G a₂ b₁ := by
  have h₁ := isResidualPairing_residualPairing P₁
  have h₂ := isResidualPairing_residualPairing P₂
  have h := isResidualPairing_residualPairing P
  refine ⟨exists_eq_ofMaps h₁ h₂ h, ?_⟩
  rintro ⟨τ, σ, hτσ, rfl⟩
  exact isCompatibleIdentification_of_maps G (fun _ => restrictA_class G)
    (fun _ => restrictB_class G) hτσ h₁ h₂ h
    (fun p x => Prod.ext (residualMap_residualA _ σ p x) (residualMap_residualA τ _ p x))
    fun q y => Prod.ext (residualMap_residualB _ σ q y) (residualMap_residualB τ _ q y)

/-- The form of the seam is the signed Poincaré pairing of the restrictions to the seam. -/
theorem seamForm_eq_poincare (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {p q : ℕ}
    (x : P₁.cohomologyA p) (y : P₂.cohomologyB q) :
    seamForm G G₁ G₂ ((n : ℤ) - 1 - q) (1 - p) (0, residualB P₂ q y) (residualA P₁ p x, 0) =
      seamSign n q p * poincare G q p (seamB G q y) (seamA G p x) := by
  obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
  obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
  rw [poincare_seam]
  exact seamForm_classes.2 G G₁ G₂ α β

/-- The Poincaré pairing of the seam has the degree of its dimension. -/
theorem poincare_eq_zero {p q : ℕ} (h : q + p ≠ n) : poincare G q p = 0 := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  obtain ⟨β, rfl⟩ := seamClass_surjective G q y
  obtain ⟨α, rfl⟩ := seamClass_surjective G p x
  rw [poincare_class, integral, dif_neg (by rw [finrank_euclideanSpace_fin]; exact h)]
  rfl

/-- A class of `L₁^×` orthogonal to `L₂^×` is zero. -/
theorem eq_zero_of_crossA (C : Choices G) {p q : ℕ} (h : q + p = n)
    {c : deRhamCohomology (𝓡 n) G.S p} (hc : c ∈ C.crossA p)
    (h0 : ∀ d ∈ C.crossB q, poincare G q p d c = 0) : c = 0 := by
  refine (Submodule.mem_bot ℝ).1 ((C.crossA_inf p).le ⟨hc, ?_⟩)
  show c ∈ orthogonalA G p
  simp only [orthogonalA, Submodule.mem_iInf, LinearMap.mem_ker]
  intro q' y
  by_cases hq : q' + p = n
  · obtain rfl : q' = q := by omega
    obtain ⟨d, hd, u, hu, e⟩ := Submodule.mem_sup.1 ((C.crossB_sup q').ge ⟨y, rfl⟩)
    obtain ⟨x, rfl⟩ := (C.crossA_sup p).le (Submodule.mem_sup_left hc)
    have hu' := hu.2
    simp only [SetLike.mem_coe, orthogonalB, Submodule.mem_iInf, LinearMap.mem_ker] at hu'
    rw [← e, map_add, LinearMap.add_apply, h0 d hd, zero_add]
    exact hu' p x
  · rw [poincare_eq_zero hq]
    rfl

/-- A class of `L₂^×` orthogonal to `L₁^×` is zero. -/
theorem eq_zero_of_crossB (C : Choices G) {p q : ℕ} (h : q + p = n)
    {d : deRhamCohomology (𝓡 n) G.S q} (hd : d ∈ C.crossB q)
    (h0 : ∀ c ∈ C.crossA p, poincare G q p d c = 0) : d = 0 := by
  refine (Submodule.mem_bot ℝ).1 ((C.crossB_inf q).le ⟨hd, ?_⟩)
  show d ∈ orthogonalB G q
  simp only [orthogonalB, Submodule.mem_iInf, LinearMap.mem_ker]
  intro p' x
  by_cases hp : q + p' = n
  · obtain rfl : p' = p := by omega
    obtain ⟨c, hc, u, hu, e⟩ := Submodule.mem_sup.1 ((C.crossA_sup p').ge ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (C.crossB_sup q).le (Submodule.mem_sup_left hd)
    have hu' := hu.2
    simp only [SetLike.mem_coe, orthogonalA, Submodule.mem_iInf, LinearMap.mem_ker] at hu'
    rw [← e, LinearMap.flip_apply, map_add, h0 c hc, zero_add]
    exact hu' q y
  · rw [LinearMap.flip_apply, poincare_eq_zero hp]
    rfl

/-- The matrix `Λ` of the form of the seam, in bases of the complements `L₁^×` and `L₂^×` of the
classes on the seam that come from `M`. -/
def seamMatrix (C : Choices G) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {p q : ℕ}
    {ι κ : Type*} (χ₁ : Basis ι ℝ (C.crossA p)) (χ₂ : Basis κ ℝ (C.crossB q)) : Matrix κ ι ℝ :=
  .of fun j i => seamForm G G₁ G₂ _ _ (0, residualB P₂ q (C.sectionB q (χ₂ j)))
    (residualA P₁ p (C.sectionA p (χ₁ i)), 0)

/-- **The matrix `Λ` is invertible.** -/
theorem exists_inverse_seamMatrix (C : Choices G) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    {p q : ℕ} (h : q + p = n) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (χ₁ : Basis ι ℝ (C.crossA p)) (χ₂ : Basis κ ℝ (C.crossB q)) :
    ∃ V : Matrix ι κ ℝ,
      V * seamMatrix C G₁ G₂ χ₁ χ₂ = 1 ∧ seamMatrix C G₁ G₂ χ₁ χ₂ * V = 1 := by
  have := Module.Finite.of_basis χ₁
  have := Module.Finite.of_basis χ₂
  let B : C.crossB q →ₗ[ℝ] C.crossA p →ₗ[ℝ] ℝ :=
    seamSign n q p • (poincare G q p).domRestrict₁₂ (C.crossB q) (C.crossA p)
  have hs : seamSign n q p ≠ 0 := by simp [seamSign]
  have hB : B.IsPerfPair := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun d hd => ?_)
      ((injective_iff_map_eq_zero _).2 fun c hc => ?_)
    · exact Subtype.ext (eq_zero_of_crossB C h d.2 fun c hc =>
        (mul_eq_zero.1 (LinearMap.congr_fun hd ⟨c, hc⟩)).resolve_left hs)
    · exact Subtype.ext (eq_zero_of_crossA C h c.2 fun d hd =>
        (mul_eq_zero.1 (LinearMap.congr_fun hc ⟨d, hd⟩)).resolve_left hs)
  have e : seamMatrix C G₁ G₂ χ₁ χ₂ =
      (LinearMap.toMatrix χ₂ χ₁.dualBasis B.toPerfPair).transpose := by
    ext j i
    obtain ⟨x, hx⟩ := (C.crossA_sup p).le (Submodule.mem_sup_left (χ₁ i).2)
    obtain ⟨y, hy⟩ := (C.crossB_sup q).le (Submodule.mem_sup_left (χ₂ j).2)
    rw [seamMatrix, Matrix.of_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      seamForm_eq_poincare, ← hx, ← hy, C.seamA_sectionA, C.seamB_sectionB, hx, hy]
    exact (Basis.dualBasis_repr χ₁ (B (χ₂ j)) i).symm
  rw [e]
  refine ⟨(LinearMap.toMatrix χ₁.dualBasis χ₂ B.toPerfPair.symm).transpose, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id,
      Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id,
      Matrix.transpose_one]

end ReducedSpace

section Circle

open IntervalEdge FurtherNotions.BVBFV FurtherNotions.BVBFV.CircleGluing

/-- **Example:** the circle is glued from two intervals, with `𝔹` at both ends of the first and `𝔸`
at both ends of the second.  Both carry residual fields, and together these are the residual fields
of the circle. -/
theorem exists_isCompatibleIdentification_circle :
    ∃ Φ, IsCompatibleIdentification gluing (residualPairing (interval ∅))
      (residualPairing (interval univ)) (residualPairing circle) Φ ∧ ∀ g, Bijective (Φ g) := by
  have h₁ := isResidualPairing_residualPairing (interval ∅)
  have h₂ := isResidualPairing_residualPairing (interval univ)
  have h := isResidualPairing_residualPairing circle
  obtain ⟨Φ, hΦ⟩ := gluing.exists_compatibleIdentification h₁ h₂ h
  exact ⟨Φ, hΦ, bijective_identification_circle h₁ h₂ h hΦ⟩

/-- The constants `a` on the circle come from the first interval, the constants `b` from the
second. -/
theorem isCompatibleIdentification_circle_one
    {Φ : ∀ g, ResidualFields circle g →ₗ[ℝ] PairResidual (interval ∅) (interval univ) g}
    (hΦ : IsCompatibleIdentification gluing (residualPairing (interval ∅))
      (residualPairing (interval univ)) (residualPairing circle) Φ) :
    Φ _ (residualA circle 0 (circle.classA 0 (CircleGluing.one _))) =
      (residualA (interval ∅) 0 oneClass, 0) ∧
    Φ _ (residualB circle 0 (circle.classB 0 (CircleGluing.one _))) =
      (0, residualB (interval univ) 0 oneClassB) :=
  have h := identification_circle (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _) hΦ
  ⟨h.1, h.2.1⟩

/-- The one-forms `a` on the circle come from the second interval, the one-forms `b` from the first,
and they keep their integral. -/
theorem isCompatibleIdentification_circle_period
    {Φ : ∀ g, ResidualFields circle g →ₗ[ℝ] PairResidual (interval ∅) (interval univ) g}
    (hΦ : IsCompatibleIdentification gluing (residualPairing (interval ∅))
      (residualPairing (interval univ)) (residualPairing circle) Φ) :
    (∀ α : circle.closedA 1, Φ _ (residualA circle 1 (circle.classA 1 α)) =
      (0, residualA (interval univ) 1 (period α.1.1 • dtClass))) ∧
    ∀ β : circle.closedB 1, Φ _ (residualB circle 1 (circle.classB 1 β)) =
      (residualB (interval ∅) 1 (period β.1.1 • dtClassB), 0) :=
  have h := identification_circle (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _) hΦ
  h.2.2

/-- The two points where the intervals meet have opposite signs in the form of the seam: it is
zero. -/
theorem seamForm_circle (G₁ : GaugeFixing (interval ∅)) (G₂ : GaugeFixing (interval univ)) (g h : ℤ)
    (v : PairResidual (interval ∅) (interval univ) g)
    (w : PairResidual (interval ∅) (interval univ) h) : seamForm gluing G₁ G₂ g h v w = 0 :=
  FurtherNotions.BVBFV.CircleGluing.seamForm_circle G₁ G₂ g h v w

end Circle

end BVBFV.BoundaryGluingSanity

end
