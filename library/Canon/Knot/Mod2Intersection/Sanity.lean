/-
Tests for `Canon.Knot.Mod2Intersection`: the mod 2 intersection number of an isotopy and a knot.
-/
import Canon.Knot.Mod2Intersection
import Canon.Manifold.Intersection
import Canon.Lemmas.Knot.AnnulusIsotopies

/-!
# Tests of the mod 2 intersection number

* A map with a mod 2 intersection number is an isotopy from its first to its last curve, and
  the knot is disjoint from these two curves
  (`isKnotIsotopy_of_isMod2IntersectionNumber`).
* An isotopy that is itself transversal to the knot counts its own points
  (`isMod2IntersectionNumber_of_transverse`); the transversality asked is that of
  `Manifold.Transverse` (`isMod2IntersectionNumber_of_transverse_maps`).
* The source's case: in a manifold of dimension three the transversality asked is the classical
  one, three linearly independent vectors (`transverse_clause_iff_linearIndependent`), and an
  isotopy that crosses the knot in this way counts its own points
  (`isMod2IntersectionNumber_of_linearIndependent`).
* An isotopy that misses the knot has the number `0`
  (`isMod2IntersectionNumber_zero_of_disjoint`), for instance the isotopy that does not move a
  knot disjoint from `K`.
* The value `1`: the round circle pushed into the plane circle until the two form the Hopf link
  is an isotopy between knots disjoint from the plane circle, and it crosses the plane circle
  once (`isKnotIsotopy_hopfPush`, `isMod2IntersectionNumber_hopfPush`).
* The knot has to be disjoint from the two knots that the isotopy joins: if one point of the
  first or of the last curve lies on the knot there is no mod 2 intersection number
  (`not_isMod2IntersectionNumber_of_mem_one`, `not_isMod2IntersectionNumber_of_mem_two`).  The
  pushed circle run from the time at which it touches the plane circle crosses the plane circle
  once, transversally, and has none (`not_isMod2IntersectionNumber_hopfPushLate`).
* The map has to be an isotopy: a constant map of the annulus, or a map that jumps, has no mod 2
  intersection number (`not_isMod2IntersectionNumber_const_point`,
  `not_isMod2IntersectionNumber_jump`).
* In a manifold of dimension at least four a transversal map of the annulus misses a knot, and
  `0` is the only mod 2 intersection number (`eq_zero_of_three_lt_finrank`).
* The homotopy is used: in dimension four the pushed circle meets the plane circle without
  being transversal to it, and a homotopy relative to the boundary lifts it off
  (`isMod2IntersectionNumber_hopfPushLift`).
* The homotopy does not move the two boundary circles: in the plane, where a circle separates,
  every map homotopic relative to the boundary to the circles growing across the unit circle
  crosses the unit circle along a whole curve, and there is no mod 2 intersection number
  (`not_isMod2IntersectionNumber_originGrow`).
-/

noncomputable section

namespace Knot

namespace Mod2IntersectionSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The isotopy and the two knots that it joins -/

/-- **The two knots are the first and the last curve.**  A map `F` with a mod 2 intersection
number with `K` is an isotopy from the image of its curve at the time `1` to the image of its
curve at the time `2`, and the knot `K` is disjoint from both. -/
theorem isKnotIsotopy_of_isMod2IntersectionNumber {F : ℝ → ℝ → M} {K : Link I M 1} {n : ZMod 2}
    (h : IsMod2IntersectionNumber I F K n) :
    IsKnotIsotopy I (range fun x => F x 1) (range fun x => F x 2) F ∧
      Disjoint (range (K 0)) (range (fun x => F x 1) ∪ range fun x => F x 2) := by
  obtain ⟨⟨K₁, K₂, hiso, hdisj⟩, -⟩ := h
  obtain ⟨h1, h2⟩ : range (fun x => F x 1) = K₁ ∧ range (fun x => F x 2) = K₂ := hiso.2.2
  subst h1 h2
  exact ⟨hiso, hdisj⟩

/-! ### A transversal isotopy counts its own points -/

/-- **A transversal isotopy counts its own points.**  Let `F` be an isotopy between two knots
`K₁` and `K₂` that are disjoint from the knot `K`.  If `F` itself is transversal to `K`, and `S`
is the finite set of the points of the annulus that `F` sends into `K`, then the number of
elements of `S` modulo 2 is a mod 2 intersection number of `F` and `K`: the homotopy that does
not move is allowed. -/
theorem isMod2IntersectionNumber_of_transverse {K₁ K₂ : Set M} {F : ℝ → ℝ → M}
    {K : Link I M 1} {S : Finset (ℝ × ℝ)} (hiso : IsKnotIsotopy I K₁ K₂ F)
    (hdisj : Disjoint (range (K 0)) (K₁ ∪ K₂))
    (htr : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, F x t = K 0 θ → ∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
      (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
        (univ ×ˢ Icc 1 2) (x, t) a) + (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = v)
    (hS : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      F p.1 p.2 ∈ range (K 0)) :
    IsMod2IntersectionNumber I F K (S.card : ZMod 2) := by
  have hF := contMDiffOn_self_of_contMDiffOn_prod hiso.1
  have hper : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, F (x + 2 * Real.pi) t = F x t := fun x t ht => by
    obtain ⟨L, hL⟩ := hiso.2.1 t ht
    have h := L.periodic 0 x
    rw [hL] at h
    exact h
  refine ⟨⟨K₁, K₂, hiso, hdisj⟩, F, fun _ => F, S, hper, fun _ _ x t ht => hper x t ht, hF, ?_,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, htr, hS, rfl⟩
  have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => q.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Icc (1 : ℝ) 2) := continuous_snd.continuousOn
  exact hF.continuousOn.comp h1 fun q hq => hq.2

/-- An isotopy that misses the knot `K` at every time has the mod 2 intersection number `0`
with `K`. -/
theorem isMod2IntersectionNumber_zero_of_disjoint {K₁ K₂ : Set M} {F : ℝ → ℝ → M}
    {K : Link I M 1} (hiso : IsKnotIsotopy I K₁ K₂ F)
    (hmiss : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, F x t ∉ range (K 0)) :
    IsMod2IntersectionNumber I F K 0 := by
  have hdisj : Disjoint (range (K 0)) (K₁ ∪ K₂) := by
    rw [← hiso.2.2.1, ← hiso.2.2.2]
    exact disjoint_range_union_range fun x t ht => by
      rcases ht with rfl | rfl
      · exact hmiss x 1 ⟨le_rfl, by norm_num⟩
      · exact hmiss x 2 ⟨by norm_num, le_rfl⟩
  have h := isMod2IntersectionNumber_of_transverse (S := ∅) hiso hdisj
    (fun x t ht θ h => absurd ⟨θ, h.symm⟩ (hmiss x t ht))
    (fun p => by
      simp only [Finset.notMem_empty, false_iff, not_and]
      exact fun _ ht => hmiss p.1 p.2 ht)
  simpa using h

/-- The isotopy that does not move a knot `L` disjoint from `K` has the mod 2 intersection
number `0` with `K`. -/
theorem isMod2IntersectionNumber_const {L K : Link I M 1}
    (hdisj : Disjoint L.carrier K.carrier) :
    IsMod2IntersectionNumber I (fun x _ => L 0 x) K 0 := by
  refine isMod2IntersectionNumber_zero_of_disjoint (isKnotIsotopy_const_range L) ?_
  intro x t _ hmem
  rw [← Link.carrier_eq_range] at hmem
  exact Set.disjoint_left.1 hdisj (Link.apply_mem_carrier L 0 x) hmem

/-! ### Transversality -/

/-- The transversality asked of the map of the annulus is that of `Manifold.Transverse`: a
differentiable map of the plane that is transverse to the knot, as a pair of maps into `M`,
satisfies the condition of the definition at every point of the strip. -/
theorem transverse_clause_of_transverse [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {F : ℝ → ℝ → M} {K : Link I M 1}
    (hF : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I fun p : ℝ × ℝ => F p.1 p.2)
    (h : Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) I (fun p : ℝ × ℝ => F p.1 p.2) (K 0)) :
    ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, F x t = K 0 θ → ∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
      (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
        (univ ×ˢ Icc 1 2) (x, t) a) + (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = v := by
  intro x t ht θ hθ v
  obtain ⟨⟨a, c⟩, hac⟩ := h (x, t) θ hθ v
  refine ⟨a, c, ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ Icc (1 : ℝ) 2) (x, t) :=
    uniqueDiffOn_strip.uniqueMDiffOn (x, t) ⟨mem_univ _, ht⟩
  rw [mfderivWithin_eq_mfderiv hu (hF (x, t))]
  exact hac

/-- An isotopy between two knots disjoint from `K` that is a smooth map of the plane, transverse
to the knot `K` in the sense of `Manifold.Transverse`, and sends exactly the points of the
finite set `S` of the annulus into `K`, has the number of elements of `S` modulo 2 as a mod 2
intersection number. -/
theorem isMod2IntersectionNumber_of_transverse_maps [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {K₁ K₂ : Set M} {F : ℝ → ℝ → M} {K : Link I M 1} {S : Finset (ℝ × ℝ)}
    (hiso : IsKnotIsotopy I K₁ K₂ F) (hdisj : Disjoint (range (K 0)) (K₁ ∪ K₂))
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (h : Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) I (fun p : ℝ × ℝ => F p.1 p.2) (K 0))
    (hS : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      F p.1 p.2 ∈ range (K 0)) :
    IsMod2IntersectionNumber I F K (S.card : ZMod 2) :=
  isMod2IntersectionNumber_of_transverse hiso hdisj
    (transverse_clause_of_transverse (hF.mdifferentiable (by simp)) h) hS

/-! ### The source's case: dimension three -/

/-- **Transversality in a 3-manifold.**  In a manifold of dimension three the transversality
asked of the map of the annulus, at a point `(x, t)` sent to the point `K 0 θ` of the knot, is
the classical one: the two partial derivatives of the map and the velocity of the knot are
linearly independent, three vectors of a tangent space of dimension three. -/
theorem transverse_clause_iff_linearIndependent [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (F : ℝ → ℝ → M) (K : Link I M 1) (x t θ : ℝ) :
    (∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
      (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
        (univ ×ˢ Icc 1 2) (x, t) a) + (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = v) ↔
      LinearIndependent ℝ
        ![(show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
            (univ ×ˢ Icc 1 2) (x, t) (1, 0)),
          (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
            (univ ×ˢ Icc 1 2) (x, t) (0, 1)),
          (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ (1 : ℝ))] :=
  forall_exists_add_eq_iff_linearIndependent hdim
    (show ℝ × ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
      (univ ×ˢ Icc 1 2) (x, t))
    (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ)

/-- **The source's case: a transversal isotopy in a 3-manifold.**  In a manifold of dimension
three let `F` be an isotopy between two knots disjoint from the knot `K`, such that wherever the
annulus meets `K` the two partial derivatives of `F` and the velocity of `K` are linearly
independent.  If `S` is the finite set of the points of the annulus that `F` sends into `K`, the
number of elements of `S` modulo 2 is a mod 2 intersection number of `F` and `K`. -/
theorem isMod2IntersectionNumber_of_linearIndependent [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {K₁ K₂ : Set M} {F : ℝ → ℝ → M} {K : Link I M 1}
    {S : Finset (ℝ × ℝ)} (hiso : IsKnotIsotopy I K₁ K₂ F)
    (hdisj : Disjoint (range (K 0)) (K₁ ∪ K₂))
    (hli : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, F x t = K 0 θ → LinearIndependent ℝ
      ![(show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
          (univ ×ˢ Icc 1 2) (x, t) (1, 0)),
        (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.1 p.2)
          (univ ×ˢ Icc 1 2) (x, t) (0, 1)),
        (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ (1 : ℝ))])
    (hS : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      F p.1 p.2 ∈ range (K 0)) :
    IsMod2IntersectionNumber I F K (S.card : ZMod 2) :=
  isMod2IntersectionNumber_of_transverse hiso hdisj
    (fun x t ht θ hθ =>
      (transverse_clause_iff_linearIndependent hdim F K x t θ).2 (hli x t ht θ hθ)) hS

/-! ### Dimension at least four -/

/-- **In dimension at least four the number is `0`.**  There the image of the differential of a
map of the annulus and the tangent line of a knot cannot span the tangent space, so a
transversal map misses the knot: the only mod 2 intersection number is `0`. -/
theorem eq_zero_of_three_lt_finrank {F : ℝ → ℝ → M} {K : Link I M 1} {n : ZMod 2}
    (hdim : 3 < Module.finrank ℝ E) (h : IsMod2IntersectionNumber I F K n) : n = 0 := by
  obtain ⟨-, F', G, S, -, -, -, -, -, -, htr, hS, rfl⟩ := h
  have hS0 : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨-, ht, θ, hθ⟩ := (hS p).1 hp
    have hsurj := htr p.1 p.2 ht θ hθ.symm
    let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] E := LinearMap.coprod
      (show (ℝ × ℝ) →ₗ[ℝ] E from (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F' p.1 p.2)
        (univ ×ˢ Icc 1 2) (p.1, p.2)).toLinearMap)
      (show ℝ →ₗ[ℝ] E from (mfderiv 𝓘(ℝ, ℝ) I (K 0) θ).toLinearMap)
    have hL : Function.Surjective L := fun v => by
      obtain ⟨a, c, hac⟩ := hsurj v
      exact ⟨(a, c), hac⟩
    have hle := LinearMap.finrank_range_le L
    rw [LinearMap.range_eq_top.2 hL, finrank_top] at hle
    have h3 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp [Module.finrank_prod]
    omega
  rw [hS0]
  simp

/-! ### The knot is disjoint from the two knots that the isotopy joins -/

/-- **The knot is disjoint from the first knot.**  If a point of the curve of `F` at the time
`1` lies on the knot `K`, no residue is a mod 2 intersection number of `F` and `K`. -/
theorem not_isMod2IntersectionNumber_of_mem_one {F : ℝ → ℝ → M} {K : Link I M 1}
    (n : ZMod 2) {x : ℝ} (h1 : F x 1 ∈ range (K 0)) : ¬ IsMod2IntersectionNumber I F K n :=
  fun h => Set.disjoint_left.1 (isKnotIsotopy_of_isMod2IntersectionNumber h).2 h1
    (Or.inl (mem_range_self x))

/-- **The knot is disjoint from the second knot.**  If a point of the curve of `F` at the time
`2` lies on the knot `K`, no residue is a mod 2 intersection number of `F` and `K`. -/
theorem not_isMod2IntersectionNumber_of_mem_two {F : ℝ → ℝ → M} {K : Link I M 1}
    (n : ZMod 2) {x : ℝ} (h2 : F x 2 ∈ range (K 0)) : ¬ IsMod2IntersectionNumber I F K n :=
  fun h => Set.disjoint_left.1 (isKnotIsotopy_of_isMod2IntersectionNumber h).2 h2
    (Or.inr (mem_range_self x))

/-- In particular the isotopy that does not move the knot `K` itself has no mod 2 intersection
number with `K`. -/
theorem not_isMod2IntersectionNumber_self (K : Link I M 1) (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber I (fun x _ => K 0 x) K n :=
  not_isMod2IntersectionNumber_of_mem_one n (x := 0) (mem_range_self 0)

/-! ### The map is an isotopy -/

/-- **A constant map has no mod 2 intersection number.**  The map that sends the annulus to one
point `p` is smooth and, if `p` is not on the knot `K`, it misses `K`; but its curves are not
knots, it is not an isotopy, and no residue is a mod 2 intersection number of it and `K`. -/
theorem not_isMod2IntersectionNumber_const_point (p : M) (K : Link I M 1) (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber I (fun _ _ => p) K n := by
  intro h
  obtain ⟨L, hL⟩ := (isKnotIsotopy_of_isMod2IntersectionNumber h).1.2.1 1
    ⟨le_rfl, by norm_num⟩
  exact L.apply_zero_ne_apply_one (by rw [hL])

/-- **A map with a mod 2 intersection number is continuous on the annulus**: an isotopy is
smooth on the strip of the times `1 ≤ t ≤ 2`. -/
theorem continuousOn_of_isMod2IntersectionNumber {F : ℝ → ℝ → M} {K : Link I M 1} {n : ZMod 2}
    (h : IsMod2IntersectionNumber I F K n) :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc 1 2) :=
  (isKnotIsotopy_of_isMod2IntersectionNumber h).1.1.continuousOn

end General

/-! ### The value one: a circle pushed through the plane circle -/

/-- The pushed circle is an isotopy, in the sense of `Knot.IsKnotIsotopy`, from the circle of
the plane `y = 0` with centre `(4, 0, 0)` to the circle with centre `(1, 0, 0)`. -/
theorem isKnotIsotopy_hopfPush :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (range (xzCircle 4)) (range (xzCircle 1))
      hopfPush := by
  refine ⟨contMDiffOn_prod_of_contDiff contDiff_hopfPush _,
    fun t _ => exists_link_xzCircle (7 - 3 * t), ?_, ?_⟩
  · have e : (7 : ℝ) - 3 * 1 = 4 := by norm_num
    show range (fun x => xzCircle (7 - 3 * 1) x) = range (xzCircle 4)
    rw [e]
  · have e : (7 : ℝ) - 3 * 2 = 1 := by norm_num
    show range (fun x => xzCircle (7 - 3 * 2) x) = range (xzCircle 1)
    rw [e]

/-- The plane circle is disjoint from the two knots joined by the pushed circle. -/
theorem disjoint_range_unknot_xzCircle :
    Disjoint (range (unknot 0)) (range (xzCircle 4) ∪ range (xzCircle 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨θ, rfl⟩ (⟨x, hx⟩ | ⟨x, hx⟩)
  · exact xzCircle_four_ne_unknotCurve x θ hx
  · have e : (unknot 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = xyCircle 0 := unknotCurve_eq_xyCircle
    rw [e] at hx
    exact xyCircle_zero_ne_xzCircle_one θ x hx.symm

/-- **The value `1`.**  The circle pushed into the plane circle, until the two form the Hopf
link, crosses the plane circle in one point, transversally: the mod 2 intersection number of
this isotopy with the plane circle is `1`. -/
theorem isMod2IntersectionNumber_hopfPush :
    IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) hopfPush unknot 1 := by
  have h := isMod2IntersectionNumber_of_transverse (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (F := hopfPush) (K := unknot) (S := {(Real.pi, 5 / 3)})
    isKnotIsotopy_hopfPush disjoint_range_unknot_xzCircle ?_
    (fun p => mem_singleton_pi_iff p)
  · simpa using h
  · intro x t ht θ hθ v
    obtain ⟨hc, hs⟩ := cos_eq_one_of_hopfPush_eq ht hθ
    obtain ⟨hx, -⟩ := (hopfPush_mem_range_unknotCurve_iff ht).1 ⟨θ, hθ.symm⟩
    have hsx : Real.sin x = 0 := by
      have h := Real.sin_sq_add_cos_sq x
      rw [hx] at h
      have h' : Real.sin x ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h'
    refine ⟨(-(v 2), -(v 0) / 3), v 1, ?_⟩
    refine mfderivWithin_strip_add_mfderiv (p := (x, t)) ht (hasFDerivAt_hopfPush (x, t))
      (hasDerivAt_unknotCurve θ) ?_
    ext i
    fin_cases i <;> simp [hc, hs, hx, hsx]
    ring

/-- The circle of the plane `y = 0` with centre `(4, 0, 0)`, which does not move and does not
meet the plane circle, has the mod 2 intersection number `0` with it. -/
theorem isMod2IntersectionNumber_xzCircle_four :
    IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun x _ => xzCircle 4 x)
      unknot 0 := by
  obtain ⟨L, hL⟩ := exists_link_xzCircle 4
  have h := isMod2IntersectionNumber_zero_of_disjoint (K := unknot)
    (isKnotIsotopy_const_range L) fun x _ _ hmem => by
      obtain ⟨θ, hθ⟩ := hmem
      rw [hL] at hθ
      exact xzCircle_four_ne_unknotCurve x θ hθ.symm
  rw [hL] at h
  exact h

/-- The isotopy that does not move the plane circle has no mod 2 intersection number with the
plane circle itself. -/
theorem not_isMod2IntersectionNumber_unknot_self (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun x _ => unknot 0 x)
      unknot n :=
  not_isMod2IntersectionNumber_self unknot n

/-- **A crossing on the first knot is not counted.**  The pushed circle run from the time at
which it touches the plane circle is an isotopy, and the annulus that it sweeps meets the plane
circle in one point, transversally.  That point lies on the first curve: the plane circle is
not disjoint from the first knot, and no residue is a mod 2 intersection number. -/
theorem not_isMod2IntersectionNumber_hopfPushLate (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) hopfPushLate unknot n :=
  not_isMod2IntersectionNumber_of_mem_one n hopfPushLate_pi_one_mem

/-- The map that sends the annulus to the origin, a point off the plane circle, has no mod 2
intersection number with the plane circle: it is not an isotopy. -/
theorem not_isMod2IntersectionNumber_const_zero (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ _ => 0) unknot n :=
  not_isMod2IntersectionNumber_const_point 0 unknot n

/-- **A map that jumps has no mod 2 intersection number.**  Replace the circle with centre
`(4, 0, 0)`, which does not move, at the one time `3 / 2` by the circle with centre `(5, 0, 0)`.
At every other time this is the map of `isMod2IntersectionNumber_xzCircle_four`, every curve
of it is a knot, and it has the same two boundary circles; but it is not continuous, so it is
not an isotopy, and it has no mod 2 intersection number with the plane circle. -/
theorem not_isMod2IntersectionNumber_jump (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x t => if t = 3 / 2 then xzCircle 5 x else xzCircle 4 x) unknot n := by
  intro h
  have hc := continuousOn_of_isMod2IntersectionNumber h
  have h1 : ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) (Icc (1 : ℝ) (3 / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)).continuousOn
  have h2 : ContinuousOn (fun t : ℝ => if t = 3 / 2 then xzCircle 5 0 else xzCircle 4 0)
      (Icc (1 : ℝ) (3 / 2)) :=
    hc.comp h1 fun t ht => ⟨mem_univ _, ht.1, ht.2.trans (by norm_num)⟩
  have h3 : EqOn (fun t : ℝ => if t = 3 / 2 then xzCircle 5 0 else xzCircle 4 0)
      (fun _ => xzCircle 4 0) (Icc (1 : ℝ) (3 / 2)) := by
    refine EqOn.of_subset_closure (s := Ico (1 : ℝ) (3 / 2)) ?_ h2 continuousOn_const
      Ico_subset_Icc_self ?_
    · intro t ht
      simp [ht.2.ne]
    · rw [closure_Ico (by norm_num)]
  have h4 : xzCircle 5 0 = xzCircle 4 0 := by
    simpa using h3 (right_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 3 / 2))
  have h5 : (5 : ℝ) + Real.cos 0 = 4 + Real.cos 0 := congrFun (congrArg (⇑) h4) 0
  norm_num at h5

/-! ### The same circles in dimension four -/

/-- In the space `ℝ³ × ℝ` of dimension four, `0` is the only mod 2 intersection number of a map
of the annulus with the plane circle. -/
theorem eq_zero_of_isMod2IntersectionNumber_unknotLift
    {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {n : ZMod 2}
    (h : IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) F unknotLift n) :
    n = 0 :=
  eq_zero_of_three_lt_finrank (by rw [finrank_euclidean_three_prod]; norm_num) h

/-- **The homotopy is used.**  In the space `ℝ³ × ℝ` of dimension four the pushed circle still
meets the plane circle in one point, and it is not transversal to it.  Lifting the annulus off
the hyperplane `ℝ³`, by the height `s (t - 1) (2 - t)` at the stage `s` of a homotopy that
fixes the two boundary circles, gives a map that misses the plane circle: the mod 2
intersection number is `0`. -/
theorem isMod2IntersectionNumber_hopfPushLift :
    IsMod2IntersectionNumber 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) hopfPushLift unknotLift 0 := by
  refine ⟨⟨_, _, isKnotIsotopy_hopfPushLift, disjoint_range_unknotLift_hopfPushLift⟩,
    fun x t => (hopfPush x t, (t - 1) * (2 - t)),
    fun s x t => (hopfPush x t, s * ((t - 1) * (2 - t))), ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _
    simp only [hopfPush_add_two_pi]
  · intro s _ x t _
    simp only [hopfPush_add_two_pi]
  · exact (contDiff_hopfPush.prodMk ((contDiff_snd.sub contDiff_const).mul
      (contDiff_const.sub contDiff_snd))).contMDiff.contMDiffOn
  · refine Continuous.continuousOn ?_
    exact (contDiff_hopfPush.continuous.comp continuous_snd).prodMk (by fun_prop)
  · intro x t _
    exact ⟨by simp [hopfPushLift], by simp⟩
  · intro s _ x
    exact ⟨by simp [hopfPushLift], by simp [hopfPushLift]⟩
  · intro x t _ θ h
    exact absurd ⟨θ, h.symm⟩ (hopfPush_lifted_notMem_range_unknotLift x t)
  · intro p
    simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun _ _ => hopfPush_lifted_notMem_range_unknotLift p.1 p.2
  · simp

/-! ### The plane: the boundary circles do not move -/

/-- **The homotopy does not move the boundary circles.**  In the plane the circles about the
origin that grow from the radius `1 / 2` to the radius `3 / 2` are an isotopy between two
circles disjoint from the unit circle, one inside and one outside.  A map of the annulus that
is homotopic to it relative to the boundary sends, for every point `x` of the circle, the time
`1` inside the unit circle and the time `2` outside, so it crosses the unit circle along a
whole curve: infinitely many points of the annulus are sent into the unit circle, and no
residue is a mod 2 intersection number. -/
theorem not_isMod2IntersectionNumber_originGrow (n : ZMod 2) :
    ¬ IsMod2IntersectionNumber 𝓘(ℝ, ℝ × ℝ) originGrow originUnknot n := by
  rintro ⟨-, F', G, S, -, -, hF', -, hG, hrel, -, hS, -⟩
  have h11 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h22 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF1 : ∀ x, F' x 1 = originGrow x 1 := fun x => by
    rw [← (hG x 1 h11).2]
    exact (hrel 1 h01 x).1
  have hF2 : ∀ x, F' x 2 = originGrow x 2 := fun x => by
    rw [← (hG x 2 h22).2]
    exact (hrel 1 h01 x).2
  have hcross : ∀ x, ∃ t ∈ Icc (1 : ℝ) 2, F' x t ∈ range (originUnknot 0) := fun x => by
    refine exists_mem_range_originUnknot (γ := fun t => F' x t) ?_ ?_ ?_
    · have h1 : ContinuousOn (fun t : ℝ => (x, t)) (Icc (1 : ℝ) 2) :=
        (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      exact hF'.continuousOn.comp h1 fun t ht => ⟨mem_univ _, ht⟩
    · rw [hF1, originGrow_sq_add_sq]
      norm_num
    · rw [hF2, originGrow_sq_add_sq]
      norm_num
  choose τ hτ hmem using hcross
  have hinf : (S : Set (ℝ × ℝ)).Infinite := by
    refine Set.infinite_of_injOn_mapsTo (f := fun x : ℝ => (x, τ x))
      (s := Ico 0 (2 * Real.pi)) ?_ ?_ (Ico_infinite (by positivity))
    · intro x _ y _ hxy
      exact congrArg Prod.fst hxy
    · intro x hx
      exact (hS (x, τ x)).2 ⟨hx, hτ x, hmem x⟩
  exact hinf S.finite_toSet

end Mod2IntersectionSanity

end Knot

end
