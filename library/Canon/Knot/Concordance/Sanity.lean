/-
Tests for smooth concordance of knots.
-/
import Canon.Knot.Concordance
import Canon.Knot.ConnectedSum
import Canon.Knot.FigureEight
import Canon.Knot.Slice
import Canon.Knot.Sphere
import Canon.Knot.SphereConnectedSum
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Knot.ConcordanceClasses
import Canon.Lemmas.Knot.ConcordanceConnectedSum
import Canon.Lemmas.Knot.ConcordanceExamples
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Lee.ConcordanceInvariance
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.Positive

/-!
# Tests for concordance of knots

* Concordant knots cobound an embedded annulus: a topological embedding of the compact annulus
  `Circle × [0, 1]` into `M × [0, 1]` that meets the two ends of `M × [0, 1]` exactly in the two
  knots.  Two knots are concordant exactly when they cobound a smoothly embedded cylinder, a
  smooth embedding of `Circle × ℝ` in the sense of Mathlib with product ends; so in particular
  for knots of the three-sphere, the source's setting.
* The product annulus over a knot and, more generally, the track of an isotopy are concordances;
  isotopic knots are concordant.  A concordance need not preserve the levels: the folded annulus
  over the unknot.
* Concordance is an equivalence relation: a concordance can be turned upside down, and two
  concordances can be stacked.
* Reversing both knots preserves concordance, while in a solid torus the core circle is not
  concordant to its reverse.
* Examples in `ℝ³` and in the three-sphere, the curl and the unknot, the figure-eight knot and
  its mirror image, and maps that are not concordances: a product annulus with the wrong upper
  end, an immersed annulus with a double point, an injective annulus that is pinched.
* A knot of the three-sphere that is concordant to the unknot is slice: it bounds a smooth disc in
  the four-ball, and its slice genus is zero.
* Concordant knots have concordant images under a smooth injective immersion of the ambient
  manifold; knots concordant in `ℝ³` are concordant in the three-sphere.
* Concordance is strictly coarser than isotopy: every connected sum of a knot of `ℝ³` with its
  reversed mirror image is concordant to the unknot, so the square knot, the sum of the two
  trefoils, is concordant to the unknot although it is knotted, and so is the sum of the
  figure-eight knot with itself.
* The connected sum respects concordance, and the concordance classes of the knots of the
  three-sphere form an abelian group under the operation induced by the connected sum; in it the
  class of the unknot is zero and the class of the reversed mirror image of a knot is the
  negative of the class of the knot.
* Concordance in the three-sphere is not the trivial relation: the torus knots `T(p, q)` with
  `p, q ≥ 2`, among them the right-handed trefoil, are not concordant to the unknot.
-/

namespace Knot

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K₀ K₁ K₂ : Link I M 1} {F G : ℝ × ℝ → M × ℝ}

/-! ### The ends of a concordance -/

/-- At `u = 0` a concordance is the first knot, at height `0`. -/
theorem IsConcordance.apply_zero (h : IsConcordance K₀ K₁ F) (t : ℝ) :
    F (t, 0) = (K₀ 0 t, 0) := by
  obtain ⟨-, -, ⟨ε, hε, h0⟩, -⟩ := h
  exact h0 t 0 hε

/-- At `u = 1` a concordance is the second knot, at height `1`. -/
theorem IsConcordance.apply_one (h : IsConcordance K₀ K₁ F) (t : ℝ) :
    F (t, 1) = (K₁ 0 t, 1) := by
  obtain ⟨-, -, -, ⟨ε, hε, h1⟩, -⟩ := h
  exact h1 t 1 (by linarith)

/-- A map is a concordance between at most one pair of knots. -/
theorem IsConcordance.ends_unique {K₀' K₁' : Link I M 1} (h : IsConcordance K₀ K₁ F)
    (h' : IsConcordance K₀' K₁' F) : K₀ = K₀' ∧ K₁ = K₁' := by
  constructor
  · ext i t
    have h1 := h.apply_zero t
    rw [h'.apply_zero t] at h1
    rw [Subsingleton.elim i 0]
    exact (congrArg Prod.fst h1).symm
  · ext i t
    have h1 := h.apply_one t
    rw [h'.apply_one t] at h1
    rw [Subsingleton.elim i 0]
    exact (congrArg Prod.fst h1).symm

/-- Over the interval `[0, 1]` a concordance stays in `M × [0, 1]`. -/
theorem IsConcordance.snd_mem_Icc (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : (F (t, u)).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · rw [← h0, h.apply_zero t]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le hu.2 with h1 | h1
    · rw [h1, h.apply_one t]
      exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨-, -, -, -, hm, -⟩ := h
      exact ⟨(hm t u h0 h1).1.le, (hm t u h0 h1).2.le⟩

/-- Over the interval `[0, 1]` a concordance meets the level `M × {0}` only in the first knot:
the height `0` is reached only at `u = 0`. -/
theorem IsConcordance.snd_eq_zero_iff (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : (F (t, u)).2 = 0 ↔ u = 0 := by
  constructor
  · intro h2
    by_contra hne
    have h0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · rw [h1, h.apply_one t] at h2
      exact one_ne_zero h2
    · obtain ⟨-, -, -, -, hm, -⟩ := h
      exact (hm t u h0 h1).1.ne' h2
  · rintro rfl
    rw [h.apply_zero t]

/-- Over the interval `[0, 1]` a concordance meets the level `M × {1}` only in the second knot:
the height `1` is reached only at `u = 1`. -/
theorem IsConcordance.snd_eq_one_iff (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : (F (t, u)).2 = 1 ↔ u = 1 := by
  constructor
  · intro h2
    by_contra hne
    have h1 : u < 1 := lt_of_le_of_ne hu.2 hne
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0, h.apply_zero t] at h2
      exact zero_ne_one h2
    · obtain ⟨-, -, -, -, hm, -⟩ := h
      exact (hm t u h0 h1).2.ne h2
  · rintro rfl
    rw [h.apply_one t]

/-- A concordance identifies two points of the plane exactly when they lie on the same level and
their first coordinates differ by a multiple of `2π`: it is an injective map of the cylinder. -/
theorem IsConcordance.apply_eq_apply_iff (h : IsConcordance K₀ K₁ F) (s t u v : ℝ) :
    F (s, u) = F (t, v) ↔ u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨-, hp, -, -, -, hi, -⟩ := h
  refine ⟨hi s t u v, ?_⟩
  rintro ⟨rfl, k, hk⟩
  have hper : Function.Periodic (fun x => F (x, u)) (2 * Real.pi) := fun x => hp x u
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs]
  exact hper.int_mul k t

/-! ### The embedded annulus -/

/-- The annulus of a concordance, the image of the strip `0 ≤ u ≤ 1`, lies in `M × [0, 1]`. -/
theorem IsConcordance.image_subset (h : IsConcordance K₀ K₁ F) :
    F '' (Set.univ ×ˢ Set.Icc 0 1) ⊆ Set.univ ×ˢ Set.Icc 0 1 := by
  rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
  exact ⟨trivial, h.snd_mem_Icc t hu⟩

/-- The annulus of a concordance meets the level `M × {0}` exactly in the first knot. -/
theorem IsConcordance.image_inter_zero (h : IsConcordance K₀ K₁ F) :
    F '' (Set.univ ×ˢ Set.Icc 0 1) ∩ Set.univ ×ˢ {0} = K₀.carrier ×ˢ {0} := by
  ext ⟨x, a⟩
  constructor
  · rintro ⟨⟨⟨t, u⟩, ⟨-, hu⟩, hF⟩, -, ha⟩
    have ha' : a = 0 := ha
    subst ha'
    have hu0 : u = 0 := (h.snd_eq_zero_iff t hu).1 (by rw [hF])
    subst hu0
    rw [h.apply_zero t] at hF
    exact ⟨Link.mem_carrier.2 ⟨0, t, (Prod.mk.inj hF).1⟩, rfl⟩
  · rintro ⟨hx, ha⟩
    have ha' : a = 0 := ha
    subst ha'
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
    rw [Subsingleton.elim i 0]
    exact ⟨⟨(t, 0), ⟨trivial, le_rfl, zero_le_one⟩, h.apply_zero t⟩, trivial, rfl⟩

/-- The annulus of a concordance meets the level `M × {1}` exactly in the second knot. -/
theorem IsConcordance.image_inter_one (h : IsConcordance K₀ K₁ F) :
    F '' (Set.univ ×ˢ Set.Icc 0 1) ∩ Set.univ ×ˢ {1} = K₁.carrier ×ˢ {1} := by
  ext ⟨x, a⟩
  constructor
  · rintro ⟨⟨⟨t, u⟩, ⟨-, hu⟩, hF⟩, -, ha⟩
    have ha' : a = 1 := ha
    subst ha'
    have hu1 : u = 1 := (h.snd_eq_one_iff t hu).1 (by rw [hF])
    subst hu1
    rw [h.apply_one t] at hF
    exact ⟨Link.mem_carrier.2 ⟨0, t, (Prod.mk.inj hF).1⟩, rfl⟩
  · rintro ⟨hx, ha⟩
    have ha' : a = 1 := ha
    subst ha'
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
    rw [Subsingleton.elim i 0]
    exact ⟨⟨(t, 1), ⟨trivial, zero_le_one, le_rfl⟩, h.apply_one t⟩, trivial, rfl⟩

/-- In a Hausdorff manifold, a concordance induces a topological embedding of the compact annulus
`Circle × [0, 1]`, the map `(z, u) ↦ F (arg z, u)`. -/
theorem IsConcordance.isEmbedding_annulus [T2Space M] (h : IsConcordance K₀ K₁ F) :
    Topology.IsEmbedding fun p : Circle × Set.Icc (0 : ℝ) 1 => F (Complex.arg p.1, p.2) := by
  obtain ⟨hs, hp, -, -, -, hi, -⟩ := h
  have hc : Continuous fun p : Circle × Set.Icc (0 : ℝ) 1 => F (Complex.arg p.1, p.2) :=
    (Annulus.contMDiff_descent hs hp).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine (hc.isClosedEmbedding fun p q hpq => ?_).isEmbedding
  have h1 := Annulus.descent_injective hi (a₁ := (p.1, (p.2 : ℝ))) (a₂ := (q.1, (q.2 : ℝ))) hpq
  exact Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (Prod.mk.inj h1).2)

/-- In a Hausdorff manifold, concordant knots cobound an embedded annulus: there is a topological
embedding of the compact annulus `Circle × [0, 1]` into `M × ℝ` that is the first knot on the
circle at level `0` and the second knot on the circle at level `1`, whose image lies in
`M × [0, 1]` and meets `M × {0}` exactly in the first knot and `M × {1}` exactly in the second
one. -/
theorem Concordant.exists_isEmbedding_annulus [T2Space M] (h : Concordant K₀ K₁) :
    ∃ f : Circle × Set.Icc (0 : ℝ) 1 → M × ℝ, Topology.IsEmbedding f ∧
      (∀ z : Circle, f (z, 0) = (K₀ 0 (Complex.arg z), 0)) ∧
      (∀ z : Circle, f (z, 1) = (K₁ 0 (Complex.arg z), 1)) ∧
      Set.range f ⊆ Set.univ ×ˢ Set.Icc 0 1 ∧
      Set.range f ∩ Set.univ ×ˢ {0} = K₀.carrier ×ˢ {0} ∧
      Set.range f ∩ Set.univ ×ˢ {1} = K₁.carrier ×ˢ {1} := by
  obtain ⟨F, hF⟩ := h
  have hr : Set.range (fun p : Circle × Set.Icc (0 : ℝ) 1 => F (Complex.arg p.1, p.2)) =
      F '' (Set.univ ×ˢ Set.Icc 0 1) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(Complex.arg p.1, p.2), ⟨trivial, p.2.2⟩, rfl⟩
    · rintro ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
      exact ⟨(Circle.exp t, ⟨u, hu⟩), Annulus.descent_exp hF.2.1 t u⟩
  refine ⟨_, hF.isEmbedding_annulus, fun z => hF.apply_zero _, fun z => hF.apply_one _, ?_, ?_, ?_⟩
  · rw [hr]
    exact hF.image_subset
  · rw [hr]
    exact hF.image_inter_zero
  · rw [hr]
    exact hF.image_inter_one

/-! ### Product annuli and tracks of isotopies -/

/-- Every knot is concordant to itself, through the product annulus `(t, u) ↦ (K t, u)`. -/
theorem concordant_refl (K : Link I M 1) :
    IsConcordance K K (fun p : ℝ × ℝ => (K 0 p.1, p.2)) ∧ Concordant K K :=
  ⟨isConcordance_cylinder K, Concordant.refl K⟩

/-- The two ends of a smooth family `Φ` of knots are concordant, through the track
`(t, u) ↦ (Φ (φ u) t, u)` of the family, run through by the function
`φ u = smoothTransition (3 u - 1)`, which is `0` up to `u = 1/3` and `1` from `u = 2/3` on. -/
theorem concordant_of_isSmoothFamily {Φ : ℝ → Link I M 1} (hΦ : Link.IsSmoothFamily Φ) :
    IsConcordance (Φ 0) (Φ 1)
        (fun p : ℝ × ℝ => (Φ (Real.smoothTransition (3 * p.2 - 1)) 0 p.1, p.2)) ∧
      Concordant (Φ 0) (Φ 1) := by
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h : IsConcordance (Φ 0) (Φ 1)
      (Annulus.track Φ fun u => Real.smoothTransition (3 * u - 1)) :=
    isConcordance_track (hΦ 0) hφ (ε := 1 / 3) (by norm_num)
      (fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith))
      (fun u hu => Real.smoothTransition.one_of_one_le (by linarith))
  exact ⟨h, _, h⟩

/-- Isotopic knots are concordant. -/
theorem concordant_of_isotopic (h : K₀.IsotopicB K₁) : Concordant K₀ K₁ := h.concordant

/-! ### Concordance is an equivalence relation -/

/-- A concordance from `K₀` to `K₁` turned upside down, `(t, u) ↦ (x, 1 - h)` where
`(x, h) = F (t, 1 - u)`, is a concordance from `K₁` to `K₀`. -/
theorem isConcordance_symm (h : IsConcordance K₀ K₁ F) :
    IsConcordance K₁ K₀ (Annulus.rescale (-1) 1 (-1) 1 F) := h.symm

/-- Concordance of knots is symmetric. -/
theorem concordant_symm (h : Concordant K₀ K₁) : Concordant K₁ K₀ := h.symm

/-- A concordance from `K₀` to `K₁` stacked under a concordance from `K₁` to `K₂`, each run
through at double speed and at half height, is a concordance from `K₀` to `K₂`. -/
theorem isConcordance_trans (h : IsConcordance K₀ K₁ F) (h' : IsConcordance K₁ K₂ G) :
    IsConcordance K₀ K₂ (Annulus.stack F G) := h.trans h'

/-- Concordance of knots is transitive. -/
theorem concordant_trans (h : Concordant K₀ K₁) (h' : Concordant K₁ K₂) : Concordant K₀ K₂ :=
  h.trans h'

/-- Concordance is an equivalence relation on the knots in a manifold. -/
theorem equivalence_concordant : Equivalence (Concordant (I := I) (M := M)) :=
  concordant_equivalence

/-! ### Orientations -/

/-- A concordance from `K₀` to `K₁` with the direction of the circle reversed,
`(t, u) ↦ F (-t, u)`, is a concordance from the reverse of `K₀` to the reverse of `K₁`. -/
theorem isConcordance_reverse (h : IsConcordance K₀ K₁ F) :
    IsConcordance K₀.reverse K₁.reverse (Annulus.reverse F) := h.reverse

/-- Two knots are concordant exactly when their reverses `t ↦ K (-t)` are. -/
theorem concordant_reverse_iff :
    (∀ t, K₀.reverse 0 t = K₀ 0 (-t)) ∧
      (Concordant K₀.reverse K₁.reverse ↔ Concordant K₀ K₁) :=
  ⟨fun t => Link.reverse_apply K₀ 0 t, fun h => by simpa using h.reverse, Concordant.reverse⟩

/-! ### Images under immersions -/

/-- Concordant knots have concordant images under a smooth injective immersion `f : M → M'` of
the ambient manifold; the image of a knot `K` is the knot `t ↦ f (K t)`. -/
theorem concordant_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M'] (h : Concordant K₀ K₁) {f : M → M'}
    (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (∀ t, K₀.map f hf hinj hd 0 t = f (K₀ 0 t)) ∧
      Concordant (K₀.map f hf hinj hd) (K₁.map f hf hinj hd) :=
  ⟨fun _ => rfl, h.map hf hinj hd⟩

/-! ### Maps that are not concordances -/

/-- The product annulus over a knot is not a concordance from it to a different knot. -/
theorem not_isConcordance_cylinder_of_ne {K K' : Link I M 1} (h : K ≠ K') :
    ¬ IsConcordance K K' fun p : ℝ × ℝ => (K 0 p.1, p.2) := fun h' =>
  h ((isConcordance_cylinder K).ends_unique h').2

/-- The pinched annulus `(t, u) ↦ (K (t - c u sin t), u)` over a knot `K`, where `c` vanishes near
both ends and `c (1/2) = 1`, is smooth, injective on the cylinder and a product near both ends,
but it is not a concordance from `K` to `K`: its differential at `(0, 1/2)` is not injective. -/
theorem not_isConcordance_pinch (K : Link I M 1) : ¬ IsConcordance K K (Annulus.pinch K) :=
  fun h => Annulus.not_injective_mfderiv_pinch K (h.2.2.2.2.2.2 _)

end General

/-- In a Hausdorff manifold `M` of finite dimension, a concordance induces a smooth embedding, in
the sense of Mathlib, of the cylinder `Circle × ℝ` into `M × ℝ`: the map
`(z, u) ↦ F (arg z, u)`. -/
theorem IsConcordance.isSmoothEmbedding_cylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {K₀ K₁ : Link 𝓘(ℝ, E) M 1} {F : ℝ × ℝ → M × ℝ}
    (h : IsConcordance K₀ K₁ F) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      fun p : Circle × ℝ => F (Complex.arg p.1, p.2) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, -, hi, hd⟩ := h
  exact Annulus.isSmoothEmbedding_descent hs hp (fun t u hu => by rw [h0 t u (by linarith)])
    (fun t u hu => by rw [h1 t u (by linarith)]) hi hd

/-- Conversely, two knots in a manifold `M` without boundary are concordant as soon as there is a
smooth embedding, in the sense of Mathlib, of the cylinder `Circle × ℝ` into `M × ℝ` that is the
product over the first knot below some positive level, the product over the second knot above
some level smaller than `1`, and carries `Circle × (0, 1)` into `M × (0, 1)`: composed with
`(t, u) ↦ (exp (i t), u)` it is a concordance. -/
theorem Concordant.of_isSmoothEmbedding {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {K₀ K₁ : Link 𝓘(ℝ, E) M 1} {f : Circle × ℝ → M × ℝ}
    (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ f)
    (h0 : ∃ ε > 0, ∀ (z : Circle) (u : ℝ), u < ε → f (z, u) = (K₀ 0 (Complex.arg z), u))
    (h1 : ∃ ε > 0, ∀ (z : Circle) (u : ℝ), 1 - ε < u → f (z, u) = (K₁ 0 (Complex.arg z), u))
    (hm : ∀ (z : Circle) (u : ℝ), 0 < u → u < 1 → 0 < (f (z, u)).2 ∧ (f (z, u)).2 < 1) :
    Concordant K₀ K₁ := by
  obtain ⟨ε₀, hε₀, h0⟩ := h0
  obtain ⟨ε₁, hε₁, h1⟩ := h1
  have he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map Circle.exp (id : ℝ → ℝ)) := contMDiff_circleExp.prodMap contMDiff_id
  have hfs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ f := hf.contMDiff
  have hM1 : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Circle × ℝ) := inferInstance
  have hM2 : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ) := inferInstance
  have him := hf.isImmersion
  have hfd : ∀ x, Function.Injective
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) f x) := by
    simp only [← modelWithCornersSelf_prod] at hM1 hM2 him ⊢
    exact fun x => @Manifold.IsImmersion.injective_mfderiv ℝ _ (EuclideanSpace ℝ (Fin 1) × ℝ)
      (E × ℝ) _ _ _ _ (Circle × ℝ) (M × ℝ) _ (prodChartedSpace _ _ _ _) _
      (prodChartedSpace _ _ _ _) ∞ hM1 hM2 (by simp) f him x
  have hed : ∀ p : ℝ × ℝ, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
        (Prod.map Circle.exp (id : ℝ → ℝ)) p) := by
    intro p
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
        (Prod.map Circle.exp (id : ℝ → ℝ)) p =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).prodMap (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.2) :=
      mfderiv_prodMap ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
        mdifferentiableAt_id
    have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1) :=
      Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (W := EuclideanSpace ℝ (Fin 1))
        (A := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1) (Module.finrank_self ℝ)
        (Manifold.mfderiv_circleExp_ne_zero p.1)
    rw [h2, mfderiv_id]
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    obtain ⟨e1, e2⟩ := Prod.mk.inj hab
    exact Prod.ext (h3 e1) e2
  refine ⟨f ∘ Prod.map Circle.exp (id : ℝ → ℝ), hfs.comp he, fun t u => ?_,
    ⟨ε₀, hε₀, fun t u hu => ?_⟩, ⟨ε₁, hε₁, fun t u hu => ?_⟩, fun t u hu0 hu1 => hm _ u hu0 hu1,
    fun s t u v h => ?_, fun p => ?_⟩
  · show f (Circle.exp (t + 2 * Real.pi), u) = f (Circle.exp t, u)
    rw [Circle.periodic_exp t]
  · show f (Circle.exp t, u) = _
    rw [h0 _ u hu, Manifold.eq_of_circleExp_eq (K₀.periodic 0) (Circle.exp_arg _)]
  · show f (Circle.exp t, u) = _
    rw [h1 _ u hu, Manifold.eq_of_circleExp_eq (K₁.periodic 0) (Circle.exp_arg _)]
  · have h2 := hf.isEmbedding.injective h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h3
    exact ⟨h4, m, by linarith⟩
  · exact Annulus.injective_mfderiv_comp ((he.mdifferentiable (by simp)) p)
      ((hfs.mdifferentiable (by simp)) _) (hed p) (hfd _)

/-- In a Hausdorff manifold `M` of finite dimension, two knots are concordant exactly when they
cobound a smoothly embedded cylinder: a smooth embedding, in the sense of Mathlib, of
`Circle × ℝ` into `M × ℝ` that is the product over the first knot below some positive level, the
product over the second knot above some level smaller than `1`, and carries `Circle × (0, 1)`
into `M × (0, 1)`. -/
theorem concordant_iff_exists_isSmoothEmbedding {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {K₀ K₁ : Link 𝓘(ℝ, E) M 1} :
    Concordant K₀ K₁ ↔ ∃ f : Circle × ℝ → M × ℝ,
      Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ f ∧
      (∃ ε > 0, ∀ (z : Circle) (u : ℝ), u < ε → f (z, u) = (K₀ 0 (Complex.arg z), u)) ∧
      (∃ ε > 0, ∀ (z : Circle) (u : ℝ), 1 - ε < u → f (z, u) = (K₁ 0 (Complex.arg z), u)) ∧
      ∀ (z : Circle) (u : ℝ), 0 < u → u < 1 → 0 < (f (z, u)).2 ∧ (f (z, u)).2 < 1 := by
  refine ⟨?_, fun ⟨f, hf, h0, h1, hm⟩ => Concordant.of_isSmoothEmbedding hf h0 h1 hm⟩
  rintro ⟨F, hF⟩
  obtain ⟨-, -, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, -⟩ := id hF
  exact ⟨_, hF.isSmoothEmbedding_cylinder, ⟨ε₀, hε₀, fun z u hu => h0 _ u hu⟩,
    ⟨ε₁, hε₁, fun z u hu => h1 _ u hu⟩, fun z u hu0 hu1 => hm _ u hu0 hu1⟩

/-! ### Examples in `ℝ³` and in the three-sphere -/

/-- The curl `t ↦ (cos t, sin 2t, sin t)` and the unknot `t ↦ (cos t, sin t, 0)` are different
parametrized knots. -/
theorem curl_ne_unknot : curl ≠ unknot := fun h =>
  curl_apply_ne_unknot_apply (by rw [h])

/-- The curl `t ↦ (cos t, sin 2t, sin t)` is concordant in `ℝ³` to the unknot
`t ↦ (cos t, sin t, 0)`, a different parametrized knot. -/
theorem concordant_curl_unknot :
    (∀ t, curl 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, unknot 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧ curl ≠ unknot ∧
      Concordant curl unknot :=
  ⟨fun _ => rfl, fun _ => rfl, curl_ne_unknot, curl_isotopic_unknot.concordant⟩

/-- Knots that are concordant in `ℝ³` are concordant in the three-sphere `ℝ³ ∪ {∞}`, the
source's setting. -/
theorem concordant_toSphere {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Concordant K₀ K₁) : Concordant K₀.toSphere K₁.toSphere := h.toSphere

/-- In the three-sphere the curl is concordant to the unknot. -/
theorem concordant_toSphere_curl_unknot : Concordant curl.toSphere unknot.toSphere :=
  (Link.isotopic_toSphere_iff.2 curl_isotopic_unknot).concordant

/-- The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is concordant
to its mirror image, a different parametrized knot, in `ℝ³` and in the three-sphere: the knot is
amphicheiral. -/
theorem concordant_figureEight_mirror :
    (∀ t, figureEight 0 t = !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t), Real.sin (4 * t)]) ∧
      (∀ t, figureEight.mirror 0 t = !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t), -Real.sin (4 * t)]) ∧
      figureEight ≠ figureEight.mirror ∧ Concordant figureEight figureEight.mirror ∧
      Concordant figureEight.toSphere figureEight.mirror.toSphere := by
  refine ⟨fun _ => rfl, fun t => ?_, fun h => ?_, figureEight_isotopic_mirror.concordant,
    (Link.isotopic_toSphere_iff.2 figureEight_isotopic_mirror).concordant⟩
  · ext i
    fin_cases i <;> rfl
  · have h1 : figureEight 0 (Real.pi / 8) 2 = figureEight.mirror 0 (Real.pi / 8) 2 := by rw [← h]
    have h4 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
    have h2 : figureEight 0 (Real.pi / 8) 2 = 1 := by
      show Real.sin (4 * (Real.pi / 8)) = 1
      rw [h4, Real.sin_pi_div_two]
    have h3 : figureEight.mirror 0 (Real.pi / 8) 2 = -1 := by
      show -Real.sin (4 * (Real.pi / 8)) = -1
      rw [h4, Real.sin_pi_div_two]
    rw [h2, h3] at h1
    norm_num at h1

/-- The unknot is concordant to itself through the folded annulus
`(t, u) ↦ ((cos t, sin t, c u), u - c u / 4)`, where `c` vanishes for `u ≤ 1/3` and for
`u ≥ 2/3` and is `1` at `u = 1/2`: the circle is lifted and lowered again while the height runs
back from `1/3` to `1/4`.  A concordance need not preserve the levels, and its height need not
increase along the annulus. -/
theorem concordant_unknot_fold :
    Concordant unknot unknot ∧
      ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
        (∀ t u, F (t, u) = (!₂[Real.cos t, Real.sin t,
          Real.smoothTransition (6 * u - 2) * Real.smoothTransition (4 - 6 * u)],
          u - Real.smoothTransition (6 * u - 2) * Real.smoothTransition (4 - 6 * u) / 4)) ∧
        IsConcordance unknot unknot F ∧ (F (0, 1 / 2)).2 < (F (0, 1 / 3)).2 := by
  -- the bump
  set c : ℝ → ℝ := fun u => Real.smoothTransition (6 * u - 2) * Real.smoothTransition (4 - 6 * u)
    with hc
  have hc0 : ∀ u, u ≤ 1 / 3 → c u = 0 := fun u hu => by
    rw [hc]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have hc1 : ∀ u, 2 / 3 ≤ u → c u = 0 := fun u hu => by
    rw [hc]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (x := 4 - 6 * u) (by linarith), mul_zero]
  have hch : c (1 / 2) = 1 := by
    rw [hc]
    simp only
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  have hcn : ∀ u, 0 ≤ c u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hcl : ∀ u, c u ≤ 1 := fun u =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hcs : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  -- the lifted circles and the shear of the height
  set γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[Real.cos p.1, Real.sin p.1, c p.2]
    with hγ
  set S : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun q => (q.1, q.2 - q.1 2 / 4) with hS
  set S' : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun q => (q.1, q.2 + q.1 2 / 4) with hS'
  have hγs : ContDiff ℝ ∞ γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.comp contDiff_fst
    · exact Real.contDiff_sin.comp contDiff_fst
    · exact hcs.comp contDiff_snd
  have hγm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ γ :=
    Link.contMDiff_prod_iff_contDiff.2 hγs
  have hproj : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 2 := by
    have h3 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
      contDiff_euclidean.1 contDiff_id 2
    exact h3.contMDiff.comp contMDiff_fst
  have hSs : ∀ a : ℝ, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (q.1, q.2 + a * q.1 2) := fun a => by
    have h2 : ContDiff ℝ ∞ fun r : ℝ × ℝ => r.2 + a * r.1 :=
      contDiff_snd.add (contDiff_const.mul contDiff_fst)
    exact contMDiff_fst.prodMk
      ((Link.contMDiff_prod_iff_contDiff.2 h2).comp (hproj.prodMk contMDiff_snd))
  have hSd : ∀ q, Function.Injective (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ))
      (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (q.1, q.2 + (-(1 / 4)) * q.1 2)) q) := fun q =>
    Annulus.injective_mfderiv_of_leftInverse (((hSs (-(1 / 4))).mdifferentiable (by simp)) q)
      (((hSs (1 / 4)).mdifferentiable (by simp)) _) fun y => by
        ext : 1
        · rfl
        · simp
  -- the velocity of the lifted circles
  have hvel : ∀ p : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t => γ (t, p.2)) p.1 ≠ 0 := fun p => by
    have hd : HasDerivAt (fun s => γ (s, p.2))
        (!₂[-Real.sin p.1, Real.cos p.1, 0] : EuclideanSpace ℝ (Fin 3)) p.1 := by
      rw [hasDerivAt_euclidean_iff]
      intro i
      fin_cases i
      · exact Real.hasDerivAt_cos p.1
      · exact Real.hasDerivAt_sin p.1
      · exact hasDerivAt_const p.1 (c p.2)
    rw [mfderiv_eq_fderiv]
    intro h0
    have h2 := hd.deriv
    rw [← fderiv_apply_one_eq_deriv, h0] at h2
    have h3 : -Real.sin p.1 = 0 := (congrFun (congrArg WithLp.ofLp h2) 0).symm
    have h4 : Real.cos p.1 = 0 := (congrFun (congrArg WithLp.ofLp h2) 1).symm
    nlinarith [Real.sin_sq_add_cos_sq p.1]
  have hGd : ∀ p : ℝ × ℝ, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q, q.2)) p) := fun p =>
    Annulus.injective_mfderiv_prodMk_snd ((hγm.mdifferentiable (by simp)) p) (hvel p)
  have hGm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ => (γ q, q.2)) := hγm.prodMk contMDiff_snd
  -- the folded annulus
  have hF : (fun p : ℝ × ℝ => (γ p, p.2 - c p.2 / 4)) =
      (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (q.1, q.2 + (-(1 / 4)) * q.1 2)) ∘
        fun q : ℝ × ℝ => (γ q, q.2) := by
    funext p
    ext : 1
    · rfl
    · simp [hγ]
      ring
  have key : IsConcordance unknot unknot fun p : ℝ × ℝ => (γ p, p.2 - c p.2 / 4) := by
    refine ⟨?_, fun t u => ?_, ⟨1 / 3, by norm_num, fun t u hu => ?_⟩,
      ⟨1 / 3, by norm_num, fun t u hu => ?_⟩, fun t u hu0 hu1 => ?_, fun s t u v h => ?_,
      fun p => ?_⟩
    · rw [hF]
      exact (hSs (-(1 / 4))).comp hGm
    · simp only [hγ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · simp only [hγ, hc0 u hu.le, zero_div, sub_zero]
      rfl
    · simp only [hγ, hc1 u (by linarith), zero_div, sub_zero]
      rfl
    · simp only
      constructor
      · rcases le_or_gt u (1 / 3) with h | h
        · rw [hc0 u h]
          linarith
        · linarith [hcl u]
      · linarith [hcn u]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have e0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h1) 0
      have e1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h1) 1
      have e2 : c u = c v := congrFun (congrArg WithLp.ofLp h1) 2
      have huv : u = v := by
        simp only at h2
        rw [e2] at h2
        linarith
      refine ⟨huv, unknotCurve_injective ?_⟩
      rw [unknotCurve, unknotCurve, e0, e1]
    · rw [hF]
      exact Annulus.injective_mfderiv_comp ((hGm.mdifferentiable (by simp)) p)
        (((hSs (-(1 / 4))).mdifferentiable (by simp)) _) (hGd p) (hSd _)
  refine ⟨Concordant.refl unknot, _, fun t u => rfl, key, ?_⟩
  simp only
  rw [hch, hc0 (1 / 3) le_rfl]
  norm_num

/-- The source's setting: two knots of the three-sphere are concordant exactly when they cobound
a smoothly embedded cylinder in `S³ × ℝ`, a smooth embedding of `Circle × ℝ` in the sense of
Mathlib that is the product over the first knot near and below the level `0`, the product over
the second knot near and above the level `1`, and carries `Circle × (0, 1)` into
`S³ × (0, 1)`. -/
theorem concordant_sphere_iff_exists_isSmoothEmbedding
    {K₀ K₁ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    Concordant K₀ K₁ ↔ ∃ f : Circle × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ,
      Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ f ∧
      (∃ ε > 0, ∀ (z : Circle) (u : ℝ), u < ε → f (z, u) = (K₀ 0 (Complex.arg z), u)) ∧
      (∃ ε > 0, ∀ (z : Circle) (u : ℝ), 1 - ε < u → f (z, u) = (K₁ 0 (Complex.arg z), u)) ∧
      ∀ (z : Circle) (u : ℝ), 0 < u → u < 1 → 0 < (f (z, u)).2 ∧ (f (z, u)).2 < 1 :=
  concordant_iff_exists_isSmoothEmbedding

/-- The curl is concordant to the unknot, but not through the product annulus over the curl: the
upper end of a concordance is the second knot. -/
theorem not_isConcordance_cylinder_curl_unknot :
    Concordant curl unknot ∧ ¬ IsConcordance curl unknot fun p : ℝ × ℝ => (curl 0 p.1, p.2) :=
  ⟨curl_isotopic_unknot.concordant, not_isConcordance_cylinder_of_ne curl_ne_unknot⟩

/-! ### Maps and pairs of knots that fail -/

/-- The mirror image of the curl is isotopic to the unknot, which is its own mirror image. -/
theorem curl_mirror_isotopic_unknot : curl.mirror.IsotopicB unknot := by
  have h : curl.mirror.IsotopicB unknot.mirror := curl_isotopic_unknot.map _ _ _ _
  have e : unknot.mirror = unknot := by
    ext i t j
    fin_cases j
    · rfl
    · rfl
    · show -(unknot i t 2) = unknot i t 2
      rw [show unknot i t 2 = 0 from rfl, neg_zero]
  rwa [e] at h

/-- The curl is concordant to its mirror image `t ↦ (cos t, sin 2t, -sin t)`, both being isotopic
to the unknot, but not through the crossing annulus `(t, u) ↦ ((cos t, sin 2t, c u sin t), u)`,
where `c` falls from `1` for `u ≤ 1/3` to `-1` for `u ≥ 2/3`, in which the curl passes through
itself on its way to its mirror image: that annulus is an immersion, but it takes the same value
at `(π/2, 1/2)` and at `(3π/2, 1/2)`.  An immersed annulus with a double point is not a
concordance. -/
theorem not_isConcordance_crossing :
    Concordant curl curl.mirror ∧
      (∀ t, curl.mirror 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t]) ∧
      ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
        (∀ t u, F (t, u) = (!₂[Real.cos t, Real.sin (2 * t),
          (Real.smoothTransition (2 - 3 * u) - Real.smoothTransition (3 * u - 1)) * Real.sin t],
          u)) ∧
        (∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) F p)) ∧
        F (Real.pi / 2, 1 / 2) = F (3 * Real.pi / 2, 1 / 2) ∧
        ¬ IsConcordance curl curl.mirror F := by
  refine ⟨(curl_isotopic_unknot.trans curl_mirror_isotopic_unknot.symm).concordant, fun t => ?_,
    Annulus.crossing, fun _ _ => rfl, Annulus.injective_mfderiv_crossing,
    Annulus.crossing_double_point, fun h => ?_⟩
  · ext i
    fin_cases i <;> rfl
  · obtain ⟨-, k, hk⟩ := (h.apply_eq_apply_iff _ _ _ _).1 Annulus.crossing_double_point
    have hpi := Real.pi_pos
    have h2 : (1 + 2 * (k : ℝ)) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 : (1 : ℤ) + 2 * k = 0 := by exact_mod_cast h3
      omega
    · exact hpi.ne' h3

/-- The unknot is concordant to itself, but not through the pinched annulus
`(t, u) ↦ (K (t - c u sin t), u)` over it, where `c` vanishes for `u ≤ 1/4` and for `u ≥ 3/4` and
is `1` at `u = 1/2`: that annulus is injective on the cylinder, but its differential at
`(0, 1/2)` is not injective.  An injective annulus that is not an immersion is not a
concordance. -/
theorem not_isConcordance_pinch_unknot :
    Concordant unknot unknot ∧
      ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
        (∀ t u, F (t, u) = (unknot 0 (t - Real.smoothTransition (4 * u - 1) *
          Real.smoothTransition (3 - 4 * u) * Real.sin t), u)) ∧
        (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        ¬ Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) F (0, 1 / 2)) ∧
        ¬ IsConcordance unknot unknot F :=
  ⟨Concordant.refl unknot, Annulus.pinch unknot, fun _ _ => rfl,
    fun _ _ _ _ h => Annulus.pinch_injective unknot h, Annulus.not_injective_mfderiv_pinch unknot,
    not_isConcordance_pinch unknot⟩

/-- In the open solid torus, the complement of the `z`-axis in `ℝ³`, the core circle
`t ↦ (cos t, sin t, 0)` is concordant to itself, but not to its reverse
`t ↦ (cos t, -sin t, 0)`: along a concordance the winding number around the axis cannot change
from `1` to `-1`.  So the direction in which the second knot is run through matters. -/
theorem not_concordant_coreCircle_reverse :
    (∀ p : EuclideanSpace ℝ (Fin 3), p ∈ axisCompl ↔ p 0 ≠ 0 ∨ p 1 ≠ 0) ∧
      (∀ t, (coreCircle 0 t : EuclideanSpace ℝ (Fin 3)) = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, (coreCircle.reverse 0 t : EuclideanSpace ℝ (Fin 3)) =
        !₂[Real.cos t, -Real.sin t, 0]) ∧
      Concordant coreCircle coreCircle ∧ ¬ Concordant coreCircle coreCircle.reverse := by
  refine ⟨fun _ => Iff.rfl, fun _ => rfl, fun t => ?_, Concordant.refl _, ?_⟩
  · rw [Link.reverse_apply, coreCircle_apply, unknotCurve, Real.cos_neg, Real.sin_neg]
  · rintro ⟨F, hF⟩
    exact not_exists_annulus_coreCircle_reverse F hF.1.continuous hF.2.1
      (fun t => by rw [hF.apply_zero]) (fun t => by rw [hF.apply_one, Link.reverse_apply])

/-! ### Concordance to the unknot and slice discs -/

/-- A knot of the three-sphere that is concordant to the unknot is slice.  The annulus of a
concordance, placed in the shell between the spheres of radius `1` and `1 / 2` of `ℝ⁴` and capped
with the flat disc spanned by the unknot, is a smooth disc in the four-ball, properly embedded,
with boundary the knot: a slice surface of genus zero.  So the slice genus of the knot is zero. -/
theorem sliceGenus_eq_zero_of_concordant_unknot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant K unknot.toSphere) : (∃ S, IsSliceSurface K S 0) ∧ sliceGenus K = 0 :=
  ⟨h.exists_isSliceSurface, h.sliceGenus_eq_zero⟩

/-- The curl of the three-sphere is concordant to the unknot, so its slice genus is zero. -/
theorem sliceGenus_curl_toSphere : sliceGenus curl.toSphere = 0 :=
  (sliceGenus_eq_zero_of_concordant_unknot concordant_toSphere_curl_unknot).2

/-! ### Knotted knots that are concordant to the unknot -/

/-- **The reversed mirror image is an inverse up to concordance.**  Every connected sum `J` of a
knot `K` of `ℝ³` with its reversed mirror image is concordant to the unknot, in `ℝ³` and in the
three-sphere.  Such a sum can be placed symmetrically with respect to a plane that it crosses
twice; the half of it on one side of the plane, turned about the plane through the fourth
dimension, sweeps out a sphere, and the part of the sphere between the sum and a small round
circle is the annulus. -/
theorem concordant_unknot_of_isConnectedSum_mirror_reverse
    {K J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K K.mirror.reverse J) :
    Concordant J unknot ∧ Concordant J.toSphere unknot.toSphere :=
  ⟨h.concordant_unknot_of_mirror_reverse, h.concordant_unknot_of_mirror_reverse.toSphere⟩

/-- **The square knot is concordant to the unknot, and it is knotted.**  The left and the right
trefoil have connected sums, the square knots; the right trefoil is the mirror image of the left
trefoil and is isotopic to its reverse.  Every square knot is concordant to the unknot, in `ℝ³`
and in the three-sphere, so that its slice genus is zero, but it is not isotopic to the unknot:
concordance is strictly coarser than isotopy. -/
theorem concordant_squareKnot_unknot :
    (∃ J, IsConnectedSum leftTrefoil rightTrefoil J) ∧
      ∀ J, IsConnectedSum leftTrefoil rightTrefoil J →
        Concordant J unknot ∧ ¬ J.IsotopicB unknot ∧
        Concordant J.toSphere unknot.toSphere ∧ ¬ J.toSphere.IsotopicB unknot.toSphere ∧
        sliceGenus J.toSphere = 0 := by
  refine ⟨exists_isConnectedSum leftTrefoil rightTrefoil, fun J h => ?_⟩
  have hc := concordant_unknot_of_isConnectedSum_mirror_reverse
    (h.congr (Link.IsotopicB.refl _) rightTrefoil_isotopic_reverse (Link.IsotopicB.refl _))
  exact ⟨hc.1, h.not_isotopic_unknot_of_leftTrefoil, hc.2,
    fun hi => h.not_isotopic_unknot_of_leftTrefoil (Link.isotopic_toSphere_iff.1 hi),
    (sliceGenus_eq_zero_of_concordant_unknot hc.2).2⟩

/-- **Twice the figure-eight knot is trivial up to concordance.**  The figure-eight knot is
isotopic to its reversed mirror image, so every connected sum of the figure-eight knot with
itself is concordant to the unknot, in `ℝ³` and in the three-sphere: up to concordance the
figure-eight knot is its own inverse for the connected sum. -/
theorem concordant_figureEight_sum_unknot :
    (∃ J, IsConnectedSum figureEight figureEight J) ∧
      ∀ J, IsConnectedSum figureEight figureEight J →
        Concordant J unknot ∧ Concordant J.toSphere unknot.toSphere :=
  ⟨exists_isConnectedSum figureEight figureEight, fun _ h =>
    concordant_unknot_of_isConnectedSum_mirror_reverse
      (h.congr (Link.IsotopicB.refl _) figureEight_isotopic_mirror_reverse (Link.IsotopicB.refl _))⟩

/-! ### The connected sum and the group of concordance classes -/

/-- **The connected sum respects concordance.**  If the knots `K₁`, `K₁'` of the three-sphere
are concordant and the knots `K₂`, `K₂'` are concordant, then every connected sum of `K₁` and
`K₂` is concordant to every connected sum of `K₁'` and `K₂'`: the connected sum induces an
operation on the concordance classes. -/
theorem concordant_of_isSphereConnectedSum
    {K₁ K₁' K₂ K₂' K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : Concordant K₁ K₁') (h₂ : Concordant K₂ K₂') (h : IsSphereConnectedSum K₁ K₂ K)
    (h' : IsSphereConnectedSum K₁' K₂' K') : Concordant K K' :=
  IsSphereConnectedSum.concordant h₁ h₂ h h'

/-- **The concordance group.**  The concordance classes of the knots of the three-sphere form an
abelian group under the operation induced by the connected sum: there are an abelian group `G`
and a surjection `c` from the knots onto `G` such that two knots have the same image exactly when
they are concordant, the image of every connected sum of two knots is the sum of their images,
the image of the unknot is zero, and the image of the reversed mirror image of a knot of `ℝ³` is
the negative of the image of the knot. -/
theorem exists_concordanceGroup :
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      Function.Surjective c ∧ (∀ K K', c K = c K' ↔ Concordant K K') ∧
        (∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → c K = c K₁ + c K₂) ∧
        c unknot.toSphere = 0 ∧
        ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          c k.mirror.reverse.toSphere = -c k.toSphere :=
  exists_addCommGroup_concordant

/-! ### Knots that are not concordant to the unknot -/

/-- **The torus knots `T(p, q)` with `p, q ≥ 2` are not concordant to the unknot**; in
particular the trefoil `T(3, 2)` is not.  Rasmussen's invariant takes the same value on
concordant knots; it is additive under connected sum, so it vanishes on the unknot, which is a
connected sum of itself with itself; and it is `(p - 1) (q - 1) > 0` on the positive diagram of
the torus knot, the closure of the braid `(σ₁ ⋯ σ_{q-1}) ^ p`. -/
theorem not_concordant_torusKnot_unknot {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    ¬ Concordant (torusKnot (p : ℤ) (q : ℤ) h) unknot.toSphere := by
  intro hc
  obtain ⟨P, o, hd, hpl, hcomp, hpos, hn, hO⟩ :=
    exists_isDiagramOfSphere_torusKnot_isPositive (by omega : 1 ≤ p) hq h
  obtain ⟨Q, oQ, hQ⟩ := Diagram.PD.exists_isDiagramOfSphere_link unknot.toSphere
  have hU : IsSphereConnectedSum unknot.toSphere unknot.toSphere unknot.toSphere :=
    ⟨unknot, unknot, unknot, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      isConnectedSum_unknot_right unknot⟩
  have h0 : KhovanovB.rasmussenS Q oQ = 0 := by
    have h2 := KhovanovB.rasmussenS_of_isSphereConnectedSum hU hQ hQ hQ
    linarith
  have hs := KhovanovB.rasmussenS_of_isPositive o hpl hcomp hpos
  have he := KhovanovB.rasmussenS_eq_of_concordant hc hd hQ
  rw [hs, hn, hO, h0] at he
  have hmul : (q - 1) * 2 ≤ (q - 1) * p := Nat.mul_le_mul_left _ hp
  have hz : (((q - 1) * p : ℕ) : ℤ) = (q : ℤ) - 1 := by linarith
  have hz' : (q - 1) * p + 1 = q := by omega
  omega

/-- **The right-handed trefoil is not concordant to the unknot.**  It is the torus knot
`T(3, 2)`, whose invariant `s` is `2`, while concordant knots have the same invariant and the
unknot has invariant `0`.  So concordance in the three-sphere is not the trivial relation, and
by `concordant_squareKnot_unknot` it is neither isotopy. -/
theorem not_concordant_rightTrefoil_unknot :
    ¬ Concordant rightTrefoil.toSphere unknot.toSphere := fun hc =>
  not_concordant_torusKnot_unknot (p := 3) (q := 2) (by norm_num) (by norm_num) (by decide)
    ((TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).symm.concordant.trans hc)

end Knot
