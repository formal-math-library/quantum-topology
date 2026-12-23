/-
Checks for singular links of a pattern.
-/
import Canon.Clasper.SingularLink
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Clasper.StrandFan
import Canon.Knot.FiniteType.Sanity

namespace Clasper

namespace SingularLink

namespace Sanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c k : ℕ}
  {P : Fin a × Bool → M}

/-! ### The double points are read off the curves -/

/-- A singular link is determined by its curves: two singular links of one pattern with the same
arcs and closed curves have the same set of double points, and are equal. -/
theorem eq_of_curves_eq {γ γ' : SingularLink I M P c} (h : γ.curves = γ'.curves) : γ = γ' :=
  ext h

/-- Each double point is the image of exactly two points of the source: there are two parameters
standing for different points such that the parameters mapped to the double point are those
standing for one of these two points. -/
theorem exists_pair_of_mem_doublePoints (γ : SingularLink I M P c) {p : M}
    (hp : p ∈ γ.doublePoints) :
    ∃ x y, ¬ SameParam x y ∧ ∀ z, γ.curves z = p ↔ SameParam z x ∨ SameParam z y := by
  obtain ⟨x, y, hs, hx, hy⟩ := (γ.mem_doublePoints p).1 hp
  refine ⟨x, y, hs, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · rcases γ.sameParam_of_eq z x y (hz.trans hx.symm) (hx.trans hy.symm) with h | h | h
    · exact Or.inl h
    · exact absurd h hs
    · exact Or.inr h
  · rintro (h | h)
    · exact (γ.curves_eq_of_sameParam _ _ h).trans hx
    · exact (γ.curves_eq_of_sameParam _ _ h).trans hy

/-- A point that is the image of one point of the source only is not a double point. -/
theorem notMem_doublePoints_of_forall (γ : SingularLink I M P c) (x : CurveParam a c)
    (h : ∀ y, γ.curves y = γ.curves x → SameParam y x) : γ.curves x ∉ γ.doublePoints := by
  intro hp
  obtain ⟨y, z, hs, hy, hz⟩ := (γ.mem_doublePoints _).1 hp
  exact hs ((h y hy).trans (h z hz).symm)

/-- At a double point the two strands are not tangent: neither velocity is a multiple of the
other. -/
theorem velocity_ne_smul (γ : SingularLink I M P c) {x y : CurveParam a c} (hs : ¬ SameParam x y)
    (h : γ.curves x = γ.curves y) (r : ℝ) :
    velocity I γ.curves x ≠ r • velocity I γ.curves y := by
  intro hv
  have hli := γ.linearIndependent_velocity x y hs h
  rw [LinearIndependent.pair_iff] at hli
  have h0 := hli 1 (-r) (by rw [one_smul, neg_smul, hv, add_neg_cancel])
  exact one_ne_zero h0.1

/-- The closed curves of a singular link have period `2π`. -/
theorem curves_add_two_pi (γ : SingularLink I M P c) (j : Fin c) (s : ℝ) :
    γ.curves (Sum.inr (j, s + 2 * Real.pi)) = γ.curves (Sum.inr (j, s)) :=
  γ.curves_eq_of_sameParam _ _ (sameParam_add_two_pi j s)

/-! ### The pattern -/

/-- The pattern of a singular link places the end points of the arcs on the boundary. -/
theorem pattern_mem_boundary' (γ : SingularLink I M P c) (e : Fin a × Bool) :
    P e ∈ I.boundary M :=
  γ.pattern_mem_boundary e

/-- There is no singular link of a pattern that places two end points at the same point. -/
theorem isEmpty_of_not_injective (hP : ¬ Function.Injective P) :
    IsEmpty (SingularLink I M P c) :=
  ⟨fun γ => hP γ.pattern_injective⟩

/-- There is no singular link of a pattern that places an end point off the boundary. -/
theorem isEmpty_of_notMem_boundary (e : Fin a × Bool) (hP : P e ∉ I.boundary M) :
    IsEmpty (SingularLink I M P c) :=
  ⟨fun γ => hP (γ.pattern_mem_boundary e)⟩

/-- A singular link in a manifold without boundary has no arcs: it is a family of closed
curves. -/
theorem arcs_eq_zero [BoundarylessManifold I M] (γ : SingularLink I M P c) : a = 0 :=
  γ.arcs_eq_zero_of_boundaryless

/-- The double points are interior points of the manifold: a singular link meets the boundary
in the end points of its arcs only, and these are placed at different points. -/
theorem doublePoints_subset_interior (γ : SingularLink I M P c) :
    (γ.doublePoints : Set M) ⊆ I.interior M :=
  fun _ hp => γ.doublePoint_mem_interior hp

/-- Two different points of the source that are mapped to the boundary have different
images. -/
theorem sameParam_of_mem_boundary (γ : SingularLink I M P c) {x y : CurveParam a c}
    (h : γ.curves x = γ.curves y) (hx : γ.curves x ∈ I.boundary M) : SameParam x y := by
  by_contra hs
  have hd := γ.doublePoint_mem_interior ((γ.mem_doublePoints _).2 ⟨x, y, hs, rfl, h.symm⟩)
  rw [← ModelWithCorners.compl_boundary] at hd
  exact hd hx

/-! ### Links are the singular links without double points -/

/-- A singular link is a link of its pattern exactly when it has no double points. -/
theorem exists_link_iff' (γ : SingularLink I M P c) :
    (∃ L : Link I M P c, L.curves = γ.curves) ↔ γ.doublePoints.card = 0 := by
  rw [Finset.card_eq_zero]
  exact γ.exists_link_iff

/-- Every link of a pattern is a singular link of that pattern without double points, and only
one. -/
theorem existsUnique_of_link (L : Link I M P c) :
    ∃! γ : SingularLink I M P c, γ.curves = L.curves ∧ γ.doublePoints = ∅ :=
  ⟨ofLink L, ⟨rfl, rfl⟩, fun _ h => ext h.1⟩

/-- Different links are different singular links. -/
theorem ofLink_injective : Function.Injective (ofLink : Link I M P c → SingularLink I M P c) :=
  fun _ _ h => Link.curves_injective (congrArg SingularLink.curves h)

/-- A singular link with a double point is not a link: it identifies two different points of
the source. -/
theorem not_exists_link_of_mem (γ : SingularLink I M P c) {p : M} (hp : p ∈ γ.doublePoints) :
    ¬ ∃ L : Link I M P c, L.curves = γ.curves := by
  rw [γ.exists_link_iff]
  intro h
  rw [h] at hp
  exact absurd hp (Finset.notMem_empty _)

/-! ### Closed curves: singular links with numbered double points -/

/-- Without arcs, in a manifold without boundary, the singular links with `k` double points are
the singular links of `Knot.MarkedSingularLink` with `k` numbered double points, with the numbering
forgotten: closed curves are the curves of one exactly when they are the curves of the other. -/
theorem exists_iff_exists_knot [BoundarylessManifold I M] (P₀ : Fin 0 × Bool → M)
    (f : Fin c → ℝ → M) (k : ℕ) :
    (∃ γ : SingularLink I M P₀ c,
        (∀ j s, γ.curves (Sum.inr (j, s)) = f j s) ∧ γ.doublePoints.card = k) ↔
      ∃ K : Knot.MarkedSingularLink I M c k, ∀ j s, K j s = f j s := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨K, hK⟩ := γ.exists_knot
    exact ⟨K, fun j s => (hK j s).trans (hγ j s)⟩
  · rintro ⟨K, hK⟩
    exact ⟨ofKnot K, fun j s => (curves_ofKnot K j s).trans (hK j s), card_doublePoints_ofKnot K⟩

/-- The double points of a singular link with numbered double points, regarded as a singular
link of the pattern without arcs, are its numbered double points. -/
theorem mem_doublePoints_ofKnot' [BoundarylessManifold I M] {P₀ : Fin 0 × Bool → M}
    (K : Knot.MarkedSingularLink I M c k) (p : M) :
    p ∈ (ofKnot (P₀ := P₀) K).doublePoints ↔ p ∈ Knot.MarkedSingularLink.Sanity.doublePoints K := by
  rw [mem_doublePoints_ofKnot, Knot.MarkedSingularLink.Sanity.doublePoints_eq_range]
  rfl

/-! ### The centre of an unfolding -/

/-- The singular links on which the Vassiliev–Goussarov filtration is built are singular links
of the pattern: in a Hausdorff smooth manifold the centre `F 0` of an unfolding over `ℝ ^ k`, in
the sense of `Clasper.Link.vassilievFiltration.IsUnfolding`, is a singular link of the pattern of
its end points, with exactly `k` double points, the images of the marked parameters. -/
theorem exists_of_isUnfolding [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M}
    {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true)) :
    ∃ γ : SingularLink I M P c, γ.curves = F 0 ∧ γ.doublePoints.card = k ∧
      ∀ p, p ∈ γ.doublePoints ↔ ∃ l, F 0 (A l) = p :=
  ⟨ofUnfolding hF hP, rfl, card_doublePoints_ofUnfolding hF hP,
    fun p => mem_doublePoints_ofMarked _ _ _ _ _ _ _ _ _ p⟩

/-! ### Components -/

/-- The component of an interval of the source is the image of that interval. -/
theorem mem_component_inl (γ : SingularLink I M P c) (i : Fin a) (p : M) :
    p ∈ γ.component (Sum.inl i) ↔ ∃ t : Icc (0 : ℝ) 1, γ.curves (Sum.inl (i, t)) = p :=
  Iff.rfl

/-- The component of a circle of the source is the image of that circle. -/
theorem mem_component_inr (γ : SingularLink I M P c) (j : Fin c) (p : M) :
    p ∈ γ.component (Sum.inr j) ↔ ∃ s : ℝ, γ.curves (Sum.inr (j, s)) = p :=
  Iff.rfl

/-- The components of a singular link cover its image. -/
theorem iUnion_component (γ : SingularLink I M P c) : ⋃ n, γ.component n = range γ.curves := by
  ext p
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨n | n, t, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨⟨i, t⟩ | ⟨j, s⟩, rfl⟩
    · exact ⟨Sum.inl i, t, rfl⟩
    · exact ⟨Sum.inr j, s, rfl⟩

/-- The two end points of an arc lie on the component of that arc. -/
theorem pattern_mem_component (γ : SingularLink I M P c) (e : Fin a × Bool) :
    P e ∈ γ.component (Sum.inl e.1) :=
  ⟨_, γ.curves_endPoint e⟩

/-- The whole closed curve is its component: half a turn does not suffice to describe it, since
the component contains the point at every angle. -/
theorem curves_inr_mem_component (γ : SingularLink I M P c) (j : Fin c) (s : ℝ) :
    γ.curves (Sum.inr (j, s)) ∈ γ.component (Sum.inr j) :=
  ⟨s, rfl⟩

/-- A point that lies on two different components is a double point. -/
theorem mem_doublePoints_of_mem_component (γ : SingularLink I M P c) {m n : Fin a ⊕ Fin c}
    (hmn : m ≠ n) {p : M} (hm : p ∈ γ.component m) (hn : p ∈ γ.component n) :
    p ∈ γ.doublePoints := by
  refine (γ.mem_doublePoints p).2 ?_
  rcases m with i | j <;> rcases n with i' | j'
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨t', ht'⟩ := hn
    exact ⟨_, _, fun h => hmn (congrArg Sum.inl (Prod.mk.inj (sameParam_inl_inl.1 h)).1), ht,
      ht'⟩
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨s, hs⟩ := hn
    exact ⟨_, _, not_sameParam_inl_inr, ht, hs⟩
  · obtain ⟨s, hs⟩ := hm
    obtain ⟨t, ht⟩ := hn
    exact ⟨_, _, not_sameParam_inr_inl, hs, ht⟩
  · obtain ⟨s, hs⟩ := hm
    obtain ⟨s', hs'⟩ := hn
    exact ⟨_, _, fun h => hmn (congrArg Sum.inr (sameParam_inr_inr.1 h).1), hs, hs'⟩

/-- The components of a link are pairwise disjoint. -/
theorem disjoint_component_ofLink (L : Link I M P c) {m n : Fin a ⊕ Fin c} (hmn : m ≠ n) :
    Disjoint ((ofLink L).component m) ((ofLink L).component n) := by
  rw [Set.disjoint_left]
  intro p hm hn
  have hp := mem_doublePoints_of_mem_component (ofLink L) hmn hm hn
  rw [doublePoints_ofLink] at hp
  exact absurd hp (Finset.notMem_empty _)

/-! ### The ambient manifold -/

/-- Each component of a singular link is a compact subset of the ambient manifold: the image of
an interval, or of one period of a closed curve. -/
theorem isCompact_component (γ : SingularLink I M P c) (n : Fin a ⊕ Fin c) :
    IsCompact (γ.component n) := by
  rcases n with i | j
  · exact isCompact_range (γ.arc_contMDiff i).continuous
  · have h : (fun s : ℝ => γ.curves (Sum.inr (j, s))) '' Icc 0 (0 + 2 * Real.pi) =
        range fun s : ℝ => γ.curves (Sum.inr (j, s)) :=
      Function.Periodic.image_Icc (fun s => curves_add_two_pi γ j s) (by positivity) 0
    show IsCompact (range fun s : ℝ => γ.curves (Sum.inr (j, s)))
    rw [← h]
    exact isCompact_Icc.image (γ.circle_contMDiff j).continuous

/-- The set of points of a singular link is a closed subset of the ambient manifold, which is
Hausdorff. -/
theorem isClosed_range_curves (γ : SingularLink I M P c) : IsClosed (range γ.curves) := by
  have := γ.t2Space
  rw [← iUnion_component]
  exact (isCompact_iUnion fun n => isCompact_component γ n).isClosed

/-- Smoothness does not depend on the chart: read in any chart of the atlas of the ambient
manifold, a closed curve of a singular link is a smooth curve of the model space near each of its
points in the domain of the chart. -/
theorem contMDiffAt_chart_comp (γ : SingularLink I M P c) {e : OpenPartialHomeomorph M H}
    (he : e ∈ atlas H M) (j : Fin c) {s : ℝ} (hs : γ.curves (Sum.inr (j, s)) ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t => e (γ.curves (Sum.inr (j, t)))) s := by
  have := γ.isManifold
  exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hs).comp s
    ((γ.circle_contMDiff j) s)

/-- A charted space whose charts are not smoothly compatible carries no singular link, of any
pattern: the plane with a second chart bent along a line has none. -/
theorem isEmpty_kinkedPlane (P : Fin a × Bool → KinkedPlane) :
    IsEmpty (SingularLink 𝓘(ℝ, ℝ × ℝ) KinkedPlane P c) :=
  ⟨fun γ => KinkedPlane.not_isManifold γ.isManifold⟩

/-- A smooth manifold short of the Hausdorff axiom carries no singular link, of any pattern: the
product of the line with two origins and the line has none. -/
theorem isEmpty_twoOriginLine_prod (P : Fin a × Bool → TwoOriginLine × ℝ) :
    IsEmpty (SingularLink (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) (TwoOriginLine × ℝ)
      P c) :=
  ⟨fun γ => TwoOriginLine.not_t2Space_prod γ.t2Space⟩

end General

/-! ### The figure-eight curve, a singular knot with one double point -/

section FigureEight

/-- The plane figure-eight curve `s ↦ (sin s, sin s cos s, 0)` of Euclidean space, as a singular
link with one closed curve and no arcs. -/
noncomputable def figureEight :
    SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofKnot Knot.MarkedSingularLink.Sanity.lemniscate

/-- The curve of the figure-eight singular knot. -/
theorem figureEight_curves (s : ℝ) :
    figureEight.curves (Sum.inr (0, s)) = !₂[Real.sin s, Real.sin s * Real.cos s, 0] :=
  Knot.MarkedSingularLink.Sanity.lemniscate_apply 0 s

/-- The figure-eight singular knot has exactly one double point, the origin, which the curve
passes at the angles `0` and `π`. -/
theorem doublePoints_figureEight : figureEight.doublePoints = {0} := by
  ext p
  rw [figureEight, mem_doublePoints_ofKnot, Finset.mem_singleton]
  have h0 : ∀ l : Fin 1, Knot.MarkedSingularLink.Sanity.lemniscate
      (Knot.MarkedSingularLink.Sanity.lemniscate.branch l true).1
      (Knot.MarkedSingularLink.Sanity.lemniscate.branch l true).2 = 0 := by
    intro l
    rw [Knot.MarkedSingularLink.Sanity.lemniscate_branch,
      Knot.MarkedSingularLink.Sanity.lemniscate_apply]
    ext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨l, rfl⟩
    exact h0 l
  · rintro rfl
    exact ⟨0, h0 0⟩

/-- The figure-eight curve passes the origin at the angles `0` and `π`, which are different
points of the circle. -/
theorem figureEight_zero_pi :
    figureEight.curves (Sum.inr (0, 0)) = figureEight.curves (Sum.inr (0, Real.pi)) ∧
      ¬ SameParam (Sum.inr (0, 0) : CurveParam 0 1) (Sum.inr (0, Real.pi)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [figureEight_curves, figureEight_curves]
    simp
  · obtain ⟨-, n, hn⟩ := sameParam_inr_inr.1 h
    have hpi := Real.pi_pos
    have h1 : (2 * (n : ℝ) + 1) * Real.pi = 0 := by
      simp only at hn
      linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
      omega
    · exact hpi.ne' h2

/-- The figure-eight singular knot is not a knot. -/
theorem not_exists_link_figureEight :
    ¬ ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (fun e : Fin 0 × Bool => e.1.elim0) 1, L.curves = figureEight.curves :=
  not_exists_link_of_mem figureEight
    (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ figureEight.doublePoints by
      rw [doublePoints_figureEight]
      exact Finset.mem_singleton_self _)

/-- In the 3-sphere, the unit sphere of `ℝ⁴`, there are singular links with two closed curves
and any number `k` of double points. -/
theorem exists_card_doublePoints_sphere (k : ℕ) :
    ∃ γ : SingularLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (fun e : Fin 0 × Bool => e.1.elim0) 2, γ.doublePoints.card = k := by
  obtain ⟨K, -, -⟩ := Knot.MarkedSingularLink.Sanity.exists_isUnsignedResolution_sphere k
  exact ⟨ofKnot K, card_doublePoints_ofKnot K⟩

/-! ### Closed curves that are not singular links -/

/-- The astroid `s ↦ (cos³ s, sin³ s, 0)` is not a singular knot: it is not an immersion, its
velocity vanishes at `s = 0`. -/
theorem not_exists_astroid (P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ γ : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) P₀ 1,
      ∀ s, γ.curves (Sum.inr (0, s)) = !₂[Real.cos s ^ 3, Real.sin s ^ 3, 0] := by
  rintro ⟨γ, hγ⟩
  obtain ⟨K, hK⟩ := γ.exists_knot
  exact Knot.MarkedSingularLink.Sanity.not_singularLink_astroid
    ⟨_, K, fun t => (hK 0 t).trans (hγ t)⟩

/-- Two unit circles of a plane that touch in one point are not a singular link: at the common
point the two strands are tangent. -/
theorem not_exists_kissing (P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ γ : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) P₀ 2,
      ∀ j s, γ.curves (Sum.inr (j, s)) = if j = 0 then !₂[Real.cos s, Real.sin s, 0]
        else !₂[2 + Real.cos s, Real.sin s, 0] := by
  rintro ⟨γ, hγ⟩
  obtain ⟨K, hK⟩ := γ.exists_knot
  exact Knot.MarkedSingularLink.Sanity.not_singularLink_kissing
    ⟨_, K, fun i t => (hK i t).trans (hγ i t)⟩

/-- The lifted three-leaved rose `s ↦ (sin (3s/2) cos (s/2), sin (3s/2) sin (s/2), sin 3s)` is
not a singular knot: it passes through the origin at three different angles, a triple point. -/
theorem not_exists_rose (P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ γ : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) P₀ 1,
      ∀ s, γ.curves (Sum.inr (0, s)) = !₂[Real.sin (3 * s / 2) * Real.cos (s / 2),
        Real.sin (3 * s / 2) * Real.sin (s / 2), Real.sin (3 * s)] := by
  rintro ⟨γ, hγ⟩
  obtain ⟨K, hK⟩ := γ.exists_knot
  exact Knot.MarkedSingularLink.Sanity.not_singularLink_rose ⟨_, K, fun t => (hK 0 t).trans (hγ t)⟩

/-- The closed curve `s ↦ (cos s, sin s, sin s |sin s|)`, embedded and continuously
differentiable with nowhere vanishing velocity, is not a singular knot: it is not smooth. -/
theorem not_exists_roughCircle (P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ γ : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) P₀ 1,
      ∀ s, γ.curves (Sum.inr (0, s)) = !₂[Real.cos s, Real.sin s, Real.sin s * |Real.sin s|] := by
  rintro ⟨γ, hγ⟩
  obtain ⟨K, hK⟩ := γ.exists_knot
  exact Knot.MarkedSingularLink.Sanity.not_singularLink_roughCircle
    ⟨_, K, fun t => (hK 0 t).trans (hγ t)⟩

end FigureEight

/-! ### Two strands that cross once, a singular string link -/

section Strands

/-- The pattern of two strands in the thickened plane `ℂ × [0, 1]`: the strand `0` runs from the
bottom to the top over the origin, and the strand `1` from the point over `-1/2` at the bottom
to the point over `1/2` at the top. -/
noncomputable def strandPattern : Fin 2 × Bool → ℂ × unitInterval :=
  fun e => ((if e.1 = 0 then (0 : ℂ) else if e.2 then 1 / 2 else -1 / 2),
    (if e.2 then (1 : unitInterval) else 0))

/-- The coincidences of the two crossed strands, in terms of the two marked parameters. -/
theorem strandFamily_zero_eq_iff (x y : CurveParam 2 0) :
    strandFamily 0 x = strandFamily 0 y ↔ SameParam x y ∨ ∃ l b,
      SameParam x (branchParam strandA strandB l b) ∧
        SameParam y (branchParam strandA strandB l !b) := by
  rw [eq_iff_branchParam (fun u => strandFamily_eq_iff u) 0 x y]
  simp only [Pi.zero_apply, true_and]

/-- The two marked parameters of the crossed strands are different points. -/
theorem strandMark_injective (l l' : Fin 1) (b b' : Bool)
    (h : SameParam (branchParam strandA strandB l b) (branchParam strandA strandB l' b')) :
    l = l' ∧ b = b' := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  cases b <;> cases b'
  · rfl
  · have h1 := (Prod.mk.inj (sameParam_inl_inl.1 h)).1
    exact absurd h1 (by decide)
  · have h1 := (Prod.mk.inj (sameParam_inl_inl.1 h)).1
    exact absurd h1 (by decide)
  · rfl

/-- Two strands in the thickened plane that cross once: the vertical segment over the origin and
the strand over the path `t ↦ t - 1/2`, which meet at the height `1/2` over the origin.  This is
the centre of the family `Clasper.strandFamily`, whose other members are string links of the
same pattern. -/
noncomputable def crossedStrands :
    SingularLink (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) strandPattern 0 :=
  ofMarked (strandFamily 0) strandA strandB
    (fun i => (contMDiff_strandFamily i).comp (contMDiff_const.prodMk contMDiff_id))
    (fun j => j.elim0) (velocity_strandFamily_ne_zero 0)
    (show IsProper (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily 0) from isProper_graphSystem _)
    (fun i => by
      obtain ⟨L, hL⟩ := exists_link_strandFamily true
      refine ⟨?_, ?_⟩
      · rw [← (strandFamily_ends _ i).1, ← hL]
        exact L.arc_zero i
      · rw [← (strandFamily_ends _ i).2, ← hL]
        exact L.arc_one i)
    (exists_link_strandFamily true).choose.pattern_injective
    strandFamily_zero_eq_iff strandMark_injective
    (fun l => Knot.linearIndependent_pair_of_three (by
      rw [strandFamily_frame_eq]
      exact linearIndependent_strandFrame))

/-- The arcs of the crossed strands: the vertical segment over the origin and the graph of
`t ↦ t - 1/2`. -/
theorem crossedStrands_curves (i : Fin 2) (t : unitInterval) :
    crossedStrands.curves (Sum.inl (i, t)) =
      ((if i = 0 then (0 : ℂ) else (((t : ℝ) - 1 / 2 : ℝ) : ℂ)), t) := by
  show strandFamily 0 (Sum.inl (i, t)) = _
  rw [strandFamily_inl]
  refine Prod.ext ?_ rfl
  fin_cases i
  · rfl
  · show crossingStrand _ 1 (t : ℝ) = _
    rw [crossingStrand_one]
    simp

/-- The crossed strands have exactly one double point, the point of height `1/2` over the
origin. -/
theorem doublePoints_crossedStrands : crossedStrands.doublePoints = {((0 : ℂ), halfTime)} := by
  ext p
  have key : p ∈ crossedStrands.doublePoints ↔ ∃ l, strandFamily 0 (strandA l) = p :=
    mem_doublePoints_ofMarked _ _ _ _ _ _ _ _ _ p
  rw [key, Finset.mem_singleton]
  have h0 : ∀ l : Fin 1, strandFamily 0 (strandA l) = ((0 : ℂ), halfTime) := by
    intro l
    show strandFamily 0 (Sum.inl (1, halfTime)) = _
    rw [strandFamily_inl]
    refine Prod.ext ?_ rfl
    exact ((crossingStrand_zero_eq_one_iff _ _).2 ⟨rfl, rfl⟩).symm
  constructor
  · rintro ⟨l, rfl⟩
    exact h0 l
  · rintro rfl
    exact ⟨0, h0 0⟩

/-- The crossed strands are not a string link. -/
theorem not_exists_link_crossedStrands :
    ¬ ∃ L : Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) strandPattern 0,
      L.curves = crossedStrands.curves :=
  not_exists_link_of_mem crossedStrands
    (show ((0 : ℂ), halfTime) ∈ crossedStrands.doublePoints by
      rw [doublePoints_crossedStrands]
      exact Finset.mem_singleton_self _)

/-- Pushing the strand `1` off the vertical segment to either side gives string links of the
pattern of the crossed strands: the two ways of removing the double point. -/
theorem exists_link_strandPattern (b : Bool) :
    ∃ L : Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) strandPattern 0,
      L.curves = strandFamily fun _ => if b then 1 else -1 :=
  exists_link_strandFamily b

/-- The component of the strand `0` of the crossed strands is the vertical segment over the
origin. -/
theorem component_crossedStrands_zero :
    crossedStrands.component (Sum.inl 0) = {p | p.1 = 0} := by
  ext p
  rw [mem_component_inl]
  constructor
  · rintro ⟨t, rfl⟩
    rw [crossedStrands_curves]
    rfl
  · intro hp
    refine ⟨p.2, ?_⟩
    rw [crossedStrands_curves]
    exact Prod.ext hp.symm rfl

/-- The component of the strand `1` of the crossed strands is the graph of `t ↦ t - 1/2`. -/
theorem component_crossedStrands_one :
    crossedStrands.component (Sum.inl 1) = {p | p.1 = (((p.2 : ℝ) - 1 / 2 : ℝ) : ℂ)} := by
  ext p
  rw [mem_component_inl]
  constructor
  · rintro ⟨t, rfl⟩
    rw [crossedStrands_curves]
    simp
  · intro hp
    refine ⟨p.2, ?_⟩
    rw [crossedStrands_curves]
    exact Prod.ext (by simpa using hp.symm) rfl

/-- The two components of the crossed strands are different, and they meet in the double
point. -/
theorem inter_component_crossedStrands :
    crossedStrands.component (Sum.inl 0) ≠ crossedStrands.component (Sum.inl 1) ∧
      crossedStrands.component (Sum.inl 0) ∩ crossedStrands.component (Sum.inl 1) =
        {((0 : ℂ), halfTime)} := by
  rw [component_crossedStrands_zero, component_crossedStrands_one]
  have hinter : {p : ℂ × unitInterval | p.1 = 0} ∩ {p | p.1 = (((p.2 : ℝ) - 1 / 2 : ℝ) : ℂ)} =
      {((0 : ℂ), halfTime)} := by
    ext p
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      have h3 : ((p.2 : ℝ) - 1 / 2 : ℝ) = 0 := by exact_mod_cast h2.symm
      exact Prod.ext h1 (Subtype.ext (by show (p.2 : ℝ) = 1 / 2; linarith))
    · rintro rfl
      refine ⟨rfl, ?_⟩
      show (0 : ℂ) = (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ)
      simp
  refine ⟨fun h => ?_, hinter⟩
  have h1 : ((0 : ℂ), (0 : unitInterval)) ∈ {p : ℂ × unitInterval | p.1 = 0} := rfl
  rw [h] at h1
  have h2 : (0 : ℂ) = (((0 : ℝ) - 1 / 2 : ℝ) : ℂ) := h1
  have h3 : (0 : ℝ) = (0 : ℝ) - 1 / 2 := by exact_mod_cast h2
  norm_num at h3

/-- The image of the crossed strands is connected: its two different components lie in one
connected component of the image. -/
theorem isConnected_range_crossedStrands : IsConnected (range crossedStrands.curves) := by
  rw [← iUnion_component]
  have hc : ∀ i : Fin 2, IsConnected (crossedStrands.component (Sum.inl i)) := fun i =>
    isConnected_range (crossedStrands.arc_contMDiff i).continuous
  have hU : ⋃ n, crossedStrands.component n =
      crossedStrands.component (Sum.inl 0) ∪ crossedStrands.component (Sum.inl 1) := by
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n | n, hn⟩
      · fin_cases n
        · exact Or.inl hn
        · exact Or.inr hn
      · exact n.elim0
    · rintro (h | h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
  rw [hU]
  refine IsConnected.union ?_ (hc 0) (hc 1)
  rw [inter_component_crossedStrands.2]
  exact singleton_nonempty _

/-! ### Strands that are not singular string links -/

/-- Three strands through one point are not a singular link, whatever their directions: the
strands over the lines `t ↦ (t - 1/2) v i` all pass through the point of height `1/2` over the
origin, which would be a triple point. -/
theorem not_exists_tripleCrossing (v : Fin 3 → ℂ) (P : Fin 3 × Bool → ℂ × unitInterval) :
    ¬ ∃ γ : SingularLink (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) P 0,
      γ.curves = graphSystem (fanStrand (fun t => t - 1 / 2) v) := by
  rintro ⟨γ, hγ⟩
  have h : ∀ i, γ.curves (Sum.inl (i, halfTime)) = ((0 : ℂ), halfTime) := by
    intro i
    rw [hγ, graphSystem_inl]
    refine Prod.ext ?_ rfl
    show ((halfTime : ℝ) - 1 / 2) • v i = 0
    rw [show ((halfTime : ℝ) - 1 / 2) = 0 by show (1 / 2 : ℝ) - 1 / 2 = 0; norm_num, zero_smul]
  rcases γ.sameParam_of_eq (Sum.inl (0, halfTime)) (Sum.inl (1, halfTime))
      (Sum.inl (2, halfTime)) ((h 0).trans (h 1).symm) ((h 1).trans (h 2).symm) with h1 | h1 | h1
  · exact absurd (Prod.mk.inj (sameParam_inl_inl.1 h1)).1 (by decide)
  · exact absurd (Prod.mk.inj (sameParam_inl_inl.1 h1)).1 (by decide)
  · exact absurd (Prod.mk.inj (sameParam_inl_inl.1 h1)).1 (by decide)

/-- Two strands that touch are not a singular link: the strands over the paths
`t ↦ (t - 1/2)² v i` meet at the height `1/2` over the origin, where both are vertical. -/
theorem not_exists_tangentStrands (v : Fin 2 → ℂ) (P : Fin 2 × Bool → ℂ × unitInterval) :
    ¬ ∃ γ : SingularLink (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) P 0,
      γ.curves = graphSystem (fanStrand (fun t => (t - 1 / 2) ^ 2) v) := by
  rintro ⟨γ, hγ⟩
  have hhalf : ((halfTime : ℝ) - 1 / 2) = 0 := by
    show (1 / 2 : ℝ) - 1 / 2 = 0
    norm_num
  have h : ∀ i, γ.curves (Sum.inl (i, halfTime)) = ((0 : ℂ), halfTime) := by
    intro i
    rw [hγ, graphSystem_inl]
    refine Prod.ext ?_ rfl
    show ((halfTime : ℝ) - 1 / 2) ^ 2 • v i = 0
    rw [hhalf]
    simp
  have hd : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2) 0 (halfTime : ℝ) := by
    have h1 := ((hasDerivAt_id' (halfTime : ℝ)).sub_const (1 / 2)).fun_pow 2
    rw [hhalf] at h1
    simpa using h1
  have hs : ¬ SameParam (Sum.inl (0, halfTime) : CurveParam 2 0) (Sum.inl (1, halfTime)) :=
    fun h1 => absurd (Prod.mk.inj (sameParam_inl_inl.1 h1)).1 (by decide)
  have hli := γ.linearIndependent_velocity _ _ hs ((h 0).trans (h 1).symm)
  rw [hγ, velocity_fanStrand hd, velocity_fanStrand hd, zero_smul, zero_smul] at hli
  exact absurd (hli.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Two strands that start from one point are not a singular link of any pattern: the strands
over the paths `t ↦ t v i` have the same initial point, and a pattern places the end points at
different points. -/
theorem not_exists_commonEnd (v : Fin 2 → ℂ) (P : Fin 2 × Bool → ℂ × unitInterval) :
    ¬ ∃ γ : SingularLink (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) P 0,
      γ.curves = graphSystem (fanStrand (fun t => t) v) := by
  rintro ⟨γ, hγ⟩
  have h : ∀ i, P (i, false) = ((0 : ℂ), (0 : unitInterval)) := by
    intro i
    rw [← γ.arc_zero i, hγ, graphSystem_inl]
    refine Prod.ext ?_ rfl
    show ((0 : unitInterval) : ℝ) • v i = 0
    simp
  have h1 := γ.pattern_injective ((h 0).trans (h 1).symm)
  exact absurd (Prod.mk.inj h1).1 (by decide)

end Strands

end Sanity

end SingularLink

end Clasper
