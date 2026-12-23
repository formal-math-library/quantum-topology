/-
Tests of the relation "is the result of surgery along a framed link, given by its solid tori":
the empty link, the link of the cores, the identity, the dual link, uniqueness of the result,
and the surgery of the clasp.
-/
import Canon.Clasper.FramedSurgery
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.HopfClasp
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Clasper.SurgeryUnique
import Canon.Lemmas.Clasper.YTreeCompare
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tests for surgery along framed solid tori

* Along the empty family the results of the surgery are the oriented manifolds which receive an
  orientation-preserving smooth bijection from the given one; without boundary this is a
  diffeomorphism, and for a compact manifold a homeomorphism.
* Without boundary the map of a surgery is a diffeomorphism of the complement of the link onto an
  open set.
* The cores of the solid tori of a surgery are the components of a link in the manifold.
* The solid tori of a surgery are embedded with their boundaries and disjoint.
* The identity presents no surgery along a non-empty link.
* For a tube of a link in an oriented 3-manifold, the manifolds presented as results of the
  surgery along its solid tori are the results of the oriented Dehn surgery along the tube with
  coefficient `0 / 1` (`Canon.Lemmas.Clasper.FramedDehn`); on a closed oriented 3-manifold a
  result exists and is closed.
* The map of a surgery carries the complement of the link onto the complement of the cores of
  the new solid tori, the dual link; and the surgery along the dual link gives the manifold
  back (`Canon.Lemmas.Clasper.DualSurgery`).
* The new solid tori have period `2π` in their first coordinate, and the result of a surgery on
  a Hausdorff manifold without boundary is Hausdorff (`Canon.Lemmas.Clasper.SurgeryHausdorff`).
* The image of a result under an orientation-preserving diffeomorphism is a result again.
* Two presentations of a manifold as the result of a surgery on itself along the same solid tori
  differ by a diffeomorphism of the manifold (`Canon.Lemmas.Clasper.SurgeryUnique`).
* Along the solid tori of the framed link of a graph clasper two such presentations by maps
  which are the identity outside compact subsets of a neighbourhood of the clasper differ by a
  diffeomorphism which is the identity outside such a subset.
* Surgery along the framed link of a strict tree clasper with at most one node gives the
  manifold back, in every oriented Hausdorff manifold and for every system of solid tori, by a
  map which is the identity outside a compact subset of the neighbourhood of the clasper
  (`Canon.Lemmas.Clasper.YTreeCompare`).
* The surgery map of the clasp, `Clasper.claspSurgery` of `Canon.Lemmas.Clasper.HopfClasp`,
  presents `ℝ × ℂ` as the result of surgery on itself along the two clasped standard solid tori,
  the framed Hopf link of an edge of a clasper; it fixes the origin and carries a point next to
  the second core to a point next to the first core.
-/

namespace Clasper

open scoped Manifold ContDiff

section FramedSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'} {ι : Type*}

/-- Surgery along the empty link changes nothing: its results are the oriented manifolds that
receive a smooth bijection from the given one which preserves orientation. -/
theorem isFramedSurgery_iff_of_isEmpty [IsEmpty ι] (κ : ι → ℝ × ℂ → M) (f : M → M')
    (ν : ι → ℝ × ℂ → M') :
    IsFramedSurgery o κ o' f ν ↔
      ContMDiff I I' ∞ f ∧ Function.Bijective f ∧ o.Preserves o' f := by
  have hc : GraphClasper.tubeCores κ = ∅ := by simp [GraphClasper.tubeCores]
  have ht : IsFramedTubes o κ :=
    ⟨inferInstance, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  simp only [IsFramedSurgery, ht, IsTubeRegluing, hc, Set.compl_empty, contMDiffOn_univ,
    Set.injOn_univ, Set.mem_univ, forall_true_left, IsEmpty.forall_iff, true_and, Set.image_univ,
    Set.iUnion_of_empty, Set.union_empty, Set.range_eq_univ, and_true, Function.Bijective,
    Manifold.Orientation.Preserves]
  tauto

/-- A surgery is done along a link: the cores of its solid tori, listed in some order, are the
components of a link in the manifold, closed curves which are smooth, immersed, simple and
pairwise disjoint. -/
theorem IsFramedSurgery.exists_link [IsManifold I ∞ M] [T2Space M] {κ : ι → ℝ × ℂ → M}
    {f : M → M'} {ν : ι → ℝ × ℂ → M'} (h : IsFramedSurgery o κ o' f ν) :
    ∃ (c : ℕ) (e : Fin c ≃ ι) (L : Knot.Link I M c), ∀ j t, L j t = κ (e j) (t, 0) :=
  h.1.exists_link

/-- The solid tori along which a surgery is done are embedded with their boundaries: together
they are the image of an embedding of a disjoint union of closed solid tori `S¹ × D²`.  So they
touch neither each other nor themselves. -/
theorem IsFramedSurgery.exists_isEmbedding_solidTori [T2Space M] {κ : ι → ℝ × ℂ → M} {f : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : IsFramedSurgery o κ o' f ν) :
    ∃ e : (Σ _ : ι, Circle × Metric.closedBall (0 : ℂ) 1) → M, Topology.IsEmbedding e ∧
      ∀ x t w, e ⟨x, Circle.exp t, w⟩ = κ x (t, w) := by
  have : Finite ι := h.1.1
  have hw (w : Metric.closedBall (0 : ℂ) 1) : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have hexp (z : Circle) : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  have hval (x : ι) (t : ℝ) (w : Metric.closedBall (0 : ℂ) 1) :
      κ x (Complex.arg (Circle.exp t), w) = κ x (t, w) :=
    (h.1.apply_eq_iff (hw w) (hw w)).2 ⟨rfl, rfl, by rw [hexp, Circle.coe_exp]⟩
  refine ⟨fun p => κ p.1 (Complex.arg p.2.1, p.2.2), ?_, hval⟩
  refine (Continuous.isClosedEmbedding (continuous_sigma fun x => ?_) ?_).isEmbedding
  · have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : Metric.closedBall (0 : ℂ) 1 → _)) :=
      IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        isLocalHomeomorph_circleExp.isOpenMap⟩ .id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    refine Continuous.congr ?_ fun p => (hval x p.1 p.2).symm
    refine (h.1.2.1 x).continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun p => ?_
    exact ⟨Set.mem_univ _, p.2.2⟩
  · rintro ⟨x, z, w⟩ ⟨x', z', w'⟩ he
    have he' : κ x (Complex.arg z, w) = κ x' (Complex.arg z', w') := he
    obtain ⟨rfl, h2, h3⟩ := (h.1.apply_eq_iff (hw w) (hw w')).1 he'
    rw [hexp, hexp] at h3
    rw [Subtype.ext h2, Circle.ext h3]

/-- The identity does not present a Hausdorff manifold as the result of a surgery on itself
along a non-empty link: the exchange of the angular coordinates would carry the core of a solid
torus to one point of the new solid torus. -/
theorem not_isFramedSurgery_id [T2Space M] [Nonempty ι] (κ ν : ι → ℝ × ℂ → M) :
    ¬ IsFramedSurgery o κ o id ν := by
  rintro ⟨hκ, -, -, -, hνs, -, -, -, -, hswap⟩
  obtain ⟨x⟩ := ‹Nonempty ι›
  have hconst : ∀ t : ℝ, κ x (t, 0) = ν x (0, 0) := by
    intro t
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      exact ⟨le_rfl, zero_le_one⟩
    have hF : ContinuousWithinAt (fun r : ℝ => κ x (t, (r : ℂ))) (Set.Ioo 0 1) 0 := by
      have h1 : ContinuousOn (fun r : ℝ => κ x (t, (r : ℂ))) (Set.Icc 0 1) := by
        refine (hκ.2.1 x).continuousOn.comp
          (continuous_const.prodMk Complex.continuous_ofReal).continuousOn fun r hr => ?_
        refine ⟨Set.mem_univ _, ?_⟩
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
        exact hr.2
      exact (h1.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono Set.Ioo_subset_Icc_self
    have hG' : ContinuousOn
        (fun r : ℝ => ν x ((0 : ℝ), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (Set.Ioo (-1) 1) := by
      refine (hνs x).continuousOn.comp ?_ ?_
      · have h1 : Continuous fun r : ℝ =>
            ((0 : ℝ), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
          continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
        exact h1.continuousOn
      · intro r hr
        refine ⟨Set.mem_univ _, ?_⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          mul_one, Real.norm_eq_abs, abs_lt]
        exact hr
    have h2 := (hG'.continuousWithinAt (x := 0) ⟨by norm_num, by norm_num⟩).mono
      (fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) => ⟨by linarith [hr.1], hr.2⟩ :
        Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (-1) 1)
    have heq : ∀ r ∈ Set.Ioo (0 : ℝ) 1, κ x (t, (r : ℂ)) =
        ν x ((0 : ℝ), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      intro r hr
      have h3 := hswap x t 0 r hr
      simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, neg_zero, id] using h3
    have h5 := tendsto_nhds_unique_of_eventuallyEq hF h2
      (Filter.eventually_of_mem self_mem_nhdsWithin heq)
    simpa using h5
  have h0 := ((hκ.apply_eq_iff (by simp) (by simp)).1
    ((hconst 0).trans (hconst Real.pi).symm)).2.2
  rw [Complex.exp_pi_mul_I] at h0
  norm_num at h0

/-- Surgery does not change the complement of the link: the map of a surgery carries the
complement of the cores onto the complement of the cores of the new solid tori. -/
theorem IsFramedSurgery.image_compl_tubeCores {κ : ι → ℝ × ℂ → M} {f : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : IsFramedSurgery o κ o' f ν) :
    f '' (GraphClasper.tubeCores κ)ᶜ = (GraphClasper.tubeCores ν)ᶜ :=
  h.image_compl_tubeCores_eq

/-- The first coordinate of a new solid torus is an angle: the new solid tori have period `2π`
in it, so that each is an open solid torus `S¹ × int D²` in the result and its core is a closed
curve. -/
theorem IsFramedSurgery.newTube_periodic {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}
    (h : IsFramedSurgery o κ o' f ν) (x : ι) (s : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    ν x (s + 2 * Real.pi, v) = ν x (s, v) := by
  obtain ⟨-, -, -, -, -, -, hνinj, -⟩ := h
  have hmem : ∀ a : ℝ, ((a, v) : ℝ × ℂ) ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 :=
    fun a => ⟨Set.mem_univ _, mem_ball_zero_iff.2 hv⟩
  exact (hνinj x x _ (hmem _) _ (hmem _)).2
    ⟨rfl, rfl, exp_mul_I_eq_of_sub_eq (k := 1) (by push_cast; ring)⟩

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' 1 M''] {o'' : Manifold.Orientation I'' M''}

/-- The result of a surgery is determined only up to orientation-preserving diffeomorphism: the
image of a result under such a diffeomorphism, with the composed maps, is a result again. -/
theorem IsFramedSurgery.comp_diffeomorph [T2Space M] {κ : ι → ℝ × ℂ → M} {f : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : IsFramedSurgery o κ o' f ν) (Ψ : M' ≃ₘ^∞⟮I', I''⟯ M'')
    (hΨ : o'.Preserves o'' Ψ) :
    IsFramedSurgery o κ o'' (Ψ ∘ f) fun x => Ψ ∘ ν x := by
  obtain ⟨hκ, hf, hinj, hor, hν, hνor, hνinj, hcore, hcover, hswap⟩ := h
  have hc : IsClosed (GraphClasper.tubeCores κ) := hκ.isCompact_tubeCores.isClosed
  have hΨd : ∀ y, MDifferentiableAt I' I'' Ψ y := fun y =>
    Ψ.contMDiff.mdifferentiable (by simp) y
  have hball : IsOpen ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine ⟨hκ, Ψ.contMDiff.comp_contMDiffOn hf, Ψ.injective.comp_injOn hinj, fun p hp => ?_,
    fun x => Ψ.contMDiff.comp_contMDiffOn (hν x), fun x q hq => ?_,
    fun x x' q hq q' hq' => Ψ.injective.eq_iff.trans (hνinj x x' q hq q' hq'),
    fun x s => ?_, ?_, fun x t φ r hr => congrArg Ψ (hswap x t φ r hr)⟩
  · exact (hΨ (f p)).comp (hor p hp) (hΨd _)
      ((hf.contMDiffAt (hc.isOpen_compl.mem_nhds hp)).mdifferentiableAt (by simp))
  · exact (hΨ (ν x q)).comp (hνor x q hq) (hΨd _)
      (((hν x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
  · rintro ⟨p, hp, hps⟩
    exact hcore x s ⟨p, hp, Ψ.injective hps⟩
  · have h1 : (Ψ ∘ f) '' (GraphClasper.tubeCores κ)ᶜ ∪
        ⋃ x, (Ψ ∘ ν x) '' ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) =
        Ψ '' (f '' (GraphClasper.tubeCores κ)ᶜ ∪
          ⋃ x, ν x '' ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) := by
      rw [Set.image_union, Set.image_iUnion, Set.image_comp]
      simp only [Set.image_comp]
    rw [h1, hcover, Set.image_univ]
    exact Set.range_eq_univ.2 Ψ.surjective

end FramedSurgery

section WithoutBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {o' : Manifold.Orientation I' M'} {ι : Type*} {κ : ι → ℝ × ℂ → M} {f : M → M'}
  {ν : ι → ℝ × ℂ → M'}

/-- On a manifold without boundary, as in the sources, the results of surgery along the empty link
are the images under orientation-preserving diffeomorphisms. -/
theorem isFramedSurgery_iff_diffeomorph [I.Boundaryless] [IsEmpty ι] :
    IsFramedSurgery o κ o' f ν ↔ ∃ Φ : M ≃ₘ^∞⟮I, I'⟯ M', ⇑Φ = f ∧ o.Preserves o' Φ := by
  rw [isFramedSurgery_iff_of_isEmpty]
  refine ⟨fun ⟨hf, hb, ho⟩ => ?_, ?_⟩
  · exact ⟨(ho.isLocalDiffeomorph hf).diffeomorphOfBijective hb, rfl, ho⟩
  · rintro ⟨Φ, rfl, ho⟩
    exact ⟨Φ.contMDiff, Φ.bijective, ho⟩

/-- On a Hausdorff manifold without boundary the map of a surgery is a diffeomorphism of the
complement of the link onto an open set. -/
theorem IsFramedSurgery.isLocalDiffeomorphOn [I.Boundaryless] [T2Space M]
    (h : IsFramedSurgery o κ o' f ν) :
    IsLocalDiffeomorphOn I I' ∞ f (GraphClasper.tubeCores κ)ᶜ ∧
      Set.InjOn f (GraphClasper.tubeCores κ)ᶜ ∧ IsOpen (f '' (GraphClasper.tubeCores κ)ᶜ) := by
  have hc := h.1.isCompact_tubeCores.isClosed.isOpen_compl
  have hl : IsLocalDiffeomorphOn I I' ∞ f (GraphClasper.tubeCores κ)ᶜ := fun p =>
    (h.2.2.2.1 p p.2).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' _)
      (Filter.eventually_of_mem (hc.mem_nhds p.2) fun y hy => h.2.1.contMDiffAt (hc.mem_nhds hy))
  refine ⟨hl, h.2.2.1, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [← hl.isLocalHomeomorphOn.map_nhds_eq hp]
  exact Filter.image_mem_map (hc.mem_nhds hp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- On a compact manifold, which may have a boundary, the results of surgery along the empty link
are homeomorphic to it. -/
theorem IsFramedSurgery.isHomeomorph [CompactSpace M] [T2Space M'] [IsEmpty ι]
    (h : IsFramedSurgery o κ o' f ν) : IsHomeomorph f := by
  rw [isFramedSurgery_iff_of_isEmpty] at h
  exact isHomeomorph_iff_continuous_bijective.2 ⟨h.1.continuous, h.2.1⟩

end WithoutBoundary

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {ι : Type*} {o : Manifold.Orientation 𝓘(ℝ, E) M} {κ ν ν' : ι → ℝ × ℂ → M} {f f' : M → M}

/-- The result of a surgery is determined by the framed link.  If `f`, `ν` and `f'`, `ν'` both
present a Hausdorff manifold without boundary as the result of the surgery on itself along the
solid tori `κ`, then `f'` is `f` followed by a diffeomorphism of the manifold. -/
theorem IsFramedSurgery.exists_diffeomorph (h : IsFramedSurgery o κ o f ν)
    (h' : IsFramedSurgery o κ o f' ν') :
    ∃ g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p :=
  IsTubeExchange.exists_diffeomorph h.1.isCompact_tubeCores.isClosed
    (fun x t _ hw0 hw => h.1.notMem_tubeCores x t hw0 hw.le) h.2 h'.2

/-- Along the solid tori of the framed link of a graph clasper the result of the surgery is
unique.  If `f`, `ν` and `f'`, `ν'` both present a Hausdorff manifold without boundary as the
result of the surgery on itself along a system `κ` of solid tori of a graph clasper for `γ`, and
`f` and `f'` are the identity outside compact subsets of the neighbourhood `N` of the clasper,
then a diffeomorphism of the manifold which is the identity outside a compact subset of `N`
carries `f p` to `f' p` for every point `p` of `γ`. -/
theorem GraphClasper.IsSurgeryTube.exists_diffeomorph_of_isFramedSurgery {γ : Set M}
    {G : GraphClasper o γ} {N : Set M} {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube N κ) (h : IsFramedSurgery o κ o f ν) (h' : IsFramedSurgery o κ o f' ν')
    {K K' : Set M} (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p) :
    ∃ (g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (C : Set M), IsCompact C ∧ C ⊆ N ∧
      (∀ p, p ∉ C → g p = p) ∧ ∀ p ∈ γ, g (f p) = f' p :=
  hκ.exists_diffeomorph_of_isTubeExchange h.2 h'.2 hK hKN hfK hK' hKN' hfK'

end Unique

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {ι : Type*} {o : Manifold.Orientation 𝓘(ℝ, E) M} {o' : Manifold.Orientation 𝓘(ℝ, E') M'}
  {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}

/-- The result of a surgery on a Hausdorff manifold is Hausdorff, for manifolds without boundary:
the new solid tori are glued in along whole circles, and no point of a new core is doubled
(`Canon.Lemmas.Clasper.SurgeryHausdorff`). -/
theorem IsFramedSurgery.t2Space_result (h : IsFramedSurgery o κ o' f ν) : T2Space M' :=
  h.t2Space

/-- Surgery along the dual link gives the manifold back.  If `f` and the new solid tori `ν x`
present `M'` as the result of the surgery on a Hausdorff manifold `M` along the solid tori
`κ x`, the manifolds being without boundary, then the new solid tori, shrunk to half their
radius, are framed solid tori in `M'` around the dual link, and `M` is the result of the surgery
along them: it is presented by the inverse `g` of `f` on the complement of the dual link and by
the solid tori `κ x`, shrunk and turned over (`Canon.Lemmas.Clasper.DualSurgery`). -/
theorem IsFramedSurgery.exists_dual (h : IsFramedSurgery o κ o' f ν) :
    ∃ g : M' → M, (∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = p) ∧
      IsFramedSurgery o' (fun x q => ν x (q.1, (1 / 2 : ℝ) • q.2)) o g
        fun x q => κ x (-q.1, (starRingEnd ℂ) ((1 / 2 : ℝ) • q.2)) :=
  h.exists_isFramedSurgery_dual

end Boundaryless

section Dehn

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y}
  {oN : Manifold.Orientation (𝓡 3) N} {L : Knot.Link (𝓡 3) Y n}

/-- Surgery along a framed link is Dehn surgery with an integral coefficient.  Let `T` be a tube
of a link in an oriented Hausdorff 3-manifold; its parallels frame the link.  The oriented
3-manifolds which some map and some new solid tori present as the result of the surgery along
the solid tori of `T` are the results of the oriented Dehn surgery along `T` with coefficient
`0 / 1` on every component, the surgery in which the parallels of `T` bound the meridian discs
of the new solid tori; these are Hausdorff manifolds. -/
theorem exists_isFramedSurgery_iff_isOrientedDehnSurgery (T : Knot.Tube L) :
    (∃ (f : Y → N) (ν : Fin n → ℝ × ℂ → N), IsFramedSurgery oY (fun i => T i) oN f ν) ↔
      Manifold3.IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oN :=
  (isOrientedDehnSurgery_iff_exists_isFramedSurgery T).symm

end Dehn

/-- The result of a surgery exists.  For every tube of a link in a closed oriented 3-manifold
which preserves orientation there is a closed oriented 3-manifold which a map and new solid tori
present as the result of the surgery along the solid tori of the tube. -/
theorem exists_isFramedSurgery_of_tube (Y : BordismB.ClosedOrientedManifold 3) {n : ℕ}
    {L : Knot.Link (𝓡 3) Y.carrier n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation Y.orientation) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (f : Y.carrier → N.carrier)
      (ν : Fin n → ℝ × ℂ → N.carrier),
      IsFramedSurgery Y.orientation (fun i => T i) N.orientation f ν := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery Y T hT
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨f, ν, h⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hN
  exact ⟨N, f, ν, h⟩

/-- Example (the clasp).  The map `Clasper.claspSurgery` and the solid tori `Clasper.claspNu`
present `ℝ × ℂ` itself as the result of surgery along the two clasped standard solid tori
`stdTube` and `stdFlip false ∘ stdTube`, the framed Hopf link of an edge; and this is not the
trivial presentation: the map is not the identity.  In values: the two cores pass through the
points `(0, 3)` and `(0, 11/5)`; the map fixes the origin, and it carries the point at distance
`1/8000` from `(0, 11/5)` on the second core to the point at distance `1/1600` from `(0, 3)` on
the first core. -/
theorem isFramedSurgery_claspSurgery :
    IsFramedSurgery stdOr (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube)
        stdOr claspSurgery claspNu ∧ claspSurgery ≠ id ∧
      stdTube (0, 0) = (0, 3) ∧ stdFlip false (stdTube (0, 0)) = (0, 11 / 5) ∧
      claspSurgery (0, 0) = (0, 0) ∧
      claspSurgery (0, 11 / 5 - 1 / 8000) = (0, 3 - 1 / 1600) := by
  have hemp : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F :=
    fun _ => ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp⟩
  have h : IsFramedSurgery stdOr
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) stdOr
      claspSurgery claspNu :=
    ⟨(isSurgeryTube_edgeTree ∅ hemp).isFramedTubes, isTubeRegluing_of_t2 claspSurgery_spec.2⟩
  have h0 : stdTube (0, 0) = (0, 3) := by
    simp only [stdTube]
    refine Prod.ext (by simp) (Complex.ext ?_ ?_)
    · simp
      norm_num
    · simp
  refine ⟨h, fun hid => ?_, h0, ?_, ?_, ?_⟩
  · rw [hid] at h
    exact not_isFramedSurgery_id _ _ h
  · rw [h0]
    simp only [stdFlip]
    refine Prod.ext (by simp) (Complex.ext ?_ ?_)
    · simp
      norm_num
    · simp
  · refine claspSurgery_of_re_le (by simp) fun t w hw hw0 => ?_
    obtain ⟨-, h2, h3⟩ := stdTube_coords t w
    rw [hw0] at h2 h3
    have hre := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)).1
    have hcs := Real.sin_sq_add_cos_sq t
    simp only [Complex.zero_re, Complex.zero_im] at h2 h3
    nlinarith [sq_nonneg (2 + w.re / 20)]
  · have h1 := claspSurgery_stdFlip_stdTube (r := 1 / 400) (by norm_num) (by norm_num) 0 0
    have h2 : stdFlip false
        (stdTube (0, ((1 / 400 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) =
        (0, 11 / 5 - 1 / 8000) := by
      simp only [stdFlip, stdTube]
      refine Prod.ext (by simp) (Complex.ext ?_ ?_)
      · simp
        norm_num
      · simp
    have h3 : stdTube
        (0, -5 * (((1 / 400 : ℝ) : ℂ) * Complex.exp (-(((0 : ℝ) : ℂ) * Complex.I)))) =
        (0, 3 - 1 / 1600) := by
      simp only [stdTube]
      refine Prod.ext (by simp) (Complex.ext ?_ ?_)
      · simp
        norm_num
      · simp
    rw [h2, h3] at h1
    exact h1

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Surgery along the framed link of a strict tree clasper with at most one node, that is of an
edge between two disk-leaves or of a node joined to three disk-leaves, gives the manifold back:
in every oriented Hausdorff manifold, for every such clasper and every system `κ` of solid tori
around its framed link, in the neighbourhood `N` of the clasper, the manifold itself is a result
of the surgery along `κ`, presented by a map which is the identity outside a compact subset of
`N`. -/
theorem exists_isFramedSurgery_of_isTree {G : GraphClasper o γ} (hT : G.IsTree) (hS : G.IsStrict)
    (hn : G.numNodes ≤ 1) {N : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube N κ) :
    ∃ (f : M → M) (ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsFramedSurgery o κ o f ν := by
  obtain ⟨f, ν, hK, hex⟩ := hκ.exists_isTubeExchange_of_isTree hT hS hn
  exact ⟨f, ν, hK, hκ.isFramedTubes, hex⟩

end

end Clasper
