import Canon.AlgebraicTopology.FactorizationHomology.Basic.Sanity
import Canon.AlgebraicTopology.FactorizationHomology.DiscNerve
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Manifold.ThickeningDiffeomorph
import Canon.Lemmas.Skein.PlanarAnnulus.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Tests for the category of discs

* `OrientedMfld.discNerve`: its objects are the disjoint unions of finitely many copies of `ℝⁿ`:
  `ℝⁿ`, the empty manifold and `ℝⁿ ⊔ ℝⁿ` are objects, the point with the opposite orientation is
  not. A connected object is homeomorphic to `ℝⁿ`, so that no closed manifold of positive
  dimension is an object, and neither is the open annulus of the plane, although four open discs
  cover it. It is full in `Mfld_n^{or,t}`: an edge lies in it as soon as its two ends do, and
  every orientation-preserving embedding between two objects is an edge of it; the objects and
  morphisms of the ordinary category `Disc n` are vertices and edges of it. Its mapping spaces
  are the spaces `Emb^or`: two embeddings are the faces of a triangle with an identity as third
  face exactly when an isotopy joins them, so that on the line two triangles with the same outer
  edges can have different long edges, which does not happen in the nerve of a category. It is
  a quasicategory.
-/

namespace OrientedMfld.DiscNerveSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Manifold Topology SimplicialCategory
open scoped ContDiff

variable {n : ℕ}

/-- The simplicial category beneath `Mfld_n^{or,t}`: its mapping objects are the singular
complexes of the spaces `Emb^or(M, N)`. -/
abbrev SCat (n : ℕ) : Type 1 :=
  ForgetEnrichment SSet.{0} (TransportEnrichment TopCat.toSSet.{0} (OrientedMfld n))

/-- An oriented manifold as an object of the simplicial category. -/
noncomputable abbrev obj (M : OrientedMfld n) : SCat n := ForgetEnrichment.of _ M

/-- An orientation-preserving embedding as a morphism of the simplicial category: a vertex of
the singular complex of `Emb^or(M, N)`. -/
noncomputable def homOf {M N : OrientedMfld n} (f : M ⟶ N) : obj M ⟶ obj N :=
  (homEquiv' (obj M) (obj N)).symm (TopCat.toSSetObj₀Equiv.symm f)

/-- The vertex of the mapping object that a morphism `homOf f` stands for is the point `f` of
`Emb^or(M, N)`. -/
theorem homEquiv'_homOf {M N : OrientedMfld n} (f : M ⟶ N) :
    homEquiv' (obj M) (obj N) (homOf f) = TopCat.toSSetObj₀Equiv.symm f :=
  Equiv.apply_symm_apply _ _

/-- The identity embedding is the identity of the simplicial category. -/
theorem homOf_id (N : OrientedMfld n) : homOf (𝟙 N) = 𝟙 (obj N) := by
  refine (homEquiv' (obj N) (obj N)).symm_apply_eq.2 ?_
  rw [CoherentNerve.homEquiv'_id]
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change _ = (TopCat.toSSet.map (eId TopCat N)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit)
  rw [hs]
  rfl

/-- The vertex of `Mfld_n^{or,t}` of an oriented manifold. -/
noncomputable def vertex (M : OrientedMfld n) : (nerve n) _⦋0⦌ :=
  (CoherentNerve.ofNerve (SCat n)).app (op ⦋0⦌) (nerveEquiv.symm (obj M))

/-- The edge of `Mfld_n^{or,t}` of an orientation-preserving embedding. -/
noncomputable def edge {M N : OrientedMfld n} (f : M ⟶ N) : (nerve n) _⦋1⦌ :=
  (CoherentNerve.ofNerve (SCat n)).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOf f))

/-- The vertex of an oriented manifold stands for this manifold. -/
theorem nerveObj_vertex (M : OrientedMfld n) : nerveObj (vertex M) = M :=
  rfl

/-- The edge of an embedding starts at the vertex of its source. -/
theorem edge_obj_zero {M N : OrientedMfld n} (f : M ⟶ N) : (edge f).obj ⟨⟨0⟩⟩ = M :=
  rfl

/-- The edge of an embedding ends at the vertex of its target. -/
theorem edge_obj_one {M N : OrientedMfld n} (f : M ⟶ N) : (edge f).obj ⟨⟨1⟩⟩ = N :=
  rfl

/-- The origin of the edge of an embedding is the vertex of its source. -/
theorem δ_one_edge {M N : OrientedMfld n} (f : M ⟶ N) : (nerve n).δ 1 (edge f) = vertex M :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (SCat n)) (1 : Fin 2)
    (ComposableArrows.mk₁ (homOf f))).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The end of the edge of an embedding is the vertex of its target. -/
theorem δ_zero_edge {M N : OrientedMfld n} (f : M ⟶ N) : (nerve n).δ 0 (edge f) = vertex N :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (SCat n)) (0 : Fin 2)
    (ComposableArrows.mk₁ (homOf f))).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- A simplex of `Mfld_n^{or,t}` lies in `Disc_n^{or,t}` exactly when each of its vertices is a
disjoint union of finitely many copies of `ℝⁿ`. -/
theorem mem_discNerve_iff {m : ℕ} (σ : (nerve n) _⦋m⦌) :
    σ ∈ (discNerve n).obj (op ⦋m⦌) ↔ ∀ i : Fin (m + 1), IsDiscUnion (σ.obj ⟨⟨i⟩⟩) :=
  ⟨fun h i => h (SimplexCategory.const _ _ i), fun h v => h (v.toOrderHom 0)⟩

/-- The objects of `Disc_n^{or,t}` are the disjoint unions of finitely many copies of `ℝⁿ`. -/
theorem vertex_mem_discNerve_iff (M : OrientedMfld n) :
    vertex M ∈ (discNerve n).obj (op ⦋0⦌) ↔ IsDiscUnion M :=
  (mem_discNerve_iff _).trans ⟨fun h => h 0, fun h i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact h⟩

/-- The disc `ℝⁿ` is an object of `Disc_n^{or,t}`. -/
theorem vertex_euclidean_mem (n : ℕ) : vertex (euclidean n) ∈ (discNerve n).obj (op ⦋0⦌) :=
  (vertex_mem_discNerve_iff _).2 ⟨1, fun _ => 𝟙 _, fun i j h => (h (Subsingleton.elim i j)).elim,
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨0, y, rfl⟩⟩

/-- The empty manifold, the union of no copies of `ℝⁿ`, is an object of `Disc_n^{or,t}`. -/
theorem vertex_unit_mem (n : ℕ) :
    vertex (𝟙_ (OrientedMfld n)) ∈ (discNerve n).obj (op ⦋0⦌) :=
  (vertex_mem_discNerve_iff _).2 ⟨0, fun i => i.elim0, fun i => i.elim0,
    Set.eq_univ_of_forall fun y => Empty.elim y⟩

/-- The inclusion of the first part of a disjoint union of oriented manifolds. -/
noncomputable def inl (M N : OrientedMfld n) : M ⟶ M ⊗ N :=
  ⟨SmoothMfld.homMk (N := M.toSmoothMfld.sum N.toSmoothMfld) Sum.inl IsOpenEmbedding.inl fun x =>
    ⟨SmoothMfld.inlPartialDiffeomorph M.toSmoothMfld N.toSmoothMfld x, Set.mem_univ x,
      fun _ _ => rfl⟩, fun x => by
    have h : SmoothMfld.jacobianSign (M := M.toSmoothMfld)
        (N := M.toSmoothMfld.sum N.toSmoothMfld) Sum.inl x = 1 := by
      unfold SmoothMfld.jacobianSign
      erw [mfderiv_sumInl (p := Sum.inl x)]
      exact (congrArg _ LinearMap.det_id).trans sign_one
    exact (mul_one _).symm.trans (congrArg _ h.symm)⟩

/-- The inclusion of the second part of a disjoint union of oriented manifolds. -/
noncomputable def inr (M N : OrientedMfld n) : N ⟶ M ⊗ N :=
  ⟨SmoothMfld.homMk (N := M.toSmoothMfld.sum N.toSmoothMfld) Sum.inr IsOpenEmbedding.inr fun x =>
    ⟨SmoothMfld.inrPartialDiffeomorph M.toSmoothMfld N.toSmoothMfld x, Set.mem_univ x,
      fun _ _ => rfl⟩, fun x => by
    have h : SmoothMfld.jacobianSign (M := N.toSmoothMfld)
        (N := M.toSmoothMfld.sum N.toSmoothMfld) Sum.inr x = 1 := by
      unfold SmoothMfld.jacobianSign
      erw [mfderiv_sumInr]
      exact (congrArg _ LinearMap.det_id).trans sign_one
    exact (mul_one _).symm.trans (congrArg _ h.symm)⟩

/-- The source's example: `ℝⁿ ⊔ ℝⁿ` with the standard orientation is an object of
`Disc_n^{or,t}`. -/
theorem vertex_euclidean_tensor_mem (n : ℕ) :
    vertex (euclidean n ⊗ euclidean n) ∈ (discNerve n).obj (op ⦋0⦌) := by
  refine (vertex_mem_discNerve_iff _).2 ⟨2, ![inl _ _, inr _ _], fun i j h => ?_,
    Set.eq_univ_of_forall ?_⟩
  · refine Set.disjoint_left.2 ?_
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Sum.inr_ne_inl hy
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Sum.inl_ne_inr hy
    · exact (h rfl).elim
  · rintro (x | x)
    · exact Set.mem_iUnion.2 ⟨0, x, rfl⟩
    · exact Set.mem_iUnion.2 ⟨1, x, rfl⟩

/-- The point `ℝ⁰` with the orientation of sign `-1`. -/
noncomputable def negPoint : OrientedMfld 0 where
  toSmoothMfld := SmoothMfld.euclidean 0
  orientation := ⟨fun _ => -1, fun _ => by decide, fun _ => IsLocallyConstant.of_discrete _⟩

/-- The copies of `ℝⁿ` carry the standard orientation: the point with the opposite orientation
is an oriented `0`-manifold that is not an object of `Disc_0^{or,t}`. -/
theorem vertex_negPoint_not_mem : vertex negPoint ∉ (discNerve 0).obj (op ⦋0⦌) := by
  rintro h
  obtain ⟨k, ι, -, hc⟩ := (vertex_mem_discNerve_iff _).1 h
  have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ ⋃ i, Set.range (ι i).1 := hc ▸ Set.mem_univ _
  obtain ⟨i, x, -⟩ := Set.mem_iUnion.1 h0
  have h1 : (-1 : SignType) = 1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0)
      (N := SmoothMfld.euclidean 0) (ι i).1 x := (ι i).2 x
  have h2 : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0)
      (N := SmoothMfld.euclidean 0) (ι i).1 x = 1 := by
    unfold SmoothMfld.jacobianSign
    exact (congrArg _ (LinearMap.det_eq_one_of_subsingleton
      (M := EuclideanSpace ℝ (Fin 0)) _)).trans sign_one
  rw [h2] at h1
  exact absurd h1 (by decide)

/-! ### Manifolds that are not objects -/

/-- Each disc of a disjoint union of discs is open and closed in the union. -/
theorem isClopen_range {M : OrientedMfld n} {k : ℕ} (ι : Fin k → (euclidean n ⟶ M))
    (hd : Pairwise fun i j => Disjoint (Set.range (ι i).1) (Set.range (ι j).1))
    (hc : ⋃ i, Set.range (ι i).1 = Set.univ) (i : Fin k) : IsClopen (Set.range (ι i).1) := by
  have hopen : ∀ j, IsOpen (Set.range (ι j).1) := fun j => (ι j).1.2.1.isOpen_range
  have hcompl : (Set.range (ι i).1)ᶜ = ⋃ j ∈ {j | j ≠ i}, Set.range (ι j).1 := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ y : y ∈ ⋃ i, Set.range (ι i).1)
      exact ⟨j, fun hji => hy (hji ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ hy
      exact Set.disjoint_left.1 (hd hji) hj hy
  exact ⟨isOpen_compl_iff.1 (hcompl ▸ isOpen_biUnion fun j _ => hopen j), hopen i⟩

/-- A connected object of `Disc_n^{or,t}` is a single disc: it is homeomorphic to `ℝⁿ`. -/
theorem nonempty_homeomorph_of_vertex_mem (M : OrientedMfld n) [ConnectedSpace M.carrier]
    (h : vertex M ∈ (discNerve n).obj (op ⦋0⦌)) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ M.carrier) := by
  obtain ⟨k, ι, hd, hc⟩ := (vertex_mem_discNerve_iff _).1 h
  obtain ⟨p⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ p : p ∈ ⋃ i, Set.range (ι i).1)
  have huniv : Set.range (ι i).1 = Set.univ := (isClopen_range ι hd hc i).eq_univ ⟨_, hi⟩
  exact ⟨(ι i).1.2.1.toIsEmbedding.toHomeomorphOfSurjective (Set.range_eq_univ.1 huniv)⟩

/-- Closed manifolds are excluded: a nonempty compact oriented manifold of positive dimension,
such as a circle, is not an object of `Disc_n^{or,t}`. -/
theorem vertex_not_mem_of_compactSpace [NeZero n] (M : OrientedMfld n) [CompactSpace M.carrier]
    [Nonempty M.carrier] : vertex M ∉ (discNerve n).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨k, ι, hd, hc⟩ := (vertex_mem_discNerve_iff _).1 h
  obtain ⟨p⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ p : p ∈ ⋃ i, Set.range (ι i).1)
  have hcomp : IsCompact (Set.univ : Set (euclidean n).carrier) :=
    (ι i).1.2.1.toIsEmbedding.isCompact_iff.2 (by
      rw [Set.image_univ]
      exact (isClopen_range ι hd hc i).1.isCompact)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h0 => by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h0
      simp at h1⟩⟩
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ hcomp

/-- The open annulus of the plane between the circles of radius `1/2` and `1`. -/
abbrev OpenAnnulus : Type := {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 < ‖x‖ ∧ ‖x‖ < 1}

/-- The open annulus is homeomorphic to the open neighbourhood of radius `1/3` of the unit
circle of the complex plane, by `x ↦ (4/3) x`. -/
noncomputable def openAnnulusHomeomorph :
    OpenAnnulus ≃ₜ Metric.thickening (1 / 3 : ℝ) (Metric.sphere (0 : ℂ) 1) :=
  (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
    (Homeomorph.smulOfNeZero (4 / 3 : ℝ) (by norm_num))).subtype
    (q := fun z => z ∈ Metric.thickening (1 / 3 : ℝ) (Metric.sphere (0 : ℂ) 1)) fun x => by
      have hn : ‖(4 / 3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm x‖ = 4 / 3 * ‖x‖ := by
        rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      change (1 / 2 < ‖x‖ ∧ ‖x‖ < 1) ↔
        (4 / 3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm x ∈
          Metric.thickening (1 / 3 : ℝ) (Metric.sphere (0 : ℂ) 1)
      rw [Complex.thickening_sphere_zero_one, Set.mem_ofPred_eq, hn, abs_lt]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The open annulus is not simply connected. -/
theorem not_simplyConnectedSpace_openAnnulus : ¬ SimplyConnectedSpace OpenAnnulus := fun _ =>
  Complex.not_simplyConnectedSpace_thickening_sphere (ε := 1 / 3) ⟨by norm_num, by norm_num⟩
    openAnnulusHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The open annulus is connected: it is swept out by the circles of radius between `1/2` and
`1`. -/
theorem connectedSpace_openAnnulus : ConnectedSpace OpenAnnulus := by
  have hpre : PreconnectedSpace OpenAnnulus := by
    refine Subtype.preconnectedSpace ?_
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by norm_num : (1 : ℕ) < 2)
    have hpre : IsPreconnected
        ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) ''
          (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      (isPreconnected_Ioo.prod (isPreconnected_sphere hrank 0 1)).image _
        (continuous_fst.smul continuous_snd).continuousOn
    have hset : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) ''
          (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Set.ofPred fun x : EuclideanSpace ℝ (Fin 2) => 1 / 2 < ‖x‖ ∧ ‖x‖ < 1 := by
      ext x
      constructor
      · rintro ⟨⟨r, u⟩, ⟨⟨h1, h2⟩, hu⟩, rfl⟩
        have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
        have hr : ‖r • u‖ = r := by
          rw [norm_smul, hu', mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        change 1 / 2 < ‖r • u‖ ∧ ‖r • u‖ < 1
        rw [hr]
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hx : 0 < ‖x‖ := by linarith
        refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
        · change ‖x‖ • ‖x‖⁻¹ • x = x
          rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    have h2 : IsPreconnected
        (Set.ofPred fun x : EuclideanSpace ℝ (Fin 2) => 1 / 2 < ‖x‖ ∧ ‖x‖ < 1) := hset ▸ hpre
    exact h2
  have hne : Nonempty OpenAnnulus := ⟨⟨EuclideanSpace.single 0 (3 / 4 : ℝ), by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    constructor <;> norm_num⟩⟩
  exact ⟨hne⟩

/-- A connected surface other than a disc is excluded: an oriented surface homeomorphic to the
open annulus is not an object of `Disc_2^{or,t}`, since the annulus is not simply connected. -/
theorem vertex_not_mem_of_homeomorph_openAnnulus (M : OrientedMfld 2)
    (e : M.carrier ≃ₜ OpenAnnulus) : vertex M ∉ (discNerve 2).obj (op ⦋0⦌) := by
  intro h
  have hpre : PreconnectedSpace M.carrier :=
    ⟨by
      have h1 := (connectedSpace_openAnnulus.toPreconnectedSpace.isPreconnected_univ).image
        e.symm e.symm.continuous.continuousOn
      rwa [Set.image_univ_of_surjective e.symm.surjective] at h1⟩
  have hne : Nonempty M.carrier := ⟨e.symm (Classical.choice connectedSpace_openAnnulus.toNonempty)⟩
  have hconn : ConnectedSpace M.carrier := ⟨hne⟩
  obtain ⟨d⟩ := nonempty_homeomorph_of_vertex_mem M h
  exact not_simplyConnectedSpace_openAnnulus
    (d.trans e).symm.toHomotopyEquiv.simplyConnectedSpace

/-- There is such a surface, the open annulus with the orientation of the plane, and it is
covered by four open sets that are each diffeomorphic to `ℝ²`: what keeps it out of
`Disc_2^{or,t}` is that the discs of an object are pairwise disjoint. -/
theorem exists_cover_and_vertex_not_mem :
    ∃ M : OrientedMfld 2, Nonempty (M.carrier ≃ₜ OpenAnnulus) ∧
      (∃ U : Fin 4 → TopologicalSpace.Opens M.carrier, iSup U = ⊤ ∧
        ∀ k, Nonempty (U k ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))) ∧
      vertex M ∉ (discNerve 2).obj (op ⦋0⦌) :=
  ⟨PlanarAnnulus.orientedAnnulus, ⟨Homeomorph.refl _⟩,
    ⟨PlanarAnnulus.annCover, PlanarAnnulus.iSup_annCover, fun k =>
      ⟨(PlanarAnnulus.annPieceDiffeo (PlanarAnnulus.rotPow k) (-1) 1).trans
        (PlanarAnnulus.halfPieceDiffeo le_rfl le_rfl (by norm_num))⟩⟩,
    vertex_not_mem_of_homeomorph_openAnnulus _ (Homeomorph.refl _)⟩

/-- The subcategory is full: an edge of `Mfld_n^{or,t}` lies in `Disc_n^{or,t}` as soon as its
two ends do. -/
theorem edge_mem_iff_δ_mem (e : (nerve n) _⦋1⦌) :
    e ∈ (discNerve n).obj (op ⦋1⦌) ↔
      (nerve n).δ 1 e ∈ (discNerve n).obj (op ⦋0⦌) ∧
        (nerve n).δ 0 e ∈ (discNerve n).obj (op ⦋0⦌) := by
  rw [mem_discNerve_iff, mem_discNerve_iff, mem_discNerve_iff]
  constructor
  · refine fun h => ⟨fun i => ?_, fun i => ?_⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact h 0
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact h 1
  · rintro ⟨h1, h0⟩ i
    fin_cases i
    · exact h1 0
    · exact h0 0

/-- Every orientation-preserving embedding between two objects of `Disc_n^{or,t}` is a morphism
of it, and an embedding is a morphism of it only if its source and target are objects. -/
theorem edge_mem_discNerve_iff {M N : OrientedMfld n} (f : M ⟶ N) :
    edge f ∈ (discNerve n).obj (op ⦋1⦌) ↔ IsDiscUnion M ∧ IsDiscUnion N := by
  rw [mem_discNerve_iff]
  constructor
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨hM, hN⟩ i
    fin_cases i
    · exact hM
    · exact hN

/-- The objects of the ordinary category `Disc n` of discs, the full subcategory of the category of
oriented manifolds on the same unions, are the objects of `Disc_n^{or,t}`. -/
theorem vertex_obj_mem (X : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory) :
    vertex X.obj ∈ (discNerve n).obj (op ⦋0⦌) :=
  (vertex_mem_discNerve_iff _).2 X.property

/-- The morphisms of the ordinary category `Disc n` of discs are edges of `Disc_n^{or,t}`. -/
theorem edge_hom_mem {X Y : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (f : X ⟶ Y) : edge f.hom ∈ (discNerve n).obj (op ⦋1⦌) :=
  (edge_mem_discNerve_iff _).2 ⟨X.property, Y.property⟩

/-- Two points of a space are the ends of an edge of its singular complex exactly when a path
joins them. -/
theorem exists_edge_iff_joined (T : TopCat.{0}) (x y : T) :
    (∃ e : (TopCat.toSSet.obj T) _⦋1⦌,
        (TopCat.toSSet.obj T).δ 1 e = TopCat.toSSetObj₀Equiv.symm x ∧
        (TopCat.toSSet.obj T).δ 0 e = TopCat.toSSetObj₀Equiv.symm y) ↔ Joined x y := by
  constructor
  · rintro ⟨e, h1, h0⟩
    exact ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv (SSet.Edge.mk e h1 h0))⟩
  · rintro ⟨γ⟩
    exact ⟨(TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).edge,
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).src_eq,
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).tgt_eq⟩

/-- The mapping spaces of `Disc_n^{or,t}` are the spaces `Emb^or`, with the isotopies as
homotopies: two embeddings `f`, `g` between objects of `Disc_n^{or,t}` are the faces of a triangle
of it whose third face is an identity exactly when an isotopy, a path in `Emb^or(M, N)`, joins
them. -/
theorem exists_triangle_iff_joined {M N : OrientedMfld n} (hM : IsDiscUnion M)
    (hN : IsDiscUnion N) (f g : M ⟶ N) :
    (∃ S ∈ (discNerve n).obj (op ⦋2⦌), (nerve n).δ 0 S = edge (𝟙 N) ∧
        (nerve n).δ 1 S = edge f ∧ (nerve n).δ 2 S = edge g) ↔ Joined f g := by
  have key : (∃ S : (nerve n) _⦋2⦌,
      (nerve n).δ 0 S = (CoherentNerve.ofNerve (SCat n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (obj N))) ∧
      (nerve n).δ 1 S = edge f ∧ (nerve n).δ 2 S = edge g) ↔ Joined f g := by
    refine (CoherentNerve.exists_two_simplex_iff (C := SCat n) (homOf f) (homOf g)).trans ?_
    rw [homEquiv'_homOf, homEquiv'_homOf]
    exact exists_edge_iff_joined (TopCat.of (M ⟶ N)) f g
  rw [← key]
  constructor
  · rintro ⟨S, -, h0, h1, h2⟩
    exact ⟨S, h0.trans (congrArg (fun φ => (CoherentNerve.ofNerve (SCat n)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ)) (homOf_id N)), h1, h2⟩
  · rintro ⟨S, h0, h1, h2⟩
    refine ⟨S, (mem_discNerve_iff S).2 fun i => ?_,
      h0.trans (congrArg (fun φ => (CoherentNerve.ofNerve (SCat n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ φ)) (homOf_id N).symm), h1, h2⟩
    have e0 : S.obj ⟨⟨0⟩⟩ = M := congrArg (fun e : (nerve n) _⦋1⦌ => e.obj ⟨⟨0⟩⟩) h1
    have e1 : S.obj ⟨⟨1⟩⟩ = N := congrArg (fun e : (nerve n) _⦋1⦌ => e.obj ⟨⟨1⟩⟩) h2
    have e2 : S.obj ⟨⟨2⟩⟩ = N := congrArg (fun e : (nerve n) _⦋1⦌ => e.obj ⟨⟨1⟩⟩) h1
    fin_cases i
    · exact e0 ▸ hM
    · exact e1 ▸ hN
    · exact e2 ▸ hN

/-- `Mfld_n^{or,t}` is a quasicategory: the mapping objects of the topological category of
oriented manifolds are singular complexes, which are Kan complexes. -/
theorem quasicategory_nerve (n : ℕ) : SSet.Quasicategory (nerve n) :=
  haveI : ∀ X Y : SCat n, SSet.KanComplex (sHom X Y) := fun _ _ =>
    TopCat.kanComplex_toSSet_obj _
  CoherentNerve.quasicategory_simplicialNerve

/-- `Disc_n^{or,t}` is an `(∞,1)`-category: a full simplicial subset of a quasicategory is a
quasicategory. -/
theorem quasicategory_discNerve (n : ℕ) : SSet.Quasicategory (discNerve n : SSet.{1}) :=
  haveI := quasicategory_nerve n
  InfinityCat.quasicategory_fullSubcomplex _

/-- Distinct embeddings give distinct edges. -/
theorem edge_injective {M N : OrientedMfld n} : Function.Injective (edge (M := M) (N := N)) := by
  intro f g h
  have h1 : ComposableArrows.mk₁ (homOf f) = ComposableArrows.mk₁ (homOf g) :=
    CoherentNerve.ofNerve_app_injective (SCat n) (op ⦋1⦌) h
  have h2 : homOf f = homOf g :=
    eq_of_heq (congr_arg_heq (fun F : ComposableArrows (SCat n) 1 => F.hom) h1)
  exact TopCat.toSSetObj₀Equiv.symm.injective ((homEquiv' (obj M) (obj N)).symm.injective h2)

/-- `Disc_1^{or,t}` is not the nerve of a category: the translation of the line by a vector `v`
is isotopic to the identity, so there are two triangles of `Disc_1^{or,t}` with the same two
outer edges, identities of `ℝ`, whose long edges are the identity and the translation. -/
theorem exists_triangles_same_outer_edges_long_edge_ne :
    ∃ σ ∈ (discNerve 1).obj (op ⦋2⦌), ∃ τ ∈ (discNerve 1).obj (op ⦋2⦌),
      (nerve 1).δ 0 σ = (nerve 1).δ 0 τ ∧ (nerve 1).δ 2 σ = (nerve 1).δ 2 τ ∧
        (nerve 1).δ 1 σ ≠ (nerve 1).δ 1 τ := by
  have hD : IsDiscUnion (euclidean 1) := (vertex_mem_discNerve_iff _).1 (vertex_euclidean_mem 1)
  obtain ⟨γ, hγ, hγx⟩ := SmoothMfld.Sanity.exists_continuous_path_add_smul 1
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h0 : γ 0 = 𝟙 (euclidean 1) :=
    Subtype.ext (SmoothMfld.hom_ext fun (x : EuclideanSpace ℝ (Fin 1)) =>
      (hγx 0 x).trans (by
        rw [zero_smul, add_zero]
        rfl))
  have hne : γ 1 ≠ 𝟙 (euclidean 1) := fun h => by
    have h1 : ((γ 1).1 (0 : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1)) =
        0 + (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := hγx 1 0
    rw [h] at h1
    have h2 : (0 : EuclideanSpace ℝ (Fin 1)) =
        0 + (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h2
    simp at h3
  have hj : Joined (γ 1) (𝟙 (euclidean 1)) := by
    rw [← h0]
    exact ⟨⟨⟨fun t => γ (1 - t), hγ.comp (continuous_const.sub continuous_subtype_val)⟩,
      by simp, by simp⟩⟩
  obtain ⟨σ, hσ, hσ0, hσ1, hσ2⟩ := (exists_triangle_iff_joined hD hD _ _).2 hj
  obtain ⟨τ, hτ, hτ0, hτ1, hτ2⟩ := (exists_triangle_iff_joined hD hD _ _).2
    (Joined.refl (𝟙 (euclidean 1)))
  exact ⟨σ, hσ, τ, hτ, hσ0.trans hτ0.symm, hσ2.trans hτ2.symm, fun h =>
    hne (edge_injective ((hσ1.symm.trans h).trans hτ1))⟩

end OrientedMfld.DiscNerveSanity
