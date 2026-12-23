/-
Tests for `Manifold.grassmannianBundle`.
-/
import Canon.Geometry.Manifold.GrassmannianBundle
import Canon.Lemmas.Geometry.Manifold.TangentPlanes
import Canon.Topology.GrassmannianOfFrames.Sanity

/-!
# Tests for the Grassmannian bundle `Gr_d(TM)`

* The fibre of the projection over a point `m` is the set of the linear subspaces of dimension
  `d` of the tangent space at `m`, and its topology is that of the Grassmannian of `T_m M`, the
  quotient topology of the frames (`Manifold.PlaneSpace`).
* Local triviality: over the domain of a chart the bundle is the product of the base with the
  Grassmannian of the model space, by the trivialization of the tangent bundle.
* Values: over a vector space `E` the bundle is the product `E × Gr_d(E)`, and over `ℝ^{d+k}`
  its fibre is the Grassmannian `TopCat.grassmannian d k`; for `d = 0` the projection is a
  homeomorphism; on the real line there is one tangent line at each point and no tangent
  plane; the total space of the bundle of `ℝ^{d+k}` is a Hausdorff space.
* The projection is an open map; it is onto when `d` is at most the dimension, a homeomorphism
  when `d` is the dimension, and the total space is empty when `d` exceeds it.
-/

namespace Manifold.grassmannianBundle.Sanity

open Bundle Set Topology Manifold
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (d : ℕ)

/-! ### The projection and its fibres -/

/-- **The projection.** The bundle sends a plane tangent to `M` at a point `m` to `m`. -/
theorem grassmannianBundle_apply (P : Space I M d) :
    grassmannianBundle I M d P = P.1.1 :=
  rfl

/-- **The fibre.** The fibre over a point `m` is the set of the linear subspaces of dimension
`d` of the tangent space at `m`, the model space `E`. -/
theorem range_mk (m : M) :
    range (fun W : PlaneSpace E d => (⟨⟨m, W.1⟩, W.2⟩ : Space I M d)) =
      {P | grassmannianBundle I M d P = m} := by
  ext P
  constructor
  · rintro ⟨W, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨P.1.2, P.2⟩, rfl⟩

/-- **Local triviality.** Over the domain `U` of the chart at a point `m`, the bundle is the
product of `U` with the space of the planes of the model space `E`: a homeomorphism keeps the
point of a plane and carries the plane to `E` by the trivialization of the tangent bundle at
`m`. -/
theorem exists_homeomorph_prod (m : M) :
    ∃ e : {P : Space I M d // grassmannianBundle I M d P ∈ (chartAt H m).source} ≃ₜ
        (chartAt H m).source × PlaneSpace E d,
      ∀ P, ((e P).1 : M) = grassmannianBundle I M d P.1 ∧
        (e P).2.1 = Submodule.map ((trivializationAt E (TangentSpace I) m).linearMapAt ℝ
          (grassmannianBundle I M d P.1)) P.1.1.2 :=
  exists_homeomorph_prod_planeSpace d (trivializationAt E (TangentSpace I) m)

/-- **The topology of the fibre.** The fibre over a point `m` is a copy of the space of the
planes of the tangent space at `m`, with its quotient topology of the frames: the map that
sends a plane `W` to the point `(m, W)` is an embedding. -/
theorem isEmbedding_mk (m : M) :
    IsEmbedding (fun W : PlaneSpace E d => (⟨⟨m, W.1⟩, W.2⟩ : Space I M d)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_prod I M d m
  have hm : m ∈ (chartAt H m).source := mem_chart_source H m
  have h1 : (fun W : PlaneSpace E d => (⟨⟨m, W.1⟩, W.2⟩ : Space I M d)) =
      Subtype.val ∘ e.symm ∘ fun W => (⟨m, hm⟩, W) := by
    funext W
    have h2 : e ⟨⟨⟨m, W.1⟩, W.2⟩, hm⟩ = (⟨m, hm⟩, W) := by
      have h3 : ∀ w : E, (trivializationAt E (TangentSpace I) m).linearMapAt ℝ m w = w :=
        fun w => by
          rw [Trivialization.coe_linearMapAt_of_mem _ hm]
          exact trivializationAt_tangent_self I m w
      exact Prod.ext (Subtype.ext (he _).1) (Subtype.ext ((he _).2.trans
        (map_eq_self_of_forall_apply_eq (V := E) _ h3 W.1)))
    show _ = (e.symm (⟨m, hm⟩, W)).1
    rw [← h2, e.symm_apply_apply]
  rw [h1]
  exact (IsEmbedding.subtypeVal (X := Space I M d)
    (p := fun P => grassmannianBundle I M d P ∈ (chartAt H m).source)).comp
      (e.symm.isEmbedding.comp (isEmbedding_prodMkRight _))

/-! ### The dimension of the planes -/

/-- The projection is onto when `d` is at most the dimension of `M`: every point has a tangent
plane of dimension `d`. -/
theorem surjective_of_le_finrank (h : d ≤ Module.finrank ℝ E) :
    Function.Surjective (grassmannianBundle I M d) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := E) h
  exact fun m => ⟨⟨⟨m, Submodule.span ℝ (range f)⟩, rank_span_range hf⟩, rfl⟩

/-- **No plane of too large a dimension.** When `d` exceeds the dimension of `M`, no point has
a tangent plane of dimension `d`: the total space is empty. -/
theorem range_eq_empty_of_finrank_lt [FiniteDimensional ℝ E] (h : Module.finrank ℝ E < d) :
    range (grassmannianBundle I M d) = ∅ := by
  rw [range_eq_empty_iff]
  refine ⟨fun P => ?_⟩
  have h1 : Module.rank ℝ P.1.2 ≤ Module.rank ℝ E := Submodule.rank_le P.1.2
  rw [P.2, ← Module.finrank_eq_rank ℝ E] at h1
  exact absurd (Nat.cast_le.1 h1) (not_le.2 h)

/-- **Planes of dimension `0`.** For `d = 0` the projection is a homeomorphism: the one plane
of dimension `0` at each point is zero. -/
theorem exists_homeomorph_zero :
    ∃ e : Space I M 0 ≃ₜ M, ∀ P, e P = grassmannianBundle I M 0 P := by
  have h0 : ∀ m : M, Module.rank ℝ (⊥ : Submodule ℝ (TangentSpace I m)) = ((0 : ℕ) : Cardinal) :=
    fun m => by simp
  have h1 : (fun m : M => (⟨⟨m, ⊥⟩, h0 m⟩ : Space I M 0)) =
      TangentFrameSpace.span ∘ fun m : M =>
        (⟨m, ⟨fun i => i.elim0, linearIndependent_empty_type⟩⟩ : TangentFrameSpace I M 0) := by
    funext m
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    show (⊥ : Submodule ℝ (TangentSpace I m)) = Submodule.span ℝ (range fun i : Fin 0 => i.elim0)
    rw [range_eq_empty, Submodule.span_empty]
  refine ⟨{ toFun := grassmannianBundle I M 0
            invFun := fun m => ⟨⟨m, ⊥⟩, h0 m⟩
            left_inv := fun P => Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
            right_inv := fun m => rfl
            continuous_toFun := (grassmannianBundle I M 0).continuous
            continuous_invFun := ?_ }, fun P => rfl⟩
  · have h2 : Module.rank ℝ P.1.2 = 0 := by
      rw [P.2]
      simp
    exact (Submodule.rank_eq_zero.1 h2).symm
  · rw [h1]
    exact TangentFrameSpace.isQuotientMap_span.continuous.comp
      (continuous_induced_rng.2 (continuous_id.prodMk (continuous_pi fun i => i.elim0)))

/-- The projection is an open map. -/
theorem isOpenMap : IsOpenMap (grassmannianBundle I M d) := by
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨P₀, hP₀, rfl⟩
  obtain ⟨e, he⟩ := exists_homeomorph_prod I M d (grassmannianBundle I M d P₀)
  have h1 : IsOpen (e '' (Subtype.val ⁻¹' V)) :=
    e.isOpenMap _ (hV.preimage continuous_subtype_val)
  have h2 : IsOpen (Subtype.val '' (Prod.fst '' (e '' (Subtype.val ⁻¹' V))) : Set M) :=
    (chartAt H (grassmannianBundle I M d P₀)).open_source.isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpenMap_fst _ h1)
  refine ⟨_, ?_, h2, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨P, hP, rfl⟩, rfl⟩, rfl⟩
    exact ⟨P.1, hP, (he P).1.symm⟩
  · exact ⟨_, ⟨_, ⟨⟨P₀, mem_chart_source H _⟩, hP₀, rfl⟩, rfl⟩, (he _).1⟩

/-- **Planes of the dimension of `M`.** When `d` is the dimension of `M`, the projection is a
homeomorphism: the one plane of this dimension at each point is the whole tangent space. -/
theorem isHomeomorph_finrank [FiniteDimensional ℝ E] :
    IsHomeomorph (grassmannianBundle I M (Module.finrank ℝ E)) := by
  refine ⟨(grassmannianBundle I M _).continuous, isOpenMap I M _, ?_,
    surjective_of_le_finrank I M _ le_rfl⟩
  rintro ⟨⟨x, W⟩, hW⟩ ⟨⟨y, W'⟩, hW'⟩ h
  obtain rfl : x = y := h
  have h1 : ∀ V : Submodule ℝ E, Module.rank ℝ V = (Module.finrank ℝ E : Cardinal) → V = ⊤ :=
    fun V hV => Submodule.eq_top_of_finrank_eq (Module.finrank_eq_of_rank_eq hV)
  have h2 : W = W' := (h1 W hW).trans (h1 W' hW').symm
  subst h2
  rfl

end General

/-! ### The source's setting: smooth manifolds of finite dimension -/

/-- **The source's notion.** For a smooth manifold `M` of finite dimension, with boundary and
corners allowed, the bundle is locally trivial with fibre the Grassmannian of the planes of
dimension `d` of the model space. -/
theorem exists_homeomorph_prod_of_smooth {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (d : ℕ) (m : M) :
    ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      ∃ e : {P : Space I M d // grassmannianBundle I M d P ∈ U} ≃ₜ
        U × PlaneSpace E d, ∀ P, ((e P).1 : M) = grassmannianBundle I M d P.1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_prod I M d m
  exact ⟨(chartAt H m).source, (chartAt H m).open_source, mem_chart_source H m, e,
    fun P => (he P).1⟩

/-! ### Vector spaces -/

section Model

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ)

/-- **The Grassmannian bundle of a vector space.** Over a normed space `E` the bundle is the
product `E × Gr_d(E)`: a homeomorphism sends a plane tangent at a point `x` to the pair of `x`
and the plane itself, a subspace of `E`. -/
theorem exists_homeomorph_model :
    ∃ e : Space 𝓘(ℝ, E) E d ≃ₜ E × PlaneSpace E d,
      ∀ P, (e P).1 = grassmannianBundle 𝓘(ℝ, E) E d P ∧ (e P).2.1 = P.1.2 := by
  obtain ⟨e, he⟩ := exists_homeomorph_prod 𝓘(ℝ, E) E d (0 : E)
  have hU : ∀ x : E, x ∈ (chartAt E (0 : E)).source := fun x => by
    rw [chartAt_self_eq]
    trivial
  let e1 : Space 𝓘(ℝ, E) E d ≃ₜ
      {P : Space 𝓘(ℝ, E) E d //
        grassmannianBundle 𝓘(ℝ, E) E d P ∈ (chartAt E (0 : E)).source} :=
    { toFun := fun P => ⟨P, hU _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  let e2 : (chartAt E (0 : E)).source × PlaneSpace E d ≃ₜ E × PlaneSpace E d :=
    { toFun := fun z => (z.1.1, z.2)
      invFun := fun z => (⟨z.1, hU _⟩, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (continuous_fst.subtype_mk _).prodMk continuous_snd }
  refine ⟨(e1.trans e).trans e2, fun P => ⟨(he (e1 P)).1, ?_⟩⟩
  have h3 : ∀ w : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)).linearMapAt ℝ P.1.1 w
      = w := fun w => by
    rw [Trivialization.coe_linearMapAt_of_mem _ (hU P.1.1)]
    exact congrArg Prod.snd (trivializationAt_model_space_apply ⟨P.1.1, w⟩ 0)
  exact (he (e1 P)).2.trans (map_eq_self_of_forall_apply_eq (V := E) _ h3 P.1.2)

/-- Over a vector space, the field of the planes parallel to a given plane `W` is a continuous
section of the bundle. -/
theorem continuous_parallel (W : PlaneSpace E d) :
    Continuous (fun x : E => (⟨⟨x, W.1⟩, W.2⟩ : Space 𝓘(ℝ, E) E d)) ∧
      ∀ x : E, grassmannianBundle 𝓘(ℝ, E) E d ⟨⟨x, W.1⟩, W.2⟩ = x := by
  obtain ⟨e, he⟩ := exists_homeomorph_model E d
  refine ⟨?_, fun x => rfl⟩
  have h1 : (fun x : E => (⟨⟨x, W.1⟩, W.2⟩ : Space 𝓘(ℝ, E) E d)) =
      fun x => e.symm (x, W) := by
    funext x
    exact e.eq_symm_apply.2 (Prod.ext (he _).1 (Subtype.ext (he _).2))
  rw [h1]
  exact e.symm.continuous.comp (continuous_id.prodMk continuous_const)

end Model

/-! ### Euclidean spaces and the real line -/

/-- The space of the planes of dimension `d` of `ℝ^{d+k}` is the Grassmannian
`TopCat.grassmannian d k`. -/
theorem exists_homeomorph_grassmannian (d k : ℕ) :
    ∃ e : PlaneSpace (EuclideanSpace ℝ (Fin (d + k))) d ≃ₜ TopCat.grassmannian d k,
      ∀ W, (e W).1 = W.1 := by
  have hq := TopCat.grassmannian.Sanity.isQuotientMap_q d k
  have hs := (PlaneSpace.isOpenQuotientMap_span (E := EuclideanSpace ℝ (Fin (d + k)))
    (d := d)).isQuotientMap
  refine ⟨{ toFun := fun W => ⟨W.1, Module.finrank_eq_of_rank_eq W.2⟩
            invFun := fun X => ⟨X.1, by rw [← Module.finrank_eq_rank, X.2]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := hs.continuous_iff.2 hq.continuous
            continuous_invFun := hq.continuous_iff.2 hs.continuous }, fun W => rfl⟩

/-- **The Grassmannian bundle of `ℝ^{d+k}`.** It is the product of `ℝ^{d+k}` with the
Grassmannian `Gr(d, d + k)`. -/
theorem exists_homeomorph_euclidean (d k : ℕ) :
    ∃ e : Space 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + k)))
        (EuclideanSpace ℝ (Fin (d + k))) d ≃ₜ
        EuclideanSpace ℝ (Fin (d + k)) × TopCat.grassmannian d k,
      ∀ P, (e P).1 = grassmannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + k)))
          (EuclideanSpace ℝ (Fin (d + k))) d P ∧ (e P).2.1 = P.1.2 := by
  obtain ⟨e, he⟩ := exists_homeomorph_model (EuclideanSpace ℝ (Fin (d + k))) d
  obtain ⟨g, hg⟩ := exists_homeomorph_grassmannian d k
  exact ⟨e.trans ((Homeomorph.refl _).prodCongr g),
    fun P => ⟨(he P).1, (hg _).trans (he P).2⟩⟩

/-- The total space of the Grassmannian bundle of `ℝ^{d+k}` is a Hausdorff space. -/
theorem t2Space_euclidean (d k : ℕ) :
    T2Space (Space 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + k))) (EuclideanSpace ℝ (Fin (d + k))) d) := by
  obtain ⟨e, -⟩ := exists_homeomorph_euclidean d k
  obtain ⟨h, -⟩ := TopCat.grassmannian.Sanity.exists_homeomorph_realGrassmannian d k
  have h1 : T2Space (TopCat.grassmannian d k) := h.symm.t2Space
  exact e.symm.t2Space

/-- **The real line.** On the real line there is exactly one tangent line at each point: the
projection of the bundle of the tangent lines is a homeomorphism. -/
theorem isHomeomorph_real : IsHomeomorph (grassmannianBundle 𝓘(ℝ, ℝ) ℝ 1) := by
  obtain ⟨e, he⟩ := exists_homeomorph_model ℝ 1
  have h1 : ∀ V : Submodule ℝ ℝ, Module.rank ℝ V = ((1 : ℕ) : Cardinal) → V = ⊤ := fun V hV =>
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_eq_of_rank_eq hV, Module.finrank_self])
  have h2 : Subsingleton (PlaneSpace ℝ 1) :=
    ⟨fun W W' => Subtype.ext ((h1 W.1 W.2).trans (h1 W'.1 W'.2).symm)⟩
  have h3 : Inhabited (PlaneSpace ℝ 1) := ⟨⟨⊤, by simp⟩⟩
  have h4 : Unique (PlaneSpace ℝ 1) := Unique.mk' _
  have h5 : ⇑(grassmannianBundle 𝓘(ℝ, ℝ) ℝ 1) =
      e.trans (Homeomorph.prodUnique ℝ (PlaneSpace ℝ 1)) :=
    funext fun P => (he P).1.symm
  rw [h5]
  exact (e.trans (Homeomorph.prodUnique ℝ (PlaneSpace ℝ 1))).isHomeomorph

/-- **A non-example.** The real line has no tangent plane of dimension `2`. -/
theorem range_real_two : range (grassmannianBundle 𝓘(ℝ, ℝ) ℝ 2) = ∅ :=
  range_eq_empty_of_finrank_lt 𝓘(ℝ, ℝ) ℝ 2 (by simp)

end Manifold.grassmannianBundle.Sanity
