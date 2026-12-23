import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.Charts
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SplitTime
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.CompactFamilies
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Parameters

/-!
# Planes of objects and cobordisms

The structures of the points of an object or of a cobordism lie over planes of `ℝ^∞`.  These are the
tangent spaces of the manifold in every euclidean space that contains it.  In the collars of a
cobordism they are the planes in the wall.

## Main results

* `ComparisonTheorems.CobordismCategory.Cobordism.plane_eq`
* `ComparisonTheorems.CobordismCategory.Obj.plane_eq`
* `ComparisonTheorems.CobordismCategory.Cobordism.plane_eq_source`,
  `ComparisonTheorems.CobordismCategory.Cobordism.plane_eq_target`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological HigherBord CategoryTheory
open TopCat hiding carrier
open scoped Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-! ### Tangent spaces in `ℝ^∞` -/

/-- The tangent spaces of a submanifold of `ℝ^∞` do not depend on the number of coordinates. -/
theorem map_tangentSpan_le {n m : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {S' : Set (EuclideanSpace ℝ (Fin m))} (h : finiteCoordinates n '' S ⊆ finiteCoordinates m '' S')
    {e : EuclideanSpace ℝ (Fin n)} {e' : EuclideanSpace ℝ (Fin m)}
    (he : finiteCoordinates n e = finiteCoordinates m e') :
    (tangentSpan S e).map (finiteCoordinates n) ≤
      (tangentSpan S' e').map (finiteCoordinates m) := by
  have hf : ∀ s s', finiteCoordinates n s = finiteCoordinates m s' → changeStage n m s = s' :=
    fun s s' h ↦ finiteCoordinates_injective m
      ((finiteCoordinates_changeStage ⟨s', h.symm⟩).trans h)
  have hS : changeStage n m '' S ⊆ S' := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨s', hs', h'⟩ := h ⟨s, hs, rfl⟩
    rwa [hf s s' h'.symm]
  rw [Submodule.map_span_le]
  intro v hv
  have hv' : finiteCoordinates n v ∈ LinearMap.range (finiteCoordinates m) := by
    refine mem_range_finiteCoordinates_iff.2 fun i hi ↦ ?_
    let l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Finsupp.lapply i ∘ₗ finiteCoordinates n)
    have hl : HasFDerivWithinAt (fun _ ↦ (0 : ℝ)) l S e := by
      refine l.hasFDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · obtain ⟨s', -, h'⟩ := h ⟨s, hs, rfl⟩
        exact (mem_range_finiteCoordinates_iff.1 ⟨s', h'⟩ i hi).symm
      · exact (mem_range_finiteCoordinates_iff.1 ⟨e', he.symm⟩ i hi).symm
    exact hl.unique_on (hasFDerivWithinAt_const 0 e S) hv
  refine ⟨changeStage n m v, Submodule.subset_span ?_, finiteCoordinates_changeStage hv'⟩
  have := (changeStage n m).hasFDerivWithinAt.mapsTo_tangent_cone hv
  rw [hf e e' he] at this
  exact tangentConeAt_mono hS this

/-- The tangent spaces of a submanifold of `ℝ^∞` do not depend on the number of coordinates. -/
theorem map_tangentSpan_eq {n m : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {S' : Set (EuclideanSpace ℝ (Fin m))} (h : finiteCoordinates n '' S = finiteCoordinates m '' S')
    {e : EuclideanSpace ℝ (Fin n)} {e' : EuclideanSpace ℝ (Fin m)}
    (he : finiteCoordinates n e = finiteCoordinates m e') :
    (tangentSpan S e).map (finiteCoordinates n) = (tangentSpan S' e').map (finiteCoordinates m) :=
  le_antisymm (map_tangentSpan_le h.subset he) (map_tangentSpan_le h.ge he.symm)

/-- The image of the tangent space under a map that is submersive onto a subspace. -/
theorem map_tangentSpan_of_isSubmersiveOnAt {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [AddCommGroup G] [Module ℝ G] {d : ℕ} {M : Set E} {p : E →ₗ[ℝ] G}
    {T : Submodule ℝ G} {x : E} (h : IsSubmersiveOnAt d M p T x) :
    (Submodule.span ℝ (tangentConeAt ℝ M x)).map p = T := by
  obtain ⟨⟨c, F, -, hF⟩, rfl⟩ := (isSubmersiveOnAt_iff_map_tangentSpace h.1).1 h
  rw [← coe_tangentSpace_eq_tangentConeAt hF h.1, Submodule.span_eq]

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {x y : Obj θ}

/-- **The planes of a cobordism** between its walls are its tangent spaces. -/
theorem Cobordism.plane_eq (f : Cobordism x y)
    (hN : ∀ z ∈ f.graph, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)))
    {e : EuclideanSpace ℝ (Fin (N + 1))} {b : B} (he : (finiteCoordinates (N + 1) e, b) ∈ f.graph)
    (ht : e 0 ∈ Ioo x.time y.time) : (θ b).1 =
      (tangentSpan {e | ∃ b, (finiteCoordinates (N + 1) e, b) ∈ f.graph} e).map
        (finiteCoordinates (N + 1)) := by
  obtain ⟨N₀, h⟩ := f.exists_stage
  obtain ⟨W, l, -, hs, hG⟩ := h N₀ le_rfl
  obtain ⟨p, hp⟩ := hG.le he
  obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hp
  have hp₀ : p.1 0 = e 0 := by
    rw [← finiteCoordinates_succ_zero, ← finiteCoordinates_succ_zero]
    exact DFunLike.congr_fun h₁ 0
  rw [← map_tangentSpan_of_isSubmersiveOnAt (hs p (hp₀ ▸ ht))]
  refine map_tangentSpan_eq ?_ h₁
  rw [hG] at hN ⊢
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨e', he'⟩ := hN _ ⟨⟨q, hq⟩, rfl⟩
    exact ⟨e', ⟨l ⟨q, hq⟩, ⟨q, hq⟩, Prod.ext he'.symm rfl⟩, he'⟩
  · rintro ⟨e', ⟨b, q, hq⟩, rfl⟩
    exact ⟨q, q.2, congrArg Prod.fst hq⟩

/-- The points of the cylinder over an object. -/
theorem Obj.exists_cylinder (x : Obj θ)
    (hN : ∀ z ∈ x.graph, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1))) :
    ∃ (N₀ : ℕ) (S : Set (EuclideanSpace ℝ (Fin (N₀ + 1)))),
      finiteCoordinates (N + 1) '' {e : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ b, (finiteCoordinates (N + 1) (e + EuclideanSpace.single 0 (x.time - e 0)), b) ∈
          x.graph} = finiteCoordinates (N₀ + 1) '' S ∧
      ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (b : B), (finiteCoordinates (N + 1)
        (e + EuclideanSpace.single 0 (x.time - e 0)), b) ∈ x.graph →
          ∃ p, finiteCoordinates (N₀ + 1) p = finiteCoordinates (N + 1) e ∧
            IsSubmersiveOnAt d S (finiteCoordinates (N₀ + 1)) (θ b).1 p := by
  obtain ⟨N₀, h⟩ := x.exists_stage
  obtain ⟨M, l, hs, hG⟩ := h N₀ le_rfl
  have key : ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (b : B), (finiteCoordinates (N + 1)
      (e + EuclideanSpace.single 0 (x.time - e 0)), b) ∈ x.graph →
        ∃ p, finiteCoordinates (N₀ + 1) p = finiteCoordinates (N + 1) e ∧
          ∃ h : forgetTime N₀ p ∈ M, l ⟨_, h⟩ = b := fun e b he ↦ by
    obtain ⟨q, hq⟩ := hG.le he
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hq
    have hf : forgetTime N₀ (atZero N₀ q + EuclideanSpace.single 0 (e 0)) = q := by
      ext i
      simp [forgetTime_apply, atZero]
    refine ⟨atZero N₀ q + EuclideanSpace.single 0 (e 0), ?_, by rw [hf]; exact q.2,
      congrArg l (Subtype.ext hf)⟩
    rw [← atTime_forgetTime (t := e 0) (by simp [atZero]), hf]
    have h₂ := congrArg (· + Finsupp.single 0 (e 0 - x.time)) h₁
    simp only [atTime_add_single, add_sub_cancel, map_add, finiteCoordinates_single_zero] at h₂
    rw [h₂, add_assoc, ← Finsupp.single_add, sub_add_sub_cancel, sub_self, Finsupp.single_zero,
      add_zero]
  refine ⟨N₀, forgetTime N₀ ⁻¹' M, ?_, fun e b he ↦ ?_⟩
  · ext w
    constructor
    · rintro ⟨e, ⟨b, he⟩, rfl⟩
      obtain ⟨p, hp, h, -⟩ := key e b he
      exact ⟨p, h, hp⟩
    · rintro ⟨p, hp, rfl⟩
      have h₁ : (atTime x.time (finiteCoordinates N₀ (forgetTime N₀ p)), l ⟨_, hp⟩) ∈ x.graph :=
        hG.ge ⟨⟨_, hp⟩, rfl⟩
      obtain ⟨e, he⟩ := hN _ h₁
      have he₀ : e 0 = x.time := by
        rw [← finiteCoordinates_succ_zero, he, atTime_zero]
      have h₂ : e + EuclideanSpace.single 0 (p 0 - x.time) + EuclideanSpace.single 0 (x.time -
          (e + EuclideanSpace.single 0 (p 0 - x.time) : EuclideanSpace ℝ (Fin (N + 1))) 0) = e := by
        ext i
        by_cases hi : i = 0 <;> simp [hi, he₀]
      refine ⟨e + EuclideanSpace.single 0 (p 0 - x.time), ⟨l ⟨_, hp⟩, ?_⟩, ?_⟩
      · rw [h₂, he]
        exact h₁
      · rw [map_add, finiteCoordinates_single_zero, he, atTime_add_single, add_sub_cancel,
          atTime_forgetTime rfl]
  · obtain ⟨p, hp, h, rfl⟩ := key e b he
    exact ⟨p, hp, hs p h⟩

/-- **The planes of an object** are the tangent spaces of the product with the line of the times. -/
theorem Obj.plane_eq (x : Obj θ)
    (hN : ∀ z ∈ x.graph, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)))
    {e : EuclideanSpace ℝ (Fin (N + 1))} {b : B}
    (he : (finiteCoordinates (N + 1) (e + EuclideanSpace.single 0 (x.time - e 0)), b) ∈ x.graph) :
    (θ b).1 = (tangentSpan {e : EuclideanSpace ℝ (Fin (N + 1)) | ∃ b, (finiteCoordinates (N + 1)
      (e + EuclideanSpace.single 0 (x.time - e 0)), b) ∈ x.graph} e).map
        (finiteCoordinates (N + 1)) := by
  obtain ⟨N₀, S, hS, h⟩ := x.exists_cylinder hN
  obtain ⟨p, hp, hs⟩ := h e b he
  rw [← map_tangentSpan_of_isSubmersiveOnAt hs]
  exact map_tangentSpan_eq hS.symm hp

/-- The planes of an object in `ℝ^(N+1)` lie in `ℝ^(N+1)`. -/
theorem Obj.plane_le (x : Obj θ)
    (hN : ∀ z ∈ x.graph, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)))
    {z : (ℕ →₀ ℝ) × B} (hz : z ∈ x.graph) :
    (θ z.2).1 ≤ LinearMap.range (finiteCoordinates (N + 1)) := by
  obtain ⟨e, he⟩ := hN z hz
  have he₀ : e 0 = x.time := by
    rw [← finiteCoordinates_succ_zero, he]
    exact x.time_eq hz
  have he' : e + EuclideanSpace.single 0 (x.time - e 0) = e := by
    simp [he₀]
  rw [x.plane_eq hN (e := e) (b := z.2) (by rw [he', he]; exact hz)]
  exact LinearMap.map_le_range

/-! ### Collars -/

/-- The points of the manifold of a graph. -/
theorem mem_image_fst_iff {Z : Type} {G : Set ((ℕ →₀ ℝ) × Z)} {v : ℕ →₀ ℝ} :
    v ∈ Prod.fst '' G ↔ ∃ b, (v, b) ∈ G :=
  ⟨fun ⟨z, hz, h⟩ ↦ ⟨z.2, h ▸ hz⟩, fun ⟨_, hb⟩ ↦ ⟨_, hb, rfl⟩⟩

/-- Where a cobordism is the product with an object, it has the planes of the object. -/
theorem Cobordism.plane_eq_of_product (f : Cobordism x y) (o : Obj θ) {J : Set ℝ} (hJ : IsOpen J)
    (hJt : J ⊆ Ioo x.time y.time) (h : ∀ t ∈ J, ∀ w, atTime t w ∈ Prod.fst '' f.graph ↔
      atTime o.time w ∈ Prod.fst '' o.graph) {t : ℝ} (ht : t ∈ J) {w : ℕ →₀ ℝ} {b b₀ : B}
    (hb : (atTime t w, b) ∈ f.graph) (hb₀ : (atTime o.time w, b₀) ∈ o.graph) : θ b = θ b₀ := by
  obtain ⟨N₁, h₁⟩ := exists_forall_ge_mem_range (Arrow.mk (Hom.cobordism f : x ⟶ y))
  obtain ⟨N₂, h₂⟩ := exists_forall_ge_mem_range (Arrow.mk (𝟙 o))
  have hf := h₁ (max N₁ N₂) (le_max_left _ _)
  have ho := h₂ (max N₁ N₂) (le_max_right _ _)
  set N := max N₁ N₂
  obtain ⟨e, he⟩ := hf _ hb
  have he₀ : e 0 = t := by
    rw [← finiteCoordinates_succ_zero, he, atTime_zero]
  have key : ∀ e : EuclideanSpace ℝ (Fin (N + 1)),
      finiteCoordinates (N + 1) (e + EuclideanSpace.single 0 (o.time - e 0)) =
        atTime o.time (finiteCoordinates N (forgetTime N e)) := fun e ↦ by
    rw [map_add, finiteCoordinates_single_zero, ← atTime_forgetTime (t := e 0) rfl,
      atTime_add_single, add_sub_cancel]
  have hew : finiteCoordinates N (forgetTime N e) = w := by
    refine atTime_injective t ?_
    rw [atTime_forgetTime he₀, he]
  refine Subtype.ext ((f.plane_eq hf (by rw [he]; exact hb) (he₀ ▸ hJt ht)).trans (Eq.trans ?_
    (o.plane_eq ho (e := e) (b := b₀) (by rw [key, hew]; exact hb₀)).symm))
  refine congrArg (fun T ↦ Submodule.map (finiteCoordinates (N + 1)) (Submodule.span ℝ T))
    (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_)))
  have hO : IsOpen {e : EuclideanSpace ℝ (Fin (N + 1)) | e 0 ∈ J} :=
    hJ.preimage (PiLp.continuous_apply 2 _ 0)
  filter_upwards [hO.mem_nhds (show e 0 ∈ J from he₀ ▸ ht)] with e' he'
  have h' := h _ he' (finiteCoordinates N (forgetTime N e'))
  rw [atTime_forgetTime rfl, mem_image_fst_iff, mem_image_fst_iff, ← key] at h'
  exact h'

variable (f : Cobordism x y) {ε t : ℝ} {w : ℕ →₀ ℝ} {b b₀ : B}
  (hε : HasCollars x.time y.time ε (Prod.fst '' f.graph))

include hε

/-- In the incoming collar the planes of a cobordism are those in the wall. -/
theorem Cobordism.plane_eq_source (ht : t < x.time + ε) (hb : (atTime t w, b) ∈ f.graph)
    (hb₀ : (atTime x.time w, b₀) ∈ f.graph) : θ b = θ b₀ := by
  have h := f.time_mem hb
  rw [show (atTime t w, b).1 0 = t from atTime_zero t w] at h
  rcases h.1.eq_or_lt with rfl | h₁
  · rw [f.eq_of_mem hb hb₀]
  have h₂ : t < y.time := by
    refine h.2.lt_of_ne fun h₂ ↦ ?_
    obtain ⟨t', h₃, h₄⟩ := exists_between ht
    obtain ⟨b', hb'⟩ := mem_image_fst_iff.1 (((hε w).1 t' ⟨by linarith, h₄⟩).2
      (mem_image_fst_iff.2 ⟨b₀, hb₀⟩))
    have h₅ := (f.time_mem hb').2
    rw [show (atTime t' w, b').1 0 = t' from atTime_zero t' w] at h₅
    linarith
  refine f.plane_eq_of_product x (J := Ioo x.time (min y.time (x.time + ε))) isOpen_Ioo
    (Ioo_subset_Ioo_right (min_le_left _ _)) (fun t ht w ↦ ?_) ⟨h₁, lt_min h₂ ht⟩ hb
    (f.graph_source.le ⟨hb₀, atTime_zero _ _⟩)
  exact ((hε w).1 t ⟨ht.1.le, ht.2.trans_le (min_le_right _ _)⟩).trans (f.mem_source_iff w)

/-- In the outgoing collar the planes of a cobordism are those in the wall. -/
theorem Cobordism.plane_eq_target (ht : y.time - ε < t) (hb : (atTime t w, b) ∈ f.graph)
    (hb₀ : (atTime y.time w, b₀) ∈ f.graph) : θ b = θ b₀ := by
  have h := f.time_mem hb
  rw [show (atTime t w, b).1 0 = t from atTime_zero t w] at h
  rcases h.2.eq_or_lt with rfl | h₁
  · rw [f.eq_of_mem hb hb₀]
  have h₂ : x.time < t := by
    refine h.1.lt_of_ne fun h₂ ↦ ?_
    obtain ⟨t', h₃, h₄⟩ := exists_between ht
    obtain ⟨b', hb'⟩ := mem_image_fst_iff.1 (((hε w).2 t' ⟨h₃, by linarith⟩).2
      (mem_image_fst_iff.2 ⟨b₀, hb₀⟩))
    have h₅ := (f.time_mem hb').1
    rw [show (atTime t' w, b').1 0 = t' from atTime_zero t' w] at h₅
    linarith
  refine f.plane_eq_of_product y (J := Ioo (max x.time (y.time - ε)) y.time) isOpen_Ioo
    (Ioo_subset_Ioo_left (le_max_left _ _)) (fun t ht w ↦ ?_) ⟨max_lt h₂ ht, h₁⟩ hb
    (f.graph_target.le ⟨hb₀, atTime_zero _ _⟩)
  exact ((hε w).2 t ⟨(le_max_right _ _).trans_lt ht.1, ht.2.le⟩).trans (f.mem_target_iff w)

end ComparisonTheorems.CobordismCategory
