import Canon.CobordismProgram.CobordismCategory.ArrowTopology
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.StableMappingClass.HomSpaces.SlabCharts

/-!
# Embedded cobordisms are images of manifolds

The topology on the morphisms of the cobordism category `C_θ` comes from embeddings of abstract
manifolds. Every object is the image of a closed manifold, and every cobordism is the image of a
compact manifold with boundary, so every morphism is seen by this topology.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_objectParam`
* `ComparisonTheorems.CobordismCategory.exists_cobordismParam`
* `ComparisonTheorems.CobordismCategory.mem_boundary_iff`: the boundary is the part in the walls.
-/

open CategoryTheory HigherBord Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The inclusion of `ℝ^N` in `ℝ × ℝ^N` at the time `0`. -/
def atZero (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.cons 0 v.ofLp)
      map_add' := fun v w ↦ by ext i; cases i using Fin.cases <;> simp
      map_smul' := fun c v ↦ by ext i; cases i using Fin.cases <;> simp }

/-- The inclusion at the time `0`, followed by forgetting the time, is the identity. -/
theorem forgetTime_atZero {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    forgetTime N (atZero N v) = v := by
  ext i
  simp [atZero, forgetTime_apply]

/-- **Every object of `C_θ` is the image of a closed manifold** under a smooth embedding. -/
theorem exists_objectParam (x : Obj θ) :
    ∃ (N : ℕ) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M) (_ : IsManifold (𝓡 (d - 1)) ∞ M)
      (_ : CompactSpace M) (q : ObjectParam θ N M), q.1 = x := by
  obtain ⟨N, M, l, hM, hs, -, -, hG⟩ := x.exists_lift
  have := isCompact_iff_compactSpace.1 hM
  obtain ⟨cs, hman, hsm, hinj, -, -⟩ := exists_chartedSpace_of_isSubmanifold
    (ι := (Subtype.val : M → EuclideanSpace ℝ (Fin N))) .subtypeVal (by rwa [Subtype.range_val])
  let A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) := fun p ↦
    atZero N p + EuclideanSpace.single 0 x.time
  have hA : ContDiff ℝ ∞ A := (atZero N).contDiff.add contDiff_const
  have hA' : ∀ p, HasFDerivAt A (atZero N) p := fun p ↦ (atZero N).hasFDerivAt.add_const _
  have hf : ∀ p, forgetTime N (A p) = p := fun p ↦ by
    ext i
    simp [A, atZero, forgetTime_apply]
  have h₀ : ∀ p, A p 0 = x.time := fun p ↦ by simp [A, atZero]
  let e : C^∞⟮𝓡 (d - 1), M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))), EuclideanSpace ℝ (Fin (N + 1))⟯ :=
    ⟨A ∘ Subtype.val, hA.contMDiff.comp hsm⟩
  have he : IsSmoothEmbedding (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) ∞ e := by
    refine isSmoothEmbedding_of_injective_mfderiv (by simp) e.contMDiff
      (fun p q h ↦ Subtype.ext ?_) fun p ↦ ?_
    · rw [← hf p, ← hf q]
      exact congrArg _ h
    · have h := (hA' p).hasMFDerivAt.comp p (hsm.mdifferentiable (by simp) p).hasMFDerivAt
      exact h.mfderiv ▸ (Function.LeftInverse.injective forgetTime_atZero).comp (hinj p)
  refine ⟨N, M, _, cs, hman, this, ⟨x, ⟨e, he⟩, l, hG ▸ congrArg range (funext fun p ↦ ?_)⟩, rfl⟩
  exact Prod.ext ((atTime_forgetTime (h₀ p)).symm.trans (by rw [hf])) rfl

/-- The points of a set, each with its label, have the points of this set as first components. -/
theorem mem_image_fst_range_iff {X Y Z : Type*} {e : X → Y} (he : Function.Injective e) {W : Set X}
    (l : W → Z) (p : X) : e p ∈ Prod.fst '' range (fun q : W ↦ (e q, l q)) ↔ p ∈ W := by
  rw [← range_comp]
  exact ⟨fun ⟨q, hq⟩ ↦ he hq ▸ q.2, fun h ↦ ⟨⟨p, h⟩, rfl⟩⟩

variable {x y : Obj θ}

/-- **A cobordism and its collars.** A cobordism is the part between the walls of a submanifold of
`ℝ × ℝ^N` that is a product with a line near the walls. -/
theorem Cobordism.exists_prolongation (f : Cobordism x y) :
    ∃ (N : ℕ) (W P : Set (EuclideanSpace ℝ (Fin (N + 1)))) (l : C(W, B)), d ≤ N + 1 ∧
      IsCompact W ∧ IsSubmanifold d P ∧ (∀ p, p ∈ W ↔ p ∈ P ∧ p 0 ∈ Icc x.time y.time) ∧
      (∀ p ∈ W, p 0 = x.time ∨ p 0 = y.time → EuclideanSpace.single 0 1 ∈ tangentSpace P p) ∧
      f.graph = range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p) := by
  obtain ⟨N₁, h₁⟩ := f.exists_stage
  obtain ⟨N₂, h₂⟩ := x.exists_stage
  obtain ⟨N₃, h₃⟩ := y.exists_stage
  let N := N₁ + N₂ + N₃ + d
  obtain ⟨W, l, hW, hs, hG⟩ := h₁ N (by omega)
  obtain ⟨M₀, l₀, hM₀, hG₀⟩ := h₂ N (by omega)
  obtain ⟨M₁, l₁, hM₁, hG₁⟩ := h₃ N (by omega)
  obtain ⟨ε, hε, hc⟩ := f.exists_collars
  have hfW : ∀ p, TopCat.finiteCoordinates (N + 1) p ∈ Prod.fst '' f.graph ↔ p ∈ W :=
    hG ▸ mem_image_fst_range_iff (TopCat.finiteCoordinates_injective _) l
  have hx : ∀ v, atTime x.time (TopCat.finiteCoordinates N v) ∈ Prod.fst '' x.graph ↔ v ∈ M₀ :=
    hG₀ ▸ mem_image_fst_range_iff
      ((atTime_injective _).comp (TopCat.finiteCoordinates_injective _)) l₀
  have hy : ∀ v, atTime y.time (TopCat.finiteCoordinates N v) ∈ Prod.fst '' y.graph ↔ v ∈ M₁ :=
    hG₁ ▸ mem_image_fst_range_iff
      ((atTime_injective _).comp (TopCat.finiteCoordinates_injective _)) l₁
  have hc₀ : ∀ p, p 0 ∈ Ico x.time (x.time + ε) → (p ∈ W ↔ forgetTime N p ∈ M₀) := fun p hp ↦ by
    rw [← hfW, ← atTime_forgetTime rfl, (hc _).1 _ hp, f.mem_source_iff, hx]
  have hc₁ : ∀ p, p 0 ∈ Ioc (y.time - ε) y.time → (p ∈ W ↔ forgetTime N p ∈ M₁) := fun p hp ↦ by
    rw [← hfW, ← atTime_forgetTime rfl, (hc _).2 _ hp, f.mem_target_iff, hy]
  have hWt : ∀ p ∈ W, p 0 ∈ Icc x.time y.time := fun p hp ↦ by
    obtain ⟨q, hq, hqp⟩ := (hfW p).2 hp
    rw [← finiteCoordinates_succ_zero, ← hqp]
    exact f.time_mem hq
  let δ := min ε (y.time - x.time)
  have hδ : 0 < δ := lt_min hε (sub_pos.2 f.time_lt)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδt : δ ≤ y.time - x.time := min_le_right _ _
  let P : Set (EuclideanSpace ℝ (Fin (N + 1))) := {p | p 0 ≤ x.time ∧ forgetTime N p ∈ M₀ ∨ p ∈ W ∨
    y.time ≤ p 0 ∧ forgetTime N p ∈ M₁}
  have hP₀ : ∀ p, p 0 < x.time + δ → (p ∈ P ↔ forgetTime N p ∈ M₀) := fun p hp ↦ by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (h | h | h)
      · exact h.2
      · exact (hc₀ p ⟨(hWt p h).1, by linarith⟩).1 h
      · linarith [h.1]
    · rcases le_total (p 0) x.time with h' | h'
      · exact .inl ⟨h', h⟩
      · exact .inr (.inl ((hc₀ p ⟨h', by linarith⟩).2 h))
  have hP₁ : ∀ p, y.time - δ < p 0 → (p ∈ P ↔ forgetTime N p ∈ M₁) := fun p hp ↦ by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (h | h | h)
      · linarith [h.1]
      · exact (hc₁ p ⟨by linarith, (hWt p h).2⟩).1 h
      · exact h.2
    · rcases le_total y.time (p 0) with h' | h'
      · exact .inr (.inr ⟨h', h⟩)
      · exact .inr (.inl ((hc₁ p ⟨by linarith, h'⟩).2 h))
  have hP : ∀ p, p 0 ∈ Icc x.time y.time → (p ∈ P ↔ p ∈ W) := fun p hp ↦ by
    refine ⟨?_, fun h ↦ .inr (.inl h)⟩
    rintro (h | h | h)
    · exact (hc₀ p ⟨hp.1, by linarith [h.1]⟩).2 h.2
    · exact h
    · exact (hc₁ p ⟨by linarith [h.1], hp.2⟩).2 h.2
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin (N + 1)) ↦ p 0 := by fun_prop
  have hsub : ∀ {M O : Set (EuclideanSpace ℝ (Fin (N + 1)))} {V p}, IsOpen O → p ∈ O →
      (∀ q ∈ O, q ∈ P ↔ q ∈ M) → IsSubmersiveOnAt d M (TopCat.finiteCoordinates (N + 1)) V p →
      ∃ (c : ℕ) (F : EuclideanSpace ℝ (Fin (N + 1)) → Fin c → ℝ),
        c + d = Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) ∧ IsLocalEquation P p F := by
    intro M O V p hO hp hM h
    obtain ⟨⟨c, F, hF⟩, -⟩ := (isSubmersiveOnAt_iff_map_tangentSpace h.1).1 h
    exact ⟨c, F, hF.1, hF.2.congr_inter hO hp (ext fun q ↦ and_congr_left fun hq ↦ (hM q hq).symm)⟩
  have htan : ∀ {M : Set (EuclideanSpace ℝ (Fin N))} {O p}, IsOpen O → p ∈ O → p ∈ P →
      (∀ q ∈ O, q ∈ P ↔ forgetTime N q ∈ M) → EuclideanSpace.single 0 1 ∈ tangentSpace P p := by
    intro M O p hO hp hpP hM
    have hγ : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single 0 (1 : ℝ))
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p
    refine mem_tangentSpace_of_hasDerivAt hγ (by simp) ?_
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa))] with t ht
    rw [hM _ ht, map_add, map_smul, show forgetTime N (EuclideanSpace.single 0 1) = 0 by
      ext i; simp [forgetTime_apply], smul_zero, add_zero]
    exact (hM p hp).1 hpP
  have hO₀ : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | p 0 < x.time + δ} :=
    isOpen_lt hcont continuous_const
  have hO₁ : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | y.time - δ < p 0} :=
    isOpen_lt continuous_const hcont
  refine ⟨N, W, P, l, by omega, hW, fun p hp ↦ ?_, fun p ↦ ⟨fun h ↦ ⟨.inr (.inl h), hWt p h⟩,
    fun h ↦ (hP p h.2).1 h.1⟩, fun p hp h ↦ ?_, hG⟩
  · rcases lt_or_ge (p 0) (x.time + δ) with h | h
    · exact hsub hO₀ h hP₀ (hM₀ p ((hP₀ p h).1 hp))
    rcases lt_or_ge (y.time - δ) (p 0) with h' | h'
    · exact hsub hO₁ h' hP₁ (hM₁ p ((hP₁ p h').1 hp))
    have hp' : p 0 ∈ Ioo x.time y.time := ⟨by linarith, by linarith⟩
    exact hsub (isOpen_Ioo.preimage hcont) hp' (fun q hq ↦ hP q (Ioo_subset_Icc_self hq))
      (hs ⟨p, (hP p (Ioo_subset_Icc_self hp')).1 hp⟩ hp')
  · rcases h with h | h
    · exact htan hO₀ (by simpa [h]) (.inr (.inl hp)) hP₀
    · exact htan hO₁ (by simpa [h]) (.inr (.inl hp)) hP₁

/-- The part between two walls of a submanifold that has the direction of the times as a tangent
vector at the walls is a manifold with boundary, the boundary being the part in the walls. -/
theorem exists_chartedSpace_slab {d N : ℕ} {a b : ℝ} (hab : a < b) (hd : d ≤ N + 1)
    {W P : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hW : IsCompact W) (hP : IsSubmanifold d P)
    (hWP : ∀ p, p ∈ W ↔ p ∈ P ∧ p 0 ∈ Icc a b)
    (hv : ∀ p ∈ W, p 0 = a ∨ p 0 = b → EuclideanSpace.single 0 1 ∈ tangentSpace P p) :
    ∃ (_ : ChartedSpace (BoundaryModel d) W) (_ : IsManifold (boundaryModel d) ∞ W),
      IsSmoothEmbedding (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) ∞
        (Subtype.val : W → EuclideanSpace ℝ (Fin (N + 1))) ∧
      ∀ p : W, p ∈ (boundaryModel d).boundary W ↔ p.1 0 = a ∨ p.1 0 = b := by
  have := isCompact_iff_compactSpace.1 hW
  cases d with
  | zero =>
    have h₀ : ∀ p ∈ W, ¬ (p 0 = a ∨ p 0 = b) := fun p hp h ↦ by
      have h₁ := hv p hp h
      simp [Submodule.finrank_eq_zero.1 (finrank_tangentSpace hP ((hWP p).1 hp).1)] at h₁
    have hs : IsSubmanifold 0 W := fun p hp ↦ by
      obtain ⟨c, F, hc, hF⟩ := hP p ((hWP p).1 hp).1
      have hp' := ((hWP p).1 hp).2
      refine ⟨c, F, hc, hF.congr_inter (W := {p | p 0 ∈ Ioo a b})
        (isOpen_Ioo.preimage (by fun_prop))
        ⟨hp'.1.lt_of_ne fun h ↦ h₀ p hp (.inl h.symm), hp'.2.lt_of_ne fun h ↦ h₀ p hp (.inr h)⟩
        (ext fun q ↦ and_congr_left fun hq ↦ ?_)⟩
      exact ⟨fun h ↦ (hWP q).2 ⟨h, Ioo_subset_Icc_self hq⟩, fun h ↦ ((hWP q).1 h).1⟩
    obtain ⟨cs, hman, hsm, hinj, -, -⟩ := exists_chartedSpace_of_isSubmanifold
      (ι := (Subtype.val : W → EuclideanSpace ℝ (Fin (N + 1)))) .subtypeVal
      (by rwa [Subtype.range_val])
    have hb : (𝓡 0).boundary W = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
    exact ⟨cs, hman,
      isSmoothEmbedding_of_injective_mfderiv (by simp) hsm Subtype.val_injective hinj,
      fun p ↦ iff_of_false (hb ▸ notMem_empty p) (h₀ p p.2)⟩
  | succ m =>
    let H : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hc := StableMappingClass.HomSpaces.exists_domainChart_slab (m := m) (H := H) hab hWP
      (fun p hp ↦ hP p ((hWP p).1 hp).1) fun p hp h ↦ ⟨_, hv p hp h, by simp [H]⟩
    have hc' := fun p ↦ (hc p).imp fun _ h ↦ h.1
    let _ := DomainChart.chartedSpace hc'
    have := DomainChart.isManifold hc'
    refine ⟨_, this, HalfSpace.isSmoothEmbedding_of_injective_mfderiv
      (by rwa [finrank_euclideanSpace_fin])
      (DomainChart.contMDiff_val hc') Subtype.val_injective (DomainChart.injective_mfderiv_val hc'),
      fun p ↦ ?_⟩
    exact Set.ext_iff.1 (StableMappingClass.HomSpaces.boundary_eq_of_slabChart
      (fun q hq ↦ ((hWP q).1 hq).2) hc) p

/-- **Every cobordism is the image of a compact manifold with boundary** under a smooth embedding
that takes the boundary, and nothing else, to the walls. -/
theorem Cobordism.exists_embedding (f : Cobordism x y) :
    ∃ (N : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (BoundaryModel d) M)
      (_ : IsManifold (boundaryModel d) ∞ M) (_ : CompactSpace M)
      (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M) (l : C(M, B)),
      (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph ∧
      ∀ m, m ∈ (boundaryModel d).boundary M ↔ j.1 m 0 = x.time ∨ j.1 m 0 = y.time := by
  obtain ⟨N, W, P, l, hd, hW, hP, hWP, hv, hG⟩ := f.exists_prolongation
  obtain ⟨cs, hman, he, hb⟩ := exists_chartedSpace_slab f.time_lt hd hW hP hWP hv
  exact ⟨N, W, _, cs, hman, isCompact_iff_compactSpace.1 hW, ⟨⟨_, he.contMDiff⟩, he⟩, l, hG.symm,
    hb⟩

/-- Every cobordism is seen by the topology of the morphisms. -/
theorem exists_cobordismParam (f : Cobordism x y) :
    ∃ (N : ℕ) (ε : ℝ) (_ : 0 < ε) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (BoundaryModel d) M) (_ : IsManifold (boundaryModel d) ∞ M)
      (_ : CompactSpace M) (q : CobordismParam θ N ε M),
      (Arrow.mk (Hom.cobordism q.2.2.1 : q.1 ⟶ q.2.1) : Arrow (Obj θ)) =
        (Arrow.mk (Hom.cobordism f : x ⟶ y) : Arrow (Obj θ)) := by
  obtain ⟨N, M, _, _, _, _, j, l, h, -⟩ := f.exists_embedding
  obtain ⟨ε, hε, hc⟩ := f.exists_collars
  exact ⟨N, ε, hε, M, _, _, ‹_›, ‹_›, ⟨x, y, f, j, l, h, hc⟩, rfl⟩

section Embeddings

variable {E H M M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] {N N' n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- An embedding in `ℝ^N` gives one in `ℝ^n`, `N ≤ n`, with the same points of `ℝ^∞`. -/
theorem exists_immersion_of_le (h : N ≤ n) (j : Emb (EuclideanSpace ℝ (Fin N)) I M) :
    ∃ g : M → EuclideanSpace ℝ (Fin n), ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g ∧
      (∀ m, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g m)) ∧
      Function.Injective g ∧
      ∀ m, TopCat.finiteCoordinates n (g m) = TopCat.finiteCoordinates N (j.1 m) := by
  obtain ⟨A, hA⟩ := exists_inclusion h
  have hi : Function.Injective A := fun v w e ↦ TopCat.finiteCoordinates_injective N
    ((hA v).symm.trans ((congrArg _ e).trans (hA w)))
  refine ⟨A ∘ j.1, A.contMDiff.comp j.1.contMDiff, fun m ↦ ?_, hi.comp j.2.isEmbedding.injective,
    fun m ↦ hA _⟩
  have h := A.hasMFDerivAt.comp m (j.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt
  exact h.mfderiv ▸ hi.comp ((j.2.isImmersion.isImmersionAt m).mfderiv_injective (k := ∞) (by simp))

/-- Embeddings of compact manifolds with the same image in `ℝ^∞` differ by a diffeomorphism. -/
theorem exists_diffeomorph_of_range_eq [CompactSpace M] [CompactSpace M']
    (j : Emb (EuclideanSpace ℝ (Fin N)) I M) (j' : Emb (EuclideanSpace ℝ (Fin N')) I M')
    (h : (range fun m ↦ TopCat.finiteCoordinates N (j.1 m)) =
      range fun m ↦ TopCat.finiteCoordinates N' (j'.1 m)) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M',
      ∀ m, TopCat.finiteCoordinates N' (j'.1 (Φ m)) = TopCat.finiteCoordinates N (j.1 m) := by
  obtain ⟨g, hg, hgd, hi, hgj⟩ := exists_immersion_of_le (le_max_left N N') j
  obtain ⟨g', hg', hgd', hi', hgj'⟩ := exists_immersion_of_le (le_max_right N N') j'
  have h₁ : ∀ m, ∃ m', g' m' = g m := fun m ↦ (h.le ⟨m, rfl⟩).imp fun m' hm ↦
    TopCat.finiteCoordinates_injective _ ((hgj' m').trans (hm.trans (hgj m).symm))
  have h₂ : ∀ m', ∃ m, g m = g' m' := fun m' ↦ (h.ge ⟨m', rfl⟩).imp fun m hm ↦
    TopCat.finiteCoordinates_injective _ ((hgj m).trans (hm.trans (hgj' m').symm))
  choose φ hφ using h₁
  choose ψ hψ using h₂
  refine ⟨⟨⟨φ, ψ, fun m ↦ hi ((hψ _).trans (hφ m)), fun m' ↦ hi' ((hφ _).trans (hψ m'))⟩,
    contMDiff_of_comp_eq_of_injective_mfderiv hg' hi' hgd' hg hφ,
    contMDiff_of_comp_eq_of_injective_mfderiv hg hi hgd hg' hψ⟩, fun m ↦ ?_⟩
  exact (hgj' _).symm.trans ((congrArg _ (hφ m)).trans (hgj m))

end Embeddings

/-- In every embedding of a manifold onto a cobordism, the boundary is the part in the walls. -/
theorem Cobordism.mem_boundary_iff (f : Cobordism x y) {N : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] [CompactSpace M]
    (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M) (l : C(M, B))
    (h : (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph) (m : M) :
    m ∈ (boundaryModel d).boundary M ↔ j.1 m 0 = x.time ∨ j.1 m 0 = y.time := by
  obtain ⟨N', M', _, _, _, _, j', l', h', hb⟩ := f.exists_embedding
  have hr : (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j.1 m)) =
      range fun m ↦ TopCat.finiteCoordinates (N' + 1) (j'.1 m) := by
    have hr := congrArg (image Prod.fst) (h.trans h'.symm)
    rwa [← range_comp, ← range_comp] at hr
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq j j' hr
  have h₀ : j'.1 (Φ m) 0 = j.1 m 0 := by
    rw [← finiteCoordinates_succ_zero, hΦ, finiteCoordinates_succ_zero]
  rw [← Φ.preimage_boundary (by simp), mem_preimage, hb, h₀]

/-- The boundary is the part in the walls, for the parameters of the space of morphisms. -/
theorem mem_boundary_iff {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] [CompactSpace M]
    (q : CobordismParam θ N ε M) (m : M) : m ∈ (boundaryModel d).boundary M ↔
      q.2.2.2.1.1 m 0 = q.1.time ∨ q.2.2.2.1.1 m 0 = q.2.1.time :=
  q.2.2.1.mem_boundary_iff q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 m

end ComparisonTheorems.CobordismCategory
