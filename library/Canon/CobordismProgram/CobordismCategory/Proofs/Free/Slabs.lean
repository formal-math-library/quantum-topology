import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Objects
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SlabManifold
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings

/-!
# Slabs and cuts of long manifolds as families of embeddings

Near each parameter the parts of long manifolds between two times near which they are products are
the images of one compact manifold with boundary, under embeddings that depend continuously on the
parameter.  The cuts at times where the long manifolds are vertical are the images of one closed
manifold.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_cutEmb`
* `ComparisonTheorems.CobordismCategory.exists_slabEmb`
-/

open Set Filter Function Manifold TopCat CobordismProgram CobordismProgram.Submanifolds
open CobordismProgram.Topological FurtherTheorems.TopologicalCobordism Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- A family of restrictions followed by a family of maps smooth along the fibres. -/
theorem isLocalRestriction_comp {V W W' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {P M : Type} [TopologicalSpace P] {ι : M → V} {G : M → P → W} (h : IsLocalRestriction ι G)
    {f : W × P → W'} (hf : IsSmoothAlongFibres f univ) :
    IsLocalRestriction ι fun m s ↦ f (G m s, s) := fun m s ↦ by
  obtain ⟨N, F, hN, hm, hF, hG⟩ := h m s
  exact ⟨N, fun q ↦ f (F q, q.2), hN, hm, isSmoothAlongFibres_comp hf hF fun _ _ ↦ trivial,
    fun m' s' h' ↦ congrArg (fun w ↦ f (w, s')) (hG m' s' h')⟩

variable {d N : ℕ} [NeZero d] {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
  {η : C(Y, infiniteGrassmannian d)} {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)} {g : S → Y}
  {a b : T → ℝ}

/-- **Cuts as embedded manifolds.** Near each parameter the cuts at the times `a` are the images of
one closed manifold under embeddings that depend continuously on the parameter. -/
theorem exists_cutEmb (hg : IsLongFamily η S g) (ha : Continuous a)
    (htan : ∀ s e, (e, s) ∈ S → e 0 = a s →
      EuclideanSpace.single 0 1 ∈ tangentSpan {e | (e, s) ∈ S} e) (s₀ : T) :
    ∃ (U : Set T) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M) (_ : IsManifold (𝓡 (d - 1)) ∞ M)
      (_ : CompactSpace M) (j : U → Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 (d - 1)) M),
      IsOpen U ∧ s₀ ∈ U ∧ Continuous j ∧
        ∀ s : U, (range fun m ↦ (j s).1 m) = {e | (e, (s : T)) ∈ S ∧ e 0 = a s} := by
  obtain ⟨U, M, _, _, _, _, q, hU, hsU, hq, hgr⟩ := Topological.exists_objectParam hg ha htan s₀
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    ((splitTime N).symm : _ →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ _ ℝ)
  have hL : Injective L := (splitTime N).symm.injective.comp (LinearMap.inl_injective (R := ℝ))
  have hj : ∀ (s : U) m, L ((q s).1.2.1.1 m) + EuclideanSpace.single 0 (a s) =
      (splitTime N).symm ((q s).1.2.1.1 m, a s) := fun s m ↦ by
    rw [← splitTime_symm_zero]
    refine ((splitTime N).symm.map_add _ _).symm.trans ?_
    simp
  have ht : ∀ s : U, (q s).1.1 = a s := fun s ↦ congrArg Prod.fst (hgr s)
  have hι : ∀ (s : U) m, finiteCoordinates (N + 1)
      (L ((q s).1.2.1.1 m) + EuclideanSpace.single 0 (a s)) =
        GMTW.ambient N ((q s).1.2.1.1 m, (q s).1.1) := fun s m ↦ by
    rw [hj, finiteCoordinates_splitTime_symm, ht]
  refine ⟨U, M, inferInstance, inferInstance, inferInstance, inferInstance, fun s ↦
    ⟨⟨_, contMDiff_affine (q s).1.2.1 L (EuclideanSpace.single 0 (a s))⟩,
      isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_affine _ _ _)
        (fun m m' h ↦ (q s).1.2.1.2.isEmbedding.injective (hL (add_right_cancel h)))
        (injective_mfderiv_affine _ hL _)⟩,
    hU, hsU, continuous_emb_affine (f := fun s ↦ (q s).1.2.1) (by fun_prop) continuous_const
      (c := fun s : U ↦ EuclideanSpace.single 0 (a s)) ?_ fun _ _ ↦ rfl, fun s ↦ ?_⟩
  · simp only [← splitTime_symm_zero]
    fun_prop
  · have h := congrArg Prod.snd (hgr s)
    refine Subset.antisymm ?_ fun e ⟨he, he0⟩ ↦ ?_
    · rintro _ ⟨m, rfl⟩
      obtain ⟨⟨e, he, hme⟩, h0⟩ := h.le ⟨m, rfl⟩
      obtain rfl := finiteCoordinates_injective (N + 1) ((hι s m).trans (congrArg Prod.fst hme))
      refine ⟨he, ?_⟩
      rw [Icc_self] at h0
      exact (time_finiteCoordinates _).symm.trans ((congrArg GMTW.time (hι s m)).trans h0)
    · obtain ⟨m, hm⟩ := h.ge ⟨⟨e, he, rfl⟩, by
        rw [Icc_self]
        exact (time_finiteCoordinates e).trans he0⟩
      exact ⟨m, finiteCoordinates_injective (N + 1) ((hι s m).trans (congrArg Prod.fst hm))⟩

/-- **Slabs as embedded manifolds.** Near each parameter the parts between the times `a` and `b` are
the images of one compact manifold, whose boundary lies at these times, under embeddings that depend
continuously on the parameter. -/
theorem exists_slabEmb (hg : IsLongFamily η S g) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ s, a s < b s) {s₀ : T} {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ᶠ s in 𝓝 s₀, IsInvariantAt g ε s (a s) ∧ IsInvariantAt g ε s (b s)) :
    ∃ (U : Set T) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace d) M)
      (_ : IsManifold (𝓡∂ d) ∞ M) (_ : CompactSpace M)
      (j : U → Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡∂ d) M), IsOpen U ∧ s₀ ∈ U ∧ Continuous j ∧
      ∀ s : U, (range fun m ↦ (j s).1 m) = {e | (e, (s : T)) ∈ S ∧ e 0 ∈ Icc (a s) (b s)} ∧
        ∀ m, m ∈ (𝓡∂ d).boundary M ↔ (j s).1 m 0 = a s ∨ (j s).1 m 0 = b s := by
  obtain ⟨ε', hε', hε₁, hnear⟩ := eventually_isCollaredAt ha hb hab hε hcol
  obtain ⟨hK, δ, U, F, hU, hsU, hF⟩ := hg.exists_slabMap ha hb hab hε' hnear.self_of_nhds
  obtain ⟨_, _, hval, hx⟩ := hg.exists_chartedSpace_slabPart ha hb hab hε' hnear.self_of_nhds
  have := isCompact_iff_compactSpace.1 hK
  have ha' : Continuous fun s : U ↦ a s := ha.comp continuous_subtype_val
  have hb' : Continuous fun s : U ↦ b s := hb.comp continuous_subtype_val
  have hr : IsLocalRestriction (Subtype.val : slabPart S a b s₀ → _)
      fun m (s : U) ↦ stretch a b (F (m, s), s) :=
    isLocalRestriction_comp (f := stretch (fun s : U ↦ a s) fun s : U ↦ b s) hF.isLocalRestriction
      (isSmoothAlongFibres_stretch ha' hb')
  have hinj : ∀ (s : U) (x : slabPart S a b s₀), Injective (mfderiv (𝓡∂ d)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
        (fun m : slabPart S a b s₀ ↦ stretch a b (F (m, s), s)) x) := fun s x ↦ by
    have h₁ : HasFDerivAt (fun e ↦ stretch a b (e, (s : T)))
        (fibreDeriv (stretch a b) (F (x, s), s)) (F (x, s)) :=
      (((isSmoothAlongFibres_stretch (N := N) ha hb).1 (F (x, s), s)
        trivial).differentiableAt (by simp)).hasFDerivAt
    have h₂ : mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
        (fun m : slabPart S a b s₀ ↦ stretch a b (F (m, s), s)) x = _ :=
      (h₁.hasMFDerivAt.comp x ((hF.isLocalRestriction.contMDiff hval s
        x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h₂]
    exact ((fibreDeriv (stretch a b) (F (x, s), s)).toLinearMap.injective_iff_surjective.2
      (surjective_fibreDeriv_stretch hab _)).comp (hF.isNormalMap.injective_mfderiv
        (fun _ h ↦ h.1) Subtype.prop hval s.2 (hx x).1)
  refine ⟨U, slabPart S a b s₀, inferInstance, inferInstance, inferInstance, inferInstance,
    fun s ↦ ⟨⟨_, hr.contMDiff hval s⟩, isSmoothEmbedding_of_compact (hr.contMDiff hval s) ?_
      (hinj s)⟩, hU, hsU, continuous_induced_rng.2 (hr.continuous_mk hval),
        fun s ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · refine fun x y h ↦ Subtype.ext ((hF.bijOn s s.2).injOn x.2 y.2 ?_)
    have h' : splitTime N (stretch a b (F (x, s), (s : T))) =
        splitTime N (stretch a b (F (y, s), (s : T))) := congrArg (splitTime N) h
    rw [splitTime_stretch, splitTime_stretch] at h'
    have h₁ := congrArg Prod.fst h'
    have h₂ := mul_left_cancel₀ (sub_ne_zero.2 (hab s).ne') (add_left_cancel (congrArg Prod.snd h'))
    exact (splitTime N).injective (Prod.ext h₁ h₂)
  · refine Subset.antisymm ?_ fun e ⟨he, he0⟩ ↦ ?_
    · rintro _ ⟨m, rfl⟩
      have hm := (hF.bijOn s s.2).mapsTo m.2
      exact ⟨hm.1, stretch_zero_mem_Icc (q := (F (m, s), (s : T))) (hab s) (mem_slab_iff.1 hm.2)⟩
    · obtain ⟨e, h₀, rfl⟩ := exists_stretch_eq (hab s) he0
      obtain ⟨m, hm, rfl⟩ := (hF.bijOn s s.2).surjOn ⟨he, mem_slab_iff.2 h₀⟩
      exact ⟨⟨m, hm⟩, rfl⟩
  · have h₀ : b s - a s ≠ 0 := sub_ne_zero.2 (hab s).ne'
    refine (hx m).2.trans (or_congr ((hF.eq_iff s s.2 m m.2 0 (.inl rfl)).trans ?_)
      ((hF.eq_iff s s.2 m m.2 1 (.inr rfl)).trans ?_))
    · exact (by rw [stretch_zero]; simp [h₀] : stretch a b (F (m, s), (s : T)) 0 = a s ↔ _).symm
    · refine Iff.symm (?_ : stretch a b (F (m, s), (s : T)) 0 = b s ↔ _)
      rw [stretch_zero]
      constructor
      · intro h
        exact mul_left_cancel₀ h₀ (by linarith)
      · intro h
        rw [h]
        ring

end ComparisonTheorems.CobordismCategory
