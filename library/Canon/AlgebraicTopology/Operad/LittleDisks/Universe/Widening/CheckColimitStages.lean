import Canon.AlgebraicTopology.Operad.LittleDisks.Universe


universe u v

open Function Topology Operad CoordinateFree

noncomputable section

namespace GOperad.LittleDisksUniverseColimit

variable {G : Type v} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

theorem injective_stageMap (𝒰 : GUniverse G U) (V : Submodule ℝ U) (j : ℕ) :
    Injective (α := LittleDiskConfig V j) (β := LittleDisksOfUniverseOps 𝒰 j)
      (LittleDiskConfig.map V.subtypeₗᵢ) := by
  intro c c' h
  refine Subtype.ext (funext fun r ↦ ?_)
  have h' := congrFun (congrArg Subtype.val h) r
  have h1 := congrArg LittleDisk.radius h'
  have h2 := congrArg LittleDisk.centre h'
  exact LittleDisk.ext h1 (Subtype.ext h2)

theorem isSeqColimit_stages (𝒰 : GUniverse G U) :
    ∀ A : 𝒰.IndexingSequence, ∀ j, IsSeqUnion (X := LittleDisksOfUniverseOps 𝒰 j)
      (fun n ↦ LittleDiskConfig (A.space n) j) fun n ↦
        LittleDiskConfig.map (A.space n).subtypeₗᵢ := by
  intro A j
  have hrc : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      Continuous fun d : LittleDisk E ↦ (d.radius, d.centre) := by
    intros; exact continuous_induced_dom
  have hmap : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] (f : E →ₗᵢ[ℝ] F), Continuous (LittleDiskConfig.map f (j := j)) := by
    intro E F _ _ _ _ f
    refine (continuous_pi fun r ↦ continuous_induced_rng.2 ?_).subtype_mk _
    have h := hrc.comp ((continuous_apply r).comp (continuous_subtype_val (p := fun c :
      Fin j → LittleDisk E ↦ Pairwise fun r s ↦ (c r).Apart (c s))))
    exact (continuous_fst.comp h).prodMk (f.continuous.comp (continuous_snd.comp h))
  choose N hN using A.exists_mem
  let ι : ∀ {V W : Submodule ℝ U}, V ≤ W → (V →ₗᵢ[ℝ] W) := fun h ↦
    { toLinearMap := Submodule.inclusion h, norm_map' := fun _ ↦ rfl }
  refine ⟨fun n ↦ injective_stageMap 𝒰 (A.space n) j, fun n ↦
    ⟨LittleDiskConfig.map (ι (A.monotone_space n.le_succ)), hmap _, rfl⟩, fun c ↦ ?_,
    fun W ↦ ?_⟩
  · obtain ⟨x₀, hx₀, -⟩ := 𝒰.exists_fixed
    exact ⟨max (N x₀) (Finset.univ.sup fun r ↦ N (c.1 r).centre), ⟨fun r ↦ ⟨(c.1 r).radius,
      ⟨(c.1 r).centre, A.monotone_space (le_max_of_le_right (Finset.le_sup
        (f := fun r ↦ N (c.1 r).centre) (Finset.mem_univ r))) (hN _)⟩, (c.1 r).radius_pos,
      (c.1 r).radius_add_norm_le, fun hs ↦ absurd (congrArg Subtype.val
        (hs.elim ⟨x₀, A.monotone_space (le_max_left _ _) (hN x₀)⟩ 0)) hx₀⟩,
      fun r s h ↦ (Operad.LittleDisk.apart_iff _ _).2 (by
        have := (Operad.LittleDisk.apart_iff _ _).1 (c.2 h)
        exact this)⟩, rfl⟩
  · refine isOpen_iSup_iff.trans ⟨fun h n ↦ isOpen_coinduced.1 (h ⟨_, A.space_mem n⟩),
      fun h V ↦ isOpen_coinduced.2 ?_⟩
    obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional V.1).2 V.2.1
    have hn : V.1 ≤ A.space (S.sup N) := by
      rw [← hS]
      exact Submodule.span_le.2 fun x hx ↦ A.monotone_space (Finset.le_sup hx) (hN x)
    exact (h _).preimage (hmap (ι hn))

theorem exists_eq_stageMap (𝒰 : GUniverse G U) (j : ℕ) (c : LittleDisksOfUniverseOps 𝒰 j) :
    ∃ V ∈ 𝒰.indexingSet.carrier, ∃ c' : LittleDiskConfig V j,
      LittleDiskConfig.map V.subtypeₗᵢ c' = c ∧
        Injective (α := LittleDiskConfig V j) (β := LittleDisksOfUniverseOps 𝒰 j)
          (LittleDiskConfig.map V.subtypeₗᵢ) := by
  obtain ⟨A, -⟩ := 𝒰.standardIndexingSet.exists_indexingSequence
  obtain ⟨n, c', hc'⟩ := (isSeqColimit_stages 𝒰 A j).exists_eq c
  exact ⟨A.space n, A.space_mem n, c', hc', injective_stageMap 𝒰 (A.space n) j⟩

end GOperad.LittleDisksUniverseColimit
