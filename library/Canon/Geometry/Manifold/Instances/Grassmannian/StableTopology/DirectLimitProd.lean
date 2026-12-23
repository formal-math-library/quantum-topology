import Canon.Lemmas.Topology.RealInfinityStages
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTriviality
import Canon.Topology.SequentialColimit.Lemmas


open Set Topology

namespace Topology

section DirectLimitProd

variable {X : Type*} {S : ℕ → Set X} {t : ∀ k, TopologicalSpace (S k)}

theorem isSeqColimit_directLimitTopology (hS : ∀ k, S k ⊆ S (k + 1))
    (hcov : ∀ x, ∃ k, x ∈ S k) (hcont : ∀ k, Continuous[t k, t (k + 1)] (inclusion (hS k))) :
    @IsSeqUnion X (directLimitTopology S t) (fun k ↦ S k) t fun k ↦ ((↑) : S k → X) := by
  let _ := directLimitTopology S t
  refine ⟨fun _ ↦ Subtype.val_injective, fun k ↦ ⟨inclusion (hS k), hcont k, rfl⟩,
    fun x ↦ ?_, fun U ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hcov x
    exact ⟨k, ⟨x, hk⟩, rfl⟩
  · show IsOpen[⨆ k, TopologicalSpace.coinduced ((↑) : S k → X) (t k)] U ↔ _
    simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem IsSeqUnion.eq_directLimitTopology [τ : TopologicalSpace X]
    (h : IsSeqUnion (fun k ↦ S k) fun k ↦ ((↑) : S k → X)) : τ = directLimitTopology S t := by
  refine TopologicalSpace.ext_iff.2 fun U ↦ (h.isOpen_iff U).trans ?_
  show _ ↔ IsOpen[⨆ k, TopologicalSpace.coinduced ((↑) : S k → X) (t k)] U
  simp only [isOpen_iSup_iff, isOpen_coinduced]

variable [∀ k, LocallyCompactSpace (S k)] {Y : Type*} {T : ℕ → Set Y}
  {u : ∀ k, TopologicalSpace (T k)} [∀ k, LocallyCompactSpace (T k)]

theorem directLimitTopology_prod (hS : ∀ k, S k ⊆ S (k + 1)) (hT : ∀ k, T k ⊆ T (k + 1))
    (hScov : ∀ x, ∃ k, x ∈ S k) (hTcov : ∀ y, ∃ k, y ∈ T k)
    (hScont : ∀ k, Continuous[t k, t (k + 1)] (inclusion (hS k)))
    (hTcont : ∀ k, Continuous[u k, u (k + 1)] (inclusion (hT k))) :
    @instTopologicalSpaceProd X Y (directLimitTopology S t) (directLimitTopology T u) =
      directLimitTopology (fun k ↦ S k ×ˢ T k)
        (fun k ↦ TopologicalSpace.induced (Equiv.Set.prod (S k) (T k))
          (@instTopologicalSpaceProd _ _ (t k) (u k))) := by
  let _ := directLimitTopology S t
  let _ := directLimitTopology T u
  have h := (isSeqColimit_directLimitTopology hS hScov hScont).prod
    (isSeqColimit_directLimitTopology hT hTcov hTcont)
  refine TopologicalSpace.ext_iff.2 fun U ↦ (h.isOpen_iff U).trans ?_
  show _ ↔ IsOpen[⨆ k, TopologicalSpace.coinduced ((↑) : ↥(S k ×ˢ T k) → X × Y) _] U
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  refine forall_congr' fun k ↦ ?_
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    exact ⟨_, hU, rfl⟩
  · rintro ⟨V, hV, hVU⟩
    have hV' : V = Prod.map ((↑) : S k → X) ((↑) : T k → Y) ⁻¹' U :=
      (Equiv.Set.prod (S k) (T k)).surjective.preimage_injective hVU
    exact hV' ▸ hV

end DirectLimitProd

section ProdConst

variable {X : Type*} [TopologicalSpace X] {Xs : ℕ → Type*} [∀ n, TopologicalSpace (Xs n)]
  {ι : ∀ n, Xs n → X} {Y : Type*} [TopologicalSpace Y]

theorem IsSeqUnion.prod_const [∀ n, LocallyCompactSpace (Xs n)] [LocallyCompactSpace Y]
    (h : IsSeqUnion Xs ι) :
    IsSeqUnion (fun n ↦ Xs n × Y) fun n ↦ Prod.map (ι n) (id : Y → Y) :=
  h.prod (X := X) (Y := Y) (Ys := fun _ ↦ Y) (κ := fun _ ↦ id)
    ⟨fun _ ↦ Function.injective_id, fun _ ↦ ⟨id, continuous_id, rfl⟩, fun y ↦ ⟨0, y, rfl⟩,
      fun _ ↦ ⟨fun hU _ ↦ hU, fun hU ↦ hU 0⟩⟩

end ProdConst

end Topology

namespace RealInfinity

theorem stage_subset_succ (k : ℕ) : stage k ⊆ stage (k + 1) :=
  fun _ hx i hi ↦ hx i (Nat.le_of_succ_le hi)

theorem exists_stage_mem (x : RealInfinity) : ∃ k, x ∈ stage k := by
  refine ⟨(x : ℕ →₀ ℝ).support.sup id + 1, fun i hi ↦ ?_⟩
  show (x : ℕ →₀ ℝ) i = 0
  by_contra hne
  have hle : i ≤ (x : ℕ →₀ ℝ).support.sup id :=
    Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

theorem continuous_inclusion_stage (k : ℕ) :
    Continuous[stageTopology k, stageTopology (k + 1)] (inclusion (stage_subset_succ k)) := by
  let _ := stageTopology k
  let _ := stageTopology (k + 1)
  exact continuous_induced_rng.2 continuous_induced_dom

theorem locallyCompactSpace_stage (k : ℕ) :
    @LocallyCompactSpace (stage k) (stageTopology k) := by
  let _ := stageTopology k
  let ψ : stage k → (Fin k → ℝ) := fun x i ↦ (x : RealInfinity) i
  let θ : (Fin k → ℝ) → (ℕ → ℝ) := fun v i ↦ if h : i < k then v ⟨i, h⟩ else 0
  have hθ : Continuous θ := continuous_pi fun i ↦ by
    by_cases h : i < k
    · simp only [θ, dif_pos h]
      exact continuous_apply _
    · simp only [θ, dif_neg h]
      exact continuous_const
  have hcomp : θ ∘ ψ = fun x : stage k ↦ ⇑(x : RealInfinity) := by
    funext x i
    by_cases h : i < k
    · simp only [Function.comp_apply, θ, ψ, dif_pos h]
    · simp only [Function.comp_apply, θ, dif_neg h]
      exact (x.2 i (not_lt.1 h)).symm
  have hψ : Continuous ψ :=
    continuous_pi fun i ↦ (continuous_apply (i : ℕ)).comp continuous_induced_dom
  have hind : IsInducing ψ := IsInducing.of_comp hψ hθ (by rw [hcomp]; exact ⟨rfl⟩)
  have hinj : Function.Injective ψ := fun x y hxy ↦ by
    have := congrArg θ hxy
    change (θ ∘ ψ) x = (θ ∘ ψ) y at this
    rw [hcomp] at this
    exact Subtype.ext (DFunLike.coe_injective (F := ℕ →₀ ℝ) this)
  have hsurj : Function.Surjective ψ := fun v ↦ by
    let y : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm v
    have hy : ofEuclidean k y ∈ stage k := by
      rw [← range_ofEuclidean]
      exact ⟨y, rfl⟩
    refine ⟨⟨ofEuclidean k y, hy⟩, funext fun i ↦ ?_⟩
    show ofEuclidean k y i = v i
    rw [ofEuclidean_apply, dif_pos i.2]
    rfl
  have hce : IsClosedEmbedding ψ :=
    ⟨⟨hind, hinj⟩, by rw [hsurj.range_eq]; exact isClosed_univ⟩
  exact hce.locallyCompactSpace

theorem isSeqColimit_stage :
    @IsSeqUnion RealInfinity _ (fun k ↦ stage k) stageTopology
      fun k ↦ ((↑) : stage k → RealInfinity) := by
  have h := isSeqColimit_directLimitTopology (t := stageTopology) stage_subset_succ exists_stage_mem
    continuous_inclusion_stage
  rwa [← topologicalSpace_eq] at h

theorem stageTopology_eq_induced (k : ℕ) :
    stageTopology k = TopologicalSpace.induced ((↑) : stage k → RealInfinity) inferInstance := by
  let _ := stageTopology
  let r : RealInfinity → stage k := fun x ↦
    ⟨show RealInfinity from (show ℕ →₀ ℝ from x).filter (· < k), fun _ hi ↦
      Finsupp.filter_apply_neg _ _ (not_lt.2 hi)⟩
  have hr : Continuous r := by
    refine isSeqColimit_stage.continuous_iff.2 fun j ↦ continuous_induced_rng.2 ?_
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i < k
    · have he : ∀ y : stage j, ((fun x : stage k ↦ ⇑(x : RealInfinity)) ∘ r ∘ (↑)) y i =
          (y : RealInfinity) i := fun y ↦ Finsupp.filter_apply_pos _ _ hi
      simp only [he]
      exact (continuous_apply i).comp continuous_induced_dom
    · have he : ∀ y : stage j, ((fun x : stage k ↦ ⇑(x : RealInfinity)) ∘ r ∘ (↑)) y i = 0 :=
        fun y ↦ Finsupp.filter_apply_neg _ _ hi
      simp only [he]
      exact continuous_const
  have hrc : ∀ y : stage k, r y = y := fun y ↦ by
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    by_cases hi : i < k
    · exact Finsupp.filter_apply_pos _ _ hi
    · exact (Finsupp.filter_apply_neg (· < k) _ hi).trans (y.2 i (not_lt.1 hi)).symm
  refine le_antisymm (continuous_iff_le_induced.1 (isSeqColimit_stage.continuous k)) ?_
  intro V hV
  refine isOpen_induced_iff.2 ⟨r ⁻¹' V, hr.isOpen_preimage V hV, ?_⟩
  ext y
  simp only [Set.mem_preimage, hrc]

theorem isSeqColimit_prod_stage :
    @IsSeqUnion (RealInfinity × RealInfinity) _ (fun k ↦ stage k × stage k)
      (fun k ↦ @instTopologicalSpaceProd _ _ (stageTopology k) (stageTopology k))
      fun k ↦ Prod.map ((↑) : stage k → RealInfinity) ((↑) : stage k → RealInfinity) :=
  letI := stageTopology
  haveI := locallyCompactSpace_stage
  isSeqColimit_stage.prod isSeqColimit_stage

end RealInfinity
