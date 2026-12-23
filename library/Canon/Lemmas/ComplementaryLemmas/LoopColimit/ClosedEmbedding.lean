import Canon.Lemmas.ComplementaryLemmas.LoopColimit.Suspend
import Canon.Topology.Category.CompactlyGenerated.Diagonal

/-!
# The suspension of loops is a closed embedding

When the adjoint structure maps `Tₖ → ΩTₖ₊₁` of a symmetric spectrum are closed embeddings, for the
k-topology of the loop spaces, so are the suspensions `ΩᵐTₖ → Ωᵐ⁺¹Tₖ₊₁`.
-/

open Topology OnePoint Set KTop

universe u

noncomputable section

namespace ComplementaryLemmas.LoopColimit

variable (T : SymmetricSpectrum.{u}) {m k : ℕ}

/-- The space `ΩᵐTₖ` of based maps `Sᵐ → Tₖ` with its k-topology. -/
abbrev KLoops (m k : ℕ) : Type u :=
  WithGeneratedByTopology KTest.{u} (Loops T m k)

variable {T}

/-- A map from a compact Hausdorff space to `ΩᵐTₖ` is continuous for the k-topology when it is
continuous for the compact-open topology. -/
theorem continuous_toK_iff {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {g : L → Loops T m k} :
    Continuous (fun l => (toK (g l) : KLoops T m k)) ↔ Continuous g :=
  IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{u}) (Y := KTest (CompHaus.of L)) g

/-- The adjoint structure map `Tₖ → ΩTₖ₊₁`, `x ↦ (t ↦ σ(x, t))`. -/
def adjoint (k : ℕ) (x : T.X k) : Loops T 1 (k + 1) :=
  ⟨⟨T.σ k x, (T.kcont_σ k (i := CompHaus.of (ULift.{u} (sphere 1)))
      ⟨fun t => (x, t.down), continuous_const.prodMk continuous_uliftDown⟩).comp
        continuous_uliftUp⟩, T.σ_infty k x⟩

/-- The structure maps of `T` are inclusions: the adjoint structure maps `Tₖ → ΩTₖ₊₁` are closed
embeddings in weak Hausdorff k-spaces. -/
def IsInclusion (T : SymmetricSpectrum.{u}) : Prop :=
  ∀ k, IsClosedEmbedding fun x : T.X k => (toK (adjoint k x) : KLoops T 1 (k + 1))

/-- Based maps with the same suspension agree. -/
theorem suspend_injective (hT : IsInclusion T) :
    Function.Injective (suspend : Loops T m k → Loops T (m + 1) (k + 1)) := fun γ δ h => by
  refine Subtype.ext (ContinuousMap.ext fun p => (hT k).injective ?_)
  refine congrArg toK (Subtype.ext (ContinuousMap.ext fun t => ?_))
  change T.σ k (γ.1 p) t = T.σ k (δ.1 p) t
  rw [← suspend_sphereSmash, ← suspend_sphereSmash, h]

/-- The suspension as a map of the spaces of based maps with their k-topologies. -/
def kSuspend (γ : KLoops T m k) : KLoops T (m + 1) (k + 1) :=
  toK (suspend (fromK γ))

/-- The suspension is continuous for the k-topologies. -/
theorem continuous_kSuspend : Continuous (kSuspend : KLoops T m k → KLoops T (m + 1) (k + 1)) := by
  refine (WithGeneratedByTopology.continuous_from_iff _).2 fun L f => ?_
  exact continuous_toK_iff.2 (kContinuous_suspend f)

/-- **Suspension is a closed embedding** `ΩᵐTₖ → Ωᵐ⁺¹Tₖ₊₁` when the structure maps of `T` are
inclusions. -/
theorem isClosedEmbedding_kSuspend (hT : IsInclusion T) :
    IsClosedEmbedding (kSuspend : KLoops T m k → KLoops T (m + 1) (k + 1)) := by
  refine .of_continuous_injective_isClosedMap continuous_kSuspend
    (fun γ δ h => suspend_injective hT h) fun C hC => ?_
  refine WithGeneratedByTopology.isClosed_iff.2 fun L f => ?_
  -- the family of loops `t ↦ f(l)(p, t)`
  have hf := continuous_loops_iff.1 f.continuous
  let F : L × sphere m → Loops T 1 (k + 1) := fun q =>
    ⟨(f q.1).1.comp ⟨fun t => sphereSmash m 1 (q.2, t), (sphereSmash m 1).continuous.comp
      (continuous_const.prodMk continuous_id)⟩,
      (congrArg (f q.1).1 (sphereSmash_infty_right m 1 q.2)).trans (f q.1).2⟩
  have hF : Continuous F := continuous_loops_iff.2 (hf.comp ((continuous_fst.comp
    continuous_fst).prodMk ((sphereSmash m 1).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  have hFk : Continuous fun q => (toK (F q) : KLoops T 1 (k + 1)) := continuous_toK_iff.2 hF
  -- the members of the family that come from the stage `m`
  let D : Set L := {l | ∀ p, (toK (F (l, p)) : KLoops T 1 (k + 1)) ∈
    range fun x : T.X k => (toK (adjoint k x) : KLoops T 1 (k + 1))}
  have hD : IsClosed D := by
    rw [show D = ⋂ p, (fun l => (toK (F (l, p)) : KLoops T 1 (k + 1))) ⁻¹'
      range fun x : T.X k => (toK (adjoint k x) : KLoops T 1 (k + 1)) from
        ext fun l => by simp only [D, mem_ofPred_eq, mem_iInter, mem_preimage]]
    exact isClosed_iInter fun p => (hT k).isClosed_range.preimage
      (hFk.comp (continuous_id.prodMk continuous_const))
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  choose G hG using fun q : D × sphere m => q.1.2 q.2
  have hGc : Continuous G := (hT k).isInducing.continuous_iff.2
    ((hFk.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).congr
      fun q => (hG q).symm)
  have hG' : ∀ (q : D × sphere m) t, T.σ k (G q) t = (f q.1).1 (sphereSmash m 1 (q.2, t)) :=
    fun q t => congrArg (fun γ : KLoops T 1 (k + 1) => (fromK γ).1 t) (hG q)
  have hG0 : ∀ d, G (d, ∞) = T.base k := fun d => (hT k).injective (congrArg toK
    (Subtype.ext (ContinuousMap.ext fun t => (hG' _ t).trans
      ((f d.1).2.trans (T.σ_base k t).symm))))
  let g : D → Loops T m k := fun d => ⟨⟨fun p => G (d, p), hGc.comp
    (continuous_const.prodMk continuous_id)⟩, hG0 d⟩
  have hg : Continuous g := continuous_loops_iff.2 hGc
  have hgf : ∀ d, suspend (g d) = f d.1 := fun d => by
    refine Subtype.ext (ContinuousMap.ext fun r => ?_)
    obtain ⟨⟨p, t⟩, rfl⟩ := surjective_sphereSmash m 1 r
    exact (suspend_sphereSmash (g d) p t).trans (hG' (d, p) t)
  have e : f ⁻¹' (toK ⁻¹' (kSuspend '' C)) =
      Subtype.val '' ((fun d => (toK (g d) : KLoops T m k)) ⁻¹' C) := by
    ext l
    constructor
    · rintro ⟨γ, hγ, hl⟩
      have hl' : suspend (fromK γ) = f l := hl
      have hlD : l ∈ D := fun p => ⟨(fromK γ).1 p, congrArg toK (Subtype.ext
        (ContinuousMap.ext fun t => (suspend_sphereSmash (fromK γ) p t).symm.trans
          (congrArg (fun δ : Loops T (m + 1) (k + 1) => δ.1 (sphereSmash m 1 (p, t))) hl')))⟩
      refine ⟨⟨l, hlD⟩, ?_, rfl⟩
      have : g ⟨l, hlD⟩ = fromK γ := suspend_injective hT ((hgf ⟨l, hlD⟩).trans hl'.symm)
      rw [mem_preimage, this]
      exact hγ
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, hd, congrArg toK (hgf d)⟩
  exact e ▸ hD.isClosedMap_subtype_val _ (hC.preimage (continuous_toK_iff.2 hg))

end ComplementaryLemmas.LoopColimit
