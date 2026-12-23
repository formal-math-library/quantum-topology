import Canon.Lemmas.ComplementaryLemmas.LoopColimit.ClosedEmbedding
import Canon.Lemmas.ComplementaryLemmas.LoopColimit.CompactStage

/-!
# The levels of the spectrum of a symmetric spectrum

For a symmetric spectrum `T` of weak Hausdorff k-spaces whose structure maps are inclusions, the
level `Eₙ` is the union of `Tₙ → ΩTₙ₊₁ → Ω²Tₙ₊₂ → ⋯` in k-spaces.  It is a weak Hausdorff k-space,
and a map from a compact Hausdorff space to it is a map to one of the stages.
-/

open Topology OnePoint Set KTop

universe u

noncomputable section

namespace ComplementaryLemmas.LoopColimit

variable (T : SymmetricSpectrum.{u})

/-- The level `Eₙ`, the union of the spaces `ΩᵐTₙ₊ₘ` along the suspensions. -/
abbrev Level (n : ℕ) : Type u :=
  StageUnion (fun m => KLoops T m (n + m)) fun _ => kSuspend

variable {T} {n m k : ℕ}

/-- The map `ΩᵐTₖ → Eₙ` for `n + m = k`. -/
def incl (n m k : ℕ) (h : n + m = k) (γ : Loops T m k) : Level T n :=
  Quot.mk _ ⟨m, toK (h ▸ γ : Loops T m (n + m))⟩

/-- A loop and its suspension have the same image. -/
theorem incl_suspend (h : n + m = k) (γ : Loops T m k) :
    incl n (m + 1) (k + 1) (by omega) (suspend γ) = incl n m k h γ := by
  subst h
  exact (Quot.sound (r := StageRel (fun m => KLoops T m (n + m)) fun _ => kSuspend)
    (a := ⟨m, toK γ⟩) rfl).symm

/-- Every point of `Eₙ` is the image of a loop. -/
theorem exists_incl (x : Level T n) : ∃ m k h γ, incl n m k h γ = x := by
  induction x using Quot.ind with
  | mk a => exact ⟨a.1, n + a.1, rfl, fromK a.2, rfl⟩

/-- The maps `ΩᵐTₖ → Eₙ` are continuous on compact Hausdorff families. -/
theorem kContinuous_incl (h : n + m = k) :
    KContinuous.{u} (incl n m k h : Loops T m k → Level T n) := by
  subst h
  exact fun L f => (continuous_quot_mk.comp continuous_sigmaMk).comp
    (continuous_toK_iff.2 f.continuous)

/-- The universal property of the level `Eₙ`: compatible maps on the spaces `ΩᵐTₖ` that are
continuous on compact Hausdorff families glue to one continuous map. -/
theorem existsUnique_desc {Z : Type*} [TopologicalSpace Z]
    (φ : ∀ m k, n + m = k → Loops T m k → Z) (hφ : ∀ m k h, KContinuous.{u} (φ m k h))
    (hs : ∀ m k h γ, φ (m + 1) (k + 1) (by omega) (suspend γ) = φ m k h γ) :
    ∃! e : C(Level T n, Z), ∀ m k h γ, e (incl n m k h γ) = φ m k h γ := by
  refine ⟨⟨Quot.lift (fun a => φ a.1 _ rfl (fromK a.2)) fun a b h => ?_,
    continuous_quot_lift _ (continuous_sigma fun m => ?_)⟩, fun m k h γ => ?_, fun e he => ?_⟩
  · subst h
    exact (hs _ _ rfl (fromK a.2)).symm
  · exact (WithGeneratedByTopology.continuous_from_iff _).2 fun L f => hφ m _ rfl f
  · subst h
    rfl
  · ext x
    induction x using Quot.ind with
    | mk a => exact he a.1 _ rfl (fromK a.2)

/-- The level `Eₙ` is a k-space. -/
instance (n : ℕ) : IsGeneratedBy KTest.{u} (Level T n) :=
  inferInstance

section Inclusion

variable (hT : IsInclusion T)

include hT

/-- The level `Eₙ` is the union of the spaces `ΩᵐTₙ₊ₘ`. -/
theorem isSeqUnion_level (n : ℕ) :
    IsSeqUnion (fun m => KLoops T m (n + m)) fun m γ => incl n m (n + m) rfl (fromK γ) :=
  isSeqUnion_stageUnion (fun _ => (isClosedEmbedding_kSuspend hT).injective)
    fun _ => continuous_kSuspend

/-- The stages are closed in the level `Eₙ`. -/
theorem isClosedEmbedding_incl (n m : ℕ) :
    IsClosedEmbedding fun γ : KLoops T m (n + m) => incl n m (n + m) rfl (fromK γ) :=
  isClosedEmbedding_of_isSeqUnion (isSeqUnion_level hT n)
    (fun _ => isClosedEmbedding_kSuspend hT) (fun _ γ => incl_suspend rfl (fromK γ)) m

/-- Loops of one stage with the same image agree. -/
theorem incl_injective (h : n + m = k) :
    Function.Injective (incl n m k h : Loops T m k → Level T n) := by
  subst h
  exact fun γ δ e => (WithGeneratedByTopology.equiv (X := KTest.{u})).symm.injective
    ((isClosedEmbedding_incl hT n m).injective (a₁ := toK γ) (a₂ := toK δ) e)

omit hT in
/-- Points of the levels of `T` are closed. -/
theorem t1Space_level (k : ℕ) : T1Space (T.X k) :=
  ⟨fun x => by
    have h := T.wh k (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ x)
    rwa [show range (ContinuousMap.const (CompHaus.of PUnit.{u + 1}) x) = {x} from
      ext fun y => ⟨fun ⟨_, hy⟩ => hy.symm, fun hy => ⟨PUnit.unit, hy.symm⟩⟩] at h⟩

omit hT in
/-- Points of the spaces of based maps are closed. -/
theorem t1Space_kLoops (m k : ℕ) : T1Space (KLoops T m k) := by
  have := t1Space_level (T := T) k
  refine ⟨fun γ => ?_⟩
  have e : ({γ} : Set (KLoops T m k)) = ⋂ p, {δ | (fromK δ).1 p ∈ ({(fromK γ).1 p} : Set _)} := by
    ext δ
    simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h p => h ▸ rfl, fun h => (WithGeneratedByTopology.equiv (X := KTest.{u})).injective
      (Subtype.ext (ContinuousMap.ext h))⟩
  rw [e]
  exact isClosed_iInter fun p => isClosed_singleton.preimage
    ((ContinuousEvalConst.continuous_eval_const p).comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv))

/-- **Compact families come from a stage.**  A continuous map from a compact Hausdorff space to
`Eₙ` is a continuous family of loops in every late stage. -/
theorem exists_lift {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {g : L → Level T n} (hg : Continuous g) :
    ∃ m₀, ∀ m, m₀ ≤ m → ∃ g' : L → Loops T m (n + m), Continuous g' ∧
      ∀ l, incl n m (n + m) rfl (g' l) = g l := by
  have := fun m => t1Space_kLoops (T := T) m (n + m)
  obtain ⟨m₀, h⟩ := exists_lift_of_isSeqUnion (isSeqUnion_level hT n)
    (isClosedEmbedding_incl hT n) hg
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨g', hg', h'⟩ := h m hm
  exact ⟨fun l => fromK (g' l), WithGeneratedByTopology.continuous_equiv.comp hg', h'⟩

/-- The level `Eₙ` is weak Hausdorff: images of compact Hausdorff spaces are closed. -/
theorem isClosed_range {L : CompHaus.{u}} (g : C(L, Level T n)) : IsClosed (range g) := by
  obtain ⟨m, h⟩ := exists_lift hT g.continuous
  obtain ⟨g', hg', h'⟩ := h m le_rfl
  have e : range g = (fun γ : KLoops T m (n + m) => incl n m (n + m) rfl (fromK γ)) ''
      range fun l => (toK (g' l) : KLoops T m (n + m)) := by
    rw [← range_comp]
    exact congrArg range (funext fun l => (h' l).symm)
  rw [e]
  refine (isClosedEmbedding_incl hT n m).isClosedMap _ (WithGeneratedByTopology.isClosed_iff.2
    fun M f => ?_)
  -- the pairs with the same image form a closed set
  have hW : IsClosed {q : M × L | f q.1 = g' q.2} := by
    have e : {q : M × L | f q.1 = g' q.2} = ⋂ p, {q : M × L | (f q.1).1 p = (g' q.2).1 p} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h p => h ▸ rfl, fun h => Subtype.ext (ContinuousMap.ext h)⟩
    rw [e]
    have : WeakHausdorffSpace.{u} (T.X (n + m)) := ⟨T.wh _⟩
    have hp : ∀ {K : Type u} [TopologicalSpace K] {a : K → Loops T m (n + m)}, Continuous a →
        ∀ p, Continuous fun x => (a x).1 p := fun ha p =>
      (ContinuousEvalConst.continuous_eval_const p).comp (continuous_subtype_val.comp ha)
    exact isClosed_iInter fun p => isClosed_eq_of_wh (CompHaus.of (M × L))
      ⟨fun q => (f q.1).1 p, (hp f.continuous p).comp continuous_fst⟩
      ⟨fun q => (g' q.2).1 p, (hp hg' p).comp continuous_snd⟩
  rw [show f ⁻¹' (toK ⁻¹' range fun l => (toK (g' l) : KLoops T m (n + m))) =
      Prod.fst '' {q : M × L | f q.1 = g' q.2} from ?_]
  · exact (hW.isCompact.image continuous_fst).isClosed
  ext x
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨(x, l), ((WithGeneratedByTopology.equiv (X := KTest.{u})).symm.injective hl).symm, rfl⟩
  · rintro ⟨⟨x, l⟩, hq, rfl⟩
    exact ⟨l, congrArg toK (Eq.symm hq)⟩

end Inclusion

end ComplementaryLemmas.LoopColimit
