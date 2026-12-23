import Canon.Lemmas.AdditionalLemmas.StrictLoops.Strictify
import Canon.Lemmas.FurtherNotions.CharacterDual.EilenbergMacLaneMap

/-!
# The Eilenberg–MacLane infinite loop sequence

For an abelian group `A` there is an infinite loop sequence whose `n`-th space has the single
homotopy group `A`, in degree `n`.

## Main definitions

* `AdditionalLemmas.StrictLoops.eilenbergSequence A`: the infinite loop sequence.

## Main results

* `AdditionalLemmas.StrictLoops.subsingleton_pi_eilenbergSequence`,
  `AdditionalLemmas.StrictLoops.nonempty_pi_eilenbergSequence`: its homotopy groups.
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open FoundationalLemmas.EilenbergMacLaneSpectrum FoundationalLemmas.StrictSpectrum
open FoundationalLemmas.OmegaExamples (toLoops toLoops_base)
open FurtherNotions.CharacterDual (classEquiv bonding_surjective)

namespace AdditionalLemmas.StrictLoops

variable (A : Type) [AddCommGroup A]

/-- The realised spaces of cocycles with their adjoint maps. -/
def eilenbergTower : LoopTower.{0} where
  space n :=
    haveI : T2Space ((spectrumOf A).space n) := SSet.t2Space_toTop
    ⟨(spectrumOf A).space n, (spectrumOf A).base n⟩
  adj n := toLoops (spectrumOf A) n
  adj_base n := toLoops_base (spectrumOf A) n

theorem piBijective_eilenbergTower (n : ℕ) :
    PiBijective ((eilenbergTower A).adj n) ((eilenbergTower A).adj_base n) := fun k =>
  bijective_adjointClass (spectrumOf A) (isWeakHomotopyEquiv_toLoops A n) (k + 1)

/-- The infinite loop sequence with the homotopy group `A` in degree `n` of the `n`-th space. -/
def eilenbergSequence : InfiniteLoopSequence.{0} :=
  (eilenbergTower A).sequence

theorem subsingleton_pi_eilenbergSequence {n k : ℕ} (h : k + 1 ≠ n) :
    Subsingleton (π_ (k + 1) ((eilenbergSequence A).space n) ((eilenbergSequence A).base n)) := by
  obtain ⟨e⟩ := (eilenbergTower A).nonempty_mulEquiv (piBijective_eilenbergTower A) n k
  have : Subsingleton (π_ (k + 1) ((eilenbergTower A).space n).carrier
      ((eilenbergTower A).space n).base) := subsingleton_level A (by omega) h
  exact e.toEquiv.subsingleton

/-- The groups that define `π₀` of the cocycle spectrum are all `A`. -/
theorem nonempty_stage_mulEquiv (j : ℕ) :
    Nonempty ((spectrumOf A).Stage (0 : ℤ).toNat ((-(0 : ℤ)).toNat + 2) j ≃* Multiplicative A) := by
  have h : Function.Bijective ((spectrumOf A).homotopyGroupOf 0 j) := by
    constructor
    · intro x y e
      obtain ⟨l, hi, _, e⟩ := (SequentialSpectrum.homotopyGroupOf_eq_iff 0 x y).1 e
      exact bonding_injective A _ _ hi e
    · intro z
      obtain ⟨i, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf 0 z
      obtain ⟨y, hy⟩ := bonding_surjective A _ _ (le_max_right i j)
        ((spectrumOf A).bonding _ _ i (max i j) (le_max_left i j) x)
      exact ⟨y, by rw [← (spectrumOf A).homotopyGroupOf_bonding 0 (le_max_right i j) y, hy,
        (spectrumOf A).homotopyGroupOf_bonding 0]⟩
  exact ⟨(MulEquiv.ofBijective _ h).trans (classEquiv A).symm⟩

theorem nonempty_pi_eilenbergSequence (j : ℕ) :
    Nonempty (π_ (j + 1 + 1) ((eilenbergSequence A).space (j + 1 + 1))
      ((eilenbergSequence A).base (j + 1 + 1)) ≃* Multiplicative A) := by
  obtain ⟨e⟩ := (eilenbergTower A).nonempty_mulEquiv (piBijective_eilenbergTower A) (j + 1 + 1)
    (j + 1)
  obtain ⟨f⟩ := nonempty_stage_mulEquiv A j
  refine ⟨e.trans ?_⟩
  have key : ∀ m (hm : m = j + 1 + 1) [Nonempty (Fin m)], Nonempty
      (HomotopyGroup (Fin m) ((spectrumOf A).space m) ((spectrumOf A).base m) ≃* Multiplicative A) →
      Nonempty (π_ (j + 1 + 1) ((spectrumOf A).space (j + 1 + 1)) ((spectrumOf A).base (j + 1 + 1))
        ≃* Multiplicative A) := by
    rintro m rfl _ h
    exact h
  exact (key _ (show 0 + 2 + j = j + 1 + 1 by omega) ⟨f⟩).some

end AdditionalLemmas.StrictLoops
