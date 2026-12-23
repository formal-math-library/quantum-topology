import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators

noncomputable section

/-- Not the library's main version. A generalized handle decomposition, as the gluing pattern of
its generator occurrences: input `i` of `v` is glued to output `j` of `u` (matching `0`/`1`,
each output used once) or, `none`, to the part `X` below; gluing is acyclic. -/
structure GeneratorDecompositionOld where
  /-- The occurrences. -/
  Occ : Type
  [finite : Finite Occ]
  [decEq : DecidableEq Occ]
  /-- The generator at each occurrence. -/
  gen : Occ → OpenClosedGenerator
  /-- The gluing of the inputs. -/
  input : ∀ v, Fin (gen v).sourceSeq.length → Option (Σ u, Fin (gen u).targetSeq.length)
  input_seq : ∀ v i u j, input v i = some ⟨u, j⟩ → (gen u).targetSeq.get j = (gen v).sourceSeq.get i
  input_inj : ∀ v i v' i' p, input v i = some p → input v' i' = some p →
    (⟨v, i⟩ : Σ w, Fin (gen w).sourceSeq.length) = ⟨v', i'⟩
  wf : WellFounded fun u v => ∃ i j, input v i = some ⟨u, j⟩

namespace GeneratorDecompositionOld
attribute [instance] finite decEq

/-- Not the library's main version. The occurrences glued immediately below `v`. -/
def below (D : GeneratorDecompositionOld) (v : D.Occ) : Finset D.Occ :=
  (Finset.univ.image fun i => (D.input v i).map Sigma.fst).eraseNone

/-- Not the library's main version. The height: `0` with nothing glued below, else `1 + ∑ h(Y)`
over the `Y` glued below. -/
def height (D : GeneratorDecompositionOld) : D.Occ → ℕ :=
  D.wf.fix fun v ih => if (D.below v).Nonempty then
    1 + ∑ u ∈ (D.below v).attach, ih u.1 (by
      obtain ⟨u, hu⟩ := u
      simp only [below, Finset.mem_eraseNone, Finset.mem_image, Option.map_eq_some_iff] at hu
      obtain ⟨i, -, ⟨u', j⟩, h, rfl⟩ := hu
      exact ⟨i, j, h⟩) else 0

end GeneratorDecompositionOld

namespace OpenClosedGeneratorsVariantChecks

/-- As it stood:
A relation on `Fin n` that only goes up is well founded. -/
theorem wellFounded_of_lt {n : ℕ} (r : Fin n → Fin n → Prop) (h : ∀ u v, r u v → v < u) :
    WellFounded r :=
  Subrelation.wf (fun {u v} huv => show n - (u : ℕ) < n - v by have := h u v huv; omega)
    (measure fun u : Fin n => n - (u : ℕ)).wf

/-- As it stood:
`μ_C` (occurrence 0) glued to both outputs of one `Δ_C` (1), glued over an `η_C` (2). -/
abbrev sharedDecomposition : GeneratorDecompositionOld where
  Occ := Fin 3
  gen := ![.mulClosed, .comulClosed, .unitClosed]
  input v i := if v = 0 then some ⟨1, ⟨i.val % 2, Nat.mod_lt _ two_pos⟩⟩
    else if v = 1 then some ⟨2, ⟨0, Nat.one_pos⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)

end OpenClosedGeneratorsVariantChecks

open OpenClosedGeneratorsVariantChecks

namespace GeneratorDecompositionOld

/-- As it stood:
The recursion defining the height. -/
theorem height_eq (D : GeneratorDecompositionOld) (v : D.Occ) :
    D.height v = if (D.below v).Nonempty then 1 + ∑ u ∈ D.below v, D.height u else 0 := by
  rw [height, WellFounded.fix_eq]
  simp only [Finset.sum_attach]

/-- As it stood:
A generator glued to nothing below (its source the arbitrary `X`) has height `0`. -/
theorem height_eq_zero_of_input_eq_none (D : GeneratorDecompositionOld) (v : D.Occ)
    (h : ∀ i, D.input v i = none) : D.height v = 0 := by
  have : D.below v = ∅ := by
    ext u
    simp [below, h]
  rw [height_eq, this]
  simp

/-- As it stood:
A single `Y` below through two strands: `h(μ) = 1 + h(Δ) = 2`, not `1 + 2 h(Δ) = 3`. -/
theorem sharedDecomposition_height_old : sharedDecomposition.height (0 : Fin 3) = 2 := by
  have h2 : sharedDecomposition.height (2 : Fin 3) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have b0 : sharedDecomposition.below (0 : Fin 3) = ({1} : Finset (Fin 3)) := by decide
  have b1 : sharedDecomposition.below (1 : Fin 3) = ({2} : Finset (Fin 3)) := by decide
  have h1 : sharedDecomposition.height (1 : Fin 3) = 1 := by rw [height_eq, b1]; simp [h2]
  rw [height_eq, b0]
  simp [h1]

end GeneratorDecompositionOld

namespace DecompositionGenerator

/-- Not the library's main version. The source of a letter: that of the generator, `(0)` for the closed
handle, `(1)` for the open handle and for `ı ∘ ı*`. -/
def sourceSeqOld : DecompositionGenerator → List (Fin 2)
  | basic g => g.sourceSeq | closedHandle => [0] | openHandle => [1] | zipperCozipper => [1]

/-- Not the library's main version. The target of a letter: that of the generator, `(0)` for the closed
handle, `(1)` for the open handle and for `ı ∘ ı*`. -/
def targetSeqOld : DecompositionGenerator → List (Fin 2)
  | basic g => g.targetSeq | closedHandle => [0] | openHandle => [1] | zipperCozipper => [1]

end DecompositionGenerator

namespace ThirteenLetterRecord

/-- Not the library's main version. A generalized handle decomposition, as the gluing pattern of its letter
occurrences: input `i` of `v` is glued to output `j` of `u` (matching `0`/`1`, each output used
once) or, `none`, to the part `X` below; gluing is acyclic. The letters are the ten generators and
the three composites of (3.96), designated as distinct generators, so that a handle counts one
level of height. The field `reduced` is not printed: it encodes Lauda–Pfeiffer's reading that a
designated composite is written as its letter, never spelled out (no `μ_C` takes all its inputs
from one `Δ_C`; no `μ_A` takes its inputs `0, 1` from the outputs `0, 1` of one `Δ_A`, the
order-preserving gluing only, as `μ_A ∘ σ ∘ Δ_A` is not the open handle; no `ı` takes its input
from an `ı*`). -/
structure GeneratorDecompositionOld where
  /-- The occurrences. -/
  Occ : Type
  [finite : Finite Occ]
  [decEq : DecidableEq Occ]
  /-- The letter at each occurrence. -/
  gen : Occ → DecompositionGenerator
  /-- The gluing of the inputs. -/
  input : ∀ v, Fin (gen v).sourceSeqOld.length → Option (Σ u, Fin (gen u).targetSeqOld.length)
  input_seq : ∀ v i u j, input v i = some ⟨u, j⟩ →
    (gen u).targetSeqOld.get j = (gen v).sourceSeqOld.get i
  input_inj : ∀ v i v' i' p, input v i = some p → input v' i' = some p →
    (⟨v, i⟩ : Σ w, Fin (gen w).sourceSeqOld.length) = ⟨v', i'⟩
  wf : WellFounded fun u v => ∃ i j, input v i = some ⟨u, j⟩
  /-- No designated composite of (3.96) is spelled out (an unprinted clause: the reading above). -/
  reduced : ∀ u v,
    (gen u = .basic .comulClosed → gen v = .basic .mulClosed →
      ¬ ∀ i, (input v i).map Sigma.fst = some u) ∧
    (gen u = .basic .comulOpen → gen v = .basic .mulOpen →
      ¬ ∀ i, (input v i).map (fun p => (p.1, p.2.val)) = some (u, i.val)) ∧
    (gen u = .basic .cozipper → gen v = .basic .zipper →
      ¬ ∀ i, (input v i).map Sigma.fst = some u)

namespace GeneratorDecompositionOld
attribute [instance] finite decEq

/-- Not the library's main version. The occurrences glued immediately below `v`. -/
def below (D : GeneratorDecompositionOld) (v : D.Occ) : Finset D.Occ :=
  (Finset.univ.image fun i => (D.input v i).map Sigma.fst).eraseNone

/-- Not the library's main version. The height: `0` with nothing glued below, else `1 + ∑ h(Y)`
over the `Y` glued below. -/
def height (D : GeneratorDecompositionOld) : D.Occ → ℕ :=
  D.wf.fix fun v ih => if (D.below v).Nonempty then
    1 + ∑ u ∈ (D.below v).attach, ih u.1 (by
      obtain ⟨u, hu⟩ := u
      simp only [below, Finset.mem_eraseNone, Finset.mem_image, Option.map_eq_some_iff] at hu
      obtain ⟨i, -, ⟨u', j⟩, h, rfl⟩ := hu
      exact ⟨i, j, h⟩) else 0

/-- As it stood:
The recursion defining the height. -/
theorem height_eq (D : GeneratorDecompositionOld) (v : D.Occ) :
    D.height v = if (D.below v).Nonempty then 1 + ∑ u ∈ D.below v, D.height u else 0 := by
  rw [height, WellFounded.fix_eq]
  simp only [Finset.sum_attach]

/-- As it stood:
A generator glued to nothing below (its source the arbitrary `X`) has height `0`. -/
theorem height_eq_zero_of_input_eq_none (D : GeneratorDecompositionOld) (v : D.Occ)
    (h : ∀ i, D.input v i = none) : D.height v = 0 := by
  have : D.below v = ∅ := by
    ext u
    simp [below, h]
  rw [height_eq, this]
  simp

end GeneratorDecompositionOld

/-- As it stood:
The composite `ı ∘ ı*` (occurrence 0), one letter, glued over an `η_A` (1). -/
abbrev zipperCozipperOverUnit : GeneratorDecompositionOld where
  Occ := Fin 2
  gen := ![.zipperCozipper, .basic .unitOpen]
  input v _ := if v = 0 then some ⟨1, ⟨0, Nat.one_pos⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)
  reduced := by decide

namespace GeneratorDecompositionOld

/-- As it stood:
The composite `ı ∘ ı*` over `η_A` has height `1 + h(η_A) = 1`. -/
theorem zipperCozipperOverUnit_height_old : zipperCozipperOverUnit.height (0 : Fin 2) = 1 := by
  have h1 : zipperCozipperOverUnit.height (1 : Fin 2) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have b0 : zipperCozipperOverUnit.below (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [height_eq, b0]
  simp [h1]

end GeneratorDecompositionOld

end ThirteenLetterRecord

/-- As it stood:
Definition 3.21, third bullet: four letters have one input, a circle (`Δ_C`, `ε_C`, `ı` and
the closed handle); the ten generators alone give three. -/
theorem DecompositionGenerator.card_sourceSeq_circle_old :
    (Finset.univ.filter fun g : DecompositionGenerator => g.sourceSeqOld = [0]).card = 4 := by
  decide

/-- As it stood:
Definition 3.21, fourth bullet: five letters have one input, an interval (`Δ_A`, `ε_A`, `ı*`,
the open handle and `ı ∘ ı*`); the ten generators alone give three. -/
theorem DecompositionGenerator.card_sourceSeq_interval_old :
    (Finset.univ.filter fun g : DecompositionGenerator => g.sourceSeqOld = [1]).card = 5 := by
  decide
