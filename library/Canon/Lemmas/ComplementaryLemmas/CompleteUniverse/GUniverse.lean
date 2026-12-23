import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Canon.Lemmas.ComplementaryLemmas.CompleteUniverse.Universe

/-!
# The complete `G`-universe of a compact group

For a compact second countable group `G`, so for every compact Lie group, the sequences of
representative functions (`CompleteUniverse/Universe`) are a `G`-universe, and it is complete.

## Main results

* `ComplementaryLemmas.CompleteUniverse.gUniverse`: the `G`-universe.
* `ComplementaryLemmas.CompleteUniverse.isComplete_gUniverse`: it is complete.
-/

universe u

open CoordinateFree
open scoped InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.CompleteUniverse

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The map that moves a sequence by `N` places. -/
def moveLinear (N : ℕ) : Universe G →ₗ[ℝ] Universe G :=
  Finsupp.lmapDomain (representative G) ℝ (· + N)

/-- The scalar product of a moved sequence with a sequence. -/
theorem inner_moveLinear (N : ℕ) (f k : Universe G) :
    ⟪moveLinear N f, k⟫_ℝ = Finsupp.sum f fun i x => pairing x (Finsupp.toFun k (i + N)) :=
  Finsupp.sum_mapDomain_index_inj (h := fun i x => pairing x (Finsupp.toFun k i))
    (add_left_injective N)

/-- Moving a sequence by `N` places is an isometry. -/
def move (N : ℕ) : Universe G →ₗᵢ[ℝ] Universe G where
  toLinearMap := moveLinear N
  norm_map' f := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner f, inner_moveLinear]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg (pairing _) ?_
    exact Finsupp.mapDomain_apply (add_left_injective N) f i

/-- Moving by `N` places commutes with the action. -/
theorem universeAct_move (N : ℕ) (g : G) (f : Universe G) :
    universeAct g (move N f) = move N (universeAct g f) :=
  (Finsupp.mapDomain_mapRange (· + N) (show ℕ →₀ representative G from f) (translateEquiv g)
    (map_zero _) (map_add _)).symm

/-- The sequences that vanish from place `N` on. -/
def firstPlaces (N : ℕ) : Submodule ℝ (Universe G) where
  carrier := {f | ∀ i, N ≤ i → Finsupp.toFun f i = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hk i hi := (congrArg₂ (· + ·) (hf i hi) (hk i hi)).trans (add_zero 0)
  smul_mem' c _ hf i hi := (congrArg (c • ·) (hf i hi)).trans (smul_zero c)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A finite-dimensional subspace of the universe lies in the first places. -/
theorem exists_le_firstPlaces (W : Submodule ℝ (Universe G)) [FiniteDimensional ℝ W] :
    ∃ N, W ≤ firstPlaces N := by
  have h : ∀ f : Universe G, ∃ N, f ∈ firstPlaces N := fun f => by
    refine ⟨(Finsupp.support f).sup id + 1, fun i hi => Finsupp.notMem_support_iff.1 fun h => ?_⟩
    exact (Nat.lt_of_succ_le hi).not_ge (Finset.le_sup (f := id) h)
  choose N hN using h
  obtain ⟨s, rfl⟩ := (Submodule.fg_top W).1 (Module.Finite.fg_top (R := ℝ) (M := W))
  exact ⟨s.sup N, Submodule.span_le.2 fun f hf i hi =>
    hN f i ((Finset.le_sup (f := N) hf).trans hi)⟩

/-- A sequence moved by `N` places is orthogonal to the sequences in the first `N` places. -/
theorem inner_move_eq_zero {N : ℕ} (f : Universe G) {w : Universe G} (hw : w ∈ firstPlaces N) :
    ⟪w, move N f⟫_ℝ = 0 := by
  rw [real_inner_comm]
  refine (inner_moveLinear N f w).trans (Finset.sum_eq_zero fun i _ => ?_)
  exact (congrArg (pairing _) (hw (i + N) (Nat.le_add_left N i))).trans
    ((pairing_comm _ _).trans (pairing_zero _))

/-- A finite-dimensional subspace of the universe lies in an invariant one. -/
theorem exists_invariant_le (W : Submodule ℝ (Universe G)) (_ : FiniteDimensional ℝ W) :
    ∃ V : Submodule ℝ (Universe G), FiniteDimensional ℝ V ∧
      (∀ g, ∀ v ∈ V, universeAct g v ∈ V) ∧ W ≤ V := by
  choose P hP hmem hinv using exists_invariant (G := G)
  obtain ⟨s, rfl⟩ := (Submodule.fg_top W).1 (Module.Finite.fg_top (R := ℝ) (M := W))
  refine ⟨⨆ f : s, P f, inferInstance, fun g => ?_, Submodule.span_le.2 fun f hf => ?_⟩
  · change (⨆ f : s, P f) ≤ (⨆ f : s, P f).comap (universeAct g).toLinearEquiv.toLinearMap
    exact iSup_le fun f v hv => Submodule.mem_iSup_of_mem f (hinv f g v hv)
  · exact Submodule.mem_iSup_of_mem (⟨f, hf⟩ : s) (hmem f)

/-- The universe has a fixed vector other than zero. -/
theorem exists_fixed : ∃ u : Universe G, u ≠ 0 ∧ ∀ g, universeAct g u = u := by
  obtain ⟨f, hf⟩ := exists_embedding (G := G) ℝ 1 fun v => continuous_const
  refine ⟨f 1, fun h => ?_, fun g => (hf g 1).symm⟩
  have h1 := f.norm_map 1
  rw [h, norm_zero, norm_one] at h1
  exact zero_ne_one h1

/-- The universe of a compact second countable group as a `G`-universe. -/
def gUniverse (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] : GUniverse G (Universe G) where
  act := universeAct
  continuous_act := continuous_universeAct
  isUniverse := ⟨rank_universe⟩
  exists_invariant_le := exists_invariant_le
  exists_fixed := exists_fixed
  exists_copy V W _ _ _ :=
    let ⟨N, hN⟩ := exists_le_firstPlaces W
    ⟨(move N).comp V.subtypeₗᵢ, fun g v _ hv => (congrArg (move N) hv).trans
      (universeAct_move N g v).symm, fun v _ hw => inner_move_eq_zero v.1 (hN hw)⟩

/-- The universe is complete. -/
theorem isComplete_gUniverse (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] : (gUniverse G).IsComplete :=
  fun V _ _ _ ρ hρ => exists_embedding V ρ hρ

end ComplementaryLemmas.CompleteUniverse
