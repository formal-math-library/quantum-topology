import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration
import Canon.Lemmas.GlobalKTheory.Conjugation

/-!
# The real connective global K-theory spectrum `ko` and its rank filtration

A real subspace of the real symmetric algebra is recorded by its complexification, a complex
subspace stable under conjugation of the coefficients. The configurations all of whose members
are stable form the ultra-commutative ring spectrum `ko`.
-/

open CategoryTheory MvPolynomial
open scoped OnePoint Matrix

noncomputable section

namespace GlobalKTheory

/-- Every member of the configuration is stable under conjugation of coefficients. -/
def IsRealConfiguration {n : ℕ} (E : Level n) : Prop :=
  ∀ a, ∀ x ∈ E.space a, Fock.conj n x ∈ E.space a

/-- An orthogonal matrix preserves real configurations. -/
theorem IsRealConfiguration.levelAct {n : ℕ} {E : Level n} (hE : IsRealConfiguration E)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : IsRealConfiguration (levelAct A E) := by
  rintro a _ ⟨x, hx, rfl⟩
  exact ⟨Fock.conj n x, hE _ x hx, (Fock.conj_act A.1 x).symm⟩

/-- Products of real configurations are real. -/
theorem IsRealConfiguration.levelMul {n m k : ℕ} (h : n + m = k) {E : Level n} {F : Level m}
    (hE : IsRealConfiguration E) (hF : IsRealConfiguration F) :
    IsRealConfiguration (levelMul h E F) := by
  intro a z hz
  refine subspaceProduct_induction h
    (C := fun z => Fock.conj k z ∈ (GlobalKTheory.levelMul h E F).space a)
    (fun x hx y hy => ?_) (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv) hz
  rw [Fock.mulMap_apply, Fock.conj_mul, Fock.conj_incl, Fock.conj_incl, ← Fock.mulMap_apply]
  exact mulMap_mem_subspaceProduct h (hE _ x hx) (hF _ y hy)

/-- Unit points are real. -/
theorem isRealConfiguration_unitPoint {n : ℕ} (v : OnePoint (Fin n → ℝ)) :
    IsRealConfiguration (unitPoint n v) := by
  classical
  intro a x hx
  change x ∈ (if a = v ∧ a ≠ ∞ then ℂ ∙ (1 : Fock n) else ⊥) at hx
  show _ ∈ (if a = v ∧ a ≠ ∞ then ℂ ∙ (1 : Fock n) else ⊥)
  split_ifs at hx ⊢
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearMap.map_smulₛₗ, Fock.conj_one]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

/-- The empty configuration is real. -/
theorem isRealConfiguration_levelBase (n : ℕ) : IsRealConfiguration (levelBase n) := by
  intro a x hx
  change x ∈ (⊥ : Submodule ℂ (Fock n)) at hx
  rw [Submodule.mem_bot] at hx
  rw [hx, map_zero]
  exact Submodule.zero_mem _

/-- The real configurations form a closed set. -/
theorem isClosed_setOf_isRealConfiguration (n : ℕ) :
    IsClosed {E : Level n | IsRealConfiguration E} := by
  have h : {E : Level n | IsRealConfiguration E} = {E | levelConj E = E} :=
    Set.ext fun E => (levelConj_eq_self_iff E).symm
  rw [h]
  exact isClosed_setOf_levelConj_eq_self n

/-- A set of real configurations whose traces on each bounded rank are open is open. -/
theorem isOpen_of_realRank {n : ℕ} (s : Set {E : Level n // IsRealConfiguration E})
    (hs : ∀ m, IsOpen ((Subtype.val : {E : {E : Level n // IsRealConfiguration E} //
      totalDim E.1 ≤ m} → _) ⁻¹' s)) : IsOpen s := by
  have hR : Topology.IsClosedEmbedding
      (Subtype.val : {E : Level n // IsRealConfiguration E} → Level n) :=
    (isClosed_setOf_isRealConfiguration n).isClosedEmbedding_subtypeVal
  rw [← isClosed_compl_iff, hR.isClosed_iff_image_isClosed, ← isOpen_compl_iff]
  refine isOpen_of_rank _ fun m => ?_
  rw [Set.preimage_compl, isOpen_compl_iff]
  have hc : IsClosed ((Subtype.val : {E : {E : Level n // IsRealConfiguration E} //
      totalDim E.1 ≤ m} → _) ⁻¹' sᶜ) := (hs m).isClosed_compl
  have hemb : Topology.IsClosedEmbedding (fun E : {E : {E : Level n // IsRealConfiguration E} //
      totalDim E.1 ≤ m} => (⟨E.1.1, E.2⟩ : {E : Level n // totalDim E ≤ m})) := by
    refine ⟨?_, ?_⟩
    · refine Topology.IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
      exact hR.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    · have e : Set.range (fun E : {E : {E : Level n // IsRealConfiguration E} //
          totalDim E.1 ≤ m} => (⟨E.1.1, E.2⟩ : {E : Level n // totalDim E ≤ m})) =
          Subtype.val ⁻¹' {E : Level n | IsRealConfiguration E} :=
        Set.ext fun E => ⟨fun ⟨F, hF⟩ => hF ▸ F.1.2, fun hE => ⟨⟨⟨E.1, hE⟩, E.2⟩, rfl⟩⟩
      rw [e]
      exact (isClosed_setOf_isRealConfiguration n).preimage continuous_subtype_val
  convert hemb.isClosedMap _ hc using 1
  ext E
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_compl_iff]
  exact ⟨fun ⟨F, hF, hFE⟩ => ⟨⟨F, hFE ▸ E.2⟩, hF, Subtype.ext hFE⟩,
    fun ⟨F, hF, hFE⟩ => ⟨F.1, hF, congrArg Subtype.val hFE⟩⟩

/-- The connective real global K-theory spectrum `ko`: at `ℝⁿ`, the configurations of pairwise
orthogonal finite-dimensional real subspaces of the real symmetric algebra labelled by points of
`Sⁿ`, as an ultra-commutative ring spectrum with the operations of `ku`.

Convention: a real subspace `F` of the polynomials with real coefficients is recorded by its complexification, the complex subspaces stable under conjugation of coefficients being exactly these; so `ko` is the part of `ku` with stable members, with the subspace topology.

See more: schwede-global-homotopy-theory p.649
See more: schwede-global-homotopy-theory p.650 -/
def ko : UltraCommutativeRingSpectrum.{0} :=
  ku.sub (fun n => {E : Level n | IsRealConfiguration E}) isRealConfiguration_levelBase
    (fun m v => by
      show IsRealConfiguration (levelMul (Nat.zero_add m)
        (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) (unitPoint m v))
      rw [levelMul_unit_left]
      exact isRealConfiguration_unitPoint v)
    (isRealConfiguration_unitPoint ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
    (fun _ A _ hE => hE.levelAct A) fun _ _ _ h _ _ hE hF => hE.levelMul h hF

/-- The rank filtration `ko[1] ⊆ ko[2] ⊆ ⋯` of `ko`: the `m`-th subspectrum consists, at each
level, of the configurations whose real subspaces have total dimension at most `m`; the sequence
is nested and its union is `ko`.

Convention: this is the real filtration, one part of the source's construction; the real dimension of a subspace is the complex dimension of the complexification that records it; its index runs over all natural numbers, the zeroth term being trivial.

See more: schwede-global-homotopy-theory p.672 -/
def koRankFiltration : OrthogonalSpectrum.ExhaustiveFiltration ko.toSpectrum where
  level m n := {E : {E : Level n // IsRealConfiguration E} | totalDim E.1 ≤ m}
  base_mem m n := kuRankFiltration.base_mem m n
  act_mem m n A E hE := kuRankFiltration.act_mem m n A E.1 hE
  σ_mem m n p k h E v hE := kuRankFiltration.σ_mem m n p k h E.1 v hE
  monotone _ _ _ h _ hE := le_trans hE h
  exhaustive _ E := ⟨totalDim E.1, Nat.le_refl (totalDim E.1)⟩
  isOpen_of _ s hs := isOpen_of_realRank s hs

end GlobalKTheory
