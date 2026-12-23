import Canon.AlgebraicTopology.Spectrum.LMS.Universe
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Constructions


universe w

noncomputable section

namespace CoordinateFree.LMSUniverseWidening.GroupWidth

open CoordinateFree

abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

theorem exists_isometry_orthogonal {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

def trivialUniverse (G : Type w) [Group G] [TopologicalSpace G] : GUniverse G realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩


def intUniverse : GUniverse (Multiplicative ℤ) realInfty := trivialUniverse (Multiplicative ℤ)

def intTrivialSummand : intUniverse.TrivialSummand where
  carrier := ⊤
  act_eq _ _ _ := rfl
  rank_eq := by rw [rank_top]; exact isUniverse_realInfty.rank_eq_aleph0

theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ => by
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact not_finite (Multiplicative ℤ)


theorem eq_of_continuous_top {X Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : @Continuous X Y ⊤ _ f) (x y : X) : f x = f y := by
  by_contra h
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation h
  have hA₁ : @IsOpen X ⊤ (f ⁻¹' A) := @Continuous.isOpen_preimage X Y ⊤ _ f hf A hA
  have hB₁ : @IsOpen X ⊤ (f ⁻¹' B) := @Continuous.isOpen_preimage X Y ⊤ _ f hf B hB
  have hA' : f ⁻¹' A = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff _).1 hA₁ with h' | h'
    · exact absurd (h' ▸ (show x ∈ f ⁻¹' A from hxA)) (Set.notMem_empty x)
    · exact h'
  have hxB : f x ∈ B := by
    rcases (TopologicalSpace.isOpen_top_iff _).1 hB₁ with h' | h'
    · exact absurd (h' ▸ (show y ∈ f ⁻¹' B from hyB)) (Set.notMem_empty y)
    · exact (h' ▸ Set.mem_univ x : x ∈ f ⁻¹' B)
  exact Set.disjoint_left.1 hAB hxA hxB

theorem indiscreteUniverse_isComplete :
    @GUniverse.IsComplete (Multiplicative ℤ) _ ⊤ realInfty _ _
      (@trivialUniverse (Multiplicative ℤ) _ ⊤) := by
  intro V _ _ _ ρ hρ
  have hfix : ∀ g v, ρ g v = v := fun g v => by
    have := eq_of_continuous_top (hρ v) g 1
    rwa [map_one] at this
  obtain ⟨f, -⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ _ ⊥
    inferInstance
  exact ⟨f, fun g v => by rw [hfix]; rfl⟩

theorem not_t2Space_indiscrete : ¬ @T2Space (Multiplicative ℤ) ⊤ := fun h => by
  have := @eq_of_continuous_top (Multiplicative ℤ) (Multiplicative ℤ) ⊤ h id
    (@continuous_id _ ⊤) (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

end CoordinateFree.LMSUniverseWidening.GroupWidth
