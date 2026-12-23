/-
Surfaces with group inside one piece of a split separate when all classes are fibred.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Class
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Bridge.Proofs.TwistedAlexander.DualSplitting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Sides
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Minimal
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Surfaces in the group of a piece separate

A connected two-sided surface that does not separate gives a class onto the integers which kills
the loops off it.  If that class has finitely generated kernel the surface carries the kernel,
which holds all commutators.  But the commutators do not all lie in the group of one piece of a
split whose strands are not in the surface: the group of the manifold maps to the amalgam of the
pieces, where a commutator of letters of both is reduced.

## Main results

* `Canon.TwoSidedCut.exists_surjective_killsSetLoops`
* `Monoid.PushoutI.commutator_notMem_range`
* `CyclicSurgery.Split.not_isPreconnected_compl_of_isGroupWithin`
-/

noncomputable section

open Set Function Topology Real
open Monoid (PushoutI)
open scoped commutatorElement Manifold ContDiff

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H]
  {φ : ∀ i, H →* G i}

/-- A commutator of letters of two factors, neither from the base, is in no factor. -/
theorem commutator_notMem_range (hφ : ∀ i, Injective (φ i)) {i j : ι} (hij : i ≠ j) {a : G i}
    (ha : a ∉ (φ i).range) {b : G j} (hb : b ∉ (φ j).range) (k : ι) :
    ⁅of (φ := φ) i a, of (φ := φ) j b⁆ ∉ (of (φ := φ) k).range := by
  have h := listProd_notMem_range_of_two_le hφ
    (L := [⟨i, a⟩, ⟨j, b⟩, ⟨i, a⁻¹⟩, ⟨j, b⁻¹⟩]) (by simp)
    (by simp [hij, hij.symm])
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [ha, hb, fun h => ha (inv_mem_iff.1 h), fun h => hb (inv_mem_iff.1 h)]) k
  simpa [commutatorElement_def, mul_assoc] using h

end Monoid.PushoutI

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (E : TwoSidedCut M)

/-- A collared set that does not separate gives a class onto the integers which kills the loops
off it. -/
theorem exists_surjective_killsSetLoops (hne : E.surface.Nonempty)
    (hcompl : IsPreconnected E.surfaceᶜ) (x₀ : M) :
    ∃ φ : FundamentalGroup M x₀ →* Multiplicative ℤ,
      Surjective φ ∧ KillsSetLoops φ E.surfaceᶜ := by
  obtain ⟨f, hf, hf1, -⟩ := Manifold3.exists_collapse_fibre E.isCompact E.isOpenEmbedding
    E.collar_zero
  obtain ⟨F, hF⟩ := Circle.exists_log_of_ne_one
    (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥E.surfaceᶜ, M))) fun y => hf1 y y.2
  classical
  let θ : M → ℝ := fun x => if h : x ∈ E.surfaceᶜ then F ⟨x, h⟩ else 0
  have hθ : ∀ y : ↥E.surfaceᶜ, θ y = F y := fun y => dif_pos y.2
  have hθc : ContinuousOn θ E.surfaceᶜ :=
    continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun y => (hθ y).symm)
  have hne1 : windingHom f x₀ ≠ 1 := fun h => by
    obtain ⟨L, hL⟩ := exists_circleLift_of_windingHom_eq_one f x₀ h
    obtain ⟨s, hs⟩ := hne
    have hseg : ∀ t ∈ Icc (-1 : ℝ) 1, Circle.exp (L (E.collar (⟨s, hs⟩, t))) =
        Circle.exp (π * t) := fun t ht => (hL _).trans (hf _ t ht)
    -- along the fibre at `s` a lift is the angle
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hg := Circle.isCoveringMap_exp.const_of_comp
      (g := fun t : Icc (-1 : ℝ) 1 => L (E.collar (⟨s, hs⟩, (t : ℝ))) - π * t)
      ((L.continuous.comp (E.isOpenEmbedding.continuous.comp (by fun_prop))).sub (by fun_prop))
      (fun t t' => by simp [Circle.exp_sub, hseg, t.2, t'.2, div_self'])
      ⟨1, by norm_num⟩ ⟨-1, by norm_num⟩
    simp only [mul_one, mul_neg, sub_neg_eq_add] at hg
    -- the two ends of the fibre are joined off the surface
    have : PreconnectedSpace (E.surfaceᶜ : Set M) :=
      isPreconnected_iff_preconnectedSpace.1 hcompl
    have hmem : ∀ t : ℝ, t ≠ 0 → E.collar (⟨s, hs⟩, t) ∈ E.surfaceᶜ := fun t ht h =>
      ht (E.collar_mem_surface_iff.1 h)
    have hh := Circle.isCoveringMap_exp.const_of_comp
      (g := fun y : ↥E.surfaceᶜ => L y - F y)
      ((L.continuous.comp continuous_subtype_val).sub F.continuous)
      (fun y y' => by simp [Circle.exp_sub, hL, (hF y).1, (hF y').1])
      ⟨_, hmem 1 one_ne_zero⟩ ⟨_, hmem (-1) (by norm_num)⟩
    have hval : ∀ t (ht : t ≠ 0), t ∈ Icc (-1 : ℝ) 1 → t = 1 ∨ t = -1 →
        F ⟨_, hmem t ht⟩ = -π := by
      intro t ht htI ht1
      obtain ⟨he, hlo, hhi⟩ := hF ⟨_, hmem t ht⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (he.trans (hf _ t htI))
      rcases ht1 with rfl | rfl
      · have h1 : (k : ℝ) < 0 := by nlinarith [pi_pos]
        have h2 : (-2 : ℝ) < k := by nlinarith [pi_pos]
        obtain rfl : k = -1 := by
          have h1' : k < 0 := by exact_mod_cast h1
          have h2' : (-2 : ℤ) < k := by exact_mod_cast h2
          omega
        rw [hk]; push_cast; ring
      · have h1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
        have h2 : (-1 : ℝ) < k := by nlinarith [pi_pos]
        obtain rfl : k = 0 := by
          have h1' : k < 1 := by exact_mod_cast h1
          have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
          omega
        rw [hk]; push_cast; ring
    have hF₁ := hval 1 one_ne_zero (by norm_num) (Or.inl rfl)
    have hF₂ := hval (-1) (by norm_num) (by norm_num) (Or.inr rfl)
    linarith [pi_pos]
  obtain ⟨χ, hχ, hker⟩ := (windingHom f x₀).exists_surjective_int hne1
  exact ⟨χ, hχ, (killsSetLoops_of_lift f hθc fun x hx => by
    rw [show θ x = F ⟨x, hx⟩ from dif_pos hx]
    exact (hF ⟨x, hx⟩).1).mono hker.ge⟩

end Canon.TwoSidedCut

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [PathConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (S : Split M) [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)

omit [PathConnectedSpace M] in
include h₁ h₂ hflat hinj hs in
/-- The commutator of two neighbouring strands lies in the group of no piece. -/
theorem exists_commutator_notMem_sideHom (b : Bool) :
    ∃ u v : FundamentalGroup M (x₀ : M), ⁅u, v⁆ ∉ (S.sideHom x₀ b).range := by
  obtain ⟨ψ, hψ⟩ := S.exists_hom_pushout x₀
    TopManifold.IsTopologicalManifold.of_chartedSpace h₁ h₂ hflat
  refine ⟨S.sideHom x₀ _ (S.sideStrand x₀ 1), S.sideHom x₀ _ (S.sideStrand x₀ 2), ?_⟩
  rintro ⟨c, hc⟩
  refine PushoutI.commutator_notMem_range (S.injective_sideIncl x₀ hinj) ?_ (hs 1 one_pos)
    (hs 2 two_pos) b ⟨c, ?_⟩
  · decide
  · rw [← hψ, hc, map_commutatorElement, hψ, hψ]

include h₁ h₂ hflat hinj hs in
/-- **A surface with group inside the first piece separates**, if every class onto the integers
has finitely generated kernel. -/
theorem not_isPreconnected_compl_of_isGroupWithin
    (hfib : ∀ φ : FundamentalGroup M (x₀ : M) →* Multiplicative ℤ, Surjective φ → φ.ker.FG)
    (E : Canon.TwoSidedCut M) (hE : IsPathConnected E.surface)
    (hin : IsGroupWithin E.surface S.pieceOne) : ¬ IsPreconnected E.surfaceᶜ := by
  intro hcompl
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  obtain ⟨g, y, q, hq⟩ := hin
  obtain ⟨φ, hφ, hkills⟩ := E.exists_surjective_killsSetLoops hE.nonempty hcompl (g : M)
  have hfg : φ.ker.FG := by
    let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (x₀ : M) (g : M))
    have hmap : φ.ker = ((φ.comp Φ.toMonoidHom).ker).map Φ.toMonoidHom := by
      rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective Φ.surjective]
    rw [hmap]
    rw [Subgroup.fg_iff_submonoid_fg]
    exact ((Subgroup.fg_iff_submonoid_fg _).1 (hfib _ (hφ.comp Φ.surjective))).map _
  have himg := E.pi1Image_eq_ker_of_fg (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3))
    hφ hfg hkills hE g
    (Path.refl (g : M))
  obtain ⟨u, v, hnot⟩ := S.exists_commutator_notMem_sideHom x₀ h₁ h₂ hflat hinj hs true
  have : PathConnectedSpace S.pieceOne := isPathConnected_iff_pathConnectedSpace.1 h₁
  let i : C(S.pieceOne, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let r := PathConnectedSpace.somePath
    (Set.inclusion (S.surface_subset_side true) x₀ : S.pieceOne) y
  let Φr := FundamentalGroup.fundamentalGroupMulEquivOfPath (r.map i.continuous)
  let Φq := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  -- a commutator at the surface is the class of a loop of it
  obtain ⟨γ, hγ⟩ : Φq.symm (Φr ⁅u, v⁆) ∈
      Canon.CharacterVariety.pi1Image E.surface g (Path.refl (g : M)) := by
    rw [himg, MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
      map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  have hγ' : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(E.surface, M)) g γ =
      Φq.symm (Φr ⁅u, v⁆) := by
    have h := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (g : M))) hγ
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulEquiv.apply_symm_apply] at h
    exact h.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _)
  obtain ⟨δ, hδ⟩ := hq γ
  rw [hγ', MulEquiv.apply_symm_apply] at hδ
  obtain ⟨δ', rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).surjective δ
  refine hnot ⟨δ', Φr.injective ?_⟩
  exact (FundamentalGroup.map_fundamentalGroupMulEquivOfPath i r δ').symm.trans hδ.symm

end CyclicSurgery.Split

end
