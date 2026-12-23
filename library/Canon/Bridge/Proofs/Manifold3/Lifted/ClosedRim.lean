/-
Compact lifted rims.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspRim
import Mathlib.GroupTheory.OrderOfElement

/-!
# Compact lifted rims

A compact component of a lifted rim is moved forward by a deck transformation of finite order.  If
that must be the identity, the component is a closed curve over a rim circle.  So when its loops
are null-homotopic in the boundary and no rim circle is, there is none.

## Main results

* `Canon.TwoSidedCut.not_isCompact_component_rim`: no component is compact.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Pointwise

namespace Canon.TwoSidedCut

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {C : TwoSidedCut X}

/-- **No compact lifted rim**, if a finite order element that keeps it is the identity, its loops
are null-homotopic in the boundary and rim circles are not. -/
theorem not_isCompact_component_rim [T2Space X] [LocallyPathConnectedSpace W]
    (hp : IsUniversalCover p) (hS : IsTopologicalManifold 2 C.surface)
    (hess : ∀ e : C(Circle, ↥(boundary 3 X)), IsEmbedding e → (∀ u, (e u : X) ∈ C.surface) →
      ¬ e.Nullhomotopic) {z : W} (hz : p z ∈ C.surface ∩ boundary 3 X)
    (hfix : ∀ c : deckTransformations p,
      c • connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z =
        connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z → IsOfFinOrder c → c = 1)
    (hnull : ∀ (L : C(Circle, W)) (hL : ∀ u,
        L u ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z),
      (⟨fun u => ⟨p (L u), (connectedComponentIn_subset (p ⁻¹' (C.surface ∩ boundary 3 X)) z
          (hL u)).2⟩, (hp.isCoveringMap.continuous.comp L.continuous).subtype_mk _⟩ :
        C(Circle, ↥(boundary 3 X))).Nullhomotopic) :
    ¬ IsCompact (connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z) := by
  intro hcpt
  set R := connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z
  have := hp.simplyConnectedSpace
  obtain ⟨θ, c, hθ, hθ0, hrange, hmove, hinj, -⟩ := exists_periodic_rim hp hS hz
  have hzR : z ∈ R := mem_connectedComponentIn hz
  have hkeep : c • R = R := by
    rw [show R = range θ from hrange.symm, smul_set_range]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨s, rfl⟩
    exacts [⟨s + 1, hmove s⟩, ⟨s - 1, by show c • θ (s - 1) = θ s; rw [← hmove, sub_add_cancel]⟩]
  -- it moves forward by an element of finite order
  have hc : c = 1 := by
    refine hfix c hkeep ?_
    set F := R ∩ p ⁻¹' {p z}
    have hF : F.Finite := by
      have hd : DiscreteTopology (p ⁻¹' {p z}) :=
        (hp.isCoveringMap (p z)).1
      exact (hcpt.inter_right (isClosed_singleton.preimage hp.isCoveringMap.continuous)).finite
        ⟨DiscreteTopology.of_subset hd inter_subset_right⟩
    have hmem : ∀ n : ℕ, c ^ n • z ∈ F := fun n => by
      refine ⟨?_, (c ^ n).2 z⟩
      induction n with
      | zero => rwa [pow_zero, one_smul]
      | succ n ih =>
        rw [pow_succ', mul_smul]
        exact hkeep.le (smul_mem_smul_set ih)
    obtain ⟨m, n, hmn, heq⟩ : ∃ m n, m < n ∧ c ^ m • z = c ^ n • z :=
      (hF.exists_lt_map_eq_of_forall_mem hmem)
    have hfree : c ^ m = c ^ n := Subtype.ext (Homeomorph.ext (congrFun
      (hp.isCoveringMap.eq_of_comp_eq (c ^ m).1.continuous (c ^ n).1.continuous
        (funext fun y => ((c ^ m).2 y).trans ((c ^ n).2 y).symm) z heq)))
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
    have := pow_mul_pow_sub c hmn.le
    rw [← hfree] at this
    exact mul_eq_left.1 this
  -- so it is a closed curve over a rim circle
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let L : AddCircle (1 : ℝ) → W := AddCircle.liftIco 1 0 θ
  have hLc : Continuous L := AddCircle.liftIco_continuous
    (show θ 0 = θ (0 + 1) by rw [hmove 0, hc, one_smul]) hθ.continuousOn
  have hsurj : ∀ u : AddCircle (1 : ℝ), ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : AddCircle (1 : ℝ)) = u :=
    fun u => (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge (mem_univ u)
  have hLr : ∀ u, L u ∈ R := fun u => by
    obtain ⟨t, ht, rfl⟩ := hsurj u
    rw [show L t = θ t from AddCircle.liftIco_coe_apply ht]
    exact hrange.le ⟨t, rfl⟩
  have hLi : ∀ u u', p (L u) = p (L u') → u = u' := fun u u' he => by
    obtain ⟨s, hs, rfl⟩ := hsurj u
    obtain ⟨t, ht, rfl⟩ := hsurj u'
    simp only [L, AddCircle.liftIco_coe_apply hs, AddCircle.liftIco_coe_apply ht] at he
    obtain ⟨n, hn⟩ := hinj s t he
    have h1 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h2 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    rw [show n = 0 by omega, Int.cast_zero, sub_eq_zero] at hn
    rw [hn]
  let j := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  let L' : C(Circle, W) := ⟨fun u => L (j u), hLc.comp j.continuous⟩
  have hLR : ∀ u, L' u ∈ R := fun u => hLr _
  let e : C(Circle, ↥(boundary 3 X)) := ⟨fun u => ⟨p (L' u),
      (connectedComponentIn_subset (p ⁻¹' (C.surface ∩ boundary 3 X)) z (hLR u)).2⟩,
    (hp.isCoveringMap.continuous.comp L'.continuous).subtype_mk _⟩
  exact hess e (e.continuous.isClosedEmbedding fun u u' he =>
      j.injective (hLi _ _ (congrArg Subtype.val he))).isEmbedding
    (fun u => (connectedComponentIn_subset (p ⁻¹' (C.surface ∩ boundary 3 X)) z (hLR u)).1)
    (hnull L' hLR)

end Canon.TwoSidedCut
