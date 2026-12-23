import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelMarking
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelTwists
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.StandardModel

/-!
# The twists of the standard surface on the loops of the standard graph

For the orientation of the collar the left-handed twists along the rims, along the curves across
the holes and over the gaps induce, in the marking by the loops of the standard graph, the twists
about the first loops, about the second loops and the conjugated twists about the joining loops.

## Main definitions

* `DefectTQFT.AGS.modelMarking g`: the marking.

## Main results

* `DefectTQFT.AGS.surjective_modelMarking`, `DefectTQFT.AGS.ker_modelMarking`
* `DefectTQFT.AGS.exists_leftTwist_rimCircle`, `DefectTQFT.AGS.exists_leftTwist_arcCurve`,
  `DefectTQFT.AGS.exists_leftTwist_gapOval`
-/

open Set Function
open scoped Manifold ContDiff
open Canon.HandlebodyProfile Canon.StandardSurface Canon.CharacterVariety.HandlebodyDensity

noncomputable section

namespace DefectTQFT.AGS

variable {g : ℕ}

variable (g) in
/-- The loops of the standard graph in the fundamental group of the standard surface. -/
def modelMarking : FreeGroup (Fin (2 * g)) →* LoopGroup g :=
  tupleMarking (loops g)

theorem modelMarking_eq_comp :
    modelMarking g = (presentation g).comp (tupleMarking (universalTuple g)) := by
  refine hom_ext_handle fun i => ?_
  obtain ⟨h₁, h₂⟩ := tupleMarking_standard (loops g) i
  obtain ⟨h₁', h₂'⟩ := tupleMarking_standard (universalTuple g) i
  have h : ∀ ib, presentation g ((universalTuple g).standard g ib) = (loops g).standard g ib :=
    fun ib => by
      rw [universalTuple, standard_ofStandard, presentation, representationOfTuple,
        PresentedGroup.toGroup.of]
  simp only [modelMarking, MonoidHom.comp_apply, h₁, h₂, h₁', h₂', map_mul, map_inv, h]
  exact ⟨trivial, trivial⟩

theorem surjective_modelMarking : Surjective (modelMarking g) := by
  rw [modelMarking_eq_comp]
  exact (bijective_presentation g).2.comp surjective_tupleMarking

theorem ker_modelMarking :
    (modelMarking g).ker = Subgroup.normalClosure {boundaryWord g} := by
  rw [modelMarking_eq_comp, ← ker_tupleMarking]
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply,
    map_eq_one_iff _ (bijective_presentation g).1]

/-- A homeomorphism inducing an automorphism of the loops induces in the marking every
automorphism that covers it. -/
theorem induces_modelMarking {F : Surface g ≃ₜ Surface g} {a : MulAut (LoopGroup g)}
    (h : F.Induces (MonoidHom.id _) a) {τ : MulAut (FreeGroup (Fin (2 * g)))}
    (hτ : a.toMonoidHom.comp (modelMarking g) = (modelMarking g).comp τ.toMonoidHom) :
    F.Induces (modelMarking g) τ := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun z => (DFunLike.congr_fun hτ z).symm.trans (hp _)⟩

/-- The twist along a rim. -/
theorem exists_leftTwist_rimCircle (k : Fin g) :
    ∃ F : Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)),
      Surface.IsLeftDehnTwist (leftOrientation g) (rimCircle g k) (QuotientGroup.mk F) ∧
        (F : Surface g ≃ₜ Surface g).Induces (modelMarking g) (twistA k) := by
  obtain ⟨F, a, h₁, h₂, hx, hs⟩ :=
    exists_roundTwist (g := g) (Nat.lt_succ_self (k : ℕ)) (show (k : ℕ) + 1 ≤ g from k.2)
  have hp : (prefixProd (loops g).x k)⁻¹ * prefixProd (loops g).x (k + 1) = (loops g).x k := by
    rw [prefixProd_succ, inv_mul_cancel_left]
  refine ⟨F, h₁.of_isotopic (isotopic_roundCircle_rimCircle k.2),
    induces_modelMarking h₂ (map_tupleMarking_twistA k a.toMonoidHom (fun l _ => ?_)
      fun l _ => ?_)⟩
  · rw [MulEquiv.coe_toMonoidHom, hx, hp]
    split_ifs with h
    · obtain rfl : l = k := by omega
      group
    · rfl
  · rw [MulEquiv.coe_toMonoidHom, hs, hp]
    by_cases h : l = k
    · subst h
      rw [if_pos ⟨le_rfl, Nat.lt_succ_self _⟩, if_pos rfl]
    · rw [if_neg (fun hl : (k : ℕ) ≤ l ∧ l < k.val.succ => h (by omega)), if_neg h]

/-- The twist along the curve across a hole on the positive side. -/
theorem exists_leftTwist_arcCurve (k : Fin g) :
    ∃ F : Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)),
      Surface.IsLeftDehnTwist (leftOrientation g) (arcCurve g true k.2).range
          (QuotientGroup.mk F) ∧
        (F : Surface g ≃ₜ Surface g).Induces (modelMarking g) (twistB k) := by
  obtain ⟨F, a, h₁, h₂, hx, hs⟩ := exists_arcTwist k.2
  refine ⟨F, h₁, induces_modelMarking h₂ (map_tupleMarking_twistB k a.toMonoidHom
    (fun l hl => ?_) fun l hl => ?_)⟩
  · rw [MulEquiv.coe_toMonoidHom, hx l hl]
  · rw [MulEquiv.coe_toMonoidHom, hs l hl]

/-- The twist over an inner gap. -/
theorem exists_leftTwist_gapOval {n : ℕ} (k : Fin n) (hk : k.castSucc ≠ k.succ) :
    ∃ F : Surface.homeoGroup (leftOrientation (n + 1)) (∅ : Set (Surface (n + 1))),
      Surface.IsLeftDehnTwist (leftOrientation (n + 1)) (gapOval (n + 1) (k + 1))
          (QuotientGroup.mk F) ∧
        (F : Surface (n + 1) ≃ₜ Surface (n + 1)).Induces (modelMarking (n + 1))
          (gapConjugator k.succ * twistChain hk * (gapConjugator k.succ)⁻¹) := by
  obtain ⟨F, a, h₁, h₂, hx, hs⟩ :=
    exists_ovalTwist (g := n + 1) (k := (k : ℕ) + 1) (by omega) (Nat.succ_pos _)
  refine ⟨F, h₁, induces_modelMarking h₂ (map_tupleMarking_twistGap k hk a.toMonoidHom
    (fun l _ => ?_) fun l _ => ?_)⟩
  · rw [MulEquiv.coe_toMonoidHom, hx]
    simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
  · exact hs l

end DefectTQFT.AGS
