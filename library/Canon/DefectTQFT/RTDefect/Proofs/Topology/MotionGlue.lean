/-
Gluing of motions.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern

/-!
# Gluing of motions

Motions of two compact pieces which move the common part in the same way form a motion of their
union.

## Main results

* `FieldTheoryResults.RTDefect.exists_motion_glue`: the motion of the union.
-/

open Set Function Topology
open DefectTQFT.RTDefect
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {A B X : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [T2Space X] {f : A → X} {g : B → X}

/-- Motions of two pieces which agree where the pieces meet give a motion of the union. -/
theorem exists_motion_glue (hf : Continuous f) (hg : Continuous g) (hfi : Injective f)
    (hgi : Injective g) (hu : range f ∪ range g = univ) (m : Motion A) (m' : Motion B)
    (hm : ∀ s x z, f (m.toHomeomorph s x) = g (m'.toHomeomorph s z) ↔ f x = g z) :
    ∃ M : Motion X, (∀ s x, M.toHomeomorph s (f x) = f (m.toHomeomorph s x)) ∧
      ∀ s z, M.toHomeomorph s (g z) = g (m'.toHomeomorph s z) := by
  classical
  let h : A ⊕ B → X := Sum.elim f g
  have hh : Continuous h := hf.sumElim hg
  have hs : Surjective h := fun x => by
    rcases (Set.ext_iff.1 hu x).2 trivial with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨.inl a, rfl⟩, ⟨.inr b, rfl⟩]
  have : CompactSpace X := hs.compactSpace hh
  let φ : I → A ⊕ B → X := fun s => Sum.elim (f ∘ m.toHomeomorph s) (g ∘ m'.toHomeomorph s)
  have hφ : ∀ s p q, h p = h q ↔ φ s p = φ s q := fun s p q => by
    rcases p with x | z <;> rcases q with x' | z'
    · exact hfi.eq_iff.trans ((hfi.comp (m.toHomeomorph s).injective).eq_iff).symm
    · exact (hm s x z').symm
    · exact eq_comm.trans ((hm s x' z).symm.trans eq_comm)
    · exact hgi.eq_iff.trans ((hgi.comp (m'.toHomeomorph s).injective).eq_iff).symm
  let G : I → X → X := fun s x => φ s (surjInv hs x)
  have hG : ∀ s p, G s (h p) = φ s p := fun s p => (hφ s _ _).1 (surjInv_eq hs (h p))
  let q : I × (A ⊕ B) → I × X := Prod.map id h
  have hq : IsQuotientMap q :=
    (continuous_id.prodMap hh).isClosedMap.isQuotientMap (continuous_id.prodMap hh)
      (surjective_id.prodMap hs)
  have hGc : Continuous fun p : I × X => G p.1 p.2 := by
    refine hq.continuous_iff.2 ?_
    have e : (fun p : I × X => G p.1 p.2) ∘ q =
        Sum.elim (fun p : I × A => f (m.toHomeomorph p.1 p.2))
          (fun p : I × B => g (m'.toHomeomorph p.1 p.2)) ∘ Homeomorph.prodSumDistrib := by
      funext p
      rcases p with ⟨s, x | z⟩
      exacts [hG s (.inl x), hG s (.inr z)]
    rw [e]
    exact ((hf.comp m.continuous_uncurry).sumElim (hg.comp m'.continuous_uncurry)).comp
      Homeomorph.prodSumDistrib.continuous
  have hGb : ∀ s, Bijective (G s) := fun s => by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rw [← surjInv_eq hs x, ← surjInv_eq hs y]
      exact (hφ s _ _).2 hxy
    · obtain ⟨p, rfl⟩ := hs y
      rcases p with x | z
      · exact ⟨f ((m.toHomeomorph s).symm x), (hG s (.inl _)).trans
          (congrArg f ((m.toHomeomorph s).apply_symm_apply x))⟩
      · exact ⟨g ((m'.toHomeomorph s).symm z), (hG s (.inr _)).trans
          (congrArg g ((m'.toHomeomorph s).apply_symm_apply z))⟩
  refine ⟨⟨fun s => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hGb s))
    (hGc.comp (Continuous.prodMk_right s)), hGc, fun x => ?_⟩,
    fun s x => hG s (.inl x), fun s z => hG s (.inr z)⟩
  obtain ⟨p, rfl⟩ := hs x
  refine (hG 0 p).trans ?_
  rcases p with x | z
  exacts [congrArg f (m.zero_apply x), congrArg g (m'.zero_apply z)]

end FieldTheoryResults.RTDefect

end
