import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Cone
import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Total

/-!
# The stages of a sequence of cones are mapping cones

## Main definitions

* `ComplementaryLemmas.ConeSequence.coneEquiv k`: the part of the first `k + 1` cones is the mapping cone
  of the constant map from `M k` to the part of the first `k` cones.
-/

noncomputable section

open Set Topology unitInterval

namespace ComplementaryLemmas.ConeSequence

variable {B : Type} [TopologicalSpace B] (b : B) (M : ℕ → Type) [∀ k, TopologicalSpace (M k)]

/-- The constant map from `M k` to the part of the first `k` cones. -/
def attach (k : ℕ) : C(M k, stageSet b M k) := .const _ ⟨base b M b, base_mem_stageSet k b⟩

/-- The map from the cylinder on `M k` to the part of the first `k + 1` cones. -/
def cylStage (k : ℕ) : C(M k × I, stageSet b M (k + 1)) :=
  ⟨fun p => ⟨cyl b M k p, cyl_mem_stageSet k.lt_succ_self p⟩,
    (cyl b M k).continuous.subtype_mk _⟩

/-- The inclusion of the first `k` cones in the first `k + 1` cones. -/
def inclStage (k : ℕ) : C(stageSet b M k, stageSet b M (k + 1)) :=
  ⟨inclusion (stageSet_mono k.le_succ), continuous_inclusion _⟩

variable [∀ k, Nonempty (M k)]

/-- The part of the first `k + 1` cones is covered as a mapping cone is. -/
theorem isCone (k : ℕ) : MappingCone.IsCone (attach b M k) (inclStage b M k) (cylStage b M k)
    (cylStage b M k (Classical.arbitrary _, 0)) where
  one m := Subtype.ext (cyl_one k m)
  zero m := Subtype.ext (cyl_zero k m _)
  injective := inclusion_injective (stageSet_mono k.le_succ)
  ne_point z h := by
    have h' : height k z.1 = height k (cyl b M k (Classical.arbitrary _, 0)) :=
      congrArg (fun w => height k w.1) h
    rw [z.2 k le_rfl, height_cyl] at h'
    exact one_ne_zero h'
  ne_base m t ht z h := by
    have h' : height k (cyl b M k (m, t)) = height k z.1 := congrArg (fun w => height k w.1) h
    rw [z.2 k le_rfl, height_cyl] at h'
    exact ht h'
  eq_zero {m t} h := by
    have h' : height k (cyl b M k (m, t)) = height k (cyl b M k (Classical.arbitrary _, 0)) :=
      congrArg (fun w => height k w.1) h
    rwa [height_cyl, height_cyl] at h'
  eq {m m' t t'} h0 h1 h := by
    have h' := eq_of_cyl_eq (p := (m, t)) (p' := (m', t')) h0 h1 (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj h').2
  cover := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ | ⟨j, hj, p, rfl⟩ := cases_of_mem_stageSet hz
    · exact .inl ⟨⟨_, base_mem_stageSet k x⟩, rfl⟩
    obtain hj | rfl := (Nat.lt_succ_iff.1 hj).lt_or_eq
    · exact .inl ⟨⟨_, cyl_mem_stageSet hj p⟩, rfl⟩
    · exact .inr (.inr ⟨p, rfl⟩)
  isClosed {A} hj hg := by
    have hs : Subtype.val '' A ⊆ stageSet b M (k + 1) := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hval (w : stageSet b M (k + 1)) : w.1 ∈ Subtype.val '' A ↔ w ∈ A :=
      Subtype.val_injective.mem_set_image
    have hA : IsClosed (Subtype.val '' A : Set (Total b M)) := by
      refine isClosed_of_preimage ?_ fun j => ?_
      · convert hj.preimage ((base b M).continuous.subtype_mk (base_mem_stageSet k)) using 1
        ext x
        exact hval ⟨_, base_mem_stageSet _ x⟩
      obtain hjk | rfl | hjk := lt_trichotomy j k
      · convert hj.preimage ((cyl b M j).continuous.subtype_mk (cyl_mem_stageSet hjk)) using 1
        ext p
        exact hval ⟨_, cyl_mem_stageSet (hjk.trans k.lt_succ_self) p⟩
      · convert hg using 1
        ext p
        exact hval ⟨_, cyl_mem_stageSet j.lt_succ_self p⟩
      · have h1 (p : M j × I) (hp : cyl b M j p ∈ Subtype.val '' A) : p.2 = 1 := by
          rw [← hs hp j hjk, ← height_cyl (b := b) j p.1 p.2]
        by_cases hb : base b M b ∈ Subtype.val '' A
        · convert isClosed_singleton.preimage (continuous_snd (X := M j) (Y := I)) using 1
          ext ⟨m, t⟩
          refine ⟨h1 (m, t), fun hp => ?_⟩
          obtain rfl : t = 1 := hp
          exact mem_preimage.2 ((cyl_one (b := b) j m).symm ▸ hb)
        · convert isClosed_empty
          refine eq_empty_of_forall_notMem fun ⟨m, t⟩ hp => hb ?_
          obtain rfl : t = 1 := h1 _ hp
          exact cyl_one (b := b) j m ▸ mem_preimage.1 hp
    convert hA.preimage continuous_subtype_val using 1
    exact (Subtype.val_injective.preimage_image A).symm

/-- The part of the first `k + 1` cones is a mapping cone. -/
def coneEquiv (k : ℕ) : (attach b M k).AttachingMappingCone ≃ₜ stageSet b M (k + 1) :=
  (isCone b M k).homeomorph

theorem coneEquiv_incl (k : ℕ) (z : stageSet b M k) :
    (coneEquiv b M k (ContinuousMap.AttachingMappingCone.incl (attach b M k) z) : Total b M) = z :=
  rfl

end ComplementaryLemmas.ConeSequence

end
