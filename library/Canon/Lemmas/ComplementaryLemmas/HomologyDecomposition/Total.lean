import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# A space with a sequence of cones at a point

Let `b` be a point of a space `B`, and let `M k` be a sequence of spaces. The space `Total b M` is
`B` with the cones on the spaces `M k`, whose bases are collapsed to `b`: the mapping cones of the
constant maps `M k → B` at `b`, one after the other.

## Main definitions

* `ComplementaryLemmas.ConeSequence.Total b M`: the space, with the maps `base` from `B` and `cyl k` from
  the cylinder `M k × I`, the heights `height k` in the cones and the `retraction` to `B`.

## Main results

* `ComplementaryLemmas.ConeSequence.t2Space`: it is a Hausdorff space if its parts are.
-/

noncomputable section

open Set unitInterval

namespace ComplementaryLemmas.ConeSequence

variable {B : Type} (b : B) (M : ℕ → Type)

open Classical in
/-- The normal form of a point of `B` or of one of the cylinders: the ends at `1` go to `b`, and the
ends at `0` to the cone points. -/
def code : B ⊕ (Σ k, M k × I) → B ⊕ (Σ k, Option (M k × I))
  | .inl x => .inl x
  | .inr ⟨k, m, t⟩ => if t = 1 then .inl b else .inr ⟨k, if t = 0 then none else some (m, t)⟩

/-- The space `B` with a sequence of cones whose bases are collapsed to `b`. -/
def Total : Type := Quotient (Setoid.ker (code b M))

variable {b M}

variable [TopologicalSpace B] [∀ k, TopologicalSpace (M k)]

instance : TopologicalSpace (Total b M) := inferInstanceAs (TopologicalSpace (Quotient _))

variable (b M) in
/-- The inclusion of `B`. -/
def base : C(B, Total b M) :=
  ⟨fun x => Quotient.mk _ (.inl x), continuous_quotient_mk'.comp continuous_inl⟩

variable (b M) in
/-- The map from a cylinder to its cone. -/
def cyl (k : ℕ) : C(M k × I, Total b M) :=
  ⟨fun p => Quotient.mk _ (.inr ⟨k, p⟩),
    continuous_quotient_mk'.comp (continuous_inr.comp continuous_sigmaMk)⟩

theorem cyl_one (k : ℕ) (m : M k) : cyl b M k (m, 1) = base b M b :=
  Quotient.sound (if_pos rfl)

theorem cyl_zero (k : ℕ) (m m' : M k) : cyl b M k (m, 0) = cyl b M k (m', 0) :=
  Quotient.sound (by simp [Setoid.ker_def, code])

/-- Away from its ends a cylinder is embedded. -/
theorem eq_of_cyl_eq {k k' : ℕ} {p : M k × I} {p' : M k' × I} (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1)
    (h : cyl b M k p = cyl b M k' p') : (⟨k, p⟩ : Σ k, M k × I) = ⟨k', p'⟩ := by
  have h' : code b M (.inr ⟨k, p⟩) = code b M (.inr ⟨k', p'⟩) := Quotient.exact h
  obtain ⟨m, t⟩ := p
  obtain ⟨m', t'⟩ := p'
  simp only [code, if_neg h0, if_neg h1] at h'
  split_ifs at h' with h1' h0'
  · cases h'
  · cases h'
    rfl

/-- Every point lies in `B` or in a cone. -/
theorem cases (z : Total b M) : (∃ x, z = base b M x) ∨ ∃ k m t, t ≠ 1 ∧ z = cyl b M k (m, t) := by
  obtain ⟨x | ⟨k, m, t⟩⟩ := z
  · exact .inl ⟨x, rfl⟩
  · by_cases h : t = 1
    · exact .inl ⟨b, h ▸ cyl_one k m⟩
    · exact .inr ⟨k, m, t, h, rfl⟩

/-- A set is closed if its parts in `B` and in the cylinders are. -/
theorem isClosed_of_preimage {A : Set (Total b M)} (hB : IsClosed (base b M ⁻¹' A))
    (hM : ∀ k, IsClosed (cyl b M k ⁻¹' A)) : IsClosed A :=
  isQuotientMap_quotient_mk'.isClosed_preimage.1
    (isClosed_sum_iff.2 ⟨hB, isClosed_sigma_iff.2 hM⟩)

/-- A map is continuous if it is on `B` and on the cylinders. -/
theorem continuous_of_comp {Z : Type*} [TopologicalSpace Z] {f : Total b M → Z}
    (hB : Continuous fun x => f (base b M x)) (hM : ∀ k, Continuous fun p => f (cyl b M k p)) :
    Continuous f :=
  isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sum_dom.2 ⟨hB, continuous_sigma hM⟩)

/-- The map that is given on `B` and on the cylinders. -/
def desc {Z : Type*} [TopologicalSpace Z] (f : C(B, Z)) (g : ∀ k, C(M k × I, Z))
    (h1 : ∀ k m, g k (m, 1) = f b) (h0 : ∀ k m m', g k (m, 0) = g k (m', 0)) : C(Total b M, Z) where
  toFun := Quotient.lift (Sum.elim f fun p => g p.1 p.2) (by
    rintro (x | ⟨k, m, t⟩) (x' | ⟨k', m', t'⟩) h <;> simp only [Setoid.ker_def, code] at h
    · rw [Sum.inl.inj h]
    · split_ifs at h with ht
      obtain rfl := Sum.inl.inj h
      exact (ht ▸ h1 k' m').symm
    · split_ifs at h with ht
      obtain rfl := Sum.inl.inj h
      exact ht ▸ h1 k m
    · change g k (m, t) = g k' (m', t')
      by_cases ht : t = 1 <;> by_cases ht' : t' = 1
      · rw [ht, ht', h1, h1]
      · cases (if_pos ht).symm.trans (h.trans (if_neg ht'))
      · cases (if_neg ht).symm.trans (h.trans (if_pos ht'))
      · have h := (if_neg ht).symm.trans (h.trans (if_neg ht'))
        by_cases h2 : t = 0 <;> by_cases h3 : t' = 0 <;> simp only [h2, h3, if_true, if_false] at h
        · cases h
          rw [h2, h3, h0 k m m']
        · cases h
        · cases h
        · cases h
          rfl)
  continuous_toFun := continuous_of_comp f.continuous fun k => (g k).continuous

/-- The height in the `k`-th cone, which is `1` outside it. -/
def height (k : ℕ) : C(Total b M, I) :=
  desc (.const B 1) (fun j => if j = k then ⟨Prod.snd, continuous_snd⟩ else .const _ 1)
    (fun j m => by split_ifs <;> rfl) fun j m m' => by split_ifs <;> rfl

theorem height_cyl (k : ℕ) (m : M k) (t : I) : height k (cyl b M k (m, t)) = t :=
  congrArg (fun f : C(M k × I, I) => f (m, t)) (if_pos rfl)

theorem height_cyl_of_ne {j k : ℕ} (h : j ≠ k) (p : M j × I) : height k (cyl b M j p) = 1 :=
  congrArg (fun f : C(M j × I, I) => f p) (if_neg h)

/-- The retraction to `B`, which sends the cones to `b`. -/
def retraction : C(Total b M, B) :=
  desc (.id B) (fun _ => .const _ b) (fun _ _ => rfl) fun _ _ _ => rfl

theorem retraction_base (x : B) : retraction (base b M x) = x := rfl

theorem base_injective : Function.Injective (base b M) :=
  Function.LeftInverse.injective retraction_base

variable (b M) in
/-- The part of the first `k` cones. -/
def stageSet (k : ℕ) : Set (Total b M) := {z | ∀ j, k ≤ j → height j z = 1}

theorem isClosed_stageSet (k : ℕ) : IsClosed (stageSet b M k) := by
  simp only [stageSet, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (height j).continuous continuous_const

theorem stageSet_mono {j k : ℕ} (h : j ≤ k) : stageSet b M j ⊆ stageSet b M k :=
  fun _ hz i hi => hz i (h.trans hi)

theorem base_mem_stageSet (k : ℕ) (x : B) : base b M x ∈ stageSet b M k := fun _ _ => rfl

theorem cyl_mem_stageSet {j k : ℕ} (h : j < k) (p : M j × I) : cyl b M j p ∈ stageSet b M k :=
  fun _ hi => height_cyl_of_ne (h.trans_le hi).ne p

theorem iUnion_stageSet : ⋃ k, stageSet b M k = univ := eq_univ_of_forall fun z => by
  obtain ⟨x, rfl⟩ | ⟨k, m, t, -, rfl⟩ := cases z
  exacts [mem_iUnion.2 ⟨0, base_mem_stageSet 0 x⟩,
    mem_iUnion.2 ⟨k + 1, cyl_mem_stageSet k.lt_succ_self _⟩]

/-- A point of the part of the first `k` cones lies in `B` or in one of these cones. -/
theorem cases_of_mem_stageSet {k : ℕ} {z : Total b M} (hz : z ∈ stageSet b M k) :
    (∃ x, z = base b M x) ∨ ∃ j < k, ∃ p, z = cyl b M j p := by
  obtain ⟨x, rfl⟩ | ⟨j, m, t, ht, rfl⟩ := cases z
  · exact .inl ⟨x, rfl⟩
  · refine .inr ⟨j, not_le.1 fun h => ht ?_, _, rfl⟩
    rw [← hz j h, height_cyl]

/-- Two different points have different heights or different images in `B`, or they lie at the same
height in one cone, away from its ends. -/
theorem eq_or_of_ne {z w : Total b M} (h : z ≠ w) : retraction z ≠ retraction w ∨
    (∃ k, height k z ≠ height k w) ∨ ∃ k m m' t, m ≠ m' ∧ t ≠ 0 ∧ t ≠ 1 ∧
      z = cyl b M k (m, t) ∧ w = cyl b M k (m', t) := by
  obtain ⟨x, rfl⟩ | ⟨k, m, t, ht, rfl⟩ := cases z <;>
    obtain ⟨x', rfl⟩ | ⟨k', m', t', ht', rfl⟩ := cases w
  · exact .inl fun e => h (congrArg _ e)
  · exact .inr (.inl ⟨k', fun e => ht' ((height_cyl k' m' t').symm.trans e.symm)⟩)
  · exact .inr (.inl ⟨k, fun e => ht ((height_cyl k m t).symm.trans e)⟩)
  · by_cases hk : k = k'
    · subst hk
      by_cases he : t = t'
      · subst he
        by_cases h0 : t = 0
        · exact absurd (h0 ▸ cyl_zero k m m') h
        · exact .inr (.inr ⟨k, m, m', t, fun e => h (e ▸ rfl), h0, ht, rfl, rfl⟩)
      · exact .inr (.inl ⟨k, fun e => he (by rwa [height_cyl, height_cyl] at e)⟩)
    · exact .inr (.inl ⟨k, fun e => ht (by
        rwa [height_cyl, height_cyl_of_ne (Ne.symm hk)] at e)⟩)

/-- An open set of a cylinder away from its ends is open in the whole space. -/
theorem isOpen_image_cyl (k : ℕ) {U : Set (M k)} (hU : IsOpen U) :
    IsOpen (cyl b M k '' (U ×ˢ {0, 1}ᶜ)) := by
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, isOpen_sigma_iff.2
    fun j => ?_⟩)
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨m, t⟩, ⟨-, ht⟩, h⟩
    exact ht (.inr ((height_cyl k m t).symm.trans (congrArg (height k) h)))
  · by_cases hj : j = k
    · subst hj
      convert hU.prod (Set.toFinite ({0, 1} : Set I)).isClosed.isOpen_compl using 1
      ext p
      refine ⟨?_, fun hp => ⟨p, hp, rfl⟩⟩
      rintro ⟨q, hq, h⟩
      have h' := eq_of_cyl_eq (fun e => hq.2 (.inl e)) (fun e => hq.2 (.inr e)) h
      cases h'
      exact hq
    · convert isOpen_empty
      refine eq_empty_of_forall_notMem ?_
      rintro p ⟨q, hq, h⟩
      exact hj (congrArg Sigma.fst
        (eq_of_cyl_eq (fun e => hq.2 (.inl e)) (fun e => hq.2 (.inr e)) h)).symm

/-- The space is a Hausdorff space if its parts are. -/
instance t2Space [T2Space B] [∀ k, T2Space (M k)] : T2Space (Total b M) := ⟨fun z w h => by
  obtain h | ⟨k, h⟩ | ⟨k, m, m', t, hne, h0, h1, rfl, rfl⟩ := eq_or_of_ne h
  · exact separated_by_continuous retraction.continuous h
  · exact separated_by_continuous (height k).continuous h
  · obtain ⟨U, V, hU, hV, hm, hm', hUV⟩ := t2_separation hne
    have ht : t ∈ ({0, 1}ᶜ : Set I) := fun e => e.elim h0 h1
    refine ⟨_, _, isOpen_image_cyl k hU, isOpen_image_cyl k hV, ⟨_, ⟨hm, ht⟩, rfl⟩,
      ⟨_, ⟨hm', ht⟩, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have h' := eq_of_cyl_eq (fun e => hq.2 (.inl e)) (fun e => hq.2 (.inr e)) e
    cases h'
    exact disjoint_left.1 hUV hp.1 hq.1⟩

end ComplementaryLemmas.ConeSequence

end
