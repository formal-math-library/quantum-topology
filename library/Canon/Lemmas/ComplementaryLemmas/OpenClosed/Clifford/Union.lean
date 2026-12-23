/-
The amplitude of a disjoint union of open-closed surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Amplitude
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Join

/-!
# The amplitude of a disjoint union

The product of the amplitudes of two surfaces is an amplitude of their disjoint union.

## Main definitions and results

* `ComplementaryLemmas.Clifford.IsPart`: a surface that is a part of another one.
* `ComplementaryLemmas.Clifford.IsAmplitude.join`: the amplitude.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

variable {L : Type*} {m₁ n₁ m₂ n₂ : ℕ}

/-- The open strings of two lists of sectors, one after the other. -/
def joinOpen (a₁ : Fin m₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L)) :
    Open a₁ ⊕ Open a₂ ≃ Open fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i) :=
  (Equiv.subtypeSum (p := fun s => (Sum.elim a₁ a₂ s).isSome)).symm.trans
    (finSumFinEquiv.subtypeEquiv fun s => by simp only [Equiv.symm_apply_apply])

theorem joinOpen_inl (a₁ : Fin m₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L)) (i : Open a₁) :
    (joinOpen a₁ a₂ (.inl i)).1 = Fin.castAdd m₂ i.1 := rfl

theorem joinOpen_inr (a₁ : Fin m₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L)) (i : Open a₂) :
    (joinOpen a₁ a₂ (.inr i)).1 = Fin.natAdd m₁ i.1 := rfl

theorem isJoin_joinOpen (a₁ : Fin m₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L)) :
    IsJoin (joinOpen a₁ a₂) where
  inl_lt i k := by
    rw [← Subtype.coe_lt_coe, joinOpen_inl, joinOpen_inl]
    exact Iff.rfl
  inr_lt i k := by
    rw [← Subtype.coe_lt_coe, joinOpen_inr, joinOpen_inr]
    exact Fin.natAdd_lt_natAdd_iff m₁
  lt i k := by
    rw [← Subtype.coe_lt_coe, joinOpen_inl, joinOpen_inr]
    exact i.1.2.trans_le (Nat.le_add_right m₁ k.1)

variable {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} {a₁ : Fin m₁ → Option (L × L)}
  {b₁ : Fin n₁ → Option (L × L)} {a₂ : Fin m₂ → Option (L × L)} {b₂ : Fin n₂ → Option (L × L)}
  {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
  {out₂ : Fin n₂ → Fin S₂.n} {inc : Fin (m₁ + m₂) → Fin S.n} {out : Fin (n₁ + n₂) → Fin S.n}

/-- The surface `S'` is a part of the surface `S`, and some of the strings of `S` are those of `S'`.
-/
structure IsPart {S' S : OpenClosedBorderedSurface.{0} L} {m n m' n' : ℕ}
    {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)} {a' : Fin m' → Option (L × L)}
    {b' : Fin n' → Option (L × L)} (inc' : Fin m' → Fin S'.n) (out' : Fin n' → Fin S'.n)
    (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n) (f : Open a' → Open a) (g : Open b' → Open b)
    (j : S'.W → S.W) : Prop where
  continuous : Continuous j
  injective : Injective j
  piece_in : ∀ i, S.piece (inc (f i).1) = (S'.piece (inc' i.1)).map j
  piece_out : ∀ i, S.piece (out (g i).1) = (S'.piece (out' i.1)).map j
  exists_string : ∀ q, S'.label q = none → ∃ k, S.label k = none ∧
    (S.piece k).carrier = j '' (S'.piece q).carrier
  exists_label : ∀ q, S'.label q ≠ none → ∃ k, S.label k ≠ none ∧
    (S.piece k).carrier = j '' (S'.piece q).carrier

namespace IsPart

variable {S' S : OpenClosedBorderedSurface.{0} L} {m n m' n' : ℕ}
    {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)} {a' : Fin m' → Option (L × L)}
    {b' : Fin n' → Option (L × L)} {inc' : Fin m' → Fin S'.n} {out' : Fin n' → Fin S'.n}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} {f : Open a' → Open a} {g : Open b' → Open b}
    {j : S'.W → S.W} (H : IsPart inc' out' inc out f g j)

include H

theorem leaveEnd_eq (s : Open a' ⊕ Open b') :
    leaveEnd S inc out (Sum.map f g s) = j '' leaveEnd S' inc' out' s := by
  rcases s with i | i
  · exact (congrArg lastEnd (H.piece_in i)).trans (lastEnd_map _ _)
  · exact (congrArg firstEnd (H.piece_out i)).trans (firstEnd_map _ _)

theorem enterEnd_eq (s : Open a' ⊕ Open b') :
    enterEnd S inc out (Sum.map f g s) = j '' enterEnd S' inc' out' s := by
  rcases s with i | i
  · exact (congrArg firstEnd (H.piece_in i)).trans (firstEnd_map _ _)
  · exact (congrArg lastEnd (H.piece_out i)).trans (lastEnd_map _ _)

/-- The run of the boundary of a part. -/
theorem runs {s t : Open a' ⊕ Open b'} (h : Runs S' inc' out' s t) :
    Runs S inc out (Sum.map f g s) (Sum.map f g t) := by
  obtain ⟨q, hq, h1, h2⟩ := h
  obtain ⟨k, hk, hkq⟩ := H.exists_label q hq
  refine ⟨k, hk, ?_, ?_⟩
  · rw [H.leaveEnd_eq, hkq]
    exact (h1.image j).mono (image_inter_subset _ _ _)
  · rw [H.enterEnd_eq, hkq]
    exact (h2.image j).mono (image_inter_subset _ _ _)

/-- A boundary-sector curve of a part that is a circle. -/
theorem hasLoop (h : HasLoop S') : HasLoop S := by
  obtain ⟨q, hq, he⟩ := h
  obtain ⟨k, hk, hkq⟩ := H.exists_label q hq
  refine ⟨k, hk, by_contra fun hne => ?_⟩
  obtain ⟨g, hg, hgi, hgr⟩ := exists_circle_of_ends S' he
  obtain ⟨γ, hγ, hγr⟩ := exists_segment_of_ends S hne
  refine not_range_subset hγ (H.continuous.comp hg) (H.injective.comp hgi) ?_
  rw [range_comp, hgr, hγr, hkq]

/-- A boundary-sector curve that is a circle and meets a part. -/
theorem hasLoop_of_mem {k : Fin S.n} (hk : S.label k ≠ none) (he : (S.piece k).ends = ∅) {x : S'.W}
    (hx : j x ∈ (S.piece k).carrier) : HasLoop S' := by
  obtain ⟨q, hq⟩ := mem_iUnion.1 (S'.boundary_subset
    (mem_boundary_of_apply H.continuous H.injective (carrier_subset_boundary S k hx)))
  have hq' : S'.label q ≠ none := fun h => by
    obtain ⟨k', hk', hkq⟩ := H.exists_string q h
    have h1 := (S.meet k k' (fun e => hk (e ▸ hk')) (j x) ⟨hx, hkq ▸ mem_image_of_mem j hq⟩).1
    rw [he] at h1
    exact h1
  obtain ⟨k', hk', hkq⟩ := H.exists_label q hq'
  obtain rfl : k' = k := eq_of_label hk' hk (hkq ▸ mem_image_of_mem j hq) hx
  refine ⟨q, hq', by_contra fun hne => ?_⟩
  obtain ⟨g, hg, hgi, hgr⟩ := exists_circle_of_ends S he
  obtain ⟨γ, hγ, hγr⟩ := exists_segment_of_ends S' hne
  refine not_range_subset ((H.continuous.isClosedEmbedding H.injective).isEmbedding.comp hγ)
    hg hgi ?_
  rw [range_comp, hγr, hgr, hkq]

end IsPart

/-- Surfaces that are the same up to a diffeomorphism have the same amplitudes. -/
theorem isAmplitude_iff_of_isEquivalent {S S' : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)} {inc : Fin m → Fin S.n}
    {out : Fin n → Fin S.n} {inc' : Fin m → Fin S'.n} {out' : Fin n → Fin S'.n}
    (h : IsEnumeration S a b inc out) (h' : IsEnumeration S' a b inc' out')
    (he : IsEquivalent S S' inc out inc' out') (K : Kernel (Open a) (Open b)) :
    IsAmplitude S inc out K ↔ IsAmplitude S' inc' out' K := by
  obtain ⟨f, -, σ, hσ, hi, ho⟩ := he
  have H : IsPart inc out inc' out' (id : Open a → Open a) (id : Open b → Open b) f :=
    { continuous := f.continuous
      injective := f.injective
      piece_in := fun i => by rw [id, ← hi, (hσ _).1]
      piece_out := fun i => by rw [id, ← ho, (hσ _).1]
      exists_string := fun q hq => ⟨σ q, by rw [← (hσ q).2, hq], by rw [← (hσ q).1, carrier_map']⟩
      exists_label := fun q hq => ⟨σ q, by rwa [← (hσ q).2], by rw [← (hσ q).1, carrier_map']⟩ }
  obtain ⟨π, hπ, -⟩ := exists_run h
  obtain ⟨π', hπ', -⟩ := exists_run h'
  have hloop : HasLoop S ↔ HasLoop S' := by
    refine ⟨H.hasLoop, ?_⟩
    rintro ⟨k, hk, hke⟩
    obtain ⟨z, hz⟩ := (isConnected_carrier S' k).nonempty
    obtain ⟨x, rfl⟩ := f.surjective z
    exact H.hasLoop_of_mem hk hke hz
  have hruns : ∀ s t, Runs S inc out s t ↔ Runs S' inc' out' s t := fun s t => by
    have h1 := H.runs ((hπ s _).2 rfl)
    rw [Sum.map_id_id, id, id] at h1
    rw [hπ, hπ', (hπ' s _).1 h1]
  exact ⟨fun hK => ⟨fun s t h1 => hK.leave_eq s t ((hruns s t).2 h1),
      fun h1 => hK.eq_zero (hloop.2 h1), fun h1 => hK.norm_eq fun h2 => h1 (hloop.1 h2)⟩,
    fun hK => ⟨fun s t h1 => hK.leave_eq s t ((hruns s t).1 h1),
      fun h1 => hK.eq_zero (hloop.1 h1), fun h1 => hK.norm_eq fun h2 => h1 (hloop.2 h2)⟩⟩

theorem exists_of_first_or_second {I I₁ I₂ J J₁ J₂ : Type*} (e : I₁ ⊕ I₂ ≃ I) (f : J₁ ⊕ J₂ ≃ J)
    (s : I ⊕ J) : (∃ s₁, ofFirst e f s₁ = s) ∨ ∃ s₂, ofSecond e f s₂ = s := by
  rcases s with i | j
  · obtain ⟨i | i, rfl⟩ := e.surjective i
    · exact Or.inl ⟨.inl i, rfl⟩
    · exact Or.inr ⟨.inl i, rfl⟩
  · obtain ⟨j | j, rfl⟩ := f.surjective j
    · exact Or.inl ⟨.inr j, rfl⟩
    · exact Or.inr ⟨.inr j, rfl⟩

/-- **The amplitude of a disjoint union.** -/
theorem IsAmplitude.join {j₁ : S₁.W → S.W} {j₂ : S₂.W → S.W}
    (H₁ : IsPart inc₁ out₁ inc out (fun i => joinOpen a₁ a₂ (.inl i))
      (fun i => joinOpen b₁ b₂ (.inl i)) j₁)
    (H₂ : IsPart inc₂ out₂ inc out (fun i => joinOpen a₁ a₂ (.inr i))
      (fun i => joinOpen b₁ b₂ (.inr i)) j₂)
    (hu : range j₁ ∪ range j₂ = univ) (h₁ : IsEnumeration S₁ a₁ b₁ inc₁ out₁)
    (h₂ : IsEnumeration S₂ a₂ b₂ inc₂ out₂)
    (h : IsEnumeration S (fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i))
      (fun i => Sum.elim b₁ b₂ (finSumFinEquiv.symm i)) inc out)
    {K₁ : Kernel (Open a₁) (Open b₁)} {K₂ : Kernel (Open a₂) (Open b₂)}
    (hK₁ : IsAmplitude S₁ inc₁ out₁ K₁) (hK₂ : IsAmplitude S₂ inc₂ out₂ K₂) {δ : ZMod 2}
    (hδ : ∀ x y, K₂ (x, y) ≠ 0 → ∑ i, x i + ∑ j, y j = δ) :
    IsAmplitude S inc out (Clifford.join (joinOpen a₁ a₂) (joinOpen b₁ b₂) δ K₁ K₂) := by
  obtain ⟨π₁, hπ₁, -⟩ := exists_run h₁
  obtain ⟨π₂, hπ₂, -⟩ := exists_run h₂
  obtain ⟨π, hπ, -⟩ := exists_run h
  have he := isJoin_joinOpen a₁ a₂
  have hf := isJoin_joinOpen b₁ b₂
  refine ⟨fun s t hst => ?_, fun hS => ?_, fun hS => ?_⟩
  · rcases exists_of_first_or_second (joinOpen a₁ a₂) (joinOpen b₁ b₂) s with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have h3 := (hπ _ _).1 (H₁.runs ((hπ₁ s _).2 rfl))
      have h4 : t = ofFirst (joinOpen a₁ a₂) (joinOpen b₁ b₂) (π₁ s) :=
        ((hπ _ _).1 hst).symm.trans h3
      rw [h4, (act_join_first he hf hδ s).1, (act_join_first he hf hδ (π₁ s)).2,
        hK₁.leave_eq s _ ((hπ₁ s _).2 rfl)]
    · have h3 := (hπ _ _).1 (H₂.runs ((hπ₂ s _).2 rfl))
      have h4 : t = ofSecond (joinOpen a₁ a₂) (joinOpen b₁ b₂) (π₂ s) :=
        ((hπ _ _).1 hst).symm.trans h3
      rw [h4, (act_join_second he hf s).1, (act_join_second he hf (π₂ s)).2,
        hK₂.leave_eq s _ ((hπ₂ s _).2 rfl)]
  · obtain ⟨k, hk, hke⟩ := hS
    obtain ⟨z, hz⟩ := (isConnected_carrier S k).nonempty
    rcases hu.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hK₁.eq_zero (H₁.hasLoop_of_mem hk hke hz)]
      exact funext fun z => by simp [Clifford.join]
    · rw [hK₂.eq_zero (H₂.hasLoop_of_mem hk hke hz)]
      exact funext fun z => by simp [Clifford.join]
  · rw [norm_join, hK₁.norm_eq fun h3 => hS (H₁.hasLoop h3),
      hK₂.norm_eq fun h3 => hS (H₂.hasLoop h3), ← pow_add, ← Fintype.card_sum,
      Fintype.card_congr (joinOpen a₁ a₂)]

end ComplementaryLemmas.Clifford
