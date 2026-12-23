/-
Prescribed signature weights, and 2-morphisms of weight zero over every class of bordisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.TwoHomExists
import Canon.Lemmas.BordismPresentation.Signature.WeightShift

/-!
# Prescribed weights

The weights of a representative of a 2-morphism can be any additive integer function of the open
and closed parts of its closed-up 3-manifold: there are finitely many components, and the weight
of each moves by steps of one.  In particular every class of bordisms between the surfaces of two
1-morphisms underlies a 2-morphism of signature weight zero.

## Main results

* `BordismB.CSig.TwoHom.exists_weight_eq`: prescribed weights.
* `BordismB.CSig.exists_hasZeroSignature`: weight zero over every class.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.CSig

variable {A B : Obj} {f g : Hom A B}

open Classical in
/-- **Prescribed weights**: for an additive integer function of the open and closed parts of the
closed-up 3-manifold there is a componentwise bounding 4-manifold with these signatures. -/
theorem TwoHom.exists_weight_eq (x : TwoHom f g) (t : Clopens x.closed.carrier → ℤ)
    (ht : ∀ D D' : Clopens x.closed.carrier, Disjoint (D : Set x.closed.carrier) D' →
      t (D ⊔ D') = t D + t D') :
    ∃ W h, ∀ D, ({ x with bounding := W, componentwise := h } : TwoHom f g).weight D = t D := by
  have : LocallyConnectedSpace x.closed.carrier := by
    have hI := ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).isClosedEmbedding.isEmbedding.toHomeomorph
    have := ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).convex_range.locallyPathConnectedSpace
    have := hI.locallyConnectedSpace
    exact ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  let comp (c : ConnectedComponents x.closed.carrier) : Clopens x.closed.carrier :=
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isClopen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have : Fintype (ConnectedComponents x.closed.carrier) := Fintype.ofFinite _
  -- additive functions are determined on the components
  have ext : ∀ u : Clopens x.closed.carrier → ℤ,
      (∀ D D' : Clopens x.closed.carrier, Disjoint (D : Set x.closed.carrier) D' →
        u (D ⊔ D') = u D + u D') → (∀ c, u (comp c) = 0) → ∀ D, u D = 0 := by
    intro u hu h0 D
    have hbot : u ⊥ = 0 := by
      have h := hu ⊥ ⊥ (by simp)
      rw [bot_sup_eq] at h
      linarith
    have key : ∀ s : Finset (ConnectedComponents x.closed.carrier), u (s.sup comp) = 0 :=
        fun s => by
      induction s using Finset.induction with
      | empty => exact hbot
      | insert c s hc ih =>
        rw [Finset.sup_insert, hu _ _ ?_, ih, h0 c, add_zero]
        rw [Clopens.coe_finset_sup, disjoint_iUnion₂_right]
        exact fun d hd => disjoint_left.2 fun q hq hq' => hc ((hq.symm.trans hq' : c = d) ▸ hd)
    have hD : D =
        (Finset.univ.filter fun c => (comp c : Set x.closed.carrier) ⊆ D).sup comp := by
      refine SetLike.coe_injective ?_
      rw [Clopens.coe_finset_sup]
      refine Subset.antisymm (fun q hq => mem_iUnion₂.2 ⟨ConnectedComponents.mk q,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r hr => ?_⟩, rfl⟩)
        (iUnion₂_subset fun c hc => (Finset.mem_filter.1 hc).2)
      exact D.isClopen.connectedComponent_subset hq
        (connectedComponent_eq_iff_mem.1 (ConnectedComponents.coe_eq_coe.1 hr))
    rw [hD]
    exact key _
  suffices H : ∀ (n : ℕ) W h,
      (∑ c, (({ x with bounding := W, componentwise := h } : TwoHom f g).weight (comp c) -
        t (comp c)).natAbs) = n →
      ∃ W h, ∀ D, ({ x with bounding := W, componentwise := h } : TwoHom f g).weight D = t D from
    H _ x.bounding x.componentwise rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W h hn
    set y : TwoHom f g := { x with bounding := W, componentwise := h }
    by_cases h0 : ∀ c, y.weight (comp c) - t (comp c) = 0
    · exact ⟨W, h, fun D => sub_eq_zero.1 <| ext (fun D => y.weight D - t D)
        (fun D D' hd => by linarith [y.weight_sup hd, ht D D' hd]) h0 D⟩
    push Not at h0
    obtain ⟨c, hc⟩ := h0
    obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨e, he, hlt⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        (y.weight (comp c) + e - t (comp c)).natAbs < (y.weight (comp c) - t (comp c)).natAbs := by
      rcases lt_or_gt_of_ne hc with h | h
      · exact ⟨1, Or.inl rfl, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega⟩
    obtain ⟨W', hW', h'⟩ := y.exists_weight_shift p he
    have h'' : ∀ D, ({ x with bounding := W', componentwise := hW' } : TwoHom f g).weight D =
        y.weight D + if p ∈ D then e else 0 := h'
    refine ih _ ?_ W' hW' rfl
    rw [← hn]
    refine Finset.sum_lt_sum (fun d _ => ?_) ⟨c, Finset.mem_univ c, ?_⟩
    · rw [h'' (comp d)]
      by_cases hd : d = c
      · subst hd
        rw [if_pos (show p ∈ comp d from hp)]
        exact hlt.le
      · rw [if_neg (show p ∉ comp d from fun h => hd (h.symm.trans hp)), add_zero]
    · rw [h'' (comp c), if_pos (show p ∈ comp c from hp)]
      exact hlt

/-- **A 2-morphism of weight zero over every class of bordisms.** -/
theorem exists_hasZeroSignature (f g : Hom A B) (K : TwoBordism.Class f.bordism g.bordism) :
    ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature := by
  obtain ⟨X, rfl⟩ : ∃ X, TwoBordism.Class.mk X = K := by
    induction K using Quotient.inductionOn with
    | h X => exact ⟨X, rfl⟩
  obtain ⟨x, rfl⟩ := exists_twoHom X
  obtain ⟨W, h, hw⟩ := x.exists_weight_eq 0 fun _ _ _ => rfl
  exact ⟨TwoClass.mk { x with bounding := W, componentwise := h }, rfl, _, rfl,
    (TwoHom.hasZeroSignature_iff_weight _).2 hw⟩

end BordismB.CSig

end
