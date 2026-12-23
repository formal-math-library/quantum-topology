import Canon.Bridge.Proofs.KhovanovRozansky.CommonDisc
import Canon.Bridge.Proofs.KhovanovRozansky.InsideClass
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingClass

/-!
# One matching for two discs of a Reidemeister move

Two discs of a Reidemeister move that adds crossings may lie at different places of the first
diagram.  The maps of link homology that morphisms inside the one or the other induce are, up to
nonzero factors, induced by morphisms inside a third: there the first diagram has at most two
strands and some circles with one mark.

## Main definitions

* `KhovanovRozansky.DiscMatching.IsCreation`: the matching of a move that adds crossings.

## Main results

* `KhovanovRozansky.DiscMatching.IsCreation.exists_common`: the third matching.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum

namespace KhovanovRozansky.DiscMatching

open Canon.LinkHomology.KhovanovRozansky (GradedMap DiagramMatching resolutionParity)
open Canon.Bridge.KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {p : ZMod 2}
  {R : Fin X.1.numCrossings → Fin Y.1.numCrossings → Prop}
  {C : Fin X.1.loops → Fin Y.1.loops → Prop}

/-- What a morphism inside the disc of the first matching induces is, up to a factor, induced by one
inside the disc of the second. -/
def Transfers (n : ℕ) (p : ZMod 2) (L M : DiscMatching X Y) : Prop :=
  ∀ {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)},
    L.IsInsideMap n p 0 0 g → L.Induces n p 0 0 g f →
    ∃ (h : M.marking.Chain n →ₗ[ℚ] M.marking'.Chain n) (u : ℚˣ), M.IsInsideMap n p 0 0 h ∧
      M.Induces n p 0 0 h (u • f)

/-- Matchings of translated diagrams transfer maps as their translations do. -/
private theorem transfers_discMatching {m μ : LinkMarking X} {m' μ' : LinkMarking Y}
    {σ σ' : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {τ' : (toLinkMarking X.2 μ).InternalMark ≃. (toLinkMarking Y.2 μ').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
    {α' : Fin (toLinkMarking X.2 μ).arcs.length ≃. Fin (toLinkMarking Y.2 μ').arcs.length}
    {h₁ h₂ h₃ h₄ h₅ k₁ k₂ k₃ k₄ k₅}
    (hp : resolutionParity (X.1.toLinkDiagram X.2) + p = resolutionParity (Y.1.toLinkDiagram Y.2))
    (h : DiagramMatching.Transfers (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2) n p
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
      ⟨toLinkMarking X.2 μ, toLinkMarking Y.2 μ', k₁, k₂, σ', τ', α', k₃, k₄, k₅⟩) :
    Transfers n p (discMatching m m' σ τ α) (discMatching μ μ' σ' τ' α') := by
  intro g f hg hf
  have hF := isChainMap_transferBack (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hg
  obtain ⟨ψ, hψ⟩ := hF.exists_induces hp
  obtain ⟨f₁, hf₁, e₁⟩ := exists_induces_transferMap hF hp hψ
  erw [transferMap_transferBack] at hf₁
  obtain rfl : f = f₁.1 := DiscMatching.Induces.eq h₁ hf hf₁
  obtain ⟨G, hG, hGψ⟩ := h hF hψ
  obtain ⟨f₂, hf₂, e₂⟩ := exists_induces_transferMap hG hp hGψ
  obtain ⟨u, hu⟩ := exists_unit_of_mk_eq (e₁.trans e₂.symm)
  exact ⟨_, u, isInsideMap_transferMap hG, hu ▸ hf₂⟩

/-- All crossings of the first diagram are outside, where they correspond by `R` and the circles by
`C`; inside are at most two of its arcs, and no arc of the second diagram. -/
structure IsCreation (L : DiscMatching X Y) (R : Fin X.1.numCrossings → Fin Y.1.numCrossings → Prop)
    (C : Fin X.1.loops → Fin Y.1.loops → Prop) : Prop where
  loopMarks_pos : ∀ l, 0 < L.marking.loopMarks l
  loopMarks_pos' : ∀ l, 0 < L.marking'.loopMarks l
  matched : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')
  crossing_ne_none : ∀ c, L.positions (.inl c) ≠ none
  crossing : ∀ c c', Sum.inl c' ∈ L.positions (.inl c) → R c c'
  mark_ne_none : ∀ x, L.marks x ≠ none
  arc_ne_none : ∀ a, L.positions.symm (.inr (.inl a)) ≠ none
  eq_or_eq : ∀ r s t, L.positions r = none → L.positions s = none → L.positions t = none →
    r = s ∨ r = t ∨ s = t
  circle : ∀ x x' i k, x' ∈ L.marks x → L.marking.markLocation x = .inr i →
    L.marking'.markLocation x' = .inr k → C i k

/-- Maps on a matching transfer to a tight filled one, which has at most as many strands inside. -/
private theorem exists_isTight {L : DiscMatching X Y} (hL : L.IsCreation R C)
    (hp : resolutionParity (X.1.toLinkDiagram X.2) + p =
      resolutionParity (Y.1.toLinkDiagram Y.2)) :
    ∃ (κ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings)
      (W : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)),
      (∀ c, κ c ≠ none) ∧ (∀ c, ∀ c' ∈ κ c, R c c') ∧ W.IsTight ∧ W.IsFilled κ C ∧
      (∀ r s t : {j : Fin W.marking.arcs.length // W.arcs j = none ∧
        (W.marking.arcs.get j).1 ≠ (W.marking.arcs.get j).2}, r = s ∨ r = t ∨ s = t) ∧
      ∀ {μ μ' k₁ k₂} {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings} {τ α k₃ k₄ k₅},
        W = ⟨toLinkMarking X.2 μ, toLinkMarking Y.2 μ', k₁, k₂, σ, τ, α, k₃, k₄, k₅⟩ →
        Transfers n p L (discMatching μ μ' σ τ α) ∧
          Transfers n p L.symm (discMatching μ μ' σ τ α).symm := by
  obtain ⟨hm, hm', hout, hcross, hR, -, harc, h2, hC⟩ := hL
  obtain ⟨m, m', σ, τ, α, h₁, h₂, h₃, h₄, h₅, rfl⟩ := exists_eq_discMatching L hm hm' hout
  let L₀ : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  replace hcross : ∀ c, σ c ≠ none := fun c h =>
    hcross c (positionMatching_crossing_eq_none.2 h)
  have harc₀ : ∀ j', L₀.arcs.symm j' ≠ none := fun j' hj => harc ((arcEquiv m').symm j')
    (symm_positionMatching_arc_eq_none.2 (by rwa [Equiv.apply_symm_apply]))
  obtain ⟨W, ht, hW, hF, hF'⟩ := DiagramMatching.exists_isTight_isFilled (n := n) (C := C) harc₀
    (fun u u' i k hu hi hk => hC (internalMarkEquiv X.2 m u) (internalMarkEquiv Y.2 m' u') i k
      (mem_markMatching.2 (by rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]))
      ((markLocation_internalMarkEquiv m u).trans (congrArg _ hi))
      ((markLocation_internalMarkEquiv m' u').trans (congrArg _ hk))) hp
  refine ⟨σ, W, hcross, fun c c' h => hR c c' (mem_positionMatching_crossing.2 ⟨c', h, rfl⟩), ht,
    hW, fun r s t => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := ht.exists_injection hW hcross (M := L₀) rfl harc₀
    have hin : ∀ i : {i // L₀.arcs i = none}, positionMatching m m' σ α
        (.inr (.inl ((arcEquiv m).symm i.1))) = none := fun i =>
      positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact i.2)
    have hinj : ∀ {r s}, (Sum.inr (Sum.inl ((arcEquiv m).symm (φ r).1)) : m.Position) =
        Sum.inr (Sum.inl ((arcEquiv m).symm (φ s).1)) → r = s := fun h =>
      hφ (Subtype.ext ((arcEquiv m).symm.injective (Sum.inl_injective (Sum.inr_injective h))))
    exact (h2 _ _ _ (hin (φ r)) (hin (φ s)) (hin (φ t))).imp hinj (Or.imp hinj hinj)
  · rintro μ μ' k₁ k₂ σ₁ τ₁ α₁ k₃ k₄ k₅ rfl
    refine ⟨transfers_discMatching hp hF, ?_⟩
    rw [symm_discMatching, symm_discMatching]
    refine transfers_discMatching (X := Y) (Y := X) ?_ hF'
    rw [← hp, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **One matching for two discs**: the maps on two matchings transfer to one matching that has
inside, on the first diagram, at most two strands between boundary marks and circles with one
mark. -/
theorem IsCreation.exists_common {L L' : DiscMatching X Y} (hL : L.IsCreation R C)
    (hL' : L'.IsCreation R C) (hR : ∀ c d d', R c d → R c d' → d = d')
    (hC : ∀ i j k, C i k → C j k → i = j)
    (hp : resolutionParity (X.1.toLinkDiagram X.2) + p =
      resolutionParity (Y.1.toLinkDiagram Y.2)) :
    ∃ M : DiscMatching X Y,
      (∀ l, 0 < M.marking.loopMarks l) ∧ (∀ l, 0 < M.marking'.loopMarks l) ∧
      (∀ r r', r' ∈ M.positions r → M.marking.kind r = M.marking'.kind r' ∧
        List.Forall₂ (fun x x' => x' ∈ M.marks x) (M.marking.ends r) (M.marking'.ends r')) ∧
      M.HasDistinctBoundary ∧ (∀ c, M.positions (.inl c) ≠ none) ∧
      (∀ a x y, M.positions (.inr (.inl a)) = none → M.marking.linkArcs.get a = (x, y) →
        x = y ∧ M.marks x = none ∨ x ≠ y ∧ M.marks x ≠ none ∧ M.marks y ≠ none) ∧
      (∀ x, M.marks x = none →
        ∃ a, M.positions (.inr (.inl a)) = none ∧ M.marking.linkArcs.get a = (x, x)) ∧
      (∀ a b c, (∀ d ∈ [a, b, c], M.positions (.inr (.inl d)) = none ∧
        (M.marking.linkArcs.get d).1 ≠ (M.marking.linkArcs.get d).2) → a = b ∨ a = c ∨ b = c) ∧
      (Transfers n p L M ∧ Transfers n p L.symm M.symm) ∧
      Transfers n p L' M ∧ Transfers n p L'.symm M.symm := by
  obtain ⟨κ, W, hcross, hκ, ht, hW, h2, hF⟩ := exists_isTight (n := n) hL hp
  obtain ⟨κ', W', hcross', hκ', ht', hW', -, hF'⟩ := exists_isTight (n := n) hL' hp
  obtain rfl : κ = κ' := PEquiv.ext fun c => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hcross c)
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 (hcross' c)
    rw [hd, hd', hR c d d' (hκ c d hd) (hκ' c d' hd')]
  obtain rfl := ht.eq_of_isFilled hcross hC hW ht' hW'
  obtain ⟨μ, μ', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ := W
  obtain ⟨m, rfl⟩ : ∃ m : LinkMarking X, toLinkMarking X.2 m = μ :=
    ⟨_, toLinkMarking_ofLinkMarking X.2 μ⟩
  obtain ⟨m', rfl⟩ : ∃ m' : LinkMarking Y, toLinkMarking Y.2 m' = μ' :=
    ⟨_, toLinkMarking_ofLinkMarking Y.2 μ'⟩
  have hget : ∀ a x y, m.linkArcs.get a = (x, y) → (toLinkMarking X.2 m).arcs.get (arcEquiv m a) =
      (MvPolynomial.X ((internalMarkEquiv X.2 m).symm y),
        MvPolynomial.X ((internalMarkEquiv X.2 m).symm x)) := fun a x y e => by
    rw [get_arcEquiv, e]
    rfl
  have hnone : ∀ {x}, markMatching m m' τ x = none ↔
      τ ((internalMarkEquiv X.2 m).symm x) = none := markMatching_eq_none
  have harc : ∀ {a}, positionMatching m m' σ α (.inr (.inl a)) = none ↔
      α (arcEquiv m a) = none := positionMatching_arc_eq_none
  refine ⟨discMatching m m' σ τ α, h₁, h₂, fun r r' hr => ?_,
    hasDistinctBoundary_discMatching (ht.hasDistinctBoundary hW), fun c hc => ?_,
    fun a x y ha e => ?_, fun x hx => ?_, fun a b c h => ?_, hF rfl, hF' rfl⟩
  · have h := forall_mem_positionMatching (s := ⟨.isotopy, fun _ _ => True, fun _ _ => True,
      fun _ _ => True, fun _ _ => True⟩) h₃ h₄ h₅ (fun _ _ _ _ => trivial) r r' hr
    exact ⟨h.1, h.2.1⟩
  · exact hcross c (hW.crossings_eq ▸ positionMatching_crossing_eq_none.1 hc)
  · rcases ht.loop_or_strand hW (harc.1 ha) (hget a x y e) with ⟨exy, hx⟩ | ⟨exy, hx, hy⟩
    · exact .inl ⟨(internalMarkEquiv X.2 m).symm.injective exy, hnone.2 hx⟩
    · exact .inr ⟨fun h => exy (congrArg _ h), mt hnone.1 hx, mt hnone.1 hy⟩
  · obtain ⟨j, hj, e⟩ := ht.exists_loop hW hcross (hnone.1 hx)
    have hx' := (internalMarkEquiv X.2 m).apply_symm_apply x
    exact ⟨(arcEquiv m).symm j, harc.2 (by rwa [Equiv.apply_symm_apply]),
      (get_arcEquiv_symm e).trans (congrArg₂ Prod.mk hx' hx')⟩
  · have hin : ∀ d ∈ [a, b, c], α (arcEquiv m d) = none ∧
        ((toLinkMarking X.2 m).arcs.get (arcEquiv m d)).1 ≠
          ((toLinkMarking X.2 m).arcs.get (arcEquiv m d)).2 := fun d hd => by
      refine ⟨harc.1 (h d hd).1, fun e => (h d hd).2 ?_⟩
      rw [hget d _ _ rfl] at e
      exact ((internalMarkEquiv X.2 m).symm.injective (MvPolynomial.X_injective e)).symm
    have hinj : ∀ {d d'} {hd hd'},
        (⟨arcEquiv m d, hd⟩ : {j : Fin (toLinkMarking X.2 m).arcs.length // α j = none ∧
          ((toLinkMarking X.2 m).arcs.get j).1 ≠ ((toLinkMarking X.2 m).arcs.get j).2}) =
        ⟨arcEquiv m d', hd'⟩ → d = d' := fun e =>
      (arcEquiv m).injective (congrArg Subtype.val e)
    exact (h2 ⟨_, hin a (by simp)⟩ ⟨_, hin b (by simp)⟩ ⟨_, hin c (by simp)⟩).imp hinj
      (Or.imp hinj hinj)

end KhovanovRozansky.DiscMatching
