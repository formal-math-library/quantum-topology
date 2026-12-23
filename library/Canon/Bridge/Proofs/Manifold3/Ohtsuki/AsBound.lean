import Canon.Bridge.Proofs.Manifold3.Ohtsuki.MarkedSum
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.SpatialBrackets
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.FiltrationZero

/-!
# The filtration by algebraically split links in the Y-graph filtration

A closed braid for a link in space with marked components keeps, with some marks deleted, the
strands of the sublink, so it is a marked presentation of the surgery classes of the sublinks when
the marks are framed `±1` and link nothing. The bound of marked presentations then puts the
alternating sum over the sets of marks in step `k` of the Y-graph filtration for `3 k < 2 d + 3`;
every bracket of an algebraically split link is such a sum.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.keepClass_eq_single`
* `Canon.algebraicallySplitFiltration_le_yGraphFiltration`
-/

noncomputable section

open Function Set

namespace Canon.BraidGroup

open BraidWord

variable {n d : ℕ}

/-- Surgery on the components of the kept strands presents the class of the kept strands. -/
theorem IsLabelledClosure.keepClass_eq_single {β : BraidGroup n} {L : SpatialFramedLink}
    {f : Fin n → Fin L.numComponents} (hc : IsLabelledClosure β L f) {φ : Fin n → ℤ}
    {s : Fin n → Bool} (G : SpatialFramedLink) {ι : Fin G.numComponents → Fin L.numComponents}
    (hι : Injective ι) (hcur : ∀ i, L.curve (ι i) = G.curve i)
    (hs : ∀ p, s p = true ↔ f p ∈ range ι)
    (hφ : ∀ i p, ι i = f p → G.framingNumber i = φ p) (N : OrientedHomologySphere)
    (hN : G.IsSurgeryPresentation N.orientation) :
    keepClass β φ s = Finsupp.single N.toClass 1 := by
  let F : SpatialFramedLink :=
    ⟨G.toLink, fun i => L.framing (ι i), fun i => hcur i ▸ L.isFraming (ι i)⟩
  obtain ⟨w, hw, cV, hcV, hlab⟩ := hc.exists_deletion F hι hcur (fun _ => rfl) (keptSizes s)
    (fun p => by unfold keptSizes; cases s p <;> simp)
    (fun p => by rw [← hs p]; unfold keptSizes; cases s p <;> simp)
  have hword : ofWord (w.blockCable (keptSizes s)) = keepBraid (keptCount s) β s := by
    rw [← hw, keepBraid_ofWord w s le_rfl]
    exact ofWord_toWord fun _ => add_two_le_of_mem_blockLetters
  rw [hword] at hcV
  refine IsClosureClass.closureClass_eq
    ⟨G.toLink, F.framing, F.isFraming, G.framing, G.isFraming, cV, N, hcV, fun a => ?_, hN, rfl⟩
  obtain ⟨p, hp, rfl⟩ := exists_keptPlace_eq (s := keptSizes s)
    (fun q => by unfold keptSizes; cases s q <;> simp) rfl a
  exact (hφ _ p (hlab p hp)).trans
    (keepValues_apply φ (p := p) (by cases h : s p <;> simp [keptSizes, h] at hp ⊢) _ rfl).symm

/-- A closed braid with marked components, framed `±1` and linking nothing, is a marked
presentation of the classes of the surgeries on its sublinks. -/
theorem IsLabelledClosure.exists_isMarkedPresentation {β : BraidGroup n} {G : SpatialFramedLink}
    {f : Fin n → Fin G.numComponents} (hc : IsLabelledClosure β G f)
    {m : Fin d → Fin G.numComponents} (hm : Injective m)
    (hframe : ∀ i, G.framingNumber (m i) = 1 ∨ G.framingNumber (m i) = -1)
    (hlk : ∀ i j (h : m i ≠ j), G.toLink.linkingNumber h = 0)
    {N : Finset (Fin d) → OrientedHomologySphere}
    (hN : ∀ S, ∃ (H : SpatialFramedLink) (ι : Fin H.numComponents → Fin G.numComponents),
      Injective ι ∧ (∀ a, G.curve (ι a) = H.curve a) ∧
        (∀ a, H.framingNumber a = G.framingNumber (ι a)) ∧
        (∀ b, b ∈ range ι ↔ ∀ i, m i = b → i ∈ S) ∧
        H.IsSurgeryPresentation (N S).orientation) :
    ∃ T : Fin n → Option (Fin d), IsMarkedPresentation
      (fun S => Finsupp.single (N S).toClass 1) β (fun p => G.framingNumber (f p)) T := by
  classical
  let T : Fin n → Option (Fin d) := fun p => if h : ∃ i, m i = f p then some h.choose else none
  have hT : ∀ p i, T p = some i ↔ m i = f p := fun p i => by
    simp only [T]
    split_ifs with h
    · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
        fun e => congrArg some (hm (h.choose_spec.trans e.symm))⟩
    · exact ⟨fun e => (nomatch e), fun e => (h ⟨i, e⟩).elim⟩
  have hπ := hc.isComponentLabelling.apply_toPerm
  refine ⟨T, fun p => by simp only [T, hπ], fun p => by simp only [hπ], fun i => ?_,
    fun g hg p q i hp hq => ?_, fun p i hp => ?_, fun g hg p q i hp halone hne => ?_, fun S => ?_⟩
  · obtain ⟨p, hp⟩ := hc.surjective (m i)
    exact ⟨p, (hT p i).2 hp.symm⟩
  · exact (((hc.isComponentLabelling.mem_iff (fun r => g r = g p) (fun r => by rw [hg]) p q
      (((hT p i).1 hp).symm.trans ((hT q i).1 hq))).1 rfl)).symm
  · rw [← (hT p i).1 hp]
    exact hframe i
  · -- a label that is constant along the strands factors through the components
    have hpf : ∀ a b, f a = f b → g a = g b := fun a b hab =>
      ((hc.isComponentLabelling.mem_iff (fun r => g r = g a) (fun r => by rw [hg]) a b hab).1
        rfl).symm
    let v := g ∘ surjInv hc.surjective
    have hv : g = v ∘ f := funext fun r => hpf _ _ (surjInv_eq hc.surjective (f r)).symm
    have hfp : f p = m i := ((hT p i).1 hp).symm
    -- the marked component keeps its label to itself
    have hvp : ∀ j, v j = g p → j = m i := fun j hj => by
      obtain ⟨r, rfl⟩ := hc.surjective j
      exact ((hT r i).1 (halone r (by rw [← hj, hv, comp_apply]))).symm
    obtain ⟨w, rfl⟩ := ofWord_surjective β
    rw [crossingCount_ofWord]
    conv_lhs => arg 3; rw [hv]
    rw [hc.crossingLabelSum_eq (pairIndicator_comm _)]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [pairIndicator]
    split_ifs with e
    swap
    · rw [smul_zero]
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · have hk : k ≠ m i := fun h' => hne (by rw [← e₂, h', ← hfp, hv, comp_apply])
      rw [hvp j e₁, SpatialFramedLink.linkingMatrix, dif_neg hk.symm, hlk i k hk.symm, zero_smul]
    · have hj : j ≠ m i := fun h' => hne (by rw [← e₁, h', ← hfp, hv, comp_apply])
      rw [G.isSymm_linkingMatrix.apply k j, hvp k e₂, SpatialFramedLink.linkingMatrix,
        dif_neg hj.symm, hlk i j hj.symm, zero_smul]
  · obtain ⟨H, ι, hι, hcur, hfr, hr, hH⟩ := hN S
    refine hc.keepClass_eq_single H hι hcur (fun p => ?_) (fun a p e => by rw [hfr, e]) (N S) hH
    rw [hr (f p)]
    rcases h : T p with _ | i
    · simp only [markSet, h, Option.elim_none, true_iff]
      intro j hj
      rw [(hT p j).2 hj] at h
      cases h
    · simp only [markSet, h, Option.elim_some, decide_eq_true_eq]
      exact ⟨fun hi j hj => hm (hj.trans ((hT p i).1 h).symm) ▸ hi,
        fun hS => hS i ((hT p i).1 h)⟩

end Canon.BraidGroup

namespace Canon

/-- **Algebraically split brackets lie deep in the Y-graph filtration.**  Step `d` of the
filtration by algebraically split links is in step `k` of the Y-graph filtration for
`3 k < 2 d + 3`. -/
theorem algebraicallySplitFiltration_le_yGraphFiltration {d k : ℕ} (hk : 3 * k < 2 * d + 3) :
    algebraicallySplitFiltration ℚ d ≤ yGraphFiltration ℚ k := by
  rcases k with _ | j
  · simp [yGraphFiltration_zero_eq_top]
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨G, m, N, hm, rfl, hframe, hlk, hN⟩ := exists_spatial_of_mem_algebraicallySplitBrackets hx
  obtain ⟨n, β, f, hc⟩ := BraidGroup.exists_isLabelledClosure G
  obtain ⟨T, hT⟩ := hc.exists_isMarkedPresentation hm hframe hlk hN
  have h := hT.sum_mem_yGraphFiltration (j := j) (by omega)
  simpa [surgeryAlternatingSum] using h

end Canon

end
