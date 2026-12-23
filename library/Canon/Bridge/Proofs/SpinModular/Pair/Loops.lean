import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops

/-!
# Numbering, grouping and moving of coloured loops beside a graph

Loops may be added to a graph in space in one step or in two, in any numbering, and may be moved
through framed links off the graph: the graphs obtained are isotopic, so the values with weighted
colours split accordingly.

## Main results

* `Canon.RibbonValue.withLoops_isIsotopic_of_family`
* `Canon.RibbonValue.withLoops_withLoops_isIsotopic`
* `Canon.RibbonValue.valueWithLoops_eq_sum`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open EmbeddedRibbonGraph Skein.RibbonLevel

universe w v u

section Isotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {L L' L₁ L₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {G : ClosedGraph C}

/-- Renumbering the loops gives an isotopic graph. -/
theorem withLoops_isIsotopic_reindex (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hb : ∀ i, L'.band (e i) = L.band i) (c : Fin L.numComponents → C)
    (hd : Disjoint L.image G.1.image) (hd' : Disjoint L'.image G.1.image) :
    (withLoops G L c hd).IsIsotopic (withLoops G L' (c ∘ e.symm) hd') := by
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  have h : ((L'.toRibbonGraph (Coupon := CouponColour C)
      (c ∘ e.symm)).1).HasPieces (L.toRibbonGraph c).1 (L.toRibbonGraph c).1.loop
      (L.toRibbonGraph c).1.edge (L.toRibbonGraph c).1.coupon :=
    ⟨e, Equiv.refl _, Equiv.refl _, fun i => congrArg c (e.symm_apply_apply i), fun i => i.elim0,
      fun i => i.elim0, fun i t => congrFun (hb i) t, fun i => i.elim0, fun i => i.elim0⟩
  exact h.union (hasPieces_self G.1) (by rwa [FramedLink.image_toRibbonGraph])
    (by rwa [FramedLink.image_toRibbonGraph])

/-- Adding loops in two steps is, up to isotopy, adding all of them at once. -/
theorem withLoops_withLoops_isIsotopic
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i))
    (c₁ : Fin L₁.numComponents → C)
    (c₂ : Fin L₂.numComponents → C) (hd : Disjoint L.image G.1.image)
    (h₁ : Disjoint L₁.image G.1.image)
    (h₂ : Disjoint L₂.image (withLoops G L₁ c₁ h₁).1.image) :
    (withLoops G L (fun i => Sum.elim c₁ c₂ (e i)) hd).IsIsotopic
      (withLoops (withLoops G L₁ c₁ h₁) L₂ c₂ h₂) := by
  let A := (L₂.toRibbonGraph (Coupon := CouponColour C) c₂).1
  let B := (L₁.toRibbonGraph (Coupon := CouponColour C) c₁).1
  let C := (L.toRibbonGraph (Coupon := CouponColour C)
    fun i => Sum.elim c₁ c₂ (e i)).1
  have hA : A.image = L₂.image := FramedLink.image_toRibbonGraph L₂ c₂
  have hB : B.image = L₁.image := FramedLink.image_toRibbonGraph L₁ c₁
  have hC : C.image = L.image := FramedLink.image_toRibbonGraph L _
  have hAB : Disjoint A.image B.image := by
    rw [hA, hB]; exact FramedLink.disjoint_image_parts e hb
  have hABG : Disjoint (A.union B hAB).image G.1.image := by
    rw [EmbeddedRibbonGraph.image_union, hA, hB, Set.union_comm,
      ← FramedLink.image_eq_union e hb]; exact hd
  let σ : Fin L.numComponents ≃ Fin (L₂.numComponents + L₁.numComponents) :=
    (e.trans (Equiv.sumComm _ _)).trans finSumFinEquiv
  have h : (A.union B hAB).HasPieces C C.loop C.edge C.coupon := by
    refine ⟨σ, (finCongr (Nat.zero_add 0)).symm, (finCongr (Nat.zero_add 0)).symm, fun i => ?_,
      fun i => i.elim0, fun i => i.elim0, fun i t => ?_, fun i => i.elim0, fun i => i.elim0⟩
    · show Fin.append c₂ c₁ (finSumFinEquiv (Sum.swap (e i))) = Sum.elim c₁ c₂ (e i)
      rcases e i with j | j <;> simp
    · show Fin.append L₂.band L₁.band (finSumFinEquiv (Sum.swap (e i))) t = L.band i t
      rw [hb i]
      rcases e i with j | j <;> simp
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  exact (h.union (hasPieces_self G.1) hABG (by rwa [hC])).trans
    (hasPieces_union_assoc A B G.1 hAB hABG (by rwa [hB]) (by rw [hA]; exact h₂))

/-- A smooth family of framed links off the graph joins the graphs with the first and the last
link added. -/
theorem withLoops_isIsotopic_of_family (G : ClosedGraph C)
    (β : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (β i))
    (hband : ∀ s, IsFramedLinkBand fun i t => β i (s, t))
    (h0 : ∀ i t, β i (0, t) = L.band i t) (h1 : ∀ i t, β i (1, t) = L'.band (e i) t)
    (hoff : ∀ s i t, (β i (s, t)).proj ∉ G.1.image)
    (c : Fin L.numComponents → C) (hd : Disjoint L.image G.1.image)
    (hd' : Disjoint L'.image G.1.image) :
    (withLoops G L c hd).IsIsotopic (withLoops G L' (c ∘ e.symm) hd') := by
  let Ls : ℝ → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun s =>
    ⟨L.numComponents, fun i t => β i (s, t), hband s⟩
  have hds : ∀ s, Disjoint (Ls s).image G.1.image := fun s => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact hoff s i t
  have hG := EmbeddedRibbonGraph.hasPieces_self G.1
  have hL : ∀ (M : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (f : Fin L.numComponents ≃ Fin M.numComponents)
      (l : Fin L.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        (∀ i t, M.band (f i) t = l i t) →
      ((M.toRibbonGraph (c ∘ f.symm) : ClosedEmbeddedRibbonGraph _
          (CouponColour C) (𝓡 3) (EuclideanSpace ℝ (Fin 3))).1).HasPieces
        (L.toRibbonGraph c).1 l (fun i => i.elim0) (fun i => i.elim0) := fun M f l h =>
    ⟨f, Equiv.refl _, Equiv.refl _, fun i => congrArg c (f.symm_apply_apply i), fun i => i.elim0,
      fun i => i.elim0, h, fun i => i.elim0, fun i => i.elim0⟩
  have hd₀ : Disjoint (L.toRibbonGraph (Coupon := CouponColour C) c).1.image
      G.1.image := hd.mono_left (FramedLink.image_toRibbonGraph L c).le
  refine .rel _ _ ⟨fun i => Sum.elim β (fun j p => G.1.loop j p.2) (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun j : Fin 0 => j.elim0) (fun j p => G.1.edge j p.2)
      (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun j : Fin 0 => j.elim0) (fun j p => G.1.coupon j p.2)
      (finSumFinEquiv.symm i),
    fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, ?_⟩
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [hs j, (G.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff]
  · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
    rcases finSumFinEquiv.symm i with j | j
    exacts [j.elim0, (G.1.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2]
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [j.elim0, (G.1.smooth_coupon j).comp contDiff_snd.contMDiff]
  · refine ⟨withLoops G (Ls s) c (hds s), ?_⟩
    exact ((hL (Ls s) (Equiv.refl _) _ fun _ _ => rfl).union hG
      ((hds s).mono_left (FramedLink.image_toRibbonGraph (Ls s) c).le) hd₀).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      (fun i t _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)
      (fun i p _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)
  · exact EmbeddedRibbonGraph.sumElim_apply_eq_append (fun j => by exact h0 j t) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i
  · exact ((hL L' e _ fun i t => (h1 i t).symm).union hG
      (hd'.mono_left (FramedLink.image_toRibbonGraph L' _).le) hd₀).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      (fun i t _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)
      (fun i p _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)

/-- Adding loops of a link without components changes nothing up to isotopy. -/
lemma isIsotopic_withLoops_of_numComponents_eq_zero (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.numComponents = 0)
    (c : Fin L.numComponents → C) (hd : Disjoint L.image G.1.image) :
    G.IsIsotopic (withLoops G L c hd) := by
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  refine ⟨(finCongr (show G.1.numLoops = L.numComponents + G.1.numLoops by rw [hL, zero_add])),
    (finCongr (Nat.zero_add _)).symm, (finCongr (Nat.zero_add _)).symm,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · show Fin.append c G.1.loopColour _ = _
    refine (congrArg _ (Fin.ext ?_)).trans (Fin.append_right c G.1.loopColour i)
    show (i : ℕ) = L.numComponents + i
    omega
  · show Sum.elim _ G.1.edgeColour (finSumFinEquiv.symm _) = _
    exact (EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)
  · show Sum.elim _ G.1.label (finSumFinEquiv.symm _) = _
    exact (EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)
  · show Fin.append L.band G.1.loop _ t = _
    refine congrFun ((congrArg _ (Fin.ext ?_)).trans (Fin.append_right L.band G.1.loop i)) t
    show (i : ℕ) = L.numComponents + i
    omega
  · show Sum.elim _ G.1.edge (finSumFinEquiv.symm _) t = _
    exact congrFun ((EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)) t
  · show Sum.elim _ G.1.coupon (finSumFinEquiv.symm _) p = _
    exact congrFun ((EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)) p

end Isotopy

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] {ι : Type*} [Fintype ι]
  {L L' L₁ L₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {G G' : ClosedGraph C}

/-- The value with loops does not depend on their numbering. -/
theorem valueWithLoops_reindex (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hb : ∀ i, L'.band (e i) = L.band i) (col : ι → C) (w : Fin L.numComponents → ι → k) :
    valueWithLoops k G L' col (w ∘ e.symm) = valueWithLoops k G L col w := by
  classical
  have him := FramedLink.image_eq_of_band_equiv e hb
  by_cases hd : Disjoint L.image G.1.image
  · have hd' : Disjoint L'.image G.1.image := him.symm ▸ hd
    rw [valueWithLoops_of_disjoint hd, valueWithLoops_of_disjoint hd']
    refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
    refine congrArg₂ (· * ·) (Fintype.prod_equiv e.symm _ _ fun i => ?_) ?_
    · simp [Equiv.arrowCongr_apply]
    · have h := withLoops_isIsotopic_reindex (G := G) e hb (col ∘ f ∘ e) hd hd'
      simp only [comp_assoc, Equiv.self_comp_symm, comp_id] at h
      exact (value_eq_of_isIsotopic h).symm
  · simp only [valueWithLoops, dif_neg hd, dif_neg (him.symm ▸ hd)]

/-- The value with the loops of two links is the value with those of the second, summed over the
colours of the first. -/
theorem valueWithLoops_eq_sum
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) (h₁ : Disjoint L₁.image G.1.image)
    (h₂ : Disjoint L₂.image G.1.image) (col : ι → C) (w₁ : Fin L₁.numComponents → ι → k)
    (w₂ : Fin L₂.numComponents → ι → k) :
    valueWithLoops k G L col (fun i => Sum.elim w₁ w₂ (e i)) =
      ∑ f : Fin L₁.numComponents → ι, (∏ i, w₁ i (f i)) *
        valueWithLoops k (withLoops G L₁ (col ∘ f) h₁) L₂ col w₂ := by
  classical
  have hd : Disjoint L.image G.1.image := by
    rw [FramedLink.image_eq_union e hb]; exact h₁.union_left h₂
  have hd₂ : ∀ c : Fin L₁.numComponents → C,
      Disjoint L₂.image (withLoops G L₁ c h₁).1.image := fun c => by
    rw [image_withLoops]
    exact (FramedLink.disjoint_image_parts e hb).union_right h₂
  simp only [valueWithLoops_of_disjoint hd, valueWithLoops_of_disjoint (hd₂ _), Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ((Equiv.arrowCongr e (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)) _ _
    fun f => ?_
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← e.symm.prod_comp, Fintype.prod_sum_type]
    simp [Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr_apply]
  · set c : Fin L.numComponents → C := col ∘ f with hc
    have hcs : c = fun i => Sum.elim (fun j => c (e.symm (.inl j))) (fun j => c (e.symm (.inr j)))
        (e i) := by
      funext i
      obtain ⟨i, rfl⟩ := e.symm.surjective i
      rcases i with i | i <;> simp
    refine (congrArg (fun x => value k (withLoops G L x hd)) hcs).trans
      (value_eq_of_isIsotopic ?_)
    exact withLoops_withLoops_isIsotopic e hb _ _ hd h₁ (hd₂ _)

/-- Without loops the value is that of the graph. -/
theorem valueWithLoops_of_numComponents_eq_zero (hL : L.numComponents = 0) (col : ι → C)
    (w : Fin L.numComponents → ι → k) : valueWithLoops k G L col w = value k G := by
  classical
  have hE : IsEmpty (Fin L.numComponents) := by rw [hL]; infer_instance
  have hd : Disjoint L.image G.1.image := by simp [FramedLink.image, FramedLink.support]
  rw [valueWithLoops_of_disjoint hd, Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul]
  exact (value_eq_of_isIsotopic (isIsotopic_withLoops_of_numComponents_eq_zero G L hL _ hd)).symm

/-- Graphs isotopic beside a link in all colours have the same value with coloured loops. -/
theorem valueWithLoops_congr (hG : Disjoint L.image G.1.image) (hG' : Disjoint L.image G'.1.image)
    (h : ∀ c, (withLoops G L c hG).IsIsotopic (withLoops G' L c hG')) (col : ι → C)
    (w : Fin L.numComponents → ι → k) :
    valueWithLoops k G L col w = valueWithLoops k G' L col w := by
  rw [valueWithLoops_of_disjoint hG, valueWithLoops_of_disjoint hG']
  exact Finset.sum_congr rfl fun f _ => congrArg _ (value_eq_of_isIsotopic (h (col ∘ f)))

end Canon.RibbonValue

end
