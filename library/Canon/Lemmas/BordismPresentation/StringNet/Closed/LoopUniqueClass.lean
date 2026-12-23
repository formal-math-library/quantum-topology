import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopGraph
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueChange
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.ValueBox

/-!
# Local functions of a graph with a loop

The value of a local function at a graph with a free loop added depends on the parametrised loop
only through its monotone reparametrisations, and is constant under changes of the loop in small
places.

## Main definitions and results

* `BordismPresentation.StringNets.loopValue`: the value at the graph with the loop.
* `BordismPresentation.StringNets.IsLocalIn.loopValue_reparam`: reparametrised loops.
* `BordismPresentation.StringNets.IsLocalIn.exists_nhds_loopValue_eq`: loops changed in a small
  place.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Inverse

/-- A time change has an inverse. -/
theorem exists_inverse_time {φ : ℝ → ℝ} (hm : StrictMonoOn φ (Icc 0 1))
    (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, φ (ψ t) = t := by
  have hsur : SurjOn φ (Icc 0 1) (Icc 0 1) := fun t ht => by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hc (show t ∈ Icc (φ 0) (φ 1) by
      rwa [h0, h1])
    exact ⟨s, hs, e⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, invFunOn φ (Icc 0 1) t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    invFunOn_mem (hsur ht)
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, φ (invFunOn φ (Icc 0 1) t) = t := fun t ht =>
    invFunOn_eq (hsur ht)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨invFunOn φ (Icc 0 1), fun a ha b hb hab => ?_, ?_,
    hm.injOn (hmem 0 hI0) hI0 ((heq 0 hI0).trans h0.symm),
    hm.injOn (hmem 1 hI1) hI1 ((heq 1 hI1).trans h1.symm), hmem, heq⟩
  · by_contra hle
    have := hm.monotoneOn (hmem b hb) (hmem a ha) (not_lt.1 hle)
    rw [heq a ha, heq b hb] at this
    exact hab.not_ge this
  · exact (continuousOn_invFunOn_of_isCompact isCompact_Icc hc hm.injOn).mono hsur

end Inverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- A reparametrised loop occurs in the loop. -/
theorem occursOutside_loopData_reparam (G : GraphData C S) (X : C) {γ γ' : ℝ → S} {φ : ℝ → ℝ}
    (hm : StrictMonoOn φ (Icc 0 1)) (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hI : MapsTo φ (Icc 0 1) (Icc 0 1)) (he : ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ (φ t)) :
    (loopData G γ' X).OccursOutside (loopData G γ X) ∅ := by
  have hstart : γ 0 = γ' 0 := by rw [he 0 (left_mem_Icc.2 zero_le_one), h0]
  refine ⟨Fin.lastCases (fun a ha b hb _ _ => ⟨Fin.last _, φ, by simp,
      hm.mono (Icc_subset_Icc ha.1 hb.2), hc.mono (Icc_subset_Icc ha.1 hb.2),
      fun t ht => hI ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t ht => by
        simp [he t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩]⟩)
    fun e a ha b hb _ _ => ⟨e.castSucc, id, rfl, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t _ => by simp⟩,
    fun v _ => ⟨v, ?_, rfl, by simp, fun i a ha => ?_⟩⟩
  · induction v using Fin.lastCases with
    | last => simpa using hstart
    | cast v => simp
  obtain ⟨e, b⟩ := a
  refine ⟨(e, b), ha, 1, ⟨one_pos, le_rfl⟩, ?_⟩
  induction e using Fin.lastCases with
  | cast e =>
    exact ⟨id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, fun t _ => by
      simp [GraphData.germ]⟩
  | last =>
    cases b
    · refine ⟨fun t => 1 - φ (1 - t), by simp [h1], fun x hx y hy hxy => ?_, ?_, fun t ht => ?_,
        fun t ht => ?_⟩
      · have := hm (a := 1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : 1 - y < 1 - x)
        simp only
        linarith
      · exact continuousOn_const.sub (hc.comp (by fun_prop) fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      · have := hI (x := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · simp [GraphData.germ, he (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    · exact ⟨φ, h0, hm, hc, hI, fun t ht => by simp [GraphData.germ, he t ht]⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U W : Set S} {M : Type*} [AddCommGroup M]

open Classical in
/-- The value of `f` at the graph with the loop `γ` added, zero if there is no such graph. -/
noncomputable def loopValue (f : ColouredGraph C σ U → M) (G : ColouredGraph C σ U) (X : C)
    (γ : ℝ → S) : M :=
  if h : ∃ L : ColouredGraph C σ U, L.toGraphData = loopData G.toGraphData γ X then f h.choose
  else 0

theorem eq_loopValue (f : ColouredGraph C σ U → M) {G L : ColouredGraph C σ U} {γ : ℝ → S} {X : C}
    (hL : L.toGraphData = loopData G.toGraphData γ X) : f L = loopValue f G X γ := by
  have h : ∃ L : ColouredGraph C σ U, L.toGraphData = loopData G.toGraphData γ X := ⟨L, hL⟩
  rw [loopValue, dif_pos h]
  exact congrArg f (colouredGraph_ext (hL.trans h.choose_spec.symm))

omit [PivotalCategoryB C] in
/-- A free loop in a part is one in a larger part. -/
theorem IsFreeLoop.mono {G : GraphData C S} {γ : ℝ → S} (h : IsFreeLoop W G γ) (hWU : W ⊆ U) :
    IsFreeLoop U G γ :=
  ⟨h.isPLPath, h.closed, h.injOn, fun _ ht => ⟨hWU (h.mapsTo ht).1, (h.mapsTo ht).2⟩⟩

variable [T2Space S] {k : Type w} [Field k] [Preadditive C] [Linear k C] [Module k M]
  {f : ColouredGraph C σ U → M}

/-- **A reparametrised loop gives the same value.** -/
theorem IsLocalIn.loopValue_reparam (hf : IsLocalIn k W f) (hU : IsOpen U)
    (G : ColouredGraph C σ U) (X : C) {γ γ' : ℝ → S} (hγ : IsFreeLoop U G.toGraphData γ)
    (hγ' : IsFreeLoop U G.toGraphData γ') {φ : ℝ → ℝ} (hm : StrictMonoOn φ (Icc 0 1))
    (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ (φ t)) : loopValue f G X γ = loopValue f G X γ' := by
  obtain ⟨L, hL⟩ := exists_loopGraph hU G hγ X
  obtain ⟨L', hL'⟩ := exists_loopGraph hU G hγ' X
  have hI : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      h1 ▸ hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  obtain ⟨ψ, hψm, hψc, hψ0, hψ1, hψI, hψ⟩ := exists_inverse_time hm hc h0 h1
  rw [← eq_loopValue f hL, ← eq_loopValue f hL']
  refine hf.congr ?_
  rw [GraphData.AgreeOutside, hL, hL']
  exact ⟨occursOutside_loopData_reparam _ X hψm hψc hψ0 hψ1 hψI
      (fun t ht => by rw [he _ (hψI ht), hψ t ht]),
    occursOutside_loopData_reparam _ X hm hc h0 h1 hI he⟩

/-- **A loop changed in a small place gives the same value.** -/
theorem IsLocalIn.exists_nhds_loopValue_eq (hf : IsLocalIn k W f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hW : IsOpen W) (G : ColouredGraph C σ U) (X : C) {x : S}
    (hx : x ∈ W \ G.support) {N : Set S} (hN : N ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ γ γ' : ℝ → S, IsFreeLoop U G.toGraphData γ → IsFreeLoop U G.toGraphData γ' →
      (∀ t ∈ Icc (0 : ℝ) 1, EqOrBothMem V (γ' t) (γ t)) → (∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ N) →
        loopValue f G X γ = loopValue f G X γ' := by
  obtain ⟨g, hgc, -, hgO, hdisc⟩ := exists_chartDisc (σ := σ)
    (inter_mem hN ((hW.sdiff (isClosed_support G)).mem_nhds hx)) isCompact_unitSquare squareCentre
  have hg : IsEmbeddedDisc σ (N ∩ (W \ G.support)) g :=
    hdisc (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _)
  have hsub : centredBox squareCentre (3 * (1 / 8)) ⊆ openUnitSquare := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsmall : interior (centredBox squareCentre (1 / 8)) ⊆ openUnitSquare :=
    interior_subset.trans ((centredBox_subset (by simp) (by simp)).trans hsub)
  refine ⟨g '' interior (centredBox squareCentre (1 / 8)),
    hgc ▸ (isOpen_image_disc hg isOpen_interior hsmall).mem_nhds
      (mem_image_of_mem g (mem_interior_centredBox (by norm_num))), ?_⟩
  intro γ γ' hγ hγ' hch hout
  obtain ⟨L, hL⟩ := exists_loopGraph hU G hγ X
  obtain ⟨L', hL'⟩ := exists_loopGraph hU G hγ' X
  obtain ⟨A, -, hAsub, hA, hAd, Ls, c, hv⟩ :=
    exists_valueBox hg L (m := squareCentre) (s := 1 / 8) (by norm_num) hsub
  rw [← eq_loopValue f hL, ← eq_loopValue f hL']
  obtain ⟨D, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  have hdO : ∀ y ∈ (g ∘ A) '' unitSquare, y ∈ N ∧ y ∉ G.support := by
    rintro _ ⟨z, hz, rfl⟩
    have := hg.mapsTo (openUnitSquare_subset (hsub (hAsub (mem_image_of_mem A hz))))
    exact ⟨this.1, this.2.2⟩
  have hVA : g '' interior (centredBox squareCentre (1 / 8)) ⊆ (g ∘ A) '' openUnitSquare := by
    rw [image_comp]
    exact image_mono (interior_subset.trans hA)
  refine (hf.mono fun y hy => hy.2.1).eq_of_change hC hAd _ L'
    (vx := Fin.snoc G.vertex (γ' 0)) (ed := Fin.snoc G.edge γ') hL' ?_ ?_ ?_ ?_ hv
  · refine Fin.lastCases ?_ fun v => .inl (by simp)
    simpa using (hch 0 (left_mem_Icc.2 zero_le_one)).mono hVA
  · refine Fin.lastCases (fun t ht => ?_) fun e t _ => .inl (by simp)
    simpa using (hch t ht).mono hVA
  · have hlast : ∀ v, Fin.snoc (α := fun _ => S) G.vertex (γ 0) v ∈ (g ∘ A) '' unitSquare →
        v = Fin.last G.numVertices := by
      refine Fin.lastCases (fun _ => rfl) fun v hv => ?_
      exact absurd (.inl ⟨v, rfl⟩) (hdO _ (by simpa using hv)).2
    exact fun v w hv hw => (hlast v hv).trans (hlast w hw).symm
  · refine Fin.lastCases (fun he => ?_) fun e he => ?_
    · obtain ⟨t, ht, htN⟩ := hout
      exact htN (hdO _ (he ⟨t, ht, by simp⟩)).1
    · exact (hdO _ (he ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)).2
        (.inr (mem_iUnion.2 ⟨e, 0, left_mem_Icc.2 zero_le_one, by simp⟩))

end BordismPresentation.StringNets
