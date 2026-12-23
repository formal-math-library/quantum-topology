import Canon.Bridge.Proofs.HigherBord.Smoothing.FamilyEquation
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Canon.Lemmas.Bordism.Higher.PBordSimplex

/-!
# The slab over a smooth family

A smooth family in `ℝ^N` over the coordinates of the extended simplex, compact over compact sets
and bounded, times the times `1/2` of the looped directions and the other times of the box of a
link, is a family of bordisms; its vertical tangent vectors are the tangent vectors of the family
with any components in the directions that are not looped.

## Main results

* `CobordismSingularities.StrataSmoothing.exists_slabSimplex`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

section Equation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {Z : Set (E × V)}

/-- A smooth family has, near each of its points, an equation that is smooth everywhere and
whose derivative along the fibre is onto at the point. -/
theorem exists_global_equation (hZ : IsSmoothFamilyOn d Z univ) {p : E × V} (hp : p ∈ Z) :
    ∃ (c : ℕ) (g : E × V → Fin c → ℝ) (O : Set (E × V)), IsOpen O ∧ p ∈ O ∧
      c + d = Module.finrank ℝ E ∧ ContDiff ℝ ∞ g ∧ Function.Surjective (fibreDeriv g p) ∧
      ∀ q ∈ O, q ∈ Z ↔ g q = 0 := by
  obtain ⟨c, f, W, hW, hpW, hc, hf, hsurj, hfW⟩ := hZ p hp trivial
  obtain ⟨χ₀, hχs, -, hχ₀, -, hχp⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hW.mem_nhds hpW)
  let g : E × V → Fin c → ℝ := fun q ↦ Real.smoothTransition (2 * χ₀ q) • f q
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q ↦ by
    by_cases hq : q ∈ tsupport χ₀
    · exact ((Real.smoothTransition.contDiff.comp (contDiff_const.mul hχ₀)).contDiffAt).smul
        (hf.contDiffAt (hW.mem_nhds (hχs hq)))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hq] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz, Real.smoothTransition.zero]
  let O : Set (E × V) := W ∩ χ₀ ⁻¹' Ioi (1 / 2)
  have hO : IsOpen O := hW.inter (isOpen_Ioi.preimage hχ₀.continuous)
  have hpO : p ∈ O := ⟨hpW, by show 1 / 2 < χ₀ p; rw [hχp]; norm_num⟩
  have hgf : EqOn g f O := fun q hq ↦ by
    have h1 : 1 / 2 < χ₀ q := hq.2
    simp [g, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * χ₀ q by linarith)]
  refine ⟨c, g, O, hO, hpO, hc, hg, ?_, fun q hq ↦ by rw [hgf hq]; exact hfW q hq.1⟩
  rw [show fibreDeriv g p = fibreDeriv f p from
    (eventuallyEq_slice_of_eqOn hO hgf hpO).fderiv_eq]
  exact hsurj p hpW

omit [FiniteDimensional ℝ V] in
/-- The tangent vectors of a member of a family are those killed by the derivative along the fibre
of an equation with that derivative onto. -/
theorem span_tangentConeAt_member {p : E × V} (hp : p ∈ Z)
    {c : ℕ} {g : E × V → Fin c → ℝ} {O : Set (E × V)} (hO : IsOpen O) (hpO : p ∈ O)
    (hg : ContDiff ℝ ∞ g) (hsurj : Function.Surjective (fibreDeriv g p))
    (hgO : ∀ q ∈ O, q ∈ Z ↔ g q = 0) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ Z} p.1) =
      LinearMap.ker (fibreDeriv g p).toLinearMap := by
  have hs : ContDiff ℝ ∞ fun e ↦ g (e, p.2) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hd : HasFDerivAt (fun e ↦ g (e, p.2)) (fibreDeriv g p) p.1 :=
    (hs.differentiable (by simp) p.1).hasFDerivAt
  have hcont : Continuous fun e : E ↦ (e, p.2) := continuous_id.prodMk continuous_const
  have heq : IsLocalEquation {e | (e, p.2) ∈ Z} p.1 fun e ↦ g (e, p.2) :=
    ⟨hs, hd.fderiv ▸ hsurj, (fun e ↦ (e, p.2)) ⁻¹' O, hO.preimage hcont, hpO, Set.ext fun e ↦
      ⟨fun h ↦ ⟨(hgO _ h.2).1 h.1, h.2⟩, fun h ↦ ⟨(hgO _ h.2).2 h.1, h.2⟩⟩⟩
  refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
  · exact apply_eq_of_eventuallyEq_on hd (hasFDerivAt_const (0 : Fin c → ℝ) p.1)
      (((hO.preimage hcont).eventually_mem hpO).mono fun e he h ↦ (hgO _ he).1 h) hv
  · obtain ⟨γ, hγ, h0, hM⟩ := heq.exists_curve hp (v := v) (by rw [hd.fderiv]; exact hv)
    have hone : (1 : ℝ) ∈ Submodule.span ℝ (tangentConeAt ℝ (univ : Set ℝ) 0) :=
      Submodule.subset_span (by rw [tangentConeAt_univ]; trivial)
    simpa [h0] using apply_mem_tangent_of_mapsTo (A := (univ : Set ℝ))
      (B := {e | (e, p.2) ∈ Z}) hγ.hasFDerivAt (hM.mono fun t ht _ ↦ ht) hone

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A family compact over compact sets of parameters is closed. -/
theorem isClosed_of_proper (hK : ∀ K : Set V, IsCompact K → IsCompact (Z ∩ Prod.snd ⁻¹' K)) :
    IsClosed Z := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  have hnhds : Prod.snd ⁻¹' Metric.closedBall p.2 1 ∈ 𝓝 p :=
    (continuous_snd.tendsto p).eventually (Metric.closedBall_mem_nhds p.2 one_pos)
  have h1 : p ∈ closure (Z ∩ Prod.snd ⁻¹' Metric.closedBall p.2 1) :=
    mem_closure_iff_nhds.2 fun t ht ↦
      let ⟨q, hq, hqZ⟩ := mem_closure_iff_nhds.1 hp _ (inter_mem ht hnhds)
      ⟨q, hq.1, hqZ, hq.2⟩
  rw [(hK _ (isCompact_closedBall p.2 1)).isClosed.closure_eq] at h1
  exact h1.1

end Equation

variable {n k l N d d' : ℕ}

/-- An interval of a link contains no time `1/2` in a looped direction. -/
theorem not_mem_linkIntervalsOver_of_lt {i : Fin n} (hi : (i : ℕ) < k)
    (j : Fin ((morphismIndex n k i).len + 1)) (s : ExtSimplex l) :
    ¬((StructuredSingularityDatum.linkIntervalsOver n k l i).a j s ≤ 1 / 2 ∧
      1 / 2 ≤ (StructuredSingularityDatum.linkIntervalsOver n k l i).b j s) := by
  simp only [StructuredSingularityDatum.linkIntervalsOver, IntSimplex.spatial, linkIntervals,
    if_pos hi, endIntervals]
  intro h
  split_ifs at h <;> linarith [h.1, h.2]

/-- **The slab over a smooth family.** -/
theorem exists_slabSimplex (hk : k ≤ n) (hd : d' = d + (n - k))
    {Z : Set ((Fin N → ℝ) × (Fin l → ℝ))} (hZ : IsSmoothFamilyOn d Z univ)
    (hK : ∀ K : Set (Fin l → ℝ), IsCompact K → IsCompact (Z ∩ Prod.snd ⁻¹' K))
    (hb : Bornology.IsBounded (Prod.fst '' Z)) :
    ∃ σ : PBordSimplex N d' n (fun i ↦ (morphismIndex n k i).len) l,
      σ.I = StructuredSingularityDatum.linkIntervalsOver n k l ∧
      σ.M = {x | x.2 ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l) ∧
        (∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧
        (x.1, ExtSimplex.chart l x.2.2) ∈ Z} ∧
      ∀ x ∈ σ.M, ∀ v, v ∈ verticalSpace σ.M x ↔
        v.1 ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, ExtSimplex.chart l x.2.2) ∈ Z} x.1) ∧
          ∀ i : Fin n, (i : ℕ) < k → v.2 i = 0 := by
  classical
  set I := StructuredSingularityDatum.linkIntervalsOver n k l
  set M : Set (Total N n l) := {x | x.2 ∈ boxFamily I ∧
    (∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧ (x.1, ExtSimplex.chart l x.2.2) ∈ Z} with hM
  have hpt : Continuous fun x : Total N n l ↦ (x.1, ExtSimplex.chart l x.2.2) :=
    continuous_fst.prodMk ((ExtSimplex.chart l).continuous.comp continuous_snd.snd)
  have hclosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M := by
    intro x hx hbox
    have hC : IsClosed {x : Total N n l | (∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧
        (x.1, ExtSimplex.chart l x.2.2) ∈ Z} := by
      refine IsClosed.inter ?_ ((isClosed_of_proper hK).preimage hpt)
      show IsClosed {x : Total N n l | ∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply i).comp continuous_snd.fst) continuous_const
    exact ⟨hbox, hC.closure_subset (closure_mono (fun y hy ↦ hy.2) hx)⟩
  obtain ⟨B, hB, hBbox⟩ := exists_isOpen_ambient_box N I
  let τ : Ambient N n l →L[ℝ] (Fin N → ℝ) × (Fin l → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i : Fin l ↦
      (ContinuousLinearMap.proj i.succ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let cut : Ambient N n l →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun i : Fin k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (i.castLE hk)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let tot : Ambient N n l →L[ℝ] ℝ := (∑ i : Fin (l + 1), ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hτx : ∀ x : Total N n l, τ x.toAmbient = (x.1, ExtSimplex.chart l x.2.2) := fun x ↦ rfl
  have hcut : ∀ a : Ambient N n l, ∀ c : ℝ, (∀ i : Fin n, (i : ℕ) < k → a.2.1 i = c) ↔
      cut a = fun _ ↦ c := fun a c ↦ by
    refine ⟨fun h ↦ funext fun i ↦ h (i.castLE hk) i.2, fun h i hi ↦ ?_⟩
    exact congrFun h ⟨i, hi⟩
  -- the equation at a point of the slab, with its kernel
  have key : ∀ x ∈ M, ∃ (c₀ c : ℕ) (F : Ambient N n l → Fin c → ℝ)
      (D : (Fin N → ℝ) × (Fin l → ℝ) →L[ℝ] (Fin c₀ → ℝ)),
      c + (d' + l) = Module.finrank ℝ (Ambient N n l) ∧
      IsLocalEquation (Total.toAmbient '' M) x.toAmbient F ∧
      (∀ a, fderiv ℝ F x.toAmbient a = 0 ↔ D (τ a) = 0 ∧ cut a = 0 ∧ tot a = 0) ∧
      (∀ y, ∃ v, D (v, 0) = y) ∧
      ∀ v, v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, ExtSimplex.chart l x.2.2) ∈ Z} x.1) ↔
        D (v, 0) = 0 := by
    intro x hx
    obtain ⟨c, g, O, hO, hxO, hc, hg, hsurj, hgO⟩ := exists_global_equation hZ hx.2.2
    have hspan := span_tangentConeAt_member hx.2.2 hO hxO hg hsurj hgO
    let p : (Fin N → ℝ) × (Fin l → ℝ) := (x.1, ExtSimplex.chart l x.2.2)
    have hfib : fibreDeriv g p = (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ _ _) :=
      (HasFDerivAt.comp (g := g) p.1 ((hg.differentiable (by simp)) p).hasFDerivAt
        (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
    let e : ((Fin c → ℝ) × (Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (c + (k + 1)) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let F : Ambient N n l → Fin (c + (k + 1)) → ℝ := fun a ↦
      e (g (τ a), cut a - (fun _ ↦ 1 / 2), tot a - 1)
    have hd : HasFDerivAt F ((e : _ →L[ℝ] _).comp
        (((fderiv ℝ g p).comp τ).prod (cut.prod tot))) x.toAmbient :=
      e.hasFDerivAt.comp x.toAmbient
        ((((hg.differentiable (by simp)) p).hasFDerivAt.comp x.toAmbient τ.hasFDerivAt).prodMk
          ((cut.hasFDerivAt.sub_const _).prodMk (tot.hasFDerivAt.sub_const _)))
    have hker : ∀ a, fderiv ℝ F x.toAmbient a = 0 ↔
        fderiv ℝ g p (τ a) = 0 ∧ cut a = 0 ∧ tot a = 0 := fun a ↦ by
      rw [hd.fderiv]
      simp [Prod.mk_eq_zero]
    refine ⟨c, _, F, fderiv ℝ g p, ?_, ⟨?_, fun w ↦ ?_, τ ⁻¹' O ∩ B,
      (hO.preimage τ.continuous).inter hB, ⟨hxO, (hBbox x).2 hx.1⟩, ?_⟩, hker, fun y ↦ ?_,
      fun v ↦ ?_⟩
    · simp only [finrank_ambient]
      rw [Module.finrank_fin_fun] at hc
      omega
    · exact e.contDiff.comp ((hg.comp τ.contDiff).prodMk
        ((cut.contDiff.sub contDiff_const).prodMk (tot.contDiff.sub contDiff_const)))
    · obtain ⟨v, hv⟩ := hsurj (e.symm w).1
      rw [hfib] at hv
      refine ⟨(v, (fun i : Fin n ↦ if h : (i : ℕ) < k then (e.symm w).2.1 ⟨i, h⟩ else 0),
        Pi.single 0 (e.symm w).2.2), ?_⟩
      rw [hd.fderiv]
      apply e.symm.injective
      have h1 : τ (v, (fun i : Fin n ↦ if h : (i : ℕ) < k then (e.symm w).2.1 ⟨i, h⟩ else 0),
          Pi.single 0 (e.symm w).2.2) = (v, 0) := Prod.ext rfl (funext fun i ↦ by simp [τ])
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, h1]
      exact Prod.ext hv (Prod.ext (funext fun i ↦ by simp [cut]) (by simp [tot]))
    · ext a
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hzU⟩
        refine ⟨?_, hzU⟩
        show F z.toAmbient = 0
        have h1 : g (τ z.toAmbient) = 0 := (hgO _ hzU.1).1 hz.2.2
        have h2 : cut z.toAmbient = fun _ ↦ 1 / 2 := (hcut _ _).1 hz.2.1
        have h3 : tot z.toAmbient = 1 := by simpa [tot, Total.toAmbient] using z.2.2.2
        simp [F, h1, h2, h3, Prod.mk_eq_zero]
      · rintro ⟨ha, hU⟩
        refine ⟨?_, hU⟩
        obtain ⟨h1, h2, h3⟩ : g (τ a) = 0 ∧ cut a = (fun _ ↦ 1 / 2) ∧ tot a = 1 := by
          simpa [F, Prod.mk_eq_zero, sub_eq_zero] using (show F a = 0 from ha)
        let z : Total N n l := (a.1, a.2.1, ⟨a.2.2, by simpa [tot] using h3⟩)
        exact ⟨z, ⟨(hBbox z).1 hU.2, (hcut a _).2 h2, (hgO _ hU.1).2 h1⟩, rfl⟩
    · obtain ⟨v, hv⟩ := hsurj y
      exact ⟨v, by rw [hfib] at hv; exact hv⟩
    · show v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ Z} p.1) ↔ _
      rw [hspan, hfib]
      rfl
  have hbd : Bornology.IsBounded (Prod.fst '' M) :=
    hb.subset fun _ ⟨x, hx, he⟩ ↦ ⟨_, hx.2.2, he⟩
  refine ⟨{
      I := I, M := M, subset_box := fun x hx ↦ hx.1, isBounded := hbd, isClosed := hclosed
      proper := fun K hKI hKc ↦ ?_
      submersion := fun x hx ↦ ?_
      cut_submersive := fun i j x hx hlo hhi ↦ ?_ }, rfl, rfl, fun x hx v ↦ ?_⟩
  · refine (((hK _ (hKc.image ((ExtSimplex.chart l).continuous.comp continuous_snd))).image
      continuous_fst).prod hKc).of_isClosed_subset ?_ fun x hx ↦
        ⟨⟨_, ⟨hx.1.2.2, x.2, hx.2, rfl⟩, rfl⟩, hx.2⟩
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    have hxK : x.2 ∈ K := (hKc.isClosed.preimage continuous_snd).closure_subset
      (closure_mono inter_subset_right hx)
    exact ⟨hclosed x (closure_mono inter_subset_left hx) (hKI hxK), hxK⟩
  · obtain ⟨c₀, c, F, D, hc, hF, hker, hDs, -⟩ := key x hx
    refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun a ha ↦ (mem_simplexDirection _).2 ?_, fun w hw ↦ ?_⟩
    · simpa [tot, simplexProj] using ((hker a).1 ha).2.2
    · obtain ⟨v, hv⟩ := hDs (-(D (0, fun i ↦ w i.succ)))
      refine ⟨(v, 0, w), (hker _).2 ⟨?_, funext fun i ↦ rfl, ?_⟩, rfl⟩
      · rw [show τ (v, 0, w) = (v, 0) + (0, fun i ↦ w i.succ) by simp [τ],
          map_add, hv, neg_add_cancel]
      · simpa [tot] using (mem_simplexDirection w).1 hw
  · have hki : k ≤ (i : ℕ) := le_of_not_gt fun hi ↦
      not_mem_linkIntervalsOver_of_lt hi j x.2.2 ⟨hx.2.1 i hi ▸ hlo, hx.2.1 i hi ▸ hhi⟩
    obtain ⟨c₀, c, F, D, hc, hF, hker, hDs, -⟩ := key x hx
    refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun a ha ↦ ⟨trivial, (mem_simplexDirection _).2 ?_⟩,
      fun w hw ↦ ?_⟩
    · simpa [tot, cutProj] using ((hker a).1 ha).2.2
    · obtain ⟨v, hv⟩ := hDs (-(D (0, fun i ↦ w.2 i.succ)))
      let t : Fin n → ℝ := fun m ↦ if h : i ≤ m then w.1 ⟨m, h⟩ else 0
      refine ⟨(v, t, w.2), (hker _).2 ⟨?_, funext fun m ↦ ?_, ?_⟩, ?_⟩
      · rw [show τ (v, t, w.2) = (v, 0) + (0, fun i ↦ w.2 i.succ) by simp [τ],
          map_add, hv, neg_add_cancel]
      · show t (m.castLE hk) = 0
        refine dif_neg fun h ↦ ?_
        have h' : (i : ℕ) ≤ (m : ℕ) := h
        omega
      · simpa [tot] using (mem_simplexDirection w.2).1 hw.2
      · exact Prod.ext (funext fun m ↦ dif_pos m.2) rfl
  · obtain ⟨c₀, c, F, D, hc, hF, hker, -, hspan⟩ := key x hx
    show (v.1, v.2, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient ↔ _
    rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, hspan]
    refine (hker _).trans ⟨fun h ↦ ⟨h.1, (hcut _ 0).2 h.2.1⟩, fun h ↦
      ⟨h.1, (hcut _ 0).1 h.2, by simp [tot]⟩⟩

end CobordismSingularities.StrataSmoothing
