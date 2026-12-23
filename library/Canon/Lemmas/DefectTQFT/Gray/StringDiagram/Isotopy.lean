/-
String diagrams with the same reading are progressively isotopic.
-/
import Canon.Lemmas.Analysis.IncreasingInterpolation
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Interpolation
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Lists
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Reading

/-!
# String diagrams with the same reading

After a change of the horizontal coordinate two string diagrams with the same reading have the same
labels on every vertical segment. So they are isotopic.

* `StringDiagram.IsReading.isProgressiveIsotopic`
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- The point that divides the way from `x` to `y` in the unit interval in the ratio `t`. -/
def mixI (t x y : I) : I :=
  ⟨mix t (x, y), convex_Icc 0 1 x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩

namespace IsSweep

variable {f g : SurfaceWord D a b} {P Q : ℝ → List (ℝ × StratumLabel G)}

/-- A change of the horizontal coordinate. -/
theorem comp (H : IsSweep f g P) {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hm : StrictMono α)
    (h0 : α 0 = 0) (h1 : α 1 = 1) : IsSweep f g (P ∘ α) where
  slice y := H.slice (α y)
  near_right y ε hε := Tendsto.eventually (f := α) (l₂ := 𝓝[>] (α y)) (tendsto_nhdsWithin_iff.2
    ⟨(hα.continuous.tendsto y).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => hm h⟩) (H.near_right (α y) hε)
  near_left y ε hε := Tendsto.eventually (f := α) (l₂ := 𝓝[<] (α y)) (tendsto_nhdsWithin_iff.2
    ⟨(hα.continuous.tendsto y).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => hm h⟩) (H.near_left (α y) hε)
  smooth h := by
    obtain ⟨γ, hγ, hγx, h⟩ := H.smooth h
    exact ⟨γ ∘ α, hγ.comp hα, hγx, (hα.continuous.tendsto _).eventually h⟩
  vertex_unique y := H.vertex_unique (α y)
  ends := by
    obtain ⟨δ, hδ, h2, h3⟩ := H.ends
    have h4 := hα.continuous.tendsto' 1 1 h1 |>.eventually (lt_mem_nhds (sub_lt_self 1 hδ))
    have h5 := hα.continuous.tendsto' 0 0 h0 |>.eventually (gt_mem_nhds hδ)
    obtain ⟨ε₁, hε₁, h4⟩ := Metric.eventually_nhds_iff.1 h4
    obtain ⟨ε₀, hε₀, h5⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨min ε₁ ε₀, lt_min hε₁ hε₀, fun y hy => ?_, fun y hy => ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, h1]
      refine h2 _ ?_
      rcases le_or_gt 1 y with h | h
      · exact (sub_lt_self 1 hδ).trans_le (h1.symm.trans_le (hm.monotone h))
      · refine h4 ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left ε₁ ε₀]
    · rw [Function.comp_apply, Function.comp_apply, h0]
      refine h3 _ ?_
      rcases le_or_gt y 0 with h | h
      · exact ((hm.monotone h).trans_eq h0).trans_lt hδ
      · refine h5 ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right ε₁ ε₀]
  right := by
    rw [Function.comp_apply, h1]
    exact H.right
  left := by
    rw [Function.comp_apply, h0]
    exact H.left

/-- **Two diagrams with the same labels** after a change of the horizontal coordinate are
isotopic. -/
theorem isProgressiveIsotopic (H : IsSweep f g P) (K : IsSweep f g Q) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {c : ℝ} (hc : 0 < c) (hm : Monotone fun y => β y - c * y)
    (h0 : β 0 = 0) (h1 : β 1 = 1) (e : ∀ y, (P y).map Prod.snd = (Q (β y)).map Prod.snd) :
    IsProgressiveIsotopic f g (sweepDiagram a P) (sweepDiagram a Q) := by
  have hs := IncreasingInterpolation.strictMono_of_monotone_sub hc hm
  have K' := K.comp hβ hs h0 h1
  have hinv : ∀ t : I, ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ StrictMono α ∧
      (∀ y, α (StringDiagram.mix t (y, β y)) = y) ∧
      ∀ y, StringDiagram.mix t (α y, β (α y)) = y := fun t =>
    IncreasingInterpolation.exists_contDiff_inverse
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hβ))
      (c := StringDiagram.mix t (1, c)) (by
        simpa [StringDiagram.mix] using mix_lt_mix t.2 (x := (0, 0)) (y := (1, c)) one_pos hc)
      fun x y hxy => by
        have := mul_le_mul_of_nonneg_left (hm hxy) t.2.1
        simp only [StringDiagram.mix] at this ⊢
        linarith
  choose α hα hαm hαl hαr using hinv
  have hα0 : ∀ t, α t 0 = 0 := fun t => by simpa [StringDiagram.mix, h0] using hαl t 0
  have hα1 : ∀ t, α t 1 = 1 := fun t => by simpa [StringDiagram.mix, h1] using hαl t 1
  have hM := fun t : I => (H.mix K' e t.2).comp (hα t) (hαm t) (hα0 t) (hα1 t)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin 2 → I) → I, ∀ q, (sweepDiagram a P q).dim < 2 →
      (((q 0 : ℝ), (μ q : ℝ)), sweepDiagram a P q) ∈ pairing (P (q 1)) (Q (β (q 1))) := by
    have : ∀ q : Fin 2 → I, ∃ x : I, (sweepDiagram a P q).dim < 2 →
        (((q 0 : ℝ), (x : ℝ)), sweepDiagram a P q) ∈ pairing (P (q 1)) (Q (β (q 1))) := fun q => by
      by_cases hq : (sweepDiagram a P q).dim < 2
      · have hm : ((q 0 : ℝ), sweepDiagram a P q) ∈ P (q 1) := (H.slice _).mem_iff.2 ⟨rfl, hq⟩
        rw [← (map_pairing (e (q 1))).1, List.mem_map] at hm
        obtain ⟨p, hp, hpq⟩ := hm
        obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
        refine ⟨⟨p.1.2, Ioo_subset_Icc_self ((K'.slice _).mem _ (mem_of_mem_pairing (e _) hp).2).1⟩,
          fun _ => ?_⟩
        rw [← h1, ← h2]
        exact hp
      · exact ⟨0, fun h => absurd h hq⟩
    choose μ hμ using this
    exact ⟨μ, hμ⟩
  have hβI : ∀ y : I, β y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨h0.symm.trans_le (hs.monotone y.2.1), (hs.monotone y.2.2).trans_eq h1⟩
  set Φ : I → (Fin 2 → I) → StratumLabel G := fun t => sweepDiagram a
    ((fun y => (pairing (P y) (Q (β y))).map (Prod.map (StringDiagram.mix t) id)) ∘ α t)
  set h : I → (Fin 2 → I) → Fin 2 → I := fun t q =>
    ![mixI t (q 0) (μ q), mixI t (q 1) ⟨β (q 1), hβI _⟩]
  have hkey : ∀ t q, (sweepDiagram a P q).dim < 2 → Φ t (h t q) = sweepDiagram a P q := by
    intro t q hq
    refine (((hM t).slice _).mem_iff (p := (↑(h t q 0), sweepDiagram a P q))).1 ?_ |>.1
    have : α t (h t q 1) = q 1 := hαl t (q 1)
    rw [Function.comp_apply, this]
    exact List.mem_map_of_mem (f := Prod.map (StringDiagram.mix t) id) (hμ q hq)
  have hμc := continuousOn_of_pairing H K' e hμ
  refine ⟨Φ, h, fun t => (hM t).isStringDiagram, ?_, ?_, fun q hq => ?_, ?_, fun t =>
    ⟨⟨fun q hq => (congrArg StratumLabel.dim (hkey t q hq)).trans_lt hq,
      fun q hq q' hq' hqq' => ?_, fun r hr => ?_⟩,
      hkey t⟩⟩
  · have e0 : StringDiagram.mix (0 : I) = Prod.fst := funext fun x => by simp [StringDiagram.mix]
    have e1 : ∀ y, α 0 y = y := fun y => by
      have := hαl 0 y
      rwa [e0] at this
    funext q
    simp only [Φ, sweepDiagram, Function.comp_apply, e0, e1, (map_pairing (e _)).1]
  · have e0 : StringDiagram.mix (1 : I) = Prod.snd := funext fun x => by simp [StringDiagram.mix]
    have e1 : ∀ y, β (α 1 y) = y := fun y => by
      have := hαr 1 y
      rwa [e0] at this
    funext q
    simp only [Φ, sweepDiagram, Function.comp_apply, e0, (map_pairing (e _)).2, e1]
  · funext i
    fin_cases i <;> exact Subtype.ext (by simp [h, mixI, StringDiagram.mix])
  · have hc : Continuous fun p : I × I × I => mixI p.1 p.2.1 p.2.2 :=
      Continuous.subtype_mk (by unfold StringDiagram.mix; fun_prop) _
    have h2 : Continuous fun q : I × (Fin 2 → I) => h q.1 q.2 1 := by
      have := hβ.continuous
      exact hc.comp (f := fun q : I × (Fin 2 → I) => (q.1, q.2 1, ⟨β (q.2 1), hβI _⟩)) (by fun_prop)
    have h1 : ContinuousOn (fun q : I × (Fin 2 → I) => h q.1 q.2 0)
        (univ ×ˢ {q | (sweepDiagram a P q).dim < 2}) :=
      hc.comp_continuousOn (f := fun q : I × (Fin 2 → I) => (q.1, q.2 0, μ q.2))
        (continuousOn_fst.prodMk (ContinuousOn.prodMk (by fun_prop)
          (hμc.comp continuousOn_snd fun q hq => hq.2)))
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    exacts [h1, h2.continuousOn]
  · have e1 : (q 1 : ℝ) = q' 1 := by
      rw [← hαl t (q 1), ← hαl t (q' 1)]
      exact congrArg (fun r : Fin 2 → I => α t (r 1)) hqq'
    have e1' : q 1 = q' 1 := Subtype.ext e1
    have hq := hμ q hq
    have hq' := hμ q' hq'
    rw [← e1'] at hq'
    have e0 := eq_of_mem_pairing H K' e hq hq' (fun _ _ => mix_lt_mix t.2)
      (congrArg (fun r : Fin 2 → I => (r 0 : ℝ)) hqq')
    have e0' : (q 0 : ℝ) = q' 0 := congrArg (fun p => p.1.1) e0
    funext i
    fin_cases i
    exacts [Subtype.ext e0', e1']
  · have hr : ((r 0 : ℝ), Φ t r) ∈ ((fun y => (pairing (P y) (Q (β y))).map
        (Prod.map (StringDiagram.mix t) id)) ∘ α t) (r 1) := ((hM t).slice _).mem_iff.2 ⟨rfl, hr⟩
    obtain ⟨p, hp, hpr⟩ := List.mem_map.1 hr
    have hy : α t (r 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨(hα0 t).symm.trans_le ((hαm t).monotone (r 1).2.1),
        ((hαm t).monotone (r 1).2.2).trans_eq (hα1 t)⟩
    obtain ⟨hp1, hp2⟩ := mem_of_mem_pairing (e _) hp
    set q : Fin 2 → I := ![⟨p.1.1, Ioo_subset_Icc_self ((H.slice _).mem _ hp1).1⟩, ⟨_, hy⟩]
    have hq : sweepDiagram a P q = p.2 := ((H.slice _).mem_iff.1 hp1).1
    have hqd : (sweepDiagram a P q).dim < 2 := hq ▸ ((H.slice _).mem _ hp1).2
    have := eq_of_mem_pairing H K' e (hμ q hqd) hp (F := Prod.fst) (fun _ _ h _ => h) rfl
    refine ⟨q, hqd, funext fun i => Subtype.ext ?_⟩
    fin_cases i
    · exact (congrArg (fun p => StringDiagram.mix t p.1) this).trans (Prod.mk.inj hpr).1
    · exact hαr t (r 1)

end IsSweep

/-- The strata `s` and `s'` of two segments are lines, or both times lines and the same vertex, with
as many lines below it. -/
def SamePattern (s s' : List (StratumLabel G)) : Prop :=
  (∃ u u' : List (D.D2 × ℤˣ), s = u.map .line ∧ s' = u'.map .line) ∨
    ∃ (u v u' v' : List (D.D2 × ℤˣ)) (k : StratumLabel G), s = u.map .line ++ k :: v.map .line ∧
      s' = u'.map .line ++ k :: v'.map .line ∧ u.length = u'.length

/-- The strata of such segments are determined by the lines beside them. -/
theorem SamePattern.flatMap_eq_iff {w : StratumLabel G → List (D.D2 × ℤˣ)}
    (hw : ∀ z, w (.line z) = [z]) {s s' : List (StratumLabel G)} (h : SamePattern s s') :
    s.flatMap w = s'.flatMap w ↔ s = s' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rcases h with ⟨u, u', rfl, rfl⟩ | ⟨u, v, u', v', k, rfl, rfl, hu⟩
  · rw [flatMap_line hw, flatMap_line hw] at e
    rw [e]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
      flatMap_line hw, flatMap_line hw, flatMap_line hw, flatMap_line hw] at e
    obtain ⟨rfl, e'⟩ := List.append_inj e hu
    rw [List.append_cancel_left e']

namespace IsSweep

variable {f g : SurfaceWord D a b} {P Q : ℝ → List (ℝ × StratumLabel G)}

/-- Two diagrams with the same words at the right side, and with the same vertices at the same
horizontal coordinates and in the same places, have the same labels on every vertical segment. -/
theorem labels_eq_of_pattern (H : IsSweep f g P) (K : IsSweep f g Q)
    (h : ∀ y, SamePattern ((P y).map Prod.snd) ((Q y).map Prod.snd)) (y : ℝ) :
    (P y).map Prod.snd = (Q y).map Prod.snd := by
  have hinj := List.map_injective_iff.2 fun _ _ => StratumLabel.line.inj (G := G)
  have key : ∀ y, ∀ᶠ z in 𝓝 y, (P z).map Prod.snd = (Q z).map Prod.snd ↔
      (P y).map Prod.snd = (Q y).map Prod.snd := fun y => by
    rw [← nhdsLT_sup_nhdsGE, ← Ioi_insert, nhdsWithin_insert, eventually_sup, eventually_sup]
    refine ⟨((H.eventually_labels y).2.and (K.eventually_labels y).2).mono fun z hz => ?_,
      eventually_pure.2 .rfl,
      ((H.eventually_labels y).1.and (K.eventually_labels y).1).mono fun z hz => ?_⟩ <;>
      rw [hz.1, hz.2, hinj.eq_iff, (h y).flatMap_eq_iff fun _ => rfl]
  have hS : IsClopen {y | (P y).map Prod.snd = (Q y).map Prod.snd} :=
    ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun y hy => (key y).mono fun _ hz h =>
        hy (hz.1 h)),
      isOpen_iff_eventually.2 fun y hy => (key y).mono fun z hz => hz.2 hy⟩
  exact (hS.eq_univ ⟨1, H.right.trans K.right.symm⟩).symm.subset (mem_univ y)

end IsSweep

/-- **String diagrams with the same reading are isotopic.** -/
theorem IsReading.isProgressiveIsotopic {f g : SurfaceWord D a b}
    {X : StepSequence G f g} {φ ψ : (Fin 2 → I) → StratumLabel G} (hφ : IsStringDiagram f g φ)
    (hψ : IsStringDiagram f g ψ) (hX : IsReading X φ) (hY : IsReading X ψ) :
    IsProgressiveIsotopic f g φ ψ := by
  obtain ⟨P, H, rfl⟩ := hφ.exists_isSweep
  obtain ⟨Q, K, rfl⟩ := hψ.exists_isSweep
  obtain ⟨L, hL, hLP, hXL⟩ := hX
  obtain ⟨M, hM, hMQ, hXM⟩ := hY
  have hLM := hXL.symm.trans hXM
  have hlen : L.length = M.length := by simpa using congrArg List.length hLM
  obtain ⟨Z, rfl, rfl⟩ : ∃ Z : List ((Fin 2 → I) × (Fin 2 → I)), Z.map Prod.fst = L ∧
    Z.map Prod.snd = M := ⟨L.zip M, List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge⟩
  rw [List.map_map, List.map_map, List.map_inj_left] at hLM
  rw [List.pairwise_map] at hL hM
  have hP : ∀ z ∈ Z, (sweepDiagram a P z.1).dim = 0 := fun z hz =>
    (hLP _).1 (List.mem_map_of_mem hz)
  have hQ : ∀ z ∈ Z, (sweepDiagram a Q z.2).dim = 0 := fun z hz =>
    (hMQ _).1 (List.mem_map_of_mem hz)
  have hl : ((0, 0) :: (Z.map (fun z => ((z.1 1 : ℝ), (z.2 1 : ℝ))) ++ [(1, 1)])).Pairwise
      fun p q : ℝ × ℝ => p.1 < q.1 ∧ p.2 < q.2 := by
    refine List.pairwise_cons.2 ⟨fun p hp => ?_, List.pairwise_append.2
      ⟨List.pairwise_map.2 (hL.and hM), List.pairwise_singleton _ _,
        List.forall_mem_map.2 fun z hz p hp => ?_⟩⟩
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
        exact ⟨(H.mem_Ioo_of_dim (hP z hz)).1, (K.mem_Ioo_of_dim (hQ z hz)).1⟩
      · rw [List.mem_singleton.1 hp]
        exact ⟨one_pos, one_pos⟩
    · rw [List.mem_singleton.1 hp]
      exact ⟨(H.mem_Ioo_of_dim (hP z hz)).2, (K.mem_Ioo_of_dim (hQ z hz)).2⟩
  obtain ⟨β, hβ, ⟨c, hc, hm⟩, hβl⟩ := IncreasingInterpolation.exists_increasing_through hl
  have hs := IncreasingInterpolation.strictMono_of_monotone_sub hc hm
  have h0 : β 0 = 0 := hβl (0, 0) List.mem_cons_self
  have h1 : β 1 = 1 := hβl (1, 1) (by simp)
  have hZ : ∀ z ∈ Z, β (z.1 1) = z.2 1 := fun z hz => hβl (↑(z.1 1), ↑(z.2 1))
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hz)))
  refine H.isProgressiveIsotopic K hβ hc hm h0 h1
    (H.labels_eq_of_pattern (K.comp hβ hs h0 h1) fun y => ?_)
  by_cases hy : ∃ z ∈ Z, (z.1 1 : ℝ) = y
  · obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨A, R, e, hA, hR, hcA, -⟩ := H.exists_of_vertex (hP z hz)
    obtain ⟨A', R', e', hA', hR', hcA', -⟩ := K.exists_of_vertex (hQ z hz)
    obtain ⟨u, hu⟩ := exists_lines (List.forall_mem_map.2 hA)
    obtain ⟨v, hv⟩ := exists_lines (List.forall_mem_map.2 hR)
    obtain ⟨u', hu'⟩ := exists_lines (List.forall_mem_map.2 hA')
    obtain ⟨v', hv'⟩ := exists_lines (List.forall_mem_map.2 hR')
    obtain ⟨h2, h3⟩ := Prod.mk.inj (hLM z hz)
    refine .inr ⟨u, v, u', v', sweepDiagram a P z.1, ?_, ?_, ?_⟩
    · rw [e, List.map_append, List.map_cons, hu, hv]
    · rw [hZ z hz, e', List.map_append, List.map_cons, hu', hv',
        (Prod.mk.inj h3).1]
    · have h4 := congrArg List.length hu
      have h5 := congrArg List.length hu'
      rw [List.length_map, List.length_map] at h4 h5
      rw [← h4, ← h5, ← hcA, ← hcA', h2]
  · obtain ⟨u, hu⟩ := exists_lines (H.dim_eq_one (y := y) fun q hq hqy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((hLP q).2 hq)
      exact hy ⟨z, hz, hqy⟩)
    obtain ⟨u', hu'⟩ := exists_lines (K.dim_eq_one (y := β y) fun q hq hqy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((hMQ q).2 hq)
      exact hy ⟨z, hz, hs.injective ((hZ z hz).trans hqy)⟩)
    exact .inl ⟨u, u', hu, hu'⟩

end DefectTQFT.StringDiagram
