import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.CobordismSingularities.Structured.Stratum
import Mathlib.Topology.DiscreteSubset

/-!
# The labels of a stratum are finitely many

In a family of bordisms, over every parameter, one compact set meets every part that is open and
closed in it and not empty.  For such a part take the least direction in which it has a point
inside a cut interval: cut down to that interval it lies over all boxes in the coordinates from
that direction on, the earlier ones staying between the first and the last interval.  If there is no
such direction it is proper and submersive over the parameters.  So a locally constant function on a
family takes finitely many values, each over every parameter, and the strata over a discrete space
of labels finitely many labels, which restriction along maps of simplices keeps.

## Main results

* `HigherBord.PBordSimplex.exists_isCompact_meets`: the compact set.
* `CobordismSingularities.Extend.finite_labels`: the labels of a stratum are finitely many.
* `CobordismSingularities.Extend.image_proj_map_preimage`: pullbacks have the same labels.
-/

open Bundle Filter Set HigherBord Topology

namespace HigherBord.PBordSimplex

variable {r n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)

/-- An open and closed part of a family is a family. -/
theorem exists_clopenPart {A : Set σ.M} (hA : IsClopen A) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ τ.M = Subtype.val '' A := by
  obtain ⟨C, hC, hCA⟩ := isClosed_induced_iff.1 hA.1
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.1 hA.2
  obtain ⟨W, hW, hWO⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hO
  have heC : Subtype.val '' A = σ.M ∩ C := by
    rw [← hCA, Subtype.image_preimage_coe]
  have heO : Subtype.val '' A = σ.M ∩ O := by
    rw [← hOA, Subtype.image_preimage_coe]
  have hsub : Subtype.val '' A ⊆ σ.M := heC ▸ inter_subset_left
  have hloc : ∀ x ∈ Subtype.val '' A, x.toAmbient ∈ W ∧
      Total.toAmbient '' σ.M ∩ W = Total.toAmbient '' (Subtype.val '' A) ∩ W := fun x hx => by
    refine ⟨(Set.ext_iff.1 hWO x).2 (heO.subset hx).2, Set.ext fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
      exact ⟨⟨y, heO.superset ⟨hy, (Set.ext_iff.1 hWO y).1 hyW⟩, rfl⟩, hyW⟩
    · exact fun h => ⟨image_mono hsub h.1, h.2⟩
  exact ⟨{
    I := σ.I
    M := Subtype.val '' A
    subset_box := fun x hx => σ.subset_box x (hsub hx)
    isBounded := σ.isBounded.subset (image_mono hsub)
    isClosed := fun x hx hbox => by
      have h1 : x ∈ σ.M := σ.isClosed x (closure_mono hsub hx) hbox
      exact heC.superset ⟨h1, closure_minimal (heC.subset.trans inter_subset_right) hC hx⟩
    proper := fun K hK hKc => by
      rw [heC, inter_right_comm]
      exact (σ.proper K hK hKc).inter_right hC
    submersion := fun x hx => (σ.submersion x (hsub hx)).congr_inter hW (hloc x hx).1 (hloc x hx).2
    cut_submersive := fun i j x hx h1 h2 =>
      (σ.cut_submersive i j x (hsub hx) h1 h2).congr_inter hW (hloc x hx).1 (hloc x hx).2 },
    rfl, rfl⟩

/-- Near each of its points a family lies over a neighbourhood of the parameter. -/
theorem image_param_mem_nhds {x : Total r d l} (hx : x ∈ σ.M) :
    (fun x : Total r d l => x.2.2) '' σ.M ∈ 𝓝 x.2.2 := by
  obtain ⟨-, c, F, -, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := σ.submersion x hx
  let χ := Ambient.simplexChart r d l
  have hΦ : HasStrictFDerivAt (fun e : Ambient r d l => (F e, χ e))
      ((fderiv ℝ F (Total.toAmbient x)).prod χ) (Total.toAmbient x) :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk χ.hasStrictFDerivAt
  have hrange : ((fderiv ℝ F (Total.toAmbient x)).prod χ).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, y⟩ -
    obtain ⟨e₁, he₁⟩ := hsurj u
    let h : Fin (l + 1) → ℝ := Fin.lastCases (-∑ i, (y i - χ e₁ i)) fun i => y i - χ e₁ i
    have hh : h ∈ simplexDirection l := by
      rw [mem_simplexDirection, Fin.sum_univ_castSucc]
      simp [h]
    obtain ⟨e₂, he₂, hpe₂⟩ := hT h hh
    refine ⟨e₁ + e₂, Prod.ext ?_ (funext fun i => ?_)⟩
    · change fderiv ℝ F (Total.toAmbient x) (e₁ + e₂) = u
      rw [map_add, he₁, he₂, add_zero]
    · have hi : e₂.2.2 (Fin.castSucc i) = y i - χ e₁ i :=
        (congrFun hpe₂ (Fin.castSucc i)).trans (by simp [h])
      change e₁.2.2 (Fin.castSucc i) + e₂.2.2 (Fin.castSucc i) = y i
      rw [hi, Ambient.simplexChart_apply]
      ring
  have hFx : F (Total.toAmbient x) = 0 :=
    ((Set.ext_iff.1 hMU (Total.toAmbient x)).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hU' : (fun e : Ambient r d l => (F e, χ e)) '' U ∈ 𝓝 (F x.toAmbient, χ x.toAmbient) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact Filter.image_mem_map (hU.mem_nhds hxU)
  have hg : Continuous fun s : ExtSimplex l => ((0 : Fin c → ℝ), fun i : Fin l => s.1 i.castSucc) :=
    continuous_const.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_subtype_val)
  have hgx : ((0 : Fin c → ℝ), fun i : Fin l => x.2.2.1 i.castSucc) =
      (F x.toAmbient, χ x.toAmbient) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := x.2.2) (by rw [hgx]; exact hU')]
    with s hs
  obtain ⟨e, heU, heq⟩ := hs
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst heq, heU⟩).1
  exact ⟨y, hy, ExtSimplex.ext_castSucc fun i => congrFun (congrArg Prod.snd heq) i⟩

/-- A family over compact windows inside the boxes lies over every parameter, unless it is
empty. -/
theorem exists_mem_param (hne : σ.M.Nonempty)
    (hwin : ∀ x ∈ σ.M, ∀ i, (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧
      x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2) (s : ExtSimplex l) :
    ∃ x ∈ σ.M, x.2.2 = s := by
  let P : Set (ExtSimplex l) := (fun x : Total r d l => x.2.2) '' σ.M
  suffices h : P = univ from (h.symm ▸ mem_univ s : s ∈ P)
  have := ExtSimplex.preconnectedSpace l
  refine IsClopen.eq_univ ⟨isClosed_iff_clusterPt.2 fun s₀ hs₀ => ?_, ?_⟩ (hne.image _)
  · obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.1 (mem_closure_iff_clusterPt.2 hs₀)
    choose x hx hxu using hu
    let fill : (Fin d → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l := fun z =>
      (fun i => (1 - z.1 i) * (σ.I i).b 0 z.2 + z.1 i * (σ.I i).a (Fin.last (k i)) z.2, z.2)
    have hfill : Continuous fill :=
      (continuous_pi fun i => ((continuous_const.sub
        ((continuous_apply i).comp continuous_fst)).mul
          (((σ.I i).continuous_b 0).comp continuous_snd)).add
        (((continuous_apply i).comp continuous_fst).mul
          (((σ.I i).continuous_a _).comp continuous_snd))).prodMk continuous_snd
    let S : Set (ExtSimplex l) := insert s₀ (range u)
    have hle : ∀ p ∈ S, ∀ i, (σ.I i).b 0 p ≤ (σ.I i).a (Fin.last (k i)) p := fun p hp i => by
      have hj : ∀ j, (σ.I i).b 0 (u j) ≤ (σ.I i).a (Fin.last (k i)) (u j) := fun j => by
        rw [← hxu j]
        exact (hwin _ (hx j) i).1.trans (hwin _ (hx j) i).2
      rcases hp with rfl | ⟨j, rfl⟩
      · exact le_of_tendsto_of_tendsto' ((((σ.I i).continuous_b 0).tendsto _).comp hus)
          ((((σ.I i).continuous_a _).tendsto _).comp hus) hj
      · exact hj j
    let C := fill '' ((univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) ×ˢ S)
    have hC : IsCompact C :=
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod hus.isCompact_insert_range).image hfill
    have hCbox : C ⊆ boxFamily σ.I := by
      rintro _ ⟨⟨z, p⟩, ⟨hz, hp⟩, rfl⟩ i
      have h1 := hle p hp i
      have h2 := (σ.I i).lt 0 p
      have h3 := (σ.I i).lt (Fin.last (k i)) p
      have h4 := hz i (mem_univ i)
      change (σ.I i).a 0 p < (1 - z i) * (σ.I i).b 0 p + z i * (σ.I i).a (Fin.last (k i)) p ∧
        (1 - z i) * (σ.I i).b 0 p + z i * (σ.I i).a (Fin.last (k i)) p <
          (σ.I i).b (Fin.last (k i)) p
      constructor
      · nlinarith [mul_nonneg h4.1 (sub_nonneg.2 h1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h4.2) (sub_nonneg.2 h1)]
    have hxC : ∀ j, (x j).2 ∈ C := fun j => by
      have hθ : ∀ i, ∃ θ ∈ Icc (0 : ℝ) 1, (x j).2.1 i =
          (1 - θ) * (σ.I i).b 0 (x j).2.2 + θ * (σ.I i).a (Fin.last (k i)) (x j).2.2 := fun i => by
        have h := hwin _ (hx j) i
        obtain ⟨θ, hθ, he⟩ := (segment_eq_image ℝ ((σ.I i).b 0 (x j).2.2)
          ((σ.I i).a (Fin.last (k i)) (x j).2.2)).subset
            ((segment_eq_Icc (h.1.trans h.2)).symm.subset h)
        exact ⟨θ, hθ, by simpa using he.symm⟩
      choose θ hθ hθe using hθ
      exact ⟨(θ, (x j).2.2), ⟨fun i _ => hθ i, Or.inr ⟨j, (hxu j).symm⟩⟩,
        Prod.ext (funext fun i => (hθe i).symm) rfl⟩
    have hcl : IsClosed ((fun x : Total r d l => x.2.2) '' (σ.M ∩ Prod.snd ⁻¹' C)) :=
      ((σ.proper C hCbox hC).image (continuous_snd.comp continuous_snd)).isClosed
    obtain ⟨y, ⟨hy, -⟩, hys⟩ := hcl.mem_of_tendsto hus
      (Eventually.of_forall fun j => ⟨x j, ⟨hx j, hxC j⟩, hxu j⟩)
    exact ⟨y, hy, hys⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    exact σ.image_param_mem_nhds hx

/-- The compact windows over one parameter: between the first and the last interval and the
midpoints of the boxes and of the intervals. -/
noncomputable def labelWindow (i : Fin d) (s : ExtSimplex l) : Set ℝ :=
  Icc ((σ.I i).b 0 s) ((σ.I i).a (Fin.last (k i)) s) ∪
    insert (((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2)
      (range fun j => ((σ.I i).a j s + (σ.I i).b j s) / 2)

/-- **Over each parameter one compact set meets every open and closed part of a family that is
not empty.** -/
theorem exists_isCompact_meets (s₀ : ExtSimplex l) :
    ∃ C ⊆ σ.M ∩ {x | x.2.2 = s₀}, IsCompact C ∧
      ∀ A : Set σ.M, IsClopen A → A.Nonempty → ∃ x ∈ A, x.1 ∈ C := by
  let Q : Set ((Fin d → ℝ) × ExtSimplex l) :=
    (univ.pi fun i => σ.labelWindow i s₀) ×ˢ {s₀}
  have hQc : IsCompact Q := (isCompact_univ_pi fun i =>
    isCompact_Icc.union ((finite_range _).insert _).isCompact).prod isCompact_singleton
  have hQ : Q ⊆ boxFamily σ.I := by
    rintro ⟨t, s⟩ ⟨ht, rfl : s = s₀⟩ i
    have hlt := fun j => (σ.I i).lt j s
    have ha := fun j => (σ.I i).a_mono 0 j (Fin.zero_le _) s
    have hb := fun j => (σ.I i).b_mono j _ (Fin.le_last j) s
    have hab : (σ.I i).a 0 s < (σ.I i).b (Fin.last (k i)) s :=
      (hlt 0).trans_le (hb 0)
    change (σ.I i).a 0 s < t i ∧ t i < (σ.I i).b (Fin.last (k i)) s
    rcases ht i (mem_univ i) with h | h | ⟨j, h⟩
    · exact ⟨(hlt 0).trans_le h.1, h.2.trans_lt (hlt _)⟩
    · replace h : t i = _ := h
      rw [h]
      exact ⟨by linarith, by linarith⟩
    · replace h : _ = t i := h
      rw [← h]
      exact ⟨by linarith [hlt j, ha j], by linarith [hlt j, hb j]⟩
  refine ⟨σ.M ∩ Prod.snd ⁻¹' Q, fun x hx => ⟨hx.1, hx.2.2⟩, σ.proper Q hQ hQc,
    fun A hA hAne => ?_⟩
  obtain ⟨τ, hτI, hτM⟩ := σ.exists_clopenPart hA
  suffices h : ∃ x ∈ τ.M, x.2 ∈ Q by
    obtain ⟨x, hx, hxQ⟩ := h
    obtain ⟨y, hy, rfl⟩ := hτM.subset hx
    exact ⟨y, hy, y.2, hxQ⟩
  classical
  let Inner : Fin d → Prop := fun i => ∃ x ∈ τ.M, ∃ j,
    (σ.I i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b j x.2.2
  have hwin : ∀ i, ¬Inner i → ∀ x ∈ τ.M,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2 :=
      fun i hi x hx => by
    have hbox := τ.subset_box x hx i
    rw [hτI] at hbox
    constructor <;> by_contra hlt <;>
      [exact hi ⟨x, hx, 0, hbox.1, not_le.1 hlt⟩;
        exact hi ⟨x, hx, Fin.last _, not_le.1 hlt, hbox.2⟩]
  by_cases hin : ∃ i, Inner i
  · obtain ⟨i₀, ⟨x₁, hx₁, j, hj⟩, hmin⟩ := WellFounded.has_min wellFounded_lt {i | Inner i} hin
    let k' : Fin d → ℕ := Function.update k i₀ 0
    let g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1) := fun i =>
      if h : i = i₀ then OrderHom.const _ (Fin.cast (by rw [h]) j)
      else ⟨Fin.cast (by rw [show k' i = k i from Function.update_of_ne h _ _]), fun _ _ h => h⟩
    have hend : ∀ i, i ≠ i₀ → ∀ s,
        ((σ.I i).reindex (g i)).a 0 s = (σ.I i).a 0 s ∧
        ((σ.I i).reindex (g i)).b 0 s = (σ.I i).b 0 s ∧
        ((σ.I i).reindex (g i)).a (Fin.last (k' i)) s = (σ.I i).a (Fin.last (k i)) s ∧
        ((σ.I i).reindex (g i)).b (Fin.last (k' i)) s = (σ.I i).b (Fin.last (k i)) s :=
        fun i hi s => by
      have h0 : g i 0 = 0 := Fin.ext (by
        simp only [g, dif_neg hi]
        rfl)
      have hl : g i (Fin.last _) = Fin.last _ := Fin.ext (by
        simp only [g, dif_neg hi]
        exact Function.update_of_ne hi 0 k)
      simp only [IntSimplex.reindex, h0, hl, and_self]
    have hend₀ : ∀ u s, ((σ.I i₀).reindex (g i₀)).a u s = (σ.I i₀).a j s ∧
        ((σ.I i₀).reindex (g i₀)).b u s = (σ.I i₀).b j s := fun u s => by
      simp [IntSimplex.reindex, g]
    let τ' := τ.reindex g
    have hI' : τ'.I = fun i => (σ.I i).reindex (g i) := by
      show (fun i => (τ.I i).reindex (g i)) = _
      rw [hτI]
    have hx₁' : x₁ ∈ τ'.M := by
      refine ⟨hx₁, fun i => ?_⟩
      rw [hτI]
      by_cases hi : i = i₀
      · subst hi
        rw [(hend₀ _ _).1, (hend₀ _ _).2]
        exact hj
      · rw [(hend i hi _).1, (hend i hi _).2.2.2]
        have := τ.subset_box x₁ hx₁ i
        rwa [hτI] at this
    let t₀ : Fin d → ℝ := fun i => if i = i₀ then ((σ.I i₀).a j s₀ + (σ.I i₀).b j s₀) / 2
      else ((σ.I i).a 0 s₀ + (σ.I i).b (Fin.last (k i)) s₀) / 2
    have hq : (t₀, s₀) ∈ boxFamily τ'.I := fun i => by
      rw [hI']
      by_cases hi : i = i₀
      · subst hi
        have := (σ.I i).lt j s₀
        simp only [t₀, if_pos, (hend₀ _ _).1, (hend₀ _ _).2]
        constructor <;> linarith
      · have := ((σ.I i).lt 0 s₀).trans_le
          ((σ.I i).b_mono 0 (Fin.last (k i)) (Fin.zero_le _) s₀)
        simp only [t₀, if_neg hi, (hend i hi _).1, (hend i hi _).2.2.2]
        constructor <;> linarith
    have hmem : ∀ x ∈ τ'.M, ∃ u, (τ'.I i₀).a u x.2.2 ≤ x.2.1 i₀ ∧
        x.2.1 i₀ ≤ (τ'.I i₀).b u x.2.2 := fun x hx => by
      have hb := τ'.subset_box x hx i₀
      rw [hI'] at hb ⊢
      rw [(hend₀ _ _).1, (hend₀ _ _).2] at hb
      refine ⟨0, ?_⟩
      rw [(hend₀ _ _).1, (hend₀ _ _).2]
      exact ⟨hb.1.le, hb.2.le⟩
    have hout : ∀ x ∈ τ'.M, ∀ i < i₀, (τ'.I i).b 0 x.2.2 ≤ x.2.1 i ∧
        x.2.1 i ≤ (τ'.I i).a (Fin.last (k' i)) x.2.2 := fun x hx i hi => by
      rw [hI', (hend i hi.ne _).2.1, (hend i hi.ne _).2.2.1]
      exact hwin i (fun h => hmin i h hi) x hx.1
    rcases τ'.eq_empty_or_image_upperCoords_eq i₀ hmem hout with h | h
    · exact absurd hx₁' (h ▸ notMem_empty _)
    · obtain ⟨x, hx, he⟩ := h.superset (mem_image_of_mem _ hq)
      have hs : x.2.2 = s₀ := (congrArg Prod.snd he :)
      refine ⟨x, hx.1, fun i _ => ?_, hs⟩
      by_cases hi : i₀ ≤ i
      · have ht : x.2.1 i = t₀ i := congrFun (congrArg Prod.fst he) ⟨i, hi⟩
        rw [ht]
        simp only [t₀]
        split_ifs with hii
        · subst hii
          exact Or.inr (Or.inr ⟨j, rfl⟩)
        · exact Or.inr (Or.inl rfl)
      · have := hwin i (fun h => hmin i h (not_le.1 hi)) x hx.1
        rw [hs] at this
        exact Or.inl this
  · have hτne : τ.M.Nonempty := by
      rw [hτM]
      exact hAne.image _
    obtain ⟨x, hx, hs⟩ := τ.exists_mem_param hτne (fun x hx i => by
      rw [hτI]
      exact hwin i (fun h => hin ⟨i, h⟩) x hx) s₀
    refine ⟨x, hx, fun i _ => ?_, hs⟩
    have := hwin i (fun h => hin ⟨i, h⟩) x hx
    rw [hs] at this
    exact Or.inl this

/-- A locally constant function on a family takes finitely many values. -/
theorem finite_range_of_isLocallyConstant {Y : Type*} {f : σ.M → Y} (hf : IsLocallyConstant f) :
    (range f).Finite := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  obtain ⟨C, hCM, hC, hmeet⟩ := σ.exists_isCompact_meets (ExtSimplex.vertex 0)
  have hC' : IsCompact (Subtype.val ⁻¹' C : Set σ.M) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (hCM.trans inter_subset_left)]
    exact hC
  refine ((hC'.image hf.continuous).finite_of_discrete).subset ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx, hxC⟩ := hmeet (f ⁻¹' {f y}) (hf.isClopen_fiber _) ⟨y, rfl⟩
  exact ⟨x, hxC, hx⟩

/-- A locally constant function on a family takes each of its values over every parameter. -/
theorem exists_eq_of_isLocallyConstant {Y : Type*} {f : σ.M → Y} (hf : IsLocallyConstant f)
    (y : σ.M) (s : ExtSimplex l) : ∃ x : σ.M, x.1.2.2 = s ∧ f x = f y := by
  obtain ⟨C, hCM, -, hmeet⟩ := σ.exists_isCompact_meets s
  obtain ⟨x, hx, hxC⟩ := hmeet (f ⁻¹' {f y}) (hf.isClopen_fiber _) ⟨y, rfl⟩
  exact ⟨x, (hCM hxC).2, hx⟩

end HigherBord.PBordSimplex

namespace CobordismSingularities.Extend

variable {n j c l m : ℕ} {K : Fin n → ℕ} {B : Type} [TopologicalSpace B] [DiscreteTopology B]
  {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E]

/-- The label at the folded point is a locally constant function on the double which gives the
labels of the graph, each at a point of the graph over the folded one. -/
theorem exists_label {r : ℕ} {σ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G) :
    ∃ L : σ.M → B, IsLocallyConstant L ∧ (∀ z ∈ G, ∃ y, L y = z.2.proj) ∧
      ∀ x, ∃ z ∈ G, z.1.1.2 = x.1.2 ∧ z.2.proj = L x := by
  obtain ⟨F, hF, hlin, rfl⟩ := hG
  let q₀ : σ.M → cornerBundle σ.M c := fun x =>
    ⟨(Excision.foldPoint c x.1, 0), ⟨(Excision.foldPoint_mem hsym x.2).1, Submodule.zero_mem _⟩,
      (Excision.foldPoint_mem hsym x.2).2⟩
  have hL : Continuous fun x => (F (q₀ x)).proj := (FiberBundle.continuous_proj _ E).comp
    (hF.comp ((((Excision.continuous_foldPoint c).comp continuous_subtype_val).prodMk
      continuous_const).subtype_mk _))
  refine ⟨_, (IsLocallyConstant.iff_continuous _).2 hL, ?_, fun x => ⟨_, ⟨q₀ x, rfl⟩, rfl, rfl⟩⟩
  rintro _ ⟨q, rfl⟩
  refine ⟨⟨q.1.1, q.2.1.1⟩, ?_⟩
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have hfix : Excision.foldPoint c q.1.1 = q.1.1 := Prod.ext (funext fun p => by
    simp only [Excision.foldPoint]
    split_ifs with hp
    exacts [abs_of_nonneg (q.2.2 p hp), rfl]) rfl
  show (F (q₀ _)).proj = (F q).proj
  rw [he (q₀ _) hfix, he q rfl]

/-- **A stratum over a discrete space of labels takes finitely many labels.** -/
theorem finite_labels {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (β : Fin m) :
    ((fun z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l => z.2.proj) '' G β).Finite := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨L, hL, hsub, -⟩ := exists_label (hσ β).2.1 (hσ β).2.2
  refine ((σ β).finite_range_of_isLocallyConstant hL).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hsub z hz

/-- **Every label of a stratum is met over every parameter**: the pullbacks of the stratum along
maps of extended simplices have the same labels. -/
theorem image_proj_map_preimage {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (β : Fin m) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l' => z.2.proj) ''
        (GraphInf.map f ⁻¹' G β) =
      (fun z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l => z.2.proj) '' G β := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨L, hL, hsub, hpt⟩ := exists_label (hσ β).2.1 (hσ β).2.2
  obtain ⟨y, hy⟩ := hsub z hz
  obtain ⟨x, hxs, hxL⟩ :=
    (σ β).exists_eq_of_isLocallyConstant hL y (ExtSimplex.map f (ExtSimplex.vertex 0))
  obtain ⟨w, hw, hwt, hwL⟩ := hpt x
  refine ⟨(((w.1.1.1, (w.1.1.2.1, ExtSimplex.vertex 0)), w.1.2), w.2), ?_,
    (hwL.trans hxL).trans hy⟩
  have he : GraphInf.map f (((w.1.1.1, (w.1.1.2.1, ExtSimplex.vertex 0)), w.1.2), w.2) = w :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl
      ((congrArg Prod.snd hwt :).trans hxs).symm)) rfl) rfl
  show GraphInf.map f _ ∈ G β
  rw [he]
  exact hw

end CobordismSingularities.Extend
