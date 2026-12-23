/-
Separating twists of a connected compact surface lie in its Torelli group.
-/
import Canon.Surface.SeparatingTwist
import Canon.Surface.TorelliGroup
import Canon.Surface.Torelli
import Canon.Lemmas.Surface.SeparatingTwist
import Canon.Lemmas.Surface.AnnulusDualMap
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Separating twists and the Torelli group

On a connected surface the core of an embedded annulus which disconnects it extends the height
of the annulus to a function on the whole surface that takes values in `[0, 1]` only on the
annulus.  So the twist of the annulus is the identity on first homology.

## Main results

* `FiniteTypeFoundations.exists_height_of_separating`: the height function.
* `FiniteTypeFoundations.separatingTwistSubgroup_le_torelliGroup`: the inclusion.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace CategoryTheory AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An embedded annulus whose core disconnects a connected metrisable surface has a continuous
height on the whole surface, with values in `[0, 1]` only on the annulus. -/
theorem exists_height_of_separating [MetrizableSpace S] [ConnectedSpace S]
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hsep : ¬ _root_.IsPreconnected (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ) :
    ∃ h : S → ℝ, Continuous h ∧ (∀ p, h (e p) = p.2) ∧
      ∀ x, h x ∈ Icc (0 : ℝ) 1 → x ∈ range e := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric S
  let ht : Circle × Icc (0 : ℝ) 1 → ℝ := fun p => p.2
  have hht : Continuous ht := continuous_subtype_val.comp continuous_snd
  set c := e '' {p | (p.2 : ℝ) = 1 / 2}
  set W := e '' {p | 0 < ht p ∧ ht p < 1}
  have hR : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have hc : IsClosed c :=
    ((isClosed_eq hht continuous_const).isCompact.image he.continuous).isClosed
  have hW : IsOpen W := Surface.isOpen_image_annulus_band hsm hbij
    ((isOpen_lt continuous_const hht).inter (isOpen_lt hht continuous_const)) fun p hp => hp
  have hcW : c ⊆ W := image_mono fun p (hp : ht p = 1 / 2) => by
    rw [mem_ofPred_eq, hp]; norm_num
  have hcR : c ⊆ range e := image_subset_range _ _
  -- the two halves of the annulus
  have hband : ∀ T : Set ℝ, _root_.IsPreconnected T → T ⊆ Icc (0 : ℝ) 1 → (1 / 2 : ℝ) ∉ T →
      _root_.IsPreconnected (e '' {p | ht p ∈ T}) ∧ e '' {p | ht p ∈ T} ⊆ cᶜ := by
    intro T hT hT' hh
    refine ⟨_root_.IsPreconnected.image ?_ _ he.continuous.continuousOn, ?_⟩
    · have hu : _root_.IsPreconnected {u : Icc (0 : ℝ) 1 | (u : ℝ) ∈ T} := by
        refine (IsInducing.subtypeVal (t := Icc (0 : ℝ) 1)).isPreconnected_image.1 ?_
        convert hT using 1
        ext u
        exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hu => ⟨⟨u, hT' hu⟩, hu, rfl⟩⟩
      simpa [Set.univ_prod, ht] using (isPreconnected_univ (α := Circle)).prod hu
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqe⟩
      rw [he.injective hqe] at hq
      exact hh ((show ht p = 1 / 2 from hq) ▸ hp)
  obtain ⟨hL, hLc⟩ := hband (Ico (0 : ℝ) (1 / 2)) isPreconnected_Ico
    (fun u hu => ⟨hu.1, by linarith [hu.2]⟩) (by simp)
  obtain ⟨hM, hMc⟩ := hband (Ioc (1 / 2 : ℝ) 1) isPreconnected_Ioc
    (fun u hu => ⟨by linarith [hu.1], hu.2⟩) (by simp)
  set L := e '' {p | ht p ∈ Ico (0 : ℝ) (1 / 2)}
  set M := e '' {p | ht p ∈ Ioc (1 / 2 : ℝ) 1}
  -- both halves cannot lie on one side of the core
  have key : ∀ A B : Set S, IsOpen A → IsOpen B → cᶜ ⊆ A ∪ B → (cᶜ ∩ B).Nonempty →
      cᶜ ∩ (A ∩ B) = ∅ → L ⊆ A → ¬ M ⊆ A := by
    intro A B hA hB hAB hne hd hLA hMA
    have hclosed : IsClosed (cᶜ ∩ B) := by
      rw [show cᶜ ∩ B = ((cᶜ ∩ A) ∪ W)ᶜ from ?_]
      · exact ((hc.isOpen_compl.inter hA).union hW).isClosed_compl
      ext x
      simp only [mem_compl_iff, mem_union, mem_inter_iff, not_or]
      refine ⟨fun hx => ⟨fun hxA => ?_, ?_⟩, fun hx => ?_⟩
      · exact eq_empty_iff_forall_notMem.1 hd x ⟨hx.1, hxA.2, hx.2⟩
      · rintro ⟨p, hp, rfl⟩
        rcases lt_trichotomy (ht p) (1 / 2) with hl | hl | hl
        · exact eq_empty_iff_forall_notMem.1 hd _ ⟨hx.1, hLA ⟨p, ⟨hp.1.le, hl⟩, rfl⟩, hx.2⟩
        · exact hx.1 ⟨p, hl, rfl⟩
        · exact eq_empty_iff_forall_notMem.1 hd _ ⟨hx.1, hMA ⟨p, ⟨hl, hp.2.le⟩, rfl⟩, hx.2⟩
      · have hxc : x ∉ c := fun h => hx.2 (hcW h)
        exact ⟨hxc, (hAB hxc).resolve_left fun h => hx.1 ⟨hxc, h⟩⟩
    rcases isClopen_iff.1 ⟨hclosed, hc.isOpen_compl.inter hB⟩ with h | h
    · exact hne.ne_empty h
    · have hp : e (1, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ cᶜ ∩ B := h ▸ mem_univ _
      exact hp.1 ⟨_, rfl, rfl⟩
  rw [_root_.IsPreconnected] at hsep
  push Not at hsep
  obtain ⟨U, V, hU, hV, hcov, hUne, hVne, hd⟩ := hsep
  have hside : ∀ T : Set S, _root_.IsPreconnected T → T ⊆ cᶜ → T ⊆ U ∨ T ⊆ V := by
    refine fun T hT hTc => or_iff_not_imp_left.2 fun hTU x hx => ?_
    by_contra hxV
    obtain ⟨y, hy, hyU⟩ := not_subset.1 hTU
    obtain ⟨z, hz, hzU, hzV⟩ := hT U V hU hV (hTc.trans hcov)
      ⟨x, hx, (hcov (hTc hx)).resolve_right hxV⟩ ⟨y, hy, (hcov (hTc hy)).resolve_left hyU⟩
    exact eq_empty_iff_forall_notMem.1 hd z ⟨hTc hz, hzU, hzV⟩
  obtain ⟨A, B, hA, hB, hAB, hd, hLA, hMB⟩ : ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧
      cᶜ ⊆ A ∪ B ∧ cᶜ ∩ (A ∩ B) = ∅ ∧ L ⊆ A ∧ M ⊆ B := by
    have hd' : cᶜ ∩ (V ∩ U) = ∅ := by rwa [inter_comm V U]
    have hcov' : cᶜ ⊆ V ∪ U := by rwa [union_comm]
    rcases hside L hL hLc with h | h <;> rcases hside M hM hMc with h' | h'
    · exact (key U V hU hV hcov hVne hd h h').elim
    · exact ⟨U, V, hU, hV, hcov, hd, h, h'⟩
    · exact ⟨V, U, hV, hU, hcov', hd', h, h'⟩
    · exact (key V U hV hU hcov' hUne hd' h h').elim
  have hnot : ∀ x ∉ c, x ∈ A → x ∉ B := fun x hx h1 h2 =>
    eq_empty_iff_forall_notMem.1 hd x ⟨hx, h1, h2⟩
  -- the height on the annulus and the constant values outside
  let h₀ : S → ℝ := fun x =>
    if hx : x ∈ range e then ht hx.choose else if x ∈ A then 0 else 1
  have hh₀ : ∀ p, h₀ (e p) = ht p := fun p => by
    simp only [h₀, dif_pos (mem_range_self p)]
    rw [he.injective (mem_range_self (f := e) p).choose_spec]
  have hcont₀ : Continuous h₀ := by
    rw [← continuousOn_univ, show (univ : Set S) =
      range e ∪ ((W ∪ (cᶜ ∩ B))ᶜ ∪ (W ∪ (cᶜ ∩ A))ᶜ) from ?_]
    · refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed
        (continuousOn_const (c := (0 : ℝ)) |>.congr ?_) (continuousOn_const (c := (1 : ℝ)) |>.congr ?_)
        (hW.union (hc.isOpen_compl.inter hB)).isClosed_compl
        (hW.union (hc.isOpen_compl.inter hA)).isClosed_compl) hR
        ((hW.union (hc.isOpen_compl.inter hB)).isClosed_compl.union
        (hW.union (hc.isOpen_compl.inter hA)).isClosed_compl)
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (hht.comp he.toHomeomorph.symm.continuous).congr fun x => ?_
        obtain ⟨_, p, rfl⟩ := x
        exact (congrArg ht (he.toHomeomorph.symm_apply_apply p)).trans (hh₀ p).symm
      · intro x hx
        simp only [mem_compl_iff, mem_union, mem_inter_iff, not_or, not_and] at hx
        have hxc : x ∉ c := fun h => hx.1 (hcW h)
        have hxB := hx.2 hxc
        by_cases hxR : x ∈ range e
        · obtain ⟨p, rfl⟩ := hxR
          rw [hh₀]
          rcases p.2.2.1.eq_or_lt with h0 | h0
          · exact h0.symm
          · refine (hxB (hMB ⟨p, ⟨?_, p.2.2.2⟩, rfl⟩)).elim
            rcases p.2.2.2.eq_or_lt with h1 | h1
            · change _ < ht p
              rw [show ht p = 1 from h1]; norm_num
            · exact (hx.1 ⟨p, ⟨h0, h1⟩, rfl⟩).elim
        · simp only [h₀, dif_neg hxR, if_pos ((hAB hxc).resolve_right hxB)]
      · intro x hx
        simp only [mem_compl_iff, mem_union, mem_inter_iff, not_or, not_and] at hx
        have hxc : x ∉ c := fun h => hx.1 (hcW h)
        have hxA := hx.2 hxc
        by_cases hxR : x ∈ range e
        · obtain ⟨p, rfl⟩ := hxR
          rw [hh₀]
          rcases p.2.2.2.eq_or_lt with h1 | h1
          · exact h1
          · refine (hxA (hLA ⟨p, ⟨p.2.2.1, ?_⟩, rfl⟩)).elim
            rcases p.2.2.1.eq_or_lt with h0 | h0
            · change ht p < _
              rw [show ht p = 0 from h0.symm]; norm_num
            · exact (hx.1 ⟨p, ⟨h0, h1⟩, rfl⟩).elim
        · simp only [h₀, dif_neg hxR, if_neg hxA]
    · refine (eq_univ_of_forall fun x => ?_).symm
      by_cases hxR : x ∈ range e
      · exact Or.inl hxR
      · have hxc : x ∉ c := fun h => hxR (hcR h)
        have hxW : x ∉ W := fun h => hxR (image_subset_range _ _ h)
        rcases hAB hxc with h | h
        · exact Or.inr (Or.inl fun h' => h'.elim hxW fun h' => hnot x hxc h h'.2)
        · exact Or.inr (Or.inr fun h' => h'.elim hxW fun h' => hnot x hxc h'.2 h)
  set d := fun x : S => Metric.infDist x (range e)
  refine ⟨fun x => h₀ x + (2 * h₀ x - 1) * d x, hcont₀.add
    (((continuous_const.mul hcont₀).sub continuous_const).mul
      (Metric.continuous_infDist_pt _)), fun p => ?_, fun x hx => ?_⟩
  · simp [d, hh₀, ht, Metric.infDist_zero_of_mem (mem_range_self (f := e) p)]
  · by_contra hxR
    have hpos : 0 < d x := (hR.notMem_iff_infDist_pos (range_nonempty _)).1 hxR
    simp only [h₀, dif_neg hxR] at hx
    split_ifs at hx <;> linarith [hx.1, hx.2]

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism acting trivially on the homology of the complement of no points has its
class in the Torelli group. -/
theorem mk_mem_torelliGroup_of_homologyAction_eq_id {o : Manifold.Orientation I S}
    (f : Surface.diffeoGroup o (∅ : Set S)) (hf : Surface.homologyAction o ∅ f = 𝟙 _) :
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.torelliGroup o := by
  let i : TopCat.of ↥(∅ : Set S)ᶜ ≅ TopCat.of S :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ S))
  have hsq : TopCat.ofHom (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2) ≫ i.hom =
      i.hom ≫ TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) := rfl
  have h := congrArg Surface.torelliGroup.homology.map hsq
  rw [Functor.map_comp, Functor.map_comp,
    show Surface.torelliGroup.homology.map
      (TopCat.ofHom (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2)) = 𝟙 _ from hf,
    Category.id_comp] at h
  exact MonoidHom.mem_ker.2 (Iso.ext ((cancel_epi _).1 ((Category.comp_id _).trans h).symm))

/-- **Separating twists act trivially on homology.**  On a connected compact surface the subgroup
generated by the twists about separating curves lies in the Torelli group. -/
theorem separatingTwistSubgroup_le_torelliGroup [CompactSpace S] [ConnectedSpace S] [T2Space S]
    (o : Manifold.Orientation I S) :
    Surface.separatingTwistSubgroup o ≤ Surface.torelliGroup o := by
  have : MetrizableSpace S := Manifold.metrizableSpace I S
  refine (Subgroup.closure_le _).2 ?_
  rintro φ ⟨c, -, ⟨x₀, -, hc⟩, e, f, he, hsm, hor, hP, rfl, hfe, hfo, hf⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at hc
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨h, hcont, hhe, hrange⟩ := exists_height_of_separating he hsm hbij hc
  refine inv_mem_iff.1 (hf ▸ mk_mem_torelliGroup_of_homologyAction_eq_id f ?_)
  exact Surface.homologyAction_eq_one_of_separating_twist o he.injective hsm hbij hP hcont hhe
    hrange f hfe hfo

end FiniteTypeFoundations
