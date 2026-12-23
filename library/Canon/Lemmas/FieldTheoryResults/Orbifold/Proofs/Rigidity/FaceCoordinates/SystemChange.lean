/-
Homeomorphisms of a space from compatible homeomorphisms of its tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face

/-!
# Systems changed across their faces

Homeomorphisms of the closed tetrahedra that fix the edges, keep the faces and commute with the
gluing are together one homeomorphism of the space.  The points of the space near a point off the
edges are images of points near its one or two sources.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_systemChange`: the homeomorphism.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_nhds_chart`: small neighbourhoods.
-/

open Set Function Topology Filter
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The closed tetrahedron of the model. -/
def closedTetrahedron : Set (ℝ × ℝ × ℝ) :=
  {p | bary p ∈ stdSimplex ℝ (Fin 4)}

theorem isCompact_closedTetrahedron : IsCompact closedTetrahedron := by
  have e : closedTetrahedron =
      (fun y : Fin 4 → ℝ => ∑ i, y i • vertex i) '' stdSimplex ℝ (Fin 4) := by
    refine Set.ext fun p => ⟨fun hp => ⟨_, hp, sum_bary_smul_vertex p⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa [closedTetrahedron, bary_combination _ hy.2] using hy
  exact e ▸ (isCompact_stdSimplex ℝ (Fin 4)).image (by fun_prop)

theorem openStar_subset_closedTetrahedron : openStar ⊆ closedTetrahedron := fun _ hp => hp.1

/-- Points of a tetrahedron of which one is off the edges meet by the gluing only. -/
theorem openStar_of_chart_eq {t t' : Fin T.card} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ openStar)
    (hp' : p' ∈ closedTetrahedron) (h : T.chart t p = T.chart t' p') : p' ∈ openStar := by
  rcases T.eq_of_chart_eq_chart hp hp' h with ⟨-, rfl⟩ | ⟨j, j', -, hj, hj', he⟩
  · exact hp
  · refine ⟨hp', fun i i' hi hi' => ?_⟩
    have key : ∀ i, bary p' i = 0 → i = j' := fun i hi => by
      rcases Fin.eq_self_or_eq_succAbove j' i with rfl | ⟨m, rfl⟩
      · rfl
      · rw [← he m] at hi
        exact absurd (hp.2 _ _ hi hj) (Fin.succAbove_ne j m)
    rw [key i hi, key i' hi']

section Change

variable {T} {r : Fin T.card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)}

/-- The hypotheses on homeomorphisms of the tetrahedra. -/
structure IsCompatible (r : Fin T.card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) : Prop where
  mem : ∀ t p, r t p ∈ closedTetrahedron ↔ p ∈ closedTetrahedron
  edge : ∀ t, ∀ p ∈ closedTetrahedron, p ∉ openStar → r t p = p
  face : ∀ t j, ∀ p ∈ openStar, bary (r t p) j = 0 ↔ bary p j = 0
  glue : ∀ a b, T.mate a = some b → ∀ p ∈ openStar, ∀ p' ∈ openStar, bary p a.2 = 0 →
    bary p' b.2 = 0 → (∀ i, bary p (a.2.succAbove i) = bary p' (b.2.succAbove i)) →
      ∀ i, bary (r a.1 p) (a.2.succAbove i) = bary (r b.1 p') (b.2.succAbove i)

theorem IsCompatible.mem_openStar (hr : IsCompatible r) (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ openStar) : r t p ∈ openStar :=
  ⟨(hr.mem t p).2 hp.1, fun i j hi hj =>
    hp.2 i j ((hr.face t i p hp).1 hi) ((hr.face t j p hp).1 hj)⟩

theorem IsCompatible.openStar_iff (hr : IsCompatible r) (t : Fin T.card) (p : ℝ × ℝ × ℝ) :
    r t p ∈ openStar ↔ p ∈ openStar := by
  refine ⟨fun h => ?_, hr.mem_openStar t⟩
  by_contra hp
  rw [hr.edge t p ((hr.mem t p).1 h.1) hp] at h
  exact hp h

theorem IsCompatible.symm (hr : IsCompatible r) : IsCompatible fun t => (r t).symm := by
  have hs : ∀ t, ∀ p ∈ openStar, (r t).symm p ∈ openStar := fun t p hp => by
    rw [← hr.openStar_iff t, Homeomorph.apply_symm_apply]
    exact hp
  refine ⟨fun t p => ?_, fun t p hp hps => ?_, fun t j p hp => ?_, ?_⟩
  · rw [← hr.mem t, Homeomorph.apply_symm_apply]
  · conv_lhs => rw [← hr.edge t p hp hps, Homeomorph.symm_apply_apply]
  · rw [← hr.face t j _ (hs t p hp), Homeomorph.apply_symm_apply]
  intro a b hab p hp p' hp' hpa hpb he
  set q := (r a.1).symm p with hq
  have hqs : q ∈ openStar := hs _ p hp
  have hqa : bary q a.2 = 0 := by
    rw [← hr.face a.1 a.2 q hqs, hq, Homeomorph.apply_symm_apply]
    exact hpa
  -- the partner of `q`
  let y : Fin 4 → ℝ := Fin.insertNth b.2 0 fun i => bary q (a.2.succAbove i)
  have hy : ∑ i, y i = 1 := by
    rw [Fin.sum_univ_succAbove y b.2]
    simp only [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
    have h1 := sum_bary q
    rwa [Fin.sum_univ_succAbove _ a.2, hqa, zero_add] at h1
  set q' : ℝ × ℝ × ℝ := ∑ i, y i • vertex i
  have hbq : bary q' = y := bary_combination y hy
  have hyb : bary q' b.2 = 0 := by simp [hbq, y]
  have hye : ∀ i, bary q (a.2.succAbove i) = bary q' (b.2.succAbove i) := fun i => by simp [hbq, y]
  have hq's : q' ∈ openStar := by
    refine ⟨⟨fun i => ?_, sum_bary q'⟩, fun i i' hi hi' => ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove b.2 i with rfl | ⟨m, rfl⟩
      · exact hyb.ge
      · rw [← hye m]
        exact hqs.1.1 _
    · have key : ∀ i, bary q' i = 0 → i = b.2 := fun i hi => by
        rcases Fin.eq_self_or_eq_succAbove b.2 i with rfl | ⟨m, rfl⟩
        · rfl
        · rw [← hye m] at hi
          exact absurd (hqs.2 _ _ hi hqa) (Fin.succAbove_ne _ m)
      rw [key i hi, key i' hi']
  have hp'q : r b.1 q' = p' := bary_injective <| funext fun i => by
    rcases Fin.eq_self_or_eq_succAbove b.2 i with rfl | ⟨m, rfl⟩
    · rw [(hr.face b.1 _ q' hq's).2 hyb, hpb]
    · rw [← hr.glue a b hab q hqs q' hq's hqa hyb hye m, hq, Homeomorph.apply_symm_apply, he m]
  intro i
  rw [← hp'q, Homeomorph.symm_apply_apply]
  exact hye i

/-- Compatible maps respect the identifications. -/
theorem IsCompatible.chart_eq (hr : IsCompatible r) {t t' : Fin T.card} {p p' : ℝ × ℝ × ℝ}
    (hp : p ∈ closedTetrahedron) (hp' : p' ∈ closedTetrahedron)
    (h : T.chart t p = T.chart t' p') : T.chart t (r t p) = T.chart t' (r t' p') := by
  by_cases hs : p ∈ openStar
  · have hs' := openStar_of_chart_eq T hs hp' h
    rcases T.eq_of_chart_eq_chart hs hp' h with ⟨rfl, rfl⟩ | ⟨j, j', hm, hj, hj', he⟩
    · rfl
    · have e := hr.glue (t, j) (t', j') hm p hs p' hs' hj hj' he
      have hz := (hr.face t j p hs).2 hj
      have hz' := (hr.face t' j' p' hs').2 hj'
      have hm1 := (hr.mem_openStar t hs).1
      let w : stdSimplex ℝ (Fin 3) := ⟨fun i => bary (r t p) (j.succAbove i),
        fun i => hm1.1 _, by
          have h1 := sum_bary (r t p)
          rwa [Fin.sum_univ_succAbove _ j, hz, zero_add] at h1⟩
      have key : ∀ (j : Fin 4) (x : ℝ × ℝ × ℝ), bary x j = 0 →
          (∀ i, bary x (j.succAbove i) = (w : Fin 3 → ℝ) i) →
          (bary x : Fin 4 → ℝ) = (stdSimplex.map j.succAbove w : stdSimplex ℝ (Fin 4)) := by
        intro j x hx hxe
        funext i
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
        · rw [hx, Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.1 hb).2
            (Fin.succAbove_ne _ b)]
        · rw [Finset.sum_eq_single_of_mem m (by simp) fun b hb hne => absurd
            ((Fin.succAbove_right_injective (p := j)) (Finset.mem_filter.1 hb).2) hne, hxe m]
      rw [T.chart_of_mem hm1, T.chart_of_mem (hr.mem_openStar t' hs').1]
      have h1 : (⟨_, hm1⟩ : stdSimplex ℝ (Fin 4)) = stdSimplex.map j.succAbove w :=
        Subtype.ext (key j _ hz fun i => rfl)
      have h2 : (⟨_, (hr.mem_openStar t' hs').1⟩ : stdSimplex ℝ (Fin 4)) =
          stdSimplex.map j'.succAbove w := Subtype.ext (key j' _ hz' fun i => (e i).symm)
      rw [h1, h2]
      exact T.cell_face (t, j) (t', j') hm w
  · have hs' : p' ∉ openStar := fun h' => hs (openStar_of_chart_eq T h' hp h.symm)
    rw [hr.edge t p hp hs, hr.edge t' p' hp' hs', h]

end Change

variable {T}

/-- **Compatible homeomorphisms of the tetrahedra are one homeomorphism of the space.** -/
theorem exists_systemChange [T2Space W] {r : Fin T.card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)}
    (hr : IsCompatible r) :
    ∃ h : W ≃ₜ W, h '' B = B ∧
      ∀ t, ∀ p ∈ closedTetrahedron, h (T.chart t p) = T.chart t (r t p) := by
  have : CompactSpace closedTetrahedron := isCompact_iff_compactSpace.1 isCompact_closedTetrahedron
  set π : Fin T.card × closedTetrahedron → W := fun x => T.chart x.1 x.2
  have hπc : Continuous π := continuous_prod_of_discrete_left.2 fun t =>
    (T.continuousOn_chart t).domRestrict
  have hπs : Surjective π := fun x => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    have e : bary (∑ i, y i • vertex i) = ⇑y := bary_combination _ y.2.2
    have hm : (∑ i, y i • vertex i) ∈ closedTetrahedron := by
      show bary _ ∈ stdSimplex ℝ (Fin 4)
      rw [e]
      exact y.2
    exact ⟨(t, ⟨_, hm⟩), (T.chart_of_mem hm).trans (congrArg (T.cell t) (Subtype.ext e))⟩
  have hπq : IsQuotientMap π := IsQuotientMap.of_surjective_continuous hπs hπc
  have hfun : ∀ r : Fin T.card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), IsCompatible r →
      ∃ h : W → W, Continuous h ∧
        ∀ t, ∀ p ∈ closedTetrahedron, h (T.chart t p) = T.chart t (r t p) := by
    intro r hr
    set F : Fin T.card × closedTetrahedron → W := fun x => T.chart x.1 (r x.1 x.2)
    have hF : Continuous F := continuous_prod_of_discrete_left.2 fun t =>
      (T.continuousOn_chart t).comp_continuous ((r t).continuous.comp continuous_subtype_val)
        fun p => (hr.mem t p).2 p.2
    have hwd : ∀ x y, π x = π y → F x = F y := fun x y e => hr.chart_eq x.2.2 y.2.2 e
    refine ⟨fun w => F (surjInv hπs w), ?_, fun t p hp => ?_⟩
    · rw [hπq.continuous_iff]
      exact hF.congr fun x => hwd _ _ (surjInv_eq hπs (π x)).symm
    · exact hwd _ (t, ⟨p, hp⟩) (surjInv_eq hπs (π (t, ⟨p, hp⟩)))
  obtain ⟨h, hc, hh⟩ := hfun r hr
  obtain ⟨h', hc', hh'⟩ := hfun _ hr.symm
  have hl : ∀ w, h' (h w) = w := fun w => by
    obtain ⟨⟨t, p⟩, rfl⟩ := hπs w
    show h' (h (T.chart t p)) = T.chart t p
    rw [hh t p p.2, hh' t _ ((hr.mem t p).2 p.2), Homeomorph.symm_apply_apply]
  have hr' : ∀ w, h (h' w) = w := fun w => by
    obtain ⟨⟨t, p⟩, rfl⟩ := hπs w
    show h (h' (T.chart t p)) = T.chart t p
    rw [hh' t p p.2, hh t _ ((hr.symm.mem t p).2 p.2), Homeomorph.apply_symm_apply]
  let e : W ≃ₜ W :=
    { toFun := h, invFun := h', left_inv := hl, right_inv := hr', continuous_toFun := hc
      continuous_invFun := hc' }
  have hB : ∀ (r : Fin T.card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) (h : W → W), IsCompatible r →
      (∀ t, ∀ p ∈ closedTetrahedron, h (T.chart t p) = T.chart t (r t p)) → ∀ w ∈ B, h w ∈ B := by
    intro r h hr hh w hw
    obtain ⟨⟨t, p, hp⟩, rfl⟩ := hπs w
    show h (T.chart t p) ∈ B
    rw [hh t p hp]
    by_cases hs : p ∈ openStar
    · obtain ⟨j, hj, hm⟩ := (T.chart_mem_iff hs).1 hw
      exact (T.chart_mem_iff (hr.mem_openStar t hs)).2 ⟨j, (hr.face t j p hs).2 hj, hm⟩
    · rwa [hr.edge t p hp hs]
  refine ⟨e, Subset.antisymm ?_ fun w hw => ⟨h' w, hB _ h' hr.symm hh' w hw, hr' w⟩, hh⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hB r h hr hh w hw

/-- **Small neighbourhoods of a point**: sets that are neighbourhoods in the tetrahedra of all its
sources have together a neighbourhood of it as image. -/
theorem exists_nhds_chart [T2Space W] {w : W} (U : Fin T.card → Set (ℝ × ℝ × ℝ))
    (hU : ∀ t, ∀ p ∈ closedTetrahedron, T.chart t p = w → U t ∈ 𝓝[closedTetrahedron] p) :
    (⋃ t, T.chart t '' (U t ∩ closedTetrahedron)) ∈ 𝓝 w := by
  choose V hV using fun t : Fin T.card => fun p : {p // p ∈ closedTetrahedron ∧ T.chart t p = w} =>
    mem_nhdsWithin.1 (hU t p p.2.1 p.2.2)
  set K : Fin T.card → Set (ℝ × ℝ × ℝ) := fun t => closedTetrahedron \ ⋃ p, V t p
  have hK : IsClosed (⋃ t, T.chart t '' K t) := isClosed_iUnion_of_finite fun t =>
    ((isCompact_closedTetrahedron.diff (isOpen_iUnion fun p => (hV t p).1)).image_of_continuousOn
      ((T.continuousOn_chart t).mono sdiff_subset)).isClosed
  have hw : w ∉ ⋃ t, T.chart t '' K t := by
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    intro t p hp e
    exact hp.2 (mem_iUnion.2 ⟨⟨p, hp.1, e⟩, (hV t ⟨p, hp.1, e⟩).2.1⟩)
  refine mem_of_superset (hK.isOpen_compl.mem_nhds hw) fun x hx => ?_
  obtain ⟨t, y, rfl⟩ := T.cell_surjective x
  have e : bary (∑ i, y i • vertex i) = ⇑y := bary_combination _ y.2.2
  have hm : (∑ i, y i • vertex i) ∈ closedTetrahedron := by
      show bary _ ∈ stdSimplex ℝ (Fin 4)
      rw [e]
      exact y.2
  have hy : T.chart t (∑ i, y i • vertex i) = T.cell t y :=
    (T.chart_of_mem hm).trans (congrArg (T.cell t) (Subtype.ext e))
  refine mem_iUnion.2 ⟨t, _, ⟨?_, hm⟩, hy⟩
  by_contra hn
  refine hx (mem_iUnion.2 ⟨t, _, ⟨hm, fun h => hn ?_⟩, hy⟩)
  obtain ⟨p, hp⟩ := mem_iUnion.1 h
  exact (hV t p).2.2 ⟨hp, hm⟩

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
