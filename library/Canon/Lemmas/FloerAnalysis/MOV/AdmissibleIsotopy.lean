/-
An isotopy of a system of circles to one in general and admissible position.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingFamilies
import Canon.Lemmas.FloerAnalysis.ISO.Winding
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans

/-!
# Admissible position by isotopy

Let finitely many systems and one further system avoid a finite set with the basepoint `w` in
it.  Fingers of the further system, wound `N` times and ending near `w` inside a neighbourhood
missed by the others, have tips which are a winding witness with each of the others; a small
translation that fixes the tips then makes it cross all of them and keeps the witness.

## Main results

* `FloerAnalysis.MOV.exists_isSmoothCircleIsotopy_winding`: the statement above.
* `FloerAnalysis.MOV.exists_isSmoothCircleIsotopy_admissible`: so the systems are admissible.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ}

variable [CompactSpace X] [ConnectedSpace X]

omit [CompactSpace X] in
/-- Crossing systems with a witness are an admissible diagram. -/
theorem isAdmissibleDiagram_of_isWitness {a b : Fin n → Circle → X} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {F G : Isotopy.CutFamily X (Fin n)}
    (hF : ∀ i, F.curve i = range (a i)) (hG : ∀ i, G.curve i = range (b i)) {w : X} {Q : Set X}
    (hw : w ∉ F.union ∪ G.union) (hQ : Q ⊆ (F.union ∪ G.union)ᶜ)
    (h : Isotopy.IsWitness F G {w} Q) :
    Manifold3.IsAdmissibleDiagram univ a b {w} := by
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hA : Manifold3.circleSet a = F.union := by
    simp only [Manifold3.circleSet, Isotopy.CutFamily.union, hF]
  have hB : Manifold3.circleSet b = G.union := by
    simp only [Manifold3.circleSet, Isotopy.CutFamily.union, hG]
  intro φ hφ hpos y hy
  rw [hA, hB] at hφ hpos hy
  exact h.periodicDomain_eq_zero (singleton_subset_iff.2 hw) (singleton_nonempty w) hQ
    (fun p hp => by
      rw [← hA, ← hB] at hp ⊢
      exact exists_isCrossingChart_of_crosses ha hb hab hp)
    hφ (fun q hq => hpos q ⟨mem_univ q, hQ hq⟩) hy.2

omit [CompactSpace X] in
/-- Crossing systems off a set with `w` in it and with a winding witness are admissible for `w`
in both orders. -/
theorem isAdmissibleDiagram_of_isWindingWitness {avoid : Set X} {a b : Fin n → Circle → X}
    (ha : IsSystem avoid a) (hb : IsSystem avoid b) {w : X} (hw : w ∈ avoid) (hab : Crosses a b)
    {F G : Isotopy.CutFamily X (Fin n)} (hG : ∀ i, G.curve i = range (a i))
    (hF : ∀ i, F.curve i = range (b i)) {Q : Set X} (hQ : Q ⊆ (F.union ∪ G.union)ᶜ) {N : ℕ}
    (h : Isotopy.IsWindingWitness F G {w} Q N) (hN : 0 < N) :
    Manifold3.IsAdmissibleDiagram univ a b {w} ∧ Manifold3.IsAdmissibleDiagram univ b a {w} := by
  have hfam : ∀ {c : Fin n → Circle → X}, IsSystem avoid c → IsCurveFamily c := fun h =>
    Diag.isCurveFamily_of_isSmoothEmbedding h.isSmoothEmbedding h.disjoint
  have hwo : w ∉ F.union ∪ G.union := by
    rintro (h | h)
    · obtain ⟨i, hi⟩ := F.mem_union.1 h
      exact disjoint_left.1 (hb.disjoint_avoid i) (hF i ▸ hi) hw
    · obtain ⟨i, hi⟩ := G.mem_union.1 h
      exact disjoint_left.1 (ha.disjoint_avoid i) (hG i ▸ hi) hw
  exact ⟨isAdmissibleDiagram_of_isWitness (hfam ha) (hfam hb) hab hG hF
      (by rwa [union_comm] at hwo) (by rwa [union_comm] at hQ) (h.isWitness hN).symm,
    isAdmissibleDiagram_of_isWitness (hfam hb) (hfam ha) (crosses_symm hab) hF hG hwo hQ
      (h.isWitness hN)⟩

omit [ConnectedSpace X] in
/-- **Winding position.**  A system `β` off a finite set with `w` in it is isotopic off that set
to a system which crosses finitely many given ones and has, against their cuts, a witness winding
`N` times; the combinations of its cuts are those of the cuts of `β` up to real functions. -/
theorem exists_isSmoothCircleIsotopy_winding {ι : Type*} [Finite ι] {avoid : Set X}
    (hfin : avoid.Finite) {w : X} (hw : w ∈ avoid) {α : ι → Fin n → Circle → X}
    {β : Fin n → Circle → X} (hα : ∀ k, IsSystem avoid (α k)) (hβ : IsSystem avoid β)
    {F : Isotopy.CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (β i))
    {G : ι → Isotopy.CutFamily X (Fin n)} (hG : ∀ k i, (G k).curve i = range (α k i)) (N : ℕ) :
    ∃ β', IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧
      ∃ (F' : Isotopy.CutFamily X (Fin n)) (Q : Set X), (∀ i, F'.curve i = range (β' i)) ∧
        (∀ v, ∃ g : C(X, ℝ), ∀ x, (F'.combo v x : AddCircle (1 : ℝ)) =
          ((g x + F.combo v x : ℝ) : AddCircle (1 : ℝ))) ∧
        ∀ k, Crosses (α k) β' ∧ Q ⊆ (F'.union ∪ (G k).union)ᶜ ∧
          Isotopy.IsWindingWitness F' (G k) {w} Q N := by
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hlp : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hfam : ∀ {c : Fin n → Circle → X}, IsSystem avoid c → IsCurveFamily c := fun h =>
    Diag.isCurveFamily_of_isSmoothEmbedding h.isSmoothEmbedding h.disjoint
  have hoff : ∀ {c : Fin n → Circle → X} {x : X}, IsSystem avoid c → x ∈ avoid →
      x ∉ ⋃ i, range (c i) := fun h hx hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (h.disjoint_avoid i) hi hx
  have hclosed : ∀ c : Fin n → Circle → X, (∀ i, Continuous (c i)) →
      IsClosed (⋃ i, range (c i)) := fun c hc =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc i)).isClosed
  have hFu : F.union = ⋃ i, range (β i) := by simp only [Isotopy.CutFamily.union, hF]
  have hGu : ∀ k, (G k).union = ⋃ i, range (α k i) := fun k => by
    simp only [Isotopy.CutFamily.union, hG]
  set U : Set X := (⋃ k, ⋃ i, range (α k i))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun k =>
    hclosed _ fun i => ((hα k).isSmoothEmbedding i).isEmbedding.continuous).isOpen_compl
  have hwU : w ∈ U := by
    rw [hU, mem_compl_iff, mem_iUnion, not_exists]
    exact fun k => hoff (hα k) hw
  have hUG : ∀ k, Disjoint U (G k).union := fun k => disjoint_left.2 fun x hx h =>
    hx (mem_iUnion.2 ⟨k, hGu k ▸ h⟩)
  obtain ⟨A, Q, hQf, -, hQF, hQU, hwit⟩ := Isotopy.exists_windingFingers_isWindingWitness
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) F hfin
    (disjoint_left.2 fun x hx h => hoff hβ hx (hFu ▸ h))
    (by rw [hFu]; exact hβ.isPreconnected_compl) hw hUo hwU N
  -- the system after the fingers
  set β₁ : Fin n → Circle → X := fun i => A.map 1 ∘ β i with hβ₁
  have hβ₁s : IsSystem avoid β₁ := by
    have hu₁ : A.map 1 '' (⋃ i, range (β i)) = ⋃ i, range (β₁ i) := by
      simp only [image_iUnion, hβ₁, range_comp]
    have hc₁ : (A.map 1 '' (⋃ i, range (β i)))ᶜ = A.map 1 '' (⋃ i, range (β i))ᶜ :=
      (image_compl_eq (A.map 1).bijective).symm
    refine ⟨fun i => (hβ.isSmoothEmbedding i).diffeomorph_comp (A.map 1), fun i j hij => ?_,
      fun i => ?_, ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have h : β j v = β i u := (A.map 1).injective hv
      exact disjoint_left.1 (hβ.disjoint hij) (mem_range_self u) ⟨v, h⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ hu
      have hu' : A.map 1 (β i u) ∈ avoid := hu
      have h : β i u = A.map 1 (β i u) := (A.map 1).injective (A.map_eq_self 1 _ hu').symm
      exact disjoint_left.1 (hβ.disjoint_avoid i) (mem_range_self u) (by rw [h]; exact hu')
    · rw [← hu₁, hc₁]
      exact hβ.isPreconnected_compl.image _ (A.map 1).continuous.continuousOn
  have hiso₁ : IsSmoothCircleIsotopy avoid β β₁ := by
    refine ⟨fun i p => A.map p.1 (β i p.2), fun i => A.contMDiff_map.comp
      (contMDiff_fst.prodMk ((hβ.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)), ?_, rfl,
      fun t _ => ⟨fun i => ⟨(hβ.isSmoothEmbedding i).diffeomorph_comp (A.map t), ?_⟩,
        fun i j hij => ?_⟩⟩
    · simp only [A.map_zero]
      rfl
    · rw [disjoint_left]
      rintro _ ⟨u, rfl⟩ hu
      have h := (A.map t).injective (A.map_eq_self t _ hu).symm
      exact disjoint_left.1 (hβ.disjoint_avoid i) ⟨u, rfl⟩ (h ▸ hu)
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 (hβ.disjoint hij) ⟨u, rfl⟩ ⟨v, (A.map t).injective hv⟩
  set F₁ := F.comap (A.back 1) with hF₁
  have hF₁c : ∀ i, F₁.curve i = range (β₁ i) := fun i => by
    ext x
    show A.back 1 x ∈ F.curve i ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show A.map 1 (β i u) = x; rw [hu, A.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (A.back_one_map _).symm⟩⟩
  -- the translation
  have hcK : ∀ i, Disjoint (range (β₁ i)) (avoid ∪ Q) := fun i =>
    disjoint_union_right.2 ⟨hβ₁s.disjoint_avoid i, (hQF.mono_right
      ((hF₁c i).symm.subset.trans (subset_iUnion F₁.curve i))).symm⟩
  obtain ⟨β', e, hemb, hdis, hK, hiso₂, htr, he, he0, heK, he1⟩ :=
    exists_transverse_translate hβ₁s.isSmoothEmbedding hβ₁s.disjoint
      (hfin.union hQf).isClosed hcK (b := fun p : ι × Fin n => α p.1 p.2)
      fun p => ((hα p.1).isSmoothEmbedding p.2).contMDiff
  have hunion : e 1 '' (⋃ i, range (β₁ i)) = ⋃ i, range (β' i) := by
    simp only [image_iUnion, he1]
  have hsys : IsSystem avoid β' := ⟨hemb, hdis, fun i => (hK i).mono_right subset_union_left, by
    rw [← hunion, ← image_compl_eq (e 1).bijective]
    exact hβ₁s.isPreconnected_compl.image _ (e 1).continuous.continuousOn⟩
  have hinv : Continuous fun p : unitInterval × X => (e p.1).symm p.2 := by
    let Φ : unitInterval × X ≃ₜ unitInterval × X := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.prodCongrRight fun t => (e t).toEquiv)
      (continuous_fst.prodMk he)
    have h : (fun p : unitInterval × X => (e p.1).symm p.2) = fun p => (Φ.symm p).2 := rfl
    rw [h]
    exact continuous_snd.comp Φ.symm.continuous
  have hF' : ∀ i, (F₁.comap (e 1).symm).curve i = range (β' i) := fun i => by
    rw [← he1, ← hF₁c]
    exact ((e 1).image_eq_preimage_symm (F₁.curve i)).symm
  have hF'u : (F₁.comap (e 1).symm).union = ⋃ i, range (β' i) := by
    simp only [Isotopy.CutFamily.union, hF']
  refine ⟨β', hsys, isSmoothCircleIsotopy_trans hiso₁ ?_, F₁.comap (e 1).symm, Q, ?_, ?_,
    fun k => ?_⟩
  · obtain ⟨f, hf, h0, h1, ht⟩ := hiso₂
    exact ⟨f, hf, h0, h1, fun t hmem => ⟨fun i => ⟨((ht t hmem).1 i).1,
      ((ht t hmem).1 i).2.mono_right subset_union_left⟩, (ht t hmem).2⟩⟩
  · exact hF'
  · intro v
    obtain ⟨g₁, hg₁⟩ := Isotopy.exists_combo_comap_eq (F := F) A.continuous_back A.back_zero v
    obtain ⟨g₂, hg₂⟩ := Isotopy.exists_combo_comap_eq (F := F₁) (e := fun t => (e t).symm) hinv
      (fun z => (Homeomorph.symm_apply_eq (e 0)).2 (he0 z).symm) v
    refine ⟨g₂ + g₁, fun x => (hg₂ x).trans ?_⟩
    rw [AddCircle.coe_add, hg₁ x, ← AddCircle.coe_add, ContinuousMap.add_apply, add_assoc]
  have hx : Crosses (α k) β' := crosses_symm fun i j s t hst => htr i (k, j) s t hst
  have h0 : Isotopy.IsWindingWitness F₁ (G k) {w} Q N :=
    hwit (G k) (hUG k) (by rw [hGu]; exact (hα k).isPreconnected_compl)
  have hcombo : ∀ m, (F₁.comap (e 0).symm).combo m = F₁.combo m := fun m => funext fun y => by
    rw [Isotopy.CutFamily.combo_comap]
    conv_lhs => rw [← he0 y, Homeomorph.symm_apply_apply]
  have h1 := Isotopy.IsWindingWitness.move (F := F₁) (G := G k) (b := {w}) (Q := Q) (N := N)
    (e := fun t => (e t).symm) (e' := fun _ => Homeomorph.refl X) hinv continuous_snd
    (fun y hy t => ⟨by
      rw [Homeomorph.symm_apply_eq]
      exact (heK t y (hy.imp (fun h : y ∈ ({w} : Set X) => h.symm ▸ hw) id)).symm, rfl⟩)
    0 1 (by
      intro a b L hL
      have hval : ∀ y, Isotopy.liftValue (F₁.comap (e 0).symm) ((G k).comap (Homeomorph.refl X))
          a b L y = Isotopy.liftValue F₁ (G k) a b L y := fun y => by
        rw [Isotopy.liftValue, hcombo]
        rfl
      obtain ⟨hv, hz⟩ := h0 a b L ⟨fun y => by
        have := hL.1 y
        rwa [hcombo] at this, fun y hy => by
        rw [← hval]
        exact hL.2 y hy⟩
      exact ⟨fun i s hs => by simpa only [hval] using hv i s hs, hz⟩)
  refine ⟨hx, ?_, h1⟩
  rw [Set.compl_union]
  rintro q hq
  refine ⟨?_, fun h => disjoint_left.1 (hUG k) (hQU hq) h⟩
  rw [mem_compl_iff, hF'u]
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (hK i) hi (Or.inr hq)

/-- **Admissible position.**  A system off a finite set with `w` in it is isotopic off that set
to a system which crosses finitely many given ones and is admissible for `w` with each of them,
in both orders. -/
theorem exists_isSmoothCircleIsotopy_admissible {ι : Type*} [Finite ι] {avoid : Set X}
    (hfin : avoid.Finite) {w : X} (hw : w ∈ avoid) {α : ι → Fin n → Circle → X}
    {β : Fin n → Circle → X} (hα : ∀ k, IsSystem avoid (α k)) (hβ : IsSystem avoid β) :
    ∃ β', IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧ ∀ k,
      Crosses (α k) β' ∧ Manifold3.IsAdmissibleDiagram univ (α k) β' {w} ∧
        Manifold3.IsAdmissibleDiagram univ β' (α k) {w} := by
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  choose G hG using fun k =>
    Isotopy.exists_cutFamily_of_circles (hα k).isSmoothEmbedding (hα k).disjoint
  obtain ⟨β', hsys, hiso, F', Q, hF', -, h⟩ :=
    exists_isSmoothCircleIsotopy_winding hfin hw hα hβ hF hG 1
  refine ⟨β', hsys, hiso, fun k => ?_⟩
  obtain ⟨hx, hQ, hwit⟩ := h k
  exact ⟨hx, isAdmissibleDiagram_of_isWindingWitness (hα k) hsys hw hx (hG k) hF' hQ hwit one_pos⟩

/-- On the surface of a diagram with one basepoint a system off finitely many marked points is
isotopic to one in admissible position with two given systems. -/
theorem exists_admissiblePartner {D : PointedDiagram} (hk : D.k = 1) {z : Set D.Surface}
    (hz : z.Finite) (a a' b : Fin n → Circle → D.Surface) (ha : IsSystem (range D.w ∪ z) a)
    (ha' : IsSystem (range D.w ∪ z) a') (hb : IsSystem (range D.w ∪ z) b) :
    ∃ b', IsSystem (range D.w ∪ z) b' ∧ IsSmoothCircleIsotopy (range D.w ∪ z) b b' ∧
      Crosses a b' ∧ Crosses a' b' ∧ IsAdmissiblePair D a b' ∧ IsAdmissiblePair D a' b' ∧
      IsAdmissiblePair D b' a ∧ IsAdmissiblePair D b' a' := by
  have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hw : range D.w = {D.w ⟨0, by omega⟩} :=
    Subset.antisymm (range_subset_iff.2 fun m => congrArg D.w (hs.elim m _))
      (singleton_subset_iff.2 (mem_range_self _))
  obtain ⟨b', hb', hiso, h⟩ := exists_isSmoothCircleIsotopy_admissible
    ((finite_range D.w).union hz) (w := D.w ⟨0, by omega⟩) (Or.inl (mem_range_self _))
    (α := fun k : Bool => if k then a else a') (fun k => by cases k <;> simpa) hb
  obtain ⟨h1, h2, h3⟩ := h true
  obtain ⟨h4, h5, h6⟩ := h false
  rw [← hw] at h2 h3 h5 h6
  exact ⟨b', hb', hiso, h1, h4, h2, h5, h3, h6⟩

end FloerAnalysis.MOV

end
