/-
Systems wound round others, off given points.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.TripleWitness

/-!
# Wound systems

A system avoiding a finite set with the basepoint is isotopic off that set to one which crosses
finitely many given systems, misses finitely many given points and has short paths from the
basepoint, off the given systems, crossing one of its cuts often and no other.  So with each of
the given systems it is an admissible pair.

## Main results

* `FloerAnalysis.Isotopy.exists_wound`: the wound system.
* `FloerAnalysis.Isotopy.HasWindingPaths.isAdmissibleDiagram`: its pairs are admissible.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily MOV

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {n : ℕ}

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- Winding paths off a system are a winding witness against it. -/
theorem HasWindingPaths.isWindingWitness {a : Fin n → Circle → X} {w : X}
    (ha : IsSystem {w} a) {G : CutFamily X (Fin n)} (hG : G.union = Manifold3.circleSet a)
    {F : CutFamily X (Fin n)} {U Q : Set X} (hU : Disjoint U (Manifold3.circleSet a)) {N : ℕ}
    (h : HasWindingPaths F w U Q N) : IsWindingWitness F G {w} Q N := by
  have hlp : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hwG : w ∉ G.union := by
    rw [hG, Manifold3.circleSet, mem_iUnion]
    rintro ⟨i, hi⟩
    exact disjoint_left.1 (ha.disjoint_avoid i) hi rfl
  have hpre : IsPreconnected G.unionᶜ := by
    rw [hG]
    exact ha.isPreconnected_compl
  refine isWindingWitness_of_crossing (G := G) (fun i e he => ?_) fun x hx => ⟨w, rfl,
    (G.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨w, hwG⟩, hpre⟩).joinedIn w hwG x hx⟩
  obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i e he
  exact ⟨w, rfl, y, hy, γ, fun t h' => disjoint_left.1 hU (hγ t) (hG ▸ h'), h1, h2⟩

/-- A system with winding paths off another one makes an admissible pair with it. -/
theorem HasWindingPaths.isAdmissibleDiagram {a b : Fin n → Circle → X} {w : X}
    (ha : IsSystem {w} a) (hb : IsSystem {w} b) (hab : Crosses a b)
    {F : CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (b i)) {U Q : Set X}
    (hU : Disjoint U (Manifold3.circleSet a)) (hQ : Q ⊆ U) (hQb : Disjoint Q F.union) {N : ℕ}
    (h : HasWindingPaths F w U Q N) (hN : 0 < N) :
    Manifold3.IsAdmissibleDiagram univ a b {w} ∧ Manifold3.IsAdmissibleDiagram univ b a {w} := by
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles ha.isSmoothEmbedding ha.disjoint
  have hGu : G.union = Manifold3.circleSet a := by
    simp only [CutFamily.union, Manifold3.circleSet, hG]
  refine isAdmissibleDiagram_of_isWindingWitness ha hb rfl hab hG hF (Q := Q) ?_
    (h.isWindingWitness ha hGu hU) hN
  rintro q hq (h' | h')
  · exact disjoint_left.1 hQb hq h'
  · exact disjoint_left.1 hU (hQ hq) (hGu ▸ h')

omit [ConnectedSpace X] in
/-- **A wound system.** -/
theorem exists_wound {κ : Type*} [Finite κ] {avoid : Set X} (hfin : avoid.Finite) {w : X}
    (hw : w ∈ avoid) {β : Fin n → Circle → X} (hβ : IsSystem avoid β)
    {α : κ → Fin n → Circle → X} (hα : ∀ k, IsSystem {w} (α k)) {P : Set X} (hP : P.Finite)
    {F : CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (β i)) (N : ℕ) :
    ∃ (β' : Fin n → Circle → X) (F' : CutFamily X (Fin n)) (Q : Set X),
      IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧
      (∀ i, F'.curve i = range (β' i)) ∧
      (∀ v, ∃ g : C(X, ℝ), ∀ x, (F'.combo v x : AddCircle (1 : ℝ)) =
        ((g x + F.combo v x : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ k, Crosses (α k) β') ∧ Disjoint P (Manifold3.circleSet β') ∧
      Q.Finite ∧ Q ⊆ (⋃ k, Manifold3.circleSet (α k))ᶜ ∧ Disjoint Q F'.union ∧
      HasWindingPaths F' w (⋃ k, Manifold3.circleSet (α k))ᶜ Q N := by
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hlp : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hFu : F.union = ⋃ i, range (β i) := by simp only [CutFamily.union, hF]
  set U : Set X := (⋃ k, Manifold3.circleSet (α k))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hα k).isSmoothEmbedding i).isEmbedding.continuous).isClosed).isOpen_compl
  have hwU : w ∈ U := by
    simp only [hU, mem_compl_iff, mem_iUnion, Manifold3.circleSet, not_exists]
    exact fun k i hi => disjoint_left.1 ((hα k).disjoint_avoid i) hi rfl
  obtain ⟨A, Q, hQf, -, hQF, hQU, hpaths⟩ := exists_windingFingers (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) F hfin
    (disjoint_left.2 fun x hx h => by
      rw [hFu] at h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hβ.disjoint_avoid i) hi hx)
    (by rw [hFu]; exact hβ.isPreconnected_compl) hw hUo hwU N
  -- the system after the fingers
  set β₁ : Fin n → Circle → X := fun i => A.map 1 ∘ β i with hβ₁
  have hA : A.map 1 '' avoid = avoid :=
    (image_congr fun z hz => A.map_eq_self 1 z hz).trans (image_id avoid)
  have hβ₁s : IsSystem avoid β₁ := hA ▸ hβ.map (A.map 1)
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
  -- the translation, off the given points
  have hcK : ∀ i, Disjoint (range (β₁ i)) (avoid ∪ Q) := fun i =>
    disjoint_union_right.2 ⟨hβ₁s.disjoint_avoid i, (hQF.mono_right
      ((hF₁c i).symm.subset.trans (subset_iUnion F₁.curve i))).symm⟩
  have : Finite P := hP.to_subtype
  obtain ⟨β', e, hemb, hdis, hK, hiso₂, htr, he, he0, heK, he1⟩ :=
    exists_transverse_translate hβ₁s.isSmoothEmbedding hβ₁s.disjoint
      (hfin.union hQf).isClosed hcK
      (b := Sum.elim (fun p : κ × Fin n => α p.1 p.2) fun p : P => fun _ => (p : X))
      fun p => by
        cases p with
        | inl p => exact ((hα p.1).isSmoothEmbedding p.2).contMDiff
        | inr p => exact contMDiff_const
  have hsys : IsSystem avoid β' := ⟨hemb, hdis, fun i => (hK i).mono_right subset_union_left, by
    rw [show (⋃ i, range (β' i)) = e 1 '' ⋃ i, range (β₁ i) by simp only [image_iUnion, he1],
      ← image_compl_eq (e 1).bijective]
    exact hβ₁s.isPreconnected_compl.image _ (e 1).continuous.continuousOn⟩
  have hinv : Continuous fun p : unitInterval × X => (e p.1).symm p.2 := by
    let Φ : unitInterval × X ≃ₜ unitInterval × X := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.prodCongrRight fun t => (e t).toEquiv)
      (continuous_fst.prodMk he)
    have h : (fun p : unitInterval × X => (e p.1).symm p.2) = fun p => (Φ.symm p).2 := rfl
    rw [h]
    exact continuous_snd.comp Φ.symm.continuous
  have hback : ∀ x, (e 0).symm x = x := fun x => (Homeomorph.symm_apply_eq (e 0)).2 (he0 x).symm
  have hF' : ∀ i, (F₁.comap (e 1).symm).curve i = range (β' i) := fun i => by
    rw [← he1, ← hF₁c]
    exact ((e 1).image_eq_preimage_symm (F₁.curve i)).symm
  refine ⟨β', F₁.comap (e 1).symm, Q, hsys, isSmoothCircleIsotopy_trans hiso₁
    (isSmoothCircleIsotopy_mono hiso₂ subset_union_left), hF', fun v => ?_, fun k i j s t hst => ?_,
    disjoint_left.2 fun p hp hm => ?_, hQf, hQU, disjoint_left.2 fun q hq hm => ?_, ?_⟩
  · obtain ⟨g₁, hg₁⟩ := exists_combo_comap_eq (F := F) A.continuous_back A.back_zero v
    obtain ⟨g₂, hg₂⟩ := exists_combo_comap_eq (F := F₁) (e := fun t => (e t).symm) hinv hback v
    refine ⟨g₂ + g₁, fun x => (hg₂ x).trans ?_⟩
    rw [AddCircle.coe_add, hg₁ x, ← AddCircle.coe_add, ContinuousMap.add_apply, add_assoc]
  · exact crosses_symm (fun i j s t hst => htr i (.inl (k, j)) s t hst) i j s t hst
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hm
    exact htr i (.inr ⟨_, hp⟩) s 1 rfl (by simp [HeegaardFloer.velocity])
  · rw [CutFamily.union, mem_iUnion] at hm
    obtain ⟨i, hi⟩ := hm
    rw [hF'] at hi
    exact disjoint_left.1 (hK i) hi (Or.inr hq)
  · intro i s hs
    obtain ⟨y, hy, γ, hγ, h1, h2⟩ := hpaths i s hs
    have hkeep : ∀ j, crossing ((F₁.comap (e 1).symm).isCut j) γ = crossing (F₁.isCut j) γ :=
      fun j => crossing_comp_eq_self (e := fun t => (e t).symm) hinv hback (F₁.isCut j)
        (fun t => (Homeomorph.symm_apply_eq (e t)).2 (heK t w (Or.inl hw)).symm)
        (fun t => (Homeomorph.symm_apply_eq (e t)).2 (heK t y (Or.inr hy)).symm) γ
    exact ⟨y, hy, γ, hγ, (hkeep i).trans h1, fun j hj => (hkeep j).trans (h2 j hj)⟩

end FloerAnalysis.Isotopy

end
