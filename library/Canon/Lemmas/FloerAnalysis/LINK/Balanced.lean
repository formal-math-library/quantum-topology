/-
Balanced numbered diagrams and the moves that keep them.
-/
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Dual
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.MINUS.SpannedMoves

/-!
# Balanced diagrams

A numbered diagram is balanced for a distribution of its pairs over components when its circles
span the windings of the surface, its further points are off the circles and every periodic
domain has on each component the same sum at the points `z` as at the points `w`, as the diagrams
of links in the three-sphere have.  A map carries domains when every split function of the second
diagram has one of the first with the same values at the marked points; this is so for the maps
of the moves, so the moves keep balanced diagrams balanced.

## Main definitions

* `FloerAnalysis.Link.CarriesDomains`: domains are carried back with their values at some points.
* `FloerAnalysis.Link.LinkPointed.IsBalanced`: balanced diagrams.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsBalanced.of_isMove`: moves keep balanced diagrams.
* `FloerAnalysis.Link.LinkPointed.IsBalanced.dual`: so does interchanging the families.
-/

open Set Function Filter Topology Manifold3 unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {D D' : PointedDiagram}

/-- The map `f` sends the points of `A` off the circles of `D'`, and every split function of `D'`
has one of `D` with the same values at the points of `A`. -/
def CarriesDomains (D D' : PointedDiagram) (f : D.Surface → D'.Surface) (A : Set D.Surface) :
    Prop :=
  (∀ y ∈ A, f y ∉ circleSet D'.lower ∪ circleSet D'.upper) ∧
    ∀ φ' : D'.Surface → ℤ, IsSplit (circleSet D'.lower) (circleSet D'.upper) φ' →
      ∃ φ : D.Surface → ℤ, IsSplit (circleSet D.lower) (circleSet D.upper) φ ∧
        ∀ y ∈ A, φ y = φ' (f y)

namespace LinkPointed

variable {k r : ℕ}

/-- The pairs of a numbered diagram are balanced on the components: the circles span, the further
points are off the circles and every periodic domain has on each component the same sum at the
points `z` as at the points `w`. -/
structure IsBalanced (P : LinkPointed k) (comp : Fin k → Fin r) : Prop where
  /-- The circles span the windings of the surface. -/
  isSpanned : P.D.IsSpanned
  /-- The further points are off the circles. -/
  z_notMem : ∀ i, P.z i ∉ circleSet P.D.lower ∪ circleSet P.D.upper
  /-- The two sums over a component agree. -/
  sum_eq_zero : ∀ φ : P.D.Surface → ℤ, IsSplit (circleSet P.D.lower) (circleSet P.D.upper) φ →
    ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (φ (P.z i) - φ (P.w i)) = 0

/-- The marked points of a numbered diagram. -/
def marks (P : LinkPointed k) : Set P.D.Surface := range P.w ∪ range P.z

variable {P Q : LinkPointed k} {comp : Fin k → Fin r}

/-- The marked points of a balanced diagram are off the circles. -/
theorem IsBalanced.notMem_of_mem_marks (h : P.IsBalanced comp) {y : P.D.Surface}
    (hy : y ∈ P.marks) : y ∉ circleSet P.D.lower ∪ circleSet P.D.upper := by
  rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
    exact hm ▸ P.D.w_notMem m
  · exact h.z_notMem i

/-- A matching map carries the marked points to the marked points. -/
theorem Matches.image_marks {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f) :
    f '' P.marks = range Q.D.w ∪ range Q.z := by
  rw [marks, image_union, P.range_w, h.image_range_w, h.image_range_z]

/-- Balance passes along a matching map that carries domains. -/
theorem IsBalanced.of_carries (h : P.IsBalanced comp) (hs : Q.D.IsSpanned)
    {f : P.D.Surface → Q.D.Surface} (hm : P.Matches Q f)
    (hc : CarriesDomains P.D Q.D f P.marks) : Q.IsBalanced comp where
  isSpanned := hs
  z_notMem i := (hm i).2 ▸ hc.1 _ (Or.inr (mem_range_self i))
  sum_eq_zero φ' hφ' j := by
    obtain ⟨φ, hφ, hv⟩ := hc.2 φ' hφ'
    rw [← h.sum_eq_zero φ hφ j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv _ (Or.inr (mem_range_self i)), hv _ (Or.inl (mem_range_self i)), (hm i).1, (hm i).2]

end LinkPointed

/-- Motions of the two families that fix the points of `A` carry domains. -/
theorem carriesDomains_of_motion (e : D.Surface ≃ₜ D'.Surface) {A : Set D.Surface}
    (hA : ∀ y ∈ A, y ∉ circleSet D.lower ∪ circleSet D.upper) (h h' : I → D.Surface ≃ₜ D.Surface)
    (hc : Continuous fun p : I × D.Surface => h p.1 p.2)
    (hc' : Continuous fun p : I × D.Surface => h' p.1 p.2)
    (hid : ∀ x, h 0 x = x) (hid' : ∀ x, h' 0 x = x)
    (hfix : ∀ y ∈ A, ∀ t, h t y = y ∧ h' t y = y)
    (hl : circleSet D'.lower = e.symm ⁻¹' (h 1 ⁻¹' circleSet D.lower))
    (hu : circleSet D'.upper = e.symm ⁻¹' (h' 1 ⁻¹' circleSet D.upper)) :
    CarriesDomains D D' e A := by
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := Isotopy.exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  set F' := (F.comap (h 1)).comap e.symm with hF'def
  set G' := (G.comap (h' 1)).comap e.symm with hG'def
  have hF' : F'.union = circleSet D'.lower := by
    rw [hF'def, Isotopy.CutFamily.union_comap, Isotopy.CutFamily.union_comap,
      BP.union_eq_circleSet hF, hl]
  have hG' : G'.union = circleSet D'.upper := by
    rw [hG'def, Isotopy.CutFamily.union_comap, Isotopy.CutFamily.union_comap,
      BP.union_eq_circleSet hG, hu]
  have hoff : ∀ y ∈ A, e y ∉ circleSet D'.lower ∪ circleSet D'.upper := by
    intro y hy hmem
    simp only [hl, hu, mem_union, mem_preimage, e.symm_apply_apply, (hfix y hy 1).1,
      (hfix y hy 1).2] at hmem
    exact hA y hy hmem
  refine ⟨hoff, fun φ' hφ' => ?_⟩
  rw [← hF', ← hG'] at hφ'
  obtain ⟨n, m, L, hL, hLv⟩ := Isotopy.exists_periodicLift_of_isPeriodicDomain (empty_subset _)
    (isPeriodicDomain_of_isSplit hφ' fun y hy => absurd hy (notMem_empty y))
    (BP.exists_crossingChart_of_union hF' hG')
  set L₁ : C(D.Surface, ℝ) := L.comp ⟨e, e.continuous⟩ with hL₁
  have hv : ∀ x, Isotopy.liftValue (F.comap (h 1)) (G.comap (h' 1)) n m L₁ x =
      Isotopy.liftValue F' G' n m L (e x) := fun x => by
    simp only [Isotopy.liftValue, hL₁, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hF'def,
      hG'def, Isotopy.CutFamily.combo_comap, e.symm_apply_apply]
  have hL₁' : Isotopy.IsPeriodicLift (F.comap (h 1)) (G.comap (h' 1)) ∅ n m L₁ := by
    refine ⟨fun x => ?_, fun y hy => absurd hy (notMem_empty y)⟩
    have := hL.1 (e x)
    simp only [hF'def, hG'def, Isotopy.CutFamily.combo_comap, e.symm_apply_apply] at this ⊢
    exact this
  obtain ⟨L₀, hL₀, hL₀v⟩ := Isotopy.exists_periodicLift_move (b := (∅ : Set D.Surface)) hc hc'
    (fun y hy => absurd hy (notMem_empty y)) 1 0 hL₁'
  obtain ⟨φ, hφ, hφv⟩ := hL₀.exists_isSplit
  refine ⟨φ, ?_, fun y hy => ?_⟩
  · have e0 : (F.comap (h 0)).union = circleSet D.lower ∧
        (G.comap (h' 0)).union = circleSet D.upper := by
      rw [Isotopy.CutFamily.union_comap, Isotopy.CutFamily.union_comap, BP.union_eq_circleSet hF,
        BP.union_eq_circleSet hG]
      exact ⟨Set.ext fun x => by simp [hid], Set.ext fun x => by simp [hid']⟩
    rwa [e0.1, e0.2] at hφ
  · have := (hL₀v y (hfix y hy)).trans (hv y)
    rw [hφv, hLv _ (by rw [hF', hG']; exact hoff y hy)] at this
    exact_mod_cast this

/-- A diffeomorphism of pointed diagrams carries domains. -/
theorem carriesDomains_of_isPointedDiffeomorphism {A : Set D.Surface}
    (hA : ∀ y ∈ A, y ∉ circleSet D.lower ∪ circleSet D.upper)
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e) :
    CarriesDomains D D' e A := by
  obtain ⟨-, hl, hu, -⟩ := he
  have key : ∀ {n n' : ℕ} (γ : Fin n → Circle → D.Surface) (γ' : Fin n' → Circle → D'.Surface),
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') →
      circleSet γ' = e.toHomeomorph.symm ⁻¹' circleSet γ := by
    intro n n' γ γ' hγ
    rw [← Homeomorph.image_eq_preimage_symm, BP.circleSet_eq_sUnion γ', ← hγ, sUnion_range,
      circleSet, image_iUnion]
    exact iUnion_congr fun i => range_comp _ _
  exact carriesDomains_of_motion e.toHomeomorph hA (fun _ => Homeomorph.refl _)
    (fun _ => Homeomorph.refl _) continuous_snd continuous_snd (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩) (key _ _ hl) (key _ _ hu)

/-- Isotopies of the two families off the images of the points carry domains. -/
theorem carriesDomains_of_isotopies {A : Set D.Surface}
    (hA : ∀ y ∈ A, y ∉ circleSet D.lower ∪ circleSet D.upper)
    (e : D.Surface ≃ₜ D'.Surface) {avoid : Set D'.Surface} (hav : IsClosed avoid)
    (heA : e '' A ⊆ avoid)
    (hl : IsSmoothCircleIsotopy avoid (fun i => e ∘ D.lower i) D'.lower)
    (hu : IsSmoothCircleIsotopy avoid (fun i => e ∘ D.upper i) D'.upper) :
    CarriesDomains D D' e A := by
  have key : ∀ {n n' : ℕ} (γ : Fin n → Circle → D.Surface) (γ' : Fin n' → Circle → D'.Surface),
      IsSmoothCircleIsotopy avoid (fun i => e ∘ γ i) γ' →
      ∃ h : I → D.Surface ≃ₜ D.Surface, Continuous (fun p : I × D.Surface => h p.1 p.2) ∧
        (∀ x, h 0 x = x) ∧ (∀ y ∈ A, ∀ t, h t y = y) ∧
        circleSet γ' = e.symm ⁻¹' (h 1 ⁻¹' circleSet γ) := by
    intro n n' γ γ' hγ
    obtain ⟨Φ, -, hΦ, hid, hfix, hcarry⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy hav
      isCompact_univ (subset_univ _) hγ
    refine ⟨fun t => (e.trans (Φ (t : ℝ)).toHomeomorph.symm).trans e.symm,
      e.symm.continuous.comp (hΦ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))),
      fun x => ?_, fun y hy t => ?_, ?_⟩
    · show e.symm ((Φ 0).symm (e x)) = x
      have hx := (Φ 0).symm_apply_apply (e x)
      rw [hid] at hx
      rw [hx]
      exact e.symm_apply_apply x
    · show e.symm ((Φ (t : ℝ)).symm (e y)) = y
      have hy' := (Φ (t : ℝ)).symm_apply_apply (e y)
      rw [hfix _ _ (heA (mem_image_of_mem e hy))] at hy'
      rw [hy']
      exact e.symm_apply_apply y
    · rw [BP.circleSet_eq_sUnion γ', ← hcarry, sUnion_range, circleSet]
      ext x
      simp only [mem_iUnion, mem_image, mem_range, mem_preimage, Homeomorph.trans_apply,
        Function.comp_apply]
      constructor
      · rintro ⟨i, y, ⟨u, rfl⟩, rfl⟩
        refine ⟨i, u, ?_⟩
        show γ i u = e.symm ((Φ (1 : ℝ)).symm (e (e.symm (Φ 1 (e (γ i u))))))
        rw [e.apply_symm_apply, Diffeomorph.symm_apply_apply, e.symm_apply_apply]
      · rintro ⟨i, u, hiu⟩
        refine ⟨i, e (γ i u), ⟨u, rfl⟩, ?_⟩
        have h2 : γ i u = e.symm ((Φ (1 : ℝ)).symm (e (e.symm x))) := hiu
        rw [e.apply_symm_apply] at h2
        show Φ 1 (e (γ i u)) = x
        rw [h2, e.apply_symm_apply, Diffeomorph.apply_symm_apply]
  obtain ⟨h₁, hc₁, hid₁, hfix₁, heq₁⟩ := key _ _ hl
  obtain ⟨h₂, hc₂, hid₂, hfix₂, heq₂⟩ := key _ _ hu
  exact carriesDomains_of_motion e hA h₁ h₂ hc₁ hc₂ hid₁ hid₂
    (fun y hy t => ⟨hfix₁ y hy t, hfix₂ y hy t⟩) heq₁ heq₂

/-- A handleslide off the images of the points carries domains. -/
theorem carriesDomains_of_handleslide {A : Set D.Surface}
    (hA : ∀ y ∈ A, y ∉ circleSet D.lower ∪ circleSet D.upper)
    (e : D.Surface ≃ₜ D'.Surface) {avoid : Set D'.Surface} (heA : e '' A ⊆ avoid)
    (h : (range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
        IsSmoothHandleslide avoid (fun i => e ∘ D.upper i) D'.upper) ∨
      (range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
        IsSmoothHandleslide avoid (fun i => e ∘ D.lower i) D'.lower)) :
    CarriesDomains D D' e A := by
  classical
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := Isotopy.exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  obtain ⟨F', hF'⟩ :=
    Isotopy.exists_cutFamily_of_circles D'.lower_isSmoothEmbedding D'.lower_disjoint
  obtain ⟨G', hG'⟩ :=
    Isotopy.exists_cutFamily_of_circles D'.upper_isSmoothEmbedding D'.upper_disjoint
  have hcarry : ∀ {n : ℕ} (γ : Fin n → Circle → D.Surface)
      (H : Isotopy.CutFamily D.Surface (Fin n)),
      (∀ i, H.curve i = range (γ i)) → ∀ i, (H.comap e.symm).curve i = range (e ∘ γ i) := by
    intro n γ H hH i
    show e.symm ⁻¹' H.curve i = _
    rw [hH, ← Homeomorph.image_eq_preimage_symm]
    exact (range_comp e (γ i)).symm
  have hX := BP.exists_crossingChart_of_union (BP.union_eq_circleSet hF) (BP.union_eq_circleSet hG)
  have hX' :=
    BP.exists_crossingChart_of_union (BP.union_eq_circleSet hF') (BP.union_eq_circleSet hG')
  have hFe := BP.union_eq_circleSet (hcarry _ F hF)
  have hGe := BP.union_eq_circleSet (hcarry _ G hG)
  have hoff : ∀ x ∈ e '' A, x ∉ (F.comap e.symm).union ∪ (G.comap e.symm).union := by
    rintro _ ⟨y, hy, rfl⟩ hmem
    rw [Isotopy.CutFamily.union_comap, Isotopy.CutFamily.union_comap, BP.union_eq_circleSet hF,
      BP.union_eq_circleSet hG] at hmem
    simp only [mem_union, mem_preimage, e.symm_apply_apply] at hmem
    exact hA y hy hmem
  suffices hkey : (∀ x ∈ e '' A, x ∉ circleSet D'.lower ∪ circleSet D'.upper) ∧
      ∀ φ : D'.Surface → ℤ, IsSplit (circleSet D'.lower) (circleSet D'.upper) φ →
        ∃ ψ : D'.Surface → ℤ, IsSplit (F.comap e.symm).union (G.comap e.symm).union ψ ∧
          ∀ x ∈ e '' A, ψ x = φ x by
    refine ⟨fun y hy => hkey.1 _ (mem_image_of_mem e hy), fun φ hφ => ?_⟩
    obtain ⟨ψ, hψ, hval⟩ := hkey.2 φ hφ
    have hψ' := hψ.comp e.continuous
    simp only [Isotopy.CutFamily.union_comap, ← preimage_comp, Homeomorph.symm_comp_self,
      preimage_id, BP.union_eq_circleSet hF, BP.union_eq_circleSet hG] at hψ'
    exact ⟨ψ ∘ e, hψ', fun y hy => hval _ (mem_image_of_mem e hy)⟩
  have hold : ∀ {n m : ℕ} {γ : Fin n → Circle → D.Surface}
      (H : Isotopy.CutFamily D.Surface (Fin n))
      (_ : ∀ i, H.curve i = range (γ i)) (K : Isotopy.CutFamily D.Surface (Fin m)),
      (∀ p ∈ H.union ∩ K.union, ∃ c, IsCrossingChart univ H.union K.union p c) →
      ∀ l, ∃ y ∈ range (e ∘ γ l), y ∉ (K.comap e.symm).union := by
    intro n m γ H hH K hHK l
    obtain ⟨p, hp⟩ := (H.isConnected l).nonempty
    obtain ⟨q, -, hq, hqK⟩ := mem_closure_iff.1 (Isotopy.subset_closure_sdiff_union hHK l hp) univ
      isOpen_univ (mem_univ p)
    rw [hH] at hq
    obtain ⟨u, rfl⟩ := hq
    refine ⟨e (γ l u), ⟨u, rfl⟩, ?_⟩
    rw [Isotopy.CutFamily.union_comap, mem_preimage]
    exact fun h => hqK ((e.symm_apply_apply (γ l u)) ▸ h)
  rcases h with ⟨hl, hsl⟩ | ⟨hu, hsl⟩
  · have hA' : (F.comap e.symm).union = circleSet D'.lower := by
      rw [hFe, BP.circleSet_eq_sUnion, BP.circleSet_eq_sUnion, ← hl]
      rfl
    have hnew : ∀ x ∈ e '' A, x ∉ circleSet D'.upper := fun x hx =>
      BP.notMem_circleSet_of_isSmoothHandleslide hsl (heA hx)
        fun h => hoff x hx (Or.inr (hGe ▸ h))
    refine ⟨fun x hx => not_or.2 ⟨fun h => hoff x hx (Or.inl (hA' ▸ h)), hnew x hx⟩, fun φ hφ => ?_⟩
    rw [← hA', ← BP.union_eq_circleSet hG'] at hφ
    obtain ⟨ψ, hψ, hval, -⟩ := BP.exists_isSplit_of_isSmoothHandleslide (F.comap e.symm)
      (hcarry _ G hG) hG' hsl (by rw [hA', ← BP.union_eq_circleSet hF']; exact hX')
      (hold G hG F (Isotopy.exists_crossingChart_swap hX)) hφ
    exact ⟨ψ, hψ, fun x hx => hval x (heA hx) (hoff x hx)
      (BP.union_eq_circleSet hG' ▸ hnew x hx)⟩
  · have hB : (G.comap e.symm).union = circleSet D'.upper := by
      rw [hGe, BP.circleSet_eq_sUnion, BP.circleSet_eq_sUnion, ← hu]
      rfl
    have hnew : ∀ x ∈ e '' A, x ∉ circleSet D'.lower := fun x hx =>
      BP.notMem_circleSet_of_isSmoothHandleslide hsl (heA hx)
        fun h => hoff x hx (Or.inl (hFe ▸ h))
    refine ⟨fun x hx => not_or.2 ⟨hnew x hx, fun h => hoff x hx (Or.inr (hB ▸ h))⟩, fun φ hφ => ?_⟩
    rw [← hB, ← BP.union_eq_circleSet hF'] at hφ
    obtain ⟨ψ, hψ, hval, -⟩ := BP.exists_isSplit_of_isSmoothHandleslide (G.comap e.symm)
      (hcarry _ F hF) hF' hsl
      (by rw [hB, ← BP.union_eq_circleSet hG']; exact Isotopy.exists_crossingChart_swap hX')
      (hold F hF G hX) (BP.isSplit_swap hφ)
    exact ⟨ψ, BP.isSplit_swap hψ, fun x hx => hval x (heA hx) (fun h => hoff x hx h.symm)
      (BP.union_eq_circleSet hF' ▸ hnew x hx)⟩

/-- Off the point of the connected sum the circles of a stabilisation are those of the diagram. -/
theorem mem_circleSet_iff_of_insert {n n' : ℕ} {γ : Fin n → Circle → D.Surface}
    {γ' : Fin n' → Circle → D'.Surface} {a : Fin n'}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} {p : D.Surface} (hsrc : f.source = {p}ᶜ)
    (hdis : Disjoint f.target (range (γ' a))) (hpγ : p ∉ circleSet γ)
    (heq : range (range ∘ γ') = insert (range (γ' a)) (range fun i => range (f ∘ γ i)))
    {x : D.Surface} (hx : x ∈ f.source) : x ∈ circleSet γ ↔ f x ∈ circleSet γ' := by
  have hset : circleSet γ' = range (γ' a) ∪ f '' circleSet γ := by
    rw [BP.circleSet_eq_sUnion, heq, sUnion_insert, sUnion_range, circleSet, image_iUnion]
    simp only [range_comp]
  rw [hset]
  refine ⟨fun h => Or.inr (mem_image_of_mem f h), ?_⟩
  rintro (h | ⟨y, hy, he⟩)
  · exact absurd h (disjoint_left.1 hdis (f.map_source hx))
  · have hys : y ∈ f.source := hsrc ▸ fun h => hpγ (h ▸ hy)
    exact f.injOn hys hx he ▸ hy

namespace LinkPointed

variable {k r : ℕ} {P Q : LinkPointed k} {comp : Fin k → Fin r}

/-- A stabilisation of a balanced diagram is balanced. -/
theorem IsBalanced.of_isStabilisation (h : P.IsBalanced comp) (hs : P.IsStabilisation Q) :
    Q.IsBalanced comp := by
  have hsp := PointedDiagram.IsMove.isSpanned (IsMove.isMove (.inr (.inr (.inr (.inl hs)))))
    h.isSpanned
  obtain ⟨p, a, b, c, f, hp, -, hsrc, htgt, -, -, -, hlow, hup, hm⟩ := hs
  simp only [mem_union, not_or] at hp
  obtain ⟨⟨⟨hpl, hpu⟩, hpw⟩, hpz⟩ := hp
  have hA := fun {x} (hx : x ∈ f.source) => mem_circleSet_iff_of_insert hsrc
    (disjoint_left.2 fun y hy hya => by rw [htgt] at hy; exact hy (Or.inl hya)) hpl hlow hx
  have hB := fun {x} (hx : x ∈ f.source) => mem_circleSet_iff_of_insert hsrc
    (disjoint_left.2 fun y hy hyb => by rw [htgt] at hy; exact hy (Or.inr hyb)) hpu hup hx
  have hmark : ∀ y ∈ P.marks, y ∈ f.source := fun y hy => hsrc ▸ fun e => by
    rw [mem_singleton_iff] at e
    rcases hy with hy | hy
    · exact hpw (e ▸ P.range_w ▸ hy)
    · exact hpz (e ▸ hy)
  refine h.of_carries hsp hm ⟨fun y hy hc => h.notMem_of_mem_marks hy
    (hc.imp (hA (hmark y hy)).2 (hB (hmark y hy)).2), fun φ' hφ' => ?_⟩
  have hO : (circleSet P.D.lower ∪ circleSet P.D.upper)ᶜ ∈ 𝓝 p :=
    (((isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).2)).isOpen_compl).mem_nhds
      (not_or.2 ⟨hpl, hpu⟩)
  obtain ⟨N, hN, hpN, hNO, hNc, hNne⟩ := Stab.exists_punctured_preconnected hO
  obtain ⟨φ, hφ, hv, -⟩ := Stab.exists_isSplit_pullback f hsrc (fun x hx => (hA hx).2)
    (fun x hx => (hB hx).2)
    ⟨N, hN, hpN, disjoint_left.2 fun x hx => hNO hx, hNc, hNne⟩ hφ'
  exact ⟨φ, hφ, fun y hy => hv y (hmark y hy)⟩

/-- A diagram that stabilises to a balanced one is balanced. -/
theorem IsBalanced.of_isStabilisation_symm (h : P.IsBalanced comp) (hs : Q.IsStabilisation P) :
    Q.IsBalanced comp := by
  have hsp := PointedDiagram.IsMove.isSpanned (IsMove.isMove (.inr (.inr (.inr (.inr hs)))))
    h.isSpanned
  obtain ⟨p, a, b, c, f, hp, -, hsrc, htgt, -, -, -, hlow, hup, hm⟩ := hs
  simp only [mem_union, not_or] at hp
  obtain ⟨⟨⟨hpl, hpu⟩, hpw⟩, hpz⟩ := hp
  have hA := fun {x} (hx : x ∈ f.source) => mem_circleSet_iff_of_insert hsrc
    (disjoint_left.2 fun y hy hya => by rw [htgt] at hy; exact hy (Or.inl hya)) hpl hlow hx
  have hB := fun {x} (hx : x ∈ f.source) => mem_circleSet_iff_of_insert hsrc
    (disjoint_left.2 fun y hy hyb => by rw [htgt] at hy; exact hy (Or.inr hyb)) hpu hup hx
  have hmark : ∀ y ∈ Q.marks, y ∈ f.source := fun y hy => hsrc ▸ fun e => by
    rw [mem_singleton_iff] at e
    rcases hy with hy | hy
    · exact hpw (e ▸ Q.range_w ▸ hy)
    · exact hpz (e ▸ hy)
  have hpre : ∀ i, P.w i = f (Q.w i) ∧ P.z i = f (Q.z i) := fun i => ⟨(hm i).1.symm, (hm i).2.symm⟩
  have hback : P.Matches Q f.symm := fun i =>
    ⟨by rw [(hpre i).1, f.left_inv (hmark _ (Or.inl (mem_range_self i)))],
      by rw [(hpre i).2, f.left_inv (hmark _ (Or.inr (mem_range_self i)))]⟩
  have hmark' : ∀ y ∈ P.marks, y ∈ f.target := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hpre i).1 ▸ f.map_source (hmark _ (Or.inl (mem_range_self i)))
    · exact (hpre i).2 ▸ f.map_source (hmark _ (Or.inr (mem_range_self i)))
  refine h.of_carries hsp hback ⟨fun y hy hc => h.notMem_of_mem_marks hy ?_, fun φ' hφ' => ?_⟩
  · have hys := f.map_target (hmark' y hy)
    rw [← f.right_inv (hmark' y hy)]
    exact hc.imp (hA hys).1 (hB hys).1
  · obtain ⟨φ, hφ, hv⟩ := Stab.exists_isSplit_pushforward f hsrc (fun x hx => (hA hx).1)
      (fun x hx => (hB hx).1) (isClosed_iUnion_of_finite fun i => (Q.D.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (Q.D.isClosed_circles i).2) hpl hpu hφ'
    refine ⟨φ, hφ, fun y hy => ?_⟩
    rw [← hv _ (f.map_target (hmark' y hy)), f.right_inv (hmark' y hy)]

/-- **Moves keep balanced diagrams balanced.** -/
theorem IsBalanced.of_isMove (h : P.IsBalanced comp) (hmove : P.IsMove Q) : Q.IsBalanced comp := by
  have hsp := PointedDiagram.IsMove.isSpanned hmove.isMove h.isSpanned
  have hA := fun y hy => h.notMem_of_mem_marks (y := y) hy
  rcases hmove with ⟨e, he, hm⟩ | ⟨e, hm, hl, hu⟩ | ⟨e, hm, hcase⟩ | hs | hs
  · exact h.of_carries hsp hm (carriesDomains_of_isPointedDiffeomorphism hA he)
  · exact h.of_carries hsp hm (carriesDomains_of_isotopies hA e.toHomeomorph
      ((finite_range Q.D.w).union (finite_range Q.z)).isClosed hm.image_marks.le hl hu)
  · exact h.of_carries hsp hm
      (carriesDomains_of_handleslide hA e.toHomeomorph hm.image_marks.le hcase)
  · exact h.of_isStabilisation hs
  · exact h.of_isStabilisation_symm hs

/-- Interchanging the families keeps a diagram balanced. -/
theorem IsBalanced.dual (h : P.IsBalanced comp) : P.dual.IsBalanced comp where
  isSpanned := by
    show IsSpannedBy _
    rw [union_comm]
    exact h.isSpanned
  z_notMem i hi := h.z_notMem i hi.symm
  sum_eq_zero φ hφ := h.sum_eq_zero φ (BP.isSplit_swap hφ)

end LinkPointed

end FloerAnalysis.Link

end
