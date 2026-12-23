/-
Rigidity is kept by the moves of pointed diagrams.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.BP.SlideDomain
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance.Basic

/-!
# Rigidity along moves

A rigid diagram stays rigid under every move.  Periodic domains follow isotopies by homotopy
lifting, with their values at the fixed marked points; through a handleslide they change by
multiples of the indicator of the pair of pants, which holds no marked point; through a
stabilisation they correspond.

## Main results

* `FloerAnalysis.BP.IsRigid.of_isMove`: rigidity is kept by a move.
* `FloerAnalysis.BP.IsRigid.filteredSteps`: every chain of moves from a rigid diagram runs through
  filtered admissible diagrams.
-/

open Set Filter Topology unitInterval
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Isotopy

variable {D D' : PointedDiagram}

/-- Circle families with the same images have the same union. -/
theorem circleSet_eq_sUnion {X : Type*} {n : ℕ} (γ : Fin n → Circle → X) :
    Manifold3.circleSet γ = ⋃₀ range (range ∘ γ) :=
  (sUnion_range (range ∘ γ)).symm

/-- The basepoints of a diagram are not empty. -/
theorem range_w_nonempty (D : PointedDiagram) : (range D.w).Nonempty := by
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨p, hp⟩ := F.dense_compl_union.nonempty
  rw [union_eq_circleSet hF] at hp
  obtain ⟨m, -⟩ := D.lower_component p hp
  exact ⟨D.w m, mem_range_self m⟩

/-- A periodic lift of cuts along the circles of a rigid diagram with values of one sign on the
further points is trivial. -/
theorem IsRigid.isWitness {z : Finset D.Surface} (h : IsRigid D z) {ι κ : Type*} [Fintype ι]
    [Fintype κ] {F : CutFamily D.Surface ι} {G : CutFamily D.Surface κ}
    (hF : F.union = Manifold3.circleSet D.lower) (hG : G.union = Manifold3.circleSet D.upper) :
    IsWitness F G (range D.w) (z : Set D.Surface) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  intro n m L hL hpos
  obtain ⟨φ, hφ, hv⟩ := hL.exists_isPeriodicDomain
  rw [hF, hG] at hφ
  have hnn : ∀ p ∈ z, 0 ≤ φ p := fun p hp => by
    have := hpos p hp
    rw [hv] at this
    exact_mod_cast this
  have h0 := h.eq_zero φ hφ fun p hp =>
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (h.vanishes φ hφ) p hp
  refine isWitness_of_periodicDomain_eq_zero (Q := (F.union ∪ G.union)ᶜ)
    (exists_crossingChart_of_union hF hG)
    (fun x hx => ⟨x, hx, mem_connectedComponentIn ⟨mem_univ x, hx⟩⟩) (fun ψ hψ hψ0 x hx => ?_)
    n m L hL fun q hq => ?_
  · rw [hF, hG] at hψ hψ0 hx
    exact h.isAdmissible ψ hψ (fun y hy => hψ0 y hy.2) x ⟨mem_univ x, hx⟩
  · rw [hv, h0 q (by rwa [← hF, ← hG]), Int.cast_zero]

/-- **Rigidity follows motions of the two families** by continuous families of homeomorphisms
which start at the identity and fix the marked points, read through a homeomorphism of the
surfaces. -/
theorem IsRigid.of_motion {z : Finset D.Surface} (hD : IsRigid D z) {z' : Finset D'.Surface}
    (e : D.Surface ≃ₜ D'.Surface) (hw : e '' range D.w = range D'.w)
    (hz : e '' (z : Set D.Surface) = z') (h h' : I → D.Surface ≃ₜ D.Surface)
    (hc : Continuous fun p : I × D.Surface => h p.1 p.2)
    (hc' : Continuous fun p : I × D.Surface => h' p.1 p.2)
    (hid : ∀ x, h 0 x = x) (hid' : ∀ x, h' 0 x = x)
    (hfix : ∀ y ∈ range D.w ∪ (z : Set D.Surface), ∀ t, h t y = y ∧ h' t y = y)
    (hl : Manifold3.circleSet D'.lower = e.symm ⁻¹' (h 1 ⁻¹' Manifold3.circleSet D.lower))
    (hu : Manifold3.circleSet D'.upper = e.symm ⁻¹' (h' 1 ⁻¹' Manifold3.circleSet D.upper)) :
    IsRigid D' z' := by
  classical
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  set F' := (F.comap (h 1)).comap e.symm with hF'def
  set G' := (G.comap (h' 1)).comap e.symm with hG'def
  have hF' : F'.union = Manifold3.circleSet D'.lower := by
    rw [hF'def, CutFamily.union_comap, CutFamily.union_comap, union_eq_circleSet hF, hl]
  have hG' : G'.union = Manifold3.circleSet D'.upper := by
    rw [hG'def, CutFamily.union_comap, CutFamily.union_comap, union_eq_circleSet hG, hu]
  have hF0 : (F.comap (h 0)).union = Manifold3.circleSet D.lower := by
    rw [CutFamily.union_comap, union_eq_circleSet hF]
    ext x
    simp [hid]
  have hG0 : (G.comap (h' 0)).union = Manifold3.circleSet D.upper := by
    rw [CutFamily.union_comap, union_eq_circleSet hG]
    ext x
    simp [hid']
  -- the marked points of the new diagram lie off its circles
  have hoff : ∀ y ∈ range D.w ∪ (z : Set D.Surface), e y ∉ F'.union ∪ G'.union := by
    intro y hy hmem
    have hyD : y ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper := by
      rcases hy with ⟨m, rfl⟩ | hy
      · exact D.w_notMem m
      · exact hD.notMem_circleSet hy
    rw [hF', hG', hl, hu] at hmem
    simp only [mem_union, mem_preimage, e.symm_apply_apply, (hfix y hy 1).1,
      (hfix y hy 1).2] at hmem
    exact hyD hmem
  -- lifts go back with their values at the marked points
  have hback : ∀ n m L, IsPeriodicLift F' G' (range D'.w) n m L →
      ∃ L₀, IsPeriodicLift (F.comap (h 0)) (G.comap (h' 0)) (range D.w) n m L₀ ∧
        ∀ p ∈ z, liftValue (F.comap (h 0)) (G.comap (h' 0)) n m L₀ p =
          liftValue F' G' n m L (e p) := by
    intro n m L hL
    set L₁ : C(D.Surface, ℝ) := L.comp ⟨e, e.continuous⟩ with hL₁
    have hv : ∀ x, liftValue (F.comap (h 1)) (G.comap (h' 1)) n m L₁ x =
        liftValue F' G' n m L (e x) := fun x => by
      simp only [liftValue, hL₁, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hF'def, hG'def,
        CutFamily.combo_comap, e.symm_apply_apply]
    have hL₁' : IsPeriodicLift (F.comap (h 1)) (G.comap (h' 1)) (range D.w) n m L₁ := by
      refine ⟨fun x => ?_, fun y hy => ?_⟩
      · have := hL.1 (e x)
        simp only [hF'def, hG'def, CutFamily.combo_comap, e.symm_apply_apply] at this ⊢
        exact this
      · rw [hv]
        exact hL.2 _ (hw ▸ mem_image_of_mem e hy)
    obtain ⟨L₀, hL₀, hL₀v⟩ := exists_periodicLift_move hc hc'
      (fun y hy => hfix y (Or.inl hy)) 1 0 hL₁'
    exact ⟨L₀, hL₀, fun p hp => (hL₀v p (hfix p (Or.inr hp))).trans (hv p)⟩
  have himg : ∀ q ∈ z', ∃ p ∈ z, e p = q := fun q hq => by
    have : q ∈ e '' (z : Set D.Surface) := hz.symm ▸ hq
    exact this
  have hb : range D'.w ⊆ (F'.union ∪ G'.union)ᶜ := by
    rw [← hw]
    rintro _ ⟨y, hy, rfl⟩
    exact hoff y (Or.inl hy)
  have hQ : (z' : Set D'.Surface) ⊆ (F'.union ∪ G'.union)ᶜ := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := himg q hq
    exact hoff p (Or.inr hp)
  have hX := exists_crossingChart_of_union hF' hG'
  refine ⟨fun P hP => ?_, fun P hP hP0 x hx => ?_⟩
  · rw [← hF', ← hG'] at hP
    obtain ⟨n, m, L, hL, hLv⟩ := exists_periodicLift_of_isPeriodicDomain hb hP hX
    obtain ⟨L₀, hL₀, hL₀v⟩ := hback n m L hL
    obtain ⟨φ, hφ, hφv⟩ := hL₀.exists_isPeriodicDomain
    rw [hF0, hG0] at hφ
    have hzimg : z' = z.image e := by rw [← Finset.coe_inj, Finset.coe_image, hz]
    rw [hzimg, Finset.sum_image fun a _ b _ hab => e.injective hab, ← hD.vanishes φ hφ]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := hL₀v p hp
    rw [hφv, hLv _ (hoff p (Or.inr hp))] at this
    exact_mod_cast this.symm
  · rw [← hF', ← hG'] at hP hx
    have hwit : IsWitness F' G' (range D'.w) (z' : Set D'.Surface) := fun n m L hL hpos => by
      obtain ⟨L₀, hL₀, hL₀v⟩ := hback n m L hL
      exact hD.isWitness hF0 hG0 n m L₀ hL₀ fun p hp =>
        (hL₀v p hp).symm ▸ hpos _ (hz ▸ mem_image_of_mem e hp)
    exact hwit.periodicDomain_eq_zero hb (range_w_nonempty D') hQ hX hP
      (fun q hq => (hP0 q hq).ge) hx

/-- Rigidity is carried by a diffeomorphism of pointed diagrams. -/
theorem IsRigid.of_isPointedDiffeomorphism {z : Finset D.Surface} (hD : IsRigid D z)
    {z' : Finset D'.Surface} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (he : D.IsPointedDiffeomorphism D' e) (hz : e '' (z : Set D.Surface) = z') :
    IsRigid D' z' := by
  obtain ⟨-, hl, hu, hw⟩ := he
  have key : ∀ {n n' : ℕ} (γ : Fin n → Circle → D.Surface) (γ' : Fin n' → Circle → D'.Surface),
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') →
      Manifold3.circleSet γ' = e.toHomeomorph.symm ⁻¹' Manifold3.circleSet γ := by
    intro n n' γ γ' hγ
    rw [← Homeomorph.image_eq_preimage_symm, circleSet_eq_sUnion γ', ← hγ, sUnion_range,
      Manifold3.circleSet, image_iUnion]
    exact iUnion_congr fun i => range_comp _ _
  exact hD.of_motion e.toHomeomorph hw hz (fun _ => Homeomorph.refl _) (fun _ => Homeomorph.refl _)
    continuous_snd continuous_snd (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)
    (key _ _ hl) (key _ _ hu)

/-- Rigidity is kept by isotopies. -/
theorem IsRigid.of_isIsotopic {z : Finset D.Surface} (hD : IsRigid D z) {z' : Finset D'.Surface}
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface)) : IsRigid D' z' := by
  obtain ⟨e, hw, hz, hl, hu⟩ := h
  let eh : D.Surface ≃ₜ D'.Surface := e.toHomeomorph
  have hcl : IsClosed (range D'.w ∪ (z' : Set D'.Surface)) :=
    ((finite_range D'.w).union z'.finite_toSet).isClosed
  have key : ∀ {n n' : ℕ} (γ : Fin n → Circle → D.Surface) (γ' : Fin n' → Circle → D'.Surface),
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ γ i) γ' →
      ∃ h : I → D.Surface ≃ₜ D.Surface, Continuous (fun p : I × D.Surface => h p.1 p.2) ∧
        (∀ x, h 0 x = x) ∧ (∀ y ∈ range D.w ∪ (z : Set D.Surface), ∀ t, h t y = y) ∧
        Manifold3.circleSet γ' = eh.symm ⁻¹' (h 1 ⁻¹' Manifold3.circleSet γ) := by
    intro n n' γ γ' hγ
    obtain ⟨Φ, -, hΦ, hid, hfix, hcarry⟩ := exists_diffeotopy_of_isSmoothCircleIsotopy hcl
      isCompact_univ (subset_univ _) hγ
    refine ⟨fun t => (eh.trans (Φ (t : ℝ)).toHomeomorph.symm).trans eh.symm,
      eh.symm.continuous.comp (hΦ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (eh.continuous.comp continuous_snd))),
      fun x => ?_, fun y hy t => ?_, ?_⟩
    · show eh.symm ((Φ 0).symm (eh x)) = x
      have hx := (Φ 0).symm_apply_apply (eh x)
      rw [hid] at hx
      rw [hx]
      exact eh.symm_apply_apply x
    · show eh.symm ((Φ (t : ℝ)).symm (eh y)) = y
      have hey : eh y ∈ range D'.w ∪ (z' : Set D'.Surface) := by
        rcases hy with hy | hy
        · exact Or.inl (hw ▸ mem_image_of_mem e hy)
        · exact Or.inr (hz ▸ mem_image_of_mem e hy)
      have hy' := (Φ (t : ℝ)).symm_apply_apply (eh y)
      rw [hfix _ _ hey] at hy'
      rw [hy']
      exact eh.symm_apply_apply y
    · rw [circleSet_eq_sUnion γ', ← hcarry, sUnion_range, Manifold3.circleSet]
      ext x
      simp only [mem_iUnion, mem_image, mem_range, mem_preimage, Homeomorph.trans_apply,
        Function.comp_apply]
      constructor
      · rintro ⟨i, y, ⟨u, rfl⟩, rfl⟩
        refine ⟨i, u, ?_⟩
        show γ i u = eh.symm ((Φ (1 : ℝ)).symm (eh (eh.symm (Φ 1 (e (γ i u))))))
        rw [eh.apply_symm_apply, Diffeomorph.symm_apply_apply]
        exact (eh.symm_apply_apply _).symm
      · rintro ⟨i, u, hiu⟩
        refine ⟨i, e (γ i u), ⟨u, rfl⟩, ?_⟩
        have h2 : γ i u = eh.symm ((Φ (1 : ℝ)).symm (eh (eh.symm x))) := hiu
        rw [eh.apply_symm_apply] at h2
        show Φ 1 (eh (γ i u)) = x
        rw [h2, eh.apply_symm_apply, Diffeomorph.apply_symm_apply]
  obtain ⟨h₁, hc₁, hid₁, hfix₁, heq₁⟩ := key _ _ hl
  obtain ⟨h₂, hc₂, hid₂, hfix₂, heq₂⟩ := key _ _ hu
  exact hD.of_motion eh hw hz h₁ h₂ hc₁ hc₂ hid₁ hid₂
    (fun y hy t => ⟨hfix₁ y hy t, hfix₂ y hy t⟩) heq₁ heq₂

/-- A split function stays split with its two sets exchanged. -/
theorem isSplit_swap {X : Type*} [TopologicalSpace X] {A B : Set X} {φ : X → ℤ}
    (h : IsSplit A B φ) : IsSplit B A φ := fun p => by
  obtain ⟨U, hU, hp, f, g, hf, hg, hfg⟩ := h p
  exact ⟨U, hU, hp, g, f, hg, hf, fun x hx =>
    (hfg x ⟨hx.1, fun h => hx.2 h.symm⟩).trans (add_comm _ _)⟩

/-- A slid family avoids the points that the pants and the old family avoid. -/
theorem notMem_circleSet_of_isSmoothHandleslide {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {avoid : Set S} {n m : ℕ}
    {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S} (h : IsSmoothHandleslide avoid γ γ')
    {x : S} (hx : x ∈ avoid) (hxγ : x ∉ Manifold3.circleSet γ) :
    x ∉ Manifold3.circleSet γ' := by
  obtain ⟨perm, i, j, -, hsame, U, P, hU, hsub, hinj, hP, hd, hav, -, hset⟩ := h
  intro hmem
  obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
  obtain ⟨l, rfl⟩ := perm.surjective l
  rcases eq_or_ne l j with rfl | hlj
  · have hC : range (γ' (perm l)) ⊆ P '' Manifold3.discWithHoles 2 :=
      ((pants_image_topology hU hsub hinj hP hd).2.2 _ (hset ▸ Or.inr (Or.inr rfl))).1
    exact Set.disjoint_left.1 hav (hC hl) hx
  · exact hxγ (mem_iUnion.2 ⟨l, hsame l hlj ▸ hl⟩)

/-- Rigidity is kept by handleslides. -/
theorem IsRigid.of_isHandleslide {z : Finset D.Surface} (hD : IsRigid D z)
    {z' : Finset D'.Surface}
    (h : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface)) : IsRigid D' z' := by
  classical
  obtain ⟨e, hw, hz, hcase⟩ := h
  let eh : D.Surface ≃ₜ D'.Surface := e.toHomeomorph
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  obtain ⟨F', hF'⟩ := exists_cutFamily_of_circles D'.lower_isSmoothEmbedding D'.lower_disjoint
  obtain ⟨G', hG'⟩ := exists_cutFamily_of_circles D'.upper_isSmoothEmbedding D'.upper_disjoint
  have hcarry : ∀ {n : ℕ} (γ : Fin n → Circle → D.Surface) (H : CutFamily D.Surface (Fin n)),
      (∀ i, H.curve i = range (γ i)) → ∀ i, (H.comap eh.symm).curve i = range (e ∘ γ i) := by
    intro n γ H hH i
    show eh.symm ⁻¹' H.curve i = _
    rw [hH, ← Homeomorph.image_eq_preimage_symm]
    exact (range_comp e (γ i)).symm
  have hX := exists_crossingChart_of_union (union_eq_circleSet hF) (union_eq_circleSet hG)
  have hX' := exists_crossingChart_of_union (union_eq_circleSet hF') (union_eq_circleSet hG')
  have hFe := union_eq_circleSet (hcarry _ F hF)
  have hGe := union_eq_circleSet (hcarry _ G hG)
  -- the data of the corrected domain
  suffices hkey : ∀ φ : D'.Surface → ℤ,
      IsSplit (Manifold3.circleSet D'.lower) (Manifold3.circleSet D'.upper) φ →
      ∃ ψ : D'.Surface → ℤ, IsSplit (F.comap eh.symm).union (G.comap eh.symm).union ψ ∧
        (∀ x ∈ range D'.w ∪ (z' : Set D'.Surface), ψ x = φ x) ∧
        ((∀ x ∉ (F.comap eh.symm).union ∪ (G.comap eh.symm).union, ψ x = 0) →
          ∀ x ∉ Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper, φ x = 0) by
    have hpd : ∀ P, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D'.lower)
        (Manifold3.circleSet D'.upper) (range D'.w) P →
        ∃ ψ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
          (Manifold3.circleSet D.upper) (range D.w) ψ ∧ (∀ p ∈ z, ψ p = P (e p)) ∧
          ((∀ y ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, ψ y = 0) →
            ∀ x ∉ Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper, P x = 0) := by
      intro P hP
      have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
      obtain ⟨ψ, hψ, hval, hzero⟩ := hkey P (isSplit_of_isPeriodicDomain
        (union_eq_circleSet hF' ▸ F'.isClosed_union) (union_eq_circleSet hG' ▸ G'.isClosed_union)
        (fun _ hp => D'.exists_isCrossingChart hp) hP)
      have hψ' := hψ.comp eh.continuous
      simp only [CutFamily.union_comap, ← preimage_comp, Homeomorph.symm_comp_self, preimage_id,
        union_eq_circleSet hF, union_eq_circleSet hG] at hψ'
      refine ⟨ψ ∘ eh, isPeriodicDomain_of_isSplit hψ' fun y hy => ?_, fun p hp => ?_,
        fun h0 => hzero fun x hx => ?_⟩
      · have hey : e y ∈ range D'.w := hw ▸ mem_image_of_mem e hy
        exact (hval _ (Or.inl hey)).trans (hP.2.1 _ hey)
      · exact hval _ (Or.inr (hz ▸ mem_image_of_mem e hp))
      · rw [CutFamily.union_comap, CutFamily.union_comap, union_eq_circleSet hF,
          union_eq_circleSet hG] at hx
        have := h0 (eh.symm x) hx
        rwa [Function.comp_apply, eh.apply_symm_apply] at this
    refine ⟨fun P hP => ?_, fun P hP hP0 => ?_⟩
    · obtain ⟨ψ, hψ, hval, -⟩ := hpd P hP
      have himg : z' = z.image e := by rw [← Finset.coe_inj, Finset.coe_image, hz]
      rw [himg, Finset.sum_image (fun a _ b _ (hab : e a = e b) => e.injective hab), ← hD.vanishes ψ hψ]
      exact Finset.sum_congr rfl fun p hp => (hval p hp).symm
    · obtain ⟨ψ, hψ, hval, hzero⟩ := hpd P hP
      exact hzero (hD.eq_zero ψ hψ fun p hp =>
        (hval p hp).trans (hP0 _ (Finset.mem_coe.1 (hz ▸ mem_image_of_mem e hp))))
  have hoff : ∀ x ∈ range D'.w ∪ (z' : Set D'.Surface),
      x ∉ (F.comap eh.symm).union ∪ (G.comap eh.symm).union := by
    intro x hx hmem
    have hx' : x ∈ e '' (range D.w ∪ (z : Set D.Surface)) := by rwa [image_union, hw, hz]
    obtain ⟨y, hy, rfl⟩ := hx'
    rw [CutFamily.union_comap, CutFamily.union_comap, union_eq_circleSet hF,
      union_eq_circleSet hG] at hmem
    simp only [mem_union, mem_preimage, show eh.symm (e y) = y from eh.symm_apply_apply y] at hmem
    rcases hy with ⟨m, rfl⟩ | hy
    · exact D.w_notMem m hmem
    · exact hD.notMem_circleSet hy hmem
  have hold : ∀ {n m : ℕ} {γ : Fin n → Circle → D.Surface} (H : CutFamily D.Surface (Fin n))
      (_ : ∀ i, H.curve i = range (γ i)) (K : CutFamily D.Surface (Fin m)),
      (∀ p ∈ H.union ∩ K.union, ∃ c, Manifold3.IsCrossingChart univ H.union K.union p c) →
      ∀ l, ∃ y ∈ range (e ∘ γ l), y ∉ (K.comap eh.symm).union := by
    intro n m γ H hH K hHK l
    obtain ⟨p, hp⟩ := (H.isConnected l).nonempty
    obtain ⟨q, -, hq, hqK⟩ :=
      mem_closure_iff.1 (subset_closure_sdiff_union hHK l hp) univ isOpen_univ (mem_univ p)
    rw [hH] at hq
    obtain ⟨u, rfl⟩ := hq
    refine ⟨e (γ l u), ⟨u, rfl⟩, ?_⟩
    rw [CutFamily.union_comap, mem_preimage]
    exact fun h => hqK ((eh.symm_apply_apply (γ l u)) ▸ h)
  rcases hcase with ⟨hl, hsl⟩ | ⟨hu, hsl⟩
  · have hA : (F.comap eh.symm).union = Manifold3.circleSet D'.lower := by
      rw [hFe, circleSet_eq_sUnion, circleSet_eq_sUnion, ← hl]
      rfl
    intro φ hφ
    rw [← hA, ← union_eq_circleSet hG'] at hφ
    obtain ⟨ψ, hψ, hval, hzero⟩ := exists_isSplit_of_isSmoothHandleslide (F.comap eh.symm)
      (hcarry _ G hG) hG' hsl (by rw [hA, ← union_eq_circleSet hF']; exact hX')
      (hold G hG F (exists_crossingChart_swap hX)) hφ
    refine ⟨ψ, hψ, fun x hx => hval x hx (hoff x hx) ?_, fun h0 x hx => hzero h0 x ?_⟩
    · rw [union_eq_circleSet hG']
      exact notMem_circleSet_of_isSmoothHandleslide hsl hx fun h => hoff x hx (Or.inr (hGe ▸ h))
    · rwa [hA, union_eq_circleSet hG']
  · have hB : (G.comap eh.symm).union = Manifold3.circleSet D'.upper := by
      rw [hGe, circleSet_eq_sUnion, circleSet_eq_sUnion, ← hu]
      rfl
    intro φ hφ
    rw [← hB, ← union_eq_circleSet hF'] at hφ
    obtain ⟨ψ, hψ, hval, hzero⟩ := exists_isSplit_of_isSmoothHandleslide (G.comap eh.symm)
      (hcarry _ F hF) hF' hsl
      (by rw [hB, ← union_eq_circleSet hG']; exact exists_crossingChart_swap hX')
      (hold F hF G hX) (isSplit_swap hφ)
    refine ⟨ψ, isSplit_swap hψ,
      fun x hx => hval x hx (fun h => hoff x hx h.symm) ?_,
      fun h0 x hx => hzero (fun y hy => h0 y fun h => hy h.symm) x ?_⟩
    · rw [union_eq_circleSet hF']
      exact notMem_circleSet_of_isSmoothHandleslide hsl hx fun h => hoff x hx (Or.inl (hFe ▸ h))
    · rw [hB, union_eq_circleSet hF']
      exact fun h => hx h.symm

open Manifold3 in
/-- Rigidity is the same on the two sides of a stabilisation. -/
theorem isRigid_iff_of_isStabilisation {z : Finset D.Surface} {z' : Finset D'.Surface}
    (h : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    IsRigid D z ↔ IsRigid D' z' := by
  obtain ⟨p, f, hpA, hpB, hpw, hpz, hsrc, htgt, hA, hB, hw, hz⟩ := h.exists_punctured_homeomorph
  have hzs : ∀ x ∈ z, x ∈ f.source ∧ f x ∈ z' := fun x hx =>
    ⟨hsrc ▸ fun e => hpz (e ▸ hx), Finset.mem_coe.1 (hz ▸ mem_image_of_mem f hx)⟩
  have hzs' : ∀ y ∈ z', ∃ x ∈ z, f x = y := fun y hy => by
    have : y ∈ f '' (z : Set D.Surface) := hz.symm ▸ hy
    exact this
  constructor <;> intro hr
  · refine ⟨h.vanishesOnPeriodic_iff.1 hr.vanishes, fun P hP hP0 y hy => ?_⟩
    obtain ⟨φ, hφ, hval, -⟩ :=
      PointedDiagram.IsStabilisation.exists_isPeriodicDomain_pullback hsrc hpA hpB hpw hw hA hB hP
    have hyt : y ∈ f.target := not_not.1 fun hn => hy (htgt hn)
    have hys := f.map_target hyt
    have := hr.eq_zero φ hφ (fun x hx => (hval x (hzs x hx).1).trans (hP0 _ (hzs x hx).2))
      (f.symm y) fun h' => hy (by
        have := h'.imp (hA _ hys).1 (hB _ hys).1
        rwa [f.right_inv hyt] at this)
    rwa [hval _ hys, f.right_inv hyt] at this
  · refine ⟨h.vanishesOnPeriodic_iff.2 hr.vanishes, fun P hP hP0 y hy => ?_⟩
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hclA := isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1
    have hclB := isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2
    have hsplit := isSplit_of_isPeriodicDomain hclA hclB (fun _ => D.exists_isCrossingChart) hP
    obtain ⟨ψ, hψ, hval⟩ := Stab.exists_isSplit_pushforward f hsrc (fun x hx => (hA x hx).1)
      (fun x hx => (hB x hx).1) hclA hclB hpA hpB hsplit
    have hψw : ∀ x ∈ range D'.w, ψ x = 0 := by
      rw [← hw]
      rintro _ ⟨x, hx, rfl⟩
      rw [hval x (hsrc ▸ fun e => hpw (e ▸ hx))]
      exact hP.2.1 x hx
    have hzero : ∀ x ∈ f.source, x ∉ circleSet D.lower ∪ circleSet D.upper → P x = 0 :=
      fun x hx hxc => by
        rw [← hval x hx]
        refine hr.eq_zero ψ (isPeriodicDomain_of_isSplit hψ hψw) (fun q hq => ?_) _
          fun h' => hxc (h'.imp (hA x hx).2 (hB x hx).2)
        obtain ⟨q, hq', rfl⟩ := hzs' q hq
        exact (hval q (hzs q hq').1).trans (hP0 q hq')
    rcases eq_or_ne y p with rfl | hne
    · have hO : IsOpen (circleSet D.lower ∪ circleSet D.upper)ᶜ := (hclA.union hclB).isOpen_compl
      obtain ⟨N, hN, hyN, hNO, -, x, hx⟩ := Stab.exists_punctured_preconnected
        (Filter.inter_mem (hO.mem_nhds hy)
          ((hsplit.continuousOn.continuousAt (hO.mem_nhds hy)).preimage_mem_nhds
            ((isOpen_discrete {P y}).mem_nhds rfl)))
      rw [← show P x = P y from (hNO hx.1).2]
      exact hzero x (hsrc ▸ hx.2) (hNO hx.1).1
    · exact hzero y (hsrc ▸ hne) hy

/-- **Rigidity is kept by every move.** -/
theorem IsRigid.of_isMove {z : Finset D.Surface} (hD : IsRigid D z) {z' : Finset D'.Surface}
    (h : PointedDiagram.IsMove D (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    IsRigid D' z' := by
  rcases h with ⟨e, he, hz⟩ | h | h | h | h
  · exact hD.of_isPointedDiffeomorphism he hz
  · exact hD.of_isIsotopic h
  · exact hD.of_isHandleslide h
  · exact (isRigid_iff_of_isStabilisation h).1 hD
  · exact (isRigid_iff_of_isStabilisation h).2 hD

/-- Every chain of moves that starts at a rigid diagram runs through filtered admissible diagrams
and ends at a rigid one. -/
theorem IsRigid.filteredSteps {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2)
    (h : Relation.ReflTransGen (fun P Q : MarkedDiagram =>
      PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) P Q) :
    Relation.ReflTransGen FilteredStep P Q ∧ IsRigid Q.1 Q.2 := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hP⟩
  | tail _ hstep ih =>
    exact ⟨ih.1.tail ⟨hstep, (ih.2.of_isMove hstep).isFiltered⟩, ih.2.of_isMove hstep⟩

end FloerAnalysis.BP
