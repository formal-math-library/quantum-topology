/-
A torus whose group commutes with that of an end torus is parallel to an end torus.
-/
import Canon.Bridge.Proofs.Knot.Menasco.TorusTree
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ParallelSurfaces
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Distinct

/-!
# A torus whose group commutes with that of an end is parallel to it

The flat side between the torus and the end torus has closure carried by either torus, so, being
peripherally rigid, it is the product of the torus with the interval.

## Main results

* `Canon.TwoSidedCut.exists_product_of_flatSide`;
* `Canon.TwoSidedCut.exists_product_of_commute`.
-/

noncomputable section

open Set Function Topology MulAction
open scoped unitInterval Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

namespace TwoSidedCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [ConnectedSpace M] in
/-- A compact π₁-injective flat side between two π₁-injective tori, into whose union every loop
at them is homotopic, is a product of one with the interval in an orientable irreducible
3-manifold. -/
theorem exists_product_of_flatSide (hor : IsOrientableManifold 3 M) (hirr : IsIrreducible M)
    (C : TwoSidedCut M) (hC : Nonempty (C.surface ≃ₜ Circle × Circle))
    (hCi : IsPi1Injective C.surface) (D : TwoSidedCut M)
    (hD : Nonempty (D.surface ≃ₜ Circle × Circle)) (hDi : IsPi1Injective D.surface)
    (hCD' : Disjoint C.surface D.surface) {U : Set M} (hU : IsFlatSide U)
    (hfr : frontier U = C.surface ∪ D.surface) (hpre : IsPreconnected U) (hne : U.Nonempty)
    (hcptU : IsCompact (closure U)) (hUi : IsPi1Injective (closure U))
    (hloop : ∀ (z : M), z ∈ C.surface ∪ D.surface → ∀ l : Path z z, (∀ t, l t ∈ closure U) →
      ∃ η : Path z z, (∀ t, η t ∈ C.surface ∪ D.surface) ∧ qmk l = qmk η) :
    ∃ f : C(C.surface × I, M), IsEmbedding f ∧ (∀ s, f (s, 0) = s) ∧
      (∀ s, f (s, 1) ∈ D.surface) ∧ ∀ p, f p ∈ closure U := by
  classical
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hcptU
  have : ConnectedSpace (closure U) :=
    isConnected_iff_connectedSpace.1 ⟨hne.closure, hpre.closure⟩
  have := hU.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : PathConnectedSpace (closure U) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨φC⟩ := hC
  obtain ⟨φD⟩ := hD
  have : PathConnectedSpace C.surface :=
    φC.symm.surjective.pathConnectedSpace φC.symm.continuous
  have : PathConnectedSpace D.surface :=
    φD.symm.surjective.pathConnectedSpace φD.symm.continuous
  have hCs : manifoldInterior 2 C.surface = univ := by
    have h := image_manifoldInterior (n := 2) φC.symm
    rw [manifoldInterior_torus, image_univ, φC.symm.range_coe] at h
    exact h.symm
  have hCc := C.isCompact.isClosed
  have hDc := D.isCompact.isClosed
  have hCK : C.surface ⊆ closure U := fun x hx => frontier_subset_closure (hfr ▸ .inl hx)
  have hDK : D.surface ⊆ closure U := fun x hx => frontier_subset_closure (hfr ▸ .inr hx)
  -- either torus carries the group of the closure
  have hbij : ∀ {L L' : Set M}, IsPi1Injective L → IsClosed L → IsClosed L' → Disjoint L L' →
      C.surface ∪ D.surface ⊆ L ∪ L' → L ⊆ C.surface ∪ D.surface →
      ∀ (h : L ⊆ closure U) (z : L), Bijective (FundamentalGroup.map
        (⟨inclusion h, continuous_inclusion h⟩ : C(L, closure U)) z) :=
    fun {L L'} hLi hLc hL'c hd hsub hLX h z => by
      refine ⟨fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(closure U, M))) (hLi z), fun γ => ?_⟩
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
      obtain ⟨η, hη, hl⟩ := hloop z (hLX z.2) (l.map continuous_subtype_val) fun w => (l w).2
      have hηL : ∀ w, η w ∈ L :=
        Piece.forall_mem_left hLc hL'c hd η (fun w => hsub (hη w)) z.2
      refine ⟨FundamentalGroup.fromPath (qmk
        ⟨⟨fun w => ⟨η w, hηL w⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
          Subtype.ext η.target⟩), hUi _ ?_⟩
      exact congrArg FundamentalGroup.fromPath hl.symm
  have hbC := hbij hCi hCc hDc hCD' subset_rfl subset_union_left hCK
  have hbD := hbij (hDi) hDc hCc hCD'.symm (union_comm _ _).subset subset_union_right hDK
  -- no ball holds either torus
  have hnot : ∀ {L : Set M}, IsPi1Injective L → Nonempty (L ≃ₜ Circle × Circle) →
      ∀ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f →
        ¬ L ⊆ range f := by
    rintro L hLi ⟨φ⟩ f hf hsub
    obtain ⟨x, hx⟩ : L.Nonempty := ⟨_, (φ.symm (1, 1)).2⟩
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace (range f) := hf.toHomeomorph.symm.contractibleSpace
    have hinj : Injective (FundamentalGroup.map
        (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(L, range f)) ⟨x, hx⟩) :=
      fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(range f, M))) (hLi _)
    have : Infinite (FundamentalGroup L ⟨x, hx⟩) :=
      Infinite.of_injective _ ((MulEquiv.ofBijective _
        (fundamentalGroup_map_bijective_of_homeomorph φ ⟨x, hx⟩)).trans
          (FundamentalGroup.torusEquiv _ _)).symm.injective
    exact not_finite_iff_infinite.2 ‹_› (Finite.of_injective _ hinj)
  have hirrK : IsIrreducible (closure U) := by
    refine hU.isIrreducible isOpen_univ (hirr.of_homeomorph (Homeomorph.Set.univ M).symm)
      (subset_univ U) fun y hy f hf _ hsub => ?_
    have key : ∀ {L : Set M}, IsPreconnected L → L ⊆ frontier U → y ∈ L → L ⊆ range f :=
      fun {L} hL hLF hyL => (hL.subset_connectedComponentIn hyL hLF).trans hsub
    rcases hfr.subset hy with h | h
    · exact hnot hCi ⟨φC⟩ f hf (key (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
        (hfr ▸ subset_union_left) h)
    · exact hnot (hDi) ⟨φD⟩ f hf (key
        (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
        (hfr ▸ subset_union_right) h)
  have horK := hU.isOrientableManifold hne hor
  have hbd : ∀ z : closure U,
      z ∈ manifoldBoundary 3 (closure U) ↔ (z : M) ∈ C.surface ∪ D.surface := fun z => by
    rw [hU.manifoldBoundary_eq, mem_preimage, hfr]
  let jC : C(C.surface, manifoldBoundary 3 (closure U)) :=
    ⟨fun s => ⟨inclusion hCK s, (hbd _).2 (.inl s.2)⟩, by fun_prop⟩
  let jD : C(D.surface, manifoldBoundary 3 (closure U)) :=
    ⟨fun s => ⟨inclusion hDK s, (hbd _).2 (.inr s.2)⟩, by fun_prop⟩
  let ι' : C(manifoldBoundary 3 (closure U), closure U) := ⟨Subtype.val, continuous_subtype_val⟩
  let v : manifoldBoundary 3 (closure U) → M := fun z => ((z : closure U) : M)
  have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
  -- the boundary is π₁-injective
  have hinjB : ∀ {L L' : Set M} (h : L ⊆ closure U) (j : C(L, manifoldBoundary 3 (closure U))),
      ι'.comp j = ⟨inclusion h, continuous_inclusion h⟩ → IsClosed L → IsClosed L' →
      Disjoint L L' → C.surface ∪ D.surface ⊆ L ∪ L' →
      (∀ s, Bijective (FundamentalGroup.map (⟨inclusion h, continuous_inclusion h⟩ :
        C(L, closure U)) s)) → ∀ s, Injective (FundamentalGroup.map ι' (j s)) := by
    intro L L' h j hj hL hL' hd hsub hb s
    have hval : ∀ z, v (j z) = z := fun z => congrArg Subtype.val (DFunLike.congr_fun hj z)
    have hsurj : Surjective (FundamentalGroup.map j s) := fun γ => by
      obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
      have hm : ∀ w, v (η w) ∈ L := Piece.forall_mem_left hL hL' hd (η.map hv)
        (fun w => hsub ((hbd _).1 (η w).2)) (show v (j s) ∈ L by rw [hval]; exact s.2)
      refine ⟨FundamentalGroup.fromPath (qmk
        { toFun := fun w => ⟨_, hm w⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (show v (η 0) = s by rw [η.source, hval])
          target' := Subtype.ext (show v (η 1) = s by rw [η.target, hval]) }),
        congrArg (fun p => FundamentalGroup.fromPath (qmk p)) (Path.ext (funext fun w => ?_))⟩
      exact Subtype.ext (Subtype.ext (hval _))
    intro a a' haa
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨a', rfl⟩ := hsurj a'
    refine congrArg _ ((hj ▸ hb s).1 ?_)
    rw [fundamentalGroup_map_comp_apply, fundamentalGroup_map_comp_apply]
    exact haa
  have hM₀ : IsPi1Injective (manifoldBoundary 3 (closure U)) := fun z => by
    rcases (hbd z.1).1 z.2 with hz | hz
    · obtain ⟨s, rfl⟩ : ∃ s, jC s = z := ⟨⟨_, hz⟩, rfl⟩
      exact hinjB hCK jC rfl hCc hDc hCD' subset_rfl hbC _
    · obtain ⟨s, rfl⟩ : ∃ s, jD s = z := ⟨⟨_, hz⟩, rfl⟩
      exact hinjB hDK jD rfl hDc hCc hCD'.symm (union_comm _ _).subset hbD _
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨d₀⟩ := (inferInstance : Nonempty D.surface)
  have hcc : connectedComponent (jC s₀) = range jC := by
    refine Subset.antisymm ?_ ((isConnected_range jC.continuous).subset_connectedComponent
      (mem_range_self s₀))
    have hcl' : IsClopen (v ⁻¹' C.surface) :=
      ⟨hCc.preimage hv, (ext fun z => ⟨fun h h' => hCD'.ne_of_mem h h' rfl,
        fun h => ((hbd _).1 z.2).resolve_right h⟩ :
          v ⁻¹' C.surface = (v ⁻¹' D.surface)ᶜ) ▸ (hDc.preimage hv).isOpen_compl⟩
    exact (hcl'.connectedComponent_subset s₀.2).trans fun z hz => ⟨⟨_, hz⟩, rfl⟩
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  let κ : C.surface ≃ₜ connectedComponent (jC s₀) :=
    (jC.continuous.isClosedEmbedding fun a a' h => Subtype.ext
      (congrArg v h)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hcc.symm)
  have hac : jD d₀ ∉ connectedComponent (jC s₀) := by
    rw [hcc]
    rintro ⟨s, hs⟩
    exact hCD'.ne_of_mem s.2 d₀.2 (congrArg v hs)
  let γ : Quotient (ι' (jC s₀)) (ι' (jD d₀)) := qmk (PathConnectedSpace.somePath _ _)
  have hle : ∀ β : Quotient (jD d₀) (jD d₀), ∃ α : Quotient (jC s₀) (jC s₀),
      (α.map ι').trans γ = γ.trans (β.map ι') := fun β => by
    obtain ⟨α, hα⟩ :=
      (hbC s₀).2 (FundamentalGroup.fromPath (γ.trans ((β.map ι').trans γ.symm)))
    induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
    have h : (qmk (l.map jC.continuous)).map ι' = γ.trans ((β.map ι').trans γ.symm) := hα
    refine ⟨qmk (l.map jC.continuous), ?_⟩
    rw [h]
    simp [Path.Homotopic.Quotient.trans_assoc]
  have hge : ∀ α : Quotient (jC s₀) (jC s₀), ∃ β : Quotient (jD d₀) (jD d₀),
      (α.map ι').trans γ = γ.trans (β.map ι') := fun α => by
    obtain ⟨β, hβ⟩ :=
      (hbD d₀).2 (FundamentalGroup.fromPath (γ.symm.trans ((α.map ι').trans γ)))
    induction β using Path.Homotopic.Quotient.ind with | mk l => ?_
    have h : (qmk (l.map jD.continuous)).map ι' = γ.symm.trans ((α.map ι').trans γ) := hβ
    refine ⟨qmk (l.map jD.continuous), ?_⟩
    rw [h]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  -- the closure is a product
  have hbdne : (manifoldBoundary 3 (closure U)).Nonempty := ⟨_, (jC s₀).2⟩
  obtain ⟨P, _, _, _, _, _, _, o, g, hg, hgb, hP, hr, hgne, ψ, hψ⟩ :=
    hirrK.exists_sideModel horK hbdne
  obtain ⟨Φ₀⟩ := hg.nonempty_homeomorph_prod_of_boundary_groups hgb hgne
    (Chartwise.isPeripherallyRigid_of_chains o o (Chartwise.not_forall_isStageChain_univ hP) hg hgb
      (subset_univ _) hr hgne) ψ hψ horK
    (hirrK.subsingleton_piTwo_of_manifoldBoundary_nonempty horK hbdne) hM₀
    ⟨fun h => isEmpty_sphere_homeomorph_torus.false (φC.symm.trans (κ.trans h))⟩ hac γ hle hge
  let Φ : closure U ≃ₜ C.surface × I := Φ₀.trans (κ.symm.prodCongr (Homeomorph.refl I))
  -- its ends are the tori
  have hend : ∀ z : closure U,
      (z : M) ∈ C.surface ∪ D.surface ↔ (Φ z).2 = 0 ∨ (Φ z).2 = 1 := fun z => by
    rw [← mem_manifoldBoundary_prod_interval_iff hCs, ← image_manifoldBoundary Φ,
      Φ.injective.mem_set_image, hbd]
  have hconst : ∀ {L : Set M} [PreconnectedSpace L], L ⊆ C.surface ∪ D.surface →
      ∀ h : L ⊆ closure U, ∀ s t : L, (Φ (inclusion h s)).2 = (Φ (inclusion h t)).2 := by
    intro L _ hL h s t
    let q : L → ℝ := fun s => (Φ (inclusion h s)).2
    have hq : Continuous q := continuous_subtype_val.comp
      (continuous_snd.comp (Φ.continuous.comp (continuous_inclusion h)))
    have hval : ∀ s, q s = 0 ∨ q s = 1 := fun s => ((hend _).1 (hL s.2)).imp
      (fun h' => congrArg Subtype.val h') fun h' => congrArg Subtype.val h'
    refine Subtype.ext (by_contra fun hne => ?_)
    have hne' : q s ≠ q t := hne
    obtain ⟨z, hz⟩ : (2⁻¹ : ℝ) ∈ range q := by
      rcases hval s with hs | hs <;> rcases hval t with ht | ht
      · exact absurd (hs.trans ht.symm) hne'
      · exact mem_range_of_exists_le_of_exists_ge hq ⟨s, by rw [hs]; norm_num⟩
          ⟨t, by rw [ht]; norm_num⟩
      · exact mem_range_of_exists_le_of_exists_ge hq ⟨t, by rw [ht]; norm_num⟩
          ⟨s, by rw [hs]; norm_num⟩
      · exact absurd (hs.trans ht.symm) hne'
    rcases hval z with h' | h' <;> rw [hz] at h' <;> norm_num at h'
  -- the torus is one end, and every point of that end lies on it
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : closure U ≃ₜ C.surface × I,
      (∀ s : C.surface, (Ψ (inclusion hCK s)).2 = 0) ∧
        ∀ z : closure U, (z : M) ∈ C.surface ∪ D.surface ↔ (Ψ z).2 = 0 ∨ (Ψ z).2 = 1 := by
    rcases (hend (inclusion hCK s₀)).1 (.inl s₀.2) with h0 | h0
    · exact ⟨Φ, fun s => (hconst subset_union_left hCK s s₀).trans h0, hend⟩
    · refine ⟨Φ.trans ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph), fun s => ?_,
        fun z => (hend z).trans (or_comm.trans
          (or_congr unitInterval.symm_eq_zero.symm unitInterval.symm_eq_one.symm))⟩
      show unitInterval.symm (Φ (inclusion hCK s)).2 = 0
      rw [hconst subset_union_left hCK s s₀, h0, unitInterval.symm_one]
  obtain ⟨hΨ0, hΨend⟩ := hΨ
  have hΨD : ∀ p : C.surface × I, p.2 = 1 → ((Ψ.symm p : closure U) : M) ∈ D.surface := by
    intro p hp
    refine ((hΨend (Ψ.symm p)).2 (.inr (by rw [Ψ.apply_symm_apply, hp]))).resolve_left fun h => ?_
    have h1 : (Ψ (inclusion hCK ⟨_, h⟩)).2 = 0 := hΨ0 ⟨_, h⟩
    rw [show inclusion hCK ⟨_, h⟩ = Ψ.symm p from Subtype.ext rfl, Ψ.apply_symm_apply, hp] at h1
    exact one_ne_zero h1
  -- the end gives a homeomorphism of the torus
  have hDconst : ∀ d : D.surface, (Ψ (inclusion hDK d)).2 = 1 := fun d => by
    have hd : Ψ.symm (s₀, (1 : I)) = inclusion hDK ⟨_, hΨD (s₀, 1) rfl⟩ := Subtype.ext rfl
    rcases (hΨend (inclusion hDK d)).1 (.inr d.2) with h | h
    · exfalso
      let q : D.surface → ℝ := fun d => (Ψ (inclusion hDK d)).2
      have hq : Continuous q := continuous_subtype_val.comp
        (continuous_snd.comp (Ψ.continuous.comp (continuous_inclusion hDK)))
      obtain ⟨z, hz⟩ : (2⁻¹ : ℝ) ∈ range q := mem_range_of_exists_le_of_exists_ge hq
        ⟨d, by show ((Ψ (inclusion hDK d)).2 : ℝ) ≤ _; rw [h]; norm_num⟩
        ⟨⟨_, hΨD (s₀, 1) rfl⟩, by
          show _ ≤ ((Ψ (inclusion hDK ⟨_, hΨD (s₀, 1) rfl⟩)).2 : ℝ)
          rw [← hd, Ψ.apply_symm_apply]; norm_num⟩
      rcases (hΨend (inclusion hDK z)).1 (.inr z.2) with h' | h' <;>
        · change ((Ψ (inclusion hDK z)).2 : ℝ) = _ at hz
          rw [h'] at hz; norm_num at hz
    · exact h
  let a : C.surface → C.surface := fun s => (Ψ (inclusion hCK s)).1
  have hac' : Continuous a := continuous_fst.comp (Ψ.continuous.comp (continuous_inclusion hCK))
  have ha : ∀ s, Ψ (inclusion hCK s) = (a s, 0) := fun s => Prod.ext rfl (hΨ0 s)
  have hab : Bijective a := ⟨fun s t h => Subtype.ext (congrArg Subtype.val
    (Ψ.injective ((ha s).trans ((congrArg (·, (0 : I)) h).trans (ha t).symm))) :), fun x => by
    have hx : ((Ψ.symm (x, 0) : closure U) : M) ∈ C.surface := by
      refine ((hΨend (Ψ.symm (x, 0))).2 (.inl (by simp))).resolve_right fun h => ?_
      have h1 := hDconst ⟨_, h⟩
      rw [show inclusion hDK ⟨_, h⟩ = Ψ.symm (x, 0) from Subtype.ext rfl,
        Ψ.apply_symm_apply] at h1
      exact zero_ne_one h1
    exact ⟨⟨_, hx⟩, congrArg Prod.fst (Ψ.apply_symm_apply (x, 0))⟩⟩
  let f : C(C.surface × I, M) := ⟨fun p => Ψ.symm (a p.1, p.2), continuous_subtype_val.comp
    (Ψ.symm.continuous.comp ((hac'.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨f, (f.continuous.isClosedEmbedding fun p q h => ?_).isEmbedding, fun s => ?_,
    fun s => hΨD _ rfl, fun p => (Ψ.symm _).2⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Ψ.symm.injective (Subtype.ext h))
    exact Prod.ext (hab.1 h1) h2
  · exact congrArg Subtype.val (Ψ.symm_apply_eq.2 (ha s).symm)

/-- In an orientable irreducible 3-manifold without second homotopy, a π₁-injective torus whose
group commutes with that of the torus of an end is the start of a product that ends at that
torus, away from the ends. -/
theorem exists_product_of_commute (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    (hor : IsOrientableManifold 3 M) (hirr : IsIrreducible M) (C : TwoSidedCut M)
    (hC : Nonempty (C.surface ≃ₜ Circle × Circle)) (hCi : IsPi1Injective C.surface) {ι : Type*}
    [Finite ι] (D : ι → TwoSidedCut M) (hD : ∀ i, Nonempty ((D i).surface ≃ₜ Circle × Circle))
    (hDi : ∀ i, IsPi1Injective (D i).surface)
    (hcl : ∀ i, IsClosed ((D i).collar '' (univ ×ˢ Iic 0)))
    (hCD : ∀ i, Disjoint C.surface ((D i).collar '' (univ ×ˢ Iic 0)))
    (hDD : Pairwise fun i j =>
      Disjoint ((D i).collar '' (univ ×ˢ Iic 0)) ((D j).collar '' (univ ×ˢ Iic 0)))
    (hcpt : IsCompact (⋃ i, (D i).collar '' (univ ×ˢ Iio 0))ᶜ) {x₀ : M} {i : ι}
    {e : Piece x₀ C.surface} {b : Piece x₀ (D i).surface}
    (hcomm : ∀ g ∈ stabilizer (FundamentalGroup M x₀) e,
      ∀ h ∈ stabilizer (FundamentalGroup M x₀) b, Commute g h) :
    ∃ f : C(C.surface × I, M), IsEmbedding f ∧ (∀ s, f (s, 0) = s) ∧
      (∀ s, f (s, 1) ∈ (D i).surface) ∧
      ∀ p, f p ∈ (⋃ j, (D j).collar '' (univ ×ˢ Iio 0))ᶜ := by
  have hDcol : (D i).surface ⊆ (D i).collar '' (univ ×ˢ Iic 0) := fun x hx =>
    ⟨(⟨x, hx⟩, 0), ⟨trivial, le_refl (0 : ℝ)⟩, (D i).collar_zero _⟩
  obtain ⟨U, hU, hfr, hpre, hne, hsub, hUi, hloop⟩ :=
    C.exists_flatSide_of_commute hπ₂ hC hCi D hD hDi hcl hCD hDD hcomm
  obtain ⟨f, hf, hf0, hf1, hfU⟩ := C.exists_product_of_flatSide hor hirr hC hCi (D i) (hD i)
    (hDi i) ((hCD i).mono_right hDcol) hU hfr hpre hne
    (hcpt.of_isClosed_subset isClosed_closure hsub) hUi hloop
  exact ⟨f, hf, hf0, hf1, fun p => hsub (hfU p)⟩

end TwoSidedCut

end Canon

end
