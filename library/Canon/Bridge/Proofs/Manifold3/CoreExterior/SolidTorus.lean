/-
The exterior of an essential knot has injective boundary or is a solid torus.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Irreducible
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Sides
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.TubeComplement

/-!
# The boundary of the exterior of an essential core

The boundary torus of a tube is bicollared in the complement of the core, which is irreducible
when the core is essential. So it is injective on fundamental groups there, or it bounds a solid
torus there, which is then the exterior of the tube, or it lies in a ball, and then the core,
being homotopic to a longitude, would be null-homotopic. A space that is the union of two solid
tori glued along their boundary has cyclic group.

## Main results

* `Manifold3.CoreExterior.isPi1Injective_or_exists_tube`
* `Manifold3.CoreExterior.isPi1Injective_boundary`: for a group that is not cyclic.
-/

noncomputable section

open Set Metric Topology Function TopologicalSpace
open Canon (SolidTorus IsTube tubeCore knotExterior)

namespace Manifold3.CoreExterior

variable {X : Type} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X}

omit [T2Space X] in
/-- A connected set that meets an open connected set, which is the inside of a compact set
whose edge it avoids, lies inside. -/
theorem subset_of_meets {S K C : Set X} (hS : IsOpen S) (hK : IsClosed K) (hSK : S ⊆ K)
    (hC : IsPreconnected C) (hedge : Disjoint C (K \ S)) (hne : (C ∩ S).Nonempty) : C ⊆ S := by
  refine hC.subset_left_of_subset_union hS hK.isOpen_compl
    (disjoint_compl_right.mono_left hSK) (fun y hy => ?_) hne
  rcases em (y ∈ S) with h | h
  · exact Or.inl h
  · exact Or.inr fun hk => disjoint_left.1 hedge hy ⟨hk, h⟩

theorem isPreconnected_openPart : IsPreconnected SolidTorus.openPart := by
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
  convert isPreconnected_range (f := fun q : Circle × ball (0 : ℂ) 1 =>
    ((q.1, ⟨q.2, ball_subset_closedBall q.2.2⟩) : SolidTorus)) (by fun_prop) using 1
  ext p
  exact ⟨fun hp => ⟨(p.1, ⟨p.2, mem_ball_zero_iff.2 hp⟩), rfl⟩,
    fun ⟨q, hq⟩ => hq ▸ mem_ball_zero_iff.1 q.2.2⟩

omit [T2Space X] in
theorem isOpen_image_openPart (hτ : IsTube τ) : IsOpen (τ '' SolidTorus.openPart) := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  rw [show τ = fun p : SolidTorus => f (p.1, p.2) from funext hfτ, Canon.image_openPart_eq f]
  exact hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)

omit [T2Space X] in
theorem range_diff_image_openPart (hτ : IsTube τ) :
    range τ \ τ '' SolidTorus.openPart = τ '' range SolidTorus.boundaryMap := by
  rw [← image_univ, ← image_sdiff hτ.isEmbedding.injective,
    ← Canon.openPart_union_range_boundaryMap, union_sdiff_left, sdiff_eq_left.2]
  exact disjoint_left.2 fun p ⟨t, ht⟩ hp => SolidTorus.boundaryMap_notMem_openPart t (ht ▸ hp)

theorem isPreconnected_compl_range [PreconnectedSpace X] (hτ : IsTube τ) :
    IsPreconnected (range τ)ᶜ := by
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_compl_range
  obtain ⟨f, hf, hfτ⟩ := id hτ
  have hK : tubeCore τ = range fun z => f (z, 0) := congrArg range (funext fun z => hfτ _)
  have : PreconnectedSpace ↥(tubeCore τ)ᶜ := isPreconnected_iff_preconnectedSpace.1
    (hK ▸ (Canon.isConnected_compl_tube_core hf).isPreconnected)
  refine isPreconnected_iff_preconnectedSpace.2 ⟨?_⟩
  rw [← φ.surjective.range_eq]
  exact isPreconnected_range φ.continuous

/-- A tube in the complement of the core of another tube, with the same boundary, fills the
exterior of the other. -/
theorem range_eq_knotExterior [PreconnectedSpace X] (hτ : IsTube τ) {σ : SolidTorus → X}
    (hσ : IsTube σ) (hbd : σ '' range SolidTorus.boundaryMap = τ '' range SolidTorus.boundaryMap)
    (hcore : Disjoint (range σ) (tubeCore τ)) : range σ = knotExterior τ := by
  set S := σ '' SolidTorus.openPart
  set A := τ '' SolidTorus.openPart
  have hKσ : IsClosed (range σ) := (isCompact_range hσ.isEmbedding.continuous).isClosed
  have hKτ : IsClosed (range τ) := (isCompact_range hτ.isEmbedding.continuous).isClosed
  have hSA : Disjoint S A := disjoint_left.2 fun y hy hy' => by
    have hsub := subset_of_meets (isOpen_image_openPart hσ) hKσ (image_subset_range _ _)
      (isPreconnected_openPart.image τ hτ.isEmbedding.continuous.continuousOn)
      (by
        rw [range_diff_image_openPart hσ, hbd, ← range_diff_image_openPart hτ]
        exact disjoint_sdiff_right)
      ⟨y, hy', hy⟩
    exact disjoint_left.1 hcore
      (image_subset_range _ _ (hsub ⟨SolidTorus.core 1, by
        simp [SolidTorus.openPart, SolidTorus.core], rfl⟩)) ⟨1, rfl⟩
  have hSB : S ⊆ (range τ)ᶜ := fun y hy hy' => by
    by_cases h : y ∈ A
    · exact disjoint_left.1 hSA hy h
    · have : y ∈ σ '' range SolidTorus.boundaryMap :=
        hbd ▸ range_diff_image_openPart hτ ▸ ⟨hy', h⟩
      rw [← range_diff_image_openPart hσ] at this
      exact this.2 hy
  have hBS : (range τ)ᶜ ⊆ S := subset_of_meets (isOpen_image_openPart hσ) hKσ
    (image_subset_range _ _) (isPreconnected_compl_range hτ)
    (by
      rw [range_diff_image_openPart hσ, hbd]
      exact disjoint_compl_left.mono_right (image_subset_range _ _))
    ⟨σ (SolidTorus.core 1), hSB ⟨_, by simp [SolidTorus.openPart, SolidTorus.core], rfl⟩,
      ⟨_, by simp [SolidTorus.openPart, SolidTorus.core], rfl⟩⟩
  have hE : knotExterior τ = Aᶜ := by
    simp only [knotExterior, Canon.tubeExterior, iUnion_const, A]
  have hAτ : A ⊆ range τ := image_subset_range _ _
  have hσeq : range σ = S ∪ (range σ \ S) :=
    (union_sdiff_cancel (image_subset_range σ SolidTorus.openPart)).symm
  rw [hE, hσeq, show range σ \ S = range τ \ A from (range_diff_image_openPart hσ).trans
    (hbd.trans (range_diff_image_openPart hτ).symm), Subset.antisymm hSB hBS]
  ext y
  constructor
  · rintro (h | h)
    · exact fun h' => h (hAτ h')
    · exact h.2
  · exact fun h => (em (y ∈ range τ)).symm.imp id fun h' => ⟨h', h⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [SecondCountableTopology X]
  [PreconnectedSpace X]

/-- The boundary of the exterior of an essential core is injective on fundamental groups, or the
exterior is a tube. -/
theorem isPi1Injective_or_exists_tube (hirr : IsIrreducible X) (hτ : IsTube τ)
    (hess : ¬ (coreLoop hτ).Nullhomotopic) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 (knotExterior τ)) ∨
      ∃ σ : SolidTorus → X, IsTube σ ∧ range σ = knotExterior τ := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  have hop : IsOpen (tubeCore τ)ᶜ :=
    (range_coreLoop hτ ▸ (isCompact_range (coreLoop hτ).continuous).isClosed).isOpen_compl
  let U : Opens X := ⟨(tubeCore τ)ᶜ, hop⟩
  have hmem : ∀ p, f (TubeTorus.unpolar p) ∈ U := fun p ⟨z, hz⟩ =>
    TubeTorus.unpolar_snd_ne_zero p
      (congrArg Prod.snd (hf.injective ((hfτ _).symm.trans hz))).symm
  let e : Canon.Torus × ℝ → U := fun p => ⟨f (TubeTorus.unpolar p), hmem p⟩
  have he : IsOpenEmbedding e :=
    IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
      (hf.comp TubeTorus.isOpenEmbedding_unpolar : IsOpenEmbedding (Subtype.val ∘ e))
  have he0 : ∀ t, (e (t, 0) : X) = τ (SolidTorus.boundaryMap t) := fun t => by
    rw [hfτ]
    simp [e, TubeTorus.unpolar, SolidTorus.boundaryMap]
  have hU : IsIrreducible U := isIrreducible_compl_tubeCore hirr hτ hess
  let i : C(Canon.Torus, U) := ⟨fun x => e (x, 0), by fun_prop⟩
  by_cases hinj : ∀ a, Injective (FundamentalGroup.map i a)
  · left
    rw [hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_eq_univ_of_chartedSpace]
    let b := hτ.exteriorTorusMap
    have hb : IsEmbedding b := (b.continuous.isClosedEmbedding fun t u htu =>
      SolidTorus.boundaryMap_injective (hτ.isEmbedding.injective
        (congrArg Subtype.val htu))).isEmbedding
    refine Canon.isPi1Injective_range hb fun a l hl => Path.Homotopic.Quotient.eq.1 ?_
    refine (Canon.fundamentalGroup_map_injective_iff i a).1 (hinj a) (.mk l)
      (Path.Homotopic.Quotient.eq.2 ?_)
    let k : C(knotExterior τ, U) :=
      ⟨fun x => ⟨x, IsTube.notMem_tubeCore_of_mem_knotExterior x.2⟩, by fun_prop⟩
    obtain ⟨F⟩ := hl
    have hk : ∀ t, k (b t) = i t := fun t => Subtype.ext (he0 t).symm
    change (l.map i.continuous).Homotopic (Path.refl (i a))
    exact ⟨{
      toFun := fun q => k (F q)
      map_zero_left := fun t => (congrArg k (F.map_zero_left t)).trans (hk (l t))
      map_one_left := fun t => (congrArg k (F.map_one_left t)).trans (hk a)
      prop' := fun s t ht => by
        refine (congrArg k (F.eq_fst s ht)).trans ?_
        exact hk (l t) }⟩
  · push Not at hinj
    obtain ⟨a, ha⟩ := hinj
    rcases NormalSurfaces.CompressedTorus.exists_tube_or_ball (X := U) hU he a ha with
      ⟨σ, hσ, hσb⟩ | ⟨φ, hφ, hφT⟩
    · obtain ⟨g, hg, hgσ⟩ := id hσ
      refine Or.inr ⟨fun p => (σ p : X), ⟨_, U.isOpen.isOpenEmbedding_subtypeVal.comp hg,
        fun p => congrArg Subtype.val (hgσ p)⟩, range_eq_knotExterior hτ
          ⟨_, U.isOpen.isOpenEmbedding_subtypeVal.comp hg, fun p => congrArg Subtype.val (hgσ p)⟩
          ?_ ?_⟩
      · rw [show (fun p => (σ p : X)) = Subtype.val ∘ σ from rfl, image_comp, hσb, ← range_comp,
          ← range_comp]
        exact congrArg range (funext he0)
      · rw [disjoint_left]
        rintro _ ⟨p, rfl⟩
        exact (σ p).2
    · exfalso
      let γ : C(Circle, X) := ⟨fun z => τ (SolidTorus.boundaryMap (z, 1)),
        hτ.isEmbedding.continuous.comp (SolidTorus.continuous_boundaryMap.comp (by fun_prop))⟩
      have hsmall : ∀ s : unitInterval, ((s : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s => by
        simpa [abs_of_nonneg s.2.1] using s.2.2
      have hom : (coreLoop hτ).Homotopic γ := ⟨{
        toFun := fun q => τ (q.2, ⟨((q.1 : ℝ) : ℂ), hsmall q.1⟩)
        continuous_toFun := hτ.isEmbedding.continuous.comp (by fun_prop)
        map_zero_left := fun z => by simp [coreLoop, SolidTorus.core]
        map_one_left := fun z => by simp [γ, SolidTorus.boundaryMap] }⟩
      obtain ⟨y, hy⟩ := NormalSurfaces.CompressedTorus.nullhomotopic_of_subset_ball
        (U.isOpen.isOpenEmbedding_subtypeVal.comp hφ) γ (by
          rintro _ ⟨z, rfl⟩
          rw [image_comp]
          exact ⟨e ((z, 1), 0), hφT ⟨(z, 1), rfl⟩, he0 _⟩)
      exact hess ⟨y, hom.trans hy⟩

/-- The group of a solid torus is cyclic. -/
theorem isCyclic_fundamentalGroup_solidTorus (z : Circle) :
    IsCyclic (FundamentalGroup SolidTorus (SolidTorus.core z)) := by
  let c : C(Circle, SolidTorus) := ⟨SolidTorus.core, continuous_id.prodMk continuous_const⟩
  have hsmall : ∀ (s : unitInterval) (p : SolidTorus),
      ((s : ℝ) : ℂ) * (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s p => by
    simpa [abs_of_nonneg s.2.1] using
      mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)
  have hom : (c.comp ContinuousMap.fst).Homotopic (ContinuousMap.id SolidTorus) := ⟨{
    toFun := fun q => (q.2.1, ⟨((q.1 : ℝ) : ℂ) * (q.2.2 : ℂ), hsmall q.1 q.2⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Prod.ext rfl (Subtype.ext (by simp [c]; rfl))
    map_one_left := fun p => Prod.ext rfl (Subtype.ext (by simp)) }⟩
  have : IsCyclic (FundamentalGroup Circle z) :=
    isCyclic_of_surjective (Circle.fundamentalGroupEquiv z).symm.toMonoidHom
      (Circle.fundamentalGroupEquiv z).symm.surjective
  exact isCyclic_of_surjective _ (Canon.surjective_map_of_homotopic_id (f := c) (a₀ := z) rfl hom)

/-- In a space whose group is not cyclic the boundary of the exterior of an essential core is
injective on fundamental groups. -/
theorem isPi1Injective_boundary [LocallyPathConnectedSpace X] (hirr : IsIrreducible X)
    (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic)
    (hcyc : ∀ x : X, ¬ IsCyclic (FundamentalGroup X x)) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 (knotExterior τ)) := by
  refine (isPi1Injective_or_exists_tube hirr hτ hess).resolve_right ?_
  rintro ⟨σ, hσ, hrange⟩
  let E : SolidTorus ≃ₜ knotExterior τ :=
    hσ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let a := E (SolidTorus.core 1)
  have := isCyclic_fundamentalGroup_solidTorus 1
  have : IsCyclic (FundamentalGroup (knotExterior τ) a) :=
    isCyclic_of_surjective _ (FundamentalGroup.map_homeomorph_bijective E _).surjective
  have := hτ.pathConnectedSpace_knotExterior
  exact hcyc a (isCyclic_of_surjective _ (hτ.isDehnFillingBy_meridian.surjective_map a))

end Manifold3.CoreExterior

end
