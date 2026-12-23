/-
Canonical spiders of one triangulation for all Euler structures of a closed three-manifold.
-/
import Canon.Bridge.Proofs.EulerStructure.Vect.CanonicalExists
import Canon.Lemmas.EulerStructure.DifferenceClass.ArcChain
import Canon.Lemmas.EulerStructure.Vect.PushHomologous

/-!
# One triangulation for all Euler structures

One diffeomorphism moves the barycentres of a triangulation into a cell, and each field is then
the singular field of this triangulation off a ball around them, up to homology.  The spiders in
these balls differ in one leg: the ball pushes which carry one ball to another fix all barycentres
but one.

Turaev, *Euler structures, nonsingular vector fields, and torsions of Reidemeister type*,
section 6.

## Main results

* `EulerVect.exists_spiders`: the triangulation, the balls, the fields and the legs.
-/

universe u

open Set Metric Function AbstractSimplicialComplex AlgebraicTopology SingularSimplex
open Topology Topology.CWComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {A : Set M} {k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-- Conjugates of ball pushes are ball pushes. -/
theorem IsBallPush.conj (hk : IsBallPush A k) (h : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    IsBallPush (h ⁻¹' A) ((h.trans k).trans h.symm) := by
  induction hk with
  | refl =>
    have : (h.trans (Diffeomorph.refl 𝓘(ℝ, E) M ∞)).trans h.symm = Diffeomorph.refl _ M ∞ :=
      Diffeomorph.ext h.symm_apply_apply
    rw [this]
    exact .refl
  | @step k s hk φ hφ hs hA ih =>
    have : (h.trans (k.trans s)).trans h.symm =
        ((h.trans k).trans h.symm).trans ((h.trans s).trans h.symm) :=
      Diffeomorph.ext fun x => congrArg (fun y => h.symm (s y)) (h.apply_symm_apply _).symm
    refine this ▸ ih.step (h.symm ∘ φ) (h.symm.toHomeomorph.isOpenEmbedding.comp hφ)
      (fun x hx => ?_) fun a ha => ?_
    · refine (congrArg h.symm (hs (h x) fun ⟨y, hy, e⟩ => hx ⟨y, hy, ?_⟩)).trans
        (h.symm_apply_apply x)
      exact (congrArg h.symm e).trans (h.symm_apply_apply x)
    · exact (congrArg h.symm (hA _ ha)).trans (h.symm_apply_apply a)

end

section

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : M → W} {T : TriangulationB M}

/-- **The adapted field, the triangulation kept in place.** -/
theorem exists_adaptedField_self [Nonempty M] (hι : IsImmersion E3 ι) (hT : T.IsOfClass 𝓘(ℝ, E3) 1)
    (hp : IsPure T) :
    ∃ (ψ : E3 → M) (i : Fin T.numVertices),
      IsOpenEmbedding ψ ∧ (∀ s (hs : s ∈ T.faces), T.barycentre s hs ∈ range ψ) ∧
      ∀ ⦃v : M → E3⦄, Continuous (fun x => ambient ι x (v x)) → (∀ x, v x ≠ 0) →
        ∃ (k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M) (R : ℝ) (u : M → E3), 0 < R ∧
          IsBallPush ({x | singularField hp x = 0} \ {T.barycentre {i} (T.singleton_mem i)}) k ∧
          (∀ x, singularField hp x = 0 → k x = x) ∧
          {x | singularField hp x = 0} ⊆ ψ '' ball 0 R ∧
          Continuous (fun x => ambient ι x (u x)) ∧ (∀ x, u x ≠ 0) ∧
          (∀ x ∉ ψ '' ball 0 R, u x = push k (singularField hp) x) ∧
          Deformation ι ∅ v u := by
  obtain ⟨ψ, h, i, hψ, hb, H⟩ := exists_adaptedField hι hT hp
  have hh : ∀ v : M → E3, push h.symm (push h v) = v := fun v => by
    rw [← push_trans]
    exact funext fun x => push_eq_of_eventually_eq_id _ _
      (Filter.Eventually.of_forall h.symm_apply_apply)
  refine ⟨h.symm ∘ ψ, i, h.symm.toHomeomorph.isOpenEmbedding.comp hψ, fun s hs => ?_,
    fun v hv hv0 => ?_⟩
  · obtain ⟨y, hy⟩ := hb s hs
    exact ⟨y, (congrArg h.symm hy).trans (h.symm_apply_apply _)⟩
  obtain ⟨k, R, u, hR, hk, hkZ, hZ, hu, hu0, hue, hdef⟩ := H (continuous_push hι hv h)
    fun x => mt (push_eq_zero_iff h v).1 (hv0 _)
  refine ⟨(h.trans k).trans h.symm, R, push h.symm u, hR, (hk.conj h).mono ?_, fun x hx => ?_,
    fun x hx => ?_, continuous_push hι hu h.symm, fun x => mt (push_eq_zero_iff h.symm u).1 (hu0 _),
    fun x hx => ?_, ?_⟩
  · rintro x ⟨hx, hxi⟩
    exact ⟨mem_image_of_mem _ hx, fun e => hxi (h.injective e)⟩
  · exact (congrArg h.symm (hkZ _ (mem_image_of_mem _ hx))).trans (h.symm_apply_apply x)
  · obtain ⟨y, hy, e⟩ := hZ (mem_image_of_mem _ hx)
    exact ⟨y, hy, (congrArg h.symm e).trans (h.symm_apply_apply x)⟩
  · obtain ⟨y, rfl⟩ : ∃ y, h.symm y = x := ⟨h x, h.symm_apply_apply x⟩
    rw [push_trans, push_apply, push_apply, hue y fun ⟨z, hz, e⟩ => hx ⟨z, hz, congrArg h.symm e⟩]
  · have := hdef.push hι h.symm
    rwa [hh, image_empty] at this

end

variable {M : Type u} [TopologicalSpace M]

/-- **A spider with given legs** to the barycentres, inside a set holding them. -/
theorem exists_eulerChain_legs (T : TriangulationB M)
    (hχ : letI := T.cwComplex
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set M) n => (1 : ℤ)) = 0)
    {p : M} (α : ∀ z, Path p z) (U : Set M)
    (hU : ∀ s (hs : s ∈ T.faces), ∀ t, α (T.barycentre s hs) t ∈ U) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ ξ : EulerChain M,
      (∀ c, ξ.point c = T.barycentre c.2.down.1 c.2.down.2.1) ∧
      ξ.chain = signedCellSum (fun c : Σ n, cell (Set.univ : Set M) n => simplexChain
        (toMap (ofPath (α (T.barycentre c.2.down.1 c.2.down.2.1))))) ∧
      ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)))).f 1).hom ζ = ξ.chain := by
  let := T.cwComplex
  have := T.finite_cwComplex
  let A : (Σ n, cell (Set.univ : Set M) n) → C(stdSimplex ℝ (Fin 2), M) := fun c =>
    toMap (ofPath (α (T.barycentre c.2.down.1 c.2.down.2.1)))
  have h0 : ∀ c, A c (stdSimplex.vertex 0) = p := fun c => by simp [A, toMap_ofPath]
  have h1 : ∀ c, A c (stdSimplex.vertex 1) = T.barycentre c.2.down.1 c.2.down.2.1 := fun c => by
    simp [A, toMap_ofPath]
  have hAU : ∀ c s, A c s ∈ U := fun c s => by
    simp only [A, toMap_ofPath]
    exact hU _ _ _
  refine ⟨{ chain := signedCellSum fun c => simplexChain (A c)
            point := fun c => T.barycentre c.2.down.1 c.2.down.2.1
            point_mem := fun c => TriangulationB.Simplex.barycentre_mem_openCell c.2.down
            d_chain := ?_ }, fun c => rfl, rfl, ?_⟩
  · rw [d_signedCellSum_simplexChain]
    simp only [h0, h1, signedCellSum_const, hχ, zero_smul, sub_zero]
  · refine ⟨signedCellSum fun c => simplexChain
      (⟨fun s => ⟨A c s, hAU c s⟩, by fun_prop⟩ : C(stdSimplex ℝ (Fin 2), U)), ?_⟩
    refine (map_signedCellSum ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)))).f 1).hom.toAddMonoidHom
          _).trans (congrArg signedCellSum (funext fun c => ?_))
    exact map_simplexChain _ _

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M] {T : TriangulationB M}

/-- **One triangulation for all Euler structures**, which is any triangulation of class `C¹`. -/
theorem exists_spiders {e : Fin 3 → (x : M) → TangentSpace 𝓘(ℝ, E3) x}
    (he : IsLocalFrameOn 𝓘(ℝ, E3) E3 ∞ e univ) (hT : T.IsOfClass 𝓘(ℝ, E3) 1) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (ξ₀ : EulerChain M) (Z : Set M) (g : ∀ x : M, TangentSpace 𝓘(ℝ, E3) x) (p q : M)
      (σ : ∀ z, Path p z),
      Z.Finite ∧ q ∈ Z ∧
      Continuous (fun x => (⟨x, g x⟩ : TangentBundle 𝓘(ℝ, E3) M)) ∧ (∀ x ∉ Z, g x ≠ 0) ∧
      ∀ S : SmoothEulerStructure 𝓘(ℝ, E3) M,
        ∃ (ψ : E3 → M) (K : Set M) (u : ∀ x : M, TangentSpace 𝓘(ℝ, E3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField 𝓘(ℝ, E3) u) (α : ∀ z, Path p z)
          (ξ : EulerChain M),
          IsOpenEmbedding ψ ∧ IsClosed K ∧ K ⊆ range ψ ∧ Z ⊆ K ∧
          SmoothEulerStructure.mk u hu = S ∧ (∀ x ∉ K, u x = g x) ∧
          (∀ z ∈ Z, ∀ t, α z t ∈ range ψ) ∧
          (∀ z ∈ Z, z ≠ q → simplexChain (toMap (ofPath (α z))) -
            simplexChain (toMap (ofPath (σ z))) ∈ LinearMap.range
              ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).d 2 1).hom) ∧
          ξ.point = ξ₀.point ∧
          SmoothEulerStructure.IsCanonical 𝓘(ℝ, E3) T (EulerStructure.mk ξ) S ∧
          ξ.chain - ξ₀.chain -
            (simplexChain (toMap (ofPath (α q))) - simplexChain (toMap (ofPath (σ q)))) ∈
              LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).d 2 1).hom := by
  classical
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  have : Nonempty M := inferInstance
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨N, ι, hι1, -, hι2⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E3)) (M := M)
  have hι : IsImmersion E3 ι := ⟨hι1, hι2⟩
  have hp : IsPure T := isPure_of_manifold
  have htot : ∀ {u : M → E3}, Continuous (fun x => ambient ι x (u x)) →
      Continuous (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, E3) M)) := fun {u} hu =>
    continuous_iff_continuousAt.2 fun x => by
      have h := (hι.continuousWithinAt_ambient_iff (p := id) (u := u) (s := univ) (z := x)
        continuousWithinAt_id).1 hu.continuousWithinAt
      rwa [continuousWithinAt_univ] at h
  obtain ⟨ψ, i, hψ, hψb, hadapt⟩ := exists_adaptedField_self hι hT hp
  set Z : Set M := {x | singularField hp x = 0} with hZdef
  have hZr : Z = range fun s : {s // s ∈ T.faces} => T.barycentre s.1 s.2 :=
    setOf_singularField_eq_zero hT hp
  have hmem : ∀ s (hs : s ∈ T.faces), T.barycentre s hs ∈ Z := fun s hs =>
    hZr ▸ ⟨⟨s, hs⟩, rfl⟩
  set q : M := T.barycentre {i} (T.singleton_mem i)
  have hbar : ∀ s (hs : s ∈ T.faces), T.barycentre s hs = q → s = {i} := fun s hs hsq => by
    rw [← carrier_barycentre (T := T) hs, hsq, carrier_barycentre]
  -- a second barycentre is the base point
  obtain ⟨τ, -, -, hτ, -⟩ := exists_tetrahedronTree (T := T)
  set p : M := T.barycentre τ hτ.1
  have hpA : p ∈ Z \ {q} := ⟨hmem _ _, fun hpq => by
    have hc := congrArg Finset.card (hbar _ _ hpq)
    rw [hτ.2, Finset.card_singleton] at hc
    exact absurd hc (by norm_num)⟩
  have hzψ : ∀ z ∈ Z, z ∈ range ψ := fun z hz => by
    rw [hZr] at hz
    obtain ⟨s, rfl⟩ := hz
    exact hψb _ s.2
  obtain ⟨a, ha⟩ := hzψ p hpA.1
  let σ : ∀ z, Path p z := fun z => if hz : ∃ y, ψ y = z then
    ((Path.segment a hz.choose).map hψ.continuous).cast ha.symm hz.choose_spec.symm
    else PathConnectedSpace.somePath p z
  have hσ : ∀ (R : ℝ), p ∈ ψ '' ball 0 R → ∀ z ∈ ψ '' ball 0 R, ∀ t, σ z t ∈ ψ '' ball 0 R := by
    rintro R ⟨a', ha', hpa⟩ z ⟨y, hy, rfl⟩ t
    have hz : ∃ y', ψ y' = ψ y := ⟨y, rfl⟩
    simp only [σ, dif_pos hz, Path.cast_coe, Path.map_coe, comp_apply]
    refine mem_image_of_mem _ ((convex_ball (0 : E3) R).segment_subset (x := a) (y := hz.choose)
      ?_ ?_ ((Path.range_segment a hz.choose).le ⟨t, rfl⟩))
    · rwa [hψ.injective (ha.trans hpa.symm)]
    · rwa [hψ.injective hz.choose_spec]
  obtain ⟨ξ₀, hξ₀p, hξ₀, -⟩ := exists_eulerChain_legs T signedCellSum_one_eq_zero σ univ
    fun _ _ _ => mem_univ _
  refine ⟨ξ₀, Z, singularField hp, p, q, σ, hZr ▸ finite_range _, hmem _ _,
    htot (continuous_singularField hι hT hp), fun x hx => hx, fun S => ?_⟩
  obtain ⟨⟨v₀, hv⟩, rfl⟩ := Quotient.exists_rep S
  let v : M → E3 := v₀
  have hvc : Continuous fun x => ambient ι x (v x) := continuous_iff_continuousAt.2 fun x => by
    have h' := (hι.continuousWithinAt_ambient_iff (p := id) (u := fun y => v y) (s := univ) (z := x)
      continuousWithinAt_id).2 hv.1.continuousWithinAt
    rwa [continuousWithinAt_univ] at h'
  obtain ⟨k, R, u, hR, hkb, hkZ, hZR, hu, hu0, hue, hdef⟩ := hadapt hvc hv.2.1
  have hkZ' : ∀ z ∈ Z, k.symm z = z := fun z hz => by
    conv_lhs => rw [← hkZ z hz]
    exact k.symm_apply_apply z
  let u' : M → E3 := push k.symm u
  have hu' : Continuous fun x => ambient ι x (u' x) := continuous_push hι hu k.symm
  have hu'0 : ∀ x, u' x ≠ 0 := fun x h0 => hu0 _ ((push_eq_zero_iff k.symm u).1 h0)
  have hmk : SmoothEulerStructure.mk (fun x => u' x) (hι.isRelativeVectorField hu' hu'0) =
      SmoothEulerStructure.mk v₀ hv :=
    Quotient.sound (((IsBallPush.homologous_push he hι hu hu0 hkb.symm)).trans
      (hdef.symm.homologous hι))
  set φ : E3 → M := k.symm ∘ ψ ∘ (Homeomorph.smulOfNeZero R hR.ne' : E3 ≃ₜ E3)
  have hφ : IsOpenEmbedding φ := k.symm.toHomeomorph.isOpenEmbedding.comp
    (hψ.comp (Homeomorph.isOpenEmbedding _))
  have hφb : φ '' ball 0 1 = k.symm '' (ψ '' ball 0 R) := by
    rw [← smul_unitBall_of_pos hR, ← image_smul, ← image_comp, ← image_comp]
    rfl
  have hue' : ∀ x ∉ k.symm '' (ψ '' ball 0 R), u' x = singularField hp x := fun x hx => by
    obtain ⟨y, rfl⟩ := k.symm.surjective x
    have hy : y ∉ ψ '' ball 0 R := fun hm => hx (mem_image_of_mem _ hm)
    show push k.symm u (k.symm y) = _
    rw [push_apply, hue y hy, ← push_apply k.symm (push k (singularField hp)) y, ← push_trans]
    exact push_eq_of_eventually_eq_id _ _ (Filter.Eventually.of_forall k.symm_apply_apply)
  let α : ∀ z, Path p z := fun z => if hz : z ∈ Z then
    ((σ z).map k.symm.continuous).cast (hkZ' p hpA.1).symm (hkZ' z hz).symm
    else PathConnectedSpace.somePath p z
  have hα : ∀ z ∈ Z, ∀ t, α z t ∈ k.symm '' (ψ '' ball 0 R) := fun z hz t => by
    simp only [α, dif_pos hz, Path.cast_coe, Path.map_coe, comp_apply]
    exact mem_image_of_mem _ (hσ R (hZR hpA.1) z (hZR hz) t)
  have hhom : ∀ z ∈ Z, z ≠ q → simplexChain (toMap (ofPath (α z))) -
      simplexChain (toMap (ofPath (σ z))) ∈ LinearMap.range
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).d 2 1).hom := fun z hz hzq => by
    have hh := hkb.symm.path_map_homotopic hpA ⟨hz, hzq⟩ (σ z)
    obtain ⟨w, hw⟩ := exists_d_eq_sub_of_homotopic hh
    refine ⟨w, hw.trans ?_⟩
    simp only [α, dif_pos hz]
  obtain ⟨ξ, hξp, hξ, ζ, hζ⟩ := exists_eulerChain_legs T signedCellSum_one_eq_zero α
    (φ '' ball 0 1) fun s hs t => hφb ▸ hα _ (hmem s hs) t
  refine ⟨fun y => k.symm (ψ y), k.symm '' (ψ '' closedBall 0 R), fun x => u' x,
    hι.isRelativeVectorField hu' hu'0, α, ξ,
    k.symm.toHomeomorph.isOpenEmbedding.comp hψ, ?_, ?_, ?_, hmk,
    fun x hx => hue' x fun hm => hx (image_mono (image_mono ball_subset_closedBall) hm),
    fun z hz t => ?_, hhom, funext fun c => (hξp c).trans (hξ₀p c).symm, ?_, ?_⟩
  · exact (((isCompact_closedBall (0 : E3) R).image hψ.continuous).image
      k.symm.continuous).isClosed
  · rw [← image_comp]
    exact image_subset_range _ _
  · exact fun z hz => ⟨z, image_mono ball_subset_closedBall (hZR hz), hkZ' z hz⟩
  · obtain ⟨_, ⟨y, -, rfl⟩, e'⟩ := hα z hz t
    exact ⟨y, e'⟩
  · refine SmoothEulerStructure.isCanonical_iff_exists_ball.2 ⟨hT,
      fun n j => ⟨j.down.1, j.down.2.1, j.down.2.2, T.closedCell_cwComplex j.down⟩,
      fun s hs => ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel
          (T.nonempty_of_mem s hs).card_pos).symm⟩,
        (Nat.sub_add_cancel (T.nonempty_of_mem s hs).card_pos).symm,
        T.closedCell_cwComplex _⟩,
      ξ, rfl, fun c s hs hc => ?_, φ, hφ, ⟨ζ, hζ⟩, fun x => u' x,
      hι.isRelativeVectorField hu' hu'0, hmk, ?_⟩
    · obtain rfl : c.2.down.1 = s := TriangulationB.eq_of_simplex_eq c.2.down.2.1 hs
        ((T.closedCell_cwComplex c.2.down).symm.trans hc)
      rw [hξp]
      exact ⟨T.barycentreCoord _ c.2.down.2.1, fun j => rfl, rfl⟩
    · exact fun s hs g hg y hy hyA L hL => (hue' _ (hφb ▸ hyA)).trans
        (isCanonicalFieldOn_singularField hT hp _ s hs g hg y hy hyA L hL)
  · set c₀ : Σ n, cell (Set.univ : Set M) n := T.cellEquivFaces.symm ⟨{i}, T.singleton_mem i⟩
    have hc₀ : T.barycentre c₀.2.down.1 c₀.2.down.2.1 = q := rfl
    have : _root_.Finite (Σ n, cell (Set.univ : Set M) n) := RelCWComplex.finite_cells_of_finite
    have : Fintype (Σ n, cell (Set.univ : Set M) n) := Fintype.ofFinite _
    rw [hξ, hξ₀, ← signedCellSum_sub, signedCellSum_eq_finsum, finsum_eq_sum_of_fintype,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
    rw [hc₀, show (-1 : ℤ) ^ c₀.1 = 1 from rfl, one_smul, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun c hc =>
      zsmul_mem (hhom _ (hmem c.2.down.1 c.2.down.2.1) fun hcq => ?_) _
    refine Finset.ne_of_mem_erase hc ?_
    exact T.cellEquivFaces.injective ((Subtype.ext (hbar _ _ hcq)).trans
      (T.cellEquivFaces.apply_symm_apply _).symm)

end EulerVect
