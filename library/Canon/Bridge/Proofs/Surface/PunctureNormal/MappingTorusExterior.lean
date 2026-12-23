/-
The mapping torus of a surface less open discs which a diffeomorphism permutes.
-/
import Canon.Bridge.Proofs.Surface.SmallDiscs
import Canon.Lemmas.CircleFibration.SolidKleinBottle
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The exterior of the orbits of discs in a mapping torus

A diffeomorphism of a closed oriented surface which permutes parametrised discs, carrying one
parametrisation to the next, restricts to the surface less the open discs.  The mapping torus of
the restriction is a compact orientable 3-manifold whose boundary is a union of tori, one for
each cycle of discs: the torus swept by a circle during one period.

## Main results

* `Manifold.exists_mappingTorus_compl_discs`: the manifold.
-/

open Set Function Metric Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The circle in the coordinates of the plane. -/
private def rimPoint (w : Circle) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (w : ℂ)

private theorem norm_rimPoint (w : Circle) : ‖rimPoint w‖ = 1 := by
  rw [rimPoint, LinearIsometryEquiv.norm_map, Circle.norm_coe]

private theorem exists_rimPoint_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ w, rimPoint w = v := by
  refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm v, ?_⟩, ?_⟩
  · exact mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map, hv])
  · exact Complex.orthonormalBasisOneI.repr.apply_symm_apply v

private theorem rimPoint_injective : Injective rimPoint := fun _ _ h =>
  Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h)

private theorem continuous_rimPoint : Continuous rimPoint :=
  Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val

/-- In the mapping torus of a homeomorphism which carries a family of disjoint circles to each
other by `σ`, keeping their parametrisations, the image of each circle times the line is a
torus. -/
private theorem exists_tori {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    {n : ℕ} {G : X ≃ₜ X} {q : X × ℝ → M} (hq : MappingTorusB.IsPresentation G q)
    {σ : Equiv.Perm (Fin n)} {γ : Fin n → Circle → X} (hγ : ∀ i, Continuous (γ i))
    (hinj : ∀ i j w w', γ i w = γ j w' → i = j ∧ w = w')
    (hG : ∀ i w, G (γ i w) = γ (σ i) w) :
    ∃ T : Fin n → Set M, (∀ i, Nonempty (↥(T i) ≃ₜ Circle × Circle)) ∧
      (∀ i, T i = q '' (range (γ i) ×ˢ univ)) ∧
        ∀ i j, (T i ∩ T j).Nonempty → T i = T j := by
  have hzpow : ∀ (m : ℤ) i w, (G ^ m) (γ i w) = γ ((σ ^ m) i) w := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro i w
      rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, hG, ih]
      rfl
    | pred m ih =>
      intro i w
      have hinv : G⁻¹ (γ i w) = γ (σ⁻¹ i) w := G.injective (by
        rw [hG]
        simp [Homeomorph.inv_apply])
      rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, hinv, ih]
      rfl
  refine ⟨fun i => q '' (range (γ i) ×ˢ univ), fun i => ?_, fun i => rfl, fun i j h => ?_⟩
  · -- one period
    set L : ℤ := (Function.minimalPeriod (σ • ·) i : ℤ) with hL
    have hL0 : L ≠ 0 := Int.natCast_ne_zero.2
      (minimalPeriod_pos_iff_mem_periodicPts.2
        (Function.mem_periodicPts.2 ⟨orderOf σ, orderOf_pos σ, by
          rw [Function.IsPeriodicPt, smul_iterate, pow_orderOf_eq_one]
          exact one_smul _ i⟩)).ne'
    have hfix : ∀ m : ℤ, (σ ^ m) i = i ↔ L ∣ m := fun m =>
      MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := i)
    have hper : ∀ w, Periodic (fun θ : ℝ => q (γ i w, θ)) (L : ℝ) := fun w θ => by
      have h := hq.apply_shift L (γ i w, θ)
      rwa [MappingTorusB.shift_apply, hzpow, (hfix L).2 dvd_rfl] at h
    let f : Circle × AddCircle (L : ℝ) → M := fun a => (hper a.1).lift a.2
    have hf : Continuous f :=
      (IsOpenQuotientMap.id.prodMap
        QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1
        (hq.continuous.comp (((hγ i).comp continuous_fst).prodMk continuous_snd))
    have hfinj : Injective f := by
      rintro ⟨w, τ⟩ ⟨w', τ'⟩ h
      induction τ using QuotientAddGroup.induction_on with | _ θ
      induction τ' using QuotientAddGroup.induction_on with | _ θ'
      obtain ⟨m, hm⟩ := hq.apply_eq_iff.1 (show q (γ i w, θ) = q (γ i w', θ') from h)
      rw [MappingTorusB.shift_apply, hzpow] at hm
      obtain ⟨hi, rfl⟩ := hinj _ _ _ _ (congrArg Prod.fst hm)
      obtain ⟨a, rfl⟩ := (hfix m).1 hi.symm
      refine Prod.ext rfl (QuotientAddGroup.eq.2 ?_)
      have h2 : θ' = θ + (L * a : ℤ) := congrArg Prod.snd hm
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨a, ?_⟩
      rw [h2, zsmul_eq_mul]
      push_cast
      ring
    have : Fact ((0 : ℝ) < |(L : ℝ)|) := ⟨abs_pos.2 (Int.cast_ne_zero.2 hL0)⟩
    have hc : IsCompact (univ : Set (AddCircle (L : ℝ))) :=
      (AddCircle.homeomorphCircle (Int.cast_ne_zero.2 hL0)).symm.compactSpace.isCompact_univ
    have : CompactSpace (AddCircle (L : ℝ)) := ⟨hc⟩
    have hr : range f = q '' (range (γ i) ×ˢ univ) := by
      ext m
      constructor
      · rintro ⟨⟨w, τ⟩, rfl⟩
        induction τ using QuotientAddGroup.induction_on with | _ θ
        exact ⟨(γ i w, θ), ⟨mem_range_self w, trivial⟩, rfl⟩
      · rintro ⟨⟨_, θ⟩, ⟨⟨w, rfl⟩, -⟩, rfl⟩
        exact ⟨(w, (θ : AddCircle (L : ℝ))), rfl⟩
    exact ⟨((Homeomorph.setCongr hr.symm).trans
      (hf.isClosedEmbedding hfinj).isEmbedding.toHomeomorph.symm).trans
        ((Homeomorph.refl Circle).prodCongr
          (AddCircle.homeomorphCircle (Int.cast_ne_zero.2 hL0)))⟩
  · -- two tori which meet
    obtain ⟨_, ⟨⟨_, θ⟩, ⟨⟨w, rfl⟩, -⟩, rfl⟩, ⟨⟨_, θ'⟩, ⟨⟨w', rfl⟩, -⟩, he⟩⟩ := h
    obtain ⟨m, hm⟩ := hq.apply_eq_iff.1 he.symm
    rw [MappingTorusB.shift_apply, hzpow] at hm
    obtain ⟨rfl, -⟩ := hinj _ _ _ _ (congrArg Prod.fst hm)
    ext z
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨u, rfl⟩, -⟩, rfl⟩
      exact ⟨(γ ((σ ^ m) i) u, t + m), ⟨mem_range_self u, trivial⟩, by
        rw [← hzpow]; exact hq.apply_shift m (γ i u, t)⟩
    · rintro ⟨⟨_, t⟩, ⟨⟨u, rfl⟩, -⟩, rfl⟩
      exact ⟨(γ i u, t - m), ⟨mem_range_self u, trivial⟩, by
        have h := hq.apply_shift m (γ i u, t - m)
        rw [MappingTorusB.shift_apply, hzpow] at h
        simpa using h.symm⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- **The exterior of the orbits of discs.**  The mapping torus of an orientation preserving
diffeomorphism of a closed surface which carries parametrised discs to each other, restricted to
the complement of the open discs, is a compact connected orientable 3-manifold with toroidal
boundary; its boundary lies over the unit circles. -/
theorem exists_mappingTorus_compl_discs (o : Manifold.Orientation (𝓡 2) Y) {k : ℕ} [NeZero k]
    {Φ : Fin k → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Y ∞}
    (hΦ : ∀ i, (Φ i).source = univ)
    (hd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    [ConnectedSpace ↥(⋃ i, Φ i '' ball 0 1)ᶜ]
    (F : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y) (hF : o.Preserves o F) (σ : Equiv.Perm (Fin k))
    (hperm : ∀ i v, ‖v‖ ≤ 2 → F (Φ i v) = Φ (σ i) v) :
    ∃ G : ↥(⋃ i, Φ i '' ball 0 1)ᶜ ≃ₜ ↥(⋃ i, Φ i '' ball 0 1)ᶜ, (∀ x, (G x : Y) = F x) ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
        (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
        (_ : CompactSpace M) (_ : ConnectedSpace M)
        (q : ↥(⋃ i, Φ i '' ball 0 1)ᶜ × ℝ → M),
        MappingTorusB.IsPresentation G q ∧ IsOrientableB (𝓡∂ 3) M ∧
          Manifold3.HasToroidalBoundary M ∧ (TopManifold.boundary 3 M).Nonempty ∧
          ∀ a, q a ∈ TopManifold.boundary 3 M ↔ (a.1 : Y) ∈ ⋃ i, Φ i '' sphere 0 1 := by
  set S : Set Y := (⋃ i, Φ i '' ball 0 1)ᶜ with hS
  have hne : S.Nonempty := nonempty_coe_sort.1 inferInstance
  obtain ⟨cs, hm, hval, hder, hbd⟩ := exists_isManifold_compl_discs hΦ hd hne
  have hemb := fun i => isOpenEmbedding_of_source_eq_univ (hΦ i)
  have hSc : IsClosed S := (isOpen_iUnion fun i => (hemb i).isOpenMap _ isOpen_ball).isClosed_compl
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isCompact
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Y
  -- the restriction
  have hball : F '' (⋃ i, Φ i '' ball 0 1) = ⋃ i, Φ i '' ball 0 1 := by
    rw [image_iUnion]
    refine (iUnion_congr fun i => ?_).trans (σ.iSup_comp (g := fun i => Φ i '' ball 0 1))
    rw [← image_comp]
    exact image_congr fun v hv => hperm i v (by linarith [mem_ball_zero_iff.1 hv])
  have hmem : ∀ x, x ∈ S ↔ F x ∈ S := fun x => by
    rw [hS, mem_compl_iff, mem_compl_iff, not_iff_not]
    conv_rhs => rw [← hball]
    exact (F.injective.mem_set_image).symm
  let G : S ≃ₜ S := F.toHomeomorph.subtype hmem
  have hGF : ∀ x, (G x : Y) = F x := fun x => rfl
  -- it is smooth
  obtain ⟨N, e, he, hee, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := Y)
  have hsmooth : ∀ (g : S → S) (f : Y → Y), ContMDiff (𝓡 2) (𝓡 2) ∞ f →
      (∀ x, (g x : Y) = f x) → ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ g := fun g f hf hgf => by
    refine contMDiff_of_comp_eq_of_injective_mfderiv (j' := e ∘ Subtype.val) (he.comp hval)
      (hee.injective.comp Subtype.val_injective) (fun x => ?_) (he.comp (hf.comp hval))
      fun x => congrArg e (hgf x)
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp))]
    exact (hed _).comp (hder x).1
  let Gd : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    { toEquiv := G.toEquiv
      contMDiff_toFun := hsmooth _ F F.contMDiff hGF
      contMDiff_invFun := hsmooth _ F.symm F.symm.contMDiff fun x => rfl }
  let oS : Manifold.Orientation (𝓡∂ 2) S := o.comap Subtype.val (hval.of_le (by simp)) hder
  have hGo : oS.Preserves oS Gd := fun x => by
    refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : S → Y))
      (Orientation.preserves_comap o _ _ hder (Gd x)) ?_ (hval.mdifferentiableAt (by simp))
      (Gd.mdifferentiable (by simp) x)
    rw [show (Subtype.val : S → Y) ∘ Gd = F ∘ Subtype.val from funext hGF]
    exact Orientation.PreservesAt.comp (hF (x : Y)) (Orientation.preserves_comap o _ _ hder x)
        (F.mdifferentiable (by simp) _) (hval.mdifferentiableAt (by simp))
  obtain ⟨oT, -⟩ := MappingTorusB.existsUnique_orientation oS Gd hGo
    (Module.finBasis ℝ ℝ).orientation
  have h0 : finSumFinEquiv (Sum.inl (0 : Fin 2)) = (0 : Fin (2 + 1)) := rfl
  let d := HalfSpaceProdRealOverHalfSpace.diffeomorph finSumFinEquiv h0
    (MappingTorusB Gd.toHomeomorph) ∞
  let q : S × ℝ → HalfSpaceProdRealOverHalfSpace finSumFinEquiv h0
      (MappingTorusB Gd.toHomeomorph) := fun a => d (MappingTorusB.mk Gd.toHomeomorph a)
  have hq : MappingTorusB.IsPresentation G q :=
    (MappingTorusB.isPresentation_mk Gd.toHomeomorph).homeomorph_comp d.toHomeomorph
  have := hq.t2Space
  have := hq.secondCountableTopology
  have := hq.compactSpace
  have := hq.connectedSpace
  refine ⟨G, hGF, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, q, hq, ⟨ModelChange.orientation
      (contMDiffOn_halfSpaceProdReal finSumFinEquiv h0 1 _)
      (contMDiffOn_halfSpaceProdReal_symm finSumFinEquiv h0 1 _) oT⟩, ?_⟩
  -- the boundary
  have hbdq : ∀ a : S × ℝ, q a ∈ TopManifold.boundary (2 + 1) _ ↔
      (a.1 : Y) ∈ ⋃ i, Φ i '' sphere 0 1 := fun a => by
    rw [hq.apply_mem_boundary_iff, show a = (a.1, a.2) from rfl,
      mem_boundary_prod_iff ⟨chartAt (EuclideanHalfSpace 2) a.1, mem_chart_source _ _⟩
        (Real.exists_chart_euclideanSpace a.2),
      boundary_eq_modelBoundary]
    exact hbd a.1
  have hrim : ∀ i w, Φ i (rimPoint w) ∈ S := fun i w h => by
    obtain ⟨j, v, hv, he'⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (hd hji) ⟨v, he'⟩ (mem_range_self _)
    rw [(hemb j).injective he', mem_ball_zero_iff, norm_rimPoint] at hv
    exact lt_irrefl 1 hv
  let γ : Fin k → Circle → S := fun i w => ⟨Φ i (rimPoint w), hrim i w⟩
  obtain ⟨T, hT, hTq, hTeq⟩ := exists_tori hq (σ := σ) (γ := γ)
    (fun i => ((hemb i).continuous.comp continuous_rimPoint).subtype_mk _)
    (fun i j w w' h => by
      have h' : Φ i (rimPoint w) = Φ j (rimPoint w') := congrArg Subtype.val h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) (mem_range_self _) ⟨_, h'.symm⟩
      exact ⟨rfl, rimPoint_injective ((hemb i).injective h')⟩)
    fun i w => Subtype.ext (hperm i _ (by rw [norm_rimPoint]; norm_num))
  have hunion : TopManifold.boundary (2 + 1) _ = ⋃ i, T i := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨a, rfl⟩ := hq.surjective z
      obtain ⟨i, v, hv, hva⟩ := mem_iUnion.1 ((hbdq a).1 hz)
      obtain ⟨w, rfl⟩ := exists_rimPoint_eq (mem_sphere_zero_iff_norm.1 hv)
      refine mem_iUnion.2 ⟨i, hTq i ▸ mem_image_of_mem q (show a ∈ _ from ⟨⟨w, Subtype.ext hva⟩,
        trivial⟩)⟩
    · rw [hTq i]
      rintro _ ⟨⟨_, t⟩, ⟨⟨w, rfl⟩, -⟩, rfl⟩
      exact (hbdq _).2 (mem_iUnion.2
        ⟨i, rimPoint w, mem_sphere_zero_iff_norm.2 (norm_rimPoint w), rfl⟩)
  have hTprops : ∀ i, IsCompact (T i) ∧ IsPreconnected (T i) := fun i => by
    obtain ⟨h⟩ := hT i
    have : CompactSpace (T i) := h.symm.compactSpace
    have : ConnectedSpace (T i) := h.symm.surjective.connectedSpace h.symm.continuous
    exact ⟨isCompact_iff_compactSpace.2 ‹_›,
      isPreconnected_iff_preconnectedSpace.2 inferInstance⟩
  refine ⟨Manifold3.hasToroidalBoundary_of_forall_component
    (IsTopologicalManifold.of_chartedSpace) fun x hx => ?_, ?_, hbdq⟩
  · rw [hunion] at hx ⊢
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    suffices h : connectedComponentIn (⋃ j, T j) x = T i by rw [h]; exact hT i
    refine Subset.antisymm ?_
      ((hTprops i).2.subset_connectedComponentIn hxi (subset_iUnion T i))
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      (T i) (⋃ j ∈ {j | T j ≠ T i}, T j) (hTprops i).1.isClosed
      ((toFinite _).isClosed_biUnion fun j _ => (hTprops j).1.isClosed)
      ?_ ?_).resolve_right fun h => ?_
    · refine (connectedComponentIn_subset _ _).trans (iUnion_subset fun j => ?_)
      by_cases hj : T j = T i
      · exact hj ▸ subset_union_left
      · exact (subset_biUnion_of_mem (u := T) hj).trans subset_union_right
    · refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy.2.2
      exact hj (hTeq j i ⟨y, hyj, hy.2.1⟩)
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hx))
      exact hj (hTeq j i ⟨x, hxj, hxi⟩)
  · exact ⟨q (γ 0 1, 0), (hbdq _).2 (mem_iUnion.2
      ⟨0, rimPoint 1, mem_sphere_zero_iff_norm.2 (norm_rimPoint 1), rfl⟩)⟩

end Manifold
