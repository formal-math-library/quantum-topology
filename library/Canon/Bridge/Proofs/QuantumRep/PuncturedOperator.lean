import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.QuantumRep.NullSkein
import Canon.Bridge.Proofs.QuantumRep.NullSkeinMap
import Canon.Bridge.Proofs.QuantumRep.OpensMap
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.CurveLink
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured

/-!
# Operators of coloured punctured surfaces in the two parts of the library

For a surface without boundary with finitely many coloured marked points, the skein algebra of
the punctured surface maps onto the operator algebra of the coloured surface of the other
part of the library.  The map kills the relations of the operator space and commutes with the diffeomorphisms
of the marked surface.

## Main results

* `QuantumRep.puncturedOperatorMap`: the map, with `QuantumRep.puncturedOperatorMap_surjective`.
* `QuantumRep.puncturedOperatorMap_eq_zero_of_mem_relations`: it kills the relations.
* `QuantumRep.exists_puncturedOperatorMap_eq`: it commutes with diffeomorphisms.
-/

open Set Function Module
open scoped Manifold ContDiff
open Skein.OtherBridge

noncomputable section

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) (P : Finset S)

omit [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- Removing the closure of finitely many points removes the points. -/
theorem mem_puncturedOpens_of_mem_punctured {x : S} (hx : x ∈ (punctured (P : Set S))) :
    x ∈ Canon.QuantumRep.puncturedOpens P :=
  fun h => hx (subset_closure h)

/-- The inclusion of one punctured surface in the other, which is the identity on points. -/
def puncturedInclusion (x : (punctured (P : Set S))) : Canon.QuantumRep.puncturedOpens P :=
  ⟨x, mem_puncturedOpens_of_mem_punctured P x.2⟩

omit [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S] in
/-- The inclusion of the punctured surfaces is smooth. -/
theorem contMDiff_puncturedInclusion :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (puncturedInclusion (S := S) P) :=
  contMDiff_opensMap (f := id) contMDiff_id fun x => mem_puncturedOpens_of_mem_punctured P x.2

omit [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The inclusion of the punctured surfaces is injective. -/
theorem puncturedInclusion_injective : Injective (puncturedInclusion (S := S) P) :=
  fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

omit [SecondCountableTopology S] in
/-- The inclusion of the punctured surfaces preserves orientation. -/
theorem isOrientationPreserving_puncturedInclusion :
    Canon.IsOrientationPreserving (Manifold.Orientation.restrictOpens o (punctured (P : Set
        S))).toOther
      (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) (puncturedInclusion P) := by
  rw [← Manifold.Orientation.toOther_restrictOpens o (Canon.QuantumRep.puncturedOpens P)]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
    (preserves_opensMap (f := id) contMDiff_id (Manifold.Orientation.Preserves.id o)
      fun x => mem_puncturedOpens_of_mem_punctured P x.2)

/-- The map from the skein algebra of the punctured surface to the operator algebra of the
coloured surface of the other part of the library. -/
def puncturedOperatorMap (d : S → ℕ) :
    Skein.SkeinAlgebra (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) ℂ A →ₐ[ℂ]
      Canon.QuantumRep.OperatorAlgebra
          (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A ⧸
        Canon.QuantumRep.meridianIdeal o.toOther ℂ A (P := P) fun p => d p :=
  (Ideal.Quotient.mkₐ ℂ _).comp <| (Ideal.Quotient.mkₐ ℂ _).comp <|
    (Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
      (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)).comp
    (skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))
      finrank_euclideanSpace_fin).symm.toAlgHom

/-- The map is onto. -/
theorem puncturedOperatorMap_surjective (d : S → ℕ) :
    Surjective (puncturedOperatorMap o A P d) := by
  refine Ideal.Quotient.mk_surjective.comp (Ideal.Quotient.mk_surjective.comp
    (Surjective.comp (g := ⇑(Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
      (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)))
      (fun y => ?_) (skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P :
          Set S)))
        finrank_euclideanSpace_fin).symm.surjective))
  have hc : ∀ x : Canon.QuantumRep.puncturedOpens P, (x : S) ∈ (punctured (P : Set S)) :=
    fun x hx => x.2 (P.finite_toSet.isClosed.closure_eq ▸ hx)
  let ρ : Canon.QuantumRep.puncturedOpens P → (punctured (P : Set S)) :=
    opensMap _ _ id hc
  have hρ : ContMDiff (𝓡 2) (𝓡 2) ∞ ρ := contMDiff_opensMap contMDiff_id hc
  have hρi : Injective ρ := injective_opensMap injective_id hc
  have hρo : Canon.IsOrientationPreserving
      (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P))
      (Manifold.Orientation.restrictOpens o (punctured (P : Set S))).toOther ρ := by
    rw [← Manifold.Orientation.toOther_restrictOpens o (Canon.QuantumRep.puncturedOpens P)]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (preserves_opensMap contMDiff_id (Manifold.Orientation.Preserves.id o) hc)
  refine ⟨Canon.SkeinAlgebra.inducedMap ℂ A hρ hρi hρo y, ?_⟩
  rw [← Canon.SkeinAlgebra.map_map (contMDiff_puncturedInclusion P)
    (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P) hρ hρi hρo]
  exact Canon.SkeinAlgebra.map_id_apply y

/-- The radical goes to zero. -/
theorem puncturedOperatorMap_eq_zero_of_mem_radical (d : S → ℕ)
    {x : Skein.SkeinAlgebra (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) ℂ A}
    (hx : x ∈ radical (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured
        (P : Set S)))) A) :
    puncturedOperatorMap o A P d x = 0 := by
  obtain ⟨z, rfl⟩ := (skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P :
      Set S))) finrank_euclideanSpace_fin).surjective x
  simp only [puncturedOperatorMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]
  show Ideal.Quotient.mk _ (Ideal.Quotient.mk _ _) = 0
  refine (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2 ?_)).trans (RingHom.map_zero _)
  refine inducedMap_mem_nullSkeinIdeal (contMDiff_puncturedInclusion P)
    (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)
    (mem_nullSkeinIdeal_of_forall_unionMap_eq_zero (Manifold.Orientation.restrictOpens o (punctured
        (P : Set S))) A
      fun j hj hji hjo K hK U hU hKU hjU => ?_)
  let Ψ := skeinModuleEquiv (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin ℂ A
  have hΨ := skeinModuleEquiv_mk (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin ℂ A
  obtain ⟨W, hW, hWeq⟩ := exists_unionRight_eq_of_hom
    (skeinModuleEquiv (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured
        (P : Set S))))
      (finrank_thickening finrank_euclideanSpace_fin) ℂ A).toLinearMap
    (skeinModuleEquiv_mk _ _ ℂ A) Ψ.toLinearMap hΨ hj hji hjo K hK hU hKU hjU
  refine Ψ.injective ((hWeq _).trans (((mem_radical_iff.1 hx) j W hj hji
    ((Manifold.Orientation.preserves_toOther_iff _ _ j).1 hjo) hW).trans Ψ.map_zero.symm))

/-- The scalars of a small loop around a point of a given colour agree. -/
theorem meridianEigenvalue_eq_peripheralValue (c : ℕ) :
    Canon.QuantumRep.meridianEigenvalue A c = peripheralValue (A : ℂ) c := by
  simp only [Canon.QuantumRep.meridianEigenvalue, peripheralValue, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, inv_pow, mul_add, mul_one]
  ring

/-- A curve of one punctured surface, as a curve of the other. -/
def puncturedCurve (δ : Canon.SimpleClosedCurve (𝓡 2) (punctured (P : Set S))) :
    Canon.SimpleClosedCurve (𝓡 2) (Canon.QuantumRep.puncturedOpens P) where
  toFun := puncturedInclusion P ∘ δ.toFun
  contMDiff_toFun := (contMDiff_puncturedInclusion P).comp δ.contMDiff_toFun
  periodic t := congrArg (puncturedInclusion P) (δ.periodic t)
  injective_mod s t h := δ.injective_mod s t (puncturedInclusion_injective P h)
  immersion t h := δ.immersion t <|
    (isOrientationPreserving_puncturedInclusion o P (δ t)).bijective.injective <| by
      rw [mfderiv_comp t ((contMDiff_puncturedInclusion P).mdifferentiableAt (by simp))
        (δ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
      exact h.trans (map_zero _).symm

/-- The skein of a curve about a marked point goes to the scalar of its colour. -/
theorem puncturedOperatorMap_flatLift (d : S → ℕ)
    (δ : Canon.SimpleClosedCurve (𝓡 2) (punctured (P : Set S))) {p : ↥(P : Set S)}
    (hδ : (puncturedCurve o P δ).IsPeripheralAt (p : S)) :
    puncturedOperatorMap o A P d
        (skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))
            finrank_euclideanSpace_fin
          (Canon.SkeinAlgebra.mk (Manifold.Orientation.restrictOpens o (punctured (P : Set
              S))).toOther ℂ A δ.flatLift)) =
      algebraMap ℂ _ (peripheralValue (A : ℂ) (d p)) := by
  have hι := contMDiff_puncturedInclusion (S := S) P
  have hmap : Canon.SkeinAlgebra.inducedMap ℂ A hι (puncturedInclusion_injective P)
      (isOrientationPreserving_puncturedInclusion o P)
      (Canon.SkeinAlgebra.mk (Manifold.Orientation.restrictOpens o (punctured (P : Set S))).toOther
          ℂ A δ.flatLift) =
      Canon.SkeinAlgebra.mk (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A
        (puncturedCurve o P δ).flatLift := by
    rw [Canon.SkeinAlgebra.inducedMap_mk]
    refine Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A
      (Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)
    show (puncturedCurve o P δ).flatBand t = tangentMap ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (puncturedInclusion P) id : _ × Canon.openUnitInterval → _ × Canon.openUnitInterval)
      (δ.flatBand t)
    simp only [tangentMap, Canon.SimpleClosedCurve.flatBand, equivTangentBundleProd]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    rw [mfderiv_prodMap (hι.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    show ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) =
      (mfderiv (𝓡 2) (𝓡 2) (puncturedInclusion P) (δ t) 0, (1 : ℝ))
    exact Prod.ext (ContinuousLinearMap.map_zero _).symm rfl
  simp only [puncturedOperatorMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, hmap]
  rw [← meridianEigenvalue_eq_peripheralValue]
  exact (Ideal.Quotient.eq.2 (Canon.QuantumRep.sub_mem_meridianIdeal (o := o.toOther) (R := ℂ)
    (A := A) (c := fun p => d p) hδ)).trans (AlgHom.commutes (Ideal.Quotient.mkₐ ℂ _) _)

/-- The relation of a curve about a marked point goes to zero. -/
theorem puncturedOperatorMap_eq_zero_of_mem_markedPointRelators (d : S → ℕ)
    {x : Skein.SkeinAlgebra (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) ℂ A}
    (hx : x ∈ markedPointRelators
      (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))) A
          d) :
    puncturedOperatorMap o A P d x = 0 := by
  obtain ⟨L, L', e, he0, hec, hei, heP, hL, hL', rfl⟩ := hx
  have hcl : closure (P : Set S) = P := P.finite_toSet.isClosed.closure_eq
  have hsph : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall
  have hmem : ∀ z ∈ Metric.sphere (0 : ℂ) 1, e z ∈ (punctured (P : Set S)) := fun z hz hzP => by
    have h := hei (hsph hz) (Metric.mem_closedBall_self zero_le_one)
      (heP.subset ⟨mem_image_of_mem e (hsph hz), hzP⟩)
    simp [h] at hz
  -- the curve
  let C : Set (punctured (P : Set S)) := Subtype.val ⁻¹' (e '' Metric.sphere 0 1)
  have hC : Subtype.val '' C = e '' Metric.sphere 0 1 :=
    image_preimage_eq_of_subset fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨⟨e z, hmem z hz⟩, rfl⟩
  have hCc : IsCompact C := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hC]
    exact (isCompact_sphere _ _).image_of_continuousOn (hec.mono hsph)
  have hCconn : IsConnected C := by
    have h : IsConnected (e '' Metric.sphere 0 1) :=
      (isConnected_sphere (by rw [← finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 0
        zero_le_one).image e (hec.mono hsph)
    rw [← hC] at h
    exact ⟨h.nonempty.of_image,
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 h.isPreconnected⟩
  have hLC : ∀ p ∈ (L : Set ((punctured (P : Set S)) × ℝ)), p.1 ∉ C := by
    rintro p hp ⟨z, hz, hzp⟩
    exact disjoint_left.1 hL (mem_image_of_mem _ hp) ⟨⟨z, hsph hz, hzp⟩, trivial⟩
  have hL'eq : (L' : Set ((punctured (P : Set S)) × ℝ)) = (L : Set ((punctured (P : Set S)) × ℝ)) ∪
      C ×ˢ Icc (-1 : ℝ) 1 := by
    refine (Subtype.val_injective.prodMap injective_id).image_injective ?_
    rw [image_union, prodMap_image_prod, image_id, hC]
    exact hL'
  -- its band is one band of `L'`
  obtain ⟨m, b', hb', hb'eq₀⟩ := L'.exists_bands
  have hb'eq : (L' : Set ((punctured (P : Set S)) × ℝ)) = Skein.bandSet b' := hb'eq₀
  have hLcl : IsClosed (L : Set ((punctured (P : Set S)) × ℝ)) := by
    obtain ⟨k, bL, hbL, hLb₀⟩ := L.exists_bands
    have hLb : (L : Set ((punctured (P : Set S)) × ℝ)) = Skein.bandSet bL := hLb₀
    rw [hLb, Skein.bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hbL.isCompact_band i).isClosed
  obtain ⟨i₀, hi₀⟩ := exists_band_eq_of_isConnected hb'
    (hCconn.prod (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)))
    (hCc.prod isCompact_Icc).isClosed hLcl
    (disjoint_left.2 fun p hp hpL => hLC p hpL hp.1) (hb'eq.symm.trans hL'eq)
  have hb1 : Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b' i₀ :=
    hb'.reindex (σ := fun _ : Fin 1 => i₀) (injective_of_subsingleton _)
  have hb1set : C ×ˢ Icc (-1 : ℝ) 1 = Skein.bandSet fun _ : Fin 1 => b' i₀ := by
    rw [Skein.bandSet_eq_iUnion,
      show (⋃ i, Skein.band (fun _ : Fin 1 => b' i₀) i) = Skein.band b' i₀ from iUnion_const _,
      hi₀]
  obtain ⟨γ, hγ, -, hγU⟩ := Skein.exists_isLoop_of_prod_Icc_eq_bandSet hb1 hb1set
  have hγC : C = range (γ default) := hγU.trans (iSup_unique _)
  let δ : Canon.SimpleClosedCurve (𝓡 2) (punctured (P : Set S)) :=
    { toFun := γ default
      contMDiff_toFun := (hγ default).contMDiff
      periodic := (hγ default).periodic
      injective_mod := (hγ default).eq_add_int
      immersion := fun t h => (hγ default).mfderiv_ne_zero t
        (ContinuousLinearMap.ext_ring h) }
  let δ' : Canon.SimpleClosedCurve (𝓡 2) (Canon.QuantumRep.puncturedOpens P) :=
    puncturedCurve o P δ
  -- the loop is peripheral
  have hper : δ'.IsPeripheralAt (e 0) := by
    refine ⟨fun z => e z, ?_, ?_, ?_⟩
    · exact (Continuous.isClosedEmbedding (hec.domRestrict)
        fun z w h => Subtype.ext (hei z.2 w.2 h)).isEmbedding
    · rw [Canon.SimpleClosedCurve.range, ← range_comp]
      show _ = range (Subtype.val ∘ γ default)
      rw [range_comp, ← hγC, hC]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, hsph hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
    · simp only [Canon.QuantumRep.puncturedOpens, TopologicalSpace.Opens.coe_mk, sdiff_compl]
      rw [show range (fun z : Metric.closedBall (0 : ℂ) 1 => e z) = e '' Metric.closedBall 0 1 from
        range_domRestrict e _]
      rw [← hcl]
      exact heP
  -- the class
  set U := Skein.FramedLink.ofSet ((𝓡 2).prod 𝓘(ℝ, ℝ)) (C ×ˢ Icc (-1 : ℝ) 1) with hU
  have hUc : (U : Set ((punctured (P : Set S)) × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 :=
    Skein.FramedLink.coe_ofSet ⟨1, _, hb1, hb1set⟩
  have hd : Disjoint (Prod.fst '' (L : Set ((punctured (P : Set S)) × ℝ))) (Prod.fst '' (U : Set
      ((punctured (P : Set S)) × ℝ))) := by
    rw [hUc, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨⟨_, t⟩, ⟨hq, -⟩, rfl⟩
    exact hLC p hp hq
  have hprod := Skein.SkeinAlgebra.mk_mul_mk_of_disjoint (Manifold.Orientation.restrictOpens o
      (punctured (P : Set S))) ℂ A hd (U := L')
    (by rw [hUc]; exact hL'eq)
  have hflat : skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))
      finrank_euclideanSpace_fin
      (Canon.SkeinAlgebra.mk (Manifold.Orientation.restrictOpens o (punctured (P : Set S))).toOther
          ℂ A δ.flatLift) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o
          (punctured (P : Set S)))) ℂ A U :=
    skeinAlgebraEquiv_mk ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) _ _ U
      ((thickeningClass_flatLift δ).trans (by rw [hU, hγC]; rfl))
  have hUval : puncturedOperatorMap o A P d (Skein.SkeinModule.mk _ ℂ A U) =
      algebraMap ℂ _ (peripheralValue (A : ℂ) (d (e 0))) :=
    (congrArg _ hflat.symm).trans
      (puncturedOperatorMap_flatLift o A P d δ (p := ⟨e 0, he0⟩) hper)
  rw [map_sub, map_smul, ← hprod, map_mul, hUval, ← Algebra.commutes, ← Algebra.smul_def, sub_self]

/-- The relations of the operator space go to zero. -/
theorem puncturedOperatorMap_eq_zero_of_mem_relations
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) (d : S → ℕ)
    {x : Skein.SkeinAlgebra (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) ℂ A}
    (hx : x ∈ relations
      (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))) A
          c d) :
    puncturedOperatorMap o A P d x = 0 := by
  refine LinearMap.mem_ker.1 (SetLike.le_def.1
    (sup_le (fun y hy => LinearMap.mem_ker.2 (puncturedOperatorMap_eq_zero_of_mem_radical o A P d
      hy)) (Submodule.span_le.2 ?_) :
    _ ≤ LinearMap.ker (puncturedOperatorMap o A P d).toLinearMap) hx)
  rintro y (hy | ⟨-, -, -, b, -⟩)
  · exact LinearMap.mem_ker.2 (puncturedOperatorMap_eq_zero_of_mem_markedPointRelators o A P d hy)
  · obtain ⟨⟨p, hp⟩, -⟩ := ConnectedComponents.surjective_coe b
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim

/-- A diffeomorphism of the marked surface acts in the same way on both sides of the map. -/
theorem exists_puncturedOperatorMap_eq (d : S → ℕ) (f : Surface.diffeoGroup o (P : Set S))
    (x : Skein.SkeinAlgebra (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) ℂ A) :
    ∃ y : Canon.QuantumRep.OperatorAlgebra
        (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A,
      puncturedOperatorMap o A P d x = Ideal.Quotient.mk _ y ∧
      puncturedOperatorMap o A P d
          (Skein.SkeinModule.map _ _ ℂ A (thickenedHomeo (f : S ≃ₜ S) f.2.2) x) =
        Ideal.Quotient.mk _ (Canon.quantumRepresentation _ ℂ A
          (Canon.QuantumRep.restrictClass o.toOther P
            (Canon.MappingClassGroup.mk _ _
              (Surface.diffeoGroupEquivOther o (P : Set S) f))) y) := by
  obtain ⟨z, rfl⟩ := (skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P :
      Set S))) finrank_euclideanSpace_fin).surjective x
  set g := Surface.diffeoGroupEquivOther o (P : Set S) f with hg
  have hfs : ContMDiff (𝓡 2) (𝓡 2) ∞ (f : S ≃ₜ S) := Surface.contMDiff_of_mem_diffeoGroup f.2
  let G : (punctured (P : Set S)) → (punctured (P : Set S)) := puncturedHomeo (f : S ≃ₜ S) f.2.2
  have hG : ContMDiff (𝓡 2) (𝓡 2) ∞ G := contMDiff_puncturedHomeo _ f.2.2 hfs
  have hGi : Injective G := (puncturedHomeo (f : S ≃ₜ S) f.2.2).injective
  have hGo : Canon.IsOrientationPreserving (Manifold.Orientation.restrictOpens o (punctured (P :
      Set S))).toOther (Manifold.Orientation.restrictOpens o (punctured (P : Set S))).toOther G :=
    ((Manifold.Orientation.restrictOpens o (punctured (P : Set S))).preserves_toOther_iff
        (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) G).2
        (preserves_puncturedHomeo o _ f.2.2 hfs f.2.1.1.2.2)
  have hcomm : ∀ z : Canon.SkeinAlgebra (Manifold.Orientation.restrictOpens o (punctured (P : Set
      S))).toOther ℂ A,
      skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))
          finrank_euclideanSpace_fin
          (Canon.SkeinAlgebra.inducedMap ℂ A hG hGi hGo z) =
        Skein.SkeinModule.map _ _ ℂ A (thickenedHomeo (f : S ≃ₜ S) f.2.2)
          (skeinAlgebraEquiv ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S)))
              finrank_euclideanSpace_fin z) := by
    intro z
    induction z using Canon.SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      simp only [map_smul]
      congr 1
      obtain ⟨U, hU⟩ := Quotient.mk_surjective (thickeningClass L)
      have hts := contMDiff_thickenedHomeo (f : S ≃ₜ S) f.2.2 hfs
      have hto : (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (P :
          Set S)))).Preserves
          (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (P : Set
              S))))
          (thickenedHomeo (f : S ≃ₜ S) f.2.2) :=
        preserves_thickenedHomeo o (f : S ≃ₜ S) f.2.2 hfs f.2.1.1.2.2
      have hto' := ((Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (P
          : Set S)))).preserves_toOther_iff
        (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (P : Set S))))
            _).2 hto
      rw [skeinAlgebraEquiv_mk ℂ A (Manifold.Orientation.restrictOpens o (punctured (P : Set S))) _
          _ U hU.symm,
        Skein.SkeinModule.map_mk hts (thickenedHomeo (f : S ≃ₜ S) f.2.2).injective hto,
        Canon.SkeinAlgebra.inducedMap_mk]
      refine Eq.trans ?_ (skeinModuleEquiv_mk (Skein.thickenedOrientation
          (Manifold.Orientation.restrictOpens o (punctured (P : Set S))))
        (finrank_thickening finrank_euclideanSpace_fin) ℂ A _ _
        (linkClass_map hts (thickenedHomeo (f : S ≃ₜ S) f.2.2).injective hto
          hto'.injective_mfderiv (fun _ _ => BoundarylessManifold.isInteriorPoint) hU.symm))
      show skeinModuleEquiv _ _ ℂ A (Canon.SkeinModule.map ℂ A contMDiff_fromThickening
        fromThickening_injective (isOrientationPreserving_fromThickening
            (Manifold.Orientation.restrictOpens o (punctured (P : Set S))))
        (Canon.SkeinModule.mk _ ℂ A _)) = _
      rw [Canon.SkeinModule.map_mk]
      refine congrArg _ (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
        (Canon.FramedLink.isIsotopic_of_support_eq ?_))
      simp only [Canon.FramedLink.support_map, image_image]
      refine image_congr fun v _ => ?_
      rw [← tangentMap_comp_at v (hts.mdifferentiableAt (by simp))
          (contMDiff_fromThickening.mdifferentiableAt (by simp)),
        ← tangentMap_comp_at v (contMDiff_fromThickening.mdifferentiableAt (by simp))
          ((Canon.Skein.contMDiff_thicken hG).mdifferentiableAt (by simp))]
      rfl
  refine ⟨Ideal.Quotient.mk _ (Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
    (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P) z), ?_, ?_⟩
  · simp only [puncturedOperatorMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply]
    rfl
  · rw [← hcomm]
    simp only [puncturedOperatorMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply]
    rw [Canon.QuantumRep.restrictClass_mk, Canon.quantumRepresentation_mk_apply,
      ← Canon.SkeinAlgebra.map_map, ← Canon.SkeinAlgebra.map_map]
    rfl

end QuantumRep
