/-
The operators of a splitting through the standard collar of the handlebody.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CurveOperator
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingOddOrder
import Canon.Bridge.Proofs.BHMV.SplittingSurjectivity
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection
import Canon.Bridge.Proofs.WRT.SO3Form.SplittingCollar
import Canon.Lemmas.WRT.EmptyVector
import Canon.Other.Proofs.Lemmas.Skein.Stacking

/-!
# The space of a splitting as the state space with the standard collar

Collars that agree near the surface give the same operators.  So the diffeomorphism that carries
the standard collar to the two-sided one identifies the space of a splitting with the state space
of the standard handlebody and the operators of curves with those of the standard collar.

## Main results

* `Canon.IsTQFTOperator.eq_of_eqOn`: collars that agree near the surface;
* `WRT.HeegaardSplitting.exists_standardIntertwiner_of_collar`: the identification along a given
  diffeomorphism of the first side, with the vacuum;
* `WRT.HeegaardSplitting.exists_standardIntertwiner`: the identification.
-/
noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Canon.Skein (Subinterval)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ} {genera : List ℕ}
  {c c' : F × openUnitInterval → standardHandlebodyUnion genera}

/-- Collars that agree above some height give the same operators. -/
theorem IsTQFTOperator.eq_of_eqOn [T2Space F] [CompactSpace F] [I.Boundaryless]
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {hc' : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c'}
    {a₀ : openUnitInterval} (hcc : ∀ q, a₀ < q.2 → c q = c' q)
    {Φ Φ' : SkeinAlgebra o R A →ₗ[R] Module.End R (bhmvStateSpace R A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L)))
    (hΦ' : ∀ L, IsTQFTOperator hc' L (Φ' (SkeinAlgebra.mk o R A L))) : Φ = Φ' := by
  have ha0 := a₀.2.1
  have ha1 := a₀.2.2
  let a : openUnitInterval := ⟨(1 + a₀) / 2, by linarith, by linarith⟩
  have haa : a₀ < a := show (a₀ : ℝ) < (1 + a₀) / 2 by linarith
  let J : Subinterval := ⟨a, 1, a.2.1.le, a.2.2, le_rfl⟩
  refine SkeinModule.hom_ext fun L => ?_
  show Φ (SkeinAlgebra.mk o R A L) = Φ' (SkeinAlgebra.mk o R A L)
  let L₁ := L.map (Subinterval.contMDiff_vmap I J) J.vmap_injective
    (Subinterval.injective_mfderiv_vmap I J)
  rw [show SkeinAlgebra.mk o R A L = SkeinAlgebra.mk o R A L₁ from
    (SkeinAlgebra.mk_eq_of_isIsotopic _ R A (Canon.FramedLink.isIsotopic_map_vmap J L)).symm]
  have hL : L₁.image ⊆ univ ×ˢ Ioi a := by
    rw [FramedLink.image_map]
    rintro _ ⟨q, -, rfl⟩
    exact ⟨mem_univ _, J.lo_lt_toFun q.2⟩
  refine Submodule.linearMap_qext _ (SkeinModule.hom_ext fun K => ?_)
  obtain ⟨K', hK', hdis⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) a K
  have himg : c '' (univ ×ˢ Ici a) = c' '' (univ ×ˢ Ici a) :=
    image_congr fun q hq => hcc q (lt_of_lt_of_le haa hq.2)
  have hd : ∀ {d} (hd : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) d), Disjoint K'.image (d '' (univ ×ˢ Ici a)) →
      Disjoint (L₁.map hd.contMDiff hd.injective hd.injective_mfderiv).image K'.image :=
    fun hd h => by
    rw [FramedLink.image_map]
    exact h.symm.mono_left (image_mono (hL.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
  show Φ _ (bhmvStateSpace.vector R A K) = Φ' _ (bhmvStateSpace.vector R A K)
  rw [hK', hΦ L₁ a K' hL hdis (hd hc hdis),
    hΦ' L₁ a K' hL (himg ▸ hdis) (hd hc' (himg ▸ hdis))]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_union, FramedLink.support_union, L₁.support_map, L₁.support_map]
  refine congrArg (· ∪ _) (image_congr fun v hv => ?_)
  have hmem : a₀ < v.proj.2 := lt_trans haa (hL (mem_image_of_mem _ hv)).2
  have hev : c =ᶠ[𝓝 v.proj] c' := by
    filter_upwards [(continuous_snd.tendsto v.proj).eventually (Ioi_mem_nhds hmem)] with q hq
    exact hcc q hq
  show tangentMap _ _ c v = tangentMap _ _ c' v
  refine Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
  exact congrArg (fun D => D v.snd) (hev.mfderiv_eq (I := I.prod 𝓘(ℝ)) (I' := 𝓡 3))

end Canon

namespace WRT.HeegaardSplitting

open _root_.Skein Skein.OtherBridge Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **The identification along a given diffeomorphism of the first side.**  Where a
diffeomorphism of the standard handlebody onto the first side carries the standard collar to the
two-sided one along `φ`, a linear isomorphism of the state space onto the space of the splitting
carries the vacuum to the vector of the empty link and the operator of a curve in the standard
collar to that of its image under `φ`. -/
theorem exists_standardIntertwiner_of_collar {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    {φ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} {a₀ : openUnitInterval}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    (hφ : IsOrientationPreserving (StandardCollar.orientation g) oF.toOther φ)
    (hval : ∀ q : HandlebodyProfile.Surface g × openUnitInterval, a₀ < q.2 →
      (e (StandardCollar.collar g q) : SphereThree) = s.bicollar (φ q.1, -2 * (1 - (q.2 : ℝ)))) :
    ∃ Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] BHMVSpace s ℂ A,
      Θ (bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _)) =
        BHMVSpace.ofLink s ℂ A ∅ ∧
      ∀ (γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)) v,
        skeinOperator s ℂ A (Skein.curveClass oF ℂ A (φ '' γ.range)) (Θ v) =
          Θ (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
            (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) v) := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨c, hc, hec⟩ := s.exists_isBoundaryCollar he
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨Θ, hΘs, hΘv, hΘ⟩ :=
    s.exists_intertwiner_of_collar ΦL hΦL ΦS hΦS π hπ hp hA he hc hec
  have hA' : IsPrimitiveRoot A (2 * p) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g]) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  obtain ⟨Φc, hΦs, hΦ⟩ := BHMVPlanar.exists_surjective_algHom_isTQFTOperator hp hA hc
  have hker : Injective Θ := LinearMap.ker_eq_bot.1 (by
    by_contra hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine s.mk_mk_empty_ne_zero ℂ A ?_
    obtain ⟨w, hw⟩ := hΘs (BHMVSpace.mk s ℂ A
      (Skein.SkeinModule.mk s.lowerOrientation ℂ A ∅))
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv0
    obtain ⟨y, hy⟩ := hΦs (f.smulRight w)
    have h := hΘ Φc hΦ y v
    rw [hy, LinearMap.mem_ker.1 hv, map_zero, LinearMap.smulRight_apply, hf, one_smul, hw] at h
    exact h.symm)
  refine ⟨LinearEquiv.ofBijective Θ ⟨hker, hΘs⟩, hΘv _ ∅ (linkClass_eq_empty _ rfl),
    fun γ v => ?_⟩
  have hi : Injective (Prod.map φ (id : openUnitInterval → openUnitInterval)) :=
    φ.injective.prodMap injective_id
  have hs := Canon.Skein.contMDiff_thicken φ.contMDiff
  have himm : ∀ x, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map φ (id : openUnitInterval → openUnitInterval)) x) := fun x =>
    ((φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) openUnitInterval ∞)).mfderivToContinuousLinearEquiv
      (by simp) x).injective
  obtain ⟨Φ', hΦ'⟩ := exists_algHom_isTQFTOperator (R := ℂ) (A := A) (hc.comp_diffeomorph φ hφ)
  have hagree : ∀ q : HandlebodyProfile.Surface g × openUnitInterval,
      max a₀ middleHeight < q.2 → (c ∘ Prod.map φ id) q = StandardCollar.collar g q := by
    rintro ⟨x, u⟩ hu
    have hu' : (1 / 2 : ℝ) < u := lt_of_le_of_lt (le_max_right a₀ middleHeight) hu
    have hu1 := u.2.2
    let t : openUnitInterval := ⟨2 * u - 1, by linarith, by linarith⟩
    have hr : Canon.Skein.raise (φ x, t) = (φ x, u) :=
      Prod.ext rfl (Subtype.ext (show (1 + (2 * (u : ℝ) - 1)) / 2 = u by ring))
    refine e.injective (Subtype.ext ?_)
    show (e (c (φ x, u)) : SphereThree) = (e (StandardCollar.collar g (x, u)) : SphereThree)
    rw [← hr, hec, hval (x, u) (lt_of_le_of_lt (le_max_left _ _) hu), s.coe_collar]
    simp only [Skein.OtherBridge.fromThickening, lowerCollar, Skein.OtherBridge.lineHeight]
    refine congrArg (fun w => s.bicollar (φ x, w)) ?_
    show -1 / (1 + Real.exp (Real.log ((2 * (u : ℝ) - 1) / (1 - (2 * u - 1))))) = _
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]
    have : (1 : ℝ) - (2 * u - 1) ≠ 0 := by linarith
    have h' : 1 + (2 * (u : ℝ) - 1) / (1 - (2 * u - 1)) = 1 / (1 - (2 * u - 1)) := by
      field_simp
      ring
    rw [h']
    field_simp
    ring
  have hΦ'' : Φ'.toLinearMap = (bhmvRepresentation ℂ A
      (StandardCollar.isBoundaryCollar g)).toLinearMap :=
    IsTQFTOperator.eq_of_eqOn hagree hΦ' (isTQFTOperator_bhmvRepresentation ℂ A _)
  have hop : Φc (Canon.SkeinAlgebra.mk oF.toOther ℂ A (γ.mapDiffeomorph φ).flatLift) =
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) := by
    rw [← Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A
      (γ.flatLift_map_isIsotopic φ hi hs himm),
      ← show Φ' (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) = bhmvRepresentation ℂ A
          (StandardCollar.isBoundaryCollar g) (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) from
        LinearMap.congr_fun hΦ'' _]
    exact (hΦ _).unique ((hΦ' _).of_comp_diffeomorph hc φ hφ hi hs himm)
  have hcl : π (Canon.SkeinAlgebra.mk oF.toOther ℂ A (γ.mapDiffeomorph φ).flatLift) =
      Skein.curveClass oF ℂ A (φ '' γ.range) := by
    rw [show φ '' γ.range = (γ.mapDiffeomorph φ).range from (range_comp φ γ).symm]
    exact (hπ _ _ (thickeningClass_flatLift _)).trans
      (Skein.curveClass_of_boundaryless _ ℂ A _).symm
  show skeinOperator s ℂ A _ (Θ v) = Θ _
  rw [← hcl, hΘ Φc hΦ, hop]

/-- **The standard identification.**  An orientation preserving diffeomorphism of the standard
surface onto the Heegaard surface and a linear isomorphism of the state space onto the space of
the splitting carry the operator of a curve in the standard collar to that of its image. -/
theorem exists_standardIntertwiner {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (φ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
      (Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] BHMVSpace s ℂ A),
      IsOrientationPreserving (StandardCollar.orientation g) oF.toOther φ ∧
      ∀ (γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)) v,
        skeinOperator s ℂ A (Skein.curveClass oF ℂ A (φ '' γ.range)) (Θ v) =
          Θ (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
            (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) v) := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨e, φ, a₀, he, hφ, hval⟩ := s.exists_sideDiffeomorph_collar
  obtain ⟨Θ, -, hΘ⟩ := s.exists_standardIntertwiner_of_collar hp hA he hφ hval
  exact ⟨φ, Θ, hφ, hΘ⟩

end WRT.HeegaardSplitting

end
