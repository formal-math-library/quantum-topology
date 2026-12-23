/-
The operators of a Heegaard splitting on the state space of the standard handlebody.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSpace
import Canon.Bridge.Proofs.Export.TQFT.SplittingStandard
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Bridge.Proofs.Export.TQFT.CyclicSurjective

/-!
# The operators of a splitting through the state space, over any ring

The space of a Heegaard splitting is an image of the state space of the standard handlebody, and
a skein of the collar of the splitting acts on it as its copy in a boundary collar of the
handlebody does upstairs.  So, wherever the skeins of a collar act onto all endomorphisms of the
state space and that space is finite, those of the surface do so on the space of the splitting.

## Main results

* `Export.exists_stateSpace_intertwiner`: the map of the state space carries operators to
  operators, over any ring.
* `Export.surjective_skeinOperator`: over any field, at a primitive `2p`-th root of unity, the
  operators of a splitting are all endomorphisms.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Skein.OtherBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : WRT.HeegaardSplitting oF g) {R : Type*} [CommRing R] {A : Rˣ}
  (ΦL : Canon.SkeinModule s.lowerOrientation.toOther R A →ₗ[R]
    Skein.SkeinModule s.lowerOrientation R A)
  (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
    ΦL (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.lowerOrientation R A V)

include hΦL in
/-- A link of the thickened surface acts through the collar of the splitting on the link of a
skein below the upper half of the collar of the standard handlebody by union with its copy in
that half. -/
theorem skeinOperator_map_upperHalf [T2Space F] [CompactSpace F]
    (π : Canon.SkeinAlgebra oF.toOther R A →ₐ[R] Skein.SkeinAlgebra oF R A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther R A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A U)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (hec : ∀ q, e (c (Canon.Skein.raise q)) = s.collar (fromThickening q))
    (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
    (K' : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (hdis : Disjoint K'.image (c '' (univ ×ˢ Ici middleHeight)))
    (h : Disjoint ((L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
        Canon.Skein.injective_mfderiv_raise).map hc.contMDiff hc.injective
          hc.injective_mfderiv).image K'.image) :
    WRT.skeinOperator s R A (π (Canon.SkeinAlgebra.mk oF.toOther R A L))
        (WRT.BHMVSpace.mk s R A
          (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he
            (Canon.SkeinModule.mk _ R A K')))) =
      WRT.BHMVSpace.mk s R A (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he
        (Canon.SkeinModule.mk _ R A (((L.map Canon.Skein.contMDiff_raise
          Canon.Skein.raise_injective Canon.Skein.injective_mfderiv_raise).map hc.contMDiff
            hc.injective hc.injective_mfderiv).union K' h)))) := by
  let half := middleHeight
  -- the collar of the splitting is the upper half of the collar of the standard handlebody
  have hcol : ∀ q, s.collar q = e (c (Canon.Skein.raise (toThickening q))) := fun q => by
    rw [hec, fromThickening_toThickening]
  have hraise : ∀ q : F × openUnitInterval, (Canon.Skein.raise q).2 ∈ Ioi half := fun q => by
    show (1 / 2 : ℝ) < (1 + q.2) / 2
    linarith [q.2.2.1]
  have hcolf : s.collar = e ∘ c ∘ Canon.Skein.raise ∘ toThickening := funext hcol
  have hcols : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ s.collar := by
    rw [hcolf]
    exact e.contMDiff.comp
      (hc.contMDiff.comp (Canon.Skein.contMDiff_raise.comp contMDiff_toThickening))
  have hcoli : Injective s.collar := by
    rw [hcolf]
    exact e.injective.comp
      (hc.injective.comp (Canon.Skein.raise_injective.comp toThickening_injective))
  have hcolo : IsOrientationPreserving (Skein.thickenedOrientation oF).toOther
      s.lowerOrientation.toOther s.collar := by
    rw [hcolf]
    have hr := (Canon.Skein.isOrientationPreserving_raise oF.toOther).comp
      (isOrientationPreserving_toThickening oF)
      (Canon.Skein.contMDiff_raise.mdifferentiable (by simp))
      (contMDiff_toThickening.mdifferentiable (by simp))
    have hcr := hc.isOrientationPreserving.comp hr (hc.contMDiff.mdifferentiable (by simp))
      ((Canon.Skein.contMDiff_raise.comp contMDiff_toThickening).mdifferentiable (by simp))
    exact he.comp hcr (e.mdifferentiable (by simp))
      ((hc.contMDiff.comp
        (Canon.Skein.contMDiff_raise.comp contMDiff_toThickening)).mdifferentiable (by simp))
  have hm' : ∀ K V, linkClass (K.map e.contMDiff e.injective he.injective_mfderiv) =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      WRT.BHMVSpace.ofLink s R A V = WRT.BHMVSpace.mk s R A (ΦL (Canon.SkeinModule.map R A e.contMDiff
        e.injective he (Canon.SkeinModule.mk _ R A K))) := fun K V hV => by
    rw [Canon.SkeinModule.map_mk, hΦL _ V hV]
    rfl
  let L₁ := L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
    Canon.Skein.injective_mfderiv_raise
  have hL₁ : L₁.image ⊆ univ ×ˢ Ioi half := by
    rw [Canon.FramedLink.image_map]
    rintro _ ⟨q, -, rfl⟩
    exact ⟨mem_univ _, hraise q⟩
  -- thickenings
  let U : Set s.lower := (e '' (c '' (univ ×ˢ Ici half)))ᶜ
  have hU : IsOpen U :=
    (e.toHomeomorph.isClosedMap _ (hc.isClosed_image_Ici half)).isOpen_compl
  have hd : Disjoint (range s.collar) (id '' U) := by
    rw [image_id, Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hq
    exact hq ⟨_, ⟨_, ⟨mem_univ _, Ioi_subset_Ici_self (hraise (toThickening q))⟩, rfl⟩,
      (hcol q).symm⟩
  have hKU : (K'.map e.contMDiff e.injective he.injective_mfderiv).image ⊆ U := by
    rw [Canon.FramedLink.image_map]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact Set.disjoint_left.1 hdis hy (e.injective hzy ▸ hz)
  have hh : Disjoint ((L.map contMDiff_fromThickening fromThickening_injective
      injective_mfderiv_fromThickening).map hcols hcoli hcolo.injective_mfderiv).image
      ((K'.map e.contMDiff e.injective he.injective_mfderiv).map contMDiff_id injective_id
        (Canon.isOrientationPreserving_id
          s.lowerOrientation.toOther).injective_mfderiv).image := by
    simp only [Canon.FramedLink.image_map]
    refine (hd.mono_left (image_subset_range _ _)).mono_right (image_mono ?_)
    simpa only [Canon.FramedLink.image_map] using hKU
  obtain ⟨V, U', W, hV, hU', hU'U, hW, hWc⟩ := exists_thickenings_union hcols hcoli hcolo
    contMDiff_id injective_id (Canon.isOrientationPreserving_id _)
    (L.map contMDiff_fromThickening fromThickening_injective injective_mfderiv_fromThickening)
    (K'.map e.contMDiff e.injective he.injective_mfderiv) hU hKU hd hh
  rw [hπ L V hV, ← hm' K' U' hU', ← hm' _ W (Eq.trans ?_ hWc)]
  rw [image_id] at hW
  · rw [WRT.BHMVSpace.ofLink, s.skeinOperator_mk,
      s.isCollarAction_collarAction R A V U' W
        (hd.mono_right (by rw [image_id]; exact hU'U)) hW]
    rfl
  · refine congrArg linkClass ?_
    have hd' : Disjoint ((L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).map e.contMDiff
        e.injective he.injective_mfderiv).image
        (K'.map e.contMDiff e.injective he.injective_mfderiv).image := by
      simp only [Canon.FramedLink.image_map, L₁] at h ⊢
      exact disjoint_image_of_injective (f := (e : standardHandlebodyUnion [g] → s.lower))
        e.injective h
    rw [Canon.FramedLink.map_union_eq _ _ _ e.contMDiff e.injective he.injective_mfderiv hd']
    refine Canon.FramedLink.union_congr ?_ (Canon.FramedLink.map_id_eq _).symm _ _
    rw [Canon.FramedLink.map_map (hgf := e.contMDiff.comp hc.contMDiff)
        (hgfinj := e.injective.comp hc.injective)
        (hgfimm := injective_mfderiv_comp e.contMDiff hc.contMDiff he.injective_mfderiv
          hc.injective_mfderiv),
      Canon.FramedLink.map_map
        (hgf := (e.contMDiff.comp hc.contMDiff).comp Canon.Skein.contMDiff_raise)
        (hgfinj := (e.injective.comp hc.injective).comp Canon.Skein.raise_injective)
        (hgfimm := injective_mfderiv_comp (e.contMDiff.comp hc.contMDiff)
          Canon.Skein.contMDiff_raise (injective_mfderiv_comp e.contMDiff hc.contMDiff
            he.injective_mfderiv hc.injective_mfderiv) Canon.Skein.injective_mfderiv_raise),
      Canon.FramedLink.map_map (hgf := hcols.comp contMDiff_fromThickening)
        (hgfinj := hcoli.comp fromThickening_injective)
        (hgfimm := injective_mfderiv_comp hcols contMDiff_fromThickening hcolo.injective_mfderiv
          injective_mfderiv_fromThickening)]
    exact Canon.FramedLink.map_congr _ (funext hec)

omit ΦL in
/-- The operators of a splitting through the state space of the standard handlebody: a surjection
of it and a boundary collar of it carry the operators of the collar to those of the splitting. -/
theorem exists_stateSpace_intertwiner [T2Space F] [CompactSpace F]
    (π : Canon.SkeinAlgebra oF.toOther R A →ₐ[R] Skein.SkeinAlgebra oF R A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther R A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A U) :
    ∃ (c : F × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
        (standardHandlebodyOrientation [g]) c)
      (Θ : bhmvStateSpace R A [g] →ₗ[R] WRT.BHMVSpace s R A), Surjective Θ ∧
      ∀ Φ : Canon.SkeinAlgebra oF.toOther R A →ₐ[R] Module.End R (bhmvStateSpace R A [g]),
        (∀ L, IsTQFTOperator hc L (Φ (Canon.SkeinAlgebra.mk oF.toOther R A L))) →
          ∀ x v, WRT.skeinOperator s R A (π x) (Θ v) = Θ (Φ x v) := by
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  obtain ⟨e, he, Θ, hΘs, hΘ⟩ := exists_stateSpace_surjection s ΦL hΦL
  obtain ⟨c, hc, hec⟩ := s.exists_isBoundaryCollar he
  refine ⟨c, hc, Θ, hΘs, fun Φ hΦ => ?_⟩
  let half : openUnitInterval := middleHeight
  have key : ∀ L v, ρ (π (Canon.SkeinAlgebra.mk oF.toOther R A L)) (Θ v) =
      Θ (Φ (Canon.SkeinAlgebra.mk oF.toOther R A L) v) := by
    intro L
    refine LinearMap.congr_fun (f := (ρ (π (Canon.SkeinAlgebra.mk oF.toOther R A L))).comp Θ)
      (g := Θ.comp (Φ (Canon.SkeinAlgebra.mk oF.toOther R A L)))
      (Submodule.linearMap_qext _ (Canon.SkeinModule.hom_ext fun K => ?_))
    show ρ _ (Θ (bhmvStateSpace.vector R A K)) = Θ (Φ _ (bhmvStateSpace.vector R A K))
    obtain ⟨K', hK', hdis⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) half K
    let L₁ := L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
      Canon.Skein.injective_mfderiv_raise
    have hraise : ∀ q : F × openUnitInterval, (Canon.Skein.raise q).2 ∈ Ioi half := fun q => by
      show (1 / 2 : ℝ) < (1 + q.2) / 2
      linarith [q.2.2.1]
    have hL₁ : L₁.image ⊆ univ ×ˢ Ioi half := by
      rw [Canon.FramedLink.image_map]
      rintro _ ⟨q, -, rfl⟩
      exact ⟨mem_univ _, hraise q⟩
    have er : Canon.SkeinAlgebra.mk oF.toOther R A L = Canon.SkeinAlgebra.mk oF.toOther R A L₁ := by
      refine (Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ R A ?_).symm
      show (L.map _ _ _).IsIsotopic L
      rw [L.map_congr Canon.Skein.raise_eq_vmap]
      exact Canon.FramedLink.isIsotopic_map_vmap Canon.Skein.upperHalf L
    have h : Disjoint (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).image K'.image := by
      rw [Canon.FramedLink.image_map]
      exact hdis.symm.mono_left (image_mono (hL₁.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
    have hm : ∀ K, Θ (bhmvStateSpace.vector R A K) = WRT.BHMVSpace.mk s R A
        (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he
          (Canon.SkeinModule.mk _ R A K))) := fun K => hΘ _
    rw [hK', hm, hρ, skeinOperator_map_upperHalf s ΦL hΦL π hπ he hc hec L K' hdis h, ← hm, er,
      hΦ L₁ half K' hL₁ hdis h]
  have key' : ∀ x v, ρ (π x) (Θ v) = Θ (Φ x v) := fun x v => by
    induction x using Canon.SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hmk r L => simp [key L v]
  exact fun x v => (congrArg (fun T : Module.End R _ => T (Θ v)) (hρ (π x))).symm.trans (key' x v)

omit ΦL [CommRing R] in
/-- **The operators of a splitting are all endomorphisms**: over any field, at a primitive
`2p`-th root of unity, `p ≥ 3`. -/
theorem surjective_skeinOperator [T2Space F] [CompactSpace F] {k : Type*} [Field k] {p : ℕ}
    (hp : 3 ≤ p) {A : kˣ} (hA : IsPrimitiveRoot (A : k) (2 * p)) :
    Surjective (WRT.skeinOperator s k A) := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF k A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨c, hc, Θ, hΘs, hΘ⟩ := exists_stateSpace_intertwiner s π hπ
  have hA' : IsPrimitiveRoot A (2 * p) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : Module.Finite k (bhmvStateSpace k A [g]) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_surjective_algHom_collar hp hA hc
  intro T
  obtain ⟨σ, hσ⟩ := Θ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hΘs)
  obtain ⟨y, hy⟩ := hΦs ((σ.comp T).comp Θ)
  refine ⟨π y, LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hΘs w
  rw [hΘ Φ hΦ, hy]
  exact LinearMap.congr_fun hσ (T (Θ v))

end Export
