import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Slope

/-!
# Surfaces in space that are rays in the discs of a tube

The surface cut out in the exterior of a tube by a spatial surface that is a ray in every disc of
the tube has the degree of the ray as boundary slope and is boundary π₁-injective: its paths with
ends on the boundary, embedded or not, cannot be pushed into the torus in the exterior only.

## Main results

* `Canon.StateSurface.hasBoundarySlope_and_isBoundaryPi1Injective_of_ray`.
-/

noncomputable section

open Set Topology
open scoped Real

namespace Path

/-- Paths with the values of two homotopic paths are homotopic. -/
theorem Homotopic.congr_apply {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    {p' q' : Path a' b'} (h : p.Homotopic q) (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) :
    p'.Homotopic q' := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun s => H s
    continuous_toFun := map_continuous H
    map_zero_left := fun t => (H.apply_zero t).trans (hp t)
    map_one_left := fun t => (H.apply_one t).trans (hq t)
    prop' := fun s t ht => (H.prop' s t ht).trans (hp t) }⟩

end Path

namespace Canon.StateSurface

variable {K : Knot} {S : Set ((ℝ × ℝ) × ℝ)}

/-- A spatial surface that is the ray of direction `u`, of degree `m`, in the discs of a tube gives
a boundary π₁-injective surface of slope `m` in the exterior, under the hypotheses of
`mem_boundarySlopes_of_spatialSurface`. -/
theorem hasBoundarySlope_and_isBoundaryPi1Injective_of_ray (hS : IsCompact S)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K.1.sphereImage)
    {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) {m : ℤ} {u : C(Circle, Circle)}
    (hu : (⟨fun z => z ^ m, by fun_prop⟩ : C(Circle, Circle)).Homotopic u)
    (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (f (z, w) ∈ planeHeightToSphere '' S ↔ w = ‖w‖ * (u z : ℂ)))
    (hflat : ∀ q ∈ S \ planeHeightHomeomorph ⁻¹' K.1.image, IsFlatAt S q)
    (hconn : IsPathConnected (S \ planeHeightHomeomorph ⁻¹' K.1.image))
    (hinj : ∀ x, Function.Injective (FundamentalGroup.map (sdiffToComplement K S) x))
    (hmer : ∀ (j : ℤ) (z : (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ)))
      (γ : Path z z)
      (δ : Path (K.1.complementMap (sdiffToComplement K S z))
        (K.1.complementMap (sdiffToComplement K S z))) (p : Torus),
      (∀ t, (δ t : SphereThree) = τ (SolidTorus.boundaryMap
        (p.1, p.2 * Circle.exp (2 * π * j * t)))) →
      (γ.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous).Homotopic δ → j = 0)
    (heven : ∀ (z : (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ))) (ℓ : Path z z),
      (∀ t, planeHeightToSphere (ℓ t : (ℝ × ℝ) × ℝ) = τ (SolidTorus.boundaryMap
        (Circle.exp (2 * π * t), u (Circle.exp (2 * π * t))))) →
      ∀ φ : FundamentalGroup _ z →* Multiplicative (ZMod 2),
        φ (FundamentalGroup.fromPath ⟦ℓ⟧) = 1) :
    HasBoundarySlope hτ (Subtype.val ⁻¹' (planeHeightToSphere '' S))
        (Slope.ofRat ((m : ℚ) : OnePoint ℚ)) ∧
      IsBoundaryPi1Injective
        (Subtype.val ⁻¹' (planeHeightToSphere '' S) : Set (knotExterior τ)) := by
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  let P := planeHeightToSphere
  have hP : IsOpenEmbedding P := isOpenEmbedding_planeHeightToSphere
  let So : Set ((ℝ × ℝ) × ℝ) := S \ planeHeightHomeomorph ⁻¹' K.1.image
  let S' : Set SphereThree := P '' S
  have hS' : IsClosed S' := (hS.image P.continuous).isClosed
  have hcore : ∀ q, P q ∈ tubeCore τ ↔ q ∈ planeHeightHomeomorph ⁻¹' K.1.image := fun q =>
    hK ▸ planeHeightToSphere_mem_sphereImage_iff
  have hflat' : ∀ p ∈ S', p ∉ tubeCore τ → ∃ e : OpenPartialHomeomorph SphereThree ((ℝ × ℝ) × ℝ),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S' ↔ (e x).2 = 0 := by
    rintro _ ⟨q, hq, rfl⟩ hqK
    obtain ⟨e, hqe, he⟩ := hflat q ⟨hq, fun h => hqK ((hcore q).2 h)⟩
    have : Nonempty ((ℝ × ℝ) × ℝ) := ⟨q⟩
    let swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      { toFun := fun y => ((y.1.2, y.2), y.1.1)
        invFun := fun y => ((y.2, y.1.1), y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let Q := hP.toOpenPartialHomeomorph _
    have hQ : ∀ y, Q.symm (P y) = y := fun y => hP.toOpenPartialHomeomorph_left_inv _
    refine ⟨Q.symm.trans (e.transHomeomorph swap), ⟨⟨q, mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · show Q.symm (P q) ∈ e.source
      rwa [hQ]
    · rintro _ ⟨⟨y, -, rfl⟩, hy⟩
      change Q.symm (P y) ∈ e.source at hy
      show _ ↔ (swap (e (Q.symm (P y)))).2 = 0
      rw [hQ] at hy ⊢
      exact hP.injective.mem_set_image.trans (he y hy)
  have hsd : P '' So = S' \ tubeCore τ := by
    rw [image_sdiff hP.injective]
    refine Set.ext fun x => and_congr_right fun ⟨q, hq, e⟩ => not_congr ?_
    subst e
    exact hP.injective.mem_set_image.trans (hcore q).symm
  let θ : So ≃ₜ (S' \ tubeCore τ : Set SphereThree) :=
    (hP.isEmbedding.homeomorphImage So).trans (Homeomorph.setCongr hsd)
  let κ : C(↥(tubeCore τ)ᶜ, ↥(K.1.sphereImage)ᶜ) :=
    ⟨fun x => ⟨x.1, hK ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι : C((S' \ tubeCore τ : Set SphereThree), ↥(tubeCore τ)ᶜ) :=
    ⟨fun y => ⟨y.1, y.2.2⟩, by fun_prop⟩
  have hκ : ∀ x, κ (ι (θ x)) = K.1.complementMap (sdiffToComplement K S x) := fun x => rfl
  have hinj' : ∀ y, Function.Injective (FundamentalGroup.map ι y) := by
    intro y a b hab
    induction a using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk δ =>
    let γ' := γ.map θ.symm.continuous
    let δ' := δ.map θ.symm.continuous
    have h2 : (γ'.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous).Homotopic
        (δ'.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous) :=
      ((Path.Homotopic.Quotient.eq.1 hab).map κ).congr_apply
        (fun t => by simp [γ', ← hκ]) (fun t => by simp [δ', ← hκ])
    have h3 : (γ'.map (sdiffToComplement K S).continuous).Homotopic
        (δ'.map (sdiffToComplement K S).continuous) :=
      Path.Homotopic.Quotient.eq.1 ((K.1.bijective_map_complementMap _).1
        (Path.Homotopic.Quotient.eq.2 h2))
    have h4 : γ'.Homotopic δ' :=
      Path.Homotopic.Quotient.eq.1 (@hinj _ (Path.Homotopic.Quotient.mk γ')
        (Path.Homotopic.Quotient.mk δ') (Path.Homotopic.Quotient.eq.2 h3))
    exact Path.Homotopic.Quotient.eq.2 ((h4.map ⟨θ, θ.continuous⟩).congr_apply
      (fun t => θ.apply_symm_apply _) (fun t => θ.apply_symm_apply _))
  have hpc : IsPathConnected (S' \ tubeCore τ) := hsd ▸ hconn.image P.continuous
  have hsurf := isProperlyEmbeddedSurface_exterior hf hfτ hray hflat' hS'
  let Ext : Set (knotExterior τ) := Subtype.val ⁻¹' S'
  let e : C(Ext, So) :=
    ⟨fun y => θ.symm (toSdiffCore τ S' y), θ.symm.continuous.comp (toSdiffCore τ S').continuous⟩
  have hT := preimage_boundaryTorus_exterior hfτ hray hτ
  have hpi := isPi1Injective_exterior hf hfτ hray hinj'
  have hmer' : ∀ (j : ℤ) (z : Ext) (γ : Path z z) (δ : Path (z : knotExterior τ) z) (p : Torus),
      (∀ t, δ t = hτ.isTubeFamily.boundaryTorus () (p.1, p.2 * Circle.exp (2 * π * j * t))) →
      (γ.map continuous_subtype_val).Homotopic δ → j = 0 := by
    intro j z γ δ p hδ hγδ
    let T : C(knotExterior τ, ↥(K.1.sphereImage)ᶜ) := κ.comp (knotExteriorToCompl τ)
    have he : ∀ y : Ext, T y.1 = K.1.complementMap (sdiffToComplement K S (e y)) :=
      fun y => Subtype.ext (congrArg Subtype.val (θ.apply_symm_apply (toSdiffCore τ S' y))).symm
    exact hmer j (e z) (γ.map e.continuous) ((δ.map T.continuous).cast (he z).symm (he z).symm)
      p (fun t => congrArg (fun x : knotExterior τ => (x : SphereThree)) (hδ t))
      ((hγδ.map T).congr_apply (fun t => he _) fun t => rfl)
  refine ⟨hasBoundarySlope_of_connected hτ hX hsurf (isPathConnected_exterior hf hfτ hray hpc)
    (isLocallyFlat_exterior hf hfτ hray hflat') hu hT hpi hmer' ?_,
    fun a b ha hb α hβ => exists_homotopic_boundary hτ hX hsurf u hT hpi hmer' a b ha hb α hβ⟩
  intro z ℓ hℓ φ
  obtain ⟨r, hr⟩ := exists_surfaceRetraction hf hfτ hray
  let g : C(So, Ext) := r.comp ⟨θ, θ.continuous⟩
  have hge : ∀ y, g (e y) = y := fun y => by
    show r (θ (θ.symm (toSdiffCore τ S' y))) = y
    rw [θ.apply_symm_apply, hr]
  have h := heven (e z) (ℓ.map e.continuous) (fun t => by
      show ((θ (θ.symm (toSdiffCore τ S' (ℓ t)))) : SphereThree) = _
      rw [θ.apply_symm_apply]
      exact congrArg (fun x : knotExterior τ => (x : SphereThree)) (hℓ t))
    (φ.comp (FundamentalGroup.mapOfEq g (hge z)))
  refine Eq.trans (congrArg φ ?_) h
  refine ((FundamentalGroup.mapOfEq_apply _ _ _).trans ?_).symm
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hge (ℓ t)))

end Canon.StateSurface

end
