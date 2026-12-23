/-
The double of the solid torus bounded by the Clifford torus.
-/
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.EquatorReflection
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.HandlebodyDouble
import Canon.Lemmas.Lasagna.SphereSquare.Position.ChartInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.WRT.CliffordSplitting

/-!
# The double of a solid torus

The Clifford torus cuts the 3-sphere into two solid tori.  The map
`(z₁, z₂) ↦ ((z₂ : z₁), z₁ / |z₁|)` carries the first one onto the product of a hemisphere with the
circle, so its double is the product of the 2-sphere and the circle.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.isLocalDiffeomorphAt_sphereToProd`: the map is a local
  diffeomorphism.
* `ComparisonTheorems.SkeinHermitianForm.exists_isDouble_clifford`: the double of the solid torus.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open BordismB Function Lasagna.SphereSquare Metric Set WRT WRT.Clifford

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- The map `(z₁, z₂) ↦ ((z₂ : z₁), z₁ / |z₁|)` of the 3-sphere less the circle `z₁ = 0` to the
product of the 2-sphere and the circle. -/
def sphereToProd (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (spherePoint (coord₂ x, coord₁ x), PlanarDomain.dir (coord₁ x))

/-- The first complex coordinate of a point of the 3-sphere and the ratio of the two, in terms of
its image in the product. -/
private def prodToRatio (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : ℂ × ℂ :=
  (√((1 - (q.1 : EuclideanSpace ℝ (Fin 3)) 2) / 2) • (q.2 : ℂ), northCoord q.1)

/-- The point of four-space with a given first complex coordinate and ratio of the two. -/
private def spaceOfRatio (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.1.re, p.1.im, (p.2 * p.1).re, (p.2 * p.1).im]

variable {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

private theorem mk_coord_ne_zero (hx : coord₁ x ≠ 0) :
    (coord₂ (x : EuclideanSpace ℝ (Fin 4)), coord₁ (x : EuclideanSpace ℝ (Fin 4))) ≠ 0 :=
  fun h => hx (congrArg Prod.snd h)

private theorem normSq_coord_add (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Complex.normSq (coord₂ x) + Complex.normSq (coord₁ x) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_coord₁_sq, norm_coord₂_sq,
    add_comm, normSq_add]

private theorem one_sub_height_sphereToProd (hx : coord₁ x ≠ 0) :
    1 - ((sphereToProd x).1 : EuclideanSpace ℝ (Fin 3)) 2 = 2 * ‖coord₁ x‖ ^ 2 := by
  rw [sphereToProd, one_sub_height (mk_coord_ne_zero hx), normSq_coord_add, div_one,
    Complex.normSq_eq_norm_sq]

private theorem spaceOfRatio_prodToRatio (hx : coord₁ x ≠ 0) :
    spaceOfRatio (prodToRatio (sphereToProd x)) = x := by
  have h1 : √((1 - ((sphereToProd x).1 : EuclideanSpace ℝ (Fin 3)) 2) / 2) = ‖coord₁ x‖ := by
    rw [one_sub_height_sphereToProd hx, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sqrt_sq (norm_nonneg _)]
  have h2 : (‖coord₁ x‖ : ℝ) • ((sphereToProd x).2 : ℂ) = coord₁ x := by
    rw [Complex.real_smul]
    exact PlanarDomain.norm_mul_dir hx
  have h3 : northCoord (sphereToProd x).1 * coord₁ x = coord₂ x := by
    rw [sphereToProd, northCoord_spherePoint hx, div_mul_cancel₀ _ hx]
  rw [prodToRatio, h1, h2, spaceOfRatio, h3]
  ext i
  fin_cases i <;> rfl

/-- The map to the product is injective. -/
theorem eq_of_sphereToProd_eq (hx : coord₁ x ≠ 0) (hy : coord₁ y ≠ 0)
    (h : sphereToProd x = sphereToProd y) : x = y :=
  Subtype.ext ((spaceOfRatio_prodToRatio hx).symm.trans
    ((congrArg (fun q => spaceOfRatio (prodToRatio q)) h).trans (spaceOfRatio_prodToRatio hy)))

/-- The map to the product is smooth. -/
theorem contMDiffAt_sphereToProd (hx : coord₁ x ≠ 0) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ sphereToProd x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 := contDiff_coord₁.contMDiff.contMDiffAt.comp x (contMDiff_coe_sphere (n := 3) x)
  have h2 := contDiff_coord₂.contMDiff.contMDiffAt.comp x (contMDiff_coe_sphere (n := 3) x)
  exact ((contMDiffAt_spherePoint (mk_coord_ne_zero hx)).comp x (h2.prodMk_space h1)).prodMk
    ((PlanarDomain.contMDiffAt_dir hx).comp x h1)

private theorem contMDiffAt_prodToRatio (hx : coord₁ x ≠ 0) :
    ContMDiffAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ prodToRatio (sphereToProd x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h0 : 0 < 1 - ((sphereToProd x).1 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [one_sub_height_sphereToProd hx]
    positivity
  have hc : ContMDiffAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle => (q.1 : EuclideanSpace ℝ (Fin 3)))
      (sphereToProd x) := (contMDiff_coe_sphere.comp contMDiff_fst).contMDiffAt
  have hr : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => √((1 - v 2) / 2))
      (sphereToProd x).1 :=
    ((contDiffAt_const.sub (contDiff_piLp_apply (p := 2)).contDiffAt).div_const 2).sqrt
      (by positivity)
  exact ((hr.contMDiffAt.comp (sphereToProd x) hc).smul
    (PlanarDomain.contMDiff_coe_circle.comp contMDiff_snd).contMDiffAt).prodMk_space
    ((contDiffAt_northCoord h0.ne').contMDiffAt.comp (sphereToProd x) hc)

private theorem contDiff_spaceOfRatio : ContDiff ℝ ∞ spaceOfRatio :=
  contDiff_pair.comp (contDiff_fst.prodMk (contDiff_snd.mul contDiff_fst))

/-- The map to the product is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sphereToProd (hx : coord₁ x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ sphereToProd x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hU : ∀ᶠ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in nhds x, coord₁ y ≠ 0 :=
    (isOpen_ne_fun (contDiff_coord₁.continuous.comp continuous_subtype_val)
      continuous_const).mem_nhds hx
  have hd := mfderiv_comp x ((contDiff_spaceOfRatio.contMDiff.contMDiffAt.comp _
    (contMDiffAt_prodToRatio hx)).mdifferentiableAt (by simp))
    ((contMDiffAt_sphereToProd hx).mdifferentiableAt (by simp))
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (spaceOfRatio ∘ prodToRatio) ∘ sphereToProd)
    (f := Subtype.val) (hU.mono fun y hy => spaceOfRatio_prodToRatio hy)] at hd
  have hinj : Injective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 1)) sphereToProd x) := fun a b h =>
    injective_mvfderiv_subtypeVal_sphere (n := 3) x (by
      rw [mvfderiv, hd]
      exact congrArg (fun v => NormedSpace.fromTangentSpace _ (mfderiv ((𝓡 2).prod (𝓡 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (spaceOfRatio ∘ prodToRatio) (sphereToProd x) v)) h)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hU.mono fun y hy => contMDiffAt_sphereToProd hy)
    ⟨hinj, ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 1)) sphereToProd x
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).1 hinj

/-- The height of the image in the product. -/
theorem inner_sphereToProd (hx : coord₁ x ≠ 0) :
    ⟪((sphereToProd x).1 : EuclideanSpace ℝ (Fin 3)), (northPole : EuclideanSpace ℝ (Fin 3))⟫ =
      normSq₂ x - normSq₁ x := by
  have h := one_sub_height_sphereToProd hx
  have h1 := normSq_add x
  have h2 (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ⟪(p : EuclideanSpace ℝ (Fin 3)), (northPole : EuclideanSpace ℝ (Fin 3))⟫ =
        (p : EuclideanSpace ℝ (Fin 3)) 2 := by
    simp [northPole, EuclideanSpace.inner_single_right]
  rw [norm_coord₁_sq] at h
  rw [h2]
  linarith

/-- The image of the first solid torus is the product of a hemisphere and the circle. -/
theorem exists_sphereToProd_eq {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hq : ⟪(q.1 : EuclideanSpace ℝ (Fin 3)), (northPole : EuclideanSpace ℝ (Fin 3))⟫ ≤ 0) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, coord₁ x ≠ 0 ∧ sphereToProd x = q := by
  obtain ⟨p, u⟩ := q
  obtain ⟨c, rfl⟩ := exists_spherePoint_one_eq (p := p) (by
    rintro rfl
    simp at hq
    norm_num at hq)
  have hc : 0 < √(1 + ‖c‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc2 : √(1 + ‖c‖ ^ 2) ^ 2 = 1 + ‖c‖ ^ 2 := Real.sq_sqrt (by positivity)
  set r : ℝ := (√(1 + ‖c‖ ^ 2))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hc
  have h : ‖(r : ℂ) * (u : ℂ)‖ ^ 2 + ‖(r : ℂ) * (u : ℂ) * c‖ ^ 2 = 1 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr0.le, mul_pow, hr, inv_pow, hc2]
    field_simp
  have hu : (r : ℂ) * (u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') u.coe_ne_zero
  refine ⟨Complex.spherePair _ _ h, ?_, ?_⟩
  · rwa [coord₁_spherePair]
  · rw [sphereToProd, coord₁_spherePair, coord₂_spherePair]
    refine Prod.ext ?_ (PlanarDomain.dir_mul_coe hr0 u)
    rw [← spherePoint_mul hu (c, 1), mul_one]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
  {H : BordismB (ClosedOrientedManifold.empty 2) S}
  {j : H.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The reflection of the sphere factor of the product in its equator. -/
private def prodReflection (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  Prod.map (equatorReflection northPole) id q

/-- The double of the first solid torus of the Clifford splitting is the product of the 2-sphere and
the circle, with one of its two orientations. -/
theorem exists_isDouble_clifford (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hj : FurtherNotions.IsFirstHandlebody s e H j) :
    ∃ N, (N = SphereCircle.manifold ∨ N = SphereCircle.manifold.reverse) ∧
      ∃ i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier,
        ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₁ ∘ j) ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₂ ∘ j) ∧
          Manifold.IsDouble H.orientation N.orientation (i₁ ∘ j) (i₂ ∘ j) := by
  have hb := mem_boundary_iff hj
  obtain ⟨-, hjs, hji, hjo, hjr, -⟩ := hj
  rw [hl] at hb
  rw [hu] at hjr
  -- the closed solid torus
  have hle (w : H.carrier) : normSq₂ (j w) ≤ normSq₁ (j w) := not_lt.1 (hjr.le (mem_range_self w))
  have hne' (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : normSq₂ x ≤ normSq₁ x) :
      coord₁ x ≠ 0 := (normSq₁_pos_iff _).1 (by linarith [normSq_add x])
  have hne (w : H.carrier) : coord₁ (j w) ≠ 0 := hne' _ (hle w)
  have hf : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod (𝓡 1)) ∞ (sphereToProd ∘ j) := fun w =>
    (contMDiffAt_sphereToProd (hne w)).comp w (hjs w)
  have hR : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞ prodReflection :=
    (contMDiff_equatorReflection northPole).prodMap contMDiff_id
  -- the orientation of the product
  obtain ⟨o, N, hN, φ, hφ, ho, hRo⟩ : ∃ (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) (N : ClosedOrientedManifold 3)
      (_ : N = SphereCircle.manifold ∨ N = SphereCircle.manifold.reverse)
      (φ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯
        N.carrier),
      o.Preserves N.orientation φ ∧ H.orientation.Preserves o (sphereToProd ∘ j) ∧
        o.Reverses o prodReflection := by
    have hRo : ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).Reverses
        ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) prodReflection := by
      intro q
      have h := Manifold.Orientation.PreservesAt.prodMap (p := q)
        (reverses_equatorReflection northPole q.1)
        (Manifold.Orientation.preservesAt_id Surface.circleOrientation q.2)
        ((contMDiff_equatorReflection northPole).mdifferentiableAt (by simp)) mdifferentiableAt_id
      rw [Manifold.Orientation.neg_prod] at h
      exact h
    have hK : IsConnected (range j) := by
      have := isConnected_iff_connectedSpace.1 (Manifold3.isConnected_handlebody g)
      rw [hjr, ← hu, ← s.range_fstEmbedding]
      exact isConnected_range s.isEmbedding_fstEmbedding.continuous
    have hloc : ∀ x ∈ range j, IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ sphereToProd x := by
      rintro _ ⟨w, rfl⟩
      exact isLocalDiffeomorphAt_sphereToProd (hne w)
    have hext (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) {w₀ : H.carrier}
        (h : s.orientation.PreservesAt o sphereToProd (j w₀)) :
        H.orientation.Preserves o (sphereToProd ∘ j) := fun w =>
      (h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hK.2 hloc (mem_range_self _)
        (mem_range_self w)).comp (hjo w)
        ((contMDiffAt_sphereToProd (hne w)).mdifferentiableAt (by simp))
        (hjs.mdifferentiable (by simp) w)
    have hψ := SphereCircle.preserves_prod.diffeomorph_symm
    obtain ⟨_, w₀, -⟩ := hK.1
    rcases Manifold.Orientation.preservesAt_or_neg s.orientation
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)
      ((hloc _ (mem_range_self w₀)).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨_, _, Or.inl rfl, SphereCircle.prod.symm, hψ, hext _ h, hRo⟩
    · exact ⟨_, _, Or.inr rfl, SphereCircle.prod.symm,
        Manifold.Orientation.preserves_neg_neg_iff.2 hψ, hext _ h,
        Manifold.Orientation.preserves_neg_neg_iff.2 hRo⟩
  have hRR : Involutive prodReflection := fun q =>
    Prod.ext (involutive_equatorReflection northPole q.1) rfl
  have hfi : Injective (sphereToProd ∘ j) := fun x y h =>
    hji (eq_of_sphereToProd_eq (hne x) (hne y) h)
  have hfs {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
      (hq : ⟪(q.1 : EuclideanSpace ℝ (Fin 3)), (northPole : EuclideanSpace ℝ (Fin 3))⟫ ≤ 0) :
      ∃ w, sphereToProd (j w) = q := by
    obtain ⟨x, hx, rfl⟩ := exists_sphereToProd_eq hq
    rw [inner_sphereToProd hx] at hq
    obtain ⟨w, rfl⟩ := hjr.ge (show x ∈ (Clifford.upper : Set _)ᶜ from not_lt.2 (sub_nonpos.1 hq))
    exact ⟨w, rfl⟩
  refine ⟨N, hN, φ ∘ sphereToProd, φ ∘ prodReflection ∘ sphereToProd, φ.contMDiff.comp hf,
    φ.contMDiff.comp (hR.comp hf),
    ⟨(φ.contMDiff.comp hf).continuous.isClosedEmbedding (φ.injective.comp hfi),
      (φ.contMDiff.comp (hR.comp hf)).continuous.isClosedEmbedding
        (φ.injective.comp (hRR.injective.comp hfi)), ?_, fun x y => ?_⟩, fun x => ?_, fun x => ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases le_or_gt ⟪((φ.symm z).1 : EuclideanSpace ℝ (Fin 3)),
      (northPole : EuclideanSpace ℝ (Fin 3))⟫ 0 with hz | hz
    · obtain ⟨w, hw⟩ := hfs hz
      exact Or.inl ⟨w, (congrArg φ hw).trans (φ.apply_symm_apply z)⟩
    · obtain ⟨w, hw⟩ := hfs (q := prodReflection (φ.symm z))
        ((inner_equatorReflection northPole _).trans_le (neg_nonpos.2 hz.le))
      exact Or.inr ⟨w, (congrArg (φ ∘ prodReflection) hw).trans
        ((congrArg φ (hRR _)).trans (φ.apply_symm_apply z))⟩
  · rw [hb]
    have hx := hle x
    have hy := hle y
    have hfix (w : H.carrier) (h : normSq₂ (j w) = normSq₁ (j w)) :
        prodReflection (sphereToProd (j w)) = sphereToProd (j w) :=
      Prod.ext (equatorReflection_eq_self
        ((inner_sphereToProd (hne w)).trans (sub_eq_zero.2 h))) rfl
    constructor
    · intro h
      have h0 : sphereToProd (j x) = prodReflection (sphereToProd (j y)) := φ.injective h
      have h1 : normSq₂ (j x) - normSq₁ (j x) = -(normSq₂ (j y) - normSq₁ (j y)) := by
        rw [← inner_sphereToProd (hne x), ← inner_sphereToProd (hne y), h0]
        exact inner_equatorReflection northPole _
      have h2 : normSq₂ (j y) = normSq₁ (j y) := by linarith
      obtain rfl := hfi (h0.trans (hfix y h2))
      exact ⟨rfl, fun h => h2.not_lt h⟩
    · rintro ⟨rfl, h⟩
      exact congrArg φ (hfix x (le_antisymm hx (not_lt.1 h))).symm
  · exact (hφ _).comp (ho x) (φ.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  · exact (Manifold.Orientation.preserves_neg_neg_iff.2 hφ _).comp
      ((hRo _).comp (ho x) (hR.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _))
      (φ.mdifferentiable (by simp) _) ((hR.comp hf).mdifferentiable (by simp) _)

end ComparisonTheorems.SkeinHermitianForm
