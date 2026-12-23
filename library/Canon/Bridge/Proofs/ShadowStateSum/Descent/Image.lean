/-
An oriented complex and its image under a split injective linear map.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.Existence
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Transport

/-!
# Invariants of the image of an oriented complex

A linear map with a linear left inverse carries the Euler characteristic, the signature and the
oriented smoothings of the boundary of a complex to those of its image.

## Main results

* `Canon.ShadowRow.eulerChar_image`, `Canon.ShadowRow.signature_image`: the two numbers.
* `Canon.ShadowRow.exists_isBoundarySmoothing_pullback`: smoothings.
-/

open Set Function Geometry Geometry.SimplicialComplex SimplicialCochain
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.ShadowRow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] {ι : F →L[ℝ] E} {π : E →L[ℝ] F}
  {W₀ : SimplicialComplex ℝ F} {W : SimplicialComplex ℝ E}

omit [DecidableEq F] in
/-- The Euler characteristic of an image. -/
theorem eulerChar_image (hι : Injective ι) (hW : W.faces = Finset.image ι '' W₀.faces) :
    W.eulerChar = W₀.eulerChar := by
  unfold SimplicialComplex.eulerChar
  rw [finsum_set_coe_eq_finsum_mem (f := fun s : Finset E => (-1 : ℤ) ^ (s.card + 1)),
    finsum_set_coe_eq_finsum_mem (f := fun s : Finset F => (-1 : ℤ) ^ (s.card + 1)), hW,
    finsum_mem_image (Finset.image_injective hι).injOn]
  simp only [Finset.card_image_of_injective _ hι]

omit [DecidableEq F] in
/-- The boundary of an image. -/
theorem faces_boundary_image (hπ : LeftInverse π ι) (hW : W.faces = Finset.image ι '' W₀.faces)
    (n : ℕ) : (W.boundary n).faces = Finset.image ι '' (W₀.boundary n).faces := by
  obtain rfl : W = W₀.imageOfInjOn ι.toLinearMap hπ.injective.injOn := SimplicialComplex.ext hW
  exact congrArg (fun K : SimplicialComplex ℝ E => K.faces)
    (boundary_imageOfInjOn W₀ ι.toLinearMap hπ.injective n)

/-- A listing of an image is an image of a listing. -/
theorem comp_comp_of_isOrderedFace (hπ : LeftInverse π ι)
    (hW : W.faces = Finset.image ι '' W₀.faces) {n : ℕ} {v : Fin (n + 1) → E}
    (hv : W.IsOrderedFace v) : W₀.IsOrderedFace (π ∘ v) ∧ ι ∘ π ∘ v = v := by
  obtain rfl : W = W₀.imageOfInjOn ι.toLinearMap hπ.injective.injOn := SimplicialComplex.ext hW
  obtain ⟨h, hfix⟩ :=
    (isOrderedFace_imageOfInjOn_iff W₀ ι.toLinearMap π.toLinearMap hπ v).1 hv
  exact ⟨h, funext hfix⟩

/-- The signature of an image. -/
theorem signature_image (hπ : LeftInverse π ι) (hW : W.faces = Finset.image ι '' W₀.faces)
    (hW₀ : W₀.faces.Finite) {oW₀ : W₀.Orientation 4} {oW : W.Orientation 4}
    (hω : ∀ u, W₀.IsOrderedFace u → oW.toFun (ι ∘ u) = oW₀.toFun u) :
    oW.signature = oW₀.signature := by
  classical
  have hfin : W.faces.Finite := hW ▸ hW₀.image _
  have hpair : IsPairMap W₀ (W₀.boundary 4) W (W.boundary 4) ι :=
    ⟨fun a ha => hW.superset ⟨a, ha, rfl⟩,
      fun a ha => (faces_boundary_image hπ hW 4).superset ⟨a, ha, rfl⟩⟩
  have hback : IsPairMap W (W.boundary 4) W₀ (W₀.boundary 4) π := by
    have himg : ∀ s : Finset F, (s.image ι).image π = s := fun s => by
      rw [Finset.image_image, hπ.comp_eq_id, Finset.image_id]
    constructor <;> intro a ha
    · obtain ⟨s, hs, rfl⟩ := hW.subset ha
      rwa [himg]
    · obtain ⟨s, hs, rfl⟩ := (faces_boundary_image hπ hW 4).subset ha
      rwa [himg]
  have := finiteDimensional_relativeTwoCocycles hW₀
  have := finiteDimensional_relativeTwoCocycles hfin
  have hmap : ∀ φ ∈ W.relativeTwoCocycles, pullback W₀ ι 2 φ ∈ W₀.relativeTwoCocycles :=
    fun φ hφ => by
      rw [relativeTwoCocycles_eq] at hφ ⊢
      exact hpair.pullback_mem_cocycles hφ
  let P : W.relativeTwoCocycles →ₗ[ℝ] W₀.relativeTwoCocycles :=
    (pullback W₀ ι 2).restrict hmap
  have hsurj : Surjective P := fun ψ => by
    have hψ : pullback W π 2 ψ.1 ∈ W.relativeTwoCocycles := by
      rw [relativeTwoCocycles_eq]
      exact hback.pullback_mem_cocycles (relativeTwoCocycles_eq W₀ ▸ ψ.2)
    refine ⟨⟨_, hψ⟩, Subtype.ext (funext fun v => ?_)⟩
    show (if W₀.IsOrderedFace v then
      (if W.IsOrderedFace (ι ∘ v) then ψ.1 (π ∘ ι ∘ v) else 0) else 0) = ψ.1 v
    by_cases hv : W₀.IsOrderedFace v
    · have hv' : W.IsOrderedFace (ι ∘ v) := ⟨hπ.injective.comp hv.1, by
        rw [← Finset.image_image, hW]; exact ⟨_, hv.2, rfl⟩⟩
      rw [if_pos hv, if_pos hv', ← comp_assoc, hπ.comp_eq_id, id_comp]
    · rw [if_neg hv, ψ.2.1 v hv]
  have hdeg : ∀ w, W.IsOrderedFace w →
      ∑ v ∈ (listings 4 hW₀).filter (fun v => ι ∘ v = w), oW₀.toFun v = oW.toFun w := fun w hw => by
    obtain ⟨hw₀, hfix⟩ := comp_comp_of_isOrderedFace hπ hW hw
    rw [Finset.sum_eq_single (π ∘ w)]
    · rw [← hω _ hw₀, hfix]
    · intro v hv hne
      exact absurd (by rw [← (Finset.mem_filter.1 hv).2, ← comp_assoc, hπ.comp_eq_id, id_comp])
        hne
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨mem_listings.2 hw₀, hfix⟩) hnot
  have hQ : (oW₀.intersectionForm.comp P : QuadraticForm ℝ W.relativeTwoCocycles) =
      oW.intersectionForm.comp LinearMap.id := by
    refine QuadraticMap.ext fun φ => ?_
    show oW₀.intersectionForm (P φ) = oW.intersectionForm φ
    rw [intersectionForm_eq_cupSum hW₀, intersectionForm_eq_cupSum hfin]
    exact congrArg _ (cupSum_pullback hW₀ hfin oW₀ oW hpair.1 hdeg _ _)
  let q₀ : QuadraticForm ℝ W₀.relativeTwoCocycles := oW₀.intersectionForm
  let q : QuadraticForm ℝ W.relativeTwoCocycles := oW.intersectionForm
  have hc : q₀.comp P = q.comp LinearMap.id := hQ
  have e1 := @QuadraticForm.sigPos_eq_of_comp_eq ℝ W.relativeTwoCocycles W₀.relativeTwoCocycles
    W.relativeTwoCocycles _ _ _ _ _ _ _ _ _ _ q₀ q P LinearMap.id hsurj surjective_id hc
  have e2 := @QuadraticForm.sigNeg_eq_of_comp_eq ℝ W.relativeTwoCocycles W₀.relativeTwoCocycles
    W.relativeTwoCocycles _ _ _ _ _ _ _ _ _ _ q₀ q P LinearMap.id hsurj surjective_id hc
  show (sigPos q : ℤ) - sigNeg q = (sigPos q₀ : ℤ) - sigNeg q₀
  rw [e1, e2]

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- **A smoothing of the boundary of the image** smooths that of the complex. -/
theorem exists_isBoundarySmoothing_pullback (hπ : LeftInverse π ι)
    (hW : W.faces = Finset.image ι '' W₀.faces) (hW₀ : W₀.faces.Finite)
    {oW₀ : W₀.Orientation (n + 1)} {oW : W.Orientation (n + 1)}
    (hω : ∀ u, W₀.IsOrderedFace u → oW.toFun (ι ∘ u) = oW₀.toFun u)
    {o : Manifold.Orientation I M} {h : (W.boundary (n + 1)).space ≃ₜ M}
    (hs : oW.IsBoundarySmoothing h o) :
    ∃ h₀ : (W₀.boundary (n + 1)).space ≃ₜ M, oW₀.IsBoundarySmoothing h₀ o := by
  have hB := faces_boundary_image hπ hW (n + 1)
  have hbij : BijOn ι.toLinearMap (W₀.boundary (n + 1)).space (W.boundary (n + 1)).space := by
    rw [HandleCalculus.space_image hB]
    exact hπ.injective.injOn.bijOn_image
  have hfin₀ : (W₀.boundary (n + 1)).faces.Finite := hW₀.subset fun _ hs => hs.1
  let e := homeomorphOfLinearBijOn hfin₀ ι.toLinearMap ι.continuous hbij
  have hval : ∀ y, ((e y : (W.boundary (n + 1)).space) : E) = ι y := fun y => rfl
  have himg : ∀ {m : ℕ} {u : Fin (m + 1) → F} {K₀ : SimplicialComplex ℝ F}
      {K : SimplicialComplex ℝ E}, K.faces = Finset.image ι '' K₀.faces → K₀.IsOrderedFace u →
      K.IsOrderedFace (ι ∘ u) := fun hK hu =>
    ⟨hπ.injective.comp hu.1, by rw [← Finset.image_image, hK]; exact ⟨_, hu.2, rfl⟩⟩
  obtain ⟨hn, hs⟩ := hs
  refine ⟨e.trans h, hn, fun a u hu hau x hx => ?_⟩
  have hau' : W.IsOrderedFace (Fin.cons (ι a) (ι ∘ u) : Fin (n + 2) → E) := by
    rw [← Fin.comp_cons]
    exact himg hW hau
  have hhull : ∀ y : F, y ∈ convexHull ℝ (range u) → ι y ∈ convexHull ℝ (range (ι ∘ u)) :=
    fun y hy => by
      rw [range_comp, ← ContinuousLinearMap.coe_coe, ← LinearMap.image_convexHull]
      exact mem_image_of_mem _ hy
  obtain ⟨g, U, hU, hg, hgy, b, hb, hbo⟩ :=
    hs (ι a) (ι ∘ u) (himg hB hu) hau' (e x) (by rw [hval]; exact hhull _ hx)
  rw [hval] at hU
  refine ⟨g ∘ ι, ι ⁻¹' U, ι.continuous.continuousAt.preimage_mem_nhds hU,
    hg.comp ι.contDiff.contDiffOn fun _ h => h, fun y hy => ?_, b, fun i => (hb i).trans ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hgy (e y) ⟨by rw [hval]; exact hy.1, by rw [hval]; exact hhull _ hy.2⟩
    rw [hval] at h2
    exact ⟨h1, h2⟩
  · rw [fderiv_comp (x : F) ((hg.contDiffAt hU).differentiableAt (by simp)) ι.differentiableAt,
      ι.fderiv, ContinuousLinearMap.comp_apply, hval]
    exact congrArg (fderiv ℝ g (ι (x : F))) (map_sub ι _ _).symm
  · refine hbo.trans ?_
    rw [← hω _ hau, Fin.comp_cons]
    rfl

end Canon.ShadowRow

end
