/-
The figure of a leaf read in its lens, above and below one half of the band.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightCollarLeaf
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelChange

/-!
# The figure of an upright leaf in the lens

Read in the lens, the graph of a leaf that is moved only in the lower part of space shows the graph
of the collar above one half of the band exactly, with the tangents, and apart from it only points
of the image of the lower part.

This file is a lemma library.

## Main results

* `FurtherProofs.Orbifold.mem_bandFigure`: a strand of the collar above one half is shown.
* `FurtherProofs.Orbifold.bandFigure_cases`: no strand but these is shown off the lower part.
* `FurtherProofs.Orbifold.exists_bandCoupon`, `bandCoupon_cases`: the same for coupons.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open DefectTQFT FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace Model.openSolid)

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {g : ℕ}

section

variable {X : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface
    (atomSurface g).surface}
  {j₁ : (Model.bordism g).carrier → X.carrier}
  {j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.carrier}
  {j : X.carrier → ℝ × ℝ × ℝ} {μ : ℝ} {c : ℝ → ℝ}

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- A point read in the open handlebody is inside. -/
theorem mem_interior_of_reading
    (hg : BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface) X j₁ j₂)
    (hc : IsBandLevel g μ c) (hj₂ : ∀ z, j (j₂ z) = (bandMap hc z).1) {x : X.carrier}
    (hx : j x ∈ openRounded g) : x ∈ (𝓡∂ (2 + 1)).interior X.carrier := by
  by_contra hn
  obtain ⟨y, rfl⟩ := exists_eq_outCollar_zero (Cat := Cat) hn
  exact (bandMap_notMem_openRounded_iff hc _).2
    ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
    (mem_of_eq_of_mem ((hj₂ _).symm.trans (congrArg j (hg.outCollar_zero y))) hx)

/-- A point of the band of positive height is not on the seam. -/
theorem notMem_inCollar_zero {w : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hw : 0 < ((BordismB.cylinderDiffeomorph (atomSurface g).surface w).1 : ℝ)) :
    w ∉ (BordismB.cylinder (atomSurface g).surface).inCollar '' {p | p.1.1 0 = 0} := by
  intro hm
  obtain ⟨y, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff
    (BordismB.cylinder (atomSurface g).surface).inCollar w).1 hm
  simp [BordismB.cylinderDiffeomorph_inCollar_zero] at hw

variable {K : ℝ × ℝ × ℝ → ℂ} {n : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {h : 1 + g ≤ n} {t m : ℝ} {κ : ℝ × ℝ × ℝ → X.carrier}

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **The parametrisation by the lens inverts the reading with its differential.** -/
theorem lensInverse_spec
    (hg : BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface) X j₁ j₂)
    (hc : IsBandLevel g μ c) (hK : IsRegionChart h δ K) (ht : t < m)
    (hj₁ : ∀ x, j (j₁ x) = Model.toSpace g x) (hj₂ : ∀ z, j (j₂ z) = (bandMap hc z).1)
    (hκj : ∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier,
      j x ∈ openRounded g ∧ κ (lensPlace K t m (j x)) = x)
    (hκ : ∀ p ∈ lensPlace K t m '' openRounded g, κ p ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧
      lensPlace K t m (j (κ p)) = p) :
    (∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier, ContinuousAt j x ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (lensPlace K t m ∘ j) x) ∧
    ∀ p ∈ lensPlace K t m '' openRounded g, ∀ u,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (lensPlace K t m ∘ j) (κ p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ p u) = u := by
  set L := lensPlace K t m
  obtain ⟨hjd, hji, hjr⟩ := IsBandLevel.isBandReading hg hc hj₁ hj₂
  have hd : ∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier, ContinuousAt j x ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L ∘ j) x := fun x hx =>
    ⟨(hjd x hx).1.contMDiffAt.continuousAt,
      (((hK.contDiffOn_lensPlace t m).contDiffAt ((isOpen_openRounded g).mem_nhds
        (hκj x hx).1)).contMDiffAt.comp x (hjd x hx).1.contMDiffAt).mdifferentiableAt (by simp)⟩
  refine ⟨hd, fun p hp u => ?_⟩
  obtain ⟨hO, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
    (hK.contDiffOn_lensPlace t m) (hK.injOn_lensPlace ht) fun q hq =>
      ((LinearMap.isUnit_iff_isUnit_det _).2 (by
        have hne := (hK.det_lensPlace_neg ht hq).ne
        rw [← clm_det_eq_det3] at hne
        exact hne.isUnit) |> (Module.End.isUnit_iff _).1)
  obtain ⟨hx, hLx⟩ := hκ p hp
  set x := κ p with hxdef
  have : Nonempty X.carrier := ⟨x⟩
  have hΩ : IsOpen ((𝓡∂ (2 + 1)).interior X.carrier) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hq : invFunOn L (openRounded g) p = j x := by
    conv_lhs => rw [← hLx]
    exact (hK.injOn_lensPlace ht).leftInvOn_invFunOn (hκj x hx).1
  have hκs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ p := by
    have h₁ := (Manifold.isLocalDiffeomorphAt_invFunOn hΩ hji hx (hjd x hx).1).contMDiffAt
    rw [← hq] at h₁
    have h₂ := h₁.comp p (hinv.contDiffAt (hO.mem_nhds hp)).contMDiffAt
    refine (h₂.congr_of_eventuallyEq ?_).mdifferentiableAt (by simp)
    filter_upwards [hO.mem_nhds hp] with q hq
    obtain ⟨hy, hLy⟩ := hκ q hq
    show κ q = invFunOn j _ (invFunOn L (openRounded g) q)
    conv_rhs => rw [← hLy, (hK.injOn_lensPlace ht).leftInvOn_invFunOn (hκj _ hy).1]
    exact (hji.leftInvOn_invFunOn hy).symm
  have hid : (L ∘ j) ∘ κ =ᶠ[𝓝 p] id := by
    filter_upwards [hO.mem_nhds hp] with q hq using (hκ q hq).2
  have e := mfderiv_comp p (hd x hx).2 hκs
  rw [hid.mfderiv_eq, mfderiv_id] at e
  exact (DFunLike.congr_fun e u).symm

end

section

variable {n : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ n}
  {K : ℝ × ℝ × ℝ → ℂ} {μ : ℝ} {c : ℝ → ℝ} {t m : ℝ}
  {X : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface (atomSurface g).surface}
  {j₁ : (Model.bordism g).carrier → X.carrier}
  {j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.carrier}
  {j : X.carrier → ℝ × ℝ × ℝ} {κ : ℝ × ℝ × ℝ → X.carrier}
  {FG : BordismFigure Cat (Model.bordism g).carrier}
  {FC : BordismFigure Cat (BordismB.cylinder (atomSurface g).surface).carrier}
  {F₁ : BordismFigure Cat X.carrier}
  {ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier} {Q : Set (ℝ × ℝ × ℝ)} {F₀ : Figure Cat}

variable
  (hg : BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface) X j₁ j₂)
  (hc : IsBandLevel g μ c) (hK : IsRegionChart h δ K) (ht : t < m)
  (hj₁ : ∀ x, j (j₁ x) = Model.toSpace g x) (hj₂ : ∀ z, j (j₂ z) = (bandMap hc z).1)
  (hκj : ∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier,
    j x ∈ openRounded g ∧ κ (lensPlace K t m (j x)) = x)
  (hκ : ∀ p ∈ lensPlace K t m '' openRounded g, κ p ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧
    lensPlace K t m (j (κ p)) = p)
  (hQ : IsCompact Q) (hQP : Q ⊆ lowerPart hc)
  (hψ : ∀ x, (x ∈ (𝓡∂ (2 + 1)).interior X.carrier → j x ∉ Q) → ψ x = x)

include hQP hψ in
omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- A fixed or moved point of the lower part is read in it. -/
theorem reading_moved_mem {x : X.carrier} (hx : j x ∈ lowerPart hc) :
    j (ψ x) ∈ lowerPart hc := by
  by_cases hq : x ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧ j x ∈ Q
  · by_contra hn
    refine hn ?_
    have : ψ (ψ x) = ψ x := hψ _ fun _ hm => hn (hQP hm)
    exact (ψ.injective this).symm ▸ hx
  · rw [hψ x fun hi hm => hq ⟨hi, hm⟩]
    exact hx

include hj₂ hκ hQP hψ in
omit [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **A coupon of the collar above one half is shown.** -/
theorem exists_bandCoupon (hF₁ : F₁.2 = (FG.map j₁).2 ∪ (FC.map j₂).2)
    (hfig : (F₁.map ψ).2 = (Figure.image (𝓡∂ (2 + 1)) κ
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t m}, F₀.2) : Figure Cat)).2)
    (hpts : ∀ w₀ ∈ F₀.2, ∀ x, w₀.1 x ∈ lensPlace K t m '' openRounded g)
    {q : (unitSquare → (BordismB.cylinder (atomSurface g).surface).carrier) × Arrow Cat}
    (hq : q ∈ FC.2)
    (hh : ∀ x, 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 x)).1 : ℝ)) :
    ∃ w₀ ∈ F₀.2, w₀.2 = q.2 ∧
      IsSameCoupon (fun x => lensPlace K t m (bandMap hc (q.1 x)).1) w₀.1 := by
  obtain ⟨w₀, hw₀, e, hs⟩ := hfig.subset
    ⟨(j₂ ∘ q.1, q.2), hF₁.symm.subset (Or.inr ⟨q, hq, rfl⟩), rfl⟩
  refine ⟨w₀, hw₀, e.symm, ?_⟩
  convert (hs.comp_left (lensPlace K t m ∘ j)).symm using 1
  · funext x
    show lensPlace K t m (bandMap hc (q.1 x)).1 = lensPlace K t m (j (ψ (j₂ (q.1 x))))
    rw [hψ _ fun _ hm => absurd ((bandMap_mem_lowerPart_iff hc (q.1 x)).1 (hj₂ _ ▸ hQP hm))
      (not_lt.2 (hh x)), hj₂]
  · funext x
    exact (hκ _ (hpts w₀ hw₀ x)).2.symm

include hj₁ hj₂ hκ hQP hψ in
omit [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **Off the lower part only coupons of the collar above one half are shown.** -/
theorem bandCoupon_cases (hF₁ : F₁.2 = (FG.map j₁).2 ∪ (FC.map j₂).2)
    (hfig : (F₁.map ψ).2 = (Figure.image (𝓡∂ (2 + 1)) κ
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t m}, F₀.2) : Figure Cat)).2)
    (hFG : ∀ q ∈ FG.2, ∀ x, q.1 x ∈ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier)
    (hFC : ∀ q ∈ FC.2,
      (∀ x, ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 x)).1 : ℝ) < 1 / 2) ∨
      ∀ x, 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 x)).1 : ℝ))
    {w₀ : (unitSquare → ℝ × ℝ × ℝ) × Arrow Cat} (hw₀ : w₀ ∈ F₀.2)
    (hO : ∀ x, w₀.1 x ∈ lensPlace K t m '' openRounded g) :
    (∀ x, w₀.1 x ∈ lensPlace K t m '' lowerPart hc) ∨ ∃ q ∈ FC.2, w₀.2 = q.2 ∧
      (∀ x, 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 x)).1 : ℝ)) ∧
      IsSameCoupon (fun x => lensPlace K t m (bandMap hc (q.1 x)).1) w₀.1 := by
  obtain ⟨u, hu, e⟩ := hfig.symm.subset (show (κ ∘ w₀.1, w₀.2) ∈ _ from
    ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have hread : ∀ x, lensPlace K t m (j (ψ (u.1 x))) = w₀.1 x := fun x => by
    rw [show ψ (u.1 x) = κ (w₀.1 x) from congrFun e₁ x]
    exact (hκ _ (hO x)).2
  have hlow : (∀ x, j (u.1 x) ∈ lowerPart hc) → ∀ x, w₀.1 x ∈ lensPlace K t m '' lowerPart hc :=
    fun h x => ⟨_, reading_moved_mem hc hQP hψ (h x), hread x⟩
  rcases hF₁.subset hu with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact .inl (hlow fun x => by
      show j (j₁ (q.1 x)) ∈ _
      rw [hj₁]
      exact toSpace_mem_lowerPart hc (hFG q hq x))
  rcases hFC q hq with hb | hb
  · exact .inl (hlow fun x => by
      show j (j₂ (q.1 x)) ∈ _
      rw [hj₂]
      exact (bandMap_mem_lowerPart_iff hc _).2 (hb x))
  refine .inr ⟨q, hq, e₂.symm, hb, ?_⟩
  rw [show w₀.1 = fun x => lensPlace K t m (bandMap hc (q.1 x)).1 from funext fun x => by
    rw [← hread x]
    show lensPlace K t m (j (ψ (j₂ (q.1 x)))) = _
    rw [hψ _ fun _ hm => absurd
      ((bandMap_mem_lowerPart_iff hc (q.1 x)).1 (hj₂ _ ▸ hQP hm)) (not_lt.2 (hb x)), hj₂]]
  exact IsSameCoupon.refl _

include hg hj₁ hj₂ hκj hκ hQP hψ in
omit [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **Off the lower part only strands of the collar above one half are shown.** -/
theorem bandFigure_cases
    (hF₁ : {z ∈ F₁.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
      (FG.map j₁).1 ∪ (FC.map j₂).1)
    (hfig : (F₁.map ψ).1 = (Figure.image (𝓡∂ (2 + 1)) κ
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t m}, F₀.2) : Figure Cat)).1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat} (hz : z ∈ F₀.1)
    (hzt : z.1.2.2 ∈ Ioo t m) (hzO : z.1 ∈ lensPlace K t m '' openRounded g) :
    z.1 ∈ lensPlace K t m '' lowerPart hc ∨ ∃ s ∈ FC.1,
      1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) ∧
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) < 1 ∧
      lensPlace K t m (bandMap hc s.1).1 = z.1 := by
  obtain ⟨hxi, hLx⟩ := hκ z.1 hzO
  by_cases hlow : j (κ z.1) ∈ lowerPart hc
  · exact .inl ⟨_, hlow, hLx⟩
  obtain ⟨s, hs, e⟩ := hfig.symm.subset (mem_image_of_mem (fun z => (⟨κ z.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ z.1 z.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : X.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat))
    (show z ∈ {z ∈ F₀.1 | z.1.2.2 ∈ Ioo t m} from ⟨hz, hzt⟩))
  have hp : ψ s.1 = κ z.1 := congrArg Sigma.fst e
  have hs1 : j s.1 ∉ lowerPart hc := fun hm =>
    hlow (hp ▸ reading_moved_mem hc hQP hψ hm)
  have hfix : ψ s.1 = s.1 := hψ _ fun _ hm => hs1 (hQP hm)
  rw [hfix] at hp
  have hxR : j s.1 ∈ openRounded g := hp ▸ (hκj _ hxi).1
  -- the point is over the band from one half on
  obtain ⟨w, hw⟩ : ∃ w, j₂ w = s.1 := by
    rcases hg.range_union.symm.subset (mem_univ s.1) with ⟨u, hu⟩ | hu
    · have hub : u ∉ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier := fun hi =>
        hs1 (by rw [← hu, hj₁]; exact toSpace_mem_lowerPart hc hi)
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not,
        (Model.bordism g).boundary_eq] at hub
      rcases hub with ⟨⟨-, p⟩, -⟩ | hub
      · exact isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 2).carrier) p
      · obtain ⟨y, hy⟩ := (Manifold.mem_image_halfLine_zero_iff
          (Model.bordism g).outCollar u).1 hub
        exact ⟨_, ((hg.eq_iff _ _).2 ⟨y, hy, rfl⟩).symm.trans hu⟩
    · exact hu
  have hh : 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface w).1 : ℝ) :=
    not_lt.1 fun hlt =>
    hs1 (by rw [← hw, hj₂]; exact (bandMap_mem_lowerPart_iff hc w).2 hlt)
  have hh' : ((BordismB.cylinderDiffeomorph (atomSurface g).surface w).1 : ℝ) < 1 := by
    refine (BordismB.cylinderDiffeomorph (atomSurface g).surface w).1.2.2.lt_of_ne fun he => ?_
    exact (bandMap_notMem_openRounded_iff hc w).2 he (by rwa [← hj₂, hw])
  have hns : s.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd) := by
    rintro ⟨y, ey⟩
    obtain ⟨y', -, e'⟩ := (hg.eq_iff _ _).1 (ey.trans hw.symm)
    subst e'
    exact (notMem_inCollar_zero (lt_of_lt_of_le one_half_pos hh) ⟨(Manifold.halfLineMk 0, y'),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩).elim
  rcases hF₁.subset ⟨hs, hns⟩ with ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨y', -, e'⟩ := (hg.eq_iff _ _).1 (show j₁ a.1 = j₂ w from hw.symm)
    subst e'
    exact (notMem_inCollar_zero (lt_of_lt_of_le one_half_pos hh) ⟨(Manifold.halfLineMk 0, y'),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩).elim
  · obtain rfl : w = a.1 := hg.injective_right hw
    refine .inr ⟨a, ha, hh, hh', ?_⟩
    rw [← hj₂, show j₂ a.1 = κ z.1 from hp, hLx]

include hg hK ht hj₁ hj₂ hκj hκ hQ hQP hψ in
omit [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **A strand of the collar above one half is shown with its tangents.** -/
theorem mem_bandFigure
    (hF₁ : {z ∈ F₁.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
      (FG.map j₁).1 ∪ (FC.map j₂).1)
    (hfig : (F₁.map ψ).1 = (Figure.image (𝓡∂ (2 + 1)) κ
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t m}, F₀.2) : Figure Cat)).1)
    (hpts : ∀ z ∈ F₀.1, z.1.2.2 ∈ Ioo t m → z.1 ∈ lensPlace K t m '' openRounded g)
    {w : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hw : 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface w).1 : ℝ))
    (hw' : ((BordismB.cylinderDiffeomorph (atomSurface g).surface w).1 : ℝ) < 1)
    {v ν : TangentSpace (𝓡∂ (2 + 1)) w} {col : Cat}
    (hmem : (⟨w, v, ν, col⟩ : Σ x : (BordismB.cylinder (atomSurface g).surface).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) ∈ FC.1) :
    let B := fun z => lensPlace K t m (bandMap hc z).1
    ((B w, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B w v,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B w ν, col) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat) ∈ F₀.1 ∧
      (B w).2.2 ∈ Ioo t m := by
  intro B
  obtain ⟨hd, hinv⟩ := lensInverse_spec hg hc hK ht hj₁ hj₂ hκj hκ
  set L := lensPlace K t m
  have hin : (bandMap hc w).1 ∈ openRounded g := by
    by_contra hn
    linarith [(bandMap_notMem_openRounded_iff hc w).1 hn]
  have hxi : j₂ w ∈ (𝓡∂ (2 + 1)).interior X.carrier :=
    mem_interior_of_reading hg hc hj₂ (hj₂ w ▸ hin)
  have hxQ : j (j₂ w) ∉ Q := fun hq => absurd
    ((bandMap_mem_lowerPart_iff hc w).1 (hj₂ w ▸ hQP hq)) (not_lt.2 hw)
  have hfix : ∀ᶠ x in 𝓝 (j₂ w), ψ x = x := by
    filter_upwards [(hd _ hxi).1.preimage_mem_nhds (hQ.isClosed.isOpen_compl.mem_nhds hxQ)]
      with x hx using hψ x fun _ => hx
  have hseam : j₂ w ∉ range (j₁ ∘ (Model.bordism g).outEnd) := by
    rintro ⟨y, e⟩
    obtain ⟨y', -, e'⟩ := (hg.eq_iff _ _).1 e
    subst e'
    exact notMem_inCollar_zero (lt_of_lt_of_le one_half_pos hw) ⟨(Manifold.halfLineMk 0, y'),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have h1 : (⟨j₂ w, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w v,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w ν, col⟩ : Σ x : X.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) ∈ F₁.1 :=
    (hF₁.symm.subset (Or.inr ⟨_, hmem, rfl⟩)).1
  obtain ⟨z, ⟨hz, hzt⟩, e⟩ := hfig.subset (mem_image_of_mem (fun z => (⟨ψ z.1,
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : X.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat)) h1)
  have hzO := hpts z hz hzt
  let Rd : (Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat := fun s =>
    (L (j s.1), mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L ∘ j) s.1 s.2.1,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L ∘ j) s.1 s.2.2.1, s.2.2.2)
  have e' := congrArg Rd e
  have hj₂d : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w :=
    (hg.isLocalDiffeomorphAt_right w (notMem_inCollar_zero (by linarith))).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ (j₂ w) :=
    ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B w =
      ((mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L ∘ j) (ψ (j₂ w))).comp
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ (j₂ w))).comp
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w) := by
    have hev : B =ᶠ[𝓝 w] ((L ∘ j) ∘ ψ) ∘ j₂ := by
      filter_upwards [hg.continuous_right.continuousAt.preimage_mem_nhds hfix] with y hy
      show L (bandMap hc y).1 = L (j (ψ (j₂ y)))
      rw [show ψ (j₂ y) = j₂ y from hy, hj₂]
    have hLψ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L ∘ j) (ψ (j₂ w)) :=
      (hd _ (by rw [hfix.self_of_nhds]; exact hxi)).2
    rw [hev.mfderiv_eq, mfderiv_comp w (hLψ.comp _ hψd) hj₂d, mfderiv_comp _ hLψ hψd]
  have hpt : L (j (ψ (j₂ w))) = B w := by rw [hfix.self_of_nhds, hj₂]
  have hze : z = ((B w, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B w v,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B w ν, col) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat) := by
    rw [hcomp]
    exact Prod.ext (((hκ z.1 hzO).2.symm.trans (congrArg Prod.fst e')).trans hpt)
      (Prod.ext ((hinv z.1 hzO z.2.1).symm.trans (congrArg (·.2.1) e'))
        (Prod.ext ((hinv z.1 hzO z.2.2.1).symm.trans (congrArg (·.2.2.1) e'))
          (congrArg (·.2.2.2) e' :)))
  exact ⟨hze ▸ hz, show (B w).2.2 ∈ Ioo t m by rw [hze] at hzt; exact hzt⟩

end

end FurtherProofs.Orbifold

end
