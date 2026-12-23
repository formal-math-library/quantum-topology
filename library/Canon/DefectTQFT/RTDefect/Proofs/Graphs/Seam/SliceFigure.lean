/-
Figures of ribbons in the slice of a sheet.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.FieldTheoryResults.RTDefect.CurveFigure

/-!
# Figures of ribbons in the slice

The figure of a ribbon in the slice, framed vertically, is known from its core and the velocities
of the core.  A map placing the sheet times the line carries it to the figure of a framed curve.

## Main definitions

* `FieldTheoryResults.RTDefect.coreVel`: the velocity of a core.
* `FieldTheoryResults.RTDefect.sliceFigure`: the figure of a core with velocities over a set of parameters.

## Main results

* `FieldTheoryResults.RTDefect.strandFigure_eq_iUnion_sliceFigure`: the figure of a network in the slice.
* `FieldTheoryResults.RTDefect.pushFigure_sliceFigure`: its image.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory DefectTQFT.FRS
open RibbonGraphB (IsSameCoupon unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Curves

variable {C : Type u} {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a core over the unit interval. -/
def coreVel (f : ℝ → X) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ)

/-- The figure in the slice of the core `f` with the velocities `v` and the vertical framing. -/
def sliceFigure (f : ℝ → X) (v : ℝ → EuclideanSpace ℝ (Fin 2)) (col : C) (J : Set ℝ) :
    Set (Σ x : X × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ s ∈ J, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨(f s, 0), a • ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      b • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + c • ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      col⟩}

variable {f : ℝ → X} {v : ℝ → EuclideanSpace ℝ (Fin 2)} {col : C} {J : Set ℝ}

/-- A point of the figure is a point of the core in the slice. -/
theorem fst_mem_of_mem_sliceFigure {z : Σ x : X × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C} (hz : z ∈ sliceFigure f v col J) :
    ∃ s ∈ J, z.1 = (f s, 0) := by
  obtain ⟨s, hs, -, -, -, -, -, rfl⟩ := hz
  exact ⟨s, hs, rfl⟩

/-- The figure over a union of parameters. -/
theorem sliceFigure_union (J' : Set ℝ) :
    sliceFigure f v col (J ∪ J') = sliceFigure f v col J ∪ sliceFigure f v col J' := by
  ext z
  simp only [sliceFigure, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- A point of the core gives a point of the figure. -/
theorem mem_sliceFigure {s : ℝ} (hs : s ∈ J) :
    (⟨(f s, 0), ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ), col⟩ : Σ x : X × ℝ,
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈
      sliceFigure f v col J :=
  ⟨s, hs, 1, one_pos, 1, one_pos, 0,
    sigma_figure_ext (E := EuclideanSpace ℝ (Fin 2) × ℝ) rfl (one_smul ℝ _).symm (by simp) col⟩

/-- Cores which run through one another in one direction have one figure. -/
theorem sliceFigure_reparam {g : ℝ → X} {w : ℝ → EuclideanSpace ℝ (Fin 2)} {σ : ℝ → ℝ}
    (hp : ∀ s ∈ J, f s = g (σ s)) (hv : ∀ s ∈ J, ∃ d > (0 : ℝ), v s = d • w (σ s)) :
    sliceFigure f v col J = sliceFigure g w col (σ '' J) := by
  have hd : ∀ s ∈ J, ∃ d > (0 : ℝ), ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      d • (w (σ s), 0) := fun s hs => by
    obtain ⟨d, hd, e⟩ := hv s hs
    exact ⟨d, hd, by rw [Prod.smul_mk, smul_zero, e]⟩
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd', e⟩ := hd s hs
    refine ⟨σ s, mem_image_of_mem σ hs, a * d, mul_pos ha hd', b, hb, c * d,
      sigma_figure_ext (E := EuclideanSpace ℝ (Fin 2) × ℝ) (by rw [hp s hs]) ?_ ?_ col⟩
    · rw [e, smul_smul]
    · rw [e, smul_smul]
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd', e⟩ := hd s hs
    refine ⟨s, hs, a / d, div_pos ha hd', b, hb, c / d,
      sigma_figure_ext (E := EuclideanSpace ℝ (Fin 2) × ℝ) (by rw [hp s hs]) ?_ ?_ col⟩
    · rw [e, smul_smul, div_mul_cancel₀ _ hd'.ne']
    · rw [e, smul_smul, div_mul_cancel₀ _ hd'.ne']

/-- Cores over parameters which correspond with velocities of one sign have one figure. -/
theorem sliceFigure_eq_of_forall {g : ℝ → X} {w : ℝ → EuclideanSpace ℝ (Fin 2)} {J' : Set ℝ}
    (h : ∀ s ∈ J, ∃ t ∈ J', g t = f s ∧ ∃ d > (0 : ℝ), v s = d • w t)
    (h' : ∀ t ∈ J', ∃ s ∈ J, g t = f s ∧ ∃ d > (0 : ℝ), v s = d • w t) :
    sliceFigure f v col J = sliceFigure g w col J' := by
  choose σ hσ hp hv using h
  classical
  set σ' : ℝ → ℝ := fun s => if hs : s ∈ J then σ s hs else s
  refine (sliceFigure_reparam (g := g) (w := w) (σ := σ') (fun s hs => ?_) fun s hs => ?_).trans ?_
  · simp only [σ', dif_pos hs]
    exact (hp s hs).symm
  · simp only [σ', dif_pos hs]
    exact hv s hs
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨_, ⟨s, hs, rfl⟩, hz⟩
    exact ⟨σ' s, by simp only [σ', dif_pos hs]; exact hσ s hs, hz⟩
  · rintro z ⟨t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨s, hs, e, d, hd, ev⟩ := h' t ht
    obtain ⟨d', hd', ev'⟩ := hv s hs
    refine ⟨σ' s, mem_image_of_mem σ' hs, a * (d' / d), mul_pos ha (div_pos hd' hd), b, hb,
      c * (d' / d), sigma_figure_ext (E := EuclideanSpace ℝ (Fin 2) × ℝ) ?_ ?_ ?_ col⟩
    · simp only [σ', dif_pos hs]
      rw [hp s hs, e]
    all_goals
      simp only [σ', dif_pos hs]
      have hw : w t = (d' / d) • w (σ s hs) := by
        rw [div_eq_inv_mul, ← smul_smul, ← ev', ev, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      simp only [hw, smul_smul, Prod.smul_mk, smul_zero]

/-- The figure of a core in the image of the sheet. -/
theorem pushFigure_prodMap_sliceFigure {g : X → X'}
    (hg : ∀ s ∈ J, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g (f s)) :
    pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map g id)
        (sliceFigure f v col J) =
      sliceFigure (g ∘ f) (fun s => mfderiv (𝓡∂ 2) (𝓡∂ 2) g (f s) (v s)) col J := by
  have hd : ∀ s ∈ J, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map g id)
      (f s, (0 : ℝ)) = (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (f s)).prodMap (ContinuousLinearMap.id ℝ ℝ) :=
    fun s hs => by
      rw [mfderiv_prodMap (hg s hs) mdifferentiableAt_id]
      exact congrArg _ mfderiv_id
  have key : ∀ s ∈ J, ∀ a b c : ℝ,
      (⟨(g (f s), 0), mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map g id)
          (f s, (0 : ℝ)) (a • ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)),
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map g id) (f s, (0 : ℝ))
          (b • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
            c • ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)), col⟩ :
          Σ x : X' × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) =
      ⟨(g (f s), 0),
        a • ((mfderiv (𝓡∂ 2) (𝓡∂ 2) g (f s) (v s), 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
        b • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
          c • ((mfderiv (𝓡∂ 2) (𝓡∂ 2) g (f s) (v s), 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
        col⟩ := fun s hs a b c => by
    rw [hd s hs]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) g (f s)
    refine sigma_figure_ext (E := EuclideanSpace ℝ (Fin 2) × ℝ) rfl ?_ ?_ col
    · show (L (a • v s), a • (0 : ℝ)) = a • (L (v s), (0 : ℝ))
      simp
    · show (L (b • (0 : EuclideanSpace ℝ (Fin 2)) + c • v s), b • (1 : ℝ) + c • (0 : ℝ)) =
        b • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + c • (L (v s), (0 : ℝ))
      simp
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, c, key s hs a b c⟩
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, key s hs a b c⟩

/-- **A map of the sheet times the line carries the figure of a core to that of a framed curve**
when it carries the core to the curve and the vertical to the framing. -/
theorem pushFigure_sliceFigure {Φ : X × ℝ → M} {γ : ℝ → M} {w' : ℝ → E}
    (hf : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f s ∧ v s = curveVel (𝓡∂ 2) f s)
    (hΦ : ∀ s ∈ J, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I Φ (f s, 0))
    (hγ : ∀ s ∈ J, (fun u => Φ (f u, 0)) =ᶠ[𝓝 s] γ)
    (hw : ∀ s ∈ J, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I Φ (f s, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : E) = w' s) :
    pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I Φ (sliceFigure f v col J) =
      curveFigure I γ w' col J := by
  have hv : ∀ s ∈ J, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I Φ (f s, 0)
      ((v s, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) : E) = curveVel I γ s := fun s hs => by
    obtain ⟨hd, e⟩ := hf s hs
    have h := (hd.hasMFDerivAt.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) s))
    have hc := (hΦ s hs).hasMFDerivAt.comp (f := fun u => (f u, (0 : ℝ))) s h
    rw [curveVel, ← (hγ s hs).mfderiv_eq]
    refine Eq.trans ?_ (congrArg (fun L : ℝ →L[ℝ] E => L 1) hc.mfderiv.symm)
    rw [e]
    rfl
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] E := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I Φ (f s, 0)
    refine ⟨s, hs, a, ha, b, hb, c,
      sigma_figure_ext (E := E) (hγ s hs).self_of_nhds ?_ ?_ col⟩
    · show L (a • _) = _
      rw [map_smul, show L (v s, 0) = _ from hv s hs]
    · show L (b • _ + c • _) = _
      rw [map_add, map_smul, map_smul, show L (v s, 0) = _ from hv s hs,
        show L (0, 1) = _ from hw s hs]
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] E := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I Φ (f s, 0)
    refine ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩,
      sigma_figure_ext (E := E) (hγ s hs).self_of_nhds ?_ ?_ col⟩
    · show L (a • _) = _
      rw [map_smul, show L (v s, 0) = _ from hv s hs]
    · show L (b • _ + c • _) = _
      rw [map_add, map_smul, map_smul, show L (v s, 0) = _ from hv s hs,
        show L (0, 1) = _ from hw s hs]

end Curves

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- A point is inside exactly where the height of a double is positive. -/
theorem height_pos_iff (D : Double X) (x : X.carrier) :
    0 < D.height x ↔ x ∈ (𝓡∂ 2).interior X.carrier := by
  rw [(D.isBoundaryDefining.nonneg x).lt_iff_ne, ne_comm, Ne, D.isBoundaryDefining.eq_zero_iff,
    ← (𝓡∂ 2).compl_boundary, mem_compl_iff]

/-- **The figure of a network in the slice, framed vertically.** -/
theorem strandFigure_eq_iUnion_sliceFigure {N : Network X}
    (hs : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0)
    (hv : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, N.framing r s = (0, 1)) (D : Double X) :
    N.strandFigure D.height = ⋃ r, sliceFigure (fun s => (N.strand r s).1)
      (coreVel fun s => (N.strand r s).1)
      (N.colouring.ribbon r)
      {s ∈ Icc (0 : ℝ) 1 | (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier} := by
  have heq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, N.strand r s = ((N.strand r s).1, (0 : ℝ)) :=
    fun r s h => Prod.ext rfl (hs r s h)
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (curveVelocity (N.strand r) s :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (N.strand r u).1) (Icc 0 1) s 1 :
        EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
    intro r s h
    refine Eq.trans ?_ (curveVelocity_slice h
      (((contMDiff_fst.comp_contMDiffOn (N.strand_contMDiffOn r)) s h).mdifferentiableWithinAt
        (by simp)))
    unfold curveVelocity
    rw [mfderivWithin_congr (f₁ := N.strand r) (fun u hu => heq r u hu) (heq r s h)]
    rfl
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨r, s, hs', hlt, a, ha, b, hb, c, rfl⟩
    rw [hs r s hs', zero_pow two_ne_zero, height_pos_iff] at hlt
    exact ⟨r, s, ⟨hs', hlt⟩, a, ha, b, hb, c, sigma_figure_ext
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (heq r s hs') (congrArg (a • ·) (hvel r s hs'))
      (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin 2) × ℝ => b • p + c • q) (hv r s hs')
        (hvel r s hs')) _⟩
  · rintro ⟨r, s, ⟨hs', hin⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨r, s, hs', ?_, a, ha, b, hb, c, sigma_figure_ext
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (heq r s hs').symm
      (congrArg (a • ·) (hvel r s hs').symm)
      (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin 2) × ℝ => b • p + c • q) (hv r s hs').symm
        (hvel r s hs').symm) _⟩
    rwa [hs r s hs', zero_pow two_ne_zero, height_pos_iff]

/-- The coupons of a network under a map are the images of its squares, with all their
parametrisations. -/
theorem image_couponFigure {Z : Type*} (N : Network X) (Φ : X.carrier × ℝ → Z) :
    (fun w => (Φ ∘ w.1, w.2)) '' N.couponFigure =
      ⋃ c, {w : (unitSquare → Z) × Arrow C | w.2 = Arrow.mk (N.colouring.coupon c) ∧
        IsSameCoupon (fun q => Φ (N.plaque c (q : ℝ × ℝ), (0 : ℝ))) w.1} := by
  ext ⟨w, m⟩
  simp only [mem_iUnion]
  constructor
  · rintro ⟨w₀, ⟨c, hm, hs⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨c, hm, IsSameCoupon.comp_left hs Φ⟩
  · rintro ⟨c, hm, ρ, hρ, hb, hmon⟩
    exact ⟨(fun q => (N.plaque c (ρ q : ℝ × ℝ), (0 : ℝ)), m), ⟨c, hm, ρ, fun q => rfl, hb, hmon⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩

end FieldTheoryResults.RTDefect

end
