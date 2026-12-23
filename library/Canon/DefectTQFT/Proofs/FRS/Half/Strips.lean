/-
Networks with upright strips in one column chart whose drawings have one value give one vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Ends
import Canon.DefectTQFT.Proofs.FRS.Cube.PieceFigure
import Canon.DefectTQFT.Proofs.FRS.DrawingSubstitution
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Strips in one column chart

Two networks which show upright strips in a column chart and agree off its open square give the
lines the same colours and directions and share, in a filling, the figure off the column: they
differ there by two drawings between the places of the lines, so drawings with one value give one
vector.

## Main results

* `DefectTQFT.FRS.exists_spaceChart`: the space chart over a column chart in a filling.
* `DefectTQFT.FRS.exists_rest`: the common figure off the column.
* `DefectTQFT.FRS.fillingVector_eq_of_stripPart`: strips in one chart.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold
open RibbonGraphB (Figure Boundary Diagram unitSquare openSquare spaceOrientation spaceCoord)
open DGGPR.Spanning (column columnSlab)
open LatticeConjectures.Skein (IsSpaceChart)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Chart

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The map of space of a column chart preserves the orientation. -/
theorem preservesAt_columnMap (Γ : ColumnChart X) {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ × ℝ}
    (hp : p.2 ∈ Γ.dom) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) (columnMap Γ δ) p := by
  set P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) with hP
  set ψ : ℝ × ℝ × ℝ → X.carrier × ℝ := fun q => (Γ (q.1, q.2.1), δ * (2 * q.2.2 - 1)) with hψ
  have hq : ((P p).1, (P p).2.1) = p.2 := rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun q : ℝ × ℝ × ℝ => Γ (q.1, q.2.1)) (P p)
      ((Γ.diff p.2).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) :=
    (hq ▸ (Γ.mdifferentiableAt hp).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ ((P p).1, (P p).2.1) (Γ.diff p.2)).comp (P p)
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.hasMFDerivAt)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ × ℝ => δ * (2 * q.2.2 - 1)) (P p)
      (δ • ((2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) :=
    (((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).const_mul (2 : ℝ)).sub_const 1
        |>.const_mul δ).hasMFDerivAt
  have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (P p) v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (Γ.diff p.2 (v.1, v.2.1), δ * (2 * v.2.2)) := fun v => by
    rw [hψ, (h1.prodMk h2).mfderiv]
    rfl
  have hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) ψ (P p) := by
    refine preservesAt_slab (u := Γ.diff p.2 (1, 0)) (v := Γ.diff p.2 (0, 1)) (a := 0) (b := 0)
      (β := 2 * δ) ?_ (by linarith) ?_ ?_ ?_
    · exact Γ.positive p.2 hp
    · exact (hd _).trans (by simp; rfl)
    · exact (hd _).trans (by simp; rfl)
    · exact (hd _).trans (by simp [Prod.mk_zero_zero, mul_comm]; rfl)
  have hdet : 0 < (fderiv ℝ P p).det := by
    rw [P.fderiv]
    show 0 < LinearMap.det (P : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    rw [← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hP, spaceCoord]
  exact hψo.comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos spaceOrientation hdet)
    (h1.prodMk h2).mdifferentiableAt P.differentiableAt.mdifferentiableAt

omit [RightRigidCategory C] in
/-- A positive embedding of space into the inside of the connecting manifold is lifted to a space
chart of a filling. -/
theorem exists_spaceChart_of_embedding (he : D.IsConnectingManifold W e)
    {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ} {U : Set (ℝ × ℝ × ℝ)} (hUo : IsOpen U) (hUn : U.Nonempty)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ U) (hinj : InjOn Φ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) Φ p)
    (hin : ∀ p ∈ U, (Φ p).2 ^ 2 < D.height (Φ p).1) :
    ∃ χ : ℝ × ℝ × ℝ → W.carrier, IsSpaceChart W.orientation χ U ∧
      ∀ p ∈ U, e (χ p) = Φ p ∧ (𝓡∂ (2 + 1)).IsInteriorPoint (χ p) := by
  have hlift : ∀ p ∈ U, ∃ z, e z = Φ p := fun p hp => by
    have : Φ p ∈ {q : X.carrier × ℝ | q.2 ^ 2 ≤ D.height q.1} := (hin p hp).le
    rwa [← he.range_eq] at this
  have : Nonempty W.carrier := ⟨(hlift _ hUn.some_mem).choose⟩
  set χ : ℝ × ℝ × ℝ → W.carrier := fun p => invFun e (Φ p) with hχ
  have hχe : ∀ p ∈ U, e (χ p) = Φ p := fun p hp => invFun_eq (hlift p hp)
  have hint : ∀ p ∈ U, (𝓡∂ (2 + 1)).IsInteriorPoint (χ p) := fun p hp =>
    he.isInteriorPoint_of_sq_lt (by rw [hχe p hp]; exact hin p hp)
  have hcm : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ p := fun p hp =>
    hc.contMDiffAt (hUo.mem_nhds hp)
  have hs : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ p := fun p hp => by
    have hloc := IsFitted.isLocalDiffeomorphAt_of_interior he (hint p hp)
    have hsrc : hloc.localInverse.source ∈ 𝓝 (Φ p) :=
      hχe p hp ▸ hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
    refine ((hloc.localInverse.contMDiffOn_toFun.contMDiffAt hsrc).comp p
      (hcm p hp)).congr_of_eventuallyEq ?_
    filter_upwards [(hcm p hp).continuousAt.preimage_mem_nhds hsrc, hUo.mem_nhds hp] with q hq hqU
    exact he.injective ((hχe q hqU).trans (hloc.localInverse_right_inv hq).symm)
  refine ⟨χ, ⟨hUo, fun p hp => (hs p hp).contMDiffWithinAt, fun p hp q hq hpq => ?_,
    fun p hp => ?_⟩, fun p hp => ⟨hχe p hp, hint p hp⟩⟩
  · exact hinj hp hq (by rw [← hχe p hp, ← hχe q hq, hpq])
  · have hev : (e ∘ χ) =ᶠ[𝓝 p] Φ :=
      eventually_of_mem (hUo.mem_nhds hp) fun q hq => hχe q hq
    have hp' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (X.orientation.prod realLine) (e ∘ χ) p :=
      (hpos p hp).congr_of_eventuallyEq hev.symm
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p) := by
      obtain ⟨L, hL, -⟩ := hp'
      rw [mfderiv_comp p (he.contMDiff.mdifferentiableAt (by simp))
        ((hs p hp).mdifferentiableAt (by simp))] at hL
      refine (Bijective.of_comp_iff' (he.bijective_mfderiv (χ p)) _).1 ?_
      exact (congrArg Bijective (funext hL)).mp L.bijective
    refine ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).preservesAt_or_neg
      W.orientation hbij).resolve_right fun hneg => ?_
    exact hp'.not_neg ((Orientation.preservesAt_neg_neg_iff.2 (he.preserves (χ p))).comp hneg
      (he.contMDiff.mdifferentiableAt (by simp)) ((hs p hp).mdifferentiableAt (by simp)))

omit [RightRigidCategory C] in
/-- **The space chart over a column chart in a connecting manifold.** -/
theorem exists_spaceChart (he : D.IsConnectingManifold W e) (Γ : ColumnChart X) {δ : ℝ}
    (hδ : 0 < δ) (hδh : ∀ q ∈ columnRect, δ ^ 2 < D.height (Γ q)) :
    ∃ (χ : ℝ × ℝ × ℝ → W.carrier) (U : Set (ℝ × ℝ × ℝ)), IsSpaceChart W.orientation χ U ∧
      column ⊆ U ∧ ∀ p ∈ U, p.2 ∈ Γ.dom ∧ e (χ p) = columnMap Γ δ p ∧
        (𝓡∂ (2 + 1)).IsInteriorPoint (χ p) := by
  set U : Set (ℝ × ℝ × ℝ) :=
    {p | p.2 ∈ Γ.dom} ∩ {p | (δ * (2 * p.1 - 1)) ^ 2 < D.height (Γ p.2)} with hU
  have hΓc : ContinuousOn (fun p : ℝ × ℝ × ℝ => Γ p.2) {p | p.2 ∈ Γ.dom} :=
    Γ.contMDiffOn.continuousOn.comp continuous_snd.continuousOn fun p hp => hp
  have hdo : IsOpen {p : ℝ × ℝ × ℝ | p.2 ∈ Γ.dom} := Γ.isOpen_dom.preimage continuous_snd
  have hUo : IsOpen U := by
    have hc : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => D.height (Γ p.2) - (δ * (2 * p.1 - 1)) ^ 2) {p | p.2 ∈ Γ.dom} :=
      ((D.isBoundaryDefining.contMDiff.continuous.comp_continuousOn hΓc)).sub
        (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (δ * (2 * p.1 - 1)) ^ 2).continuousOn
    convert hc.isOpen_inter_preimage hdo (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext p
    simp [hU]
  have hcol : column ⊆ U := fun p hp => by
    have hR : p.2 ∈ columnRect := ⟨hp.1.2, hp.2⟩
    refine ⟨Γ.rect_subset hR, lt_of_le_of_lt ?_ (hδh p.2 hR)⟩
    have h1 : |δ * (2 * p.1 - 1)| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩)
    exact sq_le_sq.2 (h1.trans (le_abs_self δ))
  obtain ⟨χ, hχ, hχe⟩ := exists_spaceChart_of_embedding he hUo
    ⟨_, hcol (show ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ column from
      ⟨⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, by norm_num, zero_le_two⟩)⟩
    (fun p hp => (((Γ.contMDiffOn.contMDiffAt (Γ.isOpen_dom.mem_nhds hp.1)).comp p
      contDiff_snd.contMDiff.contMDiffAt).prodMk
        ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          δ * (2 * p.1 - 1)).contMDiff.contMDiffAt)).contMDiffWithinAt)
    (fun p hp q hq h => Prod.ext (by linarith [mul_left_cancel₀ hδ.ne' (congrArg Prod.snd h)])
      (Γ.injOn hp.1 hq.1 (congrArg Prod.fst h)))
    (fun p hp => preservesAt_columnMap Γ hδ hp.1) (fun p hp => hp.2)
  exact ⟨χ, U, hχ, hcol, fun p hp => ⟨hp.1, hχe p hp⟩⟩

/-- The figure in `X × ℝ` which a map reads from a figure of a bordism. -/
def readFigure (e : W.carrier → X.carrier × ℝ) (T : BordismFigure C W.carrier) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
    Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  ((fun z => ⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩) '' T.1,
    (fun w => (e ∘ w.1, w.2)) '' T.2)

omit [RightRigidCategory C] in
/-- A connecting manifold reads figures injectively. -/
theorem readFigure_injective (he : D.IsConnectingManifold W e) :
    Function.Injective (readFigure (C := C) e) := by
  intro T T' h
  refine Prod.ext (Function.Injective.image_injective ?_ (congrArg Prod.fst h))
    (Function.Injective.image_injective ?_ (congrArg Prod.snd h))
  · rintro ⟨z, a, b, c⟩ ⟨z', a', b', c'⟩ hzz
    have hz : z = z' := he.injective (congrArg Sigma.fst hzz)
    subst hz
    have hp := eq_of_heq (Sigma.mk.inj_iff.1 hzz).2
    simp only [Prod.mk.injEq] at hp
    rw [(he.bijective_mfderiv z).injective hp.1, (he.bijective_mfderiv z).injective hp.2.1, hp.2.2]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
    exact Prod.ext (he.injective.comp_left h₁) h₂

omit [RightRigidCategory C] in
/-- A figure pushed by a diffeomorphism over the readings is read alike. -/
theorem readFigure_map {W' : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e' : W'.carrier → X.carrier × ℝ} (he' : D.IsConnectingManifold W' e')
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : ∀ z, e' (ψ z) = e z)
    (T : BordismFigure C W.carrier) : readFigure e' (T.map ψ) = readFigure e T := by
  have hchain : ∀ (z : W.carrier) (v : TangentSpace (𝓡∂ (2 + 1)) z),
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' (ψ z)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z v) =
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z v := fun z v => by
    rw [show e = e' ∘ ψ from (funext hψ).symm, mfderiv_comp z
      (he'.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) z)]
    rfl
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' T.1) = _ '' T.1
    rw [image_image]
    exact image_congr fun z _ =>
      Network.figurePoint_ext (hψ z.1) (hchain z.1 z.2.1) (hchain z.1 z.2.2.1)
  · show _ '' (_ '' T.2) = _ '' T.2
    rw [image_image]
    exact image_congr fun w _ => Prod.ext (funext fun q => hψ (w.1 q)) rfl

omit [RightRigidCategory C] in
/-- The image of a figure in a space chart is read as its image under the composite. -/
theorem readFigure_image (he : D.IsConnectingManifold W e) {χ : ℝ × ℝ × ℝ → W.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {f : ℝ × ℝ × ℝ → X.carrier × ℝ}
    (hχ : IsSpaceChart W.orientation χ U) (hf : ∀ p ∈ U, e (χ p) = f p) (F : Figure C)
    (h₁ : ∀ z ∈ F.1, z.1 ∈ U) (h₂ : ∀ w ∈ F.2, ∀ q, w.1 q ∈ U) :
    readFigure e (Figure.image (𝓡∂ (2 + 1)) χ F) =
      Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f F := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hev : e ∘ χ =ᶠ[𝓝 z.1] f :=
      eventually_of_mem (hχ.isOpen.mem_nhds (h₁ z hz)) fun q hq => hf q hq
    have hd : ∀ v, (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (χ z.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z.1 v) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f z.1 v := fun v => by
      rw [← hev.mfderiv_eq, mfderiv_comp z.1 (he.contMDiff.mdifferentiableAt (by simp))
        (hχ.mdifferentiableAt (h₁ z hz))]
      rfl
    exact Network.figurePoint_ext (hf _ (h₁ z hz)) (hd _) (hd _)
  · rintro ⟨w', ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩, rfl⟩
    exact ⟨w₀, hw₀, hc, ρ, fun q => (congrArg e (hρ q)).trans (hf _ (h₂ w₀ hw₀ _)), hρ'⟩
  · rintro ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩
    exact ⟨(χ ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, hc, ρ, fun q => rfl, hρ'⟩,
      Prod.ext (funext fun q => (hf _ (h₂ w₀ hw₀ _)).trans (hρ q).symm) rfl⟩

omit [RightRigidCategory C] in
/-- Split figures are read as split figures. -/
theorem readFigure_sup (e : W.carrier → X.carrier × ℝ) (T T' : BordismFigure C W.carrier) :
    readFigure e (T ⊔ T') = readFigure e T ⊔ readFigure e T' :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

/-- **A carried network over a column chart.**  The figure read from it splits into the part off
the column and the drawing of the column part, and networks agreeing off the square share the
first. -/
theorem exists_rest {Γ : ColumnChart X} {N N' : Network X} {n m : ℕ} {a : Fin n → ℝ}
    {b : Fin m → ℝ} {cola : Fin n → C} {εa : Fin n → Bool} {colb : Fin m → C} {εb : Fin m → Bool}
    (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb)
    (h' : IsStripPart Γ N' a b) (hup' : IsUprightIn Γ N')
    (ht' : IsEdgeHeading Γ N' 1 a cola εa) (hb' : IsEdgeHeading Γ N' 0 b colb εb)
    (hagree : Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ)
    (he : D.IsConnectingManifold W e) {δ : ℝ} (hδ : 0 < δ) {χ : ℝ × ℝ × ℝ → W.carrier}
    {U : Set (ℝ × ℝ × ℝ)} (hχ : IsSpaceChart W.orientation χ U) (hcU : column ⊆ U)
    (hχe : ∀ p ∈ U, e (χ p) = columnMap Γ δ p) {T T' : BordismFigure C W.carrier}
    (hT : readFigure e T = (N.strandFigure D.height, N.couponFigure))
    (hT' : readFigure e T' = (N'.strandFigure D.height, N'.couponFigure)) :
    ∃ R : BordismFigure C W.carrier,
      (∀ z ∈ R.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ R.2, ∀ q, w.1 q ∉ χ '' column) ∧
      T = R ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn
        (placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb)
        (placeBoundary h.strictMono.injective h.mem_Ioo cola εa)
        (pieceDiagram h hup ht hb).figure) ∧
      T' = R ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn
        (placeBoundary h'.strictMono_bottom.injective h'.mem_Ioo_bottom colb εb)
        (placeBoundary h'.strictMono.injective h'.mem_Ioo cola εa)
        (pieceDiagram h' hup' ht' hb').figure) := by
  have hsU : columnSlab ⊆ U := DGGPR.Spanning.columnSlab_subset_column.trans hcU
  have hpos : ∀ q ∈ columnSlice, 0 < D.height (Γ q) := fun q hq => by
    refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e0 => ?_
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (Γ.mapsTo_interior (Γ.rect_subset (columnSlice_subset hq)))
      ((D.isBoundaryDefining.eq_zero_iff _).1 e0.symm)
  have hmem : ∀ {S : Set (ℝ × ℝ × ℝ)}, S ⊆ U → ∀ z,
      (e z ∈ columnMap Γ δ '' S ↔ z ∈ χ '' S) := fun {S} hS z =>
    ⟨fun ⟨p, hp, hpe⟩ => ⟨p, hp, he.injective ((hχe p (hS hp)).trans hpe)⟩,
      fun ⟨p, hp, hpe⟩ => ⟨p, hp, hpe ▸ (hχe p (hS hp)).symm⟩⟩
  -- the parts off the column
  let off : BordismFigure C W.carrier → BordismFigure C W.carrier := fun T =>
    ({z ∈ T.1 | z.1 ∉ χ '' columnSlab}, {w ∈ T.2 | ∀ q, w.1 q ∉ χ '' column})
  have hoff : ∀ T : BordismFigure C W.carrier, readFigure e (off T) =
      ({z ∈ (readFigure e T).1 | z.1 ∉ columnMap Γ δ '' columnSlab},
        {w ∈ (readFigure e T).2 | ∀ q, w.1 q ∉ columnMap Γ δ '' column}) := fun T => by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun hh => hzS ((hmem hsU _).1 hh)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
      exact ⟨z, ⟨hz, fun hh => hzS ((hmem hsU _).2 hh)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun q hh => hwS q ((hmem hcU _).1 hh)⟩
    · rintro ⟨⟨w, hw, rfl⟩, hwS⟩
      exact ⟨w, ⟨hw, fun q hh => hwS q ((hmem hcU _).2 hh)⟩, rfl⟩
  have hsq : ∀ q ∈ openSquare, ((1 / 2 : ℝ), q) ∈ columnSlab := fun q hq =>
    ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self hq.1⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩
  have hsame : ∀ {N N' : Network X}, IsStripPart Γ N a b →
      Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ →
      {z ∈ N.strandFigure D.height | z.1 ∉ columnMap Γ δ '' columnSlab} ⊆
          {z ∈ N'.strandFigure D.height | z.1 ∉ columnMap Γ δ '' columnSlab} ∧
        {w ∈ N.couponFigure | ∀ q, w.1 q ∉ columnMap Γ δ '' column} ⊆
          {w ∈ N'.couponFigure | ∀ q, w.1 q ∉ columnMap Γ δ '' column} := by
    intro N N' h hag
    refine ⟨?_, ?_⟩
    · rintro z ⟨hz, hzS⟩
      refine ⟨((Set.ext_iff.1 hag.1 z).1 ⟨hz, fun ⟨q, hq, hqe⟩ => hzS ?_⟩).1, hzS⟩
      obtain ⟨r, s, hs, -, α, -, β, -, c, rfl⟩ := hz
      refine ⟨(1 / 2, q), hsq q hq, Prod.ext hqe ?_⟩
      rw [(h.slice r s hs (hqe ▸ mem_image_of_mem Γ (openSquare_subset_columnRect hq))).1]
      norm_num [columnMap]
    · rintro w ⟨hw, hwS⟩
      let q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      refine ⟨((Set.ext_iff.1 hag.2 w).1 ⟨hw, q₀, fun ⟨q, hq, hqe⟩ => hwS q₀ ?_⟩).1, hwS⟩
      obtain ⟨c, hc⟩ := Network.exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', -, hq'⟩ := hc q₀
      refine ⟨(1 / 2, q), DGGPR.Spanning.columnSlab_subset_column (hsq q hq), Prod.ext hqe ?_⟩
      rw [hq']
      norm_num [columnMap]
  have hdraw : ∀ (N : Network X) (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
      (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb)
      (T : BordismFigure C W.carrier),
      readFigure e T = (N.strandFigure D.height, N.couponFigure) →
      T = off T ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn
        (placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb)
        (placeBoundary h.strictMono.injective h.mem_Ioo cola εa)
        (pieceDiagram h hup ht hb).figure) := by
    intro N h hup ht hb T hT
    apply readFigure_injective he
    rw [readFigure_sup, hoff, readFigure_image he hχ hχe _
      (fun z hz => hsU (RT.drawingColumn_mem_columnSlab hz))
      (fun w hw q => hcU (RT.drawingColumn_coupon_mem_column _ hw q)), hT]
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · show _ ↔ _ ∈ _ ∪ _
      rw [mem_union, ← strandFigure_columnMap h hup ht hb hδ hpos]
      simp only [mem_ofPred_eq]
      tauto
    · show _ ↔ _ ∈ _ ∪ _
      rw [mem_union, ← couponFigure_columnMap h hup ht hb δ]
      simp only [mem_ofPred_eq]
      by_cases hw : ∃ q, w.1 q ∈ columnMap Γ δ '' column
      · exact ⟨fun h1 => Or.inr ⟨h1, hw⟩, fun h1 => h1.elim (fun h2 => h2.1) fun h2 => h2.1⟩
      · push Not at hw
        exact ⟨fun h1 => Or.inl ⟨h1, hw⟩, fun h1 => h1.elim (fun h2 => h2.1) fun h2 => h2.1⟩
  have heq : off T = off T' := by
    apply readFigure_injective he
    rw [hoff, hoff, hT, hT']
    exact Prod.ext (Subset.antisymm (hsame h hagree).1 (hsame h' hagree.symm).1)
      (Subset.antisymm (hsame h hagree).2 (hsame h' hagree.symm).2)
  refine ⟨off T, fun z hz => hz.2, fun w hw => hw.2, hdraw N h hup ht hb T hT, ?_⟩
  rw [heq]
  exact hdraw N' h' hup' ht' hb' T' hT'

end Chart

section Vector

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

include hθ hd in
/-- **Networks with upright strips in one chart.**  If the drawings of the two strips have one
value, the vectors are equal. -/
theorem fillingVector_eq_of_stripPart {Γ : ColumnChart X} {N N' : Network X} {n m : ℕ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (h' : IsStripPart Γ N' a b) (hup' : IsUprightIn Γ N')
    {cola : Fin n → C} {εa : Fin n → Bool} {colb : Fin m → C} {εb : Fin m → Bool}
    (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb)
    (ht' : IsEdgeHeading Γ N' 1 a cola εa) (hb' : IsEdgeHeading Γ N' 0 b colb εb)
    (hagree : Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ)
    (hval : ∀ T T' : Diagram
        (placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb)
        (placeBoundary h.strictMono.injective h.mem_Ioo cola εa),
      IsStripDrawing Γ N T → IsStripDrawing Γ N' T' →
      T.presentedVal hθ.1.2 (isCentred_placeBoundary _ _ colb εb)
          (isCentred_placeBoundary _ _ cola εa) =
        T'.presentedVal hθ.1.2 (isCentred_placeBoundary _ _ colb εb)
          (isCentred_placeBoundary _ _ cola εa))
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨hw, e, he, h1, h2⟩ := hM
  obtain ⟨hw', e', he', h1', h2'⟩ := hM'
  obtain ⟨m, hm, hmin⟩ := Γ.isCompact_image_rect.exists_forall_le' (f := D.height)
    D.isBoundaryDefining.contMDiff.continuous.continuousOn (a := 0) (by
      rintro _ ⟨q, hq, rfl⟩
      refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e0 => ?_
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (Γ.mapsTo_interior (Γ.rect_subset hq)) ((D.isBoundaryDefining.eq_zero_iff _).1 e0.symm))
  set δ := Real.sqrt m / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hδh : ∀ q ∈ columnRect, δ ^ 2 < D.height (Γ q) := fun q hq => by
    refine lt_of_lt_of_le ?_ (hmin _ (mem_image_of_mem _ hq))
    rw [hδ_def, div_pow, Real.sq_sqrt hm.le]
    linarith
  obtain ⟨χ, U, hχ, hcU, hU⟩ := exists_spaceChart he' Γ hδ hδh
  obtain ⟨ψ, hψo, hψe, hψout⟩ := he.exists_diffeomorph he'
  have hT : readFigure e' (M.graph.figure.map ψ) = (N.strandFigure D.height, N.couponFigure) :=
    (readFigure_map he' ψ hψe _).trans (Prod.ext h1 h2)
  obtain ⟨R, hR₁, hR₂, hMfig, hM'fig⟩ := exists_rest h hup ht hb h' hup' ht' hb' hagree he' hδ hχ hcU
    (fun p hp => (hU p hp).2.1) hT (Prod.ext h1' h2')
  have hsU : columnSlab ⊆ U := DGGPR.Spanning.columnSlab_subset_column.trans hcU
  have himg₁ : ∀ (F : Figure C), (∀ z ∈ F.1, z.1 ∈ columnSlab) →
      ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) χ F).1, z.1 ∈ χ '' columnSlab := by
    rintro F hF _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem χ (hF z hz)
  have himg₂ : ∀ (F : Figure C), (∀ w ∈ F.2, ∀ q, w.1 q ∈ column) →
      ∀ w ∈ (Figure.image (𝓡∂ (2 + 1)) χ F).2, ∀ q, w.1 q ∈ χ '' column := by
    rintro F hF w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
    exact ⟨_, hF w₀ hw₀ (ρ q), (hρ q).symm⟩
  obtain ⟨ψ', hψ', hfig⟩ := exists_isBordismEquiv_of_rest ψ hψo hψout
    (K := χ '' column) (K₁ := χ '' columnSlab)
    (DGGPR.Spanning.isCompact_column.image_of_continuousOn (hχ.contMDiffOn.continuousOn.mono hcU))
    (by rintro _ ⟨p, hp, rfl⟩; exact (hU p (hcU hp)).2.2)
    (image_mono DGGPR.Spanning.columnSlab_subset_column) hR₁ hR₂
    (himg₁ _ fun _ hz => RT.drawingColumn_mem_columnSlab hz)
    (himg₂ _ fun _ hw => RT.drawingColumn_coupon_mem_column _ hw)
    (himg₁ _ fun _ hz => RT.drawingColumn_mem_columnSlab hz)
    (himg₂ _ fun _ hw => RT.drawingColumn_coupon_mem_column _ hw) hMfig hM'fig
  exact Z.vector_eq_of_presentedVal_eq (isCentred_placeBoundary _ _ colb εb)
    (isCentred_placeBoundary _ _ cola εa) hθ hd
    (fun c q _ => plaque_pieceDiagram h hup ht hb c q)
    (fun c q _ => plaque_pieceDiagram h' hup' ht' hb' c q)
    (hval _ _ (isStripDrawing_pieceDiagram h hup ht hb)
      (isStripDrawing_pieceDiagram h' hup' ht' hb')) hχ hcU hR₁ hR₂
    ⟨ψ', hψ', hw, hfig⟩
    ⟨Diffeomorph.refl _ _ _, ⟨fun x => M'.toBordismB.orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, hw',
      (figure_map_id _).trans hM'fig⟩

end Vector

end DefectTQFT.FRS

end
