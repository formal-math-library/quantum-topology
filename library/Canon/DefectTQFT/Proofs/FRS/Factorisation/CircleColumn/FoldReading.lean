/-
The fold of a ribbon given by coordinates in the filling and in the new tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.DrawnFigure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Local
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentColours
import Canon.Lemmas.RibbonGraph.CurveFigure

/-!
# Reading the fold of a ribbon

Where a map into the product of the cut sheet with the line is folded as a map into the
coordinates of the new tube, a coloured point with two vectors in the image of the first is taken
to the image of the second.  A ribbon at one time of such coordinates is taken to the ribbon along
the curve in the tube.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.CircleColumn.foldPoint_eq_pushPoint`: the fold of a point.
* `DefectTQFT.FRS.CircleColumn.foldPoint_mem_curveFigure`,
  `DefectTQFT.FRS.CircleColumn.exists_ribbonPoint_of_curveFigure`: the fold of a ribbon.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR
open RibbonGraphB (curveFigureOn)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

/-- A coloured point of the filling with two vectors, read in `Y × ℝ`. -/
def readPoint (eY : W'.carrier → Y.sheet.carrier × ℝ)
    (z : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C :=
  ⟨eY z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY z.1 z.2.2.1, z.2.2.2⟩

/-- A coloured point of the filling with two vectors, folded into the surgery. -/
def foldPoint (g : W'.carrier → S.manifold.carrier)
    (z : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    Σ x : S.manifold.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨g z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g z.1 z.2.2.1, z.2.2.2⟩

variable (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
  (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
  (he' : D'.IsConnectingManifold W' eY)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → Y.sheet.carrier × ℝ}
  {χ : E → ℝ × ℝ × ℝ} {p : E}

/-- The coordinates `Ψ` at `p` are folded as `χ`. -/
def IsFoldedAs (eX : W.carrier → X.carrier × ℝ) (S : RT.TubeSurgery W τ)
    (eY : W'.carrier → Y.sheet.carrier × ℝ) (Ψ : E → Y.sheet.carrier × ℝ)
    (χ : E → ℝ × ℝ × ℝ) (p : E) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p ∧ DifferentiableAt ℝ χ p ∧
    ∀ᶠ q in 𝓝 p, ∀ z : W'.carrier, eY z = Ψ q →
      foldGlue Y D D' eX S eY z = tubePlace S (χ q)

include hf he hτ hh he'

omit [RightRigidCategory C] in
/-- **The fold of a point over coordinates.** -/
theorem foldPoint_eq_pushPoint (hΨ : IsFoldedAs eX S eY Ψ χ p)
    (hin : (Ψ p).2 ^ 2 < D'.height (Ψ p).1)
    {z : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    {v w : E} {c : C}
    (hz : readPoint eY z = ⟨Ψ p, mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p v,
      mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p w, c⟩) :
    foldPoint (foldGlue Y D D' eX S eY) z =
      pushPoint (tubePlace S) (χ p, fderiv ℝ χ p v, fderiv ℝ χ p w, c) := by
  obtain ⟨hd, hχ, hev⟩ := hΨ
  obtain ⟨x, a, b, c'⟩ := z
  obtain rfl : c' = c := congrArg (fun y => y.2.2.2) hz
  have hx : eY x = Ψ p := congrArg Sigma.fst hz
  have hxi : (𝓡∂ (2 + 1)).IsInteriorPoint x :=
    he'.isInteriorPoint_of_sq_lt (by rw [hx]; exact hin)
  have hloc := IsFitted.isLocalDiffeomorphAt_of_interior he' hxi
  have hleft : hloc.localInverse (eY x) = x :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hi : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) hloc.localInverse (Ψ p) :=
    hx ▸ hloc.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp)
  set η : E → W'.carrier := hloc.localInverse ∘ Ψ
  have hηp : η p = x := by
    show hloc.localInverse (Ψ p) = x
    rw [← hx, hleft]
  have hηd : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ (2 + 1)) η p := hi.comp p hd
  have hg : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (foldGlue Y D D' eX S eY) (η p) := by
    rw [hηp]
    exact (isLocalDiffeomorphAt_foldGlue hf he hτ hh he' hxi).mdifferentiableAt (by simp)
  have hright : eY ∘ η =ᶠ[𝓝 p] Ψ :=
    hd.continuousAt.eventually (hx ▸ hloc.localInverse_eventuallyEq_right :
      eY ∘ hloc.localInverse =ᶠ[𝓝 (Ψ p)] id)
  have heq : foldGlue Y D D' eX S eY ∘ η =ᶠ[𝓝 p] tubePlace S ∘ χ := by
    filter_upwards [hev, hright] with q h1 h2
    exact h1 (η q) h2
  have hlin : ∀ {u : TangentSpace (𝓡∂ (2 + 1)) x} {v : E},
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY x u : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p v →
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (foldGlue Y D D' eX S eY) x u :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace S) (χ p) (fderiv ℝ χ p v) := by
    intro u v huv
    have hu : (mfderiv 𝓘(ℝ, E) (𝓡∂ (2 + 1)) η p v : EuclideanSpace ℝ (Fin (2 + 1))) = u := by
      refine (he'.bijective_mfderiv x).injective ?_
      refine Eq.trans ?_ huv.symm
      have h1 := mfderiv_comp p (g := eY)
        (he'.contMDiff.mdifferentiableAt (by simp)) hηd (I'' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      rw [hright.mfderiv_eq] at h1
      refine Eq.trans ?_ (congrArg (fun L => L v) h1).symm
      show _ = mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY (η p) _
      rw [hηp]
      rfl
    have h2 := mfderiv_comp p hg hηd
    rw [heq.mfderiv_eq, mfderiv_comp p (mdifferentiable_tubePlace S (χ p)) hχ.mdifferentiableAt,
      mfderiv_eq_fderiv] at h2
    have h3 := congrArg (fun L => L v) h2
    refine Eq.trans ?_ h3.symm
    show _ = mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (foldGlue Y D D' eX S eY) (η p) _
    rw [hηp]
    exact (congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (foldGlue Y D D' eX S eY) x) hu).symm
  refine DGGPR.figurePoint_ext ?_ (hlin ?_) (hlin ?_) _
  · exact hev.self_of_nhds x hx
  · exact congrArg (fun y : Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C => (y.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hz
  · exact congrArg (fun y : Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C => (y.2.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hz

omit hf he hτ hh he' in
/-- The data of a ribbon at a time, folded along a curve of the tube. -/
def IsFoldedRibbon (eX : W.carrier → X.carrier × ℝ) (S : RT.TubeSurgery W τ)
    (eY : W'.carrier → Y.sheet.carrier × ℝ) (f₀ : ℝ → Y.sheet.carrier × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (s : ℝ) (γ₀ ν₀ : ℝ → ℝ × ℝ × ℝ) (σ t : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (Ψ : E → Y.sheet.carrier × ℝ)
      (χ : E → ℝ × ℝ × ℝ) (p v w : E) (κ m n : ℝ),
    IsFoldedAs eX S eY Ψ χ p ∧ (f₀ s).2 ^ 2 < D'.height (f₀ s).1 ∧ f₀ s = Ψ p ∧
    curveVelocity f₀ s = mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p v ∧
    ν s = mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p w ∧ χ p = γ₀ t ∧ 0 < κ ∧ 0 < m ∧ σ ≠ 0 ∧
    fderiv ℝ χ p v = (κ * σ) • deriv γ₀ t ∧ fderiv ℝ χ p w = m • ν₀ t + n • deriv γ₀ t

variable {f₀ : ℝ → Y.sheet.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {s : ℝ}
  {γ₀ ν₀ : ℝ → ℝ × ℝ × ℝ} {σ t : ℝ} {col : C}

omit [RightRigidCategory C] in
/-- **The fold of a ribbon at a time is in the ribbon along the curve.** -/
theorem foldPoint_mem_curveFigure (hR : IsFoldedRibbon eX S eY f₀ ν s γ₀ ν₀ σ t) {J : Set ℝ}
    (ht : t ∈ J)
    {z : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : readPoint eY z =
      ⟨f₀ s, a • curveVelocity f₀ s, b • ν s + c • curveVelocity f₀ s, col⟩) :
    foldPoint (foldGlue Y D D' eX S eY) z ∈
      pushPoint (tubePlace S) '' (curveFigureOn J γ₀ ν₀ σ col).1 := by
  obtain ⟨E, _, _, Ψ, χ, p, v, w, κ, m, n, hΨ, hin, hp, hv, hw, hχp, hκ, hm, -, hT, hF⟩ := hR
  set L : E →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p
  obtain ⟨h1, h2⟩ := map_combination L a b c v w
  rw [foldPoint_eq_pushPoint hf he hτ hh he' hΨ (hp ▸ hin) (v := a • v)
    (w := b • w + c • v) (c := col) (hz.trans (Network.figurePoint_ext hp
      ((congrArg (a • ·) hv).trans h1.symm)
      ((congrArg₂ (fun x y => b • x + c • y) hw hv).trans h2.symm)))]
  refine mem_image_of_mem _ ⟨t, ht, a * κ, mul_pos ha hκ, b * m, mul_pos hb hm,
    b * n + c * (κ * σ), ?_⟩
  rw [hχp, map_smul, map_add, map_smul, map_smul, hT, hF, smul_smul, smul_add, smul_smul,
    smul_smul, smul_smul, add_assoc, ← add_smul, mul_assoc]

omit [RightRigidCategory C] in
/-- **Every point of the ribbon along the curve is the fold of one of the ribbon.** -/
theorem exists_ribbonPoint_of_curveFigure (hR : IsFoldedRibbon eX S eY f₀ ν s γ₀ ν₀ σ t)
    (hs : s ∈ Icc (0 : ℝ) 1) {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ y ∈ ribbonPoints D'.height f₀ ν col, y.1 = f₀ s ∧ ∀ z, readPoint eY z = y →
      foldPoint (foldGlue Y D D' eX S eY) z = pushPoint (tubePlace S)
        (γ₀ t, (a * σ) • deriv γ₀ t, b • ν₀ t + e • deriv γ₀ t, col) := by
  obtain ⟨E, _, _, Ψ, χ, p, v, w, κ, m, n, hΨ, hin, hp, hv, hw, hχp, hκ, hm, hσ, hT, hF⟩ := hR
  set a' := a / κ
  set b' := b / m
  set c := (e - b' * n) / (κ * σ)
  refine ⟨⟨f₀ s, a' • curveVelocity f₀ s, b' • ν s + c • curveVelocity f₀ s, col⟩,
    ⟨s, hs, hin, a', div_pos ha hκ, b', div_pos hb hm, c, rfl⟩, rfl, fun z hz => ?_⟩
  set L : E →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ p
  obtain ⟨h1, h2⟩ := map_combination L a' b' c v w
  rw [foldPoint_eq_pushPoint hf he hτ hh he' hΨ (hp ▸ hin) (v := a' • v)
    (w := b' • w + c • v) (c := col) (hz.trans (Network.figurePoint_ext hp
      ((congrArg (a' • ·) hv).trans h1.symm)
      ((congrArg₂ (fun x y => b' • x + c • y) hw hv).trans h2.symm)))]
  congr 1
  have ea : a' * (κ * σ) = a * σ := by simp only [a']; field_simp
  have eb : b' * m = b := div_mul_cancel₀ b hm.ne'
  have ec : b' * n + c * (κ * σ) = e := by
    rw [div_mul_cancel₀ _ (mul_ne_zero hκ.ne' hσ), add_sub_cancel]
  rw [hχp, map_smul, map_add, map_smul, map_smul, hT, hF, smul_smul, smul_add, smul_smul,
    smul_smul, smul_smul, add_assoc, ← add_smul, ea, eb, ec]

end DefectTQFT.FRS.CircleColumn

end
