/-
Graphs of a wall model near the ends.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.DefectTQFT.RTDefect.Proofs.Marks.EndMotion
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.FieldTheoryResults.RTDefect.CurveFigure

/-!
# Graphs of a wall model near the ends

The rims of each sheet of a wall model cover its boundary, and below some depth they are the
products of the circles with the collars.  Every graph between the marked surfaces consists there
of the straight lines over the marks, framed along the bicollars of the sheets.

## Main definitions

* `FieldTheoryResults.RTDefect.sheetRim`: the rims of one sheet.
* `FieldTheoryResults.RTDefect.endLine`, `FieldTheoryResults.RTDefect.endFrame`: the line over the mark of a circle.
* `FieldTheoryResults.RTDefect.IsStraightAtEnds`: the description below a depth.

## Main results

* `FieldTheoryResults.RTDefect.exists_isStraightAtEnds`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open RibbonGraphB (outward)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  (M : WallModel k P P' V)

/-- The rims of one sheet. -/
def sheetRim (a : Fin M.count) (b : {b // M.owner b = a}) (p : EuclideanHalfSpace 1 × Circle) :
    (M.sheet a).carrier :=
  b.2 ▸ M.rim b.1 p

/-- A sheet's rim in the bicollar is the rim of its circle in the bicollar of the owner. -/
theorem band_sheetRim (a : Fin M.count) (b : {b // M.owner b = a})
    (p : EuclideanHalfSpace 1 × Circle) (t : ℝ) :
    M.band a (sheetRim M a b p, t) = M.band (M.owner b.1) (M.rim b.1 p, t) := by
  obtain ⟨b, rfl⟩ := b
  rfl

/-- The rims of a sheet are local diffeomorphisms. -/
theorem isLocalDiffeomorph_sheetRim (a : Fin M.count) (b : {b // M.owner b = a}) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (sheetRim M a b) := by
  obtain ⟨b, rfl⟩ := b
  exact M.isLocalDiffeomorph_rim b

/-- The rims of a sheet are jointly injective. -/
theorem injective_sheetRim (a : Fin M.count) :
    Injective fun p : {b // M.owner b = a} × (EuclideanHalfSpace 1 × Circle) =>
      sheetRim M a p.1 p.2 := by
  rintro ⟨b, p⟩ ⟨b', p'⟩ e
  have hs : ∀ (c : {b // M.owner b = a}) q,
      (⟨M.owner c.1, M.rim c.1 q⟩ : Σ a, (M.sheet a).carrier) = ⟨a, sheetRim M a c q⟩ := by
    rintro ⟨c, rfl⟩ q
    rfl
  have h := M.injective_rim (a₁ := ⟨b.1, p⟩) (a₂ := ⟨b'.1, p'⟩)
    ((hs b p).trans ((congrArg (fun x => (⟨a, x⟩ : Σ a, (M.sheet a).carrier)) e).trans
      (hs b' p').symm))
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  exact Prod.ext (Subtype.ext h1) (eq_of_heq h2)

/-- The rims of a sheet cover its boundary. -/
theorem boundary_subset_sheetRim (a : Fin M.count) : (𝓡∂ 2).boundary (M.sheet a).carrier ⊆
    ⋃ b, sheetRim M a b '' {q | halfLineCoord q.1 = 0} := by
  intro x hx
  obtain ⟨b, z, h⟩ := M.boundary_eq a x hx
  obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 h
  exact mem_iUnion.2 ⟨⟨b, rfl⟩, (halfLineMk 0, z), halfLineCoord_mk_of_nonneg le_rfl, eq_of_heq hz⟩

/-- The insertions of a sheet are the middle points of its rims' boundaries. -/
theorem exists_sheetRim_eq_bdryPt (a : Fin M.count) (i : (M.sheet a).Bdry) :
    ∃ b, sheetRim M a b (halfLineMk 0, 1) = (M.sheet a).bdryPt i := by
  obtain ⟨b, h⟩ := M.exists_port a i
  obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 h
  exact ⟨⟨b, rfl⟩, by rw [← eq_of_heq hi, M.bdryPt_port]; rfl⟩

variable (P P' V) in
/-- The collar over a circle at the depth `u`. -/
def endCollar (b : Fin P.count ⊕ Fin P'.count) (u : EuclideanHalfSpace 1) (q : Circle × ℝ) :
    V.carrier :=
  Sum.elim (fun i => V.inCollar (u, P.annulus i q)) (fun i => V.outCollar (u, P'.annulus i q)) b

variable (P P' V) in
/-- The line over the mark of a circle. -/
def endLine (b : Fin P.count ⊕ Fin P'.count) (v : ℝ) : V.carrier :=
  endCollar P P' V b (halfLineMk v) (1, 0)

variable (P P' V) in
/-- The framing of the line over the mark of a circle. -/
def endFrame (b : Fin P.count ⊕ Fin P'.count) (v : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) (endCollar P P' V b (halfLineMk v)) (1, 0)
    ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))

/-- Below the depth `c` the sheets are products and the graph is straight. -/
structure IsStraightAtEnds
    (G : BordismFigure C V.carrier) (c : ℝ) : Prop where
  pos : 0 < c
  band_eq : ∀ b (u : EuclideanHalfSpace 1), halfLineCoord u < c → ∀ z t,
    M.band (M.owner b) (M.rim b (u, z), t) = endCollar P P' V b u (z, t)
  figure_eq : {z ∈ G.1 | z.1 ∈ endZone V (Iio c)} =
    ⋃ b, curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b) (endFrame P P' V b)
      (M.algebra (M.owner b)).obj (Ioo 0 c)
  coupon_disjoint : ∀ w ∈ G.2, Disjoint (range w.1) (endZone V (Iio c))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The straight ribbon over the mark of a circle is the framed line over it, whatever the end. -/
theorem coreFigure_mark {T : BordismB.ExtendedSurface} (Q : CircleModel θ T) (i : Fin Q.count)
    {col : EuclideanHalfSpace 1 × T.surface.carrier → V.carrier}
    (hcol : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ col) (top : Bool) {v : ℝ}
    (hv : 0 < -outward top * v) :
    coreFigure (collarLine col top) (Q.mark (!top) i) v =
      curveFigure (𝓡∂ (2 + 1)) (fun t => col (halfLineMk t, Q.annulus i (1, 0)))
        (fun t => (mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡∂ (2 + 1))
          (fun q => col (halfLineMk t, Q.annulus i q)) (1, 0)
            ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))))
        (Q.algebra i).obj {-outward top * v} := by
  set σ : ℝ := -outward top
  set γ : ℝ → V.carrier := fun t => col (halfLineMk t, Q.annulus i (1, 0))
  have hσ : σ * σ = 1 := by cases top <;> simp [σ, outward]
  have hout : outward (!top) = σ := by cases top <;> simp [σ, outward]
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (σ * v) := by
    have := (mdifferentiableAt_collarLine hcol (top := false) (v := σ * v)
      (by simpa [outward] using hv) (Q.annulus i (1, 0))).comp (σ * v)
      (f := fun t : ℝ => (t, Q.annulus i (1, 0)))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    simpa [collarLine, outward, Function.comp_def] using this
  have hvel : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun t => collarLine col top (t, (Q.mark (!top) i).pt)) v (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) = σ • curveVel (𝓡∂ (2 + 1)) γ (σ * v) := by
    have hm : HasDerivAt (fun t : ℝ => σ * t) σ v := by simpa using (hasDerivAt_id v).const_mul σ
    have h := mfderiv_comp_apply v hγ hm.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, hm.hasFDerivAt.fderiv] at h
    let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (σ * v)
    refine h.trans ?_
    show A (ContinuousLinearMap.toSpanSingleton ℝ σ 1) = σ • A 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
  have hvec : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine col top (v, y))
      (Q.mark (!top) i).pt (Q.mark (!top) i).vec : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡∂ (2 + 1))
        (fun q => col (halfLineMk (σ * v), Q.annulus i q)) (1, 0)
          ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) :=
    (mfderiv_comp_apply (g := fun y => col (halfLineMk (σ * v), y)) (f := Q.annulus i)
      ((1 : Circle), (0 : ℝ))
      ((hcol.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((Q.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp))
      ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))).symm
  have key₁ : ∀ (a : ℝ) (x y : EuclideanSpace ℝ (Fin (2 + 1))), x = σ • y →
      (a * outward (!top)) • x = a • y := fun a x y h => by
    rw [h, hout, smul_smul, mul_assoc, hσ, mul_one]
  have key₂ : ∀ (b d : ℝ) (w w' x y : EuclideanSpace ℝ (Fin (2 + 1))), x = σ • y → w = w' →
      b • w + d • x = b • w' + (d * σ) • y := fun b d w w' x y h h' => by
    rw [h, h', smul_smul]
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, d, rfl⟩
    exact ⟨σ * v, rfl, a, ha, b, hb, d * σ,
      figurePoint_ext rfl (key₁ a _ _ hvel) (key₂ b d _ _ _ _ hvel hvec) _⟩
  · rintro ⟨w, (rfl : w = σ * v), a, ha, b, hb, d, rfl⟩
    refine ⟨a, ha, b, hb, d * σ,
      figurePoint_ext rfl (key₁ a _ _ hvel).symm ?_ _⟩
    refine ((key₂ b (d * σ) _ _ _ _ hvel hvec).trans ?_).symm
    rw [mul_assoc, hσ, mul_one]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The straight ribbons over the marks of the circles below a depth. -/
theorem sep_ribbonsOver_marks {T : BordismB.ExtendedSurface} (Q : CircleModel θ T)
    {col : EuclideanHalfSpace 1 × T.surface.carrier → V.carrier}
    (hcol : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ col) (hinj : Injective col)
    (top : Bool) {c e : ℝ} (hce : c ≤ e) :
    {z ∈ ribbonsOver (collarLine col top) (range (Q.mark (!top)))
        {v | -outward top * v ∈ Ioo 0 e} | z.1 ∈ col '' {q | halfLineCoord q.1 < c}} =
      ⋃ i, curveFigure (𝓡∂ (2 + 1)) (fun t => col (halfLineMk t, Q.annulus i (1, 0)))
        (fun t => (mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡∂ (2 + 1))
          (fun q => col (halfLineMk t, Q.annulus i q)) (1, 0)
            ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))))
        (Q.algebra i).obj (Ioo 0 c) := by
  have hσ : -outward top * -outward top = 1 := by cases top <;> simp [outward]
  have hmem : ∀ {v : ℝ}, 0 < -outward top * v → ∀ y,
      (collarLine col top (v, y) ∈ col '' {q | halfLineCoord q.1 < c} ↔ -outward top * v < c) :=
    fun {v} hv y => by
      rw [collarLine, hinj.mem_set_image]
      show halfLineCoord (halfLineMk _) < c ↔ _
      rw [halfLineCoord_mk_of_nonneg hv.le]
  ext z
  rw [sep_ribbonsOver (J := {v | -outward top * v < c}) fun p _ v hv => hmem hv.1 p.pt,
    mem_ribbonsOver_iff, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, v, ⟨hv, hvc⟩, hz⟩
    rw [coreFigure_mark Q i hcol top hv.1] at hz
    obtain ⟨w, (rfl : w = -outward top * v), hz⟩ := hz
    exact ⟨i, _, ⟨hv.1, hvc⟩, hz⟩
  · rintro ⟨i, w, hw, hz⟩
    have h : -outward top * (-outward top * w) = w := outward_mul_self top w
    refine ⟨_, ⟨i, rfl⟩, -outward top * w, ⟨⟨by rw [h]; exact hw.1,
      by rw [h]; exact hw.2.trans_le hce⟩, by rw [mem_ofPred_eq, h]; exact hw.2⟩, ?_⟩
    rw [coreFigure_mark Q i hcol top (by rw [h]; exact hw.1)]
    exact ⟨w, h.symm, hz⟩

/-- **Every graph between the marked surfaces is straight near the ends.** -/
theorem exists_isStraightAtEnds
    (G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, IsStraightAtEnds M G.figure c := by
  obtain ⟨ei, hei, hci⟩ := G.exists_isStraightBelow_inCollar
  obtain ⟨eo, heo, hco⟩ := G.exists_isStraightBelow_outCollar
  obtain ⟨δ, hδ, hprod⟩ := M.exists_product
  refine ⟨min δ (min ei eo), lt_min hδ (lt_min hei heo), fun c ⟨hc0, hc⟩ => ?_⟩
  have hcd : c ≤ δ := hc.trans (min_le_left _ _)
  have hcei : c ≤ ei := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hceo : c ≤ eo := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsubi : V.inCollar '' {q | halfLineCoord q.1 < c} ⊆
      V.inCollar '' {q | halfLineCoord q.1 < ei} := image_mono fun q hq => LT.lt.trans_le hq hcei
  have hsubo : V.outCollar '' {q | halfLineCoord q.1 < c} ⊆
      V.outCollar '' {q | halfLineCoord q.1 < eo} := image_mono fun q hq => LT.lt.trans_le hq hceo
  refine ⟨hc0, fun b u hu z t => ?_, ?_, fun w hw => disjoint_union_right.2
    ⟨(hci.2.2 w hw).mono_right hsubi, (hco.2.2 w hw).mono_right hsubo⟩⟩
  · obtain ⟨h1, h2⟩ := hprod u (hu.trans_le hcd) z t
    cases b
    exacts [h1 _, h2 _]
  have hc1 := sep_ribbonsOver_marks P V.isLocalDiffeomorph_inCollar V.injective_inCollar false
    hcei
  have hc2 := sep_ribbonsOver_marks P' V.isLocalDiffeomorph_outCollar V.injective_outCollar true
    hceo
  have hsep : ∀ {A B : Set V.carrier} {R : Set (Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C)}, A ⊆ B → {z ∈ G.figure.1 | z.1 ∈ B} = R →
      {z ∈ G.figure.1 | z.1 ∈ A} = {z ∈ R | z.1 ∈ A} := by
    rintro A B R hAB rfl
    exact Set.ext fun z => ⟨fun h => ⟨⟨h.1, hAB h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hcol : ∀ b, (M.algebra (M.owner b)).obj = (Sum.elim P.algebra P'.algebra b).obj := fun b =>
    congrArg WallAlgebra.obj (M.algebra_owner b)
  rw [iUnion_sum, endZone]
  simp only [hcol, Sum.elim_inl, Sum.elim_inr]
  refine Eq.trans (Set.ext fun z => ?_) (congrArg₂ (· ∪ ·)
    ((hsep hsubi hci.2.1).trans hc1) ((hsep hsubo hco.2.1).trans hc2))
  exact and_or_left

end FieldTheoryResults.RTDefect

end
