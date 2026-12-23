/-
Tests for graphical calculus in bordisms.
-/
import Canon.DefectTQFT.RT.Theory.Sanity
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.Skein.RibbonSkein.CouponForm

/-!
# Tests for graphical calculus in bordisms

* The skein relation of the library is a relation of graphical calculus.
* In the 3-sphere closed graphs of the same value are equal; the unknot of the colour `X` is `dim X`
  times the sphere without graph.
* Over `ℤ/2`, in a category whose morphisms are scalars, a graph whose coupons are all `1` is equal
  only to such graphs, with the same weight; so closed graphs in the 3-sphere are equal exactly when
  their values are.
-/

noncomputable section

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open DefectTQFT.RTTheoryTest (drawnSphere)
open ReshetikhinTuraev.GraphTQFTTest (voidSphere)
open scoped Manifold

namespace FurtherTheorems.GeneralisedOrbifolds.CalculusSanity

section Closed

variable {V : Type*} [Category* V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}

/-- The figure of a graph whose diagram has no ends. -/
theorem figure_eq_image (R : CobordismGraph (S := S) (S' := S') W) (hn : R.nhd.Nonempty)
    (hb : R.bottom.pts = ∅) (ht : R.top.pts = ∅) :
    R.figure = Figure.image (𝓡∂ (2 + 1)) (R.chart hn) R.diagram.figure := by
  have hcube : ∀ z ∈ R.diagram.figure.1, z.1 ∈ openCube := by
    rintro _ ⟨r, s, hs, -, -, -, -, -, rfl⟩
    refine R.diagram.strand_mem_openCube r s hs fun e he => ?_
    obtain ⟨top, p, hp, -⟩ := R.diagram.free_end (r, e) he
    cases top
    exacts [(hb.le hp).elim, (ht.le hp).elim]
  refine (iSup_pos hn).trans ?_
  rw [Set.sep_eq_self_iff_mem_true.2 hcube]

/-- A closed diagram in a cube lies in the cube. -/
theorem part_image (β : ℝ × ℝ × ℝ → W.carrier)
    (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    let cube := β '' Icc 0 1
    let F := Figure.image (𝓡∂ (2 + 1)) β Λ.figure
    ManifoldFigure.part F cube = F ∧ ManifoldFigure.part F cubeᶜ = (∅, ∅) := by
  obtain ⟨h1, h2⟩ := figure_subset_cube_of_pts_eq_empty Λ rfl rfl
  have h1' : ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) β Λ.figure).1, z.1 ∈ β '' Icc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, h1 z hz, rfl⟩
  have h2' : ∀ w ∈ (Figure.image (𝓡∂ (2 + 1)) β Λ.figure).2, range w.1 ⊆ β '' Icc 0 1 := by
    rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ _ ⟨q, rfl⟩
    exact ⟨w₀.1 (ρ q), h2 w₀ hw₀ (mem_range_self _), (hρ q).symm⟩
  refine ⟨Prod.ext (Set.sep_eq_self_iff_mem_true.2 h1')
    (Set.sep_eq_self_iff_mem_true.2 fun w hw => ?_), Prod.ext ?_ ?_⟩
  · exact ⟨w.1 ⟨0, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩, mem_range_self _,
      h2' w hw (mem_range_self _)⟩
  · exact Set.sep_eq_empty_iff_mem_false.2 fun z hz h => h (h1' z hz)
  · refine Set.sep_eq_empty_iff_mem_false.2 fun w hw h => ?_
    obtain ⟨x, hx, h⟩ := h
    exact h (h2' w hw hx)

/-- The 3-sphere without graph is drawn by the empty expression. -/
theorem exists_isDiffeomorphic_voidSphere (n : ℤ) :
    ∃ Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty,
      Λ.IsPresentedBy (RibbonDiagramB.id FreeMonoidalCategory.unit) ∧
        (drawnSphere Λ n).IsDiffeomorphic (voidSphere V n) := by
  let e : RibbonDiagramB V _ _ := RibbonDiagramB.id FreeMonoidalCategory.unit
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty,
    Λ.figure = e.figure := e.isDrawn
  have h0 : Λ.figure = (∅, ∅) := hΛ.trans (Prod.ext (Set.eq_empty_of_forall_notMem fun z => by
    rintro ⟨a, ha, -⟩
    exact ha) rfl)
  have hfig : (drawnSphere Λ n).graph.figure = (voidSphere V n).graph.figure := by
    rw [figure_eq_image (drawnSphere Λ n).graph univ_nonempty rfl rfl]
    change Figure.image _ _ Λ.figure = _
    rw [h0]
    refine Eq.trans ?_ (DecoratedCobordismTest.figure_void rfl rfl _).symm
    exact Prod.ext (Set.image_empty _) (Set.eq_empty_of_forall_notMem fun w hw => hw.choose_spec.1)
  obtain ⟨ψ, hψ, h1, -⟩ := DecoratedCobordismTest.isDiffeomorphic_equivalence.refl (voidSphere V n)
  exact ⟨Λ, ⟨Λ, hΛ, .refl _⟩, ψ, hψ, hfig ▸ h1, rfl⟩

end Closed

variable {k : Type*} [CommRing k] {V : Type*} [Category* V] [Preadditive V] [Linear k V]
  [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The link with the skein relation of the library**: graphs that form an instance of it in a
cube form a relation of graphical calculus. -/
theorem isSkeinRelation_of_isCubeRelation [MonoidalPreadditive V] [MonoidalLinear k V]
    {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface} {n : ℕ} {c : Fin n → k}
    {R : Fin n → CobordismGraph (S := S) (S' := S') W} {β : ℝ × ℝ × ℝ → W.carrier}
    {X Y : FreeMonoidalCategory (V × Bool)} {E : Fin n → RibbonDiagramB V X Y}
    (h : IsCubeRelation θ W.orientation c (fun i => (R i).figure) β E) : IsSkeinRelation θ c R := by
  obtain ⟨-, hβ, hout, hin, hsum⟩ := h
  choose D hD using fun i => (E i).isDrawn
  exact ⟨β, X, Y, D, E, hβ, hout, fun i => (hin i).trans (congrArg _ (hD i).symm),
    fun i => ⟨D i, .refl _, hD i⟩, hsum⟩

/-- **Closed graphs in a cube**: a combination of bordisms that have closed graphs in one cube
vanishes if that of the values of the graphs does. -/
theorem sum_closed_mem {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
    {β : ℝ × ℝ × ℝ → W.carrier} (hβ : IsOrientedCube W.orientation β) {n : ℕ} (c : Fin n → k)
    (Λ : Fin n → Diagram (Boundary.empty : Boundary V) Boundary.empty)
    (G : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hG : ∀ i, (Λ i).IsPresentedBy (G i)) (h : ∑ i, c i • (G i).eval θ = 0)
    (R : Fin n → CobordismGraph (S := S) (S' := S') W)
    (hR : ∀ i, (R i).figure = Figure.image (𝓡∂ (2 + 1)) β (Λ i).figure) (w : ℤ) :
    ∑ i, Finsupp.single ⟨W, R i, w⟩ (c i) ∈ skeinRelations k θ S S' := by
  refine Submodule.subset_span (Or.inr ⟨W, w, n, c, R, ⟨β, FreeMonoidalCategory.unit,
    FreeMonoidalCategory.unit, Λ, G, hβ, fun i j => ?_, fun i => ?_, fun i => ?_, h⟩, rfl⟩)
  · rw [hR, hR, (part_image β _).2, (part_image β _).2]
  · rw [hR]
    exact (part_image β _).1
  · obtain ⟨D, hD, hd⟩ := hG i
    exact ⟨D, hd.symm, hD⟩

/-- The same for closed graphs in the 3-sphere. -/
theorem sum_drawnSphere_mem {n : ℕ} (c : Fin n → k)
    (Λ : Fin n → Diagram (Boundary.empty : Boundary V) Boundary.empty)
    (G : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hG : ∀ i, (Λ i).IsPresentedBy (G i)) (h : ∑ i, c i • (G i).eval θ = 0) (w : ℤ) :
    ∑ i, Finsupp.single (drawnSphere (Λ i) w) (c i) ∈
      skeinRelations k θ DecoratedSurface.empty DecoratedSurface.empty :=
  let S := CGP.halfSpaceSphereDrawing (Diagram.void (C := V) rfl rfl)
  sum_closed_mem (W := DecoratedCobordismTest.sphereThree) (β := S.chart)
    ⟨contMDiffOn_univ.1 S.2.2.2.1, fun p => S.2.2.2.2.2 p trivial, S.2.2.2.2.1.mono (subset_univ _)⟩
    c Λ G hG h (fun i => (drawnSphere (Λ i) w).graph)
    (fun i => figure_eq_image (drawnSphere (Λ i) w).graph univ_nonempty rfl rfl) w

/-- **Closed graphs in the 3-sphere of the same value are equal by calculus.** -/
theorem isEqualInCalculus_drawnSphere
    {Λ Λ' : Diagram (Boundary.empty : Boundary V) Boundary.empty}
    {E E' : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) (hE' : Λ'.IsPresentedBy E') (n : ℤ) (h : E.eval θ = E'.eval θ) :
    IsEqualInCalculus k θ (drawnSphere Λ n) (drawnSphere Λ' n) := by
  refine ⟨BordismB.Equiv.refl _, ?_⟩
  have := sum_drawnSphere_mem (k := k) (θ := θ) ![1, -1] ![Λ, Λ'] ![E, E']
    (Fin.forall_fin_two.2 ⟨hE, hE'⟩) (by simp [h]) n
  rw [Fin.sum_univ_two] at this
  simpa [sub_eq_add_neg] using this

/-- **The unknot** of the colour `X` in the 3-sphere is `dim X` times the 3-sphere without graph. -/
theorem unknot_sub_mem (X : V) (d : k) (hd : TensorCat.ribbonDim θ X = d • 𝟙 (𝟙_ V)) (n : ℤ) :
    Finsupp.single (drawnSphere (Diagram.roundAnnulus X true) n) 1 -
      Finsupp.single (voidSphere V n) d ∈
        skeinRelations k θ DecoratedSurface.empty DecoratedSurface.empty := by
  obtain ⟨Λ, hΛ, hv⟩ := exists_isDiffeomorphic_voidSphere (V := V) n
  obtain ⟨D', hD', hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus X
  have hX : RibbonDiagramB.eval θ (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure =
      d • 𝟙 (𝟙_ V) := by
    rw [← hd, RibbonDiagramB.eval_closure, TensorCat.ribbonDim,
      TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  have h := sum_drawnSphere_mem (k := k) (θ := θ) ![1, -d] ![Diagram.roundAnnulus X true, Λ]
    ![_, RibbonDiagramB.id FreeMonoidalCategory.unit] (Fin.forall_fin_two.2
      ⟨⟨D', hD', hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩, hΛ⟩)
    (by
      rw [Fin.sum_univ_two]
      exact (congrArg₂ (· + ·) ((one_smul k _).trans hX) (neg_smul d _)).trans (add_neg_cancel _)) n
  have h' := Submodule.smul_mem _ d
    (isEqualInCalculus_of_isDiffeomorphic (k := k) (θ := θ) hv).2
  have := Submodule.add_mem _ h h'
  rw [Fin.sum_univ_two] at this
  simpa [smul_sub, sub_eq_add_neg] using this

section Numbers

open TensorCat TensorCat.Pointed

variable {G : Type*} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}
  {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} {S S' : DecoratedSurface (Pointed b)}

open Classical in
/-- In a skein relation over `ℤ/2` the coefficients of the graphs whose coupons are all `1` add up
to zero. -/
theorem sum_isUnital {W : BordismB S.surface S'.surface} {n : ℕ} {c : Fin n → ZMod 2}
    {R : Fin n → CobordismGraph (S := S) (S' := S') W} (h : IsSkeinRelation θ c R) :
    ∑ i, c i * (if ManifoldFigure.IsUnital (R i).figure then 1 else 0 : ZMod 2) = 0 := by
  obtain ⟨β, X, Y, D, E, -, hout, hin, hdef, hsum⟩ := h
  have key : ∀ i, (if ManifoldFigure.IsUnital (R i).figure then 1 else 0 : ZMod 2) =
      (if ∀ j, (ManifoldFigure.part (R j).figure (β '' Icc 0 1)ᶜ).IsUnital then 1 else 0) *
        scalar ((E i).eval θ) := by
    intro i
    have h0 : (D i).figure.arrows = (E i).figure.arrows := by
      obtain ⟨D', hD', hE⟩ := hdef i
      rw [← hE]
      exact hD'.couponColours_eq
    have h1 : ManifoldFigure.IsUnital (R i).figure ↔ scalar ((E i).eval θ) = 1 ∧
        ∀ j, (ManifoldFigure.part (R j).figure (β '' Icc 0 1)ᶜ).IsUnital := by
      rw [ManifoldFigure.isUnital_iff_part _ (β '' Icc 0 1), hin i, Figure.isUnital_image_iff, h0,
        RibbonDiagramB.arrows_figure, ← RibbonDiagramB.scalar_eval_eq_one_iff θ (E i)]
      exact and_congr_right fun _ => ⟨fun h j => hout i j ▸ h, fun h => h i⟩
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    by_cases hA : scalar ((E i).eval θ) = 1
    · by_cases hB : ∀ j, (ManifoldFigure.part (R j).figure (β '' Icc 0 1)ᶜ).IsUnital
      · rw [if_pos (h1.mpr ⟨hA, hB⟩), if_pos hB, hA, mul_one]
      · rw [if_neg fun h => hB (h1.mp h).2, if_neg hB, zero_mul]
    · rw [if_neg fun h => hA (h1.mp h).1, (h2 _).resolve_right hA, mul_zero]
  have h3 := congrArg scalar hsum
  rw [scalar_sum_smul, scalar_zero] at h3
  refine (Finset.sum_congr rfl fun i _ => (congrArg (c i * ·) (key i)).trans
    (mul_left_comm _ _ _)).trans ?_
  rw [← Finset.mul_sum, h3, mul_zero]

/-- **What is not equal**: over `ℤ/2` a graph whose coupons are all `1` is equal by calculus only to
graphs of this kind, with the same weight. -/
theorem isUnital_of_isEqualInCalculus {M M' : DecoratedCobordism S S'}
    (h : IsEqualInCalculus (ZMod 2) θ M M') (hM : ManifoldFigure.IsUnital M.graph.figure) :
    ManifoldFigure.IsUnital M'.graph.figure ∧ M'.weight = M.weight := by
  classical
  let v (N : DecoratedCobordism S S') : ZMod 2 :=
    if ManifoldFigure.IsUnital N.graph.figure ∧ N.weight = M.weight then 1 else 0
  have hv : skeinRelations (ZMod 2) θ S S' ≤
      LinearMap.ker (Finsupp.linearCombination (ZMod 2) v) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨N, N', ⟨ψ, -, hψ, hw⟩, rfl⟩ | ⟨W, w, n, c, R, hR, rfl⟩)
    · have hu : ManifoldFigure.IsUnital N'.graph.figure ↔ ManifoldFigure.IsUnital N.graph.figure :=
        hψ ▸ Set.forall_mem_image
      have : v N = v N' := if_congr (and_congr hu.symm (hw ▸ Iff.rfl)) rfl rfl
      simp [this]
    · have := sum_isUnital hR
      by_cases hw : w = M.weight
      · simpa [v, hw] using this
      · simp [v, hw]
  have h1 := hv h.2
  by_contra hM'
  have e1 : v M = 1 := if_pos ⟨hM, rfl⟩
  have e2 : v M' = 0 := if_neg hM'
  simp [e1, e2] at h1

/-- A closed diagram in the 3-sphere has only coupons `1` exactly when its value is `1`. -/
theorem isUnital_drawnSphere_iff
    {Λ : Diagram (Boundary.empty : Boundary (Pointed b)) Boundary.empty}
    {E : RibbonDiagramB (Pointed b) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) (n : ℤ) :
    ManifoldFigure.IsUnital (drawnSphere Λ n).graph.figure ↔ scalar (E.eval θ) = 1 := by
  obtain ⟨D, hD, hd⟩ := hE
  have h0 : Λ.figure.arrows = E.figure.arrows := hD ▸ hd.couponColours_eq.symm
  refine (iff_of_eq (congrArg ManifoldFigure.IsUnital
    (figure_eq_image (drawnSphere Λ n).graph univ_nonempty rfl rfl))).trans
    ((Figure.isUnital_image_iff _ Λ.figure).trans ?_)
  rw [h0, RibbonDiagramB.arrows_figure, RibbonDiagramB.scalar_eval_eq_one_iff θ E]

/-- **Closed graphs in the 3-sphere over `ℤ/2`** are equal by calculus exactly when their values
are. -/
theorem isEqualInCalculus_drawnSphere_iff
    {Λ Λ' : Diagram (Boundary.empty : Boundary (Pointed b)) Boundary.empty}
    {E E' : RibbonDiagramB (Pointed b) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) (hE' : Λ'.IsPresentedBy E') (n : ℤ) :
    IsEqualInCalculus (ZMod 2) θ (drawnSphere Λ n) (drawnSphere Λ' n) ↔ E.eval θ = E'.eval θ := by
  refine ⟨fun h => hom_ext ?_, isEqualInCalculus_drawnSphere hE hE' n⟩
  have h1 := fun hu => (isUnital_of_isEqualInCalculus h hu).1
  have h2 := fun hu => (isUnital_of_isEqualInCalculus (isEqualInCalculus_equivalence.symm h) hu).1
  rw [isUnital_drawnSphere_iff (θ := θ) hE, isUnital_drawnSphere_iff (θ := θ) hE'] at h1 h2
  have h3 : ∀ x y : ZMod 2, (x = 1 → y = 1) → (y = 1 → x = 1) → x = y := by decide
  exact h3 _ _ h1 h2

end Numbers

end FurtherTheorems.GeneralisedOrbifolds.CalculusSanity

end
