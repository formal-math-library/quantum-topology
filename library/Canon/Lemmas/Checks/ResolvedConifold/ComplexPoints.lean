import Canon.Lemmas.Checks.ResolvedConifold.ToricCharts
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherNotions.ConifoldContraction
import Canon.Lemmas.StatementNotions.ChernForm.LinePoints

/-!
# The complex points of the resolved conifold

The total space of two tautological lines over the projective line is a scheme.  Its complex points
over a standard chart have three coordinates: the ratio of the homogeneous coordinates and the two
fibre coordinates.  They are glued as the toric charts of the resolved conifold in real coordinates,
so that these points are the resolved conifold, and those of the zero section are its zero section.

## Main results

* `Checks.ResolvedConifold.bijective_presentation`: the functions over a standard chart.
* `Checks.ResolvedConifold.exists_homeomorph_resolvedConifold`: the comparison.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten StatementNotions
open StatementNotions.GromovWitten StatementNotions.SchemePoints
open FurtherNotions.ConifoldContraction
open Scheme.ValuedPoints (evalOrZero)
open ClassicalLanglands (restrictFun)
open tautologicalSpace
open SharedLemmasB (toricChart axisVector)

namespace Checks.ResolvedConifold

/-- The functions on the affine space over an affine scheme are the polynomials in its
coordinates over the functions on the base. -/
theorem bijective_eval₂Hom_coord (n : Type) (S : Scheme.{0}) [IsAffine S] :
    Function.Bijective (MvPolynomial.eval₂Hom (𝔸(n; S) ↘ S).appTop.hom (AffineSpace.coord S) :
      MvPolynomial n Γ(S, ⊤) →+* Γ(𝔸(n; S), ⊤)) := by
  have h := AffineSpace.isoOfIsAffine_hom_appTop (n := n) (S := S)
  have h1 : IsIso ((AffineSpace.isoOfIsAffine n S).hom.app ⊤) := inferInstance
  have h2 : IsIso ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (MvPolynomial.eval₂Hom
      (𝔸(n; S) ↘ S).appTop.hom (AffineSpace.coord S))) := h ▸ h1
  have h3 := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).hom (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom (𝔸(n; S) ↘ S).appTop.hom (AffineSpace.coord S)))
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (MvPolynomial.eval₂Hom
    (𝔸(n; S) ↘ S).appTop.hom (AffineSpace.coord S)))

/-- The resolved conifold as a complex scheme: the total space of two tautological lines. -/
abbrev conifold : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk ((tautologicalSpace ℂ (Fin 2)).hom ≫ (projectiveLine ℂ).hom)

/-- The part of the resolved conifold over a standard chart of the line. -/
abbrev part (σ : Fin 2) : conifold.left.Opens :=
  (tautologicalSpace ℂ (Fin 2)).hom ⁻¹ᵁ standardChart ℂ σ

/-- The ratio of the homogeneous coordinates on a part of the resolved conifold. -/
def ratio (σ i : Fin 2) : Γ(conifold.left, part σ) :=
  (tautologicalSpace ℂ (Fin 2)).hom.app (standardChart ℂ σ) (GromovWitten.coordinateRatio ℂ σ i)

/-- The constants on a part come from the line. -/
theorem constHom_part (σ : Fin 2) (c : ℂ) : constHom (X := conifold) (part σ) c =
    (tautologicalSpace ℂ (Fin 2)).hom.app (standardChart ℂ σ)
      (constHom (X := projectiveLine ℂ) (standardChart ℂ σ) c) := by
  have h := Scheme.Hom.appLE_comp_appLE (tautologicalSpace ℂ (Fin 2)).hom (projectiveLine ℂ).hom ⊤
    (standardChart ℂ σ) (part σ) (le_preimage_top (X := projectiveLine ℂ) _) le_rfl
  rw [← Scheme.Hom.appLE_eq_app]
  exact (ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (.of ℂ)).inv c)).symm

/-- The numbering of the three coordinates over the chart `σ`: the ratio of the homogeneous
coordinates, the fibre coordinate of the copy `σ` and that of the other copy. -/
def copies (σ : Fin 2) : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
  (Equiv.sumCongr (Equiv.addRight σ) (Equiv.refl _)).trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv)

/-- The polynomials in the ratio of the homogeneous coordinates and the fibre coordinates as
functions on a part. -/
def presentation (σ : Fin 2) : MvPolynomial (Fin 3) ℂ →+* Γ(conifold.left, part σ) :=
  MvPolynomial.eval₂Hom (constHom (part σ))
    ![ratio σ (σ + 1), fibreCoordinate ℂ (Fin 2) σ σ, fibreCoordinate ℂ (Fin 2) σ (σ + 1)]

/-- The functions on a chart of the line as functions on the open subscheme. -/
def chartRestriction (σ : Fin 2) :
    Γ((projectiveLine ℂ).left, standardChart ℂ σ) →+* Γ((standardChart ℂ σ).toScheme, ⊤) :=
  ((standardChart ℂ σ).ι.appLE (standardChart ℂ σ) ⊤ (by simp)).hom

/-- The functions from the line in a chart of the resolved conifold. -/
theorem chart_appLE_app (σ : Fin 2) (r : Γ((projectiveLine ℂ).left, standardChart ℂ σ)) :
    (chart ℂ (Fin 2) σ).appLE (part σ) ⊤ (top_le_preimage ℂ (Fin 2) σ)
        ((tautologicalSpace ℂ (Fin 2)).hom.app (standardChart ℂ σ) r) =
      (𝔸(Fin 2; standardChart ℂ σ) ↘ standardChart ℂ σ).appTop (chartRestriction σ r) := by
  have h₀ := top_le_preimage ℂ (Fin 2) σ
  rw [← Scheme.Hom.appLE_eq_app, appLE_appLE _ _ (chart_hom ℂ (Fin 2) σ) le_rfl h₀ (by
    rw [← chart_hom]; exact h₀)]
  refine (appLE_appLE (V := ⊤) _ _ rfl (by simp) le_rfl _ r).symm.trans ?_
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _ (U := ⊤)) _

/-- The ratio of the homogeneous coordinates as a value of a polynomial. -/
theorem presentation_X_ratio (σ : Fin 2) (k : Fin 1) :
    presentation σ (MvPolynomial.X (copies σ (.inr k))) = ratio σ (σ + 1) := by
  have h : copies σ (.inr k) = 0 := by fin_cases σ <;> fin_cases k <;> rfl
  rw [h]
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- The fibre coordinates as values of polynomials. -/
theorem presentation_X_fibre (σ l : Fin 2) :
    presentation σ (MvPolynomial.X (copies σ (.inl l))) = fibreCoordinate ℂ (Fin 2) σ l := by
  refine (MvPolynomial.eval₂Hom_X' _ _ _).trans ?_
  fin_cases σ <;> fin_cases l <;> rfl

/-- **The functions on a part are the polynomials** in the ratio of the homogeneous coordinates and
the two fibre coordinates. -/
theorem bijective_presentation (σ : Fin 2) : Function.Bijective (presentation σ) := by
  have hS : IsAffine (standardChart ℂ σ) := isAffineOpen_lineChart σ
  have hθ : Function.Bijective (chartRestriction σ) :=
    bijective_appLE (standardChart ℂ σ).ι (by simp) _
  let e : MvPolynomial (Fin 3) ℂ ≃+* MvPolynomial (Fin 2) (MvPolynomial (Fin 1) ℂ) :=
    (MvPolynomial.renameEquiv ℂ (copies σ).symm).toRingEquiv.trans
      (MvPolynomial.sumRingEquiv ℂ (Fin 2) (Fin 1))
  let θ : MvPolynomial (Fin 1) ℂ →+* Γ((standardChart ℂ σ).toScheme, ⊤) :=
    (chartRestriction σ).comp (linePresentation σ)
  have hθ' : Function.Bijective θ := hθ.comp (linePresentation_bijective σ)
  let E := MvPolynomial.eval₂Hom (𝔸(Fin 2; standardChart ℂ σ) ↘ standardChart ℂ σ).appTop.hom
    (AffineSpace.coord (standardChart ℂ σ).toScheme)
  have hE : Function.Bijective E := bijective_eval₂Hom_coord (Fin 2) (standardChart ℂ σ).toScheme
  let c : Γ(conifold.left, part σ) →+* Γ(𝔸(Fin 2; standardChart ℂ σ), ⊤) :=
    ((chart ℂ (Fin 2) σ).appLE (part σ) ⊤ (top_le_preimage ℂ (Fin 2) σ)).hom
  have hc : Function.Bijective c :=
    bijective_appLE _ (preimage_standardChart ℂ (Fin 2) σ) _
  have key : c.comp (presentation σ) = (E.comp (MvPolynomial.map θ)).comp e.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · have h1 : e (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by simp [e]
      have h2 : presentation σ (MvPolynomial.C a) = constHom (part σ) a :=
        MvPolynomial.eval₂Hom_C _ _ _
      show c (presentation σ (MvPolynomial.C a)) = E (MvPolynomial.map θ (e (MvPolynomial.C a)))
      rw [h1, h2, MvPolynomial.map_C, constHom_part]
      refine (chart_appLE_app σ _).trans ((MvPolynomial.eval₂Hom_C _ _ _).trans ?_).symm
      exact congrArg (fun r => (𝔸(Fin 2; standardChart ℂ σ) ↘ standardChart ℂ σ).appTop
        (chartRestriction σ r)) (RingHom.congr_fun (linePresentation_comp_C σ) a)
    · obtain ⟨j, rfl⟩ := (copies σ).surjective i
      show c (presentation σ (MvPolynomial.X (copies σ j))) =
        E (MvPolynomial.map θ (e (MvPolynomial.X (copies σ j))))
      rcases j with l | k
      · have h1 : e (MvPolynomial.X (copies σ (.inl l))) = MvPolynomial.X l := by simp [e]
        rw [h1, MvPolynomial.map_X, presentation_X_fibre]
        exact (chart_fibreCoordinate ℂ (Fin 2) σ l).trans (MvPolynomial.eval₂Hom_X' _ _ _).symm
      · have h1 : e (MvPolynomial.X (copies σ (.inr k))) = MvPolynomial.C (MvPolynomial.X k) := by
          simp [e]
        rw [h1, MvPolynomial.map_C, presentation_X_ratio]
        refine (chart_appLE_app σ _).trans ((MvPolynomial.eval₂Hom_C _ _ _).trans ?_).symm
        exact congrArg (fun r => (𝔸(Fin 2; standardChart ℂ σ) ↘ standardChart ℂ σ).appTop
          (chartRestriction σ r))
            ((linePresentation_X σ k).trans (coordinateRatio_eq ℂ σ (σ + 1)).symm)
  have h1 : Function.Bijective (c.comp (presentation σ)) := by
    rw [key]
    exact (hE.comp ⟨MvPolynomial.map_injective θ hθ'.1, MvPolynomial.map_surjective θ hθ'.2⟩).comp
      e.bijective
  exact (Function.Bijective.of_comp_iff' hc (presentation σ)).1 h1

/-- A part over a standard chart is affine. -/
theorem isAffineOpen_part (σ : Fin 2) : IsAffineOpen (part σ) := by
  have hS : IsAffine (standardChart ℂ σ) := isAffineOpen_lineChart σ
  rw [part, preimage_standardChart]
  exact isAffineOpen_opensRange _

/-- The coordinates of the points over a standard chart of the line. -/
def pointChart (σ : Fin 2) : pointsIn (X := conifold) (part σ) ≃ₜ (Fin 3 → ℂ) :=
  (SchemePoints.chart (isAffineOpen_part σ) (bijective_presentation σ).2
      (MvPolynomial.eval₂Hom_comp_C _ _)).trans <|
    (Homeomorph.setCongr (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (bijective_presentation σ).1]
      exact Set.eq_univ_of_forall fun a q hq => by rw [Ideal.mem_bot.1 hq, map_zero])).trans <|
    Homeomorph.Set.univ (Fin 3 → ℂ)

/-- The first coordinate is the ratio of the homogeneous coordinates. -/
theorem pointChart_zero (σ : Fin 2) (p : pointsIn (X := conifold) (part σ)) :
    pointChart σ p 0 = evalHom p.1 p.2 (ratio σ (σ + 1)) :=
  congrArg (evalHom p.1 p.2) (MvPolynomial.eval₂Hom_X' _ _ _)

/-- The other coordinates are the fibre coordinates. -/
theorem pointChart_fibre (σ l : Fin 2) (p : pointsIn (X := conifold) (part σ)) :
    (if l = σ then pointChart σ p 1 else pointChart σ p 2) =
      evalHom p.1 p.2 (fibreCoordinate ℂ (Fin 2) σ l) := by
  have h1 : pointChart σ p 1 = evalHom p.1 p.2 (fibreCoordinate ℂ (Fin 2) σ σ) :=
    congrArg (evalHom p.1 p.2) (MvPolynomial.eval₂Hom_X' _ _ _)
  have h2 : pointChart σ p 2 = evalHom p.1 p.2 (fibreCoordinate ℂ (Fin 2) σ (σ + 1)) :=
    congrArg (evalHom p.1 p.2) (MvPolynomial.eval₂Hom_X' _ _ _)
  split_ifs with h
  · rw [h1, h]
  · rw [h2]
    congr 2
    revert h
    fin_cases σ <;> fin_cases l <;> simp

/-- The ratios of the homogeneous coordinates in a chart. -/
theorem evalHom_ratio (σ i : Fin 2) (p : pointsIn (X := conifold) (part σ)) :
    evalHom p.1 p.2 (ratio σ i) = axisVector σ (pointChart σ p 0) i := by
  rw [axisVector]
  split_ifs with h
  · rw [h, ratio, coordinateRatio_self_eq_one, map_one, map_one]
  · rw [pointChart_zero]
    congr 2
    revert h
    fin_cases σ <;> fin_cases i <;> simp

/-- The coordinates of the two vectors of a point. -/
theorem evalOrZero_vectorCoordinate (σ i l : Fin 2) (p : pointsIn (X := conifold) (part σ)) :
    evalOrZero (vectorCoordinate ℂ i l) p.1 = (toricChart σ (pointChart σ p)).2 i l := by
  have h0 : p.1 ∈ pointsIn (X := conifold) ⊤ := pointsIn_mono le_top p.2
  have h := congrArg (evalHom p.1 p.2) (restrictFun_vectorCoordinate ℂ σ i l)
  rw [map_mul] at h
  refine (evalOrZero_of_mem _ h0).trans ((evalHom_res le_top p.1 p.2 _).symm.trans (h.trans ?_))
  exact congrArg₂ (· * ·) (evalHom_ratio σ i p) (pointChart_fibre σ l p).symm

/-- **The coordinates of a point over both charts are glued as in the toric charts.** -/
theorem toricChart_pointChart {p : analyticPoints conifold} (h₀ : p ∈ pointsIn (part 0))
    (h₁ : p ∈ pointsIn (part 1)) :
    toricChart 0 (pointChart 0 ⟨p, h₀⟩) = toricChart 1 (pointChart 1 ⟨p, h₁⟩) := by
  have hp : p ∈ pointsIn (part 0 ⊓ part 1) := by
    rw [pointsIn_inf]
    exact ⟨h₀, h₁⟩
  have hr := congrArg (evalHom p hp) (restrictFun_app_coordinateRatio_mul
    (tautologicalSpace ℂ (Fin 2)).hom 0 1 0 inf_le_left inf_le_right)
  have hf (l : Fin 2) := congrArg (evalHom p hp) (fibreCoordinate_one ℂ (Fin 2) l
    (T := part 0 ⊓ part 1) inf_le_left inf_le_right)
  have e₀ (f : Γ(conifold.left, part 0)) :
      evalHom p hp (restrictFun inf_le_left f) = evalHom p h₀ f := evalHom_res inf_le_left p hp f
  have e₁ (f : Γ(conifold.left, part 1)) :
      evalHom p hp (restrictFun inf_le_right f) = evalHom p h₁ f := evalHom_res inf_le_right p hp f
  have hr' : evalHom p h₀ (ratio 0 1) * evalHom p h₁ (ratio 1 0) = evalHom p h₀ (ratio 0 0) :=
    (congrArg₂ (· * ·) (e₀ _) (e₁ _)).symm.trans ((map_mul _ _ _).symm.trans (hr.trans (e₀ _)))
  have hf' (l : Fin 2) : evalHom p h₁ (fibreCoordinate ℂ (Fin 2) 1 l) =
      evalHom p h₀ (ratio 0 1) * evalHom p h₀ (fibreCoordinate ℂ (Fin 2) 0 l) :=
    (e₁ _).symm.trans ((hf l).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (e₀ _) (e₀ _))))
  rw [evalHom_ratio 0 1 ⟨p, h₀⟩, evalHom_ratio 1 0 ⟨p, h₁⟩, evalHom_ratio 0 0 ⟨p, h₀⟩] at hr'
  simp only [evalHom_ratio 0 1 ⟨p, h₀⟩, ← pointChart_fibre 1 _ ⟨p, h₁⟩,
    ← pointChart_fibre 0 _ ⟨p, h₀⟩] at hf'
  refine (SharedLemmasB.toricChart_zero_eq_one_iff _ _).2 ⟨?_, ?_, ?_⟩
  · simpa [axisVector] using hr'
  · simpa [axisVector] using hf' 1
  · simpa [axisVector] using hf' 0

/-- Every point lies over a standard chart of the line. -/
theorem exists_mem_part (p : analyticPoints conifold) : ∃ σ, p ∈ pointsIn (part σ) :=
  Set.mem_iUnion.1 ((iUnion_pointsIn (X := conifold) (U := part)
    (iSup_preimage_standardChart (tautologicalSpace ℂ (Fin 2)).hom)).ge (Set.mem_univ p))

/-- A point over a chart with a ratio of homogeneous coordinates other than zero lies over both
charts. -/
theorem mem_part_of_ne_zero {σ : Fin 2} {p : analyticPoints conifold} (h : p ∈ pointsIn (part σ))
    (h0 : pointChart σ ⟨p, h⟩ 0 ≠ 0) (τ : Fin 2) : p ∈ pointsIn (part τ) := by
  have h1 : conifold.left.basicOpen (ratio σ (σ + 1)) ≤ part (σ + 1) := by
    rw [ratio, ← Scheme.preimage_basicOpen, basicOpen_coordinateRatio_eq]
    exact Scheme.Hom.preimage_mono _ inf_le_right
  rw [pointChart_zero] at h0
  have h2 : p ∈ pointsIn (part (σ + 1)) :=
    pointsIn_mono h1 ((mem_pointsIn_basicOpen (isAffineOpen_part σ) _ p h).2 h0)
  fin_cases σ <;> fin_cases τ <;> assumption

/-- The points in two toric charts have first coordinates other than zero. -/
theorem ne_zero_of_toricChart_eq {σ τ : Fin 2} (hστ : σ ≠ τ) {x y : Fin 3 → ℂ}
    (h : toricChart σ x = toricChart τ y) : x 0 ≠ 0 := by
  fin_cases σ <;> fin_cases τ
  · exact absurd rfl hστ
  · exact left_ne_zero_of_mul_eq_one ((SharedLemmasB.toricChart_zero_eq_one_iff x y).1 h).1
  · exact right_ne_zero_of_mul_eq_one ((SharedLemmasB.toricChart_zero_eq_one_iff y x).1 h.symm).1
  · exact absurd rfl hστ

/-- The zero section as a morphism of complex schemes. -/
def zeroSectionHom : projectiveLine ℂ ⟶ conifold :=
  Over.homMk (zeroSection ℂ (Fin 2)) (by simp)

/-- A complex point lies on the zero section exactly when its two vectors vanish. -/
theorem mem_range_zeroSectionHom_iff (p : analyticPoints conifold) :
    p ∈ Set.range (FurtherTheory.AnalyticPoints.map zeroSectionHom) ↔
      ∀ i l, evalOrZero (vectorCoordinate ℂ i l) p = 0 := by
  have h0 : p ∈ pointsIn (X := conifold) ⊤ := by rw [pointsIn_top]; trivial
  have h1 (f : Γ(conifold.left, ⊤)) : evalOrZero f p = 0 ↔ (toHom p).appTop f = 0 := by
    rw [evalOrZero_of_mem f h0]
    have h2 : (toHom p).appLE ⊤ ⊤ (le_preimage h0) = (toHom p).appTop := Scheme.Hom.appLE_eq_app _
    refine Iff.trans ?_ (map_eq_zero_iff (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
      (RingEquiv.injective _))
    rw [← h2]
    rfl
  simp only [h1]
  refine Iff.trans ⟨?_, ?_⟩ (exists_comp_zeroSection_iff (toHom p))
  · rintro ⟨q, rfl⟩
    exact ⟨toHom q, rfl⟩
  · rintro ⟨φ, h⟩
    exact FurtherTheory.AnalyticPoints.mem_range_map zeroSectionHom φ h

/-- **The two resolved conifolds agree, and so do their zero sections**: the complex points of the
total space of two tautological lines are the pairs of a line and two vectors in it.  The line is
spanned by the homogeneous coordinates of the point of the projective line below, and the points
whose image lies in the zero section are those of the scheme morphism. -/
theorem exists_homeomorph_resolvedConifold :
    ∃ e : analyticPoints conifold ≃ₜ ConifoldTransition.resolvedConifold,
      (∀ p i l, (e p).1.2 i l = evalOrZero (vectorCoordinate ℂ i l) p) ∧
      (∀ σ p, p ∈ pointsIn (part σ) → (ConifoldTransition.lineProjection (e p).1.1).mulVec
        (fun i => evalOrZero (ratio σ i) p) = fun i => evalOrZero (ratio σ i) p) ∧
      ∀ p, (e p).1 ∈ ConifoldTransition.zeroSection ↔
        p ∈ Set.range (FurtherTheory.AnalyticPoints.map zeroSectionHom) := by
  have hex (p : analyticPoints conifold) : ∃ x : ConifoldTransition.resolvedConifold,
      ∀ σ (h : p ∈ pointsIn (part σ)), x = toricPoint σ (pointChart σ ⟨p, h⟩) := by
    obtain ⟨σ, h⟩ := exists_mem_part p
    refine ⟨toricPoint σ (pointChart σ ⟨p, h⟩), fun τ h' => Subtype.ext ?_⟩
    show toricChart σ _ = toricChart τ _
    fin_cases σ <;> fin_cases τ
    · rfl
    · exact toricChart_pointChart h h'
    · exact (toricChart_pointChart h' h).symm
    · rfl
  choose f hf using hex
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨σ, h⟩ := exists_mem_part p
    refine ContinuousOn.continuousAt (s := pointsIn (part σ)) ?_
      ((isOpen_pointsIn (part σ)).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((isOpenEmbedding_toricPoint σ).continuous.comp (pointChart σ).continuous).congr
      fun q => (hf q.1 σ q.2).symm
  have hopen : IsOpenMap f := fun U hU => by
    have h : f '' U = ⋃ σ, (fun q : pointsIn (part σ) => toricPoint σ (pointChart σ q)) ''
        (Subtype.val ⁻¹' U) := by
      ext x
      simp only [Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨σ, h⟩ := exists_mem_part p
        exact ⟨σ, ⟨p, h⟩, hp, (hf p σ h).symm⟩
      · rintro ⟨σ, q, hq, rfl⟩
        exact ⟨q.1, hq, hf q.1 σ q.2⟩
    rw [h]
    exact isOpen_iUnion fun σ => ((isOpenEmbedding_toricPoint σ).isOpenMap.comp
      (pointChart σ).isOpenMap) _ (hU.preimage continuous_subtype_val)
  have hinj : Function.Injective f := fun p q h => by
    obtain ⟨σ, hp⟩ := exists_mem_part p
    obtain ⟨τ, hq⟩ := exists_mem_part q
    have hp' : p ∈ pointsIn (part τ) := by
      by_cases hστ : σ = τ
      · rwa [← hστ]
      · have h1 := h
        rw [hf p σ hp, hf q τ hq] at h1
        exact mem_part_of_ne_zero hp (ne_zero_of_toricChart_eq hστ (congrArg Subtype.val h1)) τ
    rw [hf p τ hp', hf q τ hq] at h
    exact congrArg Subtype.val ((pointChart τ).injective
      ((isOpenEmbedding_toricPoint τ).injective h))
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨σ, y, hy⟩ := Set.mem_iUnion.1 (SharedLemmasB.iUnion_range_toricChart.ge x.2)
    refine ⟨((pointChart σ).symm y).1, (hf _ σ ((pointChart σ).symm y).2).trans (Subtype.ext ?_)⟩
    show toricChart σ (pointChart σ ((pointChart σ).symm y)) = x
    rw [Homeomorph.apply_symm_apply, hy]
  have hW (p : analyticPoints conifold) (i l : Fin 2) :
      (f p).1.2 i l = evalOrZero (vectorCoordinate ℂ i l) p := by
    obtain ⟨σ, h⟩ := exists_mem_part p
    rw [hf p σ h]
    exact (evalOrZero_vectorCoordinate σ i l ⟨p, h⟩).symm
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen, hW,
    fun σ p hp => ?_, fun p => ?_⟩
  · have h (i : Fin 2) : evalOrZero (ratio σ i) p = axisVector σ (pointChart σ ⟨p, hp⟩ 0) i :=
      (evalOrZero_of_mem _ hp).trans (evalHom_ratio σ i ⟨p, hp⟩)
    show (ConifoldTransition.lineProjection (f p).1.1).mulVec _ = _
    simp only [h, hf p σ hp]
    exact (StatementNotions.HolomorphicVolumeForm.columnLine_spec
      (SharedLemmasB.axisVector_ne_zero σ _)).2
  · rw [mem_range_zeroSectionHom_iff]
    refine (and_iff_right (f p).2).trans ?_
    simp only [← hW]
    exact ⟨fun h i l => congrFun (congrFun h i) l, fun h => funext fun i => funext fun l => h i l⟩

end Checks.ResolvedConifold
