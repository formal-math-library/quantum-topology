/-
The hat differential of a diagram against the differential of its cell code.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex
import Canon.Lemmas.HeegaardFloer.MirrorCode

/-!
# The hat homology of a nice code

Let a pointed diagram with one basepoint have a nice admissible cell code.  When its path counts
as in a nice diagram, non-negative functions with corners of index one are domains of classes and
non-negative domains of index one are empty bigons or squares, the hat Floer homology of the diagram
is the homology of the code.  With the other orientation of the surface the differential of the
code is the transpose, which has a homology of the same dimension.

## Main results

* `FloerAnalysis.CodeCells.hatDifferential_eq_polygonCount`: the coefficients.
* `FloerAnalysis.CodeCells.nonempty_equiv_hatFloerHomology`: the homology.
-/

noncomputable section

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.CodeCells

variable (D : PointedDiagram)
  (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- The path counts as in a nice diagram: an odd number over all classes with one empty bigon or
square as domain, and nothing for the other classes of index one avoiding the basepoints. -/
def CountsPolygons : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
          (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
        Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
            (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
      ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
          (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
        moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ = ∅)

/-- A non-negative function constant on regions, zero at the basepoints, with the corners of two
generators and of Euler measure and point measures one together, is the domain of a class. -/
def RealisesIndexOne : Prop :=
  ∀ (x y : D.Generator) (f : D.Surface → ℤ), (Cells.cellPair D).IsRegionConstant f →
    DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f x.1 y.1 →
    (∀ m, f (D.w m) = 0) → (∀ q, 0 ≤ f q) →
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 = 1 →
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f

/-- A non-negative domain of index one avoiding the basepoints is an empty bigon or square. -/
def IndexOneDomainsArePolygons : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f

variable {D J}

/-- With two or more circles in each family the corners alone give a class. -/
theorem realisesIndexOne_of_two_le (hd : 2 ≤ D.d) : RealisesIndexOne D :=
  fun x y _ hf hK _ _ _ => PointedDiagram.exists_isDomain_of_hasCorners hd x y hf hK

variable {m : ℕ} {w : D.Surface} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin D.d} {B : Finset (Fin m × ZMod 4)}

/-- The only basepoint lies in every component of the complement of a family. -/
theorem base_props (hoff : w ∈ (Cells.cellPair D).off) (hw : ∀ i, D.w i = w) :
    range D.w = {w} ∧ ∀ c, ∀ q ∉ (Cells.cellPair D).union c,
      w ∈ connectedComponentIn ((Cells.cellPair D).union c)ᶜ q := by
  obtain ⟨i, -⟩ :=
    D.lower_component w ((Cells.CurvePair.mem_off_iff (Cells.cellPair D)).1 hoff false)
  refine ⟨Subset.antisymm (range_subset_iff.2 hw) (singleton_subset_iff.2 ⟨i, hw i⟩), ?_⟩
  intro c q hq
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Cells.exists_w_mem_component D c q hq
  rwa [hw j] at hj

variable {σ : Fin m × ZMod 4 ≃ (Cells.cellPair D).Dart}
  {e : {x : Finset (Fin m) // IsGenerator circ x} ≃ D.Generator}

/-- **A coefficient of the hat differential is the number modulo two of the empty bigons and
squares of the code.** -/
theorem hatDifferential_eq_polygonCount (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    (hoff : w ∈ (Cells.cellPair D).off) (hw : ∀ i, D.w i = w) (hbs : HasBigonSquareFaces edge B)
    (hadm : IsAdmissibleCode edge B) (hcount : CountsPolygons D J)
    (hclass : RealisesIndexOne D) (hpoly : IndexOneDomainsArePolygons D)
    (x y : {x : Finset (Fin m) // IsGenerator circ x}) :
    D.hatDifferential J (Finsupp.single (e x) 1) (e y) =
      (polygonCount edge B x.1 y.1 : ZMod 2) := by
  classical
  have : Fintype (Cells.cellPair D).Dart := Fintype.ofFinite _
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  obtain ⟨hrange, hcomp⟩ := base_props hoff hw
  have hindex : ∀ φ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1,
      (∃! μ : ℤ, IsMaslovIndex a b φ μ) ∧ ∀ (μ : ℤ) (f : D.Surface → ℤ),
        IsMaslovIndex a b φ μ → IsDomain a b φ f → (μ : ℚ) = eulerMeasure a b f +
          pointMeasure a b f (e x).1 + pointMeasure a b f (e y).1 := fun φ =>
    ⟨DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses φ, fun μ f hμ hf => D.maslovIndex_eq_measures (e x) (e y) hμ hf⟩
  have hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    hrange ▸ h.isNice hbs
  have hjump := h.eq_zero_of_no_jump hbs hoff hcomp
  have hwf : ∀ {φ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1} {f : D.Surface → ℤ},
      IsDomain a b φ f → (IsWFree a b D.w φ ↔ f w = 0) := fun {φ f} hf => by
    rw [hf.isWFree_iff fun i => D.w_notMem i]
    exact ⟨fun h' => by
      obtain ⟨i, hi⟩ := hrange.symm.subset (mem_singleton w)
      exact hi ▸ h' i, fun h' i => (hw i).symm ▸ h'⟩
  set K : Set (Fin m × ZMod 4 → ℤ) := {F | HeegaardFloer.IsDomain edge B F x.1 y.1 ∧
    (∀ d, 0 ≤ F d) ∧ DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ x.1)
      (fun d => d.1 ∈ y.1) F = 4} with hK
  have hfin : K.Finite := by
    refine (finite_range fun S : Finset (Fin m × ZMod 4) => CodeDarts.ind S).subset ?_
    rintro F ⟨h1, h2, h3⟩
    obtain ⟨S, rfl, -⟩ := CodeDarts.exists_polygon h.isDartCode hbs x.2 y.2 hjump h1 h2 h3
    exact mem_range_self S
  have := hfin.fintype
  have hdom : ∀ F : K, ∃ φ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1,
      IsDomain a b φ (spread w σ F.1) ∧ IsWFree a b D.w φ ∧ IsMaslovIndex a b φ 1 ∧
        (IsPolygonDomain a b 1 (e x).1 (e y).1 (spread w σ F.1) ∨
          IsPolygonDomain a b 2 (e x).1 (e y).1 (spread w σ F.1)) := by
    rintro ⟨F, h1, h2, h3⟩
    have h0 := spread_base (σ := σ) hoff F
    obtain ⟨φ, hφ⟩ := hclass (e x) (e y) _ (isRegionConstant_spread F)
      (hasCorners_spread h hbs he h1) (fun i => (hw i).symm ▸ h0) (spread_nonneg h2) (by
        have h4 := indexSum_code h he x y (spread w σ F)
        rw [show (fun d => (Cells.cellPair D).dartValue (spread w σ F) (σ d)) = F from
          funext (dartValue_spread h hbs h1.1 h1.2.1), h3] at h4
        have hsum := Cells.indexSum_eq_of_isRegionConstant (x := e x) (y := e y) hnice
          (isRegionConstant_spread (w := w) (σ := σ) F) fun i => (hw i).symm ▸ h0
        rw [← h4] at hsum
        push_cast at hsum
        linarith)
    obtain ⟨⟨μ, hμ, -⟩, hform⟩ := hindex φ
    have hμ1 : μ = 1 := by
      have h4 := Cells.indexSum_eq_mul hnice hφ (fun i => (hw i).symm ▸ h0) (hform μ _ hμ hφ)
      rw [← indexSum_code h he x y,
        show (fun d => (Cells.cellPair D).dartValue (spread w σ F) (σ d)) = F from
          funext (dartValue_spread h hbs h1.1 h1.2.1), h3] at h4
      omega
    subst hμ1
    exact ⟨φ, hφ, (hwf hφ).2 h0, hμ,
      hpoly _ _ φ _ hφ ((hwf hφ).2 h0) hμ fun p _ => spread_nonneg h2 p⟩
  refine (hatDifferential_single_apply_eq_card D (hcount (e x) (e y)) hindex
    (fun F : K => spread w σ F.1) hdom (fun F F' hFF => ?_) fun φ f hf hφw hμ hp => ?_).trans ?_
  · refine Subtype.ext (funext fun d => ?_)
    rw [← dartValue_spread h hbs F.2.1.1 F.2.1.2.1 d,
      ← dartValue_spread h hbs F'.2.1.1 F'.2.1.2.1 d]
    exact hFF ((Cells.cellPair D).cornerPoint_mem_off _)
  · have hfw := (hwf hf).1 hφw
    have hnn : ∀ d, 0 ≤ (Cells.cellPair D).dartValue f (σ d) := fun d => by
      have h01 := (hp.elim (fun q => q.2.1) fun q => q.2.1) _
        ((Cells.cellPair D).cornerPoint_mem_off (σ d))
      rcases h01 with h' | h' <;> exact le_of_le_of_eq (by norm_num) h'.symm
    refine ⟨⟨fun d => (Cells.cellPair D).dartValue f (σ d),
      isDomain_code h he hf hfw, hnn, ?_⟩, fun q hq =>
        eq_spread h hbs (Cells.CurvePair.isRegionConstant_of_isDomain hf) hfw hq⟩
    rw [indexSum_code h he x y]
    exact Cells.indexSum_eq_four hnice hf (fun i => (hw i).symm ▸ hfw)
      ((hindex φ).2 1 f hμ hf) rfl
  · rw [CodeDarts.polygonCount_eq_ncard h.isDartCode hbs hadm x.2 y.2 hjump, ← hK,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The basepoint of a code of a diagram is off the circles. -/
theorem mem_off_of_isCellCode
    (hcode : IsCellCode (univ : Set D.Surface) (Function.uncurry D.lower)
      (Function.uncurry D.upper) w edge circ B) : w ∈ (Cells.cellPair D).off := by
  obtain ⟨pt, c, -, -, -, -, -, ⟨hw', -⟩, -, -⟩ := hcode
  rw [Cells.CurvePair.mem_off_iff, Bool.forall_bool]
  simp only [Cells.cellPair, Cells.CurvePair.union, curveUnion] at *
  exact ⟨fun h => hw'.2 (Or.inl (by simpa [Function.uncurry] using h)),
    fun h => hw'.2 (Or.inr (by simpa [Function.uncurry] using h))⟩

/-- When the mirror of a code is read, the edges of the code pair the ends. -/
theorem edge_edge_of_reading_mirror
    (h : IsReading (Cells.cellPair D) w (mirrorEdge edge) circ (mirrorBase B) σ)
    (d : Fin m × ZMod 4) : edge (edge d) = d := by
  have := h.isDartCode.edge_edge (mirrorEnd d)
  simp only [mirrorEdge, mirrorEnd_mirrorEnd] at this
  exact mirrorEnd_mirrorEnd (edge (edge d)) ▸ (congrArg mirrorEnd this).trans
    (mirrorEnd_mirrorEnd d)

/-- A diagram with a code of bigons and squares is nice. -/
theorem isNiceDiagram_of_isCellCode
    (hcode : IsCellCode (univ : Set D.Surface) (Function.uncurry D.lower)
      (Function.uncurry D.upper) w edge circ B)
    (hw : ∀ i, D.w i = w) (hbs : HasBigonSquareFaces edge B) :
    Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
  obtain ⟨hrange, -⟩ := base_props (mem_off_of_isCellCode hcode) hw
  rw [hrange]
  rcases exists_isReading (Cells.cellPair D) hcode with ⟨σ, h⟩ | ⟨σ, h⟩
  · exact h.isNice hbs
  · exact h.isNice ((hasBigonSquareFaces_mirror (edge_edge_of_reading_mirror h)).2 hbs)

/-- **The hat Floer homology of a nice admissible diagram is the homology of its cell code.** -/
theorem nonempty_equiv_hatFloerHomology
    (hcode : IsCellCode (univ : Set D.Surface) (Function.uncurry D.lower)
      (Function.uncurry D.upper) w edge circ B)
    (hw : ∀ i, D.w i = w) (hbs : HasBigonSquareFaces edge B) (hadm : IsAdmissibleCode edge B)
    (hcount : CountsPolygons D J) (hclass : RealisesIndexOne D)
    (hpoly : IndexOneDomainsArePolygons D) :
    Nonempty (hatHomology edge circ B ≃ₗ[ZMod 2]
      hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) := by
  rw [HatDifferential.hatFloerHomology_eq]
  have hoff := mem_off_of_isCellCode hcode
  have key : ∀ {edge' : Fin m × ZMod 4 → Fin m × ZMod 4} {B' : Finset (Fin m × ZMod 4)}
      (σ : Fin m × ZMod 4 ≃ (Cells.cellPair D).Dart),
      IsReading (Cells.cellPair D) w edge' circ B' σ → HasBigonSquareFaces edge' B' →
      IsAdmissibleCode edge' B' →
      Nonempty (hatHomology edge' circ B' ≃ₗ[ZMod 2]
        differentialHomology (D.hatDifferential J)) := by
    intro edge' B' σ h hbs' hadm'
    obtain ⟨e, he⟩ := exists_generators h
    exact CodeBridge.nonempty_equiv_differentialHomology edge' circ B' e _ fun x y =>
      hatDifferential_eq_polygonCount h he hoff hw hbs' hadm' hcount hclass hpoly x y
  rcases exists_isReading (Cells.cellPair D) hcode with ⟨σ, h⟩ | ⟨σ, h⟩
  · exact key σ h hbs hadm
  · have hinv := edge_edge_of_reading_mirror h
    obtain ⟨ψ⟩ := key σ h ((hasBigonSquareFaces_mirror hinv).2 hbs)
      ((isAdmissibleCode_mirror hinv).2 hadm)
    have : FiniteDimensional (ZMod 2) (hatHomology edge circ B) :=
      inferInstanceAs (FiniteDimensional (ZMod 2) (_ ⧸ _))
    have : FiniteDimensional (ZMod 2) (hatHomology (mirrorEdge edge) circ (mirrorBase B)) :=
      inferInstanceAs (FiniteDimensional (ZMod 2) (_ ⧸ _))
    exact ⟨(LinearEquiv.ofFinrankEq _ _ (finrank_hatHomology_mirror hinv circ B).symm).trans ψ⟩

end FloerAnalysis.CodeCells
