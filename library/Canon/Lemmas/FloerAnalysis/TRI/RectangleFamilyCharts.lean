/-
The local structure of the spaces of rectangles of a family at all heights.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuliLocal
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily

/-!
# Rectangles of a family near a point, at every height

A rectangle is regular either in its own frame or, where the height is low, in that of the turned
family.  The turn is a homeomorphism of the spaces of rectangles of a class and of the turned
class, so the local structure at a regular rectangle of the turned family is carried back, and a
regular class of index `μ` is a manifold of dimension `μ + 1` at all heights.

## Main results

* `FloerAnalysis.CloseMaps.JoinsCloseMaps.comp_equiv`: close maps are joined after renaming.
* `FloerAnalysis.index_add_one_nonneg_of_family`: a nonempty class has index at least `-1`.
* `FloerAnalysis.exists_family_chart`: the chart at a rectangle of any height.
* `FloerAnalysis.discreteTopology_family`: classes of index `-1`.
* `FloerAnalysis.exists_family_curveChart`: classes of index `0` are curves.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis.CloseMaps
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

/-- Close maps with boundary in some sets are joined when the sets are renamed. -/
theorem CloseMaps.JoinsCloseMaps.comp_equiv {X ι κ : Type*} [TopologicalSpace X] {T : ι → Set X}
    {N : Set (X × X)} (h : JoinsCloseMaps T N) (σ : κ ≃ ι) : JoinsCloseMaps (T ∘ σ) N := by
  intro u v A hA hcov hu hv huv hN
  obtain ⟨H, hH⟩ := h u v (A ∘ σ.symm) (fun i => hA _)
    (fun z hz => (hcov z hz).elim fun k hk => ⟨σ k, by simpa using hk⟩)
    (fun i => by simpa using hu (σ.symm i)) (fun i => by simpa using hv (σ.symm i))
    (fun i i' hne => huv _ _ fun e => hne (σ.symm.injective e)) hN
  exact ⟨H, fun τ z hz => ⟨fun k hk => (hH τ z hz).1 (σ k) (by simpa using hk), (hH τ z hz).2⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c e : Fin d → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : RectangleFields S d} {x y z v : SymmetricProductSpace S d}
  {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
    (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v} {μ : ℤ}

omit [CompactSpace S] in
/-- **A class with a rectangle has index at least `-1`** when each of its rectangles is regular in
its own or in the turned frame. -/
theorem index_add_one_nonneg_of_family
    (hreg : ∀ q ∈ rectangleModuli J R, (1 / 5 ≤ q.1 ∧ IsRegularRectangle a b c e p J q) ∨
      IsRegularRectangle b c e a p (turnedFamily J) (turnPair q))
    (hμ : Polygon.IsRectangleClassIndex a b c e R μ)
    (hμ' : Polygon.IsRectangleClassIndex b c e a (turnClass R) μ)
    (hne : (rectangleModuli J R).Nonempty) : -1 ≤ μ := by
  obtain ⟨q, hq⟩ := hne
  rcases hreg q hq with ⟨-, h⟩ | h
  · linarith [h.index_add_one_nonneg hq hμ]
  · linarith [h.index_add_one_nonneg (turnPair_mem hq) hμ']

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {N : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)}

/-- **The chart at a rectangle of any height**: a class of index `μ` whose rectangles are regular
in one of the two frames is a manifold of dimension `μ + 1`. -/
theorem exists_family_chart (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsMovedRectangleFamily V g P σ J)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hcoef' : HasRectangleCoefficients b c e a V g (turnedPaths P) (turnedShifts σ))
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hsec : HasNearbyRectangleSections a b c e p (fun _ : Unit => J) fun _ => rectangleModuli J R)
    (hsec' : HasNearbyRectangleSections b c e a p (fun _ : Unit => turnedFamily J)
      fun _ => rectangleModuli (turnedFamily J) (turnClass R))
    (hsol : HasBandRectangles a b c e p J) (hsol' : HasBandRectangles b c e a p (turnedFamily J))
    (hreg : ∀ q ∈ rectangleModuli J R, (1 / 5 ≤ q.1 ∧ IsRegularRectangle a b c e p J q) ∨
      IsRegularRectangle b c e a p (turnedFamily J) (turnPair q))
    (hμ : Polygon.IsRectangleClassIndex a b c e R μ)
    (hμ' : Polygon.IsRectangleClassIndex b c e a (turnClass R) μ) {n : ℕ} (hn : μ + 1 = n)
    (m : rectangleModuli J R) :
    ∃ f : OpenPartialHomeomorph (rectangleModuli J R) (EuclideanSpace ℝ (Fin n)),
      m ∈ f.source := by
  rcases hreg m.1 m.2 with ⟨-, h⟩ | h
  · exact exists_rectangle_chart hp hp' hcoef hJ hN hopen hdiag hsec hsol h hμ hn
  · have hN' : JoinsCloseMaps ![torus fun k => range (b k), torus fun k => range (c k),
        torus fun k => range (e k), torus fun k => range (a k)] N := by
      convert hN.comp_equiv (finRotate 4) using 1
      funext k
      fin_cases k <;> rfl
    obtain ⟨f, hf⟩ := exists_rectangle_chart hp hp' hcoef' hJ.turned hN' hopen hdiag hsec' hsol'
      (m₀ := turnHomeomorph R m) h hμ' hn
    exact ⟨(turnHomeomorph R).toOpenPartialHomeomorph.trans f, by simpa using hf⟩

/-- **A regular class of index `-1` is discrete.** -/
theorem discreteTopology_family (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsMovedRectangleFamily V g P σ J)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hcoef' : HasRectangleCoefficients b c e a V g (turnedPaths P) (turnedShifts σ))
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hsec : HasNearbyRectangleSections a b c e p (fun _ : Unit => J) fun _ => rectangleModuli J R)
    (hsec' : HasNearbyRectangleSections b c e a p (fun _ : Unit => turnedFamily J)
      fun _ => rectangleModuli (turnedFamily J) (turnClass R))
    (hsol : HasBandRectangles a b c e p J) (hsol' : HasBandRectangles b c e a p (turnedFamily J))
    (hreg : ∀ q ∈ rectangleModuli J R, (1 / 5 ≤ q.1 ∧ IsRegularRectangle a b c e p J q) ∨
      IsRegularRectangle b c e a p (turnedFamily J) (turnPair q))
    (hμ : Polygon.IsRectangleClassIndex a b c e R (-1))
    (hμ' : Polygon.IsRectangleClassIndex b c e a (turnClass R) (-1)) :
    DiscreteTopology (rectangleModuli J R) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun m => ?_
  obtain ⟨f, hf⟩ := exists_family_chart hp hp' hJ hcoef hcoef' hN hopen hdiag hsec hsec' hsol
    hsol' hreg hμ hμ' (n := 0) (by norm_num) m
  convert f.open_source
  exact (eq_singleton_iff_unique_mem.2
    ⟨hf, fun w hw => f.injOn hw hf (Subsingleton.elim _ _)⟩).symm

/-- **A regular class of index `0` is a curve.** -/
theorem exists_family_curveChart (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsMovedRectangleFamily V g P σ J) (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hcoef' : HasRectangleCoefficients b c e a V g (turnedPaths P) (turnedShifts σ))
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hsec : HasNearbyRectangleSections a b c e p (fun _ : Unit => J) fun _ => rectangleModuli J R)
    (hsec' : HasNearbyRectangleSections b c e a p (fun _ : Unit => turnedFamily J)
      fun _ => rectangleModuli (turnedFamily J) (turnClass R))
    (hsol : HasBandRectangles a b c e p J) (hsol' : HasBandRectangles b c e a p (turnedFamily J))
    (hreg : ∀ q ∈ rectangleModuli J R, (1 / 5 ≤ q.1 ∧ IsRegularRectangle a b c e p J q) ∨
      IsRegularRectangle b c e a p (turnedFamily J) (turnPair q))
    (hμ : Polygon.IsRectangleClassIndex a b c e R 0)
    (hμ' : Polygon.IsRectangleClassIndex b c e a (turnClass R) 0) (m : rectangleModuli J R) :
    ∃ Φ : OpenPartialHomeomorph (rectangleModuli J R) ℝ, m ∈ Φ.source := by
  obtain ⟨f, hf⟩ := exists_family_chart hp hp' hJ hcoef hcoef' hN hopen hdiag hsec hsec' hsol
    hsol' hreg hμ hμ' (n := 1) (by norm_num) m
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)
  exact ⟨f.trans φ.toOpenPartialHomeomorph, by simpa using hf⟩

end FloerAnalysis
