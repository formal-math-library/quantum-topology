/-
The triangles at a top generator count into the link minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LoopIndex
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEndsInputs
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Quadruple
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.Ends

/-!
# The triangles at a top generator

At a generator of top degree with periodic classes of all jumps the third pair of a quadruple has
a Maslov grading and the triangle classes are rigid at every middle corner, once the pair `(0, 2)`
has a grading.  So at good paths and regular families, which are generic, the triangles count into
the minus complexes for any number of basepoints, provided that the linearised equation of the
triangles is Fredholm of the index of the classes.

## Main results

* `FloerAnalysis.Link.holdsForGenericPaths_triangleEnds`: the ends at generic paths and families.
* `FloerAnalysis.Link.triangleEndsInputs_of_fredholm`: for all such quadruples.
* `FloerAnalysis.Link.LinkPointed.holdsForGenericPaths_triangleEnds`: for valid pairs of numbered
  basepoints.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (J : Fin 4 → Fin 4 → M.PathOn),
    (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ T, 1 ≤ T →
    HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p ∧
      HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)

include hp hp' hfred

/-- **The ends at generic paths and families.**  On an admissible quadruple with a generator `θ`
of top degree with periodic classes of all jumps and Maslov rules on the pairs `(0, 1)` and
`(0, 2)` the triangles count into the minus complexes at the basepoints. -/
theorem holdsForGenericPaths_triangleEnds {M : MultiDiagram 4} {θ : M.Generator 1 2}
    (hadm : M.IsAdmissible) (hjumps : HS.HasPrescribedJumps M θ)
    (htop : MinusMoves.IsTopOfDegree M θ) {N₁ : M.Generator 0 1 → ℤ}
    (h₁ : IsMaslovRule (M.pair 0 1 (by decide)) N₁) {N₂ : M.Generator 0 2 → ℤ}
    (h₂ : IsMaslovRule (M.pair 0 2 (by decide)) N₂) (Δ : MultiAnalyticData M) :
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
        (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) M.w := by
  refine ⟨fun i j P => ∀ h : i < j, Δ.IsGoodPath p i j h.ne P, fun i j hij => ?_, fun J hJ => ?_⟩
  · obtain ⟨U, hU, hd, hgood⟩ :=
      Δ.holdsForGenericPath_isGoodPath hp hp' hij.ne (hadm.pair hij.ne)
    exact ⟨U, hU, hd, fun P hP _ => hgood P hP⟩
  have hgood : ∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j) := fun i j h => hJ i j h h
  refine ⟨fun i j l K => i < j → j < l → Δ.IsRegularFamily p J i j l K, fun i j l hij hjl => ?_,
    fun K _ hF _ => ?_⟩
  · intro T hT
    have hil := hij.trans hjl
    obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij.ne
      hjl.ne hil.ne (hgood i j hij).path (hgood j l hjl).path (hgood i l hil).path hp hp'
      (fun T _ => Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
      (fun T hT => (hfred M Δ J hgood i j l hij hjl T hT).1) T hT
    exact ⟨hex, U, hU, hd, fun L hL _ _ => ⟨hUP L hL, T, hT, L.2⟩⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  refine Δ.minusTriangleEnds_of_rigid h01.ne h12.ne (h01.trans h12).ne hp hp' (hgood 0 1 h01)
    (hgood 1 2 h12) (hgood 0 2 (h01.trans h12))
    (fun T hT => (hfred M Δ J hgood 0 1 2 h01 h12 T hT).1)
    (fun T hT => (hfred M Δ J hgood 0 1 2 h01 h12 T hT).2) (hF 0 1 2 h01 h12 h01 h12) hadm ?_
    fun x y v ψ ψ' μ μ' n n' hμ hμ' hn hn' =>
      LinkPointed.triangle_maslov_rigid_of_joined hjumps rfl h₂ (fun y => ⟨(htop y).choose⟩)
        hμ hμ' hn hn'
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [⟨N₁, h₁⟩, (exists_grading_of_isTopOfDegree hjumps htop).imp fun _ h => h.1, ⟨N₂, h₂⟩]

/-- **The triangles at tops count into the minus complexes**, from the linear theory. -/
theorem triangleEndsInputs_of_fredholm : TriangleEndsInputs :=
  fun _ _ hadm hjumps htop ⟨_, h₁⟩ ⟨_, h₂⟩ Δ =>
    holdsForGenericPaths_triangleEnds hp hp' hfred hadm hjumps htop h₁ h₂ Δ

namespace LinkPointed

omit hp hp' hfred [Fact (1 ≤ p)] in
/-- The Maslov grading of a valid pair of numbered basepoints is a rule at the basepoints. -/
theorem exists_isMaslovRule_of_isValid {k r : ℕ} {comp : Fin k → Fin r} {Q : MultiDiagram 4}
    {w z : Fin k → Q.Surface} {hinj : Function.Injective w} {hrange : range w = range Q.w}
    {i j : Fin 4} {h : i ≠ j} (hv : (ofPair Q w z hinj hrange i j h).IsValid comp) :
    ∃ M, IsMaslovRule (Q.pair i j h) M := by
  obtain ⟨M, A, hM, -⟩ := hv.gradings
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq hinj Q.w_injective hrange
  refine ⟨M, fun x y φ μ nw hμ hn => ?_⟩
  rw [hM x y φ μ (fun a => nw (σ.symm a)) hμ fun a => ?_]
  · simp only [maslovDifference, σ.symm.sum_comp]
  · have e : Q.w (σ.symm a) = w a := by rw [hσ, σ.apply_symm_apply]
    show IsClassMultiplicity (range ∘ Q.curve i) (range ∘ Q.curve j) (w a) φ (nw (σ.symm a))
    exact e ▸ hn (σ.symm a)

/-- **The ends at numbered basepoints.**  On an admissible quadruple with valid pairs `(0, 1)` and
`(0, 2)` and a generator of top degree with periodic classes of all jumps the triangles count
into the minus complexes at the numbered basepoints. -/
theorem holdsForGenericPaths_triangleEnds {k r : ℕ} {comp : Fin k → Fin r} {Q : MultiDiagram 4}
    {w z : Fin k → Q.Surface} {hinj : Function.Injective w} {hrange : range w = range Q.w}
    {θ : Q.Generator 1 2} (hadm : Q.IsAdmissible)
    (h₁ : (ofPair Q w z hinj hrange 0 1 (by decide)).IsValid comp)
    (h₂ : (ofPair Q w z hinj hrange 0 2 (by decide)).IsValid comp)
    (hjumps : HS.HasPrescribedJumps Q θ) (htop : MinusMoves.IsTopOfDegree Q θ)
    (Δ : MultiAnalyticData Q) :
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
        (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) w := by
  obtain ⟨N₁, hN₁⟩ := exists_isMaslovRule_of_isValid h₁
  obtain ⟨N₂, hN₂⟩ := exists_isMaslovRule_of_isValid h₂
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq hinj Q.w_injective hrange
  have hw : w = Q.w ∘ σ.symm := funext fun a => by
    rw [Function.comp_apply, hσ, σ.apply_symm_apply]
  refine (Link.holdsForGenericPaths_triangleEnds hp hp' hfred hadm hjumps htop hN₁ hN₂ Δ).imp
    fun S ⟨hS, h⟩ => ⟨hS, fun J hJ => ?_⟩
  exact (h J hJ).imp fun F ⟨hF, h'⟩ => ⟨hF, fun K K' a b => hw ▸ (h' K K' a b).comp _⟩

end LinkPointed

end FloerAnalysis.Link

end
