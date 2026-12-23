/-
Near the complex structure every empty rectangle of a grid has one orbit of discs.
-/
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.Grid.MinusRectangle
import Canon.Lemmas.FloerAnalysis.Grid.RectangleDiskCount
import Canon.Lemmas.FloerAnalysis.Grid.TorusNice

/-!
# One orbit for every empty rectangle

The centres of all the squares are marked points of the torus diagram of a grid, so the data do
not see which of them are basepoints.  The cells of the final state of an empty rectangle avoid
it; taken as basepoints they make the diagram nice and the rectangle a square that avoids them.
So near the complex structure the class of every empty rectangle, through markings or not, has
exactly one orbit of discs (Manolescu, Ozsváth and Sarkar, proof of Theorem 1.1).

## Main results

* `FarFloer.Signs.eq_of_isDomain_torusDiagram`: the chain determines the class.
* `FarFloer.Signs.eventually_ncard_rectangle_eq_one`: one orbit.
-/

noncomputable section

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Grid
open Grid (EmptyRectB State)
open scoped Manifold ContDiff Topology

namespace FarFloer.Signs

variable {n : ℕ}

/-- A class of the torus diagram is determined by the chain of its domain. -/
theorem eq_of_isDomain_torusDiagram (G : _root_.Grid.Diagram n) (hn : n ≠ 0) {x y : State n}
    {φ ψ : GridClass n x y} {f g : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f)
    (hg : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ g)
    (h : cellValue n f = cellValue n g) : φ = ψ :=
  PointedDiagram.eq_of_isDomain (torusDiagram G hn)
    (fun e => absurd (show (1 : ℕ) = 2 from e.1) (by decide))
    (x := gridGenerators n x) (y := gridGenerators n y) hf
    (isDomain_of_cellValue_eq hf hg h hn)

/-- A class with the chain of an empty rectangle has index one. -/
theorem isMaslovIndex_one_of_chain (G : _root_.Grid.Diagram n) (hn : n ≠ 0) (r : EmptyRectB n)
    {φ : GridClass n r.src r.tgt} {f : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f)
    (hval : cellValue n f = r.rect.chain) :
    IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 := by
  set D := torusDiagram G hn
  have hn2 : 2 ≤ n := by
    by_contra h
    exact r.rect.left_ne_right (Fin.ext (by omega))
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  have h4 := index_eq_pointSum hn2 (fun x y φ μ f hμ hf =>
    D.maslovIndex_eq_measures (gridGenerators n x) (gridGenerators n y) hμ hf) hμ hf
  rw [hval, pointSum_chain r] at h4
  obtain rfl : μ = 1 := by omega
  exact hμ

/-- **One orbit for every empty rectangle.**  For every path near the complex structure, each
class with the chain of an empty rectangle has exactly one orbit of discs. -/
theorem eventually_ncard_rectangle_eq_one (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (A : AnalyticData (torusDiagram G hn))
    (hA : A.marked = (range fun a : Fin n × Fin n => squareCentre n a.1 a.2 : Set AngleTorus)) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := n) (SymmetricProductSpace AngleTorus n),
      ∀ (r : EmptyRectB n) (φ : GridClass n r.src r.tgt) (f : AngleTorus → ℤ),
        IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → cellValue n f = r.rect.chain →
          (unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) K (torus (range ∘ horizontal n))
            (torus (range ∘ vertical n))
            (gridGenerators n r.src : SymmetricProductSpace AngleTorus n)
            (gridGenerators n r.tgt) φ).ncard = 1 := by
  refine eventually_all.2 fun r => ?_
  obtain ⟨φ₀, hφ₀⟩ := exists_class_cellValue_eq_chain r
  obtain ⟨f₀, hf₀⟩ := exists_isDomain φ₀
  have hn2 : 2 ≤ n := by
    by_contra h
    exact r.rect.left_ne_right (Fin.ext (by omega))
  let G' : _root_.Grid.Diagram n :=
    ⟨r.tgt, r.tgt.trans (finRotate n), fun i => (_root_.Grid.finRotate_ne_self hn2).symm⟩
  let D' := torusDiagram G' hn
  let A' : AnalyticData D' :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := A.disjoint_closure
      w_mem := fun i => by
        rw [show (A.marked : Set AngleTorus) = _ from hA]
        exact ⟨(i, G'.O i), rfl⟩ }
  have hw : ∀ m, f₀ (D'.w m) = 0 := fun m => by
    show cellValue n f₀ (m, r.tgt m) = 0
    rw [hφ₀ f₀ hf₀]
    exact chain_tgt_eq_zero r m
  have h := SuturedNotTaut.eventually_ncard_eq_one_of_below A' (x := gridGenerators n r.src)
    (y := gridGenerators n r.tgt) hf₀ hw (isMaslovIndex_one_of_chain G hn r hf₀ (hφ₀ f₀ hf₀))
    ((Cells.hasNoFlatDomains_of_isNiceDiagram (D := D')
      (isNiceDiagram_torusDiagram G' hn)).below f₀)
    (Or.inr (isEmptyPolygon_of_cellValue_eq_chain r hf₀ (hφ₀ f₀ hf₀)))
  filter_upwards [h] with K hK φ f hf hval
  obtain rfl : φ = φ₀ :=
    eq_of_isDomain_torusDiagram G hn hf hf₀ (hval.trans (hφ₀ f₀ hf₀).symm)
  refine Eq.trans (congrArg Set.ncard ?_) hK
  ext O
  refine ⟨fun hO => mem_iUnion₂.2 ⟨φ, hf₀, hO⟩, fun hO => ?_⟩
  obtain ⟨ψ, hψ, hO⟩ := mem_iUnion₂.1 hO
  obtain rfl : ψ = φ := eq_of_isDomain_torusDiagram G hn hψ hf₀ rfl
  exact hO

end FarFloer.Signs

end
