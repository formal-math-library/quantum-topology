/-
A finger model is joined and doubles the hat complex of the diagram it is built on.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerCopy
import Canon.Lemmas.FloerAnalysis.BP.TensorForm
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula

/-!
# Doubling by a finger model

The generators of a finger model are joined by classes when those of the smaller diagram are: a
class of the smaller diagram with a common point appended is followed by a multiple of the half
moon, which avoids all basepoints.  For paths that count discs as in nice diagrams each copy of
the smaller hat complex, tensored with `V` and shifted, is a copy of the larger one.

## Main results

* `FloerAnalysis.BP.hasIndexFormula`: the index formula holds in every diagram.
* `FloerAnalysis.BP.PairData.IsFingerModel.classesJoin`: the classes.
* `FloerAnalysis.BP.PairData.IsFingerModel.isDoubling`: the doubling.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The index formula holds in every pointed diagram. -/
theorem hasIndexFormula (E : PointedDiagram) : HasIndexFormula E := fun x y φ =>
  ⟨DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower E.isCurveFamily_upper
      E.crosses φ,
    fun _ _ hμ hf => E.maslovIndex_eq_measures x y hμ hf⟩

namespace PairData.IsFingerModel

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ zn q : D.Surface} {z : Finset D.Surface}

open Classical in
/-- **The generators of a finger model are joined** when those of the smaller diagram are. -/
theorem classesJoin (h : P.IsFingerModel H V L j x₀ y₀) (hz : P.IsFingerMarking H V L z zn q)
    (hj : ClassesJoin D z) : ClassesJoin P.addPair (insert zn z) := fun X Y => by
  obtain ⟨⟨t, u, hu⟩, rfl⟩ := P.generatorEquiv.surjective X
  obtain ⟨⟨t', v, hv⟩, rfl⟩ := P.generatorEquiv.surjective Y
  obtain ⟨φ, c, -, μ, hw, -, hμ⟩ := hj t t'
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hgw : ∀ i, g (D.w i) = c := fun i => ((hg _ (D.w_notMem i) _).1 (hw i)).symm
  obtain ⟨hgp, hgj⟩ := h.toIsFinger.apply_eq hu (eventually_domain_eq D hg)
  obtain ⟨ψ, hψ, hψμ⟩ := (h.hasClass_append hu ⟨φ, hg, hμ⟩).trans (mem_tori t hu)
    (mem_tori t' hu) (mem_tori t' hv) (h.hasClass_change t' hv hu)
  refine ⟨ψ, c, g + (height x₀ u - height x₀ v) • H.indicator 1, _, fun i => ?_, fun r hr => ?_,
    hψμ⟩
  · refine (hψ _ (P.addPair.w_notMem i) _).2 ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    induction i using Fin.cases with
    | zero =>
      have hp : P.p ∉ H := fun hp => h.p_notMem (Or.inl hp)
      simp [hp, hgp, ← hgj, hgw j]
    | succ i =>
      have hi : D.w i ∉ H := fun hi => h.w_notMem i (Or.inl hi)
      simp [hi, hgw i]
  · refine (hψ r ?_ _).2 rfl
    rcases Finset.mem_insert.1 hr with rfl | hr
    exacts [hz.new_off, hz.off r hr]

open Classical in
/-- **A finger model doubles** the diagram it is built on, when for generic paths the discs of
both diagrams are counted as in nice diagrams. -/
theorem isDoubling (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hbigon : ∀ t : D.Generator, ∀ G ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (G.indicator 1))
    (hz : P.IsFingerMarking H V L z zn q)
    (hcount : ∀ A : AnalyticData D, A.HoldsForGenericPath (CountsAsNice D))
    (hcount' : ∀ A : AnalyticData P.addPair, A.HoldsForGenericPath (CountsAsNice P.addPair)) :
    IsDoubling ⟨D, z⟩ ⟨P.addPair, insert zn z⟩ := fun data data' =>
  ⟨_, _, hcount data, hcount' data', fun _ _ hJ hJ' _ hC =>
    ⟨_, h.isHatComplex_tensor hd2 (hasIndexFormula D) (hasIndexFormula P.addPair) hnice hbigon hJ
      hJ' hz hC, 1, 1, FilteredComplex.Equivalent.refl _⟩⟩

end PairData.IsFingerModel

end FloerAnalysis.BP
