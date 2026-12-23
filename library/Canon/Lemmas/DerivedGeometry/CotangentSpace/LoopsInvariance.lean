import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.CotangentSpace.DiagramNerves
import Canon.Lemmas.FurtherTheory.RelativeMapping.ClassifyingLoops
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.PathFibreProduct.SectionFibre

/-!
# Invariance of loops

Over a category with an initial object whose value is a point, a diagram of Kan complexes has one
point up to homotopy.  So its loops depend only on its relative nerve, and neither on the diagram
nor on the point.

## Main results

* `MainEquivalence.isIso_hom_pointDiagram`: the relative nerve of the points.
* `MainEquivalence.exists_loops_of_equivalence`: the invariance.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open Export (relativeNerve RelativeNerveSimplex)
open LanglandsSpectral (objectVertex)

noncomputable section

namespace MainEquivalence

variable {A : Type (u + 1)} [Category.{u} A] {F F' : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}}

variable (A) in
/-- The relative nerve of the points is the nerve of the category. -/
theorem isIso_hom_pointDiagram : IsIso (diagramNerve (pointDiagram A)).hom := by
  have hs : ∀ k : SimplexCategoryᵒᵖ, Subsingleton ((Δ[0] : SSet.{u + 1}).obj k) := fun k =>
    ⟨fun a b => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have : IsIso (relativeNerve.proj (pointDiagram A)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun s t h => ?_, fun c => ⟨⟨c, fun k _ =>
      stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
      fun k l _ _ => (hs _).elim _ _⟩, rfl⟩⟩
    obtain ⟨c, f, _⟩ := s
    obtain ⟨c', f', _⟩ := t
    obtain rfl : c = c' := h
    exact RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ =>
      (hs _).elim _ _))
  exact inferInstanceAs (IsIso (_ ≫ _))

/-- Over an object with one point there is one vertex of the relative nerve. -/
theorem vertex_ext_of_subsingleton {a : A} (hs : Subsingleton ((F.obj (ULiftHom.up.obj a)) _⦋0⦌))
    {x y : (diagramNerve F).left _⦋0⦌} (hx : (diagramNerve F).hom.app _ x = objectVertex a)
    (hy : (diagramNerve F).hom.app _ y = objectVertex a) : x = y := by
  obtain ⟨x', rfl⟩ := exists_fibre_point x hx
  obtain ⟨y', rfl⟩ := exists_fibre_point y hy
  refine congrArg _ (Function.LeftInverse.injective (g := (diagramValueIso F a).hom.app _)
    (fun z => ?_)
    (hs.elim ((diagramValueIso F a).inv.app _ x') ((diagramValueIso F a).inv.app _ y')))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (diagramValueIso F a).inv_hom_id (op ⦋0⦌)) z

/-- **Invariance of the loops.** Over a category with an initial object, over which the target has
one vertex, the loops at a section depend neither on the left fibration nor on the section. -/
theorem exists_loops_of_equivalence {T T' V V' : Over (nerve A : SSet.{u + 1})} [IsIso T.hom]
    [IsIso T'.hom] (hV : leftFibrations V.hom) (hV' : leftFibrations V'.hom) {a : A}
    (ha : IsInitial a) (hs : ∀ x y : V'.left _⦋0⦌, V'.hom.app _ x = objectVertex a →
      V'.hom.app _ y = objectVertex a → x = y)
    (x : T ⟶ V) (x' : T' ⟶ V') (e : V ⟶ V')
    (he : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b)) :
    ∃ g : pathFibreProduct x x ⟶ pathFibreProduct x' x',
      ∀ b, HigherCat.IsWeakEquivalence (overFibreMap g b) := by
  have hT : leftFibrations T.hom := MorphismProperty.of_isIso leftHornInclusions.rlp _
  have hT' : leftFibrations T'.hom := MorphismProperty.of_isIso leftHornInclusions.rlp _
  let t : T ⟶ T' := Over.homMk (T.hom ≫ inv T'.hom) (by simp)
  have ht : IsIso t.left := inferInstanceAs (IsIso (T.hom ≫ inv T'.hom))
  let z : T ⟶ V' := x ≫ e
  let z' : T ⟶ V' := t ≫ x'
  -- the two sections are homotopic
  let v : T.left _⦋0⦌ := (inv T.hom).app _ (objectVertex a)
  have hv : leftAnodyne (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ T.left) := by
    rw [← SSet.const_comp]
    exact MorphismProperty.RespectsIso.postcomp _ _ _ (leftAnodyne_const_of_isInitial ha)
  have hvz : ∀ w : T ⟶ V', V'.hom.app _ (w.left.app _ v) = objectVertex a := fun w => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w w) (op ⦋0⦌)) v).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id T.hom) (op ⦋0⦌)) _
  have hzz : AreNaturallyEquivalentOver V'.hom z.left z'.left := by
    refine hV'.areNaturallyEquivalentOver_of_vertex v hv ((Over.w z).trans (Over.w z').symm) ?_
    rw [hs _ _ (hvz z) (hvz z')]
    have := hV'.innerFibration
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := hzz
  rw [Over.w z] at hH
  have hspan := pathFibreProduct.exists_trivialSpan_of_homotopy (𝟙 T) (𝟙 T) hV' H h₀ h₁ hH
  rw [Category.id_comp, Category.id_comp] at hspan
  obtain ⟨Q, p, q, hp, hq⟩ := hspan
  have hP' := pathFibreProduct.leftFibrations_hom z' z' hT hT hV'
  obtain ⟨g, hg⟩ := pathFibreProduct.exists_isEquivalenceOver_of_trivialSpan
    (pathFibreProduct.leftFibrations_hom z z hT hT hV') hP' p q hp hq
  have hc : x ≫ e = 𝟙 T ≫ z := (Category.id_comp _).symm
  have hc' : z' ≫ 𝟙 V' = t ≫ x' := Category.comp_id _
  have hid (W : Over (nerve A : SSet.{u + 1})) (b) :
      HigherCat.IsWeakEquivalence (overFibreMap (𝟙 W) b) := by
    have : IsIso (𝟙 W : W ⟶ W).left := inferInstanceAs (IsIso (𝟙 W.left))
    exact HigherCat.isWeakEquivalence_of_isIso _
  have ht' (b) : HigherCat.IsWeakEquivalence (overFibreMap t b) :=
    HigherCat.isWeakEquivalence_of_isIso _
  refine ⟨pathFibreProduct.mapTerms (𝟙 T) (𝟙 T) e hc hc ≫ g ≫
    pathFibreProduct.mapTerms t t (𝟙 V') hc' hc', fun b => ?_⟩
  rw [pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.overFibreMap_comp_eq]
  exact (FurtherTheory.RelativeMapping.isWeakEquivalence_mapTerms hT hT hV hT hT hV' _ _ _ _ _ b
    (hid T b) (hid T b) (he b)).comp
      ((FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt hP' g hg b).comp
        (FurtherTheory.RelativeMapping.isWeakEquivalence_mapTerms hT hT hV' hT' hT' hV' _ _ _ _ _ b
          (ht' b) (ht' b) (hid V' b)))

end MainEquivalence
end
